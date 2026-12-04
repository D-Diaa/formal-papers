module

public import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
public import PaperLib.Probability.Coupling.MaximalCoupling
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted $f$-Variation Norms, General $L^p$-Wasserstein Distances, and Decay Upgrades

Develops the weighted $f$-variation norm for signed measures, the $L^p$-Wasserstein metric for all
$p \in (0, \infty)$, two-sided comparison inequalities between $L^p$-Wasserstein distance,
$f$-variation, and Lipschitz moments, abstract lower bounds on Wasserstein distance from tail and
Lyapunov estimates, and interpolation upgrades from total-variation to $f_p$-variation decay.

## Main declarations

- `MeasureTheory.efVariationNorm`, `MeasureTheory.fVariationNorm`,
  `MeasureTheory.efVariationDist`, `MeasureTheory.fVariationDist`,
  `MeasureTheory.efVariationNorm_eq_lintegral`, `MeasureTheory.fVariationNorm_eq_integral`,
  `MeasureTheory.efVariationDist_triangle`, `MeasureTheory.efVariationDist_const_one_eq_etvDist`,
  `MeasureTheory.fVariationDist_const_one_eq_tvDist`.
- `MeasureTheory.generalWassersteinEDist`, `MeasureTheory.generalWassersteinDist`,
  `MeasureTheory.generalWassersteinEDist_rpow_max_one`,
  `MeasureTheory.generalWassersteinEDist_eq_wassersteinEDist_of_one_le`,
  `MeasureTheory.generalWassersteinEDist_eq_transportCost_of_le_one`.
- `MeasureTheory.generalWassersteinEDist_rpow_max_one_le_lintegral_totalVariation`,
  `MeasureTheory.generalWassersteinDist_rpow_max_one_le_integral_totalVariation`,
  `MeasureTheory.generalWassersteinDist_rpow_max_one_le_fVariationDist`,
  `MeasureTheory.lintegral_rpow_le_add_generalWassersteinEDist`,
  `MeasureTheory.abs_integral_rpow_sub_le_generalWassersteinDist`.
- `MeasureTheory.generalWassersteinDist_rpow_max_one_ge_of_mul_ge`,
  `MeasureTheory.existsUnique_generalWassersteinDist_rpow_max_one_ge`.
- `MeasureTheory.fVariationDist_one_add_dist_rpow_le`,
  `MeasureTheory.fVariationDist_exp_decay_of_tvDist_exp_decay`,
  `MeasureTheory.exists_fVariationDist_exp_decay_of_tvDist_exp_decay`,
  `MeasureTheory.exists_uniform_fVariationDist_exp_decay_of_tvDist_exp_decay`.
- Witnesses on `ℝ`: `MeasureTheory.fVariationDist_const_one_dirac_zero_one`,
  `MeasureTheory.generalWassersteinDist_half_dirac_zero_four`,
  `MeasureTheory.generalWassersteinDist_two_dirac_zero_three`,
  `MeasureTheory.generalWassersteinDist_rpow_max_one_eq_sharp_of_one_le`,
  `MeasureTheory.generalWassersteinDist_rpow_max_one_eq_sharp_of_le_one`.
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Weighted $f$-variation norm and distance -/

section WeightedVariation

variable {E : Type*} [MeasurableSpace E]

/-- **Extended weighted $f$-variation norm** of a signed measure `η` with respect to `f : E → ℝ`.
-/
def efVariationNorm (f : E → ℝ) (η : SignedMeasure E) : ℝ≥0∞ :=
  ⨆ (g : E → ℝ) (_ : Measurable g) (_ : ∀ x, |g x| ≤ f x) (_ : Integrable g η.totalVariation),
    ENNReal.ofReal
      |∫ x, g x ∂η.toJordanDecomposition.posPart - ∫ x, g x ∂η.toJordanDecomposition.negPart|

/-- **Real-valued weighted $f$-variation norm** of a signed measure `η`. -/
def fVariationNorm (f : E → ℝ) (η : SignedMeasure E) : ℝ := (efVariationNorm f η).toReal

/-- **Extended weighted $f$-variation distance** between finite measures `μ` and `ν`. -/
def efVariationDist (f : E → ℝ) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ℝ≥0∞ :=
  efVariationNorm f (μ.toSignedMeasure - ν.toSignedMeasure)

/-- **Real-valued weighted $f$-variation distance** between finite measures `μ` and `ν`. -/
def fVariationDist (f : E → ℝ) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ :=
  (efVariationDist f μ ν).toReal

theorem efVariationNorm_def (f : E → ℝ) (η : SignedMeasure E) :
    efVariationNorm f η =
      ⨆ (g : E → ℝ) (_ : Measurable g) (_ : ∀ x, |g x| ≤ f x) (_ : Integrable g η.totalVariation),
        ENNReal.ofReal
          |∫ x, g x ∂η.toJordanDecomposition.posPart -
            ∫ x, g x ∂η.toJordanDecomposition.negPart| := rfl

theorem fVariationNorm_def (f : E → ℝ) (η : SignedMeasure E) :
    fVariationNorm f η = (efVariationNorm f η).toReal := rfl

theorem efVariationDist_def (f : E → ℝ) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    efVariationDist f μ ν = efVariationNorm f (μ.toSignedMeasure - ν.toSignedMeasure) := rfl

theorem fVariationDist_def (f : E → ℝ) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    fVariationDist f μ ν = (efVariationDist f μ ν).toReal := rfl

/-- Every admissible test function `g` bounds `efVariationNorm f η` from below. -/
theorem le_efVariationNorm {f g : E → ℝ} {η : SignedMeasure E}
    (hg : Measurable g) (hle : ∀ x, |g x| ≤ f x) (hint : Integrable g η.totalVariation) :
    ENNReal.ofReal
      |∫ x, g x ∂η.toJordanDecomposition.posPart - ∫ x, g x ∂η.toJordanDecomposition.negPart| ≤
      efVariationNorm f η :=
  le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hle (le_iSup_of_le hint le_rfl)))

/-- A uniform upper bound over all admissible test functions bounds `efVariationNorm f η`. -/
theorem efVariationNorm_le {f : E → ℝ} {η : SignedMeasure E} {a : ℝ≥0∞}
    (h : ∀ g : E → ℝ, Measurable g → (∀ x, |g x| ≤ f x) → Integrable g η.totalVariation →
      ENNReal.ofReal
        |∫ x, g x ∂η.toJordanDecomposition.posPart -
          ∫ x, g x ∂η.toJordanDecomposition.negPart| ≤ a) :
    efVariationNorm f η ≤ a :=
  iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hle ↦ iSup_le fun hint ↦ h g hg hle hint

/-- Pointwise larger weights produce larger extended $f$-variation norms. -/
theorem efVariationNorm_mono {f₁ f₂ : E → ℝ} (h : ∀ x, f₁ x ≤ f₂ x) (η : SignedMeasure E) :
    efVariationNorm f₁ η ≤ efVariationNorm f₂ η :=
  efVariationNorm_le fun _ hg hle hint ↦
    le_efVariationNorm hg (fun x ↦ (hle x).trans (h x)) hint

/-- Pointwise larger weights produce larger extended $f$-variation distances. -/
theorem efVariationDist_mono {f₁ f₂ : E → ℝ} (h : ∀ x, f₁ x ≤ f₂ x) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    efVariationDist f₁ μ ν ≤ efVariationDist f₂ μ ν :=
  efVariationNorm_mono h _

@[simp] theorem efVariationNorm_zero (f : E → ℝ) : efVariationNorm f 0 = 0 :=
  nonpos_iff_eq_zero.1 <| efVariationNorm_le fun _ _ _ _ ↦ by
    simp [SignedMeasure.toJordanDecomposition_zero]

@[simp] theorem fVariationNorm_zero (f : E → ℝ) : fVariationNorm f 0 = 0 := by simp [fVariationNorm]

@[simp] theorem efVariationNorm_neg (f : E → ℝ) (η : SignedMeasure E) :
    efVariationNorm f (-η) = efVariationNorm f η := by
  simp only [efVariationNorm, SignedMeasure.totalVariation_neg,
    SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart,
    JordanDecomposition.neg_negPart]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [abs_sub_comm]

@[simp] theorem fVariationNorm_neg (f : E → ℝ) (η : SignedMeasure E) :
    fVariationNorm f (-η) = fVariationNorm f η := by simp [fVariationNorm]

@[simp] theorem efVariationDist_self (f : E → ℝ) (μ : Measure E) [IsFiniteMeasure μ] :
    efVariationDist f μ μ = 0 := by simp [efVariationDist]

@[simp] theorem fVariationDist_self (f : E → ℝ) (μ : Measure E) [IsFiniteMeasure μ] :
    fVariationDist f μ μ = 0 := by simp [fVariationDist]

/-- Symmetry of `efVariationDist`. -/
theorem efVariationDist_comm (f : E → ℝ) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    efVariationDist f μ ν = efVariationDist f ν μ := by
  rw [efVariationDist, efVariationDist, ← neg_sub, efVariationNorm_neg]

/-- Symmetry of `fVariationDist`. -/
theorem fVariationDist_comm (f : E → ℝ) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    fVariationDist f μ ν = fVariationDist f ν μ := by
  rw [fVariationDist, fVariationDist, efVariationDist_comm]

/-- For finite measures `μ` and `ν`, `(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation` is
dominated by `μ + ν`. -/
theorem totalVariation_toSignedMeasure_sub_le_add (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation ≤ μ + ν :=
  add_le_add (posPart_toJordanDecomposition_toSignedMeasure_sub_le μ ν)
    (negPart_toJordanDecomposition_toSignedMeasure_sub_le μ ν)

/-- Integrability against finite measures `μ` and `ν` implies integrability against `|μ - ν|`. -/
theorem integrable_totalVariation_toSignedMeasure_sub_of_integrable {f : E → ℝ} {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable f (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
  (hμ.add_measure hν).mono_measure (totalVariation_toSignedMeasure_sub_le_add μ ν)

/-- Universal upper bound: `efVariationNorm f η ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂η.totalVariation`. -/
theorem efVariationNorm_le_lintegral (f : E → ℝ) (η : SignedMeasure E) :
    efVariationNorm f η ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂η.totalVariation := by
  refine efVariationNorm_le fun g _ hle hint ↦ ?_
  have ⟨hpos, hneg⟩ := integrable_add_measure.1 hint
  have habs :
      |∫ x, g x ∂η.toJordanDecomposition.posPart - ∫ x, g x ∂η.toJordanDecomposition.negPart| ≤
        ∫ x, |g x| ∂η.totalVariation := by
    calc |∫ x, g x ∂η.toJordanDecomposition.posPart - ∫ x, g x ∂η.toJordanDecomposition.negPart|
        ≤ |∫ x, g x ∂η.toJordanDecomposition.posPart| +
            |∫ x, g x ∂η.toJordanDecomposition.negPart| := abs_sub _ _
      _ ≤ (∫ x, |g x| ∂η.toJordanDecomposition.posPart) +
            ∫ x, |g x| ∂η.toJordanDecomposition.negPart :=
          add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
      _ = ∫ x, |g x| ∂η.totalVariation := by
          rw [SignedMeasure.totalVariation, integral_add_measure hpos.abs hneg.abs]
  calc ENNReal.ofReal
        |∫ x, g x ∂η.toJordanDecomposition.posPart - ∫ x, g x ∂η.toJordanDecomposition.negPart|
      ≤ ENNReal.ofReal (∫ x, |g x| ∂η.totalVariation) := ENNReal.ofReal_le_ofReal habs
    _ = ∫⁻ x, ENNReal.ofReal |g x| ∂η.totalVariation :=
        ofReal_integral_eq_lintegral_ofReal hint.abs (.of_forall fun x ↦ abs_nonneg (g x))
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂η.totalVariation :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle x)

/-- Upper bound for `efVariationDist` by the sum of the two marginal Lebesgue integrals. -/
theorem efVariationDist_le_add_lintegral (f : E → ℝ) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    efVariationDist f μ ν ≤
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) + ∫⁻ x, ENNReal.ofReal (f x) ∂ν :=
  (efVariationNorm_le_lintegral f _).trans <|
    (lintegral_mono' (totalVariation_toSignedMeasure_sub_le_add μ ν) le_rfl).trans_eq
      (lintegral_add_measure _ _ _)

private lemma ofReal_integral_le_efVariationNorm_of_integrable {f : E → ℝ} {η : SignedMeasure E}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hint : Integrable f η.totalVariation) :
    ENNReal.ofReal (∫ x, f x ∂η.totalVariation) ≤ efVariationNorm f η := by
  classical
  obtain ⟨S, hS, hposS, hnegSc⟩ := η.toJordanDecomposition.mutuallySingular
  let g : E → ℝ := fun x ↦ if x ∈ S then -f x else f x
  have hg_meas : Measurable g := Measurable.ite hS hf.neg hf
  have hg_abs : ∀ x, |g x| = f x := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [g, hx, abs_of_nonneg (hf0 x)]
  have hg_int : Integrable g η.totalVariation :=
    hint.mono' hg_meas.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, hg_abs x])
  have hnotS : ∀ᵐ x ∂η.toJordanDecomposition.posPart, x ∉ S := ae_iff.2 (by simpa using hposS)
  have hinS : ∀ᵐ x ∂η.toJordanDecomposition.negPart, x ∈ S :=
    ae_iff.2 (by simpa [Set.compl_def] using hnegSc)
  have hpos_ae : g =ᵐ[η.toJordanDecomposition.posPart] f := hnotS.mono fun x hx ↦ by simp [g, hx]
  have hneg_ae : g =ᵐ[η.toJordanDecomposition.negPart] fun x ↦ -f x :=
    hinS.mono fun x hx ↦ by simp [g, hx]
  have ⟨hpos_int, hneg_int⟩ := integrable_add_measure.1 hint
  have heq :
      ∫ x, g x ∂η.toJordanDecomposition.posPart - ∫ x, g x ∂η.toJordanDecomposition.negPart =
        ∫ x, f x ∂η.totalVariation := by
    rw [integral_congr_ae hpos_ae, integral_congr_ae hneg_ae, integral_neg, sub_neg_eq_add,
      SignedMeasure.totalVariation, integral_add_measure hpos_int hneg_int]
  rw [← abs_of_nonneg (integral_nonneg hf0), ← heq]
  exact le_efVariationNorm hg_meas (fun x ↦ (hg_abs x).le) hg_int

/-- **Hahn–Jordan integral representation of weighted $f$-variation (`ℝ≥0∞`)**: for every
nonnegative measurable weight `f : E → ℝ` and signed measure `η`,
`efVariationNorm f η = ∫⁻ x, ENNReal.ofReal (f x) ∂η.totalVariation`. -/
theorem efVariationNorm_eq_lintegral {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (η : SignedMeasure E) :
    efVariationNorm f η = ∫⁻ x, ENNReal.ofReal (f x) ∂η.totalVariation := by
  refine le_antisymm (efVariationNorm_le_lintegral f η) ?_
  let fn : ℕ → E → ℝ := fun n x ↦ min (f x) (n : ℝ)
  have hfn_meas (n : ℕ) : Measurable (fn n) := hf.min measurable_const
  have hfn_nonneg (n : ℕ) (x : E) : 0 ≤ fn n x := le_min (hf0 x) (Nat.cast_nonneg n)
  have hfn_int (n : ℕ) : Integrable (fn n) η.totalVariation :=
    Integrable.of_bound (hfn_meas n).aestronglyMeasurable (n : ℝ) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfn_nonneg n x)]; exact min_le_right _ _)
  have hsup : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (fn n x) := by
    funext x
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (f x)
    exact le_iSup_of_le n (by simp [fn, min_eq_left hn])
  rw [hsup, lintegral_iSup (fun n ↦ (hfn_meas n).ennreal_ofReal)
    (fun _ _ hmn x ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hmn)))]
  refine iSup_le fun n ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int n) (.of_forall (hfn_nonneg n))]
  exact (ofReal_integral_le_efVariationNorm_of_integrable (hfn_meas n) (hfn_nonneg n)
    (hfn_int n)).trans (efVariationNorm_mono (fun x ↦ min_le_left _ _) η)

/-- **Bochner integral representation of `efVariationNorm`** under integrability of `f`. -/
theorem efVariationNorm_eq_ofReal_integral {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {η : SignedMeasure E} (hint : Integrable f η.totalVariation) :
    efVariationNorm f η = ENNReal.ofReal (∫ x, f x ∂η.totalVariation) := by
  rw [efVariationNorm_eq_lintegral hf hf0,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall hf0)]

/-- **Bochner integral representation of `fVariationNorm`** under integrability of `f`. -/
theorem fVariationNorm_eq_integral {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {η : SignedMeasure E} (hint : Integrable f η.totalVariation) :
    fVariationNorm f η = ∫ x, f x ∂η.totalVariation := by
  rw [fVariationNorm, efVariationNorm_eq_ofReal_integral hf hf0 hint,
    ENNReal.toReal_ofReal (integral_nonneg hf0)]

/-- Lebesgue integral representation for `efVariationDist`. -/
theorem efVariationDist_eq_lintegral {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    efVariationDist f μ ν =
      ∫⁻ x, ENNReal.ofReal (f x) ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
  efVariationNorm_eq_lintegral hf hf0 _

/-- Bochner integral representation for `efVariationDist`. -/
theorem efVariationDist_eq_ofReal_integral {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hint : Integrable f (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation) :
    efVariationDist f μ ν =
      ENNReal.ofReal (∫ x, f x ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation) :=
  efVariationNorm_eq_ofReal_integral hf hf0 hint

/-- Bochner integral representation for `fVariationDist`. -/
theorem fVariationDist_eq_integral {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hint : Integrable f (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation) :
    fVariationDist f μ ν = ∫ x, f x ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
  fVariationNorm_eq_integral hf hf0 hint

/-- Subadditivity of `SignedMeasure.totalVariation`. -/
theorem totalVariation_add_le (η₁ η₂ : SignedMeasure E) :
    (η₁ + η₂).totalVariation ≤ η₁.totalVariation + η₂.totalVariation :=
  Measure.le_iff.2 fun r _ ↦ by
    rw [SignedMeasure.totalVariation_eq_variation]
    refine VectorMeasure.variation_le_of_forall_eNorm_le (fun s _ ↦ ?_) r
    rw [_root_.add_apply, _root_.add_apply]
    exact (eNorm_add_le _ _).trans (add_le_add (SignedMeasure.eNorm_le_totalVariation η₁ s)
      (SignedMeasure.eNorm_le_totalVariation η₂ s))

/-- **Subadditivity (triangle inequality)** of `efVariationNorm` for nonnegative measurable weights.
-/
theorem efVariationNorm_add_le {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (η₁ η₂ : SignedMeasure E) :
    efVariationNorm f (η₁ + η₂) ≤ efVariationNorm f η₁ + efVariationNorm f η₂ := by
  rw [efVariationNorm_eq_lintegral hf hf0, efVariationNorm_eq_lintegral hf hf0,
    efVariationNorm_eq_lintegral hf hf0, ← lintegral_add_measure]
  exact lintegral_mono' (totalVariation_add_le η₁ η₂) le_rfl

/-- **Triangle inequality** for `efVariationDist` with any nonnegative measurable weight. -/
theorem efVariationDist_triangle {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (μ ν ρ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    efVariationDist f μ ρ ≤ efVariationDist f μ ν + efVariationDist f ν ρ := by
  have hsub : μ.toSignedMeasure - ρ.toSignedMeasure =
      (μ.toSignedMeasure - ν.toSignedMeasure) + (ν.toSignedMeasure - ρ.toSignedMeasure) := by abel
  rw [efVariationDist, hsub]
  exact efVariationNorm_add_le hf hf0 _ _

/-- **Triangle inequality** for `fVariationDist` when both intermediate distances are finite. -/
theorem fVariationDist_triangle {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {μ ν ρ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h₁ : efVariationDist f μ ν ≠ ∞) (h₂ : efVariationDist f ν ρ ≠ ∞) :
    fVariationDist f μ ρ ≤ fVariationDist f μ ν + fVariationDist f ν ρ := by
  rw [fVariationDist, fVariationDist, fVariationDist, ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) (efVariationDist_triangle hf hf0 μ ν ρ)

/-- At constant weight `1`, `efVariationDist` coincides with Mathlib's `etvDist`. -/
@[simp]
theorem efVariationDist_const_one_eq_etvDist (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    efVariationDist (fun _ ↦ 1) μ ν = etvDist μ ν := by
  rw [efVariationDist_eq_lintegral measurable_const (fun _ ↦ zero_le_one), ENNReal.ofReal_one,
    lintegral_const, one_mul, etvDist_eq_posPart_univ_add_negPart_univ,
    SignedMeasure.totalVariation, _root_.add_apply]

/-- At constant weight `1`, `fVariationDist` coincides with Mathlib's `tvDist`. -/
@[simp]
theorem fVariationDist_const_one_eq_tvDist (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    fVariationDist (fun _ ↦ 1) μ ν = tvDist μ ν := by
  rw [fVariationDist, efVariationDist_const_one_eq_etvDist, tvDist]

end WeightedVariation

/-! ### 2. General $L^p$-Wasserstein distance for all $p \in (0, \infty)$ -/

section GeneralWasserstein

variable {X : Type*} [MeasurableSpace X]

section EDist

variable [EDist X]

/-- **Extended general $L^p$-Wasserstein distance** for all $p \in (0, \infty)$:
`W_p(μ, ν) = (inf_{π ∈ C(μ, ν)} ∫ edist(x, y)^p dπ)^{1 / max(p, 1)}`. -/
def generalWassersteinEDist (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν ^ (1 / max p 1)

/-- **Real-valued general $L^p$-Wasserstein distance** for all $p \in (0, \infty)$. -/
def generalWassersteinDist (p : ℝ) (μ ν : Measure X) : ℝ :=
  (generalWassersteinEDist p μ ν).toReal

theorem generalWassersteinEDist_def (p : ℝ) (μ ν : Measure X) :
    generalWassersteinEDist p μ ν =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν ^ (1 / max p 1) := rfl

theorem generalWassersteinDist_def (p : ℝ) (μ ν : Measure X) :
    generalWassersteinDist p μ ν = (generalWassersteinEDist p μ ν).toReal := rfl

/-- Raising `generalWassersteinEDist p μ ν` to `max p 1` recovers the transport cost of `edist ^ p`.
-/
theorem generalWassersteinEDist_rpow_max_one (p : ℝ) (μ ν : Measure X) :
    generalWassersteinEDist p μ ν ^ max p 1 =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν := by
  have hmax : max p 1 ≠ 0 := (zero_lt_one.trans_le (le_max_right p 1)).ne'
  rw [generalWassersteinEDist, ← ENNReal.rpow_mul, one_div_mul_cancel hmax, ENNReal.rpow_one]

/-- For `1 ≤ p` and jointly measurable `edist`, `generalWassersteinEDist` equals
`TauCeti.wassersteinEDist`. -/
theorem generalWassersteinEDist_eq_wassersteinEDist_of_one_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure X) :
    generalWassersteinEDist p μ ν = TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [TauCeti.wassersteinEDist_eq_transportCost_rpow hd (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, generalWassersteinEDist, max_eq_left hp]

/-- For `p ≤ 1`, `generalWassersteinEDist` equals the primal transport cost for `edist ^ p`. -/
theorem generalWassersteinEDist_eq_transportCost_of_le_one {p : ℝ} (hp : p ≤ 1)
    (μ ν : Measure X) :
    generalWassersteinEDist p μ ν =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν := by
  rw [generalWassersteinEDist, max_eq_right hp, div_one, ENNReal.rpow_one]

/-- Every coupling bounds `generalWassersteinEDist p μ ν ^ max p 1` from above. -/
theorem generalWassersteinEDist_rpow_max_one_le_lintegral {p : ℝ} {μ ν : Measure X}
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν) :
    generalWassersteinEDist p μ ν ^ max p 1 ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂π := by
  rw [generalWassersteinEDist_rpow_max_one]; exact TauCeti.transportCost_le_lintegral hπ _

/-- Every coupling bounds `generalWassersteinEDist p μ ν` from above. -/
theorem generalWassersteinEDist_le_lintegral {p : ℝ} {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    generalWassersteinEDist p μ ν ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / max p 1) :=
  ENNReal.rpow_le_rpow (TauCeti.transportCost_le_lintegral hπ _)
    (div_nonneg zero_le_one (zero_le_one.trans (le_max_right p 1)))

end EDist

section PseudoEMetric

variable [PseudoEMetricSpace X]

@[simp] theorem generalWassersteinEDist_self {p : ℝ} (hp : 0 < p) (μ : Measure X) :
    generalWassersteinEDist p μ μ = 0 := by
  have hmax_pos : 0 < 1 / max p 1 := div_pos zero_lt_one (zero_lt_one.trans_le (le_max_right p 1))
  refine nonpos_iff_eq_zero.1 ((generalWassersteinEDist_le_lintegral
    (TauCeti.isCoupling_graphPlan_id μ)).trans ?_)
  have hzero : ∫⁻ z, edist z.1 z.2 ^ p ∂TauCeti.graphPlan id μ = 0 := by
    refine nonpos_iff_eq_zero.1 ?_
    rw [TauCeti.graphPlan_def]
    exact (lintegral_map_le _ (measurable_id.prodMk measurable_id).aemeasurable).trans_eq
      (by simp [ENNReal.zero_rpow_of_pos hp])
  rw [hzero, ENNReal.zero_rpow_of_pos hmax_pos]

@[simp] theorem generalWassersteinDist_self {p : ℝ} (hp : 0 < p) (μ : Measure X) :
    generalWassersteinDist p μ μ = 0 := by
  simp [generalWassersteinDist, generalWassersteinEDist_self hp]

/-- Symmetry of `generalWassersteinEDist`. -/
theorem generalWassersteinEDist_comm (p : ℝ) (μ ν : Measure X) :
    generalWassersteinEDist p μ ν = generalWassersteinEDist p ν μ := by
  rw [generalWassersteinEDist, generalWassersteinEDist,
    TauCeti.transportCost_comm (fun _ _ ↦ by simp [edist_comm])]

/-- Symmetry of `generalWassersteinDist`. -/
theorem generalWassersteinDist_comm (p : ℝ) (μ ν : Measure X) :
    generalWassersteinDist p μ ν = generalWassersteinDist p ν μ := by
  rw [generalWassersteinDist, generalWassersteinDist, generalWassersteinEDist_comm]

private lemma div_max_one_eq_min_one {p : ℝ} (hp : 0 < p) : p / max p 1 = min p 1 := by
  rcases le_total p 1 with h | h
  · rw [max_eq_right h, min_eq_left h, div_one]
  · rw [max_eq_left h, min_eq_right h, div_self hp.ne']

private lemma min_one_mul_max_one (p : ℝ) : min p 1 * max p 1 = p := by
  rcases le_total p 1 with h | h
  · rw [min_eq_left h, max_eq_right h, mul_one]
  · rw [min_eq_right h, max_eq_left h, one_mul]

/-- Exact Dirac calibration for `generalWassersteinEDist`. -/
@[simp] theorem generalWassersteinEDist_dirac_dirac [MeasurableSingletonClass X] {p : ℝ}
    (hp : 0 < p) (x y : X) :
    generalWassersteinEDist p (Measure.dirac x) (Measure.dirac y) = edist x y ^ min p 1 := by
  have hcost : TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p)
      (Measure.dirac x) (Measure.dirac y) = edist x y ^ p :=
    le_antisymm
      ((TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_dirac_dirac x y) _).trans_eq
        (by simp))
      (TauCeti.le_transportCost fun _ hπ ↦ by rw [hπ.eq_dirac]; simp)
  rw [generalWassersteinEDist, hcost, ← ENNReal.rpow_mul, mul_one_div, div_max_one_eq_min_one hp]

/-- Exact Dirac calibration for `generalWassersteinDist`. -/
@[simp] theorem generalWassersteinDist_dirac_dirac {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {p : ℝ} (hp : 0 < p) (x y : Y) :
    generalWassersteinDist p (Measure.dirac x) (Measure.dirac y) = dist x y ^ min p 1 := by
  rw [generalWassersteinDist, generalWassersteinEDist_dirac_dirac hp, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (le_min hp.le zero_le_one),
    ENNReal.toReal_ofReal (Real.rpow_nonneg dist_nonneg _)]

end PseudoEMetric

end GeneralWasserstein

/-! ### 3. Two-sided comparison bounds for general $L^p$-Wasserstein distances -/

section TwoSidedBounds

private lemma ennreal_rpow_add_le_two_rpow {p : ℝ} (hp : 0 < p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ ENNReal.ofReal (2 ^ (max p 1 - 1)) * (a ^ p + b ^ p) := by
  rcases le_total p 1 with hle | hge
  · rw [max_eq_right hle, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact ENNReal.rpow_add_le_add_rpow a b hp.le hle
  · rw [max_eq_left hge, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow a b hge

private lemma real_rpow_add_le_two_rpow {p : ℝ} (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (max p 1 - 1) * (a ^ p + b ^ p) := by
  have h := ennreal_rpow_add_le_two_rpow hp (ENNReal.ofReal a) (ENNReal.ofReal b)
  rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha hb) hp.le,
    ENNReal.ofReal_rpow_of_nonneg ha hp.le, ENNReal.ofReal_rpow_of_nonneg hb hp.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

private lemma lipschitzWith_max_sub_zero {X : Type*} [PseudoMetricSpace X] {L : ℝ} (hL : 0 ≤ L)
    {W : X → ℝ} (hW : LipschitzWith ⟨L, hL⟩ W) (c : ℝ) :
    LipschitzWith ⟨L, hL⟩ (fun x ↦ max (W x - c) 0) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (max (W x - c) 0) (max (W y - c) 0)
        ≤ dist (W x - c) (W y - c) := by
          rw [Real.dist_eq, Real.dist_eq]; exact abs_max_sub_max_le_abs _ _ 0
      _ = dist (W x) (W y) := by simp [Real.dist_eq]
      _ ≤ L * dist x y := hW.dist_le_mul x y

/-- **Extended upper bound via Dobrushin's maximal coupling**: for equal-mass finite measures `μ`
and `ν` on an extended pseudometric space, `0 < p`, and any basepoint `x₀` with measurable distance
section, `W_p(μ, ν)^{max p 1} ≤ 2^{max p 1 - 1} ∫⁻ edist(x, x₀)^p d|μ - ν|(x)`. -/
theorem generalWassersteinEDist_rpow_max_one_le_lintegral_totalVariation
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {p : ℝ} (hp : 0 < p)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ univ = ν univ) (x₀ : X)
    (hx₀ : Measurable fun x : X ↦ edist x x₀) :
    generalWassersteinEDist p μ ν ^ max p 1 ≤
      ENNReal.ofReal (2 ^ (max p 1 - 1)) *
        ∫⁻ x, edist x x₀ ^ p ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  let μ' : Measure X := μ - (μ ⊓ ν)
  let ν' : Measure X := ν - (μ ⊓ ν)
  have hμ'_pos : μ' = (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart :=
    ProbabilityTheory.sub_inf_eq_toJordanDecomposition_posPart
  have hν'_neg : ν' = (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart :=
    ProbabilityTheory.sub_inf_left_eq_toJordanDecomposition_negPart
  have hM_eq : μ' univ = ν' univ := ProbabilityTheory.sub_inf_univ_eq hmass
  have hdiag_zero : ∫⁻ z, edist z.1 z.2 ^ p ∂(μ ⊓ ν).diagonalCoupling = 0 := by
    refine nonpos_iff_eq_zero.1 ?_
    rw [← (μ ⊓ ν).measurePreserving_diagonal.map_eq]
    exact (lintegral_map_le _ (measurable_id.prodMk measurable_id).aemeasurable).trans_eq
      (by simp [ENNReal.zero_rpow_of_pos hp])
  refine (generalWassersteinEDist_rpow_max_one_le_lintegral
    (ProbabilityTheory.isCoupling_dobrushinCoupling hmass)).trans ?_
  by_cases hM0 : μ' univ = 0
  · rw [ProbabilityTheory.dobrushinCoupling_of_sub_univ_eq_zero hM0, hdiag_zero]; exact bot_le
  · have hM_top : μ' univ ≠ ∞ := by rw [hμ'_pos]; exact measure_ne_top _ _
    have : IsFiniteMeasure μ' := ⟨hM_top.lt_top⟩
    have : IsFiniteMeasure ν' := ⟨hM_eq ▸ hM_top.lt_top⟩
    have hpt : ∀ z : X × X, edist z.1 z.2 ^ p ≤
        ENNReal.ofReal (2 ^ (max p 1 - 1)) * (edist z.1 x₀ ^ p + edist z.2 x₀ ^ p) := fun z ↦
      (ENNReal.rpow_le_rpow (by simpa [edist_comm z.2 x₀] using edist_triangle z.1 x₀ z.2)
        hp.le).trans (ennreal_rpow_add_le_two_rpow hp _ _)
    have hmeas_sum : Measurable (fun z : X × X ↦ edist z.1 x₀ ^ p + edist z.2 x₀ ^ p) :=
      ((hx₀.comp measurable_fst).pow_const p).add ((hx₀.comp measurable_snd).pow_const p)
    have hprod : ∫⁻ z, (edist z.1 x₀ ^ p + edist z.2 x₀ ^ p) ∂(μ'.prod ν') =
        μ' univ * ∫⁻ x, edist x x₀ ^ p ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation := by
      rw [lintegral_prod _ hmeas_sum.aemeasurable]
      simp_rw [lintegral_add_left measurable_const, lintegral_const]
      rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ (hx₀.pow_const p),
        lintegral_const, ← hM_eq, mul_comm (∫⁻ x, edist x x₀ ^ p ∂μ') (μ' univ),
        mul_comm (∫⁻ y, edist y x₀ ^ p ∂ν') (μ' univ), ← mul_add, ← lintegral_add_measure,
        hμ'_pos, hν'_neg, SignedMeasure.totalVariation]
    rw [ProbabilityTheory.dobrushinCoupling_def, lintegral_add_measure, hdiag_zero, zero_add,
      lintegral_smul_measure, smul_eq_mul]
    calc (μ' univ)⁻¹ * ∫⁻ z, edist z.1 z.2 ^ p ∂(μ'.prod ν')
        ≤ (μ' univ)⁻¹ * ∫⁻ z,
            ENNReal.ofReal (2 ^ (max p 1 - 1)) * (edist z.1 x₀ ^ p + edist z.2 x₀ ^ p)
              ∂(μ'.prod ν') := by gcongr with z; exact hpt z
      _ = (μ' univ)⁻¹ * (ENNReal.ofReal (2 ^ (max p 1 - 1)) *
            (μ' univ * ∫⁻ x, edist x x₀ ^ p
              ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation)) := by
          rw [lintegral_const_mul _ hmeas_sum, hprod]
      _ = ENNReal.ofReal (2 ^ (max p 1 - 1)) *
            ∫⁻ x, edist x x₀ ^ p ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation := by
          rw [mul_left_comm (μ' univ)⁻¹, ← mul_assoc (μ' univ)⁻¹,
            ENNReal.inv_mul_cancel hM0 hM_top, one_mul]

section MetricSpaceBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Real-valued upper bound on general $L^p$-Wasserstein distance**: for equal-mass finite
measures `μ, ν`, `0 < p`, and `x₀` with `dist · x₀ ^ p` integrable against `|μ - ν|`,
`W_p(μ, ν)^{max p 1} ≤ 2^{max p 1 - 1} ∫ dist(x, x₀)^p d|μ - ν|(x)`. -/
theorem generalWassersteinDist_rpow_max_one_le_integral_totalVariation
    {p : ℝ} (hp : 0 < p) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) (x₀ : X)
    (hint : Integrable (fun x : X ↦ dist x x₀ ^ p)
      (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation) :
    generalWassersteinDist p μ ν ^ max p 1 ≤
      2 ^ (max p 1 - 1) *
        ∫ x, dist x x₀ ^ p ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation := by
  have hle := generalWassersteinEDist_rpow_max_one_le_lintegral_totalVariation hp hmass x₀
    measurable_edist_left
  let τ := (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation
  have hlint : ∫⁻ x, edist x x₀ ^ p ∂τ = ENNReal.ofReal (∫ x, dist x x₀ ^ p ∂τ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p)]
    exact lintegral_congr fun x ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  rw [hlint, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)] at hle
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p))] at htr

/-- **Weighted $f$-variation control of general $L^p$-Wasserstein distance**: if `f : X → ℝ` is
measurable, nonnegative, integrable against `|μ - ν|`, and `dist x x₀ ^ p ≤ c * f x` (`c : ℝ`),
then `W_p(μ, ν)^{max p 1} ≤ 2^{max p 1 - 1} * c * fVariationDist f μ ν`. -/
theorem generalWassersteinDist_rpow_max_one_le_fVariationDist
    {p c : ℝ} (hp : 0 < p) {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hmass : μ univ = ν univ) (x₀ : X) {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hdom : ∀ x, dist x x₀ ^ p ≤ c * f x)
    (hint : Integrable f (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation) :
    generalWassersteinDist p μ ν ^ max p 1 ≤
      2 ^ (max p 1 - 1) * c * fVariationDist f μ ν := by
  have hd_int : Integrable (fun x : X ↦ dist x x₀ ^ p)
      (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
    (hint.const_mul c).mono'
      ((continuous_id.dist continuous_const).measurable.pow_const p).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg dist_nonneg p)]; exact hdom x)
  calc generalWassersteinDist p μ ν ^ max p 1
      ≤ 2 ^ (max p 1 - 1) *
          ∫ x, dist x x₀ ^ p ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
        generalWassersteinDist_rpow_max_one_le_integral_totalVariation hp hmass x₀ hd_int
    _ ≤ 2 ^ (max p 1 - 1) *
          ∫ x, c * f x ∂(μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
        mul_le_mul_of_nonneg_left (integral_mono hd_int (hint.const_mul c) hdom)
          (Real.rpow_nonneg zero_le_two _)
    _ = 2 ^ (max p 1 - 1) * c * fVariationDist f μ ν := by
        rw [integral_const_mul, fVariationDist_eq_integral hf hf0 hint, mul_assoc]

/-- Equal-mass finite measures with finite $p$-th moments have finite `generalWassersteinEDist p`.
-/
theorem generalWassersteinEDist_ne_top_of_hasFiniteMoment
    {p : ℝ} (hp : 0 < p) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    generalWassersteinEDist p μ ν ≠ ∞ := by
  obtain ⟨x₀, _⟩ := TauCeti.hasFiniteMoment_def.1 hμ
  have hfin (σ : Measure X) [IsFiniteMeasure σ]
      (hσ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) σ) : ∫⁻ x, edist x x₀ ^ p ∂σ ≠ ∞ := by
    simpa [ENNReal.toReal_ofReal hp.le, edist_comm] using
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (ENNReal.ofReal_pos.2 hp).ne'
        ENNReal.ofReal_ne_top x₀ σ).1 hσ
  have hpow : generalWassersteinEDist p μ ν ^ max p 1 ≠ ∞ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin μ hμ, hfin ν hν⟩)
          ((lintegral_mono' (totalVariation_toSignedMeasure_sub_le_add μ ν) le_rfl).trans_eq
            (lintegral_add_measure _ _ _))))
      (generalWassersteinEDist_rpow_max_one_le_lintegral_totalVariation hp hmass x₀
        measurable_edist_left)
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le (le_max_right p 1))] at hpow
  exact hpow rfl

/-- A nonnegative Lipschitz function has finite $p$-th moment against any finite measure with
finite $p$-th moment (`0 < p`). -/
theorem integrable_rpow_of_lipschitzWith_of_hasFiniteMoment
    {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) {φ : X → ℝ} (hφ : LipschitzWith ⟨L, hL⟩ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ φ x ^ p) μ := by
  obtain ⟨x₀, _⟩ := TauCeti.hasFiniteMoment_def.1 hμ
  have hdist_ne_top : ∫⁻ x, edist x x₀ ^ p ∂μ ≠ ∞ := by
    simpa [ENNReal.toReal_ofReal hp.le, edist_comm] using
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (ENNReal.ofReal_pos.2 hp).ne'
        ENNReal.ofReal_ne_top x₀ μ).1 hμ
  have hdist_int : Integrable (fun x : X ↦ dist x x₀ ^ p) μ := by
    refine ⟨((continuous_id.dist continuous_const).measurable.pow_const p).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p)]
    refine lt_top_iff_ne_top.2 ?_
    convert hdist_ne_top using 1
    exact lintegral_congr fun x ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  refine (((integrable_const (φ x₀ ^ p)).add (hdist_int.const_mul (L ^ p))).const_mul
    (2 ^ (max p 1 - 1))).mono' (hφ.continuous.measurable.pow_const p).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hφ0 x) p)]
  have hlip : φ x ≤ φ x₀ + L * dist x x₀ := by
    have h : |φ x - φ x₀| ≤ L * dist x x₀ := by
      have h0 := hφ.dist_le_mul x x₀; rwa [Real.dist_eq] at h0
    linarith [le_abs_self (φ x - φ x₀)]
  calc φ x ^ p
      ≤ (φ x₀ + L * dist x x₀) ^ p := Real.rpow_le_rpow (hφ0 x) hlip hp.le
    _ ≤ 2 ^ (max p 1 - 1) * (φ x₀ ^ p + (L * dist x x₀) ^ p) :=
        real_rpow_add_le_two_rpow hp (hφ0 x₀) (mul_nonneg hL dist_nonneg)
    _ = 2 ^ (max p 1 - 1) * (φ x₀ ^ p + L ^ p * dist x x₀ ^ p) := by
        rw [Real.mul_rpow hL dist_nonneg]

private lemma lintegral_rpow_le_add_coupling
    {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) {φ : X → ℝ} (hφ : LipschitzWith ⟨L, hL⟩ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    (∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂μ) ^ (1 / max p 1) ≤
      (∫⁻ y, ENNReal.ofReal (φ y) ^ p ∂ν) ^ (1 / max p 1) +
        ENNReal.ofReal (L ^ min p 1) * (∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / max p 1) := by
  have hφ_meas : Measurable φ := hφ.continuous.measurable
  have hfst : ∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂μ = ∫⁻ z, ENNReal.ofReal (φ z.1) ^ p ∂π := by
    rw [← hπ.fst_eq, Measure.fst, lintegral_map (hφ_meas.ennreal_ofReal.pow_const p) measurable_fst]
  have hsnd : ∫⁻ y, ENNReal.ofReal (φ y) ^ p ∂ν = ∫⁻ z, ENNReal.ofReal (φ z.2) ^ p ∂π := by
    rw [← hπ.snd_eq, Measure.snd, lintegral_map (hφ_meas.ennreal_ofReal.pow_const p) measurable_snd]
  have hlip_en : ∀ z : X × X,
      ENNReal.ofReal (φ z.1) ≤ ENNReal.ofReal (φ z.2) + ENNReal.ofReal |φ z.1 - φ z.2| :=
    fun z ↦ by
      rw [← ENNReal.ofReal_add (hφ0 z.2) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (φ z.1 - φ z.2)])
  have hdiff_le : ∀ z : X × X,
      ENNReal.ofReal |φ z.1 - φ z.2| ≤ ENNReal.ofReal L * edist z.1 z.2 := fun z ↦ by
    rw [edist_dist, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal (by have h0 := hφ.dist_le_mul z.1 z.2; rwa [Real.dist_eq] at h0)
  rw [hfst, hsnd]
  rcases le_total p 1 with hle | hge
  · have hm2p : Measurable (fun z : X × X ↦ ENNReal.ofReal (φ z.2) ^ p) :=
      (hφ_meas.comp measurable_snd).ennreal_ofReal.pow_const p
    rw [max_eq_right hle, min_eq_left hle, div_one, ENNReal.rpow_one, ENNReal.rpow_one,
      ENNReal.rpow_one, ← ENNReal.ofReal_rpow_of_nonneg hL hp.le]
    calc ∫⁻ z, ENNReal.ofReal (φ z.1) ^ p ∂π
        ≤ ∫⁻ z, (ENNReal.ofReal (φ z.2) ^ p +
            ENNReal.ofReal L ^ p * edist z.1 z.2 ^ p) ∂π := by
          refine lintegral_mono fun z ↦ ?_
          calc ENNReal.ofReal (φ z.1) ^ p
              ≤ (ENNReal.ofReal (φ z.2) + ENNReal.ofReal |φ z.1 - φ z.2|) ^ p :=
                ENNReal.rpow_le_rpow (hlip_en z) hp.le
            _ ≤ ENNReal.ofReal (φ z.2) ^ p + ENNReal.ofReal |φ z.1 - φ z.2| ^ p :=
                ENNReal.rpow_add_le_add_rpow _ _ hp.le hle
            _ ≤ ENNReal.ofReal (φ z.2) ^ p + (ENNReal.ofReal L * edist z.1 z.2) ^ p := by
                gcongr; exact hdiff_le z
            _ = ENNReal.ofReal (φ z.2) ^ p + ENNReal.ofReal L ^ p * edist z.1 z.2 ^ p := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = (∫⁻ z, ENNReal.ofReal (φ z.2) ^ p ∂π) +
            ENNReal.ofReal L ^ p * ∫⁻ z, edist z.1 z.2 ^ p ∂π := by
          rw [lintegral_add_left hm2p,
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
  · rw [max_eq_left hge, min_eq_right hge, Real.rpow_one]
    have hm2 : AEMeasurable (fun z : X × X ↦ ENNReal.ofReal (φ z.2)) π :=
      (hφ_meas.comp measurable_snd).ennreal_ofReal.aemeasurable
    have hmd : AEMeasurable (fun z : X × X ↦ ENNReal.ofReal |φ z.1 - φ z.2|) π :=
      (continuous_abs.measurable.comp
        ((hφ_meas.comp measurable_fst).sub (hφ_meas.comp measurable_snd))).ennreal_ofReal
        |>.aemeasurable
    calc (∫⁻ z, ENNReal.ofReal (φ z.1) ^ p ∂π) ^ (1 / p)
        ≤ (∫⁻ z, (ENNReal.ofReal (φ z.2) + ENNReal.ofReal |φ z.1 - φ z.2|) ^ p ∂π) ^ (1 / p) :=
          by gcongr with z; exact hlip_en z
      _ ≤ (∫⁻ z, ENNReal.ofReal (φ z.2) ^ p ∂π) ^ (1 / p) +
            (∫⁻ z, ENNReal.ofReal |φ z.1 - φ z.2| ^ p ∂π) ^ (1 / p) :=
          ENNReal.lintegral_Lp_add_le hm2 hmd hge
      _ ≤ (∫⁻ z, ENNReal.ofReal (φ z.2) ^ p ∂π) ^ (1 / p) +
            ENNReal.ofReal L * (∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p) := by
          gcongr
          calc (∫⁻ z, ENNReal.ofReal |φ z.1 - φ z.2| ^ p ∂π) ^ (1 / p)
              ≤ (∫⁻ z, (ENNReal.ofReal L ^ p * edist z.1 z.2 ^ p) ∂π) ^ (1 / p) := by
                refine ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ?_) (by positivity)
                rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
                exact ENNReal.rpow_le_rpow (hdiff_le z) hp.le
            _ = (ENNReal.ofReal L ^ p * ∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p) := by
                rw [lintegral_const_mul' _ _
                  (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
            _ = ENNReal.ofReal L * (∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- **Extended lower bound on general $L^p$-Wasserstein distance**: for equal-mass measures `μ, ν`,
`0 < p`, and nonnegative `L`-Lipschitz `φ`,
`(∫⁻ φ^p dμ)^{1 / max p 1} ≤ (∫⁻ φ^p dν)^{1 / max p 1} + L^{min p 1} * W_p(μ, ν)`. -/
theorem lintegral_rpow_le_add_generalWassersteinEDist
    {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) {φ : X → ℝ} (hφ : LipschitzWith ⟨L, hL⟩ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ ν : Measure X} (hmass : μ univ = ν univ) :
    (∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂μ) ^ (1 / max p 1) ≤
      (∫⁻ y, ENNReal.ofReal (φ y) ^ p ∂ν) ^ (1 / max p 1) +
        ENNReal.ofReal (L ^ min p 1) * generalWassersteinEDist p μ ν := by
  rcases hL.eq_or_lt with rfl | hLpos
  · have hconst : ∀ x y : X, φ x = φ y := fun x y ↦ by
      have h := hφ.dist_le_mul x y
      have h0 : dist (φ x) (φ y) ≤ 0 := h.trans_eq (zero_mul _)
      exact dist_le_zero.1 h0
    rcases isEmpty_or_nonempty X with hE | hne
    · simp [Measure.eq_zero_of_isEmpty μ, Measure.eq_zero_of_isEmpty ν]
    · obtain ⟨x₀⟩ := hne
      have heq : ∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂μ = ∫⁻ y, ENNReal.ofReal (φ y) ^ p ∂ν := by
        simp_rw [show ∀ x, φ x = φ x₀ from fun x ↦ hconst x x₀, lintegral_const, hmass]
      rw [heq]; exact le_self_add
  · set A := (∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂μ) ^ (1 / max p 1)
    set B := (∫⁻ y, ENNReal.ofReal (φ y) ^ p ∂ν) ^ (1 / max p 1)
    set c := ENNReal.ofReal (L ^ min p 1)
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hLpos _)).ne'
    have hmax_pos : 0 < max p 1 := zero_lt_one.trans_le (le_max_right p 1)
    have hcost : ((A - B) / c) ^ max p 1 ≤
        TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν := by
      refine TauCeti.le_transportCost fun π hπ ↦ ?_
      have hdiv : (A - B) / c ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / max p 1) := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact tsub_le_iff_left.2 (lintegral_rpow_le_add_coupling hp hLpos.le hφ hφ0 hπ)
      calc ((A - B) / c) ^ max p 1
          ≤ ((∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / max p 1)) ^ max p 1 :=
            ENNReal.rpow_le_rpow hdiv hmax_pos.le
        _ = ∫⁻ z, edist z.1 z.2 ^ p ∂π := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hmax_pos.ne', ENNReal.rpow_one]
    have hroot : (A - B) / c ≤ generalWassersteinEDist p μ ν := by
      calc (A - B) / c
          = (((A - B) / c) ^ max p 1) ^ (1 / max p 1) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hmax_pos.ne', ENNReal.rpow_one]
        _ ≤ generalWassersteinEDist p μ ν := ENNReal.rpow_le_rpow hcost (by positivity)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm] at hroot
    exact tsub_le_iff_left.1 hroot

/-- **Real-valued lower bound on general $L^p$-Wasserstein distance** (explicit finiteness form). -/
theorem abs_integral_rpow_sub_le_generalWassersteinDist_of_ne_top
    {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) {φ : X → ℝ} (hφ : LipschitzWith ⟨L, hL⟩ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ ν : Measure X} (hmass : μ univ = ν univ)
    (hμ : Integrable (fun x ↦ φ x ^ p) μ) (hν : Integrable (fun x ↦ φ x ^ p) ν)
    (hW : generalWassersteinEDist p μ ν ≠ ∞) :
    |(∫ x, φ x ^ p ∂μ) ^ (1 / max p 1) - (∫ x, φ x ^ p ∂ν) ^ (1 / max p 1)| ≤
      L ^ min p 1 * generalWassersteinDist p μ ν := by
  have hmax_pos : 0 < max p 1 := zero_lt_one.trans_le (le_max_right p 1)
  have hpow_eq (σ : Measure X) (hσ : Integrable (fun x ↦ φ x ^ p) σ) :
      (∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂σ) ^ (1 / max p 1) =
        ENNReal.ofReal ((∫ x, φ x ^ p ∂σ) ^ (1 / max p 1)) := by
    have hlint : ∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂σ = ENNReal.ofReal (∫ x, φ x ^ p ∂σ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hσ (.of_forall fun x ↦ Real.rpow_nonneg (hφ0 x) p)]
      exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_rpow_of_nonneg (hφ0 x) hp.le]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hφ0 x) p)
      (by positivity)]
  have hhalf (σ₁ σ₂ : Measure X) (hm : σ₁ univ = σ₂ univ)
      (h₁ : Integrable (fun x ↦ φ x ^ p) σ₁) (h₂ : Integrable (fun x ↦ φ x ^ p) σ₂)
      (hW' : generalWassersteinEDist p σ₁ σ₂ ≠ ∞) :
      (∫ x, φ x ^ p ∂σ₁) ^ (1 / max p 1) - (∫ x, φ x ^ p ∂σ₂) ^ (1 / max p 1) ≤
        L ^ min p 1 * generalWassersteinDist p σ₁ σ₂ := by
    have h := lintegral_rpow_le_add_generalWassersteinEDist hp hL hφ hφ0 hm
    rw [hpow_eq σ₁ h₁, hpow_eq σ₂ h₂] at h
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW'⟩) h
    have hn1 : 0 ≤ (∫ x, φ x ^ p ∂σ₁) ^ (1 / max p 1) :=
      Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hφ0 x) p) _
    have hn2 : 0 ≤ (∫ x, φ x ^ p ∂σ₂) ^ (1 / max p 1) :=
      Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hφ0 x) p) _
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW'),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hn1, ENNReal.toReal_ofReal hn2,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hL _), ← generalWassersteinDist_def] at htr
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hhalf μ ν hmass hμ hν hW, ?_⟩
  simpa [generalWassersteinDist_comm] using
    hhalf ν μ hmass.symm hν hμ (by rwa [generalWassersteinEDist_comm])

/-- **Real-valued lower bound on general $L^p$-Wasserstein distance** (finite-moment form): for
probability measures `μ, ν` with finite $p$-th moments (`0 < p`) and nonnegative `L`-Lipschitz `φ`,
`|(∫ φ^p dμ)^{1 / max p 1} - (∫ φ^p dν)^{1 / max p 1}| ≤ L^{min p 1} * W_p(μ, ν)`. -/
theorem abs_integral_rpow_sub_le_generalWassersteinDist
    {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) {φ : X → ℝ} (hφ : LipschitzWith ⟨L, hL⟩ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    |(∫ x, φ x ^ p ∂μ) ^ (1 / max p 1) - (∫ x, φ x ^ p ∂ν) ^ (1 / max p 1)| ≤
      L ^ min p 1 * generalWassersteinDist p μ ν :=
  abs_integral_rpow_sub_le_generalWassersteinDist_of_ne_top hp hL hφ hφ0 (by simp)
    (integrable_rpow_of_lipschitzWith_of_hasFiniteMoment hp hL hφ hφ0 hμ)
    (integrable_rpow_of_lipschitzWith_of_hasFiniteMoment hp hL hφ hφ0 hν)
    (generalWassersteinEDist_ne_top_of_hasFiniteMoment hp (by simp) hμ hν)

/-! ### 4. Abstract lower bound on $L^p$-Wasserstein convergence -/

/-- **Direct abstract lower bound on `generalWassersteinDist p μ ν ^ max p 1`**: given `[1, ∞)`-
valued `L`-Lipschitz `W`, continuous strictly increasing `g` on `[1, ∞)` with `0 ≤ g 1`,
`g r = s` (`1 ≤ r, s`), `2^{max p 1} * v ≤ s * a`, tail lower bound on `ν`, and Lyapunov bound
`∫ W^p (g ∘ (2W)) dμ ≤ v`, we get `a / (2^{max p 1} * L^p) ≤ W_p(μ, ν)^{max p 1}`. -/
theorem generalWassersteinDist_rpow_max_one_ge_of_mul_ge
    {p L v s r a : ℝ} (hp : 0 < p) (hL : 0 < L) (hs : 1 ≤ s) (hr : 1 ≤ r) (ha : 0 < a)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    {W : X → ℝ} (hW1 : ∀ x, 1 ≤ W x) (hWLip : LipschitzWith ⟨L, hL.le⟩ W)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 1)) (hg_mono : StrictMonoOn g (Ici 1))
    (hg1 : 0 ≤ g 1) (hgr : g r = s)
    (hν_tail : a ≤ ∫ x in {x : X | s ≤ g (W x)}, (W x / 2) ^ p ∂ν)
    (hH_int : Integrable (fun x ↦ W x ^ p * g (2 * W x)) μ)
    (hμ_growth : ∫ x, W x ^ p * g (2 * W x) ∂μ ≤ v)
    (hbal : 2 ^ max p 1 * v ≤ s * a) :
    a / (2 ^ max p 1 * L ^ p) ≤ generalWassersteinDist p μ ν ^ max p 1 := by
  let q : ℝ := max p 1
  have hq0 : 0 < q := zero_lt_one.trans_le (le_max_right p 1)
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let f : X → ℝ := fun x ↦ max (W x - r / 2) 0
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ le_max_right _ _
  have hfLip : LipschitzWith ⟨L, hL.le⟩ f := lipschitzWith_max_sub_zero hL.le hWLip (r / 2)
  have hf_int_ν := integrable_rpow_of_lipschitzWith_of_hasFiniteMoment hp hL.le hfLip hf0 hν
  have hf_int_μ := integrable_rpow_of_lipschitzWith_of_hasFiniteMoment hp hL.le hfLip hf0 hμ
  have hA_meas : MeasurableSet {x : X | s ≤ g (W x)} :=
    (isClosed_le continuous_const (hg_cont.comp_continuous hWLip.continuous hW1)).measurableSet
  have hW2_int_ν : Integrable (fun x ↦ (W x / 2) ^ p) ν := by
    have hW_int := integrable_rpow_of_lipschitzWith_of_hasFiniteMoment hp hL.le hWLip
      (fun x ↦ zero_le_one.trans (hW1 x)) hν
    have hhalf : (0 : ℝ) ≤ 2⁻¹ := by positivity
    simpa [div_eq_mul_inv, Real.mul_rpow (zero_le_one.trans (hW1 _)) hhalf]
      using hW_int.mul_const ((2 : ℝ)⁻¹ ^ p)
  have hν_lower : a ≤ ∫ x, f x ^ p ∂ν := by
    calc a
        ≤ ∫ x in {x : X | s ≤ g (W x)}, (W x / 2) ^ p ∂ν := hν_tail
      _ ≤ ∫ x in {x : X | s ≤ g (W x)}, f x ^ p ∂ν := by
          refine setIntegral_mono_on hW2_int_ν.integrableOn hf_int_ν.integrableOn hA_meas
            fun x hx ↦ ?_
          have hrW : r ≤ W x := by
            by_contra hlt; push Not at hlt
            exact (not_lt_of_ge hx) (hgr ▸ hg_mono (hW1 x) hr hlt)
          exact Real.rpow_le_rpow (by linarith [hW1 x])
            (le_trans (by linarith) (le_max_left (W x - r / 2) 0)) hp.le
      _ ≤ ∫ x, f x ^ p ∂ν :=
          setIntegral_le_integral hf_int_ν (.of_forall fun x ↦ Real.rpow_nonneg (hf0 x) p)
  have hμ_upper : ∫ x, f x ^ p ∂μ ≤ v / s := by
    have hpt : ∀ x, f x ^ p ≤ (1 / s) * (W x ^ p * g (2 * W x)) := fun x ↦ by
      have hWx : 0 ≤ W x := zero_le_one.trans (hW1 x)
      have h2W1 : 1 ≤ 2 * W x := by linarith [hW1 x]
      by_cases hx : r / 2 ≤ W x
      · have hgs : s ≤ g (2 * W x) := hgr ▸ hg_mono.monotoneOn hr h2W1 (by linarith)
        calc f x ^ p
            ≤ W x ^ p := Real.rpow_le_rpow (hf0 x) (max_le (by linarith) hWx) hp.le
          _ = (1 / s) * (W x ^ p * s) := by field_simp
          _ ≤ (1 / s) * (W x ^ p * g (2 * W x)) := by gcongr
      · push Not at hx
        rw [show f x = 0 from max_eq_right (by linarith), Real.zero_rpow hp.ne']
        exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hWx p)
          (hg1.trans (hg_mono.monotoneOn le_rfl h2W1 h2W1)))
    calc ∫ x, f x ^ p ∂μ
        ≤ ∫ x, (1 / s) * (W x ^ p * g (2 * W x)) ∂μ :=
          integral_mono hf_int_μ (hH_int.const_mul (1 / s)) hpt
      _ = (1 / s) * ∫ x, W x ^ p * g (2 * W x) ∂μ := integral_const_mul _ _
      _ ≤ (1 / s) * v := by gcongr
      _ = v / s := by ring
  have hvs_le : v / s ≤ a / 2 ^ q := by
    rw [div_le_div_iff₀ hs0 (Real.rpow_pos_of_pos two_pos q)]; linarith
  have hdiff : a ^ (1 / q) / 2 ≤ L ^ min p 1 * generalWassersteinDist p μ ν := by
    have h2q : (a / 2 ^ q) ^ (1 / q) = a ^ (1 / q) / 2 := by
      rw [Real.div_rpow ha.le (Real.rpow_nonneg zero_le_two q), ← Real.rpow_mul zero_le_two,
        mul_one_div_cancel hq0.ne', Real.rpow_one]
    have h1 := Real.rpow_le_rpow ha.le hν_lower (by positivity : (0 : ℝ) ≤ 1 / q)
    have h2 : (∫ x, f x ^ p ∂μ) ^ (1 / q) ≤ a ^ (1 / q) / 2 :=
      h2q ▸ Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hf0 x) p)
        (hμ_upper.trans hvs_le) (by positivity)
    have hlow := abs_integral_rpow_sub_le_generalWassersteinDist hp hL.le hfLip hf0 hν hμ
    rw [generalWassersteinDist_comm] at hlow
    linarith [(le_abs_self _).trans hlow]
  have hW_nonneg : 0 ≤ generalWassersteinDist p μ ν := ENNReal.toReal_nonneg
  have hpow := Real.rpow_le_rpow (by positivity) hdiff hq0.le
  rw [Real.div_rpow (Real.rpow_nonneg ha.le _) zero_le_two, ← Real.rpow_mul ha.le,
    one_div_mul_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hL.le _) hW_nonneg,
    ← Real.rpow_mul hL.le, min_one_mul_max_one p] at hpow
  rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos two_pos q) (Real.rpow_pos_of_pos hL p))]
  calc a = a / 2 ^ q * 2 ^ q := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos two_pos q).ne').symm
    _ ≤ L ^ p * generalWassersteinDist p μ ν ^ q * 2 ^ q := by gcongr
    _ = generalWassersteinDist p μ ν ^ q * (2 ^ q * L ^ p) := by ring

/-- **Abstract lower bound on $L^p$-Wasserstein convergence** (existence, uniqueness, and lower
bound): under continuous strictly increasing `g : [1, ∞) → [1, ∞)` with `g 1 = 1` and `g → ∞`,
continuous `a_g : [1, ∞) → (0, 1]` with `ρ ↦ ρ * a_g ρ` strictly increasing and diverging to `∞`,
tail lower bound on `ν`, and growth bound `∫ W^p (g ∘ (2W)) dμ ≤ v` (`1 ≤ v`), there is a unique
`s ≥ 1` with `s * a_g s = 2^{max p 1} * v` and `a_g s / (2^{max p 1} * L^p) ≤ W_p(μ, ν)^{max p 1}`.
-/
theorem existsUnique_generalWassersteinDist_rpow_max_one_ge
    {p L v : ℝ} (hp : 0 < p) (hL : 0 < L) (hv : 1 ≤ v)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    {W : X → ℝ} (hW1 : ∀ x, 1 ≤ W x) (hWLip : LipschitzWith ⟨L, hL.le⟩ W)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 1)) (hg_mono : StrictMonoOn g (Ici 1))
    (hg1 : g 1 = 1) (hg_top : Tendsto g atTop atTop)
    {a_g : ℝ → ℝ} (ha_cont : ContinuousOn a_g (Ici 1))
    (ha_pos : ∀ ρ ∈ Ici (1 : ℝ), 0 < a_g ρ) (ha_le : ∀ ρ ∈ Ici (1 : ℝ), a_g ρ ≤ 1)
    (hA_mono : StrictMonoOn (fun ρ ↦ ρ * a_g ρ) (Ici 1))
    (hA_top : Tendsto (fun ρ ↦ ρ * a_g ρ) atTop atTop)
    (hν_tail : ∀ ρ ∈ Ici (1 : ℝ), a_g ρ ≤ ∫ x in {x : X | ρ ≤ g (W x)}, (W x / 2) ^ p ∂ν)
    (hH_int : Integrable (fun x ↦ W x ^ p * g (2 * W x)) μ)
    (hμ_growth : ∫ x, W x ^ p * g (2 * W x) ∂μ ≤ v) :
    ∃! s ∈ Ici (1 : ℝ), s * a_g s = 2 ^ max p 1 * v ∧
      a_g s / (2 ^ max p 1 * L ^ p) ≤ generalWassersteinDist p μ ν ^ max p 1 := by
  let A : ℝ → ℝ := fun ρ ↦ ρ * a_g ρ
  have hA1_le : A 1 ≤ 2 ^ max p 1 * v := by
    have h2 : (2 : ℝ) ≤ 2 ^ max p 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right p 1)
    have : A 1 = a_g 1 := one_mul _
    nlinarith [ha_le 1 le_rfl]
  obtain ⟨R, hRA, hR1⟩ :=
    ((tendsto_atTop.1 hA_top (2 ^ max p 1 * v)).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hR1
    ((continuousOn_id.mul ha_cont).mono Icc_subset_Ici_self) ⟨hA1_le, hRA⟩
  obtain ⟨R', hR'g, hR'1⟩ := ((tendsto_atTop.1 hg_top s).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨r, hr_mem, hgr⟩ := intermediate_value_Icc hR'1
    (hg_cont.mono Icc_subset_Ici_self) ⟨hg1.le.trans hs_mem.1, hR'g⟩
  refine ⟨s, ⟨hs_mem.1, hs_eq,
    generalWassersteinDist_rpow_max_one_ge_of_mul_ge hp hL hs_mem.1 hr_mem.1 (ha_pos s hs_mem.1)
      hμ hν hW1 hWLip hg_cont hg_mono (zero_le_one.trans_eq hg1.symm) hgr (hν_tail s hs_mem.1)
      hH_int hμ_growth hs_eq.ge⟩, ?_⟩
  rintro s' ⟨hs'1, hs'_eq, -⟩
  exact hA_mono.injOn hs'1 hs_mem.1 (hs'_eq.trans hs_eq.symm)

/-! ### 5. Total-variation to $f_p$-variation interpolation and exponential decay upgrades -/

/-- **Single-pair interpolation between total variation and polynomial $f_p$-variation**: for
finite measures `μ, ν`, exponents `0 ≤ p < p̃`, cutoff `R ≥ 1`, and finite `p̃`-th moments,
`fVariationDist (1 + dist · x₀ ^ p) μ ν ≤ 2 R^p tvDist μ ν + 2 R^{p-p̃} (∫ f_{p̃} dμ + ∫ f_{p̃} dν)`
holds. -/
theorem fVariationDist_one_add_dist_rpow_le
    {p p' R : ℝ} (hp : 0 ≤ p) (hpp' : p < p') (hR : 1 ≤ R) (x₀ : X)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun y : X ↦ dist y x₀ ^ p') μ)
    (hν : Integrable (fun y : X ↦ dist y x₀ ^ p') ν) :
    fVariationDist (fun y ↦ 1 + dist y x₀ ^ p) μ ν ≤
      2 * R ^ p * tvDist μ ν +
        2 * R ^ (p - p') *
          ((∫ y, (1 + dist y x₀ ^ p') ∂μ) + ∫ y, (1 + dist y x₀ ^ p') ∂ν) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let fp : X → ℝ := fun y ↦ 1 + dist y x₀ ^ p
  let fp' : X → ℝ := fun y ↦ 1 + dist y x₀ ^ p'
  let τ : Measure X := (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation
  have hfp_meas : Measurable fp :=
    measurable_const.add ((continuous_id.dist continuous_const).measurable.pow_const p)
  have hfp_nonneg : ∀ y, 0 ≤ fp y := fun _ ↦ add_nonneg zero_le_one (Real.rpow_nonneg dist_nonneg p)
  have hfp'_nonneg : ∀ y, 0 ≤ fp' y := fun _ ↦
    add_nonneg zero_le_one (Real.rpow_nonneg dist_nonneg p')
  have hfp'_μ : Integrable fp' μ := (integrable_const 1).add hμ
  have hfp'_ν : Integrable fp' ν := (integrable_const 1).add hν
  have hfp'_τ : Integrable fp' τ :=
    integrable_totalVariation_toSignedMeasure_sub_of_integrable hfp'_μ hfp'_ν
  have hfp_τ : Integrable fp τ :=
    (hfp'_τ.const_mul 2).mono' hfp_meas.aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfp_nonneg y)]
      have hnonneg : 0 ≤ dist y x₀ ^ p' := Real.rpow_nonneg dist_nonneg p'
      rcases le_total (dist y x₀) 1 with h1 | h1
      · linarith [Real.rpow_le_one dist_nonneg h1 hp]
      · linarith [Real.rpow_le_rpow_of_exponent_le h1 hpp'.le])
  let B : Set X := {y : X | dist y x₀ ≤ R}
  have hB : MeasurableSet B :=
    (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet
  have hB_bound : ∫ y in B, fp y ∂τ ≤ 2 * R ^ p * tvDist μ ν := by
    have h1Rp : 1 ≤ R ^ p := Real.one_le_rpow hR hp
    calc ∫ y in B, fp y ∂τ
        ≤ ∫ _ in B, (2 * R ^ p) ∂τ :=
          setIntegral_mono_on hfp_τ.integrableOn (integrableOn_const (by simp)) hB fun y hy ↦ by
            linarith [Real.rpow_le_rpow dist_nonneg hy hp]
      _ = τ.real B * (2 * R ^ p) := setIntegral_const _
      _ ≤ τ.real univ * (2 * R ^ p) :=
          mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ B) (measure_ne_top τ univ))
            (by positivity)
      _ = 2 * R ^ p * tvDist μ ν := by
          rw [mul_comm, tvDist, ← efVariationDist_const_one_eq_etvDist,
            efVariationDist_eq_lintegral measurable_const (fun _ ↦ zero_le_one),
            ENNReal.ofReal_one, lintegral_const, one_mul, measureReal_def]
  have hBc_bound : ∫ y in Bᶜ, fp y ∂τ ≤
      2 * R ^ (p - p') * ((∫ y, fp' y ∂μ) + ∫ y, fp' y ∂ν) := by
    have hpt : ∀ y ∈ Bᶜ, fp y ≤ 2 * R ^ (p - p') * fp' y := fun y hy ↦ by
      have hgt : R < dist y x₀ := lt_of_not_ge hy
      have hd1 : 1 ≤ dist y x₀ := hR.trans hgt.le
      have hd0 : 0 < dist y x₀ := zero_lt_one.trans_le hd1
      have h1_le : 1 ≤ dist y x₀ ^ p := Real.one_le_rpow hd1 hp
      have hdp : dist y x₀ ^ p ≤ R ^ (p - p') * dist y x₀ ^ p' := by
        rw [show dist y x₀ ^ p = dist y x₀ ^ (p - p') * dist y x₀ ^ p' by
          rw [← Real.rpow_add hd0, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hR0 hgt.le (sub_nonpos.2 hpp'.le))
          (Real.rpow_nonneg hd0.le p')
      have hdp' : dist y x₀ ^ p ≤ R ^ (p - p') * fp' y :=
        hdp.trans (mul_le_mul_of_nonneg_left (by dsimp only [fp']; linarith) (by positivity))
      dsimp only [fp]; linarith
    have hc_nonneg : 0 ≤ 2 * R ^ (p - p') := by positivity
    calc ∫ y in Bᶜ, fp y ∂τ
        ≤ ∫ y in Bᶜ, (2 * R ^ (p - p') * fp' y) ∂τ :=
          setIntegral_mono_on hfp_τ.integrableOn (hfp'_τ.const_mul _).integrableOn hB.compl hpt
      _ = 2 * R ^ (p - p') * ∫ y in Bᶜ, fp' y ∂τ := integral_const_mul _ _
      _ ≤ 2 * R ^ (p - p') * ∫ y, fp' y ∂τ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hfp'_τ (.of_forall hfp'_nonneg)) hc_nonneg
      _ ≤ 2 * R ^ (p - p') * ∫ y, fp' y ∂(μ + ν) :=
          mul_le_mul_of_nonneg_left
            (integral_mono_measure (totalVariation_toSignedMeasure_sub_le_add μ ν)
              (.of_forall hfp'_nonneg) (hfp'_μ.add_measure hfp'_ν)) hc_nonneg
      _ = 2 * R ^ (p - p') * ((∫ y, fp' y ∂μ) + ∫ y, fp' y ∂ν) := by
          rw [integral_add_measure hfp'_μ hfp'_ν]
  rw [fVariationDist_eq_integral hfp_meas hfp_nonneg hfp_τ, ← integral_add_compl hB hfp_τ]
  exact add_le_add hB_bound hBc_bound

/-- **Single-curve exponential decay upgrade**: if `tvDist (μ t) ν ≤ C exp(-c t)` for all `t ≥ 1`
and `∫ (1 + dist · x₀ ^ p̃) d(μ t) + ∫ (1 + dist · x₀ ^ p̃) dν ≤ M` (`0 ≤ p < p̃`), then
`fVariationDist (1 + dist · x₀ ^ p) (μ t) ν ≤ 4 max(C, M) exp(-c (1 - p / p̃) t)` for `t ≥ 1`. -/
theorem fVariationDist_exp_decay_of_tvDist_exp_decay
    {p p' c C M : ℝ} (hp : 0 ≤ p) (hpp' : p < p') (hc : 0 < c) (x₀ : X)
    {μ : ℝ → Measure X} {ν : Measure X} [∀ t, IsFiniteMeasure (μ t)] [IsFiniteMeasure ν]
    (htv : ∀ t ≥ 1, tvDist (μ t) ν ≤ C * Real.exp (-c * t))
    (hμ_int : ∀ t ≥ 1, Integrable (fun y : X ↦ dist y x₀ ^ p') (μ t))
    (hν_int : Integrable (fun y : X ↦ dist y x₀ ^ p') ν)
    (hmom : ∀ t ≥ 1, (∫ y, (1 + dist y x₀ ^ p') ∂μ t) + ∫ y, (1 + dist y x₀ ^ p') ∂ν ≤ M) :
    ∀ t ≥ 1, fVariationDist (fun y ↦ 1 + dist y x₀ ^ p) (μ t) ν ≤
      (4 * max C M) * Real.exp (-(c * (1 - p / p')) * t) := by
  intro t ht
  have hp'0 : 0 < p' := lt_of_le_of_lt hp hpp'
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let R : ℝ := Real.exp (c * t / p')
  have hRp_exp : R ^ p * Real.exp (-c * t) = Real.exp (-(c * (1 - p / p')) * t) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; field_simp; ring
  have hRdiff_exp : R ^ (p - p') = Real.exp (-(c * (1 - p / p')) * t) := by
    rw [← Real.exp_mul]; congr 1; field_simp; ring
  calc fVariationDist (fun y ↦ 1 + dist y x₀ ^ p) (μ t) ν
      ≤ 2 * R ^ p * tvDist (μ t) ν +
          2 * R ^ (p - p') *
            ((∫ y, (1 + dist y x₀ ^ p') ∂μ t) + ∫ y, (1 + dist y x₀ ^ p') ∂ν) :=
        fVariationDist_one_add_dist_rpow_le hp hpp' (Real.one_le_exp (by positivity)) x₀
          (hμ_int t ht) hν_int
    _ ≤ 2 * R ^ p * (C * Real.exp (-c * t)) + 2 * R ^ (p - p') * M := by
        gcongr
        · exact htv t ht
        · exact hmom t ht
    _ = (2 * C + 2 * M) * Real.exp (-(c * (1 - p / p')) * t) := by
        calc 2 * R ^ p * (C * Real.exp (-c * t)) + 2 * R ^ (p - p') * M
            = 2 * C * (R ^ p * Real.exp (-c * t)) + 2 * M * R ^ (p - p') := by ring
          _ = (2 * C + 2 * M) * Real.exp (-(c * (1 - p / p')) * t) := by
              rw [hRp_exp, hRdiff_exp]; ring
    _ ≤ (4 * max C M) * Real.exp (-(c * (1 - p / p')) * t) := by
        gcongr; linarith [le_max_left C M, le_max_right C M]

private lemma exists_interp_exponent {p pstar c c' : ℝ} (hp : 0 ≤ p) (hppstar : p < pstar)
    (hc : 0 < c) (hc'0 : 0 < c') (hc'lt : c' < c * (1 - p / pstar)) :
    ∃ p' ∈ Ioo p pstar, c' ≤ c * (1 - p / p') := by
  rcases hp.eq_or_lt with rfl | hp0
  · exact ⟨pstar / 2, ⟨half_pos hppstar, half_lt_self hppstar⟩, by simpa using hc'lt.le⟩
  · have hratio : p / pstar < 1 - c' / c := by
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
      exact (div_lt_iff₀ hc).2 (by linarith)
    have hdenom_pos : 0 < 1 - c' / c := lt_trans (div_pos hp0 (hp0.trans hppstar)) hratio
    have hdenom_lt : 1 - c' / c < 1 := by linarith [div_pos hc'0 hc]
    refine ⟨p / (1 - c' / c), ⟨(lt_div_iff₀ hdenom_pos).2 (by nlinarith),
      (div_lt_iff₀ hdenom_pos).2 (by linarith [(div_lt_iff₀ (hp0.trans hppstar)).1 hratio])⟩, ?_⟩
    exact (show c * (1 - p / (p / (1 - c' / c))) = c' by
      rw [div_div_cancel₀ hp0.ne']; field_simp; ring).ge

/-- **Pointwise-in-`x` exponential decay upgrade from total variation to $f_p$-variation**: for
every `p ∈ [0, p⋆)` and target rate `c̃ ∈ (0, c (1 - p / p⋆))`, exponential TV convergence plus
time-uniform higher moments up to `p⋆` yields exponential `f_p`-variation decay at rate `c̃`. -/
theorem exists_fVariationDist_exp_decay_of_tvDist_exp_decay
    {ι : Type*} {p pstar c c' : ℝ} (hp : 0 ≤ p) (hppstar : p < pstar) (hc : 0 < c)
    (hc'0 : 0 < c') (hc'lt : c' < c * (1 - p / pstar)) (x₀ : X)
    {P : ι → ℝ → Measure X} {ν : Measure X}
    [∀ x t, IsProbabilityMeasure (P x t)] [IsProbabilityMeasure ν]
    {C : ι → ℝ} (hC : ∀ x, 0 < C x)
    (htv : ∀ x, ∀ t ≥ 1, tvDist (P x t) ν ≤ C x * Real.exp (-c * t))
    (hν : ∀ q ∈ Ioo p pstar, Integrable (fun y : X ↦ dist y x₀ ^ q) ν)
    (hP : ∀ q ∈ Ioo p pstar, ∀ x,
      (∀ t ≥ 1, Integrable (fun y : X ↦ dist y x₀ ^ q) (P x t)) ∧
        ∃ M, ∀ t ≥ 1, ∫ y, dist y x₀ ^ q ∂P x t ≤ M) :
    ∃ C' : ι → ℝ, (∀ x, 0 < C' x) ∧
      ∀ x, ∀ t ≥ 1, fVariationDist (fun y ↦ 1 + dist y x₀ ^ p) (P x t) ν ≤
        C' x * Real.exp (-c' * t) := by
  obtain ⟨p', hp'mem, hc'le⟩ := exists_interp_exponent hp hppstar hc hc'0 hc'lt
  choose hPint hM using hP p' hp'mem
  choose M hMspec using hM
  refine ⟨fun x ↦ 4 * max (C x) (2 + M x + ∫ y, dist y x₀ ^ p' ∂ν),
    fun x ↦ mul_pos (by norm_num) (lt_of_lt_of_le (hC x) (le_max_left _ _)), fun x t ht ↦ ?_⟩
  have hmom : ∀ s ≥ 1,
      (∫ y, (1 + dist y x₀ ^ p') ∂P x s) + ∫ y, (1 + dist y x₀ ^ p') ∂ν ≤
        2 + M x + ∫ y, dist y x₀ ^ p' ∂ν := fun s hs ↦ by
    rw [integral_add (integrable_const 1) (hPint x s hs),
      integral_add (integrable_const 1) (hν p' hp'mem)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [hMspec x s hs]
  refine (fVariationDist_exp_decay_of_tvDist_exp_decay hp hp'mem.1 hc x₀
    (htv x) (hPint x) (hν p' hp'mem) hmom t ht).trans ?_
  have hC'pos : 0 ≤ 4 * max (C x) (2 + M x + ∫ y, dist y x₀ ^ p' ∂ν) :=
    le_of_lt (mul_pos (by norm_num) (lt_of_lt_of_le (hC x) (le_max_left _ _)))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC'pos

/-- **Uniform-in-`x` exponential decay upgrade from total variation to $f_p$-variation**: under a
uniform TV constant `C > 0` and space-time-uniform moments up to `p⋆`, exponential `f_p`-variation
decay holds uniformly in `x` at every rate `c̃ ∈ (0, c (1 - p / p⋆))`. -/
theorem exists_uniform_fVariationDist_exp_decay_of_tvDist_exp_decay
    {ι : Type*} {p pstar c c' C : ℝ} (hp : 0 ≤ p) (hppstar : p < pstar) (hc : 0 < c)
    (hc'0 : 0 < c') (hc'lt : c' < c * (1 - p / pstar)) (hC : 0 < C) (x₀ : X)
    {P : ι → ℝ → Measure X} {ν : Measure X}
    [∀ x t, IsProbabilityMeasure (P x t)] [IsProbabilityMeasure ν]
    (htv : ∀ x, ∀ t ≥ 1, tvDist (P x t) ν ≤ C * Real.exp (-c * t))
    (hν : ∀ q ∈ Ioo p pstar, Integrable (fun y : X ↦ dist y x₀ ^ q) ν)
    (hP : ∀ q ∈ Ioo p pstar,
      (∀ x, ∀ t ≥ 1, Integrable (fun y : X ↦ dist y x₀ ^ q) (P x t)) ∧
        ∃ M, ∀ x, ∀ t ≥ 1, ∫ y, dist y x₀ ^ q ∂P x t ≤ M) :
    ∃ C' > 0, ∀ x, ∀ t ≥ 1, fVariationDist (fun y ↦ 1 + dist y x₀ ^ p) (P x t) ν ≤
      C' * Real.exp (-c' * t) := by
  obtain ⟨p', hp'mem, hc'le⟩ := exists_interp_exponent hp hppstar hc hc'0 hc'lt
  obtain ⟨hPint, M, hMspec⟩ := hP p' hp'mem
  let C' : ℝ := 4 * max C (2 + M + ∫ y, dist y x₀ ^ p' ∂ν)
  have hC'pos : 0 < C' := mul_pos (by norm_num) (lt_of_lt_of_le hC (le_max_left _ _))
  refine ⟨C', hC'pos, fun x t ht ↦ ?_⟩
  have hmom : ∀ s ≥ 1,
      (∫ y, (1 + dist y x₀ ^ p') ∂P x s) + ∫ y, (1 + dist y x₀ ^ p') ∂ν ≤
        2 + M + ∫ y, dist y x₀ ^ p' ∂ν := fun s hs ↦ by
    rw [integral_add (integrable_const 1) (hPint x s hs),
      integral_add (integrable_const 1) (hν p' hp'mem)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [hMspec x s hs]
  refine (fVariationDist_exp_decay_of_tvDist_exp_decay hp hp'mem.1 hc x₀
    (htv x) (hPint x) (hν p' hp'mem) hmom t ht).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC'pos.le

end MetricSpaceBounds

end TwoSidedBounds

/-! ### 6. Calibration and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Calibration witness: at weight `1`, `fVariationDist` of `δ₀` and `δ₁` on `ℝ` equals
`tvDist = 2`. -/
theorem fVariationDist_const_one_dirac_zero_one :
    fVariationDist (fun _ : ℝ ↦ 1) (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 2 ∧
      fVariationDist (fun _ : ℝ ↦ 1) (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) =
        tvDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) := by
  have htv : tvDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 2 := by
    rw [tvDist_dirac_left]
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [fVariationDist_const_one_eq_tvDist]
  exact ⟨htv, rfl⟩

/-- Sub-linear exponent calibration witness: `generalWassersteinDist (1/2) δ₀ δ₄ = 2`. -/
theorem generalWassersteinDist_half_dirac_zero_four :
    generalWassersteinDist (1 / 2 : ℝ) (Measure.dirac (0 : ℝ)) (Measure.dirac (4 : ℝ)) = 2 := by
  rw [generalWassersteinDist_dirac_dirac (by norm_num : (0 : ℝ) < 1 / 2),
    min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul zero_le_two]
  norm_num

/-- Super-linear exponent calibration witness: `generalWassersteinDist 2 δ₀ δ₃ = 3`. -/
theorem generalWassersteinDist_two_dirac_zero_three :
    generalWassersteinDist (2 : ℝ) (Measure.dirac (0 : ℝ)) (Measure.dirac (3 : ℝ)) = 3 := by
  rw [generalWassersteinDist_dirac_dirac (by norm_num : (0 : ℝ) < 2),
    min_eq_right (by norm_num : (1 : ℝ) ≤ 2), Real.rpow_one, Real.dist_eq]
  norm_num

private lemma totalVariation_dirac_sub_dirac_of_ne {a b : ℝ} (hab : a ≠ b) :
    ((Measure.dirac a).toSignedMeasure - (Measure.dirac b).toSignedMeasure).totalVariation =
      Measure.dirac a + Measure.dirac b := by
  have hms : Measure.MutuallySingular (Measure.dirac a) (Measure.dirac b) :=
    ⟨{b}, measurableSet_singleton b,
      by simp [Measure.dirac_apply' _ (measurableSet_singleton b), hab],
      by simp [Measure.dirac_apply' _ (measurableSet_singleton b).compl]⟩
  let j : JordanDecomposition ℝ := ⟨Measure.dirac a, Measure.dirac b, hms⟩
  have hj :
      ((Measure.dirac a).toSignedMeasure - (Measure.dirac b).toSignedMeasure).toJordanDecomposition
        = j := SignedMeasure.toJordanDecomposition_eq rfl
  rw [SignedMeasure.totalVariation, hj]

/-- **Sharpness of `2 ^ (max p 1 - 1)` for all `1 ≤ p`**: at `μ = δ₁`, `ν = δ_{-1}`, `x₀ = 0` on
`ℝ`, both sides of `generalWassersteinDist_rpow_max_one_le_integral_totalVariation` equal `2 ^ p`.
-/
theorem generalWassersteinDist_rpow_max_one_eq_sharp_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    generalWassersteinDist p (Measure.dirac (1 : ℝ)) (Measure.dirac (-1 : ℝ)) ^ max p 1 =
      2 ^ (max p 1 - 1) *
        ∫ x, dist x (0 : ℝ) ^ p
          ∂((Measure.dirac (1 : ℝ)).toSignedMeasure -
            (Measure.dirac (-1 : ℝ)).toSignedMeasure).totalVariation ∧
      generalWassersteinDist p (Measure.dirac (1 : ℝ)) (Measure.dirac (-1 : ℝ)) ^ max p 1 =
        2 ^ p := by
  have hlhs : generalWassersteinDist p (Measure.dirac (1 : ℝ)) (Measure.dirac (-1 : ℝ)) ^ max p 1 =
      2 ^ p := by
    rw [generalWassersteinDist_dirac_dirac (zero_lt_one.trans_le hp),
      show dist (1 : ℝ) (-1 : ℝ) = 2 by rw [Real.dist_eq]; norm_num,
      ← Real.rpow_mul zero_le_two, min_one_mul_max_one]
  have hint : ∫ x, dist x (0 : ℝ) ^ p
      ∂((Measure.dirac (1 : ℝ)).toSignedMeasure -
        (Measure.dirac (-1 : ℝ)).toSignedMeasure).totalVariation = 2 := by
    rw [totalVariation_dirac_sub_dirac_of_ne (by norm_num),
      integral_add_measure (integrable_dirac (by norm_num)) (integrable_dirac (by norm_num)),
      integral_dirac, integral_dirac]
    simp; norm_num
  refine ⟨?_, hlhs⟩
  rw [hlhs, hint, max_eq_left hp, ← Real.rpow_add_one two_ne_zero, sub_add_cancel]

/-- **Sharpness of `2 ^ (max p 1 - 1) = 1` for all `0 < p ≤ 1`**: at `μ = δ₁`, `ν = δ₀`, `x₀ = 0`
on `ℝ`, both sides of `generalWassersteinDist_rpow_max_one_le_integral_totalVariation` equal `1`.
-/
theorem generalWassersteinDist_rpow_max_one_eq_sharp_of_le_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    generalWassersteinDist p (Measure.dirac (1 : ℝ)) (Measure.dirac (0 : ℝ)) ^ max p 1 =
      2 ^ (max p 1 - 1) *
        ∫ x, dist x (0 : ℝ) ^ p
          ∂((Measure.dirac (1 : ℝ)).toSignedMeasure -
            (Measure.dirac (0 : ℝ)).toSignedMeasure).totalVariation ∧
      generalWassersteinDist p (Measure.dirac (1 : ℝ)) (Measure.dirac (0 : ℝ)) ^ max p 1 = 1 := by
  have hlhs : generalWassersteinDist p (Measure.dirac (1 : ℝ)) (Measure.dirac (0 : ℝ)) ^ max p 1 =
      1 := by
    rw [generalWassersteinDist_dirac_dirac hp, ← Real.rpow_mul dist_nonneg, min_one_mul_max_one,
      Real.dist_eq, sub_zero, abs_one, Real.one_rpow]
  have hint : ∫ x, dist x (0 : ℝ) ^ p
      ∂((Measure.dirac (1 : ℝ)).toSignedMeasure -
        (Measure.dirac (0 : ℝ)).toSignedMeasure).totalVariation = 1 := by
    rw [totalVariation_dirac_sub_dirac_of_ne (by norm_num),
      integral_add_measure (integrable_dirac (by norm_num)) (integrable_dirac (by norm_num)),
      integral_dirac, integral_dirac]
    simp [Real.zero_rpow hp.ne']
  refine ⟨?_, hlhs⟩
  rw [hlhs, hint, max_eq_right hp1, sub_self, Real.rpow_zero, mul_one]

end Witnesses

end MeasureTheory
