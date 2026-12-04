module

public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Weighted Total Variation and Moment Spaces for Signed and Probability Measures

This module develops the signed Bochner integral, weighted total variation norms, zero-mass signed
measures, and weighted moment spaces for finite signed measures and probability measures.

Given a measurable space `α` and a weight function `w : α → ℝ`, a finite signed measure
`m : SignedMeasure α` has finite `w`-weight if `w` is integrable with respect to its total
variation measure `m.totalVariation`, in which case its weighted total variation norm is
`m.weightedTVNorm w = ∫ x, w x ∂m.totalVariation`. On a normed additive group `E`, specializing to
the Japanese bracket weights `x ↦ ⟨x⟩^k` (`TauCeti.PDE.japaneseBracket`) yields the polynomial
moment spaces `HasFiniteBracketMoment k` for signed and probability measures.

## Main definitions

* `MeasureTheory.SignedMeasure.signedIntegral`: the signed integral
  `∫ x, f x ∂m⁺ - ∫ x, f x ∂m⁻` associated with the Jordan decomposition of `m`.
* `MeasureTheory.SignedMeasure.HasFiniteWeight`: integrability of a weight `w` against
  `m.totalVariation`.
* `MeasureTheory.SignedMeasure.weightedTVNorm`: the weighted total variation norm
  `∫ x, w x ∂m.totalVariation`.
* `MeasureTheory.SignedMeasure.HasZeroMass`: the zero-mass condition `m Set.univ = 0`.
* `MeasureTheory.SignedMeasure.diffOfProb`: the zero-mass signed measure `μ - ν` associated with
  two probability measures `μ, ν : ProbabilityMeasure α`.
* `MeasureTheory.ProbabilityMeasure.HasFiniteWeight` and `ProbabilityMeasure.weightedMoment`:
  weighted integrability and moment functionals on `ProbabilityMeasure α`.
* `MeasureTheory.ProbabilityMeasure.HasFiniteBracketMoment` and
  `MeasureTheory.SignedMeasure.HasFiniteBracketMoment`: finite Japanese-bracket moment spaces of
  real order `k`.

## Main results

* Linearity and domination for `SignedMeasure.signedIntegral`, including
  `SignedMeasure.abs_signedIntegral_le_integral_totalVariation` and
  `SignedMeasure.abs_signedIntegral_le_mul_weightedTVNorm`.
* Subadditivity (`SignedMeasure.weightedTVNorm_add_le`) and definiteness
  (`SignedMeasure.weightedTVNorm_eq_zero_iff`) of `SignedMeasure.weightedTVNorm`.
* Total variation and weighted moment bounds for differences of probability measures
  (`SignedMeasure.diffOfProb_totalVariation_le`, `SignedMeasure.hasFiniteWeight_diffOfProb`,
  `SignedMeasure.weightedTVNorm_diffOfProb_le`).
* Monotonicity (`ProbabilityMeasure.HasFiniteBracketMoment.mono`) and non-vacuity via Dirac
  measures (`ProbabilityMeasure.hasFiniteBracketMoment_dirac`) for Japanese-bracket moment spaces.
-/

public section

namespace MeasureTheory

open Set

/-! ### Signed integral against a finite signed measure -/

section SignedIntegral

variable {α : Type*} [MeasurableSpace α]

/-- The integral of a real-valued function against a finite signed measure, defined via the
Jordan decomposition `m = m⁺ - m⁻`. -/
noncomputable def SignedMeasure.signedIntegral (m : SignedMeasure α) (f : α → ℝ) : ℝ :=
  ∫ x, f x ∂m.toJordanDecomposition.posPart - ∫ x, f x ∂m.toJordanDecomposition.negPart

/-- Definitional unfolding of `SignedMeasure.signedIntegral`. -/
theorem SignedMeasure.signedIntegral_def (m : SignedMeasure α) (f : α → ℝ) :
    m.signedIntegral f =
      ∫ x, f x ∂m.toJordanDecomposition.posPart - ∫ x, f x ∂m.toJordanDecomposition.negPart := by
  rfl

/-- Integrating any function against the zero signed measure gives `0`. -/
@[simp]
theorem SignedMeasure.signedIntegral_zero_measure (f : α → ℝ) :
    (0 : SignedMeasure α).signedIntegral f = 0 := by
  simp [signedIntegral_def, SignedMeasure.toJordanDecomposition_zero]

/-- Integrating the zero function against any signed measure gives `0`. -/
@[simp]
theorem SignedMeasure.signedIntegral_zero_fun (m : SignedMeasure α) :
    m.signedIntegral (fun _ ↦ 0) = 0 := by
  simp [signedIntegral_def]

/-- Negating the signed measure negates the signed integral. -/
@[simp]
theorem SignedMeasure.signedIntegral_neg_measure (m : SignedMeasure α) (f : α → ℝ) :
    (-m).signedIntegral f = -m.signedIntegral f := by
  simp [signedIntegral_def, SignedMeasure.toJordanDecomposition_neg]

/-- Negating the integrand negates the signed integral. -/
theorem SignedMeasure.signedIntegral_neg_fun (m : SignedMeasure α) (f : α → ℝ) :
    m.signedIntegral (fun x ↦ -f x) = -m.signedIntegral f := by
  rw [signedIntegral_def, integral_neg, integral_neg, signedIntegral_def]
  ring

/-- The signed integral of a constant function `c` equals `c * m Set.univ`. -/
theorem SignedMeasure.signedIntegral_const (m : SignedMeasure α) (c : ℝ) :
    m.signedIntegral (fun _ ↦ c) = c * m Set.univ := by
  rw [signedIntegral_def, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    m.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  ring

private lemma SignedMeasure.integrable_posPart_of_totalVariation {m : SignedMeasure α}
    {f : α → ℝ} (hf : Integrable f m.totalVariation) :
    Integrable f m.toJordanDecomposition.posPart :=
  hf.left_of_add_measure

private lemma SignedMeasure.integrable_negPart_of_totalVariation {m : SignedMeasure α}
    {f : α → ℝ} (hf : Integrable f m.totalVariation) :
    Integrable f m.toJordanDecomposition.negPart :=
  hf.right_of_add_measure

/-- Additivity of `SignedMeasure.signedIntegral` in the integrand. -/
theorem SignedMeasure.signedIntegral_add_fun {m : SignedMeasure α} {f g : α → ℝ}
    (hf : Integrable f m.totalVariation) (hg : Integrable g m.totalVariation) :
    m.signedIntegral (fun x ↦ f x + g x) = m.signedIntegral f + m.signedIntegral g := by
  rw [signedIntegral_def,
    integral_add (m.integrable_posPart_of_totalVariation hf)
      (m.integrable_posPart_of_totalVariation hg),
    integral_add (m.integrable_negPart_of_totalVariation hf)
      (m.integrable_negPart_of_totalVariation hg),
    signedIntegral_def, signedIntegral_def]
  ring

/-- Scalar multiplication in the integrand of `SignedMeasure.signedIntegral`. -/
theorem SignedMeasure.signedIntegral_smul_fun (m : SignedMeasure α) (c : ℝ) (f : α → ℝ) :
    m.signedIntegral (fun x ↦ c * f x) = c * m.signedIntegral f := by
  rw [signedIntegral_def, integral_const_mul, integral_const_mul, signedIntegral_def]
  ring

private lemma SignedMeasure.toJordanDecomposition_toSignedMeasure (μ : Measure α)
    [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition =
      { posPart := μ
        negPart := 0
        posPart_finite := inferInstance
        negPart_finite := inferInstance
        mutuallySingular := Measure.MutuallySingular.zero_right } := by
  apply SignedMeasure.toJordanDecomposition_eq
  simp [JordanDecomposition.toSignedMeasure]

/-- The total variation of the signed measure induced by a finite positive measure `μ` is `μ`. -/
theorem SignedMeasure.totalVariation_toSignedMeasure (μ : Measure α) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.totalVariation = μ := by
  rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_toSignedMeasure]
  simp

/-- The signed integral against `μ.toSignedMeasure` agrees with the Bochner integral against `μ`. -/
theorem SignedMeasure.signedIntegral_toSignedMeasure (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) :
    μ.toSignedMeasure.signedIntegral f = ∫ x, f x ∂μ := by
  rw [signedIntegral_def, SignedMeasure.toJordanDecomposition_toSignedMeasure]
  simp

/-- Triangle inequality for the total variation of a sum of signed measures. -/
theorem SignedMeasure.totalVariation_add_le (m₁ m₂ : SignedMeasure α) :
    (m₁ + m₂).totalVariation ≤ m₁.totalVariation + m₂.totalVariation := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.variation_add_le

/-- The total variation of a difference of two finite measures is bounded by their sum. -/
theorem SignedMeasure.totalVariation_toSignedMeasure_sub_le (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation ≤ μ + ν := by
  calc
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation
      = (μ.toSignedMeasure + -ν.toSignedMeasure).totalVariation := by rw [sub_eq_add_neg]
    _ ≤ μ.toSignedMeasure.totalVariation + (-ν.toSignedMeasure).totalVariation :=
        SignedMeasure.totalVariation_add_le _ _
    _ = μ + ν := by
        rw [SignedMeasure.totalVariation_neg, SignedMeasure.totalVariation_toSignedMeasure,
          SignedMeasure.totalVariation_toSignedMeasure]

/-- The signed integral against a difference `μ.toSignedMeasure - ν.toSignedMeasure` of finite
measures equals the difference of the corresponding Bochner integrals. -/
theorem SignedMeasure.signedIntegral_toSignedMeasure_sub {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → ℝ}
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    (μ.toSignedMeasure - ν.toSignedMeasure).signedIntegral f =
      ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
  set m : SignedMeasure α := μ.toSignedMeasure - ν.toSignedMeasure
  have hsum_int : Integrable f m.totalVariation :=
    (hμ.add_measure hν).mono_measure (SignedMeasure.totalVariation_toSignedMeasure_sub_le μ ν)
  have hpos_int : Integrable f m.toJordanDecomposition.posPart :=
    m.integrable_posPart_of_totalVariation hsum_int
  have hneg_int : Integrable f m.toJordanDecomposition.negPart :=
    m.integrable_negPart_of_totalVariation hsum_int
  have hmeas_eq :
      m.toJordanDecomposition.posPart + ν = m.toJordanDecomposition.negPart + μ := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add]
    have hj : m.toJordanDecomposition.posPart.toSignedMeasure -
        m.toJordanDecomposition.negPart.toSignedMeasure =
        μ.toSignedMeasure - ν.toSignedMeasure := by
      simpa [JordanDecomposition.toSignedMeasure, m] using m.toSignedMeasure_toJordanDecomposition
    exact eq_of_sub_eq_zero (by
      have hsub : (m.toJordanDecomposition.posPart.toSignedMeasure -
          m.toJordanDecomposition.negPart.toSignedMeasure) -
          (μ.toSignedMeasure - ν.toSignedMeasure) = 0 := sub_eq_zero.mpr hj
      abel_nf at hsub ⊢
      exact hsub)
  have hint_eq :
      ∫ x, f x ∂(m.toJordanDecomposition.posPart + ν) =
        ∫ x, f x ∂(m.toJordanDecomposition.negPart + μ) := by
    rw [hmeas_eq]
  rw [integral_add_measure hpos_int hν, integral_add_measure hneg_int hμ] at hint_eq
  rw [signedIntegral_def]
  linarith

/-- The absolute value of a signed integral is bounded by the integral of `|f|` against the total
variation measure. -/
theorem SignedMeasure.abs_signedIntegral_le_integral_totalVariation {m : SignedMeasure α}
    {f : α → ℝ} (hf : Integrable f m.totalVariation) :
    |m.signedIntegral f| ≤ ∫ x, |f x| ∂m.totalVariation := by
  have hpos_abs : Integrable (fun x ↦ |f x|) m.toJordanDecomposition.posPart :=
    (m.integrable_posPart_of_totalVariation hf).abs
  have hneg_abs : Integrable (fun x ↦ |f x|) m.toJordanDecomposition.negPart :=
    (m.integrable_negPart_of_totalVariation hf).abs
  calc
    |m.signedIntegral f|
      = |∫ x, f x ∂m.toJordanDecomposition.posPart -
          ∫ x, f x ∂m.toJordanDecomposition.negPart| := rfl
    _ ≤ |∫ x, f x ∂m.toJordanDecomposition.posPart| +
          |∫ x, f x ∂m.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ (∫ x, |f x| ∂m.toJordanDecomposition.posPart) +
          ∫ x, |f x| ∂m.toJordanDecomposition.negPart :=
        add_le_add (abs_integral_le_integral_abs) (abs_integral_le_integral_abs)
    _ = ∫ x, |f x| ∂m.totalVariation := by
        rw [SignedMeasure.totalVariation, integral_add_measure hpos_abs hneg_abs]

end SignedIntegral

/-! ### Weighted total variation norm and finite-weight signed measures -/

section WeightedTVNorm

variable {α : Type*} [MeasurableSpace α]

/-- A finite signed measure `m` has finite `w`-weight if `w` is integrable against
`m.totalVariation`. -/
def SignedMeasure.HasFiniteWeight (w : α → ℝ) (m : SignedMeasure α) : Prop :=
  Integrable w m.totalVariation

/-- Functional unfolding of `SignedMeasure.HasFiniteWeight`. -/
theorem SignedMeasure.hasFiniteWeight_def :
    SignedMeasure.HasFiniteWeight (α := α) = fun w m ↦ Integrable w m.totalVariation := by
  rfl

/-- Characterization of `SignedMeasure.HasFiniteWeight` as integrability against total
variation. -/
@[simp, grind =]
theorem SignedMeasure.hasFiniteWeight_iff (w : α → ℝ) (m : SignedMeasure α) :
    m.HasFiniteWeight w ↔ Integrable w m.totalVariation := by
  rfl

/-- The weighted total variation norm `∫ x, w x ∂m.totalVariation` of a finite signed measure. -/
noncomputable def SignedMeasure.weightedTVNorm (w : α → ℝ) (m : SignedMeasure α) : ℝ :=
  ∫ x, w x ∂m.totalVariation

/-- Definitional unfolding of `SignedMeasure.weightedTVNorm`. -/
theorem SignedMeasure.weightedTVNorm_def (w : α → ℝ) (m : SignedMeasure α) :
    m.weightedTVNorm w = ∫ x, w x ∂m.totalVariation := by
  rfl

/-- The weighted total variation norm is nonnegative for a nonnegative weight. -/
theorem SignedMeasure.weightedTVNorm_nonneg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (m : SignedMeasure α) :
    0 ≤ m.weightedTVNorm w :=
  integral_nonneg hw

/-- The weighted total variation norm of the zero signed measure is `0`. -/
@[simp]
theorem SignedMeasure.weightedTVNorm_zero (w : α → ℝ) :
    (0 : SignedMeasure α).weightedTVNorm w = 0 := by
  simp [weightedTVNorm_def, SignedMeasure.totalVariation_zero]

/-- Negating a signed measure leaves its weighted total variation norm unchanged. -/
@[simp]
theorem SignedMeasure.weightedTVNorm_neg (w : α → ℝ) (m : SignedMeasure α) :
    (-m).weightedTVNorm w = m.weightedTVNorm w := by
  simp [weightedTVNorm_def, SignedMeasure.totalVariation_neg]

/-- Monotonicity of `SignedMeasure.weightedTVNorm` in the weight function. -/
theorem SignedMeasure.weightedTVNorm_le_of_le {w₁ w₂ : α → ℝ} {m : SignedMeasure α}
    (h₁ : m.HasFiniteWeight w₁) (h₂ : m.HasFiniteWeight w₂) (hle : ∀ x, w₁ x ≤ w₂ x) :
    m.weightedTVNorm w₁ ≤ m.weightedTVNorm w₂ :=
  integral_mono h₁ h₂ hle

/-- Finite-weight signed measures are closed under addition. -/
theorem SignedMeasure.HasFiniteWeight.add {w : α → ℝ} {m₁ m₂ : SignedMeasure α}
    (h₁ : m₁.HasFiniteWeight w) (h₂ : m₂.HasFiniteWeight w) :
    (m₁ + m₂).HasFiniteWeight w :=
  (h₁.add_measure h₂).mono_measure (SignedMeasure.totalVariation_add_le m₁ m₂)

/-- Triangle inequality for the weighted total variation norm. -/
theorem SignedMeasure.weightedTVNorm_add_le {w : α → ℝ} {m₁ m₂ : SignedMeasure α}
    (hw0 : ∀ x, 0 ≤ w x) (h₁ : m₁.HasFiniteWeight w) (h₂ : m₂.HasFiniteWeight w) :
    (m₁ + m₂).weightedTVNorm w ≤ m₁.weightedTVNorm w + m₂.weightedTVNorm w := by
  have hsum : Integrable w (m₁.totalVariation + m₂.totalVariation) := h₁.add_measure h₂
  calc
    (m₁ + m₂).weightedTVNorm w
      = ∫ x, w x ∂(m₁ + m₂).totalVariation := rfl
    _ ≤ ∫ x, w x ∂(m₁.totalVariation + m₂.totalVariation) :=
        integral_mono_measure (SignedMeasure.totalVariation_add_le m₁ m₂)
          (Filter.Eventually.of_forall hw0) hsum
    _ = m₁.weightedTVNorm w + m₂.weightedTVNorm w :=
        integral_add_measure h₁ h₂

/-- For a strictly positive weight, the weighted total variation norm vanishes if and only if
the signed measure is zero. -/
theorem SignedMeasure.weightedTVNorm_eq_zero_iff {w : α → ℝ} {m : SignedMeasure α}
    (hw : ∀ x, 0 < w x) (hfin : m.HasFiniteWeight w) :
    m.weightedTVNorm w = 0 ↔ m = 0 := by
  constructor
  · intro hzero
    have hae : w =ᵐ[m.totalVariation] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ (hw x).le) hfin).mp hzero
    have huniv : m.totalVariation Set.univ = 0 := by
      have hsub : Set.univ ⊆ {x | w x ≠ 0} := fun x _ ↦ (hw x).ne'
      exact measure_mono_null hsub (by simpa [Filter.EventuallyEq, ae_iff] using hae)
    ext s hs
    exact SignedMeasure.null_of_totalVariation_zero m
      (measure_mono_null (Set.subset_univ s) huniv)
  · rintro rfl
    exact SignedMeasure.weightedTVNorm_zero w

/-- Weighted duality bound: if `|f x| ≤ M * w x` pointwise and `m` has finite `w`-weight, then
`|m.signedIntegral f| ≤ M * m.weightedTVNorm w`. -/
theorem SignedMeasure.abs_signedIntegral_le_mul_weightedTVNorm {w f : α → ℝ} {m : SignedMeasure α}
    {M : ℝ} (hf_meas : AEStronglyMeasurable f m.totalVariation)
    (hf_bound : ∀ x, |f x| ≤ M * w x) (hfin : m.HasFiniteWeight w) :
    |m.signedIntegral f| ≤ M * m.weightedTVNorm w := by
  have hMw : Integrable (fun x ↦ M * w x) m.totalVariation := hfin.const_mul M
  have hf_int : Integrable f m.totalVariation :=
    hMw.mono' hf_meas (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hf_bound x)
  calc
    |m.signedIntegral f|
      ≤ ∫ x, |f x| ∂m.totalVariation :=
        SignedMeasure.abs_signedIntegral_le_integral_totalVariation hf_int
    _ ≤ ∫ x, M * w x ∂m.totalVariation :=
        integral_mono hf_int.abs hMw hf_bound
    _ = M * m.weightedTVNorm w := by
        rw [integral_const_mul, weightedTVNorm_def]

end WeightedTVNorm

/-! ### Zero-mass signed measures and differences of probability measures -/

section ZeroMassAndDiffOfProb

variable {α : Type*} [MeasurableSpace α]

/-- A finite signed measure `m` has zero total mass if `m Set.univ = 0`. -/
def SignedMeasure.HasZeroMass (m : SignedMeasure α) : Prop :=
  m Set.univ = 0

/-- Functional unfolding of `SignedMeasure.HasZeroMass`. -/
theorem SignedMeasure.hasZeroMass_def :
    SignedMeasure.HasZeroMass (α := α) = fun m ↦ m Set.univ = 0 := by
  rfl

/-- Characterization of `SignedMeasure.HasZeroMass`. -/
@[simp, grind =]
theorem SignedMeasure.hasZeroMass_iff (m : SignedMeasure α) :
    m.HasZeroMass ↔ m Set.univ = 0 := by
  rfl

/-- Adding a constant to the integrand does not change the signed integral against a zero-mass
signed measure. -/
theorem SignedMeasure.HasZeroMass.signedIntegral_add_const {m : SignedMeasure α}
    (hm : m.HasZeroMass) {f : α → ℝ} (hf : Integrable f m.totalVariation) (c : ℝ) :
    m.signedIntegral (fun x ↦ f x + c) = m.signedIntegral f := by
  rw [SignedMeasure.signedIntegral_add_fun hf (integrable_const c),
    SignedMeasure.signedIntegral_const, hm, mul_zero, add_zero]

/-- The signed measure difference `μ - ν` of two probability measures. -/
noncomputable def SignedMeasure.diffOfProb (μ ν : ProbabilityMeasure α) : SignedMeasure α :=
  (μ : Measure α).toSignedMeasure - (ν : Measure α).toSignedMeasure

/-- Definitional unfolding of `SignedMeasure.diffOfProb`. -/
theorem SignedMeasure.diffOfProb_def (μ ν : ProbabilityMeasure α) :
    SignedMeasure.diffOfProb μ ν =
      (μ : Measure α).toSignedMeasure - (ν : Measure α).toSignedMeasure := by
  rfl

/-- The difference of two probability measures has zero total mass. -/
theorem SignedMeasure.diffOfProb_hasZeroMass (μ ν : ProbabilityMeasure α) :
    (SignedMeasure.diffOfProb μ ν).HasZeroMass := by
  rw [hasZeroMass_iff, diffOfProb_def, Measure.toSignedMeasure_sub_apply MeasurableSet.univ,
    measureReal_def, measureReal_def, measure_univ, measure_univ, sub_self]

/-- The difference of a probability measure with itself is zero. -/
@[simp]
theorem SignedMeasure.diffOfProb_self (μ : ProbabilityMeasure α) :
    SignedMeasure.diffOfProb μ μ = 0 := by
  simp [diffOfProb_def]

/-- Negating `diffOfProb μ ν` yields `diffOfProb ν μ`. -/
@[simp]
theorem SignedMeasure.diffOfProb_neg (μ ν : ProbabilityMeasure α) :
    -SignedMeasure.diffOfProb μ ν = SignedMeasure.diffOfProb ν μ := by
  simp [diffOfProb_def]

/-- The total variation of `diffOfProb μ ν` is bounded by `μ + ν`. -/
theorem SignedMeasure.diffOfProb_totalVariation_le (μ ν : ProbabilityMeasure α) :
    (SignedMeasure.diffOfProb μ ν).totalVariation ≤ (μ : Measure α) + (ν : Measure α) :=
  SignedMeasure.totalVariation_toSignedMeasure_sub_le (μ : Measure α) (ν : Measure α)

/-- The signed integral against `diffOfProb μ ν` is the difference of expectations under `μ` and
`ν`. -/
theorem SignedMeasure.signedIntegral_diffOfProb (μ ν : ProbabilityMeasure α) {f : α → ℝ}
    (hμ : Integrable f (μ : Measure α)) (hν : Integrable f (ν : Measure α)) :
    (SignedMeasure.diffOfProb μ ν).signedIntegral f =
      ∫ x, f x ∂(μ : Measure α) - ∫ x, f x ∂(ν : Measure α) :=
  SignedMeasure.signedIntegral_toSignedMeasure_sub hμ hν

/-- Negative sharpness witness: a Dirac signed measure does not have zero total mass. -/
theorem SignedMeasure.not_hasZeroMass_dirac (x : α) :
    ¬ (Measure.dirac x).toSignedMeasure.HasZeroMass := by
  rw [SignedMeasure.hasZeroMass_iff, Measure.toSignedMeasure_apply]
  simp

end ZeroMassAndDiffOfProb

/-! ### Weighted probability moment spaces and Japanese-bracket moments -/

section WeightedProbabilityMoments

variable {α : Type*} [MeasurableSpace α]

/-- A probability measure `μ` has finite `w`-weight if `w` is integrable against `μ`. -/
def ProbabilityMeasure.HasFiniteWeight (w : α → ℝ) (μ : ProbabilityMeasure α) : Prop :=
  Integrable w (μ : Measure α)

/-- Functional unfolding of `ProbabilityMeasure.HasFiniteWeight`. -/
theorem ProbabilityMeasure.hasFiniteWeight_def :
    ProbabilityMeasure.HasFiniteWeight (α := α) =
      fun w (μ : ProbabilityMeasure α) ↦ Integrable w (μ : Measure α) := by
  rfl

/-- Characterization of `ProbabilityMeasure.HasFiniteWeight` as integrability of `w`. -/
@[simp, grind =]
theorem ProbabilityMeasure.hasFiniteWeight_iff (w : α → ℝ) (μ : ProbabilityMeasure α) :
    μ.HasFiniteWeight w ↔ Integrable w (μ : Measure α) := by
  rfl

/-- The weighted moment `∫ x, w x ∂μ` of a probability measure `μ`. -/
noncomputable def ProbabilityMeasure.weightedMoment (w : α → ℝ)
    (μ : ProbabilityMeasure α) : ℝ :=
  ∫ x, w x ∂(μ : Measure α)

/-- Definitional unfolding of `ProbabilityMeasure.weightedMoment`. -/
theorem ProbabilityMeasure.weightedMoment_def (w : α → ℝ) (μ : ProbabilityMeasure α) :
    μ.weightedMoment w = ∫ x, w x ∂(μ : Measure α) := by
  rfl

/-- The weighted moment of a nonnegative weight is nonnegative. -/
theorem ProbabilityMeasure.weightedMoment_nonneg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (μ : ProbabilityMeasure α) :
    0 ≤ μ.weightedMoment w :=
  integral_nonneg hw

/-- If two probability measures have finite `w`-weight, then their signed difference has finite
`w`-weight. -/
theorem SignedMeasure.hasFiniteWeight_diffOfProb {w : α → ℝ} {μ ν : ProbabilityMeasure α}
    (hμ : μ.HasFiniteWeight w) (hν : ν.HasFiniteWeight w) :
    (SignedMeasure.diffOfProb μ ν).HasFiniteWeight w :=
  (hμ.add_measure hν).mono_measure (SignedMeasure.diffOfProb_totalVariation_le μ ν)

/-- For a nonnegative weight `w`, the weighted total variation norm of `diffOfProb μ ν` is at most
the sum of the `w`-moments of `μ` and `ν`. -/
theorem SignedMeasure.weightedTVNorm_diffOfProb_le {w : α → ℝ} {μ ν : ProbabilityMeasure α}
    (hw : ∀ x, 0 ≤ w x) (hμ : μ.HasFiniteWeight w) (hν : ν.HasFiniteWeight w) :
    (SignedMeasure.diffOfProb μ ν).weightedTVNorm w ≤
      μ.weightedMoment w + ν.weightedMoment w := by
  have hsum : Integrable w ((μ : Measure α) + (ν : Measure α)) := hμ.add_measure hν
  calc
    (SignedMeasure.diffOfProb μ ν).weightedTVNorm w
      = ∫ x, w x ∂(SignedMeasure.diffOfProb μ ν).totalVariation := rfl
    _ ≤ ∫ x, w x ∂((μ : Measure α) + (ν : Measure α)) :=
        integral_mono_measure (SignedMeasure.diffOfProb_totalVariation_le μ ν)
          (Filter.Eventually.of_forall hw) hsum
    _ = μ.weightedMoment w + ν.weightedMoment w :=
        integral_add_measure hμ hν

end WeightedProbabilityMoments

section BracketMoments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A probability measure `μ` on a normed group `E` has finite Japanese-bracket moment of order
`k` if `x ↦ ⟨x⟩^k` is integrable against `μ`. -/
def ProbabilityMeasure.HasFiniteBracketMoment (k : ℝ) (μ : ProbabilityMeasure E) : Prop :=
  μ.HasFiniteWeight (fun x ↦ TauCeti.PDE.japaneseBracket x ^ k)

/-- Functional unfolding of `ProbabilityMeasure.HasFiniteBracketMoment`. -/
theorem ProbabilityMeasure.hasFiniteBracketMoment_def :
    ProbabilityMeasure.HasFiniteBracketMoment (E := E) =
      fun k μ ↦ μ.HasFiniteWeight (fun x ↦ TauCeti.PDE.japaneseBracket x ^ k) := by
  rfl

/-- Characterization of `ProbabilityMeasure.HasFiniteBracketMoment` via integrability of
`x ↦ ⟨x⟩^k`. -/
@[simp, grind =]
theorem ProbabilityMeasure.hasFiniteBracketMoment_iff (k : ℝ) (μ : ProbabilityMeasure E) :
    μ.HasFiniteBracketMoment k ↔
      Integrable (fun x ↦ TauCeti.PDE.japaneseBracket x ^ k) (μ : Measure E) := by
  rfl

/-- Monotonicity of Japanese-bracket moment spaces: if `k₁ ≤ k₂`, then finite `k₂`-moment
implies finite `k₁`-moment. -/
theorem ProbabilityMeasure.HasFiniteBracketMoment.mono [OpensMeasurableSpace E]
    {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) {μ : ProbabilityMeasure E}
    (hμ : μ.HasFiniteBracketMoment k₂) :
    μ.HasFiniteBracketMoment k₁ := by
  have hmeas :
      AEStronglyMeasurable (fun x : E ↦ TauCeti.PDE.japaneseBracket x ^ k₁) (μ : Measure E) :=
    (TauCeti.PDE.continuous_japaneseBracket_rpow k₁).measurable.aestronglyMeasurable
  refine hμ.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 ≤ TauCeti.PDE.japaneseBracket x ^ k₁ :=
    Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) k₁
  rw [Real.norm_of_nonneg hpos]
  exact Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket x) hk

/-- Every Dirac probability measure on `E` has finite Japanese-bracket moment of every real order
`k`. -/
theorem ProbabilityMeasure.hasFiniteBracketMoment_dirac [MeasurableSingletonClass E]
    (k : ℝ) (x : E) :
    (Measure.dirac x).toProbabilityMeasure.HasFiniteBracketMoment k := by
  rw [ProbabilityMeasure.hasFiniteBracketMoment_iff]
  simpa using integrable_dirac (a := x) (f := fun v : E ↦ TauCeti.PDE.japaneseBracket v ^ k)
    eNorm_lt_top

/-- A finite signed measure `m` on a normed group `E` has finite Japanese-bracket moment of order
`k` if `x ↦ ⟨x⟩^k` is integrable against `m.totalVariation`. -/
def SignedMeasure.HasFiniteBracketMoment (k : ℝ) (m : SignedMeasure E) : Prop :=
  m.HasFiniteWeight (fun x ↦ TauCeti.PDE.japaneseBracket x ^ k)

/-- Functional unfolding of `SignedMeasure.HasFiniteBracketMoment`. -/
theorem SignedMeasure.hasFiniteBracketMoment_def :
    SignedMeasure.HasFiniteBracketMoment (E := E) =
      fun k m ↦ m.HasFiniteWeight (fun x ↦ TauCeti.PDE.japaneseBracket x ^ k) := by
  rfl

/-- Characterization of `SignedMeasure.HasFiniteBracketMoment` via integrability of
`x ↦ ⟨x⟩^k` against `m.totalVariation`. -/
@[simp, grind =]
theorem SignedMeasure.hasFiniteBracketMoment_iff (k : ℝ) (m : SignedMeasure E) :
    m.HasFiniteBracketMoment k ↔
      Integrable (fun x ↦ TauCeti.PDE.japaneseBracket x ^ k) m.totalVariation := by
  rfl

/-- Monotonicity of Japanese-bracket moment spaces for finite signed measures. -/
theorem SignedMeasure.HasFiniteBracketMoment.mono [OpensMeasurableSpace E]
    {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) {m : SignedMeasure E}
    (hm : m.HasFiniteBracketMoment k₂) :
    m.HasFiniteBracketMoment k₁ := by
  have hmeas :
      AEStronglyMeasurable (fun x : E ↦ TauCeti.PDE.japaneseBracket x ^ k₁) m.totalVariation :=
    (TauCeti.PDE.continuous_japaneseBracket_rpow k₁).measurable.aestronglyMeasurable
  refine hm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 ≤ TauCeti.PDE.japaneseBracket x ^ k₁ :=
    Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) k₁
  rw [Real.norm_of_nonneg hpos]
  exact Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket x) hk

/-- If two probability measures have finite Japanese-bracket moment of order `k`, then so does
their signed difference. -/
theorem SignedMeasure.hasFiniteBracketMoment_diffOfProb {k : ℝ}
    {μ ν : ProbabilityMeasure E}
    (hμ : μ.HasFiniteBracketMoment k) (hν : ν.HasFiniteBracketMoment k) :
    (SignedMeasure.diffOfProb μ ν).HasFiniteBracketMoment k :=
  SignedMeasure.hasFiniteWeight_diffOfProb hμ hν

end BracketMoments

end MeasureTheory
