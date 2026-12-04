module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalDecoupling
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance

/-!
# Conditional Sub-Gaussianity Given a Random Variable

This module develops a paper-independent, universe-polymorphic theory of conditional
sub-Gaussianity of a real-valued random variable `X : Ω → ℝ` given a conditioning random variable
`U : Ω → γ` via Mathlib's regular conditional distribution `ProbabilityTheory.condDistrib X U P`.
It also bridges `ProbabilityTheory.IsCondSubgaussianGiven` to the sample-conditioned and averaged
conditional cumulant generating functions (`InformationTheory.sampleCondCGF`,
`InformationTheory.condCGF`) and inverse Fenchel conjugate (`InformationTheory.invFenchelConj`)
from `PaperLib.InformationTheory.KullbackLeibler.ConditionalDecoupling`.

All results are proved under standard Lean axioms.

## Main declarations

* Definition and unfolding API: `ProbabilityTheory.IsCondSubgaussianGiven`,
  `ProbabilityTheory.isCondSubgaussianGiven_def`, `ProbabilityTheory.isCondSubgaussianGiven_iff`.
* Structural properties and sufficient criteria:
  `ProbabilityTheory.isCondSubgaussianGiven_zero_measure`,
  `ProbabilityTheory.IsCondSubgaussianGiven.mono`,
  `ProbabilityTheory.isCondSubgaussianGiven_const`,
  `ProbabilityTheory.isCondSubgaussianGiven_zero`,
  `ProbabilityTheory.IsCondSubgaussianGiven.congr_ae`,
  `ProbabilityTheory.IsCondSubgaussianGiven.congr`,
  `ProbabilityTheory.IsCondSubgaussianGiven.const_mul`,
  `ProbabilityTheory.IsCondSubgaussianGiven.neg`,
  `ProbabilityTheory.IsCondSubgaussianGiven.add_const`,
  `ProbabilityTheory.isCondSubgaussianGiven_of_mem_Icc`,
  `ProbabilityTheory.isCondSubgaussianGiven_of_indepFun`.
* Bridge to conditional CGFs and inverse Fenchel conjugates:
  `ProbabilityTheory.IsCondSubgaussianGiven.sampleCondCGF_le`,
  `ProbabilityTheory.IsCondSubgaussianGiven.condCGF_le`,
  `ProbabilityTheory.IsCondSubgaussianGiven.invFenchelConj_condCGF_le`,
  `ProbabilityTheory.IsCondSubgaussianGiven.toReal_invFenchelConj_condCGF_le`.
* Non-vacuity witness: `ProbabilityTheory.exists_nontrivial_isCondSubgaussianGiven`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Definition

variable {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]

/-- A real-valued random variable `X : Ω → ℝ` is **conditionally `σ`-sub-Gaussian given
`U : Ω → γ`** under a finite measure `P` if for `(P.map U)`-almost every `u : γ`, the centered
coordinate `x ↦ x - ∫ y, y ∂(condDistrib X U P u)` has sub-Gaussian moment-generating function with
variance proxy `σ ^ 2` under the regular conditional distribution `condDistrib X U P u`. -/
def IsCondSubgaussianGiven (X : Ω → ℝ) (U : Ω → γ) (σ : ℝ≥0) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  ∀ᵐ u ∂(P.map U),
    HasSubgaussianMGF (fun x : ℝ ↦ x - ∫ y, y ∂(condDistrib X U P u)) (σ ^ 2)
      (condDistrib X U P u)

/-- Definitional unfolding of `IsCondSubgaussianGiven`. -/
theorem isCondSubgaussianGiven_def (X : Ω → ℝ) (U : Ω → γ) (σ : ℝ≥0) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsCondSubgaussianGiven X U σ P =
      (∀ᵐ u ∂(P.map U),
        HasSubgaussianMGF (fun x : ℝ ↦ x - ∫ y, y ∂(condDistrib X U P u)) (σ ^ 2)
          (condDistrib X U P u)) := by
  rfl

/-- Characterization of `IsCondSubgaussianGiven` via `HasSubgaussianMGF` under `condDistrib`. -/
@[simp]
theorem isCondSubgaussianGiven_iff (X : Ω → ℝ) (U : Ω → γ) (σ : ℝ≥0) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsCondSubgaussianGiven X U σ P ↔
      ∀ᵐ u ∂(P.map U),
        HasSubgaussianMGF (fun x : ℝ ↦ x - ∫ y, y ∂(condDistrib X U P u)) (σ ^ 2)
          (condDistrib X U P u) := by
  rfl

end Definition

section BasicProperties

variable {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
  {X : Ω → ℝ} {U : Ω → γ} {σ : ℝ≥0} {P : Measure Ω}

private lemma hasSubgaussianMGF_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} {g : β → ℝ} {c : ℝ≥0}
    (hf : AEMeasurable f μ) (hg : AEStronglyMeasurable g (μ.map f))
    (h : HasSubgaussianMGF (g ∘ f) c μ) :
    HasSubgaussianMGF g c (μ.map f) where
  integrable_exp_mul t := by
    have hexp : AEStronglyMeasurable (fun x ↦ Real.exp (t * g x)) (μ.map f) :=
      ((hg.aemeasurable.const_mul t).exp).aestronglyMeasurable
    rw [integrable_map_measure hexp hf]
    exact h.integrable_exp_mul t
  mgf_le t := by
    have hexp : AEStronglyMeasurable (fun x ↦ Real.exp (t * g x)) (μ.map f) :=
      ((hg.aemeasurable.const_mul t).exp).aestronglyMeasurable
    rw [mgf_map hf hexp]
    exact h.mgf_le t

/-- Under the zero measure, every random variable is conditionally `σ`-sub-Gaussian. -/
theorem isCondSubgaussianGiven_zero_measure (X : Ω → ℝ) (U : Ω → γ) (σ : ℝ≥0) :
    IsCondSubgaussianGiven X U σ (0 : Measure Ω) := by
  simp [isCondSubgaussianGiven_iff]

/-- Monotonicity of `IsCondSubgaussianGiven` in the sub-Gaussian parameter `σ`. -/
theorem IsCondSubgaussianGiven.mono [IsFiniteMeasure P] {σ₁ σ₂ : ℝ≥0} (hσ : σ₁ ≤ σ₂)
    (h : IsCondSubgaussianGiven X U σ₁ P) : IsCondSubgaussianGiven X U σ₂ P := by
  refine (isCondSubgaussianGiven_iff ..).mpr ?_
  filter_upwards [(isCondSubgaussianGiven_iff ..).mp h] with u hu
  refine ⟨hu.integrable_exp_mul, fun t ↦ (hu.mgf_le t).trans ?_⟩
  have hsq : ((σ₁ ^ 2 : ℝ≥0) : ℝ) ≤ ((σ₂ ^ 2 : ℝ≥0) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ (NNReal.coe_nonneg σ₁) (NNReal.coe_le_coe.mpr hσ) 2
  exact Real.exp_le_exp.mpr (by gcongr)

/-- Every constant random variable is conditionally `σ`-sub-Gaussian for every `σ : ℝ≥0`. -/
theorem isCondSubgaussianGiven_const [IsFiniteMeasure P] (hU : AEMeasurable U P) (c : ℝ)
    (σ : ℝ≥0) : IsCondSubgaussianGiven (fun _ ↦ c) U σ P := by
  suffices h0 : IsCondSubgaussianGiven (fun _ ↦ c) U 0 P from h0.mono zero_le
  refine (isCondSubgaussianGiven_iff ..).mpr ?_
  filter_upwards [condDistrib_const (μ := P) hU c] with u hu
  rw [hu, Kernel.deterministic_apply, integral_dirac, zero_pow two_ne_zero]
  refine (HasSubgaussianMGF.fun_zero (μ := Measure.dirac c)).congr ?_
  filter_upwards [ae_dirac_iff (by measurability) |>.mpr rfl] with x hx
  simp [hx]

/-- The zero random variable is conditionally `σ`-sub-Gaussian for every `σ : ℝ≥0`. -/
theorem isCondSubgaussianGiven_zero [IsFiniteMeasure P] (hU : AEMeasurable U P) (σ : ℝ≥0) :
    IsCondSubgaussianGiven (0 : Ω → ℝ) U σ P :=
  isCondSubgaussianGiven_const hU 0 σ

/-- Almost-everywhere equal random variables have identical conditional sub-Gaussianity. -/
theorem IsCondSubgaussianGiven.congr_ae [IsFiniteMeasure P] {Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    IsCondSubgaussianGiven X U σ P ↔ IsCondSubgaussianGiven Y U σ P := by
  simp only [isCondSubgaussianGiven_iff, condDistrib_congr_left hXY]

/-- Transfer conditional sub-Gaussianity along almost-everywhere equality of the random variable. -/
theorem IsCondSubgaussianGiven.congr [IsFiniteMeasure P] (h : IsCondSubgaussianGiven X U σ P)
    {Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) : IsCondSubgaussianGiven Y U σ P :=
  (IsCondSubgaussianGiven.congr_ae hXY).mp h

/-- Scaling a conditionally `σ`-sub-Gaussian random variable by `r : ℝ` yields a conditionally
`(‖r‖₊ * σ)`-sub-Gaussian random variable. -/
theorem IsCondSubgaussianGiven.const_mul [IsFiniteMeasure P] (h : IsCondSubgaussianGiven X U σ P)
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) (r : ℝ) :
    IsCondSubgaussianGiven (fun ω ↦ r * X ω) U (‖r‖₊ * σ) P := by
  refine (isCondSubgaussianGiven_iff ..).mpr ?_
  filter_upwards [(isCondSubgaussianGiven_iff ..).mp h,
    condDistrib_comp (μ := P) hU hX (measurable_const_mul r)] with u hu hcd
  have hcomp : (fun ω ↦ r * X ω) = (fun x : ℝ ↦ r * x) ∘ X := rfl
  rw [hcomp, hcd, Kernel.map_apply _ (measurable_const_mul r)]
  set μ : Measure ℝ := condDistrib X U P u
  have hint : ∫ y, y ∂(μ.map (fun x : ℝ ↦ r * x)) = r * ∫ y, y ∂μ := by
    rw [integral_map (f := fun y : ℝ ↦ y) (measurable_const_mul r).aemeasurable (by fun_prop),
      integral_const_mul]
  rw [hint]
  have hmul : HasSubgaussianMGF (fun x : ℝ ↦ r * (x - ∫ y, y ∂μ)) ((‖r‖₊ * σ) ^ 2) μ := by
    convert hu.const_mul r using 1
    rw [mul_pow]
    congr 1
    ext
    simp [Real.norm_eq_abs]
    rfl
  refine hasSubgaussianMGF_map (measurable_const_mul r).aemeasurable
    (measurable_id.sub_const _).aestronglyMeasurable ?_
  convert hmul using 1
  ext x
  simp [Function.comp_apply, mul_sub]

/-- Negating a conditionally `σ`-sub-Gaussian random variable preserves conditional
`σ`-sub-Gaussianity. -/
theorem IsCondSubgaussianGiven.neg [IsFiniteMeasure P] (h : IsCondSubgaussianGiven X U σ P)
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) :
    IsCondSubgaussianGiven (-X) U σ P := by
  have hmul := h.const_mul hX hU (-1)
  have hneg : (fun ω ↦ (-1 : ℝ) * X ω) = -X := by
    ext ω
    simp
  have hnorm : (‖(-1 : ℝ)‖₊ * σ) = σ := by simp
  rwa [hneg, hnorm] at hmul

/-- Shifting a conditionally `σ`-sub-Gaussian random variable by a deterministic constant `c : ℝ`
preserves conditional `σ`-sub-Gaussianity. -/
theorem IsCondSubgaussianGiven.add_const [IsFiniteMeasure P] (h : IsCondSubgaussianGiven X U σ P)
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) (c : ℝ) :
    IsCondSubgaussianGiven (fun ω ↦ X ω + c) U σ P := by
  refine (isCondSubgaussianGiven_iff ..).mpr ?_
  filter_upwards [(isCondSubgaussianGiven_iff ..).mp h,
    condDistrib_comp (μ := P) hU hX (measurable_add_const c)] with u hu hcd
  have hcomp : (fun ω ↦ X ω + c) = (fun x : ℝ ↦ x + c) ∘ X := rfl
  rw [hcomp, hcd, Kernel.map_apply _ (measurable_add_const c)]
  set μ : Measure ℝ := condDistrib X U P u
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := by
    have hsub := hu.integrable
    convert hsub.add (integrable_const (∫ y, y ∂μ)) using 1
    ext x
    simp only [Pi.add_apply]
    ring
  have hint : ∫ y, y ∂(μ.map (fun x : ℝ ↦ x + c)) = (∫ y, y ∂μ) + c := by
    rw [integral_map (f := fun y : ℝ ↦ y) (measurable_add_const c).aemeasurable (by fun_prop),
      integral_add hint_id (integrable_const c), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [hint]
  refine hasSubgaussianMGF_map (measurable_add_const c).aemeasurable
    (measurable_id.sub_const _).aestronglyMeasurable ?_
  convert hu using 1
  ext x
  simp [Function.comp_apply, add_sub_add_right_eq_sub]

/-- **Hoeffding conditional sub-Gaussianity**: if `X` takes values in `[a, b]` almost surely under
`P`, then `X` is conditionally `(‖b - a‖₊ / 2)`-sub-Gaussian given `U`. -/
theorem isCondSubgaussianGiven_of_mem_Icc [IsFiniteMeasure P] {a b : ℝ}
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) (hb : ∀ᵐ ω ∂P, X ω ∈ Icc a b) :
    IsCondSubgaussianGiven X U (‖b - a‖₊ / 2) P := by
  have hmap : ∀ᵐ z ∂(P.map fun ω ↦ (U ω, X ω)), z.2 ∈ Icc a b :=
    (ae_map_iff (hU.prodMk hX) (measurableSet_Icc.preimage measurable_snd)).mpr hb
  rw [← compProd_map_condDistrib hU hX] at hmap
  refine (isCondSubgaussianGiven_iff ..).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd hmap] with u hu
  exact hasSubgaussianMGF_of_mem_Icc aemeasurable_id hu

/-- If `X` is independent of `U` under a probability measure `P` and `X - P[X]` has sub-Gaussian
MGF with variance proxy `σ ^ 2`, then `X` is conditionally `σ`-sub-Gaussian given `U`. -/
theorem isCondSubgaussianGiven_of_indepFun [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) (hind : X ⟂ᵢ[P] U)
    (hsub : HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) (σ ^ 2) P) :
    IsCondSubgaussianGiven X U σ P := by
  have hprod : P.map (fun ω ↦ (U ω, X ω)) = (P.map U) ⊗ₘ Kernel.const γ (P.map X) := by
    rw [Measure.compProd_const]
    exact (indepFun_iff_map_prod_eq_prod_map_map hU hX).mp hind.symm
  have hcd : condDistrib X U P =ᵐ[P.map U] Kernel.const γ (P.map X) :=
    condDistrib_ae_eq_of_measure_eq_compProd hU hX hprod
  have hmap_sub :
      HasSubgaussianMGF (fun x : ℝ ↦ x - ∫ y, y ∂(P.map X)) (σ ^ 2) (P.map X) := by
    have hint : ∫ y, y ∂(P.map X) = ∫ ω', X ω' ∂P :=
      integral_map (f := fun y : ℝ ↦ y) hX (by fun_prop)
    rw [hint]
    exact hasSubgaussianMGF_map hX (measurable_id.sub_const _).aestronglyMeasurable hsub
  refine (isCondSubgaussianGiven_iff ..).mpr ?_
  filter_upwards [hcd] with u hu
  simpa [hu] using hmap_sub

end BasicProperties

section ConditionalDecouplingBridge

variable {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
  {X : Ω → ℝ} {U : Ω → γ} {σ : ℝ≥0} {P : Measure Ω}

/-- Conditional `σ`-sub-Gaussianity implies the quadratic upper bound on the sample-conditioned
cumulant generating function `(P.map U)`-almost everywhere. -/
theorem IsCondSubgaussianGiven.sampleCondCGF_le [IsFiniteMeasure P]
    (h : IsCondSubgaussianGiven X U σ P) :
    ∀ᵐ u ∂(P.map U), ∀ lam : ℝ,
      InformationTheory.sampleCondCGF X U P lam u ≤
        ENNReal.ofReal ((σ : ℝ) ^ 2 * lam ^ 2 / 2) := by
  filter_upwards [(isCondSubgaussianGiven_iff ..).mp h] with u hu lam
  rw [InformationTheory.sampleCondCGF_def]
  simpa [NNReal.coe_pow] using
    InformationTheory.centeredCGF_le_of_hasSubgaussianMGF (F := id) hu lam

/-- Conditional `σ`-sub-Gaussianity implies the quadratic upper bound on the averaged conditional
cumulant generating function `InformationTheory.condCGF`. -/
theorem IsCondSubgaussianGiven.condCGF_le [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (h : IsCondSubgaussianGiven X U σ P) (lam : ℝ) :
    InformationTheory.condCGF X U P lam ≤ ENNReal.ofReal ((σ : ℝ) ^ 2 * lam ^ 2 / 2) := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  rw [InformationTheory.condCGF_def]
  calc ∫⁻ u, InformationTheory.sampleCondCGF X U P lam u ∂(P.map U)
      ≤ ∫⁻ _, ENNReal.ofReal ((σ : ℝ) ^ 2 * lam ^ 2 / 2) ∂(P.map U) :=
        lintegral_mono_ae (h.sampleCondCGF_le.mono fun _ hu ↦ hu lam)
    _ = ENNReal.ofReal ((σ : ℝ) ^ 2 * lam ^ 2 / 2) := by simp

/-- Square-root upper bound on the inverse Fenchel conjugate of `InformationTheory.condCGF` for a
conditionally `σ`-sub-Gaussian random variable. -/
theorem IsCondSubgaussianGiven.invFenchelConj_condCGF_le [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (h : IsCondSubgaussianGiven X U σ P)
    {η : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (hη : η ≤ ENNReal.ofReal r) :
    InformationTheory.invFenchelConj (InformationTheory.condCGF X U P) η ≤
      ENNReal.ofReal (Real.sqrt (2 * (σ : ℝ) ^ 2 * r)) :=
  InformationTheory.invFenchelConj_le_of_le_mul_sq (sq_nonneg (σ : ℝ)) hr hη
    fun lam _ ↦ h.condCGF_le hU lam

/-- Guarded `.toReal` square-root upper bound on the inverse Fenchel conjugate of
`InformationTheory.condCGF` when `η ≠ ∞`. -/
theorem IsCondSubgaussianGiven.toReal_invFenchelConj_condCGF_le [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (h : IsCondSubgaussianGiven X U σ P)
    {η : ℝ≥0∞} (hη : η ≠ ∞) :
    (InformationTheory.invFenchelConj (InformationTheory.condCGF X U P) η).toReal ≤
      Real.sqrt (2 * (σ : ℝ) ^ 2 * η.toReal) :=
  InformationTheory.toReal_invFenchelConj_le_sqrt (sq_nonneg (σ : ℝ)) hη
    fun lam _ ↦ h.condCGF_le hU lam

end ConditionalDecouplingBridge

section Witness

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂InformationTheory.uniformBoolMeasure = (f false + f true) / 2 := by
  rw [InformationTheory.uniformBoolMeasure_def, integral_add_measure
    (Integrable.of_finite) (Integrable.of_finite)]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
  norm_num
  ring

private lemma integral_uniformBoolProd (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂(InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  rw [integral_prod f Integrable.of_finite]
  simp only [integral_uniformBoolMeasure]
  ring

/-- Non-vacuity witness: on `Bool × Bool` with the uniform product probability measure, there exist
non-constant measurable random variables `X : Bool × Bool → ℝ` and `U : Bool × Bool → Bool` with
strictly positive variance `0 < Var[X; P]` such that `IsCondSubgaussianGiven X U 1 P`. -/
theorem exists_nontrivial_isCondSubgaussianGiven :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X : Bool × Bool → ℝ) (U : Bool × Bool → Bool),
      Measurable X ∧ Measurable U ∧
        (∃ ω₁ ω₂, X ω₁ ≠ X ω₂) ∧ (∃ ω₁ ω₂, U ω₁ ≠ U ω₂) ∧
        0 < Var[X; P] ∧ IsCondSubgaussianGiven X U 1 P := by
  let P : Measure (Bool × Bool) :=
    InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  let X : Bool × Bool → ℝ := fun p ↦ if p.1 && p.2 then 1 else -1
  let U : Bool × Bool → Bool := Prod.fst
  refine ⟨P, inferInstance, X, U, measurable_of_finite X, measurable_fst, ?_, ?_, ?_, ?_⟩
  · exact ⟨(false, false), (true, true), by norm_num [X]⟩
  · exact ⟨(false, false), (true, false), by decide⟩
  · have hmean : ∫ p, X p ∂P = -1 / 2 := by
      simp only [P, integral_uniformBoolProd, X]
      norm_num
    rw [variance_eq_integral (measurable_of_finite X).aemeasurable, hmean]
    simp only [P, integral_uniformBoolProd, X]
    norm_num
  · have hbound : ∀ᵐ p ∂P, X p ∈ Icc (-1 : ℝ) 1 := Filter.Eventually.of_forall fun p ↦ by
      dsimp only [X]
      split_ifs <;> norm_num
    have hσ : (‖(1 : ℝ) - (-1)‖₊ / 2 : ℝ≥0) = 1 := by
      ext
      norm_num
    rw [← hσ]
    exact isCondSubgaussianGiven_of_mem_Icc (measurable_of_finite X).aemeasurable
      measurable_fst.aemeasurable hbound

end Witness

end ProbabilityTheory
