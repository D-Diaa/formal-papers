module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.Defs
public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Average

/-!
# Two-Weight Muckenhoupt Characteristics and Fujii–Wilson $A_\infty$ Bounds

This module develops reusable two-weight harmonic-analysis infrastructure on general measure spaces
and Euclidean spaces: weighted $L^p$ norms, localized maximal functions, Fujii–Wilson $A_\infty$
characteristics, joint two-weight Muckenhoupt $A_p$ characteristics, the
Nazarov–Petermichl–Treil–Volberg bound $[w]_{A_\infty} \lesssim [w]_{A_p}$ via the Hardy–Littlewood
maximal inequality, and transport along measure-preserving measurable equivalences.

## Main declarations

* `MeasureTheory.IsWeightOn`, `MeasureTheory.eWeightMeasure`, `MeasureTheory.weightMeasure`,
  `MeasureTheory.weightedMeasure`, `MeasureTheory.eWeightedLpNorm`,
  `MeasureTheory.weightedLpNorm`, `MeasureTheory.MemWeightedLp`: weights, weighted measures, and
  weighted $L^p$ norms.
* `MeasureTheory.eLocalMaximal`, `MeasureTheory.eRealLocalMaximal`,
  `MeasureTheory.eFujiiWilsonTerm`, `MeasureTheory.eFujiiWilsonChar`,
  `MeasureTheory.eRealFujiiWilsonChar`, `MeasureTheory.fujiiWilsonChar`,
  `MeasureTheory.IsFujiiWilsonAInfty`: localized maximal operators and Fujii–Wilson $A_\infty$.
* `MeasureTheory.dualWeight`, `MeasureTheory.eJointApTerm`, `MeasureTheory.eJointApChar`,
  `MeasureTheory.eRealJointApTerm`, `MeasureTheory.jointApTerm`, `MeasureTheory.eRealJointApChar`,
  `MeasureTheory.jointApChar`, `MeasureTheory.eFamilyApChar`, `MeasureTheory.IsJointMuckenhouptAp`,
  `MeasureTheory.eFamilyApChar_ball_eq_muckenhouptApChar`: joint two-weight $A_p$, family
  one-weight $A_p$, and the bridge to `MeasureTheory.muckenhouptApChar`.
* `MeasureTheory.setLAverage_le_eJointApTerm_dualWeight_mul_sq_rpow_half`,
  `MeasureTheory.eLocalMaximal_le_eFamilyApChar_mul_sq_rpow_half`,
  `MeasureTheory.eFujiiWilsonChar_le_mul_eFamilyApChar_of_l2`,
  `MeasureTheory.eFujiiWilsonChar_le_mul_eFamilyApChar_1D`,
  `MeasureTheory.eRealFujiiWilsonChar_le_mul_eFamilyApChar_1D`,
  `MeasureTheory.fujiiWilsonChar_le_mul_eFamilyApChar_1D`,
  `MeasureTheory.eFujiiWilsonChar_le_mul_eFamilyApChar_dyadic`: Nazarov–Petermichl–Treil–Volberg
  bounds in abstract $L^2$, 1D interval, and $d$-dimensional dyadic settings.
* `MeasureTheory.eWeightedLpNorm_comp_measurableEquiv`,
  `MeasureTheory.memWeightedLp_comp_measurableEquiv_iff`,
  `MeasureTheory.isWeightOn_comp_measurableEquiv_iff`,
  `MeasureTheory.eRealJointApChar_comp_measurableEquiv`,
  `MeasureTheory.eRealFujiiWilsonChar_comp_measurableEquiv`: measure-preserving transport.
-/

@[expose] public section

open Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Weights, weighted measures, and weighted $L^p$ spaces -/

section Weights

variable {X : Type*} [MeasurableSpace X]

/-- A real-valued function `σ` is a weight on `Q₀` relative to `ℬ` and `μ` if it is
`μ.restrict Q₀`-a.e. strongly measurable, strictly positive `μ.restrict Q₀`-a.e., and integrable
on every `Q ∈ ℬ` contained in `Q₀`. -/
def IsWeightOn (μ : Measure X) (ℬ : Set (Set X)) (Q₀ : Set X) (σ : X → ℝ) : Prop :=
  AEStronglyMeasurable σ (μ.restrict Q₀) ∧ (∀ᵐ x ∂μ.restrict Q₀, 0 < σ x) ∧
    ∀ Q ∈ ℬ, Q ⊆ Q₀ → IntegrableOn σ Q μ

/-- Extended weighted measure `∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ`. -/
noncomputable def eWeightMeasure (μ : Measure X) (σ : X → ℝ) (Q : Set X) : ℝ≥0∞ :=
  ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ

/-- Real-valued weighted measure `∫ x in Q, σ x ∂μ`. -/
noncomputable def weightMeasure (μ : Measure X) (σ : X → ℝ) (Q : Set X) : ℝ :=
  ∫ x in Q, σ x ∂μ

/-- The measure `μ` weighted by the nonnegative part of `σ`. -/
noncomputable def weightedMeasure (μ : Measure X) (σ : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (σ x))

/-- Extended weighted $L^p$ norm of `f` on `Q₀` with respect to weight `σ` and measure `μ`. -/
noncomputable def eWeightedLpNorm (μ : Measure X) (Q₀ : Set X) (σ : X → ℝ) (p : ℝ) (f : X → ℝ) :
    ℝ≥0∞ :=
  (∫⁻ x in Q₀, ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal (σ x) ∂μ) ^ (1 / p)

/-- Real-valued weighted $L^p$ norm `(eWeightedLpNorm μ Q₀ σ p f).toReal`. -/
noncomputable def weightedLpNorm (μ : Measure X) (Q₀ : Set X) (σ : X → ℝ) (p : ℝ) (f : X → ℝ) :
    ℝ :=
  (eWeightedLpNorm μ Q₀ σ p f).toReal

/-- Membership of a real-valued function `f` in the weighted $L^p(Q_0, \sigma \, d\mu)$ space. -/
def MemWeightedLp (μ : Measure X) (Q₀ : Set X) (σ : X → ℝ) (p : ℝ) (f : X → ℝ) : Prop :=
  AEStronglyMeasurable f (μ.restrict Q₀) ∧ eWeightedLpNorm μ Q₀ σ p f < ∞

section WeightsAPI
variable {μ : Measure X} {ℬ ℬ₁ ℬ₂ : Set (Set X)} {Q₀ Q : Set X} {σ : X → ℝ}

@[simp, grind =]
theorem isWeightOn_iff : IsWeightOn μ ℬ Q₀ σ ↔
    AEStronglyMeasurable σ (μ.restrict Q₀) ∧ (∀ᵐ x ∂μ.restrict Q₀, 0 < σ x) ∧
      ∀ Q ∈ ℬ, Q ⊆ Q₀ → IntegrableOn σ Q μ := Iff.rfl

theorem IsWeightOn.aestronglyMeasurable (h : IsWeightOn μ ℬ Q₀ σ) :
    AEStronglyMeasurable σ (μ.restrict Q₀) := h.1

theorem IsWeightOn.ae_pos (h : IsWeightOn μ ℬ Q₀ σ) : ∀ᵐ x ∂μ.restrict Q₀, 0 < σ x := h.2.1

theorem IsWeightOn.ae_nonneg (h : IsWeightOn μ ℬ Q₀ σ) : ∀ᵐ x ∂μ.restrict Q₀, 0 ≤ σ x :=
  h.ae_pos.mono fun _ hx ↦ hx.le

theorem IsWeightOn.integrableOn (h : IsWeightOn μ ℬ Q₀ σ) (hQ : Q ∈ ℬ) (hQQ₀ : Q ⊆ Q₀) :
    IntegrableOn σ Q μ := h.2.2 Q hQ hQQ₀

theorem IsWeightOn.mono_family (h : IsWeightOn μ ℬ₂ Q₀ σ) (hℬ : ℬ₁ ⊆ ℬ₂) :
    IsWeightOn μ ℬ₁ Q₀ σ := ⟨h.1, h.2.1, fun Q hQ hQQ₀ ↦ h.2.2 Q (hℬ hQ) hQQ₀⟩

/-- A positive constant function is a weight on `Q₀` whenever every `Q ∈ ℬ` inside `Q₀` has finite
measure. -/
theorem isWeightOn_const {c : ℝ} (hc : 0 < c) (hfin : ∀ Q ∈ ℬ, Q ⊆ Q₀ → μ Q < ∞) :
    IsWeightOn μ ℬ Q₀ (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, .of_forall fun _ ↦ hc,
    fun Q hQ hQQ₀ ↦ integrableOn_const (hfin Q hQ hQQ₀).ne⟩

/-- The zero function is not a weight on any set `Q₀` of nonzero measure. -/
theorem not_isWeightOn_zero (hQ₀ : μ Q₀ ≠ 0) : ¬ IsWeightOn μ ℬ Q₀ (fun _ ↦ 0) := by
  intro h
  have : NeZero (μ.restrict Q₀) := ⟨by simpa [Measure.restrict_eq_zero] using hQ₀⟩
  obtain ⟨_, hx⟩ := h.ae_pos.exists
  exact lt_irrefl 0 hx

@[simp, grind =]
theorem eWeightMeasure_apply (μ : Measure X) (σ : X → ℝ) (Q : Set X) :
    eWeightMeasure μ σ Q = ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ := rfl

@[simp, grind =]
theorem weightMeasure_apply (μ : Measure X) (σ : X → ℝ) (Q : Set X) :
    weightMeasure μ σ Q = ∫ x in Q, σ x ∂μ := rfl

@[simp, grind =]
theorem weightedMeasure_apply (μ : Measure X) (σ : X → ℝ) (hQ : MeasurableSet Q) :
    weightedMeasure μ σ Q = eWeightMeasure μ σ Q := withDensity_apply _ hQ

@[simp, grind =]
theorem eWeightedLpNorm_apply (μ : Measure X) (Q₀ : Set X) (σ : X → ℝ) (p : ℝ) (f : X → ℝ) :
    eWeightedLpNorm μ Q₀ σ p f =
      (∫⁻ x in Q₀, ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal (σ x) ∂μ) ^ (1 / p) := rfl

@[simp, grind =]
theorem weightedLpNorm_apply (μ : Measure X) (Q₀ : Set X) (σ : X → ℝ) (p : ℝ) (f : X → ℝ) :
    weightedLpNorm μ Q₀ σ p f = (eWeightedLpNorm μ Q₀ σ p f).toReal := rfl

@[simp, grind =]
theorem memWeightedLp_iff {p : ℝ} {f : X → ℝ} :
    MemWeightedLp μ Q₀ σ p f ↔
      AEStronglyMeasurable f (μ.restrict Q₀) ∧ eWeightedLpNorm μ Q₀ σ p f < ∞ := Iff.rfl

theorem eWeightMeasure_eq_ofReal_weightMeasure (hσ : IntegrableOn σ Q μ)
    (hσ0 : ∀ᵐ x ∂μ.restrict Q, 0 ≤ σ x) :
    eWeightMeasure μ σ Q = ENNReal.ofReal (weightMeasure μ σ Q) :=
  (ofReal_integral_eq_lintegral_ofReal hσ hσ0).symm

theorem eWeightedLpNorm_rpow (μ : Measure X) (Q₀ : Set X) (σ : X → ℝ) {p : ℝ} (hp : p ≠ 0)
    (f : X → ℝ) :
    eWeightedLpNorm μ Q₀ σ p f ^ p =
      ∫⁻ x in Q₀, ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal (σ x) ∂μ := by
  rw [eWeightedLpNorm_apply, ← ENNReal.rpow_mul, one_div_mul_cancel hp, ENNReal.rpow_one]

theorem eWeightedLpNorm_congr_ae {σ₁ σ₂ f₁ f₂ : X → ℝ} {p : ℝ} (hσ : σ₁ =ᵐ[μ.restrict Q₀] σ₂)
    (hf : f₁ =ᵐ[μ.restrict Q₀] f₂) :
    eWeightedLpNorm μ Q₀ σ₁ p f₁ = eWeightedLpNorm μ Q₀ σ₂ p f₂ := by
  rw [eWeightedLpNorm_apply, eWeightedLpNorm_apply]; congr 1
  exact lintegral_congr_ae <| (hσ.and hf).mono fun _ ⟨hxσ, hxf⟩ ↦ by dsimp only; rw [hxσ, hxf]

theorem eWeightedLpNorm_mono_set {Q₁ Q₂ : Set X} (hQ : Q₁ ⊆ Q₂) (σ : X → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (f : X → ℝ) : eWeightedLpNorm μ Q₁ σ p f ≤ eWeightedLpNorm μ Q₂ σ p f :=
  ENNReal.rpow_le_rpow (lintegral_mono_set hQ) (one_div_nonneg.mpr hp)

theorem weightedLpNorm_nonneg (μ : Measure X) (Q₀ : Set X) (σ : X → ℝ) (p : ℝ) (f : X → ℝ) :
    0 ≤ weightedLpNorm μ Q₀ σ p f := ENNReal.toReal_nonneg

theorem memWeightedLp_zero (μ : Measure X) (Q₀ : Set X) (σ : X → ℝ) {p : ℝ} (hp : 0 < p) :
    MemWeightedLp μ Q₀ σ p (fun _ ↦ 0) :=
  ⟨aestronglyMeasurable_const, by
    simp [eWeightedLpNorm_apply, Real.zero_rpow hp.ne', ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]⟩

theorem memWeightedLp_const {p : ℝ} (hp : 0 < p) (hσ : eWeightMeasure μ σ Q₀ < ∞) (c : ℝ) :
    MemWeightedLp μ Q₀ σ p (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, by
    rw [eWeightedLpNorm_apply, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ.ne)⟩

theorem not_memWeightedLp_const_of_measure_eq_top {p : ℝ} (hp : 0 < p)
    (hσ : eWeightMeasure μ σ Q₀ = ∞) {c : ℝ} (hc : c ≠ 0) :
    ¬ MemWeightedLp μ Q₀ σ p (fun _ ↦ c) := fun h ↦ by
  have hcp : ENNReal.ofReal (|c| ^ p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hc) p)).ne'
  have htop : eWeightedLpNorm μ Q₀ σ p (fun _ ↦ c) = ∞ := by
    rw [eWeightedLpNorm_apply, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← eWeightMeasure_apply, hσ, ENNReal.mul_top hcp, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)]
  exact (lt_irrefl ∞) (htop ▸ h.2)

end WeightsAPI

/-- Positive non-vacuity witness for `IsWeightOn` on `ℝ` with Lebesgue measure. -/
theorem exists_isWeightOn :
    ∃ σ : ℝ → ℝ, IsWeightOn volume {Q : Set ℝ | volume Q < ∞} Set.univ σ :=
  ⟨fun _ ↦ 1, isWeightOn_const one_pos fun _ hQ _ ↦ hQ⟩

/-- Negative non-vacuity witness for `IsWeightOn` on `ℝ` with Lebesgue measure. -/
theorem exists_not_isWeightOn :
    ∃ σ : ℝ → ℝ, ¬ IsWeightOn volume {Q : Set ℝ | volume Q < ∞} Set.univ σ :=
  ⟨fun _ ↦ 0, not_isWeightOn_zero (by simp)⟩

end Weights

/-! ### Localized maximal operators and Fujii–Wilson $A_\infty$ characteristic -/

section FujiiWilson

variable {X : Type*} [MeasurableSpace X]

/-- Localized maximal operator `⨆_{R ∈ ℬ, R ⊆ Q, x ∈ R} ⨍⁻ y in R, σ y ∂μ`. -/
noncomputable def eLocalMaximal (μ : Measure X) (ℬ : Set (Set X)) (Q : Set X) (σ : X → ℝ≥0∞)
    (x : X) : ℝ≥0∞ := ⨆ (R ∈ ℬ) (_ : R ⊆ Q) (_ : x ∈ R), ⨍⁻ y in R, σ y ∂μ

/-- Real-valued wrapper for `eLocalMaximal` using `ENNReal.ofReal ∘ σ`. -/
noncomputable def eRealLocalMaximal (μ : Measure X) (ℬ : Set (Set X)) (Q : Set X) (σ : X → ℝ)
    (x : X) : ℝ≥0∞ := eLocalMaximal μ ℬ Q (fun y ↦ ENNReal.ofReal (σ y)) x

/-- The Fujii–Wilson ratio `(∫⁻ x in Q, σ x ∂μ)⁻¹ * ∫⁻ x in Q, M_{Q, ℬ} σ x ∂μ` on `Q`. -/
noncomputable def eFujiiWilsonTerm (μ : Measure X) (ℬ : Set (Set X)) (Q : Set X) (σ : X → ℝ≥0∞) :
    ℝ≥0∞ := (∫⁻ x in Q, σ x ∂μ)⁻¹ * ∫⁻ x in Q, eLocalMaximal μ ℬ Q σ x ∂μ

/-- Extended Fujii–Wilson $A_\infty$ characteristic `⨆ Q ∈ ℬ, eFujiiWilsonTerm μ ℬ Q σ`. -/
noncomputable def eFujiiWilsonChar (μ : Measure X) (ℬ : Set (Set X)) (σ : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ Q ∈ ℬ, eFujiiWilsonTerm μ ℬ Q σ

/-- Extended Fujii–Wilson $A_\infty$ characteristic for a real-valued weight `σ`. -/
noncomputable def eRealFujiiWilsonChar (μ : Measure X) (ℬ : Set (Set X)) (σ : X → ℝ) : ℝ≥0∞ :=
  eFujiiWilsonChar μ ℬ (fun x ↦ ENNReal.ofReal (σ x))

/-- Real-valued Fujii–Wilson $A_\infty$ characteristic `(eRealFujiiWilsonChar μ ℬ σ).toReal`. -/
noncomputable def fujiiWilsonChar (μ : Measure X) (ℬ : Set (Set X)) (σ : X → ℝ) : ℝ :=
  (eRealFujiiWilsonChar μ ℬ σ).toReal

/-- Quantitative Fujii–Wilson $A_\infty$ predicate `eFujiiWilsonChar μ ℬ σ ≤ K`. -/
def IsFujiiWilsonAInfty (μ : Measure X) (ℬ : Set (Set X)) (σ : X → ℝ≥0∞) (K : ℝ≥0∞) : Prop :=
  eFujiiWilsonChar μ ℬ σ ≤ K

section FujiiWilsonAPI
variable {μ : Measure X} {ℬ ℬ₁ ℬ₂ : Set (Set X)} {Q R : Set X}

@[simp, grind =]
theorem eLocalMaximal_apply (μ : Measure X) (ℬ : Set (Set X)) (Q : Set X) (σ : X → ℝ≥0∞) (x : X) :
    eLocalMaximal μ ℬ Q σ x = ⨆ (R ∈ ℬ) (_ : R ⊆ Q) (_ : x ∈ R), ⨍⁻ y in R, σ y ∂μ := rfl

@[simp, grind =]
theorem eRealLocalMaximal_apply (μ : Measure X) (ℬ : Set (Set X)) (Q : Set X) (σ : X → ℝ)
    (x : X) :
    eRealLocalMaximal μ ℬ Q σ x = eLocalMaximal μ ℬ Q (fun y ↦ ENNReal.ofReal (σ y)) x := rfl

@[simp, grind =]
theorem eFujiiWilsonTerm_apply (μ : Measure X) (ℬ : Set (Set X)) (Q : Set X) (σ : X → ℝ≥0∞) :
    eFujiiWilsonTerm μ ℬ Q σ =
      (∫⁻ x in Q, σ x ∂μ)⁻¹ * ∫⁻ x in Q, eLocalMaximal μ ℬ Q σ x ∂μ := rfl

@[simp, grind =]
theorem eFujiiWilsonChar_apply (μ : Measure X) (ℬ : Set (Set X)) (σ : X → ℝ≥0∞) :
    eFujiiWilsonChar μ ℬ σ = ⨆ Q ∈ ℬ, eFujiiWilsonTerm μ ℬ Q σ := rfl

@[simp, grind =]
theorem eRealFujiiWilsonChar_apply (μ : Measure X) (ℬ : Set (Set X)) (σ : X → ℝ) :
    eRealFujiiWilsonChar μ ℬ σ = eFujiiWilsonChar μ ℬ (fun x ↦ ENNReal.ofReal (σ x)) := rfl

@[simp, grind =]
theorem fujiiWilsonChar_apply (μ : Measure X) (ℬ : Set (Set X)) (σ : X → ℝ) :
    fujiiWilsonChar μ ℬ σ = (eRealFujiiWilsonChar μ ℬ σ).toReal := rfl

@[simp, grind =]
theorem isFujiiWilsonAInfty_iff {σ : X → ℝ≥0∞} {K : ℝ≥0∞} :
    IsFujiiWilsonAInfty μ ℬ σ K ↔ eFujiiWilsonChar μ ℬ σ ≤ K := Iff.rfl

theorem eLocalMaximal_of_notMem {σ : X → ℝ≥0∞} {x : X} (hx : x ∉ Q) :
    eLocalMaximal μ ℬ Q σ x = 0 :=
  le_zero_iff.mp <| iSup₂_le fun _ _ ↦ iSup₂_le fun hRQ hxR ↦ absurd (hRQ hxR) hx

theorem setLAverage_le_eLocalMaximal (σ : X → ℝ≥0∞) {x : X} (hR : R ∈ ℬ) (hRQ : R ⊆ Q)
    (hxR : x ∈ R) : ⨍⁻ y in R, σ y ∂μ ≤ eLocalMaximal μ ℬ Q σ x :=
  le_iSup_of_le R <| le_iSup_of_le hR <| le_iSup_of_le hRQ <| le_iSup_of_le hxR le_rfl

theorem setLAverage_self_le_eLocalMaximal (σ : X → ℝ≥0∞) {x : X} (hQ : Q ∈ ℬ) (hxQ : x ∈ Q) :
    ⨍⁻ y in Q, σ y ∂μ ≤ eLocalMaximal μ ℬ Q σ x := setLAverage_le_eLocalMaximal σ hQ subset_rfl hxQ

theorem setLIntegral_le_setLIntegral_eLocalMaximal (σ : X → ℝ≥0∞) (hQ : Q ∈ ℬ)
    (hQm : NullMeasurableSet Q μ) (hQ_top : μ Q ≠ ∞) :
    ∫⁻ x in Q, σ x ∂μ ≤ ∫⁻ x in Q, eLocalMaximal μ ℬ Q σ x ∂μ := by
  calc ∫⁻ x in Q, σ x ∂μ = ∫⁻ _ in Q, ⨍⁻ y in Q, σ y ∂μ ∂μ := by
        rw [setLIntegral_const, mul_comm, measure_mul_setLAverage _ hQ_top]
    _ ≤ ∫⁻ x in Q, eLocalMaximal μ ℬ Q σ x ∂μ :=
        lintegral_mono_ae <| (ae_restrict_mem₀ hQm).mono fun _ hx ↦
          setLAverage_self_le_eLocalMaximal σ hQ hx

theorem one_le_eFujiiWilsonTerm {σ : X → ℝ≥0∞} (hQ : Q ∈ ℬ) (hQm : NullMeasurableSet Q μ)
    (hQ_top : μ Q ≠ ∞) (hσ0 : ∫⁻ x in Q, σ x ∂μ ≠ 0) (hσ_top : ∫⁻ x in Q, σ x ∂μ ≠ ∞) :
    1 ≤ eFujiiWilsonTerm μ ℬ Q σ := by
  rw [eFujiiWilsonTerm_apply, ← ENNReal.inv_mul_cancel hσ0 hσ_top]
  exact mul_le_mul_right (setLIntegral_le_setLIntegral_eLocalMaximal σ hQ hQm hQ_top) _

theorem one_le_eFujiiWilsonChar {σ : X → ℝ≥0∞} (hQ : Q ∈ ℬ) (hQm : NullMeasurableSet Q μ)
    (hQ_top : μ Q ≠ ∞) (hσ0 : ∫⁻ x in Q, σ x ∂μ ≠ 0) (hσ_top : ∫⁻ x in Q, σ x ∂μ ≠ ∞) :
    1 ≤ eFujiiWilsonChar μ ℬ σ :=
  (one_le_eFujiiWilsonTerm hQ hQm hQ_top hσ0 hσ_top).trans <|
    le_iSup₂ (f := fun Q (_ : Q ∈ ℬ) ↦ eFujiiWilsonTerm μ ℬ Q σ) Q hQ

theorem one_le_eRealFujiiWilsonChar {σ : X → ℝ} (hQ : Q ∈ ℬ) (hQm : NullMeasurableSet Q μ)
    (hQ_top : μ Q ≠ ∞) (hσ0 : ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ ≠ 0)
    (hσ_top : ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ ≠ ∞) :
    1 ≤ eRealFujiiWilsonChar μ ℬ σ := one_le_eFujiiWilsonChar hQ hQm hQ_top hσ0 hσ_top

theorem one_le_fujiiWilsonChar {σ : X → ℝ} (hQ : Q ∈ ℬ) (hQm : NullMeasurableSet Q μ)
    (hQ_top : μ Q ≠ ∞) (hσ0 : ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ ≠ 0)
    (hσ_top : ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ ≠ ∞)
    (hfin : eRealFujiiWilsonChar μ ℬ σ ≠ ∞) : 1 ≤ fujiiWilsonChar μ ℬ σ := by
  rw [fujiiWilsonChar_apply, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono hfin (one_le_eRealFujiiWilsonChar hQ hQm hQ_top hσ0 hσ_top)

theorem eLocalMaximal_mono_family (hℬ : ℬ₁ ⊆ ℬ₂) (Q : Set X) (σ : X → ℝ≥0∞) (x : X) :
    eLocalMaximal μ ℬ₁ Q σ x ≤ eLocalMaximal μ ℬ₂ Q σ x :=
  iSup₂_le fun _ hR ↦ iSup₂_le fun hRQ hxR ↦ setLAverage_le_eLocalMaximal σ (hℬ hR) hRQ hxR

theorem eFujiiWilsonTerm_mono_family (hℬ : ℬ₁ ⊆ ℬ₂) (Q : Set X) (σ : X → ℝ≥0∞) :
    eFujiiWilsonTerm μ ℬ₁ Q σ ≤ eFujiiWilsonTerm μ ℬ₂ Q σ := by
  rw [eFujiiWilsonTerm_apply, eFujiiWilsonTerm_apply]; gcongr
  exact eLocalMaximal_mono_family hℬ Q σ _

theorem eFujiiWilsonChar_mono_family (hℬ : ℬ₁ ⊆ ℬ₂) (σ : X → ℝ≥0∞) :
    eFujiiWilsonChar μ ℬ₁ σ ≤ eFujiiWilsonChar μ ℬ₂ σ :=
  iSup₂_le fun Q hQ ↦ (eFujiiWilsonTerm_mono_family hℬ Q σ).trans <|
    le_iSup₂ (f := fun Q (_ : Q ∈ ℬ₂) ↦ eFujiiWilsonTerm μ ℬ₂ Q σ) Q (hℬ hQ)

theorem eRealFujiiWilsonChar_mono_family (hℬ : ℬ₁ ⊆ ℬ₂) (σ : X → ℝ) :
    eRealFujiiWilsonChar μ ℬ₁ σ ≤ eRealFujiiWilsonChar μ ℬ₂ σ := eFujiiWilsonChar_mono_family hℬ _

theorem eLocalMaximal_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (σ : X → ℝ≥0∞) (x : X) :
    eLocalMaximal μ ℬ Q (fun y ↦ c * σ y) x = c * eLocalMaximal μ ℬ Q σ x := by
  rw [eLocalMaximal_apply, eLocalMaximal_apply]
  simp_rw [TauCeti.laverage_const_mul hc, ENNReal.mul_iSup]

theorem eFujiiWilsonTerm_const_mul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (σ : X → ℝ≥0∞) :
    eFujiiWilsonTerm μ ℬ Q (fun y ↦ c * σ y) = eFujiiWilsonTerm μ ℬ Q σ := by
  rw [eFujiiWilsonTerm_apply, eFujiiWilsonTerm_apply]; simp_rw [eLocalMaximal_const_mul hc]
  rw [lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hc,
    ENNReal.mul_inv (.inl hc0) (.inl hc), mul_comm c⁻¹, mul_assoc, ← mul_assoc c⁻¹ c,
    ENNReal.inv_mul_cancel hc0 hc, one_mul]

theorem eFujiiWilsonChar_const_mul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (σ : X → ℝ≥0∞) :
    eFujiiWilsonChar μ ℬ (fun y ↦ c * σ y) = eFujiiWilsonChar μ ℬ σ :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ eFujiiWilsonTerm_const_mul hc0 hc σ

theorem eRealFujiiWilsonChar_const_mul {c : ℝ} (hc : 0 < c) (σ : X → ℝ) :
    eRealFujiiWilsonChar μ ℬ (fun y ↦ c * σ y) = eRealFujiiWilsonChar μ ℬ σ := by
  simpa [eRealFujiiWilsonChar_apply, ENNReal.ofReal_mul hc.le] using
    eFujiiWilsonChar_const_mul (μ := μ) (ℬ := ℬ)
      (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top (fun x ↦ ENNReal.ofReal (σ x))

theorem eLocalMaximal_congr_ae {σ₁ σ₂ : X → ℝ≥0∞} (h : σ₁ =ᵐ[μ] σ₂) (x : X) :
    eLocalMaximal μ ℬ Q σ₁ x = eLocalMaximal μ ℬ Q σ₂ x :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    laverage_congr (ae_restrict_of_ae h)

theorem eFujiiWilsonChar_congr_ae {σ₁ σ₂ : X → ℝ≥0∞} (h : σ₁ =ᵐ[μ] σ₂) :
    eFujiiWilsonChar μ ℬ σ₁ = eFujiiWilsonChar μ ℬ σ₂ :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [eFujiiWilsonTerm_apply, eFujiiWilsonTerm_apply, lintegral_congr_ae (ae_restrict_of_ae h)]
    simp_rw [eLocalMaximal_congr_ae h]

theorem eRealFujiiWilsonChar_congr_ae {σ₁ σ₂ : X → ℝ} (h : σ₁ =ᵐ[μ] σ₂) :
    eRealFujiiWilsonChar μ ℬ σ₁ = eRealFujiiWilsonChar μ ℬ σ₂ :=
  eFujiiWilsonChar_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)

end FujiiWilsonAPI

private theorem setLAverage_const_le (μ : Measure X) (R : Set X) (c : ℝ≥0∞) :
    ⨍⁻ _ in R, c ∂μ ≤ c := by
  rw [setLAverage_eq, setLIntegral_const]; exact ENNReal.div_le_of_le_mul le_rfl

/-- Any constant weight satisfies `IsFujiiWilsonAInfty` with constant `1` on any family `ℬ`. -/
theorem isFujiiWilsonAInfty_const (μ : Measure X) (ℬ : Set (Set X)) (c : ℝ≥0∞) :
    IsFujiiWilsonAInfty μ ℬ (fun _ ↦ c) 1 := iSup₂_le fun Q _ ↦ by
  rw [eFujiiWilsonTerm_apply, setLIntegral_const]
  calc (c * μ Q)⁻¹ * ∫⁻ x in Q, eLocalMaximal μ ℬ Q (fun _ ↦ c) x ∂μ
      ≤ (c * μ Q)⁻¹ * (c * μ Q) := by
        rw [← setLIntegral_const]; gcongr
        exact iSup₂_le fun R _ ↦ iSup₂_le fun _ _ ↦ setLAverage_const_le μ R c
    _ ≤ 1 := ENNReal.inv_mul_le_one (c * μ Q)

/-- Negative non-vacuity witness for `IsFujiiWilsonAInfty` on `ℝ` with Lebesgue measure. -/
theorem not_isFujiiWilsonAInfty_const_of_lt_one {K : ℝ≥0∞} (hK : K < 1) :
    ¬ IsFujiiWilsonAInfty (volume : Measure ℝ) {Set.Ico (0 : ℝ) 1} (fun _ ↦ 1) K :=
  not_le.mpr <| hK.trans_le <| one_le_eFujiiWilsonChar (Q := Set.Ico 0 1) (Set.mem_singleton _)
    measurableSet_Ico.nullMeasurableSet (by simp) (by simp) (by simp)

end FujiiWilson

/-! ### Joint two-weight Muckenhoupt $A_p$ and family one-weight $A_p$ -/

section DualWeight
variable {X : Type*}

/-- The dual Muckenhoupt weight `w ^ (-(1 / (p - 1)))` associated to `w` and `p`. -/
noncomputable def dualWeight (p : ℝ) (w : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := (w x) ^ (-(1 / (p - 1)))

@[simp, grind =]
theorem dualWeight_apply (p : ℝ) (w : X → ℝ≥0∞) (x : X) :
    dualWeight p w x = (w x) ^ (-(1 / (p - 1))) := rfl
end DualWeight

section JointAp

variable {X : Type*} [MeasurableSpace X]

/-- Single-set joint Muckenhoupt $A_p$ pairing
`(⨍⁻ x in Q, w x ∂μ) * (⨍⁻ x in Q, σ x ∂μ) ^ (p - 1)`. -/
noncomputable def eJointApTerm (μ : Measure X) (Q : Set X) (w σ : X → ℝ≥0∞) (p : ℝ) : ℝ≥0∞ :=
  (⨍⁻ x in Q, w x ∂μ) * (⨍⁻ x in Q, σ x ∂μ) ^ (p - 1)

/-- Extended joint two-weight Muckenhoupt $A_p$ characteristic over a family `ℬ`. -/
noncomputable def eJointApChar (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ≥0∞) (p : ℝ) :
    ℝ≥0∞ := ⨆ Q ∈ ℬ, eJointApTerm μ Q w σ p

/-- Single-set extended joint Muckenhoupt $A_p$ pairing for real-valued weights. -/
noncomputable def eRealJointApTerm (μ : Measure X) (Q : Set X) (w σ : X → ℝ) (p : ℝ) : ℝ≥0∞ :=
  eJointApTerm μ Q (fun x ↦ ENNReal.ofReal (w x)) (fun x ↦ ENNReal.ofReal (σ x)) p

/-- Real-valued single-set joint Muckenhoupt $A_p$ pairing. -/
noncomputable def jointApTerm (μ : Measure X) (Q : Set X) (w σ : X → ℝ) (p : ℝ) : ℝ :=
  (eRealJointApTerm μ Q w σ p).toReal

/-- Extended joint two-weight Muckenhoupt $A_p$ characteristic for real-valued weights. -/
noncomputable def eRealJointApChar (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ) (p : ℝ) :
    ℝ≥0∞ := eJointApChar μ ℬ (fun x ↦ ENNReal.ofReal (w x)) (fun x ↦ ENNReal.ofReal (σ x)) p

/-- Real-valued joint two-weight Muckenhoupt $A_p$ characteristic over a family `ℬ`. -/
noncomputable def jointApChar (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ) (p : ℝ) : ℝ :=
  (eRealJointApChar μ ℬ w σ p).toReal

/-- Family one-weight Muckenhoupt $A_p$ characteristic `eJointApChar μ ℬ w (dualWeight p w) p`. -/
noncomputable def eFamilyApChar (μ : Measure X) (ℬ : Set (Set X)) (w : X → ℝ≥0∞) (p : ℝ) :
    ℝ≥0∞ := eJointApChar μ ℬ w (dualWeight p w) p

/-- Quantitative joint two-weight Muckenhoupt $A_p$ predicate `eJointApChar μ ℬ w σ p ≤ K`. -/
def IsJointMuckenhouptAp (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ≥0∞) (p : ℝ)
    (K : ℝ≥0∞) : Prop := eJointApChar μ ℬ w σ p ≤ K

section JointApAPI
variable {μ : Measure X} {ℬ ℬ₁ ℬ₂ : Set (Set X)}

@[simp, grind =]
theorem eJointApTerm_apply (μ : Measure X) (Q : Set X) (w σ : X → ℝ≥0∞) (p : ℝ) :
    eJointApTerm μ Q w σ p = (⨍⁻ x in Q, w x ∂μ) * (⨍⁻ x in Q, σ x ∂μ) ^ (p - 1) := rfl

@[simp, grind =]
theorem eJointApChar_apply (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ≥0∞) (p : ℝ) :
    eJointApChar μ ℬ w σ p = ⨆ Q ∈ ℬ, eJointApTerm μ Q w σ p := rfl

@[simp, grind =]
theorem eRealJointApTerm_apply (μ : Measure X) (Q : Set X) (w σ : X → ℝ) (p : ℝ) :
    eRealJointApTerm μ Q w σ p =
      eJointApTerm μ Q (fun x ↦ ENNReal.ofReal (w x)) (fun x ↦ ENNReal.ofReal (σ x)) p := rfl

@[simp, grind =]
theorem jointApTerm_apply (μ : Measure X) (Q : Set X) (w σ : X → ℝ) (p : ℝ) :
    jointApTerm μ Q w σ p = (eRealJointApTerm μ Q w σ p).toReal := rfl

@[simp, grind =]
theorem eRealJointApChar_apply (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ) (p : ℝ) :
    eRealJointApChar μ ℬ w σ p =
      eJointApChar μ ℬ (fun x ↦ ENNReal.ofReal (w x)) (fun x ↦ ENNReal.ofReal (σ x)) p := rfl

@[simp, grind =]
theorem jointApChar_apply (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ) (p : ℝ) :
    jointApChar μ ℬ w σ p = (eRealJointApChar μ ℬ w σ p).toReal := rfl

@[simp, grind =]
theorem eFamilyApChar_apply (μ : Measure X) (ℬ : Set (Set X)) (w : X → ℝ≥0∞) (p : ℝ) :
    eFamilyApChar μ ℬ w p = eJointApChar μ ℬ w (dualWeight p w) p := rfl

@[simp, grind =]
theorem isJointMuckenhouptAp_iff {w σ : X → ℝ≥0∞} {p : ℝ} {K : ℝ≥0∞} :
    IsJointMuckenhouptAp μ ℬ w σ p K ↔ eJointApChar μ ℬ w σ p ≤ K := Iff.rfl

theorem eJointApChar_le_iff {w σ : X → ℝ≥0∞} {p : ℝ} {K : ℝ≥0∞} :
    eJointApChar μ ℬ w σ p ≤ K ↔ ∀ Q ∈ ℬ, eJointApTerm μ Q w σ p ≤ K := by
  rw [eJointApChar_apply]; simp only [iSup_le_iff]

theorem eRealJointApChar_le_iff {w σ : X → ℝ} {p : ℝ} {K : ℝ≥0∞} :
    eRealJointApChar μ ℬ w σ p ≤ K ↔ ∀ Q ∈ ℬ, eRealJointApTerm μ Q w σ p ≤ K := eJointApChar_le_iff

theorem eJointApChar_mono_family (hℬ : ℬ₁ ⊆ ℬ₂) (w σ : X → ℝ≥0∞) (p : ℝ) :
    eJointApChar μ ℬ₁ w σ p ≤ eJointApChar μ ℬ₂ w σ p :=
  eJointApChar_le_iff.mpr fun Q hQ ↦ eJointApChar_le_iff.mp le_rfl Q (hℬ hQ)

theorem eRealJointApChar_mono_family (hℬ : ℬ₁ ⊆ ℬ₂) (w σ : X → ℝ) (p : ℝ) :
    eRealJointApChar μ ℬ₁ w σ p ≤ eRealJointApChar μ ℬ₂ w σ p := eJointApChar_mono_family hℬ _ _ p

/-- Conjugate-exponent duality identity for `eJointApTerm`. -/
theorem eJointApTerm_conjExponent (μ : Measure X) (Q : Set X) (w σ : X → ℝ≥0∞) {p : ℝ}
    (hp : 1 < p) :
    eJointApTerm μ Q σ w (p / (p - 1)) = eJointApTerm μ Q w σ p ^ (p / (p - 1) - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp [hp1.ne']; ring
  rw [eJointApTerm_apply, eJointApTerm_apply,
    ENNReal.mul_rpow_of_nonneg _ _ (hq1 ▸ (one_div_pos.mpr hp1).le), ← ENNReal.rpow_mul, hq1,
    mul_one_div_cancel hp1.ne', ENNReal.rpow_one, mul_comm]

/-- Conjugate-exponent duality identity for `eJointApChar`. -/
theorem eJointApChar_conjExponent (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ≥0∞) {p : ℝ}
    (hp : 1 < p) :
    eJointApChar μ ℬ σ w (p / (p - 1)) = eJointApChar μ ℬ w σ p ^ (p / (p - 1) - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1_pos : 0 < p / (p - 1) - 1 := by
    rw [show p / (p - 1) - 1 = 1 / (p - 1) by field_simp [hp1.ne']; ring]; exact one_div_pos.mpr hp1
  refine le_antisymm (eJointApChar_le_iff.mpr fun Q hQ ↦ ?_)
    ((ENNReal.rpow_le_rpow_iff (inv_pos.mpr hq1_pos)).mp ?_)
  · rw [eJointApTerm_conjExponent μ Q w σ hp]
    exact ENNReal.rpow_le_rpow (eJointApChar_le_iff.mp le_rfl Q hQ) hq1_pos.le
  · rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq1_pos.ne', ENNReal.rpow_one, eJointApChar_le_iff]
    intro Q hQ
    have hle := ENNReal.rpow_le_rpow
      (eJointApTerm_conjExponent μ Q w σ hp ▸ eJointApChar_le_iff.mp le_rfl Q hQ)
      (inv_pos.mpr hq1_pos).le
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hq1_pos.ne', ENNReal.rpow_one] at hle

theorem eRealJointApChar_conjExponent (μ : Measure X) (ℬ : Set (Set X)) (w σ : X → ℝ) {p : ℝ}
    (hp : 1 < p) :
    eRealJointApChar μ ℬ σ w (p / (p - 1)) = eRealJointApChar μ ℬ w σ p ^ (p / (p - 1) - 1) :=
  eJointApChar_conjExponent μ ℬ _ _ hp

theorem eJointApTerm_const_mul_left (μ : Measure X) (Q : Set X) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (w σ : X → ℝ≥0∞) (p : ℝ) :
    eJointApTerm μ Q (fun x ↦ c * w x) σ p = c * eJointApTerm μ Q w σ p := by
  rw [eJointApTerm_apply, eJointApTerm_apply, TauCeti.laverage_const_mul hc, mul_assoc]

theorem eJointApChar_const_mul_left (μ : Measure X) (ℬ : Set (Set X)) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (w σ : X → ℝ≥0∞) (p : ℝ) :
    eJointApChar μ ℬ (fun x ↦ c * w x) σ p = c * eJointApChar μ ℬ w σ p := by
  rw [eJointApChar_apply, eJointApChar_apply]
  simp_rw [eJointApTerm_const_mul_left μ _ hc, ENNReal.mul_iSup]

theorem eJointApTerm_const_mul_right (μ : Measure X) (Q : Set X) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (w σ : X → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eJointApTerm μ Q w (fun x ↦ c * σ x) p = c ^ (p - 1) * eJointApTerm μ Q w σ p := by
  rw [eJointApTerm_apply, eJointApTerm_apply, TauCeti.laverage_const_mul hc,
    ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hp.le), mul_left_comm]

theorem eJointApChar_const_mul_right (μ : Measure X) (ℬ : Set (Set X)) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (w σ : X → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eJointApChar μ ℬ w (fun x ↦ c * σ x) p = c ^ (p - 1) * eJointApChar μ ℬ w σ p := by
  rw [eJointApChar_apply, eJointApChar_apply]
  simp_rw [eJointApTerm_const_mul_right μ _ hc _ _ hp, ENNReal.mul_iSup]

theorem eRealJointApChar_const_mul_left (μ : Measure X) (ℬ : Set (Set X)) {c : ℝ} (hc : 0 ≤ c)
    (w σ : X → ℝ) (p : ℝ) :
    eRealJointApChar μ ℬ (fun x ↦ c * w x) σ p = ENNReal.ofReal c * eRealJointApChar μ ℬ w σ p := by
  simpa [eRealJointApChar_apply, ENNReal.ofReal_mul hc] using
    eJointApChar_const_mul_left μ ℬ ENNReal.ofReal_ne_top
      (fun x ↦ ENNReal.ofReal (w x)) (fun x ↦ ENNReal.ofReal (σ x)) p

theorem eRealJointApChar_const_mul_right (μ : Measure X) (ℬ : Set (Set X)) {c : ℝ} (hc : 0 ≤ c)
    (w σ : X → ℝ) {p : ℝ} (hp : 1 < p) :
    eRealJointApChar μ ℬ w (fun x ↦ c * σ x) p =
      ENNReal.ofReal c ^ (p - 1) * eRealJointApChar μ ℬ w σ p := by
  simpa [eRealJointApChar_apply, ENNReal.ofReal_mul hc] using
    eJointApChar_const_mul_right μ ℬ ENNReal.ofReal_ne_top
      (fun x ↦ ENNReal.ofReal (w x)) (fun x ↦ ENNReal.ofReal (σ x)) hp

theorem eJointApChar_congr_ae {w₁ w₂ σ₁ σ₂ : X → ℝ≥0∞} (hw : w₁ =ᵐ[μ] w₂) (hσ : σ₁ =ᵐ[μ] σ₂)
    (p : ℝ) : eJointApChar μ ℬ w₁ σ₁ p = eJointApChar μ ℬ w₂ σ₂ p :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [eJointApTerm_apply, eJointApTerm_apply, laverage_congr (ae_restrict_of_ae hw),
      laverage_congr (ae_restrict_of_ae hσ)]

theorem eRealJointApChar_congr_ae {w₁ w₂ σ₁ σ₂ : X → ℝ} (hw : w₁ =ᵐ[μ] w₂) (hσ : σ₁ =ᵐ[μ] σ₂)
    (p : ℝ) : eRealJointApChar μ ℬ w₁ σ₁ p = eRealJointApChar μ ℬ w₂ σ₂ p :=
  eJointApChar_congr_ae (hw.mono fun _ h ↦ congrArg ENNReal.ofReal h)
    (hσ.mono fun _ h ↦ congrArg ENNReal.ofReal h) p

theorem eFamilyApChar_congr_ae {w₁ w₂ : X → ℝ≥0∞} (hw : w₁ =ᵐ[μ] w₂) (p : ℝ) :
    eFamilyApChar μ ℬ w₁ p = eFamilyApChar μ ℬ w₂ p :=
  eJointApChar_congr_ae hw (hw.mono fun _ hx ↦ by simp [dualWeight_apply, hx]) p

theorem eFamilyApChar_mono_family (hℬ : ℬ₁ ⊆ ℬ₂) (w : X → ℝ≥0∞) (p : ℝ) :
    eFamilyApChar μ ℬ₁ w p ≤ eFamilyApChar μ ℬ₂ w p :=
  eJointApChar_mono_family hℬ w (dualWeight p w) p

/-- Scale invariance of `eFamilyApChar` under multiplication by a positive finite constant for
`1 < p`. -/
theorem eFamilyApChar_const_mul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (w : X → ℝ≥0∞) {p : ℝ}
    (hp : 1 < p) : eFamilyApChar μ ℬ (fun x ↦ c * w x) p = eFamilyApChar μ ℬ w p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hneg : -(1 / (p - 1)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hp1)
  have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc0
  have hdual : dualWeight p (fun x ↦ c * w x) =
      fun x ↦ c ^ (-(1 / (p - 1))) * dualWeight p w x := funext fun x ↦ by
    rw [dualWeight_apply, dualWeight_apply]
    rcases eq_or_ne (w x) 0 with h0 | h0
    · rw [h0, mul_zero, ENNReal.zero_rpow_of_neg hneg,
        ENNReal.mul_top (ENNReal.rpow_pos hc_pos hc).ne']
    · rcases eq_or_ne (w x) ∞ with htop | htop
      · rw [htop, ENNReal.mul_top hc0, ENNReal.top_rpow_of_neg hneg, mul_zero]
      · exact ENNReal.mul_rpow_of_ne_top hc htop _
  have hc_pow_ne : c ^ (-(1 / (p - 1))) ≠ ∞ := by
    rw [ENNReal.rpow_neg]; exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hc_pos hc).ne'
  rw [eFamilyApChar_apply, eFamilyApChar_apply, hdual, eJointApChar_const_mul_left μ ℬ hc,
    eJointApChar_const_mul_right μ ℬ hc_pow_ne _ _ hp, ← mul_assoc, ← ENNReal.rpow_mul, neg_mul,
    one_div_mul_cancel hp1.ne', ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc0 hc, one_mul]

end JointApAPI

/-- Exact bridge between `eFamilyApChar` over finite positive-measure open balls and
`MeasureTheory.muckenhouptApChar`. -/
theorem eFamilyApChar_ball_eq_muckenhouptApChar {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (μ : Measure Y) (w : Y → ℝ≥0∞) (p : ℝ) :
    eFamilyApChar μ {B : Set Y | ∃ (x : Y) (r : ℝ), 0 < r ∧ μ (ball x r) ≠ 0 ∧
      μ (ball x r) ≠ ∞ ∧ B = ball x r} w p = muckenhouptApChar μ p w := by
  refine le_antisymm ?_ (muckenhouptApChar_le_iff.mpr fun x r hr h0 htop ↦ ?_)
  · rw [eFamilyApChar_apply, eJointApChar_le_iff]
    rintro B ⟨x, r, hr, h0, htop, rfl⟩
    simpa only [eJointApTerm_apply, dualWeight_apply, neg_div] using
      mul_setLAverage_rpow_le_muckenhouptApChar p w hr h0 htop
  · simpa only [eJointApTerm_apply, dualWeight_apply, neg_div] using
      eJointApChar_le_iff.mp (le_refl (eFamilyApChar μ _ w p)) (ball x r)
        (show ball x r ∈ {B : Set Y | ∃ (x : Y) (r : ℝ), 0 < r ∧ μ (ball x r) ≠ 0 ∧
          μ (ball x r) ≠ ∞ ∧ B = ball x r} from ⟨x, r, hr, h0, htop, rfl⟩)

/-- Positive non-vacuity witness for `IsJointMuckenhouptAp`. -/
theorem isJointMuckenhouptAp_const_one (μ : Measure X) (ℬ : Set (Set X)) {p : ℝ} (hp : 1 < p) :
    IsJointMuckenhouptAp μ ℬ (fun _ ↦ 1) (fun _ ↦ 1) p 1 := by
  rw [isJointMuckenhouptAp_iff, eJointApChar_le_iff]
  intro Q _
  have h1 : ⨍⁻ _ in Q, (1 : ℝ≥0∞) ∂μ ≤ 1 := setLAverage_const_le μ Q 1
  simpa using mul_le_mul' h1 (ENNReal.rpow_le_rpow h1 (sub_nonneg.mpr hp.le))

/-- Negative non-vacuity witness for `IsJointMuckenhouptAp` on `ℝ` with Lebesgue measure. -/
theorem not_isJointMuckenhouptAp_const_one_of_lt_one {p : ℝ} {K : ℝ≥0∞} (hK : K < 1) :
    ¬ IsJointMuckenhouptAp (volume : Measure ℝ) {Set.Ico (0 : ℝ) 1}
      (fun _ ↦ 1) (fun _ ↦ 1) p K := fun h ↦ by
  have hterm := (eJointApChar_le_iff.mp h) (Set.Ico 0 1) (Set.mem_singleton _)
  rw [eJointApTerm_apply, setLAverage_const (by simp) (by simp), ENNReal.one_rpow, mul_one] at hterm
  exact not_le.mpr hK hterm

end JointAp

/-! ### Nazarov–Petermichl–Treil–Volberg bound (`[Convex]` Lemma 4.1) -/

section NPTV

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise average inequality at the heart of Nazarov–Petermichl–Treil–Volberg's bound
`[σ]_{A_∞} ≲ [σ]_{A_p}`: on a set `R` of finite positive measure where `0 < σ < ∞` a.e.,
`⨍⁻_R σ ≤ [σ, σ^{-1/(p-1)}]_{A_p, R} * (⨍⁻_R σ^{1/2}) ^ 2`. -/
theorem setLAverage_le_eJointApTerm_dualWeight_mul_sq_rpow_half {μ : Measure X} {R : Set X}
    {σ : X → ℝ≥0∞} {p : ℝ} (hp : 1 < p) (hR0 : 0 < μ R) (hR_top : μ R ≠ ∞)
    (hσm : AEMeasurable σ (μ.restrict R)) (hσ : ∀ᵐ x ∂μ.restrict R, 0 < σ x ∧ σ x < ∞) :
    ⨍⁻ y in R, σ y ∂μ ≤
      eJointApTerm μ R σ (dualWeight p σ) p * (⨍⁻ y in R, (σ y) ^ (1 / 2 : ℝ) ∂μ) ^ (2 : ℝ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_add : 0 < p + 1 := by linarith
  have hconj : Real.HolderConjugate ((p + 1) / 2) ((p + 1) / (p - 1)) :=
    Real.holderConjugate_iff.mpr ⟨by linarith, by field_simp [hp1.ne', hp_add.ne']; ring⟩
  set ν := μ.restrict R
  have hνR : ν univ = μ R := Measure.restrict_apply_univ R
  have hν0 : ν univ ≠ 0 := by rwa [hνR, ← pos_iff_ne_zero]
  have hν_top : ν univ ≠ ∞ := by rwa [hνR]
  have h1_ae : ∀ᵐ y ∂ν,
      (1 : ℝ≥0∞) =
        ((σ y) ^ (1 / 2 : ℝ)) ^ (2 / (p + 1)) * (dualWeight p σ y) ^ ((p - 1) / (p + 1)) := by
    filter_upwards [hσ] with y ⟨hy0, hy_top⟩
    rw [dualWeight_apply, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ hy0.ne' hy_top.ne,
      show (1 / 2 : ℝ) * (2 / (p + 1)) + -(1 / (p - 1)) * ((p - 1) / (p + 1)) = 0 by
        field_simp [hp1.ne', hp_add.ne']; ring, ENNReal.rpow_zero]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (f := fun y ↦ ((σ y) ^ (1 / 2 : ℝ)) ^ (2 / (p + 1)))
    (g := fun y ↦ (dualWeight p σ y) ^ ((p - 1) / (p + 1)))
    ((hσm.pow_const (1 / 2 : ℝ)).pow_const (2 / (p + 1)))
    ((hσm.pow_const (-(1 / (p - 1)))).pow_const ((p - 1) / (p + 1)))
  have h1_le : ν univ ≤
      (∫⁻ y, (σ y) ^ (1 / 2 : ℝ) ∂ν) ^ (2 / (p + 1)) *
        (∫⁻ y, dualWeight p σ y ∂ν) ^ ((p - 1) / (p + 1)) := by
    calc ν univ = ∫⁻ y, ((σ y) ^ (1 / 2 : ℝ)) ^ (2 / (p + 1)) *
            (dualWeight p σ y) ^ ((p - 1) / (p + 1)) ∂ν := by
          simpa using lintegral_congr_ae h1_ae
      _ ≤ _ := hholder.trans_eq <| by
          have he1 : 2 / (p + 1) * ((p + 1) / 2) = 1 := by field_simp [hp_add.ne']
          have he2 : (p - 1) / (p + 1) * ((p + 1) / (p - 1)) = 1 := by
            field_simp [hp1.ne', hp_add.ne']
          rw [one_div_div, one_div_div]
          congr 2
          · exact lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_mul, he1, ENNReal.rpow_one]
          · exact lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_mul, he2, ENNReal.rpow_one]
  have havg_one : (1 : ℝ≥0∞) ≤
      (⨍⁻ y in R, (σ y) ^ (1 / 2 : ℝ) ∂μ) ^ (2 / (p + 1)) *
        (⨍⁻ y in R, dualWeight p σ y ∂μ) ^ ((p - 1) / (p + 1)) := by
    have hdiv := ENNReal.div_le_div_right h1_le (ν univ)
    rw [ENNReal.div_self hν0 hν_top] at hdiv
    refine hdiv.trans_eq ?_
    have hsum : (2 / (p + 1) : ℝ) + (p - 1) / (p + 1) = 1 := by field_simp [hp_add.ne']; ring
    rw [setLAverage_eq, setLAverage_eq, ← hνR, ENNReal.div_rpow_of_nonneg _ _ (by positivity),
      ENNReal.div_rpow_of_nonneg _ _ (by positivity), ENNReal.div_eq_inv_mul,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_mul_mul_comm,
      ← ENNReal.mul_inv (.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hν0) hν_top).ne')
        (.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity) hν_top)),
      ← ENNReal.rpow_add _ _ hν0 hν_top, hsum, ENNReal.rpow_one]
  have hpow := ENNReal.rpow_le_rpow havg_one hp_add.le
  rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hp_add.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp_add.ne', div_mul_cancel₀ _ hp_add.ne'] at hpow
  calc ⨍⁻ y in R, σ y ∂μ = (⨍⁻ y in R, σ y ∂μ) * 1 := (mul_one _).symm
    _ ≤ (⨍⁻ y in R, σ y ∂μ) * ((⨍⁻ y in R, (σ y) ^ (1 / 2 : ℝ) ∂μ) ^ (2 : ℝ) *
          (⨍⁻ y in R, dualWeight p σ y ∂μ) ^ (p - 1)) := by gcongr
    _ = eJointApTerm μ R σ (dualWeight p σ) p *
          (⨍⁻ y in R, (σ y) ^ (1 / 2 : ℝ) ∂μ) ^ (2 : ℝ) := by rw [eJointApTerm_apply]; ring

/-- Pointwise localized-maximal domination by `eFamilyApChar` and the square of the localized
maximal function of `σ^{1/2}`. -/
theorem eLocalMaximal_le_eFamilyApChar_mul_sq_rpow_half {μ : Measure X} {ℬ : Set (Set X)}
    {Q : Set X} {σ : X → ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    (hℬ : ∀ R ∈ ℬ, R ⊆ Q → 0 < μ R ∧ μ R ≠ ∞) (hσm : AEMeasurable σ (μ.restrict Q))
    (hσ : ∀ᵐ x ∂μ.restrict Q, 0 < σ x ∧ σ x < ∞) (x : X) :
    eLocalMaximal μ ℬ Q σ x ≤
      eFamilyApChar μ ℬ σ p * (eLocalMaximal μ ℬ Q (fun y ↦ (σ y) ^ (1 / 2 : ℝ)) x) ^ (2 : ℝ) := by
  refine iSup₂_le fun R hR ↦ iSup₂_le fun hRQ hxR ↦ ?_
  obtain ⟨hR0, hR_top⟩ := hℬ R hR hRQ
  exact (setLAverage_le_eJointApTerm_dualWeight_mul_sq_rpow_half hp hR0 hR_top
    (hσm.mono_measure (Measure.restrict_mono hRQ le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hRQ hσ)).trans <|
    mul_le_mul' (eJointApChar_le_iff.mp le_rfl R hR)
      (ENNReal.rpow_le_rpow (setLAverage_le_eLocalMaximal _ hR hRQ hxR) zero_le_two)

/-- Abstract $L^2$-maximal reduction for the Nazarov–Petermichl–Treil–Volberg bound. -/
theorem eFujiiWilsonChar_le_mul_eFamilyApChar_of_l2 {μ : Measure X} {ℬ : Set (Set X)}
    {σ : X → ℝ≥0∞} {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC0 : C ≠ 0)
    (hℬ : ∀ R ∈ ℬ, 0 < μ R ∧ μ R ≠ ∞) (hσm : ∀ Q ∈ ℬ, AEMeasurable σ (μ.restrict Q))
    (hσ : ∀ Q ∈ ℬ, ∀ᵐ x ∂μ.restrict Q, 0 < σ x ∧ σ x < ∞)
    (hl2 : ∀ Q ∈ ℬ,
      ∫⁻ x in Q, (eLocalMaximal μ ℬ Q (fun y ↦ (σ y) ^ (1 / 2 : ℝ)) x) ^ (2 : ℝ) ∂μ ≤
        C * ∫⁻ x in Q, ((σ x) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) :
    eFujiiWilsonChar μ ℬ σ ≤ C * eFamilyApChar μ ℬ σ p := by
  refine iSup₂_le fun Q hQ ↦ ?_
  rw [eFujiiWilsonTerm_apply]
  rcases eq_or_ne (∫⁻ x in Q, σ x ∂μ) 0 with h0 | h0
  · exfalso
    have : NeZero (μ.restrict Q) := ⟨by simpa [Measure.restrict_eq_zero] using (hℬ Q hQ).1.ne'⟩
    obtain ⟨_, hx0, hxpos⟩ := (((lintegral_eq_zero_iff' (hσm Q hQ)).mp h0).and (hσ Q hQ)).exists
    exact hxpos.1.ne' hx0
  rcases eq_or_ne (∫⁻ x in Q, σ x ∂μ) ∞ with htop | htop
  · simp [htop]
  rcases eq_or_ne (eFamilyApChar μ ℬ σ p) ∞ with hAp | hAp
  · rw [hAp, ENNReal.mul_top hC0]; exact le_top
  · have hsq_eq : ∫⁻ x in Q, ((σ x) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ = ∫⁻ x in Q, σ x ∂μ :=
      lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_mul]; norm_num
    calc (∫⁻ x in Q, σ x ∂μ)⁻¹ * ∫⁻ x in Q, eLocalMaximal μ ℬ Q σ x ∂μ
        ≤ (∫⁻ x in Q, σ x ∂μ)⁻¹ * ∫⁻ x in Q, eFamilyApChar μ ℬ σ p *
            (eLocalMaximal μ ℬ Q (fun y ↦ (σ y) ^ (1 / 2 : ℝ)) x) ^ (2 : ℝ) ∂μ := by
          gcongr
          exact eLocalMaximal_le_eFamilyApChar_mul_sq_rpow_half hp (fun R hR _ ↦ hℬ R hR)
            (hσm Q hQ) (hσ Q hQ) _
      _ = (∫⁻ x in Q, σ x ∂μ)⁻¹ * (eFamilyApChar μ ℬ σ p *
            ∫⁻ x in Q, (eLocalMaximal μ ℬ Q (fun y ↦ (σ y) ^ (1 / 2 : ℝ)) x) ^ (2 : ℝ) ∂μ) := by
          rw [lintegral_const_mul' _ _ hAp]
      _ ≤ (∫⁻ x in Q, σ x ∂μ)⁻¹ * (eFamilyApChar μ ℬ σ p * (C * ∫⁻ x in Q, σ x ∂μ)) := by
          gcongr; exact (hl2 Q hQ).trans_eq (by rw [hsq_eq])
      _ = C * eFamilyApChar μ ℬ σ p * ((∫⁻ x in Q, σ x ∂μ)⁻¹ * ∫⁻ x in Q, σ x ∂μ) := by ring
      _ = C * eFamilyApChar μ ℬ σ p := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

private theorem setLAverage_le_const_mul_maximalFunction {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {μ : Measure E} {R Q : Set E} {x : E} {r : ℝ} {c : ℝ≥0∞}
    (hr : 0 < r) (hc0 : c ≠ 0) (hc : c ≠ ∞) (hRm : MeasurableSet R) (hRQ : R ⊆ Q)
    (hsub : R ⊆ ball x r) (hvol : μ (ball x r) = c * μ R) (g : E → ℝ≥0∞) :
    ⨍⁻ y in R, g y ∂μ ≤ c * TauCeti.maximalFunction μ (Q.indicator g) x := by
  calc ⨍⁻ y in R, g y ∂μ = (∫⁻ y in R, Q.indicator g y ∂μ) / μ R := by
        rw [setLAverage_eq]; congr 1
        exact setLIntegral_congr_fun hRm fun _ hy ↦ (Set.indicator_of_mem (hRQ hy) _).symm
    _ ≤ (∫⁻ y in ball x r, Q.indicator g y ∂μ) / μ R :=
        ENNReal.div_le_div_right (lintegral_mono_set hsub) _
    _ = c * ⨍⁻ y in ball x r, ‖Q.indicator g y‖ₑ ∂μ := by
        rw [setLAverage_eq, hvol, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (.inl hc0) (.inl hc)]
        simp only [eNorm_eq_self]
        calc (μ R)⁻¹ * ∫⁻ y in ball x r, Q.indicator g y ∂μ
            = c * c⁻¹ * (μ R)⁻¹ * ∫⁻ y in ball x r, Q.indicator g y ∂μ := by
              rw [ENNReal.mul_inv_cancel hc0 hc, one_mul]
          _ = _ := by ring
    _ ≤ c * TauCeti.maximalFunction μ (Q.indicator g) x := by
        gcongr; exact TauCeti.setLAverage_le_maximalFunction μ (Q.indicator g) x hr

private theorem setLIntegral_sq_eLocalMaximal_of_le_maximalFunction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {ℬ : Set (Set E)}
    {Q : Set E} (hQm : MeasurableSet Q) {c : ℝ≥0∞} (hc : c ≠ ∞) {g : E → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict Q))
    (hle : ∀ x, eLocalMaximal μ ℬ Q g x ≤ c * TauCeti.maximalFunction μ (Q.indicator g) x) :
    ∫⁻ x in Q, (eLocalMaximal μ ℬ Q g x) ^ (2 : ℝ) ∂μ ≤
      c ^ (2 : ℝ) * (8 * 4 ^ Module.finrank ℝ E) * ∫⁻ x in Q, (g x) ^ (2 : ℝ) ∂μ := by
  have hind : AEMeasurable (fun x ↦ ‖Q.indicator g x‖ₑ) μ := by
    simp only [eNorm_eq_self]; exact (aemeasurable_indicator_iff hQm).mpr hg
  have hhl := TauCeti.lintegral_rpow_maximalFunction_le μ hind one_lt_two
  rw [TauCeti.maximalFunctionConst_def,
    show ENNReal.ofReal (2 * (2 : ℝ) * 2 ^ ((2 : ℝ) - 1) / ((2 : ℝ) - 1)) = 8 by norm_num] at hhl
  calc ∫⁻ x in Q, (eLocalMaximal μ ℬ Q g x) ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, (c * TauCeti.maximalFunction μ (Q.indicator g) x) ^ (2 : ℝ) ∂μ :=
        (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hle x) zero_le_two).trans
          (setLIntegral_le_lintegral Q _)
    _ = c ^ (2 : ℝ) * ∫⁻ x, (TauCeti.maximalFunction μ (Q.indicator g) x) ^ (2 : ℝ) ∂μ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two hc)]
    _ ≤ c ^ (2 : ℝ) * (8 * 4 ^ Module.finrank ℝ E * ∫⁻ x, ‖Q.indicator g x‖ₑ ^ (2 : ℝ) ∂μ) := by
        gcongr
    _ = c ^ (2 : ℝ) * (8 * 4 ^ Module.finrank ℝ E) * ∫⁻ x in Q, (g x) ^ (2 : ℝ) ∂μ := by
        rw [← mul_assoc]; congr 1; simp_rw [eNorm_eq_self]; rw [← lintegral_indicator hQm]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ Q <;> simp [hx]

/-- Comparison between the localized maximal operator over half-open intervals in `ℝ` and
`TauCeti.maximalFunction`. -/
theorem eLocalMaximal_le_two_mul_maximalFunction_1D {ℬ : Set (Set ℝ)}
    (hℬ : ∀ R ∈ ℬ, ∃ a b : ℝ, a < b ∧ R = Set.Ico a b) {Q : Set ℝ} (g : ℝ → ℝ≥0∞) (x : ℝ) :
    eLocalMaximal volume ℬ Q g x ≤ 2 * TauCeti.maximalFunction volume (Q.indicator g) x := by
  refine iSup₂_le fun R hR ↦ iSup₂_le fun hRQ hxR ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := hℬ R hR
  refine setLAverage_le_const_mul_maximalFunction (sub_pos.mpr hab) two_ne_zero
    ENNReal.ofNat_ne_top measurableSet_Ico hRQ (fun y hy ↦ ?_) ?_ g
  · rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hxR.1, hy.2], by linarith [hxR.2, hy.1]⟩
  · rw [Real.volume_ball, Real.volume_Ico, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- Unconditional 1D Nazarov–Petermichl–Treil–Volberg Fujii–Wilson $A_\infty \le 128 A_p$ bound
for any family of half-open intervals. -/
theorem eFujiiWilsonChar_le_mul_eFamilyApChar_1D {ℬ : Set (Set ℝ)}
    (hℬ : ∀ R ∈ ℬ, ∃ a b : ℝ, a < b ∧ R = Set.Ico a b) {σ : ℝ → ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    (hσm : ∀ Q ∈ ℬ, AEMeasurable σ (volume.restrict Q))
    (hσ : ∀ Q ∈ ℬ, ∀ᵐ x ∂volume.restrict Q, 0 < σ x ∧ σ x < ∞) :
    eFujiiWilsonChar volume ℬ σ ≤ 128 * eFamilyApChar volume ℬ σ p := by
  refine eFujiiWilsonChar_le_mul_eFamilyApChar_of_l2 hp (by norm_num) ?_ hσm hσ ?_
  · intro R hR; obtain ⟨a, b, hab, rfl⟩ := hℬ R hR
    rw [Real.volume_Ico]; exact ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr hab), ENNReal.ofReal_ne_top⟩
  · intro Q hQ; obtain ⟨a, b, _, rfl⟩ := hℬ Q hQ
    refine (setLIntegral_sq_eLocalMaximal_of_le_maximalFunction measurableSet_Ico
      ENNReal.ofNat_ne_top ((hσm _ hQ).pow_const (1 / 2 : ℝ))
      (eLocalMaximal_le_two_mul_maximalFunction_1D hℬ _)).trans_eq ?_
    rw [Module.finrank_self]; congr 1; norm_num

/-- Real-weight 1D Nazarov–Petermichl–Treil–Volberg bound with explicit constant `128`. -/
theorem eRealFujiiWilsonChar_le_mul_eFamilyApChar_1D {ℬ : Set (Set ℝ)}
    (hℬ : ∀ R ∈ ℬ, ∃ a b : ℝ, a < b ∧ R = Set.Ico a b) {σ : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hσm : ∀ Q ∈ ℬ, AEStronglyMeasurable σ (volume.restrict Q))
    (hσ : ∀ Q ∈ ℬ, ∀ᵐ x ∂volume.restrict Q, 0 < σ x) :
    eRealFujiiWilsonChar volume ℬ σ ≤
      128 * eFamilyApChar volume ℬ (fun x ↦ ENNReal.ofReal (σ x)) p :=
  eFujiiWilsonChar_le_mul_eFamilyApChar_1D hℬ hp
    (fun Q hQ ↦ (hσm Q hQ).aemeasurable.ennreal_ofReal)
    (fun Q hQ ↦ (hσ Q hQ).mono fun _ hx ↦ ⟨ENNReal.ofReal_pos.mpr hx, ENNReal.ofReal_lt_top⟩)

/-- Real-valued 1D Nazarov–Petermichl–Treil–Volberg bound when the $A_p$ characteristic is
finite. -/
theorem fujiiWilsonChar_le_mul_eFamilyApChar_1D {ℬ : Set (Set ℝ)}
    (hℬ : ∀ R ∈ ℬ, ∃ a b : ℝ, a < b ∧ R = Set.Ico a b) {σ : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hσm : ∀ Q ∈ ℬ, AEStronglyMeasurable σ (volume.restrict Q))
    (hσ : ∀ Q ∈ ℬ, ∀ᵐ x ∂volume.restrict Q, 0 < σ x)
    (hfin : eFamilyApChar volume ℬ (fun x ↦ ENNReal.ofReal (σ x)) p ≠ ∞) :
    fujiiWilsonChar volume ℬ σ ≤
      128 * (eFamilyApChar volume ℬ (fun x ↦ ENNReal.ofReal (σ x)) p).toReal := by
  rw [fujiiWilsonChar_apply, show (128 : ℝ) = (128 : ℝ≥0∞).toReal by norm_num, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)
    (eRealFujiiWilsonChar_le_mul_eFamilyApChar_1D hℬ hp hσm hσ)

/-- Lower bound `1 ≤ eRealFujiiWilsonChar volume ℬ σ` for a nonempty 1D interval family `ℬ` and
locally integrable positive weight `σ`. -/
theorem one_le_eRealFujiiWilsonChar_1D {ℬ : Set (Set ℝ)} {Q : Set ℝ} (hQ : Q ∈ ℬ)
    (hQ_ico : ∃ a b : ℝ, a < b ∧ Q = Set.Ico a b) {σ : ℝ → ℝ}
    (hσint : IntegrableOn σ Q volume) (hσpos : ∀ᵐ x ∂volume.restrict Q, 0 < σ x) :
    1 ≤ eRealFujiiWilsonChar volume ℬ σ := by
  obtain ⟨a, b, hab, rfl⟩ := hQ_ico
  have hvol_pos : 0 < volume (Set.Ico a b) := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hσ_ne0 : ∫⁻ x in Set.Ico a b, ENNReal.ofReal (σ x) ∂volume ≠ 0 := fun h0 ↦ by
    have : NeZero ((volume : Measure ℝ).restrict (Set.Ico a b)) :=
      ⟨by simpa [Measure.restrict_eq_zero] using hvol_pos.ne'⟩
    obtain ⟨_, hx0, hxpos⟩ := (((lintegral_eq_zero_iff'
      hσint.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp h0).and hσpos).exists
    exact (ENNReal.ofReal_pos.mpr hxpos).ne' hx0
  have hσ_top : ∫⁻ x in Set.Ico a b, ENNReal.ofReal (σ x) ∂volume ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hσint (hσpos.mono fun _ hx ↦ hx.le)]
    exact ENNReal.ofReal_ne_top
  exact one_le_eRealFujiiWilsonChar hQ measurableSet_Ico.nullMeasurableSet
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) hσ_ne0 hσ_top

/-- Comparison between the localized dyadic maximal operator in `Fin d → ℝ` and
`TauCeti.maximalFunction`. -/
theorem eLocalMaximal_le_two_pow_mul_maximalFunction_dyadic {d : ℕ} {ℬ : Set (Set (Fin d → ℝ))}
    (hℬ : ∀ R ∈ ℬ, ∃ (k : ℤ) (m : Fin d → ℤ), R = TauCeti.dyadicCube k m)
    {Q : Set (Fin d → ℝ)} (g : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    eLocalMaximal volume ℬ Q g x ≤
      2 ^ d * TauCeti.maximalFunction volume (Q.indicator g) x := by
  refine iSup₂_le fun R hR ↦ iSup₂_le fun hRQ hxR ↦ ?_
  obtain ⟨k, m, rfl⟩ := hℬ R hR
  have h2k : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  refine setLAverage_le_const_mul_maximalFunction h2k (pow_ne_zero d two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (TauCeti.measurableSet_dyadicCube k m) hRQ
    (fun _ hy ↦ by rw [mem_ball, dist_comm]; exact TauCeti.dist_lt_of_mem_dyadicCube hxR hy) ?_ g
  rw [Real.volume_pi_ball x h2k, TauCeti.volume_dyadicCube, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow h2k.le,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_pow]

/-- Unconditional $d$-dimensional dyadic Nazarov–Petermichl–Treil–Volberg bound with explicit
constant `8 * 16 ^ d`. -/
theorem eFujiiWilsonChar_le_mul_eFamilyApChar_dyadic {d : ℕ} {ℬ : Set (Set (Fin d → ℝ))}
    (hℬ : ∀ R ∈ ℬ, ∃ (k : ℤ) (m : Fin d → ℤ), R = TauCeti.dyadicCube k m)
    {σ : (Fin d → ℝ) → ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    (hσm : ∀ Q ∈ ℬ, AEMeasurable σ (volume.restrict Q))
    (hσ : ∀ Q ∈ ℬ, ∀ᵐ x ∂volume.restrict Q, 0 < σ x ∧ σ x < ∞) :
    eFujiiWilsonChar volume ℬ σ ≤ 8 * 16 ^ d * eFamilyApChar volume ℬ σ p := by
  refine eFujiiWilsonChar_le_mul_eFamilyApChar_of_l2 hp
    (mul_ne_zero (by norm_num) (pow_ne_zero d (by norm_num))) ?_ hσm hσ ?_
  · intro R hR; obtain ⟨k, m, rfl⟩ := hℬ R hR
    exact ⟨TauCeti.volume_dyadicCube_pos k m, TauCeti.volume_dyadicCube_ne_top k m⟩
  · intro Q hQ; obtain ⟨k, m, rfl⟩ := hℬ Q hQ
    refine (setLIntegral_sq_eLocalMaximal_of_le_maximalFunction
      (TauCeti.measurableSet_dyadicCube k m) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      ((hσm _ hQ).pow_const (1 / 2 : ℝ))
      (eLocalMaximal_le_two_pow_mul_maximalFunction_dyadic hℬ _)).trans_eq ?_
    rw [Module.finrank_fin_fun]; congr 1
    have h2pow : ((2 : ℝ≥0∞) ^ d) ^ (2 : ℝ) = 4 ^ d := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← pow_mul, mul_comm,
        pow_mul]; norm_num
    rw [h2pow, mul_left_comm, ← mul_pow]; norm_num

end NPTV

/-! ### Transport along measure-preserving measurable equivalences -/

section MeasurePreservingTransport

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {e : X ≃ᵐ Y}

/-- Weighted `L^p` norm is preserved under a measure-preserving measurable equivalence. -/
theorem eWeightedLpNorm_comp_measurableEquiv (he : MeasurePreserving e μ ν) (Q₀ : Set Y)
    (σ : Y → ℝ) (p : ℝ) (f : Y → ℝ) :
    eWeightedLpNorm μ (e ⁻¹' Q₀) (σ ∘ e) p (f ∘ e) = eWeightedLpNorm ν Q₀ σ p f := by
  rw [eWeightedLpNorm_apply, eWeightedLpNorm_apply]; congr 1
  simpa using TauCeti.setLIntegral_comp_preimage_of_map_eq_smul
    (show μ.map e = (1 : ℝ≥0∞) • ν by simpa using he.map_eq)
    (fun y ↦ ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y)) Q₀

/-- Weighted `L^p` membership is preserved under a measure-preserving measurable equivalence. -/
theorem memWeightedLp_comp_measurableEquiv_iff (he : MeasurePreserving e μ ν) {Q₀ : Set Y}
    {σ : Y → ℝ} {p : ℝ} {f : Y → ℝ} :
    MemWeightedLp μ (e ⁻¹' Q₀) (σ ∘ e) p (f ∘ e) ↔ MemWeightedLp ν Q₀ σ p f := by
  rw [memWeightedLp_iff, memWeightedLp_iff, eWeightedLpNorm_comp_measurableEquiv he]
  refine and_congr ?_ Iff.rfl
  rw [← he.map_eq, e.measurableEmbedding.restrict_map]
  exact e.measurableEmbedding.aestronglyMeasurable_map_iff.symm

/-- The weight predicate `IsWeightOn` is preserved under a measure-preserving measurable
equivalence. -/
theorem isWeightOn_comp_measurableEquiv_iff (he : MeasurePreserving e μ ν) {ℬ : Set (Set Y)}
    {Q₀ : Set Y} {σ : Y → ℝ} :
    IsWeightOn μ ((fun Q ↦ e ⁻¹' Q) '' ℬ) (e ⁻¹' Q₀) (σ ∘ e) ↔ IsWeightOn ν ℬ Q₀ σ := by
  have hrestrict (S : Set Y) : (μ.restrict (e ⁻¹' S)).map e = ν.restrict S := by
    rw [← e.measurableEmbedding.restrict_map, he.map_eq]
  have hmp (S : Set Y) : MeasurePreserving e (μ.restrict (e ⁻¹' S)) (ν.restrict S) :=
    ⟨e.measurable, hrestrict S⟩
  rw [isWeightOn_iff, isWeightOn_iff]
  refine and_congr
    (by rw [← hrestrict Q₀]; exact e.measurableEmbedding.aestronglyMeasurable_map_iff.symm)
    (and_congr ⟨fun h ↦ (((hmp Q₀).symm e).quasiMeasurePreserving.ae h).mono fun _ hy ↦ by
      simpa using hy, fun h ↦ (hmp Q₀).quasiMeasurePreserving.ae h⟩ ⟨fun h Q hQ hQQ₀ ↦ ?_, ?_⟩)
  · rw [IntegrableOn, ← hrestrict Q]
    exact e.measurableEmbedding.integrable_map_iff.mpr
      (h (e ⁻¹' Q) ⟨Q, hQ, rfl⟩ (Set.preimage_mono hQQ₀))
  · rintro h _ ⟨Q, hQ, rfl⟩ hQQ₀
    have h1 := h Q hQ (e.surjective.preimage_subset_preimage_iff.mp hQQ₀)
    rw [IntegrableOn, ← hrestrict Q] at h1
    exact e.measurableEmbedding.integrable_map_iff.mp h1

/-- Joint two-weight $A_p$ characteristic is preserved under a measure-preserving measurable
equivalence. -/
theorem eRealJointApChar_comp_measurableEquiv (he : MeasurePreserving e μ ν) (ℬ : Set (Set Y))
    (w σ : Y → ℝ) (p : ℝ) :
    eRealJointApChar μ ((fun Q ↦ e ⁻¹' Q) '' ℬ) (w ∘ e) (σ ∘ e) p =
      eRealJointApChar ν ℬ w σ p := by
  have hmap : μ.map e = (1 : ℝ≥0∞) • ν := by simpa using he.map_eq
  rw [eRealJointApChar_apply, eRealJointApChar_apply, eJointApChar_apply, eJointApChar_apply,
    iSup_image]
  refine iSup_congr fun Q ↦ iSup_congr fun _ ↦ ?_
  have hw := TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero ENNReal.one_ne_top
    (fun y ↦ ENNReal.ofReal (w y)) Q
  have hσ := TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero ENNReal.one_ne_top
    (fun y ↦ ENNReal.ofReal (σ y)) Q
  simpa only [eJointApTerm_apply, Function.comp_apply] using
    congrArg₂ (fun a b ↦ a * b ^ (p - 1)) hw hσ

/-- Fujii–Wilson $A_\infty$ characteristic is preserved under a measure-preserving measurable
equivalence. -/
theorem eRealFujiiWilsonChar_comp_measurableEquiv (he : MeasurePreserving e μ ν)
    (ℬ : Set (Set Y)) (σ : Y → ℝ) :
    eRealFujiiWilsonChar μ ((fun Q ↦ e ⁻¹' Q) '' ℬ) (σ ∘ e) = eRealFujiiWilsonChar ν ℬ σ := by
  have hmap : μ.map e = (1 : ℝ≥0∞) • ν := by simpa using he.map_eq
  have hmax (Q : Set Y) (x : X) :
      eLocalMaximal μ ((fun R ↦ e ⁻¹' R) '' ℬ) (e ⁻¹' Q)
          (fun z ↦ ENNReal.ofReal (σ (e z))) x =
        eLocalMaximal ν ℬ Q (fun y ↦ ENNReal.ofReal (σ y)) (e x) := by
    rw [eLocalMaximal_apply, eLocalMaximal_apply, iSup_image]
    refine iSup_congr fun R ↦ iSup_congr fun _ ↦ ?_
    simp only [e.surjective.preimage_subset_preimage_iff, Set.mem_preimage,
      TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero ENNReal.one_ne_top
        (fun y ↦ ENNReal.ofReal (σ y)) R]
  rw [eRealFujiiWilsonChar_apply, eRealFujiiWilsonChar_apply, eFujiiWilsonChar_apply,
    eFujiiWilsonChar_apply, iSup_image]
  refine iSup_congr fun Q ↦ iSup_congr fun _ ↦ ?_
  rw [eFujiiWilsonTerm_apply, eFujiiWilsonTerm_apply]
  have hnum := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap
    (fun y ↦ eLocalMaximal ν ℬ Q (fun z ↦ ENNReal.ofReal (σ z)) y) Q
  have hden := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap
    (fun y ↦ ENNReal.ofReal (σ y)) Q
  simp_rw [Function.comp_apply, hmax]
  simpa using congrArg₂ (fun a b ↦ a⁻¹ * b) hden hnum

end MeasurePreservingTransport

end MeasureTheory
