/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisible.Basic
public import PaperLib.Probability.LevyProcess.InfiniteDivisibility

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# One-Dimensional Quasi-Infinite Divisibility, Berger Rigidity, and Khartov's Bound

Develops the one-dimensional smooth-kernel and truncated-kernel theory for the canonical class
`PaperLib.ProbabilityTheory.IsRationallyInfinitelyDivisible` on `ℝ`, all proved under standard
Lean axioms:

1. **1D Lévy-type characterization and uniqueness**:
   `ProbabilityTheory.isRationallyInfinitelyDivisible_iff_levyExponent1D` and
   `ProbabilityTheory.eq_of_isRationallyInfinitelyDivisible_levyExponent`.
2. **Truncated-kernel bridge and Berger's complex-to-real Lévy rigidity theorem**:
   `ProbabilityTheory.levyTruncatedKernel1D`, `ProbabilityTheory.levyExponentTruncated1D`,
   `ProbabilityTheory.levyTruncatedDriftShift`,
   `ProbabilityTheory.norm_div_one_add_sq_sub_indicator_Icc_le`,
   `ProbabilityTheory.integrable_div_one_add_sq_sub_indicator_Icc`,
   `ProbabilityTheory.integrable_levyTruncatedKernel1D`,
   `ProbabilityTheory.levyExponentTruncated1D_eq_levyExponent1D`,
   `ProbabilityTheory.continuous_levyExponentTruncated1D`,
   `ProbabilityTheory.berger_real_of_complex_levyExponent1D`, and
   `ProbabilityTheory.berger_real_of_complex_levyExponentTruncated1D`.
3. **Khartov's `ψ`-ratio boundedness theorem**:
   `ProbabilityTheory.exists_bound_charFun_sub_mul_add_div_sq`.

## Main declarations

* `ProbabilityTheory.isRationallyInfinitelyDivisible_iff_levyExponent1D`,
  `ProbabilityTheory.eq_of_isRationallyInfinitelyDivisible_levyExponent`.
* `ProbabilityTheory.levyTruncatedKernel1D`, `ProbabilityTheory.levyExponentTruncated1D`,
  `ProbabilityTheory.levyTruncatedDriftShift`,
  `ProbabilityTheory.norm_div_one_add_sq_sub_indicator_Icc_le`,
  `ProbabilityTheory.integrable_div_one_add_sq_sub_indicator_Icc`,
  `ProbabilityTheory.integrable_levyTruncatedKernel1D`,
  `ProbabilityTheory.levyExponentTruncated1D_eq_levyExponent1D`,
  `ProbabilityTheory.continuous_levyExponentTruncated1D`,
  `ProbabilityTheory.berger_real_of_complex_levyExponent1D`,
  `ProbabilityTheory.berger_real_of_complex_levyExponentTruncated1D`.
* `ProbabilityTheory.exists_bound_charFun_sub_mul_add_div_sq`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### 1. One-dimensional Lévy-type characterization and uniqueness -/

section LevyType1D

private lemma exists_isInfinitelyDivisible_charFun_eq (γ σSq : ℝ) (hσ : 0 ≤ σSq)
    (ν : Measure ℝ) (hν : IsLevyMeasure ν) :
    ∃ F : Measure ℝ, IsInfinitelyDivisible F ∧
      ∀ t : ℝ, charFun F t = Complex.exp (levyExponentReal γ σSq ν t) := by
  let F : Measure ℝ :=
    (levyKhintchineSemigroup (levyTripletOfReal γ σSq hσ ν hν) 1).map
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
  have hcfF : ∀ t : ℝ, charFun F t = Complex.exp (levyExponentReal γ σSq ν t) := fun t ↦ by
    simpa [F] using charFun_map_finOne_levyKhintchineSemigroup γ σSq hσ ν hν 1 t
  exact ⟨F, (isInfinitelyDivisible_iff_levyExponentReal F).mpr ⟨γ, σSq, hσ, ν, hν, hcfF⟩, hcfF⟩

private lemma continuousLog_re_nonpos_of_isProbabilityMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hφ_ne : ∀ t : ℝ, charFun μ t ≠ 0) (t : ℝ) :
    (PaperLib.Complex.continuousLog (charFun μ) t).re ≤ 0 := by
  rw [← Real.exp_le_one_iff, ← Complex.norm_exp,
    PaperLib.Complex.exp_continuousLog continuous_charFun hφ_ne t]
  exact norm_charFun_le_one t

private lemma nonneg_sigmaSq_re_of_charFun_eq_levyExponent1D {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {γ σSq : ℂ} {νp νm νip νim : Measure ℝ}
    (hνp : IsLevyMeasure νp) (hνm : IsLevyMeasure νm)
    (hνip : IsLevyMeasure νip) (hνim : IsLevyMeasure νim)
    (hcf : ∀ t : ℝ, charFun μ t = Complex.exp (levyExponent1D γ σSq νp νm νip νim t)) :
    0 ≤ σSq.re := by
  have hφ_ne : ∀ t : ℝ, charFun μ t ≠ 0 := fun t ↦ (hcf t) ▸ Complex.exp_ne_zero _
  have hlog_eq :
      PaperLib.Complex.continuousLog (charFun μ) = levyExponent1D γ σSq νp νm νip νim :=
    Complex.continuousLog_eq_of_exp_eq (continuous_levyExponent1D γ σSq hνp hνm hνip hνim)
      (fun s ↦ (hcf s).symm) (by simp [hcf 0])
  have htend : Tendsto
      (fun t : ℝ ↦ (levyExponent1D γ σSq νp νm νip νim t / ((t : ℂ) ^ 2)).re)
      atTop (𝓝 (-σSq.re / 2)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_levyExponent1D_div_sq γ σSq hνp hνm hνip hνim)
    simpa [Function.comp_def] using hre
  have hnonpos : ∀ᶠ t : ℝ in atTop,
      (levyExponent1D γ σSq νp νm νip νim t / ((t : ℂ) ^ 2)).re ≤ 0 := by
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    have ht0 : (0 : ℝ) < t ^ 2 := by positivity
    rw [show (levyExponent1D γ σSq νp νm νip νim t / ((t : ℂ) ^ 2)).re =
      (PaperLib.Complex.continuousLog (charFun μ) t).re / t ^ 2 by
      rw [hlog_eq, show ((t : ℂ) ^ 2) = (((t ^ 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.div_ofReal_re]]
    exact div_nonpos_of_nonpos_of_nonneg
      (continuousLog_re_nonpos_of_isProbabilityMeasure hφ_ne t) ht0.le
  linarith [le_of_tendsto htend hnonpos]

/-- **One-dimensional Lévy-type characterization of class `Q`**: a measure `μ` on `ℝ` is
rationally infinitely divisible if and only if it is a probability measure whose characteristic
function has the form `exp (levyExponent1D γ σSq νp νm 0 0 t)` with `γ : ℝ`, `0 ≤ σSq`, and
real Lévy measures `νp` and `νm`. -/
theorem isRationallyInfinitelyDivisible_iff_levyExponent1D (μ : Measure ℝ) :
    IsRationallyInfinitelyDivisible μ ↔ IsProbabilityMeasure μ ∧ ∃ (γ σSq : ℝ), 0 ≤ σSq ∧
      ∃ νp νm : Measure ℝ, IsLevyMeasure νp ∧ IsLevyMeasure νm ∧
        ∀ t : ℝ, charFun μ t = Complex.exp (levyExponent1D (γ : ℂ) (σSq : ℂ) νp νm 0 0 t) := by
  constructor
  · intro hμ
    let := hμ.isProbabilityMeasure
    have hφ_ne : ∀ t : ℝ, charFun μ t ≠ 0 := hμ.charFun_ne_zero
    obtain ⟨_, F₁, F₂, hF₁, hF₂, heq⟩ := hμ
    obtain ⟨γ₁, σ₁, -, ν₁, hν₁, hcf₁⟩ := exists_levyTriplet_real_of_isInfinitelyDivisible hF₁
    obtain ⟨γ₂, σ₂, -, ν₂, hν₂, hcf₂⟩ := exists_levyTriplet_real_of_isInfinitelyDivisible hF₂
    let := hF₁.isProbabilityMeasure; let := hF₂.isProbabilityMeasure
    let Ψ : ℝ → ℂ := PaperLib.Complex.continuousLog (charFun μ)
    have hΨ_cont : Continuous Ψ :=
      PaperLib.Complex.continuous_continuousLog continuous_charFun hφ_ne
    have hΨ_zero : Ψ 0 = 0 := PaperLib.Complex.continuousLog_zero_of_eq_one (by simp)
    have hsum_eq : ∀ t : ℝ, Ψ t + levyExponentReal γ₂ σ₂ ν₂ t = levyExponentReal γ₁ σ₁ ν₁ t := by
      intro t
      have h1 : PaperLib.Complex.continuousLog (charFun F₁) = levyExponentReal γ₁ σ₁ ν₁ :=
        Complex.continuousLog_eq_of_exp_eq (continuous_levyExponentReal γ₁ σ₁ hν₁)
          (fun s ↦ (hcf₁ s).symm) (by simp)
      have h2 : PaperLib.Complex.continuousLog (charFun F₁) =
          fun s ↦ Ψ s + levyExponentReal γ₂ σ₂ ν₂ s :=
        Complex.continuousLog_eq_of_exp_eq (hΨ_cont.add (continuous_levyExponentReal γ₂ σ₂ hν₂))
          (fun s ↦ by
            rw [Complex.exp_add, PaperLib.Complex.exp_continuousLog continuous_charFun hφ_ne s,
              ← hcf₂ s, heq, MeasureTheory.charFun_conv])
          (by simp [hΨ_zero])
      exact congrFun (h2.symm.trans h1) t
    have hΨ_exp : ∀ t : ℝ,
        Ψ t = levyExponent1D ((γ₁ - γ₂ : ℝ) : ℂ) ((σ₁ - σ₂ : ℝ) : ℂ) ν₁ ν₂ 0 0 t := by
      intro t
      have hsub : levyExponentReal γ₁ σ₁ ν₁ t - levyExponentReal γ₂ σ₂ ν₂ t =
          levyExponent1D ((γ₁ - γ₂ : ℝ) : ℂ) ((σ₁ - σ₂ : ℝ) : ℂ) ν₁ ν₂ 0 0 t := by
        simp only [levyExponentReal_def, levyExponent1D_def, Complex.ofReal_sub,
          sub_self, mul_zero, add_zero]
        ring
      linear_combination (hsum_eq t) + hsub
    have hcf_mu : ∀ t : ℝ, charFun μ t =
        Complex.exp (levyExponent1D ((γ₁ - γ₂ : ℝ) : ℂ) ((σ₁ - σ₂ : ℝ) : ℂ) ν₁ ν₂ 0 0 t) :=
      fun t ↦ by
        rw [← hΨ_exp t]
        exact (PaperLib.Complex.exp_continuousLog continuous_charFun hφ_ne t).symm
    have hσ : 0 ≤ σ₁ - σ₂ := by
      simpa using nonneg_sigmaSq_re_of_charFun_eq_levyExponent1D hν₁ hν₂
        isLevyMeasure_zero isLevyMeasure_zero hcf_mu
    exact ⟨inferInstance, γ₁ - γ₂, σ₁ - σ₂, hσ, ν₁, ν₂, hν₁, hν₂, hcf_mu⟩
  · rintro ⟨hprob, γ, σSq, hσ, νp, νm, hνp, hνm, hcf⟩
    obtain ⟨F₁, hF₁, hcf₁⟩ := exists_isInfinitelyDivisible_charFun_eq γ σSq hσ νp hνp
    obtain ⟨F₂, hF₂, hcf₂⟩ := exists_isInfinitelyDivisible_charFun_eq 0 0 le_rfl νm hνm
    let := hF₁.isProbabilityMeasure; let := hF₂.isProbabilityMeasure
    refine ⟨hprob, F₁, F₂, hF₁, hF₂, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [MeasureTheory.charFun_conv, hcf₁ t, hcf t, hcf₂ t, ← Complex.exp_add]
    congr 1
    simp only [levyExponentReal_def, levyExponent1D_def, Complex.ofReal_zero, zero_mul,
      sub_self, mul_zero, add_zero]
    ring

/-- **Uniqueness of the 1D Lévy-type representation** for class `Q`: if `charFun μ` has two
1D Lévy-type representations `(γ₁, σSq₁, νp₁, νm₁)` and `(γ₂, σSq₂, νp₂, νm₂)`, then
`γ₁ = γ₂`, `σSq₁ = σSq₂`, and `νp₁ + νm₂ = νm₁ + νp₂`. -/
theorem eq_of_isRationallyInfinitelyDivisible_levyExponent {μ : Measure ℝ}
    {γ₁ γ₂ σSq₁ σSq₂ : ℝ} {νp₁ νm₁ νp₂ νm₂ : Measure ℝ}
    (hp₁ : IsLevyMeasure νp₁) (hm₁ : IsLevyMeasure νm₁)
    (hp₂ : IsLevyMeasure νp₂) (hm₂ : IsLevyMeasure νm₂)
    (h₁ : ∀ t : ℝ, charFun μ t =
      Complex.exp (levyExponent1D (γ₁ : ℂ) (σSq₁ : ℂ) νp₁ νm₁ 0 0 t))
    (h₂ : ∀ t : ℝ, charFun μ t =
      Complex.exp (levyExponent1D (γ₂ : ℂ) (σSq₂ : ℂ) νp₂ νm₂ 0 0 t)) :
    γ₁ = γ₂ ∧ σSq₁ = σSq₂ ∧ νp₁ + νm₂ = νm₁ + νp₂ := by
  have hlog₁ : PaperLib.Complex.continuousLog (charFun μ) =
      levyExponent1D (γ₁ : ℂ) (σSq₁ : ℂ) νp₁ νm₁ 0 0 :=
    Complex.continuousLog_eq_of_exp_eq
      (continuous_levyExponent1D _ _ hp₁ hm₁ isLevyMeasure_zero isLevyMeasure_zero)
      (fun s ↦ (h₁ s).symm) (by simp [h₁ 0])
  have hlog₂ : PaperLib.Complex.continuousLog (charFun μ) =
      levyExponent1D (γ₂ : ℂ) (σSq₂ : ℂ) νp₂ νm₂ 0 0 :=
    Complex.continuousLog_eq_of_exp_eq
      (continuous_levyExponent1D _ _ hp₂ hm₂ isLevyMeasure_zero isLevyMeasure_zero)
      (fun s ↦ (h₂ s).symm) (by simp [h₂ 0])
  obtain ⟨hγ, hσ, hν, -⟩ := eq_of_levyExponent1D_eq hp₁ hm₁ isLevyMeasure_zero isLevyMeasure_zero
    hp₂ hm₂ isLevyMeasure_zero isLevyMeasure_zero (hlog₁.symm.trans hlog₂)
  exact ⟨Complex.ofReal_injective hγ, Complex.ofReal_injective hσ, hν⟩

end LevyType1D

/-! ### 2. Berger's complex-to-real Lévy rigidity theorem -/

section BergerRigidity

/-- The 1D compensated Lévy kernel with indicator truncation on `[-1, 1]`:
$K_{1\mathrm{D}}^{\mathrm{trunc}}(t, x) = e^{i t x} - 1 - i t x \mathbf{1}_{[-1, 1]}(x)$. -/
def levyTruncatedKernel1D (t x : ℝ) : ℂ :=
  Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
    (((t * (Set.Icc (-1 : ℝ) 1).indicator id x : ℝ) : ℂ) * Complex.I)

/-- Defining equation for `ProbabilityTheory.levyTruncatedKernel1D`. -/
theorem levyTruncatedKernel1D_def (t x : ℝ) : levyTruncatedKernel1D t x =
    Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
      (((t * (Set.Icc (-1 : ℝ) 1).indicator id x : ℝ) : ℂ) * Complex.I) := by
  rw [levyTruncatedKernel1D]

@[simp, grind =] theorem levyTruncatedKernel1D_zero_left (x : ℝ) :
    levyTruncatedKernel1D 0 x = 0 := by simp [levyTruncatedKernel1D_def]

@[simp, grind =] theorem levyTruncatedKernel1D_zero_right (t : ℝ) :
    levyTruncatedKernel1D t 0 = 0 := by simp [levyTruncatedKernel1D_def]

/-- Uniform domination bound between the smooth `x / (1 + x²)` compensator and the truncated
`x * 1_{[-1, 1]}(x)` compensator on `ℝ`. -/
theorem norm_div_one_add_sq_sub_indicator_Icc_le (x : ℝ) :
    ‖x / (1 + x ^ 2) - (Set.Icc (-1 : ℝ) 1).indicator id x‖ ≤ min (1 : ℝ) (x ^ 2) := by
  have hs : ({y : ℝ | |y| ≤ 1} : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by ext y; simp [abs_le]
  simpa [Real.norm_eq_abs, hs] using abs_div_one_add_sq_sub_indicator_le x

/-- Every real Lévy measure integrates `x ↦ x / (1 + x²) - 1_{[-1, 1]}(x) x`. -/
theorem integrable_div_one_add_sq_sub_indicator_Icc {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    Integrable (fun x : ℝ ↦ x / (1 + x ^ 2) - (Set.Icc (-1 : ℝ) 1).indicator id x) ν := by
  have hs : ({y : ℝ | |y| ≤ 1} : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by ext y; simp [abs_le]
  simpa [hs] using integrable_realLevyTruncDiff hν

/-- Every real Lévy measure integrates `levyTruncatedKernel1D t`. -/
theorem integrable_levyTruncatedKernel1D {ν : Measure ℝ} (hν : IsLevyMeasure ν) (t : ℝ) :
    Integrable (levyTruncatedKernel1D t) ν := by
  have hdiff : Integrable
      (fun x : ℝ ↦ (((t * ((Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2)) : ℝ) : ℂ) *
        Complex.I)) ν := by
    have hreal : Integrable
        (fun x : ℝ ↦ (t * ((Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2)) : ℝ)) ν :=
      ((integrable_div_one_add_sq_sub_indicator_Icc hν).neg.congr
        (ae_of_all _ fun x ↦ by simp only [Pi.neg_apply]; ring)).const_mul t
    exact (hreal.ofReal).mul_const Complex.I
  refine ((integrable_levyKernel1D hν t).sub hdiff).congr (ae_of_all _ fun x ↦ ?_)
  change levyKernel1D t x - _ = _
  rw [levyTruncatedKernel1D_def, levyKernel1D_def]; push_cast; ring

/-- Complex 1D Lévy-type characteristic exponent using the truncated `x * 1_{[-1, 1]}(x)`
compensator. -/
def levyExponentTruncated1D (γ σSq : ℂ) (νp νm νip νim : Measure ℝ) (t : ℝ) : ℂ :=
  γ * (t : ℂ) * Complex.I - (1 / 2 : ℂ) * σSq * (t : ℂ) ^ 2 +
    ((∫ x, levyTruncatedKernel1D t x ∂νp - ∫ x, levyTruncatedKernel1D t x ∂νm) +
      Complex.I *
        (∫ x, levyTruncatedKernel1D t x ∂νip - ∫ x, levyTruncatedKernel1D t x ∂νim))

/-- Defining equation for `ProbabilityTheory.levyExponentTruncated1D`. -/
theorem levyExponentTruncated1D_def (γ σSq : ℂ) (νp νm νip νim : Measure ℝ) (t : ℝ) :
    levyExponentTruncated1D γ σSq νp νm νip νim t =
      γ * (t : ℂ) * Complex.I - (1 / 2 : ℂ) * σSq * (t : ℂ) ^ 2 +
        ((∫ x, levyTruncatedKernel1D t x ∂νp - ∫ x, levyTruncatedKernel1D t x ∂νm) +
          Complex.I *
            (∫ x, levyTruncatedKernel1D t x ∂νip - ∫ x, levyTruncatedKernel1D t x ∂νim)) := by
  rw [levyExponentTruncated1D]

@[simp, grind =] theorem levyExponentTruncated1D_zero (γ σSq : ℂ)
    (νp νm νip νim : Measure ℝ) :
    levyExponentTruncated1D γ σSq νp νm νip νim 0 = 0 := by
  simp [levyExponentTruncated1D_def]

/-- The real drift shift `∫ (1_{[-1, 1]}(x) x - x / (1 + x²)) dν` converting between the
truncated and smooth 1D Lévy compensators. -/
def levyTruncatedDriftShift (ν : Measure ℝ) : ℝ :=
  ∫ x : ℝ, ((Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2)) ∂ν

/-- Defining equation for `ProbabilityTheory.levyTruncatedDriftShift`. -/
theorem levyTruncatedDriftShift_def (ν : Measure ℝ) :
    levyTruncatedDriftShift ν =
      ∫ x : ℝ, ((Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2)) ∂ν := by
  rw [levyTruncatedDriftShift]

private lemma integral_levyTruncatedKernel1D_eq {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (t : ℝ) :
    ∫ x, levyTruncatedKernel1D t x ∂ν =
      ∫ x, levyKernel1D t x ∂ν - (levyTruncatedDriftShift ν : ℂ) * (t : ℂ) * Complex.I := by
  have hshift_int : Integrable
      (fun x : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2)) ν :=
    (integrable_div_one_add_sq_sub_indicator_Icc hν).neg.congr
      (ae_of_all _ fun x ↦ by simp only [Pi.neg_apply]; ring)
  have hc_int : Integrable
      (fun x : ℝ ↦ (((t * ((Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2)) : ℝ) : ℂ) *
        Complex.I)) ν := ((hshift_int.const_mul t).ofReal).mul_const Complex.I
  have hsplit : levyTruncatedKernel1D t = fun x ↦
      levyKernel1D t x -
        (((t * ((Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2)) : ℝ) : ℂ) *
          Complex.I) := funext fun x ↦ by
    rw [levyTruncatedKernel1D_def, levyKernel1D_def]; push_cast; ring
  rw [hsplit, integral_sub (integrable_levyKernel1D hν t) hc_int]
  have hrhs : ∫ x, (((t * ((Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2)) : ℝ) : ℂ) *
      Complex.I) ∂ν = (levyTruncatedDriftShift ν : ℂ) * (t : ℂ) * Complex.I := by
    simp_rw [Complex.ofReal_mul, mul_assoc]
    rw [integral_const_mul, integral_mul_const]
    have hofReal : ∫ x, (((Set.Icc (-1 : ℝ) 1).indicator id x - x / (1 + x ^ 2) : ℝ) : ℂ) ∂ν =
        (levyTruncatedDriftShift ν : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, levyTruncatedDriftShift_def] using
        Complex.ofRealCLM.integral_comp_comm hshift_int
    rw [hofReal]; ring
  rw [hrhs]

/-- **Explicit drift-shift identity** between `levyExponentTruncated1D` and `levyExponent1D`. -/
theorem levyExponentTruncated1D_eq_levyExponent1D (γ₁ σSq : ℂ)
    {νp νm νip νim : Measure ℝ} (hνp : IsLevyMeasure νp) (hνm : IsLevyMeasure νm)
    (hνip : IsLevyMeasure νip) (hνim : IsLevyMeasure νim) (t : ℝ) :
    levyExponentTruncated1D γ₁ σSq νp νm νip νim t =
      levyExponent1D
        (γ₁ - (((levyTruncatedDriftShift νp - levyTruncatedDriftShift νm : ℝ) : ℂ) +
          Complex.I * ((levyTruncatedDriftShift νip - levyTruncatedDriftShift νim : ℝ) : ℂ)))
        σSq νp νm νip νim t := by
  rw [levyExponentTruncated1D_def, levyExponent1D_def,
    integral_levyTruncatedKernel1D_eq hνp t, integral_levyTruncatedKernel1D_eq hνm t,
    integral_levyTruncatedKernel1D_eq hνip t, integral_levyTruncatedKernel1D_eq hνim t]
  push_cast; ring

/-- Continuity of the complex truncated 1D Lévy-type exponent `levyExponentTruncated1D`. -/
theorem continuous_levyExponentTruncated1D (γ σSq : ℂ) {νp νm νip νim : Measure ℝ}
    (hνp : IsLevyMeasure νp) (hνm : IsLevyMeasure νm) (hνip : IsLevyMeasure νip)
    (hνim : IsLevyMeasure νim) : Continuous (levyExponentTruncated1D γ σSq νp νm νip νim) := by
  have heq : levyExponentTruncated1D γ σSq νp νm νip νim =
      levyExponent1D
        (γ - (((levyTruncatedDriftShift νp - levyTruncatedDriftShift νm : ℝ) : ℂ) +
          Complex.I * ((levyTruncatedDriftShift νip - levyTruncatedDriftShift νim : ℝ) : ℂ)))
        σSq νp νm νip νim :=
    funext (levyExponentTruncated1D_eq_levyExponent1D γ σSq hνp hνm hνip hνim)
  rw [heq]; exact continuous_levyExponent1D _ σSq hνp hνm hνip hνim

private lemma levyExponent1D_conj_neg (γ σSq : ℂ) (νp νm νip νim : Measure ℝ) (t : ℝ) :
    star (levyExponent1D γ σSq νp νm νip νim (-t)) =
      levyExponent1D (star γ) (star σSq) νp νm νim νip t := by
  have hint (ν : Measure ℝ) :
      starRingEnd ℂ (∫ x, levyKernel1D (-t) x ∂ν) = ∫ x, levyKernel1D t x ∂ν := by
    rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [levyKernel1D_def, map_sub, map_one, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf
  simp only [levyExponent1D_def, Complex.ofReal_neg, Complex.star_def, map_add, map_sub,
    map_mul, map_div₀, map_one, map_pow, map_neg, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofNat, neg_sq, hint]
  ring

private lemma eq_of_two_add_eq_isLevyMeasure {ν₁ ν₂ : Measure ℝ}
    (hν₁ : IsLevyMeasure ν₁) (hν₂ : IsLevyMeasure ν₂) (h : ν₁ + ν₁ = ν₂ + ν₂) :
    ν₁ = ν₂ := by
  have hw : levyWeightMeasure ν₁ = levyWeightMeasure ν₂ := by
    let := isFiniteMeasure_levyWeightMeasure hν₁; let := isFiniteMeasure_levyWeightMeasure hν₂
    have hw_add (a b : Measure ℝ) :
        levyWeightMeasure (a + b) = levyWeightMeasure a + levyWeightMeasure b := by
      simp [levyWeightMeasure_def, withDensity_add_measure]
    have hsum : levyWeightMeasure ν₁ + levyWeightMeasure ν₁ =
        levyWeightMeasure ν₂ + levyWeightMeasure ν₂ := by rw [← hw_add, ← hw_add, h]
    ext s _
    have hs := congrArg (fun m : Measure ℝ ↦ (m s).toReal) hsum
    simp only [FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hs
    have htoReal : (levyWeightMeasure ν₁ s).toReal = (levyWeightMeasure ν₂ s).toReal := by
      linarith
    rwa [ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at htoReal
  have hinv := congrArg ofLevyWeightMeasure hw
  rwa [ofLevyWeightMeasure_levyWeightMeasure hν₁,
    ofLevyWeightMeasure_levyWeightMeasure hν₂] at hinv

/-- **Berger's complex-to-real Lévy rigidity theorem** (`x / (1 + x²)` kernel): if a probability
measure `μ` on `ℝ` has characteristic function `exp (levyExponent1D γ₁ σSq νp νm νip νim t)` with
complex `(γ₁, σSq)` and four real Lévy measures, then `γ₁` and `σSq` are real, `σSq.re ≥ 0`,
`νip = νim`, and `μ` is rationally infinitely divisible. -/
theorem berger_real_of_complex_levyExponent1D {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {γ₁ σSq : ℂ} {νp νm νip νim : Measure ℝ}
    (hνp : IsLevyMeasure νp) (hνm : IsLevyMeasure νm)
    (hνip : IsLevyMeasure νip) (hνim : IsLevyMeasure νim)
    (hcf : ∀ t : ℝ, charFun μ t = Complex.exp (levyExponent1D γ₁ σSq νp νm νip νim t)) :
    γ₁.im = 0 ∧ σSq.im = 0 ∧ 0 ≤ σSq.re ∧ νip = νim ∧ IsRationallyInfinitelyDivisible μ := by
  have hφ_ne : ∀ t : ℝ, charFun μ t ≠ 0 := fun t ↦ (hcf t) ▸ Complex.exp_ne_zero _
  have hlog_eq :
      PaperLib.Complex.continuousLog (charFun μ) = levyExponent1D γ₁ σSq νp νm νip νim :=
    Complex.continuousLog_eq_of_exp_eq (continuous_levyExponent1D γ₁ σSq hνp hνm hνip hνim)
      (fun s ↦ (hcf s).symm) (by simp)
  have hsym : ∀ t : ℝ, charFun μ (-t) = starRingEnd ℂ (charFun μ t) := fun t ↦ by
    rw [charFun_neg]
  have hpos : 0 < (charFun μ 0).re := by simp
  have hconj_eq : levyExponent1D γ₁ σSq νp νm νip νim =
      levyExponent1D (star γ₁) (star σSq) νp νm νim νip := funext fun t ↦ by
    have hconj := congrArg (starRingEnd ℂ)
      (Complex.continuousLog_neg_eq_conj_of_pos_re continuous_charFun hφ_ne hsym hpos t)
    rw [hlog_eq, starRingEnd_self_apply] at hconj
    rw [← levyExponent1D_conj_neg]
    exact hconj.symm
  obtain ⟨hγ, hσ, -, hνim_eq⟩ := eq_of_levyExponent1D_eq hνp hνm hνip hνim
    hνp hνm hνim hνip hconj_eq
  have hγim : γ₁.im = 0 := by
    have := congrArg Complex.im hγ
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have hσim : σSq.im = 0 := by
    have := congrArg Complex.im hσ
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have hσre : 0 ≤ σSq.re :=
    nonneg_sigmaSq_re_of_charFun_eq_levyExponent1D hνp hνm hνip hνim hcf
  have hν_eq : νip = νim := eq_of_two_add_eq_isLevyMeasure hνip hνim hνim_eq
  have hQ : IsRationallyInfinitelyDivisible μ := by
    refine (isRationallyInfinitelyDivisible_iff_levyExponent1D μ).mpr
      ⟨inferInstance, γ₁.re, σSq.re, hσre, νp, νm, hνp, hνm, fun t ↦ ?_⟩
    rw [hcf t]; congr 1
    have hγc : (γ₁.re : ℂ) = γ₁ := Complex.ext rfl hγim.symm
    have hσc : (σSq.re : ℂ) = σSq := Complex.ext rfl hσim.symm
    simp only [levyExponent1D_def, hγc, hσc, hν_eq, sub_self, mul_zero, add_zero]
  exact ⟨hγim, hσim, hσre, hν_eq, hQ⟩

/-- **Berger's complex-to-real Lévy rigidity theorem** (repaired `x * 1_{[-1, 1]}(x)` truncated
kernel): if a probability measure `μ` on `ℝ` has characteristic function
`exp (levyExponentTruncated1D γ₁ σSq νp νm νip νim t)` with complex `(γ₁, σSq)` and four real
Lévy measures, then `γ₁.im = 0`, `σSq.im = 0`, `0 ≤ σSq.re`, `νip = νim`, and `μ` is rationally
infinitely divisible. -/
theorem berger_real_of_complex_levyExponentTruncated1D {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {γ₁ σSq : ℂ} {νp νm νip νim : Measure ℝ}
    (hνp : IsLevyMeasure νp) (hνm : IsLevyMeasure νm)
    (hνip : IsLevyMeasure νip) (hνim : IsLevyMeasure νim)
    (hcf : ∀ t : ℝ,
      charFun μ t = Complex.exp (levyExponentTruncated1D γ₁ σSq νp νm νip νim t)) :
    γ₁.im = 0 ∧ σSq.im = 0 ∧ 0 ≤ σSq.re ∧ νip = νim ∧ IsRationallyInfinitelyDivisible μ := by
  let Δ : ℂ := ((levyTruncatedDriftShift νp - levyTruncatedDriftShift νm : ℝ) : ℂ) +
    Complex.I * ((levyTruncatedDriftShift νip - levyTruncatedDriftShift νim : ℝ) : ℂ)
  have hcf' : ∀ t : ℝ, charFun μ t =
      Complex.exp (levyExponent1D (γ₁ - Δ) σSq νp νm νip νim t) := fun t ↦ by
    rw [hcf t, levyExponentTruncated1D_eq_levyExponent1D γ₁ σSq hνp hνm hνip hνim t]
  obtain ⟨hγ_eff, hσim, hσre, hν_eq, hQ⟩ :=
    berger_real_of_complex_levyExponent1D hνp hνm hνip hνim hcf'
  have hΔ_im : Δ.im = 0 := by simp [Δ, hν_eq]
  have hγim : γ₁.im = 0 := by
    have := hγ_eff
    simp only [Complex.sub_im, hΔ_im, sub_zero] at this
    exact this
  exact ⟨hγim, hσim, hσre, hν_eq, hQ⟩

end BergerRigidity

/-! ### 3. Khartov's `ψ`-ratio boundedness theorem -/

section KhartovCriterion

private lemma norm_charFun_le_measureReal (M : Measure ℝ) (t : ℝ) :
    ‖charFun M t‖ ≤ M.real Set.univ := by
  rw [charFun_apply_real]
  calc ‖∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂M‖
      ≤ ∫ x, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ ∂M :=
        norm_integral_le_integral_norm _
    _ = ∫ _, (1 : ℝ) ∂M := integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _)
    _ = M.real Set.univ := by simp

/-- **Khartov's `ψ`-ratio boundedness theorem**: for every rationally infinitely divisible
distribution `μ` on `ℝ` and every shift `τ : ℝ`, the second-difference Fourier ratio
`charFun μ (t - τ) * charFun μ (t + τ) / (charFun μ t) ^ 2` is uniformly bounded in `t : ℝ`. -/
theorem exists_bound_charFun_sub_mul_add_div_sq {μ : Measure ℝ}
    (hμ : IsRationallyInfinitelyDivisible μ) (τ : ℝ) :
    ∃ C > 0, ∀ t : ℝ,
      ‖charFun μ (t - τ) * charFun μ (t + τ) / (charFun μ t) ^ 2‖ ≤ C := by
  obtain ⟨-, γ, σSq, hσ, νp, νm, hνp, hνm, hcf⟩ :=
    (isRationallyInfinitelyDivisible_iff_levyExponent1D μ).mp hμ
  let Mp : Measure ℝ := secondDiffMeasure νp τ
  let Mm : Measure ℝ := secondDiffMeasure νm τ
  let R : ℝ := Mp.real Set.univ + Mm.real Set.univ
  refine ⟨Real.exp R, Real.exp_pos R, fun t ↦ ?_⟩
  let ψ : ℝ → ℂ := levyExponent1D (γ : ℂ) (σSq : ℂ) νp νm 0 0
  have hratio : charFun μ (t - τ) * charFun μ (t + τ) / (charFun μ t) ^ 2 =
      Complex.exp (ψ (t + τ) - 2 * ψ t + ψ (t - τ)) := by
    rw [hcf (t - τ), hcf (t + τ), hcf t, ← Complex.exp_add, ← Complex.exp_nat_mul,
      ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hsd := secondDiff_levyExponent1D (γ : ℂ) (σSq : ℂ) hνp hνm
    isLevyMeasure_zero isLevyMeasure_zero τ t
  have hre : (ψ (t + τ) - 2 * ψ t + ψ (t - τ)).re ≤ R := by
    change (levyExponent1D (γ : ℂ) (σSq : ℂ) νp νm 0 0 (t + τ) -
      2 * levyExponent1D (γ : ℂ) (σSq : ℂ) νp νm 0 0 t +
      levyExponent1D (γ : ℂ) (σSq : ℂ) νp νm 0 0 (t - τ)).re ≤ R
    rw [hsd]
    have h0 : secondDiffMeasure (0 : Measure ℝ) τ = 0 := by simp [secondDiffMeasure_def]
    simp only [h0, sub_self, mul_zero, add_zero, Complex.sub_re]
    have hσ_re : (-(σSq : ℂ) * (τ : ℂ) ^ 2).re = -(σSq * τ ^ 2) := by
      rw [show -(σSq : ℂ) * (τ : ℂ) ^ 2 = ((-(σSq * τ ^ 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hMp : -(charFun Mp t).re ≤ Mp.real Set.univ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_charFun_le_measureReal Mp t))
    have hMm : (charFun Mm t).re ≤ Mm.real Set.univ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_charFun_le_measureReal Mm t))
    have hσt : 0 ≤ σSq * τ ^ 2 := mul_nonneg hσ (sq_nonneg τ)
    dsimp only [Mp, Mm, R] at hMp hMm ⊢
    rw [hσ_re]; linarith
  rw [hratio, Complex.norm_exp]
  exact Real.exp_le_exp.mpr hre

end KhartovCriterion

end ProbabilityTheory
