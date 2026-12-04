/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weighted Total Variation and Weighted Perimeter by Duality

For an open set `Ω` of a finite-dimensional real inner product space `E`, a measure `μ`, and a
real-valued weight function `f : E → ℝ`, the **weighted total variation** of `u : E → ℝ` on `Ω`
is the extended supremum

`|Du|_f(Ω) = ⨆ { ∫ div φ * u ∂μ | φ ∈ 𝓓(Ω, E), ‖φ x‖ ≤ f x for all x }`

(`TauCeti.weightedTotalVariationOn`), and the **duality weighted perimeter** of a set `s : Set E`
in `Ω` is the weighted total variation of its indicator `s.indicator 1`
(`TauCeti.weightedPerimeterOn`).

Unlike Hausdorff-weighted perimeter over reduced boundaries (`TauCeti.weightedPerimeter` for
`ℝ≥0∞`-valued densities, whose divergence-duality characterization assumes `C¹` positivity),
`TauCeti.weightedTotalVariationOn` and `TauCeti.weightedPerimeterOn` are defined directly by
duality against `f`-bounded test vector fields, require no `C¹` or continuity regularity on `f`,
allow `f` to vanish or change sign (returning `0` when no admissible field exists), and satisfy
joint lower semicontinuity under simultaneously varying weights `f i → f₀` and functions
`u i → u₀` (or sets `s i → s₀`).

## Main declarations

* `TauCeti.weightedTotalVariationOn`, `TauCeti.weightedTotalVariationOn_def`,
  `TauCeti.ofReal_integral_le_weightedTotalVariationOn`, `TauCeti.weightedTotalVariationOn_le_iff`,
  `TauCeti.ofReal_abs_integral_le_weightedTotalVariationOn`: definition and duality API.
* `TauCeti.weightedTotalVariationOn_zero`, `TauCeti.weightedTotalVariationOn_neg`,
  `TauCeti.weightedTotalVariationOn_smul_of_nonneg`, `TauCeti.weightedTotalVariationOn_smul`,
  `TauCeti.weightedTotalVariationOn_smul_weight_of_nonneg`,
  `TauCeti.weightedTotalVariationOn_add_le`, `TauCeti.weightedTotalVariationOn_congr_ae`,
  `TauCeti.weightedTotalVariationOn_mono_weight`, `TauCeti.weightedTotalVariationOn_mono_weight_on`,
  `TauCeti.weightedTotalVariationOn_mono_opens`, `TauCeti.weightedTotalVariationOn_iSup_opens`,
  `TauCeti.weightedTotalVariationOn_const_one`, `TauCeti.weightedTotalVariationOn_const_of_nonneg`,
  `TauCeti.weightedTotalVariationOn_const_of_nonpos`,
  `TauCeti.weightedTotalVariationOn_add_const`, `TauCeti.weightedTotalVariationOn_const_fun`:
  structural, monotonicity, constant-weight, and Haar-invariance properties.
* `TauCeti.ofReal_mul_totalVariationOn_le_weightedTotalVariationOn`,
  `TauCeti.weightedTotalVariationOn_le_ofReal_mul_totalVariationOn`: two-sided comparison with the
  unweighted total variation `TauCeti.totalVariationOn`.
* `TauCeti.weightedPerimeterOn`, `TauCeti.weightedPerimeterOn_def`,
  `TauCeti.weightedPerimeterOn_eq_iSup`, `TauCeti.weightedPerimeterOn_empty`,
  `TauCeti.weightedPerimeterOn_univ`, `TauCeti.weightedPerimeterOn_compl`,
  `TauCeti.weightedPerimeterOn_congr_ae`, `TauCeti.weightedPerimeterOn_congr_of_inter_eq`,
  `TauCeti.weightedPerimeterOn_mono_opens`, `TauCeti.weightedPerimeterOn_mono_weight`,
  `TauCeti.weightedPerimeterOn_mono_weight_on`, `TauCeti.weightedPerimeterOn_const_one`,
  `TauCeti.weightedPerimeterOn_const_of_nonneg`, `TauCeti.weightedPerimeterOn_const_of_nonpos`,
  `TauCeti.ofReal_mul_perimeter_le_weightedPerimeterOn`,
  `TauCeti.weightedPerimeterOn_le_ofReal_mul_perimeter`: duality weighted perimeter and comparison
  with `TauCeti.perimeter`.
* `TauCeti.weightedTotalVariationOn_le_liminf`,
  `TauCeti.weightedTotalVariationOn_le_liminf_of_tendstoUniformlyOn`,
  `TauCeti.weightedPerimeterOn_le_liminf`,
  `TauCeti.weightedPerimeterOn_le_liminf_of_tendstoUniformlyOn`: joint lower semicontinuity under
  varying weights and `L¹_loc` (or local-in-measure) convergence.
* `TauCeti.weightedPerimeterOn_ball_one_add_norm_sq_witness` and
  `TauCeti.weightedTotalVariationOn_le_liminf_sharpness_witness`: non-trivial planar witnesses on
  `EuclideanSpace ℝ (Fin 2)` illustrating strict two-sided bounds and sharpness of the weight
  lower-bound hypothesis.
-/

@[expose] public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace Filter TestFunction Set
open scoped ENNReal NNReal Distributions Topology symmDiff

/-! ### Weighted total variation by duality -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω Ω' : Opens E} {f f₁ f₂ : E → ℝ} {u v : E → ℝ}

/-- The **weighted total variation** of `u : E → ℝ` on the open set `Ω` with weight
`f : E → ℝ`, relative to the measure `μ`: the extended supremum of `∫ div φ * u ∂μ` over test
vector fields `φ ∈ 𝓓(Ω, E)` satisfying `‖φ x‖ ≤ f x` everywhere. -/
def weightedTotalVariationOn (μ : Measure E) (Ω : Opens E) (f : E → ℝ) (u : E → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ f x), ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ)

/-- The defining supremum of `TauCeti.weightedTotalVariationOn`. -/
theorem weightedTotalVariationOn_def : weightedTotalVariationOn μ Ω f u =
    ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ f x), ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ) :=
  rfl

/-- An admissible test vector field bounded pointwise by `f` bounds the weighted total variation
from below. -/
theorem ofReal_integral_le_weightedTotalVariationOn (φ : 𝓓(Ω, E)) (hφ : ∀ x, ‖φ x‖ ≤ f x) :
    ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ) ≤ weightedTotalVariationOn μ Ω f u :=
  le_iSup₂ (f := fun (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ f x) ↦
    ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ)) φ hφ

/-- Upper bounds for the weighted total variation are tested on `f`-admissible test vector
fields. -/
theorem weightedTotalVariationOn_le_iff {c : ℝ≥0∞} : weightedTotalVariationOn μ Ω f u ≤ c ↔
    ∀ φ : 𝓓(Ω, E), (∀ x, ‖φ x‖ ≤ f x) →
      ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ) ≤ c :=
  iSup₂_le_iff

/-- Every `f`-admissible pairing is bounded in absolute value by the weighted total variation. -/
theorem ofReal_abs_integral_le_weightedTotalVariationOn (φ : 𝓓(Ω, E)) (hφ : ∀ x, ‖φ x‖ ≤ f x) :
    ENNReal.ofReal |∫ x, divergenceCLM φ x * u x ∂μ| ≤ weightedTotalVariationOn μ Ω f u := by
  rcases le_total 0 (∫ x, divergenceCLM φ x * u x ∂μ) with h | h
  · rw [abs_of_nonneg h]
    exact ofReal_integral_le_weightedTotalVariationOn φ hφ
  · have hneg : -∫ x, divergenceCLM φ x * u x ∂μ = ∫ x, divergenceCLM (-φ) x * u x ∂μ := by
      simp [← integral_neg]
    rw [abs_of_nonpos h, hneg]
    exact ofReal_integral_le_weightedTotalVariationOn (-φ) fun x ↦ by simpa using hφ x

/-- The weighted total variation of the zero function vanishes for every weight. -/
@[simp]
theorem weightedTotalVariationOn_zero : weightedTotalVariationOn μ Ω f 0 = 0 := by
  simp [weightedTotalVariationOn_def]

/-- Negating the function does not change the weighted total variation. -/
@[simp]
theorem weightedTotalVariationOn_neg :
    weightedTotalVariationOn μ Ω f (-u) = weightedTotalVariationOn μ Ω f u := by
  have key : ∀ w : E → ℝ, weightedTotalVariationOn μ Ω f (-w) ≤ weightedTotalVariationOn μ Ω f w :=
    fun w ↦ weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦ by
      have : ∫ x, divergenceCLM φ x * (-w) x ∂μ = ∫ x, divergenceCLM (-φ) x * w x ∂μ := by simp
      rw [this]
      exact ofReal_integral_le_weightedTotalVariationOn (-φ) fun x ↦ by simpa using hφ x
  exact le_antisymm (key u) (by simpa using key (-u))

/-- Positive homogeneity in the function: `|D(c u)|_f(Ω) = c |Du|_f(Ω)` for `c ≥ 0`. -/
theorem weightedTotalVariationOn_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    weightedTotalVariationOn μ Ω f (c • u) =
      ENNReal.ofReal c * weightedTotalVariationOn μ Ω f u := by
  simp_rw [weightedTotalVariationOn_def, ENNReal.mul_iSup]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul hc, ← integral_const_mul]
  congr 2 with x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Absolute homogeneity in the function: `|D(c u)|_f(Ω) = |c| |Du|_f(Ω)`. -/
theorem weightedTotalVariationOn_smul (c : ℝ) :
    weightedTotalVariationOn μ Ω f (c • u) = ‖c‖ₑ * weightedTotalVariationOn μ Ω f u := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, weightedTotalVariationOn_smul_of_nonneg hc]
  · rw [abs_of_nonpos hc, ← weightedTotalVariationOn_smul_of_nonneg (neg_nonneg.mpr hc), neg_smul,
      weightedTotalVariationOn_neg]

/-- **Locality.** The weighted total variation on `Ω` depends on `u` only almost everywhere on
`Ω`. -/
theorem weightedTotalVariationOn_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    weightedTotalVariationOn μ Ω f u = weightedTotalVariationOn μ Ω f v := by
  simp_rw [weightedTotalVariationOn_def, integral_divergenceCLM_mul_congr_ae h]

/-- **Global weight monotonicity.** If `f₁ x ≤ f₂ x` everywhere, then
`|Du|_{f₁}(Ω) ≤ |Du|_{f₂}(Ω)`. -/
theorem weightedTotalVariationOn_mono_weight (hf : ∀ x, f₁ x ≤ f₂ x) :
    weightedTotalVariationOn μ Ω f₁ u ≤ weightedTotalVariationOn μ Ω f₂ u :=
  weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦
    ofReal_integral_le_weightedTotalVariationOn φ fun x ↦ (hφ x).trans (hf x)

/-- **Domain weight monotonicity.** If `f₁ ≤ f₂` on `Ω` and `0 ≤ f₂` everywhere, then
`|Du|_{f₁}(Ω) ≤ |Du|_{f₂}(Ω)`. -/
theorem weightedTotalVariationOn_mono_weight_on (hf : ∀ x ∈ Ω, f₁ x ≤ f₂ x)
    (h₂ : ∀ x, 0 ≤ f₂ x) :
    weightedTotalVariationOn μ Ω f₁ u ≤ weightedTotalVariationOn μ Ω f₂ u := by
  refine weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦
    ofReal_integral_le_weightedTotalVariationOn φ fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set E)
  · exact (hφ x).trans (hf x hx)
  · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
    simpa [h0] using h₂ x

/-- Two nonnegative weights agreeing on `Ω` induce the same weighted total variation on `Ω`. -/
theorem weightedTotalVariationOn_congr_weight_on (hf : ∀ x ∈ Ω, f₁ x = f₂ x)
    (h₁ : ∀ x, 0 ≤ f₁ x) (h₂ : ∀ x, 0 ≤ f₂ x) :
    weightedTotalVariationOn μ Ω f₁ u = weightedTotalVariationOn μ Ω f₂ u :=
  le_antisymm
    (weightedTotalVariationOn_mono_weight_on (fun x hx ↦ (hf x hx).le) h₂)
    (weightedTotalVariationOn_mono_weight_on (fun x hx ↦ (hf x hx).symm.le) h₁)

/-- An `f`-admissible test vector field on `Ω` whose support lies in another open set `Ω'` is
admissible on `Ω'`, so its pairing is bounded by `|Du|_f(Ω')`. -/
theorem ofReal_integral_le_weightedTotalVariationOn_of_tsupport_subset (φ : 𝓓(Ω, E))
    (hφ : ∀ x, ‖φ x‖ ≤ f x) (hΩ' : tsupport φ ⊆ Ω') :
    ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ) ≤ weightedTotalVariationOn μ Ω' f u := by
  let φ' : 𝓓(Ω', E) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hΩ'⟩
  have hφ' (x : E) : divergenceCLM φ' x = divergenceCLM φ x := by simp [φ']
  simpa only [hφ'] using ofReal_integral_le_weightedTotalVariationOn (μ := μ) (u := u) φ' hφ

/-- **Monotonicity in the open set.** Weighted total variation grows with the open set. -/
theorem weightedTotalVariationOn_mono_opens (h : Ω' ≤ Ω) :
    weightedTotalVariationOn μ Ω' f u ≤ weightedTotalVariationOn μ Ω f u :=
  weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦
    ofReal_integral_le_weightedTotalVariationOn_of_tsupport_subset φ hφ (φ.tsupport_subset.trans h)

/-- **Inner continuity in the open set.** The weighted total variation on the union of a directed
family of open sets is the supremum of the weighted total variations on its members. -/
theorem weightedTotalVariationOn_iSup_opens {ι : Type*} {Ω : ι → Opens E}
    (hΩ : Directed (· ≤ ·) Ω) :
    weightedTotalVariationOn μ (⨆ i, Ω i) f u = ⨆ i, weightedTotalVariationOn μ (Ω i) f u := by
  refine le_antisymm (weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_)
    (iSup_le fun i ↦ weightedTotalVariationOn_mono_opens (le_iSup Ω i))
  obtain hι | hι := isEmpty_or_nonempty ι
  · have hφ0 : φ = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport fun hx ↦ by simpa using φ.tsupport_subset hx
    simp [hφ0]
  obtain ⟨i, hi⟩ := φ.hasCompactSupport.isCompact.elim_directed_cover (fun i ↦ (Ω i : Set E))
    (fun i ↦ (Ω i).isOpen) (by simpa using φ.tsupport_subset) (hΩ.mono_comp _ fun _ _ h ↦ h)
  exact le_iSup_of_le i
    (ofReal_integral_le_weightedTotalVariationOn_of_tsupport_subset φ hφ hi)

/-- **Nonpositive constant weights yield zero.** Whenever `c ≤ 0`, every test vector field
satisfying `‖φ x‖ ≤ c` vanishes (or no such field exists), so the weighted total variation is
`0`. -/
theorem weightedTotalVariationOn_const_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    weightedTotalVariationOn μ Ω (fun _ ↦ c) u = 0 := by
  refine le_antisymm (weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_) bot_le
  have hφ0 : φ = 0 := by
    ext x
    exact norm_le_zero_iff.1 ((hφ x).trans hc)
  simp [hφ0]

/-- Unit constant weight recovers `TauCeti.totalVariationOn`. -/
@[simp]
theorem weightedTotalVariationOn_const_one :
    weightedTotalVariationOn μ Ω 1 u = totalVariationOn μ Ω u := by
  simp only [weightedTotalVariationOn_def, totalVariationOn_def, Pi.one_apply]

/-- Positive homogeneity in the weight: for `0 ≤ c`,
`weightedTotalVariationOn μ Ω (fun x ↦ c * f x) u` equals
`ENNReal.ofReal c * weightedTotalVariationOn μ Ω f u`. -/
theorem weightedTotalVariationOn_smul_weight_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    weightedTotalVariationOn μ Ω (fun x ↦ c * f x) u =
      ENNReal.ofReal c * weightedTotalVariationOn μ Ω f u := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using weightedTotalVariationOn_const_of_nonpos (μ := μ) (Ω := Ω) (u := u) le_rfl
  refine le_antisymm ?_ ?_
  · refine weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
    let ψ : 𝓓(Ω, E) := c⁻¹ • φ
    have hψ : ∀ x, ‖ψ x‖ ≤ f x := fun x ↦ by
      simpa [ψ, norm_smul, abs_of_pos hcpos, inv_mul_le_iff₀ hcpos] using hφ x
    have hdiv : ∫ x, divergenceCLM φ x * u x ∂μ = c * ∫ x, divergenceCLM ψ x * u x ∂μ := by
      rw [← integral_const_mul]
      congr 1 with x
      simp only [ψ, map_smul, _root_.smul_apply, smul_eq_mul]
      field_simp
    rw [hdiv, ENNReal.ofReal_mul hcpos.le]
    gcongr
    exact ofReal_integral_le_weightedTotalVariationOn ψ hψ
  · rw [weightedTotalVariationOn_def, ENNReal.mul_iSup]
    refine iSup_le fun ψ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hψ ↦ ?_
    let φ : 𝓓(Ω, E) := c • ψ
    have hφ : ∀ x, ‖φ x‖ ≤ c * f x := fun x ↦ by
      simpa [φ, norm_smul, abs_of_pos hcpos] using mul_le_mul_of_nonneg_left (hψ x) hcpos.le
    have hdiv : c * ∫ x, divergenceCLM ψ x * u x ∂μ = ∫ x, divergenceCLM φ x * u x ∂μ := by
      rw [← integral_const_mul]
      congr 1 with x
      simp only [φ, map_smul, _root_.smul_apply, smul_eq_mul]
      ring
    rw [← ENNReal.ofReal_mul hcpos.le, hdiv]
    exact ofReal_integral_le_weightedTotalVariationOn φ hφ

/-- **Nonnegative constant weights scale multiplicatively.** For `0 ≤ c`,
`weightedTotalVariationOn μ Ω (fun _ ↦ c) u = ENNReal.ofReal c * totalVariationOn μ Ω u`. -/
theorem weightedTotalVariationOn_const_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    weightedTotalVariationOn μ Ω (fun _ ↦ c) u = ENNReal.ofReal c * totalVariationOn μ Ω u := by
  simpa only [Pi.one_apply, mul_one, weightedTotalVariationOn_const_one] using
    weightedTotalVariationOn_smul_weight_of_nonneg (μ := μ) (Ω := Ω) (f := 1) (u := u) hc

/-- **Subadditivity in the function.** For `u` locally integrable on `Ω`,
`|D(u + v)|_f(Ω) ≤ |Du|_f(Ω) + |Dv|_f(Ω)`. -/
theorem weightedTotalVariationOn_add_le [OpensMeasurableSpace E]
    (hu : LocallyIntegrableOn u Ω μ) :
    weightedTotalVariationOn μ Ω f (u + v) ≤
      weightedTotalVariationOn μ Ω f u + weightedTotalVariationOn μ Ω f v := by
  refine weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hiu : Integrable (fun x ↦ divergenceCLM φ x * u x) μ := by
    simpa using TestFunction.integrable_smul (divergenceCLM φ) hu
  by_cases hiv : Integrable (fun x ↦ divergenceCLM φ x * v x) μ
  · have hsplit : ∫ x, divergenceCLM φ x * (u + v) x ∂μ =
        ∫ x, divergenceCLM φ x * u x ∂μ + ∫ x, divergenceCLM φ x * v x ∂μ := by
      simp_rw [Pi.add_apply, mul_add]
      exact integral_add hiu hiv
    rw [hsplit]
    exact ENNReal.ofReal_add_le.trans (add_le_add
      (ofReal_integral_le_weightedTotalVariationOn φ hφ)
      (ofReal_integral_le_weightedTotalVariationOn φ hφ))
  · rw [integral_undef fun h ↦ hiv ((h.sub hiu).congr (.of_forall fun x ↦ by simp [mul_add]))]
    simp

/-- **Lower comparison with unweighted total variation.** If `0 ≤ c`, `c ≤ f` on `Ω`, and `0 ≤ f`
everywhere, then `ENNReal.ofReal c * totalVariationOn μ Ω u ≤ weightedTotalVariationOn μ Ω f u`. -/
theorem ofReal_mul_totalVariationOn_le_weightedTotalVariationOn {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ Ω, c ≤ f x) (hf₀ : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal c * totalVariationOn μ Ω u ≤ weightedTotalVariationOn μ Ω f u := by
  rw [← weightedTotalVariationOn_const_of_nonneg hc]
  exact weightedTotalVariationOn_mono_weight_on hf hf₀

/-- **Upper comparison with unweighted total variation.** If `0 ≤ c` and `f ≤ c` on `Ω`, then
`weightedTotalVariationOn μ Ω f u ≤ ENNReal.ofReal c * totalVariationOn μ Ω u`. -/
theorem weightedTotalVariationOn_le_ofReal_mul_totalVariationOn {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ Ω, f x ≤ c) :
    weightedTotalVariationOn μ Ω f u ≤ ENNReal.ofReal c * totalVariationOn μ Ω u := by
  rw [← weightedTotalVariationOn_const_of_nonneg hc]
  refine weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦
    ofReal_integral_le_weightedTotalVariationOn φ fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set E)
  · exact (hφ x).trans (hf x hx)
  · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
    simpa [h0] using hc

section Haar

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- Against an additive Haar measure, adding a constant does not change the weighted total
variation. -/
@[simp]
theorem weightedTotalVariationOn_add_const (c : ℝ) :
    weightedTotalVariationOn μ Ω f (fun x ↦ u x + c) = weightedTotalVariationOn μ Ω f u := by
  simp_rw [weightedTotalVariationOn_def]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  have hc : Integrable (fun x ↦ divergenceCLM φ x * c) μ :=
    ((divergenceCLM φ).integrable ((locallyIntegrable_const 1).locallyIntegrableOn _)).mul_const c
  have hc0 : ∫ x, divergenceCLM φ x * c ∂μ = 0 := by
    rw [integral_mul_const, TestFunction.integral_divergenceCLM_eq_zero, zero_mul]
  simp_rw [mul_add]
  by_cases hu : Integrable (fun x ↦ divergenceCLM φ x * u x) μ
  · rw [integral_add hu hc, hc0, add_zero]
  · rw [integral_undef hu, integral_undef fun h ↦ hu <| by
      simpa only [Pi.sub_def, add_sub_cancel_right] using h.sub hc]

/-- Against an additive Haar measure, `c - u` has the same weighted total variation as `u`. -/
@[simp]
theorem weightedTotalVariationOn_const_sub (c : ℝ) :
    weightedTotalVariationOn μ Ω f (fun x ↦ c - u x) = weightedTotalVariationOn μ Ω f u := by
  rw [← weightedTotalVariationOn_neg (u := u), ← weightedTotalVariationOn_add_const (u := -u) c]
  simp only [Pi.neg_apply, neg_add_eq_sub]

/-- Against an additive Haar measure, every constant function has weighted total variation
zero. -/
@[simp]
theorem weightedTotalVariationOn_const_fun (c : ℝ) :
    weightedTotalVariationOn μ Ω f (fun _ ↦ c) = 0 := by
  simpa using weightedTotalVariationOn_add_const (μ := μ) (Ω := Ω) (f := f) (u := 0) c

end Haar

end Basic

/-! ### Duality weighted perimeter -/

section Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω Ω' : Opens E} {f f₁ f₂ : E → ℝ} {s t : Set E}

/-- The **duality weighted perimeter** of a set `s` in the open set `Ω` with weight `f : E → ℝ`,
relative to `μ`: the weighted total variation `weightedTotalVariationOn μ Ω f (s.indicator 1)`.
Unlike `TauCeti.weightedPerimeter`, this duality notion places the weight inside the pointwise
test-field constraint `‖φ x‖ ≤ f x` and requires no `C¹` regularity on `f`. -/
def weightedPerimeterOn (μ : Measure E) (Ω : Opens E) (f : E → ℝ) (s : Set E) : ℝ≥0∞ :=
  weightedTotalVariationOn μ Ω f (s.indicator 1)

/-- The duality weighted perimeter is the weighted total variation of the indicator. -/
theorem weightedPerimeterOn_def :
    weightedPerimeterOn μ Ω f s = weightedTotalVariationOn μ Ω f (s.indicator 1) :=
  rfl

/-- **Duality weighted perimeter by set integration.** For a null-measurable set `s`,
`weightedPerimeterOn μ Ω f s = ⨆ { ∫_s div φ ∂μ | φ ∈ 𝓓(Ω, E), ‖φ x‖ ≤ f x }`. -/
theorem weightedPerimeterOn_eq_iSup (hs : NullMeasurableSet s μ) :
    weightedPerimeterOn μ Ω f s =
      ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ f x), ENNReal.ofReal (∫ x in s, divergenceCLM φ x ∂μ) := by
  rw [weightedPerimeterOn_def, weightedTotalVariationOn_def]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  rw [← integral_indicator₀ hs]
  congr 1 with x
  by_cases hx : x ∈ s <;> simp [hx]

/-- The empty set has zero duality weighted perimeter. -/
@[simp]
theorem weightedPerimeterOn_empty : weightedPerimeterOn μ Ω f ∅ = 0 := by
  rw [weightedPerimeterOn_def, indicator_empty]
  exact weightedTotalVariationOn_zero

/-- **Locality.** Modifying a set by a `μ.restrict Ω`-null set preserves `weightedPerimeterOn`. -/
theorem weightedPerimeterOn_congr_ae (h : s =ᵐ[μ.restrict Ω] t) :
    weightedPerimeterOn μ Ω f s = weightedPerimeterOn μ Ω f t :=
  weightedTotalVariationOn_congr_ae (indicator_ae_eq_of_ae_eq_set h)

/-- Sets agreeing on `Ω` have the same duality weighted perimeter in `Ω`. -/
theorem weightedPerimeterOn_congr_of_inter_eq [OpensMeasurableSpace E] (h : s ∩ Ω = t ∩ Ω) :
    weightedPerimeterOn μ Ω f s = weightedPerimeterOn μ Ω f t :=
  weightedPerimeterOn_congr_ae <| eventuallyEqSet_iff.2 <|
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ by
      simpa [hy] using Set.ext_iff.1 h y

/-- Duality weighted perimeter grows with the open set. -/
theorem weightedPerimeterOn_mono_opens (h : Ω' ≤ Ω) :
    weightedPerimeterOn μ Ω' f s ≤ weightedPerimeterOn μ Ω f s :=
  weightedTotalVariationOn_mono_opens h

/-- Global weight monotonicity for duality weighted perimeter. -/
theorem weightedPerimeterOn_mono_weight (hf : ∀ x, f₁ x ≤ f₂ x) :
    weightedPerimeterOn μ Ω f₁ s ≤ weightedPerimeterOn μ Ω f₂ s :=
  weightedTotalVariationOn_mono_weight hf

/-- Domain weight monotonicity for duality weighted perimeter when `0 ≤ f₂` everywhere. -/
theorem weightedPerimeterOn_mono_weight_on (hf : ∀ x ∈ Ω, f₁ x ≤ f₂ x) (h₂ : ∀ x, 0 ≤ f₂ x) :
    weightedPerimeterOn μ Ω f₁ s ≤ weightedPerimeterOn μ Ω f₂ s :=
  weightedTotalVariationOn_mono_weight_on hf h₂

/-- Nonpositive constant weights give zero duality weighted perimeter. -/
theorem weightedPerimeterOn_const_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    weightedPerimeterOn μ Ω (fun _ ↦ c) s = 0 :=
  weightedTotalVariationOn_const_of_nonpos hc

/-- Nonnegative constant weights scale `TauCeti.perimeter` multiplicatively. -/
theorem weightedPerimeterOn_const_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    weightedPerimeterOn μ Ω (fun _ ↦ c) s = ENNReal.ofReal c * perimeter μ Ω s := by
  rw [weightedPerimeterOn_def, weightedTotalVariationOn_const_of_nonneg hc, perimeter_def]

/-- Unit constant weight recovers `TauCeti.perimeter`. -/
@[simp]
theorem weightedPerimeterOn_const_one : weightedPerimeterOn μ Ω 1 s = perimeter μ Ω s := by
  rw [weightedPerimeterOn_def, weightedTotalVariationOn_const_one, perimeter_def]

/-- Lower comparison between `weightedPerimeterOn` and `TauCeti.perimeter`. -/
theorem ofReal_mul_perimeter_le_weightedPerimeterOn {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ Ω, c ≤ f x) (hf₀ : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal c * perimeter μ Ω s ≤ weightedPerimeterOn μ Ω f s := by
  rw [weightedPerimeterOn_def, perimeter_def]
  exact ofReal_mul_totalVariationOn_le_weightedTotalVariationOn hc hf hf₀

/-- Upper comparison between `weightedPerimeterOn` and `TauCeti.perimeter`. -/
theorem weightedPerimeterOn_le_ofReal_mul_perimeter {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ Ω, f x ≤ c) :
    weightedPerimeterOn μ Ω f s ≤ ENNReal.ofReal c * perimeter μ Ω s := by
  rw [weightedPerimeterOn_def, perimeter_def]
  exact weightedTotalVariationOn_le_ofReal_mul_totalVariationOn hc hf

section Haar

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- Against an additive Haar measure, complements have equal duality weighted perimeter. -/
@[simp]
theorem weightedPerimeterOn_compl :
    weightedPerimeterOn μ Ω f sᶜ = weightedPerimeterOn μ Ω f s := by
  have h : sᶜ.indicator (1 : E → ℝ) = fun x ↦ (-s.indicator 1) x + 1 := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [weightedPerimeterOn_def, weightedPerimeterOn_def, h, weightedTotalVariationOn_add_const,
    weightedTotalVariationOn_neg]

/-- Against an additive Haar measure, the whole space has zero duality weighted perimeter. -/
@[simp]
theorem weightedPerimeterOn_univ : weightedPerimeterOn μ Ω f univ = 0 := by
  rw [← compl_empty, weightedPerimeterOn_compl, weightedPerimeterOn_empty]

end Haar

end Perimeter

/-! ### Joint lower semicontinuity -/

section LowerSemicontinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}

omit [FiniteDimensional ℝ E] in
private lemma tendsto_integral_mul_of_tendsto_lintegral_enorm_sub {ι : Type*} {l : Filter ι}
    {u : ι → E → ℝ} {u₀ : E → ℝ} (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ)
    (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (h : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0))
    (ψ : 𝓓(Ω, ℝ)) :
    Tendsto (fun i ↦ ∫ x, ψ x * u i x ∂μ) l (𝓝 (∫ x, ψ x * u₀ x ∂μ)) := by
  have hbound (w : E → ℝ) : ‖∫ x, ψ x * w x ∂μ‖ₑ ≤
      ‖(ψ : BoundedContinuousFunction E ℝ)‖ₑ * ∫⁻ x in tsupport ψ, ‖w x‖ₑ ∂μ := by
    rw [← lintegral_const_mul' _ _ eNorm_ne_top,
      ← lintegral_indicator (isClosed_tsupport _).measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ tsupport ψ
    · rw [Set.indicator_of_mem hx, eNorm_mul]
      gcongr
      exact eNorm_le_iff_norm_le.mpr <| by
        simpa using (ψ : BoundedContinuousFunction E ℝ).norm_coe_le_norm x
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [tendsto_iff_edist_tendsto_0]
  have hlim := ENNReal.Tendsto.const_mul (a := ‖(ψ : BoundedContinuousFunction E ℝ)‖ₑ)
    (h _ ψ.hasCompactSupport.isCompact ψ.tsupport_subset) (Or.inr eNorm_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) (hu.mono fun i hi ↦ ?_)
  rw [eDist_eq_eNorm_sub,
    ← integral_sub (by simpa using ψ.integrable_smul hi)
      (by simpa using ψ.integrable_smul hu₀)]
  simpa only [mul_sub] using hbound fun x ↦ u i x - u₀ x

/-- **Joint lower semicontinuity of weighted total variation.** Suppose `f i ≥ 0` everywhere
eventually along `l`, `θ * f₀ ≤ f i` eventually on every compact `K ⊆ Ω` for every `θ ∈ [0, 1)`,
and `u i → u₀` in `L¹_loc(Ω, μ)`. Then `weightedTotalVariationOn μ Ω f₀ u₀` is at most
`liminf (fun i ↦ weightedTotalVariationOn μ Ω (f i) (u i)) l`. -/
theorem weightedTotalVariationOn_le_liminf {ι : Type*} {l : Filter ι}
    {f : ι → E → ℝ} {f₀ : E → ℝ} {u : ι → E → ℝ} {u₀ : E → ℝ}
    (hf_nonneg : ∀ᶠ i in l, ∀ x, 0 ≤ f i x)
    (hf_lim : ∀ K, IsCompact K → K ⊆ Ω → ∀ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ᶠ i in l, ∀ x ∈ K, θ * f₀ x ≤ f i x)
    (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ) (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (hu_lim : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) :
    weightedTotalVariationOn μ Ω f₀ u₀ ≤
      liminf (fun i ↦ weightedTotalVariationOn μ Ω (f i) (u i)) l := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  refine weightedTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hconv : Tendsto (fun i ↦ ∫ x, divergenceCLM φ x * u i x ∂μ) l
      (𝓝 (∫ x, divergenceCLM φ x * u₀ x ∂μ)) :=
    tendsto_integral_mul_of_tendsto_lintegral_enorm_sub hu hu₀ hu_lim (divergenceCLM φ)
  have hstep : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal θ * ENNReal.ofReal (∫ x, divergenceCLM φ x * u₀ x ∂μ) ≤
        liminf (fun i ↦ weightedTotalVariationOn μ Ω (f i) (u i)) l := by
    intro θ ⟨hθ0, hθ1⟩
    have hθ_mem : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨hθ0.le, hθ1⟩
    have hev : ∀ᶠ i in l, ENNReal.ofReal θ * ENNReal.ofReal (∫ x, divergenceCLM φ x * u i x ∂μ) ≤
        weightedTotalVariationOn μ Ω (f i) (u i) := by
      filter_upwards [hf_nonneg,
        hf_lim (tsupport φ) φ.hasCompactSupport.isCompact φ.tsupport_subset θ hθ_mem]
        with i hi0 hiK
      let ψ : 𝓓(Ω, E) := θ • φ
      have hψ : ∀ x, ‖ψ x‖ ≤ f i x := fun x ↦ by
        by_cases hx : x ∈ tsupport (φ : E → E)
        · rw [show ψ x = θ • φ x from rfl, norm_smul, Real.norm_of_nonneg hθ0.le]
          exact (mul_le_mul_of_nonneg_left (hφ x) hθ0.le).trans (hiK x hx)
        · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
          simpa [ψ, h0] using hi0 x
      have hdiv : ∫ x, divergenceCLM ψ x * u i x ∂μ =
          θ * ∫ x, divergenceCLM φ x * u i x ∂μ := by
        rw [← integral_const_mul]
        congr 1 with x
        simp only [ψ, map_smul, _root_.smul_apply, smul_eq_mul]
        ring
      rw [← ENNReal.ofReal_mul hθ0.le, ← hdiv]
      exact ofReal_integral_le_weightedTotalVariationOn ψ hψ
    have htend : Tendsto (fun i ↦ ENNReal.ofReal θ *
          ENNReal.ofReal (∫ x, divergenceCLM φ x * u i x ∂μ)) l
        (𝓝 (ENNReal.ofReal θ * ENNReal.ofReal (∫ x, divergenceCLM φ x * u₀ x ∂μ))) :=
      ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hconv)
        (Or.inr ENNReal.ofReal_ne_top)
    rw [← htend.liminf_eq]
    exact liminf_le_liminf hev
  let θ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hθ_mem (n : ℕ) : θ n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor <;> dsimp only [θ]
    · have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      linarith
    · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  have hθ_tend : Tendsto θ atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [θ] using tendsto_const_nhds.sub hinv
  have hlim_θ : Tendsto
      (fun n ↦ ENNReal.ofReal (θ n) * ENNReal.ofReal (∫ x, divergenceCLM φ x * u₀ x ∂μ))
      atTop (𝓝 (ENNReal.ofReal (∫ x, divergenceCLM φ x * u₀ x ∂μ))) := by
    have hm := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 1).comp hθ_tend)
      (Or.inr ENNReal.ofReal_ne_top) (b := ENNReal.ofReal (∫ x, divergenceCLM φ x * u₀ x ∂μ))
    simpa [ENNReal.ofReal_one, one_mul] using hm
  exact le_of_tendsto' hlim_θ fun n ↦ hstep (θ n) (hθ_mem n)

/-- **Joint lower semicontinuity under uniform convergence of positive continuous weights.**
If `f₀` is continuous and strictly positive on `Ω`, `f i ≥ 0` everywhere eventually along `l`,
`f i → f₀` uniformly on every compact `K ⊆ Ω`, and `u i → u₀` in `L¹_loc(Ω, μ)`, then
`weightedTotalVariationOn μ Ω f₀ u₀` is at most
`liminf (fun i ↦ weightedTotalVariationOn μ Ω (f i) (u i)) l`. -/
theorem weightedTotalVariationOn_le_liminf_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {f : ι → E → ℝ} {f₀ : E → ℝ} {u : ι → E → ℝ} {u₀ : E → ℝ}
    (hf₀_cont : ContinuousOn f₀ Ω) (hf₀_pos : ∀ x ∈ Ω, 0 < f₀ x)
    (hf_nonneg : ∀ᶠ i in l, ∀ x, 0 ≤ f i x)
    (hf_unif : ∀ K, IsCompact K → K ⊆ Ω → TendstoUniformlyOn f f₀ l K)
    (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ) (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (hu_lim : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) :
    weightedTotalVariationOn μ Ω f₀ u₀ ≤
      liminf (fun i ↦ weightedTotalVariationOn μ Ω (f i) (u i)) l := by
  refine weightedTotalVariationOn_le_liminf hf_nonneg (fun K hK hKΩ θ ⟨hθ0, hθ1⟩ ↦ ?_)
    hu hu₀ hu_lim
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ hx ↦ False.elim hx
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne (hf₀_cont.mono hKΩ)
  have hm_pos : 0 < f₀ x₀ := hf₀_pos x₀ (hKΩ hx₀K)
  have hε : 0 < (1 - θ) * f₀ x₀ := mul_pos (sub_pos.mpr hθ1) hm_pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hf_unif K hK hKΩ) ((1 - θ) * f₀ x₀) hε]
    with i hi x hxK
  have hdist := hi x hxK
  rw [Real.dist_eq, abs_lt] at hdist
  have hsub : f₀ x - f i x < (1 - θ) * f₀ x :=
    hdist.2.trans_le (mul_le_mul_of_nonneg_left (hx₀_min hxK) (sub_nonneg.mpr hθ1.le))
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_lintegral_enorm_indicator_sub {ι : Type*} {l : Filter ι}
    {s : ι → Set E} {s₀ : Set E} {K : Set E} (hK : IsCompact K)
    (hs_lim : Tendsto (fun i ↦ μ ((s i ∆ s₀) ∩ K)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x in K, ‖(s i).indicator (1 : E → ℝ) x - s₀.indicator 1 x‖ₑ ∂μ) l
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_lim
    (fun _ ↦ zero_le) fun i ↦ ?_
  have hpt : ∀ x, ‖(s i).indicator (1 : E → ℝ) x - s₀.indicator 1 x‖ₑ =
      (s i ∆ s₀).indicator 1 x := fun x ↦ by
    by_cases h₁ : x ∈ s i <;> by_cases h₂ : x ∈ s₀ <;> simp [mem_symmDiff, h₁, h₂]
  simp_rw [hpt]
  exact (lintegral_indicator_one_le _).trans (Measure.restrict_apply' hK.isClosed.measurableSet).le

/-- **Joint lower semicontinuity of duality weighted perimeter.** Under the weight conditions of
`TauCeti.weightedTotalVariationOn_le_liminf` and local convergence in measure
`μ ((s i ∆ s₀) ∩ K) → 0` for null-measurable sets `s i` and `s₀`,
`weightedPerimeterOn μ Ω f₀ s₀ ≤ liminf (fun i ↦ weightedPerimeterOn μ Ω (f i) (s i)) l`. -/
theorem weightedPerimeterOn_le_liminf [IsLocallyFiniteMeasure μ] {ι : Type*} {l : Filter ι}
    {f : ι → E → ℝ} {f₀ : E → ℝ} {s : ι → Set E} {s₀ : Set E}
    (hf_nonneg : ∀ᶠ i in l, ∀ x, 0 ≤ f i x)
    (hf_lim : ∀ K, IsCompact K → K ⊆ Ω → ∀ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ᶠ i in l, ∀ x ∈ K, θ * f₀ x ≤ f i x)
    (hs : ∀ᶠ i in l, NullMeasurableSet (s i) μ) (hs₀ : NullMeasurableSet s₀ μ)
    (hs_lim : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ μ ((s i ∆ s₀) ∩ K)) l (𝓝 0)) :
    weightedPerimeterOn μ Ω f₀ s₀ ≤
      liminf (fun i ↦ weightedPerimeterOn μ Ω (f i) (s i)) l :=
  weightedTotalVariationOn_le_liminf hf_nonneg hf_lim
    (hs.mono fun _ hi ↦ locallyIntegrableOn_indicator_const (hi.mono Measure.restrict_le_self) 1)
    (locallyIntegrableOn_indicator_const (hs₀.mono Measure.restrict_le_self) 1)
    fun K hK hKΩ ↦ tendsto_lintegral_enorm_indicator_sub hK (hs_lim K hK hKΩ)

/-- **Joint lower semicontinuity of duality weighted perimeter** for continuous strictly positive
weights converging uniformly on compact subsets of `Ω`. -/
theorem weightedPerimeterOn_le_liminf_of_tendstoUniformlyOn [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {f : ι → E → ℝ} {f₀ : E → ℝ} {s : ι → Set E} {s₀ : Set E}
    (hf₀_cont : ContinuousOn f₀ Ω) (hf₀_pos : ∀ x ∈ Ω, 0 < f₀ x)
    (hf_nonneg : ∀ᶠ i in l, ∀ x, 0 ≤ f i x)
    (hf_unif : ∀ K, IsCompact K → K ⊆ Ω → TendstoUniformlyOn f f₀ l K)
    (hs : ∀ᶠ i in l, NullMeasurableSet (s i) μ) (hs₀ : NullMeasurableSet s₀ μ)
    (hs_lim : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ μ ((s i ∆ s₀) ∩ K)) l (𝓝 0)) :
    weightedPerimeterOn μ Ω f₀ s₀ ≤
      liminf (fun i ↦ weightedPerimeterOn μ Ω (f i) (s i)) l :=
  weightedTotalVariationOn_le_liminf_of_tendstoUniformlyOn hf₀_cont hf₀_pos hf_nonneg hf_unif
    (hs.mono fun _ hi ↦ locallyIntegrableOn_indicator_const (hi.mono Measure.restrict_le_self) 1)
    (locallyIntegrableOn_indicator_const (hs₀.mono Measure.restrict_le_self) 1)
    fun K hK hKΩ ↦ tendsto_lintegral_enorm_indicator_sub hK (hs_lim K hK hKΩ)

end LowerSemicontinuity

/-! ### Planar concrete witnesses -/

section Witnesses

private lemma perimeter_ball_two_eq :
    perimeter (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        ⟨Metric.ball 0 2, Metric.isOpen_ball⟩ (Metric.ball 0 1) =
      2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let V : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
      Metric.isClosed_closedBall.isOpen_compl⟩
  have hcover : Ω ⊔ V = ⊤ := by
    ext x
    simp only [Opens.coe_sup, Opens.coe_top, mem_union, Opens.coe_mk, mem_ball_zero_iff,
      mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_univ, iff_true, Ω, V]
    rcases lt_or_ge ‖x‖ 2 with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by linarith)
  have hV0 : perimeter (volume : Measure (EuclideanSpace ℝ (Fin 2))) V s = 0 := by
    rw [perimeter_congr_of_inter_eq (t := ∅) (by
      ext x
      simp only [mem_inter_iff, mem_ball_zero_iff, Opens.coe_mk, mem_compl_iff,
        mem_closedBall_zero_iff, not_le, empty_inter, mem_empty_iff_false, iff_false, not_and,
        s, V]
      intro hx
      linarith), perimeter_empty]
  have htop_le : perimeter (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ s ≤
      perimeter volume Ω s := by
    have hsup := totalVariationOn_sup_le (μ := volume) (Ω := Ω) (Ω' := V) (u := s.indicator 1)
      (((locallyIntegrable_const (1 : ℝ)).indicator
        (measurableSet_ball (x := 0) (ε := 1))).locallyIntegrableOn _)
    rw [hcover, ← perimeter_def, ← perimeter_def, ← perimeter_def, hV0, add_zero] at hsup
    exact hsup
  have hpeq : perimeter (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω s =
      perimeter volume ⊤ s :=
    le_antisymm (perimeter_mono le_top) htop_le
  rw [hpeq, perimeter_ball one_pos, finrank_euclideanSpace_fin]
  norm_num

/-- **Positive concrete witness on `EuclideanSpace ℝ (Fin 2)`.** On the open disk `B(0, 2)` with
weight `f x = 1 + ‖x‖ ^ 2`, the duality weighted perimeter of the unit disk `B(0, 1)` is positive,
finite, and bounded strictly between `perimeter volume Ω s` and `5 * perimeter volume Ω s`. -/
theorem weightedPerimeterOn_ball_one_add_norm_sq_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
    let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    0 < weightedPerimeterOn volume Ω f s ∧
    weightedPerimeterOn volume Ω f s < ⊤ ∧
    perimeter volume Ω s < weightedPerimeterOn volume Ω f s ∧
    weightedPerimeterOn volume Ω f s < 5 * perimeter volume Ω s := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  set s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hvol_pos : 0 < volume s :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 one_pos)
  have hvol_top : volume s < ⊤ := measure_ball_lt_top
  have hper_eq : perimeter volume Ω s = 2 * volume s := perimeter_ball_two_eq
  have hper_pos : 0 < perimeter volume Ω s := by
    rw [hper_eq]
    exact ENNReal.mul_pos (by norm_num) hvol_pos.ne'
  have hper_top : perimeter volume Ω s < ⊤ := by
    rw [hper_eq]
    exact ENNReal.mul_lt_top (by norm_num) hvol_top
  let θ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hθ_supp : Function.support (θ : EuclideanSpace ℝ (Fin 2) → ℝ) = Metric.ball 0 (3 / 2) :=
    θ.support_eq
  have hφ_tsupp : tsupport (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((3 / 2 : ℝ) * θ x) • x) ⊆ Ω := by
    refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 2))
    rw [Function.mem_support] at hx
    have hθx : x ∈ Function.support (θ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      Function.mem_support.2 fun h0 ↦ hx (by simp [h0])
    rw [hθ_supp] at hθx
    exact Metric.ball_subset_closedBall hθx
  let φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ ((3 / 2 : ℝ) * θ x) • x,
      (contDiff_const.mul θ.contDiff).smul contDiff_id,
      θ.hasCompactSupport.mul_left.smul_right, hφ_tsupp⟩
  have hφ_adm : ∀ x, ‖φ x‖ ≤ f x := fun x ↦ by
    simp only [φ, TestFunction.coe_mk, f]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) θ.nonneg)]
    have h1 : θ x ≤ 1 := θ.le_one
    have h0 : 0 ≤ θ x := θ.nonneg
    nlinarith [sq_nonneg (‖x‖ - 3 / 4), norm_nonneg x]
  have hdiv_s : ∀ x ∈ s, divergenceCLM φ x = 3 := fun x hx ↦ by
    have hloc : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x]
        fun y ↦ (3 / 2 : ℝ) • y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      simp only [φ, TestFunction.coe_mk]
      rw [θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), mul_one]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) • y)
        ((3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).const_smul (3 / 2 : ℝ)
    rw [divergenceCLM_apply, hloc.fderiv_eq, hd.fderiv]
    simp
  have hlow : 3 * volume s ≤ weightedPerimeterOn volume Ω f s := by
    have hint_eq : ∫ x, divergenceCLM φ x * s.indicator 1 x ∂volume = 3 * volume.real s := by
      have heq : (fun x ↦ divergenceCLM φ x * s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
          s.indicator (fun x ↦ divergenceCLM φ x) := by
        ext x
        by_cases hx : x ∈ s <;> simp [hx]
      rw [heq, integral_indicator measurableSet_ball,
        setIntegral_congr_fun measurableSet_ball hdiv_s, setIntegral_const, smul_eq_mul,
        mul_comm]
    have h3 : (3 : ℝ≥0∞) * volume s = ENNReal.ofReal (3 * volume.real s) := by
      rw [ENNReal.ofReal_mul (by norm_num), ofReal_measureReal hvol_top.ne]
      norm_num
    rw [h3, ← hint_eq, weightedPerimeterOn_def]
    exact ofReal_integral_le_weightedTotalVariationOn φ hφ_adm
  have hstrict_low : perimeter volume Ω s < weightedPerimeterOn volume Ω f s := by
    rw [hper_eq, mul_comm 2 (volume s)]
    refine (ENNReal.mul_lt_mul_right hvol_pos.ne' hvol_top.ne
      (by norm_num : (2 : ℝ≥0∞) < 3)).trans_le ?_
    rwa [mul_comm (volume s) 3]
  let η : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩
  have hupp_mul : weightedPerimeterOn volume Ω f s ≤
      ENNReal.ofReal (13 / 4) * perimeter volume Ω s := by
    rw [weightedPerimeterOn_def, perimeter_def]
    refine weightedTotalVariationOn_le_iff.mpr fun ψ hψ ↦ ?_
    have hψ'_supp : Function.support (fun x ↦ η x • ψ x) ⊆
        tsupport (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      intro x hx
      rw [Function.mem_support] at hx
      exact subset_tsupport _ (Function.mem_support.2 fun h0 ↦ hx (by simp [h0]))
    have hψ'_cpt : HasCompactSupport (fun x ↦ η x • ψ x) :=
      HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact hψ'_supp
    have hψ'_tsupp : tsupport (fun x ↦ η x • ψ x) ⊆ Ω :=
      (closure_minimal hψ'_supp (isClosed_tsupport _)).trans ψ.tsupport_subset
    let ψ' : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun x ↦ η x • ψ x, η.contDiff.smul ψ.contDiff, hψ'_cpt, hψ'_tsupp⟩
    have hψ'_div : ∀ x ∈ s, divergenceCLM ψ' x = divergenceCLM ψ x := fun x hx ↦ by
      have hball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4) :=
        Metric.ball_subset_ball (by norm_num) hx
      have hloc : (ψ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x]
          (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
        simp only [ψ', TestFunction.coe_mk]
        rw [η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
      rw [divergenceCLM_apply, divergenceCLM_apply, hloc.fderiv_eq]
    have hint_eq : ∫ x, divergenceCLM ψ x * s.indicator 1 x ∂volume =
        ∫ x, divergenceCLM ψ' x * s.indicator 1 x ∂volume := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ s
      · simp [hx, hψ'_div x hx]
      · simp [hx]
    have hψ'_bnd : ∀ x, ‖ψ' x‖ ≤ (13 / 4 : ℝ) := fun x ↦ by
      simp only [ψ', TestFunction.coe_mk, norm_smul, Real.norm_of_nonneg η.nonneg]
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)
      · have hnorm : ‖x‖ < 3 / 2 := mem_ball_zero_iff.mp hx
        have hfx : f x ≤ 13 / 4 := by
          dsimp only [f]
          nlinarith [norm_nonneg x]
        exact (mul_le_of_le_one_left (norm_nonneg _) η.le_one).trans ((hψ x).trans hfx)
      · have hx0 : η x = 0 := by
          by_contra hne
          exact hx (η.support_eq ▸ Function.mem_support.2 hne)
        rw [hx0, zero_mul]
        norm_num
    rw [hint_eq, ← weightedTotalVariationOn_const_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 4)]
    exact ofReal_integral_le_weightedTotalVariationOn ψ' hψ'_bnd
  have hstrict_upp : weightedPerimeterOn volume Ω f s < 5 * perimeter volume Ω s := by
    have hlt13 : ENNReal.ofReal (13 / 4 : ℝ) < (5 : ℝ≥0∞) := by
      rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    refine hupp_mul.trans_lt ?_
    rw [mul_comm (ENNReal.ofReal (13 / 4)), mul_comm (5 : ℝ≥0∞)]
    exact ENNReal.mul_lt_mul_right hper_pos.ne' hper_top.ne hlt13
  refine ⟨hper_pos.trans hstrict_low, ?_, hstrict_low, hstrict_upp⟩
  exact hstrict_upp.trans (ENNReal.mul_lt_top (by norm_num) hper_top)

/-- **Sharpness witness for joint lower semicontinuity.** On
`Ω = B(0, 2) ⊆ EuclideanSpace ℝ (Fin 2)` with constant functions
`u n = u₀ = (Metric.ball 0 1).indicator 1`, limiting weight `f₀ = 1`, and approximating weights
`f n = 0`, we have `0 < weightedTotalVariationOn volume Ω f₀ u₀` while
`liminf (fun n ↦ weightedTotalVariationOn volume Ω (f n) (u n)) atTop = 0`, showing that the
weight lower-bound hypothesis in `TauCeti.weightedTotalVariationOn_le_liminf` cannot be omitted. -/
theorem weightedTotalVariationOn_le_liminf_sharpness_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball 0 1).indicator 1
    let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ u₀
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := 1
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    0 < weightedTotalVariationOn volume Ω f₀ u₀ ∧
    liminf (fun n ↦ weightedTotalVariationOn volume Ω (f n) (u n)) atTop = 0 := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  set u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball 0 1).indicator 1
  constructor
  · rw [weightedTotalVariationOn_const_one, ← perimeter_def, perimeter_ball_two_eq]
    exact ENNReal.mul_pos (by norm_num)
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 one_pos)).ne'
  · have hzero : (fun _ : ℕ ↦ weightedTotalVariationOn
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω (0 : EuclideanSpace ℝ (Fin 2) → ℝ) u₀) =
        fun _ ↦ 0 :=
      funext fun _ ↦ weightedTotalVariationOn_const_of_nonpos le_rfl
    rw [hzero]
    exact (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := atTop)).liminf_eq

end Witnesses

end TauCeti
