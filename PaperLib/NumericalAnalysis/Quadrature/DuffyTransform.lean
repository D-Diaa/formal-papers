module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Duffy Coordinate Transformations, Tensor-Product Quadrature, and Lagrange Differentiation Matrices

Singular quadrature coordinate transformations on `[0, 1]²`, affine subinterval splitting for
pointwise singular integrals, 2D tensor-product quadrature rules built on `Quadrature.UnitRule`,
and Lagrange differentiation matrices on `Lagrange.nodalReconstruct`.

## Main declarations

* `Quadrature.integral_zero_one_comp_one_sub`, `Quadrature.integral_affine_pullback_eq`,
  `Quadrature.intervalIntegrable_affine_pullback`, `Quadrature.pointwise_split_pullback_eq`,
  `Quadrature.double_integral_affine_pullback_eq`, `Quadrature.integrableOn_affine_pullback`:
  unit-interval reflection, 1D/2D affine pullbacks onto `[0, 1]` and `[0, 1]²`, and subinterval
  splitting for pointwise singular integrands.
* `Quadrature.duffy_diagonal_integral_split`, `Quadrature.duffy_triangle_integral_eq`,
  `Quadrature.duffy_square_integral_eq`: Duffy triangular coordinate transformation on `[0, 1]²`
  for identical-panel singular integrals, guarded by `IntegrableOn` on `(0, 1] × (0, 1]`.
* `Quadrature.duffy_common_node_rotated_integral_eq`: rotated Duffy coordinate transformation on
  `[0, 1]²` for common-node adjacent-panel singular integrals.
* `Quadrature.log_duffy_identical_split`, `Quadrature.log_duffy_common_node_split`: logarithmic
  factorization identities separating smooth quotients from singular Duffy radial factors.
* `Quadrature.tensorEval`: 2D tensor-product quadrature evaluation on `Quadrature.UnitRule`, with
  `tensorEval_eq_iterated_eval`, `tensorEval_add`, `tensorEval_sub`, `tensorEval_smul`,
  `tensorEval_mul`, `tensorEval_nonneg`, `tensorEval_abs_le`,
  `tensorEval_eq_double_integral_of_exact`, `tensorEval_poly_mul_eq_double_integral`, and
  `tensorEval_sum_poly_mul_eq_double_integral`.
* `Quadrature.duffy_square_integral_witness`,
  `Quadrature.duffy_common_node_rotated_integral_witness`,
  `Quadrature.tensorEval_trapezoidal_witness`: concrete non-vacuity evaluation witnesses.
* `Lagrange.derivMatrix`: the `(M + 1) × (M + 1)` Lagrange differentiation matrix at nodes
  `ξ : Fin (M + 1) → ℝ`, with `hasDerivAt_nodalReconstruct_node_eq_mulVec`,
  `deriv_nodalReconstruct_node_eq_mulVec`, `derivMatrix_mulVec_poly`, `derivMatrix_mulVec_const`,
  `derivMatrix_row_sum_eq_zero`, `derivMatrix_affine`, and `derivMatrix_two_point_witness`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Polynomial

namespace Quadrature

/-! ### Affine pullbacks and subinterval splitting -/

/-- Reflection invariance of interval integrals on `[0, 1]` under `τ ↦ 1 - τ`. -/
theorem integral_zero_one_comp_one_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ τ in (0 : ℝ)..1, f (1 - τ) = ∫ τ in (0 : ℝ)..1, f τ := by
  simp

/-- Affine pullback of an interval integral over `[a, b]` onto `[0, 1]` via
`τ ↦ a + τ * (b - a)`. -/
theorem integral_affine_pullback_eq (a b : ℝ) (f : ℝ → ℝ) :
    ∫ t in a..b, f t = (b - a) * ∫ τ in (0 : ℝ)..1, f (a + τ * (b - a)) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) f (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at h
  simpa only [mul_comm (b - a)] using h.symm

/-- `IntervalIntegrable` transfers from `[a, b]` to `[0, 1]` under the affine pullback
`τ ↦ a + τ * (b - a)`. -/
theorem intervalIntegrable_affine_pullback {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun τ ↦ f (a + τ * (b - a))) volume 0 1 := by
  by_cases hab : b - a = 0
  · simp [hab]
  · have hshift : IntervalIntegrable (fun u ↦ f (a + u)) volume 0 (b - a) := by
      simpa [add_comm a] using hf.comp_add_right a
    have hscale := hshift.comp_mul_left (c := b - a)
    simpa [div_self hab, mul_comm (b - a)] using hscale

/-- Splitting an interval integral at an interior or exterior point `s` and pulling both
subintervals back to `[0, 1]`, guarded by `IntervalIntegrable` on both pieces. -/
theorem pointwise_split_pullback_eq {a s b : ℝ} {f : ℝ → ℝ}
    (h₁ : IntervalIntegrable f volume a s) (h₂ : IntervalIntegrable f volume s b) :
    ∫ t in a..b, f t =
      (s - a) * (∫ τ in (0 : ℝ)..1, f (a + τ * (s - a))) +
        (b - s) * (∫ τ in (0 : ℝ)..1, f (s + τ * (b - s))) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    integral_affine_pullback_eq a s f, integral_affine_pullback_eq s b f]

/-- Affine pullback of a double interval integral over `[a₁, b₁] × [a₂, b₂]` onto `[0, 1]²`. -/
theorem double_integral_affine_pullback_eq (a₁ b₁ a₂ b₂ : ℝ) (F : ℝ → ℝ → ℝ) :
    ∫ s in a₁..b₁, ∫ t in a₂..b₂, F s t =
      (b₁ - a₁) * (b₂ - a₂) *
        ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F (a₁ + σ * (b₁ - a₁)) (a₂ + τ * (b₂ - a₂)) := by
  rw [integral_affine_pullback_eq a₁ b₁ (fun s ↦ ∫ t in a₂..b₂, F s t)]
  simp_rw [integral_affine_pullback_eq a₂ b₂ (F _)]
  rw [intervalIntegral.integral_const_mul, mul_assoc]

private noncomputable def affineHomeo (a d : ℝ) (hd : d ≠ 0) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulRight₀ d hd).trans (Homeomorph.addLeft a)

private theorem map_volume_affineHomeo (a d : ℝ) (hd : d ≠ 0) :
    Measure.map (affineHomeo a d hd) volume = ENNReal.ofReal |d⁻¹| • (volume : Measure ℝ) := by
  have hcomp : (affineHomeo a d hd : ℝ → ℝ) = (fun x ↦ a + x) ∘ (fun x ↦ x * d) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ a + x)
    (by fun_prop : Measurable fun x : ℝ ↦ x * d),
    Real.map_volume_mul_right hd, Measure.map_smul, map_add_left_eq_self]
  fun_prop

private theorem preimage_affineHomeo_Ioc {a b : ℝ} (hab : a < b) :
    affineHomeo a (b - a) (sub_pos.mpr hab).ne' ⁻¹' Set.Ioc a b = Set.Ioc 0 1 := by
  have hd : 0 < b - a := sub_pos.mpr hab
  ext σ
  change (a < a + σ * (b - a) ∧ a + σ * (b - a) ≤ b) ↔ (0 < σ ∧ σ ≤ 1)
  exact ⟨fun ⟨hl, hr⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hl, hr⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- `IntegrableOn` on `(a₁, b₁] × (a₂, b₂]` transfers to `(0, 1] × (0, 1]` under the 2D affine
pullback `(σ, τ) ↦ (a₁ + σ * (b₁ - a₁), a₂ + τ * (b₂ - a₂))` when `a₁ < b₁` and `a₂ < b₂`. -/
theorem integrableOn_affine_pullback {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {F : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂)
      (volume.prod volume)) :
    IntegrableOn
      (Function.uncurry fun σ τ ↦ F (a₁ + σ * (b₁ - a₁)) (a₂ + τ * (b₂ - a₂)))
      (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) (volume.prod volume) := by
  let φ₁ := affineHomeo a₁ (b₁ - a₁) (sub_pos.mpr h₁).ne'
  let φ₂ := affineHomeo a₂ (b₂ - a₂) (sub_pos.mpr h₂).ne'
  let φ : ℝ × ℝ ≃ₜ ℝ × ℝ := φ₁.prodCongr φ₂
  have hmap : Measure.map φ (volume.prod volume) =
      (ENNReal.ofReal |(b₁ - a₁)⁻¹| * ENNReal.ofReal |(b₂ - a₂)⁻¹|) •
        (volume.prod volume) := by
    change Measure.map (Prod.map φ₁ φ₂) (volume.prod volume) = _
    rw [← Measure.map_prod_map _ _ φ₁.measurable φ₂.measurable,
      map_volume_affineHomeo, map_volume_affineHomeo,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hscaled : IntegrableOn (Function.uncurry F) (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂)
      (Measure.map φ (volume.prod volume)) := by
    rw [hmap, IntegrableOn, Measure.restrict_smul]
    exact hF.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hpull := (φ.isClosedEmbedding.measurableEmbedding.integrableOn_map_iff
    (s := Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂)).mp hscaled
  have hpre : φ ⁻¹' (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) = Set.Ioc 0 1 ×ˢ Set.Ioc 0 1 := by
    ext ⟨σ, τ⟩
    change (φ₁ σ ∈ Set.Ioc a₁ b₁ ∧ φ₂ τ ∈ Set.Ioc a₂ b₂) ↔
      (σ ∈ Set.Ioc (0 : ℝ) 1 ∧ τ ∈ Set.Ioc (0 : ℝ) 1)
    rw [← Set.mem_preimage (f := φ₁), preimage_affineHomeo_Ioc h₁,
      ← Set.mem_preimage (f := φ₂), preimage_affineHomeo_Ioc h₂]
  rw [hpre] at hpull
  exact hpull

/-! ### Duffy triangular and rotated coordinate transformations on `[0, 1]²` -/

private def unitSquare : Set (ℝ × ℝ) := Set.Ioc 0 1 ×ˢ Set.Ioc 0 1

private def lowerUnitTriangle : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ unitSquare ∧ p.2 ≤ p.1}

private def upperUnitTriangle : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ unitSquare ∧ p.1 < p.2}

private theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Ioc.prod measurableSet_Ioc

private theorem measurableSet_lowerUnitTriangle : MeasurableSet lowerUnitTriangle :=
  measurableSet_unitSquare.inter (measurableSet_le measurable_snd measurable_fst)

private theorem measurableSet_upperUnitTriangle : MeasurableSet upperUnitTriangle :=
  measurableSet_unitSquare.inter (measurableSet_lt measurable_fst measurable_snd)

private theorem disjoint_lower_upper_unitTriangle :
    Disjoint lowerUnitTriangle upperUnitTriangle := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  exact not_lt_of_ge hp₁.2 hp₂.2

private theorem lower_union_upper_unitTriangle :
    lowerUnitTriangle ∪ upperUnitTriangle = unitSquare := by
  ext p
  simp only [Set.mem_union, lowerUnitTriangle, upperUnitTriangle, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hp
    rcases le_or_gt p.2 p.1 with hle | hgt
    · exact Or.inl ⟨hp, hle⟩
    · exact Or.inr ⟨hp, hgt⟩

private theorem lowerUnitTriangle_indicator_slice (F : ℝ → ℝ → ℝ) (σ : ℝ) :
    (fun τ ↦ lowerUnitTriangle.indicator (Function.uncurry F) (σ, τ)) =
      if σ ∈ Set.Ioc (0 : ℝ) 1 then (Set.Ioc 0 σ).indicator (F σ) else 0 := by
  ext τ
  by_cases hσ : σ ∈ Set.Ioc (0 : ℝ) 1
  · simp only [hσ, ↓reduceIte, Set.indicator_apply, lowerUnitTriangle, unitSquare,
      Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc, Function.uncurry_apply_pair]
    by_cases hτ : 0 < τ ∧ τ ≤ σ
    · have hτ1 : τ ≤ 1 := hτ.2.trans hσ.2
      simp [hσ.1, hσ.2, hτ.1, hτ.2, hτ1]
    · simp only [hτ, ↓reduceIte]
      split_ifs with h
      · exact False.elim (hτ ⟨h.1.2.1, h.2⟩)
      · rfl
  · simp only [hσ, ↓reduceIte, Pi.zero_apply, Set.indicator_apply, lowerUnitTriangle, unitSquare,
      Set.mem_ofPred_eq, Set.mem_prod, false_and, ↓reduceIte]

private theorem upperUnitTriangle_indicator_slice (F : ℝ → ℝ → ℝ) (τ : ℝ) :
    (fun σ ↦ upperUnitTriangle.indicator (Function.uncurry F) (σ, τ)) =
      if τ ∈ Set.Ioc (0 : ℝ) 1 then (Set.Ioo 0 τ).indicator (fun σ ↦ F σ τ) else 0 := by
  ext σ
  by_cases hτ : τ ∈ Set.Ioc (0 : ℝ) 1
  · simp only [hτ, ↓reduceIte, Set.indicator_apply, upperUnitTriangle, unitSquare,
      Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioc, Function.uncurry_apply_pair]
    by_cases hσ : 0 < σ ∧ σ < τ
    · have hσ1 : σ ≤ 1 := hσ.2.le.trans hτ.2
      simp [hτ.1, hτ.2, hσ.1, hσ.2, hσ1]
    · simp only [hσ, ↓reduceIte]
      split_ifs with h
      · exact False.elim (hσ ⟨h.1.1.1, h.2⟩)
      · rfl
  · simp only [hτ, ↓reduceIte, Pi.zero_apply, Set.indicator_apply, upperUnitTriangle, unitSquare,
      Set.mem_ofPred_eq, Set.mem_prod, and_false, false_and, ↓reduceIte]

private theorem integral_lowerUnitTriangle_eq {F : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) unitSquare (volume.prod volume)) :
    ∫ p in lowerUnitTriangle, Function.uncurry F p ∂(volume.prod volume) =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, F σ τ := by
  have hint : Integrable (lowerUnitTriangle.indicator (Function.uncurry F))
      (volume.prod volume) := by
    have hsub : lowerUnitTriangle ⊆ unitSquare := fun _ hp ↦ hp.1
    exact (hF.mono_set hsub).integrable_indicator measurableSet_lowerUnitTriangle
  rw [← integral_indicator measurableSet_lowerUnitTriangle, integral_prod _ hint]
  have hslice : ∀ σ : ℝ,
      (∫ τ, lowerUnitTriangle.indicator (Function.uncurry F) (σ, τ)) =
        (Set.Ioc (0 : ℝ) 1).indicator (fun σ ↦ ∫ τ in (0 : ℝ)..σ, F σ τ) σ := fun σ ↦ by
    rw [lowerUnitTriangle_indicator_slice]
    by_cases hσ : σ ∈ Set.Ioc (0 : ℝ) 1
    · simp only [hσ, ↓reduceIte, Set.indicator_of_mem, integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le hσ.1.le]
    · simp [hσ]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one]

private theorem integral_upperUnitTriangle_eq {F : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) unitSquare (volume.prod volume)) :
    ∫ p in upperUnitTriangle, Function.uncurry F p ∂(volume.prod volume) =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, F τ σ := by
  have hint : Integrable (upperUnitTriangle.indicator (Function.uncurry F))
      (volume.prod volume) := by
    have hsub : upperUnitTriangle ⊆ unitSquare := fun _ hp ↦ hp.1
    exact (hF.mono_set hsub).integrable_indicator measurableSet_upperUnitTriangle
  rw [← integral_indicator measurableSet_upperUnitTriangle, integral_prod_symm _ hint]
  have hslice : ∀ τ : ℝ,
      (∫ σ, upperUnitTriangle.indicator (Function.uncurry F) (σ, τ)) =
        (Set.Ioc (0 : ℝ) 1).indicator (fun τ ↦ ∫ σ in (0 : ℝ)..τ, F σ τ) τ := fun τ ↦ by
    rw [upperUnitTriangle_indicator_slice]
    by_cases hτ : τ ∈ Set.Ioc (0 : ℝ) 1
    · simp only [hτ, ↓reduceIte, Set.indicator_of_mem, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hτ.1.le]
    · simp [hτ]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- **Duffy diagonal splitting on `[0, 1]²`**: for any integrand `F` integrable on
`(0, 1] × (0, 1]`, splitting along the diagonal `τ = σ` and reflecting the upper triangle gives
`∫₀¹ ∫₀¹ F(σ, τ) dτ dσ = ∫₀¹ ∫₀^σ F(σ, τ) dτ dσ + ∫₀¹ ∫₀^σ F(τ, σ) dτ dσ`. -/
theorem duffy_diagonal_integral_split {F : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)
      (volume.prod volume)) :
    ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F σ τ =
      (∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, F σ τ) +
        (∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, F τ σ) := by
  have hF' : IntegrableOn (Function.uncurry F) unitSquare (volume.prod volume) := hF
  have hlhs : ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F σ τ =
      ∫ p in unitSquare, Function.uncurry F p ∂(volume.prod volume) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (setIntegral_prod (Function.uncurry F) hF').symm
  rw [hlhs, ← lower_union_upper_unitTriangle,
    setIntegral_union disjoint_lower_upper_unitTriangle measurableSet_upperUnitTriangle
      (hF'.mono_set fun _ hp ↦ hp.1) (hF'.mono_set fun _ hp ↦ hp.1),
    integral_lowerUnitTriangle_eq hF', integral_upperUnitTriangle_eq hF']

private theorem integral_zero_sigma_pullback (g : ℝ → ℝ) (σ : ℝ) :
    ∫ τ in (0 : ℝ)..σ, g τ = ∫ τ in (0 : ℝ)..1, g (σ * τ) * σ := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g σ
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [← h, intervalIntegral.integral_mul_const, mul_comm]

private theorem intervalIntegrable_scale_unit {g : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hg : IntervalIntegrable g volume 0 σ) :
    IntervalIntegrable (fun τ ↦ g (σ * τ) * σ) volume 0 1 := by
  have h01 := hg.comp_mul_left (c := σ)
  simp only [zero_div, div_self hσ.ne'] at h01
  exact h01.mul_const σ

/-- **Duffy triangular coordinate pullback**: transforming the inner integral on `[0, σ]` to
`[0, 1]` via `τ ↦ σ * τ` yields `∫₀¹ ∫₀^σ G(σ, τ) dτ dσ = ∫₀¹ ∫₀¹ G(σ, σ * τ) * σ dτ dσ`. -/
theorem duffy_triangle_integral_eq (G : ℝ → ℝ → ℝ) :
    ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, G σ τ =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, G σ (σ * τ) * σ :=
  intervalIntegral.integral_congr fun σ _ ↦ integral_zero_sigma_pullback (G σ) σ

/-- **Duffy square coordinate transformation on `[0, 1]²`**: for any integrand `F` integrable on
`(0, 1] × (0, 1]`,
`∫₀¹ ∫₀¹ F(σ, τ) dτ dσ = ∫₀¹ ∫₀¹ (F(σ, σ * τ) + F(σ * τ, σ)) * σ dτ dσ`. -/
theorem duffy_square_integral_eq {F : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)
      (volume.prod volume)) :
    ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F σ τ =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, (F σ (σ * τ) + F (σ * τ) σ) * σ := by
  have hF' : IntegrableOn (Function.uncurry F) unitSquare (volume.prod volume) := hF
  have hsubL : lowerUnitTriangle ⊆ unitSquare := fun _ hp ↦ hp.1
  have hsubU : upperUnitTriangle ⊆ unitSquare := fun _ hp ↦ hp.1
  have hintL := (hF'.mono_set hsubL).integrable_indicator measurableSet_lowerUnitTriangle
  have hintU := (hF'.mono_set hsubU).integrable_indicator measurableSet_upperUnitTriangle
  have houterL : IntervalIntegrable (fun σ ↦ ∫ τ in (0 : ℝ)..σ, F σ τ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (hintL.integral_prod_left.integrableOn (s := Set.Ioc (0 : ℝ) 1)).congr_fun
      (fun σ hσ ↦ ?_) measurableSet_Ioc
    simp only [lowerUnitTriangle_indicator_slice, hσ, ↓reduceIte,
      integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hσ.1.le]
  have houterU : IntervalIntegrable (fun σ ↦ ∫ τ in (0 : ℝ)..σ, F τ σ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (hintU.integral_prod_right.integrableOn (s := Set.Ioc (0 : ℝ) 1)).congr_fun
      (fun σ hσ ↦ ?_) measurableSet_Ioc
    simp only [upperUnitTriangle_indicator_slice, hσ, ↓reduceIte,
      integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hσ.1.le]
  rw [duffy_diagonal_integral_split hF, ← intervalIntegral.integral_add houterL houterU]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hintL.prod_right_ae, hintU.prod_left_ae] with σ hσL hσU hσmem
  rw [Set.uIoc_of_le zero_le_one] at hσmem
  simp only [lowerUnitTriangle_indicator_slice, hσmem, ↓reduceIte,
    integrable_indicator_iff measurableSet_Ioc] at hσL
  simp only [upperUnitTriangle_indicator_slice, hσmem, ↓reduceIte,
    integrable_indicator_iff measurableSet_Ioo] at hσU
  have hL_int := intervalIntegrable_scale_unit hσmem.1
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hσmem.1.le).mpr hσL)
  have hU_int := intervalIntegrable_scale_unit hσmem.1
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hσmem.1.le).mpr hσU)
  rw [integral_zero_sigma_pullback (F σ) σ, integral_zero_sigma_pullback (fun τ ↦ F τ σ) σ,
    ← intervalIntegral.integral_add hL_int hU_int]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- **Rotated Duffy coordinate transformation for common-node singular integrals**: for any
integrand `F` integrable on `(0, 1] × (0, 1]`,
`∫₀¹ ∫₀¹ F(σ, τ) dτ dσ = ∫₀¹ ∫₀¹ (F(σ * τ, 1 - σ) + F(σ, 1 - σ * τ)) * σ dτ dσ`. -/
theorem duffy_common_node_rotated_integral_eq {F : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)
      (volume.prod volume)) :
    ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F σ τ =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, (F (σ * τ) (1 - σ) + F σ (1 - σ * τ)) * σ := by
  let G : ℝ → ℝ → ℝ := fun σ τ ↦ F τ (1 - σ)
  have hG : IntegrableOn (Function.uncurry G) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)
      (volume.prod volume) := by
    have hF_oo := hF.mono_set (Set.prod_mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self)
    let ψ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
      ((Homeomorph.subLeft (1 : ℝ)).prodCongr (Homeomorph.refl ℝ)).trans (Homeomorph.prodComm ℝ ℝ)
    have hmp₁ : MeasurePreserving (Homeomorph.subLeft (1 : ℝ)) volume volume := by
      refine ⟨(Homeomorph.subLeft (1 : ℝ)).measurable, ?_⟩
      have hEq : (Homeomorph.subLeft (1 : ℝ) : ℝ → ℝ) =
          affineHomeo 1 (-1) (by norm_num : (-1 : ℝ) ≠ 0) := by
        ext x; change 1 - x = 1 + x * (-1); ring
      rw [hEq, map_volume_affineHomeo]; simp
    have hmp : MeasurePreserving ψ (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap.comp (hmp₁.prod (MeasurePreserving.id volume))
    have hpre : ψ ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
        Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
      ext ⟨σ, τ⟩
      change ((0 < τ ∧ τ < 1) ∧ (0 < 1 - σ ∧ 1 - σ < 1)) ↔
        ((0 < σ ∧ σ < 1) ∧ (0 < τ ∧ τ < 1))
      exact ⟨fun ⟨⟨hτ0, hτ1⟩, ⟨hσ0, hσ1⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨hτ0, hτ1⟩⟩,
        fun ⟨⟨hσ0, hσ1⟩, ⟨hτ0, hτ1⟩⟩ ↦ ⟨⟨hτ0, hτ1⟩, ⟨by linarith, by linarith⟩⟩⟩
    have hG_oo : IntegrableOn (Function.uncurry G) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)
        (volume.prod volume) := by
      have hcomp := (hmp.integrableOn_comp_preimage ψ.isClosedEmbedding.measurableEmbedding).mpr
        hF_oo
      rwa [hpre] at hcomp
    exact hG_oo.congr_set_ae (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc.symm Ioo_ae_eq_Ioc.symm)
  have hF_eq_G : ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F σ τ =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, G σ τ := by
    have hswap : ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F σ τ =
        ∫ τ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..1, F σ τ := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      have hF' : Integrable (Function.uncurry F)
          ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
        rwa [Measure.prod_restrict]
      exact integral_integral_swap hF'
    rw [hswap, ← integral_zero_one_comp_one_sub (fun τ ↦ ∫ σ in (0 : ℝ)..1, F σ τ)]
  rw [hF_eq_G]
  exact duffy_square_integral_eq hG

/-- **Logarithmic Duffy identical-panel factorization**: for `0 < d`, `0 < σ`, and `0 < 1 - τ`,
`log d = log (d / (σ - σ * τ)) + log σ + log (1 - τ)`. -/
theorem log_duffy_identical_split {d σ τ : ℝ} (hd : 0 < d) (hσ : 0 < σ) (hτ : 0 < 1 - τ) :
    Real.log d = Real.log (d / (σ - σ * τ)) + Real.log σ + Real.log (1 - τ) := by
  have hfac : σ - σ * τ = σ * (1 - τ) := by ring
  have hprod : 0 < σ * (1 - τ) := mul_pos hσ hτ
  rw [hfac, Real.log_div hd.ne' hprod.ne', Real.log_mul hσ.ne' hτ.ne']
  ring

/-- **Logarithmic Duffy common-node factorization**: for `0 < d` and `0 < σ`,
`log d = log (d / σ) + log σ`. -/
theorem log_duffy_common_node_split {d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) :
    Real.log d = Real.log (d / σ) + Real.log σ := by
  rw [Real.log_div hd.ne' hσ.ne', sub_add_cancel]

/-! ### 2D tensor-product quadrature on `Quadrature.UnitRule` -/

/-- Evaluation of the 2D tensor-product quadrature rule `q₁ ⊗ q₂` on `[0, 1]²`:
`∑ i, ∑ j, q₁.weights i * q₂.weights j * F (q₁.nodes i) (q₂.nodes j)`. -/
def tensorEval {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin n₁, ∑ j : Fin n₂, q₁.weights i * q₂.weights j * F (q₁.nodes i) (q₂.nodes j)

theorem tensorEval_def {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) :
    tensorEval q₁ q₂ =
      fun F ↦ ∑ i : Fin n₁, ∑ j : Fin n₂,
        q₁.weights i * q₂.weights j * F (q₁.nodes i) (q₂.nodes j) := rfl

@[simp, grind =]
theorem tensorEval_apply {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) (F : ℝ → ℝ → ℝ) :
    tensorEval q₁ q₂ F =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
        q₁.weights i * q₂.weights j * F (q₁.nodes i) (q₂.nodes j) := rfl

/-- Iterated 1D representation of `Quadrature.tensorEval` via `UnitRule.eval`. -/
theorem tensorEval_eq_iterated_eval {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂)
    (F : ℝ → ℝ → ℝ) :
    tensorEval q₁ q₂ F = q₁.eval (fun σ ↦ q₂.eval (fun τ ↦ F σ τ)) := by
  simp only [tensorEval_apply, UnitRule.eval_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tensorEval_zero {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) :
    tensorEval q₁ q₂ (fun _ _ ↦ 0) = 0 := by
  simp [tensorEval_apply]

theorem tensorEval_congr {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) {F G : ℝ → ℝ → ℝ}
    (h : ∀ i j, F (q₁.nodes i) (q₂.nodes j) = G (q₁.nodes i) (q₂.nodes j)) :
    tensorEval q₁ q₂ F = tensorEval q₁ q₂ G :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h i j]

/-- Additivity of 2D tensor-product quadrature evaluation. -/
theorem tensorEval_add {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) (F G : ℝ → ℝ → ℝ) :
    tensorEval q₁ q₂ (fun σ τ ↦ F σ τ + G σ τ) = tensorEval q₁ q₂ F + tensorEval q₁ q₂ G := by
  simp only [tensorEval_apply, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of 2D tensor-product quadrature evaluation. -/
theorem tensorEval_sub {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) (F G : ℝ → ℝ → ℝ) :
    tensorEval q₁ q₂ (fun σ τ ↦ F σ τ - G σ τ) = tensorEval q₁ q₂ F - tensorEval q₁ q₂ G := by
  simp only [tensorEval_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of 2D tensor-product quadrature evaluation. -/
theorem tensorEval_smul {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) (c : ℝ)
    (F : ℝ → ℝ → ℝ) :
    tensorEval q₁ q₂ (fun σ τ ↦ c * F σ τ) = c * tensorEval q₁ q₂ F := by
  simp only [tensorEval_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Separability of 2D tensor-product quadrature on product integrands `(σ, τ) ↦ f σ * g τ`. -/
theorem tensorEval_mul {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) (f g : ℝ → ℝ) :
    tensorEval q₁ q₂ (fun σ τ ↦ f σ * g τ) = q₁.eval f * q₂.eval g := by
  simp only [tensorEval_apply, UnitRule.eval_apply, smul_eq_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of 2D tensor-product quadrature for nonnegative weights and nodal values. -/
theorem tensorEval_nonneg {n₁ n₂ : ℕ} {q₁ : UnitRule n₁} {q₂ : UnitRule n₂} {F : ℝ → ℝ → ℝ}
    (hq₁ : ∀ i, 0 ≤ q₁.weights i) (hq₂ : ∀ j, 0 ≤ q₂.weights j)
    (hF : ∀ i j, 0 ≤ F (q₁.nodes i) (q₂.nodes j)) :
    0 ≤ tensorEval q₁ q₂ F :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hq₁ i) (hq₂ j)) (hF i j)

/-- Stability bound for `Quadrature.tensorEval` in terms of `q₁.weightNorm * q₂.weightNorm`. -/
theorem tensorEval_abs_le {n₁ n₂ : ℕ} (q₁ : UnitRule n₁) (q₂ : UnitRule n₂) {F : ℝ → ℝ → ℝ}
    {C : ℝ} (hF : ∀ i j, |F (q₁.nodes i) (q₂.nodes j)| ≤ C) :
    |tensorEval q₁ q₂ F| ≤ q₁.weightNorm * q₂.weightNorm * C := by
  calc |tensorEval q₁ q₂ F|
      ≤ ∑ i : Fin n₁, |∑ j : Fin n₂, q₁.weights i * q₂.weights j * F (q₁.nodes i) (q₂.nodes j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n₁, ∑ j : Fin n₂,
          |q₁.weights i * q₂.weights j * F (q₁.nodes i) (q₂.nodes j)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n₁, ∑ j : Fin n₂,
          |q₁.weights i| * |q₂.weights j| * |F (q₁.nodes i) (q₂.nodes j)| := by
        simp_rw [abs_mul]
    _ ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, |q₁.weights i| * |q₂.weights j| * C := by
        gcongr with i _ j _; exact hF i j
    _ = q₁.weightNorm * q₂.weightNorm * C := by
        rw [UnitRule.weightNorm_apply, UnitRule.weightNorm_apply, Finset.sum_mul_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- **Iterated exactness of 2D tensor-product quadrature**: if `q₂` integrates each slice
`τ ↦ F (q₁.nodes i) τ` exactly and `q₁` integrates `σ ↦ ∫ τ in 0..1, F σ τ` exactly, then
`tensorEval q₁ q₂ F` equals the iterated double integral over `[0, 1]²`. -/
theorem tensorEval_eq_double_integral_of_exact {n₁ n₂ : ℕ} {q₁ : UnitRule n₁} {q₂ : UnitRule n₂}
    {F : ℝ → ℝ → ℝ}
    (h₂ : ∀ i : Fin n₁, q₂.eval (fun τ ↦ F (q₁.nodes i) τ) = ∫ τ in (0 : ℝ)..1, F (q₁.nodes i) τ)
    (h₁ : q₁.eval (fun σ ↦ ∫ τ in (0 : ℝ)..1, F σ τ) =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F σ τ) :
    tensorEval q₁ q₂ F = ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, F σ τ := by
  rw [tensorEval_eq_iterated_eval,
    q₁.eval_congr (f := fun σ ↦ q₂.eval (fun τ ↦ F σ τ))
      (g := fun σ ↦ ∫ τ in (0 : ℝ)..1, F σ τ) h₂, h₁]

/-- Exactness of `tensorEval q₁ q₂` on separable polynomial products `p(σ) * q(τ)` when `q₁` and
`q₂` are exact of degrees `d₁` and `d₂`. -/
theorem tensorEval_poly_mul_eq_double_integral {n₁ n₂ d₁ d₂ : ℕ}
    {q₁ : UnitRule n₁} {q₂ : UnitRule n₂}
    (hq₁ : q₁.IsExactOfDegree d₁) (hq₂ : q₂.IsExactOfDegree d₂)
    {p q : ℝ[X]} (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    tensorEval q₁ q₂ (fun σ τ ↦ p.eval σ * q.eval τ) =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, p.eval σ * q.eval τ := by
  rw [tensorEval_mul, hq₁ p hp, hq₂ q hq]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Exactness of `tensorEval q₁ q₂` on finite sums of separable polynomials of coordinate degree
at most `(d₁, d₂)`. -/
theorem tensorEval_sum_poly_mul_eq_double_integral {ι : Type*} {n₁ n₂ d₁ d₂ : ℕ}
    {q₁ : UnitRule n₁} {q₂ : UnitRule n₂}
    (hq₁ : q₁.IsExactOfDegree d₁) (hq₂ : q₂.IsExactOfDegree d₂)
    (s : Finset ι) {p q : ι → ℝ[X]}
    (hp : ∀ k ∈ s, (p k).natDegree ≤ d₁) (hq : ∀ k ∈ s, (q k).natDegree ≤ d₂) :
    tensorEval q₁ q₂ (fun σ τ ↦ ∑ k ∈ s, (p k).eval σ * (q k).eval τ) =
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, ∑ k ∈ s, (p k).eval σ * (q k).eval τ := by
  have hpoly_cont : ∀ r : ℝ[X], Continuous fun x : ℝ ↦ r.eval x := fun r ↦
    continuous_iff_continuousAt.mpr fun x ↦ (Polynomial.hasDerivAt r x).continuousAt
  have hlhs : tensorEval q₁ q₂ (fun σ τ ↦ ∑ k ∈ s, (p k).eval σ * (q k).eval τ) =
      ∑ k ∈ s, tensorEval q₁ q₂ (fun σ τ ↦ (p k).eval σ * (q k).eval τ) := by
    simp only [tensorEval_apply, Finset.mul_sum]
    trans ∑ i : Fin n₁, ∑ k ∈ s, ∑ j : Fin n₂,
        q₁.weights i * q₂.weights j * ((p k).eval (q₁.nodes i) * (q k).eval (q₂.nodes j))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
  have hrhs_inner : ∀ σ : ℝ,
      (∫ τ in (0 : ℝ)..1, ∑ k ∈ s, (p k).eval σ * (q k).eval τ) =
        ∑ k ∈ s, ∫ τ in (0 : ℝ)..1, (p k).eval σ * (q k).eval τ := fun σ ↦
    intervalIntegral.integral_finsetSum fun k _ ↦
      ((continuous_const.mul (hpoly_cont (q k))).intervalIntegrable _ _)
  have hrhs : (∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, ∑ k ∈ s, (p k).eval σ * (q k).eval τ) =
      ∑ k ∈ s, ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, (p k).eval σ * (q k).eval τ := by
    simp_rw [hrhs_inner]
    refine intervalIntegral.integral_finsetSum fun k _ ↦ ?_
    simp_rw [intervalIntegral.integral_const_mul]
    exact ((hpoly_cont (p k)).mul continuous_const).intervalIntegrable _ _
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun k hk ↦
    tensorEval_poly_mul_eq_double_integral hq₁ hq₂ (hp k hk) (hq k hk)

/-! ### Non-vacuity integration and quadrature witnesses -/

/-- Concrete non-vacuity witness for `Quadrature.duffy_square_integral_eq`:
evaluating `∫₀¹ ∫₀¹ (σ + τ) dτ dσ = 1` via the Duffy square transformation. -/
theorem duffy_square_integral_witness :
    ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, (σ + τ) = 1 := by
  have hF : IntegrableOn (Function.uncurry fun σ τ : ℝ ↦ σ + τ)
      (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun σ τ : ℝ ↦ σ + τ) :=
      continuous_fst.add continuous_snd
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [duffy_square_integral_eq hF]
  have hinner : ∀ σ : ℝ,
      (∫ τ in (0 : ℝ)..1, ((σ + σ * τ) + (σ * τ + σ)) * σ) = 3 * σ ^ 2 := fun σ ↦ by
    have hrew : (fun τ : ℝ ↦ ((σ + σ * τ) + (σ * τ + σ)) * σ) =
        fun τ : ℝ ↦ (2 * σ ^ 2) * (1 + τ) := funext fun τ ↦ by ring
    have hid : IntervalIntegrable (fun τ : ℝ ↦ τ) volume 0 1 :=
      (continuous_id : Continuous fun τ : ℝ ↦ τ).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    norm_num
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Concrete non-vacuity witness for `Quadrature.duffy_common_node_rotated_integral_eq`:
evaluating `∫₀¹ ∫₀¹ σ * (1 - τ) dτ dσ = 1 / 4` via the rotated Duffy transformation. -/
theorem duffy_common_node_rotated_integral_witness :
    ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, σ * (1 - τ) = 1 / 4 := by
  have hF : IntegrableOn (Function.uncurry fun σ τ : ℝ ↦ σ * (1 - τ))
      (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun σ τ : ℝ ↦ σ * (1 - τ)) :=
      continuous_fst.mul (continuous_const.sub continuous_snd)
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [duffy_common_node_rotated_integral_eq hF]
  have hinner : ∀ σ : ℝ,
      (∫ τ in (0 : ℝ)..1,
        (σ * τ * (1 - (1 - σ)) + σ * (1 - (1 - σ * τ))) * σ) = σ ^ 3 := fun σ ↦ by
    have hrew : (fun τ : ℝ ↦ (σ * τ * (1 - (1 - σ)) + σ * (1 - (1 - σ * τ))) * σ) =
        fun τ : ℝ ↦ (2 * σ ^ 3) * τ := funext fun τ ↦ by ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  simp_rw [hinner]
  rw [integral_pow]
  norm_num

/-- Concrete non-vacuity witness for `Quadrature.tensorEval` on the 2-point trapezoidal rule
`closedNewtonCotesRule 1`. -/
theorem tensorEval_trapezoidal_witness :
    tensorEval (closedNewtonCotesRule 1) (closedNewtonCotesRule 1) (fun σ τ ↦ σ + τ) = 1 := by
  rw [closedNewtonCotesRule_one, tensorEval_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  norm_num

end Quadrature

namespace Lagrange

/-! ### Lagrange differentiation matrix -/

/-- The `(M + 1) × (M + 1)` Lagrange differentiation matrix associated with nodes
`ξ : Fin (M + 1) → ℝ`, with `(i, j)`-entry `(Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i)`.
-/
noncomputable def derivMatrix {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦ (Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i)

theorem derivMatrix_def {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    derivMatrix ξ =
      Matrix.of fun i j ↦ (Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i) := rfl

@[simp, grind =]
theorem derivMatrix_apply {M : ℕ} (ξ : Fin (M + 1) → ℝ) (i j : Fin (M + 1)) :
    derivMatrix ξ i j = (Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i) := rfl

/-- The derivative of `Lagrange.nodalReconstruct ξ v` at the node `ξ i` equals
`(derivMatrix ξ *ᵥ v) i`. -/
theorem hasDerivAt_nodalReconstruct_node_eq_mulVec {M : ℕ} (ξ : Fin (M + 1) → ℝ)
    (v : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    HasDerivAt (nodalReconstruct ξ v) ((derivMatrix ξ *ᵥ v) i) (ξ i) := by
  have h := hasDerivAt_nodalReconstruct ξ v (ξ i)
  have hEq : (∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i) • v j) =
      (derivMatrix ξ *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct, derivMatrix_apply, smul_eq_mul]
  rwa [hEq] at h

/-- Nodal derivative identity `deriv (nodalReconstruct ξ v) (ξ i) = (derivMatrix ξ *ᵥ v) i`. -/
theorem deriv_nodalReconstruct_node_eq_mulVec {M : ℕ} (ξ : Fin (M + 1) → ℝ)
    (v : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    deriv (nodalReconstruct ξ v) (ξ i) = (derivMatrix ξ *ᵥ v) i :=
  (hasDerivAt_nodalReconstruct_node_eq_mulVec ξ v i).deriv

/-- **Exact polynomial differentiation**: for pairwise distinct nodes `ξ : Fin (M + 1) → ℝ`,
`derivMatrix ξ` maps the nodal sample of any real polynomial `p` of degree at most `M` to the
nodal sample of `p.derivative`. -/
theorem derivMatrix_mulVec_poly {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    {p : ℝ[X]} (hp : p.natDegree ≤ M) :
    derivMatrix ξ *ᵥ (fun j ↦ p.eval (ξ j)) = fun i ↦ p.derivative.eval (ξ i) := by
  ext i
  rw [← deriv_nodalReconstruct_node_eq_mulVec]
  have hrecon : nodalReconstruct ξ (fun j ↦ p.eval (ξ j)) = fun t ↦ p.eval t :=
    funext fun t ↦ nodalReconstruct_eval_poly hξ hp t
  rw [hrecon, (Polynomial.hasDerivAt p (ξ i)).deriv]

/-- For pairwise distinct nodes `ξ : Fin (M + 1) → ℝ`, constant vectors lie in the kernel of
`derivMatrix ξ`. -/
theorem derivMatrix_mulVec_const {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    (c : ℝ) :
    derivMatrix ξ *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [← deriv_nodalReconstruct_node_eq_mulVec]
  have hconst : nodalReconstruct ξ (fun _ ↦ c) = fun _ ↦ c :=
    funext fun t ↦ nodalReconstruct_const hξ c t
  rw [hconst, deriv_const, Pi.zero_apply]

/-- For pairwise distinct nodes `ξ : Fin (M + 1) → ℝ`, every row of `derivMatrix ξ` sums to `0`. -/
theorem derivMatrix_row_sum_eq_zero {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    (i : Fin (M + 1)) :
    ∑ j : Fin (M + 1), derivMatrix ξ i j = 0 := by
  have h := congrFun (derivMatrix_mulVec_const hξ 1) i
  simpa [Matrix.mulVec, dotProduct] using h

/-- **Affine scaling of the Lagrange differentiation matrix**: under `ξ ↦ t₀ + dt * ξ` (`dt ≠ 0`),
`derivMatrix (fun k ↦ t₀ + dt * ξ k) = dt⁻¹ • derivMatrix ξ`. -/
theorem derivMatrix_affine {M : ℕ} {ξ : Fin (M + 1) → ℝ} {t₀ dt : ℝ} (hdt : dt ≠ 0) :
    derivMatrix (fun k ↦ t₀ + dt * ξ k) = dt⁻¹ • derivMatrix ξ := by
  ext i j
  simp only [derivMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  exact eval_derivative_basis_affine hdt j (ξ i)

/-- Explicit 2-point non-vacuity witness for `Lagrange.derivMatrix` at nodes `ξ = ![0, 1]`:
`derivMatrix ξ 0 0 = -1`, `derivMatrix ξ 0 1 = 1`, and `(derivMatrix ξ *ᵥ ![2, 5]) 0 = 3`. -/
theorem derivMatrix_two_point_witness :
    let ξ : Fin 2 → ℝ := ![(0 : ℝ), 1]
    derivMatrix ξ 0 0 = -1 ∧ derivMatrix ξ 0 1 = 1 ∧ (derivMatrix ξ *ᵥ ![(2 : ℝ), 5]) 0 = 3 := by
  intro ξ
  have hξ : Function.Injective ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ξ] at hij ⊢
  have hp₀ : (Polynomial.C (1 : ℝ) - Polynomial.X).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hp₁ : (Polynomial.X : ℝ[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
  have h00 : derivMatrix ξ 0 0 = -1 := by
    have h := congrFun (derivMatrix_mulVec_poly (M := 1) hξ hp₀) 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    simpa [ξ] using h
  have h01 : derivMatrix ξ 0 1 = 1 := by
    have h := congrFun (derivMatrix_mulVec_poly (M := 1) hξ hp₁) 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    simpa [ξ] using h
  refine ⟨h00, h01, ?_⟩
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h00, h01]
  norm_num

end Lagrange
