module

public import PaperLib.Analysis.Fourier.QuaternionFourier

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Zero Sets of Entire Functions and Real-Slice Identity Theorems in Two Dimensions

This module develops general zero-set measure theory for entire functions of one and two complex
variables, real-slice identity theorems on `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`, and real-slice
uniqueness for two-dimensional complex and quaternionic trigonometric polynomials.

## Main declarations

* `Complex.countable_zeroSet_of_differentiable`, `Complex.volume_zeroSet_eq_zero_of_differentiable`,
  `Complex.countable_real_zeroSet_of_differentiable`,
  `Complex.eq_zero_of_measure_real_zeroSet_ne_zero`: one-dimensional countability, nullity, and
  real-slice uniqueness for entire functions on `ℂ`.
* `Complex.volume_zeroSet_eq_zero_or_forall_eq_zero_of_differentiable`,
  `Complex.volume_zeroSet_eq_zero_or_forall_eq_zero_of_analyticOnNhd`: two-dimensional zero-set
  measure-zero-or-identically-zero dichotomy on `ℂ × ℂ`.
* `Complex.eq_zero_of_measure_real_slice_ne_zero`,
  `Complex.eq_zero_of_measure_euclid_slice_ne_zero`: two-dimensional real-slice identity theorems
  from positive outer measure on `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`.
* `Complex.trigPolyC`, `Complex.trigPolyC_def`, `Complex.trigPolyC_empty`,
  `Complex.trigPolyC_singleton`, `Complex.continuous_trigPolyC`, `Complex.trigPolyC_add_intShift`,
  `Complex.eq_zero_of_trigPolyC_eq_zero_on`: two-dimensional complex trigonometric polynomials and
  positive-measure real-slice uniqueness.
* `Quaternion.trigPolyQ`, `Quaternion.trigPolyQ_def`, `Quaternion.trigPolyQ_empty`,
  `Quaternion.trigPolyQ_singleton`, `Quaternion.continuous_trigPolyQ`,
  `Quaternion.integrableOn_trigPolyQ_of_isCompact`, `Quaternion.integrable_trigPolyQ_on_unitCube`,
  `Quaternion.trigPolyQ_add_intShift`, `Quaternion.splitPlusCLM_trigPolyQ`,
  `Quaternion.splitMinusCLM_trigPolyQ`, `Quaternion.trigPolyQPlusC`, `Quaternion.trigPolyQMinusC`,
  `Quaternion.differentiable_trigPolyQPlusC`, `Quaternion.differentiable_trigPolyQMinusC`,
  `Quaternion.trigPolyQPlusC_ofReal`, `Quaternion.trigPolyQMinusC_ofReal`,
  `Quaternion.eq_zero_of_trigPolyQ_eq_zero_on`: two-dimensional quaternionic trigonometric
  polynomials, their complex entire lifts, and real-slice uniqueness.
* `Complex.exists_entire_zeroSet_not_prod`, `Quaternion.volume_diagonal_euclid_eq_zero`,
  `Quaternion.exists_nonzero_trigPolyQ_vanish_diagonal`: non-product zero-set and diagonal
  vanishing sharpness witnesses.
-/

public section

open MeasureTheory

namespace Complex

/-! ### 1. One- and two-dimensional entire zero sets -/

/-- The zero set of a non-identically-zero entire function `g : ℂ → ℂ` is countable. -/
theorem countable_zeroSet_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w : ℂ}
    (hw : g w ≠ 0) : {z : ℂ | g z = 0}.Countable := by
  have han : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hsub : {z : ℂ | g z = 0} ⊆
      ⋃ n : ℕ, {z ∈ Metric.closedBall (0 : ℂ) n | g z = 0} := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact Set.mem_iUnion.mpr
      ⟨n, by simpa [Metric.mem_closedBall, dist_zero_right] using hn, hz⟩
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  exact (han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (Set.mem_univ w) hw
    (isCompact_closedBall (0 : ℂ) n) (Set.subset_univ _)).countable

/-- The zero set of a non-identically-zero entire function `g : ℂ → ℂ` has Lebesgue measure
zero. -/
theorem volume_zeroSet_eq_zero_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w : ℂ}
    (hw : g w ≠ 0) : volume {z : ℂ | g z = 0} = 0 :=
  (countable_zeroSet_of_differentiable hg hw).measure_zero volume

/-- The real zero set `{x : ℝ | g (x : ℂ) = 0}` of a non-identically-zero entire function
`g : ℂ → ℂ` is countable. -/
theorem countable_real_zeroSet_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w : ℂ}
    (hw : g w ≠ 0) : {x : ℝ | g (x : ℂ) = 0}.Countable :=
  (countable_zeroSet_of_differentiable hg hw).preimage Complex.ofReal_injective

/-- One-dimensional real-slice identity theorem: an entire function `g : ℂ → ℂ` vanishing on a
subset `A ⊆ ℝ` of nonzero Lebesgue outer measure vanishes identically on `ℂ`. -/
theorem eq_zero_of_measure_real_zeroSet_ne_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A : Set ℝ} (hA : volume A ≠ 0) (hvan : ∀ x ∈ A, g (x : ℂ) = 0) (z : ℂ) : g z = 0 := by
  by_contra hw
  have hzero : volume {x : ℝ | g (x : ℂ) = 0} = 0 :=
    (countable_real_zeroSet_of_differentiable hg hw).measure_zero volume
  exact hA (measure_mono_null (t := {x : ℝ | g (x : ℂ) = 0}) hvan hzero)

/-- Two-dimensional complex zero-set dichotomy: the zero set of any entire function
`f : ℂ × ℂ → ℂ` either has Lebesgue measure zero or equals all of `ℂ × ℂ`. -/
theorem volume_zeroSet_eq_zero_or_forall_eq_zero_of_differentiable {f : ℂ × ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    volume {z : ℂ × ℂ | f z = 0} = 0 ∨ ∀ z : ℂ × ℂ, f z = 0 := by
  by_cases h : ∀ z : ℂ × ℂ, f z = 0
  · exact Or.inr h
  · push Not at h
    obtain ⟨w, hw⟩ := h
    left
    let Z : Set (ℂ × ℂ) := {z : ℂ × ℂ | f z = 0}
    have hZ_meas : MeasurableSet Z := (isClosed_eq hf.continuous continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hZ_meas]
    have hg₁ : Differentiable ℂ (fun z₁ : ℂ ↦ f (z₁, w.2)) :=
      hf.comp (differentiable_id.prodMk (differentiable_const w.2))
    have hae₁ : ∀ᵐ z₁ : ℂ ∂volume, f (z₁, w.2) ≠ 0 := by
      rw [ae_iff]
      simpa only [Classical.not_not] using volume_zeroSet_eq_zero_of_differentiable hg₁ hw
    filter_upwards [hae₁] with z₁ hz₁
    have hg₂ : Differentiable ℂ (fun z₂ : ℂ ↦ f (z₁, z₂)) :=
      hf.comp ((differentiable_const z₁).prodMk differentiable_id)
    change volume {z₂ : ℂ | f (z₁, z₂) = 0} = 0
    exact volume_zeroSet_eq_zero_of_differentiable hg₂ hz₁

/-- Analytic-on-`univ` formulation of the two-dimensional complex zero-set dichotomy on `ℂ × ℂ`. -/
theorem volume_zeroSet_eq_zero_or_forall_eq_zero_of_analyticOnNhd {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) :
    volume {z : ℂ × ℂ | f z = 0} = 0 ∨ ∀ z : ℂ × ℂ, f z = 0 :=
  volume_zeroSet_eq_zero_or_forall_eq_zero_of_differentiable
    (differentiableOn_univ.mp hf.differentiableOn)

/-- Two-dimensional real-slice identity theorem on `ℝ × ℝ`: an entire function `f : ℂ × ℂ → ℂ`
vanishing on a subset `F ⊆ ℝ × ℝ` of nonzero Lebesgue outer measure vanishes on all of `ℂ × ℂ`. -/
theorem eq_zero_of_measure_real_slice_ne_zero {f : ℂ × ℂ → ℂ} (hf : Differentiable ℂ f)
    {F : Set (ℝ × ℝ)} (hF : volume F ≠ 0)
    (hvan : ∀ x ∈ F, f ((x.1 : ℂ), (x.2 : ℂ)) = 0) (z : ℂ × ℂ) : f z = 0 := by
  let Z : Set (ℝ × ℝ) := {x : ℝ × ℝ | f ((x.1 : ℂ), (x.2 : ℂ)) = 0}
  have hcont : Continuous (fun x : ℝ × ℝ ↦ f ((x.1 : ℂ), (x.2 : ℂ))) :=
    hf.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd))
  have hZ_meas : MeasurableSet Z := (isClosed_eq hcont continuous_const).measurableSet
  have hZ_ne : volume Z ≠ 0 := fun h0 ↦ hF (measure_mono_null (t := Z) hvan h0)
  let A : Set ℝ := {x₁ : ℝ | volume (Prod.mk x₁ ⁻¹' Z) ≠ 0}
  have hA : volume A ≠ 0 := by
    intro hA0
    apply hZ_ne
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hZ_meas]
    change ∀ᵐ x₁ : ℝ ∂volume, volume (Prod.mk x₁ ⁻¹' Z) = 0
    rw [ae_iff]
    exact hA0
  have hslice : ∀ x₁ ∈ A, f ((x₁ : ℂ), z.2) = 0 := by
    intro x₁ hx₁
    have hg₂ : Differentiable ℂ (fun z₂ : ℂ ↦ f ((x₁ : ℂ), z₂)) :=
      hf.comp ((differentiable_const (x₁ : ℂ)).prodMk differentiable_id)
    exact eq_zero_of_measure_real_zeroSet_ne_zero hg₂ hx₁ (fun _ hx₂ ↦ hx₂) z.2
  have hg₁ : Differentiable ℂ (fun z₁ : ℂ ↦ f (z₁, z.2)) :=
    hf.comp (differentiable_id.prodMk (differentiable_const z.2))
  exact eq_zero_of_measure_real_zeroSet_ne_zero hg₁ hA hslice z.1

private def euclidProdMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_euclidProdMeasEquiv :
    MeasurePreserving euclidProdMeasEquiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Two-dimensional real-slice identity theorem on `EuclideanSpace ℝ (Fin 2)`: an entire function
`f : ℂ × ℂ → ℂ` vanishing on a subset `F ⊆ EuclideanSpace ℝ (Fin 2)` of nonzero Lebesgue outer
measure vanishes on all of `ℂ × ℂ`. -/
theorem eq_zero_of_measure_euclid_slice_ne_zero {f : ℂ × ℂ → ℂ} (hf : Differentiable ℂ f)
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : volume F ≠ 0)
    (hvan : ∀ x ∈ F, f ((x 0 : ℂ), (x 1 : ℂ)) = 0) (z : ℂ × ℂ) : f z = 0 := by
  let F' : Set (ℝ × ℝ) := euclidProdMeasEquiv.symm ⁻¹' F
  have hF' : volume F' ≠ 0 := by
    rwa [volume_preserving_euclidProdMeasEquiv.symm.measure_preimage_emb
      euclidProdMeasEquiv.symm.measurableEmbedding]
  refine eq_zero_of_measure_real_slice_ne_zero hf hF' (fun y hy ↦ ?_) z
  have hy' := hvan (euclidProdMeasEquiv.symm y) hy
  simpa [euclidProdMeasEquiv] using hy'

/-! ### 2. Complex 2D trigonometric polynomials and real-slice uniqueness -/

/-- A two-dimensional complex trigonometric polynomial on `EuclideanSpace ℝ (Fin 2)` with finite
frequency support `S : Finset (ℤ × ℤ)` and coefficients `c : ℤ × ℤ → ℂ`. -/
noncomputable def trigPolyC (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ k ∈ S, c k *
    Complex.exp ((2 * Real.pi * (x 0 * (k.1 : ℝ) + x 1 * (k.2 : ℝ)) : ℝ) * Complex.I)

/-- Definitional expansion of `Complex.trigPolyC`. -/
theorem trigPolyC_def (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyC S c x = ∑ k ∈ S, c k *
      Complex.exp ((2 * Real.pi * (x 0 * (k.1 : ℝ) + x 1 * (k.2 : ℝ)) : ℝ) * Complex.I) :=
  (rfl)

/-- A complex trigonometric polynomial with empty frequency support vanishes identically. -/
@[simp]
theorem trigPolyC_empty (c : ℤ × ℤ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyC ∅ c x = 0 := by
  simp [trigPolyC_def]

/-- Evaluation of a singleton complex trigonometric polynomial. -/
@[simp]
theorem trigPolyC_singleton (k : ℤ × ℤ) (c : ℤ × ℤ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyC {k} c x = c k *
      Complex.exp ((2 * Real.pi * (x 0 * (k.1 : ℝ) + x 1 * (k.2 : ℝ)) : ℝ) * Complex.I) := by
  simp [trigPolyC_def]

/-- Every two-dimensional complex trigonometric polynomial is continuous on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_trigPolyC (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    Continuous (trigPolyC S c) := by
  unfold trigPolyC
  refine continuous_finsetSum S fun k _ ↦ continuous_const.mul ?_
  refine Complex.continuous_exp.comp (Continuous.mul (Complex.continuous_ofReal.comp ?_)
    continuous_const)
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact continuous_const.mul ((h0.mul continuous_const).add (h1.mul continuous_const))

/-- Two-dimensional complex trigonometric polynomials are `ℤ²`-periodic. -/
theorem trigPolyC_add_intShift (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (m : ℤ × ℤ) :
    trigPolyC S c (x + WithLp.toLp 2 ![(m.1 : ℝ), (m.2 : ℝ)]) = trigPolyC S c x := by
  simp only [trigPolyC_def]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k * ·) ?_
  have hx0 : (x + WithLp.toLp 2 ![(m.1 : ℝ), (m.2 : ℝ)]) 0 = x 0 + (m.1 : ℝ) := by simp
  have hx1 : (x + WithLp.toLp 2 ![(m.1 : ℝ), (m.2 : ℝ)]) 1 = x 1 + (m.2 : ℝ) := by simp
  rw [hx0, hx1]
  have harg : (2 * Real.pi * ((x 0 + (m.1 : ℝ)) * (k.1 : ℝ) +
      (x 1 + (m.2 : ℝ)) * (k.2 : ℝ)) : ℝ) =
      2 * Real.pi * (x 0 * (k.1 : ℝ) + x 1 * (k.2 : ℝ)) +
        ((m.1 * k.1 + m.2 * k.2 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hper : Complex.exp ((((m.1 * k.1 + m.2 * k.2 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) *
      Complex.I) = 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_intCast]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      Complex.exp_int_mul_two_pi_mul_I (m.1 * k.1 + m.2 * k.2)
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat] at hper
  convert mul_one _ using 2
  rw [← hper]
  simp [Complex.ofReal_mul, Complex.ofReal_intCast]

private noncomputable def trigPolyCLift (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∑ k ∈ S, c k *
    Complex.exp ((2 * (Real.pi : ℂ) * (z.1 * (k.1 : ℂ) + z.2 * (k.2 : ℂ))) * Complex.I)

private lemma differentiable_trigPolyCLift (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    Differentiable ℂ (trigPolyCLift S c) := by
  unfold trigPolyCLift
  refine Differentiable.fun_sum fun k _ ↦ (differentiable_const (c k)).mul ?_
  refine Differentiable.cexp ((Differentiable.const_mul ?_ _).mul_const Complex.I)
  exact (differentiable_fst.mul_const (k.1 : ℂ)).add (differentiable_snd.mul_const (k.2 : ℂ))

private lemma trigPolyCLift_ofReal (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyCLift S c ((x 0 : ℂ), (x 1 : ℂ)) = trigPolyC S c x := by
  simp only [trigPolyCLift, trigPolyC_def]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k * Complex.exp ·) ?_
  push_cast; ring

/-- Real-slice uniqueness for two-dimensional complex trigonometric polynomials: if `trigPolyC S c`
vanishes on a subset `F ⊆ EuclideanSpace ℝ (Fin 2)` of nonzero Lebesgue outer measure, then it
vanishes identically on `EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_zero_of_trigPolyC_eq_zero_on {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ → ℂ}
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : volume F ≠ 0)
    (hvan : ∀ x ∈ F, trigPolyC S c x = 0) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyC S c x = 0 := by
  rw [← trigPolyCLift_ofReal S c x]
  refine eq_zero_of_measure_euclid_slice_ne_zero (differentiable_trigPolyCLift S c) hF
    (fun y hy ↦ ?_) ((x 0 : ℂ), (x 1 : ℂ))
  rw [trigPolyCLift_ofReal S c y]
  exact hvan y hy

/-- Sharpness witness showing that the zero set of a nonzero entire function on `ℂ × ℂ` need not
factor as a Cartesian product: `f(z₁, z₂) = z₁ - z₂` has null zero set containing `(1, 1)` which
is not equal to `A ×ˢ B` for any `A B : Set ℂ`. -/
theorem exists_entire_zeroSet_not_prod :
    ∃ f : ℂ × ℂ → ℂ, Differentiable ℂ f ∧
      volume {z : ℂ × ℂ | f z = 0} = 0 ∧
      (1, 1) ∈ {z : ℂ × ℂ | f z = 0} ∧
      ¬ ∃ (A B : Set ℂ), {z : ℂ × ℂ | f z = 0} = A ×ˢ B := by
  refine ⟨fun z ↦ z.1 - z.2, differentiable_fst.sub differentiable_snd, ?_, ?_, ?_⟩
  · rcases volume_zeroSet_eq_zero_or_forall_eq_zero_of_differentiable
        (differentiable_fst.sub differentiable_snd) with h0 | hall
    · exact h0
    · exfalso; have h10 := hall (1, 0); norm_num at h10
  · norm_num
  · rintro ⟨A, B, hAB⟩
    have h00 : ((0 : ℂ), (0 : ℂ)) ∈ A ×ˢ B := by rw [← hAB]; norm_num
    have h11 : ((1 : ℂ), (1 : ℂ)) ∈ A ×ˢ B := by rw [← hAB]; norm_num
    have h10 : ((1 : ℂ), (0 : ℂ)) ∈ A ×ˢ B := ⟨h11.1, h00.2⟩
    rw [← hAB] at h10
    norm_num at h10

end Complex

namespace Quaternion

/-! ### 3. Quaternionic 2D trigonometric polynomials and real-slice uniqueness -/

/-- A two-dimensional quaternionic trigonometric polynomial on `EuclideanSpace ℝ (Fin 2)` with
two-sided phase factors `exp ((2π x₀ k₁) • i) * c k * exp ((2π x₁ k₂) • j)`. -/
noncomputable def trigPolyQ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∑ k ∈ S, NormedSpace.exp ((2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) * c k *
    NormedSpace.exp ((2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ)

/-- Definitional expansion of `Quaternion.trigPolyQ`. -/
theorem trigPolyQ_def (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyQ S c x =
      ∑ k ∈ S, NormedSpace.exp ((2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) * c k *
        NormedSpace.exp ((2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ) :=
  (rfl)

/-- A quaternionic trigonometric polynomial with empty frequency support vanishes identically. -/
@[simp]
theorem trigPolyQ_empty (c : ℤ × ℤ → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyQ ∅ c x = 0 := by
  simp [trigPolyQ_def]

/-- Evaluation of a singleton quaternionic trigonometric polynomial. -/
@[simp]
theorem trigPolyQ_singleton (k : ℤ × ℤ) (c : ℤ × ℤ → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyQ {k} c x = NormedSpace.exp ((2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) * c k *
      NormedSpace.exp ((2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ) := by
  simp [trigPolyQ_def]

/-- Every two-dimensional quaternionic trigonometric polynomial is continuous on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_trigPolyQ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) :
    Continuous (trigPolyQ S c) := by
  unfold trigPolyQ
  refine continuous_finsetSum S fun k _ ↦ ?_
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 0 * (k.1 : ℝ) :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mul continuous_const
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 1 * (k.2 : ℝ) :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).mul continuous_const
  have hI : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp ((2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) := by
    simp only [exp_smul_quatI]
    exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp h0)).add
      ((Real.continuous_sin.comp h0).smul continuous_const)
  have hJ : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp ((2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ) := by
    simp only [exp_smul_quatJ]
    exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp h1)).add
      ((Real.continuous_sin.comp h1).smul continuous_const)
  exact (hI.mul continuous_const).mul hJ

/-- Every quaternionic trigonometric polynomial is integrable on any compact subset of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integrableOn_trigPolyQ_of_isCompact (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    IntegrableOn (trigPolyQ S c) K volume :=
  (continuous_trigPolyQ S c).continuousOn.integrableOn_compact hK

/-- Every quaternionic trigonometric polynomial is integrable on the unit square `[0, 1]²` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_trigPolyQ_on_unitCube (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) :
    IntegrableOn (trigPolyQ S c)
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
      volume := by
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  have hclosed : IsClosed S₀ :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hsub : S₀ ⊆ Metric.closedBall 0 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    nlinarith [norm_nonneg x]
  exact integrableOn_trigPolyQ_of_isCompact S c
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hclosed hsub)

private lemma exp_int_mul_two_pi_quatI (n : ℤ) :
    NormedSpace.exp (((n : ℝ) * (2 * Real.pi)) • quatI) = 1 := by
  rw [exp_smul_quatI, Real.cos_int_mul_two_pi,
    show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi, zero_smul, add_zero, Quaternion.coe_one]

private lemma exp_int_mul_two_pi_quatJ (n : ℤ) :
    NormedSpace.exp (((n : ℝ) * (2 * Real.pi)) • quatJ) = 1 := by
  rw [exp_smul_quatJ, Real.cos_int_mul_two_pi,
    show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi, zero_smul, add_zero, Quaternion.coe_one]

/-- Two-dimensional quaternionic trigonometric polynomials are `ℤ²`-periodic in both
coordinates. -/
theorem trigPolyQ_add_intShift (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) (m : ℤ × ℤ) :
    trigPolyQ S c (x + WithLp.toLp 2 ![(m.1 : ℝ), (m.2 : ℝ)]) = trigPolyQ S c x := by
  simp only [trigPolyQ_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hx0 : (x + WithLp.toLp 2 ![(m.1 : ℝ), (m.2 : ℝ)]) 0 = x 0 + (m.1 : ℝ) := by simp
  have hx1 : (x + WithLp.toLp 2 ![(m.1 : ℝ), (m.2 : ℝ)]) 1 = x 1 + (m.2 : ℝ) := by simp
  rw [hx0, hx1]
  have hI : 2 * Real.pi * (x 0 + (m.1 : ℝ)) * (k.1 : ℝ) =
      2 * Real.pi * x 0 * (k.1 : ℝ) + ((m.1 * k.1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have hJ : 2 * Real.pi * (x 1 + (m.2 : ℝ)) * (k.2 : ℝ) =
      2 * Real.pi * x 1 * (k.2 : ℝ) + ((m.2 * k.2 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hI, hJ, exp_smul_quatI_add, exp_smul_quatJ_add, exp_int_mul_two_pi_quatI,
    exp_int_mul_two_pi_quatJ, mul_one, mul_one]

/-- The `+1`-eigenspace projection `splitPlusCLM` maps `trigPolyQ` to a complex trigonometric
polynomial evaluated at `reflectSnd x`. -/
theorem splitPlusCLM_trigPolyQ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    splitPlusCLM (trigPolyQ S c x) =
      Complex.trigPolyC S (fun k ↦ splitPlusCLM (c k)) (reflectSnd x) := by
  rw [trigPolyQ_def, map_sum, Complex.trigPolyC_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [splitPlusCLM_exp_mul_exp, mul_comm]
  congr 3
  simp only [reflectSnd_apply_zero, reflectSnd_apply_one]
  push_cast; ring

/-- The `-1`-eigenspace projection `splitMinusCLM` maps `trigPolyQ` to a complex trigonometric
polynomial evaluated at `x`. -/
theorem splitMinusCLM_trigPolyQ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    splitMinusCLM (trigPolyQ S c x) =
      Complex.trigPolyC S (fun k ↦ splitMinusCLM (c k)) x := by
  rw [trigPolyQ_def, map_sum, Complex.trigPolyC_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [splitMinusCLM_exp_mul_exp, mul_comm]
  congr 3
  push_cast; ring

/-- Complex entire lift on `ℂ × ℂ` of the `+1`-eigenspace projection of `trigPolyQ S c`. -/
noncomputable def trigPolyQPlusC (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) (z : ℂ × ℂ) : ℂ :=
  ∑ k ∈ S, splitPlusCLM (c k) *
    Complex.exp ((2 * (Real.pi : ℂ) * (z.1 * (k.1 : ℂ) - z.2 * (k.2 : ℂ))) * Complex.I)

/-- Definitional expansion of `Quaternion.trigPolyQPlusC`. -/
theorem trigPolyQPlusC_def (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) (z : ℂ × ℂ) :
    trigPolyQPlusC S c z = ∑ k ∈ S, splitPlusCLM (c k) *
      Complex.exp ((2 * (Real.pi : ℂ) * (z.1 * (k.1 : ℂ) - z.2 * (k.2 : ℂ))) * Complex.I) :=
  (rfl)

/-- `trigPolyQPlusC` vanishes identically when the frequency support is empty. -/
@[simp]
theorem trigPolyQPlusC_empty (c : ℤ × ℤ → ℍ) (z : ℂ × ℂ) :
    trigPolyQPlusC ∅ c z = 0 := by
  simp [trigPolyQPlusC_def]

/-- `trigPolyQPlusC S c` is entire (`Differentiable ℂ`) on `ℂ × ℂ`. -/
theorem differentiable_trigPolyQPlusC (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) :
    Differentiable ℂ (trigPolyQPlusC S c) := by
  unfold trigPolyQPlusC
  refine Differentiable.fun_sum fun k _ ↦ (differentiable_const _).mul ?_
  refine Differentiable.cexp ((Differentiable.const_mul ?_ _).mul_const Complex.I)
  exact (differentiable_fst.mul_const (k.1 : ℂ)).sub (differentiable_snd.mul_const (k.2 : ℂ))

/-- On the real slice `((x 0 : ℂ), (x 1 : ℂ))`, `trigPolyQPlusC S c` agrees with
`splitPlusCLM (trigPolyQ S c x)`. -/
theorem trigPolyQPlusC_ofReal (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyQPlusC S c ((x 0 : ℂ), (x 1 : ℂ)) = splitPlusCLM (trigPolyQ S c x) := by
  rw [splitPlusCLM_trigPolyQ, trigPolyQPlusC_def, Complex.trigPolyC_def]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (splitPlusCLM (c k) * Complex.exp ·) ?_
  simp only [reflectSnd_apply_zero, reflectSnd_apply_one]
  push_cast; ring

/-- Complex entire lift on `ℂ × ℂ` of the `-1`-eigenspace projection of `trigPolyQ S c`. -/
noncomputable def trigPolyQMinusC (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) (z : ℂ × ℂ) : ℂ :=
  ∑ k ∈ S, splitMinusCLM (c k) *
    Complex.exp ((2 * (Real.pi : ℂ) * (z.1 * (k.1 : ℂ) + z.2 * (k.2 : ℂ))) * Complex.I)

/-- Definitional expansion of `Quaternion.trigPolyQMinusC`. -/
theorem trigPolyQMinusC_def (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) (z : ℂ × ℂ) :
    trigPolyQMinusC S c z = ∑ k ∈ S, splitMinusCLM (c k) *
      Complex.exp ((2 * (Real.pi : ℂ) * (z.1 * (k.1 : ℂ) + z.2 * (k.2 : ℂ))) * Complex.I) :=
  (rfl)

/-- `trigPolyQMinusC` vanishes identically when the frequency support is empty. -/
@[simp]
theorem trigPolyQMinusC_empty (c : ℤ × ℤ → ℍ) (z : ℂ × ℂ) :
    trigPolyQMinusC ∅ c z = 0 := by
  simp [trigPolyQMinusC_def]

/-- `trigPolyQMinusC S c` is entire (`Differentiable ℂ`) on `ℂ × ℂ`. -/
theorem differentiable_trigPolyQMinusC (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ) :
    Differentiable ℂ (trigPolyQMinusC S c) := by
  unfold trigPolyQMinusC
  refine Differentiable.fun_sum fun k _ ↦ (differentiable_const _).mul ?_
  refine Differentiable.cexp ((Differentiable.const_mul ?_ _).mul_const Complex.I)
  exact (differentiable_fst.mul_const (k.1 : ℂ)).add (differentiable_snd.mul_const (k.2 : ℂ))

/-- On the real slice `((x 0 : ℂ), (x 1 : ℂ))`, `trigPolyQMinusC S c` agrees with
`splitMinusCLM (trigPolyQ S c x)`. -/
theorem trigPolyQMinusC_ofReal (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyQMinusC S c ((x 0 : ℂ), (x 1 : ℂ)) = splitMinusCLM (trigPolyQ S c x) := by
  rw [splitMinusCLM_trigPolyQ, trigPolyQMinusC_def, Complex.trigPolyC_def]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (splitMinusCLM (c k) * Complex.exp ·) ?_
  push_cast; ring

/-- Real-slice uniqueness for two-dimensional quaternionic trigonometric polynomials: if
`trigPolyQ S c` vanishes on a subset `F ⊆ EuclideanSpace ℝ (Fin 2)` of nonzero Lebesgue outer
measure, then it vanishes identically on `EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_zero_of_trigPolyQ_eq_zero_on {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ → ℍ}
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : volume F ≠ 0)
    (hvan : ∀ x ∈ F, trigPolyQ S c x = 0) (x : EuclideanSpace ℝ (Fin 2)) :
    trigPolyQ S c x = 0 := by
  have hP : splitPlusCLM (trigPolyQ S c x) = 0 := by
    rw [← trigPolyQPlusC_ofReal S c x]
    refine Complex.eq_zero_of_measure_euclid_slice_ne_zero (differentiable_trigPolyQPlusC S c) hF
      (fun y hy ↦ ?_) ((x 0 : ℂ), (x 1 : ℂ))
    rw [trigPolyQPlusC_ofReal S c y, hvan y hy, map_zero]
  have hM : splitMinusCLM (trigPolyQ S c x) = 0 := by
    rw [← trigPolyQMinusC_ofReal S c x]
    refine Complex.eq_zero_of_measure_euclid_slice_ne_zero (differentiable_trigPolyQMinusC S c) hF
      (fun y hy ↦ ?_) ((x 0 : ℂ), (x 1 : ℂ))
    rw [trigPolyQMinusC_ofReal S c y, hvan y hy, map_zero]
  rw [eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (trigPolyQ S c x), hP, hM]
  simp

/-- The diagonal line `{x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1}` has Lebesgue measure zero. -/
theorem volume_diagonal_euclid_eq_zero :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1} = 0 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
  have hpre : e ⁻¹' D = {x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1} := by
    ext x; rfl
  rw [← hpre, he.measure_preimage_emb e.measurableEmbedding]
  have hD_meas : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hD_meas]
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have hs : Prod.mk t ⁻¹' D = ({t} : Set ℝ) := by
    ext s; simp [D, eq_comm]
  change volume (Prod.mk t ⁻¹' D) = 0
  rw [hs, Real.volume_singleton]

/-- Sharpness witness for `eq_zero_of_trigPolyQ_eq_zero_on`: there exists a nonzero quaternionic
trigonometric polynomial vanishing everywhere on the Lebesgue-null diagonal
`{x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1}`. -/
theorem exists_nonzero_trigPolyQ_vanish_diagonal :
    ∃ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℍ),
      (∃ x : EuclideanSpace ℝ (Fin 2), trigPolyQ S c x ≠ 0) ∧
        ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1}, trigPolyQ S c x = 0 := by
  let q₀ : ℍ := 1 + quatK
  let S : Finset (ℤ × ℤ) := {(1, 1), (0, 0)}
  let c : ℤ × ℤ → ℍ := fun k ↦ if k = (1, 1) then q₀ else -q₀
  have hne : ((1 : ℤ), (1 : ℤ)) ∉ ({((0 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) := by simp
  have hsum : ∀ x : EuclideanSpace ℝ (Fin 2), trigPolyQ S c x =
      NormedSpace.exp ((2 * Real.pi * x 0) • quatI) * q₀ *
        NormedSpace.exp ((2 * Real.pi * x 1) • quatJ) - q₀ := by
    intro x
    simp only [trigPolyQ_def, S, Finset.sum_insert hne, Finset.sum_singleton, c,
      show ((0 : ℤ), (0 : ℤ)) ≠ ((1 : ℤ), (1 : ℤ)) by decide, ↓reduceIte, Int.cast_one,
      Int.cast_zero, mul_one, mul_zero, zero_smul, NormedSpace.exp_zero, one_mul]
    rw [sub_eq_add_neg]
  refine ⟨S, c, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![1 / 2, 0], ?_⟩
    rw [hsum]
    have hx0 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 / 2 := rfl
    have hx1 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [hx0, hx1, mul_zero, zero_smul, NormedSpace.exp_zero, mul_one]
    have hpi : NormedSpace.exp ((2 * Real.pi * (1 / 2 : ℝ)) • quatI) = -1 := by
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, exp_smul_quatI, Real.cos_pi,
        Real.sin_pi, zero_smul, add_zero, Quaternion.coe_neg, Quaternion.coe_one]
    rw [hpi]
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [q₀] at hre
    linarith
  · intro x hx
    change x 0 = x 1 at hx
    rw [hsum, hx]
    set θ : ℝ := 2 * Real.pi * x 1
    have hdiag : NormedSpace.exp (θ • quatI) * q₀ * NormedSpace.exp (θ • quatJ) = q₀ := by
      rw [exp_smul_quatI, exp_smul_quatJ]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      ext <;> simp [q₀] <;> ring_nf <;> linarith
    rw [hdiag, sub_self]

end Quaternion
