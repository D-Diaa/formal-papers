module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.NegSemidef

/-!
# Probability-Normalized Green Kernels and Hriljac Orthogonalization

This module develops the archimedean Green-kernel normalization calculus on probability spaces and
Hriljac's vertical orthogonalization and defect-form theory for connected special-fiber intersection
matrices on arithmetic surfaces.

In the first half (`namespace MeasureTheory`), given a measurable space `X` equipped with a measure
`μ`, we introduce slice-integrable kernels (`MeasureTheory.IsSliceIntegrableKernel`), symmetric
zero-slice-mean Arakelov normalized kernels (`MeasureTheory.IsArakelovNormalizedKernel`), the
double-centering normalization operator `MeasureTheory.arakelovNormalizeKernel`, the degree
functional `MeasureTheory.zeroCycleDegree` on formal real zero-cycles `X →₀ ℝ`, and the bilinear
Green cycle pairing `MeasureTheory.greenCyclePairing`. Over a probability measure `μ`, double
centering preserves symmetry and slice-integrability, produces an Arakelov `μ`-normalized kernel
idempotently, is the unique separable shift `K₀ x y - φ x - φ y` with integrable `φ` and vanishing
slice integrals, and leaves `greenCyclePairing` invariant on degree-zero cycles independently of
the reference measure.

In the second half (`namespace Matrix`), building on `TauCeti.LinearAlgebra.Matrix.NegSemidef` and
bridging directly to `TauCeti.NumericalType`, we introduce connected special-fiber intersection
matrices (`Matrix.IsConnectedFiberMatrix`), the multiplicity-orthogonal hyperplane
`Matrix.multiplicityOrthogonal`, Hriljac's vertical orthogonalization equivalence
`Matrix.hriljacCorrection`, and the symmetric positive-definite fiber defect bilinear form
`Matrix.hriljacDefectForm`.

## Main declarations

- `MeasureTheory.IsSliceIntegrableKernel`, `MeasureTheory.IsArakelovNormalizedKernel`:
  slice-integrability and symmetric zero-mean normalization predicates for real kernels `X → X → ℝ`.
- `MeasureTheory.arakelovNormalizeKernel`: Arakelov double-centering normalization of a real kernel.
- `MeasureTheory.zeroCycleDegree`, `MeasureTheory.greenCyclePairing`: formal real zero-cycle degree
  and archimedean Green bilinear pairing on `X →₀ ℝ`.
- `MeasureTheory.isArakelovNormalizedKernel_arakelovNormalizeKernel`,
  `MeasureTheory.arakelovNormalizeKernel_idem`,
  `MeasureTheory.eq_arakelovNormalizeKernel_of_integral_sub_eq_zero`,
  `MeasureTheory.greenCyclePairing_arakelovNormalizeKernel_eq`,
  `MeasureTheory.greenCyclePairing_arakelovNormalizeKernel_congr`: idempotent normalization,
  uniqueness among integrable separable shifts, and measure independence on degree-zero cycles.
- `Matrix.IsConnectedFiberMatrix`, `Matrix.instIsConnectedFiberMatrixNumericalType`,
  `Matrix.isConnectedFiberMatrix_twoComponent`: connected special-fiber intersection matrices,
  canonical instance from `TauCeti.NumericalType`, and the two-component `I₂` example.
- `Matrix.multiplicityOrthogonal`, `Matrix.hriljacCorrection`: multiplicity-orthogonal hyperplane
  and Hriljac's vertical orthogonalization linear automorphism solving `d + A *ᵥ c = 0`.
- `Matrix.exists_add_mulVec_eq_zero_iff`, `Matrix.existsUnique_hriljacCorrection`,
  `Matrix.add_mulVec_eq_zero_iff_existsUnique`: solvability criterion and affine solution fiber for
  vertical degree-correction equations.
- `Matrix.hriljacDefectForm`, `Matrix.hriljacDefectForm_eq_neg_dotProduct_mulVec`,
  `Matrix.hriljacDefectForm_eq_dotProduct_right`, `Matrix.hriljacDefectForm_eq_dotProduct_left`,
  `Matrix.isSymm_hriljacDefectForm`, `Matrix.hriljacDefectForm_self_nonneg`,
  `Matrix.hriljacDefectForm_self_eq_zero_iff`, `Matrix.hriljacDefectForm_self_pos`: Hriljac's
  vertical defect form, solution-independent evaluations, symmetry, and positive-definiteness.
-/

@[expose] public section

open scoped ENNReal

/-! ### Part 1: Probability-Normalized Green Kernels and Zero-Cycle Pairing -/

namespace MeasureTheory

section KernelDefs

variable {X : Type*} [MeasurableSpace X]

/-- A real kernel `K₀ : X → X → ℝ` is slice-integrable with respect to a measure `μ` if every right
slice `y ↦ K₀ x y` is `μ`-integrable, every left slice `x ↦ K₀ x y` is `μ`-integrable, and the
uncurried kernel is integrable on `X × X` with respect to `μ.prod μ`. -/
class IsSliceIntegrableKernel (μ : Measure X) (K₀ : X → X → ℝ) : Prop where
  /-- Every right slice `y ↦ K₀ x y` is `μ`-integrable. -/
  integrable_right : ∀ x, Integrable (K₀ x) μ
  /-- Every left slice `x ↦ K₀ x y` is `μ`-integrable. -/
  integrable_left : ∀ y, Integrable (fun x ↦ K₀ x y) μ
  /-- The uncurried kernel is `(μ.prod μ)`-integrable on `X × X`. -/
  integrable_prod : Integrable (Function.uncurry K₀) (μ.prod μ)

/-- Explicit conjunction characterization of `MeasureTheory.IsSliceIntegrableKernel`. -/
@[simp, grind =]
theorem isSliceIntegrableKernel_iff (μ : Measure X) (K₀ : X → X → ℝ) :
    IsSliceIntegrableKernel μ K₀ ↔
      (∀ x, Integrable (K₀ x) μ) ∧
        (∀ y, Integrable (fun x ↦ K₀ x y) μ) ∧
          Integrable (Function.uncurry K₀) (μ.prod μ) :=
  ⟨fun h ↦ ⟨h.integrable_right, h.integrable_left, h.integrable_prod⟩,
    fun ⟨hr, hl, hp⟩ ↦ ⟨hr, hl, hp⟩⟩

/-- A real kernel `K₀ : X → X → ℝ` is Arakelov `μ`-normalized if it is symmetric and every slice
`y ↦ K₀ x y` has vanishing `μ`-integral. -/
class IsArakelovNormalizedKernel (μ : Measure X) (K₀ : X → X → ℝ) : Prop where
  /-- Symmetry of the kernel in its two arguments. -/
  symm : ∀ x y, K₀ x y = K₀ y x
  /-- Vanishing of every right slice integral against `μ`. -/
  integral_eq_zero : ∀ x, ∫ y, K₀ x y ∂μ = 0

/-- Explicit conjunction characterization of `MeasureTheory.IsArakelovNormalizedKernel`. -/
@[simp, grind =]
theorem isArakelovNormalizedKernel_iff (μ : Measure X) (K₀ : X → X → ℝ) :
    IsArakelovNormalizedKernel μ K₀ ↔
      (∀ x y, K₀ x y = K₀ y x) ∧ ∀ x, ∫ y, K₀ x y ∂μ = 0 :=
  ⟨fun h ↦ ⟨h.symm, h.integral_eq_zero⟩, fun ⟨hs, hi⟩ ↦ ⟨hs, hi⟩⟩

/-- The Arakelov double-centering `μ`-normalization of a real kernel `K₀ : X → X → ℝ`, subtracting
both single-variable `μ`-slice integrals and adding back the `(μ.prod μ)`-double integral. -/
noncomputable def arakelovNormalizeKernel (μ : Measure X) (K₀ : X → X → ℝ) (x y : X) : ℝ :=
  K₀ x y - (∫ u, K₀ x u ∂μ) - (∫ v, K₀ v y ∂μ) + ∫ p, K₀ p.1 p.2 ∂(μ.prod μ)

/-- Definitional expansion of `MeasureTheory.arakelovNormalizeKernel`. -/
theorem arakelovNormalizeKernel_def (μ : Measure X) (K₀ : X → X → ℝ) (x y : X) :
    arakelovNormalizeKernel μ K₀ x y =
      K₀ x y - (∫ u, K₀ x u ∂μ) - (∫ v, K₀ v y ∂μ) + ∫ p, K₀ p.1 p.2 ∂(μ.prod μ) :=
  rfl

end KernelDefs

section ZeroCycles

variable {X : Type*}

/-- The degree linear functional `Z ↦ ∑ x, Z x` on finitely supported formal real zero-cycles
`X →₀ ℝ`. -/
def zeroCycleDegree : (X →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun Z := Z.sum fun _ a ↦ a
  map_add' Z₁ Z₂ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_smul' c Z := by
    rw [RingHom.id_apply, smul_eq_mul, Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.mul_sum]
    rfl

/-- Definitional formula for `MeasureTheory.zeroCycleDegree` as a `Finsupp.sum`. -/
theorem zeroCycleDegree_def (Z : X →₀ ℝ) :
    zeroCycleDegree Z = Z.sum fun _ a ↦ a :=
  rfl

/-- Evaluation of `MeasureTheory.zeroCycleDegree` as a finite sum over the support of `Z`. -/
theorem zeroCycleDegree_apply (Z : X →₀ ℝ) :
    zeroCycleDegree Z = ∑ x ∈ Z.support, Z x :=
  rfl

/-- The degree of a single-point formal zero-cycle `Finsupp.single x a` equals `a`. -/
@[simp, grind =]
theorem zeroCycleDegree_single (x : X) (a : ℝ) :
    zeroCycleDegree (Finsupp.single x a) = a := by
  simp [zeroCycleDegree_def]

/-- The archimedean Green bilinear pairing `(Z₁, Z₂) ↦ ∑ x, ∑ y, Z₁ x * Z₂ y * K₀ x y` on formal
real zero-cycles `X →₀ ℝ` associated to a kernel `K₀ : X → X → ℝ`. -/
def greenCyclePairing (K₀ : X → X → ℝ) : (X →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun Z₁ :=
    { toFun Z₂ := Z₁.sum fun x a ↦ Z₂.sum fun y b ↦ a * b * K₀ x y
      map_add' Z₂ Z₂' := by
        rw [← Finsupp.sum_add]
        refine Finsupp.sum_congr fun x _ ↦ ?_
        exact Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)
      map_smul' c Z₂ := by
        rw [RingHom.id_apply, smul_eq_mul, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun x _ ↦ ?_
        rw [Finsupp.sum_smul_index' (fun _ ↦ by ring), Finsupp.mul_sum]
        exact Finsupp.sum_congr fun y _ ↦ by dsimp; ring }
  map_add' Z₁ Z₁' := LinearMap.ext fun Z₂ ↦ by
    change ((Z₁ + Z₁').sum fun x a ↦ Z₂.sum fun y b ↦ a * b * K₀ x y) =
      (Z₁.sum fun x a ↦ Z₂.sum fun y b ↦ a * b * K₀ x y) +
        (Z₁'.sum fun x a ↦ Z₂.sum fun y b ↦ a * b * K₀ x y)
    refine Finsupp.sum_add_index'
      (fun _ ↦ by simp [Finsupp.sum])
      (fun x a₁ a₂ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun y _ ↦ by ring)
  map_smul' c Z₁ := LinearMap.ext fun Z₂ ↦ by
    change ((c • Z₁).sum fun x a ↦ Z₂.sum fun y b ↦ a * b * K₀ x y) =
      c * (Z₁.sum fun x a ↦ Z₂.sum fun y b ↦ a * b * K₀ x y)
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp [Finsupp.sum]), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun x _ ↦ ?_
    rw [Finsupp.mul_sum]
    exact Finsupp.sum_congr fun y _ ↦ by dsimp; ring

/-- Definitional formula for `MeasureTheory.greenCyclePairing` via iterated `Finsupp.sum`. -/
theorem greenCyclePairing_def (K₀ : X → X → ℝ) (Z₁ Z₂ : X →₀ ℝ) :
    greenCyclePairing K₀ Z₁ Z₂ = Z₁.sum fun x a ↦ Z₂.sum fun y b ↦ a * b * K₀ x y :=
  rfl

/-- Evaluation of `MeasureTheory.greenCyclePairing` as a double sum over cycle supports. -/
theorem greenCyclePairing_apply (K₀ : X → X → ℝ) (Z₁ Z₂ : X →₀ ℝ) :
    greenCyclePairing K₀ Z₁ Z₂ =
      ∑ x ∈ Z₁.support, ∑ y ∈ Z₂.support, Z₁ x * Z₂ y * K₀ x y :=
  rfl

/-- Evaluation of `MeasureTheory.greenCyclePairing` on two single-point formal zero-cycles. -/
@[simp, grind =]
theorem greenCyclePairing_single_single (K₀ : X → X → ℝ) (x y : X) (a b : ℝ) :
    greenCyclePairing K₀ (Finsupp.single x a) (Finsupp.single y b) = a * b * K₀ x y := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · simp [greenCyclePairing_def, Finsupp.sum_single_index]

/-- When `K₀` is symmetric, its Green cycle pairing `greenCyclePairing K₀` is symmetric. -/
theorem greenCyclePairing_symm {K₀ : X → X → ℝ} (hK₀ : ∀ x y, K₀ x y = K₀ y x)
    (Z₁ Z₂ : X →₀ ℝ) :
    greenCyclePairing K₀ Z₁ Z₂ = greenCyclePairing K₀ Z₂ Z₁ := by
  simp only [greenCyclePairing_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hK₀ x y]
  ring

end ZeroCycles

section Normalization

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Double-centering preserves symmetry of a kernel `K₀ : X → X → ℝ` for any measure `μ`. -/
theorem arakelovNormalizeKernel_symm {K₀ : X → X → ℝ} (hK₀ : ∀ x y, K₀ x y = K₀ y x)
    (x y : X) :
    arakelovNormalizeKernel μ K₀ x y = arakelovNormalizeKernel μ K₀ y x := by
  have hx : (∫ v, K₀ v x ∂μ) = ∫ u, K₀ x u ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ hK₀ v x)
  have hy : (∫ v, K₀ v y ∂μ) = ∫ u, K₀ y u ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ hK₀ v y)
  simp only [arakelovNormalizeKernel_def, hx, hy, hK₀ x y]
  ring

/-- On formal real zero-cycles of degree zero, replacing `K₀` by `arakelovNormalizeKernel μ K₀`
leaves `greenCyclePairing` unchanged for any measure `μ` and any kernel `K₀`. -/
theorem greenCyclePairing_arakelovNormalizeKernel_eq (K₀ : X → X → ℝ) {Z₁ Z₂ : X →₀ ℝ}
    (hZ₁ : zeroCycleDegree Z₁ = 0) (hZ₂ : zeroCycleDegree Z₂ = 0) :
    greenCyclePairing (arakelovNormalizeKernel μ K₀) Z₁ Z₂ = greenCyclePairing K₀ Z₁ Z₂ := by
  have hdeg₁ : ∑ x ∈ Z₁.support, Z₁ x = 0 := hZ₁
  have hdeg₂ : ∑ y ∈ Z₂.support, Z₂ y = 0 := hZ₂
  simp only [greenCyclePairing_apply, arakelovNormalizeKernel_def]
  have hexp (x y : X) :
      Z₁ x * Z₂ y *
          (K₀ x y - (∫ u, K₀ x u ∂μ) - (∫ v, K₀ v y ∂μ) + ∫ p, K₀ p.1 p.2 ∂(μ.prod μ)) =
        Z₁ x * Z₂ y * K₀ x y -
          (Z₁ x * ∫ u, K₀ x u ∂μ) * Z₂ y -
          Z₁ x * (Z₂ y * ∫ v, K₀ v y ∂μ) +
          (∫ p, K₀ p.1 p.2 ∂(μ.prod μ)) * Z₁ x * Z₂ y := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg₂,
    mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  rw [← Finset.sum_mul, hdeg₁, zero_mul, sub_zero]

/-- Measure independence of the normalized Green pairing on degree-zero formal cycles: for any two
measures `μ` and `ν` on `X`, `arakelovNormalizeKernel μ K₀` and `arakelovNormalizeKernel ν K₀`
induce identical pairings on degree-zero cycles. -/
theorem greenCyclePairing_arakelovNormalizeKernel_congr (ν : Measure X) (K₀ : X → X → ℝ)
    {Z₁ Z₂ : X →₀ ℝ} (hZ₁ : zeroCycleDegree Z₁ = 0) (hZ₂ : zeroCycleDegree Z₂ = 0) :
    greenCyclePairing (arakelovNormalizeKernel μ K₀) Z₁ Z₂ =
      greenCyclePairing (arakelovNormalizeKernel ν K₀) Z₁ Z₂ := by
  rw [greenCyclePairing_arakelovNormalizeKernel_eq μ K₀ hZ₁ hZ₂,
    greenCyclePairing_arakelovNormalizeKernel_eq ν K₀ hZ₁ hZ₂]

section Probability

variable [IsProbabilityMeasure μ]

private lemma integral_sub_sub_add {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (a b : ℝ) :
    ∫ z, (f z - a - g z + b) ∂μ = (∫ z, f z ∂μ) - a - (∫ z, g z ∂μ) + b := by
  have ha : Integrable (fun _ : X ↦ a) μ := integrable_const a
  have hb : Integrable (fun _ : X ↦ b) μ := integrable_const b
  have h1 := integral_add (μ := μ) ((hf.sub ha).sub hg) hb
  have h2 := integral_sub (μ := μ) (hf.sub ha) hg
  have h3 := integral_sub (μ := μ) hf ha
  simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at h1 h2 h3
  exact h1.trans (congrArg (· + b) (h2.trans (congrArg (· - ∫ z, g z ∂μ) h3)))

/-- Over a probability measure `μ`, the Arakelov normalization of a slice-integrable kernel remains
slice-integrable. -/
instance isSliceIntegrableKernel_arakelovNormalizeKernel (K₀ : X → X → ℝ)
    [hK : IsSliceIntegrableKernel μ K₀] :
    IsSliceIntegrableKernel μ (arakelovNormalizeKernel μ K₀) where
  integrable_right x := by
    have h1 : Integrable (fun y ↦ K₀ x y - ∫ u, K₀ x u ∂μ) μ :=
      (hK.integrable_right x).sub (integrable_const _)
    have h2 : Integrable (fun y ↦ ∫ v, K₀ v y ∂μ) μ :=
      hK.integrable_prod.integral_prod_right
    exact (h1.sub h2).add (integrable_const _)
  integrable_left y := by
    have h1 : Integrable (fun x ↦ K₀ x y - ∫ u, K₀ x u ∂μ) μ :=
      (hK.integrable_left y).sub hK.integrable_prod.integral_prod_left
    exact (h1.sub (integrable_const _)).add (integrable_const _)
  integrable_prod := by
    have hp1 : Integrable (fun p : X × X ↦ ∫ u, K₀ p.1 u ∂μ) (μ.prod μ) :=
      hK.integrable_prod.integral_prod_left.comp_fst μ
    have hp2 : Integrable (fun p : X × X ↦ ∫ v, K₀ v p.2 ∂μ) (μ.prod μ) :=
      hK.integrable_prod.integral_prod_right.comp_snd μ
    exact ((hK.integrable_prod.sub hp1).sub hp2).add (integrable_const _)

/-- Over a probability measure `μ`, every right slice integral of `arakelovNormalizeKernel μ K₀`
vanishes for a slice-integrable kernel `K₀`. -/
@[simp, grind =]
theorem integral_arakelovNormalizeKernel_right (K₀ : X → X → ℝ)
    [hK : IsSliceIntegrableKernel μ K₀] (x : X) :
    ∫ y, arakelovNormalizeKernel μ K₀ x y ∂μ = 0 := by
  have hg : Integrable (fun y ↦ ∫ v, K₀ v y ∂μ) μ := hK.integrable_prod.integral_prod_right
  have heval := integral_sub_sub_add μ (hK.integrable_right x) hg
    (∫ u, K₀ x u ∂μ) (∫ p, K₀ p.1 p.2 ∂(μ.prod μ))
  have hprod : ∫ p, K₀ p.1 p.2 ∂(μ.prod μ) = ∫ y, ∫ v, K₀ v y ∂μ ∂μ :=
    integral_prod_symm (Function.uncurry K₀) hK.integrable_prod
  change ∫ y, (K₀ x y - (∫ u, K₀ x u ∂μ) - (∫ v, K₀ v y ∂μ) + ∫ p, K₀ p.1 p.2 ∂(μ.prod μ)) ∂μ = 0
  linarith [heval, hprod]

/-- Over a probability measure `μ`, every left slice integral of `arakelovNormalizeKernel μ K₀`
vanishes for a slice-integrable kernel `K₀`. -/
@[simp]
theorem integral_arakelovNormalizeKernel_left (K₀ : X → X → ℝ)
    [hK : IsSliceIntegrableKernel μ K₀] (y : X) :
    ∫ x, arakelovNormalizeKernel μ K₀ x y ∂μ = 0 := by
  have hg : Integrable (fun x ↦ ∫ u, K₀ x u ∂μ) μ := hK.integrable_prod.integral_prod_left
  have heval := integral_sub_sub_add μ (hK.integrable_left y) hg
    (∫ v, K₀ v y ∂μ) (∫ p, K₀ p.1 p.2 ∂(μ.prod μ))
  have heq : ∫ x, arakelovNormalizeKernel μ K₀ x y ∂μ =
      ∫ x, (K₀ x y - (∫ v, K₀ v y ∂μ) - (∫ u, K₀ x u ∂μ) + ∫ p, K₀ p.1 p.2 ∂(μ.prod μ)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [arakelovNormalizeKernel_def]; ring)
  have hprod : ∫ p, K₀ p.1 p.2 ∂(μ.prod μ) = ∫ x, ∫ u, K₀ x u ∂μ ∂μ :=
    integral_prod (Function.uncurry K₀) hK.integrable_prod
  linarith [heq, heval, hprod]

/-- Over a probability measure `μ`, the Arakelov normalization of any symmetric slice-integrable
kernel is Arakelov `μ`-normalized. -/
theorem isArakelovNormalizedKernel_arakelovNormalizeKernel {K₀ : X → X → ℝ}
    [IsSliceIntegrableKernel μ K₀] (hK₀ : ∀ x y, K₀ x y = K₀ y x) :
    IsArakelovNormalizedKernel μ (arakelovNormalizeKernel μ K₀) :=
  ⟨arakelovNormalizeKernel_symm μ hK₀, integral_arakelovNormalizeKernel_right μ K₀⟩

/-- Over a probability measure `μ`, Arakelov double-centering fixes any slice-integrable, Arakelov
`μ`-normalized kernel `K₀`. -/
@[simp, grind =]
theorem arakelovNormalizeKernel_eq_self (K₀ : X → X → ℝ)
    [hK : IsSliceIntegrableKernel μ K₀] [hN : IsArakelovNormalizedKernel μ K₀] :
    arakelovNormalizeKernel μ K₀ = K₀ := by
  funext x y
  have hleft (v : X) : K₀ v y = K₀ y v := hN.symm v y
  have hint_left : ∫ v, K₀ v y ∂μ = 0 := by
    simp_rw [hleft]
    exact hN.integral_eq_zero y
  have hint_prod : ∫ p, K₀ p.1 p.2 ∂(μ.prod μ) = 0 := by
    change ∫ p, Function.uncurry K₀ p ∂(μ.prod μ) = 0
    rw [integral_prod (Function.uncurry K₀) hK.integrable_prod]
    simp [Function.uncurry, hN.integral_eq_zero]
  simp [arakelovNormalizeKernel_def, hN.integral_eq_zero x, hint_left, hint_prod]

/-- Idempotence of Arakelov Green-kernel normalization over a probability measure `μ`. -/
theorem arakelovNormalizeKernel_idem {K₀ : X → X → ℝ} [IsSliceIntegrableKernel μ K₀]
    (hK₀ : ∀ x y, K₀ x y = K₀ y x) :
    arakelovNormalizeKernel μ (arakelovNormalizeKernel μ K₀) =
      arakelovNormalizeKernel μ K₀ := by
  have := isArakelovNormalizedKernel_arakelovNormalizeKernel μ hK₀
  exact arakelovNormalizeKernel_eq_self μ (arakelovNormalizeKernel μ K₀)

/-- Uniqueness of Arakelov Green-kernel normalization among separable shifts: if `K₀` is symmetric
and slice-integrable over a probability measure `μ`, `φ : X → ℝ` is `μ`-integrable, and every right
slice of `(x, y) ↦ K₀ x y - φ x - φ y` has zero `μ`-integral, then that shifted kernel equals
`arakelovNormalizeKernel μ K₀`. -/
theorem eq_arakelovNormalizeKernel_of_integral_sub_eq_zero {K₀ : X → X → ℝ}
    [hK : IsSliceIntegrableKernel μ K₀] (hK₀ : ∀ x y, K₀ x y = K₀ y x)
    {φ : X → ℝ} (hφ : Integrable φ μ)
    (hzero : ∀ x, ∫ y, (K₀ x y - φ x - φ y) ∂μ = 0) :
    (fun x y ↦ K₀ x y - φ x - φ y) = arakelovNormalizeKernel μ K₀ := by
  have hs (x : X) : (∫ y, K₀ x y ∂μ) - φ x - ∫ y, φ y ∂μ = 0 := by
    have heval := integral_sub_sub_add μ (hK.integrable_right x) hφ (φ x) 0
    have hz := hzero x
    simp only [add_zero] at heval
    linarith [heval, hz]
  have hφ_eq (x : X) : φ x = (∫ y, K₀ x y ∂μ) - ∫ y, φ y ∂μ := by linarith [hs x]
  have hint_s : Integrable (fun x ↦ ∫ y, K₀ x y ∂μ) μ := hK.integrable_prod.integral_prod_left
  have hint_φ : ∫ x, φ x ∂μ = (∫ x, ∫ y, K₀ x y ∂μ ∂μ) - ∫ y, φ y ∂μ := by
    have hsub := integral_sub hint_s (integrable_const (∫ y, φ y ∂μ))
    have hcongr : ∫ x, φ x ∂μ = ∫ x, ((∫ y, K₀ x y ∂μ) - ∫ y, φ y ∂μ) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hφ_eq)
    simp only [integral_const, probReal_univ, one_smul] at hsub
    exact hcongr.trans hsub
  have hprod : ∫ p, K₀ p.1 p.2 ∂(μ.prod μ) = ∫ x, ∫ y, K₀ x y ∂μ ∂μ :=
    integral_prod (Function.uncurry K₀) hK.integrable_prod
  have hc : 2 * ∫ y, φ y ∂μ = ∫ p, K₀ p.1 p.2 ∂(μ.prod μ) := by linarith [hint_φ, hprod]
  funext x y
  have hleft : ∫ v, K₀ v y ∂μ = ∫ u, K₀ y u ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ hK₀ v y)
  rw [arakelovNormalizeKernel_def, hleft, hφ_eq x, hφ_eq y]
  linarith [hc]

end Probability

end Normalization

section Witnesses

private noncomputable def boolUniformProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure boolUniformProb where
  measure_univ := by simp [boolUniformProb, ENNReal.inv_two_add_inv_two]

private lemma integral_boolUniformProb (f : Bool → ℝ) :
    ∫ x, f x ∂boolUniformProb = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  rw [boolUniformProb, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp [integral_smul_measure]

/-- Non-vacuity and non-tautology witness on the two-point uniform probability space `Bool`:
exhibits both an Arakelov normalized slice-integrable symmetric kernel and a symmetric
slice-integrable kernel that is not Arakelov normalized. -/
theorem exists_isArakelovNormalizedKernel_and_not :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧
      (∃ K₀ : Bool → Bool → ℝ, IsSliceIntegrableKernel μ K₀ ∧ IsArakelovNormalizedKernel μ K₀) ∧
      (∃ K₁ : Bool → Bool → ℝ,
        IsSliceIntegrableKernel μ K₁ ∧ ¬ IsArakelovNormalizedKernel μ K₁) := by
  refine ⟨boolUniformProb, inferInstance, ?_, ?_⟩
  · refine ⟨fun x y ↦ if x == y then 1 else -1,
      ⟨fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, Integrable.of_finite⟩,
      ⟨fun x y ↦ by cases x <;> cases y <;> rfl, fun x ↦ ?_⟩⟩
    rw [integral_boolUniformProb]
    cases x <;> norm_num
  · refine ⟨fun _ _ ↦ 1,
      ⟨fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, Integrable.of_finite⟩,
      fun h ↦ ?_⟩
    have h0 := h.integral_eq_zero false
    rw [integral_boolUniformProb] at h0
    norm_num at h0

private noncomputable def natGeomProb : Measure ℕ :=
  Measure.count.withDensity fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)

private instance : IsProbabilityMeasure natGeomProb where
  measure_univ := by
    rw [natGeomProb, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_count]
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ENNReal.sub_half ENNReal.one_ne_top]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- Non-vacuity and non-tautology witness on `ℕ` equipped with the geometric probability measure
`∑_{n ≥ 0} 2^{-(n+1)} δ_n`: exhibits both a slice-integrable symmetric kernel and a symmetric kernel
that fails slice-integrability. -/
theorem exists_isSliceIntegrableKernel_and_not :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      (∃ K₀ : ℕ → ℕ → ℝ, (∀ x y, K₀ x y = K₀ y x) ∧ IsSliceIntegrableKernel μ K₀) ∧
      (∃ K₁ : ℕ → ℕ → ℝ, (∀ x y, K₁ x y = K₁ y x) ∧ ¬ IsSliceIntegrableKernel μ K₁) := by
  refine ⟨natGeomProb, inferInstance, ?_, ?_⟩
  · exact ⟨fun _ _ ↦ 1, fun _ _ ↦ rfl,
      ⟨fun _ ↦ integrable_const 1, fun _ ↦ integrable_const 1, integrable_const 1⟩⟩
  · refine ⟨fun m n ↦ (2 : ℝ) ^ (m + n + 1), fun m n ↦ by dsimp; rw [add_comm m n], fun h ↦ ?_⟩
    have h0 : Integrable (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) natGeomProb := by
      simpa [zero_add] using h.integrable_right 0
    rw [natGeomProb, integrable_withDensity_iff (by fun_prop)
      (Filter.Eventually.of_forall fun n ↦ ENNReal.pow_lt_top (by simp)),
      integrable_count_iff] at h0
    have hfun : (fun x : ℕ ↦ ‖(2 : ℝ) ^ (x + 1) * (((1 / 2 : ℝ≥0∞) ^ (x + 1)).toReal)‖) =
        fun _ ↦ 1 := by
      funext x
      rw [one_div, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), norm_one]
    rw [hfun] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0.tendsto_atTop_zero)

end Witnesses

end MeasureTheory

/-! ### Part 2: Hriljac's Vertical Orthogonalization Theorem and Fiber Defect Form -/

namespace Matrix

section FiberMatrix

/-- A pair `(m, A)` consisting of a multiplicity vector `m : C → ℝ` and a real matrix
`A : Matrix C C ℝ` on a finite index set `C` is a connected special-fiber intersection matrix if `m`
has strictly positive entries, `A` is symmetric with nonnegative off-diagonal entries, the
positive-intersection graph on `C` is connected, and `A *ᵥ m = 0`. -/
class IsConnectedFiberMatrix {C : Type*} [Fintype C] (m : C → ℝ) (A : Matrix C C ℝ) : Prop where
  /-- Every component multiplicity `m i` is strictly positive. -/
  pos_multiplicity : ∀ i, 0 < m i
  /-- The intersection matrix `A` is symmetric. -/
  isSymm : A.IsSymm
  /-- Distinct components intersect nonnegatively (`0 ≤ A i j` for `i ≠ j`). -/
  nonneg_offDiag : ∀ i j, i ≠ j → 0 ≤ A i j
  /-- The graph of strictly positive off-diagonal intersections is connected. -/
  connected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j
  /-- The total special fiber `m` lies in the kernel of `A`. -/
  mulVec_eq_zero : A *ᵥ m = 0

/-- Explicit conjunction characterization of `Matrix.IsConnectedFiberMatrix`. -/
@[simp, grind =]
theorem isConnectedFiberMatrix_iff {C : Type*} [Fintype C] (m : C → ℝ) (A : Matrix C C ℝ) :
    IsConnectedFiberMatrix m A ↔
      (∀ i, 0 < m i) ∧ A.IsSymm ∧ (∀ i j, i ≠ j → 0 ≤ A i j) ∧
        (∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j) ∧ A *ᵥ m = 0 :=
  ⟨fun h ↦ ⟨h.pos_multiplicity, h.isSymm, h.nonneg_offDiag, h.connected, h.mulVec_eq_zero⟩,
    fun ⟨hp, hs, hn, hc, hm⟩ ↦ ⟨hp, hs, hn, hc, hm⟩⟩

/-- Canonical bridge from `TauCeti.NumericalType`: the real multiplicity vector and real-cast
intersection matrix of any special-fiber numerical type satisfy `Matrix.IsConnectedFiberMatrix`. -/
instance instIsConnectedFiberMatrixNumericalType (T : TauCeti.NumericalType) :
    IsConnectedFiberMatrix (fun i : T.Component ↦ (T.multiplicity i : ℝ))
      (T.intersection.map Int.cast) where
  pos_multiplicity i := Nat.cast_pos.mpr (T.multiplicity i).pos
  isSymm := T.intersection_isSymm.map _
  nonneg_offDiag i j hij := by simpa using T.offDiagonal_nonneg i j hij
  connected i j := (T.connected i j).lift id fun _ _ h ↦ ⟨h.1, by simpa using h.2⟩
  mulVec_eq_zero := by
    funext i
    have h := congrArg ((↑) : ℤ → ℝ) (T.fiber_relation i)
    push_cast at h
    simpa [mulVec, dotProduct, mul_comm] using h

/-- The two-component `I₂` fiber intersection matrix `[[-1, 1], [1, -1]]` with multiplicity
vector `![1, 1]` satisfies `IsConnectedFiberMatrix`. -/
theorem isConnectedFiberMatrix_twoComponent :
    IsConnectedFiberMatrix (![1, 1] : Fin 2 → ℝ) (Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]) where
  pos_multiplicity i := by fin_cases i <;> norm_num
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
  nonneg_offDiag i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  connected i j := by
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single ⟨by decide, by norm_num⟩
    · exact .single ⟨by decide, by norm_num⟩
    · exact .refl
  mulVec_eq_zero := by ext i; fin_cases i <;> simp [mulVec, dotProduct]

/-- Non-vacuity and non-tautology witnesses on `Fin 2`: the `I₂` fiber matrix `[[-1, 1], [1, -1]]`
with multiplicity `![1, 1]` satisfies `IsConnectedFiberMatrix`, whereas the zero matrix on `Fin 2`
violates connectedness. -/
theorem exists_isConnectedFiberMatrix_and_not :
    (∃ (m : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), IsConnectedFiberMatrix m A) ∧
      (∃ (m : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), ¬ IsConnectedFiberMatrix m A) := by
  refine ⟨⟨![1, 1], Matrix.of ![![-1, 1], ![1, -1]], isConnectedFiberMatrix_twoComponent⟩,
    ⟨![1, 1], 0, ?_⟩⟩
  intro h
  rcases h.connected 0 1 with _ | ⟨_, _, hstep⟩
  simp at hstep

/-- The multiplicity-orthogonal hyperplane `m^⊥ = {v : C → ℝ | m ⬝ᵥ v = 0}` of vectors whose
`m`-weighted entry sum vanishes. -/
def multiplicityOrthogonal {C : Type*} [Fintype C] (m : C → ℝ) : Submodule ℝ (C → ℝ) :=
  LinearMap.ker (dotProductBilin ℝ ℝ m)

/-- Definitional equality expressing `Matrix.multiplicityOrthogonal m` as the kernel of
`dotProductBilin ℝ ℝ m`. -/
theorem multiplicityOrthogonal_def {C : Type*} [Fintype C] (m : C → ℝ) :
    multiplicityOrthogonal m = LinearMap.ker (dotProductBilin ℝ ℝ m) :=
  rfl

/-- Membership in `Matrix.multiplicityOrthogonal m` means `m ⬝ᵥ v = 0`. -/
@[simp, grind =]
theorem mem_multiplicityOrthogonal {C : Type*} [Fintype C] {m v : C → ℝ} :
    v ∈ multiplicityOrthogonal m ↔ m ⬝ᵥ v = 0 :=
  Iff.rfl

/-- Explicit coordinate-sum characterization of membership in
`Matrix.multiplicityOrthogonal m`. -/
theorem mem_multiplicityOrthogonal_iff_sum {C : Type*} [Fintype C] {m v : C → ℝ} :
    v ∈ multiplicityOrthogonal m ↔ ∑ i, m i * v i = 0 :=
  Iff.rfl

end FiberMatrix

section Semidefinite

variable {C : Type*} [Fintype C] {m : C → ℝ} {A : Matrix C C ℝ} [hMA : IsConnectedFiberMatrix m A]

include hMA in
/-- Negative semidefiniteness of the intersection quadratic form `x ↦ x ⬝ᵥ A *ᵥ x` of a connected
special-fiber matrix, specialized from `TauCeti.LinearAlgebra.Matrix.NegSemidef`. -/
theorem IsConnectedFiberMatrix.dotProduct_mulVec_nonpos (x : C → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ 0 :=
  dotProduct_mulVec_nonpos_of_mulVec_eq_zero
    hMA.isSymm hMA.nonneg_offDiag hMA.pos_multiplicity hMA.mulVec_eq_zero x

/-- The isotropic cone `{x | x ⬝ᵥ A *ᵥ x = 0}` of a connected special-fiber matrix consists
precisely of scalar multiples of the multiplicity vector `m`. -/
theorem IsConnectedFiberMatrix.dotProduct_mulVec_eq_zero_iff (x : C → ℝ) :
    x ⬝ᵥ A *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • m :=
  dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero
    hMA.isSymm hMA.nonneg_offDiag hMA.connected hMA.pos_multiplicity hMA.mulVec_eq_zero x

/-- The kernel `{x | A *ᵥ x = 0}` of a connected special-fiber matrix consists precisely of scalar
multiples of the multiplicity vector `m`. -/
theorem IsConnectedFiberMatrix.mulVec_eq_zero_iff (x : C → ℝ) :
    A *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • m := by
  refine ⟨fun hx ↦ (IsConnectedFiberMatrix.dotProduct_mulVec_eq_zero_iff (A := A) x).mp ?_, ?_⟩
  · rw [hx, dotProduct_zero]
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, hMA.mulVec_eq_zero, smul_zero]

include hMA in
private lemma mulVec_mem_multiplicityOrthogonal (x : C → ℝ) :
    A *ᵥ x ∈ multiplicityOrthogonal m := by
  rw [mem_multiplicityOrthogonal, dotProduct_mulVec, ← mulVec_transpose,
    hMA.isSymm.eq, hMA.mulVec_eq_zero, zero_dotProduct]

end Semidefinite

private def negMulVecOrthogonal {C : Type*} [Fintype C] (m : C → ℝ) (A : Matrix C C ℝ)
    [IsConnectedFiberMatrix m A] :
    multiplicityOrthogonal m →ₗ[ℝ] multiplicityOrthogonal m :=
  LinearMap.codRestrict (multiplicityOrthogonal m)
    (-(mulVecLin A).comp (multiplicityOrthogonal m).subtype)
    fun v ↦ Submodule.neg_mem _ (mulVec_mem_multiplicityOrthogonal (A := A) v.1)

section Hriljac

variable {C : Type*} [Fintype C] [Nonempty C] (m : C → ℝ) (A : Matrix C C ℝ)
  [hMA : IsConnectedFiberMatrix m A]

include hMA in
private lemma dotProduct_multiplicity_self_pos : 0 < m ⬝ᵥ m := by
  obtain ⟨i₀⟩ := ‹Nonempty C›
  refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (m i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact mul_pos (hMA.pos_multiplicity i₀) (hMA.pos_multiplicity i₀)

private lemma negMulVecOrthogonal_injective :
    Function.Injective (negMulVecOrthogonal m A) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨v, hv⟩ hker
  have hAv : A *ᵥ v = 0 := neg_eq_zero.mp (congrArg Subtype.val hker)
  obtain ⟨c, rfl⟩ := (IsConnectedFiberMatrix.mulVec_eq_zero_iff (m := m) (A := A) v).mp hAv
  have hcm : c * (m ⬝ᵥ m) = 0 := by
    simpa [mem_multiplicityOrthogonal, dotProduct_smul] using hv
  have hc : c = 0 :=
    (mul_eq_zero.mp hcm).resolve_right (dotProduct_multiplicity_self_pos m A).ne'
  exact Subtype.ext (by simp [hc])

/-- Hriljac's vertical orthogonalization isomorphism `m^⊥ ≃ₗ[ℝ] m^⊥`, sending each degree vector
`d ∈ multiplicityOrthogonal m` to the unique `c_d ∈ multiplicityOrthogonal m` satisfying
`d + A *ᵥ c_d = 0` (i.e., `A *ᵥ c_d = -d`). -/
@[no_expose] noncomputable def hriljacCorrection :
    multiplicityOrthogonal m ≃ₗ[ℝ] multiplicityOrthogonal m :=
  have hbij : Function.Bijective (negMulVecOrthogonal m A) :=
    ⟨negMulVecOrthogonal_injective m A,
      LinearMap.injective_iff_surjective.mp (negMulVecOrthogonal_injective m A)⟩
  (LinearEquiv.ofBijective (negMulVecOrthogonal m A) hbij).symm

/-- The inverse of `Matrix.hriljacCorrection m A` sends `c` to `-(A *ᵥ c)`. -/
@[simp, grind =]
theorem hriljacCorrection_symm_apply (c : multiplicityOrthogonal m) :
    ((hriljacCorrection m A).symm c : C → ℝ) = -(A *ᵥ (c : C → ℝ)) := by
  rfl

/-- Applying `A` to the Hriljac vertical correction `hriljacCorrection m A d` yields `-d`. -/
theorem mulVec_hriljacCorrection (d : multiplicityOrthogonal m) :
    A *ᵥ (hriljacCorrection m A d : C → ℝ) = -(d : C → ℝ) := by
  have h := congrArg Subtype.val ((hriljacCorrection m A).symm_apply_apply d)
  rw [hriljacCorrection_symm_apply] at h
  exact neg_eq_iff_eq_neg.mp h

/-- The Hriljac vertical correction `hriljacCorrection m A d` solves `d + A *ᵥ c = 0`. -/
@[simp, grind =]
theorem add_mulVec_hriljacCorrection (d : multiplicityOrthogonal m) :
    (d : C → ℝ) + A *ᵥ (hriljacCorrection m A d : C → ℝ) = 0 := by
  rw [mulVec_hriljacCorrection, add_neg_cancel]

/-- Uniqueness of the Hriljac vertical correction inside `multiplicityOrthogonal m`: any
`c ∈ multiplicityOrthogonal m` solving `d + A *ᵥ c = 0` equals `hriljacCorrection m A d`. -/
theorem eq_hriljacCorrection_of_add_mulVec_eq_zero {d c : multiplicityOrthogonal m}
    (hc : (d : C → ℝ) + A *ᵥ (c : C → ℝ) = 0) :
    c = hriljacCorrection m A d := by
  apply (hriljacCorrection m A).symm.injective
  apply Subtype.ext
  rw [hriljacCorrection_symm_apply,
    congrArg Subtype.val ((hriljacCorrection m A).symm_apply_apply d)]
  exact neg_eq_iff_add_eq_zero.mpr (add_comm (d : C → ℝ) _ ▸ hc)

/-- Existence and uniqueness of the multiplicity-orthogonal vertical correction solving
`d + A *ᵥ c = 0` for any `d ∈ multiplicityOrthogonal m`. -/
theorem existsUnique_hriljacCorrection (d : multiplicityOrthogonal m) :
    ∃! c : multiplicityOrthogonal m, (d : C → ℝ) + A *ᵥ (c : C → ℝ) = 0 :=
  ⟨hriljacCorrection m A d, add_mulVec_hriljacCorrection m A d,
    fun _ hc ↦ eq_hriljacCorrection_of_add_mulVec_eq_zero m A hc⟩

/-- Hriljac's solvability criterion: a degree vector `d : C → ℝ` admits a vertical correction
`c : C → ℝ` satisfying `d + A *ᵥ c = 0` if and only if `d ∈ multiplicityOrthogonal m`. -/
theorem exists_add_mulVec_eq_zero_iff (d : C → ℝ) :
    (∃ c : C → ℝ, d + A *ᵥ c = 0) ↔ d ∈ multiplicityOrthogonal m := by
  refine ⟨?_, fun hd ↦ ⟨hriljacCorrection m A ⟨d, hd⟩, add_mulVec_hriljacCorrection m A ⟨d, hd⟩⟩⟩
  rintro ⟨c, hc⟩
  rw [eq_neg_of_add_eq_zero_left hc]
  exact Submodule.neg_mem _ (mulVec_mem_multiplicityOrthogonal (A := A) c)

/-- Complete affine solution fiber of `d + A *ᵥ c = 0`: for `d ∈ multiplicityOrthogonal m`, a vector
`c : C → ℝ` satisfies `d + A *ᵥ c = 0` if and only if `c = hriljacCorrection m A d + lam • m` for a
unique scalar `lam : ℝ`. -/
theorem add_mulVec_eq_zero_iff_existsUnique (d : multiplicityOrthogonal m) (c : C → ℝ) :
    (d : C → ℝ) + A *ᵥ c = 0 ↔
      ∃! lam : ℝ, c = (hriljacCorrection m A d : C → ℝ) + lam • m := by
  constructor
  · intro hc
    have hdiff : A *ᵥ (c - (hriljacCorrection m A d : C → ℝ)) = 0 := by
      rw [mulVec_sub, eq_neg_of_add_eq_zero_right hc, mulVec_hriljacCorrection, sub_neg_eq_add,
        neg_add_cancel]
    obtain ⟨lam, hlam⟩ :=
      (IsConnectedFiberMatrix.mulVec_eq_zero_iff (m := m) (A := A) _).mp hdiff
    refine ⟨lam, sub_eq_iff_eq_add'.mp hlam, fun mu hmu ↦ ?_⟩
    have heq : mu • m = lam • m := by
      have h1 := sub_eq_iff_eq_add'.mp hlam
      rw [h1] at hmu
      exact (add_right_inj _).mp hmu.symm
    have hdot : (mu - lam) * (m ⬝ᵥ m) = 0 := by
      have hsub : (mu - lam) • m = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact heq
      simpa [dotProduct_smul] using congrArg (m ⬝ᵥ ·) hsub
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hdot).resolve_right (dotProduct_multiplicity_self_pos m A).ne')
  · rintro ⟨lam, rfl, _⟩
    rw [mulVec_add, mulVec_smul, hMA.mulVec_eq_zero, smul_zero, add_zero,
      add_mulVec_hriljacCorrection]

/-- Existential form of the affine solution fiber of `d + A *ᵥ c = 0`. -/
theorem add_mulVec_eq_zero_iff_exists (d : multiplicityOrthogonal m) (c : C → ℝ) :
    (d : C → ℝ) + A *ᵥ c = 0 ↔
      ∃ lam : ℝ, c = (hriljacCorrection m A d : C → ℝ) + lam • m := by
  rw [add_mulVec_eq_zero_iff_existsUnique]
  refine ⟨fun ⟨lam, hlam, _⟩ ↦ ⟨lam, hlam⟩, fun ⟨lam, hlam⟩ ↦ ?_⟩
  have hc : (d : C → ℝ) + A *ᵥ c = 0 := by
    rw [hlam, mulVec_add, mulVec_smul, hMA.mulVec_eq_zero, smul_zero, add_zero,
      add_mulVec_hriljacCorrection]
  exact (add_mulVec_eq_zero_iff_existsUnique m A d c).mp hc

/-- Hriljac's vertical fiber defect bilinear form `Φ_A` on `multiplicityOrthogonal m`, satisfying
`Φ_A(d₁, d₂) = -(c_{d₁} ⬝ᵥ (A *ᵥ c_{d₂}))`. -/
noncomputable def hriljacDefectForm : LinearMap.BilinForm ℝ (multiplicityOrthogonal m) where
  toFun d₁ :=
    { toFun d₂ := -((hriljacCorrection m A d₁ : C → ℝ) ⬝ᵥ
        (A *ᵥ (hriljacCorrection m A d₂ : C → ℝ)))
      map_add' d₂ d₂' := by
        rw [map_add, Submodule.coe_add, mulVec_add, dotProduct_add, neg_add]
      map_smul' r d₂ := by
        rw [RingHom.id_apply, map_smul, Submodule.coe_smul, mulVec_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, mul_neg] }
  map_add' d₁ d₁' := LinearMap.ext fun d₂ ↦ by
    change -((hriljacCorrection m A (d₁ + d₁') : C → ℝ) ⬝ᵥ
        (A *ᵥ (hriljacCorrection m A d₂ : C → ℝ))) =
      -((hriljacCorrection m A d₁ : C → ℝ) ⬝ᵥ (A *ᵥ (hriljacCorrection m A d₂ : C → ℝ))) +
        -((hriljacCorrection m A d₁' : C → ℝ) ⬝ᵥ (A *ᵥ (hriljacCorrection m A d₂ : C → ℝ)))
    rw [map_add, Submodule.coe_add, add_dotProduct, neg_add]
  map_smul' r d₁ := LinearMap.ext fun d₂ ↦ by
    change -((hriljacCorrection m A (r • d₁) : C → ℝ) ⬝ᵥ
        (A *ᵥ (hriljacCorrection m A d₂ : C → ℝ))) =
      r • -((hriljacCorrection m A d₁ : C → ℝ) ⬝ᵥ (A *ᵥ (hriljacCorrection m A d₂ : C → ℝ)))
    rw [map_smul, Submodule.coe_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_neg]

/-- Definitional formula for `Matrix.hriljacDefectForm` via `Matrix.hriljacCorrection`. -/
theorem hriljacDefectForm_def (d₁ d₂ : multiplicityOrthogonal m) :
    hriljacDefectForm m A d₁ d₂ =
      -((hriljacCorrection m A d₁ : C → ℝ) ⬝ᵥ (A *ᵥ (hriljacCorrection m A d₂ : C → ℝ))) :=
  rfl

/-- For any vertical correction `c₁ : C → ℝ` solving `d₁ + A *ᵥ c₁ = 0`, Hriljac's defect form
equals `c₁ ⬝ᵥ d₂`. -/
theorem hriljacDefectForm_eq_dotProduct_right {d₁ d₂ : multiplicityOrthogonal m}
    {c₁ : C → ℝ} (hc₁ : (d₁ : C → ℝ) + A *ᵥ c₁ = 0) :
    hriljacDefectForm m A d₁ d₂ = c₁ ⬝ᵥ (d₂ : C → ℝ) := by
  obtain ⟨lam₁, rfl⟩ := (add_mulVec_eq_zero_iff_exists m A d₁ c₁).mp hc₁
  rw [hriljacDefectForm_def, mulVec_hriljacCorrection, dotProduct_neg, neg_neg,
    add_dotProduct, smul_dotProduct, smul_eq_mul, mem_multiplicityOrthogonal.mp d₂.2,
    mul_zero, add_zero]

/-- For any vertical corrections `c₁, c₂ : C → ℝ` solving `d₁ + A *ᵥ c₁ = 0` and
`d₂ + A *ᵥ c₂ = 0`, Hriljac's defect form equals `-(c₁ ⬝ᵥ (A *ᵥ c₂))`. -/
theorem hriljacDefectForm_eq_neg_dotProduct_mulVec {d₁ d₂ : multiplicityOrthogonal m}
    {c₁ c₂ : C → ℝ} (hc₁ : (d₁ : C → ℝ) + A *ᵥ c₁ = 0)
    (hc₂ : (d₂ : C → ℝ) + A *ᵥ c₂ = 0) :
    hriljacDefectForm m A d₁ d₂ = -(c₁ ⬝ᵥ (A *ᵥ c₂)) := by
  rw [hriljacDefectForm_eq_dotProduct_right m A hc₁, eq_neg_of_add_eq_zero_right hc₂,
    dotProduct_neg, neg_neg]

/-- For any vertical correction `c₂ : C → ℝ` solving `d₂ + A *ᵥ c₂ = 0`, Hriljac's defect form
equals `d₁ ⬝ᵥ c₂`. -/
theorem hriljacDefectForm_eq_dotProduct_left {d₁ d₂ : multiplicityOrthogonal m}
    {c₂ : C → ℝ} (hc₂ : (d₂ : C → ℝ) + A *ᵥ c₂ = 0) :
    hriljacDefectForm m A d₁ d₂ = (d₁ : C → ℝ) ⬝ᵥ c₂ := by
  have hc₁ := add_mulVec_hriljacCorrection m A d₁
  rw [hriljacDefectForm_eq_neg_dotProduct_mulVec m A hc₁ hc₂, dotProduct_mulVec,
    ← mulVec_transpose, hMA.isSymm.eq, eq_neg_of_add_eq_zero_right hc₁, neg_dotProduct, neg_neg]

/-- Symmetry of Hriljac's vertical defect form (`Φ_A(d₁, d₂) = Φ_A(d₂, d₁)`). -/
theorem hriljacDefectForm_comm (d₁ d₂ : multiplicityOrthogonal m) :
    hriljacDefectForm m A d₁ d₂ = hriljacDefectForm m A d₂ d₁ := by
  rw [hriljacDefectForm_eq_dotProduct_left m A (add_mulVec_hriljacCorrection m A d₂),
    hriljacDefectForm_eq_dotProduct_right m A (add_mulVec_hriljacCorrection m A d₂),
    dotProduct_comm]

/-- Bundled `LinearMap.BilinForm.IsSymm` witness for `hriljacDefectForm m A`. -/
theorem isSymm_hriljacDefectForm : (hriljacDefectForm m A).IsSymm :=
  ⟨hriljacDefectForm_comm m A⟩

/-- Nonnegativity of Hriljac's vertical defect quadratic form on `multiplicityOrthogonal m`. -/
theorem hriljacDefectForm_self_nonneg (d : multiplicityOrthogonal m) :
    0 ≤ hriljacDefectForm m A d d := by
  rw [hriljacDefectForm_def, neg_nonneg]
  exact IsConnectedFiberMatrix.dotProduct_mulVec_nonpos (m := m) (A := A)
    (hriljacCorrection m A d : C → ℝ)

/-- Hriljac's vertical defect quadratic form vanishes at `d` if and only if `d = 0`. -/
@[simp, grind =]
theorem hriljacDefectForm_self_eq_zero_iff (d : multiplicityOrthogonal m) :
    hriljacDefectForm m A d d = 0 ↔ d = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hd ↦ by simp [hd]⟩
  rw [hriljacDefectForm_def, neg_eq_zero,
    IsConnectedFiberMatrix.dotProduct_mulVec_eq_zero_iff (m := m) (A := A)] at h0
  obtain ⟨c, hc⟩ := h0
  have hmem := (hriljacCorrection m A d).2
  rw [mem_multiplicityOrthogonal, hc, dotProduct_smul, smul_eq_mul] at hmem
  have hc0 : c = 0 :=
    (mul_eq_zero.mp hmem).resolve_right (dotProduct_multiplicity_self_pos m A).ne'
  have hcorr : hriljacCorrection m A d = 0 := Subtype.ext (by simp [hc, hc0])
  exact (hriljacCorrection m A).injective (hcorr.trans (map_zero _).symm)

/-- Strict positivity of Hriljac's vertical defect form on nonzero orthogonal degree vectors. -/
theorem hriljacDefectForm_self_pos {d : multiplicityOrthogonal m} (hd : d ≠ 0) :
    0 < hriljacDefectForm m A d d :=
  (hriljacDefectForm_self_nonneg m A d).lt_of_ne'
    (mt (hriljacDefectForm_self_eq_zero_iff m A d).mp hd)

end Hriljac

end Matrix
