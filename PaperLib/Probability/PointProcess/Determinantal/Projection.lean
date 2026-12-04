module

public import PaperLib.Probability.PointProcess.Determinantal.Basic
public import PaperLib.Probability.RandomMatrix.DeterminantalProjection

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite Projection Determinantal Point Processes on Metric Borel Spaces

This module constructs finite `p`-point projection determinantal point processes unconditionally
under standard Lean axioms on arbitrary `SigmaFinite` metric Borel spaces `(E, μ)` with
measurable diagonal (`[MeasurableEq E]`):

- **Projection kernel and tuple density** (`ProbabilityTheory.dppTupleKernel`,
  `ProbabilityTheory.dppTupleDensity`, `ProbabilityTheory.dppTupleMeasure`): orthonormal-expansion
  Hermitian kernel `K(x, y) = ∑ k, φ k x * φ k y` and symmetrized Slater determinant density
  `(p!)⁻¹ (det[φ_j(x_i)])^2` against `μ^⊗p`, shown to be a probability measure
  (`isProbabilityMeasure_dppTupleMeasure`) with almost-everywhere injective tuples
  (`ae_injective_dppTupleMeasure`).
- **Configuration pushforward and correlation identities** (`ProbabilityTheory.dppConfigOfTuple`,
  `ProbabilityTheory.dppConfigMeasure`, `ProbabilityTheory.integral_sum_emb_dppTupleMeasure`,
  `ProbabilityTheory.isDeterminantalPointProcess_dppConfigMeasure`): pushing forward
  `dppTupleMeasure μ φ` to `PointConfig E`, proving almost-sure cardinality `p`
  (`ae_card_dppConfigMeasure_eq`), and establishing the general `n`-point determinantal
  correlation identity `IsDeterminantalPointProcess (dppConfigMeasure μ φ) μ (dppTupleKernel φ)`
  from Andréief's identity, coordinate permutation symmetry, and compactly supported Giry
  measurability.

## Main declarations

- `ProbabilityTheory.dppTupleKernel`, `ProbabilityTheory.dppTupleKernel_def`,
  `ProbabilityTheory.dppTupleKernel_apply`, `ProbabilityTheory.dppTupleKernel_im`,
  `ProbabilityTheory.measurable_dppTupleKernel`,
  `ProbabilityTheory.isHermitianKernel_dppTupleKernel`,
  `ProbabilityTheory.isReproducingKernel_dppTupleKernel`.
- `ProbabilityTheory.dppTupleDensity`, `ProbabilityTheory.dppTupleDensity_def`,
  `ProbabilityTheory.dppTupleDensity_nonneg`, `ProbabilityTheory.measurable_dppTupleDensity`,
  `ProbabilityTheory.dppTupleDensity_comp_perm`.
- `ProbabilityTheory.dppTupleMeasure`, `ProbabilityTheory.dppTupleMeasure_def`,
  `ProbabilityTheory.dppTupleMeasure_apply`, `ProbabilityTheory.integrable_dppTupleDensity`,
  `ProbabilityTheory.integral_dppTupleDensity_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_dppTupleMeasure`,
  `ProbabilityTheory.integral_dppTupleMeasure_eq`,
  `ProbabilityTheory.injective_of_dppTupleDensity_pos`,
  `ProbabilityTheory.ae_injective_dppTupleMeasure`.
- `ProbabilityTheory.dppConfigOfTuple`, `ProbabilityTheory.dppConfigOfTuple_def`,
  `ProbabilityTheory.pts_dppConfigOfTuple`,
  `ProbabilityTheory.toMeasure_dppConfigOfTuple_of_injective`,
  `ProbabilityTheory.measurable_dppConfigOfTuple`, `ProbabilityTheory.dppConfigMeasure`,
  `ProbabilityTheory.dppConfigMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_dppConfigMeasure`,
  `ProbabilityTheory.ae_card_dppConfigMeasure_eq`.
- `ProbabilityTheory.integral_sum_emb_dppTupleMeasure`,
  `ProbabilityTheory.isDeterminantalPointProcess_dppConfigMeasure`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Projection Kernels and Finite Projection DPPs on Metric Borel Spaces -/

section MetricProjectionDPP

variable {E : Type*}

/-- Real orthonormal-expansion projection kernel `K(x, y) = ∑ k, φ k x * φ k y` lifted to `ℂ`. -/
@[expose] def dppTupleKernel {p : ℕ} (φ : Fin p → E → ℝ) (x y : E) : ℂ :=
  ((∑ k : Fin p, φ k x * φ k y : ℝ) : ℂ)

theorem dppTupleKernel_def {p : ℕ} (φ : Fin p → E → ℝ) (x y : E) :
    dppTupleKernel φ x y = ((∑ k : Fin p, φ k x * φ k y : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem dppTupleKernel_apply {p : ℕ} (φ : Fin p → E → ℝ) (x y : E) :
    (dppTupleKernel φ x y).re = ∑ k : Fin p, φ k x * φ k y :=
  rfl

@[simp]
theorem dppTupleKernel_im {p : ℕ} (φ : Fin p → E → ℝ) (x y : E) :
    (dppTupleKernel φ x y).im = 0 :=
  rfl

/-- Joint measurability of `dppTupleKernel φ` when every `φ k` is measurable. -/
theorem measurable_dppTupleKernel [MeasurableSpace E] {p : ℕ} {φ : Fin p → E → ℝ}
    (hφm : ∀ k, Measurable (φ k)) :
    Measurable (Function.uncurry (dppTupleKernel φ)) := by
  refine Complex.measurable_ofReal.comp ?_
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((hφm k).comp measurable_fst).mul ((hφm k).comp measurable_snd)

/-- `dppTupleKernel φ` is Hermitian for every family `φ : Fin p → E → ℝ`. -/
theorem isHermitianKernel_dppTupleKernel {p : ℕ} (φ : Fin p → E → ℝ) :
    IsHermitianKernel (dppTupleKernel φ) := by
  intro x y
  simp [dppTupleKernel_def, mul_comm]

/-- On any measurable space with `L¹`-integrable orthonormal family `φ`, `dppTupleKernel φ` is
reproducing with respect to `μ`. -/
theorem isReproducingKernel_dppTupleKernel [MeasurableSpace E] {μ : Measure E} {p : ℕ}
    {φ : Fin p → E → ℝ} (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    IsReproducingKernel μ (dppTupleKernel φ) := by
  intro x y
  have hfn : (fun z : E ↦ dppTupleKernel φ x z * dppTupleKernel φ z y) =
      fun z ↦ (((∑ i : Fin p, ∑ j : Fin p, (φ i x * φ j y) * (φ i z * φ j z) : ℝ)) : ℂ) := by
    ext z
    simp only [dppTupleKernel_def, ← Complex.ofReal_mul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfn, integral_complex_ofReal]
  congr 1
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (hφ i j).const_mul (φ i x * φ j y)]
  have hsum : (∑ i : Fin p, ∫ a, ∑ j : Fin p, φ i x * φ j y * (φ i a * φ j a) ∂μ) =
      ∑ i : Fin p, ∑ j : Fin p, (φ i x * φ j y) * (if i = j then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hφ i j).const_mul (φ i x * φ j y)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hortho i j]
  rw [hsum]
  simp

/-- Symmetrized Slater determinant density `(p!)⁻¹ (det[φ_j(x_i)])^2` on `Fin p → E`. -/
@[expose] def dppTupleDensity {p : ℕ} (φ : Fin p → E → ℝ) (x : Fin p → E) : ℝ :=
  ((p.factorial : ℕ) : ℝ)⁻¹ * (Matrix.of fun i j : Fin p ↦ φ j (x i)).det ^ 2

theorem dppTupleDensity_def {p : ℕ} (φ : Fin p → E → ℝ) (x : Fin p → E) :
    dppTupleDensity φ x =
      ((p.factorial : ℕ) : ℝ)⁻¹ * (Matrix.of fun i j : Fin p ↦ φ j (x i)).det ^ 2 :=
  rfl

@[simp]
theorem dppTupleDensity_nonneg {p : ℕ} (φ : Fin p → E → ℝ) (x : Fin p → E) :
    0 ≤ dppTupleDensity φ x := by
  rw [dppTupleDensity_def]; positivity

/-- `dppTupleDensity φ` is measurable whenever every `φ j` is measurable. -/
theorem measurable_dppTupleDensity [MeasurableSpace E] {p : ℕ} {φ : Fin p → E → ℝ}
    (hφm : ∀ j, Measurable (φ j)) :
    Measurable (dppTupleDensity φ) := by
  have hdet : Measurable fun x : Fin p → E ↦ (Matrix.of fun i j : Fin p ↦ φ j (x i)).det := by
    simp only [Matrix.det_apply, Matrix.of_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.const_smul ?_ _
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact (hφm i).comp (measurable_pi_apply (X := fun _ : Fin p ↦ E) (σ i))
  exact measurable_const.mul (hdet.pow_const 2)

/-- `dppTupleDensity φ` is symmetric under coordinate permutations. -/
theorem dppTupleDensity_comp_perm {p : ℕ} (φ : Fin p → E → ℝ) (σ : Equiv.Perm (Fin p))
    (x : Fin p → E) :
    dppTupleDensity φ (x ∘ σ) = dppTupleDensity φ x := by
  rw [dppTupleDensity_def, dppTupleDensity_def]
  congr 1
  have hsub : Matrix.of (fun i j : Fin p ↦ φ j (x (σ i))) =
      (Matrix.of fun i j : Fin p ↦ φ j (x i)).submatrix σ id := rfl
  simp only [Function.comp_apply]
  rw [hsub, Matrix.det_permute, mul_pow,
    show ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]

/-- Joint ordered `p`-tuple projection DPP measure on `Fin p → E` against `μ^⊗p`. -/
@[expose] def dppTupleMeasure [MeasurableSpace E] (μ : Measure E) {p : ℕ} (φ : Fin p → E → ℝ) :
    Measure (Fin p → E) :=
  (Measure.pi fun _ : Fin p ↦ μ).withDensity (fun x ↦ ENNReal.ofReal (dppTupleDensity φ x))

theorem dppTupleMeasure_def [MeasurableSpace E] (μ : Measure E) {p : ℕ} (φ : Fin p → E → ℝ) :
    dppTupleMeasure μ φ =
      (Measure.pi fun _ : Fin p ↦ μ).withDensity (fun x ↦ ENNReal.ofReal (dppTupleDensity φ x)) :=
  rfl

@[simp]
theorem dppTupleMeasure_apply [MeasurableSpace E] (μ : Measure E) {p : ℕ} (φ : Fin p → E → ℝ)
    {s : Set (Fin p → E)} (hs : MeasurableSet s) :
    dppTupleMeasure μ φ s =
      ∫⁻ x in s, ENNReal.ofReal (dppTupleDensity φ x) ∂(Measure.pi fun _ : Fin p ↦ μ) :=
  withDensity_apply _ hs

private lemma det_mul_det_eq_perm_sum_gen {p : ℕ} (f g : Fin p → E → ℝ) (x : Fin p → E) :
    (Matrix.of fun i j : Fin p ↦ f j (x i)).det * (Matrix.of fun i j : Fin p ↦ g j (x i)).det =
      ∑ σ : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin p),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ i : Fin p, (f (σ i) (x i) * g (τ i) (x i)) := by
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin p ↦ f j (x i)),
    ← Matrix.det_transpose (Matrix.of fun i j : Fin p ↦ g j (x i)),
    Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul,
        Finset.prod_mul_distrib]; ring

private lemma dppTupleDensity_eq_fun_mul {p : ℕ} (φ : Fin p → E → ℝ) :
    dppTupleDensity φ = fun x : Fin p → E ↦ (p.factorial : ℝ)⁻¹ *
      ((Matrix.of fun i j ↦ φ j (x i)).det * (Matrix.of fun i j ↦ φ j (x i)).det) :=
  funext fun _ ↦ by rw [dppTupleDensity_def, sq]

/-- `dppTupleDensity φ` is `μ^⊗p`-integrable whenever `φ i * φ j ∈ L¹(μ)` for all `i, j`. -/
theorem integrable_dppTupleDensity [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ] {p : ℕ}
    {φ : Fin p → E → ℝ} (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ) :
    Integrable (dppTupleDensity φ) (Measure.pi fun _ : Fin p ↦ μ) := by
  rw [dppTupleDensity_eq_fun_mul]
  exact (integrable_det_mul_det_measure hφ).const_mul _

/-- Total integral of `dppTupleDensity φ` against `μ^⊗p` equals `1` for orthonormal `φ`. -/
theorem integral_dppTupleDensity_eq_one [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {p : ℕ} {φ : Fin p → E → ℝ} (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    ∫ x : Fin p → E, dppTupleDensity φ x ∂(Measure.pi fun _ : Fin p ↦ μ) = 1 := by
  rw [dppTupleDensity_eq_fun_mul, integral_const_mul, andreief_integral_eq_det_measure hφ,
    show (Matrix.of fun i j : Fin p ↦ ∫ t, φ i t * φ j t ∂μ) = 1 by
      ext i j; simp [hortho, Matrix.one_apply], Matrix.det_one]

/-- `dppTupleMeasure μ φ` is a probability measure whenever `φ` is `L¹`-pairing orthonormal. -/
theorem isProbabilityMeasure_dppTupleMeasure [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {p : ℕ} {φ : Fin p → E → ℝ} (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    IsProbabilityMeasure (dppTupleMeasure μ φ) := ⟨by
  rw [dppTupleMeasure_apply μ φ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_dppTupleDensity hφ)
      (Filter.Eventually.of_forall (dppTupleDensity_nonneg φ)),
    integral_dppTupleDensity_eq_one hφ hortho, ENNReal.ofReal_one]⟩

/-- Integration against `dppTupleMeasure μ φ` weights by `dppTupleDensity φ`. -/
theorem integral_dppTupleMeasure_eq [MeasurableSpace E] {μ : Measure E} {p : ℕ}
    {φ : Fin p → E → ℝ}
    (hmeas : AEStronglyMeasurable (dppTupleDensity φ) (Measure.pi fun _ : Fin p ↦ μ))
    (F : (Fin p → E) → ℝ) :
    ∫ x : Fin p → E, F x ∂(dppTupleMeasure μ φ) =
      ∫ x : Fin p → E, F x * dppTupleDensity φ x ∂(Measure.pi fun _ : Fin p ↦ μ) := by
  rw [dppTupleMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hmeas.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (dppTupleDensity_nonneg φ x), smul_eq_mul, mul_comm]

/-- A tuple `x : Fin p → E` with `0 < dppTupleDensity φ x` has pairwise distinct coordinates. -/
theorem injective_of_dppTupleDensity_pos {p : ℕ} {φ : Fin p → E → ℝ} {x : Fin p → E}
    (hx : 0 < dppTupleDensity φ x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have hdet : (Matrix.of fun a b : Fin p ↦ φ b (x a)).det = 0 := by
    refine Matrix.det_zero_of_row_eq hne ?_
    ext b
    simp [hij]
  rw [dppTupleDensity_def, hdet, zero_pow (by decide), mul_zero] at hx
  exact lt_irrefl 0 hx

/-- Under `dppTupleMeasure μ φ`, almost every tuple `x : Fin p → E` is injective whenever each
`φ j` is measurable. -/
theorem ae_injective_dppTupleMeasure [MeasurableSpace E] {μ : Measure E}
    {p : ℕ} {φ : Fin p → E → ℝ} (hφm : ∀ j, Measurable (φ j)) :
    ∀ᵐ x ∂(dppTupleMeasure μ φ), Function.Injective x := by
  let Z : Set (Fin p → E) := {x | dppTupleDensity φ x = 0}
  have hZ : MeasurableSet Z := (measurable_dppTupleDensity hφm) (measurableSet_singleton 0)
  have hZ_null : dppTupleMeasure μ φ Z = 0 := by
    rw [dppTupleMeasure_apply μ φ hZ]
    have hzero : ∫⁻ x in Z, ENNReal.ofReal (dppTupleDensity φ x) ∂(Measure.pi fun _ : Fin p ↦ μ) =
        ∫⁻ _ in Z, (0 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin p ↦ μ) := by
      refine setLIntegral_congr_fun hZ fun x hx ↦ ?_
      simp only [Z, mem_ofPred_eq] at hx
      simp [hx]
    rw [hzero, lintegral_zero]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hZ_null
  by_contra hx0
  have hpos : 0 < dppTupleDensity φ x :=
    lt_of_le_of_ne (dppTupleDensity_nonneg φ x) (Ne.symm hx0)
  exact hx (injective_of_dppTupleDensity_pos hpos)

/-- Maps a `p`-tuple `x : Fin p → E` to its finite point configuration `{x 0, ..., x (p-1)}`. -/
@[expose] def dppConfigOfTuple [Bornology E] {p : ℕ} (x : Fin p → E) : PointConfig E :=
  ⟨Set.range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩

theorem dppConfigOfTuple_def [Bornology E] {p : ℕ} (x : Fin p → E) :
    dppConfigOfTuple x = ⟨Set.range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩ :=
  rfl

@[simp, grind =]
theorem pts_dppConfigOfTuple [Bornology E] {p : ℕ} (x : Fin p → E) :
    (dppConfigOfTuple x).pts = Set.range x :=
  rfl

/-- For an injective tuple `x : Fin p → E`, `(dppConfigOfTuple x).toMeasure` equals the finite sum
of Dirac measures `∑ i : Fin p, Measure.dirac (x i)`. -/
theorem toMeasure_dppConfigOfTuple_of_injective [Bornology E] [MeasurableSpace E]
    {p : ℕ} {x : Fin p → E} (hx : Function.Injective x) :
    (dppConfigOfTuple x).toMeasure = ∑ i : Fin p, Measure.dirac (x i) := by
  ext A hA
  classical
  rw [PointConfig.toMeasure_apply _ hA, pts_dppConfigOfTuple, _root_.sum_apply]
  have hset : Set.range x ∩ A =
      (((Finset.univ.filter (fun i : Fin p ↦ x i ∈ A)).image x : Finset E) : Set E) := by
    ext y
    simp only [mem_inter_iff, mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨a, ha_eq⟩, ha⟩ ↦ ⟨a, ha_eq ▸ ha, ha_eq⟩,
      fun ⟨a, ha, ha_eq⟩ ↦ ⟨⟨a, ha_eq⟩, ha_eq ▸ ha⟩⟩
  rw [hset, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    Finset.card_image_of_injective _ hx, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ hA]
  by_cases hi : x i ∈ A <;> simp [hi]

private lemma card_image_filter_eq_sum_minIndex [DecidableEq E] {p : ℕ} (x : Fin p → E)
    (Λ : Set E) [DecidablePred (· ∈ Λ)] :
    ((Finset.univ.image x).filter (· ∈ Λ)).card =
      ∑ i : Fin p, if x i ∈ Λ ∧ ∀ j : Fin p, j < i → x j ≠ x i then 1 else 0 := by
  classical
  let s : Finset E := (Finset.univ.image x).filter (· ∈ Λ)
  let P : Fin p → Prop := fun i ↦ x i ∈ Λ ∧ ∀ j : Fin p, j < i → x j ≠ x i
  have heq : Finset.univ.filter P =
      s.biUnion (fun y ↦ Finset.univ.filter (fun i : Fin p ↦ x i = y ∧ P i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, s]
    constructor
    · intro hi
      exact ⟨x i, ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), hi.1⟩, rfl, hi⟩
    · rintro ⟨y, _, rfl, hi⟩; exact hi
  rw [← Finset.card_filter P Finset.univ, heq, Finset.card_biUnion]
  · have hsum1 : (∑ y ∈ s, (Finset.univ.filter (fun i : Fin p ↦ x i = y ∧ P i)).card) =
        ∑ _y ∈ s, 1 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨hy_img, hyΛ⟩ := Finset.mem_filter.mp hy
      let T : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ x i = y)
      have hT : T.Nonempty := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy_img
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i₀ : Fin p := T.min' hT
      have hi₀_mem : i₀ ∈ T := Finset.min'_mem T hT
      have hi₀_eq : x i₀ = y := (Finset.mem_filter.mp hi₀_mem).2
      have hfilt_eq : Finset.univ.filter (fun i : Fin p ↦ x i = y ∧ P i) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hiy, _, hmin⟩
          have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy⟩
          have hle : i₀ ≤ i := Finset.min'_le T i hiT
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rfl
          · exact False.elim (hmin i₀ hlt (hi₀_eq.trans hiy.symm))
        · rintro rfl
          refine ⟨hi₀_eq, hi₀_eq ▸ hyΛ, fun j hj hji ↦ ?_⟩
          have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.trans hi₀_eq⟩
          exact absurd (Finset.min'_le T j hjT) (not_le_of_gt hj)
      rw [hfilt_eq, Finset.card_singleton]
    rw [hsum1, Finset.sum_const, smul_eq_mul, mul_one]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 : x i = y₁ := (Finset.mem_filter.mp hi₁).2.1
    have h2 : x i = y₂ := (Finset.mem_filter.mp hi₂).2.1
    exact hne (h1.symm.trans h2)

/-- `dppConfigOfTuple` is measurable on any bornological measurable space with measurable
diagonal `[MeasurableEq E]`. -/
theorem measurable_dppConfigOfTuple [Bornology E] [MeasurableSpace E] [MeasurableEq E] (p : ℕ) :
    Measurable (dppConfigOfTuple : (Fin p → E) → PointConfig E) := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ _ hΛm
  have heq : (fun x : Fin p → E ↦ ((dppConfigOfTuple x).pts ∩ Λ).ncard) =
      fun x ↦ ∑ i : Fin p, if x i ∈ Λ ∧ ∀ j : Fin p, j < i → x j ≠ x i then 1 else 0 := by
    ext x
    have hset : (dppConfigOfTuple x).pts ∩ Λ =
        (((Finset.univ.image x).filter (· ∈ Λ) : Finset E) : Set E) := by
      ext y; simp [pts_dppConfigOfTuple]
    rw [hset, ncard_coe_finset, card_image_filter_eq_sum_minIndex]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have h1 : MeasurableSet {x : Fin p → E | x i ∈ Λ} := measurable_pi_apply i hΛm
  have h2 : MeasurableSet {x : Fin p → E | ∀ j : Fin p, j < i → x j ≠ x i} := by
    have hset : {x : Fin p → E | ∀ j : Fin p, j < i → x j ≠ x i} =
        ⋂ (j : Fin p) (_ : j < i), {x : Fin p → E | x j ≠ x i} := by
      ext x; simp
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).compl
  exact h1.inter h2

/-- Projection DPP law on `PointConfig E` obtained by pushing forward `dppTupleMeasure μ φ`
along `dppConfigOfTuple`. -/
@[expose] def dppConfigMeasure [Bornology E] [MeasurableSpace E] (μ : Measure E) {p : ℕ}
    (φ : Fin p → E → ℝ) : Measure (PointConfig E) :=
  (dppTupleMeasure μ φ).map dppConfigOfTuple

theorem dppConfigMeasure_def [Bornology E] [MeasurableSpace E] (μ : Measure E) {p : ℕ}
    (φ : Fin p → E → ℝ) :
    dppConfigMeasure μ φ = (dppTupleMeasure μ φ).map dppConfigOfTuple :=
  rfl

/-- `dppConfigMeasure μ φ` is a probability measure whenever `[MeasurableEq E]`, `φ` is measurable,
`L¹`-integrable, and orthonormal. -/
theorem isProbabilityMeasure_dppConfigMeasure [Bornology E] [MeasurableSpace E] [MeasurableEq E]
    {μ : Measure E} [SigmaFinite μ] {p : ℕ} {φ : Fin p → E → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    IsProbabilityMeasure (dppConfigMeasure μ φ) := by
  have : IsProbabilityMeasure (dppTupleMeasure μ φ) :=
    isProbabilityMeasure_dppTupleMeasure hφ hortho
  exact ⟨by
    rw [dppConfigMeasure_def, Measure.map_apply (measurable_dppConfigOfTuple p) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- Almost every configuration drawn from `dppConfigMeasure μ φ` has cardinality exactly `p`. -/
theorem ae_card_dppConfigMeasure_eq [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableEq E] {μ : Measure E} {p : ℕ} {φ : Fin p → E → ℝ}
    (hφm : ∀ j, Measurable (φ j)) :
    ∀ᵐ ω ∂(dppConfigMeasure μ φ), ∃ s : Finset E, ω.pts = (s : Set E) ∧ s.card = p := by
  classical
  let S : Set (PointConfig E) :=
    {ω : PointConfig E | ∃ s : Finset E, ω.pts = (s : Set E) ∧ s.card = p}
  have hS_eq : S = (fun ω : PointConfig E ↦ (ω.pts ∩ univ).encard) ⁻¹' {(p : ℕ∞)} := by
    ext ω
    simp only [S, mem_ofPred_eq, mem_preimage, inter_univ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [hs, encard_coe_eq_coe_finsetCard]
      rfl
    · intro hcard
      have hcard' : ω.pts.encard = (p : ℕ∞) := by simpa using hcard
      have hfin : ω.pts.Finite := by
        rw [← encard_lt_top_iff, hcard']; exact ENat.natCast_lt_top p
      refine ⟨hfin.toFinset, hfin.coe_toFinset.symm, ?_⟩
      have hc : ((hfin.toFinset : Set E).encard) = p := by rwa [hfin.coe_toFinset]
      rw [encard_coe_eq_coe_finsetCard] at hc
      exact Nat.cast_injective hc
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact (measurable_encard_inter_pointConfig MeasurableSet.univ) (measurableSet_singleton _)
  rw [dppConfigMeasure_def, ae_map_iff (measurable_dppConfigOfTuple p).aemeasurable hS_meas]
  filter_upwards [ae_injective_dppTupleMeasure hφm] with x hx
  refine ⟨Finset.univ.image x, by simp [pts_dppConfigOfTuple], ?_⟩
  rw [Finset.card_image_of_injective _ hx, Finset.card_fin]

/-! #### General-space `r`-point correlation identity for `dppTupleMeasure` -/

private lemma exists_perm_comp_castLE_gen {p n : ℕ} (hn : n ≤ p) (ι : Fin n ↪ Fin p) :
    ∃ σ : Equiv.Perm (Fin p), ∀ a : Fin n, σ (Fin.castLE hn a) = ι a := by
  let S : Finset (Fin p) := Finset.univ.map (Fin.castLEEmb hn)
  let T : Finset (Fin p) := Finset.univ.map ι
  have hcard : Sᶜ.card = Tᶜ.card := by simp [S, T, Finset.card_compl]
  let eCompl : {x : Fin p // x ∈ Sᶜ} ≃ {x : Fin p // x ∈ Tᶜ} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard)
  have hS_iff : ∀ x : Fin p, x ∈ S ↔ x.val < n := fun x ↦ by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
  let toFun : Fin p → Fin p := fun x ↦
    if hx : x.val < n then ι ⟨x.val, hx⟩
    else (eCompl ⟨x, by rw [Finset.mem_compl, hS_iff]; exact hx⟩).1
  have hinj : Function.Injective toFun := by
    intro x y hxy
    dsimp only [toFun] at hxy
    split_ifs at hxy with hx hy hy
    · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (ι.injective hxy))
    · exfalso
      have hmem : ι ⟨x.val, hx⟩ ∈ T := Finset.mem_map.mpr ⟨⟨x.val, hx⟩, Finset.mem_univ _, rfl⟩
      have hnot : (eCompl ⟨y, by rw [Finset.mem_compl, hS_iff]; exact hy⟩).1 ∈ Tᶜ :=
        (eCompl ⟨y, by rw [Finset.mem_compl, hS_iff]; exact hy⟩).2
      exact (Finset.mem_compl.mp hnot) (hxy ▸ hmem)
    · exfalso
      have hmem : ι ⟨y.val, hy⟩ ∈ T := Finset.mem_map.mpr ⟨⟨y.val, hy⟩, Finset.mem_univ _, rfl⟩
      have hnot : (eCompl ⟨x, by rw [Finset.mem_compl, hS_iff]; exact hx⟩).1 ∈ Tᶜ :=
        (eCompl ⟨x, by rw [Finset.mem_compl, hS_iff]; exact hx⟩).2
      exact (Finset.mem_compl.mp hnot) (hxy.symm ▸ hmem)
    · exact congrArg Subtype.val (eCompl.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), fun a ↦ ?_⟩
  simp [toFun, a.isLt]

private lemma card_perm_restrict_eq_gen {p n : ℕ} (hn : n ≤ p) (j : Fin n ↪ Fin p) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦
      ∀ a : Fin n, σ (Fin.castLE hn a) = j a).card = (p - n).factorial := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_comp_castLE_gen hn j
  let S : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ n ≤ i.val
  have hS_card : S.card = p - n := by
    have hbij : S.card = (Finset.Ico n p).card :=
      Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  let F := Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦
    ∀ a : Fin n, σ (Fin.castLE hn a) = j a
  have hF_eq : F.card = Fintype.card (Equiv.Perm {i : Fin p // i ∈ S}) := by
    refine Finset.card_bij
      (fun σ hσ ↦ {
        toFun := fun x ↦ ⟨(σ₀.symm * σ) x.1, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hlt; push Not at hlt
          have hmem : ∀ a : Fin n, σ (Fin.castLE hn a) = j a := (Finset.mem_filter.mp hσ).2
          set y : Fin p := (σ₀.symm * σ) x.1
          have hy : σ₀ y = σ x.1 := by simp [y]
          have hy' : σ₀ (Fin.castLE hn ⟨y.val, hlt⟩) = σ (Fin.castLE hn ⟨y.val, hlt⟩) := by
            rw [hσ₀, hmem]
          have hx_eq : x.1 = Fin.castLE hn ⟨y.val, hlt⟩ := σ.injective (hy.symm.trans hy')
          have hxS : n ≤ x.1.val := (Finset.mem_filter.mp x.2).2
          rw [hx_eq] at hxS; exact not_le_of_gt hlt hxS⟩
        invFun := fun x ↦ ⟨(σ.symm * σ₀) x.1, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hlt; push Not at hlt
          have hmem : ∀ a : Fin n, σ (Fin.castLE hn a) = j a := (Finset.mem_filter.mp hσ).2
          set y : Fin p := (σ.symm * σ₀) x.1
          have hy : σ y = σ₀ x.1 := by simp [y]
          have hy' : σ (Fin.castLE hn ⟨y.val, hlt⟩) = σ₀ (Fin.castLE hn ⟨y.val, hlt⟩) := by
            rw [hmem, hσ₀]
          have hx_eq : x.1 = Fin.castLE hn ⟨y.val, hlt⟩ := σ₀.injective (hy.symm.trans hy')
          have hxS : n ≤ x.1.val := (Finset.mem_filter.mp x.2).2
          rw [hx_eq] at hxS; exact not_le_of_gt hlt hxS⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) })
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ hσ₁ σ₂ hσ₂ hEq ↦ Equiv.ext fun i ↦ by
        by_cases hi : i.val < n
        · have h1 : σ₁ (Fin.castLE hn ⟨i.val, hi⟩) = j ⟨i.val, hi⟩ :=
            (Finset.mem_filter.mp hσ₁).2 ⟨i.val, hi⟩
          have h2 : σ₂ (Fin.castLE hn ⟨i.val, hi⟩) = j ⟨i.val, hi⟩ :=
            (Finset.mem_filter.mp hσ₂).2 ⟨i.val, hi⟩
          have hcast : Fin.castLE hn ⟨i.val, hi⟩ = i := Fin.ext rfl
          rw [hcast] at h1 h2; exact h1.trans h2.symm
        · have hiS : i ∈ S := by simp [S, not_lt.mp hi]
          exact σ₀.symm.injective
            (congrArg (fun e : Equiv.Perm {i : Fin p // i ∈ S} ↦ (e ⟨i, hiS⟩).1) hEq))
      (fun τ _ ↦ by
        let μ : Equiv.Perm (Fin p) :=
          { toFun := fun i ↦ if hi : i ∈ S then (τ ⟨i, hi⟩).1 else i
            invFun := fun i ↦ if hi : i ∈ S then (τ.symm ⟨i, hi⟩).1 else i
            left_inv := fun i ↦ by
              by_cases hi : i ∈ S
              · simp [hi, (τ ⟨i, hi⟩).2]
              · simp [hi]
            right_inv := fun i ↦ by
              by_cases hi : i ∈ S
              · simp [hi, (τ.symm ⟨i, hi⟩).2]
              · simp [hi] }
        refine ⟨σ₀ * μ, ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          intro a
          have haS : Fin.castLE hn a ∉ S := by simp [S, a.isLt]
          simp [μ, haS, hσ₀]
        · ext ⟨i, hi⟩; simp [μ])
  rw [hF_eq, Fintype.card_perm, Fintype.card_coe, hS_card]

private lemma extend_perm_castLE_gen {p n : ℕ} (hn : n ≤ p) (π : Equiv.Perm (Fin n)) :
    ∃ πP : Equiv.Perm (Fin p),
      (∀ a : Fin n, πP (Fin.castLE hn a) = Fin.castLE hn (π a)) ∧
      (∀ i : Fin p, n ≤ i.val → πP i = i) ∧
      Equiv.Perm.sign πP = Equiv.Perm.sign π := by
  classical
  let S : Set (Fin p) := {i | i.val < n}
  let e : Fin n ≃ {i : Fin p // i ∈ S} :=
    { toFun := fun a ↦ ⟨Fin.castLE hn a, a.isLt⟩
      invFun := fun x ↦ ⟨x.1.val, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let πP : Equiv.Perm (Fin p) := Equiv.Perm.ofSubtype (e.permCongr π)
  refine ⟨πP, fun a ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · change Equiv.Perm.ofSubtype (e.permCongr π) (e a).1 = (e (π a)).1
    rw [Equiv.Perm.ofSubtype_apply_coe]; simp [e]
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_lt.mpr hi)
  · rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

private lemma sign_mul_sign_self_gen {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma det_dppTupleKernel_re_eq_sum_emb {p n : ℕ} (φ : Fin p → E → ℝ) (y : Fin n → E) :
    (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det =
      ∑ j : Fin n ↪ Fin p, ∑ π : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a) := by
  classical
  let M : (Fin n → Fin p) → Matrix (Fin n) (Fin n) ℝ :=
    fun j ↦ Matrix.of fun a b ↦ φ (j a) (y a) * φ (j b) (y a)
  have hexp : (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det =
      ∑ j : Fin n → Fin p, ∑ π : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a) := by
    rw [Matrix.det_apply]
    simp only [dppTupleKernel_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    have hstep (π : Equiv.Perm (Fin n)) :
        ((Equiv.Perm.sign (Equiv.inv (Equiv.Perm (Fin n)) π) : ℤ) : ℝ) *
            ∏ a : Fin n, ∑ k : Fin p,
              φ k (y ((Equiv.inv (Equiv.Perm (Fin n)) π) a)) * φ k (y a) =
          ∑ j : Fin n → Fin p, ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a) := by
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hperm : ∏ a : Fin n, φ (j a) (y (π⁻¹ a)) = ∏ a : Fin n, φ (j (π a)) (y a) :=
        Fintype.prod_equiv π⁻¹ _ _ fun a ↦ by simp
      rw [Finset.prod_mul_distrib, hperm, mul_comm, ← Finset.prod_mul_distrib]
    simp_rw [hstep]
    rw [Finset.sum_comm]
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n → Fin p ↦ Function.Injective j),
    Finset.sum_eq_zero (s := Finset.univ.filter (fun j : Fin n → Fin p ↦ ¬ Function.Injective j))
      fun j hj ↦ by
        have hni := (Finset.mem_filter.mp hj).2; unfold Function.Injective at hni; push Not at hni
        obtain ⟨b₁, b₂, heq, hne⟩ := hni
        have hdet0 : (M j).det = 0 := by
          refine Matrix.det_zero_of_column_eq hne (fun a ↦ ?_)
          simp [M, heq]
        have hsum_eq : (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a)) = (M j).det := by
          rw [← Matrix.det_transpose, Matrix.det_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, M, Matrix.of_apply]
        rw [hsum_eq, hdet0], add_zero]
  exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
    (fun j _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.injective⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma integrable_emb_g_mul_dppTupleDensity [MeasurableSpace E] {μ : Measure E}
    [SigmaFinite μ] {p n : ℕ} {φ : Fin p → E → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ) {g : (Fin n → E) → ℝ}
    (hgm : Measurable g) (hgb : ∃ C, ∀ y, |g y| ≤ C) (e : Fin n ↪ Fin p) :
    Integrable (fun x : Fin p → E ↦ g (fun k ↦ x (e k)) * dppTupleDensity φ x)
      (Measure.pi fun _ : Fin p ↦ μ) := by
  obtain ⟨C, hC⟩ := hgb
  have hmg : Measurable fun x : Fin p → E ↦ g (fun k ↦ x (e k)) :=
    hgm.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k))
  exact (integrable_dppTupleDensity hφ).bdd_mul hmg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC _)

/-- **General-space `n`-point correlation identity for `dppTupleMeasure`**: for any bounded
measurable test function `g : (Fin n → E) → ℝ` on a `SigmaFinite` space `E`, integrating
`∑ e : Fin n ↪ Fin p, g (x ∘ e)` against `dppTupleMeasure μ φ` equals
`∫ y, g y * det[K(y_a, y_b)] ∂μ^⊗n`. -/
theorem integral_sum_emb_dppTupleMeasure [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {p n : ℕ} {φ : Fin p → E → ℝ} (hφm : ∀ j, Measurable (φ j))
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {g : (Fin n → E) → ℝ} (hgm : Measurable g) (hgb : ∃ C, ∀ y, |g y| ≤ C) :
    ∫ x : Fin p → E, (∑ e : Fin n ↪ Fin p, g (fun k ↦ x (e k))) ∂(dppTupleMeasure μ φ) =
      ∫ y : Fin n → E, g y * (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  classical
  rw [integral_dppTupleMeasure_eq (measurable_dppTupleDensity hφm).aestronglyMeasurable]
  by_cases hn : n ≤ p
  · obtain ⟨C, hC⟩ := hgb
    rw [show (fun x : Fin p → E ↦ (∑ e : Fin n ↪ Fin p, g (fun k ↦ x (e k))) *
          dppTupleDensity φ x) = fun x ↦ ∑ e : Fin n ↪ Fin p,
            g (fun k ↦ x (e k)) * dppTupleDensity φ x from funext fun _ ↦ Finset.sum_mul _ _ _,
      integral_finsetSum Finset.univ
        fun e _ ↦ integrable_emb_g_mul_dppTupleDensity hφ hgm ⟨C, hC⟩ e]
    have heq_emb (e : Fin n ↪ Fin p) :
        ∫ x : Fin p → E, g (fun k ↦ x (e k)) * dppTupleDensity φ x ∂(Measure.pi fun _ : Fin p ↦ μ) =
          ∫ x : Fin p → E, g (fun k ↦ x (Fin.castLE hn k)) * dppTupleDensity φ x
            ∂(Measure.pi fun _ : Fin p ↦ μ) := by
      obtain ⟨σ, hσ⟩ := exists_perm_comp_castLE_gen hn e
      rw [← (measurePreserving_piCongrLeft (fun _ : Fin p ↦ μ) σ).integral_comp']
      refine congrArg _ (funext fun x ↦ ?_)
      have hxcomp : (MeasurableEquiv.piCongrLeft (fun _ : Fin p ↦ E) σ x) = x ∘ σ.symm :=
        funext fun i ↦ by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      rw [hxcomp, dppTupleDensity_comp_perm]
      congr 1
      refine congrArg g (funext fun k ↦ ?_)
      rw [Function.comp_apply, ← hσ k, Equiv.symm_apply_apply]
    simp_rw [heq_emb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_fin]
    let e₀ : Fin n ⊕ Fin (p - n) ≃ Fin p := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
    have he₀_inl (a : Fin n) : e₀ (Sum.inl a) = Fin.castLE hn a := Fin.ext rfl
    let Ψ : ((Fin n → E) × (Fin (p - n) → E)) ≃ᵐ (Fin p → E) :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (p - n) ↦ E)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin p ↦ E) e₀)
    have hΨ_mp : MeasurePreserving Ψ
        ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin (p - n) ↦ μ))
        (Measure.pi fun _ : Fin p ↦ μ) :=
      (measurePreserving_piCongrLeft (fun _ : Fin p ↦ μ) e₀).comp
        (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin (p - n) ↦ μ))
    have hΨ_inl (y : Fin n → E) (z : Fin (p - n) → E) (a : Fin n) :
        Ψ (y, z) (Fin.castLE hn a) = y a := by
      simp only [Ψ, MeasurableEquiv.coe_trans, Function.comp_apply, ← he₀_inl a,
        MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply_apply]
      rfl
    have hΨ_inr (y : Fin n → E) (z : Fin (p - n) → E) (b : Fin (p - n)) :
        Ψ (y, z) (e₀ (Sum.inr b)) = z b := by
      simp only [Ψ, MeasurableEquiv.coe_trans, Function.comp_apply,
        MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply_apply]
      rfl
    have hexp_split (x : Fin p → E) :
        g (fun k ↦ x (Fin.castLE hn k)) * dppTupleDensity φ x =
          (p.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin p),
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
              (g (fun k ↦ x (Fin.castLE hn k)) * ∏ i : Fin p, (φ (σ i) (x i) * φ (τ i) (x i))) := by
      rw [dppTupleDensity_eq_fun_mul, ← mul_assoc, mul_comm (g _), mul_assoc,
        det_mul_det_eq_perm_sum_gen]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_term (σ τ : Equiv.Perm (Fin p)) :
        Integrable (fun x : Fin p → E ↦
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
            (g (fun k ↦ x (Fin.castLE hn k)) * ∏ i : Fin p, (φ (σ i) (x i) * φ (τ i) (x i))))
          (Measure.pi fun _ : Fin p ↦ μ) := by
      refine Integrable.const_mul ?_ _
      have hg_meas : Measurable fun x : Fin p → E ↦ g (fun k ↦ x (Fin.castLE hn k)) :=
        hgm.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Fin.castLE hn k))
      exact (Integrable.fintype_prod (μ := fun _ : Fin p ↦ μ) fun i ↦ hφ (σ i) (τ i)).bdd_mul
        hg_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC _)
    rw [show (fun x : Fin p → E ↦ g (fun k ↦ x (Fin.castLE hn k)) * dppTupleDensity φ x) = _
          from funext hexp_split,
      integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦
        integrable_finsetSum Finset.univ fun τ _ ↦ hint_term σ τ]
    have hσ_term (σ : Equiv.Perm (Fin p)) :
        (∫ x : Fin p → E, (∑ τ : Equiv.Perm (Fin p),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
            (g (fun k ↦ x (Fin.castLE hn k)) * ∏ i : Fin p, (φ (σ i) (x i) * φ (τ i) (x i))))
          ∂(Measure.pi fun _ : Fin p ↦ μ)) =
          ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∫ y : Fin n → E, g y * ∏ a : Fin n, φ (σ (Fin.castLE hn a)) (y a) *
              φ (σ (Fin.castLE hn (π a))) (y a) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      rw [integral_finsetSum Finset.univ fun τ _ ↦ hint_term σ τ]
      have hτ_eval (τ : Equiv.Perm (Fin p)) :
          (∫ x : Fin p → E, (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
              (g (fun k ↦ x (Fin.castLE hn k)) * ∏ i : Fin p, (φ (σ i) (x i) * φ (τ i) (x i)))
            ∂(Measure.pi fun _ : Fin p ↦ μ)) =
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
              ((∫ y : Fin n → E, g y * ∏ a : Fin n, φ (σ (Fin.castLE hn a)) (y a) *
                  φ (τ (Fin.castLE hn a)) (y a) ∂(Measure.pi fun _ : Fin n ↦ μ)) *
                ∏ b : Fin (p - n),
                  ∫ t, φ (σ (e₀ (Sum.inr b))) t * φ (τ (e₀ (Sum.inr b))) t ∂μ) := by
        rw [integral_const_mul, ← hΨ_mp.integral_comp']
        congr 1
        let F₁ : (Fin n → E) → ℝ := fun y ↦
          g y * ∏ a : Fin n, φ (σ (Fin.castLE hn a)) (y a) * φ (τ (Fin.castLE hn a)) (y a)
        let F₂ : (Fin (p - n) → E) → ℝ := fun z ↦
          ∏ b : Fin (p - n), φ (σ (e₀ (Sum.inr b))) (z b) * φ (τ (e₀ (Sum.inr b))) (z b)
        have hfn : (fun q : (Fin n → E) × (Fin (p - n) → E) ↦
            g (fun k ↦ Ψ q (Fin.castLE hn k)) *
              ∏ i : Fin p, φ (σ i) (Ψ q i) * φ (τ i) (Ψ q i)) =
            fun q ↦ F₁ q.1 * F₂ q.2 := by
          ext ⟨y, z⟩
          simp only [F₁, F₂, hΨ_inl]
          rw [mul_assoc]
          congr 1
          rw [← Fintype.prod_equiv e₀
            (fun s ↦ φ (σ (e₀ s)) (Ψ (y, z) (e₀ s)) * φ (τ (e₀ s)) (Ψ (y, z) (e₀ s)))
            (fun i ↦ φ (σ i) (Ψ (y, z) i) * φ (τ i) (Ψ (y, z) i)) (fun _ ↦ rfl),
            Fintype.prod_sum_type]
          congr 1
          · exact Finset.prod_congr rfl fun a _ ↦ by rw [he₀_inl, hΨ_inl]
          · exact Finset.prod_congr rfl fun b _ ↦ by rw [hΨ_inr]
        rw [hfn, MeasureTheory.integral_prod_mul]
        congr 1
        dsimp only [F₂]
        exact integral_fintype_prod_eq_prod (μ := fun _ : Fin (p - n) ↦ μ)
          (fun b z ↦ φ (σ (e₀ (Sum.inr b))) z * φ (τ (e₀ (Sum.inr b))) z)
      simp_rw [hτ_eval]
      let Q : Equiv.Perm (Fin p) → Prop :=
        fun τ ↦ ∀ b : Fin (p - n), σ (e₀ (Sum.inr b)) = τ (e₀ (Sum.inr b))
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Q,
        Finset.sum_eq_zero (s := Finset.univ.filter (fun τ ↦ ¬ Q τ)) fun τ hτ ↦ by
          have hne := (Finset.mem_filter.mp hτ).2; simp only [Q, not_forall] at hne
          obtain ⟨b, hneq⟩ := hne
          have hzero : (∏ b' : Fin (p - n),
              ∫ t, φ (σ (e₀ (Sum.inr b'))) t * φ (τ (e₀ (Sum.inr b'))) t ∂μ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hortho, hneq])
          rw [hzero, mul_zero, mul_zero],
        add_zero]
      choose extPerm hext_lt hext_ge hext_sign using fun π : Equiv.Perm (Fin n) ↦
        extend_perm_castLE_gen hn π
      have hge_iff (τ : Equiv.Perm (Fin p)) :
          Q τ ↔ ∀ i : Fin p, n ≤ i.val → σ i = τ i := by
        refine ⟨fun hb i hi ↦ ?_, fun hi b ↦ hi _ ?_⟩
        · have hs : ∃ b : Fin (p - n), e₀ (Sum.inr b) = i := by
            cases hsi : e₀.symm i with
            | inl a =>
              exfalso
              have heqi : i = Fin.castLE hn a := by
                have := congrArg e₀ hsi
                simpa [he₀_inl] using this
              have hlt : i.val < n := heqi ▸ a.isLt
              omega
            | inr b => exact ⟨b, by rw [← hsi, Equiv.apply_symm_apply]⟩
          obtain ⟨b, rfl⟩ := hs
          exact hb b
        · have hne : ∀ a : Fin n, e₀ (Sum.inr b) ≠ Fin.castLE hn a := fun a h ↦ by
            have := congrArg e₀.symm h
            rw [Equiv.symm_apply_apply, ← he₀_inl a, Equiv.symm_apply_apply] at this
            cases this
          by_contra hlt
          exact hne ⟨(e₀ (Sum.inr b)).val, not_le.mp hlt⟩ (Fin.ext rfl)
      refine (Finset.sum_bij (fun (π : Equiv.Perm (Fin n)) _ ↦ σ * extPerm π)
        (fun π _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ by
          have hge : n ≤ (e₀ (Sum.inr b)).val := by
            by_contra hlt
            have h := congrArg e₀.symm
              (show e₀ (Sum.inr b) = Fin.castLE hn ⟨_, not_le.mp hlt⟩ from Fin.ext rfl)
            rw [Equiv.symm_apply_apply, ← he₀_inl, Equiv.symm_apply_apply] at h
            cases h
          simp [hext_ge π _ hge]⟩)
        (fun _ _ _ _ hEq ↦ Equiv.ext fun a ↦ Fin.ext <| by
          simpa [hext_lt] using congrArg (fun e : Equiv.Perm (Fin p) ↦ (e (Fin.castLE hn a)).val)
            (mul_left_cancel hEq))
        (fun τ hτ ↦ by
          have hfix : ∀ i : Fin p, n ≤ i.val → σ i = τ i :=
            (hge_iff τ).mp (Finset.mem_filter.mp hτ).2
          have hlt : ∀ a : Fin n, ((σ.symm * τ) (Fin.castLE hn a)).val < n := fun a ↦ by
            by_contra hge; push Not at hge
            have h1 := hfix ((σ.symm * τ) (Fin.castLE hn a)) hge
            simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h1
            exact not_le_of_gt a.isLt (congrArg Fin.val (τ.injective h1) ▸ hge)
          let f : Fin n → Fin n := fun a ↦ ⟨((σ.symm * τ) (Fin.castLE hn a)).val, hlt a⟩
          let π : Equiv.Perm (Fin n) := Equiv.ofBijective f <|
            Finite.injective_iff_bijective.mp fun a b h ↦ Fin.ext <|
              congrArg (Fin.val : Fin p → ℕ)
                ((σ.symm * τ).injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
          refine ⟨π, Finset.mem_univ _, Equiv.ext fun i ↦ ?_⟩
          by_cases hi : i.val < n
          · have hcast : Fin.castLE hn ⟨i.val, hi⟩ = i := Fin.ext rfl
            have ha := hext_lt π ⟨i.val, hi⟩; rw [hcast] at ha
            rw [Equiv.Perm.mul_apply, ha,
              show Fin.castLE hn (π ⟨i.val, hi⟩) = (σ.symm * τ) i from
                Fin.ext (by simp [π, f, hcast])]
            simp
          · simp [hext_ge π i (not_lt.mp hi), hfix i (not_lt.mp hi)])
        (fun π _ ↦ by
          have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ((Equiv.Perm.sign (σ * extPerm π) : ℤ) : ℝ) = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
            rw [map_mul, hext_sign π, Units.val_mul, Int.cast_mul, ← mul_assoc,
              sign_mul_sign_self_gen σ, one_mul]
          have hge_prod : ∏ b : Fin (p - n),
              ∫ t, φ (σ (e₀ (Sum.inr b))) t * φ ((σ * extPerm π) (e₀ (Sum.inr b))) t ∂μ = 1 := by
            refine Finset.prod_eq_one fun b _ ↦ ?_
            have hge : n ≤ (e₀ (Sum.inr b)).val := by
              by_contra hlt
              have h := congrArg e₀.symm
                (show e₀ (Sum.inr b) = Fin.castLE hn ⟨_, not_le.mp hlt⟩ from Fin.ext rfl)
              rw [Equiv.symm_apply_apply, ← he₀_inl, Equiv.symm_apply_apply] at h
              cases h
            simp [hext_ge π _ hge, hortho]
          rw [hsign, hge_prod, mul_one]
          refine congrArg _ (integral_congr_ae (ae_of_all _ fun y ↦ congrArg (g y * ·) ?_))
          exact Finset.prod_congr rfl fun a _ ↦ by
            simp [Equiv.Perm.mul_apply, hext_lt])).symm
    simp_rw [hσ_term]
    rw [Finset.sum_comm]
    have hgroup : ∀ π : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∫ y : Fin n → E, g y * ∏ a : Fin n, φ (σ (Fin.castLE hn a)) (y a) *
              φ (σ (Fin.castLE hn (π a))) (y a) ∂(Measure.pi fun _ : Fin n ↦ μ) =
          ((p - n).factorial : ℝ) * ∑ j : Fin n ↪ Fin p, ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∫ y : Fin n → E, g y * ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a)
              ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      intro π
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun σ : Equiv.Perm (Fin p) ↦ (Fin.castLEEmb hn).trans σ.toEmbedding)
        (f := fun σ : Equiv.Perm (Fin p) ↦ ((Equiv.Perm.sign π : ℤ) : ℝ) *
          ∫ y : Fin n → E, g y * ∏ a : Fin n, φ (σ (Fin.castLE hn a)) (y a) *
            φ (σ (Fin.castLE hn (π a))) (y a) ∂(Measure.pi fun _ : Fin n ↦ μ))
        (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦
            (Fin.castLEEmb hn).trans σ.toEmbedding = j) =
          Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦
            ∀ a : Fin n, σ (Fin.castLE hn a) = j a) := by
        ext σ; simp [Function.Embedding.ext_iff]
      have hterm_eq : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦
            ∀ a : Fin n, σ (Fin.castLE hn a) = j a),
          ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∫ y : Fin n → E, g y * ∏ a : Fin n, φ (σ (Fin.castLE hn a)) (y a) *
              φ (σ (Fin.castLE hn (π a))) (y a) ∂(Measure.pi fun _ : Fin n ↦ μ) =
          ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∫ y : Fin n → E, g y * ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a)
              ∂(Measure.pi fun _ : Fin n ↦ μ) := by
        intro σ hσ
        have hmem := (Finset.mem_filter.mp hσ).2
        refine congrArg _ (integral_congr_ae (ae_of_all _ fun y ↦ congrArg (g y * ·) ?_))
        exact Finset.prod_congr rfl fun a _ ↦ by rw [hmem a, hmem (π a)]
      rw [hfilt, Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul,
        card_perm_restrict_eq_gen hn j]
    simp_rw [hgroup, ← Finset.mul_sum]
    have hcast : ((p.descFactorial n : ℕ) : ℝ) * ((p - n).factorial : ℝ) = (p.factorial : ℝ) := by
      exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm n.factorial,
        Nat.choose_mul_factorial_mul_factorial hn] :
        p.descFactorial n * (p - n).factorial = p.factorial)
    have hcoeff : ((p.descFactorial n : ℕ) : ℝ) *
        (((p.factorial : ℕ) : ℝ)⁻¹ * ((p - n).factorial : ℝ)) = 1 := by
      calc ((p.descFactorial n : ℕ) : ℝ) *
            (((p.factorial : ℕ) : ℝ)⁻¹ * ((p - n).factorial : ℝ))
          = (((p.descFactorial n : ℕ) : ℝ) * ((p - n).factorial : ℝ)) *
              ((p.factorial : ℕ) : ℝ)⁻¹ := by ring
        _ = (p.factorial : ℝ) * ((p.factorial : ℕ) : ℝ)⁻¹ := by rw [hcast]
        _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
    rw [← mul_assoc ((p.factorial : ℕ) : ℝ)⁻¹, ← mul_assoc ((p.descFactorial n : ℕ) : ℝ),
      hcoeff, one_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hint_jπ (j : Fin n ↪ Fin p) (π : Equiv.Perm (Fin n)) :
        Integrable (fun y : Fin n → E ↦ ((Equiv.Perm.sign π : ℤ) : ℝ) *
          (g y * ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a)))
          (Measure.pi fun _ : Fin n ↦ μ) := by
      refine Integrable.const_mul ?_ _
      exact (Integrable.fintype_prod (μ := fun _ : Fin n ↦ μ) fun a ↦ hφ (j a) (j (π a))).bdd_mul
        hgm.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC y)
    have hpull (j : Fin n ↪ Fin p) :
        (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
          ∫ y : Fin n → E, g y * ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a)
            ∂(Measure.pi fun _ : Fin n ↦ μ)) =
          ∫ y : Fin n → E, ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
            (g y * ∏ a : Fin n, φ (j a) (y a) * φ (j (π a)) (y a))
            ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun π _ ↦ hint_jπ j π).symm
    simp_rw [hpull]
    rw [← integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun π _ ↦ hint_jπ j π]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [det_dppTupleKernel_re_eq_sum_emb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ by ring
  · have : IsEmpty (Fin n ↪ Fin p) :=
      ⟨fun f ↦ hn (by simpa using Fintype.card_le_of_injective f f.injective)⟩
    have hdet0 (y : Fin n → E) :
        (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det = 0 := by
      rw [det_dppTupleKernel_re_eq_sum_emb]
      simp
    simp only [hdet0, mul_zero, integral_zero, Fintype.sum_empty, zero_mul]

private def iteratedLIntegralK {E : Type*} [MeasurableSpace E] :
    (q : ℕ) → Measure E → ((Fin q → E) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, g => g Fin.elim0
  | q + 1, ξ, g => ∫⁻ x, iteratedLIntegralK q ξ (fun y ↦ g (Fin.cons x y)) ∂ξ

private lemma iteratedLIntegralK_zero_fun {E : Type*} [MeasurableSpace E]
    (q : ℕ) (ξ : Measure E) :
    iteratedLIntegralK q ξ (fun _ ↦ 0) = 0 := by
  induction q generalizing ξ with
  | zero => rfl
  | succ m ih =>
    dsimp [iteratedLIntegralK]
    simp [ih]

private lemma factorialLIntegral_zero_funK {E : Type*} [MeasurableSpace E]
    (q : ℕ) (ξ : Measure E) :
    MeasureTheory.factorialLIntegral q ξ (fun _ ↦ 0) = 0 := by
  induction q generalizing ξ with
  | zero => simp
  | succ m ih => simp [ih]

private lemma factorialLIntegral_restrict_compl_K {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (q : ℕ) (ξ : Measure E) (x : E) (g : (Fin q → E) → ℝ≥0∞) :
    MeasureTheory.factorialLIntegral q (ξ.restrict {x}ᶜ) g =
      MeasureTheory.factorialLIntegral q ξ ({y : Fin q → E | ∀ i, y i ≠ x}.indicator g) := by
  induction q generalizing ξ with
  | zero =>
    have hmem : (Fin.elim0 : Fin 0 → E) ∈ {y : Fin 0 → E | ∀ i, y i ≠ x} :=
      fun i ↦ Fin.elim0 i
    rw [factorialLIntegral_zero, factorialLIntegral_zero, indicator_of_mem hmem]
  | succ q ih =>
    rw [factorialLIntegral_succ, factorialLIntegral_succ,
      ← lintegral_indicator (measurableSet_singleton x).compl]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzx : z = x
    · subst hzx
      have hnot : z ∉ ({z}ᶜ : Set E) := by simp
      rw [indicator_of_notMem hnot]
      have hzero : (fun y : Fin q → E ↦
          {w : Fin (q + 1) → E | ∀ j, w j ≠ z}.indicator g (Fin.cons z y)) = fun _ ↦ 0 := by
        ext y
        exact indicator_of_notMem
          (show (Fin.cons z y : Fin (q + 1) → E) ∉ {w : Fin (q + 1) → E | ∀ j, w j ≠ z} from
            fun h ↦ h 0 rfl) g
      change 0 = MeasureTheory.factorialLIntegral q (ξ.restrict {z}ᶜ)
        (fun y ↦ {w : Fin (q + 1) → E | ∀ j, w j ≠ z}.indicator g (Fin.cons z y))
      rw [hzero, factorialLIntegral_zero_funK]
    · rw [indicator_of_mem (mem_compl_singleton_iff.mpr hzx),
        Measure.restrict_comm (measurableSet_singleton z).compl,
        ih (ξ.restrict {z}ᶜ) (fun y ↦ g (Fin.cons z y))]
      congr 1; ext y
      have hiff : (∀ i : Fin q, y i ≠ x) ↔
          ∀ j : Fin (q + 1), (Fin.cons z y : Fin (q + 1) → E) j ≠ x :=
        ⟨fun hy j ↦ Fin.cases hzx hy j, fun hj i ↦ hj i.succ⟩
      by_cases hy : ∀ i : Fin q, y i ≠ x
      · rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mpr hy)]

private lemma injective_finCons_iffK {E : Type*} {q : ℕ} {x : E} {y : Fin q → E} :
    Function.Injective (Fin.cons x y : Fin (q + 1) → E) ↔
      (∀ i : Fin q, y i ≠ x) ∧ Function.Injective y := by
  refine ⟨fun hinj ↦ ⟨fun i hi ↦ Fin.succ_ne_zero i (hinj (by simpa using hi)),
    fun i j hij ↦ Fin.succ_injective _ (hinj (by simpa using hij))⟩, ?_⟩
  rintro ⟨hne, hinj⟩ a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ j => exact False.elim (hne j (by simpa using hab.symm))
  | succ i =>
    induction b using Fin.cases with
    | zero => exact False.elim (hne i (by simpa using hab))
    | succ j => exact congrArg Fin.succ (hinj (by simpa using hab))

private lemma indicator_injective_finConsK {E : Type*} {q : ℕ} (x : E) (y : Fin q → E)
    (f : (Fin (q + 1) → E) → ℝ≥0∞) :
    ({y' : Fin q → E | Function.Injective y'}.indicator
      ({y'' : Fin q → E | ∀ i, y'' i ≠ x}.indicator (fun y'' ↦ f (Fin.cons x y''))) y) =
      {z : Fin (q + 1) → E | Function.Injective z}.indicator f (Fin.cons x y) := by
  by_cases h : Function.Injective (Fin.cons x y : Fin (q + 1) → E)
  · obtain ⟨hx, hy⟩ := injective_finCons_iffK.mp h
    rw [indicator_of_mem hy, indicator_of_mem hx, indicator_of_mem h]
  · conv_rhs => rw [indicator_of_notMem h]
    rw [injective_finCons_iffK, not_and_or] at h
    rcases h with hx | hy
    · by_cases hy' : Function.Injective y
      · rw [indicator_of_mem hy', indicator_of_notMem hx]
      · rw [indicator_of_notMem hy']
    · rw [indicator_of_notMem hy]

private lemma factorialLIntegral_eq_iteratedLIntegralK {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (q : ℕ) (ξ : Measure E) (f : (Fin q → E) → ℝ≥0∞) :
    MeasureTheory.factorialLIntegral q ξ f =
      iteratedLIntegralK q ξ ({y : Fin q → E | Function.Injective y}.indicator f) := by
  induction q generalizing ξ with
  | zero =>
    have hinj : (Fin.elim0 : Fin 0 → E) ∈ {y : Fin 0 → E | Function.Injective y} :=
      fun a ↦ Fin.elim0 a
    dsimp [iteratedLIntegralK]
    rw [indicator_of_mem hinj]
  | succ q ih =>
    rw [factorialLIntegral_succ]
    dsimp [iteratedLIntegralK]
    refine lintegral_congr fun x ↦ ?_
    rw [factorialLIntegral_restrict_compl_K, ih]
    congr 1; ext y
    exact indicator_injective_finConsK x y f

private lemma measurableSet_injective_finK {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    (q : ℕ) :
    MeasurableSet {y : Fin q → E | Function.Injective y} := by
  have heq : {y : Fin q → E | Function.Injective y} =
      ⋂ i : Fin q, ⋂ j : Fin q, if i = j then univ else {y : Fin q → E | y i ≠ y j} := by
    ext y; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hinj i j ↦ ?_, fun h i j hij ↦ ?_⟩
    · by_cases heij : i = j <;> simp only [heij, ↓reduceIte, mem_univ, mem_ofPred_eq]
      exact fun hy ↦ heij (hinj hy)
    · by_contra hne
      have hmem := h i j
      simp only [hne, ↓reduceIte, mem_ofPred_eq] at hmem
      exact hmem hij
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private def truncSetLIntegralK.{u} {E : Type u} [MeasurableSpace E] (B : Set E) :
    (q : ℕ) → ∀ {α : Type u}, (α × (Fin q → E) → ℝ≥0∞) → α × Measure E → ℝ≥0∞
  | 0, _, h, p => h (p.1, Fin.elim0)
  | q + 1, _, h, p =>
      {r : _ × Measure E | r.2 B < ∞}.indicator
        (fun r ↦ ∫⁻ x in B, truncSetLIntegralK B q
          (fun s : (_ × E) × (Fin q → E) ↦ h (s.1.1, Fin.cons s.1.2 s.2))
          ((r.1, x), r.2) ∂r.2) p

private lemma measurable_truncSetLIntegralK.{u} {E : Type u} [MeasurableSpace E]
    {B : Set E} (hB : MeasurableSet B) :
    ∀ (q : ℕ) {α : Type u} [MeasurableSpace α] {h : α × (Fin q → E) → ℝ≥0∞},
      Measurable h → Measurable (truncSetLIntegralK B q h)
  | 0, _, _, h, hh => by
      change Measurable (h ∘ fun p : _ × Measure E ↦ (p.1, Fin.elim0))
      exact hh.comp (measurable_fst.prodMk measurable_const)
  | q + 1, α, _, h, hh => by
      have hcons : Measurable fun p : E × (Fin q → E) ↦ (Fin.cons p.1 p.2 : Fin (q + 1) → E) :=
        measurable_pi_iff.mpr (Fin.cases measurable_fst
          fun i ↦ (measurable_pi_apply i).comp measurable_snd)
      have hm_cons : Measurable fun s : (α × E) × (Fin q → E) ↦
          (s.1.1, (Fin.cons s.1.2 s.2 : Fin (q + 1) → E)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (hcons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hm_ih : Measurable (truncSetLIntegralK B q
          (fun s : (α × E) × (Fin q → E) ↦ h (s.1.1, Fin.cons s.1.2 s.2))) :=
        measurable_truncSetLIntegralK hB q (by simpa [Function.comp_def] using hh.comp hm_cons)
      change Measurable fun p : α × Measure E ↦
        {r : α × Measure E | r.2 B < ∞}.indicator
          (fun r ↦ ∫⁻ x in B, truncSetLIntegralK B q
            (fun s : (α × E) × (Fin q → E) ↦ h (s.1.1, Fin.cons s.1.2 s.2))
            ((r.1, x), r.2) ∂r.2) p
      exact Measure.measurable_indicator_lt_top_setLIntegral_param hB
        (hm_ih.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))

private lemma truncSetLIntegralK_eq_iteratedLIntegralK.{u} {E : Type u} [MeasurableSpace E]
    {B : Set E} (hB : MeasurableSet B) :
    ∀ (q : ℕ) {α : Type u} (h : α × (Fin q → E) → ℝ≥0∞)
      (_hsupp : ∀ a y, h (a, y) ≠ 0 → ∀ i, y i ∈ B) (a : α) (ξ : Measure E) (_hξ : ξ B < ∞),
      truncSetLIntegralK B q h (a, ξ) = iteratedLIntegralK q ξ (fun y ↦ h (a, y))
  | 0, _, _, _, _, _, _ => rfl
  | q + 1, _, h, hsupp, a, ξ, hξ => by
      dsimp only [truncSetLIntegralK, iteratedLIntegralK]
      rw [indicator_of_mem (show (a, ξ) ∈ {r : _ × Measure E | r.2 B < ∞} from hξ)]
      have hsupp' : ∀ ax : _ × E, ∀ y : Fin q → E,
          h (ax.1, Fin.cons ax.2 y) ≠ 0 → ∀ i, y i ∈ B :=
        fun ⟨a', x'⟩ y hne i ↦ hsupp a' (Fin.cons x' y) hne i.succ
      have hcongr : ∫⁻ x in B, truncSetLIntegralK B q
            (fun s : (_ × E) × (Fin q → E) ↦ h (s.1.1, Fin.cons s.1.2 s.2))
            ((a, x), ξ) ∂ξ =
          ∫⁻ x in B, iteratedLIntegralK q ξ (fun y ↦ h (a, Fin.cons x y)) ∂ξ :=
        setLIntegral_congr_fun hB fun x _ ↦
          truncSetLIntegralK_eq_iteratedLIntegralK hB q
            (fun s ↦ h (s.1.1, Fin.cons s.1.2 s.2)) hsupp' (a, x) ξ hξ
      rw [hcongr, ← lintegral_indicator hB]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have hzero : (fun y : Fin q → E ↦ h (a, Fin.cons x y)) = fun _ ↦ 0 := by
          ext y; by_contra hne
          exact hx (hsupp a (Fin.cons x y) hne 0)
        rw [hzero, iteratedLIntegralK_zero_fun]

private lemma measurable_factorialLIntegral_pointConfig {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableEq E] {n : ℕ} {f : (Fin n → E) → ℝ≥0∞}
    (hf_meas : Measurable f) {K₀ : Set E} (hK₀_bdd : IsBounded K₀) (hK₀_meas : MeasurableSet K₀)
    (hf_supp : ∀ z : Fin n → E, f z ≠ 0 → ∀ k, z k ∈ K₀) :
    Measurable fun ω : PointConfig E ↦ MeasureTheory.factorialLIntegral n ω.toMeasure f := by
  let h₀ : (Fin 0 → E) × (Fin n → E) → ℝ≥0∞ :=
    fun p ↦ {y : Fin n → E | Function.Injective y}.indicator f p.2
  have hh₀_meas : Measurable h₀ :=
    (hf_meas.indicator (measurableSet_injective_finK n)).comp measurable_snd
  have hh₀_supp : ∀ a : Fin 0 → E, ∀ y : Fin n → E, h₀ (a, y) ≠ 0 → ∀ k, y k ∈ K₀ := by
    intro _ y hne
    by_cases hy : Function.Injective y
    · rw [show h₀ _ = f y from indicator_of_mem hy f] at hne
      exact hf_supp y hne
    · rw [show h₀ _ = 0 from indicator_of_notMem hy f] at hne
      exact False.elim (hne rfl)
  have htrunc_meas : Measurable (truncSetLIntegralK K₀ n h₀) :=
    measurable_truncSetLIntegralK hK₀_meas n hh₀_meas
  have hcomp_meas : Measurable fun ω : PointConfig E ↦
      truncSetLIntegralK K₀ n h₀ (Fin.elim0, ω.toMeasure) :=
    htrunc_meas.comp (measurable_const.prodMk PointConfig.measurable_toMeasure)
  have heq : (fun ω : PointConfig E ↦ MeasureTheory.factorialLIntegral n ω.toMeasure f) =
      fun ω : PointConfig E ↦ truncSetLIntegralK K₀ n h₀ (Fin.elim0, ω.toMeasure) := by
    ext ω
    have hω_lt : ω.toMeasure K₀ < ∞ := by
      rw [ω.toMeasure_apply hK₀_meas]
      exact ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr (ω.finite_inter hK₀_bdd))
    rw [factorialLIntegral_eq_iteratedLIntegralK,
      truncSetLIntegralK_eq_iteratedLIntegralK hK₀_meas n h₀ hh₀_supp Fin.elim0 ω.toMeasure hω_lt]
  rwa [heq]

private lemma measurable_complexFactorialIntegral_pointConfig {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableEq E] {n : ℕ} {ψ : (Fin n → E) → ℂ}
    (hψm : Measurable ψ) (hψs : HasCompactSupport ψ) :
    Measurable fun ω : PointConfig E ↦ complexFactorialIntegral n ω.toMeasure ψ := by
  let K₀ : Set E := ⋃ k : Fin n, (fun z : Fin n → E ↦ z k) '' tsupport ψ
  have hK₀_comp : IsCompact K₀ :=
    isCompact_iUnion fun k ↦ hψs.image (continuous_apply k)
  have hK₀_bdd : IsBounded K₀ := hK₀_comp.isBounded
  have hK₀_meas : MeasurableSet K₀ := hK₀_comp.measurableSet
  have hm_fun (g : (Fin n → E) → ℝ) (hgm : Measurable g)
      (hgs : ∀ z : Fin n → E, g z ≠ 0 → ∀ k, z k ∈ K₀) :
      Measurable fun ω : PointConfig E ↦ MeasureTheory.factorialIntegral n ω.toMeasure g := by
    have hm_pos := measurable_factorialLIntegral_pointConfig hgm.ennreal_ofReal hK₀_bdd hK₀_meas
      fun z hz ↦ hgs z (fun h0 ↦ hz (by simp [h0]))
    have hm_neg := measurable_factorialLIntegral_pointConfig hgm.neg.ennreal_ofReal hK₀_bdd hK₀_meas
      fun z hz ↦ hgs z (fun h0 ↦ hz (by simp [h0]))
    change Measurable fun ω : PointConfig E ↦
      (MeasureTheory.factorialLIntegral n ω.toMeasure (fun y ↦ ENNReal.ofReal (g y))).toReal -
        (MeasureTheory.factorialLIntegral n ω.toMeasure (fun y ↦ ENNReal.ofReal (-g y))).toReal
    exact hm_pos.ennreal_toReal.sub hm_neg.ennreal_toReal
  have hre_supp : ∀ z : Fin n → E, (ψ z).re ≠ 0 → ∀ k, z k ∈ K₀ := fun z hz k ↦
    mem_iUnion.mpr ⟨k, z, subset_tsupport ψ (fun h0 ↦ hz (by simp [h0])), rfl⟩
  have him_supp : ∀ z : Fin n → E, (ψ z).im ≠ 0 → ∀ k, z k ∈ K₀ := fun z hz k ↦
    mem_iUnion.mpr ⟨k, z, subset_tsupport ψ (fun h0 ↦ hz (by simp [h0])), rfl⟩
  have hm_re := hm_fun (fun z ↦ (ψ z).re) (Complex.measurable_re.comp hψm) hre_supp
  have hm_im := hm_fun (fun z ↦ (ψ z).im) (Complex.measurable_im.comp hψm) him_supp
  change Measurable fun ω : PointConfig E ↦
    ((MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (ψ z).re) : ℝ) : ℂ) +
      Complex.I * ((MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (ψ z).im) : ℝ) : ℂ)
  exact (Complex.measurable_ofReal.comp hm_re).add
    (measurable_const.mul (Complex.measurable_ofReal.comp hm_im))

/-- **Unconditional projection DPP theorem on metric Borel spaces**: for any measurable
orthonormal family `φ : Fin p → E → ℝ` with `L¹`-integrable pairwise products on a
`SigmaFinite` metric Borel space `(E, μ)` with measurable diagonal (`[MeasurableEq E]`), the
configuration law `dppConfigMeasure μ φ` is a determinantal point process with kernel
`dppTupleKernel φ` and reference measure `μ`. -/
theorem isDeterminantalPointProcess_dppConfigMeasure [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableEq E] {μ : Measure E} [SigmaFinite μ] {p : ℕ}
    {φ : Fin p → E → ℝ} (hφm : ∀ j, Measurable (φ j))
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    IsDeterminantalPointProcess (dppConfigMeasure μ φ) μ (dppTupleKernel φ) := by
  intro n _ ψ hψm hψs hψb
  obtain ⟨C₀, hC₀⟩ := hψb
  let C : ℝ := max C₀ 0
  have hC : ∀ z, ‖ψ z‖ ≤ C := fun z ↦ (hC₀ z).trans (le_max_left _ _)
  let F : PointConfig E → ℂ := fun ω ↦ complexFactorialIntegral n ω.toMeasure ψ
  have hF_meas : Measurable F := measurable_complexFactorialIntegral_pointConfig hψm hψs
  have hae_inj : ∀ᵐ x ∂(dppTupleMeasure μ φ),
      F (dppConfigOfTuple x) = ∑ e : Fin n ↪ Fin p, ψ (fun k ↦ x (e k)) := by
    filter_upwards [ae_injective_dppTupleMeasure hφm] with x hx
    have hto : (dppConfigOfTuple x).toMeasure = ∑ i : Fin p, Measure.dirac (x i) :=
      toMeasure_dppConfigOfTuple_of_injective hx
    have hinjOn : Set.InjOn x (Finset.univ : Finset (Fin p)) := fun _ _ _ _ h ↦ hx h
    let eUniv : {i : Fin p // i ∈ (Finset.univ : Finset (Fin p))} ≃ Fin p :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let equivEmb : (Fin n ↪ {i : Fin p // i ∈ (Finset.univ : Finset (Fin p))}) ≃
        (Fin n ↪ Fin p) :=
      Equiv.embeddingCongr (Equiv.refl (Fin n)) eUniv
    have hre : MeasureTheory.factorialIntegral n (dppConfigOfTuple x).toMeasure
          (fun z ↦ (ψ z).re) =
        ∑ e : Fin n ↪ Fin p, (ψ (fun k ↦ x (e k))).re := by
      rw [hto, factorialIntegral_finsetSum_dirac n hinjOn (fun z ↦ (ψ z).re)]
      exact Fintype.sum_equiv equivEmb _ _ fun e ↦ by simp [equivEmb, eUniv]
    have him : MeasureTheory.factorialIntegral n (dppConfigOfTuple x).toMeasure
          (fun z ↦ (ψ z).im) =
        ∑ e : Fin n ↪ Fin p, (ψ (fun k ↦ x (e k))).im := by
      rw [hto, factorialIntegral_finsetSum_dirac n hinjOn (fun z ↦ (ψ z).im)]
      exact Fintype.sum_equiv equivEmb _ _ fun e ↦ by simp [equivEmb, eUniv]
    simp only [F, complexFactorialIntegral_def, hre, him]
    apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum]
  have : IsProbabilityMeasure (dppTupleMeasure μ φ) :=
    isProbabilityMeasure_dppTupleMeasure hφ hortho
  have hF_comp_int : Integrable (fun x : Fin p → E ↦ F (dppConfigOfTuple x))
      (dppTupleMeasure μ φ) := by
    refine Integrable.mono'
      (integrable_const ((Fintype.card (Fin n ↪ Fin p) : ℝ) * C))
      (hF_meas.comp (measurable_dppConfigOfTuple p)).aestronglyMeasurable ?_
    filter_upwards [hae_inj] with x hx
    rw [hx]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ _e : Fin n ↪ Fin p, ‖ψ (fun k ↦ x (_e k))‖
        ≤ ∑ _e : Fin n ↪ Fin p, C := Finset.sum_le_sum fun _ _ ↦ hC _
      _ = (Fintype.card (Fin n ↪ Fin p) : ℝ) * C := by simp
  have hF_int : Integrable F (dppConfigMeasure μ φ) :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (measurable_dppConfigOfTuple p).aemeasurable).mpr hF_comp_int
  refine ⟨hF_int, ?_⟩
  have hmap : ∫ ω : PointConfig E, F ω ∂(dppConfigMeasure μ φ) =
      ∫ x : Fin p → E, F (dppConfigOfTuple x) ∂(dppTupleMeasure μ φ) :=
    integral_map (measurable_dppConfigOfTuple p).aemeasurable hF_meas.aestronglyMeasurable
  rw [hmap, integral_congr_ae hae_inj]
  have hsum_int : Integrable (fun x : Fin p → E ↦ ∑ e : Fin n ↪ Fin p, ψ (fun k ↦ x (e k)))
      (dppTupleMeasure μ φ) :=
    hF_comp_int.congr hae_inj
  have hD_int : Integrable (fun y : Fin n → E ↦
      (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    simp_rw [det_dppTupleKernel_re_eq_sum_emb]
    refine integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun π _ ↦ Integrable.const_mul ?_ _
    exact Integrable.fintype_prod fun a ↦ hφ (j a) (j (π a))
  have hdet_re_fn (y : Fin n → E) :
      (Matrix.of fun a b : Fin n ↦ dppTupleKernel φ (y a) (y b)).det =
        ((Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det : ℂ) := by
    change (Complex.ofRealHom.mapMatrix
      (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re)).det = _
    rw [← RingHom.map_det]; rfl
  have hR_int : Integrable (fun y : Fin n → E ↦
      ψ y * (Matrix.of fun a b : Fin n ↦ dppTupleKernel φ (y a) (y b)).det)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    simp_rw [hdet_re_fn]
    exact (Complex.ofRealCLM.integrable_comp hD_int).bdd_mul hψm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ hC y)
  have hre_id : (∫ x : Fin p → E, ∑ e : Fin n ↪ Fin p, (ψ (fun k ↦ x (e k))).re
        ∂(dppTupleMeasure μ φ)) =
      ∫ y : Fin n → E, (ψ y).re *
        (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det
        ∂(Measure.pi fun _ : Fin n ↦ μ) :=
    integral_sum_emb_dppTupleMeasure hφm hφ hortho (Complex.measurable_re.comp hψm)
      ⟨C, fun y ↦ (Complex.abs_re_le_norm (ψ y)).trans (hC y)⟩
  have him_id : (∫ x : Fin p → E, ∑ e : Fin n ↪ Fin p, (ψ (fun k ↦ x (e k))).im
        ∂(dppTupleMeasure μ φ)) =
      ∫ y : Fin n → E, (ψ y).im *
        (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det
        ∂(Measure.pi fun _ : Fin n ↦ μ) :=
    integral_sum_emb_dppTupleMeasure hφm hφ hortho (Complex.measurable_im.comp hψm)
      ⟨C, fun y ↦ (Complex.abs_im_le_norm (ψ y)).trans (hC y)⟩
  apply Complex.ext
  · have hl : Complex.reCLM (∫ x : Fin p → E, ∑ e : Fin n ↪ Fin p, ψ (fun k ↦ x (e k))
          ∂(dppTupleMeasure μ φ)) =
        ∫ x : Fin p → E, ∑ e : Fin n ↪ Fin p, (ψ (fun k ↦ x (e k))).re
          ∂(dppTupleMeasure μ φ) := by
      simpa [Complex.re_sum] using (Complex.reCLM.integral_comp_comm hsum_int).symm
    have hr : Complex.reCLM (∫ y : Fin n → E,
          ψ y * (Matrix.of fun a b : Fin n ↦ dppTupleKernel φ (y a) (y b)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ)) =
        ∫ y : Fin n → E, (ψ y).re *
          (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      simpa [hdet_re_fn] using (Complex.reCLM.integral_comp_comm hR_int).symm
    exact hl.trans (hre_id.trans hr.symm)
  · have hl : Complex.imCLM (∫ x : Fin p → E, ∑ e : Fin n ↪ Fin p, ψ (fun k ↦ x (e k))
          ∂(dppTupleMeasure μ φ)) =
        ∫ x : Fin p → E, ∑ e : Fin n ↪ Fin p, (ψ (fun k ↦ x (e k))).im
          ∂(dppTupleMeasure μ φ) := by
      simpa [Complex.im_sum] using (Complex.imCLM.integral_comp_comm hsum_int).symm
    have hr : Complex.imCLM (∫ y : Fin n → E,
          ψ y * (Matrix.of fun a b : Fin n ↦ dppTupleKernel φ (y a) (y b)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ)) =
        ∫ y : Fin n → E, (ψ y).im *
          (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      simpa [hdet_re_fn] using (Complex.imCLM.integral_comp_comm hR_int).symm
    exact hl.trans (him_id.trans hr.symm)

end MetricProjectionDPP

end ProbabilityTheory
