module

public import PaperLib.Probability.MarkovChain.DownUpWalk
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.StatisticalMechanics.SherringtonKirkpatrick
public import Mathlib.Probability.ConditionalProbability

/-!
# Fixed- and Bounded-Magnetization Slice Ising Models and Hopfield Gram Ensembles

Canonical carriers and measure-theoretic API in `ProbabilityTheory` for finite-space exponential
Gibbs measures, fixed- and bounded-magnetization slice Gibbs and Ising measures, slice
conditioning, diagonal coupling invariance, normalized Wishart / Hopfield random Gram matrices,
and concrete `d = 2, k = 1` / `2 × 2` witnesses.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. General Finite-Space Exponential Gibbs Measures -/

section GibbsExpMeasure

variable {α : Type*}

/-- Exponential Gibbs weight $w_\beta(x) = \exp(\beta f(x))$. -/
def gibbsExpWeight (β : ℝ) (f : α → ℝ) (x : α) : ℝ := Real.exp (β * f x)

/-- Definitional unfolding of `gibbsExpWeight`. -/
theorem gibbsExpWeight_def (β : ℝ) (f : α → ℝ) :
    gibbsExpWeight β f = fun x ↦ Real.exp (β * f x) := by rfl

/-- Pointwise evaluation of `gibbsExpWeight`. -/
@[simp, grind =] theorem gibbsExpWeight_apply (β : ℝ) (f : α → ℝ) (x : α) :
    gibbsExpWeight β f x = Real.exp (β * f x) := by rfl

/-- Every exponential Gibbs weight is strictly positive. -/
theorem gibbsExpWeight_pos (β : ℝ) (f : α → ℝ) (x : α) :
    0 < gibbsExpWeight β f x := Real.exp_pos _

/-- At inverse temperature `β = 0`, every exponential Gibbs weight equals `1`. -/
@[grind =] theorem gibbsExpWeight_zero (f : α → ℝ) (x : α) :
    gibbsExpWeight 0 f x = 1 := by simp [gibbsExpWeight_apply]

/-- Shifting `f` by `c` scales `gibbsExpWeight` by `Real.exp (β * c)`. -/
theorem gibbsExpWeight_add_const (β : ℝ) (f : α → ℝ) (c : ℝ) (x : α) :
    gibbsExpWeight β (fun y ↦ f y + c) x = gibbsExpWeight β f x * Real.exp (β * c) := by
  simp only [gibbsExpWeight_apply, mul_add, Real.exp_add]

/-- Finite-space exponential partition function $Z_\alpha(\beta, f) = \sum_x \exp(\beta f(x))$. -/
def gibbsExpPartition [Fintype α] (β : ℝ) (f : α → ℝ) : ℝ := ∑ x : α, gibbsExpWeight β f x

/-- Definitional unfolding of `gibbsExpPartition`. -/
theorem gibbsExpPartition_def [Fintype α] (β : ℝ) (f : α → ℝ) :
    gibbsExpPartition β f = ∑ x : α, gibbsExpWeight β f x := by rfl

/-- On any nonempty finite type, `gibbsExpPartition β f` is strictly positive. -/
theorem gibbsExpPartition_pos [Fintype α] [Nonempty α] (β : ℝ) (f : α → ℝ) :
    0 < gibbsExpPartition β f :=
  Finset.sum_pos (fun x _ ↦ gibbsExpWeight_pos β f x) Finset.univ_nonempty

/-- At inverse temperature `β = 0`, `gibbsExpPartition 0 f` equals `Fintype.card α`. -/
@[simp, grind =] theorem gibbsExpPartition_zero [Fintype α] (f : α → ℝ) :
    gibbsExpPartition 0 f = Fintype.card α := by simp [gibbsExpPartition_def]

/-- Shifting `f` by `c` scales `gibbsExpPartition` by `Real.exp (β * c)`. -/
theorem gibbsExpPartition_add_const [Fintype α] (β : ℝ) (f : α → ℝ) (c : ℝ) :
    gibbsExpPartition β (fun y ↦ f y + c) = gibbsExpPartition β f * Real.exp (β * c) := by
  simp only [gibbsExpPartition_def, gibbsExpWeight_add_const, ← Finset.sum_mul]

/-- Normalized exponential Gibbs probability measure on a finite measurable space. -/
def gibbsExpMeasure [Fintype α] [MeasurableSpace α] (β : ℝ) (f : α → ℝ) :
    Measure α := latticeGibbsMeasure (gibbsExpWeight β f)

/-- Definitional unfolding of `gibbsExpMeasure`. -/
theorem gibbsExpMeasure_def [Fintype α] [MeasurableSpace α] (β : ℝ) (f : α → ℝ) :
    gibbsExpMeasure β f = latticeGibbsMeasure (gibbsExpWeight β f) := by rfl

/-- `gibbsExpMeasure β f` is a probability measure on any nonempty finite measurable space. -/
instance instIsProbabilityMeasureGibbsExpMeasure [Fintype α] [Nonempty α] [MeasurableSpace α]
    (β : ℝ) (f : α → ℝ) : IsProbabilityMeasure (gibbsExpMeasure β f) :=
  isProbabilityMeasure_latticeGibbsMeasure
    (fun x ↦ (gibbsExpWeight_pos β f x).le) (gibbsExpPartition_pos β f)

/-- Real-valued event probability under `gibbsExpMeasure β f`. -/
theorem gibbsExpMeasure_real_apply [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (β : ℝ) (f : α → ℝ) (s : Set α) :
    (gibbsExpMeasure β f).real s =
      (∑ x : α, s.indicator (gibbsExpWeight β f) x) / gibbsExpPartition β f := by
  rw [gibbsExpMeasure_def,
    latticeGibbsMeasure_real_apply (fun x ↦ (gibbsExpWeight_pos β f x).le), gibbsExpPartition_def]

/-- Real singleton mass `(gibbsExpMeasure β f).real {x} = gibbsExpWeight β f x / Z`. -/
@[simp, grind =] theorem gibbsExpMeasure_real_singleton [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (β : ℝ) (f : α → ℝ) (x : α) :
    (gibbsExpMeasure β f).real {x} = gibbsExpWeight β f x / gibbsExpPartition β f := by
  rw [gibbsExpMeasure_real_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- `ℝ≥0∞`-valued singleton mass under `gibbsExpMeasure β f`. -/
@[simp, grind =] theorem gibbsExpMeasure_singleton [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (β : ℝ) (f : α → ℝ) (x : α) :
    gibbsExpMeasure β f {x} = ENNReal.ofReal (gibbsExpWeight β f x / gibbsExpPartition β f) := by
  let _ : Nonempty α := ⟨x⟩
  have hreal := gibbsExpMeasure_real_singleton β f x
  rw [measureReal_def] at hreal; rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Bochner expectation of an observable `g : α → ℝ` under `gibbsExpMeasure β f`. -/
theorem integral_gibbsExpMeasure [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (β : ℝ) (f : α → ℝ) (g : α → ℝ) :
    ∫ x, g x ∂gibbsExpMeasure β f =
      (∑ x : α, gibbsExpWeight β f x * g x) / gibbsExpPartition β f := by
  rw [gibbsExpMeasure_def, integral_latticeGibbsMeasure (fun x ↦ (gibbsExpWeight_pos β f x).le),
    gibbsExpPartition_def]

/-- Adding a constant `c` to `f` leaves `gibbsExpMeasure β f` unchanged. -/
theorem gibbsExpMeasure_add_const [Fintype α] [MeasurableSpace α]
    (β : ℝ) (f : α → ℝ) (c : ℝ) : gibbsExpMeasure β (fun x ↦ f x + c) = gibbsExpMeasure β f := by
  rw [gibbsExpMeasure_def, gibbsExpMeasure_def, latticeGibbsMeasure_def, latticeGibbsMeasure_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hden := gibbsExpPartition_add_const β f c
  rw [gibbsExpPartition_def, gibbsExpPartition_def] at hden
  rw [gibbsExpWeight_add_const, hden, mul_div_mul_right _ _ (Real.exp_pos (β * c)).ne']

/-- Conditioning `gibbsExpMeasure β f` on a nonempty finite subset `S : Finset α` equals the
pushforward of the restricted exponential Gibbs measure on `S` along `Subtype.val`. -/
theorem cond_gibbsExpMeasure_finset [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (hS : S.Nonempty) (β : ℝ) (f : α → ℝ) :
    (gibbsExpMeasure β f)[|(S : Set α)] =
      (gibbsExpMeasure β (fun x : S ↦ f x.1)).map Subtype.val := by
  let _ : Nonempty S := nonempty_coe_sort.mpr hS
  have hZ := gibbsExpPartition_pos β f
  have hZS : 0 < ∑ x ∈ S, gibbsExpWeight β f x :=
    Finset.sum_pos (fun x _ ↦ gibbsExpWeight_pos β f x) hS
  have hμS : gibbsExpMeasure β f (S : Set α) =
      ENNReal.ofReal ((∑ x ∈ S, gibbsExpWeight β f x) / gibbsExpPartition β f) := by
    have hreal : (gibbsExpMeasure β f).real (S : Set α) =
        (∑ x ∈ S, gibbsExpWeight β f x) / gibbsExpPartition β f := by
      rw [gibbsExpMeasure_real_apply,
        ← Finset.sum_indicator_subset (gibbsExpWeight β f) S.subset_univ]
    rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hpartS : gibbsExpPartition β (fun x : S ↦ f x.1) = ∑ x ∈ S, gibbsExpWeight β f x := by
    rw [gibbsExpPartition_def]; exact Finset.sum_coe_sort S (gibbsExpWeight β f)
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [ProbabilityTheory.cond_apply (Finset.measurableSet S) _ {y},
    Measure.map_apply measurable_subtype_coe (measurableSet_singleton y)]
  by_cases hy : y ∈ S
  · have hpre : (Subtype.val : S → α) ⁻¹' ({y} : Set α) = {(⟨y, hy⟩ : S)} := by
      ext x; simp [Subtype.ext_iff]
    rw [show (S : Set α) ∩ {y} = {y} by simp [hy], hpre, gibbsExpMeasure_singleton,
      gibbsExpMeasure_singleton, hpartS, hμS, ← ENNReal.ofReal_inv_of_pos (div_pos hZS hZ),
      inv_div, ← ENNReal.ofReal_mul (div_nonneg hZ.le hZS.le)]
    exact congrArg ENNReal.ofReal (by field_simp [hZ.ne', hZS.ne']; rfl)
  · have hpre : (Subtype.val : S → α) ⁻¹' ({y} : Set α) = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hxy ↦ hy (hxy ▸ x.2)
    simp [show (S : Set α) ∩ {y} = ∅ by simp [hy], hpre]

end GibbsExpMeasure

/-! ### 2. Fixed- and Bounded-Magnetization Slice Gibbs Measures -/

section SliceGibbsMeasures

/-- Whenever `k ≤ d`, `{x : Fin d → Bool // x ∈ bernoulliSlice d k}` is nonempty. -/
theorem nonempty_bernoulliSlice_of_le {d k : ℕ} (hk : k ≤ d) :
    Nonempty {x : Fin d → Bool // x ∈ bernoulliSlice d k} :=
  (nonempty_sliceSubset_of_le (by simpa using hk)).map (sliceSubsetEquivBernoulliSlice d k)

/-- `{x : Fin d → Bool // x ∈ boundedBernoulliSlice d k}` is always nonempty via `fun _ ↦ false`. -/
instance instNonemptyBoundedBernoulliSlice (d k : ℕ) :
    Nonempty {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k} := ⟨⟨fun _ ↦ false, by simp⟩⟩

/-- Exponential partition function on `bernoulliSlice d k`. -/
def bernoulliSlicePartition (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) : ℝ :=
  gibbsExpPartition β (fun x : {x : Fin d → Bool // x ∈ bernoulliSlice d k} ↦ f x.1)

/-- Definitional unfolding of `bernoulliSlicePartition`. -/
theorem bernoulliSlicePartition_def (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    bernoulliSlicePartition d k β f =
      gibbsExpPartition β (fun x : {x : Fin d → Bool // x ∈ bernoulliSlice d k} ↦ f x.1) := by
  rfl

/-- Explicit `Finset.sum` expansion of `bernoulliSlicePartition` over `bernoulliSlice d k`. -/
theorem bernoulliSlicePartition_eq_sum (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    bernoulliSlicePartition d k β f = ∑ x ∈ bernoulliSlice d k, gibbsExpWeight β f x := by
  rw [bernoulliSlicePartition_def, gibbsExpPartition_def]
  exact Finset.sum_coe_sort (bernoulliSlice d k) (gibbsExpWeight β f)

/-- When `k ≤ d`, `bernoulliSlicePartition d k β f` is strictly positive. -/
theorem bernoulliSlicePartition_pos {d k : ℕ} (hk : k ≤ d) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    0 < bernoulliSlicePartition d k β f := by
  let _ := nonempty_bernoulliSlice_of_le hk; exact gibbsExpPartition_pos β _

/-- Exponential Gibbs probability measure on `bernoulliSlice d k`. -/
def bernoulliSliceGibbsMeasure (d k : ℕ) (_hk : k ≤ d) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k} :=
  gibbsExpMeasure β (fun x ↦ f x.1)

/-- Definitional unfolding of `bernoulliSliceGibbsMeasure`. -/
theorem bernoulliSliceGibbsMeasure_def (d k : ℕ) (_hk : k ≤ d) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    bernoulliSliceGibbsMeasure d k _hk β f = gibbsExpMeasure β (fun x ↦ f x.1) := by rfl

/-- `bernoulliSliceGibbsMeasure` is a probability measure whenever `k ≤ d`. -/
instance instIsProbabilityMeasureBernoulliSliceGibbsMeasure (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) : IsProbabilityMeasure (bernoulliSliceGibbsMeasure d k hk β f) := by
  let _ := nonempty_bernoulliSlice_of_le hk; rw [bernoulliSliceGibbsMeasure_def]; infer_instance

/-- Real singleton mass under `bernoulliSliceGibbsMeasure`. -/
@[simp, grind =] theorem bernoulliSliceGibbsMeasure_real_singleton (d k : ℕ) (_hk : k ≤ d) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) (x : {x : Fin d → Bool // x ∈ bernoulliSlice d k}) :
    (bernoulliSliceGibbsMeasure d k _hk β f).real {x} =
      gibbsExpWeight β f x.1 / bernoulliSlicePartition d k β f := by
  rw [bernoulliSliceGibbsMeasure_def, gibbsExpMeasure_real_singleton]; rfl

/-- `ℝ≥0∞` singleton mass under `bernoulliSliceGibbsMeasure`. -/
@[simp, grind =] theorem bernoulliSliceGibbsMeasure_singleton (d k : ℕ) (_hk : k ≤ d) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) (x : {x : Fin d → Bool // x ∈ bernoulliSlice d k}) :
    bernoulliSliceGibbsMeasure d k _hk β f {x} =
      ENNReal.ofReal (gibbsExpWeight β f x.1 / bernoulliSlicePartition d k β f) := by
  let _ : Nonempty {y : Fin d → Bool // y ∈ bernoulliSlice d k} := ⟨x⟩
  rw [bernoulliSliceGibbsMeasure_def, gibbsExpMeasure_singleton]; rfl

/-- Adding a constant `c` to `f` leaves `bernoulliSliceGibbsMeasure` unchanged. -/
theorem bernoulliSliceGibbsMeasure_add_const (d k : ℕ) (_hk : k ≤ d) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) (c : ℝ) :
    bernoulliSliceGibbsMeasure d k _hk β (fun x ↦ f x + c) =
      bernoulliSliceGibbsMeasure d k _hk β f :=
  gibbsExpMeasure_add_const β _ c

/-- Exponential partition function on `boundedBernoulliSlice d k`. -/
def boundedBernoulliSlicePartition (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) : ℝ :=
  gibbsExpPartition β (fun x : {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k} ↦ f x.1)

/-- Definitional unfolding of `boundedBernoulliSlicePartition`. -/
theorem boundedBernoulliSlicePartition_def (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    boundedBernoulliSlicePartition d k β f =
      gibbsExpPartition β (fun x : {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k} ↦ f x.1) :=
  by rfl

/-- Explicit `Finset.sum` expansion of `boundedBernoulliSlicePartition`. -/
theorem boundedBernoulliSlicePartition_eq_sum (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    boundedBernoulliSlicePartition d k β f =
      ∑ x ∈ boundedBernoulliSlice d k, gibbsExpWeight β f x := by
  rw [boundedBernoulliSlicePartition_def, gibbsExpPartition_def]
  exact Finset.sum_coe_sort (boundedBernoulliSlice d k) (gibbsExpWeight β f)

/-- `boundedBernoulliSlicePartition d k β f` is unconditionally strictly positive. -/
theorem boundedBernoulliSlicePartition_pos (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    0 < boundedBernoulliSlicePartition d k β f := gibbsExpPartition_pos β _

/-- Exponential Gibbs probability measure on `boundedBernoulliSlice d k`. -/
def boundedBernoulliSliceGibbsMeasure (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    Measure {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k} :=
  gibbsExpMeasure β (fun x ↦ f x.1)

/-- Definitional unfolding of `boundedBernoulliSliceGibbsMeasure`. -/
theorem boundedBernoulliSliceGibbsMeasure_def (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    boundedBernoulliSliceGibbsMeasure d k β f = gibbsExpMeasure β (fun x ↦ f x.1) := by rfl

/-- `boundedBernoulliSliceGibbsMeasure` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureBoundedBernoulliSliceGibbsMeasure (d k : ℕ) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) :
    IsProbabilityMeasure (boundedBernoulliSliceGibbsMeasure d k β f) := by
  rw [boundedBernoulliSliceGibbsMeasure_def]; infer_instance

/-- Real singleton mass under `boundedBernoulliSliceGibbsMeasure`. -/
@[simp, grind =] theorem boundedBernoulliSliceGibbsMeasure_real_singleton (d k : ℕ) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) (x : {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k}) :
    (boundedBernoulliSliceGibbsMeasure d k β f).real {x} =
      gibbsExpWeight β f x.1 / boundedBernoulliSlicePartition d k β f := by
  rw [boundedBernoulliSliceGibbsMeasure_def, gibbsExpMeasure_real_singleton]; rfl

/-- `ℝ≥0∞` singleton mass under `boundedBernoulliSliceGibbsMeasure`. -/
@[simp, grind =] theorem boundedBernoulliSliceGibbsMeasure_singleton (d k : ℕ) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) (x : {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k}) :
    boundedBernoulliSliceGibbsMeasure d k β f {x} =
      ENNReal.ofReal (gibbsExpWeight β f x.1 / boundedBernoulliSlicePartition d k β f) := by
  rw [boundedBernoulliSliceGibbsMeasure_def, gibbsExpMeasure_singleton]; rfl

/-- Adding a constant `c` to `f` leaves `boundedBernoulliSliceGibbsMeasure` unchanged. -/
theorem boundedBernoulliSliceGibbsMeasure_add_const (d k : ℕ) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) (c : ℝ) :
    boundedBernoulliSliceGibbsMeasure d k β (fun x ↦ f x + c) =
      boundedBernoulliSliceGibbsMeasure d k β f :=
  gibbsExpMeasure_add_const β _ c

/-- Exponential Gibbs probability measure on `SliceSubset U k`. -/
def sliceSubsetGibbsMeasure {U : Type*} [Fintype U] (k : ℕ)
    (_hk : k ≤ Fintype.card U) (β : ℝ) (f : Finset U → ℝ) : Measure (SliceSubset U k) :=
  gibbsExpMeasure β (fun S ↦ f S.1)

/-- Definitional unfolding of `sliceSubsetGibbsMeasure`. -/
theorem sliceSubsetGibbsMeasure_def {U : Type*} [Fintype U] (k : ℕ)
    (_hk : k ≤ Fintype.card U) (β : ℝ) (f : Finset U → ℝ) :
    sliceSubsetGibbsMeasure k _hk β f = gibbsExpMeasure β (fun S ↦ f S.1) := by rfl

/-- `sliceSubsetGibbsMeasure` is a probability measure whenever `k ≤ Fintype.card U`. -/
instance instIsProbabilityMeasureSliceSubsetGibbsMeasure {U : Type*} [Fintype U]
    (k : ℕ) (hk : k ≤ Fintype.card U) (β : ℝ) (f : Finset U → ℝ) :
    IsProbabilityMeasure (sliceSubsetGibbsMeasure k hk β f) := by
  let _ := nonempty_sliceSubset_of_le hk; rw [sliceSubsetGibbsMeasure_def]; infer_instance

/-- Real singleton mass under `sliceSubsetGibbsMeasure`. -/
@[simp, grind =] theorem sliceSubsetGibbsMeasure_real_singleton {U : Type*} [Fintype U]
    (k : ℕ) (_hk : k ≤ Fintype.card U) (β : ℝ) (f : Finset U → ℝ)
    (S : SliceSubset U k) :
    (sliceSubsetGibbsMeasure k _hk β f).real {S} =
      gibbsExpWeight β f S.1 / gibbsExpPartition β (fun T : SliceSubset U k ↦ f T.1) := by
  rw [sliceSubsetGibbsMeasure_def, gibbsExpMeasure_real_singleton]; rfl

/-- `ℝ≥0∞` singleton mass under `sliceSubsetGibbsMeasure`. -/
@[simp, grind =] theorem sliceSubsetGibbsMeasure_singleton {U : Type*} [Fintype U]
    (k : ℕ) (_hk : k ≤ Fintype.card U) (β : ℝ) (f : Finset U → ℝ) (S : SliceSubset U k) :
    sliceSubsetGibbsMeasure k _hk β f {S} =
      ENNReal.ofReal
        (gibbsExpWeight β f S.1 / gibbsExpPartition β (fun T : SliceSubset U k ↦ f T.1)) := by
  let _ : Nonempty (SliceSubset U k) := ⟨S⟩
  rw [sliceSubsetGibbsMeasure_def, gibbsExpMeasure_singleton]; rfl

/-- Partition-function decomposition of `boundedBernoulliSlice d k` across fixed-magnetization
slices `s ∈ Finset.range (min k d + 1)`. -/
theorem boundedBernoulliSlicePartition_eq_sum_range (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    boundedBernoulliSlicePartition d k β f =
      ∑ s ∈ Finset.range (min k d + 1), bernoulliSlicePartition d s β f := by
  rw [boundedBernoulliSlicePartition_eq_sum]; simp_rw [bernoulliSlicePartition_eq_sum]
  have hdisj : (Finset.range (min k d + 1) : Set ℕ).PairwiseDisjoint (bernoulliSlice d) := by
    intro s₁ _ s₂ _ hne; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rw [mem_bernoulliSlice] at hx₁ hx₂; exact hx₁.symm.trans hx₂
  have huniv : boundedBernoulliSlice d k =
      (Finset.range (min k d + 1)).biUnion (bernoulliSlice d) := by
    ext x; simp only [mem_boundedBernoulliSlice, Finset.mem_biUnion, Finset.mem_range,
      Nat.lt_succ_iff, le_min_iff, mem_bernoulliSlice]
    refine ⟨fun hx ↦ ⟨_, ⟨hx, (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d)⟩, rfl⟩,
      fun ⟨_, ⟨hsk, _⟩, h⟩ ↦ h ▸ hsk⟩
  rw [huniv, Finset.sum_biUnion hdisj]

/-- The mixture weights across `s ∈ Finset.range (min k d + 1)` sum to `1`. -/
theorem sum_bernoulliSlicePartition_div_eq_one (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    ∑ s ∈ Finset.range (min k d + 1),
        bernoulliSlicePartition d s β f /
          (∑ j ∈ Finset.range (min k d + 1), bernoulliSlicePartition d j β f) = 1 := by
  rw [← Finset.sum_div, ← boundedBernoulliSlicePartition_eq_sum_range]
  exact div_self (boundedBernoulliSlicePartition_pos d k β f).ne'

/-- **Mixture decomposition of `boundedBernoulliSliceGibbsMeasure`**: decomposes as a convex
mixture of `bernoulliSliceGibbsMeasure d s` (mapped into `boundedBernoulliSlice d k`) over
`s ∈ Finset.range (min k d + 1)` with weights `Z_s(β) / ∑ j, Z_j(β)`. -/
theorem boundedBernoulliSliceGibbsMeasure_eq_sum (d k : ℕ) (β : ℝ) (f : (Fin d → Bool) → ℝ) :
    boundedBernoulliSliceGibbsMeasure d k β f =
      ∑ s ∈ (Finset.range (min k d + 1)).attach,
        ENNReal.ofReal (bernoulliSlicePartition d s.1 β f /
          ∑ j ∈ Finset.range (min k d + 1), bernoulliSlicePartition d j β f) •
          (bernoulliSliceGibbsMeasure d s.1
            ((Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2)).trans (min_le_right k d)) β f).map
            (fun x ↦ ⟨x.1, mem_boundedBernoulliSlice.mpr
              ((mem_bernoulliSlice.mp x.2).le.trans
                ((Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2)).trans (min_le_left k d)))⟩) := by
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [boundedBernoulliSliceGibbsMeasure_singleton, boundedBernoulliSlicePartition_eq_sum_range]
  set Ztot := ∑ j ∈ Finset.range (min k d + 1), bernoulliSlicePartition d j β f
  have hZtot : 0 < Ztot := by
    dsimp [Ztot]; rw [← boundedBernoulliSlicePartition_eq_sum_range]
    exact boundedBernoulliSlicePartition_pos d k β f
  let s₀ : ℕ := (Finset.univ.filter fun i ↦ y.1 i = true).card
  have hs₀_k : s₀ ≤ k := mem_boundedBernoulliSlice.mp y.2
  have hs₀_d : s₀ ≤ d := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d)
  let s₀' : {x // x ∈ Finset.range (min k d + 1)} :=
    ⟨s₀, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (le_min hs₀_k hs₀_d))⟩
  simp only [sum_apply, smul_apply, smul_eq_mul]; rw [Finset.sum_eq_single s₀']
  · let y₀ : {x : Fin d → Bool // x ∈ bernoulliSlice d s₀} := ⟨y.1, mem_bernoulliSlice.mpr rfl⟩
    have hpre : (fun x : {x : Fin d → Bool // x ∈ bernoulliSlice d s₀} ↦ (⟨x.1,
        mem_boundedBernoulliSlice.mpr ((mem_bernoulliSlice.mp x.2).le.trans hs₀_k)⟩ :
        {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k})) ⁻¹' {y} = {y₀} := by
      ext x; simp [y₀, Subtype.ext_iff]
    have hZs₀ := bernoulliSlicePartition_pos hs₀_d β f
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y), hpre,
      bernoulliSliceGibbsMeasure_singleton, ← ENNReal.ofReal_mul (div_nonneg hZs₀.le hZtot.le)]
    exact congrArg ENNReal.ofReal (by dsimp [Ztot, s₀', y₀]; field_simp [hZs₀.ne', hZtot.ne'])
  · intro s _ hsne
    have hpre : (fun x : {x : Fin d → Bool // x ∈ bernoulliSlice d s.1} ↦ (⟨x.1,
        mem_boundedBernoulliSlice.mpr ((mem_bernoulliSlice.mp x.2).le.trans
          ((Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2)).trans (min_le_left k d)))⟩ :
        {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k})) ⁻¹' {y} = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hxy; have hcard := mem_bernoulliSlice.mp x.2
      rw [congrArg Subtype.val hxy] at hcard; exact hsne (Subtype.ext hcard.symm)
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y), hpre,
      measure_empty, mul_zero]
  · intro hnot; exact absurd (Finset.mem_attach _ s₀') hnot

/-- Mixture decomposition of `boundedBernoulliSliceGibbsMeasure` over `Finset.range (k + 1)` when
`k ≤ d`. -/
theorem boundedBernoulliSliceGibbsMeasure_eq_sum_of_le {d k : ℕ} (hk : k ≤ d) (β : ℝ)
    (f : (Fin d → Bool) → ℝ) :
    boundedBernoulliSliceGibbsMeasure d k β f =
      ∑ s ∈ (Finset.range (k + 1)).attach,
        ENNReal.ofReal (bernoulliSlicePartition d s.1 β f /
          ∑ j ∈ Finset.range (k + 1), bernoulliSlicePartition d j β f) •
          (bernoulliSliceGibbsMeasure d s.1
            ((Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2)).trans hk) β f).map
            (fun x ↦ ⟨x.1, mem_boundedBernoulliSlice.mpr
              ((mem_bernoulliSlice.mp x.2).le.trans
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2)))⟩) := by
  rw [boundedBernoulliSliceGibbsMeasure_eq_sum]
  ext A hA
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) hA]
  refine Finset.sum_bij
    (fun s _ ↦ ⟨s.1, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2)).trans (min_le_left k d)))⟩)
    (fun s _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun s _ ↦ ⟨⟨s.1, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      (le_min (Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2))
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp s.2)).trans hk)))⟩,
      Finset.mem_attach _ _, rfl⟩)
    fun s _ ↦ ?_
  congr 2
  simp only [min_eq_left hk]

end SliceGibbsMeasures

/-! ### 3. Fixed- and Bounded-Magnetization Ising Models, Conditioning, and Diagonal Invariance -/

section SliceIsingModels

/-- Negated Ising Hamiltonian $-H_{J, h}(\omega)$. -/
def isingNegHamiltonian {V : Type*} [Fintype V] (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : ℝ := -isingHamiltonian J h ω

/-- Definitional unfolding of `isingNegHamiltonian`. -/
theorem isingNegHamiltonian_def {V : Type*} [Fintype V] (J : Matrix V V ℝ) (h : V → ℝ) :
    isingNegHamiltonian J h = fun ω ↦ -isingHamiltonian J h ω := by rfl

/-- Pointwise evaluation of `isingNegHamiltonian`. -/
@[simp, grind =] theorem isingNegHamiltonian_apply {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (h : V → ℝ) (ω : V → Bool) : isingNegHamiltonian J h ω = -isingHamiltonian J h ω := by rfl

/-- Explicit quadratic-plus-linear expansion of `isingNegHamiltonian`. -/
theorem isingNegHamiltonian_eq {V : Type*} [Fintype V] (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) :
    isingNegHamiltonian J h ω =
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) +
        ∑ i : V, h i * isingSpin (ω i) := by
  rw [isingNegHamiltonian_apply, isingHamiltonian_def]; ring

/-- At zero field `h = 0`, `isingNegHamiltonian J 0` coincides with `skMatrixHamiltonian J`. -/
theorem isingNegHamiltonian_zero_field {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (ω : V → Bool) : isingNegHamiltonian J 0 ω = skMatrixHamiltonian J ω := by
  rw [isingNegHamiltonian_apply, skMatrixHamiltonian_eq_neg_isingHamiltonian]

/-- `gibbsExpWeight β (isingNegHamiltonian J h)` coincides with `isingBoltzmannWeight β J h`. -/
theorem gibbsExpWeight_isingNegHamiltonian {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    gibbsExpWeight β (isingNegHamiltonian J h) ω = isingBoltzmannWeight β J h ω := by
  rw [gibbsExpWeight_apply, isingBoltzmannWeight_def, isingNegHamiltonian_apply, mul_neg, neg_mul]

/-- `gibbsExpMeasure β (isingNegHamiltonian J h)` coincides with `isingGibbsMeasure β J h`. -/
theorem gibbsExpMeasure_isingNegHamiltonian {V : Type*} [Fintype V] [DecidableEq V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) :
    gibbsExpMeasure β (isingNegHamiltonian J h) = isingGibbsMeasure β J h := by
  have hpart : gibbsExpPartition β (isingNegHamiltonian J h) = isingPartition β J h := by
    rw [gibbsExpPartition_def]
    exact (tsum_fintype (gibbsExpWeight β (isingNegHamiltonian J h))).symm.trans
      (by rw [isingPartition_eq_tsum]; congr 1; funext ω
          exact gibbsExpWeight_isingNegHamiltonian β J h ω)
  refine Measure.ext_iff_singleton.mpr fun ω ↦ ?_
  rw [gibbsExpMeasure_singleton, isingGibbsMeasure_singleton,
    gibbsExpWeight_isingNegHamiltonian, hpart]

/-- Fixed-magnetization Ising Gibbs probability measure on `bernoulliSlice d k`. -/
def isingSliceGibbsMeasure (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    Measure {x : Fin d → Bool // x ∈ bernoulliSlice d k} :=
  bernoulliSliceGibbsMeasure d k hk β (isingNegHamiltonian J h)

/-- Definitional unfolding of `isingSliceGibbsMeasure`. -/
theorem isingSliceGibbsMeasure_def (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    isingSliceGibbsMeasure d k hk β J h =
      bernoulliSliceGibbsMeasure d k hk β (isingNegHamiltonian J h) := by rfl

/-- `isingSliceGibbsMeasure` is a probability measure whenever `k ≤ d`. -/
instance instIsProbabilityMeasureIsingSliceGibbsMeasure (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    IsProbabilityMeasure (isingSliceGibbsMeasure d k hk β J h) := by
  rw [isingSliceGibbsMeasure_def]; infer_instance

/-- Real singleton mass under `isingSliceGibbsMeasure`. -/
@[simp, grind =] theorem isingSliceGibbsMeasure_real_singleton (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ)
    (x : {x : Fin d → Bool // x ∈ bernoulliSlice d k}) :
    (isingSliceGibbsMeasure d k hk β J h).real {x} =
      isingBoltzmannWeight β J h x.1 / bernoulliSlicePartition d k β (isingNegHamiltonian J h) := by
  rw [isingSliceGibbsMeasure_def, bernoulliSliceGibbsMeasure_real_singleton,
    gibbsExpWeight_isingNegHamiltonian]

/-- `ℝ≥0∞` singleton mass under `isingSliceGibbsMeasure`. -/
@[simp, grind =] theorem isingSliceGibbsMeasure_singleton (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ)
    (x : {x : Fin d → Bool // x ∈ bernoulliSlice d k}) :
    isingSliceGibbsMeasure d k hk β J h {x} =
      ENNReal.ofReal (isingBoltzmannWeight β J h x.1 /
        bernoulliSlicePartition d k β (isingNegHamiltonian J h)) := by
  rw [isingSliceGibbsMeasure_def, bernoulliSliceGibbsMeasure_singleton,
    gibbsExpWeight_isingNegHamiltonian]

/-- Fixed-size subset Ising Gibbs probability measure on `SliceSubset (Fin d) k`. -/
def isingSliceSubsetGibbsMeasure (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) : Measure (SliceSubset (Fin d) k) :=
  sliceSubsetGibbsMeasure k (by simpa using hk) β (fun S ↦ isingNegHamiltonian J h (finsetToBool S))

/-- Definitional unfolding of `isingSliceSubsetGibbsMeasure`. -/
theorem isingSliceSubsetGibbsMeasure_def (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    isingSliceSubsetGibbsMeasure d k hk β J h =
      sliceSubsetGibbsMeasure k (by simpa using hk) β
        (fun S ↦ isingNegHamiltonian J h (finsetToBool S)) := by rfl

/-- `isingSliceSubsetGibbsMeasure` is a probability measure whenever `k ≤ d`. -/
instance instIsProbabilityMeasureIsingSliceSubsetGibbsMeasure (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    IsProbabilityMeasure (isingSliceSubsetGibbsMeasure d k hk β J h) := by
  rw [isingSliceSubsetGibbsMeasure_def]; infer_instance

private lemma sliceSubsetPartition_ising_eq (d k : ℕ) (β : ℝ) (J : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) :
    gibbsExpPartition β
        (fun S : SliceSubset (Fin d) k ↦ isingNegHamiltonian J h (finsetToBool S.1)) =
      bernoulliSlicePartition d k β (isingNegHamiltonian J h) := by
  rw [bernoulliSlicePartition_def, gibbsExpPartition_def, gibbsExpPartition_def]
  exact Fintype.sum_equiv (sliceSubsetEquivBernoulliSlice d k) _ _ fun S ↦ by simp

/-- Real singleton mass under `isingSliceSubsetGibbsMeasure`. -/
@[simp, grind =] theorem isingSliceSubsetGibbsMeasure_real_singleton (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) (S : SliceSubset (Fin d) k) :
    (isingSliceSubsetGibbsMeasure d k hk β J h).real {S} =
      isingBoltzmannWeight β J h (finsetToBool S.1) /
        bernoulliSlicePartition d k β (isingNegHamiltonian J h) := by
  rw [isingSliceSubsetGibbsMeasure_def, sliceSubsetGibbsMeasure_real_singleton,
    sliceSubsetPartition_ising_eq]; simp [isingBoltzmannWeight_def]

/-- `ℝ≥0∞` singleton mass under `isingSliceSubsetGibbsMeasure`. -/
@[simp, grind =] theorem isingSliceSubsetGibbsMeasure_singleton (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) (S : SliceSubset (Fin d) k) :
    isingSliceSubsetGibbsMeasure d k hk β J h {S} =
      ENNReal.ofReal (isingBoltzmannWeight β J h (finsetToBool S.1) /
        bernoulliSlicePartition d k β (isingNegHamiltonian J h)) := by
  rw [isingSliceSubsetGibbsMeasure_def, sliceSubsetGibbsMeasure_singleton,
    sliceSubsetPartition_ising_eq]; simp [isingBoltzmannWeight_def]

/-- `isingSliceSubsetGibbsMeasure` equals the pushforward of `isingSliceGibbsMeasure`
along `(sliceSubsetEquivBernoulliSlice d k).symm`. -/
theorem isingSliceSubsetGibbsMeasure_eq_map_symm (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    isingSliceSubsetGibbsMeasure d k hk β J h =
      (isingSliceGibbsMeasure d k hk β J h).map (sliceSubsetEquivBernoulliSlice d k).symm := by
  let e := sliceSubsetEquivBernoulliSlice d k
  refine Measure.ext_iff_singleton.mpr fun S ↦ ?_
  have hpre : e.symm ⁻¹' ({S} : Set (SliceSubset (Fin d) k)) = {e S} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact e.symm_apply_eq
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton S), hpre,
    isingSliceSubsetGibbsMeasure_singleton, isingSliceGibbsMeasure_singleton]
  simp [e]

/-- Pushing `isingSliceSubsetGibbsMeasure` forward along `sliceSubsetEquivBernoulliSlice d k`
recovers `isingSliceGibbsMeasure`. -/
theorem map_sliceSubsetEquivBernoulliSlice_isingSliceSubsetGibbsMeasure (d k : ℕ) (hk : k ≤ d)
    (β : ℝ) (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    (isingSliceSubsetGibbsMeasure d k hk β J h).map (sliceSubsetEquivBernoulliSlice d k) =
      isingSliceGibbsMeasure d k hk β J h := by
  rw [isingSliceSubsetGibbsMeasure_eq_map_symm,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]; simp

/-- Bounded-magnetization Ising Gibbs probability measure on `boundedBernoulliSlice d k`. -/
def isingBoundedGibbsMeasure (d k : ℕ) (β : ℝ) (J : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) : Measure {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k} :=
  boundedBernoulliSliceGibbsMeasure d k β (isingNegHamiltonian J h)

/-- Definitional unfolding of `isingBoundedGibbsMeasure`. -/
theorem isingBoundedGibbsMeasure_def (d k : ℕ) (β : ℝ) (J : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) :
    isingBoundedGibbsMeasure d k β J h =
      boundedBernoulliSliceGibbsMeasure d k β (isingNegHamiltonian J h) := by rfl

/-- `isingBoundedGibbsMeasure` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureIsingBoundedGibbsMeasure (d k : ℕ) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    IsProbabilityMeasure (isingBoundedGibbsMeasure d k β J h) := by
  rw [isingBoundedGibbsMeasure_def]; infer_instance

/-- Real singleton mass under `isingBoundedGibbsMeasure`. -/
@[simp, grind =] theorem isingBoundedGibbsMeasure_real_singleton (d k : ℕ) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ)
    (x : {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k}) :
    (isingBoundedGibbsMeasure d k β J h).real {x} =
      isingBoltzmannWeight β J h x.1 /
        boundedBernoulliSlicePartition d k β (isingNegHamiltonian J h) := by
  rw [isingBoundedGibbsMeasure_def, boundedBernoulliSliceGibbsMeasure_real_singleton,
    gibbsExpWeight_isingNegHamiltonian]

/-- `ℝ≥0∞` singleton mass under `isingBoundedGibbsMeasure`. -/
@[simp, grind =] theorem isingBoundedGibbsMeasure_singleton (d k : ℕ) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ)
    (x : {x : Fin d → Bool // x ∈ boundedBernoulliSlice d k}) :
    isingBoundedGibbsMeasure d k β J h {x} =
      ENNReal.ofReal (isingBoltzmannWeight β J h x.1 /
        boundedBernoulliSlicePartition d k β (isingNegHamiltonian J h)) := by
  rw [isingBoundedGibbsMeasure_def, boundedBernoulliSliceGibbsMeasure_singleton,
    gibbsExpWeight_isingNegHamiltonian]

/-- Conditioning `isingGibbsMeasure β J h` on `bernoulliSlice d k` equals the pushforward of
`isingSliceGibbsMeasure d k hk β J h` along `Subtype.val`. -/
theorem cond_isingGibbsMeasure_bernoulliSlice (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    (isingGibbsMeasure β J h)[|(bernoulliSlice d k : Set (Fin d → Bool))] =
      (isingSliceGibbsMeasure d k hk β J h).map Subtype.val := by
  obtain ⟨x₀, hx₀⟩ := nonempty_bernoulliSlice_of_le hk
  rw [← gibbsExpMeasure_isingNegHamiltonian,
    cond_gibbsExpMeasure_finset (bernoulliSlice d k) ⟨x₀, hx₀⟩ β (isingNegHamiltonian J h)]; rfl

/-- Conditioning `isingGibbsMeasure β J h` on `boundedBernoulliSlice d k` equals the pushforward of
`isingBoundedGibbsMeasure d k β J h` along `Subtype.val`. -/
theorem cond_isingGibbsMeasure_boundedBernoulliSlice (d k : ℕ) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    (isingGibbsMeasure β J h)[|(boundedBernoulliSlice d k : Set (Fin d → Bool))] =
      (isingBoundedGibbsMeasure d k β J h).map Subtype.val := by
  obtain ⟨x₀, hx₀⟩ := instNonemptyBoundedBernoulliSlice d k
  rw [← gibbsExpMeasure_isingNegHamiltonian,
    cond_gibbsExpMeasure_finset (boundedBernoulliSlice d k) ⟨x₀, hx₀⟩ β (isingNegHamiltonian J h)]
  rfl

/-- Adding `Matrix.diagonal c` to `J` shifts `isingNegHamiltonian` by `(1 / 2 : ℝ) * ∑ i, c i`. -/
theorem isingNegHamiltonian_add_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (c : V → ℝ) (h : V → ℝ) (ω : V → Bool) :
    isingNegHamiltonian (J + Matrix.diagonal c) h ω =
      isingNegHamiltonian J h ω + (1 / 2 : ℝ) * ∑ i : V, c i := by
  simp only [isingNegHamiltonian_eq, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have hdiag : (∑ i : V, ∑ j : V, Matrix.diagonal c i j * isingSpin (ω i) * isingSpin (ω j)) =
      ∑ i : V, c i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]; rw [mul_assoc, ← sq, isingSpin_sq, mul_one]
    · intro j _ hji; simp [Matrix.diagonal_apply_ne c hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag]; ring

/-- Diagonal invariance of `isingGibbsMeasure`. -/
theorem isingGibbsMeasure_add_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J : Matrix V V ℝ) (c : V → ℝ) (h : V → ℝ) :
    isingGibbsMeasure β (J + Matrix.diagonal c) h = isingGibbsMeasure β J h := by
  rw [← gibbsExpMeasure_isingNegHamiltonian, ← gibbsExpMeasure_isingNegHamiltonian,
    funext (isingNegHamiltonian_add_diagonal J c h), gibbsExpMeasure_add_const]

/-- Diagonal invariance of `isingSliceGibbsMeasure`. -/
theorem isingSliceGibbsMeasure_add_diagonal (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (h : Fin d → ℝ) :
    isingSliceGibbsMeasure d k hk β (J + Matrix.diagonal c) h =
      isingSliceGibbsMeasure d k hk β J h := by
  rw [isingSliceGibbsMeasure_def, funext (isingNegHamiltonian_add_diagonal J c h),
    bernoulliSliceGibbsMeasure_add_const]; rfl

/-- Diagonal invariance of `isingSliceSubsetGibbsMeasure`. -/
theorem isingSliceSubsetGibbsMeasure_add_diagonal (d k : ℕ) (hk : k ≤ d) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (h : Fin d → ℝ) :
    isingSliceSubsetGibbsMeasure d k hk β (J + Matrix.diagonal c) h =
      isingSliceSubsetGibbsMeasure d k hk β J h := by
  rw [isingSliceSubsetGibbsMeasure_eq_map_symm, isingSliceSubsetGibbsMeasure_eq_map_symm,
    isingSliceGibbsMeasure_add_diagonal]

/-- Diagonal invariance of `isingBoundedGibbsMeasure`. -/
theorem isingBoundedGibbsMeasure_add_diagonal (d k : ℕ) (β : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (h : Fin d → ℝ) :
    isingBoundedGibbsMeasure d k β (J + Matrix.diagonal c) h =
      isingBoundedGibbsMeasure d k β J h := by
  rw [isingBoundedGibbsMeasure_def, funext (isingNegHamiltonian_add_diagonal J c h),
    boundedBernoulliSliceGibbsMeasure_add_const]; rfl

end SliceIsingModels

/-! ### 4. Normalized Wishart / Hopfield Gram Ensemble -/

section WishartHopfieldEnsemble

/-- Normalized Wishart / Hopfield Gram matrix $W(G) = \frac{1}{n} G^\top G$. -/
def wishartNormalizedGram {n d : ℕ} (G : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹ : ℝ) • (Gᵀ * G)

/-- Definitional unfolding of `wishartNormalizedGram`. -/
theorem wishartNormalizedGram_def {n d : ℕ} (G : Matrix (Fin n) (Fin d) ℝ) :
    wishartNormalizedGram G = ((n : ℝ)⁻¹ : ℝ) • (Gᵀ * G) := by rfl

/-- Entrywise evaluation of `wishartNormalizedGram`. -/
@[simp, grind =] theorem wishartNormalizedGram_apply {n d : ℕ} (G : Matrix (Fin n) (Fin d) ℝ)
    (i j : Fin d) : wishartNormalizedGram G i j = (n : ℝ)⁻¹ * ∑ k : Fin n, G k i * G k j := by
  simp [wishartNormalizedGram_def, Matrix.mul_apply]

/-- Every normalized Wishart / Hopfield Gram matrix is positive semidefinite. -/
theorem posSemidef_wishartNormalizedGram {n d : ℕ} (G : Matrix (Fin n) (Fin d) ℝ) :
    (wishartNormalizedGram G).PosSemidef := by
  rw [wishartNormalizedGram_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self G).smul (by positivity)

/-- Every normalized Wishart / Hopfield Gram matrix is Hermitian (`IsHermitian`). -/
theorem isHermitian_wishartNormalizedGram {n d : ℕ} (G : Matrix (Fin n) (Fin d) ℝ) :
    (wishartNormalizedGram G).IsHermitian := (posSemidef_wishartNormalizedGram G).isHermitian

/-- Every normalized Wishart / Hopfield Gram matrix is symmetric (`IsSymm`). -/
theorem isSymm_wishartNormalizedGram {n d : ℕ} (G : Matrix (Fin n) (Fin d) ℝ) :
    (wishartNormalizedGram G).IsSymm := (isHermitian_wishartNormalizedGram G).isSymm

/-- Continuity of `wishartNormalizedGram` on `Matrix (Fin n) (Fin d) ℝ`. -/
@[fun_prop] theorem continuous_wishartNormalizedGram {n d : ℕ} :
    Continuous (wishartNormalizedGram (n := n) (d := d)) := by
  rw [show (wishartNormalizedGram (n := n) (d := d)) =
      fun G : Matrix (Fin n) (Fin d) ℝ ↦ ((n : ℝ)⁻¹ : ℝ) • (Gᵀ * G) from
    funext wishartNormalizedGram_def]
  have hid : Continuous (fun G : Matrix (Fin n) (Fin d) ℝ ↦ G) := continuous_id
  exact (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin d) ℝ ↦ (n : ℝ)⁻¹).smul
    (hid.matrix_transpose.matrix_mul hid)

/-- Measurability of `wishartNormalizedGram` on `Matrix (Fin n) (Fin d) ℝ`. -/
@[fun_prop] theorem measurable_wishartNormalizedGram {n d : ℕ} :
    Measurable (wishartNormalizedGram (n := n) (d := d)) :=
  continuous_wishartNormalizedGram.measurable

/-- The Hopfield / normalized Wishart random coupling matrix law on `Matrix (Fin d) (Fin d) ℝ`. -/
def hopfieldMatrixMeasure (n d : ℕ) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (TauCeti.Probability.stdGaussianMatrix n d).map wishartNormalizedGram

/-- Definitional unfolding of `hopfieldMatrixMeasure`. -/
theorem hopfieldMatrixMeasure_def (n d : ℕ) :
    hopfieldMatrixMeasure n d =
      (TauCeti.Probability.stdGaussianMatrix n d).map wishartNormalizedGram := by rfl

/-- `hopfieldMatrixMeasure n d` is a probability measure for all `n, d : ℕ`. -/
instance instIsProbabilityMeasureHopfieldMatrixMeasure (n d : ℕ) :
    IsProbabilityMeasure (hopfieldMatrixMeasure n d) := by
  rw [hopfieldMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_wishartNormalizedGram.aemeasurable).mpr inferInstance

private lemma isClosed_isSymm (d : ℕ) : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm} :=
  isClosed_eq (continuous_id : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ A).matrix_transpose
    continuous_id

private lemma isClosed_posSemidef (d : ℕ) :
    IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef} := by
  rw [show {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef} =
      {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm} ∩
        ⋂ x : Fin d → ℝ, {A : Matrix (Fin d) (Fin d) ℝ | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} by
    ext A; simp only [Set.mem_inter_iff, Set.mem_iInter, Matrix.posSemidef_iff_dotProduct_mulVec,
      ← Matrix.isHermitian_iff_isSymm]; rfl]
  refine (isClosed_isSymm d).inter (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  simp only [dotProduct, Matrix.mulVec, star_trivial]; fun_prop

/-- A random matrix drawn from `hopfieldMatrixMeasure n d` is almost surely symmetric. -/
theorem ae_isSymm_hopfieldMatrixMeasure (n d : ℕ) :
    ∀ᵐ A ∂hopfieldMatrixMeasure n d, A.IsSymm := by
  rw [hopfieldMatrixMeasure_def,
    ae_map_iff measurable_wishartNormalizedGram.aemeasurable (isClosed_isSymm d).measurableSet]
  exact ae_of_all _ isSymm_wishartNormalizedGram

/-- A random matrix drawn from `hopfieldMatrixMeasure n d` is almost surely Hermitian. -/
theorem ae_isHermitian_hopfieldMatrixMeasure (n d : ℕ) :
    ∀ᵐ A ∂hopfieldMatrixMeasure n d, A.IsHermitian :=
  (ae_isSymm_hopfieldMatrixMeasure n d).mono fun _ hA ↦ Matrix.isHermitian_iff_isSymm.mpr hA

/-- A random matrix drawn from `hopfieldMatrixMeasure n d` is almost surely positive
semidefinite. -/
theorem ae_posSemidef_hopfieldMatrixMeasure (n d : ℕ) :
    ∀ᵐ A ∂hopfieldMatrixMeasure n d, A.PosSemidef := by
  rw [hopfieldMatrixMeasure_def,
    ae_map_iff measurable_wishartNormalizedGram.aemeasurable (isClosed_posSemidef d).measurableSet]
  exact ae_of_all _ posSemidef_wishartNormalizedGram

/-- Entrywise expectation of `hopfieldMatrixMeasure n d` for `0 < n`:
$\mathbb{E}[A_{i, j}] = \delta_{i, j}$. -/
theorem integral_apply_hopfieldMatrixMeasure {n : ℕ} (hn : 0 < n) (d : ℕ) (i j : Fin d) :
    ∫ A, A i j ∂hopfieldMatrixMeasure n d = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [hopfieldMatrixMeasure_def, integral_map measurable_wishartNormalizedGram.aemeasurable
    (Matrix.measurable_apply (i := i) (j := j)).aestronglyMeasurable]
  have hid : Continuous (fun G : Matrix (Fin n) (Fin d) ℝ ↦ G) := continuous_id
  have hcont : Continuous (fun H : Matrix (Fin d) (Fin n) ℝ ↦ (n : ℝ)⁻¹ * (H * Hᵀ) i j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  rw [show (fun G : Matrix (Fin n) (Fin d) ℝ ↦ wishartNormalizedGram G i j) =
      fun G : Matrix (Fin n) (Fin d) ℝ ↦ (n : ℝ)⁻¹ * (Gᵀ * (Gᵀ)ᵀ) i j from funext fun G ↦ by
        simp only [wishartNormalizedGram_def, Matrix.smul_apply, smul_eq_mul,
          Matrix.transpose_transpose],
    ← integral_map hid.matrix_transpose.measurable.aemeasurable hcont.aestronglyMeasurable,
    TauCeti.Probability.map_transpose_stdGaussianMatrix, integral_const_mul,
    TauCeti.Probability.integral_mul_transpose_stdGaussianMatrix]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp

/-- Quadratic-form expectation under `hopfieldMatrixMeasure n d` for `0 < n`:
$\mathbb{E}[x^\top A x] = \|x\|_2^2$. -/
theorem integral_dotProduct_mulVec_hopfieldMatrixMeasure {n : ℕ} (hn : 0 < n) (d : ℕ)
    (x : Fin d → ℝ) :
    ∫ A, x ⬝ᵥ (A *ᵥ x) ∂hopfieldMatrixMeasure n d = x ⬝ᵥ x := by
  have hquad_meas : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ x ⬝ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  rw [hopfieldMatrixMeasure_def,
    integral_map measurable_wishartNormalizedGram.aemeasurable hquad_meas.aestronglyMeasurable]
  have hid : Continuous (fun G : Matrix (Fin n) (Fin d) ℝ ↦ G) := continuous_id
  have hcont : Continuous (fun H : Matrix (Fin d) (Fin n) ℝ ↦
      (n : ℝ)⁻¹ * (x ⬝ᵥ ((H * Hᵀ) *ᵥ x))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  rw [show (fun G : Matrix (Fin n) (Fin d) ℝ ↦ x ⬝ᵥ (wishartNormalizedGram G *ᵥ x)) =
      fun G : Matrix (Fin n) (Fin d) ℝ ↦ (n : ℝ)⁻¹ * (x ⬝ᵥ ((Gᵀ * (Gᵀ)ᵀ) *ᵥ x)) from
        funext fun G ↦ by simp only [wishartNormalizedGram_def, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, Matrix.transpose_transpose],
    ← integral_map hid.matrix_transpose.measurable.aemeasurable hcont.aestronglyMeasurable,
    TauCeti.Probability.map_transpose_stdGaussianMatrix, integral_const_mul,
    TauCeti.Probability.integral_dotProduct_mul_transpose_mulVec_stdGaussianMatrix]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp

end WishartHopfieldEnsemble

/-! ### 5. Concrete `d = 2, k = 1` Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `d = 2, k = 1` witness verifying non-vacuity and nontriviality of
`isingSliceGibbsMeasure`, diagonal invariance under `Matrix.diagonal c` with `c ≠ 0`, the convex
mixture decomposition of `isingBoundedGibbsMeasure`, and `hopfieldMatrixMeasure 2 2`. -/
theorem exists_fin2_sliceIsing_hopfield_witness :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (c h : Fin 2 → ℝ)
      (ω₁ ω₂ : {x : Fin 2 → Bool // x ∈ bernoulliSlice 2 1}) (w₀ w₁ : ℝ),
      J 0 1 ≠ 0 ∧ h 0 ≠ h 1 ∧ c ≠ 0 ∧ ω₁ ≠ ω₂ ∧
      0 < (isingSliceGibbsMeasure 2 1 (by decide) 1 J h).real {ω₁} ∧
      (isingSliceGibbsMeasure 2 1 (by decide) 1 J h).real {ω₁} ≠
        (isingSliceGibbsMeasure 2 1 (by decide) 1 J h).real {ω₂} ∧
      isingSliceGibbsMeasure 2 1 (by decide) 1 (J + Matrix.diagonal c) h =
        isingSliceGibbsMeasure 2 1 (by decide) 1 J h ∧
      isingBoundedGibbsMeasure 2 1 1 (J + Matrix.diagonal c) h =
        isingBoundedGibbsMeasure 2 1 1 J h ∧
      0 < w₀ ∧ 0 < w₁ ∧ w₀ + w₁ = 1 ∧
      isingBoundedGibbsMeasure 2 1 1 J h =
        ENNReal.ofReal w₀ • (isingSliceGibbsMeasure 2 0 (by decide) 1 J h).map
          (fun x ↦ ⟨x.1, mem_boundedBernoulliSlice.mpr
            ((mem_bernoulliSlice.mp x.2).le.trans (by decide))⟩) +
        ENNReal.ofReal w₁ • (isingSliceGibbsMeasure 2 1 (by decide) 1 J h).map
          (fun x ↦ ⟨x.1, mem_boundedBernoulliSlice.mpr
            ((mem_bernoulliSlice.mp x.2).le.trans (by decide))⟩) ∧
      (∀ᵐ A ∂hopfieldMatrixMeasure 2 2, A.IsSymm ∧ A.PosSemidef) ∧
      (∫ A, A 0 0 ∂hopfieldMatrixMeasure 2 2) = 1 ∧
      (∫ A, A 0 1 ∂hopfieldMatrixMeasure 2 2) = 0 ∧
      (∫ A, (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ (fun _ ↦ 1)) ∂hopfieldMatrixMeasure 2 2) = 2 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else -5
  let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let ω₁ : {x : Fin 2 → Bool // x ∈ bernoulliSlice 2 1} :=
    ⟨fun i ↦ decide (i = 0), by rw [mem_bernoulliSlice]; decide⟩
  let ω₂ : {x : Fin 2 → Bool // x ∈ bernoulliSlice 2 1} :=
    ⟨fun i ↦ decide (i = 1), by rw [mem_bernoulliSlice]; decide⟩
  let Z₀ := bernoulliSlicePartition 2 0 1 (isingNegHamiltonian J h)
  let Z₁ := bernoulliSlicePartition 2 1 1 (isingNegHamiltonian J h)
  let Ztot := Z₀ + Z₁; let w₀ := Z₀ / Ztot; let w₁ := Z₁ / Ztot
  have hZ₀_pos : 0 < Z₀ := bernoulliSlicePartition_pos (by decide) 1 (isingNegHamiltonian J h)
  have hZ₁_pos : 0 < Z₁ := bernoulliSlicePartition_pos (by decide) 1 (isingNegHamiltonian J h)
  have hZtot_pos : 0 < Ztot := add_pos hZ₀_pos hZ₁_pos
  have hne_prob : (isingSliceGibbsMeasure 2 1 (by decide) 1 J h).real {ω₁} ≠
      (isingSliceGibbsMeasure 2 1 (by decide) 1 J h).real {ω₂} := by
    rw [isingSliceGibbsMeasure_real_singleton, isingSliceGibbsMeasure_real_singleton]
    intro heq
    have hexp := Real.exp_injective ((div_left_inj₀ hZ₁_pos.ne').mp heq)
    simp [isingHamiltonian_def, J, h, ω₁, ω₂, Fin.sum_univ_two] at hexp; norm_num at hexp
  have hmix : isingBoundedGibbsMeasure 2 1 1 J h =
      ENNReal.ofReal w₀ • (isingSliceGibbsMeasure 2 0 (by decide) 1 J h).map
        (fun x ↦ ⟨x.1, mem_boundedBernoulliSlice.mpr
          ((mem_bernoulliSlice.mp x.2).le.trans (by decide))⟩) +
      ENNReal.ofReal w₁ • (isingSliceGibbsMeasure 2 1 (by decide) 1 J h).map
        (fun x ↦ ⟨x.1, mem_boundedBernoulliSlice.mpr
          ((mem_bernoulliSlice.mp x.2).le.trans (by decide))⟩) := by
    rw [isingBoundedGibbsMeasure_def, boundedBernoulliSliceGibbsMeasure_eq_sum_of_le (by decide)]
    have hsum2 : (∑ j ∈ Finset.range (1 + 1),
        bernoulliSlicePartition 2 j 1 (isingNegHamiltonian J h)) = Ztot := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp_rw [hsum2]
    have h2 : (Finset.range (1 + 1)).attach = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    rw [h2, Finset.sum_pair (by decide)]; rfl
  refine ⟨J, c, h, ω₁, ω₂, w₀, w₁, by norm_num [J], by norm_num [h],
    fun hz ↦ by have := congrFun hz 0; norm_num [c] at this,
    fun heq ↦ by have := congrFun (congrArg Subtype.val heq) 0; norm_num [ω₁, ω₂] at this,
    by rw [isingSliceGibbsMeasure_real_singleton]
       exact div_pos (isingBoltzmannWeight_pos 1 J h ω₁.1) hZ₁_pos,
    hne_prob, isingSliceGibbsMeasure_add_diagonal 2 1 (by decide) 1 J c h,
    isingBoundedGibbsMeasure_add_diagonal 2 1 1 J c h,
    div_pos hZ₀_pos hZtot_pos, div_pos hZ₁_pos hZtot_pos,
    by rw [← add_div]; exact div_self hZtot_pos.ne', hmix,
    (ae_isSymm_hopfieldMatrixMeasure 2 2).and (ae_posSemidef_hopfieldMatrixMeasure 2 2),
    by simpa using integral_apply_hopfieldMatrixMeasure (by decide) 2 0 0,
    by simpa using integral_apply_hopfieldMatrixMeasure (by decide) 2 0 1,
    by rw [integral_dotProduct_mulVec_hopfieldMatrixMeasure (by decide) 2]; simp [dotProduct]⟩

end Witnesses

end ProbabilityTheory
