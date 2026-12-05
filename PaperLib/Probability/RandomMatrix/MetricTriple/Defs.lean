module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Metric Triples, Isomorphisms, and Matrix Distributions

This module defines metric triples (Polish metric spaces equipped with atomless, fully supported
Borel probability measures), isomorphisms of metric triples (measure-preserving bijective
isometries), the infinite distance matrix map, and the matrix distribution on infinite real
matrices, together with its invariance under isomorphism and simultaneous row-column permutations
by `Equiv.Perm ℕ`.

## Main declarations

* `PaperLib.MeasureTheory.MetricTriple`: a Polish metric space equipped with a continuous
  (`NullSingletonClass`), non-degenerate (`Measure.IsOpenPosMeasure`) Borel probability measure.
* `PaperLib.MeasureTheory.MetricTriple.ofSupportEqUniv`: constructor from full topological support.
* `PaperLib.MeasureTheory.MetricTriple.Iso` (`τ₁ ≃ₘₜ τ₂`): measure-preserving bijective isometries
  between metric triples, with groupoid operations (`refl`, `symm`, `trans`) and `@[simp]` API.
* `PaperLib.MeasureTheory.MetricTriple.sampleMeasure`: the infinite product probability measure
  `μ^ℕ` on `ℕ → τ`.
* `PaperLib.MeasureTheory.MetricTriple.distanceMatrixMap`: the continuous map sending a sequence
  `ω : ℕ → τ` to the infinite symmetric matrix `(dist (ω i) (ω j))_{i, j : ℕ}`.
* `PaperLib.MeasureTheory.MetricTriple.matrixDistribution`: the pushforward Borel probability
  measure of `sampleMeasure` under `distanceMatrixMap`.
* `PaperLib.MeasureTheory.MetricTriple.Iso.matrixDistribution_eq` and
  `PaperLib.MeasureTheory.MetricTriple.map_submatrix_matrixDistribution`: invariance of the matrix
  distribution under metric-triple isomorphism and under simultaneous permutations of rows and
  columns by `Equiv.Perm ℕ`.
* `PaperLib.MeasureTheory.gaussianMetricTriple`,
  `PaperLib.MeasureTheory.unitIntervalMetricTriple`,
  `PaperLib.MeasureTheory.isEmpty_iso_unitInterval_gaussian`: concrete non-degenerate metric
  triples and a non-isomorphism separation witness.

## References

* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, 2007,
  doi:10.1007/978-0-8176-4583-0.
* A. M. Vershik, *The universal Urysohn space, Gromov metric triples and random metrics on the
  natural numbers*, Russian Math. Surveys **53** (1998), no. 5, 921–928,
  doi:10.1070/rm1998v053n05abeh000069.
* A. M. Vershik, *Random metric spaces and universality*, Russian Math. Surveys **59** (2004),
  no. 2, 259–295, doi:10.1070/rm2004v059n02abeh000718.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

universe u v w

/-- A **metric triple** `(X, μ, ρ)` consists of a complete separable metric (Polish) space `X`
equipped with its Borel `σ`-algebra and a Borel probability measure `μ` that is atomless
(`NullSingletonClass`) and non-degenerate (`Measure.IsOpenPosMeasure`, i.e. positive on every
nonempty open set). -/
structure MetricTriple : Type (u + 1) where
  /-- The underlying Polish metric space carrier. -/
  carrier : Type u
  /-- The metric space structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]
  /-- Completeness of `carrier`. -/
  [completeSpace : CompleteSpace carrier]
  /-- Separability of `carrier`. -/
  [separableSpace : TopologicalSpace.SeparableSpace carrier]
  /-- The measurable space structure on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Compatibility of the measurable structure with the Borel `σ`-algebra. -/
  [borelSpace : BorelSpace carrier]
  /-- The reference Borel probability measure. -/
  measure : Measure carrier
  /-- Probability measure witness for `measure`. -/
  [isProbabilityMeasure : IsProbabilityMeasure measure]
  /-- Atomlessness (`NullSingletonClass`) of `measure`. -/
  [nullSingletonClass : NullSingletonClass measure]
  /-- Full support (`IsOpenPosMeasure`) of `measure`. -/
  [isOpenPosMeasure : Measure.IsOpenPosMeasure measure]

namespace MetricTriple

/-- Coercion of a metric triple to its underlying Polish metric space carrier. -/
instance instCoeSort : CoeSort MetricTriple.{u} (Type u) := ⟨MetricTriple.carrier⟩

instance instMetricSpace (τ : MetricTriple.{u}) : MetricSpace τ := τ.metricSpace

instance instCompleteSpace (τ : MetricTriple.{u}) : CompleteSpace τ := τ.completeSpace

instance instSeparableSpace (τ : MetricTriple.{u}) : TopologicalSpace.SeparableSpace τ :=
  τ.separableSpace

instance instMeasurableSpace (τ : MetricTriple.{u}) : MeasurableSpace τ :=
  τ.measurableSpace

instance instBorelSpace (τ : MetricTriple.{u}) : BorelSpace τ := τ.borelSpace

instance instIsProbabilityMeasure (τ : MetricTriple.{u}) :
    IsProbabilityMeasure τ.measure :=
  τ.isProbabilityMeasure

instance instNullSingletonClass (τ : MetricTriple.{u}) :
    NullSingletonClass τ.measure :=
  τ.nullSingletonClass

instance instIsOpenPosMeasure (τ : MetricTriple.{u}) :
    Measure.IsOpenPosMeasure τ.measure :=
  τ.isOpenPosMeasure

/-- Construct a `MetricTriple` from a complete separable Borel metric space and an atomless Borel
probability measure whose topological support is the entire space. -/
def ofSupportEqUniv {X : Type u} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support = Set.univ) :
    MetricTriple.{u} where
  carrier := X
  measure := μ
  isOpenPosMeasure := ⟨fun _ hU ⟨x, hx⟩ ↦
    ((Measure.mem_support_iff_forall x).mp (hsupp ▸ Set.mem_univ x) _ (hU.mem_nhds hx)).ne'⟩

/-- The topological support of the measure of a metric triple is the entire space. -/
@[simp]
theorem support_eq_univ (τ : MetricTriple.{u}) : τ.measure.support = Set.univ :=
  Measure.support_eq_univ

/-- Every metric triple has nonempty carrier since its measure is a probability measure. -/
theorem nonempty (τ : MetricTriple.{u}) : Nonempty τ :=
  nonempty_of_isProbabilityMeasure τ.measure

/-! ### Isomorphisms of metric triples -/

/-- An **isomorphism** `T : τ₁ ≃ₘₜ τ₂` between two metric triples is a bijective isometry that
pushes the measure of `τ₁` forward to the measure of `τ₂`. -/
structure Iso (τ₁ : MetricTriple.{u}) (τ₂ : MetricTriple.{v}) : Type (max u v) where
  /-- The underlying bijective isometry. -/
  toIsometryEquiv : τ₁ ≃ᵢ τ₂
  /-- Preservation of the Borel probability measure under pushforward. -/
  map_measure_eq : Measure.map toIsometryEquiv τ₁.measure = τ₂.measure

/-- Scoped notation for isomorphisms between metric triples. -/
scoped[PaperLib.MeasureTheory] infixl:25 " ≃ₘₜ " => PaperLib.MeasureTheory.MetricTriple.Iso

namespace Iso

variable {τ₁ : MetricTriple.{u}} {τ₂ : MetricTriple.{v}} {τ₃ : MetricTriple.{w}}

/-- `EquivLike` instance for metric-triple isomorphisms via the underlying bijective isometry. -/
instance instEquivLike : EquivLike (τ₁ ≃ₘₜ τ₂) τ₁ τ₂ where
  coe e := e.toIsometryEquiv
  inv e := e.toIsometryEquiv.symm
  left_inv e := e.toIsometryEquiv.left_inv
  right_inv e := e.toIsometryEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    simp only [mk.injEq]
    exact DFunLike.coe_injective h

/-- Extensionality for metric-triple isomorphisms via pointwise equality. -/
@[ext]
theorem ext {e₁ e₂ : τ₁ ≃ₘₜ τ₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp]
theorem coe_toIsometryEquiv (e : τ₁ ≃ₘₜ τ₂) : ⇑e.toIsometryEquiv = e := rfl

@[simp]
theorem coe_symm_toIsometryEquiv (e : τ₁ ≃ₘₜ τ₂) :
    ⇑e.toIsometryEquiv.symm = EquivLike.inv e := rfl

/-- An isomorphism of metric triples is an isometry. -/
theorem isometry (e : τ₁ ≃ₘₜ τ₂) : Isometry e := e.toIsometryEquiv.isometry

/-- An isomorphism of metric triples preserves pairwise distances. -/
@[simp, grind =]
theorem dist_eq (e : τ₁ ≃ₘₜ τ₂) (x y : τ₁) : dist (e x) (e y) = dist x y :=
  e.toIsometryEquiv.dist_eq x y

/-- An isomorphism of metric triples is continuous. -/
@[fun_prop]
theorem continuous (e : τ₁ ≃ₘₜ τ₂) : Continuous e := e.toIsometryEquiv.continuous

/-- An isomorphism of metric triples is Borel measurable. -/
@[fun_prop]
theorem measurable (e : τ₁ ≃ₘₜ τ₂) : Measurable e := e.continuous.measurable

/-- Pushing forward `τ₁.measure` along an isomorphism `e : τ₁ ≃ₘₜ τ₂` yields `τ₂.measure`. -/
@[simp]
theorem map_measure (e : τ₁ ≃ₘₜ τ₂) : Measure.map e τ₁.measure = τ₂.measure :=
  e.map_measure_eq

/-- An isomorphism of metric triples is measure-preserving. -/
theorem measurePreserving (e : τ₁ ≃ₘₜ τ₂) : MeasurePreserving e τ₁.measure τ₂.measure :=
  ⟨e.measurable, e.map_measure_eq⟩

/-- The identity isomorphism on a metric triple. -/
def refl (τ : MetricTriple.{u}) : τ ≃ₘₜ τ where
  toIsometryEquiv := IsometryEquiv.refl τ
  map_measure_eq := Measure.map_id

@[simp]
theorem refl_apply (τ : MetricTriple.{u}) (x : τ) : Iso.refl τ x = x := by rfl

/-- The inverse of a metric-triple isomorphism. -/
def symm (e : τ₁ ≃ₘₜ τ₂) : τ₂ ≃ₘₜ τ₁ where
  toIsometryEquiv := e.toIsometryEquiv.symm
  map_measure_eq := by
    have hcont : Continuous e.toIsometryEquiv.symm := e.toIsometryEquiv.symm.continuous
    rw [← e.map_measure_eq,
      Measure.map_map hcont.measurable e.toIsometryEquiv.continuous.measurable]
    have hcomp : (⇑e.toIsometryEquiv.symm ∘ ⇑e.toIsometryEquiv) = id := by
      ext x
      exact e.toIsometryEquiv.symm_apply_apply x
    rw [hcomp, Measure.map_id]

@[simp]
theorem symm_apply_apply (e : τ₁ ≃ₘₜ τ₂) (x : τ₁) : e.symm (e x) = x := by
  simp [← coe_toIsometryEquiv, symm]

@[simp]
theorem apply_symm_apply (e : τ₁ ≃ₘₜ τ₂) (y : τ₂) : e (e.symm y) = y := by
  simp [← coe_toIsometryEquiv, symm]

@[simp]
theorem symm_symm (e : τ₁ ≃ₘₜ τ₂) : e.symm.symm = e := by
  ext x
  simp [← coe_toIsometryEquiv, symm]

/-- Composition of metric-triple isomorphisms. -/
def trans (e₁ : τ₁ ≃ₘₜ τ₂) (e₂ : τ₂ ≃ₘₜ τ₃) : τ₁ ≃ₘₜ τ₃ where
  toIsometryEquiv := e₁.toIsometryEquiv.trans e₂.toIsometryEquiv
  map_measure_eq := by
    have hcomp : ⇑(e₁.toIsometryEquiv.trans e₂.toIsometryEquiv) = e₂ ∘ e₁ := rfl
    rw [hcomp, ← Measure.map_map e₂.measurable e₁.measurable, e₁.map_measure, e₂.map_measure]

@[simp]
theorem trans_apply (e₁ : τ₁ ≃ₘₜ τ₂) (e₂ : τ₂ ≃ₘₜ τ₃) (x : τ₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

end Iso

/-! ### Infinite sample measure and matrix distribution -/

/-- The infinite i.i.d. product probability measure `μ^ℕ` on sequences `ℕ → τ`. -/
def sampleMeasure (τ : MetricTriple.{u}) : Measure (ℕ → τ) :=
  Measure.infinitePi fun _ : ℕ ↦ τ.measure

theorem sampleMeasure_def (τ : MetricTriple.{u}) :
    τ.sampleMeasure = Measure.infinitePi fun _ : ℕ ↦ τ.measure := by rfl

instance instIsProbabilityMeasureSampleMeasure (τ : MetricTriple.{u}) :
    IsProbabilityMeasure τ.sampleMeasure := by
  rw [sampleMeasure_def]
  infer_instance

/-- The continuous map sending an infinite sequence `ω : ℕ → τ` to its infinite distance matrix
`(dist (ω i) (ω j))_{i, j : ℕ}`. -/
def distanceMatrixMap (τ : MetricTriple.{u}) (ω : ℕ → τ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ dist (ω i) (ω j)

@[simp, grind =]
theorem distanceMatrixMap_apply (τ : MetricTriple.{u}) (ω : ℕ → τ) (i j : ℕ) :
    τ.distanceMatrixMap ω i j = dist (ω i) (ω j) := by rfl

/-- The diagonal entries of `τ.distanceMatrixMap ω` vanish. -/
theorem distanceMatrixMap_diag (τ : MetricTriple.{u}) (ω : ℕ → τ) (i : ℕ) :
    τ.distanceMatrixMap ω i i = 0 :=
  dist_self (ω i)

theorem distanceMatrixMap_symm (τ : MetricTriple.{u}) (ω : ℕ → τ) (i j : ℕ) :
    τ.distanceMatrixMap ω i j = τ.distanceMatrixMap ω j i :=
  dist_comm (ω i) (ω j)

theorem distanceMatrixMap_nonneg (τ : MetricTriple.{u}) (ω : ℕ → τ) (i j : ℕ) :
    0 ≤ τ.distanceMatrixMap ω i j :=
  dist_nonneg

theorem distanceMatrixMap_triangle (τ : MetricTriple.{u}) (ω : ℕ → τ) (i j k : ℕ) :
    τ.distanceMatrixMap ω i k ≤ τ.distanceMatrixMap ω i j + τ.distanceMatrixMap ω j k :=
  dist_triangle (ω i) (ω j) (ω k)

/-- The infinite distance matrix map is continuous for the product topology on `Matrix ℕ ℕ ℝ`. -/
@[fun_prop]
theorem continuous_distanceMatrixMap (τ : MetricTriple.{u}) : Continuous τ.distanceMatrixMap := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact continuous_dist.comp
    ((continuous_apply (A := fun _ : ℕ ↦ τ) i).prodMk (continuous_apply (A := fun _ : ℕ ↦ τ) j))

/-- The infinite distance matrix map is Borel measurable. -/
@[fun_prop]
theorem measurable_distanceMatrixMap (τ : MetricTriple.{u}) : Measurable τ.distanceMatrixMap :=
  τ.continuous_distanceMatrixMap.measurable

/-- The **matrix distribution** `M_τ` of a metric triple `τ`, defined as the pushforward of the
infinite product measure `μ^ℕ` along the distance matrix map `ω ↦ (dist (ω i) (ω j))`. -/
def matrixDistribution (τ : MetricTriple.{u}) : Measure (Matrix ℕ ℕ ℝ) :=
  τ.sampleMeasure.map τ.distanceMatrixMap

theorem matrixDistribution_def (τ : MetricTriple.{u}) :
    τ.matrixDistribution = τ.sampleMeasure.map τ.distanceMatrixMap := by rfl

instance instIsProbabilityMeasureMatrixDistribution (τ : MetricTriple.{u}) :
    IsProbabilityMeasure τ.matrixDistribution := by
  rw [matrixDistribution_def]
  exact (Measure.isProbabilityMeasure_map_iff τ.measurable_distanceMatrixMap.aemeasurable).mpr
    inferInstance

/-- Isomorphic metric triples have identical matrix distributions. -/
theorem Iso.matrixDistribution_eq {τ₁ : MetricTriple.{u}} {τ₂ : MetricTriple.{v}}
    (e : τ₁ ≃ₘₜ τ₂) : τ₁.matrixDistribution = τ₂.matrixDistribution := by
  rw [matrixDistribution_def, matrixDistribution_def]
  have hpi : τ₁.sampleMeasure.map (fun ω : ℕ → τ₁ ↦ fun n ↦ e (ω n)) = τ₂.sampleMeasure := by
    rw [sampleMeasure_def, sampleMeasure_def, Measure.infinitePi_map_pi _ fun _ ↦ e.measurable]
    simp [e.map_measure]
  have hcomp : τ₂.distanceMatrixMap ∘ (fun ω : ℕ → τ₁ ↦ fun n ↦ e (ω n)) =
      τ₁.distanceMatrixMap := by
    ext ω i j
    simp [distanceMatrixMap_apply, e.dist_eq]
  have hmeas : Measurable (fun ω : ℕ → τ₁ ↦ fun n ↦ e (ω n)) :=
    measurable_pi_iff.mpr fun n ↦ e.measurable.comp (measurable_pi_apply n)
  rw [← hpi, Measure.map_map τ₂.measurable_distanceMatrixMap hmeas, hcomp]

/-- The matrix distribution of any metric triple is invariant under simultaneous permutations of
rows and columns by elements `σ : Equiv.Perm ℕ` of the infinite symmetric group. -/
theorem map_submatrix_matrixDistribution (τ : MetricTriple.{u}) (σ : Equiv.Perm ℕ) :
    τ.matrixDistribution.map (fun M : Matrix ℕ ℕ ℝ ↦ M.submatrix σ σ) =
      τ.matrixDistribution := by
  rw [matrixDistribution_def]
  have hmeas : Measurable (fun M : Matrix ℕ ℕ ℝ ↦ M.submatrix σ σ) :=
    Measurable.of_eval_matrix _ fun i j ↦ Matrix.measurable_apply
  rw [Measure.map_map hmeas τ.measurable_distanceMatrixMap]
  have hcomp : (fun M : Matrix ℕ ℕ ℝ ↦ M.submatrix σ σ) ∘ τ.distanceMatrixMap =
      τ.distanceMatrixMap ∘ (fun ω : ℕ → τ ↦ fun n ↦ ω (σ n)) := by
    ext ω i j
    simp [distanceMatrixMap_apply]
  have hpi : τ.sampleMeasure.map (fun ω : ℕ → τ ↦ fun n ↦ ω (σ n)) = τ.sampleMeasure := by
    rw [sampleMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj σ.injective
  have hshift : Measurable (fun ω : ℕ → τ ↦ fun n ↦ ω (σ n)) :=
    measurable_pi_iff.mpr fun n ↦ (continuous_apply (σ n)).measurable
  rw [hcomp, ← Measure.map_map τ.measurable_distanceMatrixMap hshift, hpi]

end MetricTriple

/-! ### Concrete metric triples and non-isomorphism witness -/

/-- The standard Gaussian metric triple `(ℝ, N(0, 1), |· - ·|)`. -/
def gaussianMetricTriple : MetricTriple.{0} :=
  have hnull : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  have hsupp : (ProbabilityTheory.gaussianReal 0 1).support = Set.univ := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero, ← closure_univ]
    refine Measure.support_withDensity_eq_closure (μ := volume)
      (ProbabilityTheory.measurable_gaussianPDF 0 1) isOpen_univ ?_
    ext x
    simp
  @MetricTriple.ofSupportEqUniv ℝ _ _ _ _ _ (ProbabilityTheory.gaussianReal 0 1)
    inferInstance hnull hsupp

/-- The uniform Lebesgue metric triple on the unit interval `[0, 1]`. -/
def unitIntervalMetricTriple : MetricTriple.{0} :=
  let unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
    (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val
  have isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure := by
    refine ⟨?_⟩
    have hemb : MeasurableEmbedding ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    dsimp only [unitIntervalMeasure]
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe,
      Measure.restrict_apply_self, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have nullSingletonClass_unitIntervalMeasure : NullSingletonClass unitIntervalMeasure := by
    refine ⟨fun x ↦ ?_⟩
    have hemb : MeasurableEmbedding ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    dsimp only [unitIntervalMeasure]
    rw [hemb.comap_apply, Set.image_singleton]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x.1).le) bot_le
  have isOpenPosMeasure_unitIntervalMeasure : Measure.IsOpenPosMeasure unitIntervalMeasure := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    have hemb : MeasurableEmbedding ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    dsimp only [unitIntervalMeasure]
    rw [hemb.comap_apply, Measure.restrict_apply (hemb.measurableSet_image.mpr hU.measurableSet)]
    obtain ⟨x, hxU⟩ := hUne
    obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨r, hrpos, hrV⟩ := Metric.isOpen_iff.mp hVopen x.1 hxU
    let a : ℝ := max 0 (x.1 - r / 2)
    let b : ℝ := min 1 (x.1 + r / 2)
    have hab : a < b := by
      have hx0 : 0 ≤ x.1 := x.2.1
      have hx1 : x.1 ≤ 1 := x.2.2
      simp only [a, b, lt_min_iff, max_lt_iff]
      constructor <;> constructor <;> linarith
    have hsub : Set.Ioo a b ⊆ ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' ((↑) ⁻¹' V) ∩ Set.Icc 0 1 := by
      intro y hy
      have hy0 : 0 ≤ y := (le_max_left 0 _).trans hy.1.le
      have hy1 : y ≤ 1 := hy.2.le.trans (min_le_left 1 _)
      have hyV : y ∈ V := by
        refine hrV ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have ha_ge : x.1 - r / 2 ≤ a := le_max_right 0 _
        have hb_le : b ≤ x.1 + r / 2 := min_le_right 1 _
        constructor <;> linarith [hy.1, hy.2]
      exact ⟨⟨⟨y, hy0, hy1⟩, hyV, rfl⟩, hy0, hy1⟩
    have hpos : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact (hpos.trans_le (measure_mono hsub)).ne'
  { carrier := Set.Icc (0 : ℝ) 1
    measure := unitIntervalMeasure
    isProbabilityMeasure := isProbabilityMeasure_unitIntervalMeasure
    nullSingletonClass := nullSingletonClass_unitIntervalMeasure
    isOpenPosMeasure := isOpenPosMeasure_unitIntervalMeasure }

/-- The unit interval `[0, 1]` and the real line with standard Gaussian measure are not
isomorphic as metric triples (bounded vs. unbounded diameter). -/
theorem isEmpty_iso_unitInterval_gaussian :
    IsEmpty (unitIntervalMetricTriple ≃ₘₜ gaussianMetricTriple) := by
  refine ⟨fun e ↦ ?_⟩
  let x₀ : gaussianMetricTriple := (0 : ℝ)
  let x₂ : gaussianMetricTriple := (2 : ℝ)
  let y₀ : Set.Icc (0 : ℝ) 1 := e.symm x₀
  let y₂ : Set.Icc (0 : ℝ) 1 := e.symm x₂
  have hdist : dist y₀ y₂ = (2 : ℝ) := by
    change dist (e.symm x₀) (e.symm x₂) = (2 : ℝ)
    rw [e.symm.dist_eq]
    change dist (0 : ℝ) (2 : ℝ) = (2 : ℝ)
    norm_num
  have hle : dist y₀ y₂ ≤ 1 := by
    change dist y₀.1 y₂.1 ≤ 1
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [y₀.2.1, y₀.2.2, y₂.2.1, y₂.2.2]
  linarith

end PaperLib.MeasureTheory
