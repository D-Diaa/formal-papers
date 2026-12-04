module

public import PaperLib.Dynamics.LatticeDensity.FolnerDensity
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Minimal
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Dynamics.Ergodic.GroupUniqueErgodicity
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Strictly Ergodic Models and Følner Equidistribution for Countable Abelian Group Actions

This module develops additive-group strictly ergodic topological models and discrete Følner
equidistribution for countable abelian group actions on canonical `Mathlib` and `PaperLib`
carriers, together with Weiss's abelian Jewett–Krieger theorem and under standard Lean axioms
circle/Boolean
witnesses:

1. **Full-measure additive-action isomorphism
   (`PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic`)**: existence of measurable
   `G`-invariant full-measure subsets `Y₀ ⊆ Y` and `X₀ ⊆ X` together with a measure-preserving
   measurable equivalence `e : Y₀ ≃ᵐ X₀` intertwining `+ᵥ`, proved to be an equivalence relation
   (`refl`, `symm`, `trans`) preserving total mass, `VAddInvariantMeasure`, and `ErgodicVAdd`.
2. **Additive-group unique ergodicity, strict ergodicity, and models**:
   `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic` (with `uniqueInvariantMeasure`, automatic
   ergodicity `ergodicVAdd`), `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic` (without any
   `[TopologicalSpace G]` assumption, using `ContinuousConstVAdd G X`, `AddAction.IsMinimal G X`,
   and unique ergodicity), and `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel`
   (full-measure `G`-isomorphic realization on a compact metric Borel space with a full-support
   invariant probability measure, self-models, and invariance under
   `IsFullMeasureAddActionIsomorphic`).
3. **Unconditional discrete Følner equidistribution bridge**: proved under standard Lean axioms
   from `GroupUniqueErgodicity`, `LindenstraussMaximal`, and `FolnerDensity` via a local discrete
   topology wrapper on `Multiplicative G`:
   - `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.tendstoUniformly_folnerAverage_vadd`:
     uniform Følner averaging on `C(X, ℝ)` along arbitrary discrete Følner sequences
     `Φ : ℕ → Finset G`.
   - `IsAddGroupUniquelyErgodic.hasUniformDensity_orbit_mem_of_frontier_eq_zero`:
     uniform density `μ.real D` for hitting-time sets `{g : G | g +ᵥ x ∈ D}` whenever
     `μ (frontier D) = 0`.
4. **Weiss's Abelian Jewett–Krieger theorem
   (`PaperLib.MeasureTheory.weiss_abelian_jewett_krieger`)**: every ergodic atomless
   (`NullSingletonClass`) probability-preserving measurable action of a countable abelian group `G`
   on a standard Borel space `(Y, ν)` admits a compact metric Borel strictly ergodic model
   `(X, μ)`, yielding `@[megatheorem_corollary]` uniform Følner convergence and uniform-density
   frontier equidistribution consequences.
5. **Unmarked base case and sharpness witnesses under standard Lean axioms**:
   - `PaperLib.MeasureTheory.isStrictlyErgodicAddGroupModel_irrational_rotation_unit`: irrational
     rotation of `ℤ` on `(UnitAddCircle, AddCircle.haarAddCircle)`.
   - `PaperLib.MeasureTheory.not_exists_strictlyErgodicAddGroupModel_of_not_ergodic` and
     `PaperLib.MeasureTheory.exists_vaddInvariant_not_exists_strictlyErgodicAddGroupModel`:
     non-ergodic trivial `ℤ`-action obstruction on `(UnitAddCircle, AddCircle.haarAddCircle)`.
   - `PaperLib.MeasureTheory.not_exists_strictlyErgodicAddGroupModel_of_not_vaddInvariant` and
     `PaperLib.MeasureTheory.exists_not_vaddInvariant_not_exists_strictlyErgodicAddGroupModel`:
     non-invariant Boolean flip obstruction on `(Bool, Measure.dirac true)`.

## Main declarations

All declarations below live in `PaperLib.MeasureTheory`:

* `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic`,
  `PaperLib.MeasureTheory.isFullMeasureAddActionIsomorphic_def`,
  `PaperLib.MeasureTheory.isFullMeasureAddActionIsomorphic_iff`,
  `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic.of_measurableEquiv`,
  `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic.refl`,
  `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic.symm`,
  `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic.trans`,
  `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic.measure_univ_eq`,
  `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic.vaddInvariantMeasure_of_measurable`,
  `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic.ergodicVAdd_iff`.
* `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic`,
  `PaperLib.MeasureTheory.isAddGroupUniquelyErgodic_def`,
  `PaperLib.MeasureTheory.isAddGroupUniquelyErgodic_iff`,
  `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.uniqueInvariantMeasure`,
  `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.vaddInvariantMeasure_uniqueInvariantMeasure`,
  `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.isProbabilityMeasure_uniqueInvariantMeasure`,
  `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.eq_uniqueInvariantMeasure`,
  `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.measure_eq`,
  `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.nonempty`,
  `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.ergodicVAdd`,
  `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic.ergodicVAdd_of_vaddInvariantMeasure`.
* `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic`,
  `PaperLib.MeasureTheory.isAddGroupStrictlyErgodic_def`,
  `PaperLib.MeasureTheory.isAddGroupStrictlyErgodic_iff`,
  `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic.continuousConstVAdd`,
  `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic.isMinimal`,
  `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic.isAddGroupUniquelyErgodic`,
  `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic.isOpenPosMeasure`.
* `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel`,
  `PaperLib.MeasureTheory.isStrictlyErgodicAddGroupModel_def`,
  `PaperLib.MeasureTheory.isStrictlyErgodicAddGroupModel_iff`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.vaddInvariantMeasure`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.isProbabilityMeasure`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.isOpenPosMeasure`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.isAddGroupStrictlyErgodic`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.isFullMeasureAddActionIsomorphic`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.eq_uniqueInvariantMeasure`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.ergodicVAdd`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.vaddInvariantMeasure_source`,
  `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel.ergodicVAdd_source`,
  `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic.isStrictlyErgodicAddGroupModel_self`,
  `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic.isStrictlyErgodicAddGroupModel_iff`.
* `IsAddGroupUniquelyErgodic.tendstoUniformly_folnerAverage_vadd`,
  `IsAddGroupUniquelyErgodic.hasUniformDensity_orbit_mem_of_frontier_eq_zero`,
  `IsStrictlyErgodicAddGroupModel.tendstoUniformly_folnerAverage_vadd`,
  `IsStrictlyErgodicAddGroupModel.hasUniformDensity_orbit_mem_of_frontier_eq_zero`.
* `PaperLib.MeasureTheory.weiss_abelian_jewett_krieger`,
  `PaperLib.MeasureTheory.weiss_abelian_jewett_krieger_uniform_folner`,
  `PaperLib.MeasureTheory.weiss_abelian_jewett_krieger_uniform_density_frontier`.
* `PaperLib.MeasureTheory.isStrictlyErgodicAddGroupModel_irrational_rotation_unit`,
  `PaperLib.MeasureTheory.not_exists_strictlyErgodicAddGroupModel_of_not_ergodic`,
  `PaperLib.MeasureTheory.exists_vaddInvariant_not_exists_strictlyErgodicAddGroupModel`,
  `PaperLib.MeasureTheory.not_exists_strictlyErgodicAddGroupModel_of_not_vaddInvariant`,
  `PaperLib.MeasureTheory.exists_not_vaddInvariant_not_exists_strictlyErgodicAddGroupModel`.
-/

public section

universe u

open _root_.MeasureTheory Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace PaperLib.MeasureTheory

/-! ### 1. Full-measure additive-action isomorphism -/

section FullMeasureAddActionIsomorphism

/-- Two additive-action measure spaces `(Y, ν)` and `(X, μ)` are full-measure isomorphic if there
exist measurable `G`-invariant full-measure subsets `Y₀ ⊆ Y` and `X₀ ⊆ X` (`ν Y₀ᶜ = 0`,
`μ X₀ᶜ = 0`) and a measure-preserving measurable equivalence `e : Y₀ ≃ᵐ X₀` wrt
`Measure.comap Subtype.val ν` and `Measure.comap Subtype.val μ` intertwining `+ᵥ`. -/
@[expose]
def IsFullMeasureAddActionIsomorphic (G : Type*) {Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] (ν : Measure Y) (μ : Measure X) : Prop :=
  ∃ (Y₀ : Set Y) (X₀ : Set X),
    MeasurableSet Y₀ ∧ MeasurableSet X₀ ∧ ν Y₀ᶜ = 0 ∧ μ X₀ᶜ = 0 ∧
      ∃ (hY₀ : ∀ g : G, MapsTo (g +ᵥ ·) Y₀ Y₀)
        (hX₀ : ∀ g : G, MapsTo (g +ᵥ ·) X₀ X₀) (e : Y₀ ≃ᵐ X₀),
        MeasurePreserving e (Measure.comap Subtype.val ν) (Measure.comap Subtype.val μ) ∧
          ∀ (g : G) (y : Y₀),
            e ((hY₀ g).restrict (g +ᵥ ·) Y₀ Y₀ y) =
              (hX₀ g).restrict (g +ᵥ ·) X₀ X₀ (e y)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic`. -/
lemma isFullMeasureAddActionIsomorphic_def (G : Type*) {Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] (ν : Measure Y) (μ : Measure X) :
    IsFullMeasureAddActionIsomorphic G ν μ =
      (∃ (Y₀ : Set Y) (X₀ : Set X),
        MeasurableSet Y₀ ∧ MeasurableSet X₀ ∧ ν Y₀ᶜ = 0 ∧ μ X₀ᶜ = 0 ∧
          ∃ (hY₀ : ∀ g : G, MapsTo (g +ᵥ ·) Y₀ Y₀)
            (hX₀ : ∀ g : G, MapsTo (g +ᵥ ·) X₀ X₀) (e : Y₀ ≃ᵐ X₀),
            MeasurePreserving e (Measure.comap Subtype.val ν) (Measure.comap Subtype.val μ) ∧
              ∀ (g : G) (y : Y₀),
                e ((hY₀ g).restrict (g +ᵥ ·) Y₀ Y₀ y) =
                  (hX₀ g).restrict (g +ᵥ ·) X₀ X₀ (e y)) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsFullMeasureAddActionIsomorphic`. -/
@[grind =]
lemma isFullMeasureAddActionIsomorphic_iff {G Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] {ν : Measure Y} {μ : Measure X} :
    IsFullMeasureAddActionIsomorphic G ν μ ↔
      ∃ (Y₀ : Set Y) (X₀ : Set X),
        MeasurableSet Y₀ ∧ MeasurableSet X₀ ∧ ν Y₀ᶜ = 0 ∧ μ X₀ᶜ = 0 ∧
          ∃ (hY₀ : ∀ g : G, MapsTo (g +ᵥ ·) Y₀ Y₀)
            (hX₀ : ∀ g : G, MapsTo (g +ᵥ ·) X₀ X₀) (e : Y₀ ≃ᵐ X₀),
            MeasurePreserving e (Measure.comap Subtype.val ν) (Measure.comap Subtype.val μ) ∧
              ∀ (g : G) (y : Y₀),
                e ((hY₀ g).restrict (g +ᵥ ·) Y₀ Y₀ y) =
                  (hX₀ g).restrict (g +ᵥ ·) X₀ X₀ (e y) :=
  Iff.rfl

private lemma measurableEmbedding_of_comp {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : β → γ} (hg : MeasurableEmbedding g) (hgf : MeasurableEmbedding (g ∘ f)) :
    MeasurableEmbedding f :=
  ⟨hgf.injective.of_comp, hg.measurable_comp_iff.mp hgf.measurable,
    fun _ hs ↦ hg.measurableSet_image.mp (by rw [← image_comp]; exact hgf.measurableSet_image' hs)⟩

private lemma measurePreserving_comap_of_comp {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : β → γ} {μ : Measure α} {ρ : Measure γ}
    (hf : Measurable f) (hg : MeasurableEmbedding g) (h : MeasurePreserving (g ∘ f) μ ρ) :
    MeasurePreserving f μ (Measure.comap g ρ) :=
  ⟨hf, by rw [← hg.comap_map (μ.map f), Measure.map_map hg.measurable hf, h.map_eq]⟩

private lemma measurePreserving_subtype_coe_of_compl_eq_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (hμ : μ sᶜ = 0) :
    MeasurePreserving (Subtype.val : s → X) (Measure.comap Subtype.val μ) μ :=
  ⟨measurable_subtype_coe, by
    rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]⟩

/-- Every everywhere-defined equivariant measure-preserving measurable equivalence induces a
full-measure additive-action isomorphism. -/
theorem IsFullMeasureAddActionIsomorphic.of_measurableEquiv {G Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] {ν : Measure Y} {μ : Measure X}
    (e : Y ≃ᵐ X) (he : MeasurePreserving e ν μ)
    (heqv : ∀ (g : G) (y : Y), e (g +ᵥ y) = g +ᵥ e y) :
    IsFullMeasureAddActionIsomorphic G ν μ := by
  refine ⟨univ, univ, .univ, .univ, by simp, by simp,
    fun g ↦ mapsTo_univ (g +ᵥ ·) univ, fun g ↦ mapsTo_univ (g +ᵥ ·) univ, ?_⟩
  let euY : (univ : Set Y) ≃ᵐ Y := MeasurableEquiv.Set.univ Y
  let euX : (univ : Set X) ≃ᵐ X := MeasurableEquiv.Set.univ X
  refine ⟨(euY.trans e).trans euX.symm, ?_, fun g y ↦ Subtype.ext (heqv g y.1)⟩
  exact ((measurePreserving_subtype_coe_of_compl_eq_zero μ .univ (by simp)).symm euX).comp
    (he.comp (measurePreserving_subtype_coe_of_compl_eq_zero ν .univ (by simp)))

/-- `IsFullMeasureAddActionIsomorphic` is reflexive. -/
theorem IsFullMeasureAddActionIsomorphic.refl (G : Type*) {Y : Type*} [VAdd G Y]
    [MeasurableSpace Y] (ν : Measure Y) :
    IsFullMeasureAddActionIsomorphic G ν ν :=
  of_measurableEquiv (MeasurableEquiv.refl Y) (MeasurePreserving.id ν) fun _ _ ↦ rfl

/-- `IsFullMeasureAddActionIsomorphic` is symmetric. -/
theorem IsFullMeasureAddActionIsomorphic.symm {G Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] {ν : Measure Y} {μ : Measure X}
    (h : IsFullMeasureAddActionIsomorphic G ν μ) :
    IsFullMeasureAddActionIsomorphic G μ ν := by
  rcases h with ⟨Y₀, X₀, hY₀, hX₀, hν, hμ, hY₀_inv, hX₀_inv, e, he, heqv⟩
  refine ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hX₀_inv, hY₀_inv, e.symm, he.symm e, fun g x ↦ ?_⟩
  have h1 := heqv g (e.symm x)
  rw [e.apply_symm_apply] at h1
  simpa only [e.symm_apply_apply] using congrArg e.symm h1.symm

private structure SubtypeVAddEmbeddingIso (G Y X : Type*) [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] (ν : Measure Y) (μ : Measure X) where
  domain : Set Y
  measurableSet_domain : MeasurableSet domain
  measure_compl_domain : ν domainᶜ = 0
  mapsTo_domain : ∀ g : G, MapsTo (g +ᵥ ·) domain domain
  toFun : domain → X
  measurableEmbedding : MeasurableEmbedding toFun
  measure_compl_range : μ (range toFun)ᶜ = 0
  measurePreserving : MeasurePreserving toFun (Measure.comap Subtype.val ν) μ
  eqv (g : G) (y : domain) :
    toFun ((mapsTo_domain g).restrict (g +ᵥ ·) domain domain y) = g +ᵥ toFun y

private noncomputable def subtypeVAddEmbeddingIsoOfEquiv {G Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] {ν : Measure Y} {μ : Measure X}
    {Y₀ : Set Y} {X₀ : Set X} (hY₀ : MeasurableSet Y₀) (hX₀ : MeasurableSet X₀)
    (hν : ν Y₀ᶜ = 0) (hμ : μ X₀ᶜ = 0)
    (hY₀_inv : ∀ g : G, MapsTo (g +ᵥ ·) Y₀ Y₀) (hX₀_inv : ∀ g : G, MapsTo (g +ᵥ ·) X₀ X₀)
    (e : Y₀ ≃ᵐ X₀)
    (he : MeasurePreserving e (Measure.comap Subtype.val ν) (Measure.comap Subtype.val μ))
    (heqv : ∀ (g : G) (y : Y₀),
      e ((hY₀_inv g).restrict (g +ᵥ ·) Y₀ Y₀ y) = (hX₀_inv g).restrict (g +ᵥ ·) X₀ X₀ (e y)) :
    SubtypeVAddEmbeddingIso G Y X ν μ where
  domain := Y₀
  measurableSet_domain := hY₀
  measure_compl_domain := hν
  mapsTo_domain := hY₀_inv
  toFun := Subtype.val ∘ e
  measurableEmbedding := (MeasurableEmbedding.subtype_coe hX₀).comp e.measurableEmbedding
  measure_compl_range := by
    have h_range : range (Subtype.val ∘ (e : Y₀ → X₀)) = X₀ := by
      rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    rwa [h_range]
  measurePreserving := (measurePreserving_subtype_coe_of_compl_eq_zero μ hX₀ hμ).comp he
  eqv g y := congrArg Subtype.val (heqv g y)

private theorem SubtypeVAddEmbeddingIso.isFullMeasureAddActionIsomorphic {G Y X : Type*}
    [VAdd G Y] [VAdd G X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} (E : SubtypeVAddEmbeddingIso G Y X ν μ) :
    IsFullMeasureAddActionIsomorphic G ν μ := by
  have hX₀ : MeasurableSet (range E.toFun) := E.measurableEmbedding.measurableSet_range
  have hX₀_inv : ∀ g : G, MapsTo (g +ᵥ ·) (range E.toFun) (range E.toFun) := fun g ↦ by
    rintro _ ⟨y, rfl⟩
    exact ⟨(E.mapsTo_domain g).restrict (g +ᵥ ·) E.domain E.domain y, E.eqv g y⟩
  refine ⟨E.domain, range E.toFun, E.measurableSet_domain, hX₀, E.measure_compl_domain,
    E.measure_compl_range, E.mapsTo_domain, hX₀_inv, ?_⟩
  let e : E.domain ≃ᵐ range E.toFun := E.measurableEmbedding.equivRange
  have h_comp : (Subtype.val : range E.toFun → X) ∘ e = E.toFun := funext fun y ↦ by simp [e]
  exact ⟨e, measurePreserving_comap_of_comp e.measurable
    (MeasurableEmbedding.subtype_coe hX₀) (h_comp.symm ▸ E.measurePreserving),
    fun g y ↦ Subtype.ext (by simpa [e] using E.eqv g y)⟩

private noncomputable def SubtypeVAddEmbeddingIso.trans {G Y X Z : Type*}
    [VAdd G Y] [VAdd G X] [VAdd G Z] [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure Y} {μ : Measure X} {ρ : Measure Z}
    (E₁ : SubtypeVAddEmbeddingIso G Y X ν μ) (E₂ : SubtypeVAddEmbeddingIso G X Z μ ρ) :
    SubtypeVAddEmbeddingIso G Y Z ν ρ := by
  let Y₁ : Set Y := Subtype.val '' (E₁.toFun ⁻¹' E₂.domain)
  have hmem : ∀ {y : Y}, y ∈ Y₁ ↔ ∃ hy : y ∈ E₁.domain, E₁.toFun ⟨y, hy⟩ ∈ E₂.domain :=
    fun {y} ↦ ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ ⟨z.2, hz⟩, fun ⟨hy, hz⟩ ↦ ⟨⟨y, hy⟩, hz, rfl⟩⟩
  have hY₁ : MeasurableSet Y₁ :=
    (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain).measurableSet_image.mpr
      (E₁.measurableEmbedding.measurable E₂.measurableSet_domain)
  have hY₁_null : ν Y₁ᶜ = 0 := by
    have h_sub : Y₁ᶜ ⊆ E₁.domainᶜ ∪ Subtype.val '' (E₁.toFun ⁻¹' E₂.domainᶜ) := fun y hy ↦ by
      by_cases hy₁ : y ∈ E₁.domain
      · exact Or.inr ⟨⟨y, hy₁⟩, fun hy₂ ↦ hy (hmem.mpr ⟨hy₁, hy₂⟩), rfl⟩
      · exact Or.inl hy₁
    have h_img_null : ν (Subtype.val '' (E₁.toFun ⁻¹' E₂.domainᶜ)) = 0 := by
      rw [← comap_subtype_coe_apply E₁.measurableSet_domain,
        E₁.measurePreserving.measure_preimage E₂.measurableSet_domain.compl.nullMeasurableSet]
      exact E₂.measure_compl_domain
    exact measure_mono_null h_sub (measure_union_null E₁.measure_compl_domain h_img_null)
  have hY₁_inv : ∀ g : G, MapsTo (g +ᵥ ·) Y₁ Y₁ := fun g y hy ↦ by
    rcases hmem.mp hy with ⟨hy₁, hy₂⟩
    refine hmem.mpr ⟨E₁.mapsTo_domain g hy₁, ?_⟩
    change E₁.toFun ((E₁.mapsTo_domain g).restrict (g +ᵥ ·) E₁.domain E₁.domain ⟨y, hy₁⟩) ∈
      E₂.domain
    rw [E₁.eqv g]
    exact E₂.mapsTo_domain g hy₂
  let j₁ : Y₁ → E₁.domain := fun y ↦ ⟨y.1, (hmem.mp y.2).1⟩
  let j₂ : Y₁ → E₂.domain := fun y ↦ ⟨E₁.toFun (j₁ y), (hmem.mp y.2).2⟩
  have hj₁_emb : MeasurableEmbedding j₁ :=
    measurableEmbedding_of_comp (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain)
      (MeasurableEmbedding.subtype_coe hY₁)
  have hj₁_mp : MeasurePreserving j₁ (Measure.comap Subtype.val ν) (Measure.comap Subtype.val ν) :=
    measurePreserving_comap_of_comp hj₁_emb.measurable
      (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain)
      (measurePreserving_subtype_coe_of_compl_eq_zero ν hY₁ hY₁_null)
  have hj₂_emb : MeasurableEmbedding j₂ :=
    measurableEmbedding_of_comp (MeasurableEmbedding.subtype_coe E₂.measurableSet_domain)
      (E₁.measurableEmbedding.comp hj₁_emb)
  have hj₂_mp : MeasurePreserving j₂ (Measure.comap Subtype.val ν) (Measure.comap Subtype.val μ) :=
    measurePreserving_comap_of_comp hj₂_emb.measurable
      (MeasurableEmbedding.subtype_coe E₂.measurableSet_domain)
      (E₁.measurePreserving.comp hj₁_mp)
  have h_range_null : ρ (range (E₂.toFun ∘ j₂))ᶜ = 0 := by
    have h_sub : (range (E₂.toFun ∘ j₂))ᶜ ⊆
        (range E₂.toFun)ᶜ ∪ E₂.toFun '' (Subtype.val ⁻¹' (range E₁.toFun)ᶜ) := fun z hz ↦ by
      by_cases hz₂ : z ∈ range E₂.toFun
      · rcases hz₂ with ⟨x, rfl⟩
        refine Or.inr ⟨x, ?_, rfl⟩
        rintro ⟨y, hy⟩
        have hy' : y.1 ∈ Y₁ := ⟨y, show E₁.toFun y ∈ E₂.domain from hy.symm ▸ x.2, rfl⟩
        exact hz ⟨⟨y.1, hy'⟩, congrArg E₂.toFun (Subtype.ext hy)⟩
      · exact Or.inl hz₂
    have h_comap : Measure.comap E₂.toFun ρ = Measure.comap Subtype.val μ :=
      (congrArg (Measure.comap E₂.toFun) E₂.measurePreserving.map_eq.symm).trans
        (E₂.measurableEmbedding.comap_map _)
    have h_img_null : ρ (E₂.toFun '' (Subtype.val ⁻¹' (range E₁.toFun)ᶜ)) = 0 := by
      rw [← E₂.measurableEmbedding.comap_apply, h_comap,
        comap_subtype_coe_apply E₂.measurableSet_domain]
      exact measure_mono_null (image_preimage_subset _ _) E₁.measure_compl_range
    exact measure_mono_null h_sub (measure_union_null E₂.measure_compl_range h_img_null)
  exact {
    domain := Y₁
    measurableSet_domain := hY₁
    measure_compl_domain := hY₁_null
    mapsTo_domain := hY₁_inv
    toFun := E₂.toFun ∘ j₂
    measurableEmbedding := E₂.measurableEmbedding.comp hj₂_emb
    measure_compl_range := h_range_null
    measurePreserving := E₂.measurePreserving.comp hj₂_mp
    eqv := fun g y ↦ by
      have hj₂_conj : j₂ ((hY₁_inv g).restrict (g +ᵥ ·) Y₁ Y₁ y) =
          (E₂.mapsTo_domain g).restrict (g +ᵥ ·) E₂.domain E₂.domain (j₂ y) :=
        Subtype.ext (E₁.eqv g (j₁ y))
      change E₂.toFun (j₂ ((hY₁_inv g).restrict (g +ᵥ ·) Y₁ Y₁ y)) = g +ᵥ E₂.toFun (j₂ y)
      rw [hj₂_conj, E₂.eqv g] }

/-- `IsFullMeasureAddActionIsomorphic` is transitive. -/
theorem IsFullMeasureAddActionIsomorphic.trans {G Y X Z : Type*} [VAdd G Y] [VAdd G X] [VAdd G Z]
    [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure Y} {μ : Measure X} {ρ : Measure Z}
    (h₁ : IsFullMeasureAddActionIsomorphic G ν μ)
    (h₂ : IsFullMeasureAddActionIsomorphic G μ ρ) :
    IsFullMeasureAddActionIsomorphic G ν ρ := by
  rcases h₁ with ⟨Y₀, X₀, hY₀, hX₀, hν, hμ, hY₀_inv, hX₀_inv, e₁, he₁, hc₁⟩
  rcases h₂ with ⟨X₁, Z₁, hX₁, hZ₁, hμ₁, hρ, hX₁_inv, hZ₁_inv, e₂, he₂, hc₂⟩
  exact ((subtypeVAddEmbeddingIsoOfEquiv hY₀ hX₀ hν hμ hY₀_inv hX₀_inv e₁ he₁ hc₁).trans
    (subtypeVAddEmbeddingIsoOfEquiv hX₁ hZ₁ hμ₁ hρ hX₁_inv hZ₁_inv e₂ he₂
      hc₂)).isFullMeasureAddActionIsomorphic

/-- Total-mass preservation under `IsFullMeasureAddActionIsomorphic`: `ν Set.univ = μ Set.univ`.
-/
theorem IsFullMeasureAddActionIsomorphic.measure_univ_eq {G Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] {ν : Measure Y} {μ : Measure X}
    (h : IsFullMeasureAddActionIsomorphic G ν μ) :
    ν Set.univ = μ Set.univ := by
  rcases h with ⟨Y₀, X₀, hY₀, hX₀, hν, hμ, _, _, e, he, _⟩
  have h1 : ν Set.univ = (Measure.comap (Subtype.val : Y₀ → Y) ν) Set.univ := by
    rw [comap_subtype_coe_apply hY₀, image_univ, Subtype.range_coe,
      ← measure_add_measure_compl hY₀, hν, add_zero]
  have h2 : μ Set.univ = (Measure.comap (Subtype.val : X₀ → X) μ) Set.univ := by
    rw [comap_subtype_coe_apply hX₀, image_univ, Subtype.range_coe,
      ← measure_add_measure_compl hX₀, hμ, add_zero]
  have h3 : (Measure.comap (Subtype.val : Y₀ → Y) ν) Set.univ =
      (Measure.comap (Subtype.val : X₀ → X) μ) Set.univ := by
    rw [← he.measure_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ]
  exact h1.trans (h3.trans h2.symm)

private lemma measure_inter_eq_of_compl_null {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s x₀ : Set X} (hx₀ : MeasurableSet x₀) (hnull : μ x₀ᶜ = 0) :
    μ s = μ (s ∩ x₀) := by
  have hsub : s \ x₀ ⊆ x₀ᶜ := fun _ hx ↦ hx.2
  rw [← measure_inter_add_sdiff s hx₀, measure_mono_null hsub hnull, add_zero]

/-- If `(Y, ν)` and `(X, μ)` are full-measure `G`-isomorphic, `MeasurableConstVAdd G Y` holds,
and `μ` is `G`-invariant (`VAddInvariantMeasure G X μ`), then `ν` is `G`-invariant
(`VAddInvariantMeasure G Y ν`). -/
theorem IsFullMeasureAddActionIsomorphic.vaddInvariantMeasure_of_measurable {G Y X : Type*}
    [VAdd G Y] [VAdd G X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsFullMeasureAddActionIsomorphic G ν μ)
    [MeasurableConstVAdd G Y] (hμ : VAddInvariantMeasure G X μ) :
    VAddInvariantMeasure G Y ν := by
  rcases h with ⟨Y₀, X₀, hY₀, hX₀, hν₀, hμ₀, hY₀_inv, hX₀_inv, e, he, heqv⟩
  refine ⟨fun g A hA ↦ ?_⟩
  let T_sub : Y₀ → Y₀ := (hY₀_inv g).restrict (g +ᵥ ·) Y₀ Y₀
  let S_sub : X₀ → X₀ := (hX₀_inv g).restrict (g +ᵥ ·) X₀ X₀
  have hT_sub_meas : Measurable T_sub :=
    ((measurable_const_vadd g).comp measurable_subtype_coe).subtype_mk
  have hS_sub_eq : S_sub = e ∘ T_sub ∘ e.symm := funext fun x ↦ by
    rw [Function.comp_apply, Function.comp_apply, heqv g (e.symm x), e.apply_symm_apply]
  have hS_sub_meas : Measurable S_sub := by
    rw [hS_sub_eq]
    exact e.measurable.comp (hT_sub_meas.comp e.symm.measurable)
  have hS_sub_mp : MeasurePreserving S_sub
      (Measure.comap Subtype.val μ) (Measure.comap Subtype.val μ) := by
    refine ⟨hS_sub_meas, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply hS_sub_meas hB, comap_subtype_coe_apply hX₀, comap_subtype_coe_apply hX₀]
    have hB_img : MeasurableSet (Subtype.val '' B : Set X) :=
      (MeasurableEmbedding.subtype_coe hX₀).measurableSet_image.mpr hB
    have h_img_eq : Subtype.val '' (S_sub ⁻¹' B) = ((g +ᵥ ·) ⁻¹' (Subtype.val '' B)) ∩ X₀ := by
      ext x
      constructor
      · rintro ⟨⟨a, ha⟩, haB, rfl⟩
        exact ⟨⟨S_sub ⟨a, ha⟩, haB, rfl⟩, ha⟩
      · rintro ⟨⟨⟨b, hb⟩, hbB, hbg⟩, hx⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have hb_eq : S_sub ⟨x, hx⟩ = ⟨b, hb⟩ := Subtype.ext hbg.symm
        change S_sub ⟨x, hx⟩ ∈ B
        rwa [hb_eq]
    rw [h_img_eq, ← measure_inter_eq_of_compl_null hX₀ hμ₀,
      VAddInvariantMeasure.measure_preimage_vadd g hB_img]
  have hT_sub_mp : MeasurePreserving T_sub
      (Measure.comap Subtype.val ν) (Measure.comap Subtype.val ν) := by
    have hT_eq : T_sub = e.symm ∘ S_sub ∘ e := funext fun y ↦ by
      rw [Function.comp_apply, Function.comp_apply]
      exact (e.symm_apply_eq.mpr (heqv g y).symm).symm
    rw [hT_eq]
    exact (he.symm e).comp (hS_sub_mp.comp he)
  have hA_sub : MeasurableSet (Subtype.val ⁻¹' A : Set Y₀) := measurable_subtype_coe hA
  have h1 : ν ((g +ᵥ ·) ⁻¹' A) = ν (((g +ᵥ ·) ⁻¹' A) ∩ Y₀) :=
    measure_inter_eq_of_compl_null hY₀ hν₀
  have h2 : ν A = ν (A ∩ Y₀) := measure_inter_eq_of_compl_null hY₀ hν₀
  have h3 : (Measure.comap Subtype.val ν) (T_sub ⁻¹' (Subtype.val ⁻¹' A)) =
      ν (((g +ᵥ ·) ⁻¹' A) ∩ Y₀) := by
    rw [comap_subtype_coe_apply hY₀]
    congr 1
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨a, ha, hga, hay⟩ ↦ hay ▸ ⟨hga, ha⟩, fun ⟨hgy, hy⟩ ↦ ⟨y, hy, hgy, rfl⟩⟩
  have h4 : (Measure.comap (Subtype.val : Y₀ → Y) ν) (Subtype.val ⁻¹' A) = ν (A ∩ Y₀) := by
    rw [comap_subtype_coe_apply hY₀]
    congr 1
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨a, ha, haA, hay⟩ ↦ hay ▸ ⟨haA, ha⟩, fun ⟨hyA, hy⟩ ↦ ⟨y, hy, hyA, rfl⟩⟩
  rw [h1, ← h3, hT_sub_mp.measure_preimage hA_sub.nullMeasurableSet, h4, ← h2]

private lemma ergodicVAdd_of_isFullMeasureAddActionIsomorphic {G Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] {ν : Measure Y} {μ : Measure X}
    (hν : VAddInvariantMeasure G Y ν) (h : IsFullMeasureAddActionIsomorphic G ν μ)
    (herg : ErgodicVAdd G X μ) : ErgodicVAdd G Y ν := by
  refine { toVAddInvariantMeasure := hν, aeconst_of_forall_preimage_vadd_ae_eq := ?_ }
  intro s hs hs_inv
  rcases h with ⟨Y₀, X₀, hY₀, hX₀, hν₀, hμ₀, hY₀_inv, hX₀_inv, e, he, heqv⟩
  let f : Y₀ → X := Subtype.val ∘ e
  have hf_emb : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe hX₀).comp e.measurableEmbedding
  have hf_mp : MeasurePreserving f (Measure.comap Subtype.val ν) μ :=
    (measurePreserving_subtype_coe_of_compl_eq_zero μ hX₀ hμ₀).comp he
  have hY₀_mp : MeasurePreserving (Subtype.val : Y₀ → Y) (Measure.comap Subtype.val ν) ν :=
    measurePreserving_subtype_coe_of_compl_eq_zero ν hY₀ hν₀
  let t₀ : Set Y₀ := Subtype.val ⁻¹' s
  let t : Set X := f '' t₀
  have ht_meas : MeasurableSet t := hf_emb.measurableSet_image' (measurable_subtype_coe hs)
  have ht_inv : ∀ g : G, (g +ᵥ ·) ⁻¹' t =ᵐ[μ] t := fun g ↦ by
    have hpre_eq : f ⁻¹' ((g +ᵥ ·) ⁻¹' t) = Subtype.val ⁻¹' ((g +ᵥ ·) ⁻¹' s) := by
      ext y
      have hf_eq : g +ᵥ f y = f ((hY₀_inv g).restrict (g +ᵥ ·) Y₀ Y₀ y) := by
        change g +ᵥ (e y : X) = (e ((hY₀_inv g).restrict (g +ᵥ ·) Y₀ Y₀ y) : X)
        rw [heqv g y]
        rfl
      change g +ᵥ f y ∈ f '' t₀ ↔ g +ᵥ y.1 ∈ s
      rw [hf_eq, hf_emb.injective.mem_set_image]
      rfl
    have hpre_ae : f ⁻¹' ((g +ᵥ ·) ⁻¹' t) =ᵐ[Measure.comap Subtype.val ν] t₀ := by
      rw [hpre_eq]
      exact hY₀_mp.quasiMeasurePreserving.preimage_ae_eq (hs_inv g)
    have hnull_pre : (Measure.comap Subtype.val ν) ((f ⁻¹' ((g +ᵥ ·) ⁻¹' t)) ∆ t₀) = 0 :=
      measure_symmDiff_eq_zero_iff.mpr hpre_ae
    obtain ⟨U₀, hU₀_sub, hU₀_meas, hU₀_null⟩ := exists_measurable_superset_of_null hnull_pre
    have h_diff_sub : ((g +ᵥ ·) ⁻¹' t) ∆ t ⊆ X₀ᶜ ∪ f '' U₀ := fun x hx ↦ by
      by_cases hx₀ : x ∈ X₀
      · have h_range : range f = X₀ := by
          rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
        obtain ⟨y, rfl⟩ : x ∈ range f := h_range ▸ hx₀
        refine Or.inr ⟨y, hU₀_sub ?_, rfl⟩
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact Or.inl ⟨hx1, fun hy0 ↦ hx2 ⟨y, hy0, rfl⟩⟩
        · rcases hx1 with ⟨y', hy', hyy'⟩
          have hy_eq : y' = y := hf_emb.injective hyy'
          exact Or.inr ⟨hy_eq ▸ hy', hx2⟩
      · exact Or.inl hx₀
    have hfU₀_null : μ (f '' U₀) = 0 := by
      rw [← hf_mp.map_eq,
        Measure.map_apply hf_emb.measurable (hf_emb.measurableSet_image' hU₀_meas),
        hf_emb.injective.preimage_image]
      exact hU₀_null
    exact measure_symmDiff_eq_zero_iff.mp
      (measure_mono_null h_diff_sub (measure_union_null hμ₀ hfU₀_null))
  have ht_const := herg.aeconst_of_forall_preimage_vadd_ae_eq ht_meas ht_inv
  have ht_zero_or_compl : μ t = 0 ∨ μ tᶜ = 0 := by
    rcases eventuallyEmptyOrUniv_iff.mp ht_const with h0 | h1
    · exact Or.inr (ae_iff.mp h0)
    · exact Or.inl (by simpa [ae_iff] using h1)
  have ht_eq_s : μ t = ν s := by
    rw [← hf_mp.map_eq, Measure.map_apply hf_emb.measurable ht_meas,
      hf_emb.injective.preimage_image, comap_subtype_coe_apply hY₀]
    have himg : (Subtype.val : Y₀ → Y) '' t₀ = s ∩ Y₀ := by
      ext y
      simp only [t₀, mem_image, mem_preimage, mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨a, ha, ha_s, hay⟩ ↦ hay ▸ ⟨ha_s, ha⟩, fun ⟨hy_s, hy⟩ ↦ ⟨y, hy, hy_s, rfl⟩⟩
    rw [himg, ← measure_inter_eq_of_compl_null hY₀ hν₀]
  have htc_eq_sc : μ tᶜ = ν sᶜ := by
    rw [measure_inter_eq_of_compl_null hX₀ hμ₀]
    have h_range : range f = X₀ := by
      rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    have h_img_compl : tᶜ ∩ X₀ = f '' t₀ᶜ := by
      ext x
      constructor
      · rintro ⟨hxt, hx₀⟩
        obtain ⟨y, rfl⟩ : x ∈ range f := h_range ▸ hx₀
        exact ⟨y, fun hy ↦ hxt ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun ⟨y', hy', hyy'⟩ ↦ hy (hf_emb.injective hyy' ▸ hy'), h_range ▸ ⟨y, rfl⟩⟩
    rw [h_img_compl, ← hf_mp.map_eq, Measure.map_apply hf_emb.measurable
        (hf_emb.measurableSet_image' (measurable_subtype_coe hs).compl),
      hf_emb.injective.preimage_image, comap_subtype_coe_apply hY₀]
    have himg : (Subtype.val : Y₀ → Y) '' t₀ᶜ = sᶜ ∩ Y₀ := by
      ext y
      simp only [t₀, mem_image, mem_compl_iff, mem_preimage, mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨a, ha, ha_s, hay⟩ ↦ hay ▸ ⟨ha_s, ha⟩, fun ⟨hy_s, hy⟩ ↦ ⟨y, hy, hy_s, rfl⟩⟩
    rw [himg, ← measure_inter_eq_of_compl_null hY₀ hν₀]
  rw [ht_eq_s, htc_eq_sc] at ht_zero_or_compl
  rcases ht_zero_or_compl with hs0 | hsc0
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using hs0)))
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hsc0))

/-- Ergodicity of additive actions is invariant under `IsFullMeasureAddActionIsomorphic`. -/
theorem IsFullMeasureAddActionIsomorphic.ergodicVAdd_iff {G Y X : Type*} [VAdd G Y] [VAdd G X]
    [MeasurableSpace Y] [MeasurableSpace X] {ν : Measure Y} {μ : Measure X}
    (hν : VAddInvariantMeasure G Y ν) (hμ : VAddInvariantMeasure G X μ)
    (h : IsFullMeasureAddActionIsomorphic G ν μ) :
    ErgodicVAdd G Y ν ↔ ErgodicVAdd G X μ :=
  ⟨fun _ ↦ ergodicVAdd_of_isFullMeasureAddActionIsomorphic hμ h.symm inferInstance,
    fun _ ↦ ergodicVAdd_of_isFullMeasureAddActionIsomorphic hν h inferInstance⟩

end FullMeasureAddActionIsomorphism

/-! ### 2. Additive-group unique ergodicity, strict ergodicity, and models -/

section AddGroupErgodicModels

/-- An additive action of `G` on a measurable space `X` is **uniquely ergodic** if there exists a
unique `G`-invariant probability measure on `X`. -/
@[expose]
def IsAddGroupUniquelyErgodic (G X : Type*) [VAdd G X] [MeasurableSpace X] : Prop :=
  ∃! μ : Measure X, VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic`. -/
lemma isAddGroupUniquelyErgodic_def (G X : Type*) [VAdd G X] [MeasurableSpace X] :
    IsAddGroupUniquelyErgodic G X =
      (∃! μ : Measure X, VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsAddGroupUniquelyErgodic`. -/
@[grind =]
lemma isAddGroupUniquelyErgodic_iff (G X : Type*) [VAdd G X] [MeasurableSpace X] :
    IsAddGroupUniquelyErgodic G X ↔
      ∃! μ : Measure X, VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ :=
  Iff.rfl

/-- The unique `G`-invariant probability measure associated to a uniquely ergodic additive action.
-/
noncomputable def IsAddGroupUniquelyErgodic.uniqueInvariantMeasure {G X : Type*} [VAdd G X]
    [MeasurableSpace X] (h : IsAddGroupUniquelyErgodic G X) : Measure X :=
  h.choose

/-- The unique invariant probability measure of a uniquely ergodic additive action is `G`-invariant.
-/
theorem IsAddGroupUniquelyErgodic.vaddInvariantMeasure_uniqueInvariantMeasure {G X : Type*}
    [VAdd G X] [MeasurableSpace X] (h : IsAddGroupUniquelyErgodic G X) :
    VAddInvariantMeasure G X h.uniqueInvariantMeasure :=
  h.choose_spec.1.1

/-- The unique invariant probability measure of a uniquely ergodic additive action is a probability
measure. -/
theorem IsAddGroupUniquelyErgodic.isProbabilityMeasure_uniqueInvariantMeasure {G X : Type*}
    [VAdd G X] [MeasurableSpace X] (h : IsAddGroupUniquelyErgodic G X) :
    IsProbabilityMeasure h.uniqueInvariantMeasure :=
  h.choose_spec.1.2

/-- Every `G`-invariant probability measure coincides with `h.uniqueInvariantMeasure`. -/
theorem IsAddGroupUniquelyErgodic.eq_uniqueInvariantMeasure {G X : Type*} [VAdd G X]
    [MeasurableSpace X] (h : IsAddGroupUniquelyErgodic G X) {μ : Measure X}
    (hinv : VAddInvariantMeasure G X μ) (hprob : IsProbabilityMeasure μ) :
    μ = h.uniqueInvariantMeasure :=
  h.choose_spec.2 μ ⟨hinv, hprob⟩

/-- Any two `G`-invariant probability measures for a uniquely ergodic additive action coincide. -/
theorem IsAddGroupUniquelyErgodic.measure_eq {G X : Type*} [VAdd G X] [MeasurableSpace X]
    (h : IsAddGroupUniquelyErgodic G X) {μ ν : Measure X}
    (hμ : VAddInvariantMeasure G X μ) (hμp : IsProbabilityMeasure μ)
    (hν : VAddInvariantMeasure G X ν) (hνp : IsProbabilityMeasure ν) : μ = ν :=
  (h.eq_uniqueInvariantMeasure hμ hμp).trans (h.eq_uniqueInvariantMeasure hν hνp).symm

/-- If a `G`-action on `X` is uniquely ergodic, then `X` is nonempty. -/
theorem IsAddGroupUniquelyErgodic.nonempty {G X : Type*} [VAdd G X] [MeasurableSpace X]
    (h : IsAddGroupUniquelyErgodic G X) : Nonempty X := by
  have hprob : IsProbabilityMeasure h.uniqueInvariantMeasure :=
    h.isProbabilityMeasure_uniqueInvariantMeasure
  exact nonempty_of_isProbabilityMeasure h.uniqueInvariantMeasure

private lemma vaddInvariantMeasure_restrict_of_ae_eq {G X : Type*} [VAdd G X]
    [MeasurableSpace X] {μ : Measure X} [VAddInvariantMeasure G X μ]
    {A : Set X} (hA : MeasurableSet A) (hA_inv : ∀ g : G, (g +ᵥ ·) ⁻¹' A =ᵐ[μ] A) :
    VAddInvariantMeasure G X (μ.restrict A) where
  measure_preimage_vadd g s hs := by
    rw [Measure.restrict_apply' hA, Measure.restrict_apply' hA]
    have hpre : ((g +ᵥ ·) ⁻¹' s) ∩ A =ᵐ[μ] (g +ᵥ ·) ⁻¹' (s ∩ A) := by
      have heq : (g +ᵥ ·) ⁻¹' (s ∩ A) = ((g +ᵥ ·) ⁻¹' s) ∩ ((g +ᵥ ·) ⁻¹' A) := rfl
      rw [heq]
      exact Filter.EventuallyEqSet.inter .rfl (hA_inv g).symm
    rw [measure_congr hpre, VAddInvariantMeasure.measure_preimage_vadd g (hs.inter hA)]

private lemma isProbabilityMeasure_inv_smul_restrict {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hA0 : μ A ≠ 0) : IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hA, Set.univ_inter]
  exact ENNReal.inv_mul_cancel hA0 (measure_ne_top μ A)

/-- For any uniquely ergodic additive action `(G, X)`, the unique invariant probability measure is
ergodic (`ErgodicVAdd G X h.uniqueInvariantMeasure`). -/
theorem IsAddGroupUniquelyErgodic.ergodicVAdd {G X : Type*} [VAdd G X] [MeasurableSpace X]
    (h : IsAddGroupUniquelyErgodic G X) : ErgodicVAdd G X h.uniqueInvariantMeasure := by
  let μ := h.uniqueInvariantMeasure
  have hinv : VAddInvariantMeasure G X μ := h.vaddInvariantMeasure_uniqueInvariantMeasure
  have hprob : IsProbabilityMeasure μ := h.isProbabilityMeasure_uniqueInvariantMeasure
  refine ⟨fun {A} hA hA_inv ↦ ?_⟩
  by_contra hnot
  rw [eventuallyEmptyOrUniv_iff, not_or] at hnot
  have hA0 : μ A ≠ 0 := fun h0 ↦ hnot.2 (ae_iff.mpr (by simpa using h0))
  have hAc0 : μ Aᶜ ≠ 0 := fun h0 ↦ hnot.1 (ae_iff.mpr h0)
  have hres : VAddInvariantMeasure G X (μ.restrict A) :=
    vaddInvariantMeasure_restrict_of_ae_eq hA hA_inv
  have hprob_res : IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) :=
    isProbabilityMeasure_inv_smul_restrict hA hA0
  have heq : (μ A)⁻¹ • μ.restrict A = μ := by
    have _ := hres
    exact h.eq_uniqueInvariantMeasure inferInstance hprob_res
  have h1 : ((μ A)⁻¹ • μ.restrict A) Aᶜ = μ Aᶜ := congr_arg (fun ρ : Measure X ↦ ρ Aᶜ) heq
  have h2 : ((μ A)⁻¹ • μ.restrict A) Aᶜ = 0 := by simp [Measure.restrict_apply' hA]
  exact hAc0 (h1.symm.trans h2)

/-- Every `G`-invariant probability measure for a uniquely ergodic additive action is ergodic. -/
theorem IsAddGroupUniquelyErgodic.ergodicVAdd_of_vaddInvariantMeasure {G X : Type*} [VAdd G X]
    [MeasurableSpace X] (h : IsAddGroupUniquelyErgodic G X) {μ : Measure X}
    (hinv : VAddInvariantMeasure G X μ) [hprob : IsProbabilityMeasure μ] :
    ErgodicVAdd G X μ :=
  h.eq_uniqueInvariantMeasure hinv hprob ▸ h.ergodicVAdd

/-- An additive action of `G` on a topological measurable space `X` is **strictly ergodic** if
each translation `(g +ᵥ ·)` is continuous (`ContinuousConstVAdd G X`), the action is topologically
minimal (`AddAction.IsMinimal G X`), and the action is uniquely ergodic. -/
@[expose]
def IsAddGroupStrictlyErgodic (G X : Type*) [AddMonoid G] [AddAction G X] [TopologicalSpace X]
    [MeasurableSpace X] : Prop :=
  ContinuousConstVAdd G X ∧ AddAction.IsMinimal G X ∧ IsAddGroupUniquelyErgodic G X

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic`. -/
lemma isAddGroupStrictlyErgodic_def (G X : Type*) [AddMonoid G] [AddAction G X]
    [TopologicalSpace X] [MeasurableSpace X] :
    IsAddGroupStrictlyErgodic G X =
      (ContinuousConstVAdd G X ∧ AddAction.IsMinimal G X ∧ IsAddGroupUniquelyErgodic G X) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsAddGroupStrictlyErgodic`. -/
@[grind =]
lemma isAddGroupStrictlyErgodic_iff (G X : Type*) [AddMonoid G] [AddAction G X]
    [TopologicalSpace X] [MeasurableSpace X] :
    IsAddGroupStrictlyErgodic G X ↔
      ContinuousConstVAdd G X ∧ AddAction.IsMinimal G X ∧ IsAddGroupUniquelyErgodic G X :=
  Iff.rfl

/-- Every strictly ergodic additive action has continuous translations. -/
theorem IsAddGroupStrictlyErgodic.continuousConstVAdd {G X : Type*} [AddMonoid G] [AddAction G X]
    [TopologicalSpace X] [MeasurableSpace X] (h : IsAddGroupStrictlyErgodic G X) :
    ContinuousConstVAdd G X :=
  h.1

/-- Every strictly ergodic additive action is topologically minimal. -/
theorem IsAddGroupStrictlyErgodic.isMinimal {G X : Type*} [AddMonoid G] [AddAction G X]
    [TopologicalSpace X] [MeasurableSpace X] (h : IsAddGroupStrictlyErgodic G X) :
    AddAction.IsMinimal G X :=
  h.2.1

/-- Every strictly ergodic additive action is uniquely ergodic. -/
theorem IsAddGroupStrictlyErgodic.isAddGroupUniquelyErgodic {G X : Type*} [AddMonoid G]
    [AddAction G X] [TopologicalSpace X] [MeasurableSpace X]
    (h : IsAddGroupStrictlyErgodic G X) : IsAddGroupUniquelyErgodic G X :=
  h.2.2

/-- For a strictly ergodic additive action on a compact Borel space, the unique invariant
probability measure assigns strictly positive measure to every nonempty open set. -/
theorem IsAddGroupStrictlyErgodic.isOpenPosMeasure {G X : Type*} [AddMonoid G] [AddAction G X]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : IsAddGroupStrictlyErgodic G X) :
    h.isAddGroupUniquelyErgodic.uniqueInvariantMeasure.IsOpenPosMeasure := by
  have hc : ContinuousConstVAdd G X := h.continuousConstVAdd
  have hm : AddAction.IsMinimal G X := h.isMinimal
  let μ := h.isAddGroupUniquelyErgodic.uniqueInvariantMeasure
  have hinv : VAddInvariantMeasure G X μ :=
    h.isAddGroupUniquelyErgodic.vaddInvariantMeasure_uniqueInvariantMeasure
  have hprob : IsProbabilityMeasure μ :=
    h.isAddGroupUniquelyErgodic.isProbabilityMeasure_uniqueInvariantMeasure
  refine ⟨fun U hUo hUne ↦ ?_⟩
  have hcov : (Set.univ : Set X) ⊆ ⋃ g : G, (g +ᵥ ·) ⁻¹' U := by
    rw [IsOpen.iUnion_preimage_vadd G hUo hUne]
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover (fun g : G ↦ (g +ᵥ ·) ⁻¹' U)
    (fun g ↦ hUo.preimage (continuous_const_vadd g)) hcov
  intro hU0
  have hsum : μ Set.univ ≤ ∑ g ∈ I, μ ((g +ᵥ ·) ⁻¹' U) :=
    (measure_mono hI).trans (measure_biUnion_finset_le I _)
  have hzero : ∑ g ∈ I, μ ((g +ᵥ ·) ⁻¹' U) = 0 := Finset.sum_eq_zero fun g _ ↦ by
    rw [VAddInvariantMeasure.measure_preimage_vadd g hUo.measurableSet, hU0]
  simp [measure_univ, hzero] at hsum

/-- A pair `(X, μ)` with a `G`-action is a **strictly ergodic additive-group model** for `(Y, ν)`
if `μ` is a `G`-invariant open-positive probability measure on `X`, the `G`-action on `X` is
strictly ergodic (`IsAddGroupStrictlyErgodic G X`), and `(Y, ν)` and `(X, μ)` are full-measure
`G`-isomorphic (`IsFullMeasureAddActionIsomorphic G ν μ`). -/
@[expose]
def IsStrictlyErgodicAddGroupModel (G : Type*) {Y X : Type*} [AddMonoid G] [AddAction G Y]
    [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) : Prop :=
  VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
    IsAddGroupStrictlyErgodic G X ∧ IsFullMeasureAddActionIsomorphic G ν μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel`. -/
lemma isStrictlyErgodicAddGroupModel_def (G : Type*) {Y X : Type*} [AddMonoid G] [AddAction G Y]
    [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) :
    IsStrictlyErgodicAddGroupModel G ν μ =
      (VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
        IsAddGroupStrictlyErgodic G X ∧ IsFullMeasureAddActionIsomorphic G ν μ) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsStrictlyErgodicAddGroupModel`. -/
@[grind =]
lemma isStrictlyErgodicAddGroupModel_iff {G Y X : Type*} [AddMonoid G] [AddAction G Y]
    [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} :
    IsStrictlyErgodicAddGroupModel G ν μ ↔
      VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
        IsAddGroupStrictlyErgodic G X ∧ IsFullMeasureAddActionIsomorphic G ν μ :=
  Iff.rfl

/-- Accessor for `VAddInvariantMeasure` on the model space. -/
theorem IsStrictlyErgodicAddGroupModel.vaddInvariantMeasure {G Y X : Type*} [AddMonoid G]
    [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsStrictlyErgodicAddGroupModel G ν μ) :
    VAddInvariantMeasure G X μ :=
  h.1

/-- Accessor for `IsProbabilityMeasure` on the model space. -/
theorem IsStrictlyErgodicAddGroupModel.isProbabilityMeasure {G Y X : Type*} [AddMonoid G]
    [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsStrictlyErgodicAddGroupModel G ν μ) :
    IsProbabilityMeasure μ :=
  h.2.1

/-- Accessor for `Measure.IsOpenPosMeasure` on the model space. -/
theorem IsStrictlyErgodicAddGroupModel.isOpenPosMeasure {G Y X : Type*} [AddMonoid G]
    [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsStrictlyErgodicAddGroupModel G ν μ) :
    μ.IsOpenPosMeasure :=
  h.2.2.1

/-- Accessor for `IsAddGroupStrictlyErgodic` on the model space. -/
theorem IsStrictlyErgodicAddGroupModel.isAddGroupStrictlyErgodic {G Y X : Type*} [AddMonoid G]
    [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsStrictlyErgodicAddGroupModel G ν μ) :
    IsAddGroupStrictlyErgodic G X :=
  h.2.2.2.1

/-- Accessor for `IsFullMeasureAddActionIsomorphic` between `(Y, ν)` and `(X, μ)`. -/
theorem IsStrictlyErgodicAddGroupModel.isFullMeasureAddActionIsomorphic {G Y X : Type*}
    [AddMonoid G] [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y]
    [MeasurableSpace X] {ν : Measure Y} {μ : Measure X}
    (h : IsStrictlyErgodicAddGroupModel G ν μ) :
    IsFullMeasureAddActionIsomorphic G ν μ :=
  h.2.2.2.2

/-- The model measure `μ` coincides with the unique invariant probability measure on `X`. -/
theorem IsStrictlyErgodicAddGroupModel.eq_uniqueInvariantMeasure {G Y X : Type*} [AddMonoid G]
    [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsStrictlyErgodicAddGroupModel G ν μ) :
    μ = h.isAddGroupStrictlyErgodic.isAddGroupUniquelyErgodic.uniqueInvariantMeasure :=
  h.isAddGroupStrictlyErgodic.isAddGroupUniquelyErgodic.eq_uniqueInvariantMeasure
    h.vaddInvariantMeasure h.isProbabilityMeasure

/-- The model measure `μ` is ergodic for the `G`-action on `X`. -/
theorem IsStrictlyErgodicAddGroupModel.ergodicVAdd {G Y X : Type*} [AddMonoid G]
    [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsStrictlyErgodicAddGroupModel G ν μ) :
    ErgodicVAdd G X μ :=
  h.eq_uniqueInvariantMeasure.symm ▸
    h.isAddGroupStrictlyErgodic.isAddGroupUniquelyErgodic.ergodicVAdd

/-- If `(Y, ν)` admits a strictly ergodic additive-group model and `MeasurableConstVAdd G Y`
holds, then `ν` is `G`-invariant. -/
theorem IsStrictlyErgodicAddGroupModel.vaddInvariantMeasure_source {G Y X : Type*} [AddMonoid G]
    [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableConstVAdd G Y] {ν : Measure Y} {μ : Measure X}
    (h : IsStrictlyErgodicAddGroupModel G ν μ) : VAddInvariantMeasure G Y ν :=
  h.isFullMeasureAddActionIsomorphic.vaddInvariantMeasure_of_measurable h.vaddInvariantMeasure

/-- If `(Y, ν)` admits a strictly ergodic additive-group model and `MeasurableConstVAdd G Y`
holds, then `ν` is ergodic for the `G`-action on `Y`. -/
theorem IsStrictlyErgodicAddGroupModel.ergodicVAdd_source {G Y X : Type*} [AddMonoid G]
    [AddAction G Y] [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableConstVAdd G Y] {ν : Measure Y} {μ : Measure X}
    (h : IsStrictlyErgodicAddGroupModel G ν μ) : ErgodicVAdd G Y ν :=
  (h.isFullMeasureAddActionIsomorphic.ergodicVAdd_iff h.vaddInvariantMeasure_source
    h.vaddInvariantMeasure).mpr h.ergodicVAdd

/-- Any strictly ergodic `G`-action carrying a `G`-invariant open-positive probability measure `μ`
is a strictly ergodic additive-group model for itself. -/
theorem IsAddGroupStrictlyErgodic.isStrictlyErgodicAddGroupModel_self {G X : Type*} [AddMonoid G]
    [AddAction G X] [TopologicalSpace X] [MeasurableSpace X]
    (h : IsAddGroupStrictlyErgodic G X) (μ : Measure X)
    [hinv : VAddInvariantMeasure G X μ] [hprob : IsProbabilityMeasure μ]
    [hpos : μ.IsOpenPosMeasure] :
    IsStrictlyErgodicAddGroupModel G μ μ :=
  ⟨hinv, hprob, hpos, h, IsFullMeasureAddActionIsomorphic.refl G μ⟩

/-- Being a strictly ergodic additive-group model is invariant on the left under
`IsFullMeasureAddActionIsomorphic`. -/
theorem IsFullMeasureAddActionIsomorphic.isStrictlyErgodicAddGroupModel_iff {G Y₁ Y₂ X : Type*}
    [AddMonoid G] [AddAction G Y₁] [AddAction G Y₂] [AddAction G X] [TopologicalSpace X]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace X]
    {ν₁ : Measure Y₁} {ν₂ : Measure Y₂} (h : IsFullMeasureAddActionIsomorphic G ν₁ ν₂)
    (μ : Measure X) :
    IsStrictlyErgodicAddGroupModel G ν₁ μ ↔ IsStrictlyErgodicAddGroupModel G ν₂ μ :=
  ⟨fun ⟨h1, h2, h3, h4, hiso⟩ ↦ ⟨h1, h2, h3, h4, h.symm.trans hiso⟩,
    fun ⟨h1, h2, h3, h4, hiso⟩ ↦ ⟨h1, h2, h3, h4, h.trans hiso⟩⟩

end AddGroupErgodicModels

/-! ### 3. Unconditional discrete Følner equidistribution bridge -/

section FolnerEquidistributionBridge

private lemma withDiscreteMultiplicative {G : Type*} [AddCommGroup G] {P : Prop}
    (h : ∀ [TopologicalSpace (Multiplicative G)] [DiscreteTopology (Multiplicative G)]
      [IsTopologicalGroup (Multiplicative G)] [MeasurableSpace (Multiplicative G)]
      [MeasurableSingletonClass (Multiplicative G)] [BorelSpace (Multiplicative G)]
      [MeasurableMul (Multiplicative G)], P) : P := by
  let _ : TopologicalSpace (Multiplicative G) := ⊥
  have _ : DiscreteTopology (Multiplicative G) := ⟨rfl⟩
  have _ : IsTopologicalGroup (Multiplicative G) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let _ : MeasurableSpace (Multiplicative G) := ⊤
  have _ : MeasurableSingletonClass (Multiplicative G) := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace (Multiplicative G) :=
    ⟨(@borel_eq_top_of_discrete (Multiplicative G) _ _).symm⟩
  have _ : MeasurableMul (Multiplicative G) :=
    ⟨fun _ ↦ continuous_of_discreteTopology.measurable,
      fun _ ↦ continuous_of_discreteTopology.measurable⟩
  exact h

private lemma discrete_count_isFiniteMeasureOnCompacts {G₁ : Type*} [TopologicalSpace G₁]
    [DiscreteTopology G₁] [MeasurableSpace G₁] [MeasurableSingletonClass G₁] :
    IsFiniteMeasureOnCompacts (Measure.count : Measure G₁) :=
  ⟨fun _ hK ↦ Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩

private lemma discrete_count_isMulLeftInvariant {G₁ : Type*} [Group G₁] [MeasurableSpace G₁]
    [MeasurableMul G₁] :
    (Measure.count : Measure G₁).IsMulLeftInvariant := by
  refine ⟨fun g ↦ ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_const_mul g) hs,
    Measure.count_apply (hs.preimage (measurable_const_mul g)),
    Measure.count_apply hs,
    show (g * ·) ⁻¹' s = (g⁻¹ * ·) '' s by
      ext x; exact ⟨fun hx ↦ ⟨g * x, hx, by simp⟩,
        fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩,
    (mul_right_injective g⁻¹).encard_image s]

private lemma isGroupUniquelyErgodic_multiplicative_of_add {G X : Type*} [AddCommGroup G]
    [AddAction G X] [MeasurableSpace X] (h : IsAddGroupUniquelyErgodic G X) :
    ∃ hm : IsGroupUniquelyErgodic (Multiplicative G) X,
      hm.uniqueInvariantMeasure = h.uniqueInvariantMeasure := by
  have hinv_iff : ∀ ρ : Measure X,
      SMulInvariantMeasure (Multiplicative G) X ρ ↔ VAddInvariantMeasure G X ρ := fun ρ ↦ by
    refine ⟨fun hs ↦ ⟨fun g s hsm ↦ ?_⟩, fun hv ↦ ⟨fun k s hsm ↦ ?_⟩⟩
    · have hpre : (g +ᵥ ·) ⁻¹' s = (Multiplicative.ofAdd g • ·) ⁻¹' s := rfl
      rw [hpre]
      exact hs.measure_preimage_smul (Multiplicative.ofAdd g) hsm
    · have hpre : (k • ·) ⁻¹' s = (k.toAdd +ᵥ ·) ⁻¹' s := rfl
      rw [hpre]
      exact hv.measure_preimage_vadd k.toAdd hsm
  have hm : IsGroupUniquelyErgodic (Multiplicative G) X := by
    rw [isGroupUniquelyErgodic_iff]
    refine ⟨h.uniqueInvariantMeasure,
      ⟨(hinv_iff _).mpr h.vaddInvariantMeasure_uniqueInvariantMeasure,
        h.isProbabilityMeasure_uniqueInvariantMeasure⟩,
      fun ρ ⟨hρ_inv, hρ_prob⟩ ↦ h.eq_uniqueInvariantMeasure ((hinv_iff ρ).mp hρ_inv) hρ_prob⟩
  refine ⟨hm, (hm.eq_uniqueInvariantMeasure
    ((hinv_iff _).mpr h.vaddInvariantMeasure_uniqueInvariantMeasure)
    h.isProbabilityMeasure_uniqueInvariantMeasure).symm⟩

private lemma isCompactLeftFolnerSeq_count_map_ofAdd {G : Type*} [AddCommGroup G]
    [TopologicalSpace (Multiplicative G)] [DiscreteTopology (Multiplicative G)]
    [MeasurableSpace (Multiplicative G)] [MeasurableSingletonClass (Multiplicative G)]
    {Φ : ℕ → Finset G} (hΦ : Dynamics.IsFolnerSeq Φ) :
    IsCompactLeftFolnerSeq (Measure.count : Measure (Multiplicative G))
      (fun n ↦ (((Φ n).map Multiplicative.ofAdd.toEmbedding : Finset (Multiplicative G)) :
        Set (Multiplicative G))) := by
  classical
  let F : ℕ → Finset (Multiplicative G) := fun n ↦ (Φ n).map Multiplicative.ofAdd.toEmbedding
  rw [isCompactLeftFolnerSeq_iff]
  refine ⟨fun n ↦ (F n).finite_toSet.isCompact, fun n ↦ ?_, fun K hK hKne ↦ ?_⟩
  · rw [Measure.count_apply_finset, Finset.card_map]
    exact Nat.cast_pos.mpr (hΦ.card_pos n)
  · let Kf : Finset (Multiplicative G) := hK.finite_of_discrete.toFinset
    have hKf_mem : ∀ k : Multiplicative G, k ∈ Kf ↔ k ∈ K := fun k ↦
      hK.finite_of_discrete.mem_toFinset
    obtain ⟨k₀, hk₀⟩ := hKne
    have h_sub : ∀ n : ℕ, symmDiff (K * (F n : Set (Multiplicative G))) (F n : Set _) ⊆
        ⋃ k ∈ Kf, symmDiff (k • (F n : Set (Multiplicative G))) (F n : Set _) := fun n x hx ↦ by
      rw [mem_iUnion₂]
      rcases hx with ⟨⟨k, hk, y, hy, rfl⟩, hxF⟩ | ⟨hxF, hxKF⟩
      · exact ⟨k, (hKf_mem k).mpr hk, Or.inl ⟨Set.smul_mem_smul_set hy, hxF⟩⟩
      · refine ⟨k₀, (hKf_mem k₀).mpr hk₀, Or.inr ⟨hxF, fun hk₀F ↦ hxKF ?_⟩⟩
        rcases Set.mem_smul_set.mp hk₀F with ⟨y, hy, rfl⟩
        exact Set.mem_mul.mpr ⟨k₀, hk₀, y, hy, rfl⟩
    have h_le : ∀ n : ℕ,
        ((Measure.count (symmDiff (K * (F n : Set (Multiplicative G))) (F n : Set _))).toReal /
          (Measure.count (F n : Set (Multiplicative G))).toReal) ≤
        ∑ k ∈ Kf, (((Φ n ∆ (Φ n).image (· + k.toAdd)).card : ℝ) / ((Φ n).card : ℝ)) := fun n ↦ by
      have hcard_pos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.mpr (hΦ.card_pos n)
      have hden : (Measure.count (F n : Set (Multiplicative G))).toReal = ((Φ n).card : ℝ) := by
        rw [Measure.count_apply_finset, ENNReal.toReal_natCast, Finset.card_map]
      rw [hden, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hcard_pos.le
      have hm_le : Measure.count (symmDiff (K * (F n : Set (Multiplicative G))) (F n : Set _)) ≤
          ∑ k ∈ Kf, Measure.count (symmDiff (k • (F n : Set (Multiplicative G))) (F n : Set _)) :=
        (measure_mono (h_sub n)).trans (measure_biUnion_finset_le Kf _)
      have hfin_term : ∀ k ∈ Kf,
          Measure.count (symmDiff (k • (F n : Set (Multiplicative G))) (F n : Set _)) ≠ ⊤ :=
        fun k _ ↦ measure_symmDiff_ne_top
          (Measure.count_apply_lt_top.mpr ((F n).finite_toSet.image (k * ·))).ne
          (Measure.count_apply_lt_top.mpr (F n).finite_toSet).ne
      have htoReal : (Measure.count (symmDiff (K * (F n : Set (Multiplicative G)))
            (F n : Set _))).toReal ≤
          ∑ k ∈ Kf, (Measure.count (symmDiff (k • (F n : Set (Multiplicative G)))
            (F n : Set _))).toReal := by
        rw [← ENNReal.toReal_sum hfin_term]
        exact ENNReal.toReal_mono
          (ENNReal.sum_lt_top.mpr fun k hk ↦ (hfin_term k hk).lt_top).ne hm_le
      refine htoReal.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      have h_smul_set : (k • (F n : Set (Multiplicative G))) =
          (((((Φ n).image (· + k.toAdd)).map Multiplicative.ofAdd.toEmbedding :
            Finset (Multiplicative G)) : Set (Multiplicative G))) := by
        ext z
        simp only [F, Set.mem_smul_set, Finset.mem_coe, Finset.mem_map, Finset.mem_image,
          Equiv.toEmbedding_apply, smul_eq_mul]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a + k.toAdd, ⟨a, ha, rfl⟩, by rw [ofAdd_add, ofAdd_toAdd, mul_comm]⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨Multiplicative.ofAdd a, ⟨a, ha, rfl⟩, by rw [ofAdd_add, ofAdd_toAdd, mul_comm]⟩
      have hcard_symm : (((Φ n).image (· + k.toAdd)).map Multiplicative.ofAdd.toEmbedding ∆
          F n).card = (Φ n ∆ (Φ n).image (· + k.toAdd)).card := by
        have heq : ((Φ n).image (· + k.toAdd)).map Multiplicative.ofAdd.toEmbedding ∆ F n =
            ((Φ n).image (· + k.toAdd) ∆ Φ n).map Multiplicative.ofAdd.toEmbedding := by
          ext z
          simp only [F, Finset.mem_symmDiff, Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
            · exact ⟨a, Or.inl ⟨ha, fun h ↦ hnot ⟨a, h, rfl⟩⟩, rfl⟩
            · exact ⟨a, Or.inr ⟨ha, fun h ↦ hnot ⟨a, h, rfl⟩⟩, rfl⟩
          · rintro ⟨a, ha | ha, rfl⟩
            · exact Or.inl ⟨⟨a, ha.1, rfl⟩, fun ⟨b, hb, hab⟩ ↦
                ha.2 (Multiplicative.ofAdd.injective hab ▸ hb)⟩
            · exact Or.inr ⟨⟨a, ha.1, rfl⟩, fun ⟨b, hb, hab⟩ ↦
                ha.2 (Multiplicative.ofAdd.injective hab ▸ hb)⟩
        rw [heq, Finset.card_map, symmDiff_comm]
      rw [h_smul_set, ← Finset.coe_symmDiff, Measure.count_apply_finset, ENNReal.toReal_natCast,
        hcard_symm]
    have h_sum_lim : Tendsto (fun n ↦
        ∑ k ∈ Kf, (((Φ n ∆ (Φ n).image (· + k.toAdd)).card : ℝ) / ((Φ n).card : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Kf fun k _ ↦ hΦ.tendsto_symmDiff_add k.toAdd
    exact squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      h_le h_sum_lim

private lemma folnerAverage_count_map_ofAdd {G X : Type*} [AddCommGroup G] [AddAction G X]
    [MeasurableSpace (Multiplicative G)] [MeasurableSingletonClass (Multiplicative G)]
    (Φ₀ : Finset G) (φ : X → ℝ) (x : X) :
    folnerAverage (Measure.count : Measure (Multiplicative G))
      (((Φ₀.map Multiplicative.ofAdd.toEmbedding : Finset (Multiplicative G)) :
        Set (Multiplicative G))) φ x =
      ((Φ₀.card : ℝ)⁻¹ * ∑ g ∈ Φ₀, φ (g +ᵥ x)) := by
  let F₀ : Finset (Multiplicative G) := Φ₀.map Multiplicative.ofAdd.toEmbedding
  have h_int_on : IntegrableOn (fun k ↦ φ (k • x)) (F₀ : Set (Multiplicative G)) Measure.count := by
    rw [← (F₀ : Set (Multiplicative G)).biUnion_of_singleton,
      integrableOn_finite_biUnion F₀.finite_toSet]
    exact fun _ _ ↦ integrableOn_singleton (hx := by simp)
  rw [folnerAverage_apply, Measure.count_apply_finset, ENNReal.toReal_natCast,
    setIntegral_finset F₀ h_int_on]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, F₀,
    Finset.card_map, Finset.sum_map, Equiv.toEmbedding_apply]
  rfl

/-- **Uniform Følner equidistribution for uniquely ergodic additive actions**: along any discrete
Følner sequence `Φ : ℕ → Finset G`, the Følner averages of any continuous observable `f : C(X, ℝ)`
converge uniformly on `X` to `∫ y, f y ∂h.uniqueInvariantMeasure`. -/
theorem IsAddGroupUniquelyErgodic.tendstoUniformly_folnerAverage_vadd {G X : Type*}
    [AddCommGroup G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [AddAction G X] [ContinuousConstVAdd G X]
    (h : IsAddGroupUniquelyErgodic G X) (Φ : ℕ → Finset G) (hΦ : Dynamics.IsFolnerSeq Φ)
    (f : C(X, ℝ)) :
    TendstoUniformly (fun N x ↦ ((Φ N).card : ℝ)⁻¹ * ∑ g ∈ Φ N, f (g +ᵥ x))
      (fun _ ↦ ∫ y, f y ∂h.uniqueInvariantMeasure) atTop := by
  refine withDiscreteMultiplicative (G := G) fun [_] [_] [_] [_] [_] [_] [_] ↦ ?_
  have _ : ContinuousSMul (Multiplicative G) X :=
    ⟨continuous_prod_of_discrete_left.mpr fun k ↦ continuous_const_vadd k.toAdd⟩
  have _ : IsFiniteMeasureOnCompacts (Measure.count : Measure (Multiplicative G)) :=
    discrete_count_isFiniteMeasureOnCompacts
  have _ : (Measure.count : Measure (Multiplicative G)).IsMulLeftInvariant :=
    discrete_count_isMulLeftInvariant
  obtain ⟨hm, hm_eq⟩ := isGroupUniquelyErgodic_multiplicative_of_add h
  have hF := isCompactLeftFolnerSeq_count_map_ofAdd hΦ
  have ht := hm.tendstoUniformly_folnerAverage_integral hF f
  rw [hm_eq] at ht
  have h_eq : (fun N x ↦ ((Φ N).card : ℝ)⁻¹ * ∑ g ∈ Φ N, f (g +ᵥ x)) =
      fun N x ↦ folnerAverage (Measure.count : Measure (Multiplicative G))
        (((Φ N).map Multiplicative.ofAdd.toEmbedding : Finset (Multiplicative G)) :
          Set (Multiplicative G)) f x := by
    ext N x
    exact (folnerAverage_count_map_ofAdd (Φ N) f x).symm
  rwa [h_eq]

/-- **Uniform density of hitting times into null-frontier sets**: for a uniquely ergodic continuous
additive action of `G` on a compact metric Borel space `X`, any measurable `D : Set X` with
`h.uniqueInvariantMeasure (frontier D) = 0`, and any `x : X`, the hitting-time set
`{g : G | g +ᵥ x ∈ D}` has uniform density `h.uniqueInvariantMeasure.real D`. -/
theorem IsAddGroupUniquelyErgodic.hasUniformDensity_orbit_mem_of_frontier_eq_zero {G X : Type*}
    [AddCommGroup G] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddAction G X] [ContinuousConstVAdd G X]
    (h : IsAddGroupUniquelyErgodic G X) {D : Set X} (hD : MeasurableSet D)
    (hfr : h.uniqueInvariantMeasure (frontier D) = 0) (x : X) :
    Dynamics.HasUniformDensity {g : G | g +ᵥ x ∈ D} (h.uniqueInvariantMeasure.real D) := by
  classical
  rw [Dynamics.hasUniformDensity_def]
  refine ⟨measureReal_nonneg, fun Φ hΦ ↦ ?_⟩
  refine withDiscreteMultiplicative (G := G) fun [_] [_] [_] [_] [_] [_] [_] ↦ ?_
  have _ : ContinuousSMul (Multiplicative G) X :=
    ⟨continuous_prod_of_discrete_left.mpr fun k ↦ continuous_const_vadd k.toAdd⟩
  have _ : IsFiniteMeasureOnCompacts (Measure.count : Measure (Multiplicative G)) :=
    discrete_count_isFiniteMeasureOnCompacts
  have _ : IsProbabilityMeasure h.uniqueInvariantMeasure :=
    h.isProbabilityMeasure_uniqueInvariantMeasure
  have hF := isCompactLeftFolnerSeq_count_map_ofAdd hΦ
  have htend : ∀ f : C(X, ℝ), Tendsto
      (fun n ↦ folnerAverage (Measure.count : Measure (Multiplicative G))
        (((Φ n).map Multiplicative.ofAdd.toEmbedding : Finset (Multiplicative G)) :
          Set (Multiplicative G)) f x)
      atTop (𝓝 (∫ y, f y ∂h.uniqueInvariantMeasure)) := fun f ↦ by
    refine ((h.tendstoUniformly_folnerAverage_vadd Φ hΦ f).tendsto_at x).congr fun n ↦ ?_
    exact (folnerAverage_count_map_ofAdd (Φ n) f x).symm
  have hind := tendsto_folnerAverage_indicator_of_measure_frontier_eq_zero hF (x := x) htend hD hfr
  refine hind.congr fun n ↦ ?_
  rw [folnerAverage_count_map_ofAdd (Φ n) (D.indicator (fun _ ↦ (1 : ℝ))) x]
  have hsum : ∑ g ∈ Φ n, D.indicator (fun _ ↦ (1 : ℝ)) (g +ᵥ x) =
      (((Φ n).filter (· ∈ {g : G | g +ᵥ x ∈ D})).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : g +ᵥ x ∈ D <;> simp [hg]
  rw [hsum, inv_mul_eq_div]

/-- Uniform Følner averaging on `C(X, ℝ)` for a strictly ergodic additive-group model `(X, μ)`. -/
theorem IsStrictlyErgodicAddGroupModel.tendstoUniformly_folnerAverage_vadd {G Y X : Type*}
    [AddCommGroup G] [AddAction G Y] [AddAction G X] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace Y] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsStrictlyErgodicAddGroupModel G ν μ)
    (Φ : ℕ → Finset G) (hΦ : Dynamics.IsFolnerSeq Φ) (f : C(X, ℝ)) :
    TendstoUniformly (fun N x ↦ ((Φ N).card : ℝ)⁻¹ * ∑ g ∈ Φ N, f (g +ᵥ x))
      (fun _ ↦ ∫ y, f y ∂μ) atTop := by
  have _ : ContinuousConstVAdd G X := h.isAddGroupStrictlyErgodic.continuousConstVAdd
  simpa [← h.eq_uniqueInvariantMeasure] using
    h.isAddGroupStrictlyErgodic.isAddGroupUniquelyErgodic.tendstoUniformly_folnerAverage_vadd
      Φ hΦ f

/-- Uniform density of hitting times into null-frontier sets for a compact metric strictly ergodic
additive-group model `(X, μ)`. -/
theorem IsStrictlyErgodicAddGroupModel.hasUniformDensity_orbit_mem_of_frontier_eq_zero
    {G Y X : Type*} [AddCommGroup G] [AddAction G Y] [AddAction G X]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace Y] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure Y} {μ : Measure X} (h : IsStrictlyErgodicAddGroupModel G ν μ)
    {D : Set X} (hD : MeasurableSet D) (hfr : μ (frontier D) = 0) (x : X) :
    Dynamics.HasUniformDensity {g : G | g +ᵥ x ∈ D} (μ.real D) := by
  have _ : ContinuousConstVAdd G X := h.isAddGroupStrictlyErgodic.continuousConstVAdd
  have hfr' : h.isAddGroupStrictlyErgodic.isAddGroupUniquelyErgodic.uniqueInvariantMeasure
      (frontier D) = 0 := h.eq_uniqueInvariantMeasure ▸ hfr
  simpa [← h.eq_uniqueInvariantMeasure] using
    h.isAddGroupStrictlyErgodic.isAddGroupUniquelyErgodic
      |>.hasUniformDensity_orbit_mem_of_frontier_eq_zero hD hfr' x

end FolnerEquidistributionBridge

/-! ### 4. Weiss's Abelian Jewett–Krieger theorem and uniform-density corollaries -/

section Pillars

/-- **Weiss's Abelian Jewett–Krieger Theorem** (Weiss 1985/1989; Rosenthal 1988): every ergodic
atomless (`NullSingletonClass`) probability-preserving measurable action of a countable abelian
group `G` on a standard Borel space `(Y, ν)` admits a compact metric Borel strictly ergodic
additive-group model `(X, μ)`. -/
megatheorem weiss_abelian_jewett_krieger
    (G : Type u) [AddCommGroup G] [Countable G]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (nu : Measure Y) [IsProbabilityMeasure nu] [NullSingletonClass nu]
    [AddAction G Y] [MeasurableConstVAdd G Y] [ErgodicVAdd G Y nu] :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction G X) (mu : Measure X),
      IsStrictlyErgodicAddGroupModel G nu mu

/-- **Uniform Følner Averaging Corollary of Weiss's Abelian Jewett–Krieger Theorem**: returns a
compact metric Borel strictly ergodic additive-group model `(X, μ)` together with uniform Følner
convergence of every continuous observable `f : C(X, ℝ)` along every discrete Følner sequence
`Φ : ℕ → Finset G`. -/
@[megatheorem_corollary]
theorem weiss_abelian_jewett_krieger_uniform_folner
    (G : Type u) [AddCommGroup G] [Countable G]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [AddAction G Y] [MeasurableConstVAdd G Y] [ErgodicVAdd G Y ν] :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction G X) (μ : Measure X),
      IsStrictlyErgodicAddGroupModel G ν μ ∧
        ∀ (Φ : ℕ → Finset G), Dynamics.IsFolnerSeq Φ → ∀ f : C(X, ℝ),
          TendstoUniformly (fun N (x : X) ↦ ((Φ N).card : ℝ)⁻¹ * ∑ g ∈ Φ N, f (g +ᵥ x))
            (fun _ ↦ ∫ y, f y ∂μ) atTop := by
  obtain ⟨X, mX, cX, msX, bX, aX, μ, hmod⟩ := weiss_abelian_jewett_krieger G ν
  exact ⟨X, mX, cX, msX, bX, aX, μ, hmod,
    fun Φ hΦ f ↦ hmod.tendstoUniformly_folnerAverage_vadd Φ hΦ f⟩

/-- **Uniform-Density Frontier Corollary of Weiss's Abelian Jewett–Krieger Theorem**: returns a
compact metric Borel strictly ergodic additive-group model `(X, μ)` full-measure isomorphic to
`(Y, ν)` such that every measurable `D : Set X` with `μ (frontier D) = 0` and every `x : X`
satisfies `Dynamics.HasUniformDensity {g : G | g +ᵥ x ∈ D} (μ.real D)`. -/
@[megatheorem_corollary]
theorem weiss_abelian_jewett_krieger_uniform_density_frontier
    (G : Type u) [AddCommGroup G] [Countable G]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [AddAction G Y] [MeasurableConstVAdd G Y] [ErgodicVAdd G Y ν] :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction G X) (μ : Measure X),
      VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
        ContinuousConstVAdd G X ∧ AddAction.IsMinimal G X ∧
        IsFullMeasureAddActionIsomorphic G ν μ ∧
        ∀ {D : Set X}, MeasurableSet D → μ (frontier D) = 0 → ∀ x : X,
          Dynamics.HasUniformDensity {g : G | g +ᵥ x ∈ D} (μ.real D) := by
  obtain ⟨X, mX, cX, msX, bX, aX, μ, hmod⟩ := weiss_abelian_jewett_krieger G ν
  exact ⟨X, mX, cX, msX, bX, aX, μ, hmod.vaddInvariantMeasure, hmod.isProbabilityMeasure,
    hmod.isOpenPosMeasure, hmod.isAddGroupStrictlyErgodic.continuousConstVAdd,
    hmod.isAddGroupStrictlyErgodic.isMinimal, hmod.isFullMeasureAddActionIsomorphic,
    fun hD hfr x ↦ hmod.hasUniformDensity_orbit_mem_of_frontier_eq_zero hD hfr x⟩

end Pillars

/-! ### 5. Base cases and hypothesis-sharpness witnesses (under standard Lean axioms) -/

section StandardAxiomWitnesses

private lemma nullSingletonClass_haarAddCircle_unit :
    NullSingletonClass (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  refine ⟨fun x ↦ ?_⟩
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  rw [← hvol, ← Metric.closedBall_zero (x := x), AddCircle.volume_closedBall]
  simp

private lemma addOrderOf_sqrt_two_unit :
    addOrderOf (↑(Real.sqrt 2) : UnitAddCircle) = 0 := by
  rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact irrational_sqrt_two

/-- **Base case under standard Lean axioms**: the irrational rotation `ℤ`-action
`z +ᵥ x := z • (↑(Real.sqrt 2) : UnitAddCircle) + x` on `(UnitAddCircle, AddCircle.haarAddCircle)`
is atomless (`NullSingletonClass`), measurable, ergodic (`ErgodicVAdd`), and a compact metric
strictly ergodic additive-group model for itself. -/
theorem isStrictlyErgodicAddGroupModel_irrational_rotation_unit :
    let _ : AddAction ℤ UnitAddCircle :=
      { vadd := fun z x ↦ z • (↑(Real.sqrt 2) : UnitAddCircle) + x
        zero_vadd := fun x ↦ by
          change (0 : ℤ) • (↑(Real.sqrt 2) : UnitAddCircle) + x = x
          rw [zero_zsmul, zero_add]
        add_vadd := fun z₁ z₂ x ↦ by
          change (z₁ + z₂) • (↑(Real.sqrt 2) : UnitAddCircle) + x =
            z₁ • (↑(Real.sqrt 2) : UnitAddCircle) + (z₂ • (↑(Real.sqrt 2) : UnitAddCircle) + x)
          rw [add_zsmul, add_assoc] }
    NullSingletonClass (AddCircle.haarAddCircle : Measure UnitAddCircle) ∧
      MeasurableConstVAdd ℤ UnitAddCircle ∧
      ErgodicVAdd ℤ UnitAddCircle AddCircle.haarAddCircle ∧
      IsStrictlyErgodicAddGroupModel ℤ (AddCircle.haarAddCircle : Measure UnitAddCircle)
        (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  intro act
  let a : UnitAddCircle := ↑(Real.sqrt 2)
  have ha_ord : addOrderOf a = 0 := addOrderOf_sqrt_two_unit
  have hvadd_eq : ∀ (z : ℤ) (x : UnitAddCircle), z +ᵥ x = z • a + x := fun _ _ ↦ rfl
  have hcont : ContinuousConstVAdd ℤ UnitAddCircle :=
    ⟨fun z ↦ by simpa [hvadd_eq] using continuous_const_add (z • a)⟩
  have hmeas : MeasurableConstVAdd ℤ UnitAddCircle :=
    ⟨fun z ↦ (continuous_const_vadd z).measurable⟩
  have hinv : VAddInvariantMeasure ℤ UnitAddCircle AddCircle.haarAddCircle :=
    ⟨fun z s hs ↦ by
      have hpre : (z +ᵥ ·) ⁻¹' s = (z • a + ·) ⁻¹' s := rfl
      rw [hpre]
      exact (measurePreserving_add_left AddCircle.haarAddCircle (z • a)).measure_preimage
        hs.nullMeasurableSet⟩
  have herg1 : Ergodic ((1 : ℤ) +ᵥ ·) (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    have h1_eq : ((1 : ℤ) +ᵥ · : UnitAddCircle → UnitAddCircle) = (a + ·) := by
      ext x; simp [hvadd_eq, a]
    rw [h1_eq, AddCircle.ergodic_add_left_haarAddCircle]
    exact ha_ord
  have herg : ErgodicVAdd ℤ UnitAddCircle AddCircle.haarAddCircle := by
    refine ⟨fun {s} hs hs_inv ↦ ?_⟩
    exact herg1.quasiErgodic.aeconst_set hs.nullMeasurableSet (hs_inv 1)
  have hmin : AddAction.IsMinimal ℤ UnitAddCircle := ⟨fun x ↦ by
    have hd : DenseRange (fun z : ℤ ↦ z • a) := AddCircle.denseRange_zsmul_iff.mpr ha_ord
    have h_orbit : AddAction.orbit ℤ x = range ((· + x) ∘ fun z : ℤ ↦ z • a) := by
      ext y; simp [AddAction.mem_orbit_iff, hvadd_eq]
    rw [h_orbit]
    exact (Homeomorph.addRight x).surjective.denseRange.comp hd (continuous_add_const x)⟩
  have hue : IsAddGroupUniquelyErgodic ℤ UnitAddCircle := by
    refine ⟨AddCircle.haarAddCircle, ⟨hinv, inferInstance⟩, fun ρ ⟨hρ_inv, hρ_prob⟩ ↦ ?_⟩
    have : IsProbabilityMeasure ρ := hρ_prob
    have hmp1 : MeasurePreserving (a + ·) ρ ρ := by
      have h1_eq : (a + · : UnitAddCircle → UnitAddCircle) = ((1 : ℤ) +ᵥ ·) := by
        ext x; simp [hvadd_eq, a]
      rw [h1_eq]
      exact measurePreserving_vadd (1 : ℤ) ρ
    have hue1 : IsUniquelyErgodic (a + ·) := AddCircle.isUniquelyErgodic_add_left_iff.mpr ha_ord
    exact (hue1.eq_uniqueErgodicMeasure hmp1 hρ_prob).trans
      (AddCircle.uniqueErgodicMeasure_add_left hue1)
  have hse : IsAddGroupStrictlyErgodic ℤ UnitAddCircle := ⟨hcont, hmin, hue⟩
  exact ⟨nullSingletonClass_haarAddCircle_unit, hmeas, herg,
    hse.isStrictlyErgodicAddGroupModel_self AddCircle.haarAddCircle⟩

/-- **Sharpness of `ErgodicVAdd G Y ν`**: no non-ergodic invariant additive-action system admits a
strictly ergodic (or uniquely ergodic) additive-group model on any topological measurable space. -/
theorem not_exists_strictlyErgodicAddGroupModel_of_not_ergodic {G Y : Type*} [AddMonoid G]
    [AddAction G Y] [MeasurableSpace Y] {ν : Measure Y} (hν : VAddInvariantMeasure G Y ν)
    (hnot : ¬ ErgodicVAdd G Y ν) :
    ¬ ∃ (X : Type*) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : AddAction G X)
      (μ : Measure X), IsStrictlyErgodicAddGroupModel G ν μ := by
  rintro ⟨X, _, _, _, μ, hmod⟩
  exact hnot ((hmod.isFullMeasureAddActionIsomorphic.ergodicVAdd_iff hν
    hmod.vaddInvariantMeasure).mpr hmod.ergodicVAdd)

/-- **Concrete sharpness witness for `ErgodicVAdd G Y ν`**: the trivial `ℤ`-action on
`(UnitAddCircle, AddCircle.haarAddCircle)` satisfies `[IsProbabilityMeasure]`,
`[NullSingletonClass]`, `[MeasurableConstVAdd]`, and `VAddInvariantMeasure`, fails `ErgodicVAdd`,
and admits no compact metric Borel strictly ergodic additive-group model. -/
theorem exists_vaddInvariant_not_exists_strictlyErgodicAddGroupModel :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Countable G)
      (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
      (ν : Measure Y) (_ : IsProbabilityMeasure ν) (_ : NullSingletonClass ν)
      (_ : AddAction G Y) (_ : MeasurableConstVAdd G Y),
      VAddInvariantMeasure G Y ν ∧ ¬ ErgodicVAdd G Y ν ∧
        ¬ ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
          (_ : BorelSpace X) (_ : AddAction G X) (μ : Measure X),
          IsStrictlyErgodicAddGroupModel G ν μ := by
  let act : AddAction ℤ UnitAddCircle :=
    { vadd := fun _ x ↦ x
      zero_vadd := fun _ ↦ rfl
      add_vadd := fun _ _ _ ↦ rfl }
  have hmeas : MeasurableConstVAdd ℤ UnitAddCircle := ⟨fun _ ↦ measurable_id⟩
  have hinv : VAddInvariantMeasure ℤ UnitAddCircle AddCircle.haarAddCircle :=
    ⟨fun _ _ _ ↦ rfl⟩
  have hnot_erg : ¬ ErgodicVAdd ℤ UnitAddCircle AddCircle.haarAddCircle := by
    intro herg
    have h0_erg : Ergodic ((0 : UnitAddCircle) + ·) AddCircle.haarAddCircle := by
      refine .of_preimage_eq (measurePreserving_add_left AddCircle.haarAddCircle 0)
        fun s hs _ ↦ ?_
      have hs_inv : ∀ z : ℤ, (z +ᵥ ·) ⁻¹' s =ᵐ[AddCircle.haarAddCircle] s := fun _ ↦ .rfl
      exact herg.aeconst_of_forall_preimage_vadd_ae_eq hs hs_inv
    rw [AddCircle.ergodic_add_left_haarAddCircle] at h0_erg
    simp at h0_erg
  refine ⟨ℤ, inferInstance, inferInstance, UnitAddCircle, inferInstance, inferInstance,
    AddCircle.haarAddCircle, inferInstance, nullSingletonClass_haarAddCircle_unit, act, hmeas,
    hinv, hnot_erg, ?_⟩
  rintro ⟨X, _, _, _, _, _, μ, hmod⟩
  exact not_exists_strictlyErgodicAddGroupModel_of_not_ergodic hinv hnot_erg
    ⟨X, inferInstance, inferInstance, _, μ, hmod⟩

/-- **Sharpness of `VAddInvariantMeasure G Y ν`**: if a measurable additive action `(G, Y, ν)` is
not `G`-invariant, then it admits no strictly ergodic additive-group model on any topological
measurable space. -/
theorem not_exists_strictlyErgodicAddGroupModel_of_not_vaddInvariant {G Y : Type*} [AddMonoid G]
    [AddAction G Y] [MeasurableSpace Y] [MeasurableConstVAdd G Y] {ν : Measure Y}
    (hnot : ¬ VAddInvariantMeasure G Y ν) :
    ¬ ∃ (X : Type*) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : AddAction G X)
      (μ : Measure X), IsStrictlyErgodicAddGroupModel G ν μ := by
  rintro ⟨X, _, _, _, μ, hmod⟩
  exact hnot hmod.vaddInvariantMeasure_source

/-- **Concrete sharpness witness for `VAddInvariantMeasure G Y ν`**: the parity-flip `ℤ`-action
on `(Bool, Measure.dirac true)` satisfies `[StandardBorelSpace]`, `[IsProbabilityMeasure]`, and
`[MeasurableConstVAdd]`, fails `VAddInvariantMeasure`, and admits no compact metric Borel strictly
ergodic additive-group model. -/
theorem exists_not_vaddInvariant_not_exists_strictlyErgodicAddGroupModel :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Countable G)
      (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
      (ν : Measure Y) (_ : IsProbabilityMeasure ν)
      (_ : AddAction G Y) (_ : MeasurableConstVAdd G Y),
      ¬ VAddInvariantMeasure G Y ν ∧
        ¬ ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
          (_ : BorelSpace X) (_ : AddAction G X) (μ : Measure X),
          IsStrictlyErgodicAddGroupModel G ν μ := by
  let act : AddAction ℤ Bool :=
    { vadd := fun z b ↦ if z % 2 = 0 then b else !b
      zero_vadd := fun b ↦ by
        change (if (0 : ℤ) % 2 = 0 then b else !b) = b
        simp
      add_vadd := fun z₁ z₂ b ↦ by
        change (if (z₁ + z₂) % 2 = 0 then b else !b) =
          (if z₁ % 2 = 0 then (if z₂ % 2 = 0 then b else !b)
            else !(if z₂ % 2 = 0 then b else !b))
        by_cases h1 : z₁ % 2 = 0 <;> by_cases h2 : z₂ % 2 = 0
        · have h12 : (z₁ + z₂) % 2 = 0 := by omega
          simp [h1, h2, h12]
        · have h12 : (z₁ + z₂) % 2 ≠ 0 := by omega
          simp [h1, h2, h12]
        · have h12 : (z₁ + z₂) % 2 ≠ 0 := by omega
          simp [h1, h2, h12]
        · have h12 : (z₁ + z₂) % 2 = 0 := by omega
          cases b <;> simp [h1, h2, h12] }
  have hmeas : MeasurableConstVAdd ℤ Bool := ⟨fun _ ↦ measurable_of_countable _⟩
  let ν : Measure Bool := Measure.dirac true
  have hnot_inv : ¬ VAddInvariantMeasure ℤ Bool ν := fun hinv ↦ by
    have hv : ∀ (z : ℤ) (b : Bool), z +ᵥ b = if z % 2 = 0 then b else !b := fun _ _ ↦ rfl
    have hpre_eq : ((1 : ℤ) +ᵥ ·) ⁻¹' ({true} : Set Bool) = {false} := by
      ext b
      cases b <;> simp [hv]
    have hm := hinv.measure_preimage_vadd (1 : ℤ) (MeasurableSet.singleton true)
    rw [hpre_eq, Measure.dirac_apply' true (MeasurableSet.singleton false),
      Measure.dirac_apply' true (MeasurableSet.singleton true)] at hm
    simp at hm
  refine ⟨ℤ, inferInstance, inferInstance, Bool, inferInstance, inferInstance, ν, inferInstance,
    act, hmeas, hnot_inv, ?_⟩
  rintro ⟨X, _, _, _, _, _, μ, hmod⟩
  exact not_exists_strictlyErgodicAddGroupModel_of_not_vaddInvariant hnot_inv
    ⟨X, inferInstance, inferInstance, _, μ, hmod⟩

end StandardAxiomWitnesses

end PaperLib.MeasureTheory

end
