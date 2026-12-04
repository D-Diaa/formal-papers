module

public import PaperLib.Analysis.HarmonicAnalysis.Hypergroup.Defs
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.UrysohnsLemma

/-!
# Locally Compact Semitopological Semihypergroups and Semihypergroups

This module defines locally compact Hausdorff Borel semitopological semihypergroups,
semihypergroups, and commutative semihypergroups (Dunkl, Jewett, Spector), develops the
convolution evaluation pairing and bounded continuous left/right translation operators on
`X →ᵇ ℂ`, establishes subset convolution with associativity and compactness preservation, and
constructs canonical topological semigroup realizations alongside concrete real-line witnesses.

## Main declarations

* `Hypergroup.SemitopologicalSemihypergroup`, `Hypergroup.Semihypergroup`,
  `Hypergroup.CommSemihypergroup`: locally compact Hausdorff Borel semitopological
  semihypergroups (separately continuous convolution), semihypergroups (jointly continuous
  convolution), and commutative semihypergroups.
* `Hypergroup.isCompact_biUnion_of_isCompact_compacts`: Michael's theorem that the union of a
  Vietoris-compact family of compact subsets is compact.
* `Hypergroup.SemitopologicalSemihypergroup.convEval`,
  `Hypergroup.SemitopologicalSemihypergroup.leftTranslate`,
  `Hypergroup.SemitopologicalSemihypergroup.rightTranslate`,
  `Hypergroup.SemitopologicalSemihypergroup.leftTranslateCLM`,
  `Hypergroup.SemitopologicalSemihypergroup.rightTranslateCLM`: convolution pairing and contractive
  left and right translation operators on `X →ᵇ ℂ`.
* `Hypergroup.SemitopologicalSemihypergroup.setConv`,
  `Hypergroup.SemitopologicalSemihypergroup.isCompact_setConv`,
  `Hypergroup.SemitopologicalSemihypergroup.setConv_assoc`: subset convolution, preservation of
  compactness, and associativity.
* `Hypergroup.Semihypergroup.ofSemigroup`, `Hypergroup.CommSemihypergroup.ofCommSemigroup`,
  `Hypergroup.exists_nontrivial_semihypergroup`,
  `Hypergroup.not_semitopologicalSemihypergroup_nonAssoc`: canonical topological semigroup
  realization via Dirac convolution, nontriviality witness, and non-associative counterexample.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal

namespace PaperLib

namespace Hypergroup

/-- A locally compact Hausdorff Borel semitopological semihypergroup in the sense of Jewett
(a locally compact Hausdorff Borel space equipped with an associative, separately weakly
continuous, compactly supported probability convolution whose support map is continuous in the
Michael/Vietoris topology). -/
class SemitopologicalSemihypergroup (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] where
  /-- Convolution of two point masses as a Borel probability measure. -/
  conv : X → X → MeasureTheory.ProbabilityMeasure X
  /-- Every point-mass convolution has compact topological support. -/
  isCompact_support_conv : ∀ x y : X, IsCompact ((conv x y : MeasureTheory.Measure X).support)
  /-- The topological support of each point-mass convolution has full measure. -/
  ae_mem_support_conv :
    ∀ x y : X, ∀ᵐ t ∂(conv x y : MeasureTheory.Measure X),
      t ∈ (conv x y : MeasureTheory.Measure X).support
  /-- Continuity of `(x, y) ↦ supp(p_x * p_y)` into `Compacts X` with the Vietoris topology. -/
  continuous_support_conv :
    Continuous (fun p : X × X ↦
      (⟨(conv p.1 p.2 : MeasureTheory.Measure X).support,
        isCompact_support_conv p.1 p.2⟩ : TopologicalSpace.Compacts X))
  /-- Separate weak continuity of convolution against every bounded continuous function. -/
  separate_continuous_integral_conv :
    ∀ h : X →ᵇ ℂ,
      (∀ y : X, Continuous (fun x : X ↦ ∫ t, h t ∂(conv x y : MeasureTheory.Measure X))) ∧
      (∀ x : X, Continuous (fun y : X ↦ ∫ t, h t ∂(conv x y : MeasureTheory.Measure X)))
  /-- Associativity of convolution in integral form. -/
  conv_assoc_integral :
    ∀ (h : X →ᵇ ℂ) (x y z : X),
      ∫ t, (∫ u, h u ∂(conv t z : MeasureTheory.Measure X))
          ∂(conv x y : MeasureTheory.Measure X) =
        ∫ s, (∫ u, h u ∂(conv x s : MeasureTheory.Measure X))
          ∂(conv y z : MeasureTheory.Measure X)

/-- A locally compact Hausdorff Borel (topological) semihypergroup, strengthening separate
continuity of convolution to joint continuity on `X × X`. -/
class Semihypergroup (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] extends SemitopologicalSemihypergroup X where
  /-- Joint weak continuity of convolution against every bounded continuous function. -/
  continuous_integral_conv :
    ∀ h : X →ᵇ ℂ,
      Continuous (fun p : X × X ↦ ∫ t, h t ∂(conv p.1 p.2 : MeasureTheory.Measure X))

/-- A commutative locally compact Hausdorff Borel semihypergroup. -/
class CommSemihypergroup (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] extends Semihypergroup X where
  /-- Symmetry of point-mass convolution. -/
  conv_comm : ∀ x y : X, conv x y = conv y x

/-! ### Michael's union lemma for Vietoris-compact families -/

/-- Michael's union theorem: if `𝒞` is a compact subset of `Compacts X` in the Vietoris topology,
then the union `⋃ K ∈ 𝒞, (K : Set X)` is compact in `X`. -/
theorem isCompact_biUnion_of_isCompact_compacts {X : Type*} [TopologicalSpace X]
    {𝒞 : Set (TopologicalSpace.Compacts X)} (h𝒞 : IsCompact 𝒞) :
    IsCompact (⋃ K ∈ 𝒞, (K : Set X)) := by
  refine isCompact_of_finite_subcover fun {ι} U hU hcover ↦ ?_
  have hK_cov : ∀ K : TopologicalSpace.Compacts X, K ∈ 𝒞 →
      ∃ s : Finset ι, (K : Set X) ⊆ ⋃ i ∈ s, U i := by
    intro K hKC
    refine K.isCompact.elim_finite_subcover U hU fun x hx ↦ ?_
    exact hcover (mem_biUnion hKC hx)
  choose s hs using fun K : 𝒞 ↦ hK_cov K.1 K.2
  let V : 𝒞 → Set (TopologicalSpace.Compacts X) :=
    fun K ↦ TopologicalSpace.Compacts.vietorisUpper (⋃ i ∈ s K, U i)
  have hV_open : ∀ K : 𝒞, IsOpen (V K) := fun K ↦
    TopologicalSpace.Compacts.isOpen_vietorisUpper (isOpen_biUnion fun i _ ↦ hU i)
  have hV_cov : 𝒞 ⊆ ⋃ K : 𝒞, V K := by
    intro K hKC
    exact mem_iUnion.mpr ⟨⟨K, hKC⟩, hs ⟨K, hKC⟩⟩
  obtain ⟨t, ht⟩ := h𝒞.elim_finite_subcover V hV_open hV_cov
  classical
  refine ⟨t.biUnion s, fun x hx ↦ ?_⟩
  rcases mem_iUnion₂.mp hx with ⟨K, hKC, hxK⟩
  rcases mem_iUnion₂.mp (ht hKC) with ⟨K₀, hK₀t, hKV⟩
  rcases mem_iUnion₂.mp (hKV hxK) with ⟨i, his, hxi⟩
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨K₀, hK₀t, his⟩, hxi⟩

/-! ### Convolution evaluation and bounded continuous translations -/

namespace SemitopologicalSemihypergroup

section ConvEval

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SemitopologicalSemihypergroup X]

/-- Every bounded continuous function `h : X →ᵇ ℂ` is Bochner integrable against `conv x y`. -/
theorem integrable_of_boundedContinuous (h : X →ᵇ ℂ) (x y : X) :
    Integrable h (conv x y : Measure X) :=
  Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖
    (Filter.Eventually.of_forall fun t ↦ h.norm_coe_le_norm t)

/-- Convolution evaluation of a bounded continuous function `h : X →ᵇ ℂ` at `(x, y)`, defined as
`∫ t, h t ∂(conv x y : Measure X)`. -/
@[expose]
noncomputable def convEval (h : X →ᵇ ℂ) (x y : X) : ℂ :=
  ∫ t, h t ∂(conv x y : Measure X)

/-- Definitional unfolding of `SemitopologicalSemihypergroup.convEval`. -/
theorem convEval_def (h : X →ᵇ ℂ) (x y : X) :
    convEval h x y = ∫ t, h t ∂(conv x y : Measure X) := rfl

@[simp, grind =]
theorem convEval_zero (x y : X) : convEval (0 : X →ᵇ ℂ) x y = 0 := by
  simp [convEval_def]

@[simp, grind =]
theorem convEval_add (h₁ h₂ : X →ᵇ ℂ) (x y : X) :
    convEval (h₁ + h₂) x y = convEval h₁ x y + convEval h₂ x y := by
  rw [convEval_def, convEval_def, convEval_def]
  simpa using integral_add (integrable_of_boundedContinuous h₁ x y)
    (integrable_of_boundedContinuous h₂ x y)

@[simp, grind =]
theorem convEval_sub (h₁ h₂ : X →ᵇ ℂ) (x y : X) :
    convEval (h₁ - h₂) x y = convEval h₁ x y - convEval h₂ x y := by
  rw [convEval_def, convEval_def, convEval_def]
  simpa using integral_sub (integrable_of_boundedContinuous h₁ x y)
    (integrable_of_boundedContinuous h₂ x y)

@[simp, grind =]
theorem convEval_neg (h : X →ᵇ ℂ) (x y : X) :
    convEval (-h) x y = -convEval h x y := by
  simp only [convEval_def, neg_apply, integral_neg]

@[simp, grind =]
theorem convEval_smul (c : ℂ) (h : X →ᵇ ℂ) (x y : X) :
    convEval (c • h) x y = c * convEval h x y := by
  rw [convEval_def, convEval_def]
  simpa [smul_eq_mul] using integral_smul c (fun t ↦ h t) (μ := (conv x y : Measure X))

@[simp, grind =]
theorem convEval_const (c : ℂ) (x y : X) :
    convEval (BoundedContinuousFunction.const X c) x y = c := by
  simp [convEval_def, Measure.real]

/-- Associativity of `convEval` expressed as iterated Bochner integrals. -/
theorem convEval_assoc (h : X →ᵇ ℂ) (x y z : X) :
    ∫ t, convEval h t z ∂(conv x y : Measure X) =
      ∫ s, convEval h x s ∂(conv y z : Measure X) :=
  conv_assoc_integral h x y z

/-- Uniform support bound for `convEval h x y`. -/
theorem norm_convEval_le_of_forall_mem_support {h : X →ᵇ ℂ} {x y : X} {C : ℝ}
    (hC : ∀ t ∈ (conv x y : Measure X).support, ‖h t‖ ≤ C) :
    ‖convEval h x y‖ ≤ C := by
  rw [convEval_def]
  calc
    ‖∫ t, h t ∂(conv x y : Measure X)‖
      ≤ ∫ t, ‖h t‖ ∂(conv x y : Measure X) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, C ∂(conv x y : Measure X) := by
        refine integral_mono_ae (integrable_of_boundedContinuous h x y).norm (integrable_const C) ?_
        exact (ae_mem_support_conv x y).mono fun t ht ↦ hC t ht
    _ = C := by simp [Measure.real]

/-- Global supremum bound `‖convEval h x y‖ ≤ ‖h‖`. -/
theorem norm_convEval_le (h : X →ᵇ ℂ) (x y : X) :
    ‖convEval h x y‖ ≤ ‖h‖ :=
  norm_convEval_le_of_forall_mem_support fun t _ ↦ h.norm_coe_le_norm t

end ConvEval

/-- Symmetry of `convEval` in a commutative semihypergroup. -/
theorem convEval_comm (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CommSemihypergroup X] (h : X →ᵇ ℂ) (x y : X) :
    convEval h x y = convEval h y x := by
  rw [convEval_def, convEval_def, CommSemihypergroup.conv_comm x y]

section Translate

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SemitopologicalSemihypergroup X]

/-- Left translation operator `(L_x h)(y) = ∫ t, h t ∂(conv x y)` on `X →ᵇ ℂ`. -/
@[expose]
noncomputable def leftTranslate (x : X) (h : X →ᵇ ℂ) : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ convEval h x y)
    ((separate_continuous_integral_conv h).2 x)
    ‖h‖
    (fun y ↦ norm_convEval_le h x y)

/-- Definitional evaluation of `leftTranslate`. -/
@[simp, grind =]
theorem leftTranslate_apply (x : X) (h : X →ᵇ ℂ) (y : X) :
    leftTranslate x h y = convEval h x y := rfl

/-- Right translation operator `(R_y h)(x) = ∫ t, h t ∂(conv x y)` on `X →ᵇ ℂ`. -/
@[expose]
noncomputable def rightTranslate (y : X) (h : X →ᵇ ℂ) : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ convEval h x y)
    ((separate_continuous_integral_conv h).1 y)
    ‖h‖
    (fun x ↦ norm_convEval_le h x y)

/-- Definitional evaluation of `rightTranslate`. -/
@[simp, grind =]
theorem rightTranslate_apply (y : X) (h : X →ᵇ ℂ) (x : X) :
    rightTranslate y h x = convEval h x y := rfl

@[simp, grind =]
theorem leftTranslate_zero (x : X) : leftTranslate x (0 : X →ᵇ ℂ) = 0 := by
  ext y; simp

@[simp, grind =]
theorem leftTranslate_add (x : X) (h₁ h₂ : X →ᵇ ℂ) :
    leftTranslate x (h₁ + h₂) = leftTranslate x h₁ + leftTranslate x h₂ := by
  ext y; simp

@[simp, grind =]
theorem leftTranslate_sub (x : X) (h₁ h₂ : X →ᵇ ℂ) :
    leftTranslate x (h₁ - h₂) = leftTranslate x h₁ - leftTranslate x h₂ := by
  ext y; simp

@[simp, grind =]
theorem leftTranslate_neg (x : X) (h : X →ᵇ ℂ) :
    leftTranslate x (-h) = -leftTranslate x h := by
  ext y; simp

@[simp, grind =]
theorem leftTranslate_smul (x : X) (c : ℂ) (h : X →ᵇ ℂ) :
    leftTranslate x (c • h) = c • leftTranslate x h := by
  ext y; simp

@[simp, grind =]
theorem leftTranslate_const (x : X) (c : ℂ) :
    leftTranslate x (BoundedContinuousFunction.const X c) =
      BoundedContinuousFunction.const X c := by
  ext y; simp

@[simp, grind =]
theorem rightTranslate_zero (y : X) : rightTranslate y (0 : X →ᵇ ℂ) = 0 := by
  ext x; simp

@[simp, grind =]
theorem rightTranslate_add (y : X) (h₁ h₂ : X →ᵇ ℂ) :
    rightTranslate y (h₁ + h₂) = rightTranslate y h₁ + rightTranslate y h₂ := by
  ext x; simp

@[simp, grind =]
theorem rightTranslate_sub (y : X) (h₁ h₂ : X →ᵇ ℂ) :
    rightTranslate y (h₁ - h₂) = rightTranslate y h₁ - rightTranslate y h₂ := by
  ext x; simp

@[simp, grind =]
theorem rightTranslate_neg (y : X) (h : X →ᵇ ℂ) :
    rightTranslate y (-h) = -rightTranslate y h := by
  ext x; simp

@[simp, grind =]
theorem rightTranslate_smul (y : X) (c : ℂ) (h : X →ᵇ ℂ) :
    rightTranslate y (c • h) = c • rightTranslate y h := by
  ext x; simp

@[simp, grind =]
theorem rightTranslate_const (y : X) (c : ℂ) :
    rightTranslate y (BoundedContinuousFunction.const X c) =
      BoundedContinuousFunction.const X c := by
  ext x; simp

/-- Norm bound `‖leftTranslate x h‖ ≤ ‖h‖`. -/
theorem norm_leftTranslate_le (x : X) (h : X →ᵇ ℂ) :
    ‖leftTranslate x h‖ ≤ ‖h‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg h)).2 fun y ↦ norm_convEval_le h x y

/-- Norm bound `‖rightTranslate y h‖ ≤ ‖h‖`. -/
theorem norm_rightTranslate_le (y : X) (h : X →ᵇ ℂ) :
    ‖rightTranslate y h‖ ≤ ‖h‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg h)).2 fun x ↦ norm_convEval_le h x y

/-- Left and right translation operators commute: `L_x (R_y h) = R_y (L_x h)`. -/
theorem leftTranslate_rightTranslate_comm (x y : X) (h : X →ᵇ ℂ) :
    leftTranslate x (rightTranslate y h) = rightTranslate y (leftTranslate x h) := by
  ext t
  exact convEval_assoc h x t y

/-- Continuous linear operator `leftTranslateCLM x : (X →ᵇ ℂ) →L[ℂ] (X →ᵇ ℂ)`. -/
@[expose]
noncomputable def leftTranslateCLM (x : X) : (X →ᵇ ℂ) →L[ℂ] (X →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := leftTranslate x
      map_add' := leftTranslate_add x
      map_smul' := leftTranslate_smul x }
    1
    (fun h ↦ by simpa using norm_leftTranslate_le x h)

@[simp, grind =]
theorem leftTranslateCLM_apply (x : X) (h : X →ᵇ ℂ) :
    leftTranslateCLM x h = leftTranslate x h := rfl

theorem norm_leftTranslateCLM_le (x : X) : ‖leftTranslateCLM x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear operator `rightTranslateCLM y : (X →ᵇ ℂ) →L[ℂ] (X →ᵇ ℂ)`. -/
@[expose]
noncomputable def rightTranslateCLM (y : X) : (X →ᵇ ℂ) →L[ℂ] (X →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := rightTranslate y
      map_add' := rightTranslate_add y
      map_smul' := rightTranslate_smul y }
    1
    (fun h ↦ by simpa using norm_rightTranslate_le y h)

@[simp, grind =]
theorem rightTranslateCLM_apply (y : X) (h : X →ᵇ ℂ) :
    rightTranslateCLM y h = rightTranslate y h := rfl

theorem norm_rightTranslateCLM_le (y : X) : ‖rightTranslateCLM y‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Translate

/-! ### Subset convolution -/

section SetConv

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SemitopologicalSemihypergroup X]

/-- Convolution of two subsets `A, B ⊆ X`, defined as `⋃ x ∈ A, ⋃ y ∈ B, supp(p_x * p_y)`. -/
@[expose]
def setConv (A B : Set X) : Set X :=
  ⋃ x ∈ A, ⋃ y ∈ B, (conv x y : Measure X).support

/-- Definitional unfolding of `SemitopologicalSemihypergroup.setConv`. -/
theorem setConv_def (A B : Set X) :
    setConv A B = ⋃ x ∈ A, ⋃ y ∈ B, (conv x y : Measure X).support := rfl

/-- Membership characterization for `setConv A B`. -/
@[grind =]
theorem mem_setConv_iff {A B : Set X} {z : X} :
    z ∈ setConv A B ↔ ∃ x ∈ A, ∃ y ∈ B, z ∈ (conv x y : Measure X).support := by
  simp [setConv_def]

/-- Monotonicity of subset convolution in both arguments. -/
theorem setConv_mono {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setConv A₁ B₁ ⊆ setConv A₂ B₂ := by
  intro z hz
  rcases mem_setConv_iff.mp hz with ⟨x, hx, y, hy, hzy⟩
  exact mem_setConv_iff.mpr ⟨x, hA hx, y, hB hy, hzy⟩

/-- Subset convolution of singletons is the support of `conv x y`. -/
@[simp, grind =]
theorem setConv_singleton (x y : X) :
    setConv {x} {y} = (conv x y : Measure X).support := by
  ext z
  simp [mem_setConv_iff]

/-- Subset convolution with the empty set on the left is empty. -/
@[simp, grind =]
theorem setConv_empty_left (B : Set X) : setConv ∅ B = ∅ := by
  ext z; simp [mem_setConv_iff]

/-- Subset convolution with the empty set on the right is empty. -/
@[simp, grind =]
theorem setConv_empty_right (A : Set X) : setConv A ∅ = ∅ := by
  ext z; simp [mem_setConv_iff]

/-- Subset convolution distributes over indexed unions on the left. -/
theorem setConv_iUnion_left {ι : Type*} (A : ι → Set X) (B : Set X) :
    setConv (⋃ i, A i) B = ⋃ i, setConv (A i) B := by
  ext z
  simp only [mem_setConv_iff, mem_iUnion]
  constructor
  · rintro ⟨x, ⟨i, hxi⟩, y, hy, hz⟩
    exact ⟨i, x, hxi, y, hy, hz⟩
  · rintro ⟨i, x, hxi, y, hy, hz⟩
    exact ⟨x, ⟨i, hxi⟩, y, hy, hz⟩

/-- Subset convolution distributes over indexed unions on the right. -/
theorem setConv_iUnion_right {ι : Type*} (A : Set X) (B : ι → Set X) :
    setConv A (⋃ i, B i) = ⋃ i, setConv A (B i) := by
  ext z
  simp only [mem_setConv_iff, mem_iUnion]
  constructor
  · rintro ⟨x, hx, y, ⟨i, hyi⟩, hz⟩
    exact ⟨i, x, hx, y, hyi, hz⟩
  · rintro ⟨i, x, hx, y, hyi, hz⟩
    exact ⟨x, hx, y, ⟨i, hyi⟩, hz⟩

/-- Subset convolution of two compact subsets is compact. -/
theorem isCompact_setConv {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (setConv A B) := by
  let suppMap : X × X → TopologicalSpace.Compacts X :=
    fun p ↦ ⟨(conv p.1 p.2 : Measure X).support, isCompact_support_conv p.1 p.2⟩
  have h𝒞 : IsCompact (suppMap '' (A ×ˢ B)) :=
    (hA.prod hB).image continuous_support_conv
  have heq : setConv A B = ⋃ K ∈ suppMap '' (A ×ˢ B), (K : Set X) := by
    ext z
    simp only [mem_setConv_iff, mem_iUnion, mem_image, Prod.exists, exists_prop]
    constructor
    · rintro ⟨x, hx, y, hy, hz⟩
      exact ⟨suppMap (x, y), ⟨x, y, ⟨hx, hy⟩, rfl⟩, hz⟩
    · rintro ⟨K, ⟨x, y, ⟨hx, hy⟩, rfl⟩, hz⟩
      exact ⟨x, hx, y, hy, hz⟩
  rw [heq]
  exact isCompact_biUnion_of_isCompact_compacts h𝒞

/-- Joint compact containment derived from `isCompact_setConv`. -/
theorem support_conv_compact_subset {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) :
    ∃ M : Set X, IsCompact M ∧
      ∀ x ∈ A, ∀ y ∈ B, (conv x y : Measure X).support ⊆ M :=
  ⟨setConv A B, isCompact_setConv hA hB, fun x hx y hy _ hz ↦
    mem_setConv_iff.mpr ⟨x, hx, y, hy, hz⟩⟩

omit [MeasurableSpace X] [BorelSpace X] [SemitopologicalSemihypergroup X] in
private lemma exists_boundedContinuous_nonneg_pos_of_mem_open {U : Set X} (hU : IsOpen U)
    {w : X} (hw : w ∈ U) :
    ∃ f : X →ᵇ ℝ, (∀ z, 0 ≤ f z) ∧ (∀ z ∉ U, f z = 0) ∧ 0 < f w := by
  have hdisj : Disjoint ({w} : Set X) Uᶜ := disjoint_singleton_left.mpr (not_not.mpr hw)
  obtain ⟨g, hg_zero, hg_one, hg_mem⟩ :=
    exists_continuous_zero_one_of_isCompact isCompact_singleton hU.isClosed_compl hdisj
  let f : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ 1 - g z)
      (continuous_const.sub g.continuous)
      1
      (fun z ↦ by
        have h0 : 0 ≤ g z := (hg_mem z).1
        have h1 : g z ≤ 1 := (hg_mem z).2
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith)
  refine ⟨f, fun z ↦ sub_nonneg.mpr (hg_mem z).2, fun z hz ↦ ?_, ?_⟩
  · change 1 - g z = 0
    have : g z = 1 := hg_one hz
    linarith
  · change 0 < 1 - g w
    have : g w = 0 := hg_zero rfl
    linarith

private lemma mem_support_conv_iff_forall_pos (x y w : X) :
    w ∈ (conv x y : Measure X).support ↔
      ∀ f : X →ᵇ ℝ, (∀ z, 0 ≤ f z) → 0 < f w → 0 < ∫ z, f z ∂(conv x y : Measure X) := by
  constructor
  · intro hw f hf_nonneg hfw
    have hU_open : IsOpen {z : X | 0 < f z} := isOpen_lt continuous_const f.continuous
    have hμU : (0 : ℝ≥0∞) < (conv x y : Measure X) {z : X | 0 < f z} :=
      (Measure.mem_support_iff_forall w).mp hw {z : X | 0 < f z} (hU_open.mem_nhds hfw)
    have hint_f : Integrable f (conv x y : Measure X) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun z ↦ f.norm_coe_le_norm z)
    rw [integral_pos_iff_support_of_nonneg hf_nonneg hint_f]
    have hsub : {z : X | 0 < f z} ⊆ Function.support f := fun z hz ↦ ne_of_gt hz
    exact lt_of_lt_of_le hμU (measure_mono hsub)
  · intro hpos
    rw [Measure.mem_support_iff_forall]
    intro N hN
    obtain ⟨U, hUN, hU, hwU⟩ := mem_nhds_iff.mp hN
    obtain ⟨f, hf_nonneg, hf_out, hfw⟩ := exists_boundedContinuous_nonneg_pos_of_mem_open hU hwU
    have hint := hpos f hf_nonneg hfw
    suffices hU_pos : (0 : ℝ≥0∞) < (conv x y : Measure X) U from
      lt_of_lt_of_le hU_pos (measure_mono hUN)
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hae : f =ᵐ[(conv x y : Measure X)] 0 := by
      rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      refine ⟨Uᶜ, ?_, fun z hz ↦ hf_out z hz⟩
      rw [mem_ae_iff, compl_compl]
      exact hzero
    rw [integral_eq_zero_of_ae hae] at hint
    exact lt_irrefl 0 hint

private noncomputable def ofRealBounded (f : X →ᵇ ℝ) : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u ↦ (f u : ℂ))
    (Complex.continuous_ofReal.comp f.continuous)
    ‖f‖
    (fun u ↦ by simpa using f.norm_coe_le_norm u)

private lemma real_integral_conv_eq (f : X →ᵇ ℝ) (a b : X) :
    ∫ u, f u ∂(conv a b : Measure X) = (convEval (ofRealBounded f) a b).re := by
  rw [convEval_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_of_boundedContinuous (ofRealBounded f) a b)]
  rfl

private lemma mem_setConv_singleton_support_iff (x y z w : X) :
    w ∈ setConv ((conv x y : Measure X).support) {z} ↔
      w ∈ setConv {x} ((conv y z : Measure X).support) := by
  suffices h : ∀ (a b c u : X) (hrev : Bool),
      (if hrev then u ∈ setConv {a} ((conv b c : Measure X).support)
       else u ∈ setConv ((conv a b : Measure X).support) {c}) →
      (if hrev then u ∈ setConv ((conv a b : Measure X).support) {c}
       else u ∈ setConv {a} ((conv b c : Measure X).support)) from
    ⟨h x y z w false, h x y z w true⟩
  intro a b c u hrev hu
  let M : Set X :=
    if hrev then setConv ((conv a b : Measure X).support) {c}
    else setConv {a} ((conv b c : Measure X).support)
  have hM_closed : IsClosed M := by
    dsimp [M]
    split_ifs
    · exact (isCompact_setConv (isCompact_support_conv a b) isCompact_singleton).isClosed
    · exact (isCompact_setConv isCompact_singleton (isCompact_support_conv b c)).isClosed
  by_contra huM
  have huM' : u ∈ Mᶜ := by dsimp [M]; split_ifs at huM ⊢ <;> exact huM
  obtain ⟨f, hf_nonneg, hf_out, hfu⟩ :=
    exists_boundedContinuous_nonneg_pos_of_mem_open hM_closed.isOpen_compl huM'
  let fC : X →ᵇ ℂ := ofRealBounded f
  let g₁ : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t ↦ (rightTranslate c fC t).re)
      (Complex.continuous_re.comp (rightTranslate c fC).continuous)
      ‖f‖
      (fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · rw [rightTranslate_apply, ← real_integral_conv_eq]
          calc
            ∫ v, f v ∂(conv t c : Measure X)
              ≤ ∫ _, ‖f‖ ∂(conv t c : Measure X) :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall hf_nonneg)
                  (integrable_const ‖f‖)
                  (Filter.Eventually.of_forall fun v ↦
                    (le_abs_self (f v)).trans (f.norm_coe_le_norm v))
            _ = ‖f‖ := by simp [Measure.real]
        · rw [rightTranslate_apply, ← real_integral_conv_eq]
          exact integral_nonneg hf_nonneg)
  let g₂ : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun s ↦ (leftTranslate a fC s).re)
      (Complex.continuous_re.comp (leftTranslate a fC).continuous)
      ‖f‖
      (fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · rw [leftTranslate_apply, ← real_integral_conv_eq]
          calc
            ∫ v, f v ∂(conv a s : Measure X)
              ≤ ∫ _, ‖f‖ ∂(conv a s : Measure X) :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall hf_nonneg)
                  (integrable_const ‖f‖)
                  (Filter.Eventually.of_forall fun v ↦
                    (le_abs_self (f v)).trans (f.norm_coe_le_norm v))
            _ = ‖f‖ := by simp [Measure.real]
        · rw [leftTranslate_apply, ← real_integral_conv_eq]
          exact integral_nonneg hf_nonneg)
  have hassoc_re : ∫ t, g₁ t ∂(conv a b : Measure X) = ∫ s, g₂ s ∂(conv b c : Measure X) := by
    have h1 : ∫ t, g₁ t ∂(conv a b : Measure X) =
        (∫ t, rightTranslate c fC t ∂(conv a b : Measure X)).re := by
      simpa [g₁, Complex.reCLM_apply] using
        Complex.reCLM.integral_comp_comm (integrable_of_boundedContinuous (rightTranslate c fC) a b)
    have h2 : ∫ s, g₂ s ∂(conv b c : Measure X) =
        (∫ s, leftTranslate a fC s ∂(conv b c : Measure X)).re := by
      simpa [g₂, Complex.reCLM_apply] using
        Complex.reCLM.integral_comp_comm (integrable_of_boundedContinuous (leftTranslate a fC) b c)
    rw [h1, h2]
    congr 1
    simpa only [rightTranslate_apply, leftTranslate_apply, convEval_def] using
      conv_assoc_integral fC a b c
  cases hrev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hu
    rcases mem_setConv_iff.mp hu with ⟨t₀, ht₀, c₀, hc₀, hut₀⟩
    rw [Set.mem_singleton_iff] at hc₀
    rw [hc₀] at hut₀
    have hg₁_pos : 0 < g₁ t₀ := by
      change 0 < (rightTranslate c fC t₀).re
      rw [rightTranslate_apply, ← real_integral_conv_eq]
      exact (mem_support_conv_iff_forall_pos t₀ c u).mp hut₀ f hf_nonneg hfu
    have hint1_pos : 0 < ∫ t, g₁ t ∂(conv a b : Measure X) :=
      (mem_support_conv_iff_forall_pos a b t₀).mp ht₀ g₁
        (fun t ↦ by
          change 0 ≤ (rightTranslate c fC t).re
          rw [rightTranslate_apply, ← real_integral_conv_eq]
          exact integral_nonneg hf_nonneg)
        hg₁_pos
    have hint2_zero : ∫ s, g₂ s ∂(conv b c : Measure X) = 0 := by
      refine integral_eq_zero_of_ae ((ae_mem_support_conv b c).mono fun s hs ↦ ?_)
      change (leftTranslate a fC s).re = 0
      rw [leftTranslate_apply, ← real_integral_conv_eq]
      refine integral_eq_zero_of_ae ((ae_mem_support_conv a s).mono fun v hv ↦ ?_)
      refine hf_out v fun hvM ↦ hvM ?_
      dsimp [M]
      exact mem_setConv_iff.mpr ⟨a, rfl, s, hs, hv⟩
    linarith
  | true =>
    simp only [↓reduceIte] at hu
    rcases mem_setConv_iff.mp hu with ⟨a₀, ha₀, s₀, hs₀, hus₀⟩
    rw [Set.mem_singleton_iff] at ha₀
    rw [ha₀] at hus₀
    have hg₂_pos : 0 < g₂ s₀ := by
      change 0 < (leftTranslate a fC s₀).re
      rw [leftTranslate_apply, ← real_integral_conv_eq]
      exact (mem_support_conv_iff_forall_pos a s₀ u).mp hus₀ f hf_nonneg hfu
    have hint2_pos : 0 < ∫ s, g₂ s ∂(conv b c : Measure X) :=
      (mem_support_conv_iff_forall_pos b c s₀).mp hs₀ g₂
        (fun s ↦ by
          change 0 ≤ (leftTranslate a fC s).re
          rw [leftTranslate_apply, ← real_integral_conv_eq]
          exact integral_nonneg hf_nonneg)
        hg₂_pos
    have hint1_zero : ∫ t, g₁ t ∂(conv a b : Measure X) = 0 := by
      refine integral_eq_zero_of_ae ((ae_mem_support_conv a b).mono fun t ht ↦ ?_)
      change (rightTranslate c fC t).re = 0
      rw [rightTranslate_apply, ← real_integral_conv_eq]
      refine integral_eq_zero_of_ae ((ae_mem_support_conv t c).mono fun v hv ↦ ?_)
      refine hf_out v fun hvM ↦ hvM ?_
      dsimp [M]
      exact mem_setConv_iff.mpr ⟨t, ht, c, rfl, hv⟩
    linarith

/-- Associativity of subset convolution: `(A * B) * C = A * (B * C)`. -/
theorem setConv_assoc (A B C : Set X) :
    setConv (setConv A B) C = setConv A (setConv B C) := by
  ext w
  simp only [mem_setConv_iff]
  constructor
  · rintro ⟨t, ⟨x, hx, y, hy, ht⟩, z, hz, hw⟩
    have h1 : w ∈ setConv ((conv x y : Measure X).support) {z} :=
      mem_setConv_iff.mpr ⟨t, ht, z, rfl, hw⟩
    rcases mem_setConv_iff.mp ((mem_setConv_singleton_support_iff x y z w).mp h1) with
      ⟨x', hx', s, hs, hws⟩
    rw [Set.mem_singleton_iff] at hx'
    rw [hx'] at hws
    exact ⟨x, hx, s, ⟨y, hy, z, hz, hs⟩, hws⟩
  · rintro ⟨x, hx, s, ⟨y, hy, z, hz, hs⟩, hw⟩
    have h1 : w ∈ setConv {x} ((conv y z : Measure X).support) :=
      mem_setConv_iff.mpr ⟨x, rfl, s, hs, hw⟩
    rcases mem_setConv_iff.mp ((mem_setConv_singleton_support_iff x y z w).mpr h1) with
      ⟨t, ht, z', hz', hwt⟩
    rw [Set.mem_singleton_iff] at hz'
    rw [hz'] at hwt
    exact ⟨t, ⟨x, hx, y, hy, ht⟩, z, hz, hwt⟩

end SetConv

end SemitopologicalSemihypergroup

/-- Commutativity of subset convolution in a commutative semihypergroup. -/
theorem setConv_comm (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CommSemihypergroup X] (A B : Set X) :
    SemitopologicalSemihypergroup.setConv A B = SemitopologicalSemihypergroup.setConv B A := by
  ext z
  simp only [SemitopologicalSemihypergroup.mem_setConv_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    refine ⟨y, hy, x, hx, ?_⟩
    rwa [CommSemihypergroup.conv_comm y x]
  · rintro ⟨y, hy, x, hx, hz⟩
    refine ⟨x, hx, y, hy, ?_⟩
    rwa [CommSemihypergroup.conv_comm x y]

/-! ### Canonical topological semigroup realization and concrete witnesses -/

section SemigroupRealization

private lemma support_dirac_eq_singleton {S : Type*} [TopologicalSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] (a : S) :
    (Measure.dirac a).support = {a} := by
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed isClosed_singleton ?_
    rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
    simp
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, haV⟩ := mem_nhds_iff.mp hU
    have hpos : (0 : ENNReal) < Measure.dirac a V := by
      rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem haV]
      exact zero_lt_one
    exact hpos.trans_le (measure_mono hVU)

/-- Canonical locally compact semihypergroup structure on any locally compact Hausdorff Borel
topological semigroup `S`, defined by `conv x y = δ_{x * y}`. -/
@[expose, instance_reducible]
noncomputable def Semihypergroup.ofSemigroup (S : Type*) [Semigroup S] [TopologicalSpace S]
    [ContinuousMul S] [T2Space S] [LocallyCompactSpace S]
    [MeasurableSpace S] [BorelSpace S] : Semihypergroup S where
  conv x y := (Measure.dirac (x * y)).toProbabilityMeasure
  isCompact_support_conv x y := by
    rw [Measure.coe_toProbabilityMeasure, support_dirac_eq_singleton]
    exact isCompact_singleton
  ae_mem_support_conv x y := by
    rw [Measure.coe_toProbabilityMeasure, support_dirac_eq_singleton]
    simp
  continuous_support_conv := by
    have hfun :
        (fun p : S × S ↦
          (⟨((Measure.dirac (p.1 * p.2)).toProbabilityMeasure : Measure S).support,
            by rw [Measure.coe_toProbabilityMeasure, support_dirac_eq_singleton];
               exact isCompact_singleton⟩ : TopologicalSpace.Compacts S)) =
          (fun x : S ↦ (⟨{x}, isCompact_singleton⟩ : TopologicalSpace.Compacts S)) ∘
            fun p : S × S ↦ p.1 * p.2 := by
      ext p s
      simp [Measure.coe_toProbabilityMeasure, support_dirac_eq_singleton]
    rw [hfun]
    refine Continuous.comp ?_ continuous_mul
    rw [TopologicalSpace.Compacts.isTopologicalBasis_vietorisSplitBasis.continuous_iff]
    rintro B ⟨k, U₀, U, hU₀, hU, rfl⟩
    have hpre :
        (fun x : S ↦ (⟨{x}, isCompact_singleton⟩ : TopologicalSpace.Compacts S)) ⁻¹'
          TopologicalSpace.Compacts.vietorisBasicOpen U₀ U = U₀ ∩ ⋂ i, U i := by
      ext x
      simp
    rw [hpre]
    exact hU₀.inter (isOpen_iInter_of_finite hU)
  separate_continuous_integral_conv h := by
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · have : (fun x : S ↦
          ∫ t, h t ∂((Measure.dirac (x * y)).toProbabilityMeasure : Measure S)) =
          fun x : S ↦ h (x * y) := by ext x; simp [integral_dirac]
      rw [this]
      exact h.continuous.comp (continuous_id.mul continuous_const)
    · have : (fun y : S ↦
          ∫ t, h t ∂((Measure.dirac (x * y)).toProbabilityMeasure : Measure S)) =
          fun y : S ↦ h (x * y) := by ext y; simp [integral_dirac]
      rw [this]
      exact h.continuous.comp (continuous_const.mul continuous_id)
  conv_assoc_integral h x y z := by
    simp [integral_dirac, mul_assoc]
  continuous_integral_conv h := by
    have hfun :
        (fun p : S × S ↦
          ∫ t, h t ∂((Measure.dirac (p.1 * p.2)).toProbabilityMeasure : Measure S)) =
          fun p : S × S ↦ h (p.1 * p.2) := by
      ext p; simp [integral_dirac]
    rw [hfun]
    exact h.continuous.comp continuous_mul

/-- Canonical commutative locally compact semihypergroup structure on any locally compact
Hausdorff Borel commutative topological semigroup `S`. -/
@[expose, instance_reducible]
noncomputable def CommSemihypergroup.ofCommSemigroup (S : Type*) [CommSemigroup S]
    [TopologicalSpace S] [ContinuousMul S] [T2Space S] [LocallyCompactSpace S]
    [MeasurableSpace S] [BorelSpace S] : CommSemihypergroup S where
  toSemihypergroup := Semihypergroup.ofSemigroup S
  conv_comm x y := by
    change (Measure.dirac (x * y)).toProbabilityMeasure =
      (Measure.dirac (y * x)).toProbabilityMeasure
    rw [mul_comm]

/-- Scoped canonical commutative semihypergroup instance on `(ℝ, *)`. -/
noncomputable scoped instance instCommSemihypergroupReal : CommSemihypergroup ℝ :=
  CommSemihypergroup.ofCommSemigroup ℝ

/-- Intended-domain inhabitation witness: `ℝ` carries a nontrivial `CommSemihypergroup`
structure. -/
theorem exists_nontrivial_semihypergroup :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : LocallyCompactSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : CommSemihypergroup X),
      Nontrivial X :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    instCommSemihypergroupReal, inferInstance⟩

/-- Negative witness demonstrating non-vacuity of the associativity axiom for
`SemitopologicalSemihypergroup`. -/
theorem not_semitopologicalSemihypergroup_nonAssoc :
    ¬ ∃ H : SemitopologicalSemihypergroup ℝ,
      ∀ x y : ℝ, (H.conv x y : Measure ℝ) = Measure.dirac ((x + y) * (1 + x ^ 2 * y ^ 2)) := by
  rintro ⟨H, hconv⟩
  let h : ℝ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : ℝ ↦ (Real.sin t : ℂ))
      (Complex.continuous_ofReal.comp Real.continuous_sin)
      1
      (fun t ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one t)
  have hassoc := H.conv_assoc_integral h 1 1 2
  simp only [hconv, integral_dirac, h, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hassoc
  have h1 : (((1 : ℝ) + 1) * (1 + (1 : ℝ) ^ 2 * 1 ^ 2) + 2) *
      (1 + (((1 : ℝ) + 1) * (1 + (1 : ℝ) ^ 2 * 1 ^ 2)) ^ 2 * 2 ^ 2) = 390 := by norm_num
  have h2 : (1 + ((1 : ℝ) + 2) * (1 + (1 : ℝ) ^ 2 * 2 ^ 2)) *
      (1 + (1 : ℝ) ^ 2 * (((1 : ℝ) + 2) * (1 + (1 : ℝ) ^ 2 * 2 ^ 2)) ^ 2) = 3616 := by norm_num
  rw [h1, h2] at hassoc
  have hre := congrArg Complex.re hassoc
  simp only [Complex.ofReal_re] at hre
  have hsin1 : Real.sin 390 = Real.sin (390 - 2 * Real.pi * 62) := by
    convert (Real.sin_add_int_mul_two_pi 390 (-62)).symm using 2
    push_cast
    ring
  have hsin2 : Real.sin 3616 = Real.sin (3616 - 2 * Real.pi * 575) := by
    convert (Real.sin_add_int_mul_two_pi 3616 (-575)).symm using 2
    push_cast
    ring
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlt1 : 0 < Real.sin 390 := by
    rw [hsin1]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  have hlt2 : Real.sin 3616 < 0 := by
    rw [hsin2]
    have hneg : Real.sin (3616 - 2 * Real.pi * 575) = -Real.sin (2 * Real.pi * 576 - 3616) := by
      have : 3616 - 2 * Real.pi * 575 = -(2 * Real.pi * 576 - 3616) + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_neg]
    rw [hneg]
    have : 0 < Real.sin (2 * Real.pi * 576 - 3616) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    linarith
  linarith

end SemigroupRealization

end Hypergroup

end PaperLib
