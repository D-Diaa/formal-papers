module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.SetBernoulli

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

/-!
# Linial–Meshulam Random Simplicial Complexes, Cylinder Laws, and Ridge-Degree Moments

This module constructs the measurable space on `AbstractSimplicialComplex V` and develops the
foundational probability theory of the Linial–Meshulam random `d`-dimensional simplicial complex
model `G(Δ_V^{(d)}, p)` over arbitrary and finite vertex types:

1. **Cylinder `σ`-algebra on `AbstractSimplicialComplex V`**: pullback of the power-set cylinder
   `σ`-algebra along `(·.faces)`, coordinate-wise measurability criterion, measurability of
   single-face and finite-subcomplex cylinders, and measurable singletons on countable vertex types
   (discrete `σ`-algebra on finite vertex types).
2. **Complete skeleta and top-simplex parameterization**: the complete `k`-skeleton
   `fullSkeleton V k`, monotonicity, dimension, and face counts; the measurable extension operator
   `fromTopSimplices V d` adjoining `d`-simplices to the `(d - 1)`-skeleton; and its left-inverse
   characterization on the sandwich interval `fullSkeleton V (d - 1) ≤ Y ≤ fullSkeleton V d`.
3. **Linial–Meshulam probability measure**: pushforward `linialMeshulamMeasure V d p` of
   `setBer({σ : Finset V | σ.card = d + 1}, p)` along `fromTopSimplices V d`, probability-measure
   instance, boundary Dirac laws at `p = 0` and `p = 1`, support event of measure `1`, exact finite
   subcomplex cylinder law `p ^ S.faceCount d`, and finite-vertex singleton probability mass
   function.
4. **Codimension-one ridge degrees**: `ridgeDegree d K τ`, `ridgeDegreeCount d k K`, and the exact
   finite-vertex expectation formula
   `∫ Y, (ridgeDegreeCount d k Y.toPreAbstractSimplicialComplex : ℝ) ∂(linialMeshulamMeasure V d p)
     = ((Fintype.card V).choose d : ℝ) * ((Fintype.card V - d).choose k : ℝ) *
       (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card V - d - k)`.

## Main declarations

- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.instMeasurableSpace`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.measurable_faces`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.measurable_iff_faces`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.measurableSet_mem_faces`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.instMeasurableSingletonClass`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.instFinite`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.instDiscreteMeasurableSpace`, and
`PaperLib.AbstractSimplicialComplex.LinialMeshulam.measurableSet_le_toPreAbstractSimplicialComplex`
  (scoped measurable-space API on `AbstractSimplicialComplex V`).
- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.fullSkeleton`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.mem_fullSkeleton`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.fullSkeleton_mono`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.dimension_fullSkeleton`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.faceCount_fullSkeleton`: complete `k`-skeleton.
- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.fromTopSimplices`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.mem_fromTopSimplices`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.measurable_fromTopSimplices`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.fullSkeleton_pred_le_fromTopSimplices`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.fromTopSimplices_le_fullSkeleton`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.fromTopSimplices_topFaces`:
  top-simplex extension.
- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_def`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.instIsProbabilityMeasureLinialMeshulamMeasure`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_zero`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_one`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_support`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_real_support`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_le`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_real_le`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_real_singleton`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_real_singleton_of_le`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.linialMeshulamMeasure_real_singleton_of_not`:
  the Linial–Meshulam random `d`-complex law.
- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.ridgeDegree`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.ridgeDegreeCount`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.integral_ridgeDegreeCount`:
  codimension-one ridge degrees and their exact expectation.

## References

* N. Linial and R. Meshulam, *Homological connectivity of random 2-complexes*, Combinatorica
  26 (2006), 475–487.
* E. Babson, C. Hoffman, and M. Kahle, *The fundamental group of random 2-complexes*,
  J. Amer. Math. Soc. 24 (2011), 1–28.
* A. Costa and M. Farber, *Random simplicial complexes*, in *Configuration Spaces*,
  Springer INdAM Series 14 (2016), 129–153.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Measurable space on `AbstractSimplicialComplex V` -/

namespace PaperLib.AbstractSimplicialComplex.LinialMeshulam

section MeasurableSpace

/-- The cylinder `σ`-algebra on `AbstractSimplicialComplex V` pulled back from `Set (Finset V)`
along `(·.faces)`. -/
scoped instance instMeasurableSpace (V : Type*) :
    MeasurableSpace (AbstractSimplicialComplex V) :=
  MeasurableSpace.comap (fun Y : AbstractSimplicialComplex V ↦ Y.faces) inferInstance

/-- Reading the face collection `Y.faces` of an abstract simplicial complex is measurable. -/
@[scoped fun_prop]
theorem measurable_faces {V : Type*} :
    Measurable (fun Y : AbstractSimplicialComplex V ↦ Y.faces) :=
  comap_measurable _

/-- A map into `AbstractSimplicialComplex V` is measurable if and only if every face-membership
coordinate `ω ↦ σ ∈ f ω` is measurable. -/
theorem measurable_iff_faces {Ω V : Type*} [MeasurableSpace Ω]
    {f : Ω → AbstractSimplicialComplex V} :
    Measurable f ↔ ∀ σ : Finset V, Measurable fun ω ↦ σ ∈ f ω := by
  rw [measurable_comap_iff]
  change Measurable (fun ω ↦ (f ω).faces) ↔ ∀ σ : Finset V, Measurable fun ω ↦ σ ∈ (f ω).faces
  exact measurable_set_iff

/-- For every finite vertex set `σ : Finset V`, the single-face membership event `{Y | σ ∈ Y}` is
measurable. -/
theorem measurableSet_mem_faces {V : Type*} (σ : Finset V) :
    MeasurableSet {Y : AbstractSimplicialComplex V | σ ∈ Y} := by
  change MeasurableSet ((fun Y : AbstractSimplicialComplex V ↦ Y.faces) ⁻¹'
    {F : Set (Finset V) | σ ∈ F})
  exact measurable_faces (measurableSet_mem σ)

/-- For any simplicial precomplex `S` on `V` with finitely many faces, the inclusion cylinder
`{Y : AbstractSimplicialComplex V | S ≤ Y.toPreAbstractSimplicialComplex}` is measurable. -/
theorem measurableSet_le_toPreAbstractSimplicialComplex {V : Type*}
    {S : PreAbstractSimplicialComplex V} (hS : S.faces.Finite) :
    MeasurableSet {Y : AbstractSimplicialComplex V | S ≤ Y.toPreAbstractSimplicialComplex} := by
  have heq : {Y : AbstractSimplicialComplex V | S ≤ Y.toPreAbstractSimplicialComplex} =
      ⋂ σ ∈ hS.toFinset, {Y : AbstractSimplicialComplex V | σ ∈ Y} := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.Finite.mem_toFinset]
    exact ⟨fun h σ hσ ↦ h hσ, fun h σ hσ ↦ h σ hσ⟩
  rw [heq]
  exact hS.toFinset.measurableSet_biInter fun σ _ ↦ measurableSet_mem_faces σ

private lemma countable_finset (V : Type*) [Countable V] : Countable (Finset V) := by
  classical
  have : Encodable V := Encodable.ofCountable V
  infer_instance

/-- On a countable vertex type `V`, singletons in `AbstractSimplicialComplex V` are measurable. -/
scoped instance instMeasurableSingletonClass (V : Type*) [Countable V] :
    MeasurableSingletonClass (AbstractSimplicialComplex V) where
  measurableSet_singleton Y₀ := by
    classical
    have : Countable (Finset V) := countable_finset V
    have heq : ({Y₀} : Set (AbstractSimplicialComplex V)) =
        ⋂ σ : Finset V,
          if σ ∈ Y₀ then {Y | σ ∈ Y} else {Y | σ ∈ Y}ᶜ := by
      ext Y
      simp only [Set.mem_singleton_iff, Set.mem_iInter]
      refine ⟨fun h σ ↦ by subst h; split_ifs with hσ <;> simp [hσ], fun h ↦ ?_⟩
      apply SetLike.ext
      intro σ
      have hσ := h σ
      split_ifs at hσ with hm
      · exact iff_of_true (Set.mem_ofPred_eq.mp hσ) hm
      · exact iff_of_false (fun hY ↦ hσ hY) hm
    rw [heq]
    refine MeasurableSet.iInter fun σ ↦ ?_
    split_ifs
    · exact measurableSet_mem_faces σ
    · exact (measurableSet_mem_faces σ).compl

/-- On a finite vertex type `V`, `AbstractSimplicialComplex V` is finite. -/
scoped instance instFinite (V : Type*) [Finite V] : Finite (AbstractSimplicialComplex V) :=
  Finite.of_injective (fun Y : AbstractSimplicialComplex V ↦ Y.faces) fun _ _ h ↦
    AbstractSimplicialComplex.ext h

/-- On a finite vertex type `V`, every subset of `AbstractSimplicialComplex V` is measurable. -/
scoped instance instDiscreteMeasurableSpace (V : Type*) [Finite V] :
    DiscreteMeasurableSpace (AbstractSimplicialComplex V) := by
  infer_instance

end MeasurableSpace

/-! ### 2. Complete skeleta and top-simplex parameterization -/

section SkeletonAndTopSimplices

/-- The complete `k`-dimensional skeleton `Δ_V^{(k)}` on `V`, whose faces are all nonempty finite
subsets of `V` of cardinality at most `k + 1`. -/
def fullSkeleton (V : Type*) (k : ℕ) : AbstractSimplicialComplex V where
  faces := {σ : Finset V | 0 < σ.card ∧ σ.card ≤ k + 1}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.card_pos.mp hσ.1, fun _ hτσ hτ ↦
      ⟨Finset.card_pos.mpr hτ, (Finset.card_le_card hτσ).trans hσ.2⟩⟩
  singleton_mem v := ⟨by simp, by simp⟩

/-- Definitional unfolding of `fullSkeleton`. -/
theorem fullSkeleton_def (V : Type*) (k : ℕ) :
    (fullSkeleton V k).faces = {σ : Finset V | 0 < σ.card ∧ σ.card ≤ k + 1} := by rfl

@[simp, grind =]
theorem mem_fullSkeleton {V : Type*} {k : ℕ} {σ : Finset V} :
    σ ∈ fullSkeleton V k ↔ 0 < σ.card ∧ σ.card ≤ k + 1 := Iff.rfl

/-- `fullSkeleton V` is monotone in the skeleton dimension `k`. -/
theorem fullSkeleton_mono {V : Type*} {k l : ℕ} (hkl : k ≤ l) :
    fullSkeleton V k ≤ fullSkeleton V l :=
  fun _ hσ ↦ ⟨hσ.1, hσ.2.trans (Nat.add_le_add_right hkl 1)⟩

/-- At `k = 0`, `fullSkeleton V 0` is the discrete complex `⊥` consisting solely of singletons. -/
@[simp]
theorem fullSkeleton_zero (V : Type*) : fullSkeleton V 0 = ⊥ := by
  apply SetLike.ext
  intro σ
  simp only [mem_fullSkeleton, TauCeti.AbstractSimplicialComplex.mem_bot, zero_add]
  refine ⟨fun ⟨_hpos, _hle⟩ ↦ Finset.card_eq_one.mp (by omega), ?_⟩
  rintro ⟨v, rfl⟩
  simp

/-- On a nonempty finite vertex type `V`, the dimension of `fullSkeleton V k` is
`min k (Fintype.card V - 1)`. -/
@[simp]
theorem dimension_fullSkeleton (V : Type*) [Fintype V] [Nonempty V] (k : ℕ) :
    (fullSkeleton V k).dimension = ((min k (Fintype.card V - 1) : ℕ) : WithBot ℕ∞) := by
  classical
  have hposV : 1 ≤ Fintype.card V := Fintype.card_pos
  set m := min k (Fintype.card V - 1)
  refine le_antisymm ?_ ?_
  · rw [AbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ
    rw [mem_fullSkeleton] at hσ
    have hcardV : σ.card ≤ Fintype.card V := σ.card_le_univ
    exact_mod_cast (by omega : σ.card - 1 ≤ m)
  · have hmV : m + 1 ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨σ, _, hcard⟩ := Finset.exists_subset_card_eq hmV
    have hmem : σ ∈ fullSkeleton V k := by
      rw [mem_fullSkeleton, hcard]
      exact ⟨by omega, by omega⟩
    simpa [hcard] using AbstractSimplicialComplex.le_dimension hmem

/-- On a finite vertex type `V`, the `j`-dimensional face count of `fullSkeleton V k` equals
`(Fintype.card V).choose (j + 1)` if `j ≤ k` and `0` otherwise. -/
@[simp]
theorem faceCount_fullSkeleton (V : Type*) [Fintype V] (k j : ℕ) :
    (fullSkeleton V k).faceCount j = if j ≤ k then (Fintype.card V).choose (j + 1) else 0 := by
  classical
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  split_ifs with hjk
  · have heq : {σ : Finset V | σ ∈ (fullSkeleton V k).toPreAbstractSimplicialComplex ∧
        σ.card = j + 1} =
        ((Finset.univ : Finset V).powersetCard (j + 1) : Set (Finset V)) := by
      ext σ
      simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_fullSkeleton, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hc ↦ ⟨⟨by omega, by omega⟩, hc⟩⟩
    rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ]
  · have heq : {σ : Finset V | σ ∈ (fullSkeleton V k).toPreAbstractSimplicialComplex ∧
        σ.card = j + 1} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_fullSkeleton, Set.mem_empty_iff_false, iff_false, not_and]
      intro h hc
      omega
    rw [heq, Set.ncard_empty]

/-- Adjoins the `(d + 1)`-element subsets in `F` to the complete `(max 1 d - 1)`-skeleton on `V`,
yielding an `AbstractSimplicialComplex V` for every `d : ℕ` (with `max 1 d = d` for `1 ≤ d`). -/
def fromTopSimplices (V : Type*) (d : ℕ) (F : Set (Finset V)) :
    AbstractSimplicialComplex V where
  faces := {σ : Finset V | 0 < σ.card ∧ (σ.card ≤ max 1 d ∨ (σ.card = d + 1 ∧ σ ∈ F))}
  isRelLowerSet_faces := fun {σ} hσ ↦ by
    refine ⟨Finset.card_pos.mp hσ.1, fun τ hτσ hτ ↦ ⟨Finset.card_pos.mpr hτ, ?_⟩⟩
    rcases eq_or_ssubset_of_subset hτσ with rfl | hss
    · exact hσ.2
    · have hlt : τ.card < σ.card := Finset.card_lt_card hss
      left
      rcases hσ.2 with h1 | ⟨h2, _⟩
      · exact hlt.le.trans h1
      · exact le_trans (by omega : τ.card ≤ d) (le_max_right 1 d)
  singleton_mem v := ⟨by simp, Or.inl (by simp)⟩

/-- Definitional unfolding of `fromTopSimplices`. -/
theorem fromTopSimplices_def (V : Type*) (d : ℕ) (F : Set (Finset V)) :
    (fromTopSimplices V d F).faces =
      {σ : Finset V | 0 < σ.card ∧ (σ.card ≤ max 1 d ∨ (σ.card = d + 1 ∧ σ ∈ F))} := by rfl

@[simp, grind =]
theorem mem_fromTopSimplices {V : Type*} {d : ℕ} {F : Set (Finset V)} {σ : Finset V} :
    σ ∈ fromTopSimplices V d F ↔
      0 < σ.card ∧ (σ.card ≤ max 1 d ∨ (σ.card = d + 1 ∧ σ ∈ F)) := Iff.rfl

/-- `fromTopSimplices V d` is measurable from `Set (Finset V)` to
`AbstractSimplicialComplex V`. -/
@[scoped fun_prop]
theorem measurable_fromTopSimplices (V : Type*) (d : ℕ) :
    Measurable (fromTopSimplices V d) := by
  rw [measurable_iff_faces]
  intro σ
  simp only [mem_fromTopSimplices]
  exact measurable_const.and (measurable_const.or (measurable_const.and (measurable_set_mem σ)))

/-- `fromTopSimplices V d` is monotone in the top-simplex family `F`. -/
theorem fromTopSimplices_mono {V : Type*} {d : ℕ} {F₁ F₂ : Set (Finset V)} (h : F₁ ⊆ F₂) :
    fromTopSimplices V d F₁ ≤ fromTopSimplices V d F₂ :=
  fun _ hσ ↦ ⟨hσ.1, hσ.2.imp_right fun ⟨hc, hm⟩ ↦ ⟨hc, h hm⟩⟩

/-- When `1 ≤ d`, `fromTopSimplices V d F` contains `fullSkeleton V (d - 1)`. -/
theorem fullSkeleton_pred_le_fromTopSimplices {V : Type*} {d : ℕ} (hd : 1 ≤ d)
    (F : Set (Finset V)) :
    fullSkeleton V (d - 1) ≤ fromTopSimplices V d F := by
  intro σ (hσ : σ ∈ fullSkeleton V (d - 1))
  change σ ∈ fromTopSimplices V d F
  rw [mem_fullSkeleton] at hσ
  rw [mem_fromTopSimplices, max_eq_right hd]
  exact ⟨hσ.1, Or.inl (by omega)⟩

/-- When `1 ≤ d`, `fromTopSimplices V d F` is contained in `fullSkeleton V d`. -/
theorem fromTopSimplices_le_fullSkeleton {V : Type*} {d : ℕ} (hd : 1 ≤ d)
    (F : Set (Finset V)) :
    fromTopSimplices V d F ≤ fullSkeleton V d := by
  intro σ (hσ : σ ∈ fromTopSimplices V d F)
  change σ ∈ fullSkeleton V d
  rw [mem_fromTopSimplices, max_eq_right hd] at hσ
  rw [mem_fullSkeleton]
  refine ⟨hσ.1, ?_⟩
  rcases hσ.2 with h1 | ⟨h2, _⟩ <;> omega

/-- When `1 ≤ d`, `fromTopSimplices V d ∅ = fullSkeleton V (d - 1)`. -/
@[simp]
theorem fromTopSimplices_empty {V : Type*} {d : ℕ} (hd : 1 ≤ d) :
    fromTopSimplices V d ∅ = fullSkeleton V (d - 1) := by
  refine le_antisymm (fun σ (hσ : σ ∈ fromTopSimplices V d ∅) ↦ ?_)
    (fullSkeleton_pred_le_fromTopSimplices hd ∅)
  change σ ∈ fullSkeleton V (d - 1)
  rw [mem_fromTopSimplices, max_eq_right hd] at hσ
  rw [mem_fullSkeleton]
  rcases hσ.2 with h1 | ⟨_, hm⟩
  · exact ⟨hσ.1, by omega⟩
  · exact False.elim hm

/-- When `1 ≤ d`, adjoining all `(d + 1)`-element subsets yields `fullSkeleton V d`. -/
@[simp]
theorem fromTopSimplices_setOf_card_eq {V : Type*} {d : ℕ} (hd : 1 ≤ d) :
    fromTopSimplices V d {σ : Finset V | σ.card = d + 1} = fullSkeleton V d := by
  refine le_antisymm (fromTopSimplices_le_fullSkeleton hd _)
    fun σ (hσ : σ ∈ fullSkeleton V d) ↦ ?_
  change σ ∈ fromTopSimplices V d {σ : Finset V | σ.card = d + 1}
  rw [mem_fullSkeleton] at hσ
  rw [mem_fromTopSimplices, max_eq_right hd]
  refine ⟨hσ.1, ?_⟩
  by_cases hc : σ.card ≤ d
  · exact Or.inl hc
  · have heq : σ.card = d + 1 := by omega
    exact Or.inr ⟨heq, heq⟩

/-- Left-inverse property on the sandwich interval: if `1 ≤ d`, `fullSkeleton V (d - 1) ≤ Y`, and
`Y ≤ fullSkeleton V d`, then `fromTopSimplices V d {σ ∈ Y | σ.card = d + 1} = Y`. -/
theorem fromTopSimplices_topFaces {V : Type*} {d : ℕ} (hd : 1 ≤ d)
    {Y : AbstractSimplicialComplex V}
    (hlow : fullSkeleton V (d - 1) ≤ Y) (hhigh : Y ≤ fullSkeleton V d) :
    fromTopSimplices V d {σ : Finset V | σ ∈ Y ∧ σ.card = d + 1} = Y := by
  apply SetLike.ext
  intro σ
  simp only [mem_fromTopSimplices, max_eq_right hd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpos, hle | ⟨_, hY, -⟩⟩
    · exact hlow (mem_fullSkeleton.mpr ⟨hpos, by omega⟩)
    · exact hY
  · intro hY
    have hskel : σ ∈ fullSkeleton V d := hhigh hY
    rw [mem_fullSkeleton] at hskel
    refine ⟨hskel.1, ?_⟩
    by_cases hc : σ.card ≤ d
    · exact Or.inl hc
    · have heq : σ.card = d + 1 := by omega
      exact Or.inr ⟨heq, hY, heq⟩

end SkeletonAndTopSimplices

/-! ### 3. The Linial–Meshulam random `d`-complex measure -/

section LinialMeshulamMeasure

/-- The **Linial–Meshulam probability measure** `G(Δ_V^{(d)}, p)` on `AbstractSimplicialComplex V`,
defined as the pushforward of `setBer({σ : Finset V | σ.card = d + 1}, p)` along
`fromTopSimplices V d`. -/
noncomputable def linialMeshulamMeasure (V : Type*) (d : ℕ) (p : unitInterval) :
    Measure (AbstractSimplicialComplex V) :=
  setBer({σ : Finset V | σ.card = d + 1}, p).map (fromTopSimplices V d)

/-- Definitional unfolding of `linialMeshulamMeasure`. -/
theorem linialMeshulamMeasure_def (V : Type*) (d : ℕ) (p : unitInterval) :
    linialMeshulamMeasure V d p =
      setBer({σ : Finset V | σ.card = d + 1}, p).map (fromTopSimplices V d) := by rfl

/-- Evaluation of `linialMeshulamMeasure V d p` on a measurable event `A`. -/
theorem linialMeshulamMeasure_apply {V : Type*} {d : ℕ} (p : unitInterval)
    {A : Set (AbstractSimplicialComplex V)} (hA : MeasurableSet A) :
    linialMeshulamMeasure V d p A =
      setBer({σ : Finset V | σ.card = d + 1}, p) (fromTopSimplices V d ⁻¹' A) :=
  Measure.map_apply (measurable_fromTopSimplices V d) hA

/-- `linialMeshulamMeasure V d p` is a probability measure over any vertex type `V`. -/
instance instIsProbabilityMeasureLinialMeshulamMeasure (V : Type*) (d : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (linialMeshulamMeasure V d p) :=
  ⟨by rw [linialMeshulamMeasure_def, Measure.map_apply (measurable_fromTopSimplices V d) .univ,
        Set.preimage_univ, measure_univ]⟩

/-- At `p = 0` (`1 ≤ d`), `linialMeshulamMeasure V d 0` is the Dirac mass at
`fullSkeleton V (d - 1)`. -/
@[simp, grind =]
theorem linialMeshulamMeasure_zero (V : Type*) {d : ℕ} (hd : 1 ≤ d) :
    linialMeshulamMeasure V d 0 = Measure.dirac (fullSkeleton V (d - 1)) := by
  rw [linialMeshulamMeasure_def, setBernoulli_zero,
    Measure.map_dirac' (measurable_fromTopSimplices V d), fromTopSimplices_empty hd]

/-- At `p = 1` (`1 ≤ d`), `linialMeshulamMeasure V d 1` is the Dirac mass at
`fullSkeleton V d`. -/
@[simp, grind =]
theorem linialMeshulamMeasure_one (V : Type*) {d : ℕ} (hd : 1 ≤ d) :
    linialMeshulamMeasure V d 1 = Measure.dirac (fullSkeleton V d) := by
  rw [linialMeshulamMeasure_def, setBernoulli_one,
    Measure.map_dirac' (measurable_fromTopSimplices V d), fromTopSimplices_setOf_card_eq hd]

/-- When `1 ≤ d`, the sandwich support `{Y | fullSkeleton V (d - 1) ≤ Y ∧ Y ≤ fullSkeleton V d}`
has `ℝ≥0∞` measure `1` under `linialMeshulamMeasure V d p`. -/
theorem linialMeshulamMeasure_support (V : Type*) {d : ℕ} (hd : 1 ≤ d) (p : unitInterval) :
    linialMeshulamMeasure V d p
      {Y : AbstractSimplicialComplex V |
        fullSkeleton V (d - 1) ≤ Y ∧ Y ≤ fullSkeleton V d} = 1 := by
  let S : Set (AbstractSimplicialComplex V) :=
    {Y | fullSkeleton V (d - 1) ≤ Y ∧ Y ≤ fullSkeleton V d}
  refine le_antisymm prob_le_one ?_
  have hpre : fromTopSimplices V d ⁻¹' S = Set.univ := by
    ext F
    simp only [Set.mem_preimage, Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
    exact ⟨fullSkeleton_pred_le_fromTopSimplices hd F, fromTopSimplices_le_fullSkeleton hd F⟩
  calc (1 : ℝ≥0∞)
      = setBer({σ : Finset V | σ.card = d + 1}, p) Set.univ := measure_univ.symm
    _ = setBer({σ : Finset V | σ.card = d + 1}, p) (fromTopSimplices V d ⁻¹' S) := by rw [hpre]
    _ ≤ linialMeshulamMeasure V d p S := by
        rw [linialMeshulamMeasure_def]
        exact Measure.le_map_apply (measurable_fromTopSimplices V d).aemeasurable S

/-- Real-measure form of `linialMeshulamMeasure_support`: when `1 ≤ d`, the sandwich support has
real measure `1`. -/
theorem linialMeshulamMeasure_real_support (V : Type*) {d : ℕ} (hd : 1 ≤ d) (p : unitInterval) :
    (linialMeshulamMeasure V d p).real
      {Y : AbstractSimplicialComplex V |
        fullSkeleton V (d - 1) ≤ Y ∧ Y ≤ fullSkeleton V d} = 1 := by
  rw [measureReal_def, linialMeshulamMeasure_support V hd p, ENNReal.toReal_one]

/-- Exact `ℝ≥0∞` subcomplex cylinder formula: for `1 ≤ d` and any finite precomplex `S` on `V`
whose faces have cardinality at most `d + 1`, the inclusion event
`{Y | S ≤ Y.toPreAbstractSimplicialComplex}` has measure
`(unitInterval.toNNReal p : ℝ≥0∞) ^ S.faceCount d`. -/
theorem linialMeshulamMeasure_le {V : Type*} {d : ℕ} (hd : 1 ≤ d)
    (p : unitInterval) {S : PreAbstractSimplicialComplex V} (hS : S.faces.Finite)
    (hcard : ∀ σ ∈ S, σ.card ≤ d + 1) :
    linialMeshulamMeasure V d p
      {Y : AbstractSimplicialComplex V | S ≤ Y.toPreAbstractSimplicialComplex} =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ S.faceCount d := by
  rw [linialMeshulamMeasure_apply p
    (measurableSet_le_toPreAbstractSimplicialComplex hS)]
  let B : Finset (Finset V) := hS.toFinset.filter (fun σ ↦ σ.card = d + 1)
  have hBu : (B : Set (Finset V)) ⊆ {σ : Finset V | σ.card = d + 1} := by
    intro σ hσ
    exact (Finset.mem_filter.mp hσ).2
  have hpre : fromTopSimplices V d ⁻¹'
      {Y : AbstractSimplicialComplex V | S ≤ Y.toPreAbstractSimplicialComplex} =
      {F : Set (Finset V) | (B : Set (Finset V)) ⊆ F} := by
    ext F
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.subset_def, Finset.mem_coe,
      Finset.mem_filter, Set.Finite.mem_toFinset, B]
    constructor
    · rintro hle σ ⟨hσS, hc⟩
      have hmem : σ ∈ fromTopSimplices V d F := hle hσS
      rw [mem_fromTopSimplices, max_eq_right hd] at hmem
      rcases hmem.2 with h1 | ⟨_, hF⟩
      · omega
      · exact hF
    · intro hsub σ hσS
      have hpos : 0 < σ.card := Finset.card_pos.mpr (S.isRelLowerSet_faces hσS).1
      have hle : σ.card ≤ d + 1 := hcard σ hσS
      change σ ∈ fromTopSimplices V d F
      rw [mem_fromTopSimplices, max_eq_right hd]
      refine ⟨hpos, ?_⟩
      by_cases hc : σ.card ≤ d
      · exact Or.inl hc
      · have heq : σ.card = d + 1 := by omega
        exact Or.inr ⟨heq, hsub σ ⟨hσS, heq⟩⟩
  rw [hpre, ProbabilityTheory.setBernoulli_subset_finset p hBu,
    PreAbstractSimplicialComplex.faceCount_eq_card_filter hS d]

/-- Exact real subcomplex cylinder formula: for `1 ≤ d` and any finite precomplex `S` on `V`
whose faces have cardinality at most `d + 1`,
`(linialMeshulamMeasure V d p).real {Y | S ≤ Y.toPreAbstractSimplicialComplex} =
  (p : ℝ) ^ S.faceCount d`. -/
theorem linialMeshulamMeasure_real_le {V : Type*} {d : ℕ}
    (hd : 1 ≤ d) (p : unitInterval) {S : PreAbstractSimplicialComplex V} (hS : S.faces.Finite)
    (hcard : ∀ σ ∈ S, σ.card ≤ d + 1) :
    (linialMeshulamMeasure V d p).real
      {Y : AbstractSimplicialComplex V | S ≤ Y.toPreAbstractSimplicialComplex} =
      (p : ℝ) ^ S.faceCount d := by
  simp [measureReal_def, linialMeshulamMeasure_le hd p hS hcard]

/-- On a finite vertex type `V` with `1 ≤ d` and `fullSkeleton V (d - 1) ≤ Y ≤ fullSkeleton V d`,
the singleton probability mass of `linialMeshulamMeasure V d p` at `Y` is
`p ^ f_d(Y) * (1 - p) ^ (choose |V| (d + 1) - f_d(Y))`. -/
theorem linialMeshulamMeasure_real_singleton_of_le {V : Type*} [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (p : unitInterval) {Y : AbstractSimplicialComplex V}
    (hlow : fullSkeleton V (d - 1) ≤ Y) (hhigh : Y ≤ fullSkeleton V d) :
    (linialMeshulamMeasure V d p).real {Y} =
      (p : ℝ) ^ Y.toPreAbstractSimplicialComplex.faceCount d *
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose (d + 1) -
          Y.toPreAbstractSimplicialComplex.faceCount d) := by
  classical
  rw [measureReal_def, linialMeshulamMeasure_apply p (MeasurableSet.singleton Y), ← measureReal_def]
  let U : Finset (Finset V) := (Finset.univ : Finset V).powersetCard (d + 1)
  have hU_coe : (U : Set (Finset V)) = {σ : Finset V | σ.card = d + 1} := by
    ext σ; simp [U, Finset.mem_powersetCard]
  let B : Finset (Finset V) := U.filter (fun σ ↦ σ ∈ Y)
  let C : Finset (Finset V) := U \ B
  have hBu : (B : Set (Finset V)) ⊆ {σ : Finset V | σ.card = d + 1} := by
    rw [← hU_coe]; exact Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hCu : (C : Set (Finset V)) ⊆ {σ : Finset V | σ.card = d + 1} := by
    rw [← hU_coe]; exact Finset.coe_subset.mpr Finset.sdiff_subset
  have hBC : Disjoint B C := Finset.disjoint_sdiff
  have hcardB : #B = Y.toPreAbstractSimplicialComplex.faceCount d := by
    rw [PreAbstractSimplicialComplex.faceCount_def]
    have heq : {σ : Finset V | σ ∈ Y.toPreAbstractSimplicialComplex ∧ σ.card = d + 1} =
        (B : Set (Finset V)) := by
      ext σ
      simp [B, U, Finset.mem_powersetCard, And.comm]
    rw [heq, Set.ncard_coe_finset]
  have hcardC : #C = (Fintype.card V).choose (d + 1) -
      Y.toPreAbstractSimplicialComplex.faceCount d := by
    have hBU : B ⊆ U := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hBU, hcardB]
    simp [U]
  have hpre : fromTopSimplices V d ⁻¹' ({Y} : Set (AbstractSimplicialComplex V)) =
      {F : Set (Finset V) | (B : Set (Finset V)) ⊆ F ∧ Disjoint (C : Set (Finset V)) F} := by
    ext F
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hFY
      subst hFY
      refine ⟨fun σ hσ ↦ ?_, Set.disjoint_left.mpr fun σ hσC hσF ↦ ?_⟩
      · have hmemB := Finset.mem_filter.mp hσ
        have hc : σ.card = d + 1 := (Finset.mem_powersetCard.mp hmemB.1).2
        have hmem := hmemB.2
        rw [mem_fromTopSimplices, max_eq_right hd] at hmem
        rcases hmem.2 with h1 | ⟨_, hF⟩
        · omega
        · exact hF
      · obtain ⟨hσU, hσnotB⟩ := Finset.mem_sdiff.mp hσC
        have hc : σ.card = d + 1 := (Finset.mem_powersetCard.mp hσU).2
        apply hσnotB
        refine Finset.mem_filter.mpr ⟨hσU, ?_⟩
        rw [mem_fromTopSimplices, max_eq_right hd]
        exact ⟨by omega, Or.inr ⟨hc, hσF⟩⟩
    · rintro ⟨hBF, hCF⟩
      rw [← fromTopSimplices_topFaces hd hlow hhigh]
      apply SetLike.ext
      intro σ
      simp only [mem_fromTopSimplices, max_eq_right hd, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hpos, h⟩ ↦ ⟨hpos, ?_⟩, fun ⟨hpos, h⟩ ↦ ⟨hpos, ?_⟩⟩
      · rcases h with hle | ⟨hc, hF⟩
        · exact Or.inl hle
        · refine Or.inr ⟨hc, ?_, hc⟩
          by_contra hnotY
          have hσU : σ ∈ U := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩
          have hσC : σ ∈ C := Finset.mem_sdiff.mpr
            ⟨hσU, fun hb ↦ hnotY (Finset.mem_filter.mp hb).2⟩
          exact Set.disjoint_left.mp hCF hσC hF
      · rcases h with hle | ⟨hc, hYσ, -⟩
        · exact Or.inl hle
        · refine Or.inr ⟨hc, hBF ?_⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, hYσ⟩
  rw [hpre, ProbabilityTheory.setBernoulli_real_subset_inter_disjoint_finset p hBu hCu hBC,
    hcardB, hcardC]

/-- Outside the sandwich support `fullSkeleton V (d - 1) ≤ Y ≤ fullSkeleton V d` (`1 ≤ d`),
`linialMeshulamMeasure V d p` assigns singleton mass `0` to `Y` on any countable vertex type `V`. -/
theorem linialMeshulamMeasure_real_singleton_of_not {V : Type*} [Countable V] {d : ℕ} (hd : 1 ≤ d)
    (p : unitInterval) {Y : AbstractSimplicialComplex V}
    (hnot : ¬ (fullSkeleton V (d - 1) ≤ Y ∧ Y ≤ fullSkeleton V d)) :
    (linialMeshulamMeasure V d p).real {Y} = 0 := by
  rw [measureReal_def, linialMeshulamMeasure_apply p (MeasurableSet.singleton Y), ← measureReal_def]
  have hpre : fromTopSimplices V d ⁻¹' ({Y} : Set (AbstractSimplicialComplex V)) = ∅ := by
    ext F
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact hnot ⟨fullSkeleton_pred_le_fromTopSimplices hd F, fromTopSimplices_le_fullSkeleton hd F⟩
  rw [hpre, measureReal_empty]

/-- Full singleton probability mass function of `linialMeshulamMeasure V d p` on a finite vertex
type `V` (`1 ≤ d`). -/
theorem linialMeshulamMeasure_real_singleton {V : Type*} [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (p : unitInterval) (Y : AbstractSimplicialComplex V) :
    (linialMeshulamMeasure V d p).real {Y} =
      by
        classical
        exact if fullSkeleton V (d - 1) ≤ Y ∧ Y ≤ fullSkeleton V d then
          (p : ℝ) ^ Y.toPreAbstractSimplicialComplex.faceCount d *
            (1 - (p : ℝ)) ^ ((Fintype.card V).choose (d + 1) -
              Y.toPreAbstractSimplicialComplex.faceCount d)
        else 0 := by
  classical
  split_ifs with hY
  · exact linialMeshulamMeasure_real_singleton_of_le hd p hY.1 hY.2
  · exact linialMeshulamMeasure_real_singleton_of_not hd p hY

end LinialMeshulamMeasure

/-! ### 4. Codimension-one ridge degrees and exact expectation -/

section RidgeDegrees

/-- The `d`-dimensional **ridge degree** of a finite vertex set `τ : Finset V` in a simplicial
precomplex `K`, equal to the number of `d`-simplices `σ ∈ K` (`σ.card = d + 1`) containing `τ`. -/
noncomputable def ridgeDegree {V : Type*} (d : ℕ) (K : PreAbstractSimplicialComplex V)
    (τ : Finset V) : ℕ :=
  Set.ncard {σ : Finset V | σ ∈ K ∧ σ.card = d + 1 ∧ τ ⊆ σ}

/-- Definitional unfolding of `ridgeDegree`. -/
theorem ridgeDegree_def {V : Type*} (d : ℕ) (K : PreAbstractSimplicialComplex V) (τ : Finset V) :
    ridgeDegree d K τ = Set.ncard {σ : Finset V | σ ∈ K ∧ σ.card = d + 1 ∧ τ ⊆ σ} := by rfl

/-- `ridgeDegree` is monotone in the ambient complex `K` whenever the larger complex has finitely
many faces. -/
theorem ridgeDegree_mono {V : Type*} (d : ℕ) {K L : PreAbstractSimplicialComplex V}
    (hKL : K ≤ L) (hL : L.faces.Finite) (τ : Finset V) :
    ridgeDegree d K τ ≤ ridgeDegree d L τ :=
  Set.ncard_le_ncard (fun _ ⟨hσK, hc, hτ⟩ ↦ ⟨hKL hσK, hc, hτ⟩)
    (hL.subset fun _ h ↦ h.1)

/-- The **codimension-one ridge-degree count** `ridgeDegreeCount d k K`, counting the number of
`(d - 1)`-simplices `τ ∈ K` (`τ.card = d`) whose `d`-dimensional ridge degree in `K` equals `k`. -/
noncomputable def ridgeDegreeCount {V : Type*} (d k : ℕ) (K : PreAbstractSimplicialComplex V) :
    ℕ :=
  Set.ncard {τ : Finset V | τ ∈ K ∧ τ.card = d ∧ ridgeDegree d K τ = k}

/-- Definitional unfolding of `ridgeDegreeCount`. -/
theorem ridgeDegreeCount_def {V : Type*} (d k : ℕ) (K : PreAbstractSimplicialComplex V) :
    ridgeDegreeCount d k K =
      Set.ncard {τ : Finset V | τ ∈ K ∧ τ.card = d ∧ ridgeDegree d K τ = k} := by rfl

private lemma cofacesFinset_card {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {τ : Finset V} (hτ : τ.card = d) :
    #((Finset.univ \ τ).image (fun v ↦ insert v τ)) = Fintype.card V - d := by
  have hinj : Set.InjOn (fun v : V ↦ insert v τ) ↑(Finset.univ \ τ) := by
    intro u hu w _ heq
    have huτ : u ∉ τ := (Finset.mem_sdiff.mp hu).2
    have heq' : insert u τ = insert w τ := heq
    have hmem : u ∈ insert w τ := heq' ▸ Finset.mem_insert_self u τ
    rcases Finset.mem_insert.mp hmem with rfl | hmemτ
    · rfl
    · exact False.elim (huτ hmemτ)
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset (Finset.subset_univ τ),
    Finset.card_univ, hτ]

private lemma mem_cofacesFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {τ σ : Finset V} (hτ : τ.card = d) :
    σ ∈ (Finset.univ \ τ).image (fun v ↦ insert v τ) ↔ σ.card = d + 1 ∧ τ ⊆ σ := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv).2
    exact ⟨by rw [Finset.card_insert_of_notMem hvτ, hτ], Finset.subset_insert v τ⟩
  · rintro ⟨hc, hsub⟩
    have hcard_sdiff : (σ \ τ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hc, hτ]; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hvmem : v ∈ σ \ τ := hv ▸ Finset.mem_singleton_self v
    obtain ⟨_, hvτ⟩ := Finset.mem_sdiff.mp hvmem
    refine Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvτ⟩, ?_⟩
    have hunion : σ \ τ ∪ τ = σ := Finset.sdiff_union_of_subset hsub
    rw [hv, Finset.singleton_union] at hunion
    exact hunion

private lemma ridgeDegree_fromTopSimplices_eq_card_filter {V : Type*} [Fintype V]
    {d : ℕ} (hd : 1 ≤ d) (F : Set (Finset V)) {τ : Finset V} (hτ : τ.card = d) :
    ridgeDegree d (fromTopSimplices V d F).toPreAbstractSimplicialComplex τ =
      (by classical exact
        #(((Finset.univ \ τ).image (fun v ↦ insert v τ)).filter (fun σ ↦ σ ∈ F))) := by
  classical
  let A : Finset (Finset V) := (Finset.univ \ τ).image (fun v ↦ insert v τ)
  have heq : {σ : Finset V | σ ∈ (fromTopSimplices V d F).toPreAbstractSimplicialComplex ∧
      σ.card = d + 1 ∧ τ ⊆ σ} =
      ((A.filter (fun σ ↦ σ ∈ F)) : Set (Finset V)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_fromTopSimplices, max_eq_right hd, Finset.mem_coe, Finset.mem_filter, A,
      mem_cofacesFinset_iff hτ]
    constructor
    · rintro ⟨⟨_, hle | ⟨_, hF⟩⟩, hc, hsub⟩
      · omega
      · exact ⟨⟨hc, hsub⟩, hF⟩
    · rintro ⟨⟨hc, hsub⟩, hF⟩
      exact ⟨⟨by omega, Or.inr ⟨hc, hF⟩⟩, hc, hsub⟩
  rw [ridgeDegree_def, heq, Set.ncard_coe_finset]

private lemma setBernoulli_real_ridgeDegree_eq {V : Type*} [Fintype V]
    {d k : ℕ} (hd : 1 ≤ d) (p : unitInterval) {τ : Finset V} (hτ : τ.card = d) :
    (setBer({σ : Finset V | σ.card = d + 1}, p)).real
      {F : Set (Finset V) |
        ridgeDegree d (fromTopSimplices V d F).toPreAbstractSimplicialComplex τ = k} =
      ((Fintype.card V - d).choose k : ℝ) * (p : ℝ) ^ k *
        (1 - (p : ℝ)) ^ (Fintype.card V - d - k) := by
  classical
  let A : Finset (Finset V) := (Finset.univ \ τ).image (fun v ↦ insert v τ)
  have hA_card : #A = Fintype.card V - d := cofacesFinset_card hτ
  have hAu : (A : Set (Finset V)) ⊆ {σ : Finset V | σ.card = d + 1} := by
    intro σ hσ
    exact ((mem_cofacesFinset_iff hτ).mp hσ).1
  let cyl : Finset (Finset V) → Set (Set (Finset V)) :=
    fun B ↦ {F : Set (Finset V) |
      (B : Set (Finset V)) ⊆ F ∧ Disjoint ((A \ B : Finset _) : Set _) F}
  have hevent : {F : Set (Finset V) |
      ridgeDegree d (fromTopSimplices V d F).toPreAbstractSimplicialComplex τ = k} =
      ⋃ B ∈ A.powersetCard k, cyl B := by
    ext F
    rw [Set.mem_ofPred_eq, ridgeDegree_fromTopSimplices_eq_card_filter hd F hτ]
    simp only [Set.mem_iUnion, Finset.mem_powersetCard, cyl, Set.mem_ofPred_eq]
    constructor
    · intro hcard
      refine ⟨A.filter (fun σ ↦ σ ∈ F), ⟨Finset.filter_subset _ _, hcard⟩, ?_, ?_⟩
      · intro σ hσ; exact (Finset.mem_filter.mp hσ).2
      · refine Set.disjoint_left.mpr fun σ hσ hσF ↦ ?_
        obtain ⟨hσA, hσnot⟩ := Finset.mem_sdiff.mp hσ
        exact hσnot (Finset.mem_filter.mpr ⟨hσA, hσF⟩)
    · rintro ⟨B, ⟨hBA, hBk⟩, hBF, hdisj⟩
      have hfeq : A.filter (fun σ ↦ σ ∈ F) = B := by
        ext σ
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hσA, hσF⟩ ↦ ?_, fun hσB ↦ ⟨hBA hσB, hBF hσB⟩⟩
        by_contra hnotB
        exact Set.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hσA, hnotB⟩) hσF
      rw [hfeq, hBk]
  have hmeas : ∀ B ∈ A.powersetCard k, MeasurableSet (cyl B) := fun B _ ↦
    (ProbabilityTheory.measurableSet_subset_finset B).inter
      (ProbabilityTheory.measurableSet_disjoint_finset (A \ B))
  have hdisj : (A.powersetCard k : Set (Finset (Finset V))).PairwiseDisjoint cyl := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Set.disjoint_left.mpr fun F hF₁ hF₂ ↦ hne ?_
    have hB₁A : B₁ ⊆ A := (Finset.mem_powersetCard.mp hB₁).1
    have hB₂A : B₂ ⊆ A := (Finset.mem_powersetCard.mp hB₂).1
    ext σ
    refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
    · by_contra hnot₂
      exact Set.disjoint_left.mp hF₂.2 (Finset.mem_sdiff.mpr ⟨hB₁A h₁, hnot₂⟩) (hF₁.1 h₁)
    · by_contra hnot₁
      exact Set.disjoint_left.mp hF₁.2 (Finset.mem_sdiff.mpr ⟨hB₂A h₂, hnot₁⟩) (hF₂.1 h₂)
  rw [hevent, measureReal_biUnion_finset hdisj hmeas]
  have hterm : ∀ B ∈ A.powersetCard k,
      (setBer({σ : Finset V | σ.card = d + 1}, p)).real (cyl B) =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card V - d - k) := by
    intro B hB
    obtain ⟨hBA, hBk⟩ := Finset.mem_powersetCard.mp hB
    have hBu : (B : Set (Finset V)) ⊆ {σ : Finset V | σ.card = d + 1} :=
      (Finset.coe_subset.mpr hBA).trans hAu
    have hCu : ((A \ B : Finset (Finset V)) : Set (Finset V)) ⊆
        {σ : Finset V | σ.card = d + 1} :=
      (Finset.coe_subset.mpr Finset.sdiff_subset).trans hAu
    rw [ProbabilityTheory.setBernoulli_real_subset_inter_disjoint_finset p hBu hCu
      Finset.disjoint_sdiff, Finset.card_sdiff_of_subset hBA, hBk, hA_card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hA_card,
    nsmul_eq_mul, ← mul_assoc]

/-- **Expected codimension-one ridge-degree count**: on a finite vertex type `V` with `1 ≤ d`,
the expected number of `(d - 1)`-simplices of ridge degree `k` under `linialMeshulamMeasure V d p`
is `((Fintype.card V).choose d : ℝ) * ((Fintype.card V - d).choose k : ℝ) *
  (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card V - d - k)`. -/
theorem integral_ridgeDegreeCount {V : Type*} [Fintype V] {d k : ℕ} (hd : 1 ≤ d)
    (p : unitInterval) :
    ∫ Y, (ridgeDegreeCount d k Y.toPreAbstractSimplicialComplex : ℝ)
      ∂(linialMeshulamMeasure V d p) =
      ((Fintype.card V).choose d : ℝ) * ((Fintype.card V - d).choose k : ℝ) *
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card V - d - k) := by
  classical
  let μF := setBer({σ : Finset V | σ.card = d + 1}, p)
  have hint_map : ∫ Y, (ridgeDegreeCount d k Y.toPreAbstractSimplicialComplex : ℝ)
      ∂(linialMeshulamMeasure V d p) =
      ∫ F, (ridgeDegreeCount d k (fromTopSimplices V d F).toPreAbstractSimplicialComplex : ℝ)
        ∂μF := by
    rw [linialMeshulamMeasure_def, integral_map (measurable_fromTopSimplices V d).aemeasurable
      Integrable.of_finite.aestronglyMeasurable]
  rw [hint_map]
  let R : Finset (Finset V) := (Finset.univ : Finset V).powersetCard d
  let E : Finset V → Set (Set (Finset V)) := fun τ ↦
    {F : Set (Finset V) |
      ridgeDegree d (fromTopSimplices V d F).toPreAbstractSimplicialComplex τ = k}
  have hpointwise : ∀ F : Set (Finset V),
      (ridgeDegreeCount d k (fromTopSimplices V d F).toPreAbstractSimplicialComplex : ℝ) =
        ∑ τ ∈ R, (E τ).indicator (1 : Set (Finset V) → ℝ) F := by
    intro F
    have heq : {τ : Finset V | τ ∈ (fromTopSimplices V d F).toPreAbstractSimplicialComplex ∧
        τ.card = d ∧ ridgeDegree d (fromTopSimplices V d F).toPreAbstractSimplicialComplex τ = k} =
        ((R.filter (fun τ ↦ F ∈ E τ)) : Set (Finset V)) := by
      ext τ
      simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_fromTopSimplices, Finset.mem_coe, Finset.mem_filter, R,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, E]
      constructor
      · rintro ⟨_, hc, hdeg⟩
        exact ⟨hc, hdeg⟩
      · rintro ⟨hc, hdeg⟩
        exact ⟨⟨by omega, Or.inl (le_trans (le_of_eq hc) (le_max_right 1 d))⟩, hc, hdeg⟩
    rw [ridgeDegreeCount_def, heq, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hF : F ∈ E τ <;> simp [hF]
  simp_rw [hpointwise]
  have hmE : ∀ τ ∈ R, MeasurableSet (E τ) := fun _ _ ↦ MeasurableSet.of_discrete
  rw [ProbabilityTheory.integral_sum_indicator_one μF R E hmE]
  have hterm : ∀ τ ∈ R,
      μF.real (E τ) =
        ((Fintype.card V - d).choose k : ℝ) * (p : ℝ) ^ k *
          (1 - (p : ℝ)) ^ (Fintype.card V - d - k) :=
    fun τ hτ ↦ setBernoulli_real_ridgeDegree_eq hd p (Finset.mem_powersetCard.mp hτ).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul]
  ring

end RidgeDegrees

end PaperLib.AbstractSimplicialComplex.LinialMeshulam
