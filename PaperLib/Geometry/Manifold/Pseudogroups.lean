module

public import PaperLib.Topology.Homeomorph.OpenPartialHomeomorph.Pseudogroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.StructureGroupoid
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Manifold.SMulGroupoid
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Pseudogroups and Failure of the Unique Extension Property

This module formalizes the global extension property and quasianalyticity over Mathlib's
canonical `StructureGroupoid` (and PaperLib's `TopologicalPseudogroup`), together with the
classical geometric pseudogroups built from `TauCeti.smulGroupoid`, `contDiffGroupoid`,
`PaperLib.Manifold.volumePreservingGroupoid`, and `PaperLib.Manifold.symplectomorphismGroupoid`
(over `TauCeti.SymplecticForm` and `TauCeti.stdSymplecticForm`).

## Main definitions

- `PaperLib.StructureGroupoid.HasGlobalExtensionProperty`,
  `PaperLib.StructureGroupoid.IsQuasianalytic`: global extension and unique continuation
  (quasianalyticity) predicates on a `StructureGroupoid`.
- `PaperLib.TopologicalPseudogroup.HasGlobalExtensionProperty`,
  `PaperLib.TopologicalPseudogroup.IsQuasianalytic`: the corresponding predicates on a
  `TopologicalPseudogroup`, linked via `TopologicalPseudogroup.orderIsoClosedUnderRestriction`.
- `PaperLib.Manifold.volumePreservingPregroupoid`, `PaperLib.Manifold.volumePreservingGroupoid`:
  the `C^1` volume-preserving local diffeomorphism pregroupoid and pseudogroup on `ℝⁿ`.
- `PaperLib.Manifold.symplectomorphismPregroupoid`, `PaperLib.Manifold.symplectomorphismGroupoid`:
  the `C^1` local symplectomorphism pregroupoid and pseudogroup on a symplectic real normed space.

## Main results

- `PaperLib.StructureGroupoid.hasGlobalExtensionProperty_toTopologicalPseudogroup`,
  `PaperLib.StructureGroupoid.isQuasianalytic_toTopologicalPseudogroup`: equivalence of global
  extension and quasianalyticity across `toTopologicalPseudogroup`.
- `PaperLib.Manifold.mem_smulGroupoid_multiplicative_iff`,
  `PaperLib.Manifold.mem_contDiffGroupoid_complex_iff`,
  `PaperLib.Manifold.mem_volumePreservingGroupoid_iff`,
  `PaperLib.Manifold.mem_symplectomorphismGroupoid_iff`: membership characterizations for the
  classical geometric pseudogroups.
- `PaperLib.Manifold.translationGroupoid_hasGlobalExtension_and_isQuasianalytic`: positive
  witness showing that the translation pseudogroup `TauCeti.smulGroupoid (Multiplicative E) E`
  satisfies both global extension and quasianalyticity.
- `PaperLib.Manifold.symplectomorphismGroupoid_std_not_hasGlobalExtensionProperty`,
  `PaperLib.Manifold.structureGroupoids_not_hasGlobalExtensionProperty`: failure of the global
  extension property for `C^r` local diffeomorphisms (`n ≥ 1`), local biholomorphisms (`n ≥ 1`),
  volume-preserving `C^1` local diffeomorphisms (`n ≥ 2`), and standard `C^1` symplectomorphisms
  (any nontrivial real inner product space `V × V`, in particular `m ≥ 1`).
- `PaperLib.Manifold.not_isQuasianalytic_contDiffGroupoid`: failure of quasianalyticity for
  smooth local diffeomorphisms (`n ≥ 1`).

## References

- W. M. Goldman, *Geometric Structures on Manifolds*, Graduate Studies in Mathematics, vol. 227,
  American Mathematical Society, Providence, RI, 2022, Chapter 5.
- S. Kobayashi, *Transformation Groups in Differential Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete, vol. 70, Springer, Berlin, 1972.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold Pointwise InnerProductSpace

/-! ### Global Extension Property and Quasianalyticity on Structure Groupoids -/

namespace PaperLib.StructureGroupoid

/-- A structure groupoid (or pseudogroup) `G` on `X` has the **global extension property** if
every element `g ∈ G` defined on a nonempty connected open set extends to a global transformation
`F ∈ G` (`F.source = Set.univ`, `F.target = Set.univ`) agreeing with `g` on `g.source`. -/
@[expose]
def HasGlobalExtensionProperty {X : Type*} [TopologicalSpace X] (G : _root_.StructureGroupoid X) :
    Prop :=
  ∀ g ∈ G, g.source.Nonempty → IsConnected g.source →
    ∃ F ∈ G, F.source = Set.univ ∧ F.target = Set.univ ∧ Set.EqOn F g g.source

/-- Definitional unfolding of `PaperLib.StructureGroupoid.HasGlobalExtensionProperty`. -/
theorem hasGlobalExtensionProperty_def {X : Type*} [TopologicalSpace X]
    (G : _root_.StructureGroupoid X) :
    HasGlobalExtensionProperty G =
      (∀ g ∈ G, g.source.Nonempty → IsConnected g.source →
        ∃ F ∈ G, F.source = Set.univ ∧ F.target = Set.univ ∧ Set.EqOn F g g.source) := rfl

/-- A structure groupoid (or pseudogroup) `G` on `X` is **quasianalytic** (unique continuation
property) if any two elements `g₁, g₂ ∈ G` agreeing on a nonempty open subset `V` of a connected
open domain `U ⊆ g₁.source ∩ g₂.source` agree on all of `U`. -/
@[expose]
def IsQuasianalytic {X : Type*} [TopologicalSpace X] (G : _root_.StructureGroupoid X) : Prop :=
  ∀ g₁ ∈ G, ∀ g₂ ∈ G, ∀ U V : Set X,
    IsOpen U → IsConnected U → U ⊆ g₁.source ∩ g₂.source →
    IsOpen V → V.Nonempty → V ⊆ U → Set.EqOn g₁ g₂ V → Set.EqOn g₁ g₂ U

/-- Definitional unfolding of `PaperLib.StructureGroupoid.IsQuasianalytic`. -/
theorem isQuasianalytic_def {X : Type*} [TopologicalSpace X] (G : _root_.StructureGroupoid X) :
    IsQuasianalytic G =
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, ∀ U V : Set X,
        IsOpen U → IsConnected U → U ⊆ g₁.source ∩ g₂.source →
        IsOpen V → V.Nonempty → V ⊆ U → Set.EqOn g₁ g₂ V → Set.EqOn g₁ g₂ U) := rfl

end PaperLib.StructureGroupoid

namespace PaperLib.TopologicalPseudogroup

/-- A topological pseudogroup `𝒢` on `X` has the **global extension property** if its associated
restriction-closed structure groupoid `𝒢.toStructureGroupoid` has the global extension
property. -/
@[expose]
def HasGlobalExtensionProperty {X : Type*} [TopologicalSpace X]
    (𝒢 : PaperLib.TopologicalPseudogroup X) : Prop :=
  PaperLib.StructureGroupoid.HasGlobalExtensionProperty 𝒢.toStructureGroupoid

/-- Definitional unfolding of `PaperLib.TopologicalPseudogroup.HasGlobalExtensionProperty`. -/
theorem hasGlobalExtensionProperty_def {X : Type*} [TopologicalSpace X]
    (𝒢 : PaperLib.TopologicalPseudogroup X) :
    HasGlobalExtensionProperty 𝒢 =
      PaperLib.StructureGroupoid.HasGlobalExtensionProperty 𝒢.toStructureGroupoid := rfl

/-- A topological pseudogroup `𝒢` on `X` is **quasianalytic** if its associated restriction-closed
structure groupoid `𝒢.toStructureGroupoid` is quasianalytic. -/
@[expose]
def IsQuasianalytic {X : Type*} [TopologicalSpace X] (𝒢 : PaperLib.TopologicalPseudogroup X) :
    Prop :=
  PaperLib.StructureGroupoid.IsQuasianalytic 𝒢.toStructureGroupoid

/-- Definitional unfolding of `PaperLib.TopologicalPseudogroup.IsQuasianalytic`. -/
theorem isQuasianalytic_def {X : Type*} [TopologicalSpace X]
    (𝒢 : PaperLib.TopologicalPseudogroup X) :
    IsQuasianalytic 𝒢 =
      PaperLib.StructureGroupoid.IsQuasianalytic 𝒢.toStructureGroupoid := rfl

end PaperLib.TopologicalPseudogroup

namespace PaperLib.StructureGroupoid

/-- Under `TopologicalPseudogroup.orderIsoClosedUnderRestriction`, a restriction-closed structure
groupoid `G` has the global extension property if and only if `G.toTopologicalPseudogroup` does. -/
@[simp]
theorem hasGlobalExtensionProperty_toTopologicalPseudogroup {X : Type*} [TopologicalSpace X]
    (G : _root_.StructureGroupoid X) [ClosedUnderRestriction G] :
    PaperLib.TopologicalPseudogroup.HasGlobalExtensionProperty (toTopologicalPseudogroup G) ↔
      HasGlobalExtensionProperty G := by
  rw [PaperLib.TopologicalPseudogroup.HasGlobalExtensionProperty,
    PaperLib.TopologicalPseudogroup.toStructureGroupoid_toTopologicalPseudogroup]

/-- Under `TopologicalPseudogroup.orderIsoClosedUnderRestriction`, a restriction-closed structure
groupoid `G` is quasianalytic if and only if `G.toTopologicalPseudogroup` is. -/
@[simp]
theorem isQuasianalytic_toTopologicalPseudogroup {X : Type*} [TopologicalSpace X]
    (G : _root_.StructureGroupoid X) [ClosedUnderRestriction G] :
    PaperLib.TopologicalPseudogroup.IsQuasianalytic (toTopologicalPseudogroup G) ↔
      IsQuasianalytic G := by
  rw [PaperLib.TopologicalPseudogroup.IsQuasianalytic,
    PaperLib.TopologicalPseudogroup.toStructureGroupoid_toTopologicalPseudogroup]

end PaperLib.StructureGroupoid

/-! ### Classical Geometric Pseudogroups -/

namespace PaperLib.Manifold

section ClassicalGroupoids

/-- Characterization of `TauCeti.smulGroupoid (Multiplicative E) E` on a normed additive
commutative group `E`: `g` belongs to the translation pseudogroup if and only if near every point
of `g.source` it agrees with a translation `y ↦ y + v`. -/
theorem mem_smulGroupoid_multiplicative_iff {E : Type*} [NormedAddCommGroup E]
    {g : OpenPartialHomeomorph E E} :
    g ∈ TauCeti.smulGroupoid (Multiplicative E) E ↔
      ∀ x ∈ g.source, ∃ v : E, ∃ U : Set E,
        IsOpen U ∧ x ∈ U ∧ U ⊆ g.source ∧ ∀ y ∈ U, g y = y + v := by
  rw [TauCeti.mem_smulGroupoid_iff]
  constructor
  · intro hg x hx
    obtain ⟨a, ha⟩ := hg x hx
    obtain ⟨V, hV_eq, hV_open, hxV⟩ := eventually_nhds_iff.mp ha
    refine ⟨a.toAdd, V ∩ g.source, hV_open.inter g.open_source, ⟨hxV, hx⟩, inter_subset_right,
      fun y hy ↦ (hV_eq y hy.1).trans (add_comm _ _)⟩
  · intro hg x hx
    obtain ⟨v, U, hU_open, hxU, _, hgv⟩ := hg x hx
    refine ⟨Multiplicative.ofAdd v, Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ ?_⟩
    exact (hgv y hy).trans (add_comm _ _)

/-- For a finite-dimensional complex normed space `E`, membership in `contDiffGroupoid 1 𝓘(ℂ, E)`
coincides with local biholomorphicity (`DifferentiableOn ℂ g g.source` and
`DifferentiableOn ℂ g.symm g.target`). -/
theorem mem_contDiffGroupoid_complex_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {g : OpenPartialHomeomorph E E} :
    g ∈ contDiffGroupoid (1 : ℕ∞ω) 𝓘(ℂ, E) ↔
      DifferentiableOn ℂ g g.source ∧ DifferentiableOn ℂ g.symm g.target := by
  have := FiniteDimensional.completeSpace ℂ E
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ]
  constructor
  · rintro ⟨hg, hgs⟩
    exact ⟨hg.differentiableOn one_ne_zero, hgs.differentiableOn one_ne_zero⟩
  · rintro ⟨hg, hgs⟩
    exact ⟨hg.contDiffOn_of_finiteDimensional g.open_source,
      hgs.contDiffOn_of_finiteDimensional g.open_target⟩

/-- The pregroupoid of `C^1` maps on `ℝⁿ = Fin n → ℝ` with unit Jacobian determinant
`LinearMap.det (fderiv ℝ f x).toLinearMap = 1`. -/
def volumePreservingPregroupoid (n : ℕ) : Pregroupoid (Fin n → ℝ) where
  property f u := ContDiffOn ℝ 1 f u ∧ ∀ x ∈ u, LinearMap.det (fderiv ℝ f x).toLinearMap = 1
  comp {f g u v} hf hg hu hv _ := by
    refine ⟨hg.1.comp (hf.1.mono inter_subset_left) fun _ hx ↦ hx.2, fun x hx ↦ ?_⟩
    have hdf : DifferentiableAt ℝ f x :=
      (hf.1.contDiffAt (hu.mem_nhds hx.1)).differentiableAt one_ne_zero
    have hdg : DifferentiableAt ℝ g (f x) :=
      (hg.1.contDiffAt (hv.mem_nhds hx.2)).differentiableAt one_ne_zero
    rw [fderiv_comp x hdg hdf]
    have hmul : ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)).toLinearMap =
        (fderiv ℝ g (f x)).toLinearMap * (fderiv ℝ f x).toLinearMap := rfl
    rw [hmul, map_mul, hg.2 (f x) hx.2, hf.2 x hx.1, mul_one]
  id_mem := ⟨contDiffOn_id, fun x _ ↦ by simp⟩
  locality {f u} _ h := by
    refine ⟨contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨v, hv_open, hxv, hv⟩ := h x hx
      exact ⟨v, hv_open, hxv, hv.1⟩
    · obtain ⟨v, _, hxv, hv⟩ := h x hx
      exact hv.2 x ⟨hx, hxv⟩
  congr {f g u} hu hfg hf := by
    refine ⟨hf.1.congr fun x hx ↦ hfg x hx, fun x hx ↦ ?_⟩
    have heq : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hu.mem_nhds hx) hfg
    rw [Filter.EventuallyEq.fderiv_eq heq]
    exact hf.2 x hx

/-- Characterization of `(volumePreservingPregroupoid n).property`. -/
@[simp]
theorem volumePreservingPregroupoid_property (n : ℕ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (u : Set (Fin n → ℝ)) :
    (volumePreservingPregroupoid n).property f u ↔
      ContDiffOn ℝ 1 f u ∧ ∀ x ∈ u, LinearMap.det (fderiv ℝ f x).toLinearMap = 1 :=
  Iff.rfl

/-- The structure groupoid (pseudogroup) of volume-preserving `C^1` local diffeomorphisms of
`ℝⁿ = Fin n → ℝ`. -/
def volumePreservingGroupoid (n : ℕ) : _root_.StructureGroupoid (Fin n → ℝ) :=
  (volumePreservingPregroupoid n).groupoid

/-- Membership characterization for `volumePreservingGroupoid n`. -/
theorem mem_volumePreservingGroupoid_iff (n : ℕ)
    {g : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} :
    g ∈ volumePreservingGroupoid n ↔
      ContDiffOn ℝ 1 g g.source ∧ ContDiffOn ℝ 1 g.symm g.target ∧
        (∀ x ∈ g.source, LinearMap.det (fderiv ℝ g x).toLinearMap = 1) ∧
        (∀ y ∈ g.target, LinearMap.det (fderiv ℝ g.symm y).toLinearMap = 1) := by
  rw [volumePreservingGroupoid, mem_groupoid_of_pregroupoid,
    volumePreservingPregroupoid_property, volumePreservingPregroupoid_property]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1, h1.2, h2.2⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

/-- `volumePreservingGroupoid n` is closed under restriction to open subsets. -/
instance instClosedUnderRestrictionVolumePreservingGroupoid (n : ℕ) :
    ClosedUnderRestriction (volumePreservingGroupoid n) :=
  (_root_.closedUnderRestriction_iff_id_le _).mpr fun e ⟨s, _, hes⟩ ↦ by
    refine _root_.StructureGroupoid.mem_of_eqOnSource _ ?_ hes
    rw [mem_volumePreservingGroupoid_iff]
    exact ⟨contDiffOn_id, contDiffOn_id, fun x _ ↦ by simp, fun y _ ↦ by simp⟩

/-- The pregroupoid of `C^1` maps on a real normed space `V` whose Fréchet derivative preserves
a symplectic form `σ : TauCeti.SymplecticForm V`. -/
def symplectomorphismPregroupoid {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (σ : TauCeti.SymplecticForm V) : Pregroupoid V where
  property f u := ContDiffOn ℝ 1 f u ∧ ∀ x ∈ u, ∀ a b : V,
    σ (fderiv ℝ f x a) (fderiv ℝ f x b) = σ a b
  comp {f g u v} hf hg hu hv _ := by
    refine ⟨hg.1.comp (hf.1.mono inter_subset_left) fun _ hx ↦ hx.2, fun x hx a b ↦ ?_⟩
    have hdf : DifferentiableAt ℝ f x :=
      (hf.1.contDiffAt (hu.mem_nhds hx.1)).differentiableAt one_ne_zero
    have hdg : DifferentiableAt ℝ g (f x) :=
      (hg.1.contDiffAt (hv.mem_nhds hx.2)).differentiableAt one_ne_zero
    rw [fderiv_comp x hdg hdf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hg.2 (f x) hx.2, hf.2 x hx.1]
  id_mem := ⟨contDiffOn_id, fun x _ a b ↦ by simp [fderiv_id]⟩
  locality {f u} _ h := by
    refine ⟨contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_, fun x hx a b ↦ ?_⟩
    · obtain ⟨v, hv_open, hxv, hv⟩ := h x hx
      exact ⟨v, hv_open, hxv, hv.1⟩
    · obtain ⟨v, _, hxv, hv⟩ := h x hx
      exact hv.2 x ⟨hx, hxv⟩ a b
  congr {f g u} hu hfg hf := by
    refine ⟨hf.1.congr fun x hx ↦ hfg x hx, fun x hx a b ↦ ?_⟩
    have heq : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hu.mem_nhds hx) hfg
    rw [Filter.EventuallyEq.fderiv_eq heq]
    exact hf.2 x hx a b

/-- Characterization of `(symplectomorphismPregroupoid σ).property`. -/
@[simp]
theorem symplectomorphismPregroupoid_property {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (σ : TauCeti.SymplecticForm V) (f : V → V) (u : Set V) :
    (symplectomorphismPregroupoid σ).property f u ↔
      ContDiffOn ℝ 1 f u ∧ ∀ x ∈ u, ∀ a b : V, σ (fderiv ℝ f x a) (fderiv ℝ f x b) = σ a b :=
  Iff.rfl

/-- The structure groupoid (pseudogroup) of `C^1` local symplectomorphisms of `(V, σ)`. -/
def symplectomorphismGroupoid {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (σ : TauCeti.SymplecticForm V) : _root_.StructureGroupoid V :=
  (symplectomorphismPregroupoid σ).groupoid

/-- Membership characterization for `symplectomorphismGroupoid σ`. -/
theorem mem_symplectomorphismGroupoid_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (σ : TauCeti.SymplecticForm V) {g : OpenPartialHomeomorph V V} :
    g ∈ symplectomorphismGroupoid σ ↔
      ContDiffOn ℝ 1 g g.source ∧ ContDiffOn ℝ 1 g.symm g.target ∧
        (∀ x ∈ g.source, ∀ a b : V, σ (fderiv ℝ g x a) (fderiv ℝ g x b) = σ a b) ∧
        (∀ y ∈ g.target, ∀ a b : V, σ (fderiv ℝ g.symm y a) (fderiv ℝ g.symm y b) = σ a b) := by
  rw [symplectomorphismGroupoid, mem_groupoid_of_pregroupoid,
    symplectomorphismPregroupoid_property, symplectomorphismPregroupoid_property]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1, h1.2, h2.2⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

/-- `symplectomorphismGroupoid σ` is closed under restriction to open subsets. -/
instance instClosedUnderRestrictionSymplectomorphismGroupoid {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (σ : TauCeti.SymplecticForm V) :
    ClosedUnderRestriction (symplectomorphismGroupoid σ) :=
  (_root_.closedUnderRestriction_iff_id_le _).mpr fun e ⟨s, _, hes⟩ ↦ by
    refine _root_.StructureGroupoid.mem_of_eqOnSource _ ?_ hes
    rw [mem_symplectomorphismGroupoid_iff]
    exact ⟨contDiffOn_id, contDiffOn_id, fun _ _ _ _ ↦ by simp [fderiv_id],
      fun _ _ _ _ ↦ by simp [fderiv_id]⟩

end ClassicalGroupoids

/-! ### Positive Witness and Failure of Global Extension and Quasianalyticity -/

section MainTheorems

/-- Positive witness for `PaperLib.StructureGroupoid.HasGlobalExtensionProperty` and
`PaperLib.StructureGroupoid.IsQuasianalytic`: the translation pseudogroup
`TauCeti.smulGroupoid (Multiplicative E) E` on any normed additive commutative group satisfies
both global extension and quasianalyticity. -/
theorem translationGroupoid_hasGlobalExtension_and_isQuasianalytic
    (E : Type*) [NormedAddCommGroup E] :
    PaperLib.StructureGroupoid.HasGlobalExtensionProperty
      (TauCeti.smulGroupoid (Multiplicative E) E) ∧
    PaperLib.StructureGroupoid.IsQuasianalytic
      (TauCeti.smulGroupoid (Multiplicative E) E) := by
  have hconst_on_conn : ∀ (g : OpenPartialHomeomorph E E),
      g ∈ TauCeti.smulGroupoid (Multiplicative E) E →
      ∀ U : Set E, IsOpen U → IsConnected U → U ⊆ g.source →
      ∃ v : E, ∀ y ∈ U, g y = y + v := by
    intro g hg U hU_open hU_conn hU_sub
    have hgm := mem_smulGroupoid_multiplicative_iff.mp hg
    obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty
    have hdiff :
        ∀ x ∈ U, ∃ v : E, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, g y - y = v := by
      intro x hx
      obtain ⟨v, W, hW_open, hxW, _, hgv⟩ := hgm x (hU_sub hx)
      exact ⟨v, W ∩ U, hW_open.inter hU_open, ⟨hxW, hx⟩, inter_subset_right,
        fun y hy ↦ sub_eq_iff_eq_add'.mpr (hgv y hy.1)⟩
    let S := {y ∈ U | g y - y = g x₀ - x₀}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨hxU, hxeq⟩
      obtain ⟨v, V, hV_open, hxV, hVU, hgv⟩ := hdiff x hxU
      refine ⟨V, fun y hy ↦ ⟨hVU hy, ?_⟩, hV_open, hxV⟩
      rw [hgv y hy, ← hgv x hxV, hxeq]
    let T := {y ∈ U | g y - y ≠ g x₀ - x₀}
    have hT_open : IsOpen T := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨hxU, hxne⟩
      obtain ⟨v, V, hV_open, hxV, hVU, hgv⟩ := hdiff x hxU
      refine ⟨V, fun y hy ↦ ⟨hVU hy, ?_⟩, hV_open, hxV⟩
      rw [hgv y hy, ← hgv x hxV]
      exact hxne
    have hcov : U ⊆ S ∪ T := fun y hy ↦ by
      by_cases h : g y - y = g x₀ - x₀
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have hT_empty : (U ∩ T).Nonempty → False := fun hne ↦ by
      obtain ⟨y, _, hyS, hyT⟩ := hU_conn.isPreconnected S T hS_open hT_open hcov
        ⟨x₀, hx₀, hx₀, rfl⟩ hne
      exact hyT.2 hyS.2
    refine ⟨g x₀ - x₀, fun y hy ↦ ?_⟩
    by_contra hne
    exact hT_empty ⟨y, hy, hy, fun h ↦ hne (sub_eq_iff_eq_add'.mp h)⟩
  constructor
  · intro g hg _ hconn
    obtain ⟨v, hv⟩ := hconst_on_conn g hg g.source g.open_source hconn subset_rfl
    let F : OpenPartialHomeomorph E E :=
      (Homeomorph.smul (Multiplicative.ofAdd v) : E ≃ₜ E).toOpenPartialHomeomorph
    refine ⟨F, TauCeti.smul_mem_smulGroupoid (Multiplicative.ofAdd v), rfl, rfl, fun x hx ↦ ?_⟩
    simpa [F, add_comm] using (hv x hx).symm
  · intro g₁ hg₁ g₂ hg₂ U V hU_open hU_conn hU_sub _ ⟨x₀, hx₀V⟩ hVU heq
    obtain ⟨v₁, hv₁⟩ := hconst_on_conn g₁ hg₁ U hU_open hU_conn (hU_sub.trans inter_subset_left)
    obtain ⟨v₂, hv₂⟩ := hconst_on_conn g₂ hg₂ U hU_open hU_conn (hU_sub.trans inter_subset_right)
    have hv : v₁ = v₂ := by
      have h1 := hv₁ x₀ (hVU hx₀V)
      have h2 := hv₂ x₀ (hVU hx₀V)
      have h3 := heq hx₀V
      have : x₀ + v₁ = x₀ + v₂ := h1.symm.trans (h3.trans h2)
      exact add_left_cancel this
    intro x hx
    rw [hv₁ x hx, hv₂ x hx, hv]

private noncomputable def realInvPartialHomeo {n : ℕ} (hn : 0 < n) :
    OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) where
  toFun x := Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩)⁻¹
  invFun x := Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩)⁻¹
  source := {x | 0 < x ⟨0, hn⟩}
  target := {x | 0 < x ⟨0, hn⟩}
  map_source' := fun x (hx : 0 < x ⟨0, hn⟩) ↦ by
    change 0 < Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩)⁻¹ ⟨0, hn⟩
    rw [Function.update_self]
    exact inv_pos.mpr hx
  map_target' := fun x (hx : 0 < x ⟨0, hn⟩) ↦ by
    change 0 < Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩)⁻¹ ⟨0, hn⟩
    rw [Function.update_self]
    exact inv_pos.mpr hx
  left_inv' := fun x _ ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  right_inv' := fun x _ ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  open_source := isOpen_lt continuous_const (continuous_apply (⟨0, hn⟩ : Fin n))
  open_target := isOpen_lt continuous_const (continuous_apply (⟨0, hn⟩ : Fin n))
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hfun : (fun y : Fin n → ℝ ↦ Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩)⁻¹ ⟨0, hn⟩) =
          fun y ↦ (y ⟨0, hn⟩)⁻¹ := funext fun y ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).continuousOn.inv₀
        fun x (hx : 0 < x ⟨0, hn⟩) ↦ hx.ne'
    · have hfun : (fun y : Fin n → ℝ ↦ Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩)⁻¹ i) =
          fun y ↦ y i := funext fun y ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hfun : (fun y : Fin n → ℝ ↦ Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩)⁻¹ ⟨0, hn⟩) =
          fun y ↦ (y ⟨0, hn⟩)⁻¹ := funext fun y ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).continuousOn.inv₀
        fun x (hx : 0 < x ⟨0, hn⟩) ↦ hx.ne'
    · have hfun : (fun y : Fin n → ℝ ↦ Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩)⁻¹ i) =
          fun y ↦ y i := funext fun y ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn

private noncomputable def complexInvPartialHomeo {n : ℕ} (hn : 0 < n) :
    OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ) where
  toFun z := Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹
  invFun z := Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹
  source := {z | 0 < (z ⟨0, hn⟩).re}
  target := {z | 0 < (z ⟨0, hn⟩).re}
  map_source' := fun z (hz : 0 < (z ⟨0, hn⟩).re) ↦ by
    change 0 < (Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ ⟨0, hn⟩).re
    rw [Function.update_self, Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0] at hz; simp at hz)
  map_target' := fun z (hz : 0 < (z ⟨0, hn⟩).re) ↦ by
    change 0 < (Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ ⟨0, hn⟩).re
    rw [Function.update_self, Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0] at hz; simp at hz)
  left_inv' := fun z _ ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  right_inv' := fun z _ ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  open_source :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply (⟨0, hn⟩ : Fin n)))
  open_target :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply (⟨0, hn⟩ : Fin n)))
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hfun : (fun z : Fin n → ℂ ↦ Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ ⟨0, hn⟩) =
          fun z ↦ (z ⟨0, hn⟩)⁻¹ := funext fun z ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).continuousOn.inv₀
        fun z (hz : 0 < (z ⟨0, hn⟩).re) h0 ↦ by
        rw [h0] at hz; simp at hz
    · have hfun : (fun z : Fin n → ℂ ↦ Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ i) =
          fun z ↦ z i := funext fun z ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hfun : (fun z : Fin n → ℂ ↦ Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ ⟨0, hn⟩) =
          fun z ↦ (z ⟨0, hn⟩)⁻¹ := funext fun z ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).continuousOn.inv₀
        fun z (hz : 0 < (z ⟨0, hn⟩).re) h0 ↦ by
        rw [h0] at hz; simp at hz
    · have hfun : (fun z : Fin n → ℂ ↦ Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ i) =
          fun z ↦ z i := funext fun z ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn

private noncomputable def shearPartialHomeo {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) where
  toFun x := Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹)
  invFun x := Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ - s * (x ⟨1, by omega⟩)⁻¹)
  source := {x | 0 < x ⟨1, by omega⟩}
  target := {x | 0 < x ⟨1, by omega⟩}
  map_source' := fun x (hx : 0 < x ⟨1, by omega⟩) ↦ by
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    change 0 < Function.update x ⟨0, by omega⟩ _ ⟨1, by omega⟩
    rwa [Function.update_of_ne h10]
  map_target' := fun x (hx : 0 < x ⟨1, by omega⟩) ↦ by
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    change 0 < Function.update x ⟨0, by omega⟩ _ ⟨1, by omega⟩
    rwa [Function.update_of_ne h10]
  left_inv' := fun x _ ↦ by
    ext i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  right_inv' := fun x _ ↦ by
    ext i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  open_source := isOpen_lt continuous_const (continuous_apply (⟨1, by omega⟩ : Fin n))
  open_target := isOpen_lt continuous_const (continuous_apply (⟨1, by omega⟩ : Fin n))
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      have hfun : (fun x : Fin n → ℝ ↦
          Function.update x ⟨0, by omega⟩
            (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹) ⟨0, by omega⟩) =
          fun x ↦ x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹ :=
        funext fun x ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, by omega⟩ : Fin n)).continuousOn.add
        (continuousOn_const.mul
          ((continuous_apply (⟨1, by omega⟩ : Fin n)).continuousOn.inv₀
            fun x (hx : 0 < x ⟨1, by omega⟩) ↦ hx.ne'))
    · have hfun : (fun x : Fin n → ℝ ↦
          Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹) i) =
          fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      have hfun : (fun x : Fin n → ℝ ↦
          Function.update x ⟨0, by omega⟩
            (x ⟨0, by omega⟩ - s * (x ⟨1, by omega⟩)⁻¹) ⟨0, by omega⟩) =
          fun x ↦ x ⟨0, by omega⟩ - s * (x ⟨1, by omega⟩)⁻¹ :=
        funext fun x ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, by omega⟩ : Fin n)).continuousOn.sub
        (continuousOn_const.mul
          ((continuous_apply (⟨1, by omega⟩ : Fin n)).continuousOn.inv₀
            fun x (hx : 0 < x ⟨1, by omega⟩) ↦ hx.ne'))
    · have hfun : (fun x : Fin n → ℝ ↦
          Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ - s * (x ⟨1, by omega⟩)⁻¹) i) =
          fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn

private lemma shear_hasFDerivAt {n : ℕ} (hn : 2 ≤ n) (s : ℝ) (x : Fin n → ℝ)
    (hx : 0 < x ⟨1, by omega⟩) :
    HasFDerivAt (fun y : Fin n → ℝ ↦
        Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹))
      (ContinuousLinearMap.id ℝ (Fin n → ℝ) +
        (-s * ((x ⟨1, by omega⟩) ^ 2)⁻¹) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            (⟨1, by omega⟩ : Fin n)).smulRight
            (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)))) x := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ (Fin n → ℝ) +
      (-s * ((x ⟨1, by omega⟩) ^ 2)⁻¹) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨1, by omega⟩ : Fin n)).smulRight
          (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)))
  have hpi : HasFDerivAt (fun y : Fin n → ℝ ↦
      Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹))
      (ContinuousLinearMap.pi fun i : Fin n ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp L) x := by
    rw [hasFDerivAt_pi]
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      have h0 : HasFDerivAt (fun y : Fin n → ℝ ↦ y ⟨0, by omega⟩)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (⟨0, by omega⟩ : Fin n)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨0, by omega⟩ : Fin n)).hasFDerivAt
      have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ s * (y ⟨1, by omega⟩)⁻¹)
          ((-s * ((x ⟨1, by omega⟩) ^ 2)⁻¹) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              (⟨1, by omega⟩ : Fin n)) x := by
        have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((x ⟨1, by omega⟩) ^ 2)⁻¹) (x ⟨1, by omega⟩) :=
          hasDerivAt_inv hx.ne'
        have hc := (hinv.const_mul s).comp_hasFDerivAt x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            (⟨1, by omega⟩ : Fin n)).hasFDerivAt
        refine hc.congr_fderiv ?_
        ext v
        simp
      have hfun : (fun y : Fin n → ℝ ↦
          Function.update y ⟨0, by omega⟩
            (y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹) ⟨0, by omega⟩) =
          fun y ↦ y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹ :=
        funext fun y ↦ Function.update_self _ _ _
      rw [hfun]
      refine (h0.add h1).congr_fderiv ?_
      ext v
      simp [L]
    · have hfun : (fun y : Fin n → ℝ ↦
          Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹) i) =
          fun y ↦ y i := funext fun y ↦ Function.update_of_ne hi _ _
      rw [hfun]
      refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.congr_fderiv
        ?_
      ext v
      simp [L, Pi.single_eq_of_ne hi]
  refine hpi.congr_fderiv ?_
  ext v j
  simp [L]

private lemma shear_det_eq_one {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    LinearMap.det
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ) +
        c • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨1, by omega⟩ : Fin n)).smulRight
          (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)))).toLinearMap) = 1 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin n → ℝ) +
      c • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        (⟨1, by omega⟩ : Fin n)).smulRight
        (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)))).toLinearMap
  change LinearMap.det L = 1
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)) L]
  have htri : Matrix.BlockTriangular
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) L) id := by
    intro i j hij
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    have hneq : i ≠ j := ne_of_gt hij
    simp only [L, ContinuousLinearMap.coe_coe, add_apply,
      ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneq, zero_add]
    by_cases hj : j = ⟨1, by omega⟩
    · rw [hj] at hij ⊢
      by_cases hi0 : i = ⟨0, by omega⟩
      · rw [hi0] at hij; simp at hij
      · simp [hi0]
    · simp [Ne.symm hj]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  simp only [L, ContinuousLinearMap.coe_coe, add_apply,
    ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ↓reduceIte]
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0; simp
  · simp [hi0]

private lemma not_continuous_of_blowup {n : ℕ} {i j : Fin n}
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (hG : Continuous G)
    (hval : ∀ t : ℝ, 0 < t → G (Pi.single j t) i = t⁻¹) : False := by
  have hlim : Tendsto (fun k : ℕ ↦ Pi.single j (((k : ℝ) + 1)⁻¹) : ℕ → Fin n → ℝ)
      atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro m
    by_cases hm : m = j
    · subst hm
      have hfun : (fun k : ℕ ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) m (((k : ℝ) + 1)⁻¹) m) =
          fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ :=
        funext fun k ↦ Pi.single_eq_same (M := fun _ : Fin n ↦ ℝ) m (((k : ℝ) + 1)⁻¹)
      rw [hfun, Pi.zero_apply]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · simp [Pi.single_eq_of_ne hm]
  have hGlim : Tendsto (fun k : ℕ ↦ G (Pi.single j (((k : ℝ) + 1)⁻¹)) i) atTop (nhds (G 0 i)) :=
    ((continuous_apply i).comp hG).tendsto 0 |>.comp hlim
  have hGeq : (fun k : ℕ ↦ G (Pi.single j (((k : ℝ) + 1)⁻¹)) i) = fun k : ℕ ↦ (k : ℝ) + 1 := by
    ext k
    rw [hval _ (inv_pos.mpr (by positivity)), inv_inv]
  rw [hGeq] at hGlim
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : ∀ᶠ k : ℕ in atTop, (k : ℝ) + 1 < G 0 i + 1 :=
    hGlim.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ k : ℕ in atTop, G 0 i + 1 ≤ (k : ℝ) + 1 :=
    htop.eventually (Ici_mem_atTop _)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  linarith

private lemma shear_contDiffOn {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    ContDiffOn ℝ 1
      (fun x : Fin n → ℝ ↦
        Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹))
      {x | 0 < x ⟨1, by omega⟩} := by
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    have hfun : (fun x : Fin n → ℝ ↦
        Function.update x ⟨0, by omega⟩
          (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹) ⟨0, by omega⟩) =
        fun x ↦ x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹ :=
      funext fun x ↦ Function.update_self _ _ _
    rw [hfun]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        (⟨0, by omega⟩ : Fin n)).contDiff.contDiffOn).add
      (contDiffOn_const.mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            (⟨1, by omega⟩ : Fin n)).contDiff.contDiffOn).inv
          fun x (hx : 0 < x ⟨1, by omega⟩) ↦ hx.ne'))
  · have hfun : (fun x : Fin n → ℝ ↦
        Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹) i) =
        fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn

private lemma shearPartialHomeo_symm_eq {n : ℕ} (hn : 2 ≤ n) :
    ((shearPartialHomeo hn 1).symm : (Fin n → ℝ) → (Fin n → ℝ)) = fun x : Fin n → ℝ ↦
      Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + (-1) * (x ⟨1, by omega⟩)⁻¹) := by
  ext x i
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    dsimp [shearPartialHomeo]
    rw [Function.update_self, Function.update_self]
    ring
  · simp [shearPartialHomeo, hi]

private lemma shearPartialHomeo_source_connected {n : ℕ} (hn : 2 ≤ n) :
    (shearPartialHomeo hn 1).source.Nonempty ∧ IsConnected (shearPartialHomeo hn 1).source := by
  have hsrc_ne : (shearPartialHomeo hn 1).source.Nonempty :=
    ⟨fun _ ↦ 1, by change (0 : ℝ) < 1; norm_num⟩
  refine ⟨hsrc_ne, hsrc_ne, Convex.isPreconnected ?_⟩
  intro x (hx : 0 < x ⟨1, by omega⟩) y (hy : 0 < y ⟨1, by omega⟩) a b ha hb hab
  change 0 < a * x ⟨1, by omega⟩ + b * y ⟨1, by omega⟩
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]; exact hy
  · nlinarith [mul_pos ha' hx, mul_nonneg hb (le_of_lt hy)]

private lemma shearPartialHomeo_no_global_ext {n : ℕ} (hn : 2 ≤ n)
    (G : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (hG_src : G.source = univ)
    (hGg : EqOn G (shearPartialHomeo hn 1) (shearPartialHomeo hn 1).source) : False := by
  have hG_cont : Continuous G := continuousOn_univ.mp (hG_src ▸ G.continuousOn)
  exact not_continuous_of_blowup (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) G hG_cont fun t ht ↦ by
    have hmem :
        Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨1, by omega⟩ : Fin n) t ∈
          (shearPartialHomeo hn 1).source := by
      change 0 < (Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨1, by omega⟩ : Fin n) t) ⟨1, by omega⟩
      simpa using ht
    rw [hGg hmem]
    simp [shearPartialHomeo]

private lemma not_hasGlobalExtensionProperty_diff (n : ℕ) (hn : 1 ≤ n) (r : ℕ∞ω) :
    ¬PaperLib.StructureGroupoid.HasGlobalExtensionProperty
      (contDiffGroupoid r 𝓘(ℝ, Fin n → ℝ)) := by
  intro hext
  have hpos : 0 < n := by omega
  let g := realInvPartialHomeo hpos
  have hg_diff : ContDiffOn ℝ r g g.source := by
    rw [contDiffOn_pi]
    intro i
    by_cases hi : i = ⟨0, hpos⟩
    · subst hi
      have hfun : (fun x : Fin n → ℝ ↦ g x ⟨0, hpos⟩) = fun x ↦ (x ⟨0, hpos⟩)⁻¹ :=
        funext fun x ↦ by dsimp [g, realInvPartialHomeo]; exact Function.update_self _ _ _
      rw [hfun]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨0, hpos⟩ : Fin n)).contDiff.contDiffOn).inv
        fun x (hx : 0 < x ⟨0, hpos⟩) ↦ hx.ne'
    · have hfun : (fun x : Fin n → ℝ ↦ g x i) = fun x ↦ x i :=
        funext fun x ↦ by dsimp [g, realInvPartialHomeo]; exact Function.update_of_ne hi _ _
      rw [hfun]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
  have hg_mem : g ∈ contDiffGroupoid r 𝓘(ℝ, Fin n → ℝ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ]
    exact ⟨hg_diff, hg_diff⟩
  have hsrc_ne : g.source.Nonempty := ⟨fun _ ↦ 1, by change (0 : ℝ) < 1; norm_num⟩
  have hsrc_conn : IsConnected g.source := by
    refine ⟨hsrc_ne, Convex.isPreconnected ?_⟩
    intro x (hx : 0 < x ⟨0, hpos⟩) y (hy : 0 < y ⟨0, hpos⟩) a b ha hb hab
    change 0 < a * x ⟨0, hpos⟩ + b * y ⟨0, hpos⟩
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hy
    · nlinarith [mul_pos ha' hx, mul_nonneg hb (le_of_lt hy)]
  obtain ⟨G, _, hG_src, _, hGg⟩ := hext g hg_mem hsrc_ne hsrc_conn
  have hG_cont : Continuous G := continuousOn_univ.mp (hG_src ▸ G.continuousOn)
  exact not_continuous_of_blowup (i := ⟨0, hpos⟩) (j := ⟨0, hpos⟩) G hG_cont fun t ht ↦ by
    have hmem : Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨0, hpos⟩ : Fin n) t ∈ g.source := by
      change 0 < (Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨0, hpos⟩ : Fin n) t) ⟨0, hpos⟩
      simpa using ht
    rw [hGg hmem]
    simp [g, realInvPartialHomeo]

private lemma not_hasGlobalExtensionProperty_biholomorphic (n : ℕ) (hn : 1 ≤ n) :
    ¬PaperLib.StructureGroupoid.HasGlobalExtensionProperty
      (contDiffGroupoid (1 : ℕ∞ω) 𝓘(ℂ, Fin n → ℂ)) := by
  intro hext
  have hpos : 0 < n := by omega
  let g := complexInvPartialHomeo hpos
  have hg_holo : DifferentiableOn ℂ g g.source := by
    rw [differentiableOn_pi]
    intro i
    by_cases hi : i = ⟨0, hpos⟩
    · subst hi
      have hfun : (fun z : Fin n → ℂ ↦ g z ⟨0, hpos⟩) = fun z ↦ (z ⟨0, hpos⟩)⁻¹ :=
        funext fun z ↦ by dsimp [g, complexInvPartialHomeo]; exact Function.update_self _ _ _
      rw [hfun]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
          (⟨0, hpos⟩ : Fin n)).differentiable.differentiableOn).inv
        fun z (hz : 0 < (z ⟨0, hpos⟩).re) h0 ↦ by
          simp only [ContinuousLinearMap.proj_apply] at h0; rw [h0] at hz; simp at hz
    · have hfun : (fun z : Fin n → ℂ ↦ g z i) = fun z ↦ z i :=
        funext fun z ↦ by dsimp [g, complexInvPartialHomeo]; exact Function.update_of_ne hi _ _
      rw [hfun]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin n ↦ ℂ) i).differentiable.differentiableOn
  have hg_mem : g ∈ contDiffGroupoid (1 : ℕ∞ω) 𝓘(ℂ, Fin n → ℂ) :=
    mem_contDiffGroupoid_complex_iff.mpr ⟨hg_holo, hg_holo⟩
  have hsrc_ne : g.source.Nonempty := ⟨fun _ ↦ 1, by change 0 < (1 : ℂ).re; norm_num⟩
  have hsrc_conn : IsConnected g.source := by
    refine ⟨hsrc_ne, Convex.isPreconnected ?_⟩
    intro z (hz : 0 < (z ⟨0, hpos⟩).re) w (hw : 0 < (w ⟨0, hpos⟩).re) a b ha hb hab
    change 0 < ((a • z + b • w) ⟨0, hpos⟩).re
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hw
    · nlinarith [mul_pos ha' hz, mul_nonneg hb (le_of_lt hw)]
  obtain ⟨G, _, hG_src, _, hGg⟩ := hext g hg_mem hsrc_ne hsrc_conn
  have hG_cont : Continuous G := continuousOn_univ.mp (hG_src ▸ G.continuousOn)
  have hG_real : Continuous (fun x : Fin n → ℝ ↦ fun i ↦ (G (fun k ↦ (x k : ℂ)) i).re) :=
    continuous_pi fun i ↦ Complex.continuous_re.comp
      (((continuous_apply i).comp hG_cont).comp
        (continuous_pi fun k ↦ Complex.continuous_ofReal.comp (continuous_apply k)))
  exact not_continuous_of_blowup (i := ⟨0, hpos⟩) (j := ⟨0, hpos⟩) _ hG_real fun t ht ↦ by
    have hmem :
        (fun k : Fin n ↦
          ((Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨0, hpos⟩ : Fin n) t k : ℝ) : ℂ)) ∈
        g.source := by
      change 0 < ((Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨0, hpos⟩ : Fin n) t ⟨0, hpos⟩ : ℝ) : ℂ).re
      simpa using ht
    rw [hGg hmem]
    simp [g, complexInvPartialHomeo]

private noncomputable def sympShearPartialHomeo {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e₀ : V) (ℓ : V →L[ℝ] ℝ) (s : ℝ) :
    OpenPartialHomeomorph (V × V) (V × V) where
  toFun p := (p.1 + (s * (ℓ p.2)⁻¹) • e₀, p.2)
  invFun p := (p.1 - (s * (ℓ p.2)⁻¹) • e₀, p.2)
  source := {p | 0 < ℓ p.2}
  target := {p | 0 < ℓ p.2}
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' _ _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv' _ _ := Prod.ext (sub_add_cancel _ _) rfl
  open_source := isOpen_lt continuous_const (ℓ.continuous.comp continuous_snd)
  open_target := isOpen_lt continuous_const (ℓ.continuous.comp continuous_snd)
  continuousOn_toFun :=
    (continuousOn_fst.add
      ((continuousOn_const.mul
        ((ℓ.continuous.comp continuous_snd).continuousOn.inv₀
          fun _ hp ↦ (hp : 0 < ℓ _).ne')).smul continuousOn_const)).prodMk
      continuousOn_snd
  continuousOn_invFun :=
    (continuousOn_fst.sub
      ((continuousOn_const.mul
        ((ℓ.continuous.comp continuous_snd).continuousOn.inv₀
          fun _ hp ↦ (hp : 0 < ℓ _).ne')).smul continuousOn_const)).prodMk
      continuousOn_snd

private lemma sympShear_contDiffOn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e₀ : V) (ℓ : V →L[ℝ] ℝ) (s : ℝ) :
    ContDiffOn ℝ 1 (fun p : V × V ↦ (p.1 + (s * (ℓ p.2)⁻¹) • e₀, p.2)) {p | 0 < ℓ p.2} :=
  ((ContinuousLinearMap.fst ℝ V V).contDiff.contDiffOn.add
    ((contDiffOn_const.mul
      (((ℓ.comp (ContinuousLinearMap.snd ℝ V V)).contDiff.contDiffOn).inv
        fun _ hp ↦ (hp : 0 < ℓ _).ne')).smul contDiffOn_const)).prodMk
    (ContinuousLinearMap.snd ℝ V V).contDiff.contDiffOn

private lemma sympShear_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e₀ : V) (ℓ : V →L[ℝ] ℝ) (s : ℝ) (p : V × V) (hp : 0 < ℓ p.2) :
    HasFDerivAt (fun x : V × V ↦ (x.1 + (s * (ℓ x.2)⁻¹) • e₀, x.2))
      (ContinuousLinearMap.id ℝ (V × V) +
        (-s * (ℓ p.2 ^ 2)⁻¹) •
          ((ℓ.comp (ContinuousLinearMap.snd ℝ V V)).smulRight (e₀, (0 : V)))) p := by
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(ℓ p.2 ^ 2)⁻¹) (ℓ p.2) := hasDerivAt_inv hp.ne'
  have h1 : HasFDerivAt (fun x : V × V ↦ x.1 + (s * (ℓ x.2)⁻¹) • e₀)
      (ContinuousLinearMap.fst ℝ V V +
        ((-s * (ℓ p.2 ^ 2)⁻¹) • (ℓ.comp (ContinuousLinearMap.snd ℝ V V))).smulRight e₀) p := by
    have hcoeff : HasFDerivAt (fun x : V × V ↦ s * (ℓ x.2)⁻¹)
        ((-s * (ℓ p.2 ^ 2)⁻¹) • (ℓ.comp (ContinuousLinearMap.snd ℝ V V))) p := by
      refine ((hinv.const_mul s).comp_hasFDerivAt p
        (ℓ.comp (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt).congr_fderiv ?_
      ext v <;> simp [smul_eq_mul]
    exact (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.add (hcoeff.smul_const e₀)
  refine (h1.prodMk (ContinuousLinearMap.snd ℝ V V).hasFDerivAt).congr_fderiv ?_
  ext u <;> simp [smul_smul]

private lemma sympShear_preserves_stdSymplecticForm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e₀ : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ∀ r : V, ℓ r = ⟪e₀, r⟫_ℝ)
    (c : ℝ) (u v : V × V) :
    let L : (V × V) →L[ℝ] (V × V) :=
      ContinuousLinearMap.id ℝ (V × V) +
        c • ((ℓ.comp (ContinuousLinearMap.snd ℝ V V)).smulRight (e₀, (0 : V)))
    TauCeti.stdSymplecticForm (L u) (L v) = TauCeti.stdSymplecticForm u v := by
  intro L
  rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply]
  have hL1 : ∀ w : V × V, (L w).1 = w.1 + (c * ⟪e₀, w.2⟫_ℝ) • e₀ := fun w ↦ by
    simp [L, hℓ w.2, smul_smul]
  have hL2 : ∀ w : V × V, (L w).2 = w.2 := fun w ↦ by simp [L]
  rw [hL1 u, hL1 v, hL2 u, hL2 v, inner_add_left, inner_smul_left, inner_add_right,
    inner_smul_right, real_inner_comm v.2 e₀, real_inner_comm u.2 e₀]
  simp only [RCLike.conj_to_real]
  ring

/-- For every nontrivial real inner product space `V`, the `C^1` symplectomorphism pseudogroup of
`(V × V, TauCeti.stdSymplecticForm)` fails the global extension property. -/
theorem symplectomorphismGroupoid_std_not_hasGlobalExtensionProperty
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] :
    ¬PaperLib.StructureGroupoid.HasGlobalExtensionProperty
      (symplectomorphismGroupoid (TauCeti.stdSymplecticForm (V := V))) := by
  intro hext
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let e₀ : V := ‖v₀‖⁻¹ • v₀
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let ℓ : V →L[ℝ] ℝ := (innerₗ V e₀).mkContinuous ‖e₀‖ fun r ↦ by
    simpa [innerₗ_apply_apply] using abs_real_inner_le_norm e₀ r
  have hℓ : ∀ r : V, ℓ r = ⟪e₀, r⟫_ℝ := fun r ↦ by simp [ℓ]
  let g := sympShearPartialHomeo e₀ ℓ 1
  have hg_mem : g ∈ symplectomorphismGroupoid (TauCeti.stdSymplecticForm (V := V)) := by
    rw [mem_symplectomorphismGroupoid_iff]
    refine ⟨sympShear_contDiffOn e₀ ℓ 1, ?_, fun x hx a b ↦ ?_, fun y hy a b ↦ ?_⟩
    · have hinv : (g.symm : V × V → V × V) =
          fun p : V × V ↦ (p.1 + ((-1 : ℝ) * (ℓ p.2)⁻¹) • e₀, p.2) := by
        ext p <;> simp [g, sympShearPartialHomeo, sub_eq_add_neg]
      rw [hinv]
      exact sympShear_contDiffOn e₀ ℓ (-1)
    · change TauCeti.stdSymplecticForm
        (fderiv ℝ (fun p : V × V ↦ (p.1 + (1 * (ℓ p.2)⁻¹) • e₀, p.2)) x a)
        (fderiv ℝ (fun p : V × V ↦ (p.1 + (1 * (ℓ p.2)⁻¹) • e₀, p.2)) x b) = _
      rw [(sympShear_hasFDerivAt e₀ ℓ 1 x hx).fderiv]
      exact sympShear_preserves_stdSymplecticForm e₀ ℓ hℓ _ a b
    · have hinv : (g.symm : V × V → V × V) =
          fun p : V × V ↦ (p.1 + ((-1 : ℝ) * (ℓ p.2)⁻¹) • e₀, p.2) := by
        ext p <;> simp [g, sympShearPartialHomeo, sub_eq_add_neg]
      rw [hinv, (sympShear_hasFDerivAt e₀ ℓ (-1) y hy).fderiv]
      exact sympShear_preserves_stdSymplecticForm e₀ ℓ hℓ _ a b
  have hsrc_ne : g.source.Nonempty := ⟨(0, e₀), by change 0 < ℓ e₀; rw [hℓ, he₀_inner]; norm_num⟩
  have hsrc_conn : IsConnected g.source := by
    refine ⟨hsrc_ne, Convex.isPreconnected ?_⟩
    intro x (hx : 0 < ℓ x.2) y (hy : 0 < ℓ y.2) a b ha hb hab
    change 0 < ℓ (a • x + b • y).2
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hy
    · nlinarith [mul_pos ha' hx, mul_nonneg hb (le_of_lt hy)]
  obtain ⟨G, _, hG_src, _, hGg⟩ := hext g hg_mem hsrc_ne hsrc_conn
  have hG_cont : Continuous G := continuousOn_univ.mp (hG_src ▸ G.continuousOn)
  have hlim : Tendsto (fun k : ℕ ↦ ((0 : V), ((k : ℝ) + 1)⁻¹ • e₀)) atTop (nhds (0, 0)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hinv.smul_const e₀
  have hGlim : Tendsto (fun k : ℕ ↦ ℓ (G (0, ((k : ℝ) + 1)⁻¹ • e₀)).1) atTop
      (nhds (ℓ (G (0, 0)).1)) :=
    ((ℓ.continuous.comp continuous_fst).comp hG_cont).tendsto (0, 0) |>.comp hlim
  have hGeq : (fun k : ℕ ↦ ℓ (G (0, ((k : ℝ) + 1)⁻¹ • e₀)).1) = fun k : ℕ ↦ (k : ℝ) + 1 := by
    ext k
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hmem : ((0 : V), ((k : ℝ) + 1)⁻¹ • e₀) ∈ g.source := by
      change 0 < ℓ (((k : ℝ) + 1)⁻¹ • e₀)
      rw [hℓ, inner_smul_right, he₀_inner, mul_one]
      exact hk_pos
    rw [hGg hmem]
    change ℓ (0 + (1 * (ℓ (((k : ℝ) + 1)⁻¹ • e₀))⁻¹) • e₀) = (k : ℝ) + 1
    rw [hℓ, hℓ, inner_smul_right, he₀_inner, mul_one, one_mul, inv_inv, zero_add,
      inner_smul_right, he₀_inner, mul_one]
  rw [hGeq] at hGlim
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : ∀ᶠ k : ℕ in atTop, (k : ℝ) + 1 < ℓ (G (0, 0)).1 + 1 :=
    hGlim.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ k : ℕ in atTop, ℓ (G (0, 0)).1 + 1 ≤ (k : ℝ) + 1 :=
    htop.eventually (Ici_mem_atTop _)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  linarith

/-- Failure of the global extension property for the four classical geometric pseudogroups
(Goldman, Ch. 5):
1. `C^r` local diffeomorphisms of `ℝⁿ` (`n ≥ 1`, all `r : ℕ∞ω`),
2. local biholomorphisms of `ℂⁿ` (`n ≥ 1`),
3. volume-preserving `C¹` local diffeomorphisms of `ℝⁿ` (`n ≥ 2`),
4. `C¹` local symplectomorphisms of `(ℝ^m × ℝ^m, TauCeti.stdSymplecticForm)` (`m ≥ 1`). -/
theorem structureGroupoids_not_hasGlobalExtensionProperty :
    (∀ n : ℕ, 1 ≤ n → ∀ r : ℕ∞ω,
      ¬PaperLib.StructureGroupoid.HasGlobalExtensionProperty
        (contDiffGroupoid r 𝓘(ℝ, Fin n → ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ¬PaperLib.StructureGroupoid.HasGlobalExtensionProperty
        (contDiffGroupoid (1 : ℕ∞ω) 𝓘(ℂ, Fin n → ℂ))) ∧
    (∀ n : ℕ, 2 ≤ n →
      ¬PaperLib.StructureGroupoid.HasGlobalExtensionProperty (volumePreservingGroupoid n)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ¬PaperLib.StructureGroupoid.HasGlobalExtensionProperty
        (symplectomorphismGroupoid
          (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin m))))) := by
  refine ⟨not_hasGlobalExtensionProperty_diff, not_hasGlobalExtensionProperty_biholomorphic, ?_, ?_⟩
  · intro n hn hext
    have hg_mem : shearPartialHomeo hn 1 ∈ volumePreservingGroupoid n := by
      rw [mem_volumePreservingGroupoid_iff]
      refine ⟨shear_contDiffOn hn 1, ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [shearPartialHomeo_symm_eq hn]; exact shear_contDiffOn hn (-1)
      · change LinearMap.det (fderiv ℝ (fun y : Fin n → ℝ ↦
            Function.update y ⟨0, by omega⟩
              (y ⟨0, by omega⟩ + 1 * (y ⟨1, by omega⟩)⁻¹)) x).toLinearMap = 1
        rw [(shear_hasFDerivAt hn 1 x hx).fderiv]
        exact shear_det_eq_one hn _
      · rw [shearPartialHomeo_symm_eq hn, (shear_hasFDerivAt hn (-1) y hy).fderiv]
        exact shear_det_eq_one hn _
    obtain ⟨hsrc_ne, hsrc_conn⟩ := shearPartialHomeo_source_connected hn
    obtain ⟨G, _, hG_src, _, hGg⟩ := hext _ hg_mem hsrc_ne hsrc_conn
    exact shearPartialHomeo_no_global_ext hn G hG_src hGg
  · intro m hm
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact symplectomorphismGroupoid_std_not_hasGlobalExtensionProperty (EuclideanSpace ℝ (Fin m))

/-- Failure of quasianalyticity (unique continuation) for smooth local diffeomorphisms of `ℝⁿ`
(`n ≥ 1`): the global smooth diffeomorphism `x ↦ update x 0 (x 0 + smoothTransition (x 0))` agrees
with the identity on the nonempty open half-space `{x | x 0 < 0}` without being globally equal to
the identity. -/
theorem not_isQuasianalytic_contDiffGroupoid (n : ℕ) (hn : 1 ≤ n) :
    ¬PaperLib.StructureGroupoid.IsQuasianalytic
      (contDiffGroupoid (∞ : ℕ∞ω) 𝓘(ℝ, Fin n → ℝ)) := by
  intro hqa
  have hpos : 0 < n := by omega
  let φ : ℝ → ℝ := fun t ↦ t + Real.smoothTransition t
  have hφ_cd : ContDiff ℝ (∞ : ℕ∞ω) φ := contDiff_id.add Real.smoothTransition.contDiff
  have hφ_strict : StrictMono φ := fun a b hab ↦
    add_lt_add_of_lt_of_le hab (Real.smoothTransition.monotone hab.le)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hlow : φ (y - 1) ≤ y := by
      dsimp [φ]; linarith [Real.smoothTransition.le_one (y - 1)]
    have hhigh : y ≤ φ y := by
      dsimp [φ]; linarith [Real.smoothTransition.nonneg y]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y)
      hφ_cd.continuous.continuousOn ⟨hlow, hhigh⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (hφ_strict.orderIsoOfSurjective φ hφ_surj).toHomeomorph
  have hφ_deriv_pos : ∀ t : ℝ, 0 < deriv φ t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    have hst_cd : ContDiff ℝ (∞ : ℕ∞ω) Real.smoothTransition := Real.smoothTransition.contDiff
    have hd2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      (hst_cd.differentiable (by decide) t).hasDerivAt
    have hnn : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
    have hd : HasDerivAt φ (1 + deriv Real.smoothTransition t) t := hd1.add hd2
    rw [hd.deriv]
    linarith
  have he_symm_cd : ContDiff ℝ (∞ : ℕ∞ω) e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := e.symm y
    have hfx : φ x = y := e.apply_symm_apply y
    let f' : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv φ x) (hφ_deriv_pos x).ne')
    have hf' : HasFDerivAt φ (f' : ℝ →L[ℝ] ℝ) x := by
      have hd : HasDerivAt φ (deriv φ x) x := (hφ_cd.differentiable (by decide) x).hasDerivAt
      convert hd.hasFDerivAt using 1
      ext
      simp [f']
    have hcdx : ContDiffAt ℝ (∞ : ℕ∞ω) φ x := hφ_cd.contDiffAt
    have hloc : ContDiffAt ℝ (∞ : ℕ∞ω) (hcdx.localInverse hf' (by simp)) y := by
      simpa only [hfx] using hcdx.to_localInverse hf' (by simp)
    have hsf := hcdx.hasStrictFDerivAt hf' (by simp)
    refine hloc.congr_of_eventuallyEq ?_
    have hmem : y ∈ (hsf.toOpenPartialHomeomorph φ).target := by
      rw [← hfx]
      exact (hsf.toOpenPartialHomeomorph φ).map_source (hsf.mem_toOpenPartialHomeomorph_source)
    filter_upwards [(hsf.toOpenPartialHomeomorph φ).open_target.mem_nhds hmem] with z hz
    have h1 : φ (e.symm z) = z := e.apply_symm_apply z
    have h2 : φ (hcdx.localInverse hf' (by simp) z) = z :=
      (hsf.toOpenPartialHomeomorph φ).right_inv hz
    exact hφ_strict.injective (h1.trans h2.symm)
  let G : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) :=
    { toFun := fun x ↦ Function.update x ⟨0, hpos⟩ (e (x ⟨0, hpos⟩))
      invFun := fun x ↦ Function.update x ⟨0, hpos⟩ (e.symm (x ⟨0, hpos⟩))
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ ↦ mem_univ _
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun x _ ↦ by ext i; by_cases hi : i = ⟨0, hpos⟩ <;> simp [hi]
      right_inv' := fun x _ ↦ by ext i; by_cases hi : i = ⟨0, hpos⟩ <;> simp [hi]
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_pi]
        intro i
        by_cases hi : i = ⟨0, hpos⟩
        · subst hi
          have hfun : (fun x : Fin n → ℝ ↦
              Function.update x ⟨0, hpos⟩ (e (x ⟨0, hpos⟩)) ⟨0, hpos⟩) =
              fun x ↦ e (x ⟨0, hpos⟩) := funext fun x ↦ Function.update_self _ _ _
          rw [hfun]
          exact (e.continuous.comp (continuous_apply (⟨0, hpos⟩ : Fin n))).continuousOn
        · have hfun : (fun x : Fin n → ℝ ↦ Function.update x ⟨0, hpos⟩ (e (x ⟨0, hpos⟩)) i) =
              fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
          rw [hfun]
          exact (continuous_apply i).continuousOn
      continuousOn_invFun := by
        rw [continuousOn_pi]
        intro i
        by_cases hi : i = ⟨0, hpos⟩
        · subst hi
          have hfun : (fun x : Fin n → ℝ ↦
              Function.update x ⟨0, hpos⟩ (e.symm (x ⟨0, hpos⟩)) ⟨0, hpos⟩) =
              fun x ↦ e.symm (x ⟨0, hpos⟩) := funext fun x ↦ Function.update_self _ _ _
          rw [hfun]
          exact (e.symm.continuous.comp (continuous_apply (⟨0, hpos⟩ : Fin n))).continuousOn
        · have hfun : (fun x : Fin n → ℝ ↦ Function.update x ⟨0, hpos⟩ (e.symm (x ⟨0, hpos⟩)) i) =
              fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
          rw [hfun]
          exact (continuous_apply i).continuousOn }
  have hG_mem : G ∈ contDiffGroupoid (∞ : ℕ∞ω) 𝓘(ℝ, Fin n → ℝ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ]
    refine ⟨?_, ?_⟩
    · rw [contDiffOn_pi]
      intro i
      by_cases hi : i = ⟨0, hpos⟩
      · subst hi
        have hfun : (fun x : Fin n → ℝ ↦ G x ⟨0, hpos⟩) = fun x ↦ φ (x ⟨0, hpos⟩) :=
          funext fun x ↦ by simp [G, e]
        rw [hfun]
        exact (hφ_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨0, hpos⟩ : Fin n)).contDiff).contDiffOn
      · have hfun : (fun x : Fin n → ℝ ↦ G x i) = fun x ↦ x i :=
          funext fun x ↦ Function.update_of_ne hi _ _
        rw [hfun]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
    · rw [contDiffOn_pi]
      intro i
      by_cases hi : i = ⟨0, hpos⟩
      · subst hi
        have hfun : (fun x : Fin n → ℝ ↦ G.symm x ⟨0, hpos⟩) = fun x ↦ e.symm (x ⟨0, hpos⟩) :=
          funext fun x ↦ by simp [G]
        rw [hfun]
        exact (he_symm_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨0, hpos⟩ : Fin n)).contDiff).contDiffOn
      · have hfun : (fun x : Fin n → ℝ ↦ G.symm x i) = fun x ↦ x i :=
          funext fun x ↦ Function.update_of_ne hi _ _
        rw [hfun]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
  have heq_univ := hqa G hG_mem (OpenPartialHomeomorph.refl _)
    (contDiffGroupoid (∞ : ℕ∞ω) 𝓘(ℝ, Fin n → ℝ)).id_mem
    Set.univ {x : Fin n → ℝ | x ⟨0, hpos⟩ < 0} isOpen_univ isConnected_univ (by simp [G])
    (isOpen_lt (continuous_apply (⟨0, hpos⟩ : Fin n)) continuous_const)
    ⟨fun _ ↦ -1, by change (-1 : ℝ) < 0; norm_num⟩ (subset_univ _)
    (fun x (hx : x ⟨0, hpos⟩ < 0) ↦ by
      ext i
      by_cases hi : i = ⟨0, hpos⟩
      · subst hi
        change x ⟨0, hpos⟩ + Real.smoothTransition (x ⟨0, hpos⟩) = x ⟨0, hpos⟩
        rw [Real.smoothTransition.zero_of_nonpos hx.le, add_zero]
      · simp [G, Function.update_of_ne hi])
  have h1 := congrFun (heq_univ (mem_univ (fun _ ↦ (1 : ℝ)))) ⟨0, hpos⟩
  change (1 : ℝ) + Real.smoothTransition 1 = 1 at h1
  rw [Real.smoothTransition.one] at h1
  norm_num at h1

end MainTheorems

end PaperLib.Manifold
