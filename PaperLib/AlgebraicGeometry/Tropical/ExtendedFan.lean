module

public import PaperLib.AlgebraicGeometry.Tropical.ConeOrbit
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine
public import TauCeti.Geometry.Toric.Analytic.Fan.Comparison.TorusAction

import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Kajiwara–Payne Extended Tropical Toric Varieties, Orbit Stratification, and Compactness

Building on `PaperLib.AlgebraicGeometry.Tropical.ConeOrbit`, this module glues affine extended
tropical charts along finite toric fans and establishes their topological, orbit-theoretic, and
complex-analytic comparison properties:

1. **Gluing, separation, and functoriality (`TauCeti.Toric.Fan.ExtendedTrop`)**: the quotient
   space `Φ.ExtendedTrop` glued from `{AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)}`, open
   chart embeddings `Φ.chartι σ`, pairwise overlap formula, Hausdorffness via cone separation
   (`TauCeti.Toric.Fan.dualSemigroup_inf_eq_sup`), second countability, local compactness,
   continuous `V`-action, and covariant fan functoriality `TauCeti.Toric.FanHom.extendedTropMap`.
2. **Global orbit stratification and closure order (`TauCeti.Toric.Fan.tropOrbit`)**: nonemptiness,
   pairwise disjointness, and partition of `Φ.ExtendedTrop` by `{Φ.tropOrbit σ}_{σ : Φ.cones}`,
   homeomorphisms `(V ⧸ Submodule.span ℝ (σ.1 : Set V)) ≃ₜ Φ.tropOrbit σ`, closure order
   `Φ.tropOrbit τ ⊆ closure (Φ.tropOrbit σ) ↔ σ ≤ τ`, and open dense torus embedding `Φ.torusι`
   when `Nonempty Φ.cones`.
3. **Tropical completeness–compactness theorem and rank-one witnesses**: `CompactSpace
   Φ.ExtendedTrop ↔ Φ.cones = ∅ ∨ Φ.IsComplete` (and `CompactSpace Φ.ExtendedTrop ↔ Φ.IsComplete`
   for nonempty fans), verified on `affineRayFan` (`¬ CompactSpace affineRayFan.ExtendedTrop`) and
   `projectiveLineFan` (`CompactSpace projectiveLineFan.ExtendedTrop`).
4. **Complex-analytic logarithm map (`TauCeti.Toric.Fan.complexLogMap`)**: componentwise negative
   logarithms `TauCeti.Toric.affineComplexLogMap` on `AffineSemigroupComplexPoint S` glue to a
   continuous, surjective, proper, closed, torus-equivariant map
   `Φ.complexLogMap : Φ.AlgebraicComplexPoint → Φ.ExtendedTrop`.

## Main declarations

- `TauCeti.Toric.Fan.ExtendedTrop`, `TauCeti.Toric.Fan.chartι`,
  `TauCeti.Toric.Fan.isOpenEmbedding_chartι`, `TauCeti.Toric.Fan.range_chartι_inter_range_chartι`,
  `TauCeti.Toric.Fan.instT2SpaceExtendedTrop`,
  `TauCeti.Toric.Fan.instSecondCountableTopologyExtendedTrop`,
  `TauCeti.Toric.Fan.instLocallyCompactSpaceExtendedTrop`,
  `TauCeti.Toric.FanHom.extendedTropMap`: glued extended toric variety, separation, and
  functoriality.
- `TauCeti.Toric.Fan.tropOrbit`, `TauCeti.Toric.Fan.tropBasepoint`,
  `TauCeti.Toric.Fan.existsUnique_mem_tropOrbit`, `TauCeti.Toric.Fan.tropOrbitHomeomorph`,
  `TauCeti.Toric.Fan.tropOrbit_subset_closure_iff`, `TauCeti.Toric.Fan.closure_tropOrbit`,
  `TauCeti.Toric.Fan.torusι`, `TauCeti.Toric.Fan.isOpenEmbedding_torusι`,
  `TauCeti.Toric.Fan.denseRange_torusι`: global tropical cone strata and dense torus.
- `TauCeti.Toric.Fan.compactSpace_extendedTrop_iff`,
  `TauCeti.Toric.Fan.compactSpace_extendedTrop_iff_isComplete`,
  `TauCeti.Toric.not_compactSpace_extendedTrop_affineRayFan`,
  `TauCeti.Toric.compactSpace_extendedTrop_projectiveLineFan`,
  `TauCeti.Toric.nontrivial_extendedTrop_projectiveLineFan`: tropical completeness–compactness
  criterion and rank-one witnesses.
- `TauCeti.Toric.affineComplexLogMap`, `TauCeti.Toric.complexTorusLog`,
  `TauCeti.Toric.Fan.complexLogMap`, `TauCeti.Toric.Fan.continuous_complexLogMap`,
  `TauCeti.Toric.Fan.surjective_complexLogMap`, `TauCeti.Toric.Fan.isProperMap_complexLogMap`,
  `TauCeti.Toric.Fan.isClosedMap_complexLogMap`, `TauCeti.Toric.Fan.complexLogMap_smul`:
  complex-analytic logarithm map.
-/

@[expose] public section

open Filter Multiplicative Set Topology
open scoped NNReal

namespace TauCeti.Toric

namespace Fan

section Gluing

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable (Φ : Fan i)

/-- Disjoint union `Σ σ : Φ.cones, Trop(S_σ)` of affine extended tropical charts of a fan `Φ`. -/
abbrev ChartSigma : Type _ :=
  Σ σ : Φ.cones, AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)

/-- Overlap gluing relation on `Φ.ChartSigma`: `(σ, x) ~ (τ, y)` iff they come from a common point
of `Trop(S_{σ ⊓ τ})` along the two face inclusions. -/
def chartRel (p q : Φ.ChartSigma) : Prop :=
  ∃ z : AffineExtendedTrop (dualSemigroup Φ.lattice (p.1.1 ⊓ q.1.1)),
    faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_left p.1.2 q.1.2) z = p.2 ∧
      faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_right p.1.2 q.1.2) z = q.2

/-- Explicit existential characterization of the gluing equivalence relation `Fan.chartRel`. -/
@[grind =] theorem chartRel_iff (σ τ : Φ.cones)
    (x : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1))
    (y : AffineExtendedTrop (dualSemigroup Φ.lattice τ.1)) :
    Φ.chartRel ⟨σ, x⟩ ⟨τ, y⟩ ↔
      ∃ z : AffineExtendedTrop (dualSemigroup Φ.lattice (σ.1 ⊓ τ.1)),
        faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) z = x ∧
          faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) z = y := Iff.rfl

/-- `Fan.chartRel` is an equivalence relation on `Φ.ChartSigma`. -/
theorem equivalence_chartRel : Equivalence Φ.chartRel where
  refl := fun ⟨σ, x⟩ ↦ by
    rw [chartRel_iff]
    let inc : dualSemigroup Φ.lattice (σ.1 ⊓ σ.1) →+ dualSemigroup Φ.lattice σ.1 :=
      AddSubmonoid.inclusion (dualSemigroup_anti Φ.lattice (inf_idem σ.1).ge)
    refine ⟨AffineExtendedTrop.comap inc x, ?_, ?_⟩ <;>
      exact AffineExtendedTrop.ext fun m ↦ by change x ⟨m.1, m.2⟩ = x m; rfl
  symm := fun {p q} h ↦ by
    rcases p with ⟨σ, x⟩; rcases q with ⟨τ, y⟩
    obtain ⟨z, hx, hy⟩ := (Φ.chartRel_iff σ τ x y).mp h
    rw [chartRel_iff]
    let inc : dualSemigroup Φ.lattice (τ.1 ⊓ σ.1) →+ dualSemigroup Φ.lattice (σ.1 ⊓ τ.1) :=
      AddSubmonoid.inclusion (dualSemigroup_anti Φ.lattice (inf_comm σ.1 τ.1).le)
    refine ⟨AffineExtendedTrop.comap inc z, ?_, ?_⟩
    · rw [← hy]; exact AffineExtendedTrop.ext fun _ ↦ rfl
    · rw [← hx]; exact AffineExtendedTrop.ext fun _ ↦ rfl
  trans := fun {p q r} h₁ h₂ ↦ by
    rcases p with ⟨σ, x⟩; rcases q with ⟨τ, y⟩; rcases r with ⟨ρ, w⟩
    obtain ⟨z₁, hx, hy₁⟩ := (Φ.chartRel_iff σ τ x y).mp h₁
    obtain ⟨z₂, hy₂, hw⟩ := (Φ.chartRel_iff τ ρ y w).mp h₂
    rw [chartRel_iff]
    have hy_mem₁ : y ∈ Set.range (faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2)) :=
      ⟨z₁, hy₁⟩
    have hy_mem₂ : y ∈ Set.range (faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_left τ.2 ρ.2)) :=
      ⟨z₂, hy₂⟩
    have hη_τ : (σ.1 ⊓ τ.1 ⊓ ρ.1).IsFaceOf τ.1 := by
      have heq : (σ.1 ⊓ τ.1) ⊓ (τ.1 ⊓ ρ.1) = σ.1 ⊓ τ.1 ⊓ ρ.1 := by ac_rfl
      exact heq ▸ (Φ.inf_isFaceOf_right σ.2 τ.2).inf_left (Φ.inf_isFaceOf_left τ.2 ρ.2)
    have hη_mem : y ∈ Set.range (faceExtendedTropMap Φ.lattice hη_τ) := by
      obtain ⟨m₁, hm₁, hcut₁⟩ :=
        (Φ.isToricCone τ.2).rational.exists_mem_dualSemigroup_inf_ker_eq Φ.lattice
          (Φ.inf_isFaceOf_right σ.2 τ.2)
      obtain ⟨m₂, hm₂, hcut₂⟩ :=
        (Φ.isToricCone τ.2).rational.exists_mem_dualSemigroup_inf_ker_eq Φ.lattice
          (Φ.inf_isFaceOf_left τ.2 ρ.2)
      have hcut12 : τ.1 ⊓ PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter
          (m₁ + m₂))) = σ.1 ⊓ τ.1 ⊓ ρ.1 := by
        rw [map_add, PointedCone.inf_ker_add ((mem_dualSemigroup Φ.lattice m₁).mp hm₁)
          ((mem_dualSemigroup Φ.lattice m₂).mp hm₂), hcut₁, hcut₂]; ac_rfl
      rw [(isOpenEmbedding_faceExtendedTropMap_of_inf_ker_eq Φ.lattice (Φ.isToricCone τ.2).fg
        _ ⟨m₁, hm₁⟩ hcut₁).2] at hy_mem₁
      rw [(isOpenEmbedding_faceExtendedTropMap_of_inf_ker_eq Φ.lattice (Φ.isToricCone τ.2).fg
        _ ⟨m₂, hm₂⟩ hcut₂).2] at hy_mem₂
      have hy12 : y ⟨m₁ + m₂, (dualSemigroup Φ.lattice τ.1).add_mem hm₁ hm₂⟩ ≠ ⊤ := by
        change y (⟨m₁, hm₁⟩ + ⟨m₂, hm₂⟩) ≠ ⊤
        rw [map_add, WithTop.add_ne_top]; exact ⟨hy_mem₁, hy_mem₂⟩
      exact (isOpenEmbedding_faceExtendedTropMap_of_inf_ker_eq Φ.lattice
        (Φ.isToricCone τ.2).fg hη_τ ⟨m₁ + m₂, (dualSemigroup Φ.lattice τ.1).add_mem hm₁ hm₂⟩
        hcut12).2.symm ▸ hy12
    obtain ⟨zη, hzη⟩ := hη_mem
    have hη_στ : (σ.1 ⊓ τ.1 ⊓ ρ.1).IsFaceOf (σ.1 ⊓ τ.1) :=
      (PointedCone.IsFaceOf.isFaceOf_iff_le hη_τ (Φ.inf_isFaceOf_right σ.2 τ.2)).mpr inf_le_left
    have hη_τρ : (σ.1 ⊓ τ.1 ⊓ ρ.1).IsFaceOf (τ.1 ⊓ ρ.1) :=
      (PointedCone.IsFaceOf.isFaceOf_iff_le hη_τ (Φ.inf_isFaceOf_left τ.2 ρ.2)).mpr
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    have hz₁_eq : faceExtendedTropMap Φ.lattice hη_στ zη = z₁ :=
      ((Φ.isToricCone τ.2).rational.isOpenEmbedding_faceExtendedTropMap Φ.lattice
        (Φ.inf_isFaceOf_right σ.2 τ.2)).injective <| by
        rw [← ContinuousMap.comp_apply, faceExtendedTropMap_comp, hzη, ← hy₁]
    have hz₂_eq : faceExtendedTropMap Φ.lattice hη_τρ zη = z₂ :=
      ((Φ.isToricCone τ.2).rational.isOpenEmbedding_faceExtendedTropMap Φ.lattice
        (Φ.inf_isFaceOf_left τ.2 ρ.2)).injective <| by
        rw [← ContinuousMap.comp_apply, faceExtendedTropMap_comp, hzη, ← hy₂]
    have hη_σρ : (σ.1 ⊓ τ.1 ⊓ ρ.1).IsFaceOf (σ.1 ⊓ ρ.1) :=
      (PointedCone.IsFaceOf.isFaceOf_iff_le (hη_στ.trans (Φ.inf_isFaceOf_left σ.2 τ.2))
        (Φ.inf_isFaceOf_left σ.2 ρ.2)).mpr (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    refine ⟨faceExtendedTropMap Φ.lattice hη_σρ zη, ?_, ?_⟩
    · rw [← ContinuousMap.comp_apply, faceExtendedTropMap_comp, ← hx, ← hz₁_eq,
        ← ContinuousMap.comp_apply, faceExtendedTropMap_comp]
    · rw [← ContinuousMap.comp_apply, faceExtendedTropMap_comp, ← hw, ← hz₂_eq,
        ← ContinuousMap.comp_apply, faceExtendedTropMap_comp]

/-- Setoid on `Φ.ChartSigma` defined by `Fan.chartRel`. -/
def chartSetoid : Setoid Φ.ChartSigma := ⟨Φ.chartRel, Φ.equivalence_chartRel⟩

/-- The Kajiwara–Payne extended tropical toric variety `N(Φ)` of a finite toric fan `Φ`. -/
def ExtendedTrop : Type _ := Quotient Φ.chartSetoid

/-- Quotient topology on `Φ.ExtendedTrop` glued from the affine charts `Trop(S_σ)`. -/
noncomputable instance instTopologicalSpaceExtendedTrop : TopologicalSpace Φ.ExtendedTrop :=
  instTopologicalSpaceQuotient

/-- Canonical chart map `ι_σ : C(Trop(S_σ), N(Φ))` for a cone `σ : Φ.cones`. -/
noncomputable def chartι (σ : Φ.cones) :
    C(AffineExtendedTrop (dualSemigroup Φ.lattice σ.1), Φ.ExtendedTrop) where
  toFun x := Quotient.mk Φ.chartSetoid ⟨σ, x⟩
  continuous_toFun := continuous_quotient_mk'.comp continuous_sigmaMk

/-- Definitional unfolding of `Fan.chartι`. -/
theorem chartι_def (σ : Φ.cones) (x : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)) :
    Φ.chartι σ x = Quotient.mk Φ.chartSetoid ⟨σ, x⟩ := rfl

/-- Every point of `Φ.ExtendedTrop` lies in the image of some affine chart `Φ.chartι σ`. -/
theorem exists_chartι_eq (p : Φ.ExtendedTrop) :
    ∃ (σ : Φ.cones) (x : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)), Φ.chartι σ x = p :=
  Quotient.inductionOn p fun ⟨σ, x⟩ ↦ ⟨σ, x, rfl⟩

/-- `Φ.ExtendedTrop` is empty if and only if the cone set `Φ.cones` is empty. -/
@[simp] theorem isEmpty_extendedTrop_iff : IsEmpty Φ.ExtendedTrop ↔ IsEmpty Φ.cones :=
  ⟨fun h ↦ ⟨fun σ ↦ h.false (Φ.chartι σ 0)⟩,
   fun h ↦ ⟨fun p ↦ by obtain ⟨σ, _, _⟩ := Φ.exists_chartι_eq p; exact h.false σ⟩⟩

/-- Equality of chart images `Φ.chartι σ x = Φ.chartι τ y` characterized by overlap lift to
`Trop(S_{σ ⊓ τ})`. -/
@[grind =] theorem chartι_eq_chartι_iff {σ τ : Φ.cones}
    (x : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1))
    (y : AffineExtendedTrop (dualSemigroup Φ.lattice τ.1)) :
    Φ.chartι σ x = Φ.chartι τ y ↔
      ∃ z : AffineExtendedTrop (dualSemigroup Φ.lattice (σ.1 ⊓ τ.1)),
        faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) z = x ∧
          faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) z = y :=
  Quotient.eq

/-- Compatibility of `Φ.chartι` with face localization maps `faceExtendedTropMap`. -/
@[simp, grind =] theorem chartι_faceExtendedTropMap {τ σ : Φ.cones} (h : τ.1.IsFaceOf σ.1)
    (x : AffineExtendedTrop (dualSemigroup Φ.lattice τ.1)) :
    Φ.chartι σ (faceExtendedTropMap Φ.lattice h x) = Φ.chartι τ x := by
  rw [chartι_eq_chartι_iff]
  let inc : dualSemigroup Φ.lattice (σ.1 ⊓ τ.1) →+ dualSemigroup Φ.lattice τ.1 :=
    AddSubmonoid.inclusion (dualSemigroup_anti Φ.lattice (inf_eq_right.mpr h.le).ge)
  refine ⟨AffineExtendedTrop.comap inc x, ?_, ?_⟩
  · exact AffineExtendedTrop.ext fun m ↦ by change x ⟨m.1, _⟩ = x ⟨m.1, _⟩; rfl
  · exact AffineExtendedTrop.ext fun m ↦ by change x ⟨m.1, m.2⟩ = x m; rfl

/-- Each affine chart map `Φ.chartι σ` is injective. -/
theorem injective_chartι (σ : Φ.cones) : Function.Injective (Φ.chartι σ) := by
  intro x y hxy
  obtain ⟨z, rfl, rfl⟩ := (Φ.chartι_eq_chartι_iff x y).mp hxy
  rfl

/-- A subset of `Φ.ExtendedTrop` is open iff its preimage under every chart map `Φ.chartι σ` is
open. -/
theorem isOpen_iff_forall_chartι (U : Set Φ.ExtendedTrop) :
    IsOpen U ↔ ∀ σ : Φ.cones, IsOpen (Φ.chartι σ ⁻¹' U) :=
  isOpen_coinduced.trans isOpen_sigma_iff

/-- Every affine chart map `Φ.chartι σ : Trop(S_σ) → N(Φ)` is an open topological embedding. -/
theorem isOpenEmbedding_chartι (σ : Φ.cones) : IsOpenEmbedding (Φ.chartι σ) := by
  have hopen : IsOpenMap (Φ.chartι σ) := fun W hW ↦ by
    rw [isOpen_iff_forall_chartι]
    intro τ
    have hpre : Φ.chartι τ ⁻¹' (Φ.chartι σ '' W) =
        faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) ''
          (faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) ⁻¹' W) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, chartι_eq_chartι_iff]
      exact ⟨fun ⟨x, hxW, z, hzx, hzy⟩ ↦ ⟨z, hzx.symm ▸ hxW, hzy⟩,
        fun ⟨z, hzW, hzy⟩ ↦ ⟨_, hzW, z, rfl, hzy⟩⟩
    rw [hpre]
    exact ((Φ.isToricCone τ.2).rational.isOpenEmbedding_faceExtendedTropMap Φ.lattice
      (Φ.inf_isFaceOf_right σ.2 τ.2)).isOpenMap _
      (hW.preimage (faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2)).continuous)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (Φ.chartι σ).continuous
    (Φ.injective_chartι σ) hopen

/-- The chart images cover `Φ.ExtendedTrop`. -/
theorem iUnion_range_chartι : (⋃ σ : Φ.cones, Set.range (Φ.chartι σ)) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦ by
    obtain ⟨σ, x, rfl⟩ := Φ.exists_chartι_eq p
    exact Set.mem_iUnion.mpr ⟨σ, x, rfl⟩

/-- Overlap range identity:
`Set.range (Φ.chartι σ) ∩ Set.range (Φ.chartι τ) = Set.range (Φ.chartι (σ ⊓ τ))`. -/
theorem range_chartι_inter_range_chartι (σ τ : Φ.cones) :
    Set.range (Φ.chartι σ) ∩ Set.range (Φ.chartι τ) =
      Set.range (Φ.chartι ⟨σ.1 ⊓ τ.1, Φ.inf_mem σ.2 τ.2⟩) := by
  let ω : Φ.cones := ⟨σ.1 ⊓ τ.1, Φ.inf_mem σ.2 τ.2⟩
  ext p
  refine ⟨fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · subst hx
    obtain ⟨z, hzx, _⟩ := (Φ.chartι_eq_chartι_iff x y).mp hy.symm
    exact ⟨z, hzx ▸ (Φ.chartι_faceExtendedTropMap (τ := ω) (σ := σ)
      (Φ.inf_isFaceOf_left σ.2 τ.2) z).symm⟩
  · subst hz
    exact ⟨⟨faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) z,
        Φ.chartι_faceExtendedTropMap (τ := ω) (σ := σ) (Φ.inf_isFaceOf_left σ.2 τ.2) z⟩,
      ⟨faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) z,
        Φ.chartι_faceExtendedTropMap (τ := ω) (σ := τ) (Φ.inf_isFaceOf_right σ.2 τ.2) z⟩⟩

/-- Closedness of the chart overlap relation in `Trop(S_σ) × Trop(S_τ)` via cone separation
(`TauCeti.Toric.Fan.dualSemigroup_inf_eq_sup`). -/
theorem isClosed_setOf_chartι_eq (σ τ : Φ.cones) :
    IsClosed {p : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1) ×
        AffineExtendedTrop (dualSemigroup Φ.lattice τ.1) |
      Φ.chartι σ p.1 = Φ.chartι τ p.2} := by
  simp only [chartι_eq_chartι_iff, faceExtendedTropMap_def]
  exact AffineExtendedTrop.isClosed_setOf_exists_comap_inclusion_eq
    (dualSemigroup_anti Φ.lattice inf_le_left)
    (dualSemigroup_anti Φ.lattice inf_le_right)
    (Φ.dualSemigroup_inf_eq_sup σ.2 τ.2).le

/-- `Φ.ExtendedTrop` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceExtendedTrop : T2Space Φ.ExtendedTrop where
  t2 p q hpq := by
    obtain ⟨σ, x, rfl⟩ := Φ.exists_chartι_eq p
    obtain ⟨τ, y, rfl⟩ := Φ.exists_chartι_eq q
    have hopen : IsOpen {r : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1) ×
        AffineExtendedTrop (dualSemigroup Φ.lattice τ.1) |
      Φ.chartι σ r.1 = Φ.chartι τ r.2}ᶜ := (Φ.isClosed_setOf_chartι_eq σ τ).isOpen_compl
    obtain ⟨U, W, hU, hW, hxU, hyW, hUW⟩ := isOpen_prod_iff.mp hopen x y hpq
    refine ⟨Φ.chartι σ '' U, Φ.chartι τ '' W,
      (Φ.isOpenEmbedding_chartι σ).isOpenMap U hU,
      (Φ.isOpenEmbedding_chartι τ).isOpenMap W hW,
      ⟨x, hxU, rfl⟩, ⟨y, hyW, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', hxy'⟩
    have hnot : (x', y') ∈ {r : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1) ×
        AffineExtendedTrop (dualSemigroup Φ.lattice τ.1) |
      Φ.chartι σ r.1 = Φ.chartι τ r.2}ᶜ := hUW ⟨hx', hy'⟩
    exact hnot hxy'.symm

/-- `Φ.ExtendedTrop` is second countable. -/
instance instSecondCountableTopologyExtendedTrop : SecondCountableTopology Φ.ExtendedTrop := by
  have (σ : Φ.cones) : AddMonoid.FG (dualSemigroup Φ.lattice σ.1) :=
    (Φ.isToricCone σ.2).fg_dualSemigroup Φ.lattice
  have hCount (σ : Φ.cones) : SecondCountableTopology (Set.range (Φ.chartι σ)) :=
    (Φ.isOpenEmbedding_chartι σ).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun σ ↦ (Φ.isOpenEmbedding_chartι σ).isOpen_range) Φ.iUnion_range_chartι

/-- `Φ.ExtendedTrop` is locally compact. -/
instance instLocallyCompactSpaceExtendedTrop : LocallyCompactSpace Φ.ExtendedTrop := by
  have (σ : Φ.cones) : AddMonoid.FG (dualSemigroup Φ.lattice σ.1) :=
    (Φ.isToricCone σ.2).fg_dualSemigroup Φ.lattice
  refine TauCeti.locallyCompactSpace_of_forall_exists_mem_nhds fun p ↦ ?_
  obtain ⟨σ, x, rfl⟩ := Φ.exists_chartι_eq p
  exact ⟨Set.range (Φ.chartι σ), (Φ.isOpenEmbedding_chartι σ).isOpen_range.mem_nhds ⟨x, rfl⟩,
    (Φ.isOpenEmbedding_chartι σ).isEmbedding.toHomeomorph.symm.isOpenEmbedding.locallyCompactSpace⟩

/-- Additive `V`-action on `Φ.ExtendedTrop` defined chartwise by
`v +ᵥ chartι σ x = chartι σ (v +ᵥ x)`. -/
noncomputable instance instVAddVectorExtendedTrop : VAdd V Φ.ExtendedTrop where
  vadd v := Quotient.map' (fun p ↦ ⟨p.1, v +ᵥ p.2⟩) fun {p q} h ↦ by
    rcases p with ⟨σ, x⟩; rcases q with ⟨τ, y⟩
    obtain ⟨z, hx, hy⟩ := (Φ.chartRel_iff σ τ x y).mp h
    exact (Φ.chartRel_iff σ τ (v +ᵥ x) (v +ᵥ y)).mpr
      ⟨v +ᵥ z, by rw [faceExtendedTropMap_vadd, hx], by rw [faceExtendedTropMap_vadd, hy]⟩

/-- `Φ.chartι σ` is equivariant for the additive `V`-action. -/
@[simp, grind =] theorem vadd_chartι (v : V) (σ : Φ.cones)
    (x : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)) :
    v +ᵥ Φ.chartι σ x = Φ.chartι σ (v +ᵥ x) := rfl

/-- `V` acts additively on `Φ.ExtendedTrop`. -/
noncomputable instance instAddActionVectorExtendedTrop : AddAction V Φ.ExtendedTrop where
  zero_vadd := Quotient.ind fun ⟨σ, x⟩ ↦ congrArg (Φ.chartι σ) (zero_vadd V x)
  add_vadd u v := Quotient.ind fun ⟨σ, x⟩ ↦ congrArg (Φ.chartι σ) (add_vadd u v x)

/-- Global tropical cone stratum `N_σ^trop = ι_σ(O_σ^trop(σ)) ⊆ N(Φ)` for `σ : Φ.cones`. -/
noncomputable def tropOrbit (σ : Φ.cones) : Set Φ.ExtendedTrop :=
  Φ.chartι σ '' tropConeStratum Φ.lattice (⊤ : σ.1.Face)

/-- Definitional unfolding of `Fan.tropOrbit`. -/
theorem tropOrbit_def (σ : Φ.cones) :
    Φ.tropOrbit σ = Φ.chartι σ '' tropConeStratum Φ.lattice (⊤ : σ.1.Face) := rfl

/-- Global distinguished basepoint `x_σ = ι_σ(x_⊤) ∈ N_σ^trop` for `σ : Φ.cones`. -/
noncomputable def tropBasepoint (σ : Φ.cones) : Φ.ExtendedTrop :=
  Φ.chartι σ (tropDistinguishedPoint Φ.lattice (⊤ : σ.1.Face))

/-- Definitional unfolding of `Fan.tropBasepoint`. -/
theorem tropBasepoint_def (σ : Φ.cones) :
    Φ.tropBasepoint σ = Φ.chartι σ (tropDistinguishedPoint Φ.lattice (⊤ : σ.1.Face)) := rfl

/-- The distinguished basepoint `Φ.tropBasepoint σ` lies in the global orbit `Φ.tropOrbit σ`. -/
theorem tropBasepoint_mem_tropOrbit (σ : Φ.cones) :
    Φ.tropBasepoint σ ∈ Φ.tropOrbit σ :=
  ⟨_, tropDistinguishedPoint_mem_tropConeStratum Φ.lattice ⊤, rfl⟩

/-- Every global tropical cone stratum `Φ.tropOrbit σ` is nonempty. -/
theorem nonempty_tropOrbit (σ : Φ.cones) : (Φ.tropOrbit σ).Nonempty :=
  ⟨Φ.tropBasepoint σ, Φ.tropBasepoint_mem_tropOrbit σ⟩

/-- A chart point `Φ.chartι τ y` lies in `Φ.tropOrbit σ` iff `σ ≤ τ` and `y` lies in the
affine cone stratum of `σ` inside `τ`. -/
@[grind =] theorem chartι_mem_tropOrbit_iff {σ τ : Φ.cones}
    {y : AffineExtendedTrop (dualSemigroup Φ.lattice τ.1)} :
    Φ.chartι τ y ∈ Φ.tropOrbit σ ↔
      ∃ h : σ ≤ τ, y ∈ tropConeStratum Φ.lattice ⟨σ.1, Φ.isFaceOf_of_le τ.2 σ.2 h⟩ := by
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨h, hy⟩ ↦ ?_⟩
  · obtain ⟨z, hzx, hzy⟩ := (Φ.chartι_eq_chartι_iff x y).mp hxy
    obtain ⟨H, hzH, _⟩ := existsUnique_mem_tropConeStratum Φ.lattice
      (Φ.isToricCone (Φ.inf_mem σ.2 τ.2)).rational z
    have hH_σ : faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) z ∈
        tropConeStratum Φ.lattice
          ⟨H.toPointedCone, H.isFaceOf.trans (Φ.inf_isFaceOf_left σ.2 τ.2)⟩ :=
      (faceExtendedTropMap_mem_tropConeStratum_iff Φ.lattice (Φ.isToricCone σ.2).rational _ H z).mpr
        hzH
    rw [hzx] at hH_σ
    have htop_eq : (⟨H.toPointedCone, H.isFaceOf.trans (Φ.inf_isFaceOf_left σ.2 τ.2)⟩ :
        σ.1.Face) = ⊤ :=
      (existsUnique_mem_tropConeStratum Φ.lattice (Φ.isToricCone σ.2).rational x).unique hH_σ hx
    have hH_cone : H.toPointedCone = σ.1 := congrArg (·.toPointedCone) htop_eq
    have hστ : σ ≤ τ := by
      change σ.1 ≤ τ.1; rw [← hH_cone]; exact H.isFaceOf.le.trans inf_le_right
    refine ⟨hστ, ?_⟩
    have hH_τ : faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) z ∈
        tropConeStratum Φ.lattice
          ⟨H.toPointedCone, H.isFaceOf.trans (Φ.inf_isFaceOf_right σ.2 τ.2)⟩ :=
      (faceExtendedTropMap_mem_tropConeStratum_iff Φ.lattice (Φ.isToricCone τ.2).rational _ H z).mpr
        hzH
    rw [hzy] at hH_τ
    have hface_eq : (⟨H.toPointedCone, H.isFaceOf.trans (Φ.inf_isFaceOf_right σ.2 τ.2)⟩ :
        τ.1.Face) = ⟨σ.1, Φ.isFaceOf_of_le τ.2 σ.2 hστ⟩ :=
      PointedCone.Face.ext fun v ↦ SetLike.ext_iff.mp hH_cone v
    rwa [hface_eq] at hH_τ
  · have hface : σ.1.IsFaceOf τ.1 := Φ.isFaceOf_of_le τ.2 σ.2 h
    have hy_range : y ∈ Set.range (faceExtendedTropMap Φ.lattice hface) := by
      rw [(Φ.isToricCone τ.2).rational.range_faceExtendedTropMap Φ.lattice hface]
      exact fun m hm ↦ (hy m).mpr hm
    obtain ⟨x, rfl⟩ := hy_range
    have hx_top : x ∈ tropConeStratum Φ.lattice (⊤ : σ.1.Face) := by
      have htop_face : (⟨(⊤ : σ.1.Face).toPointedCone,
          (⊤ : σ.1.Face).isFaceOf.trans hface⟩ : τ.1.Face) = ⟨σ.1, hface⟩ :=
        PointedCone.Face.ext fun _ ↦ Iff.rfl
      rw [← faceExtendedTropMap_mem_tropConeStratum_iff Φ.lattice (Φ.isToricCone τ.2).rational
        hface ⊤ x, htop_face]
      exact hy
    exact ⟨x, hx_top, (Φ.chartι_faceExtendedTropMap hface x).symm⟩

/-- Every affine chart decomposes as `Set.range (Φ.chartι τ) = ⋃ σ ≤ τ, Φ.tropOrbit σ`. -/
theorem range_chartι_eq_iUnion_tropOrbit (τ : Φ.cones) :
    Set.range (Φ.chartι τ) = ⋃ (σ : Φ.cones) (_ : σ ≤ τ), Φ.tropOrbit σ := by
  ext p
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hp ↦ ?_⟩
  · subst hy
    obtain ⟨F, hyF, _⟩ := existsUnique_mem_tropConeStratum Φ.lattice
      (Φ.isToricCone τ.2).rational y
    let σ : Φ.cones := ⟨F.toPointedCone, Φ.mem_of_isFaceOf τ.2 F.isFaceOf⟩
    refine Set.mem_iUnion₂.mpr ⟨σ, F.isFaceOf.le, ?_⟩
    rw [chartι_mem_tropOrbit_iff]
    exact ⟨F.isFaceOf.le, by convert hyF⟩
  · obtain ⟨σ, hστ, hpσ⟩ := Set.mem_iUnion₂.mp hp
    rcases hpσ with ⟨x, _, rfl⟩
    exact ⟨faceExtendedTropMap Φ.lattice (Φ.isFaceOf_of_le τ.2 σ.2 hστ) x,
      Φ.chartι_faceExtendedTropMap (Φ.isFaceOf_of_le τ.2 σ.2 hστ) x⟩

/-- The global tropical orbits `{Φ.tropOrbit σ}_{σ : Φ.cones}` partition `Φ.ExtendedTrop`. -/
theorem existsUnique_mem_tropOrbit (p : Φ.ExtendedTrop) :
    ∃! σ : Φ.cones, p ∈ Φ.tropOrbit σ := by
  obtain ⟨τ, y, rfl⟩ := Φ.exists_chartι_eq p
  obtain ⟨F, hyF, huniq⟩ := existsUnique_mem_tropConeStratum Φ.lattice
    (Φ.isToricCone τ.2).rational y
  let σ₀ : Φ.cones := ⟨F.toPointedCone, Φ.mem_of_isFaceOf τ.2 F.isFaceOf⟩
  refine ⟨σ₀, ?_, fun σ hσ ↦ ?_⟩
  · exact (Φ.chartι_mem_tropOrbit_iff (σ := σ₀) (τ := τ)).mpr ⟨F.isFaceOf.le, by convert hyF⟩
  · obtain ⟨hστ, hyσ⟩ := (Φ.chartι_mem_tropOrbit_iff (σ := σ) (τ := τ)).mp hσ
    have hF_eq := huniq ⟨σ.1, Φ.isFaceOf_of_le τ.2 σ.2 hστ⟩ hyσ
    exact Subtype.ext (congrArg (·.toPointedCone) hF_eq)

/-- Pairwise disjointness of distinct global tropical cone strata. -/
theorem disjoint_tropOrbit {σ τ : Φ.cones} (h : σ ≠ τ) :
    Disjoint (Φ.tropOrbit σ) (Φ.tropOrbit τ) :=
  Set.disjoint_left.mpr fun p hpσ hpτ ↦ h ((Φ.existsUnique_mem_tropOrbit p).unique hpσ hpτ)

/-- Global partition `⋃ σ : Φ.cones, Φ.tropOrbit σ = Set.univ`. -/
theorem iUnion_tropOrbit : (⋃ σ : Φ.cones, Φ.tropOrbit σ) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦
    Set.mem_iUnion.mpr ⟨_, (Φ.existsUnique_mem_tropOrbit p).exists.choose_spec⟩

/-- Dense tropical torus inclusion `V → Φ.ExtendedTrop` for a nonempty fan `Φ`. -/
noncomputable def torusι (hΦ : Nonempty Φ.cones) (v : V) : Φ.ExtendedTrop :=
  let σ₀ := Classical.choice hΦ
  Φ.chartι ⟨⊥, Φ.bot_mem σ₀.2⟩ (ofVector Φ.lattice ⊥ v)

/-- `Φ.torusι hΦ v` agrees with `Φ.chartι σ (ofVector Φ.lattice σ.1 v)` on every chart `σ`. -/
theorem torusι_eq_chartι (hΦ : Nonempty Φ.cones) (σ : Φ.cones) (v : V) :
    Φ.torusι hΦ v = Φ.chartι σ (ofVector Φ.lattice σ.1 v) := by
  let σ₀ := Classical.choice hΦ
  let bcone : Φ.cones := ⟨⊥, Φ.bot_mem σ₀.2⟩
  have hface : bcone.1.IsFaceOf σ.1 := (Φ.isToricCone σ.2).salient.bot_isFaceOf
  change Φ.chartι bcone (ofVector Φ.lattice ⊥ v) = Φ.chartι σ (ofVector Φ.lattice σ.1 v)
  rw [← Φ.chartι_faceExtendedTropMap (τ := bcone) (σ := σ) hface, faceExtendedTropMap_ofVector]

end Gluing

section TopologicalOrbitAndCompact

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  {i : N →+ V} (Φ : Fan i)

/-- Joint continuity of the additive `V`-action on `Φ.ExtendedTrop`. -/
instance instContinuousVAddVectorExtendedTrop : ContinuousVAdd V Φ.ExtendedTrop where
  continuous_vadd := by
    refine continuous_iff_continuousAt.mpr fun ⟨v₀, p₀⟩ ↦ ?_
    obtain ⟨σ, x₀, rfl⟩ := Φ.exists_chartι_eq p₀
    have heq : (fun vp : V × AffineExtendedTrop (dualSemigroup Φ.lattice σ.1) ↦
        vp.1 +ᵥ Φ.chartι σ vp.2) =
        fun vp ↦ Φ.chartι σ (vp.1 +ᵥ vp.2) := rfl
    have hopen : IsOpenEmbedding (Prod.map (id : V → V) (Φ.chartι σ)) :=
      IsOpenEmbedding.id.prodMap (Φ.isOpenEmbedding_chartι σ)
    have hnhds : 𝓝 (v₀, Φ.chartι σ x₀) =
        Filter.map (Prod.map id (Φ.chartι σ)) (𝓝 (v₀, x₀)) :=
      (hopen.map_nhds_eq (v₀, x₀)).symm
    rw [ContinuousAt, hnhds, Filter.tendsto_map'_iff]
    change Tendsto (fun vp : V × AffineExtendedTrop (dualSemigroup Φ.lattice σ.1) ↦
      Φ.chartι σ (vp.1 +ᵥ vp.2)) (𝓝 (v₀, x₀)) (𝓝 (Φ.chartι σ (v₀ +ᵥ x₀)))
    exact ((Φ.chartι σ).continuous.comp continuous_vadd).continuousAt

/-- Homeomorphism `tropConeStratum Φ.lattice (⊤ : σ.1.Face) ≃ₜ Φ.tropOrbit σ` induced by the open
embedding `Φ.chartι σ`. -/
noncomputable def tropStratumToOrbitHomeomorph (σ : Φ.cones) :
    tropConeStratum Φ.lattice (⊤ : σ.1.Face) ≃ₜ Φ.tropOrbit σ :=
  (Φ.isOpenEmbedding_chartι σ).isEmbedding.homeomorphImage
    (tropConeStratum Φ.lattice (⊤ : σ.1.Face))

/-- `V`-equivariant homeomorphism `(V ⧸ Submodule.span ℝ (σ.1 : Set V)) ≃ₜ Φ.tropOrbit σ`. -/
noncomputable def tropOrbitHomeomorph (σ : Φ.cones) :
    (V ⧸ Submodule.span ℝ (σ.1 : Set V)) ≃ₜ Φ.tropOrbit σ :=
  let S₁ := Submodule.span ℝ (σ.1 : Set V)
  let S₂ := Submodule.span ℝ ((⊤ : σ.1.Face) : Set V)
  let eq1 : (V ⧸ S₁) ≃ₜ (V ⧸ S₂) :=
    { toFun := Submodule.Quotient.equiv S₁ S₂ (LinearEquiv.refl ℝ V) (Submodule.map_id S₁)
      invFun := Submodule.Quotient.equiv S₂ S₁ (LinearEquiv.refl ℝ V) (Submodule.map_id S₂)
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      continuous_toFun := Continuous.quotient_liftOn' continuous_quot_mk _
      continuous_invFun := Continuous.quotient_liftOn' continuous_quot_mk _ }
  (eq1.trans (tropConeStratumHomeomorph Φ.lattice (Φ.isToricCone σ.2).rational ⊤)).trans
    (Φ.tropStratumToOrbitHomeomorph σ)

/-- Evaluation of `Φ.tropOrbitHomeomorph σ` at a quotient class `[v]`. -/
@[simp] theorem coe_tropOrbitHomeomorph_mk (σ : Φ.cones) (v : V) :
    (Φ.tropOrbitHomeomorph σ (Submodule.Quotient.mk v)).1 = v +ᵥ Φ.tropBasepoint σ := by
  change (((Φ.isOpenEmbedding_chartι σ).isEmbedding.homeomorphImage
    (tropConeStratum Φ.lattice (⊤ : σ.1.Face)))
    (tropConeStratumHomeomorph Φ.lattice (Φ.isToricCone σ.2).rational ⊤
      (Submodule.Quotient.mk v))).1 = v +ᵥ Φ.tropBasepoint σ
  change Φ.chartι σ (tropConeStratumHomeomorph Φ.lattice (Φ.isToricCone σ.2).rational ⊤
    (Submodule.Quotient.mk v)).1 = _
  rw [coe_tropConeStratumHomeomorph_mk, ← Φ.vadd_chartι]; rfl

/-- Global closure order on tropical cone orbits:
`Φ.tropOrbit τ ⊆ closure (Φ.tropOrbit σ) ↔ σ ≤ τ`. -/
theorem tropOrbit_subset_closure_iff (σ τ : Φ.cones) :
    Φ.tropOrbit τ ⊆ closure (Φ.tropOrbit σ) ↔ σ ≤ τ := by
  refine ⟨fun h ↦ ?_, fun hστ ↦ ?_⟩
  · by_contra hnot
    have hdisj : Disjoint (Φ.tropOrbit σ) (Set.range (Φ.chartι τ)) := by
      rw [Φ.range_chartι_eq_iUnion_tropOrbit τ, Set.disjoint_iUnion₂_right]
      intro ρ hρτ
      exact Φ.disjoint_tropOrbit fun hσρ ↦ hnot (hσρ ▸ hρτ)
    have hopen : IsOpen (Set.range (Φ.chartι τ)) := (Φ.isOpenEmbedding_chartι τ).isOpen_range
    have hmem_range : Φ.tropBasepoint τ ∈ Set.range (Φ.chartι τ) := ⟨_, rfl⟩
    have hmem_cl : Φ.tropBasepoint τ ∈ closure (Φ.tropOrbit σ) :=
      h (Φ.tropBasepoint_mem_tropOrbit τ)
    obtain ⟨q, hq_range, hq_σ⟩ := mem_closure_iff.mp hmem_cl _ hopen hmem_range
    exact Set.disjoint_left.mp hdisj hq_σ hq_range
  · have hface : σ.1.IsFaceOf τ.1 := Φ.isFaceOf_of_le τ.2 σ.2 hστ
    let Fσ : τ.1.Face := ⟨σ.1, hface⟩
    have hle_top : Fσ ≤ (⊤ : τ.1.Face) := le_top
    have hsub_aff : tropConeStratum Φ.lattice (⊤ : τ.1.Face) ⊆
        closure (tropConeStratum Φ.lattice Fσ) :=
      (tropConeStratum_subset_closure_iff Φ.lattice (Φ.isToricCone τ.2).rational Fσ ⊤).mpr hle_top
    have himg_Fσ : Φ.chartι τ '' tropConeStratum Φ.lattice Fσ = Φ.tropOrbit σ := by
      ext p
      refine ⟨fun ⟨y, hy, hpy⟩ ↦ hpy ▸ (Φ.chartι_mem_tropOrbit_iff).mpr ⟨hστ, hy⟩,
        fun hp ↦ ?_⟩
      rcases hp with ⟨x, hx, rfl⟩
      refine ⟨faceExtendedTropMap Φ.lattice hface x, ?_, Φ.chartι_faceExtendedTropMap hface x⟩
      have htop_eq : (⟨(⊤ : σ.1.Face).toPointedCone,
          (⊤ : σ.1.Face).isFaceOf.trans hface⟩ : τ.1.Face) = Fσ :=
        PointedCone.Face.ext fun _ ↦ Iff.rfl
      rw [← htop_eq]
      exact (faceExtendedTropMap_mem_tropConeStratum_iff Φ.lattice (Φ.isToricCone τ.2).rational
        hface ⊤ x).mpr hx
    calc
      Φ.tropOrbit τ = Φ.chartι τ '' tropConeStratum Φ.lattice (⊤ : τ.1.Face) := rfl
      _ ⊆ Φ.chartι τ '' closure (tropConeStratum Φ.lattice Fσ) := Set.image_mono hsub_aff
      _ ⊆ closure (Φ.chartι τ '' tropConeStratum Φ.lattice Fσ) :=
        image_closure_subset_closure_image (Φ.chartι τ).continuous
      _ = closure (Φ.tropOrbit σ) := by rw [himg_Fσ]

/-- Global closure formula `closure (Φ.tropOrbit σ) = ⋃ τ ≥ σ, Φ.tropOrbit τ`. -/
theorem closure_tropOrbit (σ : Φ.cones) :
    closure (Φ.tropOrbit σ) = ⋃ (τ : Φ.cones) (_ : σ ≤ τ), Φ.tropOrbit τ := by
  refine Set.Subset.antisymm (fun p hp ↦ ?_)
    (Set.iUnion₂_subset fun τ hστ ↦ (Φ.tropOrbit_subset_closure_iff σ τ).mpr hστ)
  obtain ⟨τ, hpτ, _⟩ := Φ.existsUnique_mem_tropOrbit p
  refine Set.mem_iUnion₂.mpr ⟨τ, ?_, hpτ⟩
  by_contra hnot
  have hdisj : Disjoint (Φ.tropOrbit σ) (Set.range (Φ.chartι τ)) := by
    rw [Φ.range_chartι_eq_iUnion_tropOrbit τ, Set.disjoint_iUnion₂_right]
    intro ρ hρτ
    exact Φ.disjoint_tropOrbit fun hσρ ↦ hnot (hσρ ▸ hρτ)
  have hmem_range : p ∈ Set.range (Φ.chartι τ) := by
    rcases hpτ with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  obtain ⟨q, hq_range, hq_σ⟩ :=
    mem_closure_iff.mp hp _ (Φ.isOpenEmbedding_chartι τ).isOpen_range hmem_range
  exact Set.disjoint_left.mp hdisj hq_σ hq_range

/-- `Φ.torusι hΦ : V → Φ.ExtendedTrop` is an open topological embedding. -/
theorem isOpenEmbedding_torusι (hΦ : Nonempty Φ.cones) : IsOpenEmbedding (Φ.torusι hΦ) := by
  let σ₀ := Classical.choice hΦ
  let bcone : Φ.cones := ⟨⊥, Φ.bot_mem σ₀.2⟩
  have heq : Φ.torusι hΦ = Φ.chartι bcone ∘ ofVector Φ.lattice ⊥ := funext fun _ ↦ rfl
  rw [heq]
  exact (Φ.isOpenEmbedding_chartι bcone).comp
    ((isToricCone_bot i).isOpenEmbedding_ofVector Φ.lattice)

/-- The image of `Φ.torusι hΦ` equals the minimal tropical orbit `Φ.tropOrbit ⟨⊥, _⟩`. -/
theorem range_torusι (hΦ : Nonempty Φ.cones) :
    Set.range (Φ.torusι hΦ) = Φ.tropOrbit ⟨⊥, Φ.bot_mem (Classical.choice hΦ).2⟩ := by
  let bcone : Φ.cones := ⟨⊥, Φ.bot_mem (Classical.choice hΦ).2⟩
  change Set.range (Φ.chartι bcone ∘ ofVector Φ.lattice ⊥) =
    Φ.chartι bcone '' tropConeStratum Φ.lattice (⊤ : bcone.1.Face)
  rw [Set.range_comp, (isToricCone_bot i).range_ofVector Φ.lattice]
  have htop : (⟨⊥, (isToricCone_bot i).salient.bot_isFaceOf⟩ : bcone.1.Face) = ⊤ :=
    PointedCone.Face.ext fun _ ↦ Iff.rfl
  rw [htop]

/-- `Φ.torusι hΦ : V → Φ.ExtendedTrop` has dense range. -/
theorem denseRange_torusι (hΦ : Nonempty Φ.cones) : DenseRange (Φ.torusι hΦ) := by
  rw [DenseRange, Dense, Φ.range_torusι hΦ, Φ.closure_tropOrbit]
  intro p
  obtain ⟨τ, hpτ, _⟩ := Φ.existsUnique_mem_tropOrbit p
  exact Set.mem_iUnion₂.mpr ⟨τ, (bot_le : (⊥ : PointedCone ℝ V) ≤ τ.1), hpτ⟩

/-- **Tropical completeness–compactness theorem** (for nonempty fans): `Φ.ExtendedTrop` is compact
if and only if `Φ` is complete (`Φ.support = Set.univ`). -/
theorem compactSpace_extendedTrop_iff_isComplete (hΦ : Nonempty Φ.cones) :
    CompactSpace Φ.ExtendedTrop ↔ Φ.IsComplete := by
  refine ⟨fun hcomp ↦ Φ.isComplete_iff.mpr fun w ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨p, _, hp⟩ := isCompact_univ.exists_mapClusterPt
      (u := fun k : ℕ ↦ Φ.torusι hΦ ((k : ℝ) • w)) (f := atTop)
      (tendsto_principal.mpr (Eventually.of_forall fun _ ↦ Set.mem_univ _))
    obtain ⟨σ, y, rfl⟩ := Φ.exists_chartι_eq p
    refine ⟨σ.1, σ.2, ((Φ.isToricCone σ.2).rational.mem_iff_forall_dualSemigroup_nonneg
      Φ.lattice).mpr fun m hm ↦ ?_⟩
    by_contra hneg
    rw [not_le] at hneg
    let m_el : dualSemigroup Φ.lattice σ.1 := ⟨m, hm⟩
    let B : ℝ := if y m_el = ⊤ then 0 else (y m_el).untopD 0 - 1
    let U : Set (AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)) :=
      {z | ((B : ℝ) : WithTop ℝ) < z m_el}
    have hU : IsOpen U := isOpen_lt continuous_const (AffineExtendedTrop.continuous_eval m_el)
    have hyU : y ∈ U := by
      change ((if y m_el = ⊤ then 0 else (y m_el).untopD 0 - 1 : ℝ) : WithTop ℝ) < y m_el
      by_cases hy_top : y m_el = ⊤
      · rw [ite_eq_left hy_top, hy_top]; exact WithTop.coe_lt_top 0
      · rw [ite_eq_right hy_top]
        lift (y m_el) to ℝ using hy_top with r
        rw [WithTop.untopD_coe, WithTop.coe_lt_coe]
        linarith
    have hnhds : Φ.chartι σ '' U ∈ 𝓝 (Φ.chartι σ y) :=
      ((Φ.isOpenEmbedding_chartι σ).isOpenMap U hU).mem_nhds ⟨y, hyU, rfl⟩
    have hfreq := (mapClusterPt_iff_frequently.mp hp _ hnhds).mono fun k ⟨z, hzU, hzk⟩ ↦ by
      rw [Φ.torusι_eq_chartι hΦ σ] at hzk
      have hzv := Φ.injective_chartι σ hzk
      have hz' : ((B : ℝ) : WithTop ℝ) < ofVector Φ.lattice σ.1 ((k : ℝ) • w) m_el :=
        hzv ▸ hzU
      rw [ofVector_apply, WithTop.coe_lt_coe, map_smul, smul_eq_mul] at hz'
      exact hz'
    have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) * -Φ.lattice.realCharacter m w) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (neg_pos.mpr hneg)
    have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) * Φ.lattice.realCharacter m w ≤ B := by
      filter_upwards [hlim.eventually_ge_atTop (-B)] with k hk
      linarith
    obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
    linarith
  · have : Finite Φ.cones := inferInstance
    let K : Φ.cones → Set Φ.ExtendedTrop :=
      fun σ ↦ Φ.chartι σ '' AffineExtendedTrop.nonnegLocus (dualSemigroup Φ.lattice σ.1)
    have hK : ∀ σ, IsCompact (K σ) := fun σ ↦
      AffineExtendedTrop.isCompact_nonnegLocus.image (Φ.chartι σ).continuous
    have hcover_torus : Set.range (Φ.torusι hΦ) ⊆ ⋃ σ, K σ := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨σ, hσ, hvσ⟩ := Φ.isComplete_iff.mp hc v
      refine Set.mem_iUnion.mpr ⟨⟨σ, hσ⟩, ?_⟩
      rw [Φ.torusι_eq_chartι hΦ ⟨σ, hσ⟩]
      exact ⟨ofVector Φ.lattice σ v, fun m ↦ by
        rw [ofVector_apply, ← WithTop.coe_zero, WithTop.coe_le_coe]
        exact (mem_dualSemigroup Φ.lattice m.1).mp m.2 hvσ, rfl⟩
    have huniv : (⋃ σ, K σ) = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← (Φ.denseRange_torusι hΦ).closure_eq]
      exact closure_minimal hcover_torus (isCompact_iUnion hK).isClosed
    exact ⟨huniv ▸ isCompact_iUnion hK⟩

/-- **Tropical completeness–compactness theorem**: `Φ.ExtendedTrop` is compact if and only if
`Φ.cones = ∅` or `Φ.IsComplete`. -/
theorem compactSpace_extendedTrop_iff :
    CompactSpace Φ.ExtendedTrop ↔ Φ.cones = ∅ ∨ Φ.IsComplete := by
  rcases Set.eq_empty_or_nonempty Φ.cones with h_emp | h_ne
  · have : IsEmpty Φ.cones := Set.isEmpty_coe_sort.mpr h_emp
    have : IsEmpty Φ.ExtendedTrop := Φ.isEmpty_extendedTrop_iff.mpr inferInstance
    exact iff_of_true Finite.compactSpace (Or.inl h_emp)
  · have hΦ : Nonempty Φ.cones := h_ne.to_subtype
    rw [or_iff_right h_ne.ne_empty]
    exact Φ.compactSpace_extendedTrop_iff_isComplete hΦ

end TopologicalOrbitAndCompact

end Fan

section RankOneWitnesses

/-- Non-compactness witness: the extended tropical affine line `affineRayFan.ExtendedTrop` is not
compact. -/
theorem not_compactSpace_extendedTrop_affineRayFan :
    ¬ CompactSpace affineRayFan.ExtendedTrop := by
  rw [affineRayFan.compactSpace_extendedTrop_iff]
  rintro (hemp | hcomp)
  · exact Set.notMem_empty affineRayCone (hemp ▸ affineRayFanMaxCone.2)
  · have hmem : -(1 : Fin 1 → ℝ) ∈ affineRayFan.support :=
      (affineRayFan.isComplete_iff.mp hcomp (-(1 : Fin 1 → ℝ))).elim fun σ ⟨hσ, hx⟩ ↦
        affineRayFan.subset_support hσ hx
    rw [support_affineRayFan, SetLike.mem_coe, mem_affineRayCone_iff] at hmem
    norm_num at hmem

/-- Compactness witness: the extended tropical projective line `projectiveLineFan.ExtendedTrop` is
compact. -/
theorem compactSpace_extendedTrop_projectiveLineFan :
    CompactSpace projectiveLineFan.ExtendedTrop :=
  projectiveLineFan.compactSpace_extendedTrop_iff.mpr (Or.inr isComplete_projectiveLineFan)

/-- Non-vacuity witness: the extended tropical projective line `projectiveLineFan.ExtendedTrop` is
nontrivial. -/
theorem nontrivial_extendedTrop_projectiveLineFan : Nontrivial projectiveLineFan.ExtendedTrop := by
  obtain ⟨σ, hσ, _⟩ := projectiveLineFan.isComplete_iff.mp isComplete_projectiveLineFan 0
  exact (projectiveLineFan.isOpenEmbedding_torusι ⟨⟨σ, hσ⟩⟩).injective.nontrivial

end RankOneWitnesses

namespace FanHom

section Functoriality

variable {N N' N'' V V' V'' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V''] [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {Φ : Fan i} {Ψ : Fan i'} {Ω : Fan i''}

/-- Raw function `Φ.ChartSigma → Ψ.ExtendedTrop` sending `(σ, x)` into the chart of
`f.leastCone`. -/
noncomputable def extendedTropSigmaFun (f : FanHom Φ Ψ) (p : Φ.ChartSigma) : Ψ.ExtendedTrop :=
  Ψ.chartι ⟨f.leastCone p.1.2, f.leastCone_mem p.1.2⟩
    (AffineExtendedTrop.comap
      (dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
        (f.mapsTo_leastCone p.1.2)) p.2)

/-- Continuous map `φ^trop : C(N(Φ), N(Ψ))` induced covariantly by a fan morphism
`φ : FanHom Φ Ψ`. -/
noncomputable def extendedTropMap (f : FanHom Φ Ψ) : C(Φ.ExtendedTrop, Ψ.ExtendedTrop) where
  toFun := Quotient.lift (extendedTropSigmaFun f) fun p q h ↦ by
    rcases p with ⟨σ, x⟩; rcases q with ⟨τ, y⟩
    obtain ⟨z, hx, hy⟩ := (Φ.chartRel_iff σ τ x y).mp h
    let ω : Φ.cones := ⟨σ.1 ⊓ τ.1, Φ.inf_mem σ.2 τ.2⟩
    let σ' : Ψ.cones := ⟨f.leastCone σ.2, f.leastCone_mem σ.2⟩
    let τ' : Ψ.cones := ⟨f.leastCone τ.2, f.leastCone_mem τ.2⟩
    let ω' : Ψ.cones := ⟨f.leastCone ω.2, f.leastCone_mem ω.2⟩
    have hω_σ' : ω'.1.IsFaceOf σ'.1 :=
      f.leastCone_isFaceOf σ.2 (Φ.inf_isFaceOf_left σ.2 τ.2)
    have hω_τ' : ω'.1.IsFaceOf τ'.1 :=
      f.leastCone_isFaceOf τ.2 (Φ.inf_isFaceOf_right σ.2 τ.2)
    let z' : AffineExtendedTrop (dualSemigroup Ψ.lattice ω'.1) :=
      AffineExtendedTrop.comap
        (dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
          (f.mapsTo_leastCone ω.2)) z
    have hL : AffineExtendedTrop.comap
        (dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
          (f.mapsTo_leastCone σ.2)) x = faceExtendedTropMap Ψ.lattice hω_σ' z' := by
      rw [← hx]
      exact AffineExtendedTrop.ext fun m ↦ congrArg z (Subtype.ext (by simp))
    have hR : AffineExtendedTrop.comap
        (dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
          (f.mapsTo_leastCone τ.2)) y = faceExtendedTropMap Ψ.lattice hω_τ' z' := by
      rw [← hy]
      exact AffineExtendedTrop.ext fun m ↦ congrArg z (Subtype.ext (by simp))
    change Ψ.chartι σ' _ = Ψ.chartι τ' _
    rw [hL, hR, Ψ.chartι_faceExtendedTropMap (τ := ω') (σ := σ') hω_σ',
      Ψ.chartι_faceExtendedTropMap (τ := ω') (σ := τ') hω_τ']
  continuous_toFun := Continuous.quotient_lift
    (continuous_sigma fun σ ↦
      (Ψ.chartι ⟨f.leastCone σ.2, f.leastCone_mem σ.2⟩).continuous.comp
        (AffineExtendedTrop.comap
          (dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
            (f.mapsTo_leastCone σ.2))).continuous) _

/-- Evaluation of `f.extendedTropMap` on a chart image via the canonical least cone. -/
@[simp] theorem extendedTropMap_chartι_leastCone (f : FanHom Φ Ψ) (σ : Φ.cones)
    (x : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)) :
    f.extendedTropMap (Φ.chartι σ x) = extendedTropSigmaFun f ⟨σ, x⟩ := rfl

/-- Evaluation of `f.extendedTropMap` on a chart image `Φ.chartι σ x` relative to any target cone
`τ` containing `f.realMap '' σ`. -/
theorem extendedTropMap_chartι_of_mapsTo (f : FanHom Φ Ψ) (σ : Φ.cones) (τ : Ψ.cones)
    (hστ : Set.MapsTo f.realMap σ.1 τ.1)
    (x : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)) :
    f.extendedTropMap (Φ.chartι σ x) =
      Ψ.chartι τ (AffineExtendedTrop.comap
        (dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hστ) x) := by
  let σ' : Ψ.cones := ⟨f.leastCone σ.2, f.leastCone_mem σ.2⟩
  have hmap_le : σ.1.map f.realMap ≤ τ.1 := by rintro _ ⟨v, hv, rfl⟩; exact hστ hv
  have hface : σ'.1.IsFaceOf τ.1 := Ψ.isFaceOf_of_le τ.2 σ'.2 (f.leastCone_le σ.2 τ.2 hmap_le)
  rw [extendedTropMap_chartι_leastCone]
  change Ψ.chartι σ' _ = Ψ.chartι τ _
  rw [← Ψ.chartι_faceExtendedTropMap (τ := σ') (σ := τ) hface]
  congr 1
  exact AffineExtendedTrop.ext fun m ↦ congrArg x (Subtype.ext (by simp))

/-- `FanHom.extendedTropMap` sends the identity fan morphism to the identity continuous map. -/
@[simp, grind =] theorem extendedTropMap_id :
    (FanHom.id Φ).extendedTropMap = ContinuousMap.id Φ.ExtendedTrop := by
  ext p
  obtain ⟨σ, x, rfl⟩ := Φ.exists_chartι_eq p
  have hmaps : Set.MapsTo (FanHom.id Φ).realMap σ.1 σ.1 := by simp [Set.mapsTo_id]
  rw [extendedTropMap_chartι_of_mapsTo (FanHom.id Φ) σ σ hmaps]
  change Φ.chartι σ _ = Φ.chartι σ x
  congr 1
  exact AffineExtendedTrop.ext fun m ↦ congrArg x (Subtype.ext (by simp))

/-- Functoriality of `FanHom.extendedTropMap` under fan-morphism composition. -/
@[simp, grind =] theorem extendedTropMap_comp (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) :
    (g.comp f).extendedTropMap = g.extendedTropMap.comp f.extendedTropMap := by
  ext p
  obtain ⟨σ, x, rfl⟩ := Φ.exists_chartι_eq p
  let τ : Ψ.cones := ⟨f.leastCone σ.2, f.leastCone_mem σ.2⟩
  let υ : Ω.cones := ⟨g.leastCone τ.2, g.leastCone_mem τ.2⟩
  have h1 : Set.MapsTo f.realMap σ.1 τ.1 := f.mapsTo_leastCone σ.2
  have h2 : Set.MapsTo g.realMap τ.1 υ.1 := g.mapsTo_leastCone τ.2
  have h12 : Set.MapsTo (g.comp f).realMap σ.1 υ.1 := by
    rw [FanHom.comp_realMap]; exact h2.comp h1
  rw [ContinuousMap.comp_apply, extendedTropMap_chartι_of_mapsTo f σ τ h1,
    extendedTropMap_chartι_of_mapsTo g τ υ h2,
    extendedTropMap_chartι_of_mapsTo (g.comp f) σ υ h12]
  congr 1
  exact AffineExtendedTrop.ext fun m ↦ congrArg x (Subtype.ext (by simp [AddMonoidHom.comp_assoc]))

end Functoriality

end FanHom

section ComplexComparison

/-- Componentwise negative-logarithm map `Log_S : AffineSemigroupComplexPoint S → Trop(S)` sending
`p` to `s ↦ WithTop.negLog ‖p(χ^s)‖₊`. -/
noncomputable def affineComplexLogMap {S : Type*} [AddCommMonoid S]
    (p : AffineSemigroupComplexPoint S) : AffineExtendedTrop S where
  toAddMonoidHom :=
    { toFun := fun s ↦ WithTop.negLog ‖p (MonoidAlgebra.single (ofAdd s) 1)‖₊
      map_zero' := by
        rw [ofAdd_zero, ← MonoidAlgebra.one_def, map_one, nnNorm_one, WithTop.negLog_one]
      map_add' := fun s t ↦ by
        rw [p.apply_single_add, nnNorm_mul, WithTop.negLog_mul] }

/-- Evaluation of `affineComplexLogMap p` at `s : S` equals `-log ‖p(χ^s)‖₊`. -/
@[simp, grind =] theorem affineComplexLogMap_apply {S : Type*} [AddCommMonoid S]
    (p : AffineSemigroupComplexPoint S) (s : S) :
    affineComplexLogMap p s = WithTop.negLog ‖p (MonoidAlgebra.single (ofAdd s) 1)‖₊ := rfl

/-- Real section `Trop(S) → AffineSemigroupComplexPoint S` sending `x` to `χ^s ↦ exp(-x(s))`. -/
noncomputable def affineComplexLogSection {S : Type*} [AddCommMonoid S]
    (x : AffineExtendedTrop S) : AffineSemigroupComplexPoint S :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative S)
    { toFun := fun m ↦ (((WithTop.expNeg (x m.toAdd) : ℝ≥0) : ℝ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, map_add, WithTop.expNeg_add]
        push_cast; rfl }

/-- Evaluation of the real section `affineComplexLogSection x` on monomial `χ^s`. -/
@[simp] theorem affineComplexLogSection_apply_single {S : Type*} [AddCommMonoid S]
    (x : AffineExtendedTrop S) (s : S) :
    affineComplexLogSection x (MonoidAlgebra.single (ofAdd s) 1) =
      (((WithTop.expNeg (x s) : ℝ≥0) : ℝ) : ℂ) := by
  simp [affineComplexLogSection]

/-- `affineComplexLogSection` is a right inverse to `affineComplexLogMap`. -/
@[simp] theorem affineComplexLogMap_section {S : Type*} [AddCommMonoid S]
    (x : AffineExtendedTrop S) :
    affineComplexLogMap (affineComplexLogSection x) = x :=
  AffineExtendedTrop.ext fun s ↦ by
    rw [affineComplexLogMap_apply, affineComplexLogSection_apply_single]
    simp only [Complex.nnNorm_real, NNReal.nnNorm_eq, WithTop.negLog_expNeg]

/-- Surjectivity of the affine complex-analytic logarithm map `affineComplexLogMap`. -/
theorem surjective_affineComplexLogMap {S : Type*} [AddCommMonoid S] :
    Function.Surjective (affineComplexLogMap (S := S)) :=
  fun x ↦ ⟨affineComplexLogSection x, affineComplexLogMap_section x⟩

/-- Contravariant functoriality of `affineComplexLogMap` with respect to `f : S →+ T`. -/
@[simp] theorem affineComplexLogMap_comap {S T : Type*} [AddCommMonoid S] [AddCommMonoid T]
    (f : S →+ T) (p : AffineSemigroupComplexPoint T) :
    affineComplexLogMap (AffineSemigroupComplexPoint.comap f p) =
      AffineExtendedTrop.comap f (affineComplexLogMap p) :=
  AffineExtendedTrop.ext fun s ↦ by
    rw [affineComplexLogMap_apply, AffineExtendedTrop.comap_apply, affineComplexLogMap_apply,
      AffineSemigroupComplexPoint.comap_apply_single]

/-- Continuity of `affineComplexLogMap` with respect to the topology induced by a generating family
`g`. -/
theorem continuous_affineComplexLogMap {S : Type*} [AddCommMonoid S] {r : ℕ}
    (g : AddGeneratingFamily S r) :
    Continuous[affinePointTopology g, inferInstance] (affineComplexLogMap (S := S)) := by
  let _ := affinePointTopology g
  exact AffineExtendedTrop.continuous_iff.mpr fun s ↦
    WithTop.continuous_negLog.comp (continuous_nnNorm.comp (continuous_apply_single g s))

/-- Preimage of any compact set `K ⊆ Trop(S)` under `affineComplexLogMap` is compact for any
finite generating family `g : AddGeneratingFamily S r`. -/
theorem isCompact_preimage_affineComplexLogMap {S : Type*} [AddCommMonoid S] {r : ℕ}
    (g : AddGeneratingFamily S r) {K : Set (AffineExtendedTrop S)} (hK : IsCompact K) :
    @IsCompact _ (affinePointTopology g) (affineComplexLogMap ⁻¹' K) := by
  let _ := affinePointTopology g
  have hclosed : IsClosed (affineComplexLogMap ⁻¹' K) :=
    hK.isClosed.preimage (continuous_affineComplexLogMap g)
  have hbound : ∃ R : ℝ, ∀ p ∈ affineComplexLogMap ⁻¹' K,
      ∀ j : Fin r, ‖p (MonoidAlgebra.single (ofAdd (g.toFun j)) 1)‖ ≤ R := by
    have hK_img : ∀ j : Fin r, IsCompact ((fun x : AffineExtendedTrop S ↦ WithTop.expNeg
        (x (g.toFun j))) '' K) := fun j ↦
      hK.image (WithTop.continuous_expNeg.comp (AffineExtendedTrop.continuous_eval (g.toFun j)))
    choose B hB using fun j ↦ (hK_img j).bddAbove
    refine ⟨∑ j : Fin r, (B j : ℝ), fun p hp j ↦ ?_⟩
    have hmem : WithTop.expNeg (affineComplexLogMap p (g.toFun j)) ∈
        (fun x : AffineExtendedTrop S ↦ WithTop.expNeg (x (g.toFun j))) '' K := ⟨_, hp, rfl⟩
    have hle_B : ‖p (MonoidAlgebra.single (ofAdd (g.toFun j)) 1)‖₊ ≤ B j := by
      simpa [affineComplexLogMap_apply] using hB j hmem
    have hle_R : (‖p (MonoidAlgebra.single (ofAdd (g.toFun j)) 1)‖₊ : ℝ) ≤ (B j : ℝ) :=
      NNReal.coe_le_coe.mpr hle_B
    exact hle_R.trans (Finset.single_le_sum (fun k _ ↦ (B k).2) (Finset.mem_univ j))
  obtain ⟨R, hR⟩ := hbound
  exact (isCompact_setOf_forall_norm_apply_single_toFun_le g R).of_isClosed_subset hclosed
    fun p hp j ↦ hR p hp j

/-- Coordinate-free torus logarithm `ComplexTorus N → V` sending `t` to the unique vector `w ∈ V`
with `m_ℝ(w) = -log ‖t(m)‖` for every `m : N →+ ℤ`. -/
noncomputable def complexTorusLog {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (hi : IsIntegralLattice i) (t : ComplexTorus N) : V :=
  (hi.exists_realCharacter_apply_eq
    { toFun := fun m ↦ -Real.log ‖((t m : ℂˣ) : ℂ)‖
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [AddChar.map_add_eq_mul, Units.val_mul, norm_mul,
          Real.log_mul (norm_ne_zero_iff.mpr (t a).ne_zero) (norm_ne_zero_iff.mpr (t b).ne_zero)]
        ring }).choose

/-- Defining property of `complexTorusLog`: `m_ℝ(complexTorusLog hi t) = -log ‖t m‖`. -/
@[simp, grind =] theorem realCharacter_complexTorusLog {N V : Type*} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)
    (t : ComplexTorus N) (m : N →+ ℤ) :
    hi.realCharacter m (complexTorusLog hi t) = -Real.log ‖((t m : ℂˣ) : ℂ)‖ :=
  (hi.exists_realCharacter_apply_eq _).choose_spec m

/-- Torus equivariance of `affineComplexLogMap` under `complexTorusLog hi`. -/
@[simp] theorem affineComplexLogMap_smul {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (t : ComplexTorus N) (x : AffineSemigroupComplexPoint (dualSemigroup hi σ)) :
    affineComplexLogMap (t • x) = complexTorusLog hi t +ᵥ affineComplexLogMap x := by
  ext m
  rw [affineComplexLogMap_apply, vadd_apply, affineComplexLogMap_apply,
    AffineSemigroupComplexPoint.ambient_smul_apply_single, nnNorm_mul, WithTop.negLog_mul]
  congr 1
  have hne : ‖((t m.1 : ℂˣ) : ℂ)‖₊ ≠ 0 := by
    simp [(t m.1).ne_zero]
  rw [WithTop.negLog_of_ne_zero hne, realCharacter_complexTorusLog]
  rfl

namespace Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable (Φ : Fan i)

/-- Global complex-analytic logarithm map `Log_Φ : X_Φ(ℂ) → N(Φ)` glued from
`affineComplexLogMap` on the affine charts of `Φ`. -/
noncomputable def complexLogMap (p : Φ.AlgebraicComplexPoint) : Φ.ExtendedTrop :=
  let h := AlgebraicComplexPoint.exists_ofAffinePoint_eq p
  Φ.chartι h.choose (affineComplexLogMap h.choose_spec.choose)

/-- Chartwise formula for `Φ.complexLogMap` on an affine complex point. -/
@[simp, grind =] theorem complexLogMap_ofAffinePoint (σ : Φ.cones)
    (x : AffineSemigroupComplexPoint (dualSemigroup Φ.lattice σ.1)) :
    Φ.complexLogMap (AlgebraicComplexPoint.ofAffinePoint σ x) =
      Φ.chartι σ (affineComplexLogMap x) := by
  let h := AlgebraicComplexPoint.exists_ofAffinePoint_eq
    (AlgebraicComplexPoint.ofAffinePoint σ x)
  change Φ.chartι h.choose (affineComplexLogMap h.choose_spec.choose) =
    Φ.chartι σ (affineComplexLogMap x)
  obtain ⟨z, hzx, hzy⟩ :=
    (AlgebraicComplexPoint.ofAffinePoint_eq_ofAffinePoint_iff
      h.choose_spec.choose x).mp h.choose_spec.choose_spec
  rw [chartι_eq_chartι_iff]
  refine ⟨affineComplexLogMap z, ?_, ?_⟩
  · rw [← hzx, faceAffinePointMap_def, affineComplexLogMap_comap]; rfl
  · calc
      faceExtendedTropMap Φ.lattice (Φ.inf_isFaceOf_right h.choose.2 σ.2) (affineComplexLogMap z) =
          affineComplexLogMap
            (faceAffinePointMap Φ.lattice (Φ.inf_isFaceOf_right h.choose.2 σ.2) z) := by
        rw [faceAffinePointMap_def, affineComplexLogMap_comap]; rfl
      _ = affineComplexLogMap x := congrArg affineComplexLogMap hzy

/-- `Φ.complexLogMap` is continuous for the glued monomial topologies on `X_Φ(ℂ)` and `N(Φ)`. -/
@[fun_prop] theorem continuous_complexLogMap : Continuous Φ.complexLogMap := by
  refine continuous_iSup_dom.mpr fun σ ↦ continuous_coinduced_dom.mpr ?_
  have heq : Φ.complexLogMap ∘
      (fun x : Φ.analyticAffineChart σ ↦ AlgebraicComplexPoint.ofAffinePoint σ x) =
      Φ.chartι σ ∘ affineComplexLogMap :=
    funext (Φ.complexLogMap_ofAffinePoint σ)
  rw [heq]
  have hcont_aff : @Continuous (Φ.analyticAffineChart σ) _ (Φ.analyticAffineChart σ).str _
      affineComplexLogMap := by
    rw [Φ.analyticAffineChart_str_eq σ (Φ.analyticChartGenerators σ).2]
    exact continuous_affineComplexLogMap (Φ.analyticChartGenerators σ).2
  exact (Φ.chartι σ).continuous.comp hcont_aff

/-- `Φ.complexLogMap : X_Φ(ℂ) → N(Φ)` is surjective. -/
theorem surjective_complexLogMap : Function.Surjective Φ.complexLogMap := fun q ↦ by
  obtain ⟨σ, x, rfl⟩ := Φ.exists_chartι_eq q
  exact ⟨AlgebraicComplexPoint.ofAffinePoint σ (affineComplexLogSection x), by
    rw [complexLogMap_ofAffinePoint, affineComplexLogMap_section]⟩

/-- `Φ.complexLogMap` is equivariant under `ComplexTorus N → V`,
`t ↦ complexTorusLog Φ.lattice t`. -/
@[simp] theorem complexLogMap_smul (t : ComplexTorus N) (p : Φ.AlgebraicComplexPoint) :
    Φ.complexLogMap (t • p) = complexTorusLog Φ.lattice t +ᵥ Φ.complexLogMap p := by
  obtain ⟨σ, x, rfl⟩ := AlgebraicComplexPoint.exists_ofAffinePoint_eq p
  rw [AlgebraicComplexPoint.smul_ofAffinePoint, complexLogMap_ofAffinePoint,
    complexLogMap_ofAffinePoint, affineComplexLogMap_smul, vadd_chartι]

/-- `Φ.complexLogMap : X_Φ(ℂ) → N(Φ)` is a proper map (preimages of compact sets are compact). -/
theorem isProperMap_complexLogMap : IsProperMap Φ.complexLogMap := by
  classical
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨Φ.continuous_complexLogMap, fun K hK ↦ ?_⟩
  have hcover_nhds : ∀ q : K, ∃ (σ : Φ.cones)
      (L : Set (AffineExtendedTrop (dualSemigroup Φ.lattice σ.1))) (U : Set Φ.ExtendedTrop),
      IsCompact L ∧ IsOpen U ∧ q.1 ∈ U ∧ U ⊆ Φ.chartι σ '' L := by
    intro ⟨q, _⟩
    obtain ⟨σ, x, rfl⟩ := Φ.exists_chartι_eq q
    have : AddMonoid.FG (dualSemigroup Φ.lattice σ.1) :=
      (Φ.isToricCone σ.2).fg_dualSemigroup Φ.lattice
    obtain ⟨L, hL_comp, hx_int⟩ := exists_compact_mem_nhds x
    have hnhds : Φ.chartι σ '' interior L ∈ 𝓝 (Φ.chartι σ x) :=
      ((Φ.isOpenEmbedding_chartι σ).isOpenMap _ isOpen_interior).mem_nhds
        ⟨x, mem_interior_iff_mem_nhds.mpr hx_int, rfl⟩
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hnhds
    exact ⟨σ, L, U, hL_comp, hU_open, hxU, hU_sub.trans (Set.image_mono interior_subset)⟩
  choose σ_of L_of U_of hL_comp hU_open hq_U hU_sub using hcover_nhds
  obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover U_of (fun q ↦ hU_open q)
    fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hq_U ⟨q, hq⟩⟩
  have hpiece : ∀ q ∈ t, IsCompact
      ((fun x : Φ.analyticAffineChart (σ_of q) ↦
          AlgebraicComplexPoint.ofAffinePoint (σ_of q) x) ''
        (affineComplexLogMap ⁻¹' L_of q)) := fun q _ ↦ by
    have hc_aff : @IsCompact _ (Φ.analyticAffineChart (σ_of q)).str
        (affineComplexLogMap ⁻¹' L_of q) := by
      rw [Φ.analyticAffineChart_str_eq (σ_of q) (Φ.analyticChartGenerators (σ_of q)).2]
      exact isCompact_preimage_affineComplexLogMap (Φ.analyticChartGenerators (σ_of q)).2
        (hL_comp q)
    exact @IsCompact.image _ _ (Φ.analyticAffineChart (σ_of q)).str _ _ _ hc_aff
      (AlgebraicComplexPoint.continuous_ofAffinePoint (σ_of q))
  have hcomp_union : IsCompact (⋃ q ∈ t,
      (fun x : Φ.analyticAffineChart (σ_of q) ↦
          AlgebraicComplexPoint.ofAffinePoint (σ_of q) x) ''
        (affineComplexLogMap ⁻¹' L_of q)) :=
    t.isCompact_biUnion hpiece
  refine hcomp_union.of_isClosed_subset (hK.isClosed.preimage Φ.continuous_complexLogMap)
    fun p hp ↦ ?_
  obtain ⟨q, hqt, hpU⟩ := Set.mem_iUnion₂.mp (ht_cover hp)
  obtain ⟨y, hyL, hy_eq⟩ := hU_sub q hpU
  obtain ⟨τ, w, rfl⟩ := AlgebraicComplexPoint.exists_ofAffinePoint_eq p
  rw [complexLogMap_ofAffinePoint] at hy_eq
  obtain ⟨z, hzy, hzw⟩ := (Φ.chartι_eq_chartι_iff y (affineComplexLogMap w)).mp hy_eq
  have hw_ne_zero : ∀ m : dualSemigroup Φ.lattice τ.1,
      (∀ v ∈ (σ_of q).1 ⊓ τ.1, Φ.lattice.realCharacter m.1 v = 0) →
        w (MonoidAlgebra.single (ofAdd m) 1) ≠ 0 := by
    intro m hm hzero
    have htop : affineComplexLogMap w m = ⊤ := by simp [affineComplexLogMap_apply, hzero]
    rw [← hzw, faceExtendedTropMap_apply] at htop
    let m' : dualSemigroup Φ.lattice ((σ_of q).1 ⊓ τ.1) :=
      ⟨m.1, dualSemigroup_anti Φ.lattice inf_le_right m.2⟩
    have hm'_neg : -m'.1 ∈ dualSemigroup Φ.lattice ((σ_of q).1 ⊓ τ.1) :=
      (mem_dualSemigroup Φ.lattice _).mpr fun v hv ↦ by
        rw [map_neg, LinearMap.neg_apply, hm v hv, neg_zero]
    have hsum0 : z m' + z ⟨-m'.1, hm'_neg⟩ = 0 := by
      rw [← map_add, show m' + ⟨-m'.1, hm'_neg⟩ = 0 from Subtype.ext (add_neg_cancel _), map_zero]
    rw [htop, WithTop.top_add] at hsum0
    exact WithTop.top_ne_coe hsum0
  have hw_mem : w ∈ Set.range (faceAffinePointMap Φ.lattice
      (Φ.inf_isFaceOf_right (σ_of q).2 τ.2)) := by
    rw [(Φ.isToricCone τ.2).rational.range_faceAffinePointMap Φ.lattice
      (Φ.inf_isFaceOf_right (σ_of q).2 τ.2)]
    exact hw_ne_zero
  obtain ⟨w_inf, hw_inf⟩ := hw_mem
  let x_q : Φ.analyticAffineChart (σ_of q) :=
    faceAffinePointMap Φ.lattice (Φ.inf_isFaceOf_left (σ_of q).2 τ.2) w_inf
  have hp_eq : AlgebraicComplexPoint.ofAffinePoint τ w =
      AlgebraicComplexPoint.ofAffinePoint (σ_of q) x_q :=
    ((AlgebraicComplexPoint.ofAffinePoint_eq_ofAffinePoint_iff x_q w).mpr ⟨w_inf, rfl, hw_inf⟩).symm
  have hlog_xq : affineComplexLogMap x_q = y := by
    apply Φ.injective_chartι (σ_of q)
    rw [← complexLogMap_ofAffinePoint, ← hp_eq, complexLogMap_ofAffinePoint, hy_eq]
  refine Set.mem_iUnion₂.mpr ⟨q, hqt, x_q, ?_, hp_eq.symm⟩
  change affineComplexLogMap x_q ∈ L_of q
  rwa [hlog_xq]

/-- `Φ.complexLogMap : X_Φ(ℂ) → N(Φ)` is a closed map. -/
theorem isClosedMap_complexLogMap : IsClosedMap Φ.complexLogMap :=
  Φ.isProperMap_complexLogMap.isClosedMap

end Fan

end ComplexComparison

end TauCeti.Toric
