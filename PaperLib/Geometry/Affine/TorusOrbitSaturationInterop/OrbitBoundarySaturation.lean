module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.GroupAction.LocallyClosed
public import PaperLib.AlgebraicGeometry.GIT.ConstructibleStability

import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.Topology.Algebra.MulAction.Orbit
import TauCeti.CategoryTheory.Monoidal.Mod.Basic
import PaperLib.Topology.Constructions.Quotient.Saturated
import PaperLib.Topology.Constructions.Quotient.GeometricQuotient
import PaperLib.Topology.Sets.Constructible
import Mathlib.Topology.JacobsonSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Affine Orbit Boundaries, Translation Actions, and Orbit Saturations

This module bridges scheme-theoretic group actions (`TauCeti.SchemeAction`) and point-set
orbit saturation (`MulAction.orbitSaturation`) under standard Lean axioms.

## Main themes

1. **Orbit, orbit closure, and orbit boundary decomposition (`TauCeti.SchemeAction`)**:
   disjoint union decomposition `orbit G x ∪ orbitBoundary G x = orbitClosure G x`,
   translation invariance under `[GrpObj G]`, and equivariant morphism transport along
   general, injective, closed, and homeomorphic equivariant morphisms.
2. **General `MulAction.orbitSaturation` API**: Galois closure laws, idempotence,
   set-algebraic identities, `G`-equivariance and image transport along surjective
   homomorphisms, saturation with respect to geometric quotients (`PaperLib.Set.IsSaturated`),
   and openness, closedness, and closure preservation under topological actions.
3. **Unification of `TauCeti.SchemeAction` orbits with `translationMulAction` and
   `MulAction.orbitSaturation`**: invariance and saturation fixed-point equations for
   `orbit`, `orbitClosure`, and `orbitBoundary`, containment of `translationMulAction`
   orbits, identification of closed points of a geometric orbit over an algebraically
   closed field with the `translationMulAction`-orbit of the base rational point, and
   closure equality via `JacobsonSpace.closure_inter_closedPoints_eq_closure`.
4. **Concrete non-vacuity and separation witnesses**: positive and negative witnesses on
   `ℝ` under `ℤˣ` and `Multiplicative (ZMod 2)`, together with a concrete scheme-action
   witness over an algebraically closed field (`𝔾_{m, k}` scaling `𝔸¹_k`) exhibiting
   an open non-closed dense orbit with nonempty closed boundary alongside a closed orbit.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj AlgebraicGeometry
  Topology

namespace AlgebraicGeometry.OrbitMumfordGITInterop

universe u

/-! ### 1. Orbit, Orbit Closure, and Orbit Boundary Decomposition & Translation Invariance -/

section SchemeOrbitDecomposition

variable {S : Scheme.{u}} (G : Over S) {X Y : Over S}

section Monoid

variable [MonObj G] [ModObj G X] [ModObj G Y]

/-- The orbit boundary is disjoint from the geometric orbit. -/
theorem disjoint_orbitBoundary_orbit (x : 𝟙_ (Over S) ⟶ X) :
    Disjoint (TauCeti.SchemeAction.orbitBoundary G x) (TauCeti.SchemeAction.orbit G x) := by
  rw [TauCeti.SchemeAction.orbitBoundary_def]
  exact Set.disjoint_sdiff_left

/-- The geometric orbit and its boundary cover the orbit closure. -/
theorem orbit_union_orbitBoundary_eq_orbitClosure (x : 𝟙_ (Over S) ⟶ X) :
    TauCeti.SchemeAction.orbit G x ∪ TauCeti.SchemeAction.orbitBoundary G x =
      TauCeti.SchemeAction.orbitClosure G x := by
  rw [TauCeti.SchemeAction.orbitBoundary_def]
  exact Set.union_sdiff_cancel (TauCeti.SchemeAction.orbit_subset_orbitClosure G x)

/-- Removing the orbit boundary from the orbit closure recovers the geometric orbit. -/
theorem orbitClosure_sdiff_orbitBoundary_eq_orbit (x : 𝟙_ (Over S) ⟶ X) :
    TauCeti.SchemeAction.orbitClosure G x \ TauCeti.SchemeAction.orbitBoundary G x =
      TauCeti.SchemeAction.orbit G x := by
  rw [TauCeti.SchemeAction.orbitBoundary_def]
  exact Set.sdiff_sdiff_cancel_left (TauCeti.SchemeAction.orbit_subset_orbitClosure G x)

/-- Combined disjoint partition of the orbit closure into the geometric orbit and its boundary. -/
theorem orbitClosure_boundary_disjoint_orbit (x : 𝟙_ (Over S) ⟶ X) :
    Disjoint (TauCeti.SchemeAction.orbitBoundary G x) (TauCeti.SchemeAction.orbit G x) ∧
      TauCeti.SchemeAction.orbit G x ∪ TauCeti.SchemeAction.orbitBoundary G x =
        TauCeti.SchemeAction.orbitClosure G x ∧
      TauCeti.SchemeAction.orbitClosure G x \ TauCeti.SchemeAction.orbitBoundary G x =
        TauCeti.SchemeAction.orbit G x :=
  ⟨disjoint_orbitBoundary_orbit G x,
    orbit_union_orbitBoundary_eq_orbitClosure G x,
    orbitClosure_sdiff_orbitBoundary_eq_orbit G x⟩

/-- The orbit closure equals the orbit if and only if the orbit boundary is empty. -/
theorem orbitClosure_eq_orbit_iff_orbitBoundary_eq_empty (x : 𝟙_ (Over S) ⟶ X) :
    TauCeti.SchemeAction.orbitClosure G x = TauCeti.SchemeAction.orbit G x ↔
      TauCeti.SchemeAction.orbitBoundary G x = ∅ := by
  rw [TauCeti.SchemeAction.orbitBoundary_def, Set.sdiff_eq_empty]
  exact ⟨fun h ↦ h.subset,
    fun h ↦ Set.Subset.antisymm h (TauCeti.SchemeAction.orbit_subset_orbitClosure G x)⟩

/-- Equivariant scheme morphisms carry orbit closures into orbit closures. -/
theorem image_orbitClosure_subset_orbitClosure (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y)
    [IsModHom G f] :
    f.left '' TauCeti.SchemeAction.orbitClosure G x ⊆
      TauCeti.SchemeAction.orbitClosure G (x ≫ f) := by
  rw [TauCeti.SchemeAction.orbitClosure_def, TauCeti.SchemeAction.orbitClosure_def,
    ← TauCeti.SchemeAction.image_orbit G x f]
  exact image_closure_subset_closure_image f.left.continuous

/-- The target orbit boundary is disjoint from the equivariant image of the source orbit. -/
theorem orbitBoundary_inter_image_orbit (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y) [IsModHom G f] :
    TauCeti.SchemeAction.orbitBoundary G (x ≫ f) ∩
      (f.left '' TauCeti.SchemeAction.orbit G x) = ∅ := by
  rw [TauCeti.SchemeAction.image_orbit G x f]
  exact (disjoint_orbitBoundary_orbit G (x ≫ f)).inter_eq

omit [ModObj G Y] in
/-- Under a morphism with injective underlying map, the image of the orbit boundary is disjoint from
the image of the orbit. -/
theorem image_orbitBoundary_inter_image_orbit_of_injective (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y)
    (hf : Function.Injective f.left) :
    (f.left '' TauCeti.SchemeAction.orbitBoundary G x) ∩
      (f.left '' TauCeti.SchemeAction.orbit G x) = ∅ := by
  rw [← Set.image_inter hf, (disjoint_orbitBoundary_orbit G x).inter_eq, Set.image_empty]

/-- Under an injective equivariant morphism, the image of the orbit boundary is contained in the
target orbit boundary. -/
theorem image_orbitBoundary_subset_orbitBoundary_of_injective (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y)
    [IsModHom G f] (hf : Function.Injective f.left) :
    f.left '' TauCeti.SchemeAction.orbitBoundary G x ⊆
      TauCeti.SchemeAction.orbitBoundary G (x ≫ f) := by
  rintro y ⟨p, hp, rfl⟩
  refine (TauCeti.SchemeAction.mem_orbitBoundary G (x ≫ f) (f.left p)).mpr ⟨?_, ?_⟩
  · exact image_orbitClosure_subset_orbitClosure G x f
      ⟨p, TauCeti.SchemeAction.orbitBoundary_subset_orbitClosure G x hp, rfl⟩
  · intro horb
    rw [← TauCeti.SchemeAction.image_orbit G x f] at horb
    obtain ⟨q, hq, hqp⟩ := horb
    exact ((TauCeti.SchemeAction.mem_orbitBoundary G x p).mp hp).2 (hf hqp ▸ hq)

/-- A closed equivariant morphism maps the orbit closure onto the target orbit closure. -/
theorem image_orbitClosure_eq_orbitClosure_of_isClosedMap (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y)
    [IsModHom G f] (hf : IsClosedMap f.left) :
    f.left '' TauCeti.SchemeAction.orbitClosure G x =
      TauCeti.SchemeAction.orbitClosure G (x ≫ f) := by
  refine Set.Subset.antisymm (image_orbitClosure_subset_orbitClosure G x f) ?_
  rw [TauCeti.SchemeAction.orbitClosure_def,
    (hf _ (TauCeti.SchemeAction.isClosed_orbitClosure G x)).closure_subset_iff,
    ← TauCeti.SchemeAction.image_orbit G x f]
  exact Set.image_mono (TauCeti.SchemeAction.orbit_subset_orbitClosure G x)

/-- Under a closed equivariant morphism, the target orbit boundary is contained in the image of
the source orbit boundary. -/
theorem orbitBoundary_subset_image_orbitBoundary_of_isClosedMap (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y)
    [IsModHom G f] (hf : IsClosedMap f.left) :
    TauCeti.SchemeAction.orbitBoundary G (x ≫ f) ⊆
      f.left '' TauCeti.SchemeAction.orbitBoundary G x := by
  intro y hy
  rw [TauCeti.SchemeAction.orbitBoundary_def,
    ← image_orbitClosure_eq_orbitClosure_of_isClosedMap G x f hf,
    ← TauCeti.SchemeAction.image_orbit G x f] at hy
  obtain ⟨⟨p, hpcl, rfl⟩, hpnot⟩ := hy
  refine ⟨p, (TauCeti.SchemeAction.mem_orbitBoundary G x p).mpr ⟨hpcl, ?_⟩, rfl⟩
  exact fun hporb ↦ hpnot ⟨p, hporb, rfl⟩

/-- Under a closed equivariant morphism, removing the target orbit from the image of the source
orbit boundary yields the target orbit boundary. -/
theorem image_orbitBoundary_sdiff_orbit_eq_of_isClosedMap (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y)
    [IsModHom G f] (hf : IsClosedMap f.left) :
    (f.left '' TauCeti.SchemeAction.orbitBoundary G x) \ TauCeti.SchemeAction.orbit G (x ≫ f) =
      TauCeti.SchemeAction.orbitBoundary G (x ≫ f) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨⟨p, hp, rfl⟩, hy⟩
    refine (TauCeti.SchemeAction.mem_orbitBoundary G (x ≫ f) (f.left p)).mpr ⟨?_, hy⟩
    exact image_orbitClosure_subset_orbitClosure G x f
      ⟨p, TauCeti.SchemeAction.orbitBoundary_subset_orbitClosure G x hp, rfl⟩
  · intro y hy
    refine ⟨orbitBoundary_subset_image_orbitBoundary_of_isClosedMap G x f hf hy,
      ((TauCeti.SchemeAction.mem_orbitBoundary G (x ≫ f) y).mp hy).2⟩

/-- An equivariant morphism whose underlying map is a homeomorphism preserves orbit closures. -/
theorem image_orbitClosure_eq_orbitClosure_of_isHomeomorph (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y)
    [IsModHom G f] (hf : IsHomeomorph f.left) :
    f.left '' TauCeti.SchemeAction.orbitClosure G x =
      TauCeti.SchemeAction.orbitClosure G (x ≫ f) :=
  image_orbitClosure_eq_orbitClosure_of_isClosedMap G x f hf.isClosedMap

/-- An equivariant morphism whose underlying map is a homeomorphism preserves orbit boundaries. -/
theorem image_orbitBoundary_eq_orbitBoundary_of_isHomeomorph (x : 𝟙_ (Over S) ⟶ X) (f : X ⟶ Y)
    [IsModHom G f] (hf : IsHomeomorph f.left) :
    f.left '' TauCeti.SchemeAction.orbitBoundary G x =
      TauCeti.SchemeAction.orbitBoundary G (x ≫ f) :=
  Set.Subset.antisymm
    (image_orbitBoundary_subset_orbitBoundary_of_injective G x f hf.injective)
    (orbitBoundary_subset_image_orbitBoundary_of_isClosedMap G x f hf.isClosedMap)

end Monoid

section Group

variable [GrpObj G] [ModObj G X]

/-- Translating a base section by a global point of `G` leaves its orbit closure unchanged. -/
@[scoped simp]
theorem orbitClosure_smul (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    TauCeti.SchemeAction.orbitClosure G (g • x) = TauCeti.SchemeAction.orbitClosure G x := by
  rw [TauCeti.SchemeAction.orbitClosure_def, TauCeti.SchemeAction.orbitClosure_def,
    TauCeti.SchemeAction.orbit_smul]

/-- Translating a base section by a global point of `G` leaves its orbit boundary unchanged. -/
@[scoped simp]
theorem orbitBoundary_smul (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    TauCeti.SchemeAction.orbitBoundary G (g • x) = TauCeti.SchemeAction.orbitBoundary G x := by
  rw [TauCeti.SchemeAction.orbitBoundary_def, TauCeti.SchemeAction.orbitBoundary_def,
    orbitClosure_smul, TauCeti.SchemeAction.orbit_smul]

/-- The preimage of an orbit under translation by a global point equals the orbit. -/
@[scoped simp]
theorem preimage_translation_orbit (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    (TauCeti.translation X g).hom.left ⁻¹' TauCeti.SchemeAction.orbit G x =
      TauCeti.SchemeAction.orbit G x := by
  let := TauCeti.SchemeAction.translationMulAction G X
  simpa only [TauCeti.SchemeAction.translationMulAction_smul] using
    TauCeti.SchemeAction.preimage_smul_orbit g x

/-- The preimage of an orbit closure under translation by a global point equals the orbit
closure. -/
@[scoped simp]
theorem preimage_translation_orbitClosure (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    (TauCeti.translation X g).hom.left ⁻¹' TauCeti.SchemeAction.orbitClosure G x =
      TauCeti.SchemeAction.orbitClosure G x := by
  let e := Scheme.homeoOfIso ((Over.forget S).mapIso (TauCeti.translation X g))
  have himg : e '' TauCeti.SchemeAction.orbitClosure G x =
      TauCeti.SchemeAction.orbitClosure G x :=
    TauCeti.SchemeAction.image_translation_orbitClosure G g x
  exact (e.toEquiv.preimage_eq_iff_eq_image _ _).mpr himg.symm

/-- The preimage of an orbit boundary under translation by a global point equals the orbit
boundary. -/
@[scoped simp]
theorem preimage_translation_orbitBoundary (g : 𝟙_ (Over S) ⟶ G) (x : 𝟙_ (Over S) ⟶ X) :
    (TauCeti.translation X g).hom.left ⁻¹' TauCeti.SchemeAction.orbitBoundary G x =
      TauCeti.SchemeAction.orbitBoundary G x := by
  rw [TauCeti.SchemeAction.orbitBoundary_def, Set.preimage_sdiff,
    preimage_translation_orbitClosure, preimage_translation_orbit]

end Group

end SchemeOrbitDecomposition

/-! ### 2. General `MulAction.orbitSaturation` API -/

section OrbitSaturationAPI

section SMul

variable {G H : Type*} [SMul G H]

/-- Orbit saturation of `Z` is the union of all `G`-orbits of points in `Z`. -/
theorem orbitSaturation_eq_biUnion_orbit (Z : Set H) :
    MulAction.orbitSaturation G Z = ⋃ z ∈ Z, MulAction.orbit G z := by
  ext h
  simp only [MulAction.mem_orbitSaturation_iff, Set.mem_iUnion, exists_prop,
    MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, z, hz, heq⟩ ↦ ⟨z, hz, g, heq⟩, fun ⟨z, hz, g, heq⟩ ↦ ⟨g, z, hz, heq⟩⟩

/-- Orbit saturation of `Z` is the union of all translates `g • '' Z`. -/
theorem orbitSaturation_eq_iUnion_smul (Z : Set H) :
    MulAction.orbitSaturation G Z = ⋃ g : G, (fun x ↦ g • x) '' Z := by
  ext h
  simp only [MulAction.mem_orbitSaturation_iff, Set.mem_iUnion, Set.mem_image]

/-- Orbit saturation is monotone with respect to subset inclusion. -/
theorem orbitSaturation_mono {Z₁ Z₂ : Set H} (hZ : Z₁ ⊆ Z₂) :
    MulAction.orbitSaturation G Z₁ ⊆ MulAction.orbitSaturation G Z₂ := by
  intro h hh
  obtain ⟨g, z, hz, rfl⟩ := MulAction.mem_orbitSaturation_iff.mp hh
  exact MulAction.mem_orbitSaturation_iff.mpr ⟨g, z, hZ hz, rfl⟩

/-- Orbit saturation of the empty set is empty. -/
@[scoped simp]
theorem orbitSaturation_empty :
    MulAction.orbitSaturation G (∅ : Set H) = ∅ := by
  ext h
  simp

/-- Orbit saturation of a singleton `{z}` is the orbit of `z`. -/
theorem orbitSaturation_singleton (z : H) :
    MulAction.orbitSaturation G ({z} : Set H) = MulAction.orbit G z := by
  ext h
  simp [MulAction.mem_orbit_iff]

/-- Orbit saturation distributes over binary unions. -/
theorem orbitSaturation_union (Z₁ Z₂ : Set H) :
    MulAction.orbitSaturation G (Z₁ ∪ Z₂) =
      MulAction.orbitSaturation G Z₁ ∪ MulAction.orbitSaturation G Z₂ := by
  ext h
  simp only [MulAction.mem_orbitSaturation_iff, Set.mem_union]
  constructor
  · rintro ⟨g, z, hz | hz, rfl⟩
    · exact Or.inl ⟨g, z, hz, rfl⟩
    · exact Or.inr ⟨g, z, hz, rfl⟩
  · rintro (⟨g, z, hz, rfl⟩ | ⟨g, z, hz, rfl⟩)
    · exact ⟨g, z, Or.inl hz, rfl⟩
    · exact ⟨g, z, Or.inr hz, rfl⟩

/-- Orbit saturation distributes over arbitrary indexed unions. -/
theorem orbitSaturation_iUnion {I : Sort*} (Z : I → Set H) :
    MulAction.orbitSaturation G (⋃ i, Z i) = ⋃ i, MulAction.orbitSaturation G (Z i) := by
  ext h
  simp only [MulAction.mem_orbitSaturation_iff, Set.mem_iUnion]
  exact ⟨fun ⟨g, z, ⟨i, hz⟩, heq⟩ ↦ ⟨i, g, z, hz, heq⟩,
    fun ⟨i, g, z, hz, heq⟩ ↦ ⟨g, z, ⟨i, hz⟩, heq⟩⟩

/-- Orbit saturation of an intersection is contained in the intersection of saturations. -/
theorem orbitSaturation_inter_subset (Z₁ Z₂ : Set H) :
    MulAction.orbitSaturation G (Z₁ ∩ Z₂) ⊆
      MulAction.orbitSaturation G Z₁ ∩ MulAction.orbitSaturation G Z₂ :=
  Set.subset_inter (orbitSaturation_mono Set.inter_subset_left)
    (orbitSaturation_mono Set.inter_subset_right)

/-- Equivariant maps along a surjective map of acting types commute with orbit saturation. -/
theorem orbitSaturation_image_equivariant {G₁ G₂ H₁ H₂ : Type*} [SMul G₁ H₁] [SMul G₂ H₂]
    {φ : G₁ → G₂} (hφ : Function.Surjective φ) {f : H₁ → H₂}
    (hf : ∀ (g : G₁) (x : H₁), f (g • x) = φ g • f x) (Z : Set H₁) :
    MulAction.orbitSaturation G₂ (f '' Z) = f '' MulAction.orbitSaturation G₁ Z := by
  ext y
  simp only [MulAction.mem_orbitSaturation_iff, Set.mem_image]
  constructor
  · rintro ⟨g₂, _, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨g₁, rfl⟩ := hφ g₂
    exact ⟨g₁ • x, ⟨g₁, x, hx, rfl⟩, hf g₁ x⟩
  · rintro ⟨_, ⟨g₁, x, hx, rfl⟩, rfl⟩
    exact ⟨φ g₁, f x, ⟨x, hx, rfl⟩, (hf g₁ x).symm⟩

/-- Equivariant maps commute with `G`-orbit saturation. -/
theorem orbitSaturation_image_eq_of_equivariant {G H₁ H₂ : Type*} [SMul G H₁] [SMul G H₂]
    {f : H₁ → H₂} (hf : ∀ (g : G) (x : H₁), f (g • x) = g • f x) (Z : Set H₁) :
    MulAction.orbitSaturation G (f '' Z) = f '' MulAction.orbitSaturation G Z :=
  orbitSaturation_image_equivariant Function.surjective_id hf Z

end SMul

section Monoid

variable {G H : Type*} [Monoid G] [MulAction G H]

/-- Every subset is contained in its `G`-orbit saturation. -/
theorem subset_orbitSaturation (Z : Set H) :
    Z ⊆ MulAction.orbitSaturation G Z :=
  fun z hz ↦ MulAction.mem_orbitSaturation_iff.mpr ⟨1, z, hz, _root_.one_smul G z⟩

/-- A `G`-invariant subset equals its own `G`-orbit saturation. -/
theorem orbitSaturation_eq_self_of_isInvariantSet {Z : Set H}
    (hZ : PaperLib.MulAction.IsInvariantSet G Z) :
    MulAction.orbitSaturation G Z = Z := by
  refine Set.Subset.antisymm (fun h hh ↦ ?_) (subset_orbitSaturation Z)
  obtain ⟨g, z, hz, rfl⟩ := MulAction.mem_orbitSaturation_iff.mp hh
  exact hZ.smul_mem g hz

/-- `G`-orbit saturation is idempotent. -/
@[scoped simp]
theorem orbitSaturation_idempotent (Z : Set H) :
    MulAction.orbitSaturation G (MulAction.orbitSaturation G Z) =
      MulAction.orbitSaturation G Z :=
  orbitSaturation_eq_self_of_isInvariantSet (MulAction.isInvariantSet_orbitSaturation Z)

/-- A subset is `G`-invariant if and only if it equals its `G`-orbit saturation. -/
theorem isInvariantSet_iff_orbitSaturation_eq (Z : Set H) :
    PaperLib.MulAction.IsInvariantSet G Z ↔ MulAction.orbitSaturation G Z = Z :=
  ⟨orbitSaturation_eq_self_of_isInvariantSet,
    fun h ↦ h ▸ MulAction.isInvariantSet_orbitSaturation Z⟩

/-- Orbit saturation of the whole space is the whole space. -/
@[scoped simp]
theorem orbitSaturation_univ :
    MulAction.orbitSaturation G (Set.univ : Set H) = Set.univ :=
  orbitSaturation_eq_self_of_isInvariantSet PaperLib.MulAction.isInvariantSet_univ

end Monoid

section Group

variable {G H : Type*} [Group G] [MulAction G H]

/-- Intersection with a `G`-invariant set on the left commutes with orbit saturation. -/
theorem orbitSaturation_inter_invariant_left {Z₁ : Set H}
    (hZ₁ : PaperLib.MulAction.IsInvariantSet G Z₁) (Z₂ : Set H) :
    MulAction.orbitSaturation G (Z₁ ∩ Z₂) = Z₁ ∩ MulAction.orbitSaturation G Z₂ := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (orbitSaturation_inter_subset Z₁ Z₂).trans
      (Set.inter_subset_inter_left _ (orbitSaturation_eq_self_of_isInvariantSet hZ₁).subset)
  · rintro h ⟨hh₁, hh₂⟩
    obtain ⟨g, z, hz, rfl⟩ := MulAction.mem_orbitSaturation_iff.mp hh₂
    exact MulAction.mem_orbitSaturation_iff.mpr
      ⟨g, z, ⟨(hZ₁.smul_mem_iff g).mp hh₁, hz⟩, rfl⟩

/-- Set difference with a `G`-invariant set on the right commutes with orbit saturation. -/
theorem orbitSaturation_sdiff_invariant_right (Z₁ : Set H) {Z₂ : Set H}
    (hZ₂ : PaperLib.MulAction.IsInvariantSet G Z₂) :
    MulAction.orbitSaturation G (Z₁ \ Z₂) = MulAction.orbitSaturation G Z₁ \ Z₂ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro h hh
    obtain ⟨g, z, ⟨hz₁, hz₂⟩, rfl⟩ := MulAction.mem_orbitSaturation_iff.mp hh
    exact ⟨MulAction.mem_orbitSaturation_iff.mpr ⟨g, z, hz₁, rfl⟩,
      mt (hZ₂.smul_mem_iff g).mp hz₂⟩
  · rintro h ⟨hh₁, hh₂⟩
    obtain ⟨g, z, hz₁, rfl⟩ := MulAction.mem_orbitSaturation_iff.mp hh₁
    exact MulAction.mem_orbitSaturation_iff.mpr
      ⟨g, z, ⟨hz₁, mt (hZ₂.smul_mem g) hh₂⟩, rfl⟩

/-- Left translation fixes every orbit saturation setwise. -/
theorem image_smul_orbitSaturation (g : G) (Z : Set H) :
    (fun x ↦ g • x) '' MulAction.orbitSaturation G Z = MulAction.orbitSaturation G Z := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (MulAction.isInvariantSet_orbitSaturation Z).smul_mem g hx
  · intro x hx
    exact ⟨g⁻¹ • x, (MulAction.isInvariantSet_orbitSaturation Z).smul_mem g⁻¹ hx,
      smul_inv_smul g x⟩

/-- Preimage under left translation fixes every orbit saturation. -/
theorem preimage_smul_orbitSaturation (g : G) (Z : Set H) :
    (fun x ↦ g • x) ⁻¹' MulAction.orbitSaturation G Z = MulAction.orbitSaturation G Z :=
  (MulAction.isInvariantSet_orbitSaturation Z).preimage_smul g

/-- Orbit saturation absorbs left translation of the seed subset. -/
theorem orbitSaturation_image_smul (g : G) (Z : Set H) :
    MulAction.orbitSaturation G ((fun x ↦ g • x) '' Z) = MulAction.orbitSaturation G Z := by
  ext h
  simp only [MulAction.mem_orbitSaturation_iff, Set.mem_image]
  constructor
  · rintro ⟨g', _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨g' * g, z, hz, (smul_smul g' g z).symm⟩
  · rintro ⟨g', z, hz, rfl⟩
    exact ⟨g' * g⁻¹, g • z, ⟨z, hz, rfl⟩, by rw [smul_smul, inv_mul_cancel_right]⟩

/-- For any geometric quotient `π`, every orbit saturation is `π`-saturated. -/
theorem isSaturated_orbitSaturation_of_isGeometricQuotient {Y : Type*}
    {π : H → Y} (hπ : PaperLib.MulAction.IsGeometricQuotient G π) (Z : Set H) :
    PaperLib.Set.IsSaturated π (MulAction.orbitSaturation G Z) := by
  rw [PaperLib.Set.isSaturated_iff_preimage_image_eq]
  exact hπ.preimage_image_eq_of_isInvariantSet (MulAction.isInvariantSet_orbitSaturation Z)

/-- Along a geometric quotient `π`, the orbit saturation of `Z` equals `π ⁻¹' (π '' Z)`. -/
theorem orbitSaturation_eq_preimage_image_of_isGeometricQuotient {Y : Type*}
    {π : H → Y} (hπ : PaperLib.MulAction.IsGeometricQuotient G π) (Z : Set H) :
    MulAction.orbitSaturation G Z = π ⁻¹' (π '' Z) := by
  have himg : π '' MulAction.orbitSaturation G Z = π '' Z := by
    ext y
    simp only [Set.mem_image, MulAction.mem_orbitSaturation_iff]
    constructor
    · rintro ⟨_, ⟨g, z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (hπ.isInvariantMap.map_smul g z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, MulAction.mem_orbitSaturation_iff.mp (subset_orbitSaturation Z hz), rfl⟩
  rw [← himg]
  exact (hπ.preimage_image_eq_of_isInvariantSet (MulAction.isInvariantSet_orbitSaturation Z)).symm

end Group

section Topological

variable {G H : Type*} [TopologicalSpace H]

/-- Under continuous constant scalar multiplication by a group, the orbit saturation of an open
set is open. -/
theorem isOpen_orbitSaturation_of_isOpen [Group G] [MulAction G H] [ContinuousConstSMul G H]
    {Z : Set H} (hZ : IsOpen Z) :
    IsOpen (MulAction.orbitSaturation G Z) := by
  rw [orbitSaturation_eq_iUnion_smul]
  refine isOpen_iUnion fun g ↦ ?_
  simpa using (Homeomorph.smul g).isOpen_image.mpr hZ

/-- Under a continuous finite-group action, the orbit saturation of a closed set is closed. -/
theorem isClosed_orbitSaturation_of_finite [Group G] [Finite G] [MulAction G H]
    [ContinuousConstSMul G H] {Z : Set H} (hZ : IsClosed Z) :
    IsClosed (MulAction.orbitSaturation G Z) := by
  rw [orbitSaturation_eq_iUnion_smul]
  refine isClosed_iUnion_of_finite fun g ↦ ?_
  simpa using (Homeomorph.smul g).isClosed_image.mpr hZ

/-- Under a continuous monoid action, orbit saturation of a closure is contained in the closure
of the orbit saturation. -/
theorem orbitSaturation_closure_subset_closure_orbitSaturation [Monoid G] [MulAction G H]
    [ContinuousConstSMul G H] (Z : Set H) :
    MulAction.orbitSaturation G (closure Z) ⊆ closure (MulAction.orbitSaturation G Z) := by
  have hsub : closure Z ⊆ closure (MulAction.orbitSaturation G Z) :=
    closure_mono (subset_orbitSaturation Z)
  have hinv : PaperLib.MulAction.IsInvariantSet G (closure (MulAction.orbitSaturation G Z)) :=
    (MulAction.isInvariantSet_orbitSaturation Z).closure
  exact (orbitSaturation_mono hsub).trans (orbitSaturation_eq_self_of_isInvariantSet hinv).subset

/-- Under a continuous finite-group action, orbit saturation commutes with topological closure. -/
theorem orbitSaturation_closure_eq_closure_of_finite [Group G] [Finite G] [MulAction G H]
    [ContinuousConstSMul G H] (Z : Set H) :
    MulAction.orbitSaturation G (closure Z) = closure (MulAction.orbitSaturation G Z) := by
  refine Set.Subset.antisymm (orbitSaturation_closure_subset_closure_orbitSaturation Z) ?_
  exact (isClosed_orbitSaturation_of_finite isClosed_closure).closure_subset_iff.mpr
    (orbitSaturation_mono subset_closure)

/-- In a Noetherian space with a continuous group action, every constructible orbit is
locally closed. -/
theorem isLocallyClosed_orbit_of_noetherian [Group G] [MulAction G H]
    [ContinuousConstSMul G H] [TopologicalSpace.NoetherianSpace H] (x : H)
    (hcons : Topology.IsConstructible (MulAction.orbit G x)) :
    IsLocallyClosed (MulAction.orbit G x) :=
  TauCeti.isLocallyClosed_orbit_of_isConstructible x hcons

end Topological

end OrbitSaturationAPI

/-! ### 3. Unification of `TauCeti.SchemeAction` Orbits with `translationMulAction` & Saturation -/

section SchemeOrbitSaturationUnification

section OverArbitraryBase

variable {S : Scheme.{u}} (G : Over S) {X : Over S} [GrpObj G] [ModObj G X]

/-- The geometric orbit is invariant under `TauCeti.SchemeAction.translationMulAction`. -/
theorem isInvariantSet_translation_orbit (x : 𝟙_ (Over S) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    PaperLib.MulAction.IsInvariantSet (𝟙_ (Over S) ⟶ G) (TauCeti.SchemeAction.orbit G x) := by
  let := TauCeti.SchemeAction.translationMulAction G X
  rw [PaperLib.MulAction.isInvariantSet_iff_forall_preimage_smul]
  exact fun g ↦ TauCeti.SchemeAction.preimage_smul_orbit g x

/-- The orbit closure is invariant under `TauCeti.SchemeAction.translationMulAction`. -/
theorem isInvariantSet_translation_orbitClosure (x : 𝟙_ (Over S) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    PaperLib.MulAction.IsInvariantSet (𝟙_ (Over S) ⟶ G)
      (TauCeti.SchemeAction.orbitClosure G x) := by
  let := TauCeti.SchemeAction.translationMulAction G X
  have := TauCeti.SchemeAction.continuousConstSMul_translationMulAction (G := G) (X := X)
  rw [TauCeti.SchemeAction.orbitClosure_def]
  exact (isInvariantSet_translation_orbit G x).closure

/-- The orbit boundary is invariant under `TauCeti.SchemeAction.translationMulAction`. -/
theorem isInvariantSet_translation_orbitBoundary (x : 𝟙_ (Over S) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    PaperLib.MulAction.IsInvariantSet (𝟙_ (Over S) ⟶ G)
      (TauCeti.SchemeAction.orbitBoundary G x) := by
  let := TauCeti.SchemeAction.translationMulAction G X
  rw [TauCeti.SchemeAction.orbitBoundary_def]
  exact PaperLib.MulAction.IsInvariantSet.diff
    (isInvariantSet_translation_orbitClosure G x) (isInvariantSet_translation_orbit G x)

/-- Orbit saturation under `translationMulAction` fixes the geometric orbit. -/
@[scoped simp]
theorem orbitSaturation_translation_orbit_eq (x : 𝟙_ (Over S) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    MulAction.orbitSaturation (𝟙_ (Over S) ⟶ G) (TauCeti.SchemeAction.orbit G x) =
      TauCeti.SchemeAction.orbit G x := by
  let := TauCeti.SchemeAction.translationMulAction G X
  exact orbitSaturation_eq_self_of_isInvariantSet (isInvariantSet_translation_orbit G x)

/-- Orbit saturation under `translationMulAction` fixes the orbit closure. -/
@[scoped simp]
theorem orbitSaturation_translation_orbitClosure_eq (x : 𝟙_ (Over S) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    MulAction.orbitSaturation (𝟙_ (Over S) ⟶ G) (TauCeti.SchemeAction.orbitClosure G x) =
      TauCeti.SchemeAction.orbitClosure G x := by
  let := TauCeti.SchemeAction.translationMulAction G X
  exact orbitSaturation_eq_self_of_isInvariantSet (isInvariantSet_translation_orbitClosure G x)

/-- Orbit saturation under `translationMulAction` fixes the orbit boundary. -/
@[scoped simp]
theorem orbitSaturation_translation_orbitBoundary_eq (x : 𝟙_ (Over S) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    MulAction.orbitSaturation (𝟙_ (Over S) ⟶ G) (TauCeti.SchemeAction.orbitBoundary G x) =
      TauCeti.SchemeAction.orbitBoundary G x := by
  let := TauCeti.SchemeAction.translationMulAction G X
  exact orbitSaturation_eq_self_of_isInvariantSet (isInvariantSet_translation_orbitBoundary G x)

/-- Every `translationMulAction`-orbit of a point underlying a section lies in the geometric
orbit. -/
theorem translationMulAction_orbit_subset_schemeOrbit (x : 𝟙_ (Over S) ⟶ X)
    (a : (𝟙_ (Over S)).left) :
    let := TauCeti.SchemeAction.translationMulAction G X
    MulAction.orbit (𝟙_ (Over S) ⟶ G) (x.left a) ⊆ TauCeti.SchemeAction.orbit G x := by
  let := TauCeti.SchemeAction.translationMulAction G X
  dsimp only
  intro p hp
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hp
  rw [TauCeti.SchemeAction.translationMulAction_smul_apply]
  exact TauCeti.SchemeAction.smul_left_apply_mem_orbit G x g a

/-- Orbit saturation under `translationMulAction` of `{x.left a}` lies in the geometric orbit. -/
theorem orbitSaturation_translation_singleton_subset_schemeOrbit (x : 𝟙_ (Over S) ⟶ X)
    (a : (𝟙_ (Over S)).left) :
    let := TauCeti.SchemeAction.translationMulAction G X
    MulAction.orbitSaturation (𝟙_ (Over S) ⟶ G) {x.left a} ⊆
      TauCeti.SchemeAction.orbit G x := by
  let := TauCeti.SchemeAction.translationMulAction G X
  dsimp only
  rw [orbitSaturation_singleton]
  exact translationMulAction_orbit_subset_schemeOrbit G x a

end OverArbitraryBase

section OverAlgClosedField

variable {k : Type u} [Field k] [IsAlgClosed k] (G : Over (Spec (.of k)))
  {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]

/-- Over an algebraically closed field with `G` locally of finite type, the closed points of the
geometric orbit coincide with the `translationMulAction`-orbit of the base rational point. -/
theorem schemeOrbit_inter_closedPoints_eq_translationOrbit [LocallyOfFiniteType G.hom]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    TauCeti.SchemeAction.orbit G x ∩ closedPoints X.left =
      MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ G) (x.left (IsLocalRing.closedPoint k)) := by
  let := TauCeti.SchemeAction.translationMulAction G X
  dsimp only
  let a₀ : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  change TauCeti.SchemeAction.orbit G x ∩ closedPoints X.left =
    MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ G) (x.left a₀)
  rw [TauCeti.SchemeAction.orbit_inter_closedPoints]
  refine Set.Subset.antisymm ?_ ?_
  · rw [Set.iUnion_subset_iff]
    rintro g _ ⟨a, rfl⟩
    obtain rfl : a = a₀ := Subsingleton.elim (α := Spec (.of k)) _ _
    rw [← TauCeti.SchemeAction.translationMulAction_smul_apply]
    exact MulAction.mem_orbit _ g
  · rintro _ ⟨g, rfl⟩
    dsimp only
    rw [TauCeti.SchemeAction.translationMulAction_smul_apply]
    exact Set.mem_iUnion.mpr ⟨g, a₀, rfl⟩

/-- Over an algebraically closed field with `G` and `X` of finite type, the closure of the
`translationMulAction`-orbit of the base rational point equals `orbitClosure G x`. -/
theorem closure_translationOrbit_eq_schemeOrbitClosure [LocallyOfFiniteType G.hom]
    [CompactSpace G.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    closure (MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ G)
      (x.left (IsLocalRing.closedPoint k))) =
      TauCeti.SchemeAction.orbitClosure G x := by
  let := TauCeti.SchemeAction.translationMulAction G X
  dsimp only
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let a₀ : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  have hinter : TauCeti.SchemeAction.orbit G x ∩ closedPoints X.left =
      MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ G) (x.left a₀) :=
    schemeOrbit_inter_closedPoints_eq_translationOrbit G x
  change closure (MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ G) (x.left a₀)) =
    TauCeti.SchemeAction.orbitClosure G x
  rw [← hinter,
    JacobsonSpace.closure_inter_closedPoints_eq_closure
      (TauCeti.SchemeAction.isLocallyClosed_orbit G x),
    TauCeti.SchemeAction.orbitClosure_def]

/-- Closure of the `translationMulAction`-orbit saturation of `{x.left (closedPoint k)}` equals
`orbitClosure G x`. -/
theorem closure_orbitSaturation_closedPoint_eq_schemeOrbitClosure [LocallyOfFiniteType G.hom]
    [CompactSpace G.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    let := TauCeti.SchemeAction.translationMulAction G X
    closure (MulAction.orbitSaturation (𝟙_ (Over (Spec (.of k))) ⟶ G)
      {x.left (IsLocalRing.closedPoint k)}) =
      TauCeti.SchemeAction.orbitClosure G x := by
  let := TauCeti.SchemeAction.translationMulAction G X
  dsimp only
  let a₀ : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  change closure (MulAction.orbitSaturation (𝟙_ (Over (Spec (.of k))) ⟶ G) {x.left a₀}) =
    TauCeti.SchemeAction.orbitClosure G x
  rw [orbitSaturation_singleton]
  exact closure_translationOrbit_eq_schemeOrbitClosure G x

/-- A closed `translationMulAction`-invariant subset contains `orbitClosure G y` if and only if
it contains the point `y.left a`. -/
theorem orbitClosure_subset_iff_of_isClosed_isInvariantSet [LocallyOfFiniteType G.hom]
    {Z : Set X.left} (hZ : IsClosed Z)
    (hinv : let := TauCeti.SchemeAction.translationMulAction G X
      PaperLib.MulAction.IsInvariantSet (𝟙_ (Over (Spec (.of k))) ⟶ G) Z)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ X) (a : (𝟙_ (Over (Spec (.of k)))).left) :
    TauCeti.SchemeAction.orbitClosure G y ⊆ Z ↔ y.left a ∈ Z := by
  let := TauCeti.SchemeAction.translationMulAction G X
  refine TauCeti.SchemeAction.orbitClosure_subset_iff_of_isClosed G hZ (fun g p hp ↦ ?_) y a
  rw [← TauCeti.SchemeAction.translationMulAction_smul]
  exact hinv.smul_mem g hp

/-- Every nonempty closed `translationMulAction`-invariant subset contains a closed orbit of a
rational point. -/
theorem exists_isClosed_orbit_subset_of_isClosed_isInvariantSet [LocallyOfFiniteType G.hom]
    [CompactSpace G.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    {Z : Set X.left} (hZ : IsClosed Z) (hne : Z.Nonempty)
    (hinv : let := TauCeti.SchemeAction.translationMulAction G X
      PaperLib.MulAction.IsInvariantSet (𝟙_ (Over (Spec (.of k))) ⟶ G) Z) :
    ∃ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      IsClosed (TauCeti.SchemeAction.orbit G y) ∧ TauCeti.SchemeAction.orbit G y ⊆ Z := by
  let := TauCeti.SchemeAction.translationMulAction G X
  refine TauCeti.SchemeAction.exists_isClosed_orbit_subset_of_isClosed G hZ hne
    (fun g p hp ↦ ?_)
  rw [← TauCeti.SchemeAction.translationMulAction_smul]
  exact hinv.smul_mem g hp

/-- Over an algebraically closed field with `G` and `X` of finite type, both `orbit G x` and
`orbitBoundary G x` are topologically constructible. -/
theorem isTopConstructible_schemeOrbit [LocallyOfFiniteType G.hom] [CompactSpace G.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Topology.IsTopConstructible (TauCeti.SchemeAction.orbit G x) :=
  (TauCeti.SchemeAction.isLocallyClosed_orbit G x).isTopConstructible

/-- Over an algebraically closed field with `G` and `X` of finite type, `orbitBoundary G x` is
topologically constructible (indeed closed). -/
theorem isTopConstructible_schemeOrbitBoundary [LocallyOfFiniteType G.hom] [CompactSpace G.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Topology.IsTopConstructible (TauCeti.SchemeAction.orbitBoundary G x) :=
  (TauCeti.SchemeAction.isClosed_orbitBoundary G x).isTopConstructible

end OverAlgClosedField

end SchemeOrbitSaturationUnification

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses

/-- Concrete non-vacuity and separation witness for `MulAction.orbitSaturation` on `ℝ` under the
sign action of `ℤˣ`: `(1, 2)` saturates to `(-2, -1) ∪ (1, 2)` (which is open, fixed by
saturation, and `ℤˣ`-translation invariant), while `{1}` is not `ℤˣ`-invariant and strictly
enlarges to `{-1, 1}`. -/
theorem affineOrbit_saturation_witness :
    MulAction.orbitSaturation ℤˣ (Set.Ioo (1 : ℝ) 2) = Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2 ∧
      MulAction.orbitSaturation ℤˣ (MulAction.orbitSaturation ℤˣ (Set.Ioo (1 : ℝ) 2)) =
        Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2 ∧
      ((fun x : ℝ ↦ (-1 : ℤˣ) • x) '' MulAction.orbitSaturation ℤˣ (Set.Ioo (1 : ℝ) 2)) =
        MulAction.orbitSaturation ℤˣ (Set.Ioo (1 : ℝ) 2) ∧
      IsOpen (MulAction.orbitSaturation ℤˣ (Set.Ioo (1 : ℝ) 2)) ∧
      MulAction.orbitSaturation ℤˣ ({(1 : ℝ)} : Set ℝ) = {(-1 : ℝ), 1} ∧
      ¬ PaperLib.MulAction.IsInvariantSet ℤˣ ({(1 : ℝ)} : Set ℝ) ∧
      ({(1 : ℝ)} : Set ℝ) ≠ MulAction.orbitSaturation ℤˣ ({(1 : ℝ)} : Set ℝ) := by
  have hIoo : MulAction.orbitSaturation ℤˣ (Set.Ioo (1 : ℝ) 2) =
      Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2 := by
    ext x
    simp only [MulAction.mem_orbitSaturation_iff, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨u, z, ⟨hz1, hz2⟩, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inr ⟨by simpa using hz1, by simpa using hz2⟩
      · exact Or.inl ⟨by simp [Units.smul_def]; linarith, by simp [Units.smul_def]; linarith⟩
    · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · exact ⟨-1, -x, ⟨by linarith, by linarith⟩, by simp [Units.smul_def]⟩
      · exact ⟨1, x, ⟨hx1, hx2⟩, _root_.one_smul _ _⟩
  have hsing : MulAction.orbitSaturation ℤˣ ({(1 : ℝ)} : Set ℝ) = {(-1 : ℝ), 1} := by
    ext x
    simp only [MulAction.mem_orbitSaturation_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨u, z, rfl, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]
    · rintro (rfl | rfl)
      · exact ⟨-1, 1, rfl, by simp [Units.smul_def]⟩
      · exact ⟨1, 1, rfl, _root_.one_smul _ _⟩
  have hnotinv : ¬ PaperLib.MulAction.IsInvariantSet ℤˣ ({(1 : ℝ)} : Set ℝ) := by
    intro hinv
    have hmem : (-1 : ℤˣ) • (1 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) :=
      hinv (-1) (Set.mem_singleton 1)
    simp only [Set.mem_singleton_iff, Units.smul_def, Units.val_neg, Units.val_one,
      neg_smul, _root_.one_smul] at hmem
    norm_num at hmem
  have hne : ({(1 : ℝ)} : Set ℝ) ≠ MulAction.orbitSaturation ℤˣ ({(1 : ℝ)} : Set ℝ) := by
    intro heq
    have hneg1 : (-1 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) := by
      rw [heq, hsing]
      exact Set.mem_insert (-1) {1}
    rw [Set.mem_singleton_iff] at hneg1
    norm_num at hneg1
  refine ⟨hIoo, ?_, image_smul_orbitSaturation (-1) _, ?_, hsing, hnotinv, hne⟩
  · rw [orbitSaturation_idempotent, hIoo]
  · exact isOpen_orbitSaturation_of_isOpen isOpen_Ioo

/-- Concrete non-vacuity and separation witness for `MulAction.orbitSaturation` on `ℝ` under
`Multiplicative (ZMod 2)` via `MulAction.zmodTwoSignMulAction`. -/
theorem zmodTwo_orbitSaturation_witness :
    let := MulAction.zmodTwoSignMulAction
    MulAction.orbitSaturation (Multiplicative (ZMod 2)) (Set.Ioo (1 : ℝ) 2) =
        Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2 ∧
      MulAction.orbitSaturation (Multiplicative (ZMod 2)) ({(1 : ℝ)} : Set ℝ) = {(-1 : ℝ), 1} ∧
      ¬ PaperLib.MulAction.IsInvariantSet (Multiplicative (ZMod 2)) ({(1 : ℝ)} : Set ℝ) := by
  let := MulAction.zmodTwoSignMulAction
  have hIoo : MulAction.orbitSaturation (Multiplicative (ZMod 2)) (Set.Ioo (1 : ℝ) 2) =
      Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2 := by
    ext x
    simp only [MulAction.mem_orbitSaturation_iff, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨g, z, ⟨hz1, hz2⟩, rfl⟩
      have hact : g • z = MulAction.zmodTwoSignAct g z := rfl
      rw [hact, MulAction.zmodTwoSignAct_apply]
      split_ifs
      · exact Or.inr ⟨hz1, hz2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), -x, ⟨by linarith, by linarith⟩, ?_⟩
        change MulAction.zmodTwoSignAct (Multiplicative.ofAdd (1 : ZMod 2)) (-x) = x
        rw [MulAction.zmodTwoSignAct_apply, toAdd_ofAdd]
        simp
      · refine ⟨1, x, ⟨hx1, hx2⟩, _root_.one_smul _ _⟩
  have hsing :
      MulAction.orbitSaturation (Multiplicative (ZMod 2)) ({(1 : ℝ)} : Set ℝ) = {(-1 : ℝ), 1} := by
    ext x
    simp only [MulAction.mem_orbitSaturation_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨g, z, rfl, rfl⟩
      change MulAction.zmodTwoSignAct g 1 = -1 ∨ MulAction.zmodTwoSignAct g 1 = 1
      rw [MulAction.zmodTwoSignAct_apply]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), 1, rfl, ?_⟩
        change MulAction.zmodTwoSignAct (Multiplicative.ofAdd (1 : ZMod 2)) 1 = -1
        rw [MulAction.zmodTwoSignAct_apply, toAdd_ofAdd]
        simp
      · exact ⟨1, 1, rfl, _root_.one_smul _ _⟩
  have hnotinv :
      ¬ PaperLib.MulAction.IsInvariantSet (Multiplicative (ZMod 2)) ({(1 : ℝ)} : Set ℝ) := by
    intro hinv
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) • (1 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) :=
      hinv (Multiplicative.ofAdd (1 : ZMod 2)) (Set.mem_singleton 1)
    change MulAction.zmodTwoSignAct (Multiplicative.ofAdd (1 : ZMod 2)) 1 ∈ _ at hmem
    rw [MulAction.zmodTwoSignAct_apply, toAdd_ofAdd] at hmem
    simp only [one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at hmem
    norm_num at hmem
  exact ⟨hIoo, hsing, hnotinv⟩

section SchemeWitnessHelpers

open scoped TensorProduct

private noncomputable def scalingCoaction (k : Type u) [Field k] :
    Polynomial k →ₐ[k] MonoidAlgebra k (Multiplicative ℤ) ⊗[k] Polynomial k :=
  Polynomial.aeval
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) ⊗ₜ[k] Polynomial.X)

private lemma scalingCoaction_X (k : Type u) [Field k] :
    scalingCoaction k Polynomial.X =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) ⊗ₜ[k] Polynomial.X := by
  simp [scalingCoaction]

private lemma scalingCoaction_counit (k : Type u) [Field k] :
    (Algebra.TensorProduct.lid k (Polynomial k)).toAlgHom.comp
      ((Algebra.TensorProduct.map
          (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℤ)))
          (AlgHom.id k (Polynomial k))).comp (scalingCoaction k)) =
      AlgHom.id k (Polynomial k) := by
  apply Polynomial.algHom_ext
  simp [scalingCoaction_X]

private lemma scalingCoaction_coassoc (k : Type u) [Field k] :
    (Algebra.TensorProduct.assoc k k k (MonoidAlgebra k (Multiplicative ℤ))
        (MonoidAlgebra k (Multiplicative ℤ)) (Polynomial k)).toAlgHom.comp
      ((Algebra.TensorProduct.map
          (Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative ℤ)))
          (AlgHom.id k (Polynomial k))).comp (scalingCoaction k)) =
      (Algebra.TensorProduct.map (AlgHom.id k (MonoidAlgebra k (Multiplicative ℤ)))
          (scalingCoaction k)).comp (scalingCoaction k) := by
  apply Polynomial.algHom_ext
  have hcomul : Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative ℤ))
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) :=
    (MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k)
      (Multiplicative.ofAdd (1 : ℤ))).comul_eq_tmul_self
  simp [scalingCoaction_X, hcomul]

@[instance_reducible]
private noncomputable def gmOpModObjAffineLine (k : Type u) [Field k] :
    ModObj (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
      (Opposite.op (CommAlgCat.of k (Polynomial k))) where
  smul := (CommAlgCat.ofHom (scalingCoaction k)).op
  one_smul := by
    simp only [selfLeftAction_actionUnitIso]
    rw [← cancel_epi (λ_ (Opposite.op (CommAlgCat.of k (Polynomial k)))).inv, Iso.inv_hom_id]
    exact Quiver.Hom.unop_inj (CommAlgCat.hom_ext (scalingCoaction_counit k))
  mul_smul := by
    simp only [selfLeftAction_actionAssocIso]
    rw [← cancel_epi (α_ (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
      (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
      (Opposite.op (CommAlgCat.of k (Polynomial k)))).inv, Iso.inv_hom_id_assoc]
    exact Quiver.Hom.unop_inj (CommAlgCat.hom_ext (scalingCoaction_coassoc k))

private noncomputable abbrev gmSchemeOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  ((hopfSpec (.of k)).obj
    (Opposite.op (CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))).X

private noncomputable abbrev affineLineSchemeOver (k : Type u) [Field k] :
    Over (Spec (.of k)) :=
  (algSpec (.of k)).obj (Opposite.op (CommAlgCat.of k (Polynomial k)))

@[instance_reducible]
private noncomputable def gmAffineLineModObj (k : Type u) [Field k] :
    ModObj (gmSchemeOver k) (affineLineSchemeOver k) :=
  let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
  let _ := gmOpModObjAffineLine k
  (algSpec (.of k)).modObjObj
    (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
    (Opposite.op (CommAlgCat.of k (Polynomial k)))

private lemma finiteType_monoidAlgebra_int (k : Type u) [Field k] :
    Algebra.FiniteType k (MonoidAlgebra k (Multiplicative ℤ)) := by
  classical
  let S : Set (Multiplicative ℤ) :=
    {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)}
  have hS : Submonoid.closure S = ⊤ := by
    rw [eq_top_iff]
    intro m _
    suffices ∀ z : ℤ, Multiplicative.ofAdd z ∈ Submonoid.closure S by
      simpa using this (Multiplicative.toAdd m)
    intro z
    induction z using Int.induction_on with
    | zero => exact Submonoid.one_mem _
    | succ n ih =>
      have hsub : Multiplicative.ofAdd ((n : ℤ) + 1) =
          Multiplicative.ofAdd (n : ℤ) * Multiplicative.ofAdd (1 : ℤ) := by
        simp [ofAdd_add]
      rw [hsub]
      exact Submonoid.mul_mem _ ih (Submonoid.subset_closure (by simp [S]))
    | pred n ih =>
      have hsub : Multiplicative.ofAdd (-(n : ℤ) - 1) =
          Multiplicative.ofAdd (-(n : ℤ)) * Multiplicative.ofAdd (-1 : ℤ) := by
        simp [ofAdd_add, sub_eq_add_neg]
      rw [hsub]
      exact Submonoid.mul_mem _ ih (Submonoid.subset_closure (by simp [S]))
  let s : Finset (MonoidAlgebra k (Multiplicative ℤ)) :=
    {MonoidAlgebra.of k (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)),
      MonoidAlgebra.of k (Multiplicative ℤ) (Multiplicative.ofAdd (-1 : ℤ))}
  have hsurj_S : Function.Surjective
      (MvPolynomial.aeval fun t : S ↦ MonoidAlgebra.of k (Multiplicative ℤ) t.1 :
        MvPolynomial S k →ₐ[k] MonoidAlgebra k (Multiplicative ℤ)) :=
    MonoidAlgebra.mvPolynomial_aeval_of_surjective_of_closure hS
  let idx : S → {x : MonoidAlgebra k (Multiplicative ℤ) // x ∈ s} := fun t ↦
    ⟨MonoidAlgebra.of k (Multiplicative ℤ) t.1, by
      rcases t.2 with ht | ht
      · simp [s, ht]
      · simp [s, Set.mem_singleton_iff.mp ht, ofAdd_neg]⟩
  refine Algebra.FiniteType.iff_quotient_mvPolynomial.mpr ⟨s, ?_⟩
  refine ⟨(MvPolynomial.aeval fun x : {x // x ∈ s} ↦ x.1), fun y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hsurj_S y
  refine ⟨MvPolynomial.rename idx p, ?_⟩
  change MvPolynomial.aeval (fun x : {x // x ∈ s} ↦ x.1) (MvPolynomial.rename idx p) = _
  rw [MvPolynomial.aeval_rename]
  rfl

end SchemeWitnessHelpers

/-- Concrete nontrivial `TauCeti.SchemeAction` witness over any algebraically closed field `k`:
for `𝔾_{m, k}` scaling `𝔸¹_k`, the rational point `1` has a nonempty, open, dense, non-closed
orbit `D(X)` whose orbit boundary is nonempty (containing the origin `(X)`) and whose orbit
saturation and closed-point closure match `orbitClosure`, while the origin `0` has a closed
orbit with empty boundary inside the boundary of the open orbit. -/
theorem exists_nontrivial_schemeOrbit_boundary_saturation_witness
    (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ (G : Over (Spec (.of k))) (X : Over (Spec (.of k)))
      (_ : GrpObj G) (_ : ModObj G X)
      (_ : LocallyOfFiniteType G.hom) (_ : CompactSpace G.left)
      (_ : LocallyOfFiniteType X.hom) (_ : CompactSpace X.left)
      (x y : 𝟙_ (Over (Spec (.of k))) ⟶ X),
      let := TauCeti.SchemeAction.translationMulAction G X
      (TauCeti.SchemeAction.orbit G x).Nonempty ∧
      (TauCeti.SchemeAction.orbitBoundary G x).Nonempty ∧
      ¬ IsClosed (TauCeti.SchemeAction.orbit G x) ∧
      IsOpen (TauCeti.SchemeAction.orbit G x) ∧
      TauCeti.SchemeAction.orbitClosure G x = Set.univ ∧
      y.left (IsLocalRing.closedPoint k) ∈ TauCeti.SchemeAction.orbitBoundary G x ∧
      IsClosed (TauCeti.SchemeAction.orbit G y) ∧
      TauCeti.SchemeAction.orbitBoundary G y = ∅ ∧
      MulAction.orbitSaturation (𝟙_ (Over (Spec (.of k))) ⟶ G)
        (TauCeti.SchemeAction.orbit G x) = TauCeti.SchemeAction.orbit G x ∧
      MulAction.orbitSaturation (𝟙_ (Over (Spec (.of k))) ⟶ G)
        (TauCeti.SchemeAction.orbitBoundary G x) = TauCeti.SchemeAction.orbitBoundary G x ∧
      closure (MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ G)
        (x.left (IsLocalRing.closedPoint k))) = TauCeti.SchemeAction.orbitClosure G x := by
  let G := gmSchemeOver k
  let X := affineLineSchemeOver k
  let _ : GrpObj G :=
    ((hopfSpec (.of k)).obj
      (Opposite.op (CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))).grp
  let _ : ModObj G X := gmAffineLineModObj k
  have hFTG : Algebra.FiniteType k (MonoidAlgebra k (Multiplicative ℤ)) :=
    finiteType_monoidAlgebra_int k
  have hLFTG : LocallyOfFiniteType G.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k (MonoidAlgebra k (Multiplicative ℤ)))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr hFTG
  have hCmpG : CompactSpace G.left :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (MonoidAlgebra k (Multiplicative ℤ))))
  have hLFTX : LocallyOfFiniteType X.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hCmpX : CompactSpace X.left :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (Polynomial k)))
  let _ : (algSpec (.of k)).Monoidal := braidedAlgSpec.toMonoidal
  let x : 𝟙_ (Over (Spec (.of k))) ⟶ X :=
    Functor.LaxMonoidal.ε (algSpec (.of k)) ≫
      (algSpec (.of k)).map (CommAlgCat.ofHom (Polynomial.aeval (1 : k))).op
  let y : 𝟙_ (Over (Spec (.of k))) ⟶ X :=
    Functor.LaxMonoidal.ε (algSpec (.of k)) ≫
      (algSpec (.of k)).map (CommAlgCat.ofHom (Polynomial.aeval (0 : k))).op
  have horb_x : TauCeti.SchemeAction.orbit G x =
      (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) :
        Set (PrimeSpectrum (Polynomial k))) := by
    let _ := gmOpModObjAffineLine k
    let x' : 𝟙_ (CommAlgCat k)ᵒᵖ ⟶ Opposite.op (CommAlgCat.of k (Polynomial k)) :=
      (CommAlgCat.ofHom (Polynomial.aeval (1 : k))).op
    have horb := ((algSpec (.of k)).map_orbitMap
      (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
      (Opposite.op (CommAlgCat.of k (Polynomial k))) x').symm
    have hm : TauCeti.orbitMap
        (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ)))) x' =
        lift (𝟙 (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ)))))
          (toUnit _ ≫ x') ≫ (CommAlgCat.ofHom (scalingCoaction k)).op := by
      rw [← Category.id_comp (TauCeti.orbitMap _ x'), TauCeti.comp_orbitMap, Hom.smul_def]
      rfl
    let φ : Polynomial k →ₐ[k] MonoidAlgebra k (Multiplicative ℤ) :=
      (Algebra.TensorProduct.rid k k (MonoidAlgebra k (Multiplicative ℤ))).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k _) (Polynomial.aeval (1 : k))).comp
          (scalingCoaction k))
    have hop : (TauCeti.orbitMap
        (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ)))) x').unop.hom =
        φ := by
      apply AlgHom.ext; intro a
      rw [hm]
      simp only [unop_comp, CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply, φ]
      have hlift : (lift (𝟙 (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ)))))
          (toUnit _ ≫ x')).unop.hom =
          (Algebra.TensorProduct.rid k k (MonoidAlgebra k (Multiplicative ℤ))).toAlgHom.comp
            (Algebra.TensorProduct.map (AlgHom.id k _) (Polynomial.aeval (1 : k))) := by
        apply Algebra.TensorProduct.ext'; intro h b
        have h1 : (lift (𝟙 (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ)))))
            (toUnit _ ≫ x')).unop.hom (h ⊗ₜ[k] 1) = h := by
          simp only [unop_tensorObj, CommAlgCat.coe_tensorObj, CommAlgCat.lift_unop_hom,
            unop_id, CommAlgCat.hom_id, unop_comp, unop_tensorUnit, CommAlgCat.hom_comp,
            CommAlgCat.coe_tensorUnit, CommAlgCat.toUnit_unop_hom, Algebra.TensorProduct.lift_tmul,
            AlgHom.coe_id, id_eq, map_one, _root_.mul_one]
        have h2 : (lift (𝟙 (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ)))))
            (toUnit _ ≫ x')).unop.hom (1 ⊗ₜ[k] b) =
            algebraMap k (MonoidAlgebra k (Multiplicative ℤ)) (Polynomial.aeval (1 : k) b) := by
          simp [x']
        have htmul : h ⊗ₜ[k] b =
            (h ⊗ₜ[k] (1 : Polynomial k)) *
              ((1 : MonoidAlgebra k (Multiplicative ℤ)) ⊗ₜ[k] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
        rw [htmul, map_mul, h1, h2]
        simp [Algebra.smul_def, mul_comm]
      exact DFunLike.congr_fun hlift (scalingCoaction k a)
    have hring : ((commAlgCatEquivUnder (.of k)).functor.map
        (TauCeti.orbitMap
          (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ)))) x').unop).right =
        CommRingCat.ofHom φ.toRingHom := by
      ext a
      exact DFunLike.congr_fun hop a
    have horb_range : TauCeti.SchemeAction.orbit G x =
        Set.range (PrimeSpectrum.comap φ.toRingHom) := by
      have hr : Set.range (TauCeti.orbitMap G x).left =
          Set.range ((algSpec (.of k)).map
            (TauCeti.orbitMap (Opposite.op (CommAlgCat.of k
              (MonoidAlgebra k (Multiplicative ℤ)))) x')).left :=
        congrArg (fun m ↦ Set.range m.left) horb
      rw [TauCeti.SchemeAction.orbit_def, hr, algSpec_map_left, hring]
      rfl
    let e : LaurentPolynomial k ≃ₐ[k] MonoidAlgebra k (Multiplicative ℤ) :=
      AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ
    have hφ : φ.toRingHom =
        e.toRingHom.comp (algebraMap (Polynomial k) (LaurentPolynomial k)) := by
      apply Polynomial.ringHom_ext
      · intro c
        change φ (Polynomial.C c) = e (Polynomial.toLaurent (Polynomial.C c))
        rw [Polynomial.toLaurent_C, ← Polynomial.algebraMap_eq, AlgHom.commutes,
          LaurentPolynomial.C_eq_algebraMap, AlgEquiv.commutes]
      · change φ Polynomial.X = e (Polynomial.toLaurent Polynomial.X)
        rw [Polynomial.toLaurent_X]
        change (Algebra.TensorProduct.rid k k (MonoidAlgebra k (Multiplicative ℤ)))
          ((Algebra.TensorProduct.map (AlgHom.id k _) (Polynomial.aeval (1 : k)))
            (scalingCoaction k Polynomial.X)) = e (LaurentPolynomial.T 1)
        rw [scalingCoaction_X]
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Polynomial.aeval_X,
          Algebra.TensorProduct.rid_tmul, _root_.one_smul]
        exact (AddMonoidAlgebra.toMultiplicativeAlgEquiv_single (R := k) (A := k) (M := ℤ)
          (1 : ℤ) (1 : k)).symm
    have hsurj : Function.Surjective (PrimeSpectrum.comap e.toRingHom) := fun 𝔭 ↦
      ⟨PrimeSpectrum.comap e.symm.toRingHom 𝔭, by ext a; simp⟩
    rw [horb_range, hφ, PrimeSpectrum.comap_comp, Set.range_comp, hsurj.range_eq, Set.image_univ,
      PrimeSpectrum.localization_away_comap_range (LaurentPolynomial k)
        (Polynomial.X : Polynomial k)]
  have horb_x_open : IsOpen (TauCeti.SchemeAction.orbit G x) := by
    rw [horb_x]
    exact (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)).isOpen
  have horb_x_ne : (TauCeti.SchemeAction.orbit G x).Nonempty := by
    let a₀ : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
    refine ⟨x.left a₀, ?_⟩
    simpa only [_root_.one_smul] using
      TauCeti.SchemeAction.smul_left_apply_mem_orbit G x (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) a₀
  have hcl_x : TauCeti.SchemeAction.orbitClosure G x = Set.univ := by
    rw [TauCeti.SchemeAction.orbitClosure_def]
    have : IrreducibleSpace X.left :=
      inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Polynomial k)))
    exact (horb_x_open.dense horb_x_ne).closure_eq
  have hy_not : y.left (IsLocalRing.closedPoint k) ∉ TauCeti.SchemeAction.orbit G x := by
    rw [horb_x]
    intro hy
    have hX_not : (Polynomial.X : Polynomial k) ∉
        (y.left (IsLocalRing.closedPoint k) : PrimeSpectrum (Polynomial k)).asIdeal := hy
    have hy_eval : (y.left (IsLocalRing.closedPoint k) : PrimeSpectrum (Polynomial k)) =
        PrimeSpectrum.comap (Polynomial.aeval (0 : k)).toRingHom
          (IsLocalRing.closedPoint k) := by
      have hε_pt : (Functor.LaxMonoidal.ε (algSpec (.of k))).left (IsLocalRing.closedPoint k) =
          IsLocalRing.closedPoint k :=
        Subsingleton.elim (α := Spec (.of k)) _ _
      change ((algSpec (.of k)).map (CommAlgCat.ofHom (Polynomial.aeval (0 : k))).op).left
        ((Functor.LaxMonoidal.ε (algSpec (.of k))).left (IsLocalRing.closedPoint k)) = _
      rw [hε_pt, algSpec_map_left]
      rfl
    apply hX_not
    rw [hy_eval]
    change (Polynomial.aeval (0 : k)) Polynomial.X ∈ (IsLocalRing.closedPoint k).asIdeal
    simp
  have hy_bdry : y.left (IsLocalRing.closedPoint k) ∈ TauCeti.SchemeAction.orbitBoundary G x :=
    (TauCeti.SchemeAction.mem_orbitBoundary G x _).mpr ⟨hcl_x ▸ Set.mem_univ _, hy_not⟩
  have hbdry_ne : (TauCeti.SchemeAction.orbitBoundary G x).Nonempty := ⟨_, hy_bdry⟩
  have hnot_closed : ¬ IsClosed (TauCeti.SchemeAction.orbit G x) := by
    rw [TauCeti.SchemeAction.isClosed_orbit_iff_orbitBoundary_eq_empty]
    exact hbdry_ne.ne_empty
  have hy_smul : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • y = y := by
    intro g
    let _ := gmOpModObjAffineLine k
    let g₀ : 𝟙_ (Over (Spec (.of k))) ⟶
        (algSpec (.of k)).obj (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
          :=
      g
    have hg_eq : (algSpec (.of k)).map ((algSpec.fullyFaithful (R := .of k)).preimage
        (Functor.OplaxMonoidal.η (algSpec (.of k)) ≫ g₀)) =
        Functor.OplaxMonoidal.η (algSpec (.of k)) ≫ g₀ :=
      Functor.FullyFaithful.map_preimage _ _
    let gAlg : MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] k :=
      ((algSpec.fullyFaithful (R := .of k)).preimage
        (Functor.OplaxMonoidal.η (algSpec (.of k)) ≫ g₀)).unop.hom
    have hεη : Functor.LaxMonoidal.ε (algSpec (.of k)) ≫
        Functor.OplaxMonoidal.η (algSpec (.of k)) = 𝟙 _ := by ext1; simp
    have hg_eq' : (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫
        (algSpec (.of k)).map (CommAlgCat.ofHom gAlg).op :
          𝟙_ (Over (Spec (.of k))) ⟶ G) = g := by
      change Functor.LaxMonoidal.ε (algSpec (.of k)) ≫
          (algSpec (.of k)).map ((algSpec.fullyFaithful (R := .of k)).preimage
            (Functor.OplaxMonoidal.η (algSpec (.of k)) ≫ g₀)) = g₀
      rw [hg_eq, ← Category.assoc, hεη, Category.id_comp]
    let g' : 𝟙_ (CommAlgCat k)ᵒᵖ ⟶
        Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))) :=
      (CommAlgCat.ofHom gAlg).op
    let y' : 𝟙_ (CommAlgCat k)ᵒᵖ ⟶ Opposite.op (CommAlgCat.of k (Polynomial k)) :=
      (CommAlgCat.ofHom (Polynomial.aeval (0 : k))).op
    have hy_alg : g' • y' = y' := by
      apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext; apply AlgHom.ext; intro a
      have hlift : (lift g' y').unop.hom =
          (Algebra.TensorProduct.lmul' k).comp
            (Algebra.TensorProduct.map gAlg (Polynomial.aeval (0 : k))) := by
        apply Algebra.TensorProduct.ext'; intro h b
        have h1 : (lift g' y').unop.hom (h ⊗ₜ[k] 1) = gAlg h := by simp [g', y']
        have h2 : (lift g' y').unop.hom (1 ⊗ₜ[k] b) = Polynomial.aeval (0 : k) b := by
          simp [g', y']
        have htmul : h ⊗ₜ[k] b =
            (h ⊗ₜ[k] (1 : Polynomial k)) *
              ((1 : MonoidAlgebra k (Multiplicative ℤ)) ⊗ₜ[k] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
        change (lift g' y').unop.hom (h ⊗ₜ[k] b) = gAlg h * Polynomial.aeval (0 : k) b
        rw [htmul, map_mul, h1, h2]
      have hcomp : (g' • y').unop.hom =
          ((lift g' y').unop.hom).comp (scalingCoaction k) := rfl
      rw [hcomp, AlgHom.comp_apply, hlift]
      induction a using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
      | monomial n c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        cases n with
        | zero =>
          simp only [pow_zero, _root_.mul_one]
          have hL : ((Algebra.TensorProduct.lmul' k).comp
              (Algebra.TensorProduct.map gAlg (Polynomial.aeval (0 : k))))
              (scalingCoaction k (Polynomial.C c)) = algebraMap k k c := by
            rw [← Polynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
          have hR : y'.unop.hom (Polynomial.C c) = c := by
            rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
            rfl
          rw [hL, hR]
          rfl
        | succ m =>
          have hX : ((Algebra.TensorProduct.lmul' k).comp
              (Algebra.TensorProduct.map gAlg (Polynomial.aeval (0 : k))))
              (scalingCoaction k Polynomial.X) = 0 := by
            simp [scalingCoaction_X]
          have hXy : y'.unop.hom Polynomial.X = 0 := by
            simp [y']
          simp only [pow_succ, hX, hXy, mul_zero]
    have hγ : γ[G, X] =
        (Functor.LaxMonoidal.μ (algSpec (.of k))
          (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
          (Opposite.op (CommAlgCat.of k (Polynomial k))) ≫
          (algSpec (.of k)).map (CommAlgCat.ofHom (scalingCoaction k)).op :
            G ⊗ X ⟶ X) :=
      Functor.modObjObj_smul (algSpec (.of k))
        (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
        (Opposite.op (CommAlgCat.of k (Polynomial k)))
    have hcalc : lift (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map g')
          (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map y') ≫
        (Functor.LaxMonoidal.μ (algSpec (.of k))
          (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
          (Opposite.op (CommAlgCat.of k (Polynomial k))) ≫
          (algSpec (.of k)).map (CommAlgCat.ofHom (scalingCoaction k)).op) =
        Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map (g' • y') := by
      rw [← comp_lift, Category.assoc, Functor.Monoidal.lift_μ_assoc,
        ← (algSpec (.of k)).map_comp]
      rfl
    have hg_lift : lift g y ≫ γ[G, X] =
        lift (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map g')
          (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map y') ≫
        (Functor.LaxMonoidal.μ (algSpec (.of k))
          (Opposite.op (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))))
          (Opposite.op (CommAlgCat.of k (Polynomial k))) ≫
          (algSpec (.of k)).map (CommAlgCat.ofHom (scalingCoaction k)).op) := by
      have h1 : lift g y ≫ γ[G, X] =
          lift (Functor.LaxMonoidal.ε (algSpec (.of k)) ≫ (algSpec (.of k)).map g' :
              𝟙_ (Over (Spec (.of k))) ⟶ G) y ≫ γ[G, X] :=
        congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦ lift f y ≫ γ[G, X]) hg_eq'.symm
      rw [h1, hγ]
      rfl
    rw [Hom.smul_def, hg_lift, hcalc, hy_alg]
  have hy_closed : IsClosed (TauCeti.SchemeAction.orbit G y) := by
    let := TauCeti.SchemeAction.translationMulAction G X
    have htrans_orb : MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ G)
        (y.left (IsLocalRing.closedPoint k)) = {y.left (IsLocalRing.closedPoint k)} := by
      ext p
      simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, rfl⟩
        let a₀ : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
        change g • y.left a₀ = y.left a₀
        rw [TauCeti.SchemeAction.translationMulAction_smul_apply, hy_smul g]
      · rintro rfl
        exact ⟨1, _root_.one_smul _ _⟩
    have hpt_closed : IsClosed {y.left (IsLocalRing.closedPoint k)} :=
      TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (Over.w y)
    have hcl_y : TauCeti.SchemeAction.orbitClosure G y =
        {y.left (IsLocalRing.closedPoint k)} := by
      have hcl_eq := closure_translationOrbit_eq_schemeOrbitClosure G y
      dsimp only at hcl_eq
      rw [← hcl_eq, htrans_orb, hpt_closed.closure_eq]
    have horb_eq : TauCeti.SchemeAction.orbit G y = {y.left (IsLocalRing.closedPoint k)} := by
      refine Set.Subset.antisymm ?_ ?_
      · exact (TauCeti.SchemeAction.orbit_subset_orbitClosure G y).trans hcl_y.subset
      · rw [Set.singleton_subset_iff]
        let a₀ : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
        simpa only [_root_.one_smul] using TauCeti.SchemeAction.smul_left_apply_mem_orbit G y
          (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) a₀
    rw [horb_eq]
    exact hpt_closed
  have hy_bdry_empty : TauCeti.SchemeAction.orbitBoundary G y = ∅ :=
    (TauCeti.SchemeAction.isClosed_orbit_iff_orbitBoundary_eq_empty G y).mp hy_closed
  let := TauCeti.SchemeAction.translationMulAction G X
  refine ⟨G, X, inferInstance, inferInstance, hLFTG, hCmpG, hLFTX, hCmpX, x, y,
    horb_x_ne, hbdry_ne, hnot_closed, horb_x_open, hcl_x, hy_bdry, hy_closed, hy_bdry_empty,
    orbitSaturation_translation_orbit_eq G x,
    orbitSaturation_translation_orbitBoundary_eq G x,
    closure_translationOrbit_eq_schemeOrbitClosure G x⟩

end ConcreteWitnesses

end AlgebraicGeometry.OrbitMumfordGITInterop
