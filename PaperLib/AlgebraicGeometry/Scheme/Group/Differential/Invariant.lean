module

public import PaperLib.AlgebraicGeometry.Differential.JacobiZariski

import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

/-!
# Invariant Differentials and Global Translation Trivialization on Group Schemes

For a monoid or group scheme `G : Over S` over an arbitrary base scheme `S` with unit section
`e = η[G].left : S ⟶ G.left`, pulling `G.hom.differentials` (`Ω_{G/S}`) back along `e` defines the
`𝒪_S`-module of **invariant differentials** `PaperLib.AlgebraicGeometry.invariantDifferentials G`
(`ω_{G/S} = e^* Ω_{G/S}`), contravariantly functorial on unit-preserving morphisms
(`PaperLib.CategoryTheory.MonObj.IsOneHom`) via
`PaperLib.AlgebraicGeometry.invariantDifferentialsMap`.

On a group scheme `G`, left translation on `G ×_S G` over its second projection constructs a global
isomorphism `PaperLib.AlgebraicGeometry.differentialsIsoPullbackInvariantDifferentials G :
Ω_{G/S} ≅ π^* ω_{G/S}`, transferring quasi-coherence, finite type, finite presentation, smooth
rank `d`, and vanishing criteria for formal unramifiedness, unramifiedness, and étaleness from
`Ω_{G/S}` to `ω_{G/S}`.

## Main definitions

* `PaperLib.CategoryTheory.MonObj.IsOneHom`: unit-preserving morphisms `η[M] ≫ f = η[N]` between
  monoid objects, with closure instances for monoid homomorphisms, identities, compositions,
  constant unit morphisms, inversion, and multiplication.
* `PaperLib.AlgebraicGeometry.unitSection`,
  `PaperLib.AlgebraicGeometry.invariantDifferentials`,
  `PaperLib.AlgebraicGeometry.finiteLocallyFreeInvariantDifferentials`,
  `PaperLib.AlgebraicGeometry.invariantDifferentialsMap`: invariant differentials
  `ω_{G/S} = e^* Ω_{G/S}`, finite locally free packaging on smooth group/monoid schemes, and
  contravariant codifferentials.
* `PaperLib.AlgebraicGeometry.differentialsIsoPullbackInvariantDifferentials`: global
  left-translation trivialization `Ω_{G/S} ≅ π^* ω_{G/S}` for group schemes over `S`.

## Main results

* `PaperLib.CategoryTheory.MonObj.isOneHom_iff`: characterization of unit-preserving morphisms.
* `PaperLib.AlgebraicGeometry.comp_toUnit_comp_section`,
  `PaperLib.AlgebraicGeometry.unitSection_comp`,
  `PaperLib.AlgebraicGeometry.invariantDifferentials_hom_ext`,
  `PaperLib.AlgebraicGeometry.isFiniteLocallyFree_invariantDifferentials`,
  `PaperLib.AlgebraicGeometry.rank_finiteLocallyFreeInvariantDifferentials_apply`,
  `PaperLib.AlgebraicGeometry.invariantDifferentialsMap_app_pullbackSectionsLE_d`,
  `PaperLib.AlgebraicGeometry.invariantDifferentialsMap_app_pullbackSections_d`,
  `PaperLib.AlgebraicGeometry.invariantDifferentialsMap_id`,
  `PaperLib.AlgebraicGeometry.invariantDifferentialsMap_comp`: functoriality and finiteness of
  `ω_{G/S}`.
* `PaperLib.AlgebraicGeometry.isZero_differentials_iff_isZero_invariantDifferentials`,
  `PaperLib.AlgebraicGeometry.formallyUnramified_iff_isZero_invariantDifferentials`,
  `PaperLib.AlgebraicGeometry.unramified_iff_isZero_invariantDifferentials`,
  `PaperLib.AlgebraicGeometry.etale_iff_flat_and_isZero_invariantDifferentials`,
  `PaperLib.AlgebraicGeometry.etale_iff_smooth_and_isZero_invariantDifferentials`: vanishing and
  infinitesimal criteria for unramifiedness and étaleness via `ω_{G/S}`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique : IV. Étude locale des schémas et des
  morphismes de schémas, Quatrième partie*, Publ. Math. IHÉS 32 (1967), §17.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, 2017.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS, 2007.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace PaperLib

namespace CategoryTheory.MonObj

open _root_.CategoryTheory.MonObj

section IsOneHom

universe v u

variable {C : Type u} [Category.{v} C]

section Monoidal

variable [MonoidalCategory C] {M N L : C} [MonObj M] [MonObj N] [MonObj L]

/-- A morphism `f : M ⟶ N` between monoid objects is **unit-preserving** if `η[M] ≫ f = η[N]`. -/
class IsOneHom (f : M ⟶ N) : Prop where
  /-- Compatibility of `f` with the unit morphisms `η[M]` and `η[N]`. -/
  one_hom (f) : η[M] ≫ f = η[N] := by cat_disch

attribute [reassoc (attr := simp), grind =] IsOneHom.one_hom

/-- Characterization of `IsOneHom f` as the unit-compatibility identity `η[M] ≫ f = η[N]`. -/
theorem isOneHom_iff (f : M ⟶ N) : IsOneHom f ↔ η[M] ≫ f = η[N] :=
  ⟨fun h ↦ h.one_hom, fun h ↦ ⟨h⟩⟩

/-- Every monoid-object homomorphism is unit-preserving. -/
instance instIsOneHomOfIsMonHom (f : M ⟶ N) [IsMonHom f] : IsOneHom f := ⟨IsMonHom.one_hom f⟩

/-- Identity morphisms of monoid objects preserve units. -/
instance instIsOneHomId : IsOneHom (𝟙 M) where

/-- Compositions of unit-preserving morphisms preserve units. -/
instance instIsOneHomComp (f : M ⟶ N) (g : N ⟶ L) [IsOneHom f] [IsOneHom g] :
    IsOneHom (f ≫ g) := ⟨by rw [← Category.assoc, IsOneHom.one_hom f, IsOneHom.one_hom g]⟩

end Monoidal

section Cartesian

variable [CartesianMonoidalCategory C]

/-- Constant unit morphisms `1 : M ⟶ N` between monoid objects preserve units. -/
instance instIsOneHomOne {M N : C} [MonObj M] [MonObj N] : IsOneHom (1 : M ⟶ N) where
  one_hom := by
    rw [Hom.one_def, ← Category.assoc, toUnit_unique (η[M] ≫ toUnit M) (𝟙 (𝟙_ C)), Category.id_comp]

/-- Inversion `ι[G] : G ⟶ G` on any group object preserves the unit. -/
instance instIsOneHomInv (G : C) [GrpObj G] : IsOneHom ι[G] := ⟨GrpObj.one_inv⟩

/-- Multiplication `μ[M] : M ⊗ M ⟶ M` on any monoid object preserves the unit. -/
instance instIsOneHomMul [BraidedCategory C] (M : C) [MonObj M] : IsOneHom μ[M] where
  one_hom := by
    have hη : η[M ⊗ M] = lift η[M] η[M] := by ext <;> simp
    rw [hη, ← Category.id_comp η[M], MonObj.lift_comp_one_left, Category.id_comp]

end Cartesian

/-- Non-vacuity and sharpness witness for `IsOneHom` on `Multiplicative ℤ`. -/
private theorem exists_isOneHom_and_not_isOneHom_multiplicative_int :
    ∃ M : Mon (Type 0), Nontrivial M.X ∧ (∃ f : M.X ⟶ M.X, IsOneHom f) ∧
      (∃ g : M.X ⟶ M.X, ¬ IsOneHom g) := by
  let M := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Multiplicative ℤ))
  refine ⟨M, inferInstanceAs (Nontrivial (Multiplicative ℤ)), ⟨𝟙 M.X, inferInstance⟩,
    ⟨TypeCat.ofHom (fun x : Multiplicative ℤ ↦ x * Multiplicative.ofAdd 1), fun h ↦ ?_⟩⟩
  have h01 : (1 : Multiplicative ℤ) * Multiplicative.ofAdd 1 = 1 :=
    ConcreteCategory.congr_hom h.one_hom PUnit.unit
  rw [_root_.one_mul] at h01
  have hadd : (1 : ℤ) = 0 := by
    simpa using congrArg (fun x : Multiplicative ℤ ↦ Multiplicative.toAdd x) h01
  exact one_ne_zero hadd

end IsOneHom

end CategoryTheory.MonObj

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

universe u

/-! ### Part 1: Invariant differentials `ω_{G/S} = e^* Ω_{G/S}` over an arbitrary base scheme -/

section InvariantDifferentials

variable {S : Scheme.{u}}

/-- Composing any section `x₀ : 𝟙_ (Over S) ⟶ X` with `toUnit X ≫ y₀` recovers `y₀`. -/
@[reassoc]
theorem comp_toUnit_comp_section {X Y : Over S} (x₀ : 𝟙_ (Over S) ⟶ X) (y₀ : 𝟙_ (Over S) ⟶ Y) :
    x₀ ≫ (toUnit X ≫ y₀) = y₀ := by
  rw [← Category.assoc, toUnit_unique (x₀ ≫ toUnit X) (𝟙 (𝟙_ (Over S))), Category.id_comp]

/-- The identity section `e : S ⟶ G.left` of a monoid or group scheme `G : Over S`. -/
@[expose] noncomputable def unitSection (G : Over S) [MonObj G] : S ⟶ G.left := η[G].left

/-- Explicit unfolding equation `unitSection G = η[G].left`. -/
theorem unitSection_def (G : Over S) [MonObj G] : unitSection G = η[G].left := rfl

/-- Compatibility of `unitSection` with a unit-preserving `S`-morphism `f : G ⟶ H`. -/
theorem unitSection_comp {G H : Over S} [MonObj G] [MonObj H] (f : G ⟶ H) [IsOneHom f] :
    unitSection G ≫ f.left = unitSection H :=
  congrArg Over.Hom.left (IsOneHom.one_hom f)

/-- The `𝒪_S`-module of **invariant differentials** `ω_{G/S} := e^* Ω_{G/S}` of a monoid or group
scheme `G : Over S`. -/
@[expose] noncomputable def invariantDifferentials (G : Over S) [MonObj G] : S.Modules :=
  (Scheme.Modules.pullback (unitSection G)).obj G.hom.differentials

/-- Explicit unfolding equation for `invariantDifferentials`. -/
theorem invariantDifferentials_def (G : Over S) [MonObj G] :
    invariantDifferentials G = (Scheme.Modules.pullback (unitSection G)).obj G.hom.differentials :=
  rfl

/-- Two morphisms out of `invariantDifferentials G` agree once they agree on pulled-back universal
differentials along `η[G].left`. -/
theorem invariantDifferentials_hom_ext {G : Over S} [MonObj G] {M : S.Modules}
    {φ₁ φ₂ : invariantDifferentials G ⟶ M}
    (h : ∀ (U : G.left.Opens) (a : Γ(G.left, U)),
      φ₁.app ((unitSection G) ⁻¹ᵁ U)
        ((unitSection G).pullbackSections G.hom.differentials U
          (G.hom.universalDerivation.d a)) =
      φ₂.app ((unitSection G) ⁻¹ᵁ U)
        ((unitSection G).pullbackSections G.hom.differentials U
          (G.hom.universalDerivation.d a))) :
    φ₁ = φ₂ :=
  Scheme.Hom.pullback_differentials_hom_ext h

/-- For any monoid scheme `G : Over S`, `ω_{G/S}` is a quasi-coherent `𝒪_S`-module. -/
instance isQuasicoherent_invariantDifferentials (G : Over S) [MonObj G] :
    (invariantDifferentials G).IsQuasicoherent :=
  inferInstanceAs
    ((Scheme.Modules.pullback (unitSection G)).obj G.hom.differentials).IsQuasicoherent

/-- If `G.hom : G.left ⟶ S` is locally of finite type, then `ω_{G/S}` is of finite type. -/
instance isFiniteType_invariantDifferentials (G : Over S) [MonObj G] [LocallyOfFiniteType G.hom] :
    (invariantDifferentials G).IsFiniteType :=
  inferInstanceAs
    ((Scheme.Modules.pullback (unitSection G)).obj G.hom.differentials).IsFiniteType

/-- If `G.hom` is locally of finite presentation, then `ω_{G/S}` is finitely presented. -/
instance isFinitePresentation_invariantDifferentials (G : Over S) [MonObj G]
    [LocallyOfFinitePresentation G.hom] : (invariantDifferentials G).IsFinitePresentation :=
  inferInstanceAs ((Scheme.Modules.pullback (unitSection G)).obj
    G.hom.differentials).IsFinitePresentation

/-- If `G.hom : G.left ⟶ S` is smooth, then `ω_{G/S}` is finite locally free on `S`. -/
theorem isFiniteLocallyFree_invariantDifferentials (G : Over S) [MonObj G] [Smooth G.hom] :
    Scheme.Modules.isFiniteLocallyFree S (invariantDifferentials G) := by
  let E := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (unitSection G)).obj
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentials G.hom)
  have hobj : E.obj = invariantDifferentials G := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentials_obj,
      invariantDifferentials_def]
  exact hobj ▸ E.property

/-- If `G.hom : G.left ⟶ S` is smooth, then `ω_{G/S}` is locally free on `S`. -/
instance isLocallyFree_invariantDifferentials (G : Over S) [MonObj G] [Smooth G.hom] :
    (invariantDifferentials G).IsLocallyFree :=
  (isFiniteLocallyFree_invariantDifferentials G).1

/-- Packaging of `invariantDifferentials G` as a finite locally free sheaf on `S` when `G ⟶ S` is
smooth. -/
noncomputable def finiteLocallyFreeInvariantDifferentials (G : Over S) [MonObj G] [Smooth G.hom] :
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf S :=
  ⟨invariantDifferentials G, isFiniteLocallyFree_invariantDifferentials G⟩

/-- Explicit unfolding equation for `finiteLocallyFreeInvariantDifferentials`. -/
theorem finiteLocallyFreeInvariantDifferentials_def (G : Over S) [MonObj G] [Smooth G.hom] :
    finiteLocallyFreeInvariantDifferentials G =
      ⟨invariantDifferentials G, isFiniteLocallyFree_invariantDifferentials G⟩ := by
  unfold finiteLocallyFreeInvariantDifferentials; rfl

/-- The underlying `𝒪_S`-module of `finiteLocallyFreeInvariantDifferentials G` is
`invariantDifferentials G`. -/
@[simp, grind =]
theorem finiteLocallyFreeInvariantDifferentials_obj (G : Over S) [MonObj G] [Smooth G.hom] :
    (finiteLocallyFreeInvariantDifferentials G).obj = invariantDifferentials G := by
  unfold finiteLocallyFreeInvariantDifferentials; rfl

/-- If `G.hom` is smooth of relative dimension `d`, then `ω_{G/S}` has rank `d` at every `s : S`. -/
theorem rank_finiteLocallyFreeInvariantDifferentials_apply (G : Over S) [MonObj G] [Smooth G.hom]
    (d : ℕ) [SmoothOfRelativeDimension d G.hom] (s : S) :
    (finiteLocallyFreeInvariantDifferentials G).rank s = d := by
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf S :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (unitSection G)).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentials G.hom)
  have heq : (finiteLocallyFreeInvariantDifferentials G).rank = E.rank :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso
      (eqToIso ((finiteLocallyFreeInvariantDifferentials_obj G).trans
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (unitSection G)
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentials G.hom)).trans
          (congrArg _ (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentials_obj
            G.hom))).symm))
  rw [heq, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply,
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_differentials_apply G.hom d]

/-- The contravariant **codifferential** `f^*_ω : ω_{H/S} ⟶ ω_{G/S}` of `𝒪_S`-modules induced by a
unit-preserving `S`-morphism `f : G ⟶ H` between monoid schemes (`[IsOneHom f]`). -/
noncomputable def invariantDifferentialsMap {G H : Over S} [MonObj G] [MonObj H] (f : G ⟶ H)
    [IsOneHom f] : invariantDifferentials H ⟶ invariantDifferentials G :=
  (Scheme.Modules.pullbackCongr (unitSection_comp f).symm).hom.app H.hom.differentials ≫
    (Scheme.Modules.pullbackComp (unitSection G) f.left).inv.app H.hom.differentials ≫
    (Scheme.Modules.pullback (unitSection G)).map
      (Scheme.Hom.differentialsPullback f.left H.hom ≫
        (Scheme.Hom.differentialsCongr (Over.w f)).hom)

/-- Explicit unfolding equation for `invariantDifferentialsMap`. -/
theorem invariantDifferentialsMap_def {G H : Over S} [MonObj G] [MonObj H] (f : G ⟶ H)
    [IsOneHom f] : invariantDifferentialsMap f =
      (Scheme.Modules.pullbackCongr (unitSection_comp f).symm).hom.app H.hom.differentials ≫
        (Scheme.Modules.pullbackComp (unitSection G) f.left).inv.app H.hom.differentials ≫
        (Scheme.Modules.pullback (unitSection G)).map
          (Scheme.Hom.differentialsPullback f.left H.hom ≫
            (Scheme.Hom.differentialsCongr (Over.w f)).hom) := by
  unfold invariantDifferentialsMap; rfl

/-- Evaluation of `invariantDifferentialsMap f` on restricted pulled-back universal
differentials. -/
@[simp, grind =]
theorem invariantDifferentialsMap_app_pullbackSectionsLE_d {G H : Over S} [MonObj G] [MonObj H]
    (f : G ⟶ H) [IsOneHom f] (V : H.left.Opens) (W : S.Opens)
    (hW : W ≤ (unitSection H) ⁻¹ᵁ V) (b : Γ(H.left, V)) :
    (invariantDifferentialsMap f).app W
      ((unitSection H).pullbackSectionsLE H.hom.differentials V W hW
        (H.hom.universalDerivation.d b)) =
      (unitSection G).pullbackSectionsLE G.hom.differentials (f.left ⁻¹ᵁ V) W
        (by rw [← unitSection_comp f] at hW; exact hW)
        (G.hom.universalDerivation.d (f.left.app V b)) := by
  let eG : S ⟶ G.left := unitSection G
  let eH : S ⟶ H.left := unitSection H
  have hleft : eG ≫ f.left = eH := unitSection_comp f
  have hW' : W ≤ (eG ≫ f.left) ⁻¹ᵁ V := by rwa [hleft]
  have hW'' : W ≤ eG ⁻¹ᵁ f.left ⁻¹ᵁ V := hW'
  let ψ : (Scheme.Modules.pullback f.left).obj H.hom.differentials ⟶ G.hom.differentials :=
    Scheme.Hom.differentialsPullback f.left H.hom ≫ (Scheme.Hom.differentialsCongr (Over.w f)).hom
  change (((Scheme.Modules.pullbackCongr hleft.symm).hom.app H.hom.differentials ≫
      (Scheme.Modules.pullbackComp eG f.left).inv.app H.hom.differentials ≫
      (Scheme.Modules.pullback eG).map ψ).app W)
      (eH.pullbackSectionsLE H.hom.differentials V W hW (H.hom.universalDerivation.d b)) = _
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    eH.pullbackSectionsLE_congr H.hom.differentials V W hW hleft.symm
      (H.hom.universalDerivation.d b)]
  have hcomp :
      ((Scheme.Modules.pullbackComp eG f.left).inv.app H.hom.differentials).app W
        ((eG ≫ f.left).pullbackSectionsLE H.hom.differentials V W hW'
          (H.hom.universalDerivation.d b)) =
      eG.pullbackSectionsLE ((Scheme.Modules.pullback f.left).obj H.hom.differentials)
        (f.left ⁻¹ᵁ V) W hW''
        (f.left.pullbackSections H.hom.differentials V (H.hom.universalDerivation.d b)) := by
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
    refine (PresheafOfModules.naturality_apply
      ((Scheme.Modules.pullbackComp eG f.left).inv.app H.hom.differentials).val
      (homOfLE hW').op _).trans (congrArg _ ?_)
    exact f.left.pullbackSections_comp H.hom.differentials V eG _
  rw [hcomp]
  have hψ : ψ.app (f.left ⁻¹ᵁ V)
      (f.left.pullbackSections H.hom.differentials V (H.hom.universalDerivation.d b)) =
      G.hom.universalDerivation.d (f.left.app V b) := by simp [ψ]
  have hmap :
      ((Scheme.Modules.pullback eG).map ψ).app W
        (eG.pullbackSectionsLE ((Scheme.Modules.pullback f.left).obj H.hom.differentials)
          (f.left ⁻¹ᵁ V) W hW''
          (f.left.pullbackSections H.hom.differentials V (H.hom.universalDerivation.d b))) =
      eG.pullbackSectionsLE G.hom.differentials (f.left ⁻¹ᵁ V) W hW''
        (ψ.app (f.left ⁻¹ᵁ V)
          (f.left.pullbackSections H.hom.differentials V (H.hom.universalDerivation.d b))) := by
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
    refine (PresheafOfModules.naturality_apply ((Scheme.Modules.pullback eG).map ψ).val
      (homOfLE hW'').op _).trans (congrArg _ ?_)
    exact eG.pullbackSections_naturality _ (f.left ⁻¹ᵁ V) ψ _
  exact hmap.trans (by rw [hψ])

/-- Evaluation of `invariantDifferentialsMap f` on pulled-back universal differentials. -/
@[simp, grind =]
theorem invariantDifferentialsMap_app_pullbackSections_d {G H : Over S} [MonObj G] [MonObj H]
    (f : G ⟶ H) [IsOneHom f] (V : H.left.Opens) (b : Γ(H.left, V)) :
    (invariantDifferentialsMap f).app ((unitSection H) ⁻¹ᵁ V)
      ((unitSection H).pullbackSections H.hom.differentials V
        (H.hom.universalDerivation.d b)) =
      (unitSection G).pullbackSectionsLE G.hom.differentials (f.left ⁻¹ᵁ V)
        ((unitSection H) ⁻¹ᵁ V)
        (by rw [← unitSection_comp f]; exact le_rfl)
        (G.hom.universalDerivation.d (f.left.app V b)) := by
  rw [← Scheme.Hom.pullbackSectionsLE_self (unitSection H) H.hom.differentials V]
  exact invariantDifferentialsMap_app_pullbackSectionsLE_d f V
    ((unitSection H) ⁻¹ᵁ V) le_rfl b

/-- Congruence for `invariantDifferentialsMap` along equal morphisms. -/
theorem invariantDifferentialsMap_congr {G H : Over S} [MonObj G] [MonObj H] {f g : G ⟶ H}
    [IsOneHom f] [IsOneHom g] (h : f = g) :
    invariantDifferentialsMap f = invariantDifferentialsMap g := by subst h; rfl

/-- The codifferential of `𝟙 G` is `𝟙 (invariantDifferentials G)`. -/
@[simp, grind =]
theorem invariantDifferentialsMap_id (G : Over S) [MonObj G] :
    invariantDifferentialsMap (𝟙 G) = 𝟙 (invariantDifferentials G) := by
  apply invariantDifferentials_hom_ext; intro U a
  refine (invariantDifferentialsMap_app_pullbackSections_d (𝟙 G) U a).trans ?_
  exact Scheme.Hom.pullbackSectionsLE_self (unitSection G) G.hom.differentials U _

/-- Contravariant functoriality of `invariantDifferentialsMap` under composition. -/
@[simp, reassoc, grind =]
theorem invariantDifferentialsMap_comp {G H L : Over S} [MonObj G] [MonObj H] [MonObj L]
    (f : G ⟶ H) (g : H ⟶ L) [IsOneHom f] [IsOneHom g] :
    invariantDifferentialsMap (f ≫ g) =
      invariantDifferentialsMap g ≫ invariantDifferentialsMap f := by
  apply invariantDifferentials_hom_ext; intro W c
  refine (invariantDifferentialsMap_app_pullbackSections_d (f ≫ g) W c).trans ?_
  symm
  refine (ConcreteCategory.comp_apply
    ((invariantDifferentialsMap g).app (unitSection L ⁻¹ᵁ W))
    ((invariantDifferentialsMap f).app (unitSection L ⁻¹ᵁ W)) _).trans ?_
  refine (congrArg ((invariantDifferentialsMap f).app (unitSection L ⁻¹ᵁ W))
    (invariantDifferentialsMap_app_pullbackSections_d g W c)).trans ?_
  exact invariantDifferentialsMap_app_pullbackSectionsLE_d f (g.left ⁻¹ᵁ W) (unitSection L ⁻¹ᵁ W)
    (by rw [← unitSection_comp g]; exact le_rfl) (g.left.app W c)

end InvariantDifferentials

/-! ### Part 2: Global left-translation isomorphism `Ω_{G/S} ≅ π^* ω_{G/S}` and criteria -/

section TranslationIsomorphism

variable {S : Scheme.{u}}

private theorem isPullback_over_prod {X Y : Over S} :
    IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom where
  w := (Over.w (fst X Y)).trans (Over.w (snd X Y)).symm
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (lift (Over.homMk s.fst rfl : Over.mk (s.fst ≫ X.hom) ⟶ X)
      (Over.homMk s.snd s.condition.symm : Over.mk (s.fst ≫ X.hom) ⟶ Y)).left)
    (fun s ↦ congrArg Over.Hom.left
      (lift_fst (Over.homMk s.fst rfl : Over.mk (s.fst ≫ X.hom) ⟶ X)
        (Over.homMk s.snd s.condition.symm)))
    (fun s ↦ congrArg Over.Hom.left
      (lift_snd (Over.homMk s.fst rfl : Over.mk (s.fst ≫ X.hom) ⟶ X)
        (Over.homMk s.snd s.condition.symm)))
    (fun s m hm₁ hm₂ ↦ by
      let mOver : Over.mk (s.fst ≫ X.hom) ⟶ X ⊗ Y :=
        Over.homMk m (by rw [← Over.w (fst X Y), ← Category.assoc, hm₁]; rfl)
      have hmOver : mOver = lift (Over.homMk s.fst rfl) (Over.homMk s.snd s.condition.symm) := by
        ext1 <;> apply Over.OverMorphism.ext <;> [simpa [mOver] using hm₁; simpa [mOver] using hm₂]
      exact congrArg Over.Hom.left hmOver)⟩

private noncomputable def leftTranslateShearIso (G : Over S) [GrpObj G] : G ⊗ G ≅ G ⊗ G where
  hom := lift (snd G G * fst G G) (snd G G)
  inv := lift ((snd G G)⁻¹ * fst G G) (snd G G)
  hom_inv_id := by ext <;> [simp [MonObj.comp_mul, GrpObj.comp_inv]; simp]
  inv_hom_id := by ext <;> [simp [MonObj.comp_mul]; simp]

/-- **Global translation trivialization of relative differentials on a group scheme.** Left
translation on `G ×_S G` over its second projection induces `Ω_{G/S} ≅ π^* ω_{G/S}`. -/
noncomputable def differentialsIsoPullbackInvariantDifferentials (G : Over S) [GrpObj G] :
    G.hom.differentials ≅ (Scheme.Modules.pullback G.hom).obj (invariantDifferentials G) :=
  let pr₁ : (G ⊗ G).left ⟶ G.left := (fst G G).left
  let pr₂ : (G ⊗ G).left ⟶ G.left := (snd G G).left
  let δ : G ⟶ G ⊗ G := lift (𝟙 G) (𝟙 G)
  let ε₀ : G ⟶ G ⊗ G := lift (toUnit G ≫ η[G]) (𝟙 G)
  let τ : G ⊗ G ≅ G ⊗ G := leftTranslateShearIso G
  have hpb₁ : IsPullback pr₁ pr₂ G.hom G.hom := isPullback_over_prod
  have hτ₂ : τ.hom.left ≫ pr₂ = pr₂ ≫ 𝟙 G.left := by simp [τ, leftTranslateShearIso, pr₂]
  have _ : IsIso τ.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso τ).hom)
  have hpbτ : IsPullback τ.hom.left pr₂ pr₂ (𝟙 G.left) := IsPullback.of_horiz_isIso ⟨hτ₂⟩
  have hδ₁ : 𝟙 G.left = δ.left ≫ pr₁ := (congrArg Over.Hom.left (lift_fst (𝟙 G) (𝟙 G))).symm
  have hτε : δ.left = ε₀.left ≫ τ.hom.left := by
    have hOver : ε₀ ≫ τ.hom = δ := by
      dsimp [ε₀, δ, τ, leftTranslateShearIso]
      ext <;> [simp [MonObj.comp_mul, ← Hom.one_def]; simp]
    exact (congrArg Over.Hom.left hOver).symm
  have hε₁ : ε₀.left ≫ pr₁ = G.hom ≫ unitSection G := by
    simp [ε₀, pr₁, Over.toUnit_left, unitSection]
  let β₁ := Scheme.Hom.differentialsBaseChangeIso hpb₁
  let βτ := Scheme.Hom.differentialsBaseChangeIso hpbτ
  (Scheme.Modules.pullbackId G.left).symm.app G.hom.differentials ≪≫
    (Scheme.Modules.pullbackCongr hδ₁).app G.hom.differentials ≪≫
    (Scheme.Modules.pullbackComp δ.left pr₁).symm.app G.hom.differentials ≪≫
    (Scheme.Modules.pullback δ.left).mapIso β₁ ≪≫
    (Scheme.Modules.pullbackCongr hτε).app pr₂.differentials ≪≫
    (Scheme.Modules.pullbackComp ε₀.left τ.hom.left).symm.app pr₂.differentials ≪≫
    (Scheme.Modules.pullback ε₀.left).mapIso βτ ≪≫
    (Scheme.Modules.pullback ε₀.left).mapIso β₁.symm ≪≫
    (Scheme.Modules.pullbackComp ε₀.left pr₁).app G.hom.differentials ≪≫
    (Scheme.Modules.pullbackCongr hε₁).app G.hom.differentials ≪≫
    (Scheme.Modules.pullbackComp G.hom (unitSection G)).symm.app G.hom.differentials

/-- On a group scheme `G : Over S`, `Ω_{G/S} = 0` holds if and only if `ω_{G/S} = 0`. -/
theorem isZero_differentials_iff_isZero_invariantDifferentials (G : Over S) [GrpObj G] :
    IsZero G.hom.differentials ↔ IsZero (invariantDifferentials G) := by
  have _ := (Scheme.Modules.pullbackPushforwardAdjunction (unitSection G)).isLeftAdjoint
  have _ := (Scheme.Modules.pullbackPushforwardAdjunction G.hom).isLeftAdjoint
  exact ⟨fun hz ↦ (Scheme.Modules.pullback (unitSection G)).map_isZero hz,
    fun hz ↦ ((Scheme.Modules.pullback G.hom).map_isZero hz).of_iso
      (differentialsIsoPullbackInvariantDifferentials G)⟩

/-- A group scheme `G : Over S` is formally unramified over `S` if and only if `ω_{G/S} = 0`. -/
theorem formallyUnramified_iff_isZero_invariantDifferentials (G : Over S) [GrpObj G] :
    FormallyUnramified G.hom ↔ IsZero (invariantDifferentials G) :=
  G.hom.formallyUnramified_iff_isZero_differentials.trans
    (isZero_differentials_iff_isZero_invariantDifferentials G)

/-- A group scheme `G : Over S` is unramified over `S` if and only if `G.hom` is locally of finite
type and `ω_{G/S} = 0`. -/
theorem unramified_iff_isZero_invariantDifferentials (G : Over S) [GrpObj G] :
    TauCeti.AlgebraicGeometry.Unramified G.hom ↔
      LocallyOfFiniteType G.hom ∧ IsZero (invariantDifferentials G) :=
  G.hom.unramified_iff_locallyOfFiniteType_and_isZero_differentials.trans
    (and_congr_right' (isZero_differentials_iff_isZero_invariantDifferentials G))

/-- A group scheme `G : Over S` is étale over `S` if and only if `G.hom` is flat, locally of finite
presentation, and `ω_{G/S} = 0`. -/
theorem etale_iff_flat_and_isZero_invariantDifferentials (G : Over S) [GrpObj G] :
    Etale G.hom ↔
      Flat G.hom ∧ LocallyOfFinitePresentation G.hom ∧ IsZero (invariantDifferentials G) :=
  G.hom.etale_iff_flat_and_locallyOfFinitePresentation_and_isZero_differentials.trans
    (and_congr_right' (and_congr_right' (isZero_differentials_iff_isZero_invariantDifferentials G)))

/-- A group scheme `G : Over S` is étale over `S` if and only if `G.hom` is smooth and
`ω_{G/S} = 0`. -/
theorem etale_iff_smooth_and_isZero_invariantDifferentials (G : Over S) [GrpObj G] :
    Etale G.hom ↔ Smooth G.hom ∧ IsZero (invariantDifferentials G) :=
  G.hom.etale_iff_smooth_and_isZero_differentials.trans
    (and_congr_right' (isZero_differentials_iff_isZero_invariantDifferentials G))

end TranslationIsomorphism

end AlgebraicGeometry

end PaperLib
