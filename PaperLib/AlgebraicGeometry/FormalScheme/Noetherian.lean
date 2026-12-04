module

public import PaperLib.AlgebraicGeometry.FormalScheme.Basic
public import Mathlib.AlgebraicGeometry.Noetherian

import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedNeighbourhood.Noetherian
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Discrete
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Restrict
import TauCeti.RingTheory.MvPolynomial.Evaluation.Single
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# Locally Noetherian and Noetherian Formal Schemes

This module develops Noetherian affine formal schemes, locally Noetherian formal schemes, and
Noetherian formal schemes over `LocallyRingedSpace` and the full subcategory
`AlgebraicGeometry.FormalScheme`:

1. **Noetherian affine formal opens and (locally) Noetherian formal schemes**:
   `LocallyRingedSpace.IsNoetherianAffineFormalScheme`,
   `LocallyRingedSpace.noetherianAffineFormalOpens`,
   `LocallyRingedSpace.IsLocallyNoetherianFormalScheme`,
   `LocallyRingedSpace.IsNoetherianFormalScheme`, and their counterparts
   `FormalScheme.IsLocallyNoetherian` and `FormalScheme.IsNoetherian`.
2. **Topological basis, completed-localization permanence, and open immersions**:
   `TauCeti.FormalScheme.Spf.instNoetherianSpace`,
   `TauCeti.FormalScheme.Spf.basicOpen_mem_noetherianAffineFormalOpens`,
   `TauCeti.FormalScheme.Spf.isBasis_noetherianAffineFormalOpens`,
   `LocallyRingedSpace.isLocallyNoetherianFormalScheme_iff_isBasis_noetherianAffineFormalOpens`,
   `LocallyRingedSpace.IsLocallyNoetherianFormalScheme.of_isOpenImmersion`, and
   `LocallyRingedSpace.IsLocallyNoetherianFormalScheme.of_openImmersion_cover`.
3. **Stalk Noetherianity and Noetherian topological spaces**:
   `TauCeti.FormalScheme.Spf.instIsNoetherianRingStalk`,
   `LocallyRingedSpace.instIsNoetherianRingStalk`,
   `LocallyRingedSpace.IsLocallyNoetherianFormalScheme.exists_open_noetherianSpace`, and
   `LocallyRingedSpace.instNoetherianSpaceOfIsNoetherianFormalScheme`.
4. **Finite-atlas characterizations, ordinary scheme bridges, and separation witnesses**:
   `LocallyRingedSpace.isNoetherianFormalScheme_iff_exists_finite_cover`,
   `LocallyRingedSpace.isNoetherianFormalScheme_iff_exists_finset_cover`,
   `Scheme.instIsLocallyNoetherianFormalSchemeToLocallyRingedSpace`,
   `Scheme.instIsNoetherianFormalSchemeToLocallyRingedSpace`,
   `PowerSeries.instIsNoetherianFormalSchemeSpfAdicTopCommRingCat`, and the infinite-variable
   discrete formal spectrum separation witness
   `LocallyRingedSpace.exists_isAffineFormalScheme_not_isLocallyNoetherianFormalScheme`.

## Main declarations

* `AlgebraicGeometry.LocallyRingedSpace.IsNoetherianAffineFormalScheme`,
  `AlgebraicGeometry.LocallyRingedSpace.noetherianAffineFormalOpens`,
  `AlgebraicGeometry.LocallyRingedSpace.IsLocallyNoetherianFormalScheme`,
  `AlgebraicGeometry.LocallyRingedSpace.IsNoetherianFormalScheme`
* `AlgebraicGeometry.FormalScheme.IsLocallyNoetherian`,
  `AlgebraicGeometry.FormalScheme.IsNoetherian`
* `TauCeti.FormalScheme.Spf.instNoetherianSpace`,
  `TauCeti.FormalScheme.Spf.basicOpen_mem_noetherianAffineFormalOpens`,
  `TauCeti.FormalScheme.Spf.isBasis_noetherianAffineFormalOpens`
* `AlgebraicGeometry.LocallyRingedSpace.IsLocallyNoetherianFormalScheme.of_isOpenImmersion`,
  `TauCeti.FormalScheme.Spf.instIsNoetherianRingStalk`,
  `AlgebraicGeometry.LocallyRingedSpace.instIsNoetherianRingStalk`,
  `AlgebraicGeometry.LocallyRingedSpace.instNoetherianSpaceOfIsNoetherianFormalScheme`
* `AlgebraicGeometry.LocallyRingedSpace.isNoetherianFormalScheme_iff_exists_finite_cover`,
  `AlgebraicGeometry.Scheme.instIsLocallyNoetherianFormalSchemeToLocallyRingedSpace`,
  `AlgebraicGeometry.Scheme.instIsNoetherianFormalSchemeToLocallyRingedSpace`
-/

@[expose] public section

universe w v u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry Topology
open scoped PowerSeries

/-! ### 1. Noetherian affine formal schemes and opens -/

namespace AlgebraicGeometry.LocallyRingedSpace

/-- A locally ringed space `X` is a Noetherian affine formal scheme if it is isomorphic in
`LocallyRingedSpace` to `Spf A` for a Noetherian commutative complete separated adic ring `A` of
finite ideal type. -/
class IsNoetherianAffineFormalScheme (X : LocallyRingedSpace.{u}) : Prop where
  /-- Existence of a Noetherian adic coordinate ring `A` of finite ideal type with `X ≅ Spf A`. -/
  exists_noetherian_spf :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : TauCeti.IsAdicRing A) (_ : IsNoetherianRing A),
      Nonempty (X ≅ TauCeti.FormalScheme.Spf A)

/-- Characterization of `IsNoetherianAffineFormalScheme`: `X` is a Noetherian affine formal
scheme if and only if there exists a Noetherian complete separated adic ring `A` of finite ideal
type with `X ≅ Spf A`. -/
@[grind =]
theorem isNoetherianAffineFormalScheme_iff (X : LocallyRingedSpace.{u}) :
    X.IsNoetherianAffineFormalScheme ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
        (_ : TauCeti.IsAdicRing A) (_ : IsNoetherianRing A),
        Nonempty (X ≅ TauCeti.FormalScheme.Spf A) :=
  ⟨fun h ↦ h.exists_noetherian_spf, fun h ↦ ⟨h⟩⟩

namespace IsNoetherianAffineFormalScheme

/-- For any Noetherian adic ring `A` of finite ideal type, `Spf A` is a Noetherian affine formal
scheme. -/
instance spf (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] [IsNoetherianRing A] :
    (TauCeti.FormalScheme.Spf A).IsNoetherianAffineFormalScheme :=
  ⟨⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩⟩

/-- Being a Noetherian affine formal scheme transfers along isomorphisms in
`LocallyRingedSpace`. -/
theorem of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y)
    [hX : X.IsNoetherianAffineFormalScheme] : Y.IsNoetherianAffineFormalScheme := by
  obtain ⟨A, hCR, hTS, hTR, hAdic, hNoeth, ⟨eX⟩⟩ := hX.exists_noetherian_spf
  exact ⟨⟨A, hCR, hTS, hTR, hAdic, hNoeth, ⟨e.symm ≪≫ eX⟩⟩⟩

/-- Every Noetherian affine formal scheme is an affine formal scheme. -/
instance toIsAffineFormalScheme (X : LocallyRingedSpace.{u})
    [hX : X.IsNoetherianAffineFormalScheme] : X.IsAffineFormalScheme := by
  obtain ⟨A, hCR, hTS, hTR, hAdic, _, ⟨e⟩⟩ := hX.exists_noetherian_spf
  exact (isAffineFormalScheme_iff X).mpr ⟨A, hCR, hTS, hTR, hAdic, ⟨e⟩⟩

end IsNoetherianAffineFormalScheme

/-- Isomorphic locally ringed spaces are simultaneously Noetherian affine formal schemes. -/
theorem isNoetherianAffineFormalScheme_iff_of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y) :
    X.IsNoetherianAffineFormalScheme ↔ Y.IsNoetherianAffineFormalScheme :=
  ⟨fun _ ↦ IsNoetherianAffineFormalScheme.of_iso e,
    fun _ ↦ IsNoetherianAffineFormalScheme.of_iso e.symm⟩

/-- Every empty locally ringed space is a Noetherian affine formal scheme (isomorphic to
`Spf PUnit`). -/
instance instIsNoetherianAffineFormalSchemeOfIsEmpty (X : LocallyRingedSpace.{u}) [IsEmpty X] :
    X.IsNoetherianAffineFormalScheme := by
  let R := TauCeti.AdicTopCommRingCat.ofDiscrete PUnit.{u + 1}
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing PUnit.{u + 1})
  let S : LocallyRingedSpace.{u} := TauCeti.FormalScheme.Spf R
  have hSubR : Subsingleton R := inferInstanceAs (Subsingleton PUnit.{u + 1})
  have hcar : TauCeti.FormalScheme.Spf.carrier R = ∅ :=
    (TauCeti.FormalScheme.Spf.carrier_eq_empty_iff
      (TauCeti.IsAdicRing.ideal_spec R).2.1).mpr
      ((Ideal.eq_top_iff_one _).mpr (Subsingleton.elim (0 : R) (1 : R) ▸ Ideal.zero_mem _))
  have : IsEmpty S := ⟨fun (p : TauCeti.FormalScheme.Spf.carrier R) ↦
    (congrArg (p.1 ∈ ·) hcar).mp p.2⟩
  exact IsNoetherianAffineFormalScheme.of_iso
    ((emptyIsoOfIsEmpty S).symm ≪≫ emptyIsoOfIsEmpty X)

/-- The set of Noetherian affine formal open subsets of a locally ringed space `X`: open subsets
`U ⊆ X` whose restricted locally ringed space `X|_U` is a Noetherian affine formal scheme. -/
def noetherianAffineFormalOpens (X : LocallyRingedSpace.{u}) : Set (Opens X) :=
  {U : Opens X | (X.restrict U.isOpenEmbedding).IsNoetherianAffineFormalScheme}

/-- Explicit definition of `LocallyRingedSpace.noetherianAffineFormalOpens`. -/
theorem noetherianAffineFormalOpens_def (X : LocallyRingedSpace.{u}) :
    X.noetherianAffineFormalOpens =
      {U : Opens X | (X.restrict U.isOpenEmbedding).IsNoetherianAffineFormalScheme} :=
  rfl

/-- An open subset `U` of `X` belongs to `X.noetherianAffineFormalOpens` if and only if the open
restriction `X|_U` is a Noetherian affine formal scheme. -/
@[simp, grind =]
theorem mem_noetherianAffineFormalOpens_iff {X : LocallyRingedSpace.{u}} {U : Opens X} :
    U ∈ X.noetherianAffineFormalOpens ↔
      (X.restrict U.isOpenEmbedding).IsNoetherianAffineFormalScheme :=
  Iff.rfl

/-- The whole space `⊤` is a Noetherian affine formal open of `X` if and only if `X` is a
Noetherian affine formal scheme. -/
theorem top_mem_noetherianAffineFormalOpens_iff (X : LocallyRingedSpace.{u}) :
    (⊤ : Opens X) ∈ X.noetherianAffineFormalOpens ↔ X.IsNoetherianAffineFormalScheme :=
  isNoetherianAffineFormalScheme_iff_of_iso X.restrictTopIso

/-- The empty open subset `⊥` of any locally ringed space `X` is a Noetherian affine formal
open. -/
theorem bot_mem_noetherianAffineFormalOpens (X : LocallyRingedSpace.{u}) :
    (⊥ : Opens X) ∈ X.noetherianAffineFormalOpens := by
  rw [mem_noetherianAffineFormalOpens_iff]
  have : IsEmpty (X.restrict (⊥ : Opens X).isOpenEmbedding) := ⟨fun x ↦ x.2⟩
  infer_instance

/-- Every Noetherian affine formal open of `X` is an affine formal open of `X`. -/
theorem noetherianAffineFormalOpens_subset_affineFormalOpens (X : LocallyRingedSpace.{u}) :
    X.noetherianAffineFormalOpens ⊆ X.affineFormalOpens := by
  intro U hU
  rw [mem_noetherianAffineFormalOpens_iff] at hU
  rw [mem_affineFormalOpens_iff]
  infer_instance

/-! ### 2. Locally Noetherian and Noetherian formal schemes -/

/-- A locally ringed space `X` is a locally Noetherian formal scheme if every point `x ∈ X` admits
a Noetherian affine formal open neighborhood `U ∈ X.noetherianAffineFormalOpens`. -/
class IsLocallyNoetherianFormalScheme (X : LocallyRingedSpace.{u}) : Prop where
  /-- Existence of a Noetherian affine formal open neighborhood around every point of `X`. -/
  exists_noetherianAffineFormalOpen : ∀ x : X, ∃ U ∈ X.noetherianAffineFormalOpens, x ∈ U

/-- Characterization of `IsLocallyNoetherianFormalScheme`: `X` is a locally Noetherian formal
scheme if and only if every point of `X` admits a Noetherian affine formal open neighborhood. -/
@[grind =]
theorem isLocallyNoetherianFormalScheme_iff (X : LocallyRingedSpace.{u}) :
    X.IsLocallyNoetherianFormalScheme ↔ ∀ x : X, ∃ U ∈ X.noetherianAffineFormalOpens, x ∈ U :=
  ⟨fun h ↦ h.exists_noetherianAffineFormalOpen, fun h ↦ ⟨h⟩⟩

/-- `X` is a locally Noetherian formal scheme if and only if the supremum of its Noetherian affine
formal opens equals `⊤`. -/
theorem isLocallyNoetherianFormalScheme_iff_sSup_eq_top (X : LocallyRingedSpace.{u}) :
    X.IsLocallyNoetherianFormalScheme ↔ sSup X.noetherianAffineFormalOpens = ⊤ := by
  rw [isLocallyNoetherianFormalScheme_iff]
  refine ⟨fun h ↦ Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ ?_), fun h x ↦ ?_⟩
  · obtain ⟨U, hU, hxU⟩ := h x
    exact Opens.mem_sSup.mpr ⟨U, hU, hxU⟩
  · have hx : x ∈ sSup X.noetherianAffineFormalOpens := h.symm ▸ Opens.mem_top x
    exact Opens.mem_sSup.mp hx

namespace IsLocallyNoetherianFormalScheme

/-- On a locally Noetherian formal scheme `X`, the indexed supremum of all Noetherian affine formal
open subsets equals `⊤`. -/
theorem iSup_noetherianAffineFormalOpens_eq_top
    (X : LocallyRingedSpace.{u}) [hX : X.IsLocallyNoetherianFormalScheme] :
    ⨆ U : X.noetherianAffineFormalOpens, (U : Opens X) = ⊤ :=
  (sSup_eq_iSup' X.noetherianAffineFormalOpens).symm.trans
    ((isLocallyNoetherianFormalScheme_iff_sSup_eq_top X).mp hX)

/-- Every locally Noetherian formal scheme is a formal scheme. -/
instance toIsFormalScheme (X : LocallyRingedSpace.{u})
    [hX : X.IsLocallyNoetherianFormalScheme] : X.IsFormalScheme := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := hX.exists_noetherianAffineFormalOpen x
  exact ⟨U, noetherianAffineFormalOpens_subset_affineFormalOpens X hU, hxU⟩

end IsLocallyNoetherianFormalScheme

/-- A locally ringed space `X` is a Noetherian formal scheme if it is a locally Noetherian formal
scheme and its underlying topological space is quasi-compact. -/
@[mk_iff]
class IsNoetherianFormalScheme (X : LocallyRingedSpace.{u}) : Prop extends
    X.IsLocallyNoetherianFormalScheme, CompactSpace X

attribute [grind =] isNoetherianFormalScheme_iff

end AlgebraicGeometry.LocallyRingedSpace

namespace AlgebraicGeometry.FormalScheme

/-- A bundled formal scheme `X` is locally Noetherian if its underlying locally ringed space
`X.obj` is a locally Noetherian formal scheme. -/
protected class IsLocallyNoetherian (X : FormalScheme.{u}) : Prop where
  /-- The underlying locally ringed space is a locally Noetherian formal scheme. -/
  out : X.obj.IsLocallyNoetherianFormalScheme

/-- A bundled formal scheme `X` is locally Noetherian if and only if its underlying locally ringed
space `X.obj` is a locally Noetherian formal scheme. -/
@[simp, grind =]
theorem isLocallyNoetherian_iff (X : FormalScheme.{u}) :
    X.IsLocallyNoetherian ↔ X.obj.IsLocallyNoetherianFormalScheme :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Underlying `IsLocallyNoetherianFormalScheme` instance on `X.obj` for a locally Noetherian
bundled `FormalScheme`. -/
instance instIsLocallyNoetherianFormalSchemeObj (X : FormalScheme.{u})
    [hX : X.IsLocallyNoetherian] : X.obj.IsLocallyNoetherianFormalScheme :=
  hX.out

/-- Bundling a locally Noetherian formal scheme via `FormalScheme.of` yields a locally Noetherian
`FormalScheme`. -/
instance instIsLocallyNoetherianOf (X : LocallyRingedSpace.{u})
    [hX : X.IsLocallyNoetherianFormalScheme] : (of X).IsLocallyNoetherian := by
  rw [isLocallyNoetherian_iff, of_obj]
  exact hX

/-- A bundled formal scheme `X` is Noetherian if its underlying locally ringed space `X.obj` is a
Noetherian formal scheme. -/
protected class IsNoetherian (X : FormalScheme.{u}) : Prop where
  /-- The underlying locally ringed space is a Noetherian formal scheme. -/
  out : X.obj.IsNoetherianFormalScheme

/-- A bundled formal scheme `X` is Noetherian if and only if its underlying locally ringed space
`X.obj` is a Noetherian formal scheme. -/
@[simp, grind =]
theorem isNoetherian_iff (X : FormalScheme.{u}) :
    X.IsNoetherian ↔ X.obj.IsNoetherianFormalScheme :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Underlying `IsNoetherianFormalScheme` instance on `X.obj` for a Noetherian bundled
`FormalScheme`. -/
instance instIsNoetherianFormalSchemeObj (X : FormalScheme.{u}) [hX : X.IsNoetherian] :
    X.obj.IsNoetherianFormalScheme :=
  hX.out

namespace IsNoetherian

/-- Every Noetherian bundled `FormalScheme` is locally Noetherian. -/
instance toIsLocallyNoetherian (X : FormalScheme.{u}) [X.IsNoetherian] :
    X.IsLocallyNoetherian :=
  ⟨inferInstance⟩

/-- Every Noetherian bundled `FormalScheme` has a quasi-compact underlying space. -/
instance compactSpace (X : FormalScheme.{u}) [X.IsNoetherian] : CompactSpace X :=
  inferInstanceAs (CompactSpace X.obj)

end IsNoetherian

/-- Bundling a Noetherian formal scheme via `FormalScheme.of` yields a Noetherian
`FormalScheme`. -/
instance instIsNoetherianOf (X : LocallyRingedSpace.{u}) [hX : X.IsNoetherianFormalScheme] :
    (of X).IsNoetherian := by
  rw [isNoetherian_iff, of_obj]
  exact hX

end AlgebraicGeometry.FormalScheme

/-! ### 3. Topological Noetherianity of `Spf A`, completed localizations, and open immersions -/

namespace TauCeti.FormalScheme.Spf

/-- For a Noetherian adic ring `A` of finite ideal type, the underlying topological space of
`Spf A` is a Noetherian topological space (homeomorphic to `Spec(A ⧸ I)`). -/
instance instNoetherianSpace (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsAdicRing A] [IsNoetherianRing A] : NoetherianSpace (Spf A) := by
  have : IsNoetherianRing (A ⧸ IsAdicRing.ideal A) := inferInstance
  exact (noetherianSpace_iff_of_homeomorph
    (homeomorphSpecQuotient (IsAdicRing.ideal_spec A).2.1)).mpr inferInstance

/-- For a Noetherian adic ring `A` of finite ideal type, the underlying topological space of
`Spf A` is quasi-compact. -/
instance instCompactSpace (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsAdicRing A] [IsNoetherianRing A] : CompactSpace (Spf A) :=
  inferInstance

/-- For a Noetherian adic ring `A` of finite ideal type and `f ∈ A`, the distinguished basic open
subset `D(f) ⊆ Spf A` is a Noetherian affine formal open of `Spf A`, isomorphic to `Spf(A_{f})`
with `A_{f}` Noetherian. -/
theorem basicOpen_mem_noetherianAffineFormalOpens {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] [IsNoetherianRing A] (f : A) :
    (basicOpen f : Opens (Spf A)) ∈ (Spf A).noetherianAffineFormalOpens :=
  LocallyRingedSpace.IsNoetherianAffineFormalScheme.of_iso (restrictBasicOpenIso f).symm

/-- For any Noetherian adic ring `A` of finite ideal type, the Noetherian affine formal opens of
`Spf A` form a basis for its topology. -/
theorem isBasis_noetherianAffineFormalOpens (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] [IsNoetherianRing A] :
    Opens.IsBasis (Spf A).noetherianAffineFormalOpens := by
  rw [Opens.isBasis_iff_nbhd]
  intro W p hpW
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfW⟩ := (Opens.isBasis_iff_nbhd.mp isBasis_basicOpen) hpW
  exact ⟨basicOpen f, basicOpen_mem_noetherianAffineFormalOpens f, hpf, hfW⟩

end TauCeti.FormalScheme.Spf

namespace AlgebraicGeometry.LocallyRingedSpace

namespace IsNoetherianAffineFormalScheme

/-- Every Noetherian affine formal scheme has a Noetherian underlying topological space. -/
theorem noetherianSpace (X : LocallyRingedSpace.{u})
    [hX : X.IsNoetherianAffineFormalScheme] : NoetherianSpace X := by
  obtain ⟨A, hCR, hTS, hTR, hAdic, hNoeth, ⟨e⟩⟩ := hX.exists_noetherian_spf
  have hSpf : NoetherianSpace (LocallyRingedSpace.forgetToTop.obj
      (TauCeti.FormalScheme.Spf A)) :=
    TauCeti.FormalScheme.Spf.instNoetherianSpace A
  exact (noetherianSpace_iff_of_homeomorph
    (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e))).mpr hSpf

/-- Every Noetherian affine formal scheme has a quasi-compact underlying topological space. -/
theorem compactSpace (X : LocallyRingedSpace.{u})
    [X.IsNoetherianAffineFormalScheme] : CompactSpace X :=
  have := noetherianSpace X
  inferInstance

/-- Every Noetherian affine formal scheme is a locally Noetherian formal scheme (covered by
`⊤`). -/
instance toIsLocallyNoetherianFormalScheme
    (X : LocallyRingedSpace.{u}) [hX : X.IsNoetherianAffineFormalScheme] :
    X.IsLocallyNoetherianFormalScheme :=
  ⟨fun x ↦ ⟨⊤, (top_mem_noetherianAffineFormalOpens_iff X).mpr hX, Opens.mem_top x⟩⟩

/-- Every Noetherian affine formal scheme is a Noetherian formal scheme. -/
instance toIsNoetherianFormalScheme (X : LocallyRingedSpace.{u})
    [X.IsNoetherianAffineFormalScheme] : X.IsNoetherianFormalScheme :=
  have := compactSpace X
  { toIsLocallyNoetherianFormalScheme := inferInstance
    toCompactSpace := inferInstance }

end IsNoetherianAffineFormalScheme

namespace IsLocallyNoetherianFormalScheme

/-- For any Noetherian adic ring `A` of finite ideal type, `Spf A` is a locally Noetherian formal
scheme. -/
instance spf (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] [IsNoetherianRing A] :
    (TauCeti.FormalScheme.Spf A).IsLocallyNoetherianFormalScheme :=
  inferInstance

end IsLocallyNoetherianFormalScheme

namespace IsNoetherianFormalScheme

/-- For any Noetherian adic ring `A` of finite ideal type, `Spf A` is a Noetherian formal
scheme. -/
instance spf (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] [IsNoetherianRing A] :
    (TauCeti.FormalScheme.Spf A).IsNoetherianFormalScheme :=
  inferInstance

end IsNoetherianFormalScheme

/-- Every empty locally ringed space is a Noetherian formal scheme. -/
instance instIsNoetherianFormalSchemeOfIsEmpty (X : LocallyRingedSpace.{u}) [IsEmpty X] :
    X.IsNoetherianFormalScheme :=
  inferInstance

/-- A locally ringed space `X` is a locally Noetherian formal scheme if and only if its Noetherian
affine formal opens `X.noetherianAffineFormalOpens` form a basis for the topology of `X`. -/
theorem isLocallyNoetherianFormalScheme_iff_isBasis_noetherianAffineFormalOpens
    (X : LocallyRingedSpace.{u}) :
    X.IsLocallyNoetherianFormalScheme ↔ Opens.IsBasis X.noetherianAffineFormalOpens := by
  refine ⟨fun hX ↦ ?_, fun hB ↦ ⟨fun x ↦ ?_⟩⟩
  · rw [Opens.isBasis_iff_nbhd]
    intro W x hxW
    obtain ⟨U, hUaff, hxU⟩ := hX.exists_noetherianAffineFormalOpen x
    rw [mem_noetherianAffineFormalOpens_iff, isNoetherianAffineFormalScheme_iff] at hUaff
    obtain ⟨A, hCR, hTS, hTR, hAdic, hNoeth, ⟨e⟩⟩ := hUaff
    let u0 : X.restrict U.isOpenEmbedding := ⟨x, hxU⟩
    let i_U : X.restrict U.isOpenEmbedding ⟶ X := X.ofRestrict U.isOpenEmbedding
    have hi_U_open : IsOpenEmbedding i_U.base := U.isOpenEmbedding
    let W_U : Opens (X.restrict U.isOpenEmbedding) := (Opens.map i_U.base).obj W
    have hu0_WU : u0 ∈ W_U := hxW
    let W_Spf : Opens (TauCeti.FormalScheme.Spf A) := (Opens.map e.inv.base).obj W_U
    have hp_WSpf : e.hom.base u0 ∈ W_Spf := by
      change e.inv.base (e.hom.base u0) ∈ W_U
      rw [LocallyRingedSpace.iso_hom_base_inv_base_apply]
      exact hu0_WU
    obtain ⟨V_Spf, hV_Spf_aff, hp_VSpf, hV_Spf_le⟩ :=
      (Opens.isBasis_iff_nbhd.mp
        (TauCeti.FormalScheme.Spf.isBasis_noetherianAffineFormalOpens A)) hp_WSpf
    let V_U : Opens (X.restrict U.isOpenEmbedding) := (Opens.map e.hom.base).obj V_Spf
    let V : Opens X := hi_U_open.functor.obj V_U
    have hxV : x ∈ V := ⟨u0, hp_VSpf, rfl⟩
    have hVW : V ≤ W := by
      rintro _ ⟨u, hu, rfl⟩
      have hu_inv : e.inv.base (e.hom.base u) ∈ W_U := hV_Spf_le hu
      rw [LocallyRingedSpace.iso_hom_base_inv_base_apply] at hu_inv
      exact hu_inv
    refine ⟨V, ?_, hxV, hVW⟩
    rw [mem_noetherianAffineFormalOpens_iff]
    let j1 : (TauCeti.FormalScheme.Spf A).restrict V_Spf.isOpenEmbedding ⟶ X :=
      (TauCeti.FormalScheme.Spf A).ofRestrict V_Spf.isOpenEmbedding ≫ e.inv ≫ i_U
    let j2 : X.restrict V.isOpenEmbedding ⟶ X := X.ofRestrict V.isOpenEmbedding
    have : LocallyRingedSpace.IsOpenImmersion j1 := inferInstance
    have : LocallyRingedSpace.IsOpenImmersion j2 := inferInstance
    have hrange : Set.range j1.base = Set.range j2.base := by
      ext z
      simp only [j1, j2, LocallyRingedSpace.comp_base, TopCat.coe_comp, Function.comp_apply,
        Set.mem_range]
      constructor
      · rintro ⟨q, rfl⟩
        have hq : e.hom.base (e.inv.base q.1) ∈ V_Spf := by
          rw [LocallyRingedSpace.iso_inv_base_hom_base_apply]
          exact q.2
        exact ⟨⟨i_U.base (e.inv.base q.1), ⟨e.inv.base q.1, hq, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨_, ⟨u, hu, rfl⟩⟩, rfl⟩
        refine ⟨⟨e.hom.base u, hu⟩, ?_⟩
        change i_U.base (e.inv.base (e.hom.base u)) = i_U.base u
        rw [LocallyRingedSpace.iso_hom_base_inv_base_apply]
    have : ((TauCeti.FormalScheme.Spf A).restrict
        V_Spf.isOpenEmbedding).IsNoetherianAffineFormalScheme := hV_Spf_aff
    exact IsNoetherianAffineFormalScheme.of_iso (restrictIsoOfRangeEq j1 j2 hrange)
  · obtain ⟨U, hU, hxU, -⟩ := (Opens.isBasis_iff_nbhd.mp hB) (Opens.mem_top x)
    exact ⟨U, hU, hxU⟩

/-- On any Noetherian affine formal scheme `X`, the Noetherian affine formal opens form a
topological basis. -/
theorem IsNoetherianAffineFormalScheme.isBasis_noetherianAffineFormalOpens
    (X : LocallyRingedSpace.{u}) [X.IsNoetherianAffineFormalScheme] :
    Opens.IsBasis X.noetherianAffineFormalOpens :=
  (isLocallyNoetherianFormalScheme_iff_isBasis_noetherianAffineFormalOpens X).mp inferInstance

/-- If `j : Y ⟶ X` is an open immersion of locally ringed spaces into a locally Noetherian formal
scheme `X`, then `Y` is a locally Noetherian formal scheme. -/
theorem IsLocallyNoetherianFormalScheme.of_isOpenImmersion {Y X : LocallyRingedSpace.{u}}
    (j : Y ⟶ X) [hj : LocallyRingedSpace.IsOpenImmersion j]
    [hX : X.IsLocallyNoetherianFormalScheme] :
    Y.IsLocallyNoetherianFormalScheme := by
  refine ⟨fun y ↦ ?_⟩
  have hB : Opens.IsBasis X.noetherianAffineFormalOpens :=
    (isLocallyNoetherianFormalScheme_iff_isBasis_noetherianAffineFormalOpens X).mp hX
  let U_j : Opens X := ⟨Set.range j.base, hj.base_open.isOpen_range⟩
  have hjy : j.base y ∈ U_j := ⟨y, rfl⟩
  obtain ⟨V, hVaff, hjyV, hVle⟩ := (Opens.isBasis_iff_nbhd.mp hB) hjy
  let V0 : Opens Y := (Opens.map j.base).obj V
  have hyV0 : y ∈ V0 := hjyV
  refine ⟨V0, ?_, hyV0⟩
  rw [mem_noetherianAffineFormalOpens_iff]
  let i1 : X.restrict V.isOpenEmbedding ⟶ X := X.ofRestrict V.isOpenEmbedding
  let i2 : Y.restrict V0.isOpenEmbedding ⟶ X := Y.ofRestrict V0.isOpenEmbedding ≫ j
  have : LocallyRingedSpace.IsOpenImmersion i1 := inferInstance
  have : LocallyRingedSpace.IsOpenImmersion i2 := inferInstance
  have hrange : Set.range i1.base = Set.range i2.base := by
    ext x
    simp only [i1, i2, LocallyRingedSpace.comp_base, TopCat.coe_comp, Function.comp_apply,
      Set.mem_range]
    constructor
    · rintro ⟨⟨x, hxV⟩, rfl⟩
      obtain ⟨y', rfl⟩ := hVle hxV
      exact ⟨⟨y', hxV⟩, rfl⟩
    · rintro ⟨⟨y', hy'⟩, rfl⟩
      exact ⟨⟨j.base y', hy'⟩, rfl⟩
  have : (X.restrict V.isOpenEmbedding).IsNoetherianAffineFormalScheme := hVaff
  exact IsNoetherianAffineFormalScheme.of_iso (restrictIsoOfRangeEq i1 i2 hrange)

/-- Every open restriction `X|_U` of a locally Noetherian formal scheme `X` is a locally Noetherian
formal scheme. -/
instance instIsLocallyNoetherianFormalSchemeRestrict (X : LocallyRingedSpace.{u})
    [X.IsLocallyNoetherianFormalScheme] (U : Opens X) :
    (X.restrict U.isOpenEmbedding).IsLocallyNoetherianFormalScheme :=
  IsLocallyNoetherianFormalScheme.of_isOpenImmersion (X.ofRestrict U.isOpenEmbedding)

/-- Open cover criterion: if a locally ringed space `X` is covered by a family of open immersions
`j i : U i ⟶ X` whose sources `U i` are locally Noetherian formal schemes, then `X` is a locally
Noetherian formal scheme. -/
theorem IsLocallyNoetherianFormalScheme.of_openImmersion_cover {ι : Type*}
    {U : ι → LocallyRingedSpace.{u}} {X : LocallyRingedSpace.{u}} (j : ∀ i, U i ⟶ X)
    [hj : ∀ i, LocallyRingedSpace.IsOpenImmersion (j i)]
    [hU : ∀ i, (U i).IsLocallyNoetherianFormalScheme]
    (hcov : ∀ x : X, ∃ (i : ι) (u : U i), (j i).base u = x) :
    X.IsLocallyNoetherianFormalScheme := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨i, u, rfl⟩ := hcov x
  obtain ⟨W, hWaff, huW⟩ := (hU i).exists_noetherianAffineFormalOpen u
  let V : Opens X := (hj i).base_open.functor.obj W
  have hjuV : (j i).base u ∈ V := ⟨u, huW, rfl⟩
  refine ⟨V, ?_, hjuV⟩
  rw [mem_noetherianAffineFormalOpens_iff]
  let i1 : (U i).restrict W.isOpenEmbedding ⟶ X := (U i).ofRestrict W.isOpenEmbedding ≫ j i
  let i2 : X.restrict V.isOpenEmbedding ⟶ X := X.ofRestrict V.isOpenEmbedding
  have : LocallyRingedSpace.IsOpenImmersion i1 := inferInstance
  have : LocallyRingedSpace.IsOpenImmersion i2 := inferInstance
  have hrange : Set.range i1.base = Set.range i2.base := by
    ext z
    simp only [i1, i2, LocallyRingedSpace.comp_base, TopCat.coe_comp, Function.comp_apply,
      Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨(j i).base w.1, ⟨w.1, w.2, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, ⟨w, hw, rfl⟩⟩, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have : ((U i).restrict W.isOpenEmbedding).IsNoetherianAffineFormalScheme := hWaff
  exact IsNoetherianAffineFormalScheme.of_iso (restrictIsoOfRangeEq i1 i2 hrange)

/-- Being a locally Noetherian formal scheme transfers along isomorphisms in
`LocallyRingedSpace`. -/
theorem IsLocallyNoetherianFormalScheme.of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y)
    [X.IsLocallyNoetherianFormalScheme] : Y.IsLocallyNoetherianFormalScheme :=
  IsLocallyNoetherianFormalScheme.of_isOpenImmersion e.inv

/-- Isomorphic locally ringed spaces are simultaneously locally Noetherian formal schemes. -/
theorem isLocallyNoetherianFormalScheme_iff_of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y) :
    X.IsLocallyNoetherianFormalScheme ↔ Y.IsLocallyNoetherianFormalScheme :=
  ⟨fun _ ↦ IsLocallyNoetherianFormalScheme.of_iso e,
    fun _ ↦ IsLocallyNoetherianFormalScheme.of_iso e.symm⟩

/-- Being a Noetherian formal scheme transfers along isomorphisms in `LocallyRingedSpace`. -/
theorem IsNoetherianFormalScheme.of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y)
    [hX : X.IsNoetherianFormalScheme] : Y.IsNoetherianFormalScheme := by
  have : Y.IsLocallyNoetherianFormalScheme := IsLocallyNoetherianFormalScheme.of_iso e
  have hCompX : CompactSpace (LocallyRingedSpace.forgetToTop.obj X) := hX.toCompactSpace
  have : CompactSpace Y :=
    (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)).compactSpace
  exact ⟨⟩

/-- Isomorphic locally ringed spaces are simultaneously Noetherian formal schemes. -/
theorem isNoetherianFormalScheme_iff_of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y) :
    X.IsNoetherianFormalScheme ↔ Y.IsNoetherianFormalScheme :=
  ⟨fun _ ↦ IsNoetherianFormalScheme.of_iso e, fun _ ↦ IsNoetherianFormalScheme.of_iso e.symm⟩

end AlgebraicGeometry.LocallyRingedSpace

/-! ### 4. Stalk Noetherianity and Noetherian topological spaces -/

namespace TauCeti.FormalScheme.Spf

/-- At every open prime `p` of a Noetherian adic ring `A` of finite ideal type, the stalk
`O_{Spf A, p}` is a Noetherian local ring. -/
instance instIsNoetherianRingStalk (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] [IsNoetherianRing A] (p : Spf A) :
    IsNoetherianRing ((Spf A).presheaf.stalk p) := by
  let p' : carrier A := p
  let e : colimit (completedNeighbourhoodDiagram p') ≅ (Spf A).presheaf.stalk p :=
    completedNeighbourhoodColimitIso p' (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1
  exact isNoetherianRing_of_ringEquiv _ e.commRingCatIsoToRingEquiv

end TauCeti.FormalScheme.Spf

namespace AlgebraicGeometry.LocallyRingedSpace

/-- On a locally Noetherian formal scheme `X`, every stalk `O_{X, x}` is a Noetherian ring. -/
instance instIsNoetherianRingStalk (X : LocallyRingedSpace.{u})
    [hX : X.IsLocallyNoetherianFormalScheme] (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU⟩ := hX.exists_noetherianAffineFormalOpen x
  rw [mem_noetherianAffineFormalOpens_iff, isNoetherianAffineFormalScheme_iff] at hU
  obtain ⟨A, hCR, hTS, hTR, hAdic, hNoeth, ⟨e⟩⟩ := hU
  let u : X.restrict U.isOpenEmbedding := ⟨x, hxU⟩
  let j : TauCeti.FormalScheme.Spf A ⟶ X := e.inv ≫ X.ofRestrict U.isOpenEmbedding
  have : LocallyRingedSpace.IsOpenImmersion j := inferInstance
  let p : TauCeti.FormalScheme.Spf A := e.hom.base u
  have hp : j.base p = x := by
    change (X.ofRestrict U.isOpenEmbedding).base (e.inv.base (e.hom.base u)) = x
    rw [LocallyRingedSpace.iso_hom_base_inv_base_apply]
    rfl
  have : IsIso (j.stalkMap p) := LocallyRingedSpace.IsOpenImmersion.stalk_iso j p
  have hNoethJ : IsNoetherianRing (X.presheaf.stalk (j.base p)) :=
    isNoetherianRing_of_ringEquiv ((TauCeti.FormalScheme.Spf A).presheaf.stalk p)
      (asIso (j.stalkMap p)).symm.commRingCatIsoToRingEquiv
  exact hp ▸ hNoethJ

namespace IsLocallyNoetherianFormalScheme

/-- On a locally Noetherian formal scheme `X`, every point admits an open neighborhood whose
subspace topology is Noetherian (`X` is locally Noetherian as a topological space). -/
theorem exists_open_noetherianSpace (X : LocallyRingedSpace.{u})
    [hX : X.IsLocallyNoetherianFormalScheme] (x : X) :
    ∃ U : Opens X, x ∈ U ∧ NoetherianSpace U := by
  obtain ⟨U, hU, hxU⟩ := hX.exists_noetherianAffineFormalOpen x
  rw [mem_noetherianAffineFormalOpens_iff] at hU
  exact ⟨U, hxU, IsNoetherianAffineFormalScheme.noetherianSpace (X.restrict U.isOpenEmbedding)⟩

/-- Every locally Noetherian formal scheme has a locally connected underlying topological space. -/
instance locallyConnectedSpace (X : LocallyRingedSpace.{u})
    [hX : X.IsLocallyNoetherianFormalScheme] : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x s hs
  have hB : Opens.IsBasis X.noetherianAffineFormalOpens :=
    (isLocallyNoetherianFormalScheme_iff_isBasis_noetherianAffineFormalOpens X).mp hX
  have hx_int : x ∈ (⟨interior s, isOpen_interior⟩ : Opens X) :=
    mem_interior_iff_mem_nhds.mpr hs
  obtain ⟨W, hW, hxW, hWs⟩ := (Opens.isBasis_iff_nbhd.mp hB) hx_int
  rw [mem_noetherianAffineFormalOpens_iff] at hW
  have : NoetherianSpace W :=
    IsNoetherianAffineFormalScheme.noetherianSpace (X.restrict W.isOpenEmbedding)
  refine ⟨(↑) '' connectedComponent (⟨x, hxW⟩ : W), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact interior_subset (hWs y.2)
  · exact W.isOpen.isOpenMap_subtype_val _ isOpen_connectedComponent
  · exact ⟨⟨x, hxW⟩, mem_connectedComponent, rfl⟩
  · exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

end IsLocallyNoetherianFormalScheme

/-! ### 5. Finite-atlas criteria and Noetherian topological spaces -/

/-- A locally ringed space `X` is a Noetherian formal scheme if and only if there exists a finite
set `s : Finset (Opens X)` of Noetherian affine formal opens whose supremum covers `X`. -/
theorem isNoetherianFormalScheme_iff_exists_finset_cover (X : LocallyRingedSpace.{u}) :
    X.IsNoetherianFormalScheme ↔
      ∃ s : Finset (Opens X),
        (↑s : Set (Opens X)) ⊆ X.noetherianAffineFormalOpens ∧
          sSup (↑s : Set (Opens X)) = ⊤ := by
  rw [isNoetherianFormalScheme_iff]
  constructor
  · rintro ⟨hLoc, hComp⟩
    choose U hUnoeth hxU using hLoc.exists_noetherianAffineFormalOpen
    have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, (U x : Set X) :=
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
    obtain ⟨t, ht⟩ := hComp.isCompact_univ.elim_finite_subcover
      (fun x : X ↦ (U x : Set X)) (fun x ↦ (U x).isOpen) hcov
    classical
    refine ⟨t.image U, fun V hV ↦ ?_, Opens.ext ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hV
      exact hUnoeth x
    · rw [Opens.coe_sSup, Opens.coe_top, Set.eq_univ_iff_forall]
      intro x
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
      obtain ⟨hy_mem, hxUy⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_image_of_mem U hy_mem)) hxUy
  · rintro ⟨s, hs, htop⟩
    refine ⟨⟨fun x ↦ ?_⟩, ⟨?_⟩⟩
    · obtain ⟨U, hUs, hxU⟩ := Opens.mem_sSup.mp (htop.symm ▸ Opens.mem_top x)
      exact ⟨U, hs hUs, hxU⟩
    · have huniv : (Set.univ : Set X) = ⋃ U : (↑s : Set (Opens X)), (U.1 : Set X) := by
        rw [← Opens.coe_top, ← htop, Opens.coe_sSup, Set.biUnion_eq_iUnion]
      rw [huniv]
      refine isCompact_iUnion fun U ↦ ?_
      have : (X.restrict U.1.isOpenEmbedding).IsNoetherianAffineFormalScheme := hs U.2
      exact isCompact_iff_compactSpace.mpr
        (IsNoetherianAffineFormalScheme.compactSpace (X.restrict U.1.isOpenEmbedding))

/-- A locally ringed space `X` is a Noetherian formal scheme if and only if it is covered by a
family of Noetherian affine formal opens indexed by a finite type `ι : Type u`. -/
theorem isNoetherianFormalScheme_iff_exists_finite_cover (X : LocallyRingedSpace.{u}) :
    X.IsNoetherianFormalScheme ↔
      ∃ (ι : Type u) (_ : Finite ι) (U : ι → Opens X),
        (∀ i, U i ∈ X.noetherianAffineFormalOpens) ∧ ⨆ i, U i = ⊤ := by
  rw [isNoetherianFormalScheme_iff_exists_finset_cover]
  constructor
  · rintro ⟨s, hs, htop⟩
    refine ⟨ULift.{u} s, inferInstance, fun i ↦ i.down.1, fun i ↦ hs i.down.2, Opens.ext ?_⟩
    rw [← htop, Opens.coe_sSup]
    ext x
    simp only [Opens.mem_iSup, Set.mem_iUnion, SetLike.mem_coe, ULift.exists, Subtype.exists]
  · rintro ⟨ι, hFin, U, hU, htop⟩
    classical
    cases nonempty_fintype ι
    refine ⟨Finset.univ.image U, fun V hV ↦ ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hV
      exact hU i
    · rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ, sSup_range]

/-- Every Noetherian formal scheme has a Noetherian underlying topological space. -/
instance instNoetherianSpaceOfIsNoetherianFormalScheme (X : LocallyRingedSpace.{u})
    [hX : X.IsNoetherianFormalScheme] : NoetherianSpace X := by
  obtain ⟨ι, hFin, U, hU, htop⟩ := (isNoetherianFormalScheme_iff_exists_finite_cover X).mp hX
  apply noetherian_univ_iff.mp
  have huniv : (Set.univ : Set X) = ⋃ i : ι, (U i : Set X) := by
    rw [← Opens.coe_top, ← htop]
    ext x
    simp only [Opens.mem_iSup, Set.mem_iUnion, SetLike.mem_coe]
  rw [huniv]
  have : ∀ i : ι, NoetherianSpace (U i : Set X) := fun i ↦ by
    have : (X.restrict (U i).isOpenEmbedding).IsNoetherianAffineFormalScheme := hU i
    exact IsNoetherianAffineFormalScheme.noetherianSpace (X.restrict (U i).isOpenEmbedding)
  exact NoetherianSpace.iUnion fun i ↦ (U i : Set X)

/-- Every open immersion into a Noetherian formal scheme has a Noetherian formal scheme as its
source (since subspaces of Noetherian spaces are Noetherian and hence quasi-compact). -/
theorem IsNoetherianFormalScheme.of_isOpenImmersion {Y X : LocallyRingedSpace.{u}}
    (j : Y ⟶ X) [hj : LocallyRingedSpace.IsOpenImmersion j] [X.IsNoetherianFormalScheme] :
    Y.IsNoetherianFormalScheme := by
  have : Y.IsLocallyNoetherianFormalScheme := IsLocallyNoetherianFormalScheme.of_isOpenImmersion j
  have hNoethX : NoetherianSpace X.toPresheafedSpace :=
    instNoetherianSpaceOfIsNoetherianFormalScheme X
  have : NoetherianSpace Y := hj.base_open.isInducing.noetherianSpace
  exact ⟨⟩

/-- Every open restriction `X|_U` of a Noetherian formal scheme `X` is a Noetherian formal
scheme. -/
instance instIsNoetherianFormalSchemeRestrict (X : LocallyRingedSpace.{u})
    [X.IsNoetherianFormalScheme] (U : Opens X) :
    (X.restrict U.isOpenEmbedding).IsNoetherianFormalScheme :=
  IsNoetherianFormalScheme.of_isOpenImmersion (X.ofRestrict U.isOpenEmbedding)

end AlgebraicGeometry.LocallyRingedSpace

namespace AlgebraicGeometry.FormalScheme

/-- Every Noetherian bundled `FormalScheme` has a Noetherian underlying topological space. -/
instance instNoetherianSpace (X : FormalScheme.{u}) [X.IsNoetherian] : NoetherianSpace X :=
  inferInstanceAs (NoetherianSpace X.obj)

/-- At every point `x` of a locally Noetherian bundled `FormalScheme`, the stalk `O_{X, x}` is a
Noetherian local ring. -/
instance instIsNoetherianRingStalk (X : FormalScheme.{u}) [X.IsLocallyNoetherian] (x : X) :
    IsNoetherianRing (X.obj.presheaf.stalk x) :=
  inferInstance

end AlgebraicGeometry.FormalScheme

/-! ### 6. Bridges from ordinary schemes and power series, and non-Noetherian witnesses -/

namespace AlgebraicGeometry.Scheme

/-- For every locally Noetherian scheme `X`, its underlying locally ringed space
`X.toLocallyRingedSpace` is a locally Noetherian formal scheme. -/
instance instIsLocallyNoetherianFormalSchemeToLocallyRingedSpace (X : Scheme.{u})
    [IsLocallyNoetherian X] : X.toLocallyRingedSpace.IsLocallyNoetherianFormalScheme := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (Opens.mem_top x)
  have hNoethΓ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let R := TauCeti.AdicTopCommRingCat.ofDiscrete Γ(X, U)
  have : IsNoetherianRing R := hNoethΓ
  let e1 : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
      (Spec Γ(X, U)).toLocallyRingedSpace :=
    Scheme.forgetToLocallyRingedSpace.mapIso hU.isoSpec
  let e2 : (Spec Γ(X, U)).toLocallyRingedSpace ≅ TauCeti.FormalScheme.Spf R :=
    (TauCeti.FormalScheme.Spf.discreteIsoSpec R).symm
  exact ⟨U, LocallyRingedSpace.IsNoetherianAffineFormalScheme.of_iso (e1 ≪≫ e2).symm, hxU⟩

/-- For every Noetherian scheme `X`, its underlying locally ringed space `X.toLocallyRingedSpace`
is a Noetherian formal scheme. -/
instance instIsNoetherianFormalSchemeToLocallyRingedSpace (X : Scheme.{u}) [IsNoetherian X] :
    X.toLocallyRingedSpace.IsNoetherianFormalScheme where
  toIsLocallyNoetherianFormalScheme := inferInstance
  toCompactSpace := inferInstanceAs (CompactSpace X)

/-- `Scheme.toFormalSchemeFunctor` carries locally Noetherian schemes to locally Noetherian formal
schemes. -/
instance instIsLocallyNoetherianToFormalSchemeFunctorObj (X : Scheme.{u})
    [IsLocallyNoetherian X] : (toFormalSchemeFunctor.obj X).IsLocallyNoetherian := by
  rw [FormalScheme.isLocallyNoetherian_iff, toFormalSchemeFunctor_obj_obj]
  infer_instance

/-- `Scheme.toFormalSchemeFunctor` carries Noetherian schemes to Noetherian formal schemes. -/
instance instIsNoetherianToFormalSchemeFunctorObj (X : Scheme.{u}) [IsNoetherian X] :
    (toFormalSchemeFunctor.obj X).IsNoetherian := by
  rw [FormalScheme.isNoetherian_iff, toFormalSchemeFunctor_obj_obj]
  infer_instance

end AlgebraicGeometry.Scheme

namespace PowerSeries

/-- Over any Noetherian commutative ring `R`, the `(X)`-adic formal power series ring
`PowerSeries.adicTopCommRingCat R` is a Noetherian ring. -/
instance instIsNoetherianRingAdicTopCommRingCat (R : Type u) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (adicTopCommRingCat R) :=
  inferInstanceAs (IsNoetherianRing R⟦X⟧)

/-- Over any Noetherian commutative ring `R`, `Spf(R⟦X⟧)` (for the `(X)`-adic topology) is a
Noetherian affine formal scheme. -/
instance instIsNoetherianAffineFormalSchemeSpfAdicTopCommRingCat (R : Type u) [CommRing R]
    [IsNoetherianRing R] :
    (TauCeti.FormalScheme.spfFunctor.obj
      (op (adicTopCommRingCat R))).IsNoetherianAffineFormalScheme := by
  rw [TauCeti.FormalScheme.spfFunctor_obj]
  infer_instance

/-- Over any Noetherian commutative ring `R`, `Spf(R⟦X⟧)` (for the `(X)`-adic topology) is a
Noetherian formal scheme. -/
instance instIsNoetherianFormalSchemeSpfAdicTopCommRingCat (R : Type u) [CommRing R]
    [IsNoetherianRing R] :
    (TauCeti.FormalScheme.spfFunctor.obj (op (adicTopCommRingCat R))).IsNoetherianFormalScheme :=
  inferInstance

end PowerSeries

namespace AlgebraicGeometry.LocallyRingedSpace

private theorem not_isNoetherianRing_localization_mvPolynomial_nat_rat :
    ¬ IsNoetherianRing (Localization.AtPrime (MvPolynomial.idealOfVars ℕ ℚ)) := by
  have hPprime : (MvPolynomial.idealOfVars ℕ ℚ).IsPrime := inferInstance
  intro hNoeth
  let L := Localization.AtPrime (MvPolynomial.idealOfVars ℕ ℚ)
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg L).mp hNoeth
    ((MvPolynomial.idealOfVars ℕ ℚ).map (algebraMap (MvPolynomial ℕ ℚ) L))
  have hsurj : ∀ g : s, ∃ nd : MvPolynomial ℕ ℚ × (MvPolynomial.idealOfVars ℕ ℚ).primeCompl,
      IsLocalization.mk' L nd.1 nd.2 = (g : L) :=
    fun g ↦ IsLocalization.mk'_surjective (MvPolynomial.idealOfVars ℕ ℚ).primeCompl (g : L)
  choose nd hnd using hsurj
  let num : s → MvPolynomial ℕ ℚ := fun g ↦ (nd g).1
  have hnumP : ∀ g : s, num g ∈ MvPolynomial.idealOfVars ℕ ℚ := fun g ↦ by
    have hg : IsLocalization.mk' L (nd g).1 (nd g).2 ∈
        (MvPolynomial.idealOfVars ℕ ℚ).map (algebraMap (MvPolynomial ℕ ℚ) L) := by
      rw [hnd g]
      exact hs ▸ Ideal.subset_span g.2
    obtain ⟨c, hc, hcnum⟩ :=
      (IsLocalization.mk'_mem_map_algebraMap_iff (MvPolynomial.idealOfVars ℕ ℚ).primeCompl L
        (MvPolynomial.idealOfVars ℕ ℚ) (nd g).1 (nd g).2).mp hg
    exact (hPprime.mem_or_mem hcnum).resolve_left hc
  let allVars : Finset ℕ := s.attach.biUnion fun g ↦ (num g).vars
  let k : ℕ := allVars.sup _root_.id + 1
  have hk_not_mem : ∀ g : s, k ∉ (num g).vars := fun g hmem ↦ by
    have hmem_all : k ∈ allVars := Finset.mem_biUnion.mpr ⟨g, Finset.mem_attach _ _, hmem⟩
    have hle : k ≤ allVars.sup _root_.id := Finset.le_sup (f := _root_.id) hmem_all
    omega
  have hmap_le : (MvPolynomial.idealOfVars ℕ ℚ).map (algebraMap (MvPolynomial ℕ ℚ) L) ≤
      (Ideal.span (Set.range num)).map (algebraMap (MvPolynomial ℕ ℚ) L) := by
    rw [← hs, Ideal.span_le]
    intro g hg
    let g' : s := ⟨g, hg⟩
    have hg_eq : (g : L) = IsLocalization.mk' L (num g') (nd g').2 := (hnd g').symm
    rw [SetLike.mem_coe, hg_eq, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self g')))
  have hXk_mem_span : algebraMap (MvPolynomial ℕ ℚ) L (MvPolynomial.X k) ∈
      (Ideal.span (Set.range num)).map (algebraMap (MvPolynomial ℕ ℚ) L) :=
    hmap_le (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self k)))
  obtain ⟨c, hc, hcX⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (MvPolynomial.idealOfVars ℕ ℚ).primeCompl L
      (Ideal.span (Set.range num)) (MvPolynomial.X k)).mp hXk_mem_span
  let ev : MvPolynomial ℕ ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C (Pi.single k Polynomial.X)
  have hspan_ker : Ideal.span (Set.range num) ≤ RingHom.ker ev :=
    MvPolynomial.span_le_ker_eval₂Hom_single Polynomial.C Polynomial.X
      (by
        rintro _ ⟨g, rfl⟩
        have hg_ker : num g ∈ RingHom.ker (MvPolynomial.constantCoeff (σ := ℕ) (R := ℚ)) := by
          rw [MvPolynomial.ker_constantCoeff]
          exact hnumP g
        exact hg_ker)
      (by rintro _ ⟨g, rfl⟩; exact hk_not_mem g)
  have hev_zero : ev (c * MvPolynomial.X k) = 0 := hspan_ker hcX
  rw [map_mul, MvPolynomial.eval₂Hom_X', Pi.single_eq_same] at hev_zero
  have hcoeff0 : (ev c).coeff 0 = 0 := by
    simpa [Polynomial.coeff_mul_X] using congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hev_zero
  have hconst_comp :
      (Polynomial.constantCoeff : Polynomial ℚ →+* ℚ).comp ev = MvPolynomial.constantCoeff := by
    ext n
    · simp [ev]
    · by_cases hnk : n = k
      · subst hnk; simp [ev]
      · simp [ev, Pi.single_eq_of_ne hnk]
  have hc_mem_P : c ∈ MvPolynomial.idealOfVars ℕ ℚ := by
    rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, ← hconst_comp]
    exact hcoeff0
  exact hc hc_mem_P

/-- For the infinite polynomial ring `R = ℚ[X₀, X₁, ...]` equipped with the discrete topology,
`Spf(R_disc)` is an affine formal scheme that is not a locally Noetherian formal scheme. -/
theorem not_isLocallyNoetherianFormalScheme_spf_mvPolynomial :
    ¬ (TauCeti.FormalScheme.Spf
      (TauCeti.AdicTopCommRingCat.ofDiscrete
        (MvPolynomial ℕ ℚ))).IsLocallyNoetherianFormalScheme := by
  intro hLoc
  let R := TauCeti.AdicTopCommRingCat.ofDiscrete (MvPolynomial ℕ ℚ)
  let q : PrimeSpectrum R :=
    ⟨MvPolynomial.idealOfVars ℕ ℚ, (MvPolynomial.isMaximal_idealOfVars ℕ ℚ).isPrime⟩
  let e := TauCeti.FormalScheme.Spf.discreteIsoSpec R
  let p : TauCeti.FormalScheme.Spf R := e.inv.base q
  have hNoethStalk : IsNoetherianRing ((TauCeti.FormalScheme.Spf R).presheaf.stalk p) :=
    @instIsNoetherianRingStalk (TauCeti.FormalScheme.Spf R) hLoc p
  have : IsIso (e.inv.stalkMap q) := LocallyRingedSpace.IsOpenImmersion.stalk_iso e.inv q
  have hNoethSpec : IsNoetherianRing
      ((Spec.locallyRingedSpaceObj (CommRingCat.of R)).presheaf.stalk q) :=
    isNoetherianRing_of_ringEquiv ((TauCeti.FormalScheme.Spf R).presheaf.stalk p)
      (asIso (e.inv.stalkMap q)).commRingCatIsoToRingEquiv
  exact not_isNoetherianRing_localization_mvPolynomial_nat_rat
    (isNoetherianRing_of_ringEquiv
      ((Spec.locallyRingedSpaceObj (CommRingCat.of R)).presheaf.stalk q)
      (StructureSheaf.stalkIso R q).symm.toRingEquiv)

/-- There exists a nontrivial affine formal scheme (`Spf(ℚ[X₀, X₁, ...]_disc)`) that is neither a
locally Noetherian formal scheme nor a Noetherian formal scheme. -/
theorem exists_isAffineFormalScheme_not_isLocallyNoetherianFormalScheme :
    ∃ X : LocallyRingedSpace.{0},
      Nontrivial X ∧ X.IsAffineFormalScheme ∧
        ¬ X.IsLocallyNoetherianFormalScheme ∧ ¬ X.IsNoetherianFormalScheme := by
  let R := TauCeti.AdicTopCommRingCat.ofDiscrete (MvPolynomial ℕ ℚ)
  let X : LocallyRingedSpace.{0} := TauCeti.FormalScheme.Spf R
  let e := TauCeti.FormalScheme.Spf.discreteIsoSpec R
  let hHomeo : (X : Type) ≃ₜ PrimeSpectrum (MvPolynomial ℕ ℚ) :=
    TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)
  let q0 : PrimeSpectrum (MvPolynomial ℕ ℚ) := ⟨⊥, inferInstance⟩
  let qm : PrimeSpectrum (MvPolynomial ℕ ℚ) :=
    ⟨MvPolynomial.idealOfVars ℕ ℚ, (MvPolynomial.isMaximal_idealOfVars ℕ ℚ).isPrime⟩
  have hq : q0 ≠ qm := fun h ↦ MvPolynomial.X_ne_zero (R := ℚ) 0 <| Ideal.mem_bot.mp <| by
    have : (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ∈ qm.asIdeal :=
      Ideal.subset_span (Set.mem_range_self 0)
    rwa [← h] at this
  have hNontriv : Nontrivial X :=
    ⟨⟨hHomeo.symm q0, hHomeo.symm qm, fun h ↦ hq (hHomeo.symm.injective h)⟩⟩
  have hNotLoc : ¬ X.IsLocallyNoetherianFormalScheme :=
    not_isLocallyNoetherianFormalScheme_spf_mvPolynomial
  exact ⟨X, hNontriv, IsAffineFormalScheme.spf R, hNotLoc,
    fun hNoeth ↦ hNotLoc hNoeth.toIsLocallyNoetherianFormalScheme⟩

/-- There exists a nontrivial locally ringed space (`Spf(ℤ⟦X⟧)`) that is a Noetherian formal
scheme. -/
theorem exists_nontrivial_isNoetherianFormalScheme :
    ∃ X : LocallyRingedSpace.{0}, Nontrivial X ∧ X.IsNoetherianFormalScheme := by
  let A := PowerSeries.adicTopCommRingCat ℤ
  let X : LocallyRingedSpace.{0} := TauCeti.FormalScheme.spfFunctor.obj (op A)
  let hHomeo : (X : Type) ≃ₜ PrimeSpectrum ℤ := PowerSeries.spfAdicTopCommRingCatHomeomorph ℤ
  let q0 : PrimeSpectrum ℤ := ⟨⊥, inferInstance⟩
  obtain ⟨m, hm, h2m⟩ := (Ideal.span {(2 : ℤ)}).exists_le_maximal (by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]; omega)
  have hm_ne : m ≠ ⊥ := fun h ↦
    absurd (Ideal.mem_bot.mp (h ▸ h2m (Ideal.subset_span rfl))) (by decide)
  let qm : PrimeSpectrum ℤ := ⟨m, hm.isPrime⟩
  have hq : q0 ≠ qm := fun h ↦ hm_ne (congrArg PrimeSpectrum.asIdeal h).symm
  exact ⟨X, ⟨⟨hHomeo.symm q0, hHomeo.symm qm, fun h ↦ hq (hHomeo.symm.injective h)⟩⟩,
    inferInstance⟩

end AlgebraicGeometry.LocallyRingedSpace
