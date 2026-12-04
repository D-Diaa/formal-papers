module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Reduced Quotient Presheaves, Reduced Ringed Spaces, and Locally Nilpotent Sections

This module introduces the reduced quotient presheaf `PaperLib.TopCat.Presheaf.reducedPresheaf`,
sectionwise reducedness `PaperLib.AlgebraicGeometry.RingedSpace.IsReduced`, and the locally
nilpotent ideal `PaperLib.AlgebraicGeometry.RingedSpace.locallyNilpotentIdeal` together with
stalkwise, open-immersion, open-cover, and compact-open criteria.

## Main definitions

* `PaperLib.TopCat.Presheaf.reducedPresheaf`: the presheaf dividing out sectionwise nilradicals
  from a presheaf of commutative rings `F` on `X`.
* `PaperLib.TopCat.Presheaf.toReducedPresheaf`: the canonical quotient morphism
  `F ⟶ reducedPresheaf F`.
* `PaperLib.TopCat.Presheaf.reducedPresheafStalkIso`: the canonical stalk isomorphism
  `(reducedPresheaf F).stalk x ≅ F.stalk x ⧸ nilradical (F.stalk x)`.
* `PaperLib.AlgebraicGeometry.RingedSpace.IsReduced`: sectionwise reducedness on ringed spaces.
* `PaperLib.AlgebraicGeometry.RingedSpace.locallyNilpotentIdeal`: the ideal of locally nilpotent
  sections over an open subset `U`.

## Main results

* `PaperLib.TopCat.Presheaf.stalkFunctor_map_toReducedPresheaf_surjective`,
  `PaperLib.TopCat.Presheaf.ker_stalkFunctor_map_toReducedPresheaf`: surjectivity and nilradical
  kernel of the stalk map induced by `toReducedPresheaf`.
* `PaperLib.AlgebraicGeometry.RingedSpace.isReduced_iff_stalk`,
  `PaperLib.AlgebraicGeometry.RingedSpace.isReduced_of_isOpenImmersion`,
  `PaperLib.AlgebraicGeometry.RingedSpace.isReduced_iff_of_openCover`: stalkwise, open-immersion,
  and open-cover characterizations of reduced ringed spaces.
* `PaperLib.AlgebraicGeometry.RingedSpace.isRadical_locallyNilpotentIdeal`,
  `PaperLib.AlgebraicGeometry.RingedSpace.isReduced_iff_locallyNilpotentIdeal_eq_bot`,
  `PaperLib.AlgebraicGeometry.RingedSpace.locallyNilpotentIdeal_eq_nilradical_of_isCompact`:
  radicality, reducedness characterization, and compact-open coincidence with the nilradical.

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. (2) **61** (1955), 197–278.
  DOI: 10.2307/1969915.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977.
  DOI: 10.1007/978-1-4757-3849-0.
* D. Eisenbud and J. Harris, *The Geometry of Schemes*, Graduate Texts in Mathematics **197**,
  Springer, 2000. DOI: 10.1007/b97680.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002.
  DOI: 10.1093/oso/9780198502845.001.0001.
-/

public section

universe u

open CategoryTheory TopologicalSpace Opposite TopCat AlgebraicGeometry

namespace PaperLib

/-! ### Reduced Quotient Presheaves and Their Stalks -/

namespace TopCat.Presheaf

section ReducedPresheaf

variable {X : _root_.TopCat.{u}} (F : X.Presheaf CommRingCat.{u})

/-- The reduced quotient presheaf of a presheaf of commutative rings `F` on `X`, assigning to each
open subset `U` the quotient ring `F(U) ⧸ nilradical (F(U))` with descended restriction maps. -/
@[expose]
def reducedPresheaf : X.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of (F.obj U ⧸ nilradical (F.obj U))
  map {U V} i := CommRingCat.ofHom (Ideal.quotientMap (nilradical (F.obj V)) (F.map i).hom
    (fun s hs ↦ by
      rw [Ideal.mem_comap, mem_nilradical]
      exact (mem_nilradical.mp hs).map (F.map i).hom))
  map_id U := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext s
    simp
  map_comp {U V W} i j := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext s
    simp

/-- Explicit constructor formula for `reducedPresheaf F`. -/
theorem reducedPresheaf_def :
    reducedPresheaf F =
      { obj := fun U ↦ CommRingCat.of (F.obj U ⧸ nilradical (F.obj U))
        map := fun {U V} i ↦
          CommRingCat.ofHom (Ideal.quotientMap (nilradical (F.obj V)) (F.map i).hom
            (fun s hs ↦ by
              rw [Ideal.mem_comap, mem_nilradical]
              exact (mem_nilradical.mp hs).map (F.map i).hom))
        map_id := (reducedPresheaf F).map_id
        map_comp := (reducedPresheaf F).map_comp } :=
  rfl

/-- Section ring of `reducedPresheaf F` over `U`. -/
@[simp, grind =]
theorem reducedPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (reducedPresheaf F).obj U = CommRingCat.of (F.obj U ⧸ nilradical (F.obj U)) :=
  rfl

/-- Restriction morphism of `reducedPresheaf F` along `i`. -/
@[simp, grind =]
theorem reducedPresheaf_map {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    (reducedPresheaf F).map i =
      CommRingCat.ofHom (Ideal.quotientMap (nilradical (F.obj V)) (F.map i).hom
        (fun s hs ↦ by
          rw [Ideal.mem_comap, mem_nilradical]
          exact (mem_nilradical.mp hs).map (F.map i).hom)) :=
  rfl

/-- Every section ring `(reducedPresheaf F)(U)` is reduced. -/
instance isReduced_reducedPresheaf_obj (U : (Opens X)ᵒᵖ) :
    IsReduced ((reducedPresheaf F).obj U) :=
  TauCeti.isReduced_quotient_nilradical (F.obj U)

/-- The canonical quotient morphism of presheaves `F ⟶ reducedPresheaf F` given sectionwise by the
quotient projection modulo the nilradical. -/
def toReducedPresheaf : F ⟶ reducedPresheaf F where
  app U := CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (F.obj U)))
  naturality {_ _} _ := by
    apply CommRingCat.hom_ext
    ext s
    rfl

/-- Explicit constructor formula for `toReducedPresheaf F`. -/
theorem toReducedPresheaf_def :
    toReducedPresheaf F =
      { app := fun U ↦ CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (F.obj U)))
        naturality := fun {_ _} _ ↦ by
          apply CommRingCat.hom_ext
          ext s
          rfl } := by
  rfl

/-- Component of `toReducedPresheaf F` over `U`. -/
@[simp, grind =]
theorem toReducedPresheaf_app (U : (Opens X)ᵒᵖ) :
    (toReducedPresheaf F).app U = CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (F.obj U))) := by
  rfl

/-- For every presheaf of commutative rings `F` on `X` and every point `x : X`, the stalk map
induced by `toReducedPresheaf F` is surjective. -/
theorem stalkFunctor_map_toReducedPresheaf_surjective (x : X) :
    Function.Surjective
      ((_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F)) := by
  intro g
  obtain ⟨U, hxU, q, rfl⟩ := (reducedPresheaf F).exists_germ_eq g
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := nilradical (F.obj (op U))) q
  refine ⟨F.germ U x hxU s, ?_⟩
  rw [_root_.TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (toReducedPresheaf F) s]
  exact congrArg ((reducedPresheaf F).germ U x hxU) hs

/-- For every presheaf of commutative rings `F` on `X` and every point `x : X`, the kernel of the
stalk map induced by `toReducedPresheaf F` equals the nilradical of `F.stalk x`. -/
theorem ker_stalkFunctor_map_toReducedPresheaf (x : X) :
    RingHom.ker
        (((_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F)).hom) =
      nilradical (F.stalk x) := by
  let φ : F.stalk x ⟶ (reducedPresheaf F).stalk x :=
    (_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F)
  change RingHom.ker φ.hom = nilradical (F.stalk x)
  ext g
  rw [RingHom.mem_ker, mem_nilradical]
  obtain ⟨U, hxU, s, rfl⟩ := F.exists_germ_eq g
  change (_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F)
    (F.germ U x hxU s) = 0 ↔ IsNilpotent (F.germ U x hxU s)
  rw [_root_.TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (toReducedPresheaf F) s]
  constructor
  · intro h0
    have h0' : (reducedPresheaf F).germ U x hxU ((toReducedPresheaf F).app (op U) s) =
        (reducedPresheaf F).germ U x hxU 0 := by
      rwa [map_zero]
    obtain ⟨V, hxV, iU, _, heq⟩ := (reducedPresheaf F).germ_eq x hxU hxU _ 0 h0'
    rw [map_zero] at heq
    have hnat : (reducedPresheaf F).map iU.op ((toReducedPresheaf F).app (op U) s) =
        (toReducedPresheaf F).app (op V) (F.map iU.op s) := by
      rw [← CommRingCat.comp_apply, ← (toReducedPresheaf F).naturality, CommRingCat.comp_apply]
    rw [hnat] at heq
    have hnil : IsNilpotent (F.map iU.op s) := by
      rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem]
      exact heq
    obtain ⟨n, hn⟩ := hnil
    refine ⟨n, ?_⟩
    rw [← F.germ_res_apply iU x hxV s, ← map_pow, hn, map_zero]
  · rintro ⟨n, hn⟩
    have hn' : F.germ U x hxU (s ^ n) = F.germ U x hxU 0 := by
      rwa [map_pow, map_zero]
    obtain ⟨V, hxV, iU, _, heq⟩ := F.germ_eq x hxU hxU (s ^ n) 0 hn'
    rw [map_pow, map_zero] at heq
    have hq0 : (toReducedPresheaf F).app (op V) (F.map iU.op s) = 0 := by
      change Ideal.Quotient.mk (nilradical (F.obj (op V))) (F.map iU.op s) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
      exact ⟨n, heq⟩
    have hnat : (reducedPresheaf F).map iU.op ((toReducedPresheaf F).app (op U) s) =
        (toReducedPresheaf F).app (op V) (F.map iU.op s) := by
      rw [← CommRingCat.comp_apply, ← (toReducedPresheaf F).naturality, CommRingCat.comp_apply]
    have hres : (reducedPresheaf F).germ U x hxU ((toReducedPresheaf F).app (op U) s) =
        (reducedPresheaf F).germ V x hxV
          ((reducedPresheaf F).map iU.op ((toReducedPresheaf F).app (op U) s)) :=
      ((reducedPresheaf F).germ_res_apply iU x hxV _).symm
    rw [hres, hnat, hq0]
    exact map_zero _

/-- The canonical isomorphism `(reducedPresheaf F).stalk x ≅ F.stalk x ⧸ nilradical (F.stalk x)`
in `CommRingCat` induced by `toReducedPresheaf F`. -/
noncomputable def reducedPresheafStalkIso (x : X) :
    (reducedPresheaf F).stalk x ≅ CommRingCat.of (F.stalk x ⧸ nilradical (F.stalk x)) :=
  let φ : F.stalk x ⟶ (reducedPresheaf F).stalk x :=
    (_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F)
  have hsurj : Function.Surjective φ.hom :=
    stalkFunctor_map_toReducedPresheaf_surjective F x
  have hker : RingHom.ker φ.hom = nilradical (F.stalk x) :=
    ker_stalkFunctor_map_toReducedPresheaf F x
  ((RingHom.quotientKerEquivOfSurjective (f := φ.hom) hsurj).symm.trans
    (Ideal.quotEquivOfEq hker)).toCommRingCatIso

/-- The isomorphism `reducedPresheafStalkIso F x` intertwines the stalk map of `toReducedPresheaf F`
with the quotient map `Ideal.Quotient.mk (nilradical (F.stalk x))`. -/
@[reassoc (attr := simp)]
theorem stalkFunctor_map_toReducedPresheaf_reducedPresheafStalkIso_hom (x : X) :
    ((_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F) :
      F.stalk x ⟶ (reducedPresheaf F).stalk x) ≫ (reducedPresheafStalkIso F x).hom =
      CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (F.stalk x))) := by
  let φ : F.stalk x ⟶ (reducedPresheaf F).stalk x :=
    (_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F)
  have hsurj : Function.Surjective φ.hom :=
    stalkFunctor_map_toReducedPresheaf_surjective F x
  have hker : RingHom.ker φ.hom = nilradical (F.stalk x) :=
    ker_stalkFunctor_map_toReducedPresheaf F x
  change φ ≫ (reducedPresheafStalkIso F x).hom =
    CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (F.stalk x)))
  rw [← Iso.eq_comp_inv]
  apply CommRingCat.hom_ext
  refine RingHom.ext fun (g : F.stalk x) ↦ ?_
  change φ.hom g = RingHom.quotientKerEquivOfSurjective (f := φ.hom) hsurj
    ((Ideal.quotEquivOfEq hker).symm
      (Ideal.Quotient.mk (nilradical (F.stalk x)) g))
  rw [Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- Inverse of `reducedPresheafStalkIso F x` composed with the nilradical quotient map. -/
@[reassoc (attr := simp)]
theorem quot_mk_reducedPresheafStalkIso_inv (x : X) :
    CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (F.stalk x))) ≫
      (reducedPresheafStalkIso F x).inv =
      ((_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F) :
        F.stalk x ⟶ (reducedPresheaf F).stalk x) := by
  let φ : F.stalk x ⟶ (reducedPresheaf F).stalk x :=
    (_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toReducedPresheaf F)
  let π : F.stalk x ⟶ CommRingCat.of (F.stalk x ⧸ nilradical (F.stalk x)) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (F.stalk x)))
  change π ≫ (reducedPresheafStalkIso F x).inv = φ
  rw [Iso.comp_inv_eq]
  exact (stalkFunctor_map_toReducedPresheaf_reducedPresheafStalkIso_hom F x).symm

end ReducedPresheaf

end TopCat.Presheaf

/-! ### Reduced Ringed Spaces and Locally Nilpotent Sections -/

namespace AlgebraicGeometry

namespace RingedSpace

section DefinitionsAndCriteria

variable (X : _root_.AlgebraicGeometry.RingedSpace.{u, u})

/-- A ringed space `X` is reduced if for every open subset `U` of `X`, the commutative ring of
sections `X.presheaf.obj (op U)` is reduced. -/
class IsReduced (X : _root_.AlgebraicGeometry.RingedSpace.{u, u}) : Prop where
  /-- Every open subset has a reduced ring of sections. -/
  component_reduced : ∀ U : Opens X, _root_.IsReduced (X.presheaf.obj (op U))

attribute [scoped instance] IsReduced.component_reduced

/-- Sectionwise characterization of `PaperLib.AlgebraicGeometry.RingedSpace.IsReduced`. -/
theorem isReduced_iff :
    IsReduced X ↔ ∀ U : Opens X, _root_.IsReduced (X.presheaf.obj (op U)) :=
  ⟨fun h ↦ h.component_reduced, fun h ↦ ⟨h⟩⟩

/-- If every stalk of a ringed space `X` is reduced, then `X` is reduced. -/
theorem isReduced_of_isReduced_stalk (h : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x)) :
    IsReduced X where
  component_reduced U :=
    { eq_zero := fun s hs ↦ by
        refine _root_.TopCat.Presheaf.section_ext X.sheaf U s 0 fun x hx ↦ ?_
        rw [map_zero]
        exact (h x).eq_zero _ (hs.map (X.presheaf.germ U x hx).hom) }

/-- Every stalk of a reduced ringed space is a reduced commutative ring. -/
scoped instance isReduced_stalk [IsReduced X] (x : X) : _root_.IsReduced (X.presheaf.stalk x) where
  eq_zero g := by
    rintro ⟨n, e⟩
    obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq g
    have e0 : X.presheaf.germ U x hxU (s ^ n) = X.presheaf.germ U x hxU 0 := by
      rwa [map_pow, map_zero]
    obtain ⟨V, hxV, iU, _, e'⟩ := X.presheaf.germ_eq x hxU hxU (s ^ n) 0 e0
    rw [map_pow, map_zero] at e'
    have hV : _root_.IsReduced (X.presheaf.obj (op V)) := inferInstance
    have hsV : X.presheaf.map iU.op s = 0 := hV.eq_zero _ ⟨n, e'⟩
    rw [← X.presheaf.germ_res_apply iU x hxV s, hsV, map_zero]

/-- A ringed space is reduced if and only if all of its stalks are reduced. -/
theorem isReduced_iff_stalk :
    IsReduced X ↔ ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) :=
  ⟨fun _ x ↦
    have : IsReduced X := ‹_›
    inferInstance,
    isReduced_of_isReduced_stalk X⟩

variable {X} in
/-- Reducedness descends along open immersions of ringed spaces. -/
theorem isReduced_of_isOpenImmersion {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f] [IsReduced Y] : IsReduced X := by
  refine isReduced_of_isReduced_stalk X fun x ↦ ?_
  have : IsIso (f.hom.stalkMap x) := PresheafedSpace.IsOpenImmersion.stalk_iso f.hom x
  let e := (asIso (f.hom.stalkMap x)).symm.commRingCatIsoToRingEquiv
  exact isReduced_of_injective e.toRingHom e.injective

/-- Open restrictions of a reduced ringed space are reduced. -/
instance isReduced_restrict [IsReduced X] {U : _root_.TopCat.{u}} {f : U ⟶ X.carrier}
    (hf : Topology.IsOpenEmbedding f) : IsReduced (X.restrict hf) :=
  isReduced_of_isOpenImmersion (X.ofRestrict hf)

/-- A ringed space `X` is reduced if and only if its restriction to each member of an open cover
`⨆ i, U i = ⊤` is reduced. -/
theorem isReduced_iff_of_openCover {ι : Type*} (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) :
    IsReduced X ↔ ∀ i, IsReduced (X.restrict (U i).isOpenEmbedding) := by
  refine ⟨fun h i ↦
    have : IsReduced X := h
    inferInstance, fun h ↦ isReduced_of_isReduced_stalk X fun x ↦ ?_⟩
  have hxtop : x ∈ (⊤ : Opens X) := trivial
  rw [← hU, Opens.mem_iSup] at hxtop
  obtain ⟨i, hxi⟩ := hxtop
  have hi : IsReduced (X.restrict (U i).isOpenEmbedding) := h i
  let Y : _root_.AlgebraicGeometry.RingedSpace.{u, u} := X.restrict (U i).isOpenEmbedding
  have hY : IsReduced Y := hi
  let pt : Y := (⟨x, hxi⟩ : U i)
  have hstalk : _root_.IsReduced (Y.presheaf.stalk pt) := isReduced_stalk Y pt
  let e : X.presheaf.stalk x ≅ Y.presheaf.stalk pt :=
    (X.toPresheafedSpace.restrictStalkIso (U i).isOpenEmbedding ⟨x, hxi⟩).symm
  exact isReduced_of_injective e.commRingCatIsoToRingEquiv.toRingHom
    e.commRingCatIsoToRingEquiv.injective

/-- The locally nilpotent ideal $\mathcal{N}_X(U) \subseteq \mathcal{O}_X(U)$ consisting of
sections over `U` whose germ at every point `x ∈ U` lies in the nilradical of the stalk at `x`. -/
noncomputable def locallyNilpotentIdeal (U : Opens X) : Ideal (X.presheaf.obj (op U)) :=
  ⨅ x : U, (nilradical (X.presheaf.stalk x.1)).comap (X.presheaf.germ U x.1 x.2).hom

/-- Explicit intersection formula for `locallyNilpotentIdeal X U`. -/
theorem locallyNilpotentIdeal_def (U : Opens X) :
    locallyNilpotentIdeal X U =
      ⨅ x : U, (nilradical (X.presheaf.stalk x.1)).comap (X.presheaf.germ U x.1 x.2).hom := by
  rfl

/-- Membership in `locallyNilpotentIdeal X U` is germwise nilpotence at every point of `U`. -/
theorem mem_locallyNilpotentIdeal_iff {U : Opens X} {s : X.presheaf.obj (op U)} :
    s ∈ locallyNilpotentIdeal X U ↔
      ∀ x (hx : x ∈ U), IsNilpotent (X.presheaf.germ U x hx s) := by
  rw [locallyNilpotentIdeal_def, Ideal.mem_iInf, Subtype.forall]
  simp_rw [Ideal.mem_comap, mem_nilradical]

/-- For every open subset `U` of `X`, the locally nilpotent ideal `locallyNilpotentIdeal X U` is a
radical ideal. -/
theorem isRadical_locallyNilpotentIdeal (U : Opens X) :
    (locallyNilpotentIdeal X U).IsRadical := by
  intro s ⟨n, hn⟩
  rw [mem_locallyNilpotentIdeal_iff] at hn ⊢
  intro x hx
  obtain ⟨m, hm⟩ := hn x hx
  refine ⟨n * m, ?_⟩
  rw [pow_mul, ← map_pow]
  exact hm

/-- Every nilpotent section over `U` is locally nilpotent: the nilradical of `X.presheaf.obj (op U)`
is contained in `locallyNilpotentIdeal X U`. -/
theorem nilradical_le_locallyNilpotentIdeal (U : Opens X) :
    nilradical (X.presheaf.obj (op U)) ≤ locallyNilpotentIdeal X U := by
  intro s hs
  rw [mem_locallyNilpotentIdeal_iff]
  intro x hx
  exact (mem_nilradical.mp hs).map (X.presheaf.germ U x hx).hom

/-- A ringed space `X` is reduced if and only if `locallyNilpotentIdeal X U = ⊥` for every open
subset `U` of `X`. -/
theorem isReduced_iff_locallyNilpotentIdeal_eq_bot :
    IsReduced X ↔ ∀ U : Opens X, locallyNilpotentIdeal X U = ⊥ := by
  constructor
  · intro h U
    have : IsReduced X := h
    rw [eq_bot_iff]
    intro s hs
    rw [Ideal.mem_bot]
    refine _root_.TopCat.Presheaf.section_ext X.sheaf U s 0 fun x hx ↦ ?_
    rw [map_zero]
    exact ((mem_locallyNilpotentIdeal_iff X).mp hs x hx).eq_zero
  · intro h
    rw [isReduced_iff]
    intro U
    rw [← nilradical_eq_bot_iff, ← le_bot_iff, ← h U]
    exact nilradical_le_locallyNilpotentIdeal X U

/-- On any compact open subset `U` of a ringed space `X`, a section is locally nilpotent if and
only if it is nilpotent: `locallyNilpotentIdeal X U = nilradical (X.presheaf.obj (op U))`. -/
theorem locallyNilpotentIdeal_eq_nilradical_of_isCompact {U : Opens X}
    (hU : IsCompact (U : Set X)) :
    locallyNilpotentIdeal X U = nilradical (X.presheaf.obj (op U)) := by
  refine le_antisymm (fun s hs ↦ ?_) (nilradical_le_locallyNilpotentIdeal X U)
  classical
  rw [mem_nilradical]
  have hlocal : ∀ x : U, ∃ (n : ℕ) (V : Opens X) (i : V ⟶ U),
      x.1 ∈ V ∧ X.presheaf.map i.op (s ^ n) = 0 := by
    intro x
    obtain ⟨n, hn⟩ := (mem_locallyNilpotentIdeal_iff X).mp hs x.1 x.2
    rw [← map_pow] at hn
    obtain ⟨V, i, hxV, hres⟩ := X.exists_res_eq_zero_of_germ_eq_zero U (s ^ n) x hn
    exact ⟨n, V, i, hxV, hres⟩
  choose n V i hxV hres using hlocal
  have hcov : (U : Set X) ⊆ ⋃ x : U, (V x : Set X) := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  obtain ⟨F, hF⟩ := hU.elim_finite_subcover (fun x : U ↦ (V x : Set X))
    (fun x ↦ (V x).isOpen) hcov
  let N : ℕ := 1 + F.sup n
  refine ⟨N, ?_⟩
  let W : F → Opens X := fun x ↦ V x.1
  let j : ∀ x : F, W x ⟶ U := fun x ↦ i x.1
  have hWcov : U ≤ ⨆ x : F, W x := by
    intro y hy
    rw [Opens.mem_iSup]
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF hy)
    exact ⟨⟨x, hxF⟩, hyx⟩
  refine X.sheaf.eq_of_locally_eq' W U j hWcov (s ^ N) 0 fun x ↦ ?_
  change X.presheaf.map (j x).op (s ^ N) = X.presheaf.map (j x).op 0
  rw [map_zero]
  have hle : n x.1 ≤ N := Nat.le_add_left_of_le (Finset.le_sup x.2)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, pow_add, map_mul, hres x.1, zero_mul]

end DefinitionsAndCriteria

end RingedSpace

end AlgebraicGeometry

end PaperLib
