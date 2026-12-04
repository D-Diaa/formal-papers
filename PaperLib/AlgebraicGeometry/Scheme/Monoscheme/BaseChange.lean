module

public import PaperLib.AlgebraicGeometry.Scheme.Monoscheme.FunctorOfPoints
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Affine Representability of `pointsPresheaf` and Base Change from Monoschemes to Schemes

This module establishes Deitmar's representability theorem for affine monoschemes and constructs
the extension-of-scalars (base change) functor
`PaperLib.AlgebraicGeometry.Monoscheme.baseChange : Monoscheme.{u} ⥤ Scheme.{u}`
(`X ⊗_{𝔽₁} ℤ`). All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specHomEquiv`: bijection
  `(Scheme.toLocallyMonoidalSpaceObj T ⟶ specObj Q) ≃ (Q →* Γ(T, ⊤))`.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.homSpecMonoidAlgebraEquiv`: bijection
  `(T ⟶ Spec (.of (MonoidAlgebra ℤ Q))) ≃ (Q →* Γ(T, ⊤))`.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specPointsPresheafIso`: natural isomorphism
  `pointsPresheaf (specObj Q) ≅ yoneda.obj (Spec (.of (MonoidAlgebra ℤ Q)))`.
* `PaperLib.AlgebraicGeometry.Monoscheme.baseChangeObj`,
  `PaperLib.AlgebraicGeometry.Monoscheme.baseChangePointsIso`,
  `PaperLib.AlgebraicGeometry.Monoscheme.baseChangeMap`, and
  `PaperLib.AlgebraicGeometry.Monoscheme.baseChange`: Deitmar's base change functor
  `Monoscheme.{u} ⥤ Scheme.{u}` sending `X` to `X ⊗_{𝔽₁} ℤ`.
* `PaperLib.AlgebraicGeometry.Monoscheme.baseChangeAffineIso`: canonical affine identification
  `baseChange.obj (specObj Q) ≅ Spec (.of (MonoidAlgebra ℤ Q))`.
* `PaperLib.AlgebraicGeometry.Monoscheme.baseChangeWidePushoutIsColimit`: `baseChange` preserves
  wide pushouts along open immersions.

## Main results

* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specPointsPresheafIso_naturality`: naturality
  of `specPointsPresheafIso` in the commutative monoid `Q`.
* `PaperLib.AlgebraicGeometry.Monoscheme.isRepresentable_pointsPresheaf`: for every monoscheme
  `X`, `pointsPresheaf X.obj` is representable by a scheme.
* `PaperLib.AlgebraicGeometry.Monoscheme.baseChange_spec_map`: compatibility of
  `baseChangeAffineIso` with morphisms induced by monoid homomorphisms.
* `PaperLib.AlgebraicGeometry.Monoscheme.isOpenImmersion_baseChange_map`,
  `PaperLib.AlgebraicGeometry.Monoscheme.isOpenImmersion_widePushoutι`, and
  `PaperLib.AlgebraicGeometry.Monoscheme.isOpenImmersion_widePushoutHead`: preservation of open
  immersions under base change and wide pushouts.
* `PaperLib.AlgebraicGeometry.Monoscheme.preservesColimit_baseChange_widePushoutShape`:
  `baseChange` preserves colimits of `WidePushoutShape` diagrams along open immersions.

## References

* Alain Connes and Caterina Consani, *Schemes over 𝔽₁ and zeta functions*, Compos. Math. 146
  (2010), no. 6, 1383–1415, doi:10.1112/s0010437x09004692.
* Kazuya Kato, *Toric Singularities*, Amer. J. Math. 116 (1994), 1073–1099,
  doi:10.2307/2374941.
* Arthur Ogus, *Lectures on Logarithmic Algebraic Geometry*, Cambridge University Press, 2018,
  doi:10.1017/9781316941614.
* David A. Cox, John B. Little, and Henry K. Schenck, *Toric Varieties*, Graduate Studies in
  Mathematics 124, AMS, 2011, doi:10.1090/gsm/124.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace PaperLib

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.KatoSpectrum
open PaperLib.KatoSpectrum
open scoped PaperLib.CommMonCat.Colimits

namespace LocallyMonoidalSpace

section PointsPresheafAffine

private noncomputable def specHomInvBase (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) : T.toTopCat ⟶ (specObj Q).toTopCat :=
  TopCat.ofHom ⟨T.katoFanMap α, (T.katoFanMap α).continuous⟩

private noncomputable def specStalkMapAt (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (x : T) :
    Localization (specHomInvBase T α x).faceSubmonoid →* T.presheaf.stalk x :=
  (Localization.monoidOf (specHomInvBase T α x).faceSubmonoid).lift
    (g := ((T.presheaf.germ ⊤ x (Opens.mem_top x)).hom.toMonoidHom.comp α)) fun s =>
      ((T.mem_katoFanMap_iff_not_isUnit_germ α x s.1).not_left).mp s.2

private theorem specStalkMapAt_monoidOf (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (x : T) (a : Q) :
    specStalkMapAt T α x (Localization.monoidOf (specHomInvBase T α x).faceSubmonoid a) =
      T.presheaf.germ ⊤ x (Opens.mem_top x) (α a) :=
  (Localization.monoidOf (specHomInvBase T α x).faceSubmonoid).lift_eq _ a

private theorem specStalkMapAt_mk (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (x : T) (a : Q) (b : (specHomInvBase T α x).faceSubmonoid) :
    specStalkMapAt T α x (Localization.mk a b) * T.presheaf.germ ⊤ x (Opens.mem_top x) (α b.1) =
      T.presheaf.germ ⊤ x (Opens.mem_top x) (α a) := by
  have h1 : Localization.mk a b * Localization.monoidOf _ b.1 =
      Localization.monoidOf _ a := by
    rw [← Localization.mk_one_eq_monoidOf_mk, Localization.mk_mul, mul_one]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by ac_rfl))
  calc specStalkMapAt T α x (Localization.mk a b) * T.presheaf.germ ⊤ x (Opens.mem_top x) (α b.1)
      = specStalkMapAt T α x (Localization.mk a b) *
          specStalkMapAt T α x (Localization.monoidOf _ b.1) := by
          rw [specStalkMapAt_monoidOf]
    _ = specStalkMapAt T α x (Localization.mk a b * Localization.monoidOf _ b.1) :=
          (map_mul _ _ _).symm
    _ = specStalkMapAt T α x (Localization.monoidOf _ a) := by rw [h1]
    _ = T.presheaf.germ ⊤ x (Opens.mem_top x) (α a) := specStalkMapAt_monoidOf T α x a

private theorem isLocalHom_specStalkMapAt (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (x : T) : IsLocalHom (specStalkMapAt T α x) where
  map_nonunit z hz := by
    obtain ⟨a, b, rfl⟩ :=
      (Localization.monoidOf (specHomInvBase T α x).faceSubmonoid).mk'_surjective z
    rw [← Localization.mk_eq_monoidOf_mk'] at hz ⊢
    have hb : IsUnit (T.presheaf.germ ⊤ x (Opens.mem_top x) (α b.1)) :=
      ((T.mem_katoFanMap_iff_not_isUnit_germ α x b.1).not_left).mp b.2
    have ha : IsUnit (T.presheaf.germ ⊤ x (Opens.mem_top x) (α a)) := by
      rw [← specStalkMapAt_mk T α x a b]
      exact hz.mul hb
    have haMem : a ∈ (specHomInvBase T α x).faceSubmonoid :=
      (T.mem_katoFanMap_iff_not_isUnit_germ α x a).not.mpr (not_not.mpr ha)
    have hInvB : IsUnit (Localization.mk (1 : Q) b) :=
      isUnit_iff_exists_inv.mpr ⟨Localization.mk b.1 1, by
        rw [Localization.mk_mul, one_mul, mul_one, Localization.mk_self]⟩
    have hMkA := (Localization.monoidOf (specHomInvBase T α x).faceSubmonoid).map_units ⟨a, haMem⟩
    rw [show Localization.mk a b =
        Localization.monoidOf (specHomInvBase T α x).faceSubmonoid a * Localization.mk 1 b from by
      rw [← Localization.mk_one_eq_monoidOf_mk, Localization.mk_mul, mul_one, one_mul]]
    exact hMkA.mul hInvB

private def specHomInvIdx (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat) : Type u :=
  { t : T // t ∈ (Opens.map (specHomInvBase T α)).obj W }

private noncomputable def specHomInvOpen (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) : Opens (specObj Q).toTopCat :=
  (s.2 ⟨specHomInvBase T α t.1, t.2⟩).choose

private theorem specHomInvOpen_mem (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) :
    specHomInvBase T α t.1 ∈ specHomInvOpen T α W s t :=
  (s.2 ⟨specHomInvBase T α t.1, t.2⟩).choose_spec.choose

private noncomputable def specHomInvOpen_le (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) : specHomInvOpen T α W s t ⟶ W :=
  (s.2 ⟨specHomInvBase T α t.1, t.2⟩).choose_spec.choose_spec.choose

private noncomputable def specHomInvNum (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) : Q :=
  (s.2 ⟨specHomInvBase T α t.1, t.2⟩).choose_spec.choose_spec.choose_spec.choose

private noncomputable def specHomInvDen (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) : Q :=
  (s.2 ⟨specHomInvBase T α t.1, t.2⟩).choose_spec.choose_spec.choose_spec.choose_spec.choose

private theorem specHomInvLocalEq (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) (y : specHomInvOpen T α W s t) :
    ∃ hby : specHomInvDen T α W s t ∈ y.1.faceSubmonoid,
      s.1 ⟨y.1, (specHomInvOpen_le T α W s t).le y.2⟩ =
        Localization.mk (specHomInvNum T α W s t) ⟨specHomInvDen T α W s t, hby⟩ :=
  (s.2 ⟨specHomInvBase T α t.1, t.2⟩).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec y

private noncomputable def specHomInvCoverOpen (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) : Opens T.toTopCat :=
  (Opens.map (specHomInvBase T α)).obj (specHomInvOpen T α W s t) ⊓
    T.basicOpen (α (specHomInvDen T α W s t))

private theorem specHomInvCoverOpen_le (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) :
    specHomInvCoverOpen T α W s t ≤ (Opens.map (specHomInvBase T α)).obj W :=
  inf_le_left.trans ((Opens.map (specHomInvBase T α)).map (specHomInvOpen_le T α W s t)).le

private theorem specHomInvCoverOpen_iSup (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W)) :
    iSup (specHomInvCoverOpen T α W s) = (Opens.map (specHomInvBase T α)).obj W := by
  apply le_antisymm (iSup_le (specHomInvCoverOpen_le T α W s))
  intro y hy
  refine Opens.mem_iSup.mpr ⟨⟨y, hy⟩, specHomInvOpen_mem T α W s ⟨y, hy⟩, ?_⟩
  have hby := (specHomInvLocalEq T α W s ⟨y, hy⟩
    ⟨specHomInvBase T α y, specHomInvOpen_mem T α W s ⟨y, hy⟩⟩).1
  exact (T.mem_katoFanMap_iff α y (specHomInvDen T α W s ⟨y, hy⟩)).not_left.mp hby

private theorem specHomInvDen_isUnit (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) :
    IsUnit (T.presheaf.map (specHomInvCoverOpen T α W s t).leTop.op
      (α (specHomInvDen T α W s t))) := by
  have hB := _root_.AlgebraicGeometry.RingedSpace.isUnit_res_basicOpen T.toRingedSpace
    (α (specHomInvDen T α W s t))
  have hMap := hB.map
    (T.presheaf.map (homOfLE (inf_le_right :
      specHomInvCoverOpen T α W s t ≤ T.basicOpen _)).op).hom
  change IsUnit ((T.presheaf.map (T.basicOpen _).leTop.op ≫
      T.presheaf.map (homOfLE (inf_le_right :
        specHomInvCoverOpen T α W s t ≤ T.basicOpen _)).op).hom
    (α (specHomInvDen T α W s t))) at hMap
  rw [← CategoryTheory.Functor.map_comp, ← op_comp] at hMap
  exact hMap

private noncomputable def specHomInvLocal (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) : Γ(T, specHomInvCoverOpen T α W s t) :=
  T.presheaf.map (specHomInvCoverOpen T α W s t).leTop.op (α (specHomInvNum T α W s t)) *
    ((specHomInvDen_isUnit T α W s t).unit⁻¹ :
      (Γ(T, specHomInvCoverOpen T α W s t))ˣ).1

private theorem germ_specHomInvLocal (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W))
    (t : specHomInvIdx T α W) (y : T) (hy : y ∈ specHomInvCoverOpen T α W s t) :
    T.presheaf.germ (specHomInvCoverOpen T α W s t) y hy (specHomInvLocal T α W s t) =
      specStalkMapAt T α y (s.1 ⟨specHomInvBase T α y, specHomInvCoverOpen_le T α W s t hy⟩) := by
  have hbyUnit : IsUnit (T.presheaf.germ ⊤ y (Opens.mem_top y) (α (specHomInvDen T α W s t))) :=
    (T.mem_katoFanMap_iff_not_isUnit_germ α y (specHomInvDen T α W s t)).not_left.mp
      ((T.mem_katoFanMap_iff α y (specHomInvDen T α W s t)).not.mpr (not_not.mpr hy.2))
  refine hbyUnit.mul_right_cancel ?_
  have hBInv :
      T.presheaf.germ (specHomInvCoverOpen T α W s t) y hy
          ((specHomInvDen_isUnit T α W s t).unit⁻¹ :
            (Γ(T, specHomInvCoverOpen T α W s t))ˣ).1 *
        T.presheaf.germ ⊤ y (Opens.mem_top y) (α (specHomInvDen T α W s t)) = 1 := by
    have h1 :
        ((specHomInvDen_isUnit T α W s t).unit⁻¹ :
            (Γ(T, specHomInvCoverOpen T α W s t))ˣ).1 *
          T.presheaf.map (specHomInvCoverOpen T α W s t).leTop.op
            (α (specHomInvDen T α W s t)) = 1 :=
      (specHomInvDen_isUnit T α W s t).unit.inv_val
    have h2 := congrArg (T.presheaf.germ (specHomInvCoverOpen T α W s t) y hy).hom h1
    rw [map_mul, map_one, ← CommRingCat.comp_apply, TopCat.Presheaf.germ_res] at h2
    exact h2
  calc T.presheaf.germ (specHomInvCoverOpen T α W s t) y hy (specHomInvLocal T α W s t) *
        T.presheaf.germ ⊤ y (Opens.mem_top y) (α (specHomInvDen T α W s t))
      = T.presheaf.germ ⊤ y (Opens.mem_top y) (α (specHomInvNum T α W s t)) *
          (T.presheaf.germ (specHomInvCoverOpen T α W s t) y hy
            ((specHomInvDen_isUnit T α W s t).unit⁻¹ :
              (Γ(T, specHomInvCoverOpen T α W s t))ˣ).1 *
            T.presheaf.germ ⊤ y (Opens.mem_top y) (α (specHomInvDen T α W s t))) := by
          dsimp [specHomInvLocal]
          rw [map_mul, ← CommRingCat.comp_apply, TopCat.Presheaf.germ_res,
            mul_assoc, mul_left_comm]
    _ = T.presheaf.germ ⊤ y (Opens.mem_top y) (α (specHomInvNum T α W s t)) := by
          rw [hBInv, mul_one]
    _ = specStalkMapAt T α y
          (s.1 ⟨specHomInvBase T α y, specHomInvCoverOpen_le T α W s t hy⟩) *
          T.presheaf.germ ⊤ y (Opens.mem_top y) (α (specHomInvDen T α W s t)) := by
          obtain ⟨hby', hsy⟩ := specHomInvLocalEq T α W s t ⟨specHomInvBase T α y, hy.1⟩
          rw [hsy]
          exact (specStalkMapAt_mk T α y (specHomInvNum T α W s t)
            ⟨specHomInvDen T α W s t, hby'⟩).symm

private theorem specHomInvLocal_compat (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W)) (t₁ t₂ : specHomInvIdx T α W) :
    T.presheaf.map (homOfLE (inf_le_left :
        specHomInvCoverOpen T α W s t₁ ⊓ specHomInvCoverOpen T α W s t₂ ≤
          specHomInvCoverOpen T α W s t₁)).op (specHomInvLocal T α W s t₁) =
      T.presheaf.map (homOfLE (inf_le_right :
          specHomInvCoverOpen T α W s t₁ ⊓ specHomInvCoverOpen T α W s t₂ ≤
            specHomInvCoverOpen T α W s t₂)).op (specHomInvLocal T α W s t₂) := by
  refine TopCat.Presheaf.section_ext ⟨T.presheaf, T.IsSheaf⟩
    (specHomInvCoverOpen T α W s t₁ ⊓ specHomInvCoverOpen T α W s t₂) _ _ fun y hy => ?_
  change T.presheaf.germ _ y hy _ = T.presheaf.germ _ y hy _
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res,
    ← CommRingCat.comp_apply, TopCat.Presheaf.germ_res,
    germ_specHomInvLocal T α W s t₁ y hy.1,
    germ_specHomInvLocal T α W s t₂ y hy.2]

private noncomputable def specHomInvSection (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W)) :
    Γ(T, (Opens.map (specHomInvBase T α)).obj W) :=
  T.presheaf.map (eqToHom (specHomInvCoverOpen_iSup T α W s).symm).op
    ((TopCat.Presheaf.IsSheaf.isSheafUniqueGluing T.IsSheaf)
      (specHomInvCoverOpen T α W s) (specHomInvLocal T α W s)
      (specHomInvLocal_compat T α W s)).choose

private theorem specHomInvSection_res (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W)) (t : specHomInvIdx T α W) :
    T.presheaf.map (homOfLE (specHomInvCoverOpen_le T α W s t)).op
        (specHomInvSection T α W s) =
      specHomInvLocal T α W s t := by
  dsimp [specHomInvSection]
  rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
  exact ((TopCat.Presheaf.IsSheaf.isSheafUniqueGluing T.IsSheaf)
    (specHomInvCoverOpen T α W s) (specHomInvLocal T α W s)
    (specHomInvLocal_compat T α W s)).choose_spec.1 t

private theorem germ_specHomInvSection (T : Scheme.{u}) {Q : Type u} [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) (W : Opens (specObj Q).toTopCat)
    (s : (specObj Q).presheaf.obj (op W)) (y : T)
    (hy : y ∈ (Opens.map (specHomInvBase T α)).obj W) :
    T.presheaf.germ ((Opens.map (specHomInvBase T α)).obj W) y hy
        (specHomInvSection T α W s) =
      specStalkMapAt T α y (s.1 ⟨specHomInvBase T α y, hy⟩) := by
  let t₀ : specHomInvIdx T α W := ⟨y, hy⟩
  have hyU : y ∈ specHomInvCoverOpen T α W s t₀ :=
    ⟨specHomInvOpen_mem T α W s t₀,
      (T.mem_katoFanMap_iff α y (specHomInvDen T α W s t₀)).not_left.mp
        (specHomInvLocalEq T α W s t₀ ⟨specHomInvBase T α y, specHomInvOpen_mem T α W s t₀⟩).1⟩
  rw [← TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE (specHomInvCoverOpen_le T α W s t₀))
      y hyU,
    specHomInvSection_res T α W s t₀,
    germ_specHomInvLocal T α W s t₀ y hyU]

private noncomputable def specHomInv (T : Scheme.{u}) (Q : Type u) [CommMonoid Q]
    (α : Q →* Γ(T, ⊤)) : Scheme.toLocallyMonoidalSpaceObj T ⟶ specObj Q :=
  let cApp : (specObj Q).presheaf ⟶
      (specHomInvBase T α) _* (Scheme.toLocallyMonoidalSpaceObj T).presheaf :=
    { app := fun W =>
        CommMonCat.ofHom
          { toFun := fun s => specHomInvSection T α W.unop s
            map_one' := by
              refine TopCat.Presheaf.section_ext ⟨T.presheaf, T.IsSheaf⟩ _ _ _ fun y hy => ?_
              have h1 := germ_specHomInvSection T α W.unop
                (1 : (specObj Q).presheaf.obj (op W.unop)) y hy
              change T.presheaf.germ _ y hy (specHomInvSection T α W.unop 1) =
                T.presheaf.germ _ y hy 1
              rw [h1, map_one]
              change specStalkMapAt T α y 1 = 1
              exact map_one (specStalkMapAt T α y)
            map_mul' := fun s₁ s₂ => by
              refine TopCat.Presheaf.section_ext ⟨T.presheaf, T.IsSheaf⟩ _ _ _ fun y hy => ?_
              let t₁ : (specObj Q).presheaf.obj (op W.unop) := s₁
              let t₂ : (specObj Q).presheaf.obj (op W.unop) := s₂
              change T.presheaf.germ _ y hy (specHomInvSection T α W.unop (t₁ * t₂)) =
                T.presheaf.germ _ y hy (specHomInvSection T α W.unop t₁ *
                  specHomInvSection T α W.unop t₂)
              rw [map_mul]
              refine (germ_specHomInvSection T α W.unop (t₁ * t₂) y hy).trans ?_
              refine (map_mul (specStalkMapAt T α y)
                  (t₁.1 ⟨specHomInvBase T α y, hy⟩) (t₂.1 ⟨specHomInvBase T α y, hy⟩)).trans ?_
              exact congrArg₂ (· * ·)
                (germ_specHomInvSection T α W.unop t₁ y hy).symm
                (germ_specHomInvSection T α W.unop t₂ y hy).symm }
      naturality := fun {W₁ W₂} f => by
        rcases W₁ with ⟨W₁⟩
        rcases W₂ with ⟨W₂⟩
        apply CommMonCat.hom_ext
        refine MonoidHom.ext fun s => ?_
        refine TopCat.Presheaf.section_ext ⟨T.presheaf, T.IsSheaf⟩ _ _ _ fun y hy => ?_
        change T.presheaf.germ _ y hy
            (specHomInvSection T α W₂ ((specObj Q).presheaf.map f s)) =
          T.presheaf.germ _ y hy
            (T.presheaf.map ((Opens.map (specHomInvBase T α)).map f.unop).op
              (specHomInvSection T α W₁ s))
        rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res,
          germ_specHomInvSection, germ_specHomInvSection]
        rfl }
  LocallyMonoidalSpace.homMk ⟨⟨specHomInvBase T α, cApp⟩⟩ fun y => by
    let φSh : (Scheme.toLocallyMonoidalSpaceObj T).toPresheafedSpace ⟶
        (specObj Q).toPresheafedSpace :=
      ⟨specHomInvBase T α, cApp⟩
    have hInvGerm : ∀ q : Q,
        (specStalkIso Q (specHomInvBase T α y)).inv
            (Localization.monoidOf (specHomInvBase T α y).faceSubmonoid q) =
          (specObj Q).presheaf.germ ⊤ (specHomInvBase T α y) (Opens.mem_top _)
            (specToOpen Q ⊤ q) := by
      intro q
      rw [← specOpenToLocalization_specToOpen Q ⊤ (specHomInvBase T α y) (Opens.mem_top _) q,
        ← specStalkIso_hom_germ Q ⊤ (specHomInvBase T α y) (Opens.mem_top _),
        ← CommMonCat.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hStalk :
        (specStalkIso Q (specHomInvBase T α y)).inv ≫ φSh.stalkMap y ≫
            (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom =
          CommMonCat.ofHom (specStalkMapAt T α y) := by
      apply CommMonCat.hom_ext
      refine (Localization.monoidOf (specHomInvBase T α y).faceSubmonoid).epic_of_localizationMap
        (MonoidHom.ext fun q => ?_)
      change (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom.hom
          (φSh.stalkMap y ((specStalkIso Q (specHomInvBase T α y)).inv
            (Localization.monoidOf (specHomInvBase T α y).faceSubmonoid q))) =
        specStalkMapAt T α y (Localization.monoidOf (specHomInvBase T α y).faceSubmonoid q)
      rw [hInvGerm q]
      change (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom.hom
          (φSh.stalkMap y ((specObj Q).toPresheafedSpace.presheaf.germ ⊤ (φSh.base y)
            (Opens.mem_top _) (specToOpen Q ⊤ q))) = _
      have hyTop : y ∈ (Opens.map (specHomInvBase T α)).obj ⊤ := Opens.mem_top y
      rw [PresheafedSpace.stalkMap_germ_apply φSh ⊤ y hyTop (specToOpen Q ⊤ q)]
      change (((Scheme.toLocallyMonoidalSpaceObj T).presheaf.germ
          ((Opens.map (specHomInvBase T α)).obj ⊤) y hyTop ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom).hom)
          ((φSh.c.app (op ⊤)).hom ((specToOpen Q ⊤) q)) = _
      rw [Scheme.germ_toLocallyMonoidalSpaceStalkIso_hom]
      change T.presheaf.germ ((Opens.map (specHomInvBase T α)).obj ⊤) y hyTop
          (specHomInvSection T α ⊤ (specToOpen Q ⊤ q)) = _
      rw [germ_specHomInvSection]
      change specStalkMapAt T α y
          (specOpenToLocalization Q ⊤ (specHomInvBase T α y) (Opens.mem_top _)
            (specToOpen Q ⊤ q)) = _
      rw [specOpenToLocalization_specToOpen]
    have hFact :
        φSh.stalkMap y =
          (specStalkIso Q (specHomInvBase T α y)).hom ≫ CommMonCat.ofHom (specStalkMapAt T α y) ≫
            (Scheme.toLocallyMonoidalSpaceStalkIso T y).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, ← Iso.inv_comp_eq]
      exact hStalk
    change IsLocalHom (φSh.stalkMap y).hom
    rw [hFact]
    have _ : IsLocalHom (specStalkIso Q (specHomInvBase T α y)).hom.hom :=
      commMonCat_isLocalHom_of_isIso _
    have _ : IsLocalHom (specStalkMapAt T α y) := isLocalHom_specStalkMapAt T α y
    have _ : IsLocalHom (Scheme.toLocallyMonoidalSpaceStalkIso T y).inv.hom :=
      commMonCat_isLocalHom_of_isIso _
    simp only [CommMonCat.hom_comp]
    exact MonoidHom.isLocalHom_comp _ _

private noncomputable def specHomToFun (T : Scheme.{u}) (Q : Type u) [CommMonoid Q]
    (φ : Scheme.toLocallyMonoidalSpaceObj T ⟶ specObj Q) : Q →* Γ(T, ⊤) :=
  (φ.c.app (op (⊤ : Opens (specObj Q).toTopCat))).hom.comp (specToOpen Q ⊤)

/-- Universal property of `specObj Q` for test schemes: morphisms
`T.toLocallyMonoidalSpaceObj ⟶ specObj Q` correspond bijectively to monoid homomorphisms
`Q →* Γ(T, ⊤)`. -/
noncomputable def specHomEquiv (T : Scheme.{u}) (Q : Type u) [CommMonoid Q] :
    (Scheme.toLocallyMonoidalSpaceObj T ⟶ specObj Q) ≃ (Q →* Γ(T, ⊤)) where
  toFun := specHomToFun T Q
  invFun α := specHomInv T Q α
  left_inv φ := by
    let α : Q →* Γ(T, ⊤) := specHomToFun T Q φ
    have hBase : (specHomInv T Q α).base = φ.base := by
      refine TopCat.ext fun y => ?_
      apply _root_.KatoSpectrum.ext
      intro q
      let p₀ : _root_.KatoSpectrum Q := T.katoFanMap α y
      let p₁ : _root_.KatoSpectrum Q := φ.base y
      change q ∈ p₀ ↔ q ∈ p₁
      rw [T.mem_katoFanMap_iff_not_isUnit_germ]
      have hInvGerm :
          (specStalkIso Q (φ.base y)).inv (Localization.monoidOf (φ.base y).faceSubmonoid q) =
            (specObj Q).presheaf.germ ⊤ (φ.base y) (Opens.mem_top _) (specToOpen Q ⊤ q) := by
        rw [← specOpenToLocalization_specToOpen Q ⊤ (φ.base y) (Opens.mem_top _) q,
          ← specStalkIso_hom_germ Q ⊤ (φ.base y) (Opens.mem_top _), ← CommMonCat.comp_apply,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hGerm :
          (forget₂ CommRingCat.{u} CommMonCat.{u}).map (T.presheaf.germ ⊤ y (Opens.mem_top y))
              (α q) =
            (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom.hom
              (φ.toShHom.hom.stalkMap y ((specStalkIso Q (φ.base y)).inv.hom
                (Localization.monoidOf (φ.base y).faceSubmonoid q))) := by
        change _ = (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom.hom
            (φ.toShHom.hom.stalkMap y ((specStalkIso Q (φ.base y)).inv
              (Localization.monoidOf (φ.base y).faceSubmonoid q)))
        rw [hInvGerm]
        change (forget₂ CommRingCat.{u} CommMonCat.{u}).map
            (T.presheaf.germ ⊤ y (Opens.mem_top y)) (α q) =
          (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom.hom
            (φ.toShHom.hom.stalkMap y
              ((specObj Q).toSheafedSpace.presheaf.germ ⊤ (φ.toShHom.hom.base y)
                (Opens.mem_top _) (specToOpen Q ⊤ q)))
        rw [PresheafedSpace.stalkMap_germ_apply φ.toShHom.hom ⊤ y (Opens.mem_top y)
            (specToOpen Q ⊤ q)]
        change ((forget₂ CommRingCat.{u} CommMonCat.{u}).map
            (T.presheaf.germ ⊤ y (Opens.mem_top y))).hom (α q) =
          (((Scheme.toLocallyMonoidalSpaceObj T).presheaf.germ ⊤ y (Opens.mem_top y) ≫
            (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom).hom)
            ((φ.toShHom.hom.c.app (op ⊤)).hom ((specToOpen Q ⊤) q))
        rw [Scheme.germ_toLocallyMonoidalSpaceStalkIso_hom]
        rfl
      have hUnitIff :
          IsUnit (T.presheaf.germ ⊤ y (Opens.mem_top y) (α q)) ↔
            IsUnit (Localization.monoidOf (φ.base y).faceSubmonoid q) := by
        change IsUnit ((forget₂ CommRingCat.{u} CommMonCat.{u}).map
            (T.presheaf.germ ⊤ y (Opens.mem_top y)) (α q)) ↔ _
        rw [hGerm]
        have hIso1 : IsLocalHom (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom.hom :=
          commMonCat_isLocalHom_of_isIso _
        have hIso2 : IsLocalHom (specStalkIso Q (φ.base y)).inv.hom :=
          commMonCat_isLocalHom_of_isIso _
        have hLoc : IsLocalHom (φ.toShHom.hom.stalkMap y).hom := φ.prop y
        constructor
        · intro hu
          exact hIso2.map_nonunit _ (hLoc.map_nonunit _ (hIso1.map_nonunit _ hu))
        · intro hu
          exact ((hu.map (specStalkIso Q (φ.base y)).inv.hom).map
            (φ.toShHom.hom.stalkMap y).hom).map (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom.hom
      rw [hUnitIff]
      constructor
      · intro hn
        by_contra hq
        exact hn ((Localization.monoidOf (φ.base y).faceSubmonoid).map_units ⟨q, hq⟩)
      · intro hqMem hu
        obtain ⟨z, hz⟩ := hu.exists_right_inv
        obtain ⟨a, s, rfl⟩ :=
          (Localization.monoidOf (φ.base y).faceSubmonoid).mk'_surjective z
        rw [← Localization.mk_eq_monoidOf_mk', ← Localization.mk_one_eq_monoidOf_mk,
          Localization.mk_mul, one_mul, ← Localization.mk_one (S := (φ.base y).faceSubmonoid),
          Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hz
        obtain ⟨c, hc⟩ := hz
        dsimp only at hc
        simp only [OneMemClass.coe_one, one_mul, mul_one] at hc
        exact (φ.base y).faceSubmonoid.mul_mem c.2 s.2
          (hc ▸ (φ.base y).mul_mem_left c.1 ((φ.base y).mul_mem_right hqMem a))
    apply LocallyMonoidalSpace.Hom.ext'
    refine PresheafedSpace.ext _ _ hBase ?_
    ext W s
    rw [NatTrans.comp_app, CategoryTheory.Functor.whiskerRight_app,
      CommMonCat.hom_comp, MonoidHom.comp_apply]
    refine TopCat.Presheaf.section_ext ⟨T.presheaf, T.IsSheaf⟩ _ _ _ fun y hy => ?_
    have hy' : y ∈ (Opens.map φ.base).obj W := hy
    have hy0 : y ∈ (Opens.map (specHomInvBase T α)).obj W := by
      change y ∈ (Opens.map φ.base).obj W at hy'
      rwa [show specHomInvBase T α = φ.base from hBase]
    have hBase0 : specHomInvBase T α = φ.base := hBase
    have hL :
        T.presheaf.germ ((Opens.map φ.base).obj W) y hy'
            (T.presheaf.map ((eqToHom (by rw [hBase] :
              (Opens.map (specHomInv T Q α).base).op = (Opens.map φ.base).op)).app (op W))
              (specHomInvSection T α W s)) =
          specStalkMapAt T α y (s.1 ⟨specHomInvBase T α y, hy0⟩) := by
      have hSub :
          T.presheaf.map ((eqToHom (by rw [hBase] :
            (Opens.map (specHomInv T Q α).base).op = (Opens.map φ.base).op)).app (op W))
            (specHomInvSection T α W s) =
          T.presheaf.map (eqToHom (congrArg (fun b : T.toTopCat ⟶ (specObj Q).toTopCat =>
            (Opens.map b).obj W) hBase0.symm)).op (specHomInvSection T α W s) :=
        congrArg (fun f : (Opens.map (specHomInvBase T α)).op.obj (op W) ⟶
            (Opens.map φ.base).op.obj (op W) =>
          T.presheaf.map f (specHomInvSection T α W s)) (Subsingleton.elim _ _)
      rw [hSub, ← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
      exact germ_specHomInvSection T α W s y hy0
    refine hL.trans ?_
    obtain ⟨V, hpV, _, a, b, hw⟩ := s.2 ⟨φ.base y, hy'⟩
    have hy'' : φ.base y ∈ W := hy'
    have hby : b ∈ (φ.base y).faceSubmonoid := (hw ⟨φ.base y, hpV⟩).1
    have hpEq : (specHomInvBase T α y : _root_.KatoSpectrum Q) = φ.base y :=
      congrArg (fun f : T.toTopCat ⟶ (specObj Q).toTopCat => f y) hBase0
    have hby0 : b ∈ (specHomInvBase T α y).faceSubmonoid := hpEq ▸ hby
    have hbyUnit : IsUnit (T.presheaf.germ ⊤ y (Opens.mem_top y) (α b)) :=
      (T.mem_katoFanMap_iff_not_isUnit_germ α y b).not_left.mp hby0
    refine hbyUnit.mul_right_cancel ?_
    have hSAt : s.1 ⟨specHomInvBase T α y, hy0⟩ = Localization.mk a ⟨b, hby0⟩ := by
      have h1 : s.1 ⟨φ.base y, hy''⟩ = Localization.mk a ⟨b, hby⟩ := (hw ⟨φ.base y, hpV⟩).2
      revert hy'' hby h1
      rw [← hpEq]
      intro _ _ h1
      exact h1
    rw [hSAt, specStalkMapAt_mk T α y a ⟨b, hby0⟩]
    have hSpecMul :
        (specObj Q).presheaf.germ W (φ.base y) hy'' s *
            (specObj Q).presheaf.germ ⊤ (φ.base y) (Opens.mem_top _) (specToOpen Q ⊤ b) =
          (specObj Q).presheaf.germ ⊤ (φ.base y) (Opens.mem_top _) (specToOpen Q ⊤ a) := by
      apply (ConcreteCategory.bijective_of_isIso (specStalkIso Q (φ.base y)).hom).1
      rw [map_mul, ← CommMonCat.comp_apply, specStalkIso_hom_germ Q W (φ.base y) hy'',
        ← CommMonCat.comp_apply, specStalkIso_hom_germ,
        ← CommMonCat.comp_apply, specStalkIso_hom_germ]
      have hbLoc :
          specOpenToLocalization Q ⊤ (φ.base y) (Opens.mem_top _) (specToOpen Q ⊤ b) =
            Localization.monoidOf (φ.base y).faceSubmonoid b :=
        specOpenToLocalization_specToOpen Q ⊤ (φ.base y) (Opens.mem_top _) b
      have haLoc :
          specOpenToLocalization Q ⊤ (φ.base y) (Opens.mem_top _) (specToOpen Q ⊤ a) =
            Localization.monoidOf (φ.base y).faceSubmonoid a :=
        specOpenToLocalization_specToOpen Q ⊤ (φ.base y) (Opens.mem_top _) a
      have hEval : specOpenToLocalization Q W (φ.base y) hy'' s =
          Localization.mk a ⟨b, hby⟩ := (hw ⟨φ.base y, hpV⟩).2
      change specOpenToLocalization Q W (φ.base y) hy'' s *
          specOpenToLocalization Q ⊤ (φ.base y) (Opens.mem_top _) (specToOpen Q ⊤ b) =
        specOpenToLocalization Q ⊤ (φ.base y) (Opens.mem_top _) (specToOpen Q ⊤ a)
      rw [hEval, hbLoc, haLoc, ← Localization.mk_one_eq_monoidOf_mk, Localization.mk_mul, mul_one]
      exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by ac_rfl))
    have hPhiMul := congrArg (fun z => (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom.hom
      (φ.toShHom.hom.stalkMap y z)) hSpecMul
    have hyTopPhi : y ∈ (Opens.map φ.base).obj ⊤ := Opens.mem_top y
    rw [map_mul, map_mul,
      PresheafedSpace.stalkMap_germ_apply φ.toShHom.hom W y hy' s,
      PresheafedSpace.stalkMap_germ_apply φ.toShHom.hom ⊤ y hyTopPhi (specToOpen Q ⊤ b),
      PresheafedSpace.stalkMap_germ_apply φ.toShHom.hom ⊤ y hyTopPhi (specToOpen Q ⊤ a)]
      at hPhiMul
    change (((Scheme.toLocallyMonoidalSpaceObj T).presheaf.germ ((Opens.map φ.base).obj W) y hy' ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom).hom ((φ.c.app (op W)).hom s)) *
        (((Scheme.toLocallyMonoidalSpaceObj T).presheaf.germ ((Opens.map φ.base).obj ⊤) y hyTopPhi ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom).hom
          ((φ.c.app (op ⊤)).hom (specToOpen Q ⊤ b))) =
      (((Scheme.toLocallyMonoidalSpaceObj T).presheaf.germ ((Opens.map φ.base).obj ⊤) y hyTopPhi ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T y).hom).hom
          ((φ.c.app (op ⊤)).hom (specToOpen Q ⊤ a))) at hPhiMul
    rw [Scheme.germ_toLocallyMonoidalSpaceStalkIso_hom,
      Scheme.germ_toLocallyMonoidalSpaceStalkIso_hom] at hPhiMul
    change T.presheaf.germ ((Opens.map φ.base).obj W) y hy' (φ.c.app (op W) s) *
        T.presheaf.germ ((Opens.map φ.base).obj ⊤) y hyTopPhi (α b) =
      T.presheaf.germ ((Opens.map φ.base).obj ⊤) y hyTopPhi (α a) at hPhiMul
    have hTopB :
        T.presheaf.germ ((Opens.map φ.base).obj ⊤) y hyTopPhi (α b) =
          T.presheaf.germ ⊤ y (Opens.mem_top y) (α b) := rfl
    have hTopA :
        T.presheaf.germ ((Opens.map φ.base).obj ⊤) y hyTopPhi (α a) =
          T.presheaf.germ ⊤ y (Opens.mem_top y) (α a) := rfl
    rw [hTopB, hTopA] at hPhiMul
    exact hPhiMul.symm
  right_inv α := by
    ext q
    refine TopCat.Presheaf.section_ext ⟨T.presheaf, T.IsSheaf⟩ ⊤ _ _ fun y _ => ?_
    refine (germ_specHomInvSection T α ⊤ (specToOpen Q ⊤ q) y (Opens.mem_top y)).trans ?_
    change specStalkMapAt T α y
        (specOpenToLocalization Q ⊤ (specHomInvBase T α y) (Opens.mem_top _)
          (specToOpen Q ⊤ q)) = _
    rw [specOpenToLocalization_specToOpen, specStalkMapAt_monoidOf]

@[simp]
theorem specHomEquiv_apply {T : Scheme.{u}} {Q : Type u} [CommMonoid Q]
    (φ : Scheme.toLocallyMonoidalSpaceObj T ⟶ specObj Q) (q : Q) :
    specHomEquiv T Q φ q = (φ.c.app (op (⊤ : Opens (specObj Q).toTopCat))).hom
      (specToOpen Q ⊤ q) := by
  dsimp [specHomEquiv]
  rfl

/-- Morphisms `T ⟶ Spec ℤ[Q]` of schemes correspond bijectively to monoid homomorphisms
`Q →* Γ(T, ⊤)`. -/
noncomputable def homSpecMonoidAlgebraEquiv (T : Scheme.{u}) (Q : Type u) [CommMonoid Q] :
    (T ⟶ Spec (.of (MonoidAlgebra ℤ Q))) ≃ (Q →* Γ(T, ⊤)) where
  toFun g :=
    ((g.appTop.hom.comp
      (_root_.AlgebraicGeometry.Scheme.ΓSpecIso
        (.of (MonoidAlgebra ℤ Q))).inv.hom).toMonoidHom).comp
      (MonoidAlgebra.of ℤ Q)
  invFun α :=
    (ΓSpec.adjunction.homEquiv T (op (CommRingCat.of (MonoidAlgebra ℤ Q))))
      (CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom (Int.castRingHom Γ(T, ⊤)) α
        fun _ _ => Commute.all _ _)).op
  left_inv g := by
    let R := CommRingCat.of (MonoidAlgebra ℤ Q)
    let φ : R ⟶ Γ(T, ⊤) := (_root_.AlgebraicGeometry.Scheme.ΓSpecIso R).inv ≫ g.appTop
    have hLift : CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom (Int.castRingHom Γ(T, ⊤))
        ((φ.hom.toMonoidHom).comp (MonoidAlgebra.of ℤ Q))
        fun _ _ => Commute.all _ _) = φ := by
      apply CommRingCat.hom_ext
      apply MonoidAlgebra.ringHom_ext'
      · exact RingHom.ext_int _ _
      · ext q
        change MonoidAlgebra.liftNCRingHom (Int.castRingHom Γ(T, ⊤))
            ((φ.hom.toMonoidHom).comp (MonoidAlgebra.of ℤ Q)) (fun _ _ => Commute.all _ _)
            (MonoidAlgebra.of ℤ Q q) =
          φ.hom (MonoidAlgebra.of ℤ Q q)
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
        rfl
    have hAdj := congrArg (fun k : R ⟶ Γ(T, ⊤) =>
        (ΓSpec.adjunction.homEquiv T (op R)) k.op) hLift
    have hSymm : (ΓSpec.adjunction.homEquiv T (op R)).symm g = φ.op := by
      rw [Adjunction.homEquiv_symm_apply]
      apply Quiver.Hom.unop_inj
      dsimp [φ]
    change (ΓSpec.adjunction.homEquiv T (op R))
        (CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom (Int.castRingHom Γ(T, ⊤))
          ((φ.hom.toMonoidHom).comp (MonoidAlgebra.of ℤ Q))
          (fun _ _ => Commute.all _ _))).op = g
    rw [hAdj, ← hSymm, Equiv.apply_symm_apply]
  right_inv α := by
    ext q
    change ((ΓSpec.adjunction.homEquiv T (op (CommRingCat.of (MonoidAlgebra ℤ Q))))
        (CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom (Int.castRingHom Γ(T, ⊤)) α
          fun _ _ => Commute.all _ _)).op).appTop.hom
        ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℤ Q))).inv.hom
          (MonoidAlgebra.of ℤ Q q)) = α q
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp,
      ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
    change MonoidAlgebra.liftNCRingHom (Int.castRingHom Γ(T, ⊤)) α
        (fun _ _ => Commute.all _ _) (MonoidAlgebra.of ℤ Q q) = α q
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]

@[simp]
theorem homSpecMonoidAlgebraEquiv_apply {T : Scheme.{u}} {Q : Type u} [CommMonoid Q]
    (g : T ⟶ Spec (.of (MonoidAlgebra ℤ Q))) (q : Q) :
    homSpecMonoidAlgebraEquiv T Q g q =
      g.appTop.hom ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ Q))).inv.hom
        (MonoidAlgebra.of ℤ Q q)) := by
  dsimp [homSpecMonoidAlgebraEquiv]

/-- Natural isomorphism `pointsPresheaf (specObj Q) ≅ yoneda.obj (Spec ℤ[Q])` of presheaves on
`Scheme`. -/
noncomputable def specPointsPresheafIso (Q : Type u) [CommMonoid Q] :
    pointsPresheaf (specObj Q) ≅ yoneda.obj (Spec (.of (MonoidAlgebra ℤ Q))) :=
  NatIso.ofComponents
    (fun T => Equiv.toIso ((specHomEquiv T.unop Q).trans (homSpecMonoidAlgebraEquiv T.unop Q).symm))
    fun {T₁ T₂} f => by
      apply TypeCat.Hom.ext
      apply TypeCat.Fun.ext
      funext φ
      apply (homSpecMonoidAlgebraEquiv T₂.unop Q).injective
      change homSpecMonoidAlgebraEquiv T₂.unop Q
          ((homSpecMonoidAlgebraEquiv T₂.unop Q).symm
            (specHomEquiv T₂.unop Q (Scheme.toLocallyMonoidalSpaceMap f.unop ≫ φ))) =
        homSpecMonoidAlgebraEquiv T₂.unop Q
          (f.unop ≫ (homSpecMonoidAlgebraEquiv T₁.unop Q).symm (specHomEquiv T₁.unop Q φ))
      rw [Equiv.apply_symm_apply]
      ext q
      have hNat :
          ∀ g : T₁.unop ⟶ Spec (.of (MonoidAlgebra ℤ Q)),
            homSpecMonoidAlgebraEquiv T₂.unop Q (f.unop ≫ g) q =
              f.unop.appTop.hom (homSpecMonoidAlgebraEquiv T₁.unop Q g q) := by
        intro g
        rw [homSpecMonoidAlgebraEquiv_apply, _root_.AlgebraicGeometry.Scheme.Hom.comp_appTop,
          CommRingCat.hom_comp,
          RingHom.comp_apply, homSpecMonoidAlgebraEquiv_apply]
      rw [hNat, Equiv.apply_symm_apply]
      rfl

theorem specPointsPresheafIso_naturality {P Q : CommMonCat.{u}} (φ : P ⟶ Q) :
    pointsPresheafFunctor.map (spec.map φ.op) ≫ (specPointsPresheafIso P).hom =
      (specPointsPresheafIso Q).hom ≫
        yoneda.map (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))) := by
  apply NatTrans.ext
  funext T
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext ψ
  apply (homSpecMonoidAlgebraEquiv T.unop P).injective
  change homSpecMonoidAlgebraEquiv T.unop P
      ((homSpecMonoidAlgebraEquiv T.unop P).symm (specHomEquiv T.unop P (ψ ≫ spec.map φ.op))) =
    homSpecMonoidAlgebraEquiv T.unop P
      (((homSpecMonoidAlgebraEquiv T.unop Q).symm (specHomEquiv T.unop Q ψ)) ≫
        Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom)))
  rw [Equiv.apply_symm_apply]
  ext p
  have hRHS :
      homSpecMonoidAlgebraEquiv T.unop P
          (((homSpecMonoidAlgebraEquiv T.unop Q).symm (specHomEquiv T.unop Q ψ)) ≫
            Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))) p =
        specHomEquiv T.unop Q ψ (φ.hom p) := by
    let g := (homSpecMonoidAlgebraEquiv T.unop Q).symm (specHomEquiv T.unop Q ψ)
    have hNatSpec :
        (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ P))).inv ≫
            (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))).appTop =
          CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom) ≫
            (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ Q))).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← _root_.AlgebraicGeometry.Scheme.ΓSpecIso_naturality,
        Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have h1 := congrArg
      (fun k : CommRingCat.of (MonoidAlgebra ℤ P) ⟶ Γ(T.unop, ⊤) =>
        k.hom (MonoidAlgebra.of ℤ P p))
      (show (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ P))).inv ≫
          (g ≫ Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))).appTop =
        CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom) ≫
          (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ Q))).inv ≫ g.appTop by
        rw [_root_.AlgebraicGeometry.Scheme.Hom.comp_appTop, ← Category.assoc, hNatSpec,
          Category.assoc])
    change homSpecMonoidAlgebraEquiv T.unop P
        (g ≫ Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))) p =
      g.appTop.hom ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ Q))).inv.hom
        (MonoidAlgebra.mapDomainRingHom ℤ φ.hom (MonoidAlgebra.of ℤ P p))) at h1
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single] at h1
    have hEq := congrArg (fun k : P →* Γ(T.unop, ⊤) => k p)
      (congrArg (fun f : Q →* Γ(T.unop, ⊤) => f.comp φ.hom)
        ((homSpecMonoidAlgebraEquiv T.unop Q).apply_symm_apply (specHomEquiv T.unop Q ψ)))
    change homSpecMonoidAlgebraEquiv T.unop Q g (φ.hom p) = specHomEquiv T.unop Q ψ (φ.hom p) at hEq
    rw [← hEq]
    simpa [homSpecMonoidAlgebraEquiv_apply, MonoidAlgebra.of_apply] using h1
  rw [hRHS, specHomEquiv_apply, specHomEquiv_apply]
  change (ψ.c.app (op ((Opens.map (spec.map φ.op).base).obj ⊤))).hom
      (((spec.map φ.op).c.app (op ⊤)).hom (specToOpen P ⊤ p)) = _
  rw [LocallyMonoidalSpace.spec_map_c_specToOpen]
  rfl

end PointsPresheafAffine

end LocallyMonoidalSpace

namespace Monoscheme

section BaseChangeFunctor

private theorem isOpenImmersion_presheaf_of_isOpenImmersion
    {U X : LocallyMonoidalSpace.{u}} (j : U ⟶ X)
    [hj : LocallyMonoidalSpace.IsOpenImmersion j]
    {U_sch : Scheme.{u}} (e : yoneda.obj U_sch ≅ LocallyMonoidalSpace.pointsPresheaf U) :
    _root_.AlgebraicGeometry.IsOpenImmersion.presheaf
      (e.hom ≫ LocallyMonoidalSpace.pointsPresheafFunctor.map j) := by
  refine MorphismProperty.relative.of_exists ?_
  intro T g
  let φ : Scheme.toLocallyMonoidalSpaceObj T ⟶ X := yonedaEquiv g
  let V : T.Opens := (Opens.map φ.base).obj (LocallyMonoidalSpace.IsOpenImmersion.opensRange j)
  have hRange : Set.range (Scheme.toLocallyMonoidalSpaceMap V.ι ≫ φ).base ⊆ Set.range j.base := by
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    exact hy
  let liftLMS : Scheme.toLocallyMonoidalSpaceObj V.toScheme ⟶ U :=
    LocallyMonoidalSpace.IsOpenImmersion.lift j (Scheme.toLocallyMonoidalSpaceMap V.ι ≫ φ) hRange
  let fst : V.toScheme ⟶ U_sch := e.inv.app (op V.toScheme) liftLMS
  have hW : yoneda.map fst ≫ e.hom ≫ LocallyMonoidalSpace.pointsPresheafFunctor.map j =
      yoneda.map V.ι ≫ g := by
    apply yonedaEquiv.injective
    have hL :
        yonedaEquiv (yoneda.map fst ≫ e.hom ≫ LocallyMonoidalSpace.pointsPresheafFunctor.map j) =
          liftLMS ≫ j := by
      rw [← Category.assoc, yonedaEquiv_comp]
      change ((e.inv ≫ e.hom).app (op V.toScheme)) liftLMS ≫ j = liftLMS ≫ j
      rw [e.inv_hom_id, NatTrans.id_app]
      rfl
    have hR : yonedaEquiv (yoneda.map V.ι ≫ g) = Scheme.toLocallyMonoidalSpaceMap V.ι ≫ φ := by
      have hNat := congrArg (fun k => k (𝟙 T)) (g.naturality V.ι.op)
      change g.app (op V.toScheme) (yonedaEquiv (yoneda.map V.ι)) =
        Scheme.toLocallyMonoidalSpaceMap V.ι ≫ φ at hNat
      exact hNat
    rw [hL, hR, LocallyMonoidalSpace.IsOpenImmersion.lift_fac]
  refine ⟨V.toScheme, yoneda.map fst, V.ι, ⟨⟨hW⟩, ⟨?_⟩⟩, inferInstance⟩
  have hSndRange :
      ∀ (s : PullbackCone (e.hom ≫ LocallyMonoidalSpace.pointsPresheafFunctor.map j) g)
        (S : Schemeᵒᵖ) (x : s.pt.obj S),
        Set.range (s.snd.app S x : unop S ⟶ T).base ⊆ Set.range V.ι := by
    intro s S x _ ⟨z, hz⟩
    rw [← hz]
    have hCond := congrArg (fun k : s.pt ⟶ LocallyMonoidalSpace.pointsPresheaf X =>
      (k.app S x).base z) s.condition
    change ((e.hom.app S (s.fst.app S x)) ≫ j).base z =
        (g.app S (s.snd.app S x)).base z at hCond
    have hgEq : g.app S (s.snd.app S x) =
        Scheme.toLocallyMonoidalSpaceMap (s.snd.app S x) ≫ φ :=
      congrArg (fun k => k (𝟙 T)) (g.naturality (s.snd.app S x).op)
    rw [hgEq] at hCond
    change j.base ((e.hom.app S (s.fst.app S x)).base z) =
      φ.base ((s.snd.app S x : unop S ⟶ T).base z) at hCond
    rw [_root_.AlgebraicGeometry.Scheme.Opens.range_ι]
    exact ⟨(e.hom.app S (s.fst.app S x)).base z, hCond⟩
  refine PullbackCone.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s m _ hm₂ => ?_)
  · exact
      { app := fun S => ↾fun x =>
          _root_.AlgebraicGeometry.IsOpenImmersion.lift V.ι (s.snd.app S x) (hSndRange s S x)
        naturality := fun {S₁ S₂} h => by
          apply TypeCat.Hom.ext
          apply TypeCat.Fun.ext
          funext x
          rw [← cancel_mono V.ι]
          change (_root_.AlgebraicGeometry.IsOpenImmersion.lift V.ι
              (s.snd.app S₂ (s.pt.map h x)) (hSndRange s S₂ _) ≫ V.ι : unop S₂ ⟶ T) =
            ((h.unop ≫ _root_.AlgebraicGeometry.IsOpenImmersion.lift V.ι
              (s.snd.app S₁ x) (hSndRange s S₁ x)) ≫ V.ι : unop S₂ ⟶ T)
          rw [_root_.AlgebraicGeometry.IsOpenImmersion.lift_fac, Category.assoc,
            _root_.AlgebraicGeometry.IsOpenImmersion.lift_fac]
          change ((s.pt.map h ≫ s.snd.app S₂) x : unop S₂ ⟶ T) =
            ((s.snd.app S₁ ≫ (yoneda.obj T).map h) x : unop S₂ ⟶ T)
          exact congrArg (fun k => k x) (s.snd.naturality h) }
  · apply NatTrans.ext
    funext S
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    dsimp
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app S)).1
    rw [← cancel_mono j]
    let m := _root_.AlgebraicGeometry.IsOpenImmersion.lift V.ι (s.snd.app S x) (hSndRange s S x)
    have hNatE : e.hom.app S (m ≫ fst) =
        Scheme.toLocallyMonoidalSpaceMap m ≫ e.hom.app (op V.toScheme) fst :=
      congrArg (fun k => k fst) (e.hom.naturality m.op)
    have hFstLift : e.hom.app (op V.toScheme) fst = liftLMS := by
      change ((e.inv ≫ e.hom).app (op V.toScheme)) liftLMS = liftLMS
      rw [e.inv_hom_id, NatTrans.id_app]
      rfl
    have hCond := congrArg (fun k : s.pt ⟶ LocallyMonoidalSpace.pointsPresheaf X =>
      k.app S x) s.condition
    have hgEq : g.app S (s.snd.app S x) =
        Scheme.toLocallyMonoidalSpaceMap (s.snd.app S x) ≫ φ :=
      congrArg (fun k => k (𝟙 T)) (g.naturality (s.snd.app S x).op)
    change e.hom.app S (m ≫ fst) ≫ j = _
    rw [hNatE, hFstLift, Category.assoc, LocallyMonoidalSpace.IsOpenImmersion.lift_fac,
      ← Category.assoc]
    change (Scheme.toLocallyMonoidalSpace.map m ≫ Scheme.toLocallyMonoidalSpace.map V.ι) ≫ φ = _
    rw [← Scheme.toLocallyMonoidalSpace.map_comp,
      show m ≫ V.ι = s.snd.app S x from _root_.AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _]
    change _ = (e.hom.app S (s.fst.app S x)) ≫ j
    rw [show (e.hom.app S (s.fst.app S x)) ≫ j = g.app S (s.snd.app S x) from hCond, hgEq]
    rfl
  · apply NatTrans.ext
    funext S
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    exact _root_.AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  · apply NatTrans.ext
    funext S
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    rw [← cancel_mono V.ι]
    have hEq := congrArg (fun k : s.pt ⟶ yoneda.obj T => k.app S x) hm₂
    change (m.app S x ≫ V.ι : unop S ⟶ T) =
      (_root_.AlgebraicGeometry.IsOpenImmersion.lift V.ι (s.snd.app S x) (hSndRange s S x) ≫
        V.ι : unop S ⟶ T)
    rw [_root_.AlgebraicGeometry.IsOpenImmersion.lift_fac]
    exact hEq

/-- For every monoscheme `X`, its Zariski sheaf of points `pointsPresheaf X.obj` is
representable by a scheme. -/
theorem isRepresentable_pointsPresheaf (X : Monoscheme.{u}) :
    (LocallyMonoidalSpace.pointsPresheaf X.obj).IsRepresentable := by
  let F : Sheaf _root_.AlgebraicGeometry.Scheme.zariskiTopology.{u} (Type u) :=
    ⟨LocallyMonoidalSpace.pointsPresheaf X.obj,
      (isSheaf_iff_isSheaf_of_type _root_.AlgebraicGeometry.Scheme.zariskiTopology
        (LocallyMonoidalSpace.pointsPresheaf X.obj)).mpr
        (LocallyMonoidalSpace.isSheaf_zariski_pointsPresheaf X.obj)⟩
  choose U hxU Q he using fun x : X.obj => X.property.local_affine x
  let e : ∀ x : X.obj, X.obj.restrict (U x) ≅ LocallyMonoidalSpace.specObj (Q x) :=
    fun x => (he x).some
  let X_sch : X.obj → Scheme.{u} := fun x => Spec (.of (MonoidAlgebra ℤ (Q x)))
  let j : ∀ x : X.obj, LocallyMonoidalSpace.specObj (Q x) ⟶ X.obj :=
    fun x => (e x).inv ≫ X.obj.ofRestrict (U x)
  have hj : ∀ x : X.obj, LocallyMonoidalSpace.IsOpenImmersion (j x) :=
    fun x => LocallyMonoidalSpace.IsOpenImmersion.comp _ _
  let f : ∀ x : X.obj, yoneda.obj (X_sch x) ⟶ F.1 :=
    fun x => (LocallyMonoidalSpace.specPointsPresheafIso (Q x)).inv ≫
      LocallyMonoidalSpace.pointsPresheafFunctor.map (j x)
  have hf : ∀ x : X.obj, _root_.AlgebraicGeometry.IsOpenImmersion.presheaf (f x) :=
    fun x => isOpenImmersion_presheaf_of_isOpenImmersion (j x)
      (LocallyMonoidalSpace.specPointsPresheafIso (Q x)).symm
  have hSurj : Presheaf.IsLocallySurjective _root_.AlgebraicGeometry.Scheme.zariskiTopology
      (Limits.Sigma.desc f) := by
    refine ⟨fun {T} φ => ?_⟩
    let V : X.obj → T.Opens := fun x => (Opens.map φ.base).obj (U x)
    let 𝒰 : T.OpenCover :=
      { I₀ := X.obj
        X := fun x => (V x).toScheme
        f := fun x => (V x).ι
        mem₀ := by
          rw [_root_.AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun t => ⟨φ.base t, ⟨t, hxU (φ.base t)⟩, rfl⟩, fun x => inferInstance⟩ }
    refine _root_.AlgebraicGeometry.Scheme.zariskiTopology.superset_covering ?_
      𝒰.mem_grothendieckTopology
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨x⟩
    have hRange : Set.range (Scheme.toLocallyMonoidalSpaceMap (𝒰.f x) ≫ φ).base ⊆
        Set.range (j x).base := by
      rintro _ ⟨⟨t, ht⟩, rfl⟩
      have htU : φ.base t ∈ U x := ht
      refine ⟨(e x).hom.base ⟨φ.base t, htU⟩, ?_⟩
      change (X.obj.ofRestrict (U x)).base
          ((e x).inv.base ((e x).hom.base ⟨φ.base t, htU⟩)) = φ.base t
      have hId : (e x).inv.base ((e x).hom.base ⟨φ.base t, htU⟩) = ⟨φ.base t, htU⟩ :=
        congrArg (fun k : X.obj.restrict (U x) ⟶ X.obj.restrict (U x) =>
          k.base ⟨φ.base t, htU⟩) (e x).hom_inv_id
      rw [hId]
      rfl
    let liftLMS : Scheme.toLocallyMonoidalSpaceObj (𝒰.X x) ⟶ LocallyMonoidalSpace.specObj (Q x) :=
      LocallyMonoidalSpace.IsOpenImmersion.lift (j x)
        (Scheme.toLocallyMonoidalSpaceMap (𝒰.f x) ≫ φ) hRange
    let gSch : (𝒰.X x) ⟶ X_sch x :=
      (LocallyMonoidalSpace.specHomEquiv (𝒰.X x) (Q x) liftLMS |>
        (LocallyMonoidalSpace.homSpecMonoidAlgebraEquiv (𝒰.X x) (Q x)).symm)
    refine ⟨(Limits.Sigma.ι (fun x => yoneda.obj (X_sch x)) x).app (op (𝒰.X x)) gSch, ?_⟩
    have hFac := congrArg (fun k : yoneda.obj (X_sch x) ⟶ F.1 => k.app (op (𝒰.X x)) gSch)
      (Limits.Sigma.ι_comp_desc f x)
    have hComp :
        (Limits.Sigma.ι (fun x => yoneda.obj (X_sch x)) x ≫ Limits.Sigma.desc f).app
            (op (𝒰.X x)) gSch =
          (Limits.Sigma.desc f).app (op (𝒰.X x))
            ((Limits.Sigma.ι (fun x => yoneda.obj (X_sch x)) x).app (op (𝒰.X x)) gSch) :=
      rfl
    rw [← hComp, hFac]
    change (LocallyMonoidalSpace.specPointsPresheafIso (Q x)).inv.app (op (𝒰.X x)) gSch ≫ j x =
      Scheme.toLocallyMonoidalSpaceMap (𝒰.f x) ≫ φ
    have hInv :
        (LocallyMonoidalSpace.specPointsPresheafIso (Q x)).inv.app (op (𝒰.X x)) gSch =
          liftLMS := by
      change ((LocallyMonoidalSpace.specHomEquiv (𝒰.X x) (Q x)).trans
          (LocallyMonoidalSpace.homSpecMonoidAlgebraEquiv (𝒰.X x) (Q x)).symm).symm gSch =
        liftLMS
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
      change (LocallyMonoidalSpace.specHomEquiv (𝒰.X x) (Q x)).symm
          ((LocallyMonoidalSpace.homSpecMonoidAlgebraEquiv (𝒰.X x) (Q x))
            ((LocallyMonoidalSpace.homSpecMonoidAlgebraEquiv (𝒰.X x) (Q x)).symm
              ((LocallyMonoidalSpace.specHomEquiv (𝒰.X x) (Q x)) liftLMS))) = liftLMS
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rw [hInv, LocallyMonoidalSpace.IsOpenImmersion.lift_fac]
  exact _root_.AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable hf

/-- The scheme `X ⊗_{𝔽₁} ℤ` representing `pointsPresheaf X.obj`. -/
@[expose] noncomputable def baseChangeObj (X : Monoscheme.{u}) : Scheme.{u} :=
  have _ : (LocallyMonoidalSpace.pointsPresheaf X.obj).IsRepresentable :=
    isRepresentable_pointsPresheaf X
  (LocallyMonoidalSpace.pointsPresheaf X.obj).reprX

/-- Canonical natural isomorphism `yoneda.obj (baseChangeObj X) ≅ pointsPresheaf X.obj`. -/
noncomputable def baseChangePointsIso (X : Monoscheme.{u}) :
    yoneda.obj (baseChangeObj X) ≅ LocallyMonoidalSpace.pointsPresheaf X.obj :=
  have _ : (LocallyMonoidalSpace.pointsPresheaf X.obj).IsRepresentable :=
    isRepresentable_pointsPresheaf X
  (LocallyMonoidalSpace.pointsPresheaf X.obj).reprW

/-- Base change (extension of scalars from `𝔽₁` to `ℤ`) on morphisms of monoschemes. -/
@[expose] noncomputable def baseChangeMap {X Y : Monoscheme.{u}} (f : X ⟶ Y) :
    baseChangeObj X ⟶ baseChangeObj Y :=
  Yoneda.fullyFaithful.preimage
    ((baseChangePointsIso X).hom ≫
      LocallyMonoidalSpace.pointsPresheafFunctor.map f.hom ≫
      (baseChangePointsIso Y).inv)

@[reassoc (attr := simp)]
theorem yoneda_baseChangeMap {X Y : Monoscheme.{u}} (f : X ⟶ Y) :
    yoneda.map (baseChangeMap f) ≫ (baseChangePointsIso Y).hom =
      (baseChangePointsIso X).hom ≫ LocallyMonoidalSpace.pointsPresheafFunctor.map f.hom := by
  dsimp [baseChangeMap]
  rw [Yoneda.fullyFaithful.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Deitmar's base change functor `Monoscheme.{u} ⥤ Scheme.{u}`, sending `X` to `X ⊗_{𝔽₁} ℤ`. -/
@[expose] noncomputable def baseChange : Monoscheme.{u} ⥤ Scheme.{u} where
  obj := baseChangeObj
  map := baseChangeMap
  map_id X := by
    apply Yoneda.fullyFaithful.map_injective
    dsimp [baseChangeMap]
    rw [Yoneda.fullyFaithful.map_preimage, LocallyMonoidalSpace.pointsPresheafFunctor.map_id]
    simp
  map_comp {X Y Z} f g := by
    apply Yoneda.fullyFaithful.map_injective
    dsimp [baseChangeMap]
    rw [yoneda.map_comp, Yoneda.fullyFaithful.map_preimage, Yoneda.fullyFaithful.map_preimage,
      Yoneda.fullyFaithful.map_preimage, LocallyMonoidalSpace.pointsPresheafFunctor.map_comp]
    simp

/-- Canonical affine identification `baseChange.obj (specObj Q) ≅ Spec ℤ[Q]`. -/
noncomputable def baseChangeAffineIso (Q : Type u) [CommMonoid Q] :
    baseChange.obj (specObj Q) ≅ Spec (.of (MonoidAlgebra ℤ Q)) :=
  Yoneda.fullyFaithful.preimageIso
    (baseChangePointsIso (specObj Q) ≪≫ LocallyMonoidalSpace.specPointsPresheafIso Q)

/-- Compatibility of `baseChangeAffineIso` with morphisms `Spec ℤ[Q] ⟶ Spec ℤ[P]` induced by
monoid homomorphisms `φ : P ⟶ Q`. -/
theorem baseChange_spec_map {P Q : CommMonCat.{u}} (φ : P ⟶ Q) :
    baseChange.map (spec.map φ.op) ≫ (baseChangeAffineIso P).hom =
      (baseChangeAffineIso Q).hom ≫
        Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom)) := by
  let f : specObj Q ⟶ specObj P := spec.map φ.op
  change baseChange.map f ≫ (baseChangeAffineIso P).hom =
    (baseChangeAffineIso Q).hom ≫
      Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))
  apply Yoneda.fullyFaithful.map_injective
  let eP :
      LocallyMonoidalSpace.pointsPresheaf (specObj P).obj ≅
        yoneda.obj (Spec (.of (MonoidAlgebra ℤ P))) :=
    LocallyMonoidalSpace.specPointsPresheafIso P
  let eQ :
      LocallyMonoidalSpace.pointsPresheaf (specObj Q).obj ≅
        yoneda.obj (Spec (.of (MonoidAlgebra ℤ Q))) :=
    LocallyMonoidalSpace.specPointsPresheafIso Q
  have hL :
      yoneda.map (baseChangeAffineIso P).hom =
        (baseChangePointsIso (specObj P)).hom ≫ eP.hom := by
    dsimp only [baseChangeAffineIso]
    rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
    rfl
  have hR :
      yoneda.map (baseChangeAffineIso Q).hom =
        (baseChangePointsIso (specObj Q)).hom ≫ eQ.hom := by
    dsimp only [baseChangeAffineIso]
    rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
    rfl
  have hBaseMap :
      yoneda.map (baseChangeMap f) ≫ (baseChangePointsIso (specObj P)).hom =
        (baseChangePointsIso (specObj Q)).hom ≫
          LocallyMonoidalSpace.pointsPresheafFunctor.map f.hom :=
    yoneda_baseChangeMap f
  have hNat :
      LocallyMonoidalSpace.pointsPresheafFunctor.map f.hom ≫ eP.hom =
        eQ.hom ≫
          yoneda.map (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))) :=
    LocallyMonoidalSpace.specPointsPresheafIso_naturality φ
  have h1 :
      yoneda.map (baseChange.map f ≫ (baseChangeAffineIso P).hom) =
        (yoneda.map (baseChangeMap f) ≫ (baseChangePointsIso (specObj P)).hom) ≫ eP.hom := by
    rw [yoneda.map_comp, hL]
    exact (Category.assoc (yoneda.map (baseChangeMap f)) _ _).symm
  have h2 :
      (yoneda.map (baseChangeMap f) ≫ (baseChangePointsIso (specObj P)).hom) ≫ eP.hom =
        (baseChangePointsIso (specObj Q)).hom ≫
          (LocallyMonoidalSpace.pointsPresheafFunctor.map f.hom ≫ eP.hom) := by
    rw [hBaseMap, Category.assoc]
  have h3 :
      (baseChangePointsIso (specObj Q)).hom ≫
          (LocallyMonoidalSpace.pointsPresheafFunctor.map f.hom ≫ eP.hom) =
        yoneda.map ((baseChangeAffineIso Q).hom ≫
          Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))) := by
    have h3a :
        (baseChangePointsIso (specObj Q)).hom ≫
            (LocallyMonoidalSpace.pointsPresheafFunctor.map f.hom ≫ eP.hom) =
          ((baseChangePointsIso (specObj Q)).hom ≫ eQ.hom) ≫
            yoneda.map (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))) := by
      rw [hNat, ← Category.assoc]
    have h3b :
        ((baseChangePointsIso (specObj Q)).hom ≫ eQ.hom) ≫
            yoneda.map (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))) =
          yoneda.map (baseChangeAffineIso Q).hom ≫
            yoneda.map (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom))) :=
      congrArg (· ≫ yoneda.map (Spec.map
        (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom)))) hR.symm
    exact h3a.trans (h3b.trans (yoneda.map_comp _ _).symm)
  exact h1.trans (h2.trans h3)

/-- `baseChange` preserves open immersions. -/
theorem isOpenImmersion_baseChange_map {X Y : Monoscheme.{u}} (f : X ⟶ Y)
    [hf : LocallyMonoidalSpace.IsOpenImmersion f.hom] :
    _root_.AlgebraicGeometry.IsOpenImmersion (baseChange.map f) := by
  have hPres := isOpenImmersion_presheaf_of_isOpenImmersion f.hom (baseChangePointsIso X)
  have hIso :
      Arrow.mk (yoneda.map (baseChange.map f)) ≅
        Arrow.mk ((baseChangePointsIso X).hom ≫
          LocallyMonoidalSpace.pointsPresheafFunctor.map f.hom) :=
    Arrow.isoMk (Iso.refl _) (baseChangePointsIso Y) (by
      dsimp [baseChange]
      rw [Category.id_comp]
      exact (yoneda_baseChangeMap f).symm)
  have _ : (_root_.AlgebraicGeometry.IsOpenImmersion.presheaf.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso _
  exact MorphismProperty.of_relative_map
    ((MorphismProperty.arrow_mk_iso_iff
      _root_.AlgebraicGeometry.IsOpenImmersion.presheaf hIso).mpr hPres)

private noncomputable def toLMSHom {T : Scheme.{u}} {X : Monoscheme.{u}}
    (g : T ⟶ baseChange.obj X) : Scheme.toLocallyMonoidalSpaceObj T ⟶ X.obj :=
  (baseChangePointsIso X).hom.app (op T) g

private noncomputable def fromLMSHom {T : Scheme.{u}} {X : Monoscheme.{u}}
    (φ : Scheme.toLocallyMonoidalSpaceObj T ⟶ X.obj) : T ⟶ baseChange.obj X :=
  (baseChangePointsIso X).inv.app (op T) φ

private theorem toLMSHom_injective {T : Scheme.{u}} {X : Monoscheme.{u}} :
    Function.Injective (toLMSHom (T := T) (X := X)) :=
  (ConcreteCategory.bijective_of_isIso ((baseChangePointsIso X).hom.app (op T))).1

private theorem toLMSHom_comp {T : Scheme.{u}} {X Y : Monoscheme.{u}}
    (g : T ⟶ baseChange.obj X) (f : X ⟶ Y) :
    toLMSHom (g ≫ baseChange.map f) = toLMSHom g ≫ f.hom :=
  congrArg (fun k : yoneda.obj (baseChange.obj X) ⟶
      LocallyMonoidalSpace.pointsPresheaf Y.obj => k.app (op T) g)
    (yoneda_baseChangeMap f)

private theorem toLMSHom_fromLMSHom {T : Scheme.{u}} {X : Monoscheme.{u}}
    (φ : Scheme.toLocallyMonoidalSpaceObj T ⟶ X.obj) :
    toLMSHom (fromLMSHom φ) = φ := by
  change ((baseChangePointsIso X).inv ≫ (baseChangePointsIso X).hom).app (op T) φ = φ
  rw [Iso.inv_hom_id, NatTrans.id_app]
  rfl

private theorem isIso_widePushoutHead_of_isEmpty {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] (hJ : ¬ Nonempty J) :
    IsIso (widePushoutHead U₀ U f) := by
  let h : widePushout U₀ U f ⟶ U₀ :=
    (widePushoutIsColimit U₀ U f).desc
      (WidePushoutShape.mkCocone (𝟙 U₀) (fun i => False.elim (hJ ⟨i⟩))
        fun i => False.elim (hJ ⟨i⟩))
  refine ⟨h, ?_, ?_⟩
  · exact (widePushoutIsColimit U₀ U f).fac _ none
  · apply (widePushoutIsColimit U₀ U f).hom_ext
    rintro (_ | i)
    · have hFac : widePushoutHead U₀ U f ≫ h = 𝟙 U₀ :=
        (widePushoutIsColimit U₀ U f).fac _ none
      change widePushoutHead U₀ U f ≫ h ≫ widePushoutHead U₀ U f =
        widePushoutHead U₀ U f ≫ 𝟙 (widePushout U₀ U f)
      rw [← Category.assoc, hFac, Category.id_comp, Category.comp_id]
    · exact False.elim (hJ ⟨i⟩)

@[instance]
theorem isOpenImmersion_widePushoutι {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] (i : J) :
    LocallyMonoidalSpace.IsOpenImmersion (widePushoutι U₀ U f i).hom :=
  LocallyMonoidalSpace.isOpenImmersion_widePushoutι U₀.obj (fun k => (U k).obj)
    (fun k => (f k).hom) i

@[instance]
theorem isOpenImmersion_widePushoutHead {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] :
    LocallyMonoidalSpace.IsOpenImmersion (widePushoutHead U₀ U f).hom :=
  LocallyMonoidalSpace.isOpenImmersion_widePushoutHead U₀.obj (fun k => (U k).obj)
    (fun k => (f k).hom)

/-- `baseChange` preserves wide pushouts along open immersions. -/
noncomputable def baseChangeWidePushoutIsColimit {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] :
    IsColimit (baseChange.mapCocone (widePushoutCocone U₀ U f)) := by
  classical
  by_cases hJ : Nonempty J
  · let W := widePushout U₀ U f
    have hImm : ∀ i : J,
        _root_.AlgebraicGeometry.IsOpenImmersion (baseChange.map (widePushoutι U₀ U f i)) :=
      fun i => isOpenImmersion_baseChange_map (widePushoutι U₀ U f i)
    have hMem : ∀ p : baseChange.obj W,
        ∃ i : J, p ∈ Set.range (baseChange.map (widePushoutι U₀ U f i)) := by
      intro p
      let pMor := (baseChange.obj W).fromSpecResidueField p
      let ψ : Scheme.toLocallyMonoidalSpaceObj (Spec ((baseChange.obj W).residueField p)) ⟶ W.obj :=
        toLMSHom pMor
      let q₀ : Spec ((baseChange.obj W).residueField p) :=
        (default : PrimeSpectrum ((baseChange.obj W).residueField p))
      obtain ⟨i, y, hy⟩ :=
        LocallyMonoidalSpace.widePushout_jointly_surjective U₀.obj (fun i => (U i).obj)
          (fun i => (f i).hom) (ψ.base q₀)
      have hRange : Set.range ψ.base ⊆ Set.range (widePushoutι U₀ U f i).hom.base := by
        rintro _ ⟨q, rfl⟩
        have hEq : q = q₀ :=
          Subsingleton.elim (α := PrimeSpectrum ((baseChange.obj W).residueField p)) q q₀
        rw [hEq]
        exact ⟨y, hy⟩
      let ψLift :
          Scheme.toLocallyMonoidalSpaceObj (Spec ((baseChange.obj W).residueField p)) ⟶ (U i).obj :=
        LocallyMonoidalSpace.IsOpenImmersion.lift (widePushoutι U₀ U f i).hom ψ hRange
      let qMor : Spec ((baseChange.obj W).residueField p) ⟶ baseChange.obj (U i) :=
        fromLMSHom ψLift
      refine ⟨i, qMor q₀, ?_⟩
      have hComp : qMor ≫ baseChange.map (widePushoutι U₀ U f i) = pMor := by
        apply toLMSHom_injective
        rw [toLMSHom_comp, toLMSHom_fromLMSHom]
        exact LocallyMonoidalSpace.IsOpenImmersion.lift_fac _ _ _
      rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, hComp]
      exact _root_.AlgebraicGeometry.Scheme.fromSpecResidueField_apply p q₀
    let 𝒰 : (baseChange.obj W).OpenCover :=
      { I₀ := J
        X := fun i => baseChange.obj (U i)
        f := fun i => baseChange.map (widePushoutι U₀ U f i)
        mem₀ := by
          rw [_root_.AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
          exact ⟨hMem, hImm⟩ }
    have hCompat :
        ∀ (s : Cocone (WidePushoutShape.wideSpan U₀ U f ⋙ baseChange)) (i j : J),
          pullback.fst (𝒰.f i) (𝒰.f j) ≫ s.ι.app (some i) =
            pullback.snd (𝒰.f i) (𝒰.f j) ≫ s.ι.app (some j) := by
      intro s i j
      by_cases hij : i = j
      · subst hij
        have _ : _root_.AlgebraicGeometry.IsOpenImmersion (𝒰.f i) := hImm i
        have hEq : pullback.fst (𝒰.f i) (𝒰.f i) = pullback.snd (𝒰.f i) (𝒰.f i) := by
          rw [← cancel_mono (𝒰.f i)]
          exact pullback.condition
        rw [hEq]
      · let P := pullback (𝒰.f i) (𝒰.f j)
        let fst : P ⟶ baseChange.obj (U i) := pullback.fst (𝒰.f i) (𝒰.f j)
        let snd : P ⟶ baseChange.obj (U j) := pullback.snd (𝒰.f i) (𝒰.f j)
        let ψ_i : Scheme.toLocallyMonoidalSpaceObj P ⟶ (U i).obj := toLMSHom fst
        let ψ_j : Scheme.toLocallyMonoidalSpaceObj P ⟶ (U j).obj := toLMSHom snd
        let ψ : Scheme.toLocallyMonoidalSpaceObj P ⟶ W.obj :=
          toLMSHom (fst ≫ baseChange.map (widePushoutι U₀ U f i))
        have hψi : ψ = ψ_i ≫ (widePushoutι U₀ U f i).hom :=
          toLMSHom_comp fst (widePushoutι U₀ U f i)
        have hψj : ψ = ψ_j ≫ (widePushoutι U₀ U f j).hom := by
          have hP : fst ≫ baseChange.map (widePushoutι U₀ U f i) =
              snd ≫ baseChange.map (widePushoutι U₀ U f j) := pullback.condition
          change toLMSHom (fst ≫ baseChange.map (widePushoutι U₀ U f i)) = _
          rw [hP]
          exact toLMSHom_comp snd (widePushoutι U₀ U f j)
        have hHeadEq : ∀ k : J,
            (f k).hom ≫ (widePushoutι U₀ U f k).hom = (widePushoutHead U₀ U f).hom :=
          fun k => congrArg (fun m => m.hom) (widePushoutHead_eq U₀ U f k)
        have hRange : Set.range ψ.base ⊆ Set.range (widePushoutHead U₀ U f).hom.base := by
          rintro _ ⟨x, rfl⟩
          have hBaseEq :
              (LocallyMonoidalSpace.widePushoutι U₀.obj (fun k => (U k).obj)
                  (fun k => (f k).hom) i).base (ψ_i.base x) =
                (LocallyMonoidalSpace.widePushoutι U₀.obj (fun k => (U k).obj)
                  (fun k => (f k).hom) j).base (ψ_j.base x) := by
            have hL : (ψ_i ≫ (widePushoutι U₀ U f i).hom).base x = ψ.base x :=
              congrArg (fun k : Scheme.toLocallyMonoidalSpaceObj P ⟶ W.obj => k.base x) hψi.symm
            have hR : (ψ_j ≫ (widePushoutι U₀ U f j).hom).base x = ψ.base x :=
              congrArg (fun k : Scheme.toLocallyMonoidalSpaceObj P ⟶ W.obj => k.base x) hψj.symm
            exact hL.trans hR.symm
          obtain ⟨z, hzi, _⟩ :=
            (LocallyMonoidalSpace.widePushoutι_eq_iff_of_ne U₀.obj (fun k => (U k).obj)
              (fun k => (f k).hom) hij (ψ_i.base x) (ψ_j.base x)).mp hBaseEq
          refine ⟨z, ?_⟩
          rw [← hHeadEq i]
          change (widePushoutι U₀ U f i).hom.base ((f i).hom.base z) = ψ.base x
          rw [hzi]
          exact congrArg (fun k : Scheme.toLocallyMonoidalSpaceObj P ⟶ W.obj => k.base x) hψi.symm
        let ψ₀ : Scheme.toLocallyMonoidalSpaceObj P ⟶ U₀.obj :=
          LocallyMonoidalSpace.IsOpenImmersion.lift (widePushoutHead U₀ U f).hom ψ hRange
        let q₀ : P ⟶ baseChange.obj U₀ := fromLMSHom ψ₀
        have hq₀i : q₀ ≫ baseChange.map (f i) = fst := by
          apply toLMSHom_injective
          rw [toLMSHom_comp, toLMSHom_fromLMSHom,
            ← cancel_mono (widePushoutι U₀ U f i).hom, Category.assoc, hHeadEq i,
            LocallyMonoidalSpace.IsOpenImmersion.lift_fac, hψi]
        have hq₀j : q₀ ≫ baseChange.map (f j) = snd := by
          apply toLMSHom_injective
          rw [toLMSHom_comp, toLMSHom_fromLMSHom,
            ← cancel_mono (widePushoutι U₀ U f j).hom, Category.assoc, hHeadEq j,
            LocallyMonoidalSpace.IsOpenImmersion.lift_fac, hψj]
        calc fst ≫ s.ι.app (some i)
            = (q₀ ≫ baseChange.map (f i)) ≫ s.ι.app (some i) := by rw [hq₀i]
          _ = q₀ ≫ (baseChange.map (f i) ≫ s.ι.app (some i)) := Category.assoc _ _ _
          _ = q₀ ≫ s.ι.app none := by
              rw [show baseChange.map (f i) ≫ s.ι.app (some i) = s.ι.app none from
                s.w (WidePushoutShape.Hom.init i)]
          _ = q₀ ≫ (baseChange.map (f j) ≫ s.ι.app (some j)) := by
              rw [show baseChange.map (f j) ≫ s.ι.app (some j) = s.ι.app none from
                s.w (WidePushoutShape.Hom.init j)]
          _ = snd ≫ s.ι.app (some j) := by rw [← Category.assoc, hq₀j]
    refine
      { desc := fun s => 𝒰.glueMorphisms (fun i => s.ι.app (some i)) (hCompat s)
        fac := fun s j => by
          rcases j with (_ | i)
          · let i₀ := hJ.some
            have hHead : widePushoutHead U₀ U f = f i₀ ≫ widePushoutι U₀ U f i₀ :=
              (widePushoutHead_eq U₀ U f i₀).symm
            change baseChange.map (widePushoutHead U₀ U f) ≫
                𝒰.glueMorphisms (fun i => s.ι.app (some i)) (hCompat s) = s.ι.app none
            rw [hHead, baseChange.map_comp, Category.assoc]
            change baseChange.map (f i₀) ≫ 𝒰.f i₀ ≫
                𝒰.glueMorphisms (fun i => s.ι.app (some i)) (hCompat s) = s.ι.app none
            rw [𝒰.ι_glueMorphisms]
            exact s.w (WidePushoutShape.Hom.init i₀)
          · exact 𝒰.ι_glueMorphisms _ (hCompat s) i
        uniq := fun s m hm => by
          apply 𝒰.hom_ext
          intro i
          rw [𝒰.ι_glueMorphisms]
          exact hm (some i) }
  · have instHead : IsIso (widePushoutHead U₀ U f) :=
      isIso_widePushoutHead_of_isEmpty U₀ U f hJ
    let eMap : baseChange.obj U₀ ≅ baseChange.obj (widePushout U₀ U f) :=
      asIso (baseChange.map (widePushoutHead U₀ U f))
    refine
      { desc := fun s => (eMap.inv ≫ s.ι.app none :
          baseChange.obj (widePushout U₀ U f) ⟶ s.pt)
        fac := fun s j => by
          rcases j with (_ | i)
          · change eMap.hom ≫
                (eMap.inv ≫ s.ι.app none : baseChange.obj (widePushout U₀ U f) ⟶ s.pt) =
              s.ι.app none
            rw [← Category.assoc, eMap.hom_inv_id, Category.id_comp]
          · exact False.elim (hJ ⟨i⟩)
        uniq := fun s m hm => by
          let m' : baseChange.obj (widePushout U₀ U f) ⟶ s.pt := m
          have hm0 : eMap.hom ≫ m' = s.ι.app none := hm none
          calc m' = (eMap.inv ≫ eMap.hom) ≫ m' := by rw [eMap.inv_hom_id, Category.id_comp]
            _ = eMap.inv ≫ (eMap.hom ≫ m') := Category.assoc _ _ _
            _ = eMap.inv ≫ s.ι.app none := by rw [hm0] }

/-- `baseChange` preserves colimits of any `WidePushoutShape J` diagram whose structure maps
are open immersions. -/
noncomputable instance preservesColimit_baseChange_widePushoutShape {J : Type u}
    (F : WidePushoutShape J ⥤ Monoscheme.{u})
    [∀ j : J, LocallyMonoidalSpace.IsOpenImmersion (F.map (WidePushoutShape.Hom.init j)).hom] :
    PreservesColimit F baseChange := by
  let c₀ := widePushoutCocone (F.obj none) (fun j => F.obj (some j))
    (fun j => F.map (WidePushoutShape.Hom.init j))
  let hc₀ := widePushoutIsColimit (F.obj none) (fun j => F.obj (some j))
    (fun j => F.map (WidePushoutShape.Hom.init j))
  let e := WidePushoutShape.diagramIsoWideSpan F
  let c := (Cocone.precompose e.hom).obj c₀
  let hc : IsColimit c := (IsColimit.precomposeHomEquiv e _).symm hc₀
  refine preservesColimit_of_preserves_colimit_cocone hc ?_
  let c' := (Cocone.precompose (Functor.isoWhiskerRight e baseChange).hom).obj
    (baseChange.mapCocone c₀)
  have hc' : IsColimit c' :=
    (IsColimit.precomposeHomEquiv (Functor.isoWhiskerRight e baseChange) _).symm
      (baseChangeWidePushoutIsColimit (F.obj none) (fun j => F.obj (some j))
        (fun j => F.map (WidePushoutShape.Hom.init j)))
  exact IsColimit.ofIsoColimit hc' (Cocone.ext (Iso.refl _) fun j => by simp [c, c'])

/- Non-degenerate witness that `baseChange.obj (specObj (Multiplicative ℕ))` is isomorphic to
`Spec ℤ[Multiplicative ℕ]`, is nonempty, and has nontrivial global sections. -/
example :
    ∃ (X : Monoscheme.{0}),
      Nonempty (baseChange.obj X ≅ Spec (.of (MonoidAlgebra ℤ (Multiplicative ℕ)))) ∧
        Nonempty (baseChange.obj X) ∧ Nontrivial Γ(baseChange.obj X, ⊤) := by
  let Q := Multiplicative ℕ
  let X := specObj Q
  let e := baseChangeAffineIso Q
  have _ : Nontrivial (MonoidAlgebra ℤ Q) := inferInstance
  let iTop : Γ(baseChange.obj X, ⊤) ≅ CommRingCat.of (MonoidAlgebra ℤ Q) :=
    { hom := e.inv.appTop ≫ (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ Q))).hom
      inv := (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ Q))).inv ≫ e.hom.appTop
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← _root_.AlgebraicGeometry.Scheme.Hom.comp_appTop,
          e.hom_inv_id, _root_.AlgebraicGeometry.Scheme.Hom.id_appTop]
      inv_hom_id := by
        rw [Category.assoc, ← _root_.AlgebraicGeometry.Scheme.Hom.comp_appTop_assoc, e.inv_hom_id,
          _root_.AlgebraicGeometry.Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id] }
  have hNontrivΓ : Nontrivial Γ(baseChange.obj X, ⊤) :=
    ⟨⟨iTop.inv.hom 1, iTop.inv.hom 0, fun h => by
      have h01 := congrArg iTop.hom.hom h
      have hId : ∀ x : MonoidAlgebra ℤ Q, iTop.hom.hom (iTop.inv.hom x) = x := fun x => by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, iTop.inv_hom_id]
        rfl
      rw [hId, hId] at h01
      exact one_ne_zero h01⟩⟩
  have hNe : Nonempty (Spec (.of (MonoidAlgebra ℤ Q))) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (MonoidAlgebra ℤ Q)
    exact ⟨⟨m, hm.isPrime⟩⟩
  exact ⟨X, ⟨e⟩, ⟨e.inv.base hNe.some⟩, hNontrivΓ⟩

end BaseChangeFunctor

end Monoscheme

end AlgebraicGeometry

end PaperLib
