module

public import PaperLib.CategoryTheory.CategoricalLogic.CSystem.Defs
public import Mathlib.Logic.Small.Defs

import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Logic.Small.Basic

/-!
# Voevodsky's Presheaves `Ob₁` and `Ob̃₁` on a C-System

This module constructs Voevodsky's presheaves `Ob₁`
(`PaperLib.CategoryTheory.CSystemCat.obOnePresheaf`) and `Ob̃₁`
(`PaperLib.CategoryTheory.CSystemCat.obTildeOnePresheaf`) and the canonical boundary natural
transformation `∂ : Ob̃₁ ⟶ Ob₁` (`PaperLib.CategoryTheory.CSystemCat.boundaryNatTrans`) on a
C-system.

For an object `X` of a C0-system `CC`, the fiber
`PaperLib.CategoryTheory.CSystemCat.ObOneFiber CC X` consists of objects `Y : CC` with
`len Y = len X + 1` and `ft Y = X`, with contravariant pullback along `f : X ⟶ Y` given by
canonical pullback `pullbackObj`. When `CC` is a C-system,
`PaperLib.CategoryTheory.CSystemCat.ObTildeOneFiber CC X` consists of a codomain
`cod : ObOneFiber CC X` and a section `secHom : X ⟶ cod.obj` of `proj cod.obj`, with
contravariant pullback along `f : X ⟶ Y` given by Voevodsky's operation `f^*(s, 1)` built from
`CSystemCat.sHom`. Passing to `Type w` via `Shrink` under pointwise `Small.{w}` hypotheses yields
the presheaves `obOnePresheaf` and `obTildeOnePresheaf` together with `boundaryNatTrans` sending a
section to its codomain, as well as automatic `Small.{w}` instances under `UnivLE.{u, w}` and
`UnivLE.{v, w}` (in particular for any small category `CC : Type w`).

## Main declarations

- `PaperLib.CategoryTheory.CSystemCat.ObOneFiber`,
  `PaperLib.CategoryTheory.CSystemCat.ObOneFiber.pos`,
  `PaperLib.CategoryTheory.CSystemCat.ObOneFiber.pullback`,
  `PaperLib.CategoryTheory.CSystemCat.ObOneFiber.pullback_id`,
  `PaperLib.CategoryTheory.CSystemCat.ObOneFiber.pullback_comp`:
  fibers of length-one extensions over objects of a C0-system and their functorial pullback.
- `PaperLib.CategoryTheory.CSystemCat.ObTildeOneFiber`,
  `PaperLib.CategoryTheory.CSystemCat.ObTildeOneFiber.pullback`,
  `PaperLib.CategoryTheory.CSystemCat.ObTildeOneFiber.pullback_cod`,
  `PaperLib.CategoryTheory.CSystemCat.ObTildeOneFiber.pullback_id`,
  `PaperLib.CategoryTheory.CSystemCat.ObTildeOneFiber.pullback_comp`:
  fibers of sections of length-one extensions and Voevodsky's pullback `f^*(s, 1)`.
- `PaperLib.CategoryTheory.CSystemCat.obOnePresheaf`,
  `PaperLib.CategoryTheory.CSystemCat.obTildeOnePresheaf`,
  `PaperLib.CategoryTheory.CSystemCat.boundaryNatTrans`,
  `PaperLib.CategoryTheory.CSystemCat.obOnePresheafObjEquiv`,
  `PaperLib.CategoryTheory.CSystemCat.obTildeOnePresheafObjEquiv`:
  universe-polymorphic `Type w`-valued presheaves `Ob₁` and `Ob̃₁`, the codomain natural
  transformation `∂ : Ob̃₁ ⟶ Ob₁`, and equivalences with fiber types.
- `PaperLib.CategoryTheory.CSystemCat.small_obOneFiber_of_univLE`,
  `PaperLib.CategoryTheory.CSystemCat.small_obTildeOneFiber_of_univLE`,
  `PaperLib.CategoryTheory.CSystemCat.small_obOneFiber_of_smallCategory`,
  `PaperLib.CategoryTheory.CSystemCat.small_obTildeOneFiber_of_smallCategory`:
  automatic `Small.{w}` instances from `UnivLE.{u, w}` and `UnivLE.{v, w}` and for small
  categories in `Type w`.

## References

- V. Voevodsky, *A C-system defined by a universe category*, Theory and Applications of Categories
  **30** (2015), 1181–1215, doi:10.70930/tac/a8860iyd.
- V. Voevodsky, *Subsystems and regular quotients of C-systems*, in *A Panorama of Mathematics:
  Pure and Applied*, Contemporary Mathematics **658**, Amer. Math. Soc., 2016, pp. 127–137,
  doi:10.1090/conm/658/13124.
- B. Jacobs, *Categorical Logic and Type Theory*, Studies in Logic and the Foundations of
  Mathematics **141**, Elsevier, Amsterdam, 1999, ISBN:978-0-444-50170-7.
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Universitext, Springer-Verlag, New York, 1992, doi:10.1007/978-1-4612-0927-0.
-/

public section

open CategoryTheory Opposite

namespace PaperLib.CategoryTheory

namespace CSystemCat

universe w v u

section ObOneFiber

/-- An element of Voevodsky's `Ob₁(X)` fiber over an object `X` of a C0-system `CC`: an object
`obj : CC` with `len obj = len X + 1` and `ft obj = X`. -/
@[ext]
structure ObOneFiber (CC : Type u) [Category.{v} CC] [C0SystemCat CC] (X : CC) : Type u where
  /-- The underlying object of `CC` lying over `X`. -/
  obj : CC
  /-- The length condition `len obj = len X + 1`. -/
  lenEq : C0SystemCat.len obj = C0SystemCat.len X + 1
  /-- The father condition `ft obj = X`. -/
  ftEq : C0SystemCat.ft obj = X

namespace ObOneFiber

/-- If `CC` is `w`-small, then every fiber `ObOneFiber CC X` is `w`-small. -/
@[expose]
instance instSmallOfSmall (CC : Type u) [Category.{v} CC] [C0SystemCat CC]
    [Small.{w} CC] (X : CC) : Small.{w} (ObOneFiber CC X) :=
  small_of_injective (f := ObOneFiber.obj) fun _ _ h ↦ ObOneFiber.ext h

section Basic

variable {CC : Type u} [Category.{v} CC] [C0SystemCat CC]

/-- Every object in `ObOneFiber CC X` has strictly positive length. -/
lemma pos {X : CC} (a : ObOneFiber CC X) : 0 < C0SystemCat.len a.obj := by
  rw [a.lenEq]
  exact Nat.succ_pos _

/-- Contravariant pullback of `a : ObOneFiber CC Y` along a morphism `f : X ⟶ Y`, defined using
`C0SystemCat.pullbackObj`. -/
@[expose]
def pullback {X Y : CC} (f : X ⟶ Y) (a : ObOneFiber CC Y) : ObOneFiber CC X where
  obj := C0SystemCat.pullbackObj a.pos (f ≫ eqToHom a.ftEq.symm)
  lenEq := C0SystemCat.len_pullbackObj a.pos (f ≫ eqToHom a.ftEq.symm)
  ftEq := C0SystemCat.ft_pullbackObj a.pos (f ≫ eqToHom a.ftEq.symm)

/-- The underlying object of `ObOneFiber.pullback f a`. -/
@[simp]
lemma pullback_obj {X Y : CC} (f : X ⟶ Y) (a : ObOneFiber CC Y) :
    (pullback f a).obj = C0SystemCat.pullbackObj a.pos (f ≫ eqToHom a.ftEq.symm) :=
  rfl

/-- Pulling back `a : ObOneFiber CC X` along the identity morphism `𝟙 X` returns `a`. -/
@[simp]
theorem pullback_id {X : CC} (a : ObOneFiber CC X) : pullback (𝟙 X) a = a := by
  ext
  refine (C0SystemCat.pullbackObj_congr a.pos a.pos rfl a.ftEq.symm ?_).trans
    (C0SystemCat.pullbackObj_id a.pos)
  simp

/-- Pulling back `a : ObOneFiber CC Z` along a composite `f ≫ g` equals iterated pullback. -/
@[simp]
theorem pullback_comp {X Y Z : CC} (f : X ⟶ Y) (g : Y ⟶ Z) (a : ObOneFiber CC Z) :
    pullback (f ≫ g) a = pullback f (pullback g a) := by
  ext
  have h1 :
      C0SystemCat.pullbackObj a.pos ((f ≫ g) ≫ eqToHom a.ftEq.symm) =
        C0SystemCat.pullbackObj a.pos (f ≫ g ≫ eqToHom a.ftEq.symm) :=
    C0SystemCat.pullbackObj_eq_of_eq a.pos (Category.assoc f g (eqToHom a.ftEq.symm))
  exact h1.trans (C0SystemCat.pullbackObj_comp a.pos f (g ≫ eqToHom a.ftEq.symm))

end Basic

end ObOneFiber

end ObOneFiber

section ObTildeOneFiber

/-- An element of Voevodsky's `Ob̃₁(X)` fiber over an object `X` of a C0-system `CC`: a fiber
element `cod : ObOneFiber CC X` together with a section `secHom : X ⟶ cod.obj` of
`C0SystemCat.proj cod.obj`. -/
structure ObTildeOneFiber (CC : Type u) [Category.{v} CC] [C0SystemCat CC] (X : CC) :
    Type (max u v) where
  /-- The codomain object in `ObOneFiber CC X`. -/
  cod : ObOneFiber CC X
  /-- The section morphism `X ⟶ cod.obj`. -/
  secHom : X ⟶ cod.obj
  /-- The section condition `secHom ≫ proj cod.obj = eqToHom cod.ftEq.symm`. -/
  secHom_comp_proj : secHom ≫ C0SystemCat.proj cod.obj = eqToHom cod.ftEq.symm

namespace ObTildeOneFiber

attribute [reassoc (attr := simp)] secHom_comp_proj

/-- Equivalence identifying `ObTildeOneFiber CC X` with a sigma type of sections over
`ObOneFiber CC X`. -/
@[expose]
def equivSigma (CC : Type u) [Category.{v} CC] [C0SystemCat CC] (X : CC) :
    ObTildeOneFiber CC X ≃
      Σ a : ObOneFiber CC X,
        { s : X ⟶ a.obj // s ≫ C0SystemCat.proj a.obj = eqToHom a.ftEq.symm } where
  toFun s := ⟨s.cod, ⟨s.secHom, s.secHom_comp_proj⟩⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first projection of `ObTildeOneFiber.equivSigma CC X s` is `s.cod`. -/
@[simp]
lemma equivSigma_apply_fst {CC : Type u} [Category.{v} CC] [C0SystemCat CC] {X : CC}
    (s : ObTildeOneFiber CC X) : (equivSigma CC X s).1 = s.cod :=
  rfl

/-- If `ObOneFiber CC X` is `w`-small and `CC` is locally `w`-small, then `ObTildeOneFiber CC X`
is `w`-small. -/
@[expose]
instance instSmallOfLocallySmall (CC : Type u) [Category.{v} CC] [C0SystemCat CC] (X : CC)
    [Small.{w} (ObOneFiber CC X)] [LocallySmall.{w} CC] : Small.{w} (ObTildeOneFiber CC X) :=
  small_map (equivSigma CC X)

section C0System

variable {CC : Type u} [Category.{v} CC] [C0SystemCat CC]

/-- Two elements of `ObTildeOneFiber CC X` are equal if their codomains agree and their
section morphisms agree up to `eqToHom`. -/
@[ext (iff := false)]
theorem ext {X : CC} {s t : ObTildeOneFiber CC X} (hcod : s.cod = t.cod)
    (hsec : s.secHom ≫ eqToHom (congrArg ObOneFiber.obj hcod) = t.secHom) : s = t := by
  cases s with
  | mk sc ss _ =>
    cases t with
    | mk tc ts _ =>
      dsimp only at hcod hsec
      subst hcod
      simp only [eqToHom_refl, Category.comp_id] at hsec
      subst hsec
      rfl

/-- Characterization of equality in `ObTildeOneFiber CC X`. -/
theorem ext_iff {X : CC} {s t : ObTildeOneFiber CC X} :
    s = t ↔
      ∃ hcod : s.cod = t.cod,
        s.secHom ≫ eqToHom (congrArg ObOneFiber.obj hcod) = t.secHom :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, by simp⟩, fun ⟨hcod, hsec⟩ ↦ ext hcod hsec⟩

end C0System

section CSystem

variable {CC : Type u} [Category.{v} CC] [CSystemCat CC]

/-- Equality between `pullbackObj s.cod.pos (ftHom (f ≫ s.secHom))` and
`(ObOneFiber.pullback f s.cod).obj`. -/
lemma pullbackObj_ftHom_comp_secHom {X Y : CC} (f : X ⟶ Y) (s : ObTildeOneFiber CC Y) :
    C0SystemCat.pullbackObj s.cod.pos (C0SystemCat.ftHom (f ≫ s.secHom)) =
      (ObOneFiber.pullback f s.cod).obj :=
  C0SystemCat.pullbackObj_eq_of_eq s.cod.pos (by
    rw [C0SystemCat.ftHom_def, Category.assoc, s.secHom_comp_proj])

private lemma sHom_eqToHom_comp {U X Y : CC} (hU : 0 < C0SystemCat.len U)
    (h : X = Y) (f : Y ⟶ U) :
    CSystemCat.sHom hU (eqToHom h ≫ f) =
      eqToHom h ≫ CSystemCat.sHom hU f ≫
        eqToHom (C0SystemCat.pullbackObj_congr hU hU rfl h.symm (by
          simp [C0SystemCat.ftHom_def])) := by
  subst h
  have h1 : eqToHom (rfl : X = X) ≫ f = f := by simp
  rw [CSystemCat.sHom_eq_of_eq hU h1]
  simp

/-- Voevodsky's pullback operation `f^*(s, 1)` on `ObTildeOneFiber`, defined from
`CSystemCat.sHom s.cod.pos (f ≫ s.secHom)` and canonical object-equality transports. -/
@[expose]
def pullback {X Y : CC} (f : X ⟶ Y) (s : ObTildeOneFiber CC Y) : ObTildeOneFiber CC X where
  cod := ObOneFiber.pullback f s.cod
  secHom :=
    CSystemCat.sHom s.cod.pos (f ≫ s.secHom) ≫ eqToHom (pullbackObj_ftHom_comp_secHom f s)
  secHom_comp_proj := by
    let hpb := pullbackObj_ftHom_comp_secHom f s
    calc
      (CSystemCat.sHom s.cod.pos (f ≫ s.secHom) ≫ eqToHom hpb) ≫
          C0SystemCat.proj (ObOneFiber.pullback f s.cod).obj
        = CSystemCat.sHom s.cod.pos (f ≫ s.secHom) ≫
            eqToHom hpb ≫ C0SystemCat.proj (ObOneFiber.pullback f s.cod).obj :=
          Category.assoc _ _ _
      _ = CSystemCat.sHom s.cod.pos (f ≫ s.secHom) ≫
            C0SystemCat.proj
              (C0SystemCat.pullbackObj s.cod.pos (C0SystemCat.ftHom (f ≫ s.secHom))) ≫
            eqToHom (congrArg C0SystemCat.ft hpb) := by
          rw [C0SystemCat.eqToHom_comp_proj hpb]
      _ = (CSystemCat.sHom s.cod.pos (f ≫ s.secHom) ≫
            C0SystemCat.proj
              (C0SystemCat.pullbackObj s.cod.pos (C0SystemCat.ftHom (f ≫ s.secHom))) ≫
            eqToHom
              (C0SystemCat.ft_pullbackObj s.cod.pos (C0SystemCat.ftHom (f ≫ s.secHom)))) ≫
            eqToHom (ObOneFiber.pullback f s.cod).ftEq.symm := by
          rw [← eqToHom_trans
            (C0SystemCat.ft_pullbackObj s.cod.pos (C0SystemCat.ftHom (f ≫ s.secHom)))
            (ObOneFiber.pullback f s.cod).ftEq.symm]
          simp only [Category.assoc]
      _ = eqToHom (ObOneFiber.pullback f s.cod).ftEq.symm := by
          rw [CSystemCat.sHom_comp_proj, Category.id_comp]

/-- The codomain of `ObTildeOneFiber.pullback f s` is `ObOneFiber.pullback f s.cod`. -/
@[simp]
lemma pullback_cod {X Y : CC} (f : X ⟶ Y) (s : ObTildeOneFiber CC Y) :
    (pullback f s).cod = ObOneFiber.pullback f s.cod :=
  rfl

/-- Explicit description of `(ObTildeOneFiber.pullback f s).secHom`. -/
lemma pullback_secHom {X Y : CC} (f : X ⟶ Y) (s : ObTildeOneFiber CC Y) :
    (pullback f s).secHom =
      CSystemCat.sHom s.cod.pos (f ≫ s.secHom) ≫
        eqToHom ((pullbackObj_ftHom_comp_secHom f s).trans
          (congrArg ObOneFiber.obj (pullback_cod f s).symm)) :=
  rfl

/-- Composing `(ObTildeOneFiber.pullback f s).secHom` with the canonical `qHom` morphism recovers
`f ≫ s.secHom`. -/
@[reassoc (attr := simp)]
theorem pullback_secHom_comp_qHom {X Y : CC} (f : X ⟶ Y) (s : ObTildeOneFiber CC Y) :
    (pullback f s).secHom ≫
      C0SystemCat.qHom s.cod.pos (f ≫ eqToHom s.cod.ftEq.symm) = f ≫ s.secHom := by
  have hft : C0SystemCat.ftHom (f ≫ s.secHom) = f ≫ eqToHom s.cod.ftEq.symm := by
    rw [C0SystemCat.ftHom_def, Category.assoc, s.secHom_comp_proj]
  have hq :
      eqToHom (pullbackObj_ftHom_comp_secHom f s) ≫
          C0SystemCat.qHom s.cod.pos (f ≫ eqToHom s.cod.ftEq.symm) =
        C0SystemCat.qHom s.cod.pos (C0SystemCat.ftHom (f ≫ s.secHom)) :=
    (C0SystemCat.qHom_eq_of_eq s.cod.pos hft).symm
  calc
    (pullback f s).secHom ≫ C0SystemCat.qHom s.cod.pos (f ≫ eqToHom s.cod.ftEq.symm)
      = CSystemCat.sHom s.cod.pos (f ≫ s.secHom) ≫
          eqToHom (pullbackObj_ftHom_comp_secHom f s) ≫
          C0SystemCat.qHom s.cod.pos (f ≫ eqToHom s.cod.ftEq.symm) :=
        Category.assoc _ _ _
    _ = CSystemCat.sHom s.cod.pos (f ≫ s.secHom) ≫
          C0SystemCat.qHom s.cod.pos (C0SystemCat.ftHom (f ≫ s.secHom)) := by
        rw [hq]
    _ = f ≫ s.secHom := CSystemCat.sHom_comp_qHom s.cod.pos (f ≫ s.secHom)

/-- Pulling back `s : ObTildeOneFiber CC X` along `𝟙 X` returns `s`. -/
@[simp]
theorem pullback_id {X : CC} (s : ObTildeOneFiber CC X) : pullback (𝟙 X) s = s := by
  refine ObTildeOneFiber.ext (ObOneFiber.pullback_id s.cod) ?_
  have hs' :
      (eqToHom s.cod.ftEq ≫ s.secHom) ≫ C0SystemCat.proj s.cod.obj =
        𝟙 (C0SystemCat.ft s.cod.obj) := by
    rw [Category.assoc, s.secHom_comp_proj, eqToHom_trans, eqToHom_refl]
  have hsec := CSystemCat.sHom_section_eq s.cod.pos hs'
  rw [sHom_eqToHom_comp s.cod.pos s.cod.ftEq s.secHom, Category.assoc] at hsec
  have hsec' := congrArg (eqToHom s.cod.ftEq.symm ≫ ·) hsec
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hsec'
  have hcongr :
      C0SystemCat.pullbackObj s.cod.pos (C0SystemCat.ftHom s.secHom) =
        C0SystemCat.pullbackObj s.cod.pos (C0SystemCat.ftHom (eqToHom s.cod.ftEq ≫ s.secHom)) :=
    C0SystemCat.pullbackObj_congr s.cod.pos s.cod.pos rfl s.cod.ftEq.symm (by
      simp [C0SystemCat.ftHom_def])
  have hsec'' := congrArg (· ≫ eqToHom hcongr.symm) hsec'
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hsec''
  have hid_hom := CSystemCat.sHom_eq_of_eq s.cod.pos (Category.id_comp s.secHom)
  rw [pullback_secHom, hid_hom, hsec'']
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Pulling back `s : ObTildeOneFiber CC Z` along a composite `f ≫ g` equals iterated pullback. -/
@[simp]
theorem pullback_comp {X Y Z : CC} (f : X ⟶ Y) (g : Y ⟶ Z) (s : ObTildeOneFiber CC Z) :
    pullback (f ≫ g) s = pullback f (pullback g s) := by
  refine ObTildeOneFiber.ext (ObOneFiber.pullback_comp f g s.cod) ?_
  let t := pullback g s
  let g' : C0SystemCat.ft t.cod.obj ⟶ C0SystemCat.ft s.cod.obj :=
    eqToHom t.cod.ftEq ≫ g ≫ eqToHom s.cod.ftEq.symm
  have hg' :
      (g ≫ eqToHom s.cod.ftEq.symm) ≫ eqToHom (congrArg C0SystemCat.ft (rfl : s.cod.obj = _)) =
        eqToHom t.cod.ftEq.symm ≫ g' := by
    simp [g']
  have ht0 :
      C0SystemCat.pullbackObj s.cod.pos (g ≫ eqToHom s.cod.ftEq.symm) =
        C0SystemCat.pullbackObj s.cod.pos g' :=
    C0SystemCat.pullbackObj_congr s.cod.pos s.cod.pos rfl t.cod.ftEq.symm hg'
  have ht : t.cod.obj = C0SystemCat.pullbackObj s.cod.pos g' :=
    (congrArg ObOneFiber.obj (pullback_cod g s)).trans
      ((ObOneFiber.pullback_obj g s.cod).trans ht0)
  have hq :
      eqToHom ht ≫ C0SystemCat.qHom s.cod.pos g' =
        C0SystemCat.qHom s.cod.pos (g ≫ eqToHom s.cod.ftEq.symm) := by
    have hq' := C0SystemCat.qHom_congr s.cod.pos s.cod.pos rfl t.cod.ftEq.symm hg'
    have hq'' :
        C0SystemCat.qHom s.cod.pos (g ≫ eqToHom s.cod.ftEq.symm) =
          eqToHom ht0 ≫ C0SystemCat.qHom s.cod.pos g' := by
      simpa only [eqToHom_refl, Category.comp_id] using hq'
    exact hq''.symm
  have hsec : (f ≫ t.secHom) ≫ eqToHom ht ≫ C0SystemCat.qHom s.cod.pos g' = (f ≫ g) ≫ s.secHom :=
    calc
      (f ≫ t.secHom) ≫ eqToHom ht ≫ C0SystemCat.qHom s.cod.pos g'
        = f ≫ t.secHom ≫ eqToHom ht ≫ C0SystemCat.qHom s.cod.pos g' := Category.assoc _ _ _
      _ = f ≫ t.secHom ≫ C0SystemCat.qHom s.cod.pos (g ≫ eqToHom s.cod.ftEq.symm) := by
          rw [hq]
      _ = f ≫ g ≫ s.secHom := by
          rw [pullback_secHom_comp_qHom]
      _ = (f ≫ g) ≫ s.secHom := (Category.assoc f g s.secHom).symm
  have hs := CSystemCat.sHom_eq_of_pullbackObj s.cod.pos t.cod.pos g' ht (f ≫ t.secHom)
  rw [CSystemCat.sHom_eq_of_eq s.cod.pos hsec, Category.assoc, eqToHom_trans] at hs
  rw [pullback_secHom, pullback_secHom, hs]
  simp only [Category.assoc, eqToHom_trans]

end CSystem

end ObTildeOneFiber

end ObTildeOneFiber

section Presheaves

section ObOnePresheaf

/-- Voevodsky's presheaf `Ob₁ : CCᵒᵖ ⥤ Type w` of length-one extensions over objects of `CC`. -/
@[expose, implicit_reducible]
noncomputable def obOnePresheaf (CC : Type u) [Category.{v} CC] [C0SystemCat CC]
    [∀ X : CC, Small.{w} (ObOneFiber CC X)] : CCᵒᵖ ⥤ Type w where
  obj X := Shrink.{w} (ObOneFiber CC X.unop)
  map {X Y} f := ↾(equivShrink.{w} (ObOneFiber CC Y.unop) ∘
    ObOneFiber.pullback f.unop ∘ (equivShrink.{w} (ObOneFiber CC X.unop)).symm)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    simp
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    simp

section API

variable {CC : Type u} [Category.{v} CC] [C0SystemCat CC]
  [∀ X : CC, Small.{w} (ObOneFiber CC X)]

/-- Equivalence between `(obOnePresheaf.{w} CC).obj X` and the fiber `ObOneFiber CC X.unop`. -/
@[expose]
noncomputable def obOnePresheafObjEquiv {X : CCᵒᵖ} :
    (obOnePresheaf.{w} CC).obj X ≃ ObOneFiber CC X.unop :=
  (equivShrink.{w} (ObOneFiber CC X.unop)).symm

/-- Evaluation of `obOnePresheaf` on an object `X : CCᵒᵖ`. -/
@[simp]
lemma obOnePresheaf_obj (X : CCᵒᵖ) :
    (obOnePresheaf.{w} CC).obj X = Shrink.{w} (ObOneFiber CC X.unop) :=
  rfl

/-- Evaluation of `(obOnePresheaf.{w} CC).map f` as a morphism in `Type w`. -/
@[simp]
lemma obOnePresheaf_map {X Y : CCᵒᵖ} (f : X ⟶ Y) :
    (obOnePresheaf.{w} CC).map f =
      ↾(obOnePresheafObjEquiv.symm ∘ ObOneFiber.pullback f.unop ∘ obOnePresheafObjEquiv) :=
  rfl

/-- Evaluation of `(obOnePresheaf.{w} CC).map f` on an element `x`. -/
lemma obOnePresheaf_map_apply {X Y : CCᵒᵖ} (f : X ⟶ Y) (x : (obOnePresheaf.{w} CC).obj X) :
    (obOnePresheaf.{w} CC).map f x =
      obOnePresheafObjEquiv.symm (ObOneFiber.pullback f.unop (obOnePresheafObjEquiv x)) :=
  rfl

/-- Transport of `(obOnePresheaf.{w} CC).map f x` along `obOnePresheafObjEquiv`. -/
lemma obOnePresheafObjEquiv_map {X Y : CCᵒᵖ} (f : X ⟶ Y) (x : (obOnePresheaf.{w} CC).obj X) :
    obOnePresheafObjEquiv ((obOnePresheaf.{w} CC).map f x) =
      ObOneFiber.pullback f.unop (obOnePresheafObjEquiv x) := by
  simp

/-- Action of `(obOnePresheaf.{w} CC).map f` on `obOnePresheafObjEquiv.symm a`. -/
lemma obOnePresheaf_map_symm {X Y : CCᵒᵖ} (f : X ⟶ Y) (a : ObOneFiber CC X.unop) :
    (obOnePresheaf.{w} CC).map f (obOnePresheafObjEquiv.symm a) =
      obOnePresheafObjEquiv.symm (ObOneFiber.pullback f.unop a) := by
  simp

end API

end ObOnePresheaf

section ObTildeOnePresheaf

/-- Voevodsky's presheaf `Ob̃₁ : CCᵒᵖ ⥤ Type w` of sections of length-one extensions over objects
of a C-system `CC`. -/
@[expose, implicit_reducible]
noncomputable def obTildeOnePresheaf (CC : Type u) [Category.{v} CC] [CSystemCat CC]
    [∀ X : CC, Small.{w} (ObTildeOneFiber CC X)] : CCᵒᵖ ⥤ Type w where
  obj X := Shrink.{w} (ObTildeOneFiber CC X.unop)
  map {X Y} f := ↾(equivShrink.{w} (ObTildeOneFiber CC Y.unop) ∘
    ObTildeOneFiber.pullback f.unop ∘ (equivShrink.{w} (ObTildeOneFiber CC X.unop)).symm)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    simp
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    simp

section API

variable {CC : Type u} [Category.{v} CC] [CSystemCat CC]
  [∀ X : CC, Small.{w} (ObTildeOneFiber CC X)]

/-- Equivalence between `(obTildeOnePresheaf.{w} CC).obj X` and the fiber
`ObTildeOneFiber CC X.unop`. -/
@[expose]
noncomputable def obTildeOnePresheafObjEquiv {X : CCᵒᵖ} :
    (obTildeOnePresheaf.{w} CC).obj X ≃ ObTildeOneFiber CC X.unop :=
  (equivShrink.{w} (ObTildeOneFiber CC X.unop)).symm

/-- Evaluation of `obTildeOnePresheaf` on an object `X : CCᵒᵖ`. -/
@[simp]
lemma obTildeOnePresheaf_obj (X : CCᵒᵖ) :
    (obTildeOnePresheaf.{w} CC).obj X = Shrink.{w} (ObTildeOneFiber CC X.unop) :=
  rfl

/-- Evaluation of `(obTildeOnePresheaf.{w} CC).map f` as a morphism in `Type w`. -/
@[simp]
lemma obTildeOnePresheaf_map {X Y : CCᵒᵖ} (f : X ⟶ Y) :
    (obTildeOnePresheaf.{w} CC).map f =
      ↾(obTildeOnePresheafObjEquiv.symm ∘
        ObTildeOneFiber.pullback f.unop ∘ obTildeOnePresheafObjEquiv) :=
  rfl

/-- Evaluation of `(obTildeOnePresheaf.{w} CC).map f` on an element `x`. -/
lemma obTildeOnePresheaf_map_apply {X Y : CCᵒᵖ} (f : X ⟶ Y)
    (x : (obTildeOnePresheaf.{w} CC).obj X) :
    (obTildeOnePresheaf.{w} CC).map f x =
      obTildeOnePresheafObjEquiv.symm
        (ObTildeOneFiber.pullback f.unop (obTildeOnePresheafObjEquiv x)) :=
  rfl

/-- Transport of `(obTildeOnePresheaf.{w} CC).map f x` along `obTildeOnePresheafObjEquiv`. -/
lemma obTildeOnePresheafObjEquiv_map {X Y : CCᵒᵖ} (f : X ⟶ Y)
    (x : (obTildeOnePresheaf.{w} CC).obj X) :
    obTildeOnePresheafObjEquiv ((obTildeOnePresheaf.{w} CC).map f x) =
      ObTildeOneFiber.pullback f.unop (obTildeOnePresheafObjEquiv x) := by
  simp

/-- Action of `(obTildeOnePresheaf.{w} CC).map f` on `obTildeOnePresheafObjEquiv.symm s`. -/
lemma obTildeOnePresheaf_map_symm {X Y : CCᵒᵖ} (f : X ⟶ Y) (s : ObTildeOneFiber CC X.unop) :
    (obTildeOnePresheaf.{w} CC).map f (obTildeOnePresheafObjEquiv.symm s) =
      obTildeOnePresheafObjEquiv.symm (ObTildeOneFiber.pullback f.unop s) := by
  simp

end API

end ObTildeOnePresheaf

section Boundary

/-- Voevodsky's natural transformation `∂ : Ob̃₁ ⟶ Ob₁` sending a section in `Ob̃₁(X)` to its
codomain in `Ob₁(X)`. -/
@[expose]
noncomputable def boundaryNatTrans (CC : Type u) [Category.{v} CC] [CSystemCat CC]
    [∀ X : CC, Small.{w} (ObOneFiber CC X)] [∀ X : CC, Small.{w} (ObTildeOneFiber CC X)] :
    obTildeOnePresheaf.{w} CC ⟶ obOnePresheaf.{w} CC where
  app X := ↾(obOnePresheafObjEquiv.symm ∘ ObTildeOneFiber.cod ∘ obTildeOnePresheafObjEquiv)
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro x
    simp

section API

variable {CC : Type u} [Category.{v} CC] [CSystemCat CC]
  [∀ X : CC, Small.{w} (ObOneFiber CC X)] [∀ X : CC, Small.{w} (ObTildeOneFiber CC X)]

/-- Evaluation of `(boundaryNatTrans.{w} CC).app X` as a morphism in `Type w`. -/
@[simp]
lemma boundaryNatTrans_app (X : CCᵒᵖ) :
    (boundaryNatTrans.{w} CC).app X =
      ↾(obOnePresheafObjEquiv.symm ∘ ObTildeOneFiber.cod ∘ obTildeOnePresheafObjEquiv) :=
  rfl

/-- Evaluation of `(boundaryNatTrans.{w} CC).app X` on an element `x`. -/
lemma boundaryNatTrans_app_apply (X : CCᵒᵖ) (x : (obTildeOnePresheaf.{w} CC).obj X) :
    (boundaryNatTrans.{w} CC).app X x =
      obOnePresheafObjEquiv.symm (obTildeOnePresheafObjEquiv x).cod :=
  rfl

/-- Transport of `(boundaryNatTrans.{w} CC).app X x` along `obOnePresheafObjEquiv`. -/
lemma obOnePresheafObjEquiv_boundaryNatTrans_app (X : CCᵒᵖ)
    (x : (obTildeOnePresheaf.{w} CC).obj X) :
    obOnePresheafObjEquiv ((boundaryNatTrans.{w} CC).app X x) =
      (obTildeOnePresheafObjEquiv x).cod := by
  simp

/-- Action of `(boundaryNatTrans.{w} CC).app X` on `obTildeOnePresheafObjEquiv.symm s`. -/
lemma boundaryNatTrans_app_symm (X : CCᵒᵖ) (s : ObTildeOneFiber CC X.unop) :
    (boundaryNatTrans.{w} CC).app X (obTildeOnePresheafObjEquiv.symm s) =
      obOnePresheafObjEquiv.symm s.cod := by
  simp

end API

end Boundary

end Presheaves

section SmallInstances

/-- Under `UnivLE.{u, w}`, every fiber `ObOneFiber CC X` is automatically `w`-small. -/
theorem small_obOneFiber_of_univLE (CC : Type u) [Category.{v} CC] [C0SystemCat CC]
    [UnivLE.{u, w}] (X : CC) : Small.{w} (ObOneFiber CC X) :=
  inferInstance

/-- Under `UnivLE.{u, w}` and `UnivLE.{v, w}`, every fiber `ObTildeOneFiber CC X` is
automatically `w`-small. -/
theorem small_obTildeOneFiber_of_univLE (CC : Type u) [Category.{v} CC] [C0SystemCat CC]
    [UnivLE.{u, w}] [UnivLE.{v, w}] (X : CC) : Small.{w} (ObTildeOneFiber CC X) :=
  inferInstance

/-- For a small C0-system `CC : Type w`, every fiber `ObOneFiber CC X` is `w`-small. -/
theorem small_obOneFiber_of_smallCategory (CC : Type w) [SmallCategory CC] [C0SystemCat CC]
    (X : CC) : Small.{w} (ObOneFiber CC X) :=
  inferInstance

/-- For a small C0-system `CC : Type w`, every fiber `ObTildeOneFiber CC X` is `w`-small. -/
theorem small_obTildeOneFiber_of_smallCategory (CC : Type w) [SmallCategory CC] [C0SystemCat CC]
    (X : CC) : Small.{w} (ObTildeOneFiber CC X) :=
  inferInstance

-- For a C-system `CC` satisfying `UnivLE.{u, w}` and `UnivLE.{v, w}`, `boundaryNatTrans.{w} CC`
-- synthesizes automatically without explicit smallness hypotheses.
noncomputable example (CC : Type u) [Category.{v} CC] [CSystemCat CC]
    [UnivLE.{u, w}] [UnivLE.{v, w}] :
    obTildeOnePresheaf.{w} CC ⟶ obOnePresheaf.{w} CC :=
  boundaryNatTrans.{w} CC

-- For a small C-system `CC : Type w`, `boundaryNatTrans.{w} CC` synthesizes automatically.
noncomputable example (CC : Type w) [SmallCategory CC] [CSystemCat CC] :
    obTildeOnePresheaf.{w} CC ⟶ obOnePresheaf.{w} CC :=
  boundaryNatTrans.{w} CC

end SmallInstances

end CSystemCat

end PaperLib.CategoryTheory
