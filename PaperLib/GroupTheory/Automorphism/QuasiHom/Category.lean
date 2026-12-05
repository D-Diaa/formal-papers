module

public import PaperLib.GroupTheory.Automorphism.QuasiHom.Basic
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Abel

/-!
# The Preadditive Category `QAb`, Finite Biproducts, and Block-Diagonal Splitting

Preadditive category `PaperLib.QAb` of abelian groups modulo almost-zero maps, characterization of
zero objects (`IsZero X ↔ Finite X`), explicit finite biproducts, and block/matrix splitting
theorems.

## Main definitions

- `PaperLib.QAb`, `PaperLib.QAb.of`, `PaperLib.QAb.instCategory`, `PaperLib.QAb.instPreadditive`,
  `PaperLib.QAb.instHasZeroObject`, `PaperLib.QAb.binaryBicone`,
  `PaperLib.QAb.isBilimitBinaryBicone`, `PaperLib.QAb.instHasBinaryBiproducts`,
  `PaperLib.QAb.biprodIsoProd`, `PaperLib.QAb.piBicone`, `PaperLib.QAb.isBilimitPiBicone`,
  `PaperLib.QAb.instHasFiniteBiproducts`, `PaperLib.QAb.biproductIsoPi`
- `PaperLib.AddCommGrpCat.toQAb`, `PaperLib.AddCommGrpCat.instAdditiveToQAb`
- `PaperLib.QuasiHom.piProj`, `PaperLib.QuasiHom.piSingle`
- `PaperLib.QuasiEnd.congrIso`, `PaperLib.QuasiEnd.BlockMatrixRing`,
  `PaperLib.QuasiEnd.prodMatrixRingEquiv`, `PaperLib.QuasiEnd.prodRingEquivOfSubsingleton`,
  `PaperLib.QuasiEnd.piRingEquivOfSubsingleton`, `PaperLib.QuasiEnd.matrixRingEquiv`,
  `PaperLib.QuasiEnd.prodRingEquivIntZModTwo`

## Main results

- `PaperLib.QAb.isZero_iff_finite`, `PaperLib.AddCommGrpCat.isZero_toQAb_iff`
- `PaperLib.QuasiHom.comp_sum`, `PaperLib.QuasiHom.sum_comp`,
  `PaperLib.QuasiHom.sum_piSingle_comp_piProj`, `PaperLib.QuasiHom.piProj_comp_sum_piSingle`,
  `PaperLib.QuasiHom.sum_comp_piProj_comp_piSingle`
- `PaperLib.QuasiEnd.prodMatrixRingEquiv_symm_mk`, `PaperLib.QuasiEnd.pi_comp_decomp`,
  `PaperLib.QuasiEnd.pi_entry_mul`
- `PaperLib.QAb.exists_nontrivial_non_isZero_and_isZero`,
  `PaperLib.QuasiEnd.nontrivial_prod_int_zmod_two`, `PaperLib.QuasiHom.not_subsingleton_int_int`,
  `PaperLib.QuasiEnd.exists_noncomm_int_prod_int`

-
  (`\label{sec:gt-quasihom-category}`):
  - `\label{thm:gt-quasihom-category-splitting}`(a)--(d): `PaperLib.QAb`,
    `PaperLib.AddCommGrpCat.toQAb`, `PaperLib.QAb.isZero_iff_finite`,
    `PaperLib.QAb.instHasZeroObject`, `PaperLib.QAb.binaryBicone`, `PaperLib.QAb.biprodIsoProd`,
    `PaperLib.QAb.piBicone`, `PaperLib.QAb.biproductIsoPi`, `PaperLib.QuasiEnd.BlockMatrixRing`,
    `PaperLib.QuasiEnd.prodMatrixRingEquiv`, `PaperLib.QuasiEnd.prodRingEquivOfSubsingleton`,
    `PaperLib.QuasiEnd.piRingEquivOfSubsingleton`, `PaperLib.QuasiEnd.congrIso`
  - `\label{cor:gt-quasihom-category-matrix-powers}`: `PaperLib.QuasiEnd.matrixRingEquiv`

## References

- S. Mac Lane, *Categories for the Working Mathematician*, Springer-Verlag, New York, 1971,
  `doi:10.1007/978-1-4612-9839-7`.
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, `ISBN:048680903X`.
- D. M. Arnold, *Finite Rank Torsion Free Abelian Groups and Rings*, Springer-Verlag, Berlin,
  1982, `doi:10.1007/bfb0094245`.
- L. Fuchs, *Infinite Abelian Groups*, Academic Press, New York, 1970.
-/

public section

namespace PaperLib

open CategoryTheory CategoryTheory.Limits

universe u

/-- Bundled objects of `QAb`, the category of additive commutative groups modulo almost-zero
maps. -/
structure QAb : Type (u + 1) where
  /-- The underlying additive commutative group type. -/
  carrier : Type u
  /-- The additive commutative group structure on `carrier`. -/
  [str : AddCommGroup carrier]

namespace QAb
/-- Coercion from an object of `QAb` to its underlying carrier type. -/
instance instCoeSort : CoeSort QAb.{u} (Type u) := ⟨QAb.carrier⟩

/-- Additive commutative group structure carried by each object of `QAb`. -/
instance instAddCommGroup (X : QAb.{u}) : AddCommGroup X := X.str

/-- Construct a bundled object of `QAb` from an additive commutative group. -/
abbrev of (A : Type u) [AddCommGroup A] : QAb.{u} := ⟨A⟩

/-- Definitional equality between the carrier of `QAb.of A` and `A`. -/
theorem coe_of (A : Type u) [AddCommGroup A] : (QAb.of A : Type u) = A := rfl

/-- Default inhabited object of `QAb` given by `QAb.of PUnit`. -/
instance instInhabited : Inhabited QAb.{u} := ⟨QAb.of PUnit⟩

/-- Category structure on `QAb` with morphisms `QuasiHom X Y`. -/
instance instCategory : Category.{u, u + 1} QAb.{u} where
  Hom X Y := QuasiHom X Y
  id X := QuasiHom.id X
  comp f g := QuasiHom.comp g f
  id_comp f := QuasiHom.comp_id f
  comp_id f := QuasiHom.id_comp f
  assoc f g h := (QuasiHom.comp_assoc h g f).symm

/-- Definitional characterization of identity morphisms in `QAb`. -/
theorem id_def (X : QAb.{u}) : (𝟙 X : X ⟶ X) = QuasiHom.id X := rfl

/-- Definitional characterization of composition in `QAb`. -/
theorem comp_def {X Y Z : QAb.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = QuasiHom.comp g f := rfl

/-- Preadditive structure on `QAb` from the quotient abelian group structure on `QuasiHom`. -/
instance instPreadditive : Preadditive QAb.{u} where
  homGroup _ _ := QuasiHom.instAddCommGroup
  add_comp _ _ _ f₁ f₂ g := QuasiHom.comp_add g f₁ f₂
  comp_add _ _ _ f g₁ g₂ := QuasiHom.add_comp g₁ g₂ f

/-- Every finite group is a zero object in `QAb`. -/
theorem isZero_of_finite (X : QAb.{u}) [Finite X] : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr <| @Subsingleton.elim _ QuasiHom.subsingleton_of_finite_dom (𝟙 X) 0

/-- Every zero object in `QAb` has a finite underlying group. -/
theorem finite_of_isZero {X : QAb.{u}} (hX : IsZero X) : Finite X := by
  have hid : QuasiHom.mk (AlmostHom.id X) = 0 := by
    rw [← QuasiHom.id_def, ← id_def]; exact (IsZero.iff_id_eq_zero X).mp hX
  rw [QuasiHom.mk_eq_zero_iff, AlmostZero.mem_iff, AlmostHom.coe_id, Set.range_id] at hid
  exact Set.finite_univ_iff.mp hid

/-- An object of `QAb` is a zero object if and only if its underlying group is finite. -/
theorem isZero_iff_finite {X : QAb.{u}} : IsZero X ↔ Finite X :=
  ⟨finite_of_isZero, fun _ ↦ isZero_of_finite X⟩

/-- `QAb` admits a zero object, realized by any finite group such as `PUnit`. -/
instance instHasZeroObject : HasZeroObject QAb.{u} := ⟨⟨QAb.of PUnit, isZero_of_finite _⟩⟩

/-- The explicit binary bicone on `QAb.of (X × Y)` in `QAb`. -/
@[expose, simps]
def binaryBicone (X Y : QAb.{u}) : BinaryBicone X Y where
  pt := QAb.of (X × Y)
  fst := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst X Y)
  snd := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd X Y)
  inl := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl X Y)
  inr := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr X Y)
  inl_fst := by
    rw [comp_def, ← AddMonoidHom.toQuasiHom_comp, _root_.AddMonoidHom.fst_comp_inl]; rfl
  inl_snd := by
    rw [comp_def, ← AddMonoidHom.toQuasiHom_comp, _root_.AddMonoidHom.snd_comp_inl, map_zero]
  inr_fst := by
    rw [comp_def, ← AddMonoidHom.toQuasiHom_comp, _root_.AddMonoidHom.fst_comp_inr, map_zero]
  inr_snd := by
    rw [comp_def, ← AddMonoidHom.toQuasiHom_comp, _root_.AddMonoidHom.snd_comp_inr]; rfl

/-- Total-identity relation `fst ≫ inl + snd ≫ inr = 𝟙 (X × Y)` for `QAb.binaryBicone`. -/
theorem binaryBicone_total (X Y : QAb.{u}) :
    (binaryBicone X Y).fst ≫ (binaryBicone X Y).inl +
      (binaryBicone X Y).snd ≫ (binaryBicone X Y).inr = 𝟙 (binaryBicone X Y).pt := by
  have hq := congrArg AddMonoidHom.toQuasiHom (show (_root_.AddMonoidHom.inl X Y).comp
    (_root_.AddMonoidHom.fst X Y) + (_root_.AddMonoidHom.inr X Y).comp
      (_root_.AddMonoidHom.snd X Y) =
    _root_.AddMonoidHom.id (X × Y) from by ext ⟨x, y⟩ <;> simp)
  simp only [map_add, AddMonoidHom.toQuasiHom_comp, AddMonoidHom.toQuasiHom_id] at hq; exact hq

/-- Proof that `QAb.binaryBicone X Y` is a bilimit bicone in `QAb`. -/
noncomputable def isBilimitBinaryBicone (X Y : QAb.{u}) : (binaryBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal (binaryBicone X Y) (binaryBicone_total X Y)

/-- Binary biproducts exist in `QAb`, realized by direct products `QAb.of (X × Y)`. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts QAb.{u} where
  has_binary_biproduct X Y :=
    hasBinaryBiproduct_of_total (binaryBicone X Y) (binaryBicone_total X Y)

/-- Canonical isomorphism `(X ⊞ Y : QAb) ≅ QAb.of (X × Y)` in `QAb`. -/
noncomputable def biprodIsoProd (X Y : QAb.{u}) : (X ⊞ Y : QAb.{u}) ≅ QAb.of (X × Y) :=
  (biprod.uniqueUpToIso X Y (isBilimitBinaryBicone X Y)).symm

@[reassoc (attr := simp)] theorem biprodIsoProd_inv_fst (X Y : QAb.{u}) :
    (biprodIsoProd X Y).inv ≫ biprod.fst =
      AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst X Y) := biprod.lift_fst _ _

@[reassoc (attr := simp)] theorem biprodIsoProd_inv_snd (X Y : QAb.{u}) :
    (biprodIsoProd X Y).inv ≫ biprod.snd =
      AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd X Y) := biprod.lift_snd _ _

@[reassoc (attr := simp)] theorem inl_biprodIsoProd_hom (X Y : QAb.{u}) :
    biprod.inl ≫ (biprodIsoProd X Y).hom =
      AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl X Y) := biprod.inl_desc _ _

@[reassoc (attr := simp)] theorem inr_biprodIsoProd_hom (X Y : QAb.{u}) :
    biprod.inr ≫ (biprodIsoProd X Y).hom =
      AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr X Y) := biprod.inr_desc _ _

@[reassoc (attr := simp)] theorem biprodIsoProd_hom_fst (X Y : QAb.{u}) :
    (biprodIsoProd X Y).hom ≫ AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst X Y) =
      biprod.fst := by
  rw [← biprodIsoProd_inv_fst, Iso.hom_inv_id_assoc]

@[reassoc (attr := simp)] theorem biprodIsoProd_hom_snd (X Y : QAb.{u}) :
    (biprodIsoProd X Y).hom ≫ AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd X Y) =
      biprod.snd := by
  rw [← biprodIsoProd_inv_snd, Iso.hom_inv_id_assoc]
end QAb

namespace AddCommGrpCat
/-- The canonical additive functor `AddCommGrpCat ⥤ QAb`. -/
@[expose]
def toQAb : _root_.AddCommGrpCat.{u} ⥤ QAb.{u} where
  obj X := QAb.of X
  map f := AddMonoidHom.toQuasiHom f.hom
  map_id X := by simp only [_root_.AddCommGrpCat.hom_id, AddMonoidHom.toQuasiHom_id]; rfl
  map_comp f g := by simp only [_root_.AddCommGrpCat.hom_comp, AddMonoidHom.toQuasiHom_comp]; rfl

@[simp] theorem toQAb_obj (X : _root_.AddCommGrpCat.{u}) : toQAb.obj X = QAb.of X := rfl

@[simp] theorem toQAb_map {X Y : _root_.AddCommGrpCat.{u}} (f : X ⟶ Y) :
    toQAb.map f = AddMonoidHom.toQuasiHom f.hom := rfl

/-- `AddCommGrpCat.toQAb` preserves addition on morphisms and is therefore an additive functor. -/
instance instAdditiveToQAb : (toQAb.{u}).Additive where
  map_add {_ _ _ _} := by simp only [toQAb_map, _root_.AddCommGrpCat.hom_add, map_add]; rfl

/-- `AddCommGrpCat.toQAb` maps a group to a zero object in `QAb` iff it is finite. -/
theorem isZero_toQAb_iff {X : _root_.AddCommGrpCat.{u}} : IsZero (toQAb.obj X) ↔ Finite X :=
  QAb.isZero_iff_finite
end AddCommGrpCat

namespace QuasiHom
section SumAndPi
/-- Left composition in `QuasiHom` distributes over finite sums. -/
theorem comp_sum {ι A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : QuasiHom B C) (f : ι → QuasiHom A B) (s : Finset ι) :
    comp g (∑ i ∈ s, f i) = ∑ i ∈ s, comp g (f i) := map_sum (comp g) f s

/-- Right composition in `QuasiHom` distributes over finite sums. -/
theorem sum_comp {ι A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : ι → QuasiHom B C) (s : Finset ι) (f : QuasiHom A B) :
    comp (∑ i ∈ s, g i) f = ∑ i ∈ s, comp (g i) f := by
  rw [map_sum]; exact map_sum (_root_.AddMonoidHom.eval f) (fun i ↦ comp (g i)) s

variable {ι : Type*} (F : ι → Type*) [∀ i, AddCommGroup (F i)]
/-- The canonical coordinate projection `(∀ j, F j) → F i` as a quasi-homomorphism. -/
@[expose]
def piProj (i : ι) : QuasiHom (∀ j, F j) (F i) :=
  AddMonoidHom.toQuasiHom (Pi.evalAddMonoidHom F i)

/-- Definitional unfolding of `QuasiHom.piProj`. -/
theorem piProj_def (i : ι) :
    piProj F i = AddMonoidHom.toQuasiHom (Pi.evalAddMonoidHom F i) := rfl

/-- The canonical coordinate inclusion `F i → ∀ j, F j` as a quasi-homomorphism. -/
noncomputable def piSingle (i : ι) : QuasiHom (F i) (∀ j, F j) := by
  classical exact AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.single F i)

/-- Characterization of `QuasiHom.piSingle` when `DecidableEq ι` is available. -/
theorem piSingle_eq [DecidableEq ι] (i : ι) :
    piSingle F i = AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.single F i) := by
  classical dsimp [piSingle]; congr; exact Subsingleton.elim _ _

@[simp] theorem piProj_comp_piSingle_self (i : ι) :
    comp (piProj F i) (piSingle F i) = id (F i) := by
  classical rw [piProj_def, piSingle_eq, ← AddMonoidHom.toQuasiHom_comp,
    show (Pi.evalAddMonoidHom F i).comp (_root_.AddMonoidHom.single F i) =
      _root_.AddMonoidHom.id (F i) from
      _root_.AddMonoidHom.ext fun _ ↦ by simp, AddMonoidHom.toQuasiHom_id]

@[simp] theorem piProj_comp_piSingle_ne {i j : ι} (h : i ≠ j) :
    comp (piProj F i) (piSingle F j) = 0 := by
  classical rw [piProj_def, piSingle_eq, ← AddMonoidHom.toQuasiHom_comp,
    show (Pi.evalAddMonoidHom F i).comp (_root_.AddMonoidHom.single F j) = 0 from
      _root_.AddMonoidHom.ext fun _ ↦ by simp [Pi.single_eq_of_ne h], map_zero]

/-- Partition of the identity on a finite product into projections followed by inclusions. -/
theorem sum_piSingle_comp_piProj [Fintype ι] :
    (∑ i : ι, comp (piSingle F i) (piProj F i)) = id (∀ j, F j) := by
  classical
  have hsum : (∑ i : ι, (_root_.AddMonoidHom.single F i).comp (Pi.evalAddMonoidHom F i)) =
      _root_.AddMonoidHom.id (∀ j, F j) := by ext _ _; simp [Finset.sum_apply]
  simpa only [map_sum, AddMonoidHom.toQuasiHom_comp, AddMonoidHom.toQuasiHom_id,
    ← piProj_def, ← piSingle_eq] using congrArg AddMonoidHom.toQuasiHom hsum

/-- Projecting a sum of injected quasi-homomorphisms recovers the `i`-th term. -/
theorem piProj_comp_sum_piSingle [Fintype ι] {A : Type*} [AddCommGroup A]
    (i : ι) (s : ∀ j, QuasiHom A (F j)) :
    comp (piProj F i) (∑ j : ι, comp (piSingle F j) (s j)) = s i := by
  classical rw [comp_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [← comp_assoc, piProj_comp_piSingle_ne F (Ne.symm hji), zero_comp])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ← comp_assoc, piProj_comp_piSingle_self, id_comp]

/-- Precomposing a sum of projected quasi-homomorphisms with the `i`-th inclusion recovers `t i`. -/
theorem sum_comp_piProj_comp_piSingle [Fintype ι] {B : Type*} [AddCommGroup B]
    (t : ∀ j, QuasiHom (F j) B) (i : ι) :
    comp (∑ j : ι, comp (t j) (piProj F j)) (piSingle F i) = t i := by
  classical rw [sum_comp, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [comp_assoc, piProj_comp_piSingle_ne F hji, comp_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), comp_assoc, piProj_comp_piSingle_self, comp_id]
end SumAndPi
end QuasiHom

namespace QAb
section FiniteBiproducts
variable {J : Type} [Fintype J] (F : J → QAb.{u})
/-- The explicit finite bicone on `QAb.of (∀ j, F j)` in `QAb`. -/
@[expose, simps]
noncomputable def piBicone : Bicone F where
  pt := QAb.of (∀ j, F j)
  π j := QuasiHom.piProj (fun k ↦ (F k : Type u)) j
  ι j := QuasiHom.piSingle (fun k ↦ (F k : Type u)) j
  ι_π j j' := by
    rw [comp_def]; split_ifs with h
    · subst h; exact QuasiHom.piProj_comp_piSingle_self (fun k ↦ (F k : Type u)) j
    · exact QuasiHom.piProj_comp_piSingle_ne (fun k ↦ (F k : Type u)) (Ne.symm h)

/-- Total-identity relation `∑ j, π j ≫ ι j = 𝟙 (∀ j, F j)` for `QAb.piBicone`. -/
theorem piBicone_total : ∑ j : J, (piBicone F).π j ≫ (piBicone F).ι j = 𝟙 (piBicone F).pt :=
  QuasiHom.sum_piSingle_comp_piProj (fun k ↦ (F k : Type u))

/-- Proof that `QAb.piBicone F` is a bilimit bicone in `QAb`. -/
noncomputable def isBilimitPiBicone : (piBicone F).IsBilimit :=
  isBilimitOfTotal (piBicone F) (piBicone_total F)

/-- Finite biproducts exist in `QAb`, realized by finite products `QAb.of (∀ j, F j)`. -/
instance instHasFiniteBiproducts : HasFiniteBiproducts QAb.{u} where
  out _ := { has_biproduct := fun G ↦ hasBiproduct_of_total (piBicone G) (piBicone_total G) }

/-- Canonical isomorphism `(⨁ F : QAb) ≅ QAb.of (∀ j, F j)` in `QAb`. -/
noncomputable def biproductIsoPi : (⨁ F : QAb.{u}) ≅ QAb.of (∀ j, F j) :=
  (biproduct.uniqueUpToIso F (isBilimitPiBicone F)).symm

@[reassoc (attr := simp)] theorem biproductIsoPi_inv_π (j : J) :
    (biproductIsoPi F).inv ≫ biproduct.π F j = QuasiHom.piProj (fun k ↦ (F k : Type u)) j :=
  biproduct.lift_π _ _

@[reassoc (attr := simp)] theorem ι_biproductIsoPi_hom (j : J) :
    biproduct.ι F j ≫ (biproductIsoPi F).hom = QuasiHom.piSingle (fun k ↦ (F k : Type u)) j :=
  biproduct.ι_desc _ _
end FiniteBiproducts
end QAb

namespace QuasiEnd
/-- An isomorphism `e : X ≅ Y` in `QAb` induces `QuasiEnd X ≃+* QuasiEnd Y` via conjugation. -/
@[expose]
def congrIso {X Y : QAb.{u}} (e : X ≅ Y) : QuasiEnd X ≃+* QuasiEnd Y where
  toFun f := e.inv ≫ f ≫ e.hom
  invFun g := e.hom ≫ g ≫ e.inv
  left_inv f := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  right_inv g := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  map_mul' f₁ f₂ := by
    change e.inv ≫ (f₂ ≫ f₁) ≫ e.hom = (e.inv ≫ f₂ ≫ e.hom) ≫ (e.inv ≫ f₁ ≫ e.hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  map_add' f₁ f₂ := by
    rw [show (f₁ + f₂ : QuasiEnd X) = (f₁ + f₂ : X ⟶ X) from rfl,
      Preadditive.add_comp, Preadditive.comp_add]

/-- Definitional unfolding of `QuasiEnd.congrIso`. -/
theorem congrIso_def {X Y : QAb.{u}} (e : X ≅ Y) (f : QuasiEnd X) :
    congrIso e f = e.inv ≫ f ≫ e.hom := rfl

@[simp] theorem congrIso_apply {X Y : QAb.{u}} (e : X ≅ Y) (f : QuasiEnd X) :
    congrIso e f = e.inv ≫ f ≫ e.hom := rfl

@[simp] theorem congrIso_symm {X Y : QAb.{u}} (e : X ≅ Y) :
    (congrIso e).symm = congrIso e.symm := rfl

/-- Inverse evaluation of `QuasiEnd.congrIso`. -/
theorem congrIso_symm_apply {X Y : QAb.{u}} (e : X ≅ Y) (g : QuasiEnd Y) :
    (congrIso e).symm g = e.hom ≫ g ≫ e.inv := rfl

@[simp] theorem congrIso_refl (X : QAb.{u}) :
    congrIso (Iso.refl X) = RingEquiv.refl (QuasiEnd X) := by
  ext f; simp only [congrIso_apply, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id,
    RingEquiv.refl_apply]

@[simp] theorem congrIso_trans {X Y Z : QAb.{u}} (e₁ : X ≅ Y) (e₂ : Y ≅ Z) :
    congrIso (e₁ ≪≫ e₂) = (congrIso e₁).trans (congrIso e₂) := by
  ext f; simp only [congrIso_apply, Iso.trans_inv, Iso.trans_hom, Category.assoc,
    RingEquiv.trans_apply]

/-- Formal `2 × 2` matrix ring over `QuasiEnd A`, `QuasiHom B A`, `QuasiHom A B`, `QuasiEnd B`. -/
@[ext]
structure BlockMatrixRing (A B : Type*) [AddCommGroup A] [AddCommGroup B] where
  /-- Top-left `A → A` entry. -/
  a₁₁ : QuasiEnd A
  /-- Top-right `B → A` entry. -/
  a₁₂ : QuasiHom B A
  /-- Bottom-left `A → B` entry. -/
  a₂₁ : QuasiHom A B
  /-- Bottom-right `B → B` entry. -/
  a₂₂ : QuasiEnd B

namespace BlockMatrixRing
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
/-- Default zero `2 × 2` block matrix. -/
instance instInhabited : Inhabited (BlockMatrixRing A B) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Entrywise additive commutative group structure on `BlockMatrixRing A B`. -/
instance instAddCommGroup : AddCommGroup (BlockMatrixRing A B) where
  zero := ⟨0, 0, 0, 0⟩
  add M N := ⟨M.a₁₁ + N.a₁₁, M.a₁₂ + N.a₁₂, M.a₂₁ + N.a₂₁, M.a₂₂ + N.a₂₂⟩
  neg M := ⟨-M.a₁₁, -M.a₁₂, -M.a₂₁, -M.a₂₂⟩
  sub M N := ⟨M.a₁₁ - N.a₁₁, M.a₁₂ - N.a₁₂, M.a₂₁ - N.a₂₁, M.a₂₂ - N.a₂₂⟩
  nsmul n M := ⟨n • M.a₁₁, n • M.a₁₂, n • M.a₂₁, n • M.a₂₂⟩
  zsmul z M := ⟨z • M.a₁₁, z • M.a₁₂, z • M.a₂₁, z • M.a₂₂⟩
  add_assoc _ _ _ := by ext <;> apply add_assoc
  zero_add _ := by ext <;> apply zero_add
  add_zero _ := by ext <;> apply add_zero
  neg_add_cancel _ := by ext <;> apply neg_add_cancel
  add_comm _ _ := by ext <;> apply add_comm
  sub_eq_add_neg _ _ := by ext <;> apply sub_eq_add_neg
  nsmul_zero _ := by ext <;> apply zero_nsmul
  nsmul_succ _ _ := by ext <;> apply succ_nsmul
  zsmul_zero' _ := by ext <;> apply zero_zsmul
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _

@[simp] theorem zero_a₁₁ : (0 : BlockMatrixRing A B).a₁₁ = 0 := rfl

@[simp] theorem zero_a₁₂ : (0 : BlockMatrixRing A B).a₁₂ = 0 := rfl

@[simp] theorem zero_a₂₁ : (0 : BlockMatrixRing A B).a₂₁ = 0 := rfl

@[simp] theorem zero_a₂₂ : (0 : BlockMatrixRing A B).a₂₂ = 0 := rfl

@[simp] theorem add_a₁₁ (M N : BlockMatrixRing A B) : (M + N).a₁₁ = M.a₁₁ + N.a₁₁ := rfl

@[simp] theorem add_a₁₂ (M N : BlockMatrixRing A B) : (M + N).a₁₂ = M.a₁₂ + N.a₁₂ := rfl

@[simp] theorem add_a₂₁ (M N : BlockMatrixRing A B) : (M + N).a₂₁ = M.a₂₁ + N.a₂₁ := rfl

@[simp] theorem add_a₂₂ (M N : BlockMatrixRing A B) : (M + N).a₂₂ = M.a₂₂ + N.a₂₂ := rfl

@[simp] theorem neg_a₁₁ (M : BlockMatrixRing A B) : (-M).a₁₁ = -M.a₁₁ := rfl

@[simp] theorem neg_a₁₂ (M : BlockMatrixRing A B) : (-M).a₁₂ = -M.a₁₂ := rfl

@[simp] theorem neg_a₂₁ (M : BlockMatrixRing A B) : (-M).a₂₁ = -M.a₂₁ := rfl

@[simp] theorem neg_a₂₂ (M : BlockMatrixRing A B) : (-M).a₂₂ = -M.a₂₂ := rfl

/-- Identity block matrix with diagonal entries `1`. -/
instance instOne : One (BlockMatrixRing A B) := ⟨⟨1, 0, 0, 1⟩⟩

/-- Matrix multiplication on `BlockMatrixRing A B` via `QuasiHom.comp`. -/
instance instMul : Mul (BlockMatrixRing A B) where
  mul M N :=
    { a₁₁ := QuasiHom.comp M.a₁₁ N.a₁₁ + QuasiHom.comp M.a₁₂ N.a₂₁
      a₁₂ := QuasiHom.comp M.a₁₁ N.a₁₂ + QuasiHom.comp M.a₁₂ N.a₂₂
      a₂₁ := QuasiHom.comp M.a₂₁ N.a₁₁ + QuasiHom.comp M.a₂₂ N.a₂₁
      a₂₂ := QuasiHom.comp M.a₂₁ N.a₁₂ + QuasiHom.comp M.a₂₂ N.a₂₂ }

@[simp] theorem one_a₁₁ : (1 : BlockMatrixRing A B).a₁₁ = 1 := rfl

@[simp] theorem one_a₁₂ : (1 : BlockMatrixRing A B).a₁₂ = 0 := rfl

@[simp] theorem one_a₂₁ : (1 : BlockMatrixRing A B).a₂₁ = 0 := rfl

@[simp] theorem one_a₂₂ : (1 : BlockMatrixRing A B).a₂₂ = 1 := rfl

@[simp] theorem mul_a₁₁ (M N : BlockMatrixRing A B) :
    (M * N).a₁₁ = QuasiHom.comp M.a₁₁ N.a₁₁ + QuasiHom.comp M.a₁₂ N.a₂₁ := rfl

@[simp] theorem mul_a₁₂ (M N : BlockMatrixRing A B) :
    (M * N).a₁₂ = QuasiHom.comp M.a₁₁ N.a₁₂ + QuasiHom.comp M.a₁₂ N.a₂₂ := rfl

@[simp] theorem mul_a₂₁ (M N : BlockMatrixRing A B) :
    (M * N).a₂₁ = QuasiHom.comp M.a₂₁ N.a₁₁ + QuasiHom.comp M.a₂₂ N.a₂₁ := rfl

@[simp] theorem mul_a₂₂ (M N : BlockMatrixRing A B) :
    (M * N).a₂₂ = QuasiHom.comp M.a₂₁ N.a₁₂ + QuasiHom.comp M.a₂₂ N.a₂₂ := rfl

/-- Associative unital ring structure on `BlockMatrixRing A B`. -/
instance instRing : Ring (BlockMatrixRing A B) where
  natCast n := ⟨n, 0, 0, n⟩
  intCast z := ⟨z, 0, 0, z⟩
  one_mul _ := by ext <;> simp only [mul_a₁₁, mul_a₁₂, mul_a₂₁, mul_a₂₂, one_a₁₁, one_a₁₂,
    one_a₂₁, one_a₂₂, QuasiEnd.one_def, QuasiHom.id_comp, QuasiHom.zero_comp, add_zero, zero_add]
  mul_one _ := by ext <;> simp [QuasiEnd.one_def]
  mul_assoc _ _ _ := by ext <;> simp only [mul_a₁₁, mul_a₁₂, mul_a₂₁, mul_a₂₂,
    QuasiHom.comp_add, QuasiHom.add_comp, QuasiHom.comp_assoc] <;> abel
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp only [mul_a₁₁, mul_a₁₂, mul_a₂₁, mul_a₂₂,
    add_a₁₁, add_a₁₂, add_a₂₁, add_a₂₂, QuasiHom.comp_add] <;> abel
  right_distrib _ _ _ := by ext <;> simp only [mul_a₁₁, mul_a₁₂, mul_a₂₁, mul_a₂₂,
    add_a₁₁, add_a₁₂, add_a₂₁, add_a₂₂, QuasiHom.add_comp] <;> abel
  natCast_zero := by ext <;> first | rfl | exact Nat.cast_zero
  natCast_succ n := by ext <;> first | exact (add_zero 0).symm | exact Nat.cast_succ n
  intCast_ofNat n := by ext <;> first | rfl | exact Int.cast_natCast n
  intCast_negSucc n := by ext <;> first | exact neg_zero.symm | exact Int.cast_negSucc n
end BlockMatrixRing

section ProdSplitting
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
private lemma prod_id_decomp :
    QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B))
        (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B)) +
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B))
        (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B)) =
      QuasiHom.id (A × B) := by
  have h : (_root_.AddMonoidHom.inl A B).comp (_root_.AddMonoidHom.fst A B) +
      (_root_.AddMonoidHom.inr A B).comp (_root_.AddMonoidHom.snd A B) =
      _root_.AddMonoidHom.id (A × B) := by
    ext ⟨a, b⟩ <;> simp
  simpa only [map_add, AddMonoidHom.toQuasiHom_comp, AddMonoidHom.toQuasiHom_id] using
    congrArg AddMonoidHom.toQuasiHom h

/-- Canonical ring isomorphism `QuasiEnd (A × B) ≃+* BlockMatrixRing A B`. -/
@[expose]
def prodMatrixRingEquiv : QuasiEnd (A × B) ≃+* BlockMatrixRing A B where
  toFun h :=
    let p₁ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B)
    let p₂ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B)
    let i₁ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B)
    let i₂ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B)
    { a₁₁ := QuasiHom.comp p₁ (QuasiHom.comp h i₁), a₁₂ := QuasiHom.comp p₁ (QuasiHom.comp h i₂)
      a₂₁ := QuasiHom.comp p₂ (QuasiHom.comp h i₁), a₂₂ := QuasiHom.comp p₂ (QuasiHom.comp h i₂) }
  invFun M :=
    let p₁ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B)
    let p₂ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B)
    let i₁ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B)
    let i₂ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B)
    QuasiHom.comp i₁ (QuasiHom.comp M.a₁₁ p₁) + QuasiHom.comp i₁ (QuasiHom.comp M.a₁₂ p₂) +
      QuasiHom.comp i₂ (QuasiHom.comp M.a₂₁ p₁) + QuasiHom.comp i₂ (QuasiHom.comp M.a₂₂ p₂)
  left_inv h := by
    let p₁ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B)
    let p₂ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B)
    let i₁ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B)
    let i₂ := AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B)
    calc
      _ = QuasiHom.comp (QuasiHom.comp i₁ p₁ + QuasiHom.comp i₂ p₂)
            (QuasiHom.comp h (QuasiHom.comp i₁ p₁ + QuasiHom.comp i₂ p₂)) := by
        simp only [QuasiHom.comp_add, QuasiHom.add_comp, QuasiHom.comp_assoc]; abel
      _ = h := by rw [prod_id_decomp, QuasiHom.comp_id, QuasiHom.id_comp]
  right_inv _ := by
    ext <;> dsimp
    all_goals
      simp only [QuasiHom.comp_add, QuasiHom.add_comp, QuasiHom.comp_assoc,
        ← AddMonoidHom.toQuasiHom_comp, _root_.AddMonoidHom.fst_comp_inl,
        _root_.AddMonoidHom.fst_comp_inr, _root_.AddMonoidHom.snd_comp_inl,
        _root_.AddMonoidHom.snd_comp_inr, AddMonoidHom.toQuasiHom_id,
        map_zero, QuasiHom.comp_id, add_zero, zero_add]
      simp only [← QuasiHom.comp_assoc, ← AddMonoidHom.toQuasiHom_comp,
        _root_.AddMonoidHom.fst_comp_inl, _root_.AddMonoidHom.fst_comp_inr,
        _root_.AddMonoidHom.snd_comp_inl, _root_.AddMonoidHom.snd_comp_inr,
        AddMonoidHom.toQuasiHom_id, map_zero,
        _root_.AddMonoidHom.zero_apply, QuasiHom.id_comp, add_zero, zero_add]
  map_mul' h₁ h₂ := by
    rw [show h₁ * h₂ = QuasiHom.comp h₁ (QuasiHom.comp (QuasiHom.id (A × B)) h₂) from by
      rw [QuasiEnd.mul_def, QuasiHom.id_comp], ← prod_id_decomp]
    ext <;> simp only [BlockMatrixRing.mul_a₁₁, BlockMatrixRing.mul_a₁₂, BlockMatrixRing.mul_a₂₁,
      BlockMatrixRing.mul_a₂₂, QuasiHom.comp_add, QuasiHom.add_comp, QuasiHom.comp_assoc]
  map_add' _ _ := by
    ext <;> simp only [BlockMatrixRing.add_a₁₁, BlockMatrixRing.add_a₁₂, BlockMatrixRing.add_a₂₁,
      BlockMatrixRing.add_a₂₂, QuasiHom.comp_add, QuasiHom.add_comp]

@[simp] theorem prodMatrixRingEquiv_apply_a₁₁ (h : QuasiEnd (A × B)) :
    (prodMatrixRingEquiv h).a₁₁ =
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B))
        (QuasiHom.comp h (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B))) := rfl

@[simp] theorem prodMatrixRingEquiv_apply_a₁₂ (h : QuasiEnd (A × B)) :
    (prodMatrixRingEquiv h).a₁₂ =
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B))
        (QuasiHom.comp h (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B))) := rfl

@[simp] theorem prodMatrixRingEquiv_apply_a₂₁ (h : QuasiEnd (A × B)) :
    (prodMatrixRingEquiv h).a₂₁ =
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B))
        (QuasiHom.comp h (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B))) := rfl

@[simp] theorem prodMatrixRingEquiv_apply_a₂₂ (h : QuasiEnd (A × B)) :
    (prodMatrixRingEquiv h).a₂₂ =
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B))
        (QuasiHom.comp h (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B))) := rfl

@[simp] theorem prodMatrixRingEquiv_symm_apply (M : BlockMatrixRing A B) :
    prodMatrixRingEquiv.symm M =
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B))
        (QuasiHom.comp M.a₁₁ (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B))) +
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B))
        (QuasiHom.comp M.a₁₂ (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B))) +
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B))
        (QuasiHom.comp M.a₂₁ (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B))) +
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B))
        (QuasiHom.comp M.a₂₂ (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B))) := rfl

/-- Explicit representative `(a, b) ↦ (u a + v b, w a + z b)` for `prodMatrixRingEquiv.symm`. -/
theorem prodMatrixRingEquiv_symm_mk (u : AlmostHom A A) (v : AlmostHom B A)
    (w : AlmostHom A B) (z : AlmostHom B B) :
    prodMatrixRingEquiv.symm ⟨QuasiHom.mk u, QuasiHom.mk v, QuasiHom.mk w, QuasiHom.mk z⟩ =
      QuasiHom.mk
        { toFun := fun p : A × B ↦ (u p.1 + v p.2, w p.1 + z p.2)
          finite_defect' := by
            let p₁ := AddMonoidHom.toAlmostHom (_root_.AddMonoidHom.fst A B)
            let p₂ := AddMonoidHom.toAlmostHom (_root_.AddMonoidHom.snd A B)
            let i₁ := AddMonoidHom.toAlmostHom (_root_.AddMonoidHom.inl A B)
            let i₂ := AddMonoidHom.toAlmostHom (_root_.AddMonoidHom.inr A B)
            let rep := i₁.comp (u.comp p₁) + i₁.comp (v.comp p₂) +
              i₂.comp (w.comp p₁) + i₂.comp (z.comp p₂)
            convert rep.finite_defect; rw [AlmostHom.defectSet_def]; congr 1; funext q
            simp [rep, p₁, p₂, i₁, i₂] } := by
  simp only [prodMatrixRingEquiv_symm_apply, AddMonoidHom.toQuasiHom_apply, QuasiHom.comp_mk,
    ← map_add]
  congr 1; ext ⟨a, b⟩ <;> simp

section
variable (hAB : Subsingleton (QuasiHom A B)) (hBA : Subsingleton (QuasiHom B A))
/-- Block-diagonal ring splitting `QuasiEnd (A × B) ≃+* QuasiEnd A × QuasiEnd B` whenever both
off-diagonal quasi-homomorphism groups `QuasiHom A B` and `QuasiHom B A` are subsingleton. -/
@[expose]
def prodRingEquivOfSubsingleton : QuasiEnd (A × B) ≃+* QuasiEnd A × QuasiEnd B where
  toFun h := ((prodMatrixRingEquiv h).a₁₁, (prodMatrixRingEquiv h).a₂₂)
  invFun p := prodMatrixRingEquiv.symm ⟨p.1, 0, 0, p.2⟩
  left_inv h := by
    have h12 : (prodMatrixRingEquiv h).a₁₂ = 0 := Subsingleton.elim _ 0
    have h21 : (prodMatrixRingEquiv h).a₂₁ = 0 := Subsingleton.elim _ 0
    refine Eq.trans ?_ (prodMatrixRingEquiv.symm_apply_apply h)
    exact congrArg prodMatrixRingEquiv.symm (BlockMatrixRing.ext rfl h12.symm h21.symm rfl)
  right_inv p := Prod.ext
    (congrArg BlockMatrixRing.a₁₁ (prodMatrixRingEquiv.apply_symm_apply ⟨p.1, 0, 0, p.2⟩))
    (congrArg BlockMatrixRing.a₂₂ (prodMatrixRingEquiv.apply_symm_apply ⟨p.1, 0, 0, p.2⟩))
  map_mul' h₁ h₂ := by
    have h12 : (prodMatrixRingEquiv h₁).a₁₂ = 0 := Subsingleton.elim _ 0
    have h21 : (prodMatrixRingEquiv h₁).a₂₁ = 0 := Subsingleton.elim _ 0
    have hm := map_mul prodMatrixRingEquiv h₁ h₂
    exact Prod.ext
      (by simpa [h12, QuasiHom.zero_comp, QuasiEnd.mul_def] using congrArg BlockMatrixRing.a₁₁ hm)
      (by simpa [h21, QuasiHom.zero_comp, QuasiEnd.mul_def] using congrArg BlockMatrixRing.a₂₂ hm)
  map_add' h₁ h₂ := Prod.ext
    (congrArg BlockMatrixRing.a₁₁ (map_add prodMatrixRingEquiv h₁ h₂))
    (congrArg BlockMatrixRing.a₂₂ (map_add prodMatrixRingEquiv h₁ h₂))

/-- Definitional unfolding of `QuasiEnd.prodRingEquivOfSubsingleton`. -/
theorem prodRingEquivOfSubsingleton_def (h : QuasiEnd (A × B)) :
    prodRingEquivOfSubsingleton hAB hBA h =
      (QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B))
        (QuasiHom.comp h (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B))),
       QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B))
        (QuasiHom.comp h (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B)))) := rfl

@[simp] theorem prodRingEquivOfSubsingleton_apply_fst (h : QuasiEnd (A × B)) :
    (prodRingEquivOfSubsingleton hAB hBA h).1 =
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B))
        (QuasiHom.comp h (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B))) := rfl

@[simp] theorem prodRingEquivOfSubsingleton_apply_snd (h : QuasiEnd (A × B)) :
    (prodRingEquivOfSubsingleton hAB hBA h).2 =
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B))
        (QuasiHom.comp h (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B))) := rfl

@[simp] theorem prodRingEquivOfSubsingleton_symm_apply (p : QuasiEnd A × QuasiEnd B) :
    (prodRingEquivOfSubsingleton hAB hBA).symm p =
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl A B))
        (QuasiHom.comp p.1 (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst A B))) +
      QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inr A B))
        (QuasiHom.comp p.2 (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.snd A B))) := by
  change prodMatrixRingEquiv.symm ⟨p.1, 0, 0, p.2⟩ = _; simp [QuasiHom.comp_zero]
end
end ProdSplitting

section Pi
variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, AddCommGroup (F i)]
/-- Coordinate matrix expansion of a quasi-endomorphism on a finite product `∀ k, F k`. -/
theorem pi_comp_decomp (h : QuasiEnd (∀ k, F k)) :
    (∑ i : ι, ∑ j : ι, QuasiHom.comp (QuasiHom.piSingle F i) (QuasiHom.comp
      (QuasiHom.comp (QuasiHom.piProj F i) (QuasiHom.comp h (QuasiHom.piSingle F j)))
      (QuasiHom.piProj F j))) = h := by
  simp_rw [QuasiHom.comp_assoc, ← QuasiHom.comp_sum, QuasiHom.sum_piSingle_comp_piProj,
    QuasiHom.comp_id, ← QuasiHom.comp_assoc, ← QuasiHom.sum_comp,
    QuasiHom.sum_piSingle_comp_piProj, QuasiHom.id_comp]

/-- Matrix multiplication formula for the entries of `h₁ * h₂` in `QuasiEnd (∀ k, F k)`. -/
theorem pi_entry_mul (h₁ h₂ : QuasiEnd (∀ k, F k)) (i k : ι) :
    QuasiHom.comp (QuasiHom.piProj F i) (QuasiHom.comp (h₁ * h₂) (QuasiHom.piSingle F k)) =
      ∑ j : ι, QuasiHom.comp
        (QuasiHom.comp (QuasiHom.piProj F i) (QuasiHom.comp h₁ (QuasiHom.piSingle F j)))
        (QuasiHom.comp (QuasiHom.piProj F j) (QuasiHom.comp h₂ (QuasiHom.piSingle F k))) := by
  rw [show h₁ * h₂ = QuasiHom.comp h₁ (QuasiHom.comp (QuasiHom.id (∀ m, F m)) h₂) from by
    rw [QuasiEnd.mul_def, QuasiHom.id_comp], ← QuasiHom.sum_piSingle_comp_piProj F]
  simp only [QuasiHom.sum_comp, QuasiHom.comp_sum, QuasiHom.comp_assoc]
section
variable (h : ∀ i j, i ≠ j → Subsingleton (QuasiHom (F i) (F j)))
/-- Finite product splitting `QuasiEnd (∀ i, F i) ≃+* ∀ i, QuasiEnd (F i)` when all distinct-index
cross quasi-homomorphism groups `QuasiHom (F i) (F j)` (`i ≠ j`) are subsingleton. -/
@[expose]
noncomputable def piRingEquivOfSubsingleton : QuasiEnd (∀ i, F i) ≃+* ∀ i, QuasiEnd (F i) where
  toFun f i := QuasiHom.comp (QuasiHom.piProj F i) (QuasiHom.comp f (QuasiHom.piSingle F i))
  invFun g := ∑ i : ι, QuasiHom.comp (QuasiHom.piSingle F i)
    (QuasiHom.comp (g i) (QuasiHom.piProj F i))
  left_inv f := by
    classical dsimp only; conv_rhs => rw [← pi_comp_decomp f]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; symm
    refine Finset.sum_eq_single i (fun j _ hij ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hz : QuasiHom.comp (QuasiHom.piProj F i)
        (QuasiHom.comp f (QuasiHom.piSingle F j)) = 0 := @Subsingleton.elim _ (h j i hij) _ 0
    rw [hz, QuasiHom.zero_comp, QuasiHom.comp_zero]
  right_inv g := by
    ext i; dsimp only; rw [QuasiHom.sum_comp]; simp_rw [QuasiHom.comp_assoc]
    rw [QuasiHom.piProj_comp_sum_piSingle, QuasiHom.piProj_comp_piSingle_self, QuasiHom.comp_id]
  map_mul' f₁ f₂ := by
    ext i; simp only [Pi.mul_apply, pi_entry_mul]
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hz : QuasiHom.comp (QuasiHom.piProj F i)
        (QuasiHom.comp f₁ (QuasiHom.piSingle F j)) = 0 := @Subsingleton.elim _ (h j i hji) _ 0
    simp only [hz, QuasiHom.zero_comp]
  map_add' _ _ := by ext i; simp only [Pi.add_apply, QuasiHom.comp_add, QuasiHom.add_comp]

/-- Definitional unfolding of `QuasiEnd.piRingEquivOfSubsingleton`. -/
theorem piRingEquivOfSubsingleton_def (f : QuasiEnd (∀ i, F i)) :
    piRingEquivOfSubsingleton h f =
      fun i ↦ QuasiHom.comp (QuasiHom.piProj F i) (QuasiHom.comp f (QuasiHom.piSingle F i)) := rfl

@[simp] theorem piRingEquivOfSubsingleton_apply (f : QuasiEnd (∀ i, F i)) (i : ι) :
    piRingEquivOfSubsingleton h f i =
      QuasiHom.comp (QuasiHom.piProj F i) (QuasiHom.comp f (QuasiHom.piSingle F i)) := rfl

@[simp] theorem piRingEquivOfSubsingleton_symm_apply (g : ∀ i, QuasiEnd (F i)) :
    (piRingEquivOfSubsingleton h).symm g = ∑ i : ι, QuasiHom.comp (QuasiHom.piSingle F i)
      (QuasiHom.comp (g i) (QuasiHom.piProj F i)) := rfl
end
end Pi

section Matrix
variable {ι : Type*} [Fintype ι] (A : Type*) [AddCommGroup A]
/-- Canonical matrix-ring isomorphism `QuasiEnd (ι → A) ≃+* Matrix ι ι (QuasiEnd A)`. -/
@[expose]
noncomputable def matrixRingEquiv : QuasiEnd (ι → A) ≃+* Matrix ι ι (QuasiEnd A) where
  toFun f := Matrix.of fun i j ↦ QuasiHom.comp (QuasiHom.piProj (fun _ ↦ A) i)
    (QuasiHom.comp f (QuasiHom.piSingle (fun _ ↦ A) j))
  invFun M := ∑ i : ι, ∑ j : ι, QuasiHom.comp (QuasiHom.piSingle (fun _ ↦ A) i)
    (QuasiHom.comp (M i j) (QuasiHom.piProj (fun _ ↦ A) j))
  left_inv f := pi_comp_decomp f
  right_inv M := by
    ext a b; dsimp only; simp only [Matrix.of_apply, QuasiHom.sum_comp, QuasiHom.comp_assoc]
    simp_rw [← QuasiHom.comp_sum]
    exact (QuasiHom.piProj_comp_sum_piSingle (fun _ : ι ↦ A) a _).trans <| by
      simp_rw [← QuasiHom.comp_assoc]; rw [← QuasiHom.sum_comp]
      exact QuasiHom.sum_comp_piProj_comp_piSingle (fun _ : ι ↦ A) (fun j ↦ M a j) b
  map_mul' f₁ f₂ := by
    ext i k; rw [Matrix.of_apply, Matrix.mul_apply]
    exact (pi_entry_mul f₁ f₂ i k).trans (by simp only [Matrix.of_apply, QuasiEnd.mul_def])
  map_add' _ _ := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply, QuasiHom.comp_add, QuasiHom.add_comp]

/-- Definitional unfolding of `QuasiEnd.matrixRingEquiv`. -/
theorem matrixRingEquiv_def (f : QuasiEnd (ι → A)) :
    matrixRingEquiv A f = Matrix.of fun i j ↦ QuasiHom.comp (QuasiHom.piProj (fun _ ↦ A) i)
      (QuasiHom.comp f (QuasiHom.piSingle (fun _ ↦ A) j)) := rfl

@[simp] theorem matrixRingEquiv_apply (f : QuasiEnd (ι → A)) (i j : ι) :
    matrixRingEquiv A f i j = QuasiHom.comp (QuasiHom.piProj (fun _ ↦ A) i)
      (QuasiHom.comp f (QuasiHom.piSingle (fun _ ↦ A) j)) := rfl

@[simp] theorem matrixRingEquiv_symm_apply (M : Matrix ι ι (QuasiEnd A)) :
    (matrixRingEquiv A).symm M = ∑ i : ι, ∑ j : ι, QuasiHom.comp (QuasiHom.piSingle (fun _ ↦ A) i)
      (QuasiHom.comp (M i j) (QuasiHom.piProj (fun _ ↦ A) j)) := rfl
end Matrix
end QuasiEnd

/-- Non-vacuity witness: `QAb` contains both a nontrivial non-zero object (`ℤ`) and a nontrivial
zero object (`ZMod 2`). -/
theorem QAb.exists_nontrivial_non_isZero_and_isZero :
    ∃ X Y : QAb.{0}, Nontrivial X ∧ ¬ IsZero X ∧ Nontrivial Y ∧ IsZero Y :=
  ⟨QAb.of ℤ, QAb.of (ZMod 2), inferInstance,
    fun h ↦ Int.infinite.not_finite (QAb.isZero_iff_finite.mp h),
    ⟨⟨0, 1, by decide⟩⟩, QAb.isZero_of_finite _⟩

/-- Concrete block-diagonal splitting witness: `QuasiEnd (ℤ × ZMod 2)` splits as
`QuasiEnd ℤ × QuasiEnd (ZMod 2)`. -/
def QuasiEnd.prodRingEquivIntZModTwo :
    QuasiEnd (ℤ × ZMod 2) ≃+* QuasiEnd ℤ × QuasiEnd (ZMod 2) :=
  QuasiEnd.prodRingEquivOfSubsingleton
    QuasiHom.subsingleton_of_finite_cod QuasiHom.subsingleton_of_finite_dom

/-- Non-vacuity witness: `QuasiEnd (ℤ × ZMod 2)` is nontrivial. -/
theorem QuasiEnd.nontrivial_prod_int_zmod_two : Nontrivial (QuasiEnd (ℤ × ZMod 2)) := by
  have hnt : Nontrivial (QuasiEnd ℤ × QuasiEnd (ZMod 2)) :=
    have h := QuasiEnd.nontrivial_int; ⟨⟨(1, 0), (0, 0), by simp⟩⟩
  exact QuasiEnd.prodRingEquivIntZModTwo.symm.injective.nontrivial

/-- Sharpness witness: `QuasiHom ℤ ℤ` is not subsingleton. -/
theorem QuasiHom.not_subsingleton_int_int : ¬ Subsingleton (QuasiHom ℤ ℤ) :=
  not_subsingleton_iff_nontrivial.mpr QuasiEnd.nontrivial_int

/-- Sharpness witness: `QuasiEnd (ℤ × ℤ)` is noncommutative. -/
theorem QuasiEnd.exists_noncomm_int_prod_int : ∃ f g : QuasiEnd (ℤ × ℤ), f * g ≠ g * f := by
  let q01 : QuasiEnd (ℤ × ℤ) :=
    AddMonoidHom.toQuasiHom ((_root_.AddMonoidHom.inl ℤ ℤ).comp (_root_.AddMonoidHom.snd ℤ ℤ))
  let q10 : QuasiEnd (ℤ × ℤ) :=
    AddMonoidHom.toQuasiHom ((_root_.AddMonoidHom.inr ℤ ℤ).comp (_root_.AddMonoidHom.fst ℤ ℤ))
  refine ⟨q01, q10, fun h ↦ ?_⟩
  have h11 := congrArg (fun x : QuasiEnd (ℤ × ℤ) ↦
    QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst ℤ ℤ))
      (QuasiHom.comp x (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl ℤ ℤ)))) h
  have hL : QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst ℤ ℤ))
      (QuasiHom.comp (q01 * q10) (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl ℤ ℤ))) = 1 := by
    simp only [q01, q10, QuasiEnd.mul_def, ← AddMonoidHom.toQuasiHom_comp,
      _root_.AddMonoidHom.comp_assoc, _root_.AddMonoidHom.fst_comp_inl,
      _root_.AddMonoidHom.snd_comp_inr, _root_.AddMonoidHom.comp_id,
      AddMonoidHom.toQuasiHom_id, QuasiEnd.one_def]
  have hR : QuasiHom.comp (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.fst ℤ ℤ))
      (QuasiHom.comp (q10 * q01) (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.inl ℤ ℤ))) = 0 := by
    simp only [q01, q10, QuasiEnd.mul_def, ← AddMonoidHom.toQuasiHom_comp,
      ← _root_.AddMonoidHom.comp_assoc, _root_.AddMonoidHom.fst_comp_inr,
      _root_.AddMonoidHom.zero_comp, map_zero]
  rw [hL, hR] at h11
  have hnt := QuasiEnd.nontrivial_int; exact one_ne_zero h11

end PaperLib
