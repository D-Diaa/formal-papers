module

public import PaperLib.CategoryTheory.Exact.GrothendieckGroup.Devissage
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DualNumber
public import TauCeti.CategoryTheory.Exact.Stable.Pretriangulated
public import TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Algebra.Category.FGModuleCat.Frobenius
import TauCeti.Algebra.Homology.Ext.DualNumbers
import TauCeti.Algebra.Module.Injective.Frobenius
import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-!
# Localization and Stable Quotient Right-Exact Sequences for Categorical Grothendieck Groups

Right-exact $K_0$ localization sequences for Serre quotients of abelian categories, Verdier
quotients of triangulated categories (with Thomason's non-thick counterexample), and Happel's
projective stable category of a Frobenius Quillen exact category.

## Main definitions

* `PaperLib.AbelianK0.serreLocalizationQuotientEquiv`, `PaperLib.AbelianK0.serreQuotientEquiv`:
  Heller–Grothendieck Serre localization quotient isomorphisms.
* `PaperLib.FGModuleCat.finiteModuleProp`: Serre subcategory of finite abelian groups in
  $\mathrm{mod}(\mathbb{Z})$.
* `PaperLib.TriangulatedK0.verdierLocalizationQuotientEquiv`,
  `PaperLib.TriangulatedK0.verdierQuotientEquiv`: Grothendieck–Verdier localization quotient
  isomorphisms.
* `PaperLib.CategoryTheory.HomotopyCategory.Bounded.boundedEulerCharRat`,
  `PaperLib.CategoryTheory.HomotopyCategory.Bounded.evenEulerCharProp`: Euler characteristic on
  $\mathbf{K}^{\mathrm{b}}(\mathrm{Vect}_{\mathrm{fd}}(\mathbb{Q}))$ and Thomason's dense
  non-thick subcategory of even-Euler-characteristic complexes.
* `PaperLib.ExactStructure.fromProjectiveInjectiveSplitK0`,
  `PaperLib.ExactStructure.IsFrobenius.toStableK0`,
  `PaperLib.ExactStructure.IsFrobenius.stableK0QuotientEquiv`: maps and quotient isomorphism in
  the Happel–Heller Frobenius stable category sequence.

## Main results

* `PaperLib.AbelianK0.map_surjective_of_isLocalization_serre`,
  `PaperLib.AbelianK0.ker_map_eq_range_of_isLocalization_serre`,
  `PaperLib.AbelianK0.exact_map_of_isLocalization_serre`: Heller–Grothendieck Serre localization
  sequence.
* `PaperLib.FGModuleCat.not_injective_map_finiteModuleProp`: non-injectivity of $\iota_*$ for
  finite abelian groups in $\mathrm{mod}(\mathbb{Z})$.
* `PaperLib.TriangulatedK0.map_surjective_of_isLocalization_trW`,
  `PaperLib.TriangulatedK0.ker_map_eq_range_of_isLocalization_trW`,
  `PaperLib.TriangulatedK0.exact_map_of_isLocalization_trW`: Grothendieck–Verdier localization
  sequence.
* `PaperLib.CategoryTheory.HomotopyCategory.Bounded.not_isStableUnderRetracts_evenEulerCharProp`,
  `PaperLib.CategoryTheory.HomotopyCategory.Bounded.range_map_evenEulerCharProp_lt_ker`:
  Thomason's non-thick counterexample to exactness in Verdier localization.
* `PaperLib.ExactStructure.IsFrobenius.toStableK0_surjective`,
  `PaperLib.ExactStructure.IsFrobenius.ker_toStableK0`,
  `PaperLib.ExactStructure.IsFrobenius.exact_fromProjectiveInjectiveSplitK0_toStableK0`,
  `PaperLib.FGModuleCat.nontrivial_stableTriangulatedK0_dualNumberZModTwo`: Happel–Heller
  Frobenius sequence and nontriviality witness over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$.

## References

* Alex Heller, *Some exact sequences in algebraic K-theory*, Topology 4 (1965), 389–408,
  DOI `10.1016/0040-9383(65)90004-2`.
* Alexander Grothendieck, *Groupes de classes des catégories abéliennes et triangulées.
  Complexes parfaits*, SGA 5 Exposé VIII, Lecture Notes in Mathematics 589, Springer, 1977,
  DOI `10.1007/bfb0096809`.
* Jean-Louis Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque 239 (1996).
* Dieter Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  Cambridge University Press, 1988, DOI `10.1017/cbo9780511629228`.
* R. W. Thomason, *The classification of triangulated subcategories*, Compositio Mathematica 105
  (1997), 1–27, DOI `10.1023/a:1017932514274`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject TauCeti
open scoped PaperLib.CategoryTheory.ObjectProperty

universe w w' v v' u u'

private noncomputable def quotientEquivOfLift {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (N : AddSubgroup G) (f : G →+ H) (hle : N ≤ f.ker) (g : H →+ G ⧸ N)
    (hleft : g.comp f = QuotientAddGroup.mk' N)
    (hright : (QuotientAddGroup.lift N f fun _ hx ↦ hle hx).comp g = .id H) : (G ⧸ N) ≃+ H :=
  AddMonoidHom.toAddEquiv (QuotientAddGroup.lift N f fun _ hx ↦ hle hx) g
    (AddMonoidHom.ext fun q ↦ QuotientAddGroup.induction_on q fun x ↦ DFunLike.congr_fun hleft x)
    hright

private lemma ker_eq_of_quotientEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {N : AddSubgroup G} {f : G →+ H} (hle : N ≤ f.ker) (e : (G ⧸ N) ≃+ H)
    (he : ∀ x : G, e (QuotientAddGroup.mk x) = f x) : f.ker = N :=
  le_antisymm (fun x hx ↦ (QuotientAddGroup.eq_zero_iff x).mp <| e.injective <|
    (he x).trans ((AddMonoidHom.mem_ker.mp hx).trans (map_zero e).symm)) hle

private lemma range_le_ker_of_comp_eq_zero {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    {f : A →+ B} {g : B →+ C} (h : g.comp f = 0) : f.range ≤ g.ker :=
  fun _ ⟨x, hx⟩ ↦ AddMonoidHom.mem_ker.mpr <| hx ▸ DFunLike.congr_fun h x

/-! ### Serre subcategories and the Heller–Grothendieck localization sequence -/

namespace PaperLib.AbelianK0

open TauCeti.AbelianK0

variable {A : Type u} [Category.{v} A] [Abelian A] [EssentiallySmall.{w} A]
  (S : ObjectProperty A) [S.IsSerreClass]

private lemma quotient_mk_of_eq_of_isoModSerre {U V : A} {w_mor : U ⟶ V}
    (hw : S.isoModSerre w_mor) :
    (QuotientAddGroup.mk (of U) :
      TauCeti.AbelianK0 A ⧸ (map S.ι).range) = QuotientAddGroup.mk (of V) := by
  symm; rw [QuotientAddGroup.eq, neg_add_eq_sub, of_sub_of_eq_of_kernel_sub_of_cokernel w_mor]
  exact sub_mem ⟨of ⟨kernel w_mor, hw.1⟩, map_of S.ι _⟩ ⟨of ⟨cokernel w_mor, hw.2⟩, map_of S.ι _⟩

section GeneralLocalization

variable {B : Type u'} [Category.{v'} B] [Abelian B]
  (L : A ⥤ B) [L.IsLocalization S.isoModSerre] [L.Additive]

private lemma quotient_mk_of_eq_of_serre_iso {X₁ X₂ : A} (e : L.obj X₁ ≅ L.obj X₂) :
    (QuotientAddGroup.mk (of X₁) : TauCeti.AbelianK0 A ⧸ (map S.ι).range) =
      QuotientAddGroup.mk (of X₂) := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L S.isoModSerre e.hom
  have hLf : L.map φ.f = L.map φ.s ≫ e.hom := by
    rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
  have _ := Localization.inverts L S.isoModSerre φ.s φ.hs
  have hiso_f : IsIso (L.map φ.f) := by rw [hLf]; infer_instance
  exact (quotient_mk_of_eq_of_isoModSerre S φ.hs).symm.trans (quotient_mk_of_eq_of_isoModSerre S
    ((ObjectProperty.SerreClassLocalization.isIso_map_iff L S φ.f).mp hiso_f))

private noncomputable def serreInvInvariant :
    AdditiveInvariant B (TauCeti.AbelianK0 A ⧸ (map S.ι).range) where
  obj Y := have := Localization.essSurj L S.isoModSerre; QuotientAddGroup.mk (of (L.objPreimage Y))
  map_shortExact := by
    have := Localization.essSurj L S.isoModSerre; intro T hT
    let e₁ := L.objObjPreimageIso T.X₁; let e₂ := L.objObjPreimageIso T.X₂
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L S.isoModSerre (e₁.hom ≫ T.f ≫ e₂.inv)
    have hLf : L.map φ.f = L.map φ.s ≫ e₁.hom ≫ T.f ≫ e₂.inv := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    have _ := Localization.inverts L S.isoModSerre φ.s φ.hs; have _ := hT.mono_f
    have hker : S (kernel φ.f) := (ObjectProperty.SerreClassLocalization.mono_map_iff L S φ.f).mp
      (by rw [hLf]; exact mono_comp _ _)
    have _ := ObjectProperty.SerreClassLocalization.preservesCokernel L S φ.f
    have hcomm : L.map φ.f ≫ e₂.hom = (asIso (L.map φ.s) ≪≫ e₁).hom ≫ T.f := by simp [hLf]
    let cIso₃ : cokernel T.f ≅ T.X₃ :=
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel T.f) hT.gIsCokernel
    let e₃ : L.obj (cokernel φ.f) ≅ L.obj (L.objPreimage T.X₃) :=
      PreservesCokernel.iso L φ.f ≪≫
        cokernel.mapIso (L.map φ.f) T.f (asIso (L.map φ.s) ≪≫ e₁) e₂ hcomm ≪≫
        cIso₃ ≪≫ (L.objObjPreimageIso T.X₃).symm
    have hker0 :
        (QuotientAddGroup.mk (of (kernel φ.f)) : TauCeti.AbelianK0 A ⧸ (map S.ι).range) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨of ⟨kernel φ.f, hker⟩, map_of S.ι _⟩
    have hrel := congrArg (QuotientAddGroup.mk' (map S.ι).range)
      (of_sub_of_eq_of_kernel_sub_of_cokernel φ.f)
    simp only [map_sub, QuotientAddGroup.mk'_apply, hker0, zero_sub] at hrel
    change QuotientAddGroup.mk (of (L.objPreimage T.X₂)) =
      QuotientAddGroup.mk (of (L.objPreimage T.X₁)) +
        QuotientAddGroup.mk (of (L.objPreimage T.X₃))
    rw [(quotient_mk_of_eq_of_isoModSerre S φ.hs).symm,
      (quotient_mk_of_eq_of_serre_iso S L e₃).symm]
    exact eq_add_of_sub_eq <|
      (sub_eq_sub_iff_sub_eq_sub.mpr (hrel.trans (zero_sub _).symm)).symm.trans (sub_zero _)

variable [EssentiallySmall.{w'} B]

include S in
/-- For an additive Serre localization functor `L : A ⥤ B`, `AbelianK0.map L` is surjective. -/
theorem map_surjective_of_isLocalization_serre :
    let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
    let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
    Function.Surjective (map L) := by
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
  have := Localization.essSurj L S.isoModSerre
  exact surjective_of_forall_of_mem_range fun Y ↦
    ⟨of (L.objPreimage Y), by rw [map_of, of_congr (L.objObjPreimageIso Y)]⟩

private lemma range_map_le_ker_of_isLocalization_serre :
    let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
    let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
    (map S.ι).range ≤ (map L).ker :=
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
  range_le_ker_of_comp_eq_zero <| hom_ext fun X ↦ by
    rw [AddMonoidHom.comp_apply, map_of, map_of, AddMonoidHom.zero_apply]
    exact of_eq_zero_of_isZero
      ((ObjectProperty.SerreClassLocalization.isZero_obj_iff L S X.obj).mpr X.property)

/-- **Heller–Grothendieck Serre localization isomorphism**: `TauCeti.AbelianK0 B` is canonically
isomorphic to `TauCeti.AbelianK0 A ⧸ (TauCeti.AbelianK0.map S.ι).range`. -/
noncomputable def serreLocalizationQuotientEquiv :
    (TauCeti.AbelianK0 A ⧸ (map S.ι).range) ≃+ TauCeti.AbelianK0 B :=
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
  quotientEquivOfLift (map S.ι).range (map L) (range_map_le_ker_of_isLocalization_serre S L)
    (lift (serreInvInvariant S L))
    (by
      have := Localization.essSurj L S.isoModSerre; refine hom_ext fun X ↦ ?_
      rw [AddMonoidHom.comp_apply, map_of, lift_of, QuotientAddGroup.mk'_apply]
      exact quotient_mk_of_eq_of_serre_iso S L (L.objObjPreimageIso (L.obj X)))
    (by
      have := Localization.essSurj L S.isoModSerre; refine hom_ext fun Y ↦ ?_
      rw [AddMonoidHom.comp_apply, lift_of, AddMonoidHom.id_apply]
      exact (map_of L (L.objPreimage Y)).trans (of_congr (L.objObjPreimageIso Y)))

@[simp]
theorem serreLocalizationQuotientEquiv_mk_of (X : A) :
    serreLocalizationQuotientEquiv S L (QuotientAddGroup.mk (of X)) = of (L.obj X) := by
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
  exact map_of L X

@[simp]
theorem serreLocalizationQuotientEquiv_symm_of_obj (X : A) :
    (serreLocalizationQuotientEquiv S L).symm (of (L.obj X)) = QuotientAddGroup.mk (of X) :=
  (serreLocalizationQuotientEquiv S L).injective <| by simp

/-- **Kernel of the Serre localization map on `TauCeti.AbelianK0`**:
`(map L).ker = (map S.ι).range`. -/
theorem ker_map_eq_range_of_isLocalization_serre :
    let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
    let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
    (map L).ker = (map S.ι).range :=
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
  ker_eq_of_quotientEquiv (range_map_le_ker_of_isLocalization_serre S L)
    (serreLocalizationQuotientEquiv S L) (fun _ ↦ rfl)

/-- **Exactness at the middle term of the Heller–Grothendieck Serre localization sequence**. -/
theorem exact_map_of_isLocalization_serre :
    let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
    let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
    Function.Exact (map S.ι) (map L) :=
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteLimits L S
  let _ := ObjectProperty.SerreClassLocalization.preservesFiniteColimits L S
  AddMonoidHom.exact_iff.mpr (ker_map_eq_range_of_isLocalization_serre S L)

end GeneralLocalization

section CanonicalSerreQuotient

variable [EssentiallySmall.{w'} S.isoModSerre.Localization]

/-- Specialization of `PaperLib.AbelianK0.serreLocalizationQuotientEquiv` to `S.isoModSerre.Q`. -/
noncomputable def serreQuotientEquiv :
    let _ := ObjectProperty.SerreClassLocalization.abelian S.isoModSerre.Q S
    (TauCeti.AbelianK0 A ⧸ (map S.ι).range) ≃+ TauCeti.AbelianK0 S.isoModSerre.Localization :=
  let _ := ObjectProperty.SerreClassLocalization.abelian S.isoModSerre.Q S
  serreLocalizationQuotientEquiv S S.isoModSerre.Q

@[simp]
theorem serreQuotientEquiv_mk_of (X : A) :
    let _ := ObjectProperty.SerreClassLocalization.abelian S.isoModSerre.Q S
    serreQuotientEquiv S (QuotientAddGroup.mk (of X)) = of (S.isoModSerre.Q.obj X) :=
  let _ := ObjectProperty.SerreClassLocalization.abelian S.isoModSerre.Q S
  serreLocalizationQuotientEquiv_mk_of S S.isoModSerre.Q X

@[simp]
theorem serreQuotientEquiv_symm_of_obj (X : A) :
    let _ := ObjectProperty.SerreClassLocalization.abelian S.isoModSerre.Q S
    (serreQuotientEquiv S).symm (of (S.isoModSerre.Q.obj X)) = QuotientAddGroup.mk (of X) :=
  let _ := ObjectProperty.SerreClassLocalization.abelian S.isoModSerre.Q S
  serreLocalizationQuotientEquiv_symm_of_obj S S.isoModSerre.Q X

end CanonicalSerreQuotient

end PaperLib.AbelianK0

/-! ### Failure of left injectivity in Serre localization on $\mathrm{mod}(\mathbb{Z})$ -/

namespace PaperLib.FGModuleCat

private lemma card_shortExact_fgModuleCat {R : Type} [Ring R] [IsNoetherianRing R]
    {S : ShortComplex (_root_.FGModuleCat.{0} R)} (hS : S.ShortExact) :
    Nat.card S.X₂ = Nat.card S.X₁ * Nat.card S.X₃ := by
  let F := forget₂ (_root_.FGModuleCat.{0} R) (ModuleCat.{0} R)
  have _ := hS.mono_f; have _ := hS.epi_g; have hSm := hS.map F
  let f := S.f.hom.hom.toAddMonoidHom; let g := S.g.hom.hom.toAddMonoidHom
  have hrk : g.ker = f.range := AddMonoidHom.exact_iff.mp
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp hSm.exact)
  have hcardK : Nat.card S.X₁ = Nat.card g.ker :=
    hrk ▸ Nat.card_congr (Equiv.ofInjective f hSm.moduleCat_injective_f)
  have hcardQ : Nat.card (S.X₂ ⧸ g.ker) = Nat.card S.X₃ :=
    Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective g hSm.moduleCat_surjective_g).toEquiv
  rw [hcardK, ← hcardQ, mul_comm]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker

/-- The object property of being finite inside `FGModuleCat.{0} ℤ`. -/
def finiteModuleProp : ObjectProperty (_root_.FGModuleCat.{0} ℤ) := fun M ↦ Finite M

/-- Definitional unfolding of `PaperLib.FGModuleCat.finiteModuleProp`. -/
theorem finiteModuleProp_def :
    finiteModuleProp = fun M : _root_.FGModuleCat.{0} ℤ ↦ Finite M := by
  ext M; rfl

@[simp, grind =]
theorem finiteModuleProp_iff (M : _root_.FGModuleCat.{0} ℤ) :
    finiteModuleProp M ↔ Finite M := Iff.rfl

/-- Finite abelian groups form a Serre subcategory of finitely generated `ℤ`-modules. -/
instance instIsSerreClassFiniteModuleProp : finiteModuleProp.IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, by
    have : Subsingleton ((0 : _root_.FGModuleCat.{0} ℤ) : Type) := ModuleCat.subsingleton_of_isZero
      ((forget₂ (_root_.FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map_isZero (isZero_zero _))
    exact Finite.of_subsingleton⟩
  prop_of_mono {_ _} i _ hN := @Finite.of_injective _ _ hN i.hom.hom <|
    (ModuleCat.mono_iff_injective _).mp
      ((forget₂ (_root_.FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map_mono i)
  prop_of_epi {_ _} p _ hM := @Finite.of_surjective _ _ hM p.hom.hom <|
    (ModuleCat.epi_iff_surjective _).mp
      ((forget₂ (_root_.FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map_epi p)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Finite S.X₁ := h₁; have : Finite S.X₃ := h₃
    exact Nat.finite_of_card_ne_zero
      (ne_of_gt <| card_shortExact_fgModuleCat hS ▸ Nat.mul_pos Nat.card_pos Nat.card_pos)

private noncomputable def twoAdicCardInvariant :
    TauCeti.AbelianK0.AdditiveInvariant finiteModuleProp.FullSubcategory ℤ where
  obj M := (multiplicity 2 (Nat.card M.obj) : ℤ)
  map_shortExact {S} hS := by
    have _ := hS.mono_f; have _ := hS.epi_g
    have hcard := card_shortExact_fgModuleCat (hS.map finiteModuleProp.ι)
    have _ : Finite S.X₁.obj := S.X₁.property; have _ : Finite S.X₃.obj := S.X₃.property
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
      ObjectProperty.ι_obj] at hcard
    rw [hcard, Nat.multiplicity_mul Nat.card_pos.ne' Nat.card_pos.ne', Nat.cast_add]

/-- `ℤ/2ℤ` satisfies `finiteModuleProp` in `FGModuleCat.{0} ℤ`. -/
theorem finiteModuleProp_zmodTwo : finiteModuleProp (_root_.FGModuleCat.of ℤ (ZMod 2)) :=
  inferInstanceAs (Finite (ZMod 2))

/-- In the abelian Grothendieck group of finite abelian groups, `[ℤ/2ℤ] ≠ 0`. -/
theorem of_zmodTwo_ne_zero :
    (TauCeti.AbelianK0.of.{0} (C := finiteModuleProp.FullSubcategory)
      ⟨_root_.FGModuleCat.of ℤ (ZMod 2), finiteModuleProp_zmodTwo⟩) ≠ 0 := fun h ↦ by
  have hval := congrArg (TauCeti.AbelianK0.lift.{0} twoAdicCardInvariant) h
  rw [map_zero, TauCeti.AbelianK0.lift_of] at hval; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp [twoAdicCardInvariant] at hval
  rw [show Nat.card (_root_.FGModuleCat.of ℤ (ZMod 2)) = 2 from Nat.card_zmod 2,
    Nat.Prime.multiplicity_self, Nat.cast_one] at hval
  exact one_ne_zero hval

/-- Under the inclusion of finite abelian groups into finitely generated `ℤ`-modules, `[ℤ/2ℤ]`
vanishes in `TauCeti.AbelianK0 (FGModuleCat.{0} ℤ)` via `0 → ℤ --(·2)--> ℤ → ℤ/2ℤ → 0`. -/
theorem map_finiteModuleProp_of_zmodTwo_eq_zero :
    TauCeti.AbelianK0.map.{0, 0} finiteModuleProp.ι
      (TauCeti.AbelianK0.of.{0}
        ⟨_root_.FGModuleCat.of ℤ (ZMod 2), finiteModuleProp_zmodTwo⟩) = 0 := by
  rw [TauCeti.AbelianK0.map_of, ObjectProperty.ι_obj]
  let Z := _root_.FGModuleCat.of ℤ ℤ
  let f : Z ⟶ Z := _root_.FGModuleCat.ofHom (LinearMap.id + LinearMap.id)
  let g : Z ⟶ _root_.FGModuleCat.of ℤ (ZMod 2) :=
    _root_.FGModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hfg : f ≫ g = 0 :=
    ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext_ring <| by decide
  let F := forget₂ (_root_.FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)
  have hSm : ((ShortComplex.mk f g hfg).map F).ShortExact := by
    refine ModuleCat.shortComplex_shortExact _ (fun (y : ℤ) ↦ ?_) ?_
      (fun (z : ZMod 2) ↦ ⟨(z.val : ℤ), by change ((z.val : ℤ) : ZMod 2) = z; simp⟩)
    · change ((y : ℤ) : ZMod 2) = 0 ↔ ∃ x : ℤ, x + x = y
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by omega⟩, fun ⟨x, hx⟩ ↦ ⟨x, by omega⟩⟩
    · have h2 : ∀ a b : ℤ, a + a = b + b → a = b := fun _ _ h ↦ by omega
      exact fun x y hxy ↦ h2 x y hxy
  have hS : (ShortComplex.mk f g hfg).ShortExact :=
    { exact := ((ShortComplex.mk f g hfg).exact_map_iff_of_faithful F).mp hSm.exact
      mono_f := let _ : Mono (F.map f) := hSm.mono_f; Functor.mono_of_mono_map F inferInstance
      epi_g := let _ : Epi (F.map g) := hSm.epi_g; Functor.epi_of_epi_map F inferInstance }
  exact add_eq_left.mp (TauCeti.AbelianK0.of_shortExact.{0} hS).symm

/-- **Failure of left injectivity in Serre localization**:
`TauCeti.AbelianK0.map finiteModuleProp.ι` is not injective. -/
theorem not_injective_map_finiteModuleProp :
    ¬ Function.Injective (TauCeti.AbelianK0.map.{0, 0} finiteModuleProp.ι) := fun hinj ↦
  of_zmodTwo_ne_zero (hinj (map_finiteModuleProp_of_zmodTwo_eq_zero.trans (map_zero _).symm))

end PaperLib.FGModuleCat

/-! ### Grothendieck–Verdier localization sequence for triangulated categories -/

namespace PaperLib.TriangulatedK0

open TauCeti.TriangulatedK0

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [EssentiallySmall.{w} T]
  (P : ObjectProperty T)

section WithoutTriangulatedSubcategory

variable {U : Type u'} [Category.{v'} U] [Preadditive U] [HasZeroObject U] [HasShift U ℤ]
  [∀ n : ℤ, (shiftFunctor U n).Additive] [Pretriangulated U] [EssentiallySmall.{w'} U]
  (L : T ⥤ U) [L.IsLocalization P.trW] [L.CommShift ℤ] [L.IsTriangulated]

include P in
/-- For any triangulated localization functor `L : T ⥤ U` inverting `P.trW`, `TriangulatedK0.map L`
is surjective. -/
theorem map_surjective_of_isLocalization_trW : Function.Surjective (map L) := by
  have := Localization.essSurj L P.trW
  exact surjective_of_forall_of_mem_range fun Y ↦
    ⟨of (L.objPreimage Y), by rw [map_of, of_congr (L.objObjPreimageIso Y)]⟩

/-- Without assuming thickness of `P`, `(map P.ι).range ≤ (map L).ker`. -/
theorem range_map_le_ker_of_isLocalization_trW [P.IsTriangulated] :
    (map P.ι).range ≤ (map L).ker :=
  range_le_ker_of_comp_eq_zero <| hom_ext fun X ↦ by
    rw [AddMonoidHom.comp_apply, map_of, map_of, AddMonoidHom.zero_apply]
    exact of_eq_zero_of_isZero (ObjectProperty.TrWLocalization.isZero_obj P L X.property)

end WithoutTriangulatedSubcategory

section ThickSubcategory

variable [IsTriangulated T] [P.IsTriangulated] [P.IsStableUnderRetracts]

omit [IsTriangulated T] [P.IsStableUnderRetracts] in
private lemma quotient_mk_of_eq_of_trW {X Y : T} {s : X ⟶ Y} (hs : P.trW s) :
    (QuotientAddGroup.mk (of X) : TauCeti.TriangulatedK0 T ⧸ (map P.ι).range) =
      QuotientAddGroup.mk (of Y) := by
  obtain ⟨K, g, h, hT, hK⟩ := hs
  rw [QuotientAddGroup.eq, neg_add_eq_sub,
    show (of Y : TauCeti.TriangulatedK0 T) - of X = of K from (of_eq_sub_of_distTriang hT).symm]
  exact ⟨of ⟨K, hK⟩, map_of P.ι _⟩

section GeneralVerdier

variable {U : Type u'} [Category.{v'} U] [Preadditive U] [HasZeroObject U] [HasShift U ℤ]
  [∀ n : ℤ, (shiftFunctor U n).Additive] [Pretriangulated U]
  (L : T ⥤ U) [L.IsLocalization P.trW] [L.CommShift ℤ] [L.IsTriangulated]

private lemma quotient_mk_of_eq_of_verdier_iso {X₁ X₂ : T} (e : L.obj X₁ ≅ L.obj X₂) :
    (QuotientAddGroup.mk (of X₁) : TauCeti.TriangulatedK0 T ⧸ (map P.ι).range) =
      QuotientAddGroup.mk (of X₂) := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L P.trW e.hom
  have hLf : L.map φ.f = L.map φ.s ≫ e.hom := by
    rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
  have _ := Localization.inverts L P.trW φ.s φ.hs
  have hiso_f : IsIso (L.map φ.f) := by rw [hLf]; infer_instance
  obtain ⟨C_f, g, h, hT⟩ := distinguished_cocone_triangle φ.f
  have hz : IsZero (L.mapTriangle.obj (Triangle.mk φ.f g h)).obj₃ :=
    (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT)).mpr hiso_f
  exact (quotient_mk_of_eq_of_trW P φ.hs).symm.trans (quotient_mk_of_eq_of_trW P
    (ObjectProperty.trW.mk P hT ((ObjectProperty.TrWLocalization.isZero_obj_iff P L C_f).mp hz)))

private noncomputable def verdierInvInvariant :
    AdditiveInvariant U (TauCeti.TriangulatedK0 T ⧸ (map P.ι).range) where
  obj Y := have := Localization.essSurj L P.trW; QuotientAddGroup.mk (of (L.objPreimage Y))
  map_distTriang := by
    have := Localization.essSurj L P.trW; intro Δ hΔ
    let e₁ := L.objObjPreimageIso Δ.obj₁; let e₂ := L.objObjPreimageIso Δ.obj₂
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L P.trW (e₁.hom ≫ Δ.mor₁ ≫ e₂.inv)
    have hLf : L.map φ.f = L.map φ.s ≫ e₁.hom ≫ Δ.mor₁ ≫ e₂.inv := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    have _ := Localization.inverts L P.trW φ.s φ.hs
    obtain ⟨C_f, g, h, hT'⟩ := distinguished_cocone_triangle φ.f
    have hcomm : (L.mapTriangle.obj (Triangle.mk φ.f g h)).mor₁ ≫ e₂.hom =
        (asIso (L.map φ.s) ≪≫ e₁).hom ≫ Δ.mor₁ := by dsimp; simp [hLf]
    let e₃ : L.obj C_f ≅ L.obj (L.objPreimage Δ.obj₃) :=
      Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (L.map_distinguished _ hT') hΔ
        (asIso (L.map φ.s) ≪≫ e₁) e₂ hcomm) ≪≫ (L.objObjPreimageIso Δ.obj₃).symm
    change QuotientAddGroup.mk (of (L.objPreimage Δ.obj₂)) =
      QuotientAddGroup.mk (of (L.objPreimage Δ.obj₁)) +
        QuotientAddGroup.mk (of (L.objPreimage Δ.obj₃))
    rw [(quotient_mk_of_eq_of_trW P φ.hs).symm, (quotient_mk_of_eq_of_verdier_iso P L e₃).symm,
      ← QuotientAddGroup.mk_add, ← of_eq_add_of_distTriang hT']

variable [EssentiallySmall.{w'} U]

/-- **Grothendieck–Verdier localization isomorphism**: when `P` is a thick triangulated
subcategory of `T`,
`(TauCeti.TriangulatedK0 T ⧸ (TauCeti.TriangulatedK0.map P.ι).range) ≃+ TauCeti.TriangulatedK0 U`.
-/
noncomputable def verdierLocalizationQuotientEquiv :
    (TauCeti.TriangulatedK0 T ⧸ (map P.ι).range) ≃+ TauCeti.TriangulatedK0 U :=
  quotientEquivOfLift (map P.ι).range (map L) (range_map_le_ker_of_isLocalization_trW P L)
    (lift (verdierInvInvariant P L))
    (by
      have := Localization.essSurj L P.trW; refine hom_ext fun X ↦ ?_
      rw [AddMonoidHom.comp_apply, map_of, lift_of, QuotientAddGroup.mk'_apply]
      exact quotient_mk_of_eq_of_verdier_iso P L (L.objObjPreimageIso (L.obj X)))
    (by
      have := Localization.essSurj L P.trW; refine hom_ext fun Y ↦ ?_
      rw [AddMonoidHom.comp_apply, lift_of, AddMonoidHom.id_apply]
      exact (map_of L (L.objPreimage Y)).trans (of_congr (L.objObjPreimageIso Y)))

@[simp]
theorem verdierLocalizationQuotientEquiv_mk_of (X : T) :
    verdierLocalizationQuotientEquiv P L (QuotientAddGroup.mk (of X)) = of (L.obj X) :=
  map_of L X

@[simp]
theorem verdierLocalizationQuotientEquiv_symm_of_obj (X : T) :
    (verdierLocalizationQuotientEquiv P L).symm (of (L.obj X)) = QuotientAddGroup.mk (of X) :=
  (verdierLocalizationQuotientEquiv P L).injective <| by simp

/-- **Kernel of the Verdier localization map on `TauCeti.TriangulatedK0`**: when `P` is thick,
`(map L).ker = (map P.ι).range`. -/
theorem ker_map_eq_range_of_isLocalization_trW : (map L).ker = (map P.ι).range :=
  ker_eq_of_quotientEquiv (range_map_le_ker_of_isLocalization_trW P L)
    (verdierLocalizationQuotientEquiv P L) (fun _ ↦ rfl)

/-- **Exactness at the middle term of the Grothendieck–Verdier localization sequence**. -/
theorem exact_map_of_isLocalization_trW : Function.Exact (map P.ι) (map L) :=
  AddMonoidHom.exact_iff.mpr (ker_map_eq_range_of_isLocalization_trW P L)

end GeneralVerdier

section CanonicalVerdierQuotient

variable [EssentiallySmall.{w'} P.trW.Localization]

/-- Specialization of `PaperLib.TriangulatedK0.verdierLocalizationQuotientEquiv` to `P.trW.Q`. -/
noncomputable def verdierQuotientEquiv :
    (TauCeti.TriangulatedK0 T ⧸ (map P.ι).range) ≃+ TauCeti.TriangulatedK0 P.trW.Localization :=
  verdierLocalizationQuotientEquiv P P.trW.Q

@[simp]
theorem verdierQuotientEquiv_mk_of (X : T) :
    verdierQuotientEquiv P (QuotientAddGroup.mk (of X)) = of (P.trW.Q.obj X) :=
  verdierLocalizationQuotientEquiv_mk_of P P.trW.Q X

@[simp]
theorem verdierQuotientEquiv_symm_of_obj (X : T) :
    (verdierQuotientEquiv P).symm (of (P.trW.Q.obj X)) = QuotientAddGroup.mk (of X) :=
  verdierLocalizationQuotientEquiv_symm_of_obj P P.trW.Q X

end CanonicalVerdierQuotient

end ThickSubcategory

end PaperLib.TriangulatedK0

/-! ### Thomason's non-thick counterexample to exactness in Verdier localization -/

namespace PaperLib.CategoryTheory.HomotopyCategory.Bounded

/-- The Euler-characteristic isomorphism `K_0^△(K^b(Vect_fd(ℚ))) ≃+ ℤ`. -/
noncomputable def boundedEulerCharRat :
    TauCeti.TriangulatedK0.{0}
      (TauCeti.HomotopyCategory.Bounded (_root_.FGModuleCat.{0} ℚ)) ≃+ ℤ :=
  (SplitK0.boundedHomotopyEquiv.{0} (_root_.FGModuleCat.{0} ℚ)).symm.trans
    (SplitK0.finrankEquiv.{0, 0} ℚ)

/-- Definitional unfolding of
`PaperLib.CategoryTheory.HomotopyCategory.Bounded.boundedEulerCharRat`. -/
theorem boundedEulerCharRat_def :
    boundedEulerCharRat =
      (SplitK0.boundedHomotopyEquiv.{0} (_root_.FGModuleCat.{0} ℚ)).symm.trans
        (SplitK0.finrankEquiv.{0, 0} ℚ) := by ext x; rfl

@[simp, grind =]
theorem boundedEulerCharRat_of_singleFunctor_zero (V : _root_.FGModuleCat.{0} ℚ) :
    boundedEulerCharRat
        (TauCeti.TriangulatedK0.of.{0}
          ((TauCeti.HomotopyCategory.Bounded.singleFunctor
            (_root_.FGModuleCat.{0} ℚ) 0).obj V)) =
      (Module.finrank ℚ V : ℤ) := by simp [boundedEulerCharRat]

/-- Thomason's dense non-thick triangulated subcategory of `K^b(Vect_fd(ℚ))` consisting of
bounded complexes of even Euler characteristic. -/
def evenEulerCharProp :
    ObjectProperty (TauCeti.HomotopyCategory.Bounded (_root_.FGModuleCat.{0} ℚ)) :=
  fun K ↦ Even (boundedEulerCharRat (TauCeti.TriangulatedK0.of.{0} K))

/-- Definitional unfolding of
`PaperLib.CategoryTheory.HomotopyCategory.Bounded.evenEulerCharProp`. -/
theorem evenEulerCharProp_def :
    evenEulerCharProp = fun K ↦ Even (boundedEulerCharRat (TauCeti.TriangulatedK0.of.{0} K)) := by
  ext K; rfl

@[simp, grind =]
theorem evenEulerCharProp_iff
    (K : TauCeti.HomotopyCategory.Bounded (_root_.FGModuleCat.{0} ℚ)) :
    evenEulerCharProp K ↔ Even (boundedEulerCharRat (TauCeti.TriangulatedK0.of.{0} K)) := Iff.rfl

/-- `evenEulerCharProp` is closed under isomorphisms in `K^b(Vect_fd(ℚ))`. -/
instance instIsClosedUnderIsomorphismsEvenEulerCharProp :
    evenEulerCharProp.IsClosedUnderIsomorphisms where
  of_iso e h := by
    rw [evenEulerCharProp_iff] at h ⊢; rwa [← TauCeti.TriangulatedK0.of_congr.{0} e]

/-- `evenEulerCharProp` is a triangulated subcategory of `K^b(Vect_fd(ℚ))`. -/
instance instIsTriangulatedEvenEulerCharProp : evenEulerCharProp.IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, by simp⟩
  isStableUnderShiftBy n := ⟨fun K hK ↦ by
    change Even (boundedEulerCharRat (TauCeti.TriangulatedK0.of.{0} (K⟦n⟧)))
    rw [evenEulerCharProp_iff] at hK
    rw [TauCeti.TriangulatedK0.of_shift.{0}, map_zsmul, zsmul_eq_mul]; exact hK.mul_left _⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    rw [evenEulerCharProp_iff] at h₁ h₃ ⊢
    rw [TauCeti.TriangulatedK0.of_distTriang.{0} hT, map_add]; exact h₁.add h₃

private lemma evenEulerCharProp_biprod_shift_one
    (X : TauCeti.HomotopyCategory.Bounded (_root_.FGModuleCat.{0} ℚ)) :
    evenEulerCharProp (X ⊞ X⟦(1 : ℤ)⟧) := by
  rw [evenEulerCharProp_iff, TauCeti.TriangulatedK0.of_biprod.{0},
    TauCeti.TriangulatedK0.of_shift_one.{0}, map_add, map_neg, add_neg_cancel]
  exact Even.zero

/-- **Thomason's counterexample, Part (1)**: `evenEulerCharProp` is not closed under retracts. -/
theorem not_isStableUnderRetracts_evenEulerCharProp :
    ¬ evenEulerCharProp.IsStableUnderRetracts := fun _ ↦ by
  let Q₀ :=
    (TauCeti.HomotopyCategory.Bounded.singleFunctor (_root_.FGModuleCat.{0} ℚ) 0).obj
      (_root_.FGModuleCat.of ℚ ℚ)
  have hQ₀ := evenEulerCharProp.prop_of_retract
    { i := biprod.inl, r := biprod.fst, retract := biprod.inl_fst }
    (evenEulerCharProp_biprod_shift_one Q₀)
  rw [evenEulerCharProp_iff, boundedEulerCharRat_of_singleFunctor_zero,
    show Module.finrank ℚ (_root_.FGModuleCat.of ℚ ℚ) = 1 from Module.finrank_self ℚ,
    Nat.cast_one] at hQ₀
  exact Int.not_even_one hQ₀

/-- **Thomason's counterexample, Part (2a)**: every object of the Verdier localization at
`evenEulerCharProp` is a zero object. -/
theorem isZero_localization_evenEulerCharProp
    (Y : evenEulerCharProp.trW.Localization) : IsZero Y := by
  let L := evenEulerCharProp.trW.Q; have := Localization.essSurj L evenEulerCharProp.trW
  let X := L.objPreimage Y
  have hZ := ObjectProperty.TrWLocalization.isZero_obj evenEulerCharProp L
    (evenEulerCharProp_biprod_shift_one X)
  let r : Retract (L.obj X) (L.obj (X ⊞ X⟦(1 : ℤ)⟧)) :=
    { i := L.map biprod.inl, r := L.map biprod.fst,
      retract := by rw [← L.map_comp, biprod.inl_fst, L.map_id] }
  exact (hZ.of_mono r.i).of_iso (L.objObjPreimageIso Y).symm

/-- Because every object of `evenEulerCharProp.trW.Localization` is zero, the localized category
is essentially small in universe `0`. -/
instance instEssentiallySmallLocalizationEvenEulerCharProp :
    EssentiallySmall.{0} evenEulerCharProp.trW.Localization :=
  (essentiallySmall_iff _).mpr
    ⟨@small_subsingleton _ ⟨fun x y ↦ _root_.Quotient.inductionOn₂ x y fun A B ↦
        congr_toSkeleton_of_iso ((isZero_localization_evenEulerCharProp A).iso
          (isZero_localization_evenEulerCharProp B))⟩,
      ⟨fun A _ ↦ @small_subsingleton _
        ⟨fun f g ↦ (isZero_localization_evenEulerCharProp A).eq_of_src f g⟩⟩⟩

/-- **Thomason's counterexample, Part (2b)**: `TauCeti.TriangulatedK0.{0}` of the Verdier
localization at `evenEulerCharProp` is subsingleton (trivial). -/
instance instSubsingletonTriangulatedK0EvenEulerCharProp :
    Subsingleton (TauCeti.TriangulatedK0.{0} evenEulerCharProp.trW.Localization) := by
  have h0 : (AddMonoidHom.id _ :
      TauCeti.TriangulatedK0.{0} evenEulerCharProp.trW.Localization →+ _) = 0 :=
    TauCeti.TriangulatedK0.hom_ext fun Y ↦
      TauCeti.TriangulatedK0.of_eq_zero_of_isZero (isZero_localization_evenEulerCharProp Y)
  exact ⟨fun x y ↦ (DFunLike.congr_fun h0 x).trans (DFunLike.congr_fun h0 y).symm⟩

/-- **Thomason's counterexample, Part (2c)**: `(TauCeti.TriangulatedK0.map L).ker = ⊤`. -/
theorem ker_map_evenEulerCharProp_eq_top :
    (TauCeti.TriangulatedK0.map.{0, 0} evenEulerCharProp.trW.Q).ker = ⊤ :=
  AddSubgroup.ext fun _ ↦
    ⟨fun _ ↦ AddSubgroup.mem_top _, fun _ ↦ AddMonoidHom.mem_ker.mpr (Subsingleton.elim _ _)⟩

/-- **Thomason's counterexample, Part (3)**: without thickness, `im(ι_*) < ker(L_*)`. -/
theorem range_map_evenEulerCharProp_lt_ker :
    (TauCeti.TriangulatedK0.map.{0, 0} evenEulerCharProp.ι).range <
      (TauCeti.TriangulatedK0.map.{0, 0} evenEulerCharProp.trW.Q).ker := by
  rw [ker_map_evenEulerCharProp_eq_top, lt_top_iff_ne_top]; intro htop
  let Q₀ :=
    (TauCeti.HomotopyCategory.Bounded.singleFunctor (_root_.FGModuleCat.{0} ℚ) 0).obj
      (_root_.FGModuleCat.of ℚ ℚ)
  have heven : ∀ x,
      Even (boundedEulerCharRat (TauCeti.TriangulatedK0.map.{0, 0} evenEulerCharProp.ι x)) :=
    fun x ↦ by
      induction x using TauCeti.TriangulatedK0.induction_on with
      | zero => simp
      | of K => rw [TauCeti.TriangulatedK0.map_of]; exact K.property
      | add _ _ ha hb => rw [map_add, map_add]; exact ha.add hb
      | neg _ ha => rw [map_neg, map_neg]; exact ha.neg
  obtain ⟨x, hx⟩ : TauCeti.TriangulatedK0.of.{0} Q₀ ∈
      (TauCeti.TriangulatedK0.map.{0, 0} evenEulerCharProp.ι).range :=
    htop.symm ▸ AddSubgroup.mem_top _
  have hQ₀ := hx ▸ heven x
  rw [boundedEulerCharRat_of_singleFunctor_zero,
    show Module.finrank ℚ (_root_.FGModuleCat.of ℚ ℚ) = 1 from Module.finrank_self ℚ,
    Nat.cast_one] at hQ₀
  exact Int.not_even_one hQ₀

end PaperLib.CategoryTheory.HomotopyCategory.Bounded

/-! ### Happel–Heller Frobenius stable category sequence -/

namespace PaperLib.CategoryTheory.Quotient

/-- Any quotient category of a `w`-essentially small category by a morphism relation is
`w`-essentially small (including Happel's projective stable category). -/
scoped instance instEssentiallySmall {C : Type u} [Category.{v} C] (r : HomRel C)
    [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} (_root_.CategoryTheory.Quotient r) :=
  (essentiallySmall_iff _).mpr
    ⟨small_of_surjective (_root_.CategoryTheory.Quotient.functor r).mapSkeleton_surjective,
      inferInstance⟩

end PaperLib.CategoryTheory.Quotient

namespace PaperLib.ExactStructure

open TauCeti.ExactStructure
open scoped PaperLib.CategoryTheory.Quotient

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] [EssentiallySmall.{w} C]

/-- The canonical homomorphism `j_* : K_0^⊕(P_pi(E)) →+ K_0^ex(E)`. -/
noncomputable def fromProjectiveInjectiveSplitK0 (E : TauCeti.ExactStructure C) :
    SplitK0 E.ProjectiveInjective →+ ExactK0 E :=
  (ExactK0.fromSplit E).comp (SplitK0.map E.projectiveInjective.ι)

/-- Definitional unfolding of `PaperLib.ExactStructure.fromProjectiveInjectiveSplitK0`. -/
theorem fromProjectiveInjectiveSplitK0_def (E : TauCeti.ExactStructure C) :
    fromProjectiveInjectiveSplitK0 E =
      (ExactK0.fromSplit E).comp (SplitK0.map E.projectiveInjective.ι) :=
  SplitK0.hom_ext fun P ↦ by simp [fromProjectiveInjectiveSplitK0]

@[simp, grind =]
theorem fromProjectiveInjectiveSplitK0_of (E : TauCeti.ExactStructure C)
    (P : E.ProjectiveInjective) :
    fromProjectiveInjectiveSplitK0 E (SplitK0.of P) = ExactK0.of P.obj := by
  simp [fromProjectiveInjectiveSplitK0]

namespace IsFrobenius

variable {E : TauCeti.ExactStructure C} (hE : E.IsFrobenius)

private noncomputable def toStableK0Invariant :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    ExactK0.AdditiveInvariant E (TauCeti.TriangulatedK0 E.ProjectiveStableCategory) :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  { obj := fun X ↦ TauCeti.TriangulatedK0.of (E.projectiveStableFunctor.obj X)
    map_conflation := fun {S} hS ↦ by
      have hT : hE.stableConflationTriangle S hS ∈ distTriang E.ProjectiveStableCategory := by
        rw [hE.stablePretriangulated_distinguishedTriangles]
        exact hE.stableConflationTriangle_mem S hS
      have hrel := TauCeti.TriangulatedK0.of_distTriang hT
      rwa [hE.stableConflationTriangle_obj₁, hE.stableConflationTriangle_obj₂,
        hE.stableConflationTriangle_obj₃] at hrel }

/-- The canonical homomorphism `q_* : K_0^ex(E) →+ K_0^△(C̲)` induced by Happel's projective
stable quotient functor of a Frobenius exact structure `E`. -/
noncomputable def toStableK0 :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    ExactK0 E →+ TauCeti.TriangulatedK0 E.ProjectiveStableCategory :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  ExactK0.lift (toStableK0Invariant hE)

@[simp]
theorem toStableK0_of (X : C) :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    toStableK0 hE (ExactK0.of X) =
      TauCeti.TriangulatedK0.of (E.projectiveStableFunctor.obj X) :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  ExactK0.lift_of (toStableK0Invariant hE) X

/-- **Happel–Heller Frobenius sequence, Part (1)**:
`PaperLib.ExactStructure.IsFrobenius.toStableK0 hE` is surjective. -/
theorem toStableK0_surjective :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    Function.Surjective (toStableK0 hE) := by
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  exact TauCeti.TriangulatedK0.surjective_of_forall_of_mem_range fun ⟨X⟩ ↦
    ⟨ExactK0.of X, toStableK0_of hE X⟩

private lemma range_fromProjectiveInjectiveSplitK0_le_ker :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    (fromProjectiveInjectiveSplitK0 E).range ≤ (toStableK0 hE).ker :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  range_le_ker_of_comp_eq_zero <| SplitK0.hom_ext fun P ↦ by
    rw [AddMonoidHom.comp_apply, fromProjectiveInjectiveSplitK0_of E, toStableK0_of hE,
      AddMonoidHom.zero_apply]
    exact TauCeti.TriangulatedK0.of_eq_zero_of_isZero
      ((hE.isZero_projectiveStableFunctor_obj_iff P.obj).mpr P.property)

include hE in
private lemma quotient_mk_of_eq_of_stable_iso {X Y : C}
    (u : E.projectiveStableFunctor.obj X ≅ E.projectiveStableFunctor.obj Y) :
    (QuotientAddGroup.mk (ExactK0.of X) :
        ExactK0 E ⧸ (fromProjectiveInjectiveSplitK0 E).range) =
      QuotientAddGroup.mk (ExactK0.of Y) := by
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  obtain ⟨f, hf⟩ := E.projectiveStableFunctor.map_surjective u.hom
  have hiso : IsIso (E.projectiveStableFunctor.map f) := by rw [hf]; infer_instance
  have hT : hE.stableConeTriangle f ∈ distTriang E.ProjectiveStableCategory := by
    rw [hE.stablePretriangulated_distinguishedTriangles]; exact hE.stableConeTriangle_mem f
  have hiso₁ : IsIso (hE.stableConeTriangle f).mor₁ := by
    rw [hE.stableConeTriangle_eq_mk]; exact hiso
  have hz := (Triangle.isZero₃_iff_isIso₁ _ hT).mpr hiso₁; rw [hE.stableConeTriangle_obj₃] at hz
  have hconePI := (hE.isZero_projectiveStableFunctor_obj_iff _).mp hz
  have hinjPI : E.projectiveInjective (hE.suspensionInjective X) :=
    hE.projectiveInjective_eq_isProjective ▸ hE.isProjective_I (hE.suspensionPresentation X)
  have hrel := ExactK0.of_conflation (hE.conflation_cone f); rw [ExactK0.of_biprod] at hrel
  rw [QuotientAddGroup.eq, neg_add_eq_sub, show (ExactK0.of Y : ExactK0 E) - ExactK0.of X =
      ExactK0.of (hE.coneObj f) - ExactK0.of (hE.suspensionInjective X) by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (ExactK0.of Y), hrel, add_comm]]
  exact sub_mem ⟨SplitK0.of ⟨hE.coneObj f, hconePI⟩, fromProjectiveInjectiveSplitK0_of E _⟩
    ⟨SplitK0.of ⟨hE.suspensionInjective X, hinjPI⟩, fromProjectiveInjectiveSplitK0_of E _⟩

private noncomputable def fromStableK0Invariant :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    TauCeti.TriangulatedK0.AdditiveInvariant E.ProjectiveStableCategory
      (ExactK0 E ⧸ (fromProjectiveInjectiveSplitK0 E).range) :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  { obj := fun X ↦ QuotientAddGroup.mk (ExactK0.of X.as)
    map_distTriang := fun {T} hT ↦ by
      rw [hE.stablePretriangulated_distinguishedTriangles,
        hE.mem_stableDistinguishedTriangles_iff] at hT
      obtain ⟨S, hS, ⟨e⟩⟩ := hT
      let e₁ : E.projectiveStableFunctor.obj T.obj₁.as ≅ E.projectiveStableFunctor.obj S.X₁ :=
        Triangle.π₁.mapIso e ≪≫ eqToIso (hE.stableConflationTriangle_obj₁ S hS)
      let e₂ : E.projectiveStableFunctor.obj T.obj₂.as ≅ E.projectiveStableFunctor.obj S.X₂ :=
        Triangle.π₂.mapIso e ≪≫ eqToIso (hE.stableConflationTriangle_obj₂ S hS)
      let e₃ : E.projectiveStableFunctor.obj T.obj₃.as ≅ E.projectiveStableFunctor.obj S.X₃ :=
        Triangle.π₃.mapIso e ≪≫ eqToIso (hE.stableConflationTriangle_obj₃ S hS)
      rw [quotient_mk_of_eq_of_stable_iso hE e₁, quotient_mk_of_eq_of_stable_iso hE e₂,
        quotient_mk_of_eq_of_stable_iso hE e₃, ← QuotientAddGroup.mk_add,
        ExactK0.of_conflation hS] }

/-- **Happel–Heller Frobenius stable category isomorphism**: for a Frobenius exact structure `E`,
`(ExactK0 E ⧸ (PaperLib.ExactStructure.fromProjectiveInjectiveSplitK0 E).range) ≃+`
`TauCeti.TriangulatedK0 E.ProjectiveStableCategory`. -/
noncomputable def stableK0QuotientEquiv :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    (ExactK0 E ⧸ (fromProjectiveInjectiveSplitK0 E).range) ≃+
      TauCeti.TriangulatedK0 E.ProjectiveStableCategory :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  quotientEquivOfLift (fromProjectiveInjectiveSplitK0 E).range (toStableK0 hE)
    (range_fromProjectiveInjectiveSplitK0_le_ker hE)
    (TauCeti.TriangulatedK0.lift (fromStableK0Invariant hE))
    (ExactK0.hom_ext fun X ↦ by
      rw [AddMonoidHom.comp_apply, toStableK0_of hE, TauCeti.TriangulatedK0.lift_of]; rfl)
    (TauCeti.TriangulatedK0.hom_ext fun ⟨X⟩ ↦ by
      rw [AddMonoidHom.comp_apply, TauCeti.TriangulatedK0.lift_of, AddMonoidHom.id_apply]
      exact toStableK0_of hE X)

@[simp]
theorem stableK0QuotientEquiv_mk_of (X : C) :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    stableK0QuotientEquiv hE (QuotientAddGroup.mk (ExactK0.of X)) =
      TauCeti.TriangulatedK0.of (E.projectiveStableFunctor.obj X) :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  toStableK0_of hE X

@[simp]
theorem stableK0QuotientEquiv_symm_of_obj (X : C) :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    (stableK0QuotientEquiv hE).symm (TauCeti.TriangulatedK0.of (E.projectiveStableFunctor.obj X)) =
      QuotientAddGroup.mk (ExactK0.of X) := by
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  exact (stableK0QuotientEquiv hE).injective
    (by rw [AddEquiv.apply_symm_apply, stableK0QuotientEquiv_mk_of hE])

/-- **Happel–Heller Frobenius sequence, Part (2a)**:
`(PaperLib.ExactStructure.IsFrobenius.toStableK0 hE).ker =`
`(PaperLib.ExactStructure.fromProjectiveInjectiveSplitK0 E).range`. -/
theorem ker_toStableK0 :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    (toStableK0 hE).ker = (fromProjectiveInjectiveSplitK0 E).range :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  ker_eq_of_quotientEquiv (range_fromProjectiveInjectiveSplitK0_le_ker hE)
    (stableK0QuotientEquiv hE) (fun _ ↦ rfl)

/-- **Happel–Heller Frobenius sequence, Part (2b)**: exactness at `ExactK0 E`. -/
theorem exact_fromProjectiveInjectiveSplitK0_toStableK0 :
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    Function.Exact (fromProjectiveInjectiveSplitK0 E) (toStableK0 hE) :=
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  AddMonoidHom.exact_iff.mpr (ker_toStableK0 hE)

end IsFrobenius

end PaperLib.ExactStructure

/-! ### Non-vacuity witness: nontrivial stable `K₀` over $\mathbb{F}_2[\varepsilon]$ -/

namespace PaperLib.FGModuleCat

open TrivSqZeroExt DualNumber
open scoped PaperLib.CategoryTheory.Quotient

private instance : Finite (DualNumber (ZMod 2)) := inferInstanceAs (Finite (ZMod 2 × ZMod 2))

/-- `DualNumber (ZMod 2)` is a Noetherian ring since it is finite-dimensional over `ZMod 2`. -/
scoped instance instIsNoetherianRingDualNumberZModTwo : IsNoetherianRing (DualNumber (ZMod 2)) :=
  isNoetherian_of_tower (ZMod 2) inferInstance

private lemma isFrobeniusFunctional_dualNumberZModTwo :
    (TrivSqZeroExt.sndHom (ZMod 2) (ZMod 2) :
      DualNumber (ZMod 2) →ₗ[ZMod 2] ZMod 2).IsFrobeniusFunctional :=
  LinearMap.IsFrobeniusFunctional.of_left fun _ ha ↦
    TrivSqZeroExt.ext (by simpa [DualNumber.snd_mul] using ha DualNumber.eps) (by simpa using ha 1)

/-- The abelian category `FGModuleCat.{0} (DualNumber (ZMod 2))` of finite-dimensional modules
over `𝔽₂[ε]` carries a Frobenius canonical exact structure. -/
theorem dualNumberZModTwo_abelian_isFrobenius :
    (TauCeti.ExactStructure.abelian (_root_.FGModuleCat.{0} (DualNumber (ZMod 2)))).IsFrobenius :=
  _root_.FGModuleCat.abelian_isFrobenius (ZMod 2)
    isFrobeniusFunctional_dualNumberZModTwo.moduleInjective_self
    isFrobeniusFunctional_dualNumberZModTwo.moduleInjective_op_self

private lemma finite_fgModuleCat_dualNumberZModTwo
    (M : _root_.FGModuleCat.{0} (DualNumber (ZMod 2))) : Finite M :=
  let ⟨_, f, hf⟩ := Module.Finite.exists_fin' (DualNumber (ZMod 2)) M; Finite.of_surjective f hf

private lemma ker_eps_eq_range_eps_free (n : ℕ) :
    LinearMap.ker (LinearMap.lsmul (DualNumber (ZMod 2)) (Fin n → DualNumber (ZMod 2)) ε) =
      LinearMap.range (LinearMap.lsmul (DualNumber (ZMod 2)) (Fin n → DualNumber (ZMod 2)) ε) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, LinearMap.mem_range]
  refine ⟨fun hx ↦ ⟨fun i ↦ inl (x i).snd, funext fun i ↦ ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hf : (x i).fst = 0 := by simpa [DualNumber.snd_mul] using congrArg snd (congrFun hx i)
    exact TrivSqZeroExt.ext
      (by change fst ((ε : DualNumber (ZMod 2)) * inl (snd (x i))) = fst (x i); simp [hf])
      (by change snd ((ε : DualNumber (ZMod 2)) * inl (snd (x i))) = snd (x i); simp)
  · subst hy; funext i; change (ε : DualNumber (ZMod 2)) * ((ε : DualNumber (ZMod 2)) * y i) = 0
    rw [← mul_assoc, DualNumber.eps_mul_eps, zero_mul]

private lemma card_eq_sq_of_projective_dualNumberZModTwo
    (P : _root_.FGModuleCat.{0} (DualNumber (ZMod 2))) [Projective P] :
    ∃ m : ℕ, Nat.card P = m * m := by
  let A := DualNumber (ZMod 2); have _ := _root_.FGModuleCat.moduleProjective_of_projective P
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A P
  obtain ⟨g, hgf⟩ := Module.projective_lifting_property f LinearMap.id hf
  let μP : P →ₗ[A] P := LinearMap.lsmul A P (ε : A)
  have hker_eq : LinearMap.ker μP = LinearMap.range μP := by
    refine le_antisymm (fun x hx ↦ ?_) (fun _ ⟨y, hy⟩ ↦ ?_)
    · have hgx : g x ∈ LinearMap.ker (LinearMap.lsmul A (Fin n → A) (ε : A)) := by
        rw [LinearMap.mem_ker] at hx ⊢
        change (ε : A) • g x = 0; rw [← map_smul, show (ε : A) • x = 0 from hx, map_zero]
      rw [ker_eps_eq_range_eps_free n] at hgx; obtain ⟨y, hy⟩ := hgx
      exact ⟨f y, (map_smul f ε y).symm.trans ((congrArg f hy).trans (LinearMap.congr_fun hgf x))⟩
    · subst hy; rw [LinearMap.mem_ker]; change (ε : A) • ((ε : A) • y) = 0
      rw [← mul_smul, DualNumber.eps_mul_eps]; exact zero_smul A y
  have hquot : Nat.card (P ⧸ (LinearMap.ker μP).toAddSubgroup) =
      Nat.card (LinearMap.ker μP).toAddSubgroup := by
    change Nat.card (P ⧸ LinearMap.ker μP) = Nat.card (LinearMap.ker μP)
    rw [Nat.card_congr μP.quotKerEquivRange.toEquiv, hker_eq]
  exact ⟨Nat.card (LinearMap.ker μP).toAddSubgroup,
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).trans (by rw [hquot])⟩

private noncomputable def twoAdicDimInvariant :
    ExactK0.AdditiveInvariant
      (TauCeti.ExactStructure.abelian (_root_.FGModuleCat.{0} (DualNumber (ZMod 2)))) ℤ where
  obj M := (multiplicity 2 (Nat.card M) : ℤ)
  map_conflation {S} hS := by
    have hcard := card_shortExact_fgModuleCat ((TauCeti.ExactStructure.abelian_conflation S).mp hS)
    have _ := finite_fgModuleCat_dualNumberZModTwo S.X₁
    have _ := finite_fgModuleCat_dualNumberZModTwo S.X₃
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [hcard, Nat.multiplicity_mul Nat.card_pos.ne' Nat.card_pos.ne', Nat.cast_add]

private noncomputable def f2EpsResidueFG : _root_.FGModuleCat.{0} (DualNumber (ZMod 2)) :=
  ⟨dualNumberResidue (ZMod 2), (ModuleCat.isFG_iff _).mpr inferInstance⟩

/-- **Non-vacuity witness for Happel–Heller**: over `𝔽₂[ε]`, Happel's projective stable category
has a nontrivial triangulated Grothendieck group (`K_0^△(stmod-𝔽₂[ε]) ≅ ℤ/2ℤ ≠ 0`). -/
theorem nontrivial_stableTriangulatedK0_dualNumberZModTwo :
    let hE := dualNumberZModTwo_abelian_isFrobenius
    let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    Nontrivial
      (TauCeti.TriangulatedK0.{0}
        (TauCeti.ExactStructure.abelian
          (_root_.FGModuleCat.{0} (DualNumber (ZMod 2)))).ProjectiveStableCategory) := by
  let E := TauCeti.ExactStructure.abelian (_root_.FGModuleCat.{0} (DualNumber (ZMod 2)))
  let hE := dualNumberZModTwo_abelian_isFrobenius
  let _ := hE.stableHasShift; let _ := hE.stableShiftFunctor_additive
  let _ := hE.stablePretriangulated
  refine ⟨⟨TauCeti.TriangulatedK0.of.{0}
    (E.projectiveStableFunctor.obj f2EpsResidueFG), 0, fun hzero ↦ ?_⟩⟩
  have hmem : ExactK0.of.{0} (E := E) f2EpsResidueFG ∈
      (PaperLib.ExactStructure.fromProjectiveInjectiveSplitK0 E).range := by
    rw [← PaperLib.ExactStructure.IsFrobenius.ker_toStableK0 hE, AddMonoidHom.mem_ker,
      PaperLib.ExactStructure.IsFrobenius.toStableK0_of hE]; exact hzero
  let ν : ExactK0.{0} E →+ ℤ := ExactK0.lift twoAdicDimInvariant
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : ∀ z, Even (ν (PaperLib.ExactStructure.fromProjectiveInjectiveSplitK0 E z)) :=
    fun z ↦ by
      induction z using SplitK0.induction_on with
      | zero => simp
      | of P =>
        rw [PaperLib.ExactStructure.fromProjectiveInjectiveSplitK0_of E]
        have hproj : Projective P.obj := (TauCeti.ExactStructure.abelian_isProjective_iff P.obj).mp
          ((E.projectiveInjective_iff P.obj).mp P.property).1
        obtain ⟨m, hm⟩ := @card_eq_sq_of_projective_dualNumberZModTwo P.obj hproj
        have _ := finite_fgModuleCat_dualNumberZModTwo P.obj
        have hm0 : m ≠ 0 := fun hm0 ↦ lt_irrefl 0
          (by have hpos : 0 < Nat.card P.obj := Nat.card_pos; rwa [hm, hm0, mul_zero] at hpos)
        have hνP : ν (ExactK0.of.{0} (E := E) P.obj) = (multiplicity 2 (Nat.card P.obj) : ℤ) :=
          ExactK0.lift_of twoAdicDimInvariant P.obj
        rw [hνP, hm, Nat.multiplicity_mul hm0 hm0, Nat.cast_add]
        exact ⟨multiplicity 2 m, rfl⟩
      | add _ _ ha hb => rw [map_add, map_add]; exact ha.add hb
      | neg _ ha => rw [map_neg, map_neg]; exact ha.neg
  obtain ⟨z, hz⟩ := hmem; have hS := hz ▸ hodd z
  have hνS : ν (ExactK0.of.{0} (E := E) f2EpsResidueFG) =
      (multiplicity 2 (Nat.card f2EpsResidueFG) : ℤ) :=
    ExactK0.lift_of twoAdicDimInvariant f2EpsResidueFG
  have hcard : Nat.card f2EpsResidueFG = 2 :=
    (Nat.card_congr (dualNumberResidueEquiv (ZMod 2)).toEquiv).trans (Nat.card_zmod 2)
  rw [hνS, hcard, Nat.Prime.multiplicity_self, Nat.cast_one] at hS
  exact Int.not_even_one hS

end PaperLib.FGModuleCat
