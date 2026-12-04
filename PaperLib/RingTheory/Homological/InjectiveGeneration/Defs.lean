module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Field.Opposite
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Module.Injective.DivisionRing

/-!
# Size-Indexed Localizing Closures and Injective Generation of Derived Categories

This module introduces universe-polymorphic localizing closures
`PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize` in pretriangulated categories,
defines left and right injective generation (`PaperLib.DerivedCategory.InjectivesGenerateLeft` and
`PaperLib.DerivedCategory.InjectivesGenerate`) of the unbounded derived category of modules over
an associative ring, and establishes Rickard's foundational generation criteria under standard Lean
axioms:

* Coproducts in `DerivedCategory (ModuleCat.{u} R)` and preservation of coproducts by
  `DerivedCategory.Q` and by `Functor.mapDerivedCategory` for exact coproduct-preserving functors.
* Milnor's sequential-colimit closure for sequential diagrams of cochain complexes whose cocone
  legs are eventually degreewise isomorphisms.
* Closure of triangulated isomorphism-closed countable-coproduct-closed properties under bounded
  complexes, bounded-above complexes, and periodic short exact sequences `0 ⟶ X ⟶ W ⟶ X ⟶ 0`
  (Rickard 2019, Proposition 2.1(h)).
* Generation of the entire unbounded derived category from degree-zero stalk complexes `M[0]` via
  canonical truncations (Rickard 2019, Proposition 2.1(e)), yielding
  `PaperLib.DerivedCategory.injectivesGenerateLeft_iff_forall_single`.
* Pullback of localizing closures along exact coproduct-preserving module functors, ring-isomorphism
  invariance `PaperLib.RingEquiv.injectivesGenerateLeft_iff` across arbitrary derived-category
  localization universes, opposite-ring duality, and injective generation over division rings.

## Main definitions

* `PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize`: size-indexed localizing
  closure of an object property in a pretriangulated category.
* `PaperLib.DerivedCategory.isInjectiveSingle`: object property of complexes isomorphic to `I[0]`
  for an injective left `R`-module `I`.
* `PaperLib.DerivedCategory.InjectivesGenerateLeft`,
  `PaperLib.DerivedCategory.InjectivesGenerate`: left and right injective generation of
  `DerivedCategory (ModuleCat.{u} R)`.

## Main results

* `PaperLib.CategoryTheory.ObjectProperty.prop_localizingClosureOfSize_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.le_localizingClosureOfSize`,
  `PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize_le`,
  `PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize_le_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize_eq_localizingClosure`: basic
  closure, universal property, and universe-matching characterization of `localizingClosureOfSize`.
* `PaperLib.DerivedCategory.mem_of_eventually_isIso_cocone`,
  `PaperLib.DerivedCategory.mem_of_bounded`, `PaperLib.DerivedCategory.mem_of_bounded_above`,
  `PaperLib.DerivedCategory.mem_of_periodic_shortExact`,
  `PaperLib.DerivedCategory.forall_of_forall_single`,
  `PaperLib.DerivedCategory.injectivesGenerateLeft_iff_forall_single`: Milnor sequential closure
  and Rickard's bounded-above, periodic, and stalk generation theorems.
* `PaperLib.DerivedCategory.isClosedUnderColimitsOfShape_inverseImage_mapDerivedCategory`,
  `PaperLib.DerivedCategory.localizingClosureOfSize_single_map_of_injectivesGenerateLeft`,
  `PaperLib.RingEquiv.injectivesGenerateLeft_iff`, `PaperLib.RingEquiv.injectivesGenerate_iff`,
  `PaperLib.DerivedCategory.injectivesGenerate_op_iff`,
  `PaperLib.DerivedCategory.injectivesGenerateLeft_of_divisionRing`,
  `PaperLib.DerivedCategory.injectivesGenerate_of_divisionRing`: functorial pullback,
  ring-isomorphism invariance, and division-ring base cases.

## References

* Jeremy Rickard, *Unbounded derived categories and the finitistic dimension conjecture*,
  Adv. Math. **354** (2019), 106735, DOI `10.1016/j.aim.2019.106735`.
* Charles A. Weibel, *The K-book: an introduction to algebraic K-theory*, AMS, 2013,
  ISBN `978-0-8218-9132-2`.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated ZeroObject
open scoped DirectSum

universe w w₁ w₂ v' u' u

namespace PaperLib

/-! ### 1. Universe-polymorphic localizing closure -/

namespace CategoryTheory.ObjectProperty

section LocalizingOfSize

variable {C : Type u'} [Category.{v'} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The `w`-sized localizing closure of `P`: the smallest isomorphism-closed triangulated
subcategory of `C` containing `P` and closed under coproducts indexed by types in `Type w`. -/
def localizingClosureOfSize (P : ObjectProperty C) : ObjectProperty C :=
  ⨅ (Q : ObjectProperty C) (_ : P ≤ Q) (_ : Q.IsTriangulated) (_ : Q.IsClosedUnderIsomorphisms)
    (_ : ∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)), Q

/-- Definitional unfolding of `PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize`. -/
theorem localizingClosureOfSize_def (P : ObjectProperty C) :
    localizingClosureOfSize.{w} P =
      ⨅ (Q : ObjectProperty C) (_ : P ≤ Q) (_ : Q.IsTriangulated) (_ : Q.IsClosedUnderIsomorphisms)
        (_ : ∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)), Q := by
  rfl

/-- An object lies in `localizingClosureOfSize.{w} P` if and only if it lies in every
isomorphism-closed triangulated subcategory containing `P` and closed under `Type w`-indexed
coproducts. -/
theorem prop_localizingClosureOfSize_iff (P : ObjectProperty C) (X : C) :
    localizingClosureOfSize.{w} P X ↔
      ∀ Q : ObjectProperty C, P ≤ Q → Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
        (∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)) → Q X := by
  simp [localizingClosureOfSize]

/-- `P` is contained in its `w`-sized localizing closure. -/
theorem le_localizingClosureOfSize (P : ObjectProperty C) :
    P ≤ localizingClosureOfSize.{w} P :=
  fun X hX ↦ (prop_localizingClosureOfSize_iff.{w} P X).2 fun _ hPQ _ _ _ ↦ hPQ X hX

/-- Least-upper-bound eliminator for `localizingClosureOfSize.{w} P`. -/
theorem localizingClosureOfSize_le {P Q : ObjectProperty C} [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (h : P ≤ Q) : localizingClosureOfSize.{w} P ≤ Q :=
  fun X hX ↦ (prop_localizingClosureOfSize_iff.{w} P X).1 hX Q h
    inferInstance inferInstance inferInstance

/-- Universal property of `localizingClosureOfSize.{w} P`. -/
@[simp, grind =]
theorem localizingClosureOfSize_le_iff {P Q : ObjectProperty C} [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)] :
    localizingClosureOfSize.{w} P ≤ Q ↔ P ≤ Q :=
  ⟨(le_localizingClosureOfSize.{w} P).trans, localizingClosureOfSize_le.{w}⟩

/-- `localizingClosureOfSize.{w} P` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsLocalizingClosureOfSize (P : ObjectProperty C) :
    (localizingClosureOfSize.{w} P).IsClosedUnderIsomorphisms where
  of_iso e hX := (prop_localizingClosureOfSize_iff.{w} P _).2 fun Q hPQ _ _ _ ↦
    Q.prop_of_iso e ((prop_localizingClosureOfSize_iff.{w} P _).1 hX Q hPQ ‹_› ‹_› ‹_›)

/-- `localizingClosureOfSize.{w} P` is a triangulated subcategory of `C`. -/
instance instIsTriangulatedLocalizingClosureOfSize (P : ObjectProperty C) :
    (localizingClosureOfSize.{w} P).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, (prop_localizingClosureOfSize_iff.{w} P _).2 fun Q _ _ _ _ ↦
    Q.prop_of_isZero (isZero_zero C)⟩
  isStableUnderShiftBy a :=
    ⟨fun X hX ↦ (prop_localizingClosureOfSize_iff.{w} P _).2 fun Q hPQ _ _ _ ↦
      Q.le_shift a X ((prop_localizingClosureOfSize_iff.{w} P _).1 hX Q hPQ ‹_› ‹_› ‹_›)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    (prop_localizingClosureOfSize_iff.{w} P _).2 fun Q hPQ _ _ _ ↦
      Q.ext_of_isTriangulatedClosed₂ T hT
        ((prop_localizingClosureOfSize_iff.{w} P _).1 h₁ Q hPQ ‹_› ‹_› ‹_›)
        ((prop_localizingClosureOfSize_iff.{w} P _).1 h₃ Q hPQ ‹_› ‹_› ‹_›)

/-- `localizingClosureOfSize.{w} P` is closed under colimits of shape `Discrete J` for every
`J : Type w`. -/
instance instIsClosedUnderDiscreteLocalizingClosureOfSize
    (P : ObjectProperty C) (J : Type w) :
    (localizingClosureOfSize.{w} P).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := fun _ ⟨h⟩ ↦ (prop_localizingClosureOfSize_iff.{w} P _).2 fun _ hPQ _ _ _ ↦
    (h.ofLE (localizingClosureOfSize_le.{w} hPQ)).prop

/-- `localizingClosureOfSize.{w} P` is closed under countable coproducts (`Discrete ℕ`). -/
instance instIsClosedUnderNatLocalizingClosureOfSize (P : ObjectProperty C) :
    (localizingClosureOfSize.{w} P).IsClosedUnderColimitsOfShape (Discrete ℕ) :=
  have : (localizingClosureOfSize.{w} P).IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ)) :=
    inferInstance
  .of_equivalence (Discrete.equivalence Equiv.ulift.{w})

/-- When `C` admits countable coproducts, `localizingClosureOfSize.{w} P` is closed under retracts
by the Eilenberg swindle. -/
instance instIsStableUnderRetractsLocalizingClosureOfSize
    (P : ObjectProperty C) [HasCoproductsOfShape ℕ C] :
    (localizingClosureOfSize.{w} P).IsStableUnderRetracts :=
  (localizingClosureOfSize.{w} P).isStableUnderRetracts_of_isClosedUnderCoproducts_nat

/-- Monotonicity of `localizingClosureOfSize.{w}`. -/
theorem monotone_localizingClosureOfSize {P Q : ObjectProperty C} (h : P ≤ Q) :
    localizingClosureOfSize.{w} P ≤ localizingClosureOfSize.{w} Q :=
  localizingClosureOfSize_le.{w} (h.trans (le_localizingClosureOfSize.{w} Q))

/-- When the index universe coincides with the hom universe `v'` of `C`,
`localizingClosureOfSize.{v'}` agrees with `ObjectProperty.localizingClosure`. -/
@[simp, grind =]
theorem localizingClosureOfSize_eq_localizingClosure (P : ObjectProperty C) :
    localizingClosureOfSize.{v'} P = P.localizingClosure :=
  le_antisymm
    (localizingClosureOfSize_le.{v'} P.le_localizingClosure)
    (P.localizingClosure_le (le_localizingClosureOfSize.{v'} P))

end LocalizingOfSize

end CategoryTheory.ObjectProperty

/-! ### 2. Coproducts in `DerivedCategory` and injective generation predicates -/

namespace DerivedCategory

open _root_.DerivedCategory

section PrivateCoproducts

private lemma quotient_map_cofan_ext {J : Type*} {A : Type*} [Category* A] [Preadditive A]
    [HasCoproductsOfShape J A] {X : J → CochainComplex A ℤ} {g_inj : ∀ j : J, X j ⟶ ∐ X}
    (hc : IsColimit (Cofan.mk (∐ X) g_inj)) {N : CochainComplex A ℤ} {f g : ∐ X ⟶ N}
    (hfg : ∀ j : J, (HomotopyCategory.quotient A (.up ℤ)).map (g_inj j ≫ f) =
      (HomotopyCategory.quotient A (.up ℤ)).map (g_inj j ≫ g)) :
    (HomotopyCategory.quotient A (.up ℤ)).map f =
      (HomotopyCategory.quotient A (.up ℤ)).map g := by
  have hhom : ∀ j : J, Nonempty (Homotopy (g_inj j ≫ (f - g)) 0) := fun j ↦
    ⟨HomotopyCategory.homotopyOfEq _ _
      (by rw [Preadditive.comp_sub, Functor.map_sub, Functor.map_zero, hfg j, sub_self])⟩
  let H : ∀ j : J, Homotopy (g_inj j ≫ (f - g)) 0 := fun j ↦ (hhom j).some
  have evalIsColim : ∀ n : ℤ, IsColimit (Cofan.mk ((∐ X).X n) fun j ↦ (g_inj j).f n) := fun n ↦
    isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval A (.up ℤ) n) X g_inj hc
  let h : ∀ n : ℤ, (∐ X).X (n + 1) ⟶ N.X n := fun n ↦
    Cofan.IsColimit.desc (evalIsColim (n + 1)) fun j ↦ (H j).hom (n + 1) n
  have hfac : ∀ (j : J) (n : ℤ), (g_inj j).f (n + 1) ≫ h n = (H j).hom (n + 1) n := fun j n ↦
    Cofan.IsColimit.fac (evalIsColim (n + 1)) _ j
  have htot : Homotopy (f - g) 0 := Homotopy.mkCochainComplexInt (f - g) h fun n ↦
    Cofan.IsColimit.hom_ext (evalIsColim (n + 1)) _ _ fun j ↦ by
      have hc_j := (H j).comm (n + 1)
      rw [dNext_eq _ (ComplexShape.up_mk (n + 1) (n + 1 + 1) rfl),
        prevD_eq _ (ComplexShape.up_mk n (n + 1) rfl), HomologicalComplex.zero_f, add_zero,
        HomologicalComplex.comp_f] at hc_j
      dsimp [cofan_mk_inj]
      rw [Preadditive.comp_add, ← assoc, (g_inj j).comm (n + 1) (n + 1 + 1), assoc,
        hfac j (n + 1), ← assoc, hfac j n]
      exact hc_j
  rw [← sub_eq_zero, ← Functor.map_sub, HomotopyCategory.eq_of_homotopy _ _ htot,
    Functor.map_zero]

private theorem preservesColimitsOfShape_quotient {J : Type*} {A : Type*} [Category* A]
    [Preadditive A] [HasCoproductsOfShape J A] :
    PreservesColimitsOfShape (Discrete J) (HomotopyCategory.quotient A (.up ℤ)) := by
  let Q₀ : CochainComplex A ℤ ⥤ HomotopyCategory A (.up ℤ) := HomotopyCategory.quotient A (.up ℤ)
  have hX : ∀ X : J → CochainComplex A ℤ, PreservesColimit (Discrete.functor X) Q₀ := fun X ↦ by
    have hc : IsColimit (Cofan.mk (∐ X) (Sigma.ι X)) := coproductIsCoproduct X
    refine preservesColimit_of_preserves_colimit_cocone hc
      ((isColimitMapCoconeCofanMkEquiv Q₀ X (Sigma.ι X)).symm ?_)
    refine Cofan.IsColimit.mk _
      (fun s ↦ by
        have hspt : Q₀.obj s.pt.as = s.pt := by cases s.pt; rfl
        exact Q₀.map (Sigma.desc fun j ↦
          (Q₀.map_surjective (s.inj j ≫ eqToHom hspt.symm)).choose) ≫ eqToHom hspt)
      (fun s j ↦ ?_) (fun s m hm ↦ ?_)
    · have hspt : Q₀.obj s.pt.as = s.pt := by cases s.pt; rfl
      rw [cofan_mk_inj, ← assoc, ← Q₀.map_comp, Sigma.ι_comp_desc,
        (Q₀.map_surjective (s.inj j ≫ eqToHom hspt.symm)).choose_spec,
        assoc, eqToHom_trans, eqToHom_refl, comp_id]
    · have hspt : Q₀.obj s.pt.as = s.pt := by cases s.pt; rfl
      obtain ⟨m₀, hm₀⟩ := Q₀.map_surjective (m ≫ eqToHom hspt.symm)
      rw [← cancel_mono (eqToHom hspt.symm), ← hm₀, assoc, eqToHom_trans, eqToHom_refl, comp_id]
      refine quotient_map_cofan_ext hc fun j ↦ ?_
      have hmj := hm j; rw [cofan_mk_inj] at hmj
      rw [Q₀.map_comp, hm₀, ← assoc, hmj, Sigma.ι_comp_desc,
        (Q₀.map_surjective (s.inj j ≫ eqToHom hspt.symm)).choose_spec]
  exact preservesColimitsOfShape_of_discrete Q₀

private theorem hasCoproductsOfShape_homotopyCategory {J : Type*} {A : Type*} [Category* A]
    [Preadditive A] [HasCoproductsOfShape J A] :
    HasCoproductsOfShape J (HomotopyCategory A (.up ℤ)) where
  has_colimit F := by
    have : PreservesColimitsOfShape (Discrete J) (HomotopyCategory.quotient A (.up ℤ)) :=
      preservesColimitsOfShape_quotient
    choose X hX using fun j : J ↦ HomotopyCategory.quotient_obj_surjective (F.obj ⟨j⟩)
    have : HasColimitsOfShape (Discrete J) (CochainComplex A ℤ) := inferInstance
    have eF : F ≅ Discrete.functor X ⋙ HomotopyCategory.quotient A (.up ℤ) :=
      Discrete.natIso fun ⟨j⟩ ↦ eqToIso (hX j).symm
    exact hasColimit_of_iso eF

private lemma sigma_map_mem {C : Type*} [Category* C] (W : MorphismProperty C) (J : Type*)
    [W.IsStableUnderCoproductsOfShape J] {X₁ X₂ : J → C} [HasCoproduct X₁] [HasCoproduct X₂]
    (f : ∀ j : J, X₁ j ⟶ X₂ j) (hf : ∀ j : J, W (f j)) : W (Limits.Sigma.map f) :=
  MorphismProperty.IsStableUnderColimitsOfShape.condition (W := W) (Discrete.functor X₁)
    (Discrete.functor X₂) _ _ (coproductIsCoproduct X₁) (coproductIsCoproduct X₂)
    (Discrete.natTrans fun ⟨j⟩ ↦ f j) (fun ⟨j⟩ ↦ hf j) (Limits.Sigma.map f) (fun ⟨_⟩ ↦ by simp)

private theorem preservesCoproductsOfShape_of_rightFractions {C D : Type*} [Category* C]
    [Category* D] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasRightCalculusOfFractions] (J : Type*) [HasCoproductsOfShape J C]
    [W.IsStableUnderCoproductsOfShape J] :
    PreservesColimitsOfShape (Discrete J) L := by
  have hX : ∀ X : J → C, PreservesColimit (Discrete.functor X) L := fun X ↦ by
    refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
      ((isColimitMapCoconeCofanMkEquiv L X (Sigma.ι X)).symm ?_)
    have : L.EssSurj := Localization.essSurj L W
    let φ_of (s : Cofan fun j ↦ L.obj (X j)) (j : J) : W.RightFraction (X j) (L.objPreimage s.pt) :=
      (Localization.exists_rightFraction L W (s.inj j ≫ (L.objObjPreimageIso s.pt).inv)).choose
    have hφ_of (s : Cofan fun j ↦ L.obj (X j)) (j : J) :
        s.inj j ≫ (L.objObjPreimageIso s.pt).inv = (φ_of s j).map L (Localization.inverts L W) :=
      (Localization.exists_rightFraction L W (s.inj j ≫ (L.objObjPreimageIso s.pt).inv)).choose_spec
    refine Cofan.IsColimit.mk _
      (fun s ↦ by
        have : IsIso (L.map (Limits.Sigma.map fun j ↦ (φ_of s j).s)) :=
          Localization.inverts L W _
            (sigma_map_mem W J (fun j ↦ (φ_of s j).s) (fun j ↦ (φ_of s j).hs))
        exact inv (L.map (Limits.Sigma.map fun j ↦ (φ_of s j).s)) ≫
          L.map (Sigma.desc fun j ↦ (φ_of s j).f) ≫ (L.objObjPreimageIso s.pt).hom)
      (fun s j ↦ ?_) (fun s m hm ↦ ?_)
    · dsimp only [cofan_mk_inj]
      have : IsIso (L.map (Limits.Sigma.map fun k ↦ (φ_of s k).s)) :=
        Localization.inverts L W _
          (sigma_map_mem W J (fun k ↦ (φ_of s k).s) (fun k ↦ (φ_of s k).hs))
      have : IsIso (L.map (φ_of s j).s) := Localization.inverts L W _ (φ_of s j).hs
      rw [← cancel_mono (L.objObjPreimageIso s.pt).inv]
      simp only [assoc, Iso.hom_inv_id, comp_id]
      rw [hφ_of s j, ← cancel_epi (L.map (φ_of s j).s),
        MorphismProperty.RightFraction.map_s_comp_map]
      have hcomm : (φ_of s j).s ≫ Sigma.ι X j =
          Sigma.ι (fun k ↦ (φ_of s k).X') j ≫ Limits.Sigma.map (fun k ↦ (φ_of s k).s) := by simp
      rw [← L.map_comp_assoc, hcomm, L.map_comp_assoc, IsIso.hom_inv_id_assoc,
        ← L.map_comp, Sigma.ι_comp_desc]
    · let eY : L.obj (L.objPreimage s.pt) ≅ s.pt := L.objObjPreimageIso s.pt
      have : IsIso (L.map (Limits.Sigma.map fun k ↦ (φ_of s k).s)) :=
        Localization.inverts L W _
          (sigma_map_mem W J (fun k ↦ (φ_of s k).s) (fun k ↦ (φ_of s k).hs))
      obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction L W (m ≫ eY.inv)
      have : IsIso (L.map ψ.s) := Localization.inverts L W _ ψ.hs
      have hpull : ∀ k : J, ∃ (Z : C) (a : Z ⟶ (φ_of s k).X') (b : Z ⟶ ψ.X'),
          W (a ≫ (φ_of s k).s) ∧ (a ≫ (φ_of s k).s) ≫ Sigma.ι X k = b ≫ ψ.s ∧
            a ≫ (φ_of s k).f = b ≫ ψ.f := fun k ↦ by
        obtain ⟨rf, hrf⟩ := MorphismProperty.LeftFraction.exists_rightFraction
          (W := W) (MorphismProperty.LeftFraction.mk ((φ_of s k).s ≫ Sigma.ι X k) ψ.s ψ.hs)
        dsimp at hrf
        have heq_map : L.map (rf.s ≫ (φ_of s k).f) = L.map (rf.f ≫ ψ.f) := by
          have : IsIso (L.map rf.s) := Localization.inverts L W _ rf.hs
          have : IsIso (L.map (φ_of s k).s) := Localization.inverts L W _ (φ_of s k).hs
          have hmk := hm k; rw [cofan_mk_inj] at hmk
          have hmk' : L.map (Sigma.ι X k) ≫ (m ≫ eY.inv) = s.inj k ≫ eY.inv := by
            rw [← assoc, hmk]
          rw [hψ, hφ_of s k] at hmk'
          calc L.map (rf.s ≫ (φ_of s k).f)
              = L.map rf.s ≫ L.map (φ_of s k).s ≫ (φ_of s k).map L (Localization.inverts L W) := by
                  rw [MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp]
            _ = L.map (rf.s ≫ (φ_of s k).s ≫ Sigma.ι X k) ≫
                  ψ.map L (Localization.inverts L W) := by
                  rw [← hmk', L.map_comp, L.map_comp, assoc, assoc]
            _ = L.map rf.f ≫ L.map ψ.s ≫ ψ.map L (Localization.inverts L W) := by
                  rw [hrf, L.map_comp, assoc]
            _ = L.map (rf.f ≫ ψ.f) := by
                  rw [MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp]
        obtain ⟨Z, t, ht, htfac⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).mp heq_map
        exact ⟨Z, t ≫ rf.s, t ≫ rf.f,
          by rw [assoc]; exact W.comp_mem _ _ ht (W.comp_mem _ _ rf.hs (φ_of s k).hs),
          by simpa only [assoc] using t ≫= hrf, by simpa only [assoc] using htfac⟩
      choose Z a b hWab hcomm_s hcomm_f using hpull
      have : IsIso (L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s)) :=
        Localization.inverts L W _ (sigma_map_mem W J (fun k ↦ a k ≫ (φ_of s k).s) hWab)
      have eq_s : Limits.Sigma.map (fun k ↦ a k ≫ (φ_of s k).s) =
          Limits.Sigma.map a ≫ Limits.Sigma.map (fun k ↦ (φ_of s k).s) := by ext k; simp
      have eq_ψ : Limits.Sigma.map (fun k ↦ a k ≫ (φ_of s k).s) = Sigma.desc b ≫ ψ.s := by
        ext k; simp [hcomm_s k]
      have eq_f : Limits.Sigma.map a ≫ Sigma.desc (fun k ↦ (φ_of s k).f) = Sigma.desc b ≫ ψ.f := by
        ext k; simp [hcomm_f k]
      rw [← cancel_mono eY.inv, assoc, assoc, Iso.hom_inv_id, comp_id, hψ,
        ← cancel_epi (L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s))]
      calc L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s) ≫ ψ.map L (Localization.inverts L W)
          = L.map (Sigma.desc b) ≫ L.map ψ.s ≫ ψ.map L (Localization.inverts L W) := by
              rw [eq_ψ, L.map_comp, assoc]
        _ = L.map (Sigma.desc b ≫ ψ.f) := by
              rw [MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp]
        _ = L.map (Limits.Sigma.map a) ≫ L.map (Sigma.desc fun k ↦ (φ_of s k).f) := by
              rw [← eq_f, L.map_comp]
        _ = L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s) ≫
              inv (L.map (Limits.Sigma.map fun k ↦ (φ_of s k).s)) ≫
              L.map (Sigma.desc fun k ↦ (φ_of s k).f) := by
              rw [eq_s, L.map_comp, assoc, IsIso.hom_inv_id_assoc]
  exact preservesColimitsOfShape_of_discrete L

private lemma homotopyQuasiIso_isStableUnderCoproductsOfShape {C : Type*} [Category* C]
    [Abelian C] (J : Type*) [HasCoproductsOfShape J C] [HasExactColimitsOfShape (Discrete J) C] :
    (HomotopyCategory.quasiIso C (.up ℤ)).IsStableUnderCoproductsOfShape J := by
  let Q₀ := HomotopyCategory.quotient C (.up ℤ)
  have : PreservesColimitsOfShape (Discrete J) Q₀ := preservesColimitsOfShape_quotient
  have : HasCoproductsOfShape J (HomotopyCategory C (.up ℤ)) :=
    hasCoproductsOfShape_homotopyCategory
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ J fun X₁ X₂ _ _ f hf ↦ ?_
  choose K₁ hK₁ using fun j : J ↦ HomotopyCategory.quotient_obj_surjective (X₁ j)
  choose K₂ hK₂ using fun j : J ↦ HomotopyCategory.quotient_obj_surjective (X₂ j)
  let g : ∀ j : J, K₁ j ⟶ K₂ j := fun j ↦
    (Q₀.map_surjective (eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm)).choose
  have hg : ∀ j : J, Q₀.map (g j) = eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm := fun j ↦
    (Q₀.map_surjective (eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm)).choose_spec
  have hg_qiso : ∀ j : J, HomologicalComplex.quasiIso C (.up ℤ) (g j) := fun j ↦ by
    rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff, hg j]
    exact (HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (MorphismProperty.of_isIso _ _)
      ((HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (hf j) (MorphismProperty.of_isIso _ _))
  have hQ0Sg : HomotopyCategory.quasiIso C (.up ℤ) (Q₀.map (Limits.Sigma.map g)) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr <|
      MorphismProperty.IsStableUnderColimitsOfShape.condition
        (W := HomologicalComplex.quasiIso C (.up ℤ)) (Discrete.functor K₁) (Discrete.functor K₂) _ _
        (coproductIsCoproduct K₁) (coproductIsCoproduct K₂)
        (Discrete.natTrans fun ⟨j⟩ ↦ g j) (fun ⟨j⟩ ↦ hg_qiso j) (Limits.Sigma.map g)
        (fun ⟨_⟩ ↦ by simp)
  let e₁ : Q₀.obj (∐ K₁) ≅ ∐ X₁ :=
    PreservesCoproduct.iso Q₀ K₁ ≪≫ Sigma.mapIso fun j ↦ eqToIso (hK₁ j)
  let e₂ : Q₀.obj (∐ K₂) ≅ ∐ X₂ :=
    PreservesCoproduct.iso Q₀ K₂ ≪≫ Sigma.mapIso fun j ↦ eqToIso (hK₂ j)
  have hfac : Limits.Sigma.map f = e₁.inv ≫ Q₀.map (Limits.Sigma.map g) ≫ e₂.hom :=
    Sigma.hom_ext _ _ fun j ↦ by
      have h1 : Sigma.ι X₁ j ≫ e₁.inv = eqToHom (hK₁ j).symm ≫ Q₀.map (Sigma.ι K₁ j) := by
        simp [e₁, PreservesCoproduct.inv_hom]
      have h2 : Q₀.map (Sigma.ι K₂ j) ≫ e₂.hom = eqToHom (hK₂ j) ≫ Sigma.ι X₂ j := by
        rw [← cancel_mono e₂.inv, assoc, e₂.hom_inv_id, comp_id]
        simp [e₂, PreservesCoproduct.inv_hom]
      rw [Limits.Sigma.ι_map, reassoc_of% h1, ← Q₀.map_comp_assoc, Limits.Sigma.ι_map,
        Q₀.map_comp_assoc, hg j, assoc, assoc, h2]; simp
  rw [hfac]
  exact (HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (MorphismProperty.of_isIso _ _)
    ((HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ hQ0Sg (MorphismProperty.of_isIso _ _))

private theorem preservesColimitsOfShape_discrete_Q {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] (J : Type*) [HasCoproductsOfShape J C]
    [HasExactColimitsOfShape (Discrete J) C] :
    PreservesColimitsOfShape (Discrete J) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) := by
  have : PreservesColimitsOfShape (Discrete J) (HomotopyCategory.quotient C (.up ℤ)) :=
    preservesColimitsOfShape_quotient
  have : HasCoproductsOfShape J (HomotopyCategory C (.up ℤ)) :=
    hasCoproductsOfShape_homotopyCategory
  have : (HomotopyCategory.subcategoryAcyclic C).trW.IsStableUnderCoproductsOfShape J := by
    rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact homotopyQuasiIso_isStableUnderCoproductsOfShape J
  have : PreservesColimitsOfShape (Discrete J)
      (Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C) :=
    preservesCoproductsOfShape_of_rightFractions Qh (HomotopyCategory.subcategoryAcyclic C).trW J
  exact preservesColimitsOfShape_of_natIso (quotientCompQhIso C)

private theorem hasCoproductsOfShape_derivedCategory {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] (J : Type*) [HasCoproductsOfShape J C]
    [HasExactColimitsOfShape (Discrete J) C] :
    HasCoproductsOfShape J (DerivedCategory C) where
  has_colimit F := by
    have : PreservesColimitsOfShape (Discrete J) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
      preservesColimitsOfShape_discrete_Q J
    let X : J → CochainComplex C ℤ := fun j ↦ Q.objPreimage (F.obj ⟨j⟩)
    have eF : F ≅ Discrete.functor X ⋙ Q :=
      Discrete.natIso fun ⟨j⟩ ↦ (Q.objObjPreimageIso (F.obj ⟨j⟩)).symm
    exact hasColimit_of_iso eF

end PrivateCoproducts

section InjectiveSingleDefs

/-- The object property on `DerivedCategory (ModuleCat.{u} R)` cutting out complexes isomorphic to
`I[0]` for an injective left `R`-module `I`. -/
def isInjectiveSingle (R : Type u) [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
  fun X ↦ ∃ (I : ModuleCat.{u} R), Injective I ∧
    Nonempty (X ≅ (singleFunctor (ModuleCat.{u} R) 0).obj I)

/-- Definitional unfolding of `PaperLib.DerivedCategory.isInjectiveSingle`. -/
theorem isInjectiveSingle_def (R : Type u) [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    isInjectiveSingle R = fun X ↦ ∃ (I : ModuleCat.{u} R), Injective I ∧
      Nonempty (X ≅ (singleFunctor (ModuleCat.{u} R) 0).obj I) := by
  rfl

/-- Characterization of objects satisfying `PaperLib.DerivedCategory.isInjectiveSingle R`. -/
@[grind =]
theorem prop_isInjectiveSingle_iff {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (X : DerivedCategory (ModuleCat.{u} R)) :
    isInjectiveSingle R X ↔ ∃ (I : ModuleCat.{u} R), Injective I ∧
      Nonempty (X ≅ (singleFunctor (ModuleCat.{u} R) 0).obj I) :=
  Iff.rfl

/-- `isInjectiveSingle R` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsInjectiveSingle (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (isInjectiveSingle R).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨I, hI, ⟨eI⟩⟩ ↦ ⟨I, hI, ⟨e.symm ≪≫ eI⟩⟩

/-- Any injective `R`-module placed in degree `0` satisfies `isInjectiveSingle R`. -/
theorem isInjectiveSingle_single {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (I : ModuleCat.{u} R) [Injective I] :
    isInjectiveSingle R ((singleFunctor (ModuleCat.{u} R) 0).obj I) :=
  ⟨I, inferInstance, ⟨Iso.refl _⟩⟩

/-- Injectives generate the left derived category `DerivedCategory (ModuleCat.{u} R)` if the
`u`-sized localizing closure of injective stalk complexes `I[0]` is the whole derived category. -/
def InjectivesGenerateLeft (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] : Prop :=
  CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R) = ⊤

/-- Definitional unfolding of `PaperLib.DerivedCategory.InjectivesGenerateLeft`. -/
theorem injectivesGenerateLeft_def (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    InjectivesGenerateLeft R =
      (CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R) = ⊤) := by
  rfl

/-- Pointwise characterization of `PaperLib.DerivedCategory.InjectivesGenerateLeft R`. -/
@[grind =]
theorem injectivesGenerateLeft_iff (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    InjectivesGenerateLeft R ↔
      ∀ X : DerivedCategory (ModuleCat.{u} R),
        CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R) X := by
  rw [InjectivesGenerateLeft, eq_top_iff]
  exact ⟨fun h X ↦ h X trivial, fun h X _ ↦ h X⟩

/-- Injectives generate the right-module derived category of `R` (matching Rickard's `Mod-R`
convention) if injectives generate the left derived category of `Rᵐᵒᵖ`. -/
def InjectivesGenerate (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} Rᵐᵒᵖ)] : Prop :=
  InjectivesGenerateLeft Rᵐᵒᵖ

/-- Definitional unfolding of `PaperLib.DerivedCategory.InjectivesGenerate`. -/
theorem injectivesGenerate_def (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} Rᵐᵒᵖ)] :
    InjectivesGenerate R = InjectivesGenerateLeft Rᵐᵒᵖ := by
  rfl

/-- Right injective generation for `R` is equivalent to left injective generation for
`Rᵐᵒᵖ`. -/
@[simp, grind =]
theorem injectivesGenerate_iff_left_op (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} Rᵐᵒᵖ)] :
    InjectivesGenerate R ↔ InjectivesGenerateLeft Rᵐᵒᵖ :=
  Iff.rfl

end InjectiveSingleDefs

/-! ### 3. Milnor sequential-colimit closure -/

section MilnorClosure

variable {R : Type u} [Ring R]

private theorem milnor_shortExact_of_eventually_isIso
    (F : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (c : Cocone F)
    (hevent : ∀ i : ℤ, ∃ N : ℕ, ∀ m : ℕ, m ≥ N → IsIso ((c.ι.app m).f i)) :
    let Φ : ∐ (fun m : ℕ ↦ F.obj m) ⟶ ∐ (fun m : ℕ ↦ F.obj m) :=
      Sigma.desc fun m ↦
        Sigma.ι (fun k ↦ F.obj k) m - F.map (homOfLE (Nat.le_succ m)) ≫
          Sigma.ι (fun k ↦ F.obj k) (m + 1)
    let ψ : ∐ (fun m : ℕ ↦ F.obj m) ⟶ c.pt := Sigma.desc fun m ↦ c.ι.app m
    have hΦψ : Φ ≫ ψ = 0 := Sigma.hom_ext _ _ fun m ↦ by
      simp [Φ, ψ, Preadditive.sub_comp, c.w]
    (ShortComplex.mk Φ ψ hΦψ).ShortExact := by
  classical
  have : HasCoproductsOfShape ℕ (ModuleCat.{u} R) := hasCoproductsOfShape_of_small _ _
  intro Φ ψ hΦψ
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨N, hN⟩ := hevent i
  let ev := HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) i
  let M : ℕ → ModuleCat.{u} R := fun m ↦ (F.obj m).X i
  let e : (∐ (fun m : ℕ ↦ F.obj m)).X i ≅ ModuleCat.of R (⨁ m : ℕ, M m) :=
    PreservesCoproduct.iso ev (fun m : ℕ ↦ F.obj m) ≪≫ ModuleCat.coprodIsoDirectSum M
  have he_ι : ∀ m : ℕ, (Sigma.ι (fun k ↦ F.obj k) m).f i ≫ e.hom =
      ModuleCat.ofHom (DirectSum.lof R ℕ (fun k ↦ M k) m) := fun m ↦ by
    have h1 : ev.map (Sigma.ι (fun k ↦ F.obj k) m) ≫
        (PreservesCoproduct.iso ev (fun k ↦ F.obj k)).hom = Sigma.ι M m := by
      rw [← Iso.eq_comp_inv, PreservesCoproduct.inv_hom]
      exact (ι_comp_sigmaComparison ev (fun k ↦ F.obj k) m).symm
    change ev.map (Sigma.ι (fun k ↦ F.obj k) m) ≫
      (PreservesCoproduct.iso ev (fun k ↦ F.obj k)).hom ≫ (ModuleCat.coprodIsoDirectSum M).hom = _
    rw [← assoc, h1]
    exact ModuleCat.ι_coprodIsoDirectSum_hom M m
  let t (m n : ℕ) (h : m ≤ n) : M m ⟶ M n := (F.map (homOfLE h)).f i
  let φ_DS : ModuleCat.of R (⨁ m : ℕ, M m) ⟶ ModuleCat.of R (⨁ m : ℕ, M m) :=
    e.inv ≫ Φ.f i ≫ e.hom
  let ψ_DS : ModuleCat.of R (⨁ m : ℕ, M m) ⟶ c.pt.X i := e.inv ≫ ψ.f i
  have hφ_lof : ∀ (m : ℕ) (x : M m),
      φ_DS.hom (DirectSum.lof R ℕ (fun k ↦ M k) m x) =
        DirectSum.lof R ℕ (fun k ↦ M k) m x -
          DirectSum.lof R ℕ (fun k ↦ M k) (m + 1) ((t m (m + 1) (Nat.le_succ m)).hom x) := by
    intro m x
    have h1 : ModuleCat.ofHom (DirectSum.lof R ℕ (fun k ↦ M k) m) ≫ φ_DS =
        (Sigma.ι (fun k ↦ F.obj k) m ≫ Φ).f i ≫ e.hom := by
      simp [φ_DS, ← he_ι m]
    have h2 : (Sigma.ι (fun k ↦ F.obj k) m ≫ Φ).f i ≫ e.hom =
        ModuleCat.ofHom (DirectSum.lof R ℕ (fun k ↦ M k) m) -
          t m (m + 1) (Nat.le_succ m) ≫
            ModuleCat.ofHom (DirectSum.lof R ℕ (fun k ↦ M k) (m + 1)) := by
      rw [Sigma.ι_comp_desc]
      simp [Preadditive.sub_comp, he_ι, t]
    exact congrArg (fun f ↦ f.hom x) (h1.trans h2)
  have hψ_lof : ∀ (m : ℕ) (x : M m),
      ψ_DS.hom (DirectSum.lof R ℕ (fun k ↦ M k) m x) = ((c.ι.app m).f i).hom x := by
    intro m x
    have h1 : ModuleCat.ofHom (DirectSum.lof R ℕ (fun k ↦ M k) m) ≫ ψ_DS = (c.ι.app m).f i := by
      rw [← he_ι m, assoc, Iso.hom_inv_id_assoc]
      change (Sigma.ι (fun k ↦ F.obj k) m ≫ ψ).f i = _
      simp [ψ]
    exact congrArg (fun f ↦ f.hom x) h1
  have hφψ_DS : φ_DS ≫ ψ_DS = 0 := by
    simp only [φ_DS, ψ_DS, assoc, Iso.hom_inv_id_assoc]
    have h0 : Φ.f i ≫ ψ.f i = 0 := by rw [← HomologicalComplex.comp_f, hΦψ]; rfl
    rw [h0, comp_zero]
  let S_DS : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk φ_DS ψ_DS hφψ_DS
  have hS_DS : S_DS.ShortExact := by
    have hsum_single : ∀ z : ⨁ m : ℕ, M m,
        ∑ m ∈ z.support, DirectSum.lof R ℕ (fun k ↦ M k) m (z m) = z := fun z ↦
      DFinsupp.sum_single (f := z)
    have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ⨁ m : ℕ, M m) (k : ℕ),
        (∑ m ∈ s, f m) k = ∑ m ∈ s, f m k := fun s f k ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hcoord0 : ∀ z : ⨁ m : ℕ, M m, (φ_DS.hom z) 0 = z 0 := fun z ↦ by
      conv_lhs => rw [← hsum_single z]
      rw [map_sum, hsum_apply]
      have hterm : ∀ m : ℕ, (φ_DS.hom (DirectSum.lof R ℕ (fun k ↦ M k) m (z m))) 0 =
          if m = 0 then z 0 else 0 := fun m ↦ by
        rw [hφ_lof m (z m), DFinsupp.sub_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne (m + 1) 0 _ (Nat.succ_ne_zero m).symm, sub_zero]
        by_cases hm : m = 0
        · subst hm; simp
        · simp only [hm, ↓reduceIte]
          exact DirectSum.of_eq_of_ne (β := fun j ↦ M j) m 0 (z m) (Ne.symm hm)
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with h0
      · rfl
      · exact (DFinsupp.notMem_support_iff.mp h0).symm
    have hcoordS : ∀ (z : ⨁ m : ℕ, M m) (k : ℕ),
        (φ_DS.hom z) (k + 1) = z (k + 1) - (t k (k + 1) (Nat.le_succ k)).hom (z k) := fun z k ↦ by
      conv_lhs => rw [← hsum_single z]
      rw [map_sum, hsum_apply]
      have hterm : ∀ m : ℕ, (φ_DS.hom (DirectSum.lof R ℕ (fun k ↦ M k) m (z m))) (k + 1) =
          (if m = k + 1 then z (k + 1) else 0) -
            (if m = k then (t k (k + 1) (Nat.le_succ k)).hom (z k) else 0) := fun m ↦ by
        rw [hφ_lof m (z m), DFinsupp.sub_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
        congr 1
        · by_cases hm : m = k + 1
          · subst hm; simp
          · simp only [hm, ↓reduceIte]
            exact DirectSum.of_eq_of_ne (β := fun j ↦ M j) m (k + 1) (z m) (Ne.symm hm)
        · by_cases hm : m = k
          · subst hm; simp
          · simp only [hm, ↓reduceIte]
            exact DirectSum.of_eq_of_ne (m + 1) (k + 1) _ (by omega)
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      congr 1
      · split_ifs with h1
        · rfl
        · exact (DFinsupp.notMem_support_iff.mp h1).symm
      · split_ifs with h2
        · rfl
        · rw [DFinsupp.notMem_support_iff.mp h2, map_zero]
    have htelescope : ∀ (m K : ℕ) (h : m ≤ K) (x : M m),
        DirectSum.lof R ℕ (fun k ↦ M k) m x -
          DirectSum.lof R ℕ (fun k ↦ M k) K ((t m K h).hom x) ∈ LinearMap.range φ_DS.hom := by
      intro m K h
      induction h with
      | refl =>
        intro x
        have hid : t m m (le_refl m) = 𝟙 (M m) := by dsimp [t, M]; simp
        rw [hid]; simp
      | @step K h ih =>
        intro x
        have hcomp : t m (K + 1) (Nat.le_succ_of_le h) =
            t m K h ≫ t K (K + 1) (Nat.le_succ K) := by
          dsimp [t]
          rw [← HomologicalComplex.comp_f, ← F.map_comp]
          rfl
        have hstep : DirectSum.lof R ℕ (fun k ↦ M k) K ((t m K h).hom x) -
            DirectSum.lof R ℕ (fun k ↦ M k) (K + 1)
              ((t m (K + 1) (Nat.le_succ_of_le h)).hom x) ∈ LinearMap.range φ_DS.hom := by
          refine ⟨DirectSum.lof R ℕ (fun k ↦ M k) K ((t m K h).hom x), ?_⟩
          rw [hφ_lof K, hcomp]; rfl
        have hsum := Submodule.add_mem _ (ih x) hstep
        simpa [sub_add_sub_cancel] using hsum
    refine
      { exact := (S_DS.moduleCat_exact_iff).mpr fun z hz ↦ ?_
        mono_f := (ModuleCat.mono_iff_injective φ_DS).mpr ?_
        epi_g := (ModuleCat.epi_iff_surjective ψ_DS).mpr ?_ }
    · let K : ℕ := max N (z.support.sup id)
      have hK_le : ∀ m ∈ z.support, m ≤ K := fun m hm ↦
        le_trans (Finset.le_sup (f := id) hm) (le_max_right N _)
      let w' : M K := ∑ m ∈ z.support.attach, (t m.1 K (hK_le m.1 m.2)).hom (z m.1)
      have hdiff : z - DirectSum.lof R ℕ (fun k ↦ M k) K w' ∈ LinearMap.range φ_DS.hom := by
        have hz_eq : z = ∑ m ∈ z.support.attach,
            DirectSum.lof R ℕ (fun k ↦ M k) m.1 (z m.1) := by
          rw [Finset.sum_attach (s := z.support)
            (f := fun m ↦ DirectSum.lof R ℕ (fun k ↦ M k) m (z m))]
          exact (hsum_single z).symm
        have hw_eq : DirectSum.lof R ℕ (fun k ↦ M k) K w' =
            ∑ m ∈ z.support.attach, DirectSum.lof R ℕ (fun k ↦ M k) K
              ((t m.1 K (hK_le m.1 m.2)).hom (z m.1)) := by
          simp [w', map_sum]
        rw [hz_eq, hw_eq, ← Finset.sum_sub_distrib]
        exact Submodule.sum_mem _ fun m _ ↦ htelescope m.1 K (hK_le m.1 m.2) (z m.1)
      obtain ⟨u, hu⟩ := hdiff
      have hw0 : ((c.ι.app K).f i).hom w' = 0 := by
        rw [← hψ_lof K w']
        have hψu : ψ_DS.hom (φ_DS.hom u) = 0 := congrArg (fun f ↦ f.hom u) hφψ_DS
        rw [hu, map_sub, hz, zero_sub, neg_eq_zero] at hψu
        exact hψu
      have : IsIso ((c.ι.app K).f i) := hN K (le_max_left N _)
      have hw'_zero : w' = 0 := by
        have h1 := congrArg (inv ((c.ι.app K).f i)).hom hw0
        simpa using h1
      rw [hw'_zero, map_zero, sub_zero] at hu
      exact ⟨u, hu⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      ext m
      induction m with
      | zero => simpa [hcoord0 z] using congrArg (fun v : ⨁ k : ℕ, M k ↦ v 0) hz
      | succ k ih =>
        have hk := congrArg (fun v : ⨁ k : ℕ, M k ↦ v (k + 1)) hz
        rw [hcoordS z k, ih, DFinsupp.zero_apply, map_zero, sub_zero] at hk
        exact hk
    · intro y
      have : IsIso ((c.ι.app N).f i) := hN N (le_refl N)
      refine ⟨DirectSum.lof R ℕ (fun k ↦ M k) N ((inv ((c.ι.app N).f i)).hom y), ?_⟩
      rw [hψ_lof N]
      change (inv ((c.ι.app N).f i) ≫ (c.ι.app N).f i).hom y = y
      simp
  let eS : S_DS ≅ (ShortComplex.mk Φ ψ hΦψ).map ev :=
    ShortComplex.isoMk e.symm e.symm (Iso.refl _) (by simp [S_DS, φ_DS, ev])
      (by simp [S_DS, ψ_DS, ev])
  exact ShortComplex.shortExact_of_iso eS hS_DS

/-- **Milnor sequential-colimit closure** in `DerivedCategory (ModuleCat.{u} R)`: if `c` is a
cocone over `F : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ` whose legs are eventually isomorphisms in
each degree, and `P` is a triangulated, isomorphism-closed object property closed under countable
coproducts containing every `Q.obj (F.obj m)`, then `P (Q.obj c.pt)`. -/
theorem mem_of_eventually_isIso_cocone [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (F : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (c : Cocone F)
    (hevent : ∀ i : ℤ, ∃ N : ℕ, ∀ m : ℕ, m ≥ N → IsIso ((c.ι.app m).f i))
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (hF : ∀ m : ℕ, P (Q.obj (F.obj m))) :
    P (Q.obj c.pt) := by
  have : AB4OfSize.{0} (ModuleCat.{u} R) := AB4OfSize_shrink.{0, u} _
  have : HasCoproductsOfShape ℕ (ModuleCat.{u} R) := hasCoproductsOfShape_of_small _ _
  have : PreservesColimitsOfShape (Discrete ℕ)
      (Q : CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory (ModuleCat.{u} R)) :=
    preservesColimitsOfShape_discrete_Q ℕ
  have : HasCoproductsOfShape ℕ (DerivedCategory (ModuleCat.{u} R)) :=
    hasCoproductsOfShape_derivedCategory ℕ
  let Φ : ∐ (fun m : ℕ ↦ F.obj m) ⟶ ∐ (fun m : ℕ ↦ F.obj m) :=
    Sigma.desc fun m ↦
      Sigma.ι (fun k ↦ F.obj k) m - F.map (homOfLE (Nat.le_succ m)) ≫
        Sigma.ι (fun k ↦ F.obj k) (m + 1)
  let ψ : ∐ (fun m : ℕ ↦ F.obj m) ⟶ c.pt := Sigma.desc fun m ↦ c.ι.app m
  have hΦψ : Φ ≫ ψ = 0 := Sigma.hom_ext _ _ fun m ↦ by
    simp [Φ, ψ, Preadditive.sub_comp, c.w]
  have hSES : (ShortComplex.mk Φ ψ hΦψ).ShortExact :=
    milnor_shortExact_of_eventually_isIso F c hevent
  have hcop : P (∐ fun m : ℕ ↦ Q.obj (F.obj m)) :=
    P.prop_colimit (Discrete.functor fun m : ℕ ↦ Q.obj (F.obj m)) fun ⟨m⟩ ↦ hF m
  have hQcop : P (Q.obj (∐ fun m : ℕ ↦ F.obj m)) :=
    P.prop_of_iso (PreservesCoproduct.iso Q (fun m : ℕ ↦ F.obj m)).symm hcop
  exact P.ext_of_isTriangulatedClosed₃ (triangleOfSES hSES) (triangleOfSES_distinguished hSES)
    hQcop hQcop

end MilnorClosure

end DerivedCategory

/-! ### 4. Rickard's bounded-above, periodic, and stalk generation criteria -/

namespace DerivedCategory

open _root_.DerivedCategory

section RickardCriteria

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

private theorem mem_of_bounded_len (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    ∀ (k : ℕ) (C : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ),
      b - a < (k : ℤ) →
      (∀ i : ℤ, (i < a ∨ b < i) → IsZero (C.X i)) →
      (∀ i : ℤ, P ((singleFunctor (ModuleCat.{u} R) 0).obj (C.X i))) →
      P (Q.obj C)
  | 0, C, a, b, hba, hsupp, _ => by
      have hZ : IsZero C :=
        { unique_to := fun Y ↦ ⟨⟨0⟩, fun f ↦ by
            apply HomologicalComplex.hom_ext
            intro i
            exact (hsupp i (by omega)).eq_of_src _ _⟩
          unique_from := fun Y ↦ ⟨⟨0⟩, fun f ↦ by
            apply HomologicalComplex.hom_ext
            intro i
            exact (hsupp i (by omega)).eq_of_tgt _ _⟩ }
      exact P.prop_of_isZero (Q.map_isZero hZ)
  | k + 1, C, a, b, hba, hsupp, hX => by
      let emb := ComplexShape.embeddingUpIntGE (a + 1)
      let G := C.stupidTrunc emb
      let ι : G ⟶ C := C.ιStupidTrunc emb
      let S := ShortComplex.cokernelSequence ι
      have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact ι
      have hG_supp : ∀ i : ℤ, (i < a + 1 ∨ b < i) → IsZero (G.X i) := fun i hi ↦ by
        rcases hi with hlt | hgt
        · exact C.isZero_stupidTrunc_X emb i fun m hm ↦ by
            simp only [emb, ComplexShape.embeddingUpIntGE_f] at hm; omega
        · by_cases hex : ∃ m : ℕ, emb.f m = i
          · obtain ⟨m, hm⟩ := hex
            exact (hsupp i (Or.inr hgt)).of_iso (C.stupidTruncXIso emb hm)
          · exact C.isZero_stupidTrunc_X emb i fun m hm ↦ hex ⟨m, hm⟩
      have hG_X : ∀ i : ℤ, P ((singleFunctor (ModuleCat.{u} R) 0).obj (G.X i)) := fun i ↦ by
        by_cases hex : ∃ m : ℕ, emb.f m = i
        · obtain ⟨m, hm⟩ := hex
          exact P.prop_of_iso ((singleFunctor (ModuleCat.{u} R) 0).mapIso
            (C.stupidTruncXIso emb hm).symm) (hX i)
        · have hz : IsZero (G.X i) := C.isZero_stupidTrunc_X emb i fun m hm ↦ hex ⟨m, hm⟩
          exact P.prop_of_isZero ((singleFunctor (ModuleCat.{u} R) 0).map_isZero hz)
      have hPG : P (Q.obj G) :=
        mem_of_bounded_len P k G (a + 1) b (by omega) hG_supp hG_X
      have hCokGE : ∀ i < a, IsZero (S.X₃.X i) := by
        intro i hi
        have hSev := hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) i)
        have hCi : IsZero (C.X i) := hsupp i (Or.inl hi)
        have : Epi (S.g.f i) := hSev.epi_g
        exact hCi.of_epi (S.g.f i)
      have hCokLE : ∀ i > a, IsZero (S.X₃.X i) := by
        intro i hi
        have hSev := hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) i)
        have hIso_i : IsIso (ι.f i) := by
          refine C.isIso_ιStupidTrunc_f emb (i := (i - (a + 1)).natAbs) ?_
          simp only [emb, ComplexShape.embeddingUpIntGE_f]
          rw [Int.natAbs_of_nonneg (by omega)]
          omega
        let T := S.map (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) i)
        have : IsIso T.f := hIso_i
        have : Epi T.g := hSev.epi_g
        have hg0 : T.g = 0 := (cancel_epi T.f).mp (by simp [T.zero])
        exact (IsZero.iff_id_eq_zero _).mpr ((cancel_epi T.g).mp (by simp [hg0]))
      let eSingle : S.X₃ ≅ (HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) a).obj (S.X₃.X a) :=
        { hom := HomologicalComplex.mkHomToSingle (𝟙 _) fun i (hi : i + 1 = a) ↦
            (hCokGE i (by omega)).eq_of_src _ _
          inv := HomologicalComplex.mkHomFromSingle (𝟙 _) fun i (hi : a + 1 = i) ↦
            (hCokLE i (by omega)).eq_of_tgt _ _
          hom_inv_id := by
            apply HomologicalComplex.hom_ext
            intro i
            rcases lt_trichotomy i a with hi | rfl | hi
            · exact (hCokGE i hi).eq_of_src _ _
            · dsimp [HomologicalComplex.mkHomToSingle, HomologicalComplex.mkHomFromSingle]
              simp
            · exact (hCokLE i hi).eq_of_tgt _ _
          inv_hom_id := by
            apply HomologicalComplex.hom_ext
            intro i
            by_cases hi : i = a
            · subst hi
              dsimp [HomologicalComplex.mkHomToSingle, HomologicalComplex.mkHomFromSingle]
              simp
            · exact (HomologicalComplex.isZero_single_obj_X _ a _ i hi).eq_of_src _ _ }
      have hSa_iso : Nonempty (S.X₃.X a ≅ C.X a) := by
        have hSev := hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) a)
        have hGa : IsZero (G.X a) := hG_supp a (Or.inl (by omega))
        have hIso_g : IsIso (S.g.f a) := hSev.isIso_g_iff.mpr hGa
        exact ⟨(@asIso _ _ _ _ (S.g.f a) hIso_g).symm⟩
      obtain ⟨eXa⟩ := hSa_iso
      have hPSa : P ((singleFunctor (ModuleCat.{u} R) 0).obj (S.X₃.X a)) :=
        P.prop_of_iso ((singleFunctor (ModuleCat.{u} R) 0).mapIso eXa.symm) (hX a)
      have hShiftIso :
          (singleFunctor (ModuleCat.{u} R) a).obj (S.X₃.X a) ≅
            ((singleFunctor (ModuleCat.{u} R) 0).obj (S.X₃.X a))⟦-a⟧ :=
        (((singleFunctors (ModuleCat.{u} R)).shiftIso (-a) a 0 (by omega)).app (S.X₃.X a)).symm
      have hPCok : P (Q.obj S.X₃) :=
        P.prop_of_iso
          ((Q.mapIso eSingle ≪≫
            eqToIso (Q_obj_single_obj (ModuleCat.{u} R) a (S.X₃.X a)) ≪≫ hShiftIso).symm)
          (P.le_shift (-a) _ hPSa)
      exact P.ext_of_isTriangulatedClosed₂ (triangleOfSES hS) (triangleOfSES_distinguished hS)
        hPG hPCok

/-- **Bounded complex closure** (Rickard 2019, Proposition 2.1(h)): if `P` is a triangulated,
isomorphism-closed property on `DerivedCategory (ModuleCat.{u} R)` and `C` is a bounded cochain
complex all of whose terms satisfy `P ((singleFunctor _ 0).obj (C.X i))`, then `P (Q.obj C)`. -/
theorem mem_of_bounded (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (hbdd : ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (C.X i))
    (hX : ∀ i : ℤ, P ((singleFunctor (ModuleCat.{u} R) 0).obj (C.X i))) :
    P (Q.obj C) := by
  obtain ⟨a, b, hsupp⟩ := hbdd
  exact mem_of_bounded_len P ((b - a + 1).toNat + 1) C a b (by omega) hsupp hX

/-- **Bounded-above complex closure** (Rickard 2019, Proposition 2.1(h)): if `P` is a
triangulated, isomorphism-closed property on `DerivedCategory (ModuleCat.{u} R)` closed under
countable coproducts, and `C` is a bounded-above cochain complex all of whose terms satisfy
`P ((singleFunctor _ 0).obj (C.X i))`, then `P (Q.obj C)`. -/
theorem mem_of_bounded_above (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (hbdd : ∃ b : ℤ, ∀ i : ℤ, i > b → IsZero (C.X i))
    (hX : ∀ i : ℤ, P ((singleFunctor (ModuleCat.{u} R) 0).obj (C.X i))) :
    P (Q.obj C) := by
  obtain ⟨b, hb⟩ := hbdd
  let emb (m : ℕ) := ComplexShape.embeddingUpIntGE (-(m : ℤ))
  have hIso : ∀ (m n : ℕ), m ≤ n →
      IsIso ((C.stupidTrunc (emb m)).ιStupidTrunc (emb n)) := fun m n h ↦ by
    have : (C.stupidTrunc (emb m)).IsStrictlySupported (emb n) := by
      change CochainComplex.IsStrictlyGE (C.stupidTrunc (emb m)) (-(n : ℤ))
      exact CochainComplex.isStrictlyGE_of_ge (C.stupidTrunc (emb m)) (-(n : ℤ)) (-(m : ℤ))
        (by omega)
    infer_instance
  let u (m n : ℕ) (h : m ≤ n) : C.stupidTrunc (emb m) ⟶ C.stupidTrunc (emb n) :=
    have := hIso m n h
    inv ((C.stupidTrunc (emb m)).ιStupidTrunc (emb n)) ≫
      HomologicalComplex.stupidTruncMap (C.ιStupidTrunc (emb m)) (emb n)
  have hu_ι : ∀ (m n : ℕ) (h : m ≤ n),
      u m n h ≫ C.ιStupidTrunc (emb n) = C.ιStupidTrunc (emb m) := fun m n h ↦ by
    have := hIso m n h
    simp only [u, assoc, HomologicalComplex.ιStupidTrunc_naturality, IsIso.inv_hom_id_assoc]
  let F : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
    { obj := fun m ↦ C.stupidTrunc (emb m)
      map := fun {m n} f ↦ u m n (leOfHom f)
      map_id := fun m ↦ by
        rw [← cancel_mono (C.ιStupidTrunc (emb m)), id_comp, hu_ι m m (le_refl m)]
      map_comp := fun {m n k} f g ↦ by
        rw [← cancel_mono (C.ιStupidTrunc (emb k)), hu_ι m k (leOfHom (f ≫ g)),
          assoc, hu_ι n k (leOfHom g), hu_ι m n (leOfHom f)] }
  let c : Cocone F :=
    { pt := C
      ι :=
        { app := fun m ↦ C.ιStupidTrunc (emb m)
          naturality := fun m n f ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, comp_id]
            exact hu_ι m n (leOfHom f) } }
  have hevent : ∀ i : ℤ, ∃ N : ℕ, ∀ m : ℕ, m ≥ N → IsIso ((c.ι.app m).f i) := fun i ↦ by
    refine ⟨(-i).toNat, fun m hm ↦ ?_⟩
    refine C.isIso_ιStupidTrunc_f (emb m) (i := (i + (m : ℤ)).natAbs) ?_
    simp only [emb, ComplexShape.embeddingUpIntGE_f]
    rw [Int.natAbs_of_nonneg (by omega)]
    omega
  refine mem_of_eventually_isIso_cocone F c hevent P fun m ↦ ?_
  refine mem_of_bounded P (C.stupidTrunc (emb m)) ⟨-(m : ℤ), b, fun i hi ↦ ?_⟩ fun i ↦ ?_
  · rcases hi with hlt | hgt
    · exact C.isZero_stupidTrunc_X (emb m) i fun k hk ↦ by
        simp only [emb, ComplexShape.embeddingUpIntGE_f] at hk; omega
    · by_cases hex : ∃ k : ℕ, (emb m).f k = i
      · obtain ⟨k, hk⟩ := hex
        exact (hb i hgt).of_iso (C.stupidTruncXIso (emb m) hk)
      · exact C.isZero_stupidTrunc_X (emb m) i fun k hk ↦ hex ⟨k, hk⟩
  · by_cases hex : ∃ k : ℕ, (emb m).f k = i
    · obtain ⟨k, hk⟩ := hex
      exact P.prop_of_iso ((singleFunctor (ModuleCat.{u} R) 0).mapIso
        (C.stupidTruncXIso (emb m) hk).symm) (hX i)
    · have hz : IsZero ((C.stupidTrunc (emb m)).X i) :=
        C.isZero_stupidTrunc_X (emb m) i fun k hk ↦ hex ⟨k, hk⟩
      exact P.prop_of_isZero ((singleFunctor (ModuleCat.{u} R) 0).map_isZero hz)

/-- **Periodic short exact sequence lemma** (Rickard 2019, Proposition 2.1(h)): if
`0 ⟶ X --j--> W --p--> X ⟶ 0` is a short exact sequence in `ModuleCat.{u} R` and `P` is a
triangulated, isomorphism-closed property on `DerivedCategory (ModuleCat.{u} R)` closed under
countable coproducts with `P (W[0])`, then `P (X[0])`. -/
theorem mem_of_periodic_shortExact (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    {X W : ModuleCat.{u} R} {j : X ⟶ W} {p : W ⟶ X} {hjp : j ≫ p = 0}
    (hSES : (ShortComplex.mk j p hjp).ShortExact)
    (hW : P ((singleFunctor (ModuleCat.{u} R) 0).obj W)) :
    P ((singleFunctor (ModuleCat.{u} R) 0).obj X) := by
  have hj_inj : Function.Injective j.hom := (ModuleCat.mono_iff_injective j).mp hSES.mono_f
  have hp_surj : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).mp hSES.epi_g
  have hjp_ex : Function.Exact j.hom p.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSES.exact
  let d : W ⟶ W := p ≫ j
  have hdd : d ≫ d = 0 := by simp [d, reassoc_of% hjp]
  have hdp : d ≫ p = 0 := by simp [d, hjp]
  let PX : ℤ → ModuleCat.{u} R := fun n ↦ if n ≤ 0 then W else 0
  have hPX : ∀ {n : ℤ}, n ≤ 0 → PX n = W := fun {n} hn ↦ by simp [PX, hn]
  let Pd : ∀ n m : ℤ, PX n ⟶ PX m := fun n m ↦
    if h : n ≤ 0 ∧ m ≤ 0 ∧ n + 1 = m then
      eqToHom (hPX h.1) ≫ d ≫ eqToHom (hPX h.2.1).symm
    else 0
  let K : CochainComplex (ModuleCat.{u} R) ℤ :=
    { X := PX
      d := Pd
      shape := fun i k hik ↦ by
        change ¬ i + 1 = k at hik
        simp [Pd, hik]
      d_comp_d' := fun i k l hik hkl ↦ by
        change i + 1 = k at hik
        change k + 1 = l at hkl
        dsimp only [Pd]
        split_ifs with h₁ h₂
        · simp [reassoc_of% hdd]
        all_goals simp }
  let φ0 : K.X 0 ⟶ X := eqToHom (hPX (le_refl (0 : ℤ))) ≫ p
  have hφ0 : ∀ i : ℤ, (ComplexShape.up ℤ).Rel i 0 → K.d i 0 ≫ φ0 = 0 := fun i hi ↦ by
    change i + 1 = 0 at hi
    have hi0 : i ≤ 0 := by omega
    have h00 : (0 : ℤ) ≤ 0 := le_refl 0
    have hd_eq : K.d i 0 = eqToHom (hPX hi0) ≫ d ≫ eqToHom (hPX h00).symm := by
      dsimp [K, Pd]; split_ifs with h <;> first | rfl | exact absurd ⟨hi0, h00, hi⟩ h
    rw [hd_eq]
    simp [φ0, hdp]
  let π : K ⟶ (HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj X :=
    HomologicalComplex.mkHomToSingle φ0 hφ0
  have hd_exact : Function.Exact d.hom d.hom := fun w ↦ by
    constructor
    · intro hw
      have hpw : p.hom w = 0 := hj_inj (by simpa [d] using hw)
      obtain ⟨x, rfl⟩ := (hjp_ex w).mp hpw
      obtain ⟨w₀, rfl⟩ := hp_surj x
      exact ⟨w₀, rfl⟩
    · rintro ⟨w₀, rfl⟩
      exact congrArg (fun f ↦ f.hom w₀) hdd
  have hK_exact_neg : ∀ n : ℤ, n < 0 → K.ExactAt n := fun n hn ↦ by
    rw [K.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp)]
    have hn1 : n - 1 ≤ 0 := by omega
    have hn0 : n ≤ 0 := by omega
    have hn2 : n + 1 ≤ 0 := by omega
    have hd1 : K.d (n - 1) n = eqToHom (hPX hn1) ≫ d ≫ eqToHom (hPX hn0).symm := by
      dsimp [K, Pd]; split_ifs with h <;> first | rfl | exact absurd ⟨hn1, hn0, by omega⟩ h
    have hd2 : K.d n (n + 1) = eqToHom (hPX hn0) ≫ d ≫ eqToHom (hPX hn2).symm := by
      dsimp [K, Pd]; split_ifs with h <;> first | rfl | exact absurd ⟨hn0, hn2, rfl⟩ h
    let S₀ : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk d d hdd
    have hS₀ : S₀.Exact :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S₀).mpr hd_exact
    refine ShortComplex.exact_of_iso ?_ hS₀
    exact ShortComplex.isoMk (eqToIso (hPX hn1)).symm (eqToIso (hPX hn0)).symm
      (eqToIso (hPX hn2)).symm (by simp [S₀, hd1]) (by simp [S₀, hd2])
  have hK_exact_pos : ∀ n : ℤ, 0 < n → K.ExactAt n := fun n hn ↦ by
    have hz : IsZero (K.X n) := by
      dsimp [K, PX]; split_ifs <;> first | omega | exact isZero_zero _
    exact ShortComplex.exact_of_isZero_X₂ _ hz
  have hQuasi : QuasiIso π := by
    rw [quasiIso_iff]
    intro n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h1 : K.ExactAt n := hK_exact_neg n hn
      have h2 : ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj X).ExactAt n :=
        ShortComplex.exact_of_isZero_X₂ _
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X n (by omega))
      rw [quasiIsoAt_iff_exactAt π n h1]
      exact h2
    · rw [quasiIsoAt_iff' π (-1) 0 1 (by simp) (by simp)]
      rw [ShortComplex.quasiIso_iff_of_zeros' _
        (by dsimp [K, Pd])
        ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X (-1) (by omega)).eq_of_src _ _)
        ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X 1 (by omega)).eq_of_tgt _ _)]
      have hdm1 : K.d (-1) 0 =
          eqToHom (hPX (by omega : (-1 : ℤ) ≤ 0)) ≫ d ≫
            eqToHom (hPX (le_refl (0 : ℤ))).symm := by
        dsimp [K, Pd]
      have hπ0 : π.f 0 = φ0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv := by
        simp [π]
      let S_mid : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk d p hdp
      have hS_mid_ex : S_mid.Exact := by
        rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
        intro w
        rw [hjp_ex w]
        constructor
        · rintro ⟨x, rfl⟩
          obtain ⟨w₀, rfl⟩ := hp_surj x
          exact ⟨w₀, rfl⟩
        · rintro ⟨w₀, rfl⟩
          exact ⟨p.hom w₀, rfl⟩
      have hEpi_p : Epi p := hSES.epi_g
      let isoMid : ShortComplex.mk (K.d (-1) 0) (π.f 0)
          (by rw [← π.comm (-1) 0, HomologicalComplex.single_obj_d, comp_zero]) ≅ S_mid :=
        ShortComplex.isoMk (eqToIso (hPX (by omega : (-1 : ℤ) ≤ 0)))
          (eqToIso (hPX (le_refl (0 : ℤ))))
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X)
          (by simp [S_mid, hdm1])
          (by simp [S_mid, hπ0, φ0])
      refine ⟨ShortComplex.exact_of_iso isoMid.symm hS_mid_ex, ?_⟩
      change Epi (π.f 0)
      rw [show π.f 0 = isoMid.hom.τ₂ ≫ p ≫ isoMid.inv.τ₃ by simp [isoMid, hπ0, φ0]]
      infer_instance
    · have h1 : K.ExactAt n := hK_exact_pos n hn
      have h2 : ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj X).ExactAt n :=
        ShortComplex.exact_of_isZero_X₂ _
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X n (by omega))
      rw [quasiIsoAt_iff_exactAt π n h1]
      exact h2
  have hPK : P (Q.obj K) := by
    refine mem_of_bounded_above P K ⟨0, fun i hi ↦ ?_⟩ fun i ↦ ?_
    · dsimp [K, PX]; split_ifs <;> first | omega | exact isZero_zero _
    · dsimp [K, PX]
      split_ifs with hi
      · exact hW
      · exact P.prop_of_isZero ((singleFunctor (ModuleCat.{u} R) 0).map_isZero (isZero_zero _))
  have : IsIso (Q.map π) := (isIso_Q_map_iff_quasiIso (ModuleCat.{u} R) π).mpr hQuasi
  exact P.prop_of_iso (asIso (Q.map π)) hPK

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
private lemma isIso_ιTruncLE_f_of_lt (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (m : ℕ) (i : ℤ) (hi : i < (m : ℤ)) :
    IsIso ((K.ιTruncLE (m : ℤ)).f i) := by
  let e := ComplexShape.embeddingUpIntLE (m : ℤ)
  let k : ℕ := ((m : ℤ) - i).natAbs
  have hk : e.f k = i := by
    simp only [e, k, ComplexShape.embeddingUpIntLE_f]
    rw [Int.natAbs_of_nonneg (by omega)]
    omega
  have hnb : ¬ e.BoundaryLE k := by
    rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff, Int.natAbs_eq_zero]
    omega
  have h1 : IsIso ((K.op.restrictionToTruncGE' e.op).f k) :=
    K.op.isIso_restrictionToTruncGE' e.op k (by simpa using hnb)
  have h2 : IsIso ((K.op.πTruncGE e.op).f i) := by
    dsimp [HomologicalComplex.πTruncGE, HomologicalComplex.truncGE]
    rw [e.op.isIso_liftExtend_f_iff _ _ hk]
    exact h1
  change IsIso ((K.op.πTruncGE e.op).f i).unop
  infer_instance

/-- **Stalk generation of the unbounded derived category** (Rickard 2019, Proposition 2.1(e)):
if `P` is a triangulated, isomorphism-closed property on `DerivedCategory (ModuleCat.{u} R)`
closed under countable coproducts and `P (M[0])` holds for every `M : ModuleCat.{u} R`, then
`P Y` holds for every `Y : DerivedCategory (ModuleCat.{u} R)`. -/
theorem forall_of_forall_single (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (hsingle : ∀ M : ModuleCat.{u} R, P ((singleFunctor (ModuleCat.{u} R) 0).obj M))
    (Y : DerivedCategory (ModuleCat.{u} R)) :
    P Y := by
  let K : CochainComplex (ModuleCat.{u} R) ℤ := Q.objPreimage Y
  have hIso : ∀ (m n : ℕ), m ≤ n →
      IsIso ((K.truncLE (m : ℤ)).ιTruncLE (n : ℤ)) := fun m n h ↦ by
    have : (K.truncLE (m : ℤ)).IsStrictlyLE (n : ℤ) :=
      (K.truncLE (m : ℤ)).isStrictlyLE_of_le (m : ℤ) (n : ℤ) (Int.ofNat_le.mpr h)
    infer_instance
  have hMono : ∀ m : ℕ, Mono (K.ιTruncLE (m : ℤ)) := fun m ↦
    (K.shortComplexTruncLE_shortExact (m : ℤ)).mono_f
  let t (m n : ℕ) (h : m ≤ n) : K.truncLE (m : ℤ) ⟶ K.truncLE (n : ℤ) :=
    have := hIso m n h
    inv ((K.truncLE (m : ℤ)).ιTruncLE (n : ℤ)) ≫
      CochainComplex.truncLEMap (K.ιTruncLE (m : ℤ)) (n : ℤ)
  have ht_ι : ∀ (m n : ℕ) (h : m ≤ n), t m n h ≫ K.ιTruncLE (n : ℤ) = K.ιTruncLE (m : ℤ) :=
    fun m n h ↦ by
      have := hIso m n h
      simp only [t, assoc]
      have hnat : CochainComplex.truncLEMap (K.ιTruncLE (m : ℤ)) (n : ℤ) ≫ K.ιTruncLE (n : ℤ) =
          (K.truncLE (m : ℤ)).ιTruncLE (n : ℤ) ≫ K.ιTruncLE (m : ℤ) :=
        HomologicalComplex.ιTruncLE_naturality (K.ιTruncLE (m : ℤ))
          (ComplexShape.embeddingUpIntLE (n : ℤ))
      rw [hnat, IsIso.inv_hom_id_assoc]
  let F : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
    { obj := fun m ↦ K.truncLE (m : ℤ)
      map := fun {m n} f ↦ t m n (leOfHom f)
      map_id := fun m ↦ by
        have := hMono m
        rw [← cancel_mono (K.ιTruncLE (m : ℤ)), id_comp, ht_ι m m (le_refl m)]
      map_comp := fun {m n k} f g ↦ by
        have := hMono k
        rw [← cancel_mono (K.ιTruncLE (k : ℤ)), ht_ι m k (leOfHom (f ≫ g)),
          assoc, ht_ι n k (leOfHom g), ht_ι m n (leOfHom f)] }
  let c : Cocone F :=
    { pt := K
      ι :=
        { app := fun m ↦ K.ιTruncLE (m : ℤ)
          naturality := fun m n f ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, comp_id]
            exact ht_ι m n (leOfHom f) } }
  have hevent : ∀ i : ℤ, ∃ N : ℕ, ∀ m : ℕ, m ≥ N → IsIso ((c.ι.app m).f i) := fun i ↦
    ⟨i.toNat + 1, fun m hm ↦ isIso_ιTruncLE_f_of_lt K m i (by omega)⟩
  have hPK : P (Q.obj K) :=
    mem_of_eventually_isIso_cocone F c hevent P fun m ↦
      mem_of_bounded_above P (K.truncLE (m : ℤ))
        ⟨(m : ℤ), fun i hi ↦ (K.truncLE (m : ℤ)).isZero_of_isStrictlyLE (m : ℤ) i hi⟩
        fun i ↦ hsingle _
  exact P.prop_of_iso (Q.objObjPreimageIso Y) hPK

/-- **Rickard's stalk characterization of injective generation** (Rickard 2019,
Proposition 2.1(e)): injectives generate the left derived category of `R` if and only if every
degree-zero stalk module `M[0]` lies in
`PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R)`. -/
theorem injectivesGenerateLeft_iff_forall_single :
    InjectivesGenerateLeft R ↔
      ∀ M : ModuleCat.{u} R,
        CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R)
          ((singleFunctor (ModuleCat.{u} R) 0).obj M) := by
  rw [injectivesGenerateLeft_iff]
  exact ⟨fun h M ↦ h _, fun h ↦ forall_of_forall_single _ h⟩

end RickardCriteria

/-! ### 5. Exact coproduct-preserving functor pullback, `RingEquiv` invariance, and base cases -/

section FunctorInvariance

/-- Pulling back a `J`-coproduct-closed isomorphism-closed property along `G.mapDerivedCategory`
for an exact functor `G : ModuleCat.{u} R₁ ⥤ ModuleCat.{u} R₂` preserving `J`-coproducts yields
a `J`-coproduct-closed property on `DerivedCategory (ModuleCat.{u} R₁)`. -/
theorem isClosedUnderColimitsOfShape_inverseImage_mapDerivedCategory
    {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} R₁)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R₂)]
    (G : ModuleCat.{u} R₁ ⥤ ModuleCat.{u} R₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (J : Type u) [PreservesColimitsOfShape (Discrete J) G]
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R₂)))
    [P.IsClosedUnderColimitsOfShape (Discrete J)] :
    (P.inverseImage G.mapDerivedCategory).IsClosedUnderColimitsOfShape (Discrete J) := by
  have : PreservesColimitsOfShape (Discrete J)
      (Q : CochainComplex (ModuleCat.{u} R₁) ℤ ⥤ DerivedCategory (ModuleCat.{u} R₁)) :=
    preservesColimitsOfShape_discrete_Q J
  have : PreservesColimitsOfShape (Discrete J)
      (Q : CochainComplex (ModuleCat.{u} R₂) ℤ ⥤ DerivedCategory (ModuleCat.{u} R₂)) :=
    preservesColimitsOfShape_discrete_Q J
  have hEval (i : ℤ) :
      G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.eval (ModuleCat.{u} R₂) (.up ℤ) i ≅
        HomologicalComplex.eval (ModuleCat.{u} R₁) (.up ℤ) i ⋙ G :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)
  have : PreservesColimitsOfShape (Discrete J) (G.mapHomologicalComplex (.up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i ↦
      preservesColimitsOfShape_of_natIso (hEval i).symm
  have : PreservesColimitsOfShape (Discrete J) G.mapDerivedCategory := by
    constructor
    intro F
    let K : Discrete J ⥤ CochainComplex (ModuleCat.{u} R₁) ℤ :=
      Discrete.functor fun j ↦ Q.objPreimage (F.obj ⟨j⟩)
    let eKF : K ⋙ Q ≅ F := Discrete.natIso fun ⟨j⟩ ↦ Q.objObjPreimageIso (F.obj ⟨j⟩)
    have : PreservesColimit K (Q ⋙ G.mapDerivedCategory) :=
      preservesColimit_of_natIso K G.mapDerivedCategoryFactors.symm
    have : PreservesColimit (K ⋙ Q) G.mapDerivedCategory :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves Q (colimit.isColimit K))
        (isColimitOfPreserves (Q ⋙ G.mapDerivedCategory) (colimit.isColimit K))
    exact preservesColimit_of_iso_diagram G.mapDerivedCategory eKF
  infer_instance

/-- Exact coproduct-preserving functor pullback for `localizingClosureOfSize.{u}`: if `G` is an
exact `Type u`-coproduct-preserving functor `ModuleCat.{u} R₁ ⥤ ModuleCat.{u} R₂` sending every
injective `R₁`-module into
`PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R₂)` at
degree `0`, and `InjectivesGenerateLeft R₁` holds, then `(G.obj M)[0]` lies in
`PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R₂)` for
every `M : ModuleCat.{u} R₁`. -/
theorem localizingClosureOfSize_single_map_of_injectivesGenerateLeft
    {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} R₁)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R₂)]
    (G : ModuleCat.{u} R₁ ⥤ ModuleCat.{u} R₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
    (hG : ∀ I : ModuleCat.{u} R₁, Injective I →
      CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R₂)
        ((singleFunctor (ModuleCat.{u} R₂) 0).obj (G.obj I)))
    (hgen : InjectivesGenerateLeft R₁)
    (M : ModuleCat.{u} R₁) :
    CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R₂)
      ((singleFunctor (ModuleCat.{u} R₂) 0).obj (G.obj M)) := by
  let L₂ := CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R₂)
  let Q₁ : ObjectProperty (DerivedCategory (ModuleCat.{u} R₁)) :=
    L₂.inverseImage G.mapDerivedCategory
  have : ∀ J : Type u, Q₁.IsClosedUnderColimitsOfShape (Discrete J) := fun J ↦
    isClosedUnderColimitsOfShape_inverseImage_mapDerivedCategory G J L₂
  have hle : CategoryTheory.ObjectProperty.localizingClosureOfSize.{u}
      (isInjectiveSingle R₁) ≤ Q₁ := by
    refine CategoryTheory.ObjectProperty.localizingClosureOfSize_le.{u} ?_
    rintro X ⟨I, hI, ⟨eI⟩⟩
    have hGI : L₂ ((singleFunctor (ModuleCat.{u} R₂) 0).obj (G.obj I)) := hG I hI
    have hmap : G.mapDerivedCategory.obj X ≅
        (singleFunctor (ModuleCat.{u} R₂) 0).obj (G.obj I) :=
      G.mapDerivedCategory.mapIso eI ≪≫ (G.mapDerivedCategorySingleFunctor 0).app I
    exact L₂.prop_of_iso hmap.symm hGI
  have hM₁ : Q₁ ((singleFunctor (ModuleCat.{u} R₁) 0).obj M) :=
    hle _ ((injectivesGenerateLeft_iff R₁).mp hgen _)
  exact L₂.prop_of_iso ((G.mapDerivedCategorySingleFunctor 0).app M) hM₁

/-- **Division-ring base case**: over any division ring `D`, every left `D`-module is injective,
so injectives generate `DerivedCategory (ModuleCat.{u} D)`. -/
theorem injectivesGenerateLeft_of_divisionRing (D : Type u) [DivisionRing D]
    [HasDerivedCategory.{w} (ModuleCat.{u} D)] :
    InjectivesGenerateLeft D := by
  rw [injectivesGenerateLeft_iff_forall_single]
  intro M
  have : Injective M := Module.injective_object_of_injective_module D M
  exact CategoryTheory.ObjectProperty.le_localizingClosureOfSize.{u} _ _
    (isInjectiveSingle_single M)

/-- **Division-ring base case (right modules)**: over any division ring `D`, injectives generate
`DerivedCategory (ModuleCat.{u} Dᵐᵒᵖ)`. -/
theorem injectivesGenerate_of_divisionRing (D : Type u) [DivisionRing D]
    [HasDerivedCategory.{w} (ModuleCat.{u} Dᵐᵒᵖ)] :
    InjectivesGenerate D :=
  injectivesGenerateLeft_of_divisionRing Dᵐᵒᵖ

end FunctorInvariance

end DerivedCategory

namespace RingEquiv

private theorem injective_restrictScalars {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) (I : ModuleCat.{u} R₂) [Injective I] :
    Injective ((ModuleCat.restrictScalars.{u} e.toRingHom).obj I) where
  factors {X Y} g f hf := by
    have hf' : Mono ((ModuleCat.restrictScalars.{u} e.symm.toRingHom).map f) := by
      rw [ModuleCat.mono_iff_injective] at hf ⊢
      exact hf
    let g' : (ModuleCat.restrictScalars.{u} e.symm.toRingHom).obj X ⟶ I :=
      (ModuleCat.restrictScalars.{u} e.symm.toRingHom).map g ≫
        (ModuleCat.restrictScalarsComp'App e.symm.toRingHom e.toRingHom (RingHom.id R₂)
          (by ext; simp) I).inv ≫
        (ModuleCat.restrictScalarsId'App (RingHom.id R₂) rfl I).hom
    obtain ⟨h₀, hh₀⟩ := Injective.factors g'
      ((ModuleCat.restrictScalars.{u} e.symm.toRingHom).map f)
    refine ⟨(ModuleCat.restrictScalarsId'App (RingHom.id R₁) rfl Y).inv ≫
      (ModuleCat.restrictScalarsComp'App e.toRingHom e.symm.toRingHom (RingHom.id R₁)
        (by ext; simp) Y).hom ≫
      (ModuleCat.restrictScalars.{u} e.toRingHom).map h₀, ?_⟩
    ext x
    exact congrArg (fun φ ↦ φ x) hh₀

private theorem injectivesGenerateLeft_of_ringEquiv {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} R₁)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R₂)]
    (e : R₁ ≃+* R₂) (h₁ : DerivedCategory.InjectivesGenerateLeft R₁) :
    DerivedCategory.InjectivesGenerateLeft R₂ := by
  rw [DerivedCategory.injectivesGenerateLeft_iff_forall_single]
  intro M
  let G : ModuleCat.{u} R₁ ⥤ ModuleCat.{u} R₂ :=
    ModuleCat.restrictScalars.{u} e.symm.toRingHom
  let G' : ModuleCat.{u} R₂ ⥤ ModuleCat.{u} R₁ :=
    ModuleCat.restrictScalars.{u} e.toRingHom
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G := fun J ↦ ⟨inferInstance⟩
  have hGM : CategoryTheory.ObjectProperty.localizingClosureOfSize.{u}
      (DerivedCategory.isInjectiveSingle R₂)
      ((_root_.DerivedCategory.singleFunctor (ModuleCat.{u} R₂) 0).obj (G.obj (G'.obj M))) := by
    refine DerivedCategory.localizingClosureOfSize_single_map_of_injectivesGenerateLeft G
      (fun I hI ↦ ?_) h₁ (G'.obj M)
    have : Injective (G.obj I) := injective_restrictScalars e.symm I
    exact CategoryTheory.ObjectProperty.le_localizingClosureOfSize.{u} _ _
      (DerivedCategory.isInjectiveSingle_single (G.obj I))
  let isoM : G.obj (G'.obj M) ≅ M :=
    (ModuleCat.restrictScalarsComp'App e.symm.toRingHom e.toRingHom (RingHom.id R₂)
      (by ext; simp) M).symm ≪≫
      ModuleCat.restrictScalarsId'App (RingHom.id R₂) rfl M
  exact (CategoryTheory.ObjectProperty.localizingClosureOfSize.{u}
      (DerivedCategory.isInjectiveSingle R₂)).prop_of_iso
    ((_root_.DerivedCategory.singleFunctor (ModuleCat.{u} R₂) 0).mapIso isoM) hGM

/-- Invariance of `PaperLib.DerivedCategory.InjectivesGenerateLeft` along a ring isomorphism
`R₁ ≃+* R₂`, across arbitrary choices of derived category localizations. -/
theorem injectivesGenerateLeft_iff {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} R₁)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R₂)]
    (e : R₁ ≃+* R₂) :
    DerivedCategory.InjectivesGenerateLeft R₁ ↔ DerivedCategory.InjectivesGenerateLeft R₂ :=
  ⟨injectivesGenerateLeft_of_ringEquiv e, injectivesGenerateLeft_of_ringEquiv e.symm⟩

/-- Invariance of `PaperLib.DerivedCategory.InjectivesGenerate` along a ring isomorphism
`R₁ ≃+* R₂`, across arbitrary choices of derived category localizations. -/
theorem injectivesGenerate_iff {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} R₁ᵐᵒᵖ)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R₂ᵐᵒᵖ)]
    (e : R₁ ≃+* R₂) :
    DerivedCategory.InjectivesGenerate R₁ ↔ DerivedCategory.InjectivesGenerate R₂ :=
  RingEquiv.injectivesGenerateLeft_iff e.op

end RingEquiv

namespace DerivedCategory

open _root_.DerivedCategory

/-- Injectives generate the right-module derived category of `Rᵐᵒᵖ` if and only if injectives
generate the left derived category of `R`. -/
@[grind =]
theorem injectivesGenerate_op_iff (R : Type u) [Ring R]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} Rᵐᵒᵖᵐᵒᵖ)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] :
    InjectivesGenerate Rᵐᵒᵖ ↔ InjectivesGenerateLeft R :=
  RingEquiv.injectivesGenerateLeft_iff (_root_.RingEquiv.opOp R).symm

end DerivedCategory

end PaperLib
