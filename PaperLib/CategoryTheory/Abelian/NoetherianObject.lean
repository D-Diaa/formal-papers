module

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.GroupTheory.Torsion.CoHopfian
import Mathlib.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Noetherian and Artinian Objects and Serre Subcategories

This module develops subobject factorization and kernel–image equality criteria, top-element
attainment for directed families in well-founded posets, permanence of Noetherian and Artinian
objects under epimorphic quotients, isomorphisms, equivalences, short exact sequences, finite
biproducts, finite coproducts, and finite subobject suprema in abelian categories, and the
module-theoretic characterization and separating witnesses in `ModuleCat R` and `ModuleCat ℤ`.

## Main declarations

- `CategoryTheory.Subobject.mk_le_iff_factors`,
  `CategoryTheory.Subobject.arrow_factors_iff_le`,
  `CategoryTheory.Subobject.imageSubobject_arrow_comp_congr`,
  `CategoryTheory.Subobject.factors_of_comp_cokernel_π_eq_zero`,
  `CategoryTheory.Subobject.eq_of_le_of_inf_kernelSubobject_eq_of_imageSubobject_eq`: subobject
  factorization equivalences, cokernel-vanishing lift, and the kernel–image equality criterion.
- `Directed.exists_eq_top_of_unique_upperBound`, `Directed.exists_eq_top_of_iSup_eq_top`:
  attainment of `⊤` by nonempty upward-directed families in posets with `WellFoundedGT`.
- `CategoryTheory.Subobject.imageSubobject_pullback_arrow_comp_of_epi`,
  `CategoryTheory.Subobject.pullback_obj_injective_of_epi`,
  `CategoryTheory.isNoetherianObject_of_epi`, `CategoryTheory.isArtinianObject_of_epi`,
  `CategoryTheory.isNoetherianObject_iff_of_iso`, `CategoryTheory.isArtinianObject_iff_of_iso`,
  `CategoryTheory.Equivalence.isNoetherianObject_functor_obj_iff`,
  `CategoryTheory.Equivalence.isArtinianObject_functor_obj_iff`: epimorphic pullback injectivity
  and quotient, isomorphism, and equivalence permanence of Noetherian and Artinian objects.
- `CategoryTheory.ShortComplex.subobject`, `CategoryTheory.ShortComplex.subobjectHomOfLE`,
  `CategoryTheory.ShortComplex.ShortExact.subobject`,
  `CategoryTheory.ShortComplex.ShortExact.eq_of_le_of_pullback_eq_of_imageSubobject_eq`: induced
  subobject short exact sequences and five-lemma rigidity.
- `CategoryTheory.ShortComplex.ShortExact.isNoetherianObject_X₂_iff`,
  `CategoryTheory.ShortComplex.ShortExact.isArtinianObject_X₂_iff`,
  `CategoryTheory.instIsSerreClassIsNoetherianObject`,
  `CategoryTheory.instIsSerreClassIsArtinianObject`,
  `CategoryTheory.isNoetherianObject_biprod`, `CategoryTheory.isArtinianObject_biprod`,
  `CategoryTheory.isNoetherianObject_biproduct`, `CategoryTheory.isArtinianObject_biproduct`,
  `CategoryTheory.isNoetherianObject_coprod`, `CategoryTheory.isArtinianObject_coprod`,
  `CategoryTheory.isNoetherianObject_coproduct`, `CategoryTheory.isArtinianObject_coproduct`,
  `CategoryTheory.Subobject.epi_coprod_desc_ofLE_sup`,
  `CategoryTheory.Subobject.isNoetherianObject_sup`,
  `CategoryTheory.Subobject.isArtinianObject_sup`,
  `CategoryTheory.Subobject.isNoetherianObject_finsetSup`,
  `CategoryTheory.Subobject.isArtinianObject_finsetSup`,
  `CategoryTheory.Subobject.isNoetherianObject_iSup`,
  `CategoryTheory.Subobject.isArtinianObject_iSup`: Serre subcategory instances, finite biproduct
  and coproduct closure, and finite subobject supremum closure.
- `CategoryTheory.Subobject.kernelSubobject_cokernel_π`,
  `CategoryTheory.Subobject.imageSubobject_sup_arrow_comp_cokernel_π`: cokernel–kernel identity
  and supremum image criterion.
- `ModuleCat.isNoetherianObject_iff`, `ModuleCat.isArtinianObject_iff`,
  `ModuleCat.isNoetherianObject_of`, `ModuleCat.isArtinianObject_of`,
  `ModuleCat.isNoetherianObject_self`, `ModuleCat.isArtinianObject_self`,
  `ModuleCat.not_isArtinianObject_int`, `ModuleCat.isArtinianObject_pruferGroup`,
  `ModuleCat.not_isNoetherianObject_pruferGroup`, `ModuleCat.not_isNoetherianObject_finsupp_nat`,
  `ModuleCat.not_isArtinianObject_finsupp_nat`: characterizations and concrete separating
  witnesses in `ModuleCat R` and `ModuleCat ℤ`.
-/

@[expose] public section

universe w

open CategoryTheory CategoryTheory.Limits

/-! ### Directed attainment of `⊤` in posets with `WellFoundedGT` -/

section DirectedWellFounded

namespace Directed

/-- In a partially ordered set `P` with top element `⊤` and well-founded `>`, any nonempty
upward-directed family `(s i)_{i ∈ I}` whose unique upper bound is `⊤` attains `⊤` at some index
`i₀ : I`. -/
theorem exists_eq_top_of_unique_upperBound {P : Type*} [PartialOrder P] [OrderTop P]
    [WellFoundedGT P] {I : Sort*} [Nonempty I] {s : I → P} (hs : Directed (· ≤ ·) s)
    (hub : ∀ x : P, (∀ i, s i ≤ x) → x = ⊤) : ∃ i₀ : I, s i₀ = ⊤ := by
  obtain ⟨a, hmax⟩ := exists_maximal_of_wellFoundedGT (· ∈ Set.range s) (Set.range_nonempty s)
  obtain ⟨i₀, rfl⟩ := hmax.1
  refine ⟨i₀, hub (s i₀) fun i ↦ ?_⟩
  obtain ⟨k, hi₀k, hik⟩ := hs i₀ i
  exact hik.trans (hmax.eq_of_ge ⟨k, rfl⟩ hi₀k).le

/-- In a complete lattice `P` with well-founded `>`, any nonempty upward-directed family
`(s i)_{i ∈ I}` satisfying `⨆ i, s i = ⊤` attains `⊤` at some index `i₀ : I`. -/
theorem exists_eq_top_of_iSup_eq_top {P : Type*} [CompleteLattice P] [WellFoundedGT P]
    {I : Sort*} [Nonempty I] {s : I → P} (hs : Directed (· ≤ ·) s) (hsup : ⨆ i, s i = ⊤) :
    ∃ i₀ : I, s i₀ = ⊤ :=
  hs.exists_eq_top_of_unique_upperBound fun _ hx ↦ top_unique (hsup ▸ iSup_le hx)

end Directed

end DirectedWellFounded

namespace CategoryTheory

/-! ### Subobject factorization and kernel–image equality criteria -/

section SubobjectFactorization

variable {A : Type*} [Category* A]

/-- For a monomorphism `f : X ⟶ Y` and a subobject `K : Subobject Y`, `Subobject.mk f ≤ K` holds
if and only if `f` factors through `K.arrow`. -/
@[simp, grind =]
theorem Subobject.mk_le_iff_factors {X Y : A} (f : X ⟶ Y) [Mono f] (K : Subobject Y) :
    Subobject.mk f ≤ K ↔ K.Factors f :=
  ⟨fun h ↦ (K.factors_iff f).mpr ⟨Subobject.ofMkLE f K h, Subobject.ofMkLE_arrow h⟩,
    fun h ↦ Subobject.mk_le_of_comm (K.factorThru f h) (K.factorThru_arrow f h)⟩

/-- For subobjects `K, L : Subobject Y`, `K.arrow` factors through `L` if and only if `K ≤ L`. -/
@[simp, grind =]
theorem Subobject.arrow_factors_iff_le {Y : A} (K L : Subobject Y) :
    L.Factors K.arrow ↔ K ≤ L := by
  rw [← Subobject.mk_le_iff_factors, Subobject.mk_arrow]

/-- Equal subobjects `S₁ = S₂` in `Subobject B` have equal image subobjects along any morphism
`p : B ⟶ C` admitting the corresponding images. -/
theorem Subobject.imageSubobject_arrow_comp_congr {B C : A} {S₁ S₂ : Subobject B} (h : S₁ = S₂)
    (p : B ⟶ C) [HasImage (S₁.arrow ≫ p)] [HasImage (S₂.arrow ≫ p)] :
    imageSubobject (S₁.arrow ≫ p) = imageSubobject (S₂.arrow ≫ p) := by
  subst h
  rfl

/-- In an abelian category, any morphism `g : W ⟶ Y` whose composite with the cokernel projection
`cokernel.π K.arrow` vanishes factors through `K`. -/
theorem Subobject.factors_of_comp_cokernel_π_eq_zero [Abelian A] {W Y : A} (K : Subobject Y)
    (g : W ⟶ Y) (hg : g ≫ cokernel.π K.arrow = 0) : K.Factors g :=
  (K.factors_iff g).mpr ⟨Abelian.monoLift K.arrow g hg, Abelian.monoLift_comp K.arrow g hg⟩

/-- **Kernel–image subobject equality criterion**: in an abelian category, if `U ≤ V` in
`Subobject Y` and `p : Y ⟶ M` satisfy `U ⊓ kernelSubobject p = V ⊓ kernelSubobject p` and
`imageSubobject (U.arrow ≫ p) = imageSubobject (V.arrow ≫ p)`, then `U = V`. -/
theorem Subobject.eq_of_le_of_inf_kernelSubobject_eq_of_imageSubobject_eq [Abelian A] {Y M : A}
    {U V : Subobject Y} (hle : U ≤ V) (p : Y ⟶ M)
    (hker : U ⊓ kernelSubobject p = V ⊓ kernelSubobject p)
    (him : imageSubobject (U.arrow ≫ p) = imageSubobject (V.arrow ≫ p)) :
    U = V := by
  refine le_antisymm hle ?_
  let eV : (V : A) ⟶ (imageSubobject (V.arrow ≫ p) : A) := factorThruImageSubobject (V.arrow ≫ p)
  let eU : (U : A) ⟶ (imageSubobject (V.arrow ≫ p) : A) :=
    factorThruImageSubobject (U.arrow ≫ p) ≫ Subobject.ofLE _ _ him.le
  have : IsIso (Subobject.ofLE _ _ him.le) := (Subobject.isoOfEq _ _ him).isIso_hom
  have : Epi eU := epi_comp _ _
  have : Epi (Limits.pullback.fst eV eU) := Abelian.epi_fst_of_isLimit _ _ (limit.isLimit _)
  let j : (U : A) ⟶ (V : A) := Subobject.ofLE U V hle
  let d : Limits.pullback eV eU ⟶ (V : A) :=
    Limits.pullback.fst eV eU - Limits.pullback.snd eV eU ≫ j
  have hd_zero : (d ≫ V.arrow) ≫ p = 0 := by
    have hV : Limits.pullback.fst eV eU ≫ V.arrow ≫ p =
        Limits.pullback.fst eV eU ≫ eV ≫ (imageSubobject (V.arrow ≫ p)).arrow := by
      simp [eV]
    have hU : Limits.pullback.snd eV eU ≫ j ≫ V.arrow ≫ p =
        Limits.pullback.snd eV eU ≫ eU ≫ (imageSubobject (V.arrow ≫ p)).arrow := by
      simp [j, eU]
    calc
      (d ≫ V.arrow) ≫ p
          = Limits.pullback.fst eV eU ≫ V.arrow ≫ p -
              Limits.pullback.snd eV eU ≫ j ≫ V.arrow ≫ p := by
            simp only [d, Preadditive.sub_comp, Category.assoc]
      _ = (Limits.pullback.fst eV eU ≫ eV - Limits.pullback.snd eV eU ≫ eU) ≫
            (imageSubobject (V.arrow ≫ p)).arrow := by
            rw [hV, hU]
            simp only [Preadditive.sub_comp, Category.assoc]
      _ = 0 := by rw [Limits.pullback.condition, sub_self, zero_comp]
  have hd_fac_V : (V ⊓ kernelSubobject p).Factors (d ≫ V.arrow) :=
    (Subobject.inf_factors _).mpr ⟨Subobject.factors_comp_arrow d,
      (kernelSubobject_factors_iff p _).mpr hd_zero⟩
  have hd_fac_U : U.Factors (d ≫ V.arrow) :=
    Subobject.factors_left_of_inf_factors (hker ▸ hd_fac_V)
  let u : Limits.pullback eV eU ⟶ (U : A) := U.factorThru (d ≫ V.arrow) hd_fac_U
  have hπ₁ : Limits.pullback.fst eV eU ≫ V.arrow = (Limits.pullback.snd eV eU + u) ≫ U.arrow := by
    calc
      Limits.pullback.fst eV eU ≫ V.arrow
          = (Limits.pullback.snd eV eU ≫ j + d) ≫ V.arrow := by simp only [d, add_sub_cancel]
      _ = Limits.pullback.snd eV eU ≫ (j ≫ V.arrow) + d ≫ V.arrow := by
            rw [Preadditive.add_comp, Category.assoc]
      _ = (Limits.pullback.snd eV eU + u) ≫ U.arrow := by
            rw [Subobject.ofLE_arrow, ← U.factorThru_arrow (d ≫ V.arrow) hd_fac_U,
              Preadditive.add_comp]
  have hV_coker : V.arrow ≫ cokernel.π U.arrow = 0 := by
    rw [← cancel_epi (Limits.pullback.fst eV eU), ← Category.assoc, hπ₁, Category.assoc,
      cokernel.condition, comp_zero, comp_zero]
  exact (Subobject.arrow_factors_iff_le V U).mp
    (Subobject.factors_of_comp_cokernel_π_eq_zero U V.arrow hV_coker)

end SubobjectFactorization

/-! ### Quotients, isomorphisms, and equivalences for Noetherian and Artinian objects -/

section QuotientsAndEquivalences

section GeneralCategory

variable {C D : Type*} [Category* C] [Category* D]

/-- Isomorphic objects in a category are simultaneously Noetherian. -/
theorem isNoetherianObject_iff_of_iso {X Y : C} (e : X ≅ Y) :
    IsNoetherianObject X ↔ IsNoetherianObject Y :=
  ⟨fun _ ↦ isNoetherianObject_of_mono e.inv, fun _ ↦ isNoetherianObject_of_mono e.hom⟩

/-- Isomorphic objects in a category are simultaneously Artinian. -/
theorem isArtinianObject_iff_of_iso {X Y : C} (e : X ≅ Y) :
    IsArtinianObject X ↔ IsArtinianObject Y :=
  ⟨fun _ ↦ isArtinianObject_of_mono e.inv, fun _ ↦ isArtinianObject_of_mono e.hom⟩

/-- An equivalence of categories `e : C ≌ D` preserves and reflects Noetherian objects. -/
@[simp, grind =]
theorem Equivalence.isNoetherianObject_functor_obj_iff (e : C ≌ D) (X : C) :
    IsNoetherianObject (e.functor.obj X) ↔ IsNoetherianObject X := by
  simp only [IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject]
  exact ⟨fun _ ↦ (e.subobjectOrderIso X).strictMono.wellFoundedGT,
    fun _ ↦ (e.subobjectOrderIso X).symm.strictMono.wellFoundedGT⟩

/-- An equivalence of categories `e : C ≌ D` preserves and reflects Artinian objects. -/
@[simp, grind =]
theorem Equivalence.isArtinianObject_functor_obj_iff (e : C ≌ D) (X : C) :
    IsArtinianObject (e.functor.obj X) ↔ IsArtinianObject X := by
  simp only [IsArtinianObject, ObjectProperty.is_iff, isArtinianObject]
  exact ⟨fun _ ↦ (e.subobjectOrderIso X).strictMono.wellFoundedLT,
    fun _ ↦ (e.subobjectOrderIso X).symm.strictMono.wellFoundedLT⟩

end GeneralCategory

section AbelianQuotients

variable {A : Type*} [Category* A] [Abelian A]

/-- In an abelian category, the image along an epimorphism `f : X ⟶ Y` of the pullback of a
subobject `S : Subobject Y` equals `S`. -/
@[simp, grind =]
theorem Subobject.imageSubobject_pullback_arrow_comp_of_epi {X Y : A} (f : X ⟶ Y) [Epi f]
    (S : Subobject Y) : imageSubobject (((Subobject.pullback f).obj S).arrow ≫ f) = S := by
  rw [← (Subobject.isPullback f S).w, imageSubobject_comp_eq_of_epi, imageSubobject_mono,
    Subobject.mk_arrow]

/-- In an abelian category, subobject pullback `(Subobject.pullback f).obj` along an epimorphism
`f : X ⟶ Y` is injective. -/
theorem Subobject.pullback_obj_injective_of_epi {X Y : A} (f : X ⟶ Y) [Epi f] :
    Function.Injective (Subobject.pullback f).obj := fun S₁ S₂ h ↦ by
  rw [← Subobject.imageSubobject_pullback_arrow_comp_of_epi f S₁,
    ← Subobject.imageSubobject_pullback_arrow_comp_of_epi f S₂, h]

/-- In an abelian category, an epimorphic quotient of a Noetherian object is Noetherian. -/
theorem isNoetherianObject_of_epi {X Y : A} (f : X ⟶ Y) [Epi f] [IsNoetherianObject X] :
    IsNoetherianObject Y := by
  rw [isNoetherianObject_iff_monotone_chain_condition]
  intro c
  obtain ⟨n, hn⟩ := monotone_chain_condition_of_isNoetherianObject
    ⟨fun k ↦ (Subobject.pullback f).obj (c k),
      fun _ _ h ↦ leOfHom ((Subobject.pullback f).map (homOfLE (c.monotone h)))⟩
  exact ⟨n, fun m hm ↦ Subobject.pullback_obj_injective_of_epi f (hn m hm)⟩

/-- In an abelian category, an epimorphic quotient of an Artinian object is Artinian. -/
theorem isArtinianObject_of_epi {X Y : A} (f : X ⟶ Y) [Epi f] [IsArtinianObject X] :
    IsArtinianObject Y := by
  rw [isArtinianObject_iff_antitone_chain_condition]
  intro c
  obtain ⟨n, hn⟩ := antitone_chain_condition_of_isArtinianObject
    ⟨fun k ↦ OrderDual.toDual ((Subobject.pullback f).obj (OrderDual.ofDual (c k))),
      fun _ _ h ↦ leOfHom ((Subobject.pullback f).map (homOfLE (c.monotone h)))⟩
  exact ⟨n, fun m hm ↦ OrderDual.toDual.injective <| congrArg OrderDual.toDual <|
    Subobject.pullback_obj_injective_of_epi f (OrderDual.toDual.injective (hn m hm))⟩

/-- `isNoetherianObject` is closed under quotients in an abelian category. -/
instance instIsClosedUnderQuotientsIsNoetherianObject :
    (isNoetherianObject (C := A)).IsClosedUnderQuotients where
  prop_of_epi f _ hX := by
    rw [← isNoetherianObject.is_iff] at hX ⊢
    exact isNoetherianObject_of_epi f

/-- `isArtinianObject` is closed under quotients in an abelian category. -/
instance instIsClosedUnderQuotientsIsArtinianObject :
    (isArtinianObject (C := A)).IsClosedUnderQuotients where
  prop_of_epi f _ hX := by
    rw [← isArtinianObject.is_iff] at hX ⊢
    exact isArtinianObject_of_epi f

end AbelianQuotients

end QuotientsAndEquivalences

/-! ### Induced subobject short exact sequences, Serre classes, and finite suprema -/

section SubobjectShortComplex

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasPullbacks A] [HasImages A]

/-- Given a short complex `S : ShortComplex A` and a subobject `T : Subobject S.X₂`,
`S.subobject T` is the induced short complex
`(Subobject.pullback S.f).obj T ⟶ T ⟶ imageSubobject (T.arrow ≫ S.g)`. -/
@[simps! X₁ X₂ X₃ f g]
noncomputable def ShortComplex.subobject (S : ShortComplex A) (T : Subobject S.X₂) :
    ShortComplex A :=
  ShortComplex.mk (Subobject.pullbackπ S.f T) (factorThruImageSubobject (T.arrow ≫ S.g)) <| by
    rw [← cancel_mono (imageSubobject (T.arrow ≫ S.g)).arrow, Category.assoc,
      imageSubobject_arrow_comp, zero_comp, ← Category.assoc,
      (Subobject.isPullback S.f T).w, Category.assoc, S.zero, comp_zero]

/-- Definitional formula for the induced subobject short complex `S.subobject T`. -/
theorem ShortComplex.subobject_def (S : ShortComplex A) (T : Subobject S.X₂) :
    S.subobject T =
      ShortComplex.mk (Subobject.pullbackπ S.f T) (factorThruImageSubobject (T.arrow ≫ S.g))
        (S.subobject T).zero :=
  rfl

/-- Functorial morphism `S.subobject T₁ ⟶ S.subobject T₂` induced by an inclusion `T₁ ≤ T₂` in
`Subobject S.X₂`. -/
@[simps]
noncomputable def ShortComplex.subobjectHomOfLE (S : ShortComplex A) {T₁ T₂ : Subobject S.X₂}
    (h : T₁ ≤ T₂) : S.subobject T₁ ⟶ S.subobject T₂ where
  τ₁ := Subobject.ofLE ((Subobject.pullback S.f).obj T₁) ((Subobject.pullback S.f).obj T₂)
    (leOfHom ((Subobject.pullback S.f).map (homOfLE h)))
  τ₂ := Subobject.ofLE T₁ T₂ h
  τ₃ := Subobject.ofLE (imageSubobject (T₁.arrow ≫ S.g)) (imageSubobject (T₂.arrow ≫ S.g))
    (by simpa only [Subobject.ofLE_arrow_assoc] using
      imageSubobject_comp_le (Subobject.ofLE T₁ T₂ h) (T₂.arrow ≫ S.g))
  comm₁₂ := by
    change Subobject.ofLE _ _ _ ≫ Subobject.pullbackπ S.f T₂ =
      Subobject.pullbackπ S.f T₁ ≫ Subobject.ofLE T₁ T₂ h
    rw [← cancel_mono T₂.arrow, Category.assoc, Category.assoc, Subobject.ofLE_arrow,
      (Subobject.isPullback S.f T₁).w, (Subobject.isPullback S.f T₂).w,
      Subobject.ofLE_arrow_assoc]
  comm₂₃ := by
    change Subobject.ofLE T₁ T₂ h ≫ factorThruImageSubobject (T₂.arrow ≫ S.g) =
      factorThruImageSubobject (T₁.arrow ≫ S.g) ≫ Subobject.ofLE _ _ _
    rw [← cancel_mono (imageSubobject (T₂.arrow ≫ S.g)).arrow, Category.assoc, Category.assoc,
      Subobject.ofLE_arrow, imageSubobject_arrow_comp, imageSubobject_arrow_comp,
      Subobject.ofLE_arrow_assoc]

/-- The induced morphism `S.subobjectHomOfLE (le_refl T)` is the identity on `S.subobject T`. -/
@[simp, grind =]
theorem ShortComplex.subobjectHomOfLE_refl (S : ShortComplex A) (T : Subobject S.X₂) :
    S.subobjectHomOfLE (le_refl T) = 𝟙 (S.subobject T) := by
  refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;> exact Subobject.ofLE_refl _

/-- Functoriality of `S.subobjectHomOfLE` under transitivity of subobject inclusions. -/
@[simp, grind =]
theorem ShortComplex.subobjectHomOfLE_trans (S : ShortComplex A) {T₁ T₂ T₃ : Subobject S.X₂}
    (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃) :
    S.subobjectHomOfLE h₁₂ ≫ S.subobjectHomOfLE h₂₃ = S.subobjectHomOfLE (h₁₂.trans h₂₃) := by
  refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;> exact Subobject.ofLE_comp_ofLE _ _ _ _ _

end SubobjectShortComplex

section ExtensionsAndSerre

variable {A : Type*} [Category* A] [Abelian A]

/-- If `S : ShortComplex A` is short exact in an abelian category, then for every subobject
`T : Subobject S.X₂`, the induced short complex `S.subobject T` is short exact. -/
theorem ShortComplex.ShortExact.subobject {S : ShortComplex A} (hS : S.ShortExact)
    (T : Subobject S.X₂) : (S.subobject T).ShortExact := by
  have := hS.mono_f
  have : Mono (S.subobject T).f := (Subobject.isPullback S.f T).mono_fst_of_mono
  have : Epi (S.subobject T).g :=
    inferInstanceAs (Epi (factorThruImageSubobject (T.arrow ≫ S.g)))
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ ?_) inferInstance
    inferInstance
  refine KernelFork.IsLimit.ofι _ _
    (fun {W} (x : W ⟶ (T : A)) (hx : x ≫ factorThruImageSubobject (T.arrow ≫ S.g) = 0) ↦ ?_)
    (fun {W} (x : W ⟶ (T : A)) (hx : x ≫ factorThruImageSubobject (T.arrow ≫ S.g) = 0) ↦ ?_)
    (fun {W} (x : W ⟶ (T : A)) (hx : x ≫ factorThruImageSubobject (T.arrow ≫ S.g) = 0) b hb ↦ ?_)
  · have hx' : (x ≫ T.arrow) ≫ S.g = 0 := by
      have h₁ := hx =≫ (imageSubobject (T.arrow ≫ S.g)).arrow
      simpa only [Category.assoc, imageSubobject_arrow_comp, zero_comp] using h₁
    obtain ⟨y, hy⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (x ≫ T.arrow) hx'
    exact (Subobject.isPullback S.f T).lift x y hy.symm
  · exact (Subobject.isPullback S.f T).lift_fst _ _ _
  · exact (cancel_mono (S.subobject T).f).mp
      (hb.trans ((Subobject.isPullback S.f T).lift_fst _ _ _).symm)

/-- **Five-lemma subobject rigidity**: along a short exact sequence `S : ShortComplex A` in an
abelian category, if `T₁ ≤ T₂` in `Subobject S.X₂` satisfy
`(Subobject.pullback S.f).obj T₁ = (Subobject.pullback S.f).obj T₂` and
`imageSubobject (T₁.arrow ≫ S.g) = imageSubobject (T₂.arrow ≫ S.g)`, then `T₁ = T₂`. -/
theorem ShortComplex.ShortExact.eq_of_le_of_pullback_eq_of_imageSubobject_eq {S : ShortComplex A}
    (hS : S.ShortExact) {T₁ T₂ : Subobject S.X₂} (hle : T₁ ≤ T₂)
    (hpull : (Subobject.pullback S.f).obj T₁ = (Subobject.pullback S.f).obj T₂)
    (him : imageSubobject (T₁.arrow ≫ S.g) = imageSubobject (T₂.arrow ≫ S.g)) :
    T₁ = T₂ := by
  have : IsIso (S.subobjectHomOfLE hle).τ₁ := (Subobject.isoOfEq _ _ hpull).isIso_hom
  have : IsIso (S.subobjectHomOfLE hle).τ₃ := (Subobject.isoOfEq _ _ him).isIso_hom
  have : IsIso (Subobject.ofLE T₁ T₂ hle) :=
    ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ (S.subobjectHomOfLE hle)
      (hS.subobject T₁) (hS.subobject T₂)
  exact le_antisymm hle (Subobject.le_of_comm (inv (Subobject.ofLE T₁ T₂ hle)) (by simp))

/-- Extension closure for Noetherian objects along a short exact sequence in an abelian
category. -/
theorem ShortComplex.ShortExact.isNoetherianObject_X₂ {S : ShortComplex A} (hS : S.ShortExact)
    [IsNoetherianObject S.X₁] [IsNoetherianObject S.X₃] : IsNoetherianObject S.X₂ := by
  rw [isNoetherianObject_iff_monotone_chain_condition]
  intro c
  obtain ⟨n₁, hn₁⟩ := monotone_chain_condition_of_isNoetherianObject
    ⟨fun k ↦ (Subobject.pullback S.f).obj (c k),
      fun _ _ h ↦ leOfHom ((Subobject.pullback S.f).map (homOfLE (c.monotone h)))⟩
  obtain ⟨n₂, hn₂⟩ := monotone_chain_condition_of_isNoetherianObject
    ⟨fun k ↦ imageSubobject ((c k).arrow ≫ S.g),
      fun i j h ↦ by
        simpa only [Subobject.ofLE_arrow_assoc] using
          imageSubobject_comp_le (Subobject.ofLE (c i) (c j) (c.monotone h))
            ((c j).arrow ≫ S.g)⟩
  refine ⟨max n₁ n₂, fun m hm ↦
    hS.eq_of_le_of_pullback_eq_of_imageSubobject_eq (c.monotone hm) ?_ ?_⟩
  · exact (hn₁ (max n₁ n₂) (le_max_left _ _)).symm.trans
      (hn₁ m ((le_max_left _ _).trans hm))
  · exact (hn₂ (max n₁ n₂) (le_max_right _ _)).symm.trans
      (hn₂ m ((le_max_right _ _).trans hm))

/-- Extension closure for Artinian objects along a short exact sequence in an abelian category. -/
theorem ShortComplex.ShortExact.isArtinianObject_X₂ {S : ShortComplex A} (hS : S.ShortExact)
    [IsArtinianObject S.X₁] [IsArtinianObject S.X₃] : IsArtinianObject S.X₂ := by
  rw [isArtinianObject_iff_antitone_chain_condition]
  intro c
  obtain ⟨n₁, hn₁⟩ := antitone_chain_condition_of_isArtinianObject
    ⟨fun k ↦ OrderDual.toDual ((Subobject.pullback S.f).obj (OrderDual.ofDual (c k))),
      fun _ _ h ↦ leOfHom ((Subobject.pullback S.f).map (homOfLE (c.monotone h)))⟩
  obtain ⟨n₂, hn₂⟩ := antitone_chain_condition_of_isArtinianObject
    ⟨fun k ↦ OrderDual.toDual (imageSubobject ((OrderDual.ofDual (c k)).arrow ≫ S.g)),
      fun i j h ↦ OrderDual.toDual_le_toDual.mpr <| by
        let u : Subobject S.X₂ := OrderDual.ofDual (c j)
        let v : Subobject S.X₂ := OrderDual.ofDual (c i)
        have huv : u ≤ v := c.monotone h
        have hcomp := imageSubobject_comp_le (Subobject.ofLE u v huv) (v.arrow ≫ S.g)
        rwa [Subobject.ofLE_arrow_assoc] at hcomp⟩
  refine ⟨max n₁ n₂, fun m hm ↦ ?_⟩
  apply OrderDual.toDual.injective
  symm
  refine hS.eq_of_le_of_pullback_eq_of_imageSubobject_eq (c.monotone hm) ?_ ?_
  · exact OrderDual.toDual.injective
      ((hn₁ m ((le_max_left _ _).trans hm)).symm.trans (hn₁ (max n₁ n₂) (le_max_left _ _)))
  · exact OrderDual.toDual.injective
      ((hn₂ m ((le_max_right _ _).trans hm)).symm.trans (hn₂ (max n₁ n₂) (le_max_right _ _)))

/-- `isNoetherianObject` is closed under extensions in an abelian category. -/
instance instIsClosedUnderExtensionsIsNoetherianObject :
    (isNoetherianObject (C := A)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [← isNoetherianObject.is_iff] at h₁ h₃ ⊢
    exact hS.isNoetherianObject_X₂

/-- `isArtinianObject` is closed under extensions in an abelian category. -/
instance instIsClosedUnderExtensionsIsArtinianObject :
    (isArtinianObject (C := A)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [← isArtinianObject.is_iff] at h₁ h₃ ⊢
    exact hS.isArtinianObject_X₂

/-- The Noetherian objects in an abelian category form a Serre class (`IsSerreClass`). -/
instance instIsSerreClassIsNoetherianObject : (isNoetherianObject (C := A)).IsSerreClass where

/-- The Artinian objects in an abelian category form a Serre class (`IsSerreClass`). -/
instance instIsSerreClassIsArtinianObject : (isArtinianObject (C := A)).IsSerreClass where

/-- Along any short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category, `X₂` is
Noetherian if and only if both `X₁` and `X₃` are Noetherian. -/
theorem ShortComplex.ShortExact.isNoetherianObject_X₂_iff {S : ShortComplex A}
    (hS : S.ShortExact) :
    IsNoetherianObject S.X₂ ↔ IsNoetherianObject S.X₁ ∧ IsNoetherianObject S.X₃ := by
  simpa only [IsNoetherianObject, ObjectProperty.is_iff] using
    (isNoetherianObject (C := A)).prop_iff_of_shortExact hS

/-- Along any short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category, `X₂` is
Artinian if and only if both `X₁` and `X₃` are Artinian. -/
theorem ShortComplex.ShortExact.isArtinianObject_X₂_iff {S : ShortComplex A}
    (hS : S.ShortExact) :
    IsArtinianObject S.X₂ ↔ IsArtinianObject S.X₁ ∧ IsArtinianObject S.X₃ := by
  simpa only [IsArtinianObject, ObjectProperty.is_iff] using
    (isArtinianObject (C := A)).prop_iff_of_shortExact hS

/-- Every Serre class in an abelian category is closed under binary coproducts. -/
instance instIsClosedUnderBinaryCoproductsOfIsSerreClass (P : ObjectProperty A)
    [P.IsSerreClass] : P.IsClosedUnderBinaryCoproducts :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' <| by
    rintro _ ⟨F, hF⟩
    exact P.prop_of_iso
      ((biprod.isoCoprod (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩)) ≪≫
        (HasColimit.isoOfNatIso (diagramIsoPair F)).symm)
      (P.prop_biprod (hF ⟨WalkingPair.left⟩) (hF ⟨WalkingPair.right⟩))

/-- Every Serre class in an abelian category is closed under finite coproducts. -/
instance instIsClosedUnderFiniteCoproductsOfIsSerreClass (P : ObjectProperty A)
    [P.IsSerreClass] : P.IsClosedUnderFiniteCoproducts :=
  ObjectProperty.IsClosedUnderFiniteCoproducts.mk'

/-- Every Serre class in an abelian category is closed under binary products. -/
instance instIsClosedUnderBinaryProductsOfIsSerreClass (P : ObjectProperty A)
    [P.IsSerreClass] : P.IsClosedUnderBinaryProducts :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' <| by
    rintro _ ⟨F, hF⟩
    exact P.prop_of_iso
      ((biprod.isoProd (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩)) ≪≫
        (HasLimit.isoOfNatIso (diagramIsoPair F)).symm)
      (P.prop_biprod (hF ⟨WalkingPair.left⟩) (hF ⟨WalkingPair.right⟩))

/-- Every Serre class in an abelian category is closed under finite products. -/
instance instIsClosedUnderFiniteProductsOfIsSerreClass (P : ObjectProperty A)
    [P.IsSerreClass] : P.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- Binary biproducts of Noetherian objects in an abelian category are Noetherian. -/
instance isNoetherianObject_biprod (X Y : A) [IsNoetherianObject X] [IsNoetherianObject Y] :
    IsNoetherianObject (X ⊞ Y) := by
  rw [IsNoetherianObject, ObjectProperty.is_iff]
  exact (isNoetherianObject (C := A)).prop_biprod
    ((isNoetherianObject.is_iff X).mp inferInstance)
    ((isNoetherianObject.is_iff Y).mp inferInstance)

/-- Binary biproducts of Artinian objects in an abelian category are Artinian. -/
instance isArtinianObject_biprod (X Y : A) [IsArtinianObject X] [IsArtinianObject Y] :
    IsArtinianObject (X ⊞ Y) := by
  rw [IsArtinianObject, ObjectProperty.is_iff]
  exact (isArtinianObject (C := A)).prop_biprod
    ((isArtinianObject.is_iff X).mp inferInstance)
    ((isArtinianObject.is_iff Y).mp inferInstance)

/-- Finite biproducts of Noetherian objects in an abelian category are Noetherian. -/
instance isNoetherianObject_biproduct {J : Type*} [Finite J] (f : J → A) [HasBiproduct f]
    [∀ j, IsNoetherianObject (f j)] : IsNoetherianObject (⨁ f) := by
  rw [IsNoetherianObject, ObjectProperty.is_iff]
  exact (isNoetherianObject (C := A)).prop_of_isColimit (biproduct.isColimit f) fun ⟨j⟩ ↦
    (isNoetherianObject.is_iff (f j)).mp inferInstance

/-- Finite biproducts of Artinian objects in an abelian category are Artinian. -/
instance isArtinianObject_biproduct {J : Type*} [Finite J] (f : J → A) [HasBiproduct f]
    [∀ j, IsArtinianObject (f j)] : IsArtinianObject (⨁ f) := by
  rw [IsArtinianObject, ObjectProperty.is_iff]
  exact (isArtinianObject (C := A)).prop_of_isColimit (biproduct.isColimit f) fun ⟨j⟩ ↦
    (isArtinianObject.is_iff (f j)).mp inferInstance

/-- Binary coproducts of Noetherian objects in an abelian category are Noetherian. -/
instance isNoetherianObject_coprod (X Y : A) [IsNoetherianObject X] [IsNoetherianObject Y] :
    IsNoetherianObject (X ⨿ Y) := by
  rw [IsNoetherianObject, ObjectProperty.is_iff]
  exact (isNoetherianObject (C := A)).prop_coprod X Y
    ((isNoetherianObject.is_iff X).mp inferInstance)
    ((isNoetherianObject.is_iff Y).mp inferInstance)

/-- Binary coproducts of Artinian objects in an abelian category are Artinian. -/
instance isArtinianObject_coprod (X Y : A) [IsArtinianObject X] [IsArtinianObject Y] :
    IsArtinianObject (X ⨿ Y) := by
  rw [IsArtinianObject, ObjectProperty.is_iff]
  exact (isArtinianObject (C := A)).prop_coprod X Y
    ((isArtinianObject.is_iff X).mp inferInstance)
    ((isArtinianObject.is_iff Y).mp inferInstance)

/-- Finite coproducts of Noetherian objects in an abelian category are Noetherian. -/
instance isNoetherianObject_coproduct {J : Type*} [Finite J] (f : J → A) [HasCoproduct f]
    [∀ j, IsNoetherianObject (f j)] : IsNoetherianObject (∐ f) := by
  rw [IsNoetherianObject, ObjectProperty.is_iff]
  exact (isNoetherianObject (C := A)).prop_coproduct fun j ↦
    (isNoetherianObject.is_iff (f j)).mp inferInstance

/-- Finite coproducts of Artinian objects in an abelian category are Artinian. -/
instance isArtinianObject_coproduct {J : Type*} [Finite J] (f : J → A) [HasCoproduct f]
    [∀ j, IsArtinianObject (f j)] : IsArtinianObject (∐ f) := by
  rw [IsArtinianObject, ObjectProperty.is_iff]
  exact (isArtinianObject (C := A)).prop_coproduct fun j ↦
    (isArtinianObject.is_iff (f j)).mp inferInstance

namespace Subobject

/-- In an abelian category, the canonical coproduct comparison morphism
`(S₁ : A) ⨿ (S₂ : A) ⟶ ((S₁ ⊔ S₂ : Subobject X) : A)` is an epimorphism. -/
instance epi_coprod_desc_ofLE_sup {X : A} (S₁ S₂ : Subobject X) :
    Epi (coprod.desc (Subobject.ofLE S₁ (S₁ ⊔ S₂) le_sup_left)
      (Subobject.ofLE S₂ (S₁ ⊔ S₂) le_sup_right)) := by
  set p := coprod.desc (Subobject.ofLE S₁ (S₁ ⊔ S₂) le_sup_left)
    (Subobject.ofLE S₂ (S₁ ⊔ S₂) le_sup_right)
  have hp_fac : p = factorThruImageSubobject p ≫ (imageSubobject p).arrow :=
    (imageSubobject_arrow_comp p).symm
  let m : (imageSubobject p : A) ⟶ X := (imageSubobject p).arrow ≫ (S₁ ⊔ S₂).arrow
  have hS₁ : S₁ ≤ Subobject.mk m :=
    Subobject.le_mk_of_comm (coprod.inl ≫ factorThruImageSubobject p) <| by
      simp [m, p, reassoc_of% imageSubobject_arrow_comp p]
  have hS₂ : S₂ ≤ Subobject.mk m :=
    Subobject.le_mk_of_comm (coprod.inr ≫ factorThruImageSubobject p) <| by
      simp [m, p, reassoc_of% imageSubobject_arrow_comp p]
  have hsup : S₁ ⊔ S₂ ≤ Subobject.mk m := sup_le hS₁ hS₂
  have hsplit : Epi (imageSubobject p).arrow := by
    have heq : Subobject.ofLEMk (S₁ ⊔ S₂) m hsup ≫ (imageSubobject p).arrow = 𝟙 _ := by
      rw [← cancel_mono (S₁ ⊔ S₂).arrow, Category.assoc, Category.id_comp]
      exact Subobject.ofLEMk_comp hsup
    exact @epi_of_epi _ _ _ _ _ (Subobject.ofLEMk (S₁ ⊔ S₂) m hsup) (imageSubobject p).arrow
      (by rw [heq]; infer_instance)
  rw [hp_fac]
  exact epi_comp _ _

/-- The bottom subobject `⊥ : Subobject X` in an abelian category is Noetherian. -/
instance isNoetherianObject_bot (X : A) :
    IsNoetherianObject ((⊥ : Subobject X) : A) :=
  isNoetherianObject_of_isZero (IsZero.of_iso (isZero_zero A) Subobject.botCoeIsoZero)

/-- The bottom subobject `⊥ : Subobject X` in an abelian category is Artinian. -/
instance isArtinianObject_bot (X : A) :
    IsArtinianObject ((⊥ : Subobject X) : A) :=
  isArtinianObject_of_isZero (IsZero.of_iso (isZero_zero A) Subobject.botCoeIsoZero)

end Subobject

/-- The join `S₁ ⊔ S₂` of two Noetherian subobjects in an abelian category is Noetherian. -/
theorem Subobject.isNoetherianObject_sup {X : A} (S₁ S₂ : Subobject X)
    [IsNoetherianObject (S₁ : A)] [IsNoetherianObject (S₂ : A)] :
    IsNoetherianObject ((S₁ ⊔ S₂ : Subobject X) : A) :=
  isNoetherianObject_of_epi
    (coprod.desc (Subobject.ofLE S₁ (S₁ ⊔ S₂) le_sup_left)
      (Subobject.ofLE S₂ (S₁ ⊔ S₂) le_sup_right))

/-- The join `S₁ ⊔ S₂` of two Artinian subobjects in an abelian category is Artinian. -/
theorem Subobject.isArtinianObject_sup {X : A} (S₁ S₂ : Subobject X)
    [IsArtinianObject (S₁ : A)] [IsArtinianObject (S₂ : A)] :
    IsArtinianObject ((S₁ ⊔ S₂ : Subobject X) : A) :=
  isArtinianObject_of_epi
    (coprod.desc (Subobject.ofLE S₁ (S₁ ⊔ S₂) le_sup_left)
      (Subobject.ofLE S₂ (S₁ ⊔ S₂) le_sup_right))

/-- A finite supremum `F.sup S` of Noetherian subobjects in an abelian category is Noetherian. -/
theorem Subobject.isNoetherianObject_finsetSup {X : A} {I : Type*} (F : Finset I)
    (S : I → Subobject X) (hS : ∀ i ∈ F, IsNoetherianObject (S i : A)) :
    IsNoetherianObject ((F.sup S : Subobject X) : A) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    infer_instance
  | insert i F hi ih =>
    rw [Finset.sup_insert]
    have : IsNoetherianObject (S i : A) := hS i (Finset.mem_insert_self i F)
    have : IsNoetherianObject ((F.sup S : Subobject X) : A) :=
      ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
    exact Subobject.isNoetherianObject_sup (S i) (F.sup S)

/-- A finite supremum `F.sup S` of Artinian subobjects in an abelian category is Artinian. -/
theorem Subobject.isArtinianObject_finsetSup {X : A} {I : Type*} (F : Finset I)
    (S : I → Subobject X) (hS : ∀ i ∈ F, IsArtinianObject (S i : A)) :
    IsArtinianObject ((F.sup S : Subobject X) : A) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    infer_instance
  | insert i F hi ih =>
    rw [Finset.sup_insert]
    have : IsArtinianObject (S i : A) := hS i (Finset.mem_insert_self i F)
    have : IsArtinianObject ((F.sup S : Subobject X) : A) :=
      ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
    exact Subobject.isArtinianObject_sup (S i) (F.sup S)

/-- In a locally small, well-powered abelian category with small wide pullbacks and small
coproducts, a finite indexed supremum `⨆ i, S i` of Noetherian subobjects is Noetherian. -/
theorem Subobject.isNoetherianObject_iSup [LocallySmall.{w} A] [WellPowered.{w} A]
    [HasWidePullbacks.{w} A] [HasCoproducts.{w} A] {X : A} {I : Type*} [Finite I]
    (S : I → Subobject X) [hS : ∀ i, IsNoetherianObject (S i : A)] :
    IsNoetherianObject ((⨆ i, S i : Subobject X) : A) := by
  cases nonempty_fintype I
  rw [← Finset.sup_univ_eq_iSup]
  exact Subobject.isNoetherianObject_finsetSup Finset.univ S fun i _ ↦ hS i

/-- In a locally small, well-powered abelian category with small wide pullbacks and small
coproducts, a finite indexed supremum `⨆ i, S i` of Artinian subobjects is Artinian. -/
theorem Subobject.isArtinianObject_iSup [LocallySmall.{w} A] [WellPowered.{w} A]
    [HasWidePullbacks.{w} A] [HasCoproducts.{w} A] {X : A} {I : Type*} [Finite I]
    (S : I → Subobject X) [hS : ∀ i, IsArtinianObject (S i : A)] :
    IsArtinianObject ((⨆ i, S i : Subobject X) : A) := by
  cases nonempty_fintype I
  rw [← Finset.sup_univ_eq_iSup]
  exact Subobject.isArtinianObject_finsetSup Finset.univ S fun i _ ↦ hS i

/-! ### Cokernel–kernel identity and supremum image criterion -/

/-- In an abelian category, every subobject `S : Subobject X` is the kernel subobject of its
cokernel projection `cokernel.π S.arrow`. -/
@[simp, grind =]
theorem Subobject.kernelSubobject_cokernel_π {X : A} (S : Subobject X) :
    kernelSubobject (cokernel.π S.arrow) = S := by
  refine le_antisymm ?_ (le_kernelSubobject _ _ (cokernel.condition S.arrow))
  exact Subobject.le_of_comm
    (Abelian.monoLift S.arrow _ (kernelSubobject_arrow_comp (cokernel.π S.arrow)))
    (Abelian.monoLift_comp _ _ _)

/-- **Supremum image criterion**: in an abelian category, for any subobjects
`S₁, S₂ : Subobject X`, the image of `S₁ ⊔ S₂` under `cokernel.π S₂.arrow` coincides with the
image of `S₁` under `cokernel.π S₂.arrow`. -/
@[simp, grind =]
theorem Subobject.imageSubobject_sup_arrow_comp_cokernel_π {X : A} (S₁ S₂ : Subobject X) :
    imageSubobject ((S₁ ⊔ S₂).arrow ≫ cokernel.π S₂.arrow) =
      imageSubobject (S₁.arrow ≫ cokernel.π S₂.arrow) := by
  refine le_antisymm ?_ ?_
  · let p := coprod.desc (Subobject.ofLE S₁ (S₁ ⊔ S₂) le_sup_left)
      (Subobject.ofLE S₂ (S₁ ⊔ S₂) le_sup_right)
    rw [← imageSubobject_comp_eq_of_epi p]
    have hfac : p ≫ (S₁ ⊔ S₂).arrow ≫ cokernel.π S₂.arrow =
        coprod.desc (𝟙 (S₁ : A)) 0 ≫ S₁.arrow ≫ cokernel.π S₂.arrow := by
      ext <;> simp [p]
    rw [hfac]
    exact imageSubobject_comp_le _ _
  · simpa only [Subobject.ofLE_arrow_assoc] using
      imageSubobject_comp_le (Subobject.ofLE S₁ (S₁ ⊔ S₂) le_sup_left)
        ((S₁ ⊔ S₂).arrow ≫ cokernel.π S₂.arrow)

end ExtensionsAndSerre

end CategoryTheory

/-! ### Noetherian and Artinian objects in `ModuleCat R` and separating witnesses -/

namespace ModuleCat

section Ring

variable {R : Type*} [Ring R]

/-- An object `M : ModuleCat R` is Noetherian if and only if `M` is a left Noetherian `R`-module
(`IsNoetherian R M`). -/
@[simp, grind =]
theorem isNoetherianObject_iff (M : ModuleCat R) :
    IsNoetherianObject M ↔ IsNoetherian R M := by
  simp only [IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject, isNoetherian_iff]
  exact ⟨fun _ ↦ (ModuleCat.subobjectModule M).symm.strictMono.wellFoundedGT,
    fun _ ↦ (ModuleCat.subobjectModule M).strictMono.wellFoundedGT⟩

/-- An object `M : ModuleCat R` is Artinian if and only if `M` is a left Artinian `R`-module
(`IsArtinian R M`). -/
@[simp, grind =]
theorem isArtinianObject_iff (M : ModuleCat R) :
    IsArtinianObject M ↔ IsArtinian R M := by
  simp only [IsArtinianObject, ObjectProperty.is_iff, isArtinianObject]
  exact ⟨fun _ ↦ (ModuleCat.subobjectModule M).symm.strictMono.wellFoundedLT,
    fun _ ↦ (ModuleCat.subobjectModule M).strictMono.wellFoundedLT⟩

/-- Every finitely generated left `R`-module over a left Noetherian ring `R` is a Noetherian
object of `ModuleCat R`. -/
theorem isNoetherianObject_of [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsNoetherianObject (ModuleCat.of R M) :=
  (isNoetherianObject_iff (ModuleCat.of R M)).mpr inferInstance

/-- Every finitely generated left `R`-module over a left Artinian ring `R` is an Artinian object
of `ModuleCat R`. -/
theorem isArtinianObject_of [IsArtinianRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsArtinianObject (ModuleCat.of R M) :=
  (isArtinianObject_iff (ModuleCat.of R M)).mpr inferInstance

/-- The regular module `ModuleCat.of R R` over a left Noetherian ring `R` is a Noetherian
object. -/
theorem isNoetherianObject_self [IsNoetherianRing R] :
    IsNoetherianObject (ModuleCat.of R R) :=
  isNoetherianObject_of

/-- The regular module `ModuleCat.of R R` over a left Artinian ring `R` is an Artinian object. -/
theorem isArtinianObject_self [IsArtinianRing R] :
    IsArtinianObject (ModuleCat.of R R) :=
  isArtinianObject_of

end Ring

section SeparatingWitnesses

/-- `ModuleCat.of ℤ (ZMod 2)` is a nontrivial object in `ModuleCat ℤ`. -/
theorem nontrivial_zmod_two : Nontrivial (ModuleCat.of ℤ (ZMod 2)) :=
  inferInstanceAs (Nontrivial (ZMod 2))

/-- `ModuleCat.of ℤ (ZMod 2)` is a Noetherian object of `ModuleCat ℤ`. -/
scoped instance instIsNoetherianObjectZModTwo : IsNoetherianObject (ModuleCat.of ℤ (ZMod 2)) :=
  isNoetherianObject_of

/-- `ModuleCat.of ℤ (ZMod 2)` is an Artinian object of `ModuleCat ℤ`. -/
scoped instance instIsArtinianObjectZModTwo : IsArtinianObject (ModuleCat.of ℤ (ZMod 2)) :=
  (isArtinianObject_iff _).mpr (isArtinian_of_finite (R := ℤ) (M := ZMod 2))

/-- `ModuleCat.of ℤ ℤ` is a Noetherian object of `ModuleCat ℤ`. -/
scoped instance instIsNoetherianObjectInt : IsNoetherianObject (ModuleCat.of ℤ ℤ) :=
  isNoetherianObject_self

/-- Separating witness: `ModuleCat.of ℤ ℤ` is not an Artinian object of `ModuleCat ℤ`. -/
theorem not_isArtinianObject_int : ¬ IsArtinianObject (ModuleCat.of ℤ ℤ) := by
  rw [isArtinianObject_iff]
  intro hArt
  refine not_strictAnti_of_wellFoundedLT (f := fun n : ℕ ↦ Ideal.span {((2 : ℤ) ^ n)}) ?_
  refine strictAnti_nat_of_succ_lt fun n ↦ lt_of_le_of_ne ?_ ?_
  · rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨2, by ring⟩
  · intro heq
    obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.mp heq.ge
    have hpow : ((2 : ℤ) ^ n) ≠ 0 := pow_ne_zero n (by decide)
    have h₁ : (1 : ℤ) = 2 * c := mul_left_cancel₀ hpow (by simpa [pow_succ, mul_assoc] using hc)
    omega

private lemma isArtinian_pruferGroup {p : ℕ} (hp : p.Prime) :
    IsArtinian ℤ (Rat.PruferGroup p) := by
  change WellFoundedLT (Submodule ℤ (Rat.PruferGroup p))
  rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f ↦ ?_⟩
  have hf_anti : StrictAnti f := fun a b hab ↦ f.map_rel_iff.mpr hab
  have hlt01 : f 1 < f 0 := hf_anti Nat.zero_lt_one
  have hne_top : (f 1).toAddSubgroup ≠ ⊤ := fun htop ↦
    hlt01.ne <| Submodule.ext fun x ↦
      ⟨fun hx ↦ hlt01.le hx, fun _ ↦ (AddSubgroup.eq_top_iff' _).mp htop x⟩
  have : Finite (f 1) :=
    (Rat.PruferGroup.eq_top_or_finite_addSubgroup hp (f 1).toAddSubgroup).resolve_left hne_top
  let g : ℕ → Submodule ℤ (f 1) := fun n ↦ (f (n + 1)).comap (f 1).subtype
  have hg_anti : StrictAnti g := strictAnti_nat_of_succ_lt fun n ↦ by
    have hlt : f (n + 2) < f (n + 1) := hf_anti (Nat.lt_succ_self (n + 1))
    have hle1 : f (n + 1) ≤ f 1 := hf_anti.antitone (Nat.succ_le_succ (Nat.zero_le n))
    refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
    obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.exists_of_lt hlt
    have hx_mem : (⟨x, hle1 hx1⟩ : f 1) ∈ g n := hx1
    rw [← heq] at hx_mem
    exact (hx2 hx_mem).elim
  have : IsArtinian ℤ (f 1) := isArtinian_of_finite
  exact not_strictAnti_of_wellFoundedLT g hg_anti

private lemma not_isNoetherian_pruferGroup {p : ℕ} (hp : p.Prime) :
    ¬ IsNoetherian ℤ (Rat.PruferGroup p) := by
  intro hN
  have hfg : (⊤ : Submodule ℤ (Rat.PruferGroup p)).FG := hN.noetherian ⊤
  rcases Submodule.fg_def.mp hfg with ⟨S, hSfin, hSpan⟩
  lift S to Finset (Rat.PruferGroup p) using hSfin
  choose k hk using fun x : S ↦ Rat.PruferGroup.exists_pow_smul_eq_zero hp x.1
  let K := S.attach.sup k
  have hkill_gen : ∀ x ∈ (S : Set (Rat.PruferGroup p)), (p ^ K) • x = 0 := by
    intro x hx
    have hle : k ⟨x, hx⟩ ≤ K := Finset.le_sup (Finset.mem_attach S ⟨x, hx⟩)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, mul_comm, mul_nsmul', hk ⟨x, hx⟩, nsmul_zero]
  have hkill_all : ∀ y : Rat.PruferGroup p, (p ^ K) • y = 0 := by
    intro y
    have hy : y ∈ Submodule.span ℤ (S : Set (Rat.PruferGroup p)) := hSpan ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · exact hkill_gen
    · exact nsmul_zero _
    · intro a b _ _ ha hb
      rw [nsmul_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [← natCast_zsmul, smul_comm, natCast_zsmul, ha, smul_zero]
  have hord := Rat.addOrderOf_pruferGen hp (K + 1)
  have hdvd : addOrderOf (Rat.pruferGen p (K + 1)) ∣ p ^ K :=
    addOrderOf_dvd_of_nsmul_eq_zero (hkill_all (Rat.pruferGen p (K + 1)))
  rw [hord] at hdvd
  exact absurd (Nat.le_of_dvd (pow_pos hp.pos K) hdvd)
    (Nat.not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self K)))

/-- For any prime `p`, the Prüfer `p`-group `ModuleCat.of ℤ (Rat.PruferGroup p)` is an Artinian
object of `ModuleCat ℤ`. -/
theorem isArtinianObject_pruferGroup {p : ℕ} (hp : p.Prime) :
    IsArtinianObject (ModuleCat.of ℤ (Rat.PruferGroup p)) :=
  (isArtinianObject_iff _).mpr (isArtinian_pruferGroup hp)

/-- For any prime `p`, the Prüfer `p`-group `ModuleCat.of ℤ (Rat.PruferGroup p)` is not a
Noetherian object of `ModuleCat ℤ`. -/
theorem not_isNoetherianObject_pruferGroup {p : ℕ} (hp : p.Prime) :
    ¬ IsNoetherianObject (ModuleCat.of ℤ (Rat.PruferGroup p)) :=
  (isNoetherianObject_iff _).not.mpr (not_isNoetherian_pruferGroup hp)

/-- Concrete separating witness: the Prüfer `2`-group `ModuleCat.of ℤ (Rat.PruferGroup 2)` is an
Artinian object of `ModuleCat ℤ`. -/
theorem isArtinianObject_pruferGroup_two :
    IsArtinianObject (ModuleCat.of ℤ (Rat.PruferGroup 2)) :=
  isArtinianObject_pruferGroup Nat.prime_two

/-- Concrete separating witness: the Prüfer `2`-group `ModuleCat.of ℤ (Rat.PruferGroup 2)` is not
a Noetherian object of `ModuleCat ℤ`. -/
theorem not_isNoetherianObject_pruferGroup_two :
    ¬ IsNoetherianObject (ModuleCat.of ℤ (Rat.PruferGroup 2)) :=
  not_isNoetherianObject_pruferGroup Nat.prime_two

/-- Over any nontrivial ring `R`, the countable direct sum `ModuleCat.of R (ℕ →₀ R)` is not a
Noetherian object of `ModuleCat R`. -/
theorem not_isNoetherianObject_finsupp_nat (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsNoetherianObject (ModuleCat.of R (ℕ →₀ R)) := by
  rw [isNoetherianObject_iff, isNoetherian_iff]
  intro hwf
  let U : ℕ → Submodule R (ℕ →₀ R) := fun n ↦
    { carrier := {f | ∀ k ≥ n, f k = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {f g} hf hg k hk ↦ by simp [hf k hk, hg k hk]
      smul_mem' := fun r {f} hf k hk ↦ by simp [hf k hk] }
  refine not_strictMono_of_wellFoundedGT U (strictMono_nat_of_lt_succ fun n ↦ ?_)
  refine lt_of_le_of_ne (fun f hf k hk ↦ hf k (Nat.le_of_succ_le hk)) fun heq ↦ ?_
  have hmem : Finsupp.single n (1 : R) ∈ U (n + 1) := fun k hk ↦
    Finsupp.single_eq_of_ne (Nat.ne_of_gt hk)
  rw [← heq] at hmem
  have hzero : (Finsupp.single n (1 : R)) n = 0 := hmem n le_rfl
  rw [Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

/-- Over any nontrivial ring `R`, the countable direct sum `ModuleCat.of R (ℕ →₀ R)` is not an
Artinian object of `ModuleCat R`. -/
theorem not_isArtinianObject_finsupp_nat (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsArtinianObject (ModuleCat.of R (ℕ →₀ R)) := by
  rw [isArtinianObject_iff]
  intro hwf
  let V : ℕ → Submodule R (ℕ →₀ R) := fun n ↦
    { carrier := {f | ∀ k < n, f k = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {f g} hf hg k hk ↦ by simp [hf k hk, hg k hk]
      smul_mem' := fun r {f} hf k hk ↦ by simp [hf k hk] }
  refine not_strictAnti_of_wellFoundedLT V (strictAnti_nat_of_succ_lt fun n ↦ ?_)
  refine lt_of_le_of_ne (fun f hf k hk ↦ hf k (Nat.lt_succ_of_lt hk)) fun heq ↦ ?_
  have hmem : Finsupp.single n (1 : R) ∈ V n := fun k hk ↦
    Finsupp.single_eq_of_ne (Nat.ne_of_lt hk)
  rw [← heq] at hmem
  have hzero : (Finsupp.single n (1 : R)) n = 0 := hmem n (Nat.lt_succ_self n)
  rw [Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

/-- Concrete separating witness: `ModuleCat.of ℤ (ℕ →₀ ℤ)` is not a Noetherian object of
`ModuleCat ℤ`. -/
theorem not_isNoetherianObject_finsupp_nat_int :
    ¬ IsNoetherianObject (ModuleCat.of ℤ (ℕ →₀ ℤ)) :=
  not_isNoetherianObject_finsupp_nat ℤ

/-- Concrete separating witness: `ModuleCat.of ℤ (ℕ →₀ ℤ)` is not an Artinian object of
`ModuleCat ℤ`. -/
theorem not_isArtinianObject_finsupp_nat_int :
    ¬ IsArtinianObject (ModuleCat.of ℤ (ℕ →₀ ℤ)) :=
  not_isArtinianObject_finsupp_nat ℤ

end SeparatingWitnesses

end ModuleCat
