module

public import PaperLib.CategoryTheory.Abelian.LocallyFinite.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

import Mathlib.Order.Bounds.OrderIso
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Subobject (AB5), Directed Union Colimits, and Hom-Colimit Bijections

This module develops the subobject-lattice `(AB5)` exactness condition `HasSubobjectAB5` (directed
suprema in `Subobject X` distributing over binary meets), its satisfaction by Grothendieck abelian
categories, equivalence invariance, colimit presentations of directed subobject unions via graph
subobjects in `X ⊞ Z`, factorization of morphisms out of finitely generated objects, and the
hom-colimit and double limit-colimit isomorphisms in `AddCommGrpCat`.

## Main declarations

- `CategoryTheory.HasSubobjectAB5`, `CategoryTheory.HasSubobjectAB5.of_orderIso`,
  `CategoryTheory.Equivalence.hasSubobjectAB5_iff`,
  `CategoryTheory.IsGrothendieckAbelian.instHasSubobjectAB5`: subobject `(AB5)`, transfer along
  objectwise subobject order isomorphisms and equivalences, and Grothendieck instance.
- `CategoryTheory.Subobject.hom_ext_of_isLUB_top`,
  `CategoryTheory.Subobject.isColimitDirectedCocone`: epimorphic jointness and colimit
  presentation of directed subobject unions under subobject LUBs and `(AB5)`.
- `CategoryTheory.IsFGObject.exists_factors_of_isLUB_top`,
  `CategoryTheory.IsFGObject.isColimitCoyonedaDirectedCocone`,
  `CategoryTheory.IsFGObject.isColimitPreadditiveCoyonedaDirectedCocone`,
  `CategoryTheory.IsFGObject.colimitPreadditiveCoyonedaIso`,
  `CategoryTheory.Subobject.homIsoLimitColimit`: factorization out of finitely generated objects and
  the hom-colimit / double limit-colimit isomorphisms.
-/

@[expose] public section

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

namespace CategoryTheory

/-! ### Subobject AB5, directed union colimits, and hom-colimit bijections -/

section SubobjectAB5AndHomBijections

/-- An abelian category `A` satisfies **subobject `(AB5)`** (`HasSubobjectAB5 A`) if in every
`Subobject X`, least upper bounds of nonempty upward-directed sets distribute over `· ⊓ T`. -/
@[mk_iff]
class HasSubobjectAB5 (A : Type*) [Category* A] [Abelian A] : Prop where
  /-- Nonempty upward-directed least upper bounds in `Subobject X` distribute over `· ⊓ T`. -/
  isLUB_inf :
    ∀ {X : A} {S : Set (Subobject X)} {U : Subobject X},
      S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S U →
        ∀ T : Subobject X, IsLUB ((· ⊓ T) '' S) (U ⊓ T)

section GeneralAB5

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- Indexed form of `HasSubobjectAB5.isLUB_inf` for any nonempty directed `s : I → Subobject X`. -/
theorem HasSubobjectAB5.isLUB_range_inf [HasSubobjectAB5 A] {X : A} {I : Sort*} [Nonempty I]
    {s : I → Subobject X} {U : Subobject X} (hs : Directed (· ≤ ·) s)
    (hlub : IsLUB (Set.range s) U) (T : Subobject X) :
    IsLUB (Set.range fun i ↦ s i ⊓ T) (U ⊓ T) := by
  have h := HasSubobjectAB5.isLUB_inf (Set.range_nonempty s) hs.directedOn_range hlub T
  rwa [← Set.range_comp'] at h

/-- Under `HasSubobjectAB5 A` with complete subobject lattices, `sSup S ⊓ T = ⨆ s ∈ S, (s ⊓ T)`. -/
theorem HasSubobjectAB5.sSup_inf_eq [LocallySmall.{w} A] [WellPowered.{w} A]
    [HasWidePullbacks.{w} A] [HasCoproducts.{w} A] [HasSubobjectAB5 A] {X : A}
    {S : Set (Subobject X)} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) (T : Subobject X) :
    sSup S ⊓ T = ⨆ s ∈ S, (s ⊓ T) := by
  have h := HasSubobjectAB5.isLUB_inf hne hdir (isLUB_sSup S) T
  rw [isLUB_iff_sSup_eq, sSup_image] at h
  exact h.symm

/-- Under `HasSubobjectAB5 A` with complete subobject lattices, `(⨆ i, s i) ⊓ T = ⨆ i, s i ⊓ T`. -/
theorem HasSubobjectAB5.iSup_inf_eq [LocallySmall.{w} A] [WellPowered.{w} A]
    [HasWidePullbacks.{w} A] [HasCoproducts.{w} A] [HasSubobjectAB5 A] {X : A}
    {I : Sort*} [Nonempty I] {s : I → Subobject X} (hs : Directed (· ≤ ·) s) (T : Subobject X) :
    (⨆ i, s i) ⊓ T = ⨆ i, (s i ⊓ T) := by
  have h := HasSubobjectAB5.isLUB_range_inf hs isLUB_iSup T
  rw [isLUB_iff_sSup_eq, sSup_range] at h
  exact h.symm

/-- `sSup` characterization of `HasSubobjectAB5 A` when `A` has complete subobject lattices. -/
theorem hasSubobjectAB5_iff_sSup_inf_eq [LocallySmall.{w} A] [WellPowered.{w} A]
    [HasWidePullbacks.{w} A] [HasCoproducts.{w} A] :
    HasSubobjectAB5 A ↔
      ∀ (X : A) (S : Set (Subobject X)),
        S.Nonempty → DirectedOn (· ≤ ·) S → ∀ T : Subobject X, sSup S ⊓ T = ⨆ s ∈ S, (s ⊓ T) := by
  simp only [hasSubobjectAB5_iff, isLUB_iff_sSup_eq, sSup_image]
  exact ⟨fun h X S hne hdir T ↦ (h hne hdir rfl T).symm,
    fun h _ S _ hne hdir hU T ↦ hU ▸ (h _ S hne hdir T).symm⟩

private lemma isLUB_inf_imp_of_orderIso {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]
    (e : α ≃o β)
    (h : ∀ {S : Set α} {u : α}, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S u →
      ∀ t : α, IsLUB ((· ⊓ t) '' S) (u ⊓ t))
    {S : Set β} {u : β} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S u)
    (t : β) : IsLUB ((· ⊓ t) '' S) (u ⊓ t) := by
  have hdir' : DirectedOn (· ≤ ·) (e.symm '' S) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.symm.monotone hxz, e.symm.monotone hyz⟩
  have hlub' : IsLUB (e.symm '' S) (e.symm u) := by
    rw [← OrderIso.isLUB_image (f := e)]
    simpa [Set.image_image] using hlub
  have hinf := h (hne.image _) hdir' hlub' (e.symm t)
  rw [← e.symm.map_inf u t, ← OrderIso.isLUB_image (f := e)] at hinf
  convert hinf using 1
  ext b
  simp [e.map_inf]

/-- Construct `HasSubobjectAB5 A` from objectwise subobject order isomorphisms
`Subobject X ≃o Subobject (G X)` into an abelian category `B` satisfying `HasSubobjectAB5`. -/
theorem HasSubobjectAB5.of_orderIso (G : A → B) (e : ∀ X : A, Subobject X ≃o Subobject (G X))
    [HasSubobjectAB5 B] : HasSubobjectAB5 A where
  isLUB_inf {X _ _} hne hdir hlub T :=
    isLUB_inf_imp_of_orderIso (e X).symm HasSubobjectAB5.isLUB_inf hne hdir hlub T

/-- Equivalence invariance of `HasSubobjectAB5`. -/
theorem Equivalence.hasSubobjectAB5_iff (e : A ≌ B) :
    HasSubobjectAB5 A ↔ HasSubobjectAB5 B :=
  ⟨fun _ ↦ HasSubobjectAB5.of_orderIso e.inverse.obj e.symm.subobjectOrderIso,
   fun _ ↦ HasSubobjectAB5.of_orderIso e.functor.obj e.subobjectOrderIso⟩

/-- Every `w`-Grothendieck abelian category satisfies `HasSubobjectAB5`. -/
instance IsGrothendieckAbelian.instHasSubobjectAB5 [IsGrothendieckAbelian.{w} A] :
    HasSubobjectAB5 A := by
  rw [hasSubobjectAB5_iff_sSup_inf_eq.{w}]
  intro X S hne hdir T
  have : Small.{w} S := small_subset (Set.subset_univ S)
  let J : Type w := Shrink.{w} S
  let u : J → Subobject X := fun j ↦ ((equivShrink.{w} S).symm j).1
  let _ : PartialOrder J := PartialOrder.lift u fun _ _ h ↦
    (equivShrink.{w} S).symm.injective (Subtype.ext h)
  have : Nonempty J := Nonempty.map (equivShrink.{w} S) hne.to_subtype
  have : IsDirectedOrder J := ⟨fun j₁ j₂ ↦ by
    obtain ⟨z, hz, h₁, h₂⟩ := hdir (u j₁) ((equivShrink.{w} S).symm j₁).2
      (u j₂) ((equivShrink.{w} S).symm j₂).2
    exact ⟨equivShrink.{w} S ⟨z, hz⟩, show u j₁ ≤ _ by simpa [u] using h₁,
      show u j₂ ≤ _ by simpa [u] using h₂⟩⟩
  let F : J ⥤ MonoOver X := Subobject.monoOverFunctor u fun _ _ h ↦ h
  have hF := IsGrothendieckAbelian.iSup_monoOver_inf_eq (A := A) X F T
  simp_rw [show ∀ j : J, Subobject.mk (F.obj j).obj.hom = u j from fun _ ↦ Subobject.mk_arrow _]
    at hF
  calc
    sSup S ⊓ T = (⨆ j : J, u j) ⊓ T := by
      rw [sSup_eq_iSup', (equivShrink.{w} S).symm.iSup_comp (g := fun x : S ↦ (x : Subobject X))]
    _ = ⨆ j : J, (u j ⊓ T) := hF
    _ = ⨆ s ∈ S, (s ⊓ T) := by
      rw [(equivShrink.{w} S).symm.iSup_comp (g := fun x : S ↦ (x : Subobject X) ⊓ T),
        ← iSup_subtype'']

end GeneralAB5

section DirectedColimitAndHomBijections

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Morphisms out of `X` agree if they agree on a family `s : I → Subobject X` with LUB `⊤`. -/
theorem Subobject.hom_ext_of_isLUB_top {X Z : A} {I : Sort*} {s : I → Subobject X}
    (hlub : IsLUB (Set.range s) ⊤) {f₁ f₂ : X ⟶ Z}
    (h : ∀ i : I, (s i).arrow ≫ f₁ = (s i).arrow ≫ f₂) : f₁ = f₂ := by
  have hker : kernelSubobject (f₁ - f₂) = ⊤ := top_unique <| hlub.2 <| by
    rintro _ ⟨i, rfl⟩
    rw [← Subobject.arrow_factors_iff_le, kernelSubobject_factors_iff, Preadditive.comp_sub,
      sub_eq_zero]
    exact h i
  have : IsIso (kernelSubobject (f₁ - f₂)).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr hker
  exact sub_eq_zero.mp <| by
    rw [← cancel_epi (kernelSubobject (f₁ - f₂)).arrow, kernelSubobject_arrow_comp, comp_zero]

/-- Under subobject LUBs and `HasSubobjectAB5`, if `s : I → Subobject X` is monotone on a nonempty
directed preorder `I` with `IsLUB (Set.range s) ⊤`, then `X` is the colimit of
`Subobject.directedDiagram s hs` (proved via subobject graphs in `X ⊞ Z`). -/
noncomputable def Subobject.isColimitDirectedCocone [∀ Z : A, HasSubobjectLUB Z]
    [HasSubobjectAB5 A] {I : Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I] {X : A}
    (s : I → Subobject X) (hs : Monotone s) (hlub : IsLUB (Set.range s) ⊤) :
    IsColimit (Subobject.directedCocone s hs) := by
  have hexists (c : Cocone (Subobject.directedDiagram s hs)) :
      ∃ m : X ⟶ c.pt, ∀ i : I, (s i).arrow ≫ m = c.ι.app i := by
    let g : ∀ i : I, (s i : A) ⟶ c.pt := fun i ↦ c.ι.app i
    let γ : ∀ i : I, (s i : A) ⟶ X ⊞ c.pt := fun i ↦ biprod.lift (s i).arrow (g i)
    have _ (i : I) : Mono (γ i) := mono_of_mono_fac (biprod.lift_fst (s i).arrow (g i))
    let Γ : I → Subobject (X ⊞ c.pt) := fun i ↦ Subobject.mk (γ i)
    have hΓ_mono : Monotone Γ := fun i j hij ↦ by
      refine Subobject.mk_le_mk_of_comm (Subobject.ofLE (s i) (s j) (hs hij)) ?_
      apply biprod.hom_ext
      · simp [γ]
      · dsimp [γ]; rw [Category.assoc, biprod.lift_snd, biprod.lift_snd]
        have hw := c.w (homOfLE hij)
        simpa [g] using hw
    obtain ⟨G, hG⟩ := HasSubobjectLUB.exists_isLUB (Set.range Γ)
    let K : Subobject (X ⊞ c.pt) := kernelSubobject biprod.fst
    have hΓK (i : I) : Γ i ⊓ K = ⊥ := le_bot_iff.mp <| by
      rw [← Subobject.arrow_factors_iff_le]
      let h : ((Γ i ⊓ K : Subobject (X ⊞ c.pt)) : A) ⟶ (s i : A) :=
        Subobject.ofLE (Γ i ⊓ K) (Γ i) (Subobject.inf_le_left (Γ i) K) ≫
          (Subobject.underlyingIso (γ i)).hom
      have hh : h ≫ γ i = (Γ i ⊓ K).arrow := by simp [h, Γ, Category.assoc]
      have hzero : h = 0 := (cancel_mono (s i).arrow).mp <| by
        rw [zero_comp, show h ≫ (s i).arrow = h ≫ γ i ≫ biprod.fst by simp [γ],
          ← Category.assoc, hh]
        exact (kernelSubobject_factors_iff _ _).mp
          (Subobject.factors_of_le _ (Subobject.inf_le_right (Γ i) K) (Subobject.factors_self _))
      exact ⟨0, by rw [zero_comp, ← hh, hzero, zero_comp]⟩
    have hGK : G ⊓ K = ⊥ := le_bot_iff.mp <|
      (HasSubobjectAB5.isLUB_range_inf hΓ_mono.directed_le hG K).2 <| by
        rintro _ ⟨i, rfl⟩; exact (hΓK i).le
    let π₁ : (G : A) ⟶ X := G.arrow ≫ biprod.fst
    have : Mono π₁ := ⟨fun {W} f₁ f₂ hf ↦ sub_eq_zero.mp <| by
      set t : W ⟶ (G : A) := f₁ - f₂
      have ht : t ≫ π₁ = 0 := by simp [t, Preadditive.sub_comp, hf]
      have hK_fac : K.Factors (t ≫ G.arrow) :=
        (kernelSubobject_factors_iff _ _).mpr (by simpa [π₁, Category.assoc] using ht)
      have hbot_fac : (⊥ : Subobject (X ⊞ c.pt)).Factors (t ≫ G.arrow) :=
        hGK ▸ (Subobject.inf_factors _).mpr ⟨Subobject.factors_comp_arrow t, hK_fac⟩
      have htG : t ≫ G.arrow = 0 := by
        rw [← (⊥ : Subobject (X ⊞ c.pt)).factorThru_arrow _ hbot_fac,
          (IsZero.of_iso (isZero_zero A) Subobject.botCoeIsoZero).eq_of_tgt
            ((⊥ : Subobject (X ⊞ c.pt)).factorThru _ hbot_fac) 0, zero_comp]
      exact (cancel_mono G.arrow).mp (htG.trans (zero_comp (f := G.arrow)).symm)⟩
    have hπ_top : Subobject.mk π₁ = ⊤ := top_unique <| hlub.2 <| by
      rintro _ ⟨i, rfl⟩
      rw [← Subobject.mk_arrow (s i)]
      refine Subobject.mk_le_mk_of_comm (Subobject.ofMkLE (γ i) G (hG.1 ⟨i, rfl⟩)) ?_
      simp [π₁, γ, ← Category.assoc]
    have : IsIso π₁ := (Subobject.isIso_iff_mk_eq_top π₁).mpr hπ_top
    refine ⟨inv π₁ ≫ G.arrow ≫ biprod.snd, fun i ↦ ?_⟩
    have hiG : Subobject.mk (γ i) ≤ G := hG.1 ⟨i, rfl⟩
    have hcomm : Subobject.ofMkLE (γ i) G hiG ≫ π₁ = (s i).arrow := by
      simp [π₁, γ, ← Category.assoc]
    change (s i).arrow ≫ inv π₁ ≫ G.arrow ≫ biprod.snd = g i
    calc
      (s i).arrow ≫ inv π₁ ≫ G.arrow ≫ biprod.snd
          = (Subobject.ofMkLE (γ i) G hiG ≫ π₁) ≫ inv π₁ ≫ G.arrow ≫ biprod.snd := by rw [hcomm]
      _ = (Subobject.ofMkLE (γ i) G hiG ≫ G.arrow) ≫ biprod.snd := by
        rw [Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc]
      _ = g i := by rw [Subobject.ofMkLE_arrow]; exact biprod.lift_snd _ _
  choose desc hdesc using hexists
  exact
    { desc := desc
      fac := hdesc
      uniq := fun c m hm ↦ Subobject.hom_ext_of_isLUB_top hlub fun i ↦
        (hm i).trans (hdesc c i).symm }

/-- Under `HasSubobjectAB5 A`, every morphism from finitely generated `X` into `Y` covered by a
nonempty upward-directed family `s : J → Subobject Y` with LUB `⊤` factors through some `s j`. -/
theorem IsFGObject.exists_factors_of_isLUB_top [HasSubobjectAB5 A] {X Y : A} [IsFGObject X]
    {J : Sort*} [Nonempty J] {s : J → Subobject Y} (hs : Directed (· ≤ ·) s)
    (hlub : IsLUB (Set.range s) ⊤) (f : X ⟶ Y) :
    ∃ (j : J) (g : X ⟶ (s j : A)), g ≫ (s j).arrow = f := by
  let I_f : Subobject Y := imageSubobject f
  have : IsFGObject (I_f : A) := isFGObject_of_epi (factorThruImageSubobject f)
  let e := Subobject.mapOrderIsoIcc I_f.arrow
  let mSub : Subobject Y := Subobject.mk I_f.arrow
  let t : J → Set.Icc (⊥ : Subobject Y) mSub := fun j ↦ ⟨s j ⊓ mSub, bot_le, inf_le_right⟩
  have hlub_inf : IsLUB (Set.range fun j ↦ s j ⊓ mSub) mSub := by
    simpa only [top_inf_eq] using HasSubobjectAB5.isLUB_range_inf hs hlub mSub
  have hmTop : (⟨mSub, bot_le, le_rfl⟩ : Set.Icc (⊥ : Subobject Y) mSub) = e ⊤ :=
    le_antisymm (e.symm_apply_le.mp le_top) (e ⊤).2.2
  have hdir_r : Directed (· ≤ ·) (fun j ↦ e.symm (t j)) := fun j₁ j₂ ↦ by
    obtain ⟨k, h₁k, h₂k⟩ := hs j₁ j₂
    exact ⟨k, e.symm.monotone (inf_le_inf_right _ h₁k), e.symm.monotone (inf_le_inf_right _ h₂k)⟩
  have hlub_r : IsLUB (Set.range fun j ↦ e.symm (t j)) ⊤ := ⟨fun _ _ ↦ le_top, fun U hU ↦ by
    rw [← e.le_iff_le, ← hmTop]
    exact hlub_inf.2 (by rintro _ ⟨j, rfl⟩; exact e.symm_apply_le.mp (hU ⟨j, rfl⟩))⟩
  obtain ⟨j, hj⟩ := IsFGObject.exists_eq_top_of_isLUB hdir_r hlub_r
  have hle : I_f ≤ s j := by
    have htj : s j ⊓ mSub = mSub := by simpa [t, ← hmTop] using congrArg (Subtype.val ∘ e) hj
    simpa only [mSub, Subobject.mk_arrow] using inf_eq_right.mp htj
  exact ⟨j, factorThruImageSubobject f ≫ Subobject.ofLE I_f (s j) hle, by
    rw [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]⟩

/-- Hom-set colimit characterization: under `HasSubobjectAB5 A`, for finitely generated `X` and
monotone `s : J → Subobject Y` with LUB `⊤`, `coyoneda.obj (op X)` maps
`Subobject.directedCocone s hs` to a colimit cocone. -/
noncomputable def IsFGObject.isColimitCoyonedaDirectedCocone [HasSubobjectAB5 A] {X Y : A}
    [IsFGObject X] {J : Type*} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    (s : J → Subobject Y) (hs : Monotone s) (hlub : IsLUB (Set.range s) ⊤) :
    IsColimit ((coyoneda.obj (op X)).mapCocone (Subobject.directedCocone s hs)) :=
  Types.FilteredColimit.isColimitOf' _ _
    (fun f ↦ by
      obtain ⟨j, g, hg⟩ := IsFGObject.exists_factors_of_isLUB_top hs.directed_le hlub f
      exact ⟨j, g, hg.symm⟩)
    (fun j g₁ g₂ h ↦ ⟨j, 𝟙 j, by
      have h' : g₁ ≫ (s j).arrow = g₂ ≫ (s j).arrow := h
      rw [(cancel_mono (s j).arrow).mp h']⟩)

/-- Abelian-group hom-colimit characterization: under `HasSubobjectAB5 A`, for finitely generated
`X` and monotone `s : J → Subobject Y` with LUB `⊤`, `preadditiveCoyoneda.obj (op X)` maps
`Subobject.directedCocone s hs` to a colimit cocone. -/
noncomputable def IsFGObject.isColimitPreadditiveCoyonedaDirectedCocone [HasSubobjectAB5 A]
    {X Y : A} [IsFGObject X] {J : Type*} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    (s : J → Subobject Y) (hs : Monotone s) (hlub : IsLUB (Set.range s) ⊤) :
    IsColimit ((preadditiveCoyoneda.obj (op X)).mapCocone (Subobject.directedCocone s hs)) := by
  choose idx lift hlift using IsFGObject.exists_factors_of_isLUB_top (X := X) hs.directed_le hlub
  let ιHom (c : Cocone (Subobject.directedDiagram s hs ⋙ preadditiveCoyoneda.obj (op X)))
      (j : J) : (X ⟶ (s j : A)) →+ c.pt := (c.ι.app j).hom
  have hcompat (c : Cocone (Subobject.directedDiagram s hs ⋙ preadditiveCoyoneda.obj (op X)))
      (j : J) (g : X ⟶ (s j : A)) :
      ιHom c (idx (g ≫ (s j).arrow)) (lift (g ≫ (s j).arrow)) = ιHom c j g := by
    obtain ⟨k, h₁k, h₂k⟩ := exists_ge_ge (idx (g ≫ (s j).arrow)) j
    have heq : lift (g ≫ (s j).arrow) ≫ Subobject.ofLE _ _ (hs h₁k) =
        g ≫ Subobject.ofLE _ _ (hs h₂k) := (cancel_mono (s k).arrow).mp <| by
      rw [Category.assoc, Subobject.ofLE_arrow, hlift, Category.assoc, Subobject.ofLE_arrow]
    have hw₁ :
        ιHom c k (lift (g ≫ (s j).arrow) ≫ Subobject.ofLE _ _ (hs h₁k)) =
          ιHom c (idx (g ≫ (s j).arrow)) (lift (g ≫ (s j).arrow)) :=
      ConcreteCategory.congr_hom (c.w (homOfLE h₁k)) (lift (g ≫ (s j).arrow))
    have hw₂ : ιHom c k (g ≫ Subobject.ofLE _ _ (hs h₂k)) = ιHom c j g :=
      ConcreteCategory.congr_hom (c.w (homOfLE h₂k)) g
    exact hw₁.symm.trans ((congrArg (ιHom c k) heq).trans hw₂)
  let descHom (c : Cocone (Subobject.directedDiagram s hs ⋙ preadditiveCoyoneda.obj (op X))) :
      (X ⟶ Y) →+ c.pt :=
    { toFun f := ιHom c (idx f) (lift f)
      map_zero' := by
        have h₀ := hcompat c (Classical.arbitrary J) 0
        rwa [zero_comp, map_zero] at h₀
      map_add' f₁ f₂ := by
        obtain ⟨k, h₁k, h₂k⟩ := exists_ge_ge (idx f₁) (idx f₂)
        let g₁ : X ⟶ (s k : A) := lift f₁ ≫ Subobject.ofLE _ _ (hs h₁k)
        let g₂ : X ⟶ (s k : A) := lift f₂ ≫ Subobject.ofLE _ _ (hs h₂k)
        have hf₁ : g₁ ≫ (s k).arrow = f₁ := by simp [g₁, hlift f₁]
        have hf₂ : g₂ ≫ (s k).arrow = f₂ := by simp [g₂, hlift f₂]
        have hc₁ := hf₁ ▸ hcompat c k g₁
        have hc₂ := hf₂ ▸ hcompat c k g₂
        rw [show f₁ + f₂ = (g₁ + g₂) ≫ (s k).arrow by rw [Preadditive.add_comp, hf₁, hf₂],
          hcompat c k (g₁ + g₂), map_add]
        exact congrArg₂ (· + ·) hc₁.symm hc₂.symm }
  refine
    { desc c := AddCommGrpCat.ofHom (descHom c)
      fac c j := AddCommGrpCat.ext fun g ↦ hcompat c j g
      uniq c m hm := AddCommGrpCat.ext fun (f : X ⟶ Y) ↦ by
        have hmf : m.hom (lift f ≫ (s (idx f)).arrow) = ιHom c (idx f) (lift f) :=
          ConcreteCategory.congr_hom (hm (idx f)) (lift f)
        change m.hom f = ιHom c (idx f) (lift f)
        nth_rw 1 [← hlift f]
        exact hmf }

/-- Isomorphism `colim_j Hom(X, s j) ≅ Hom(X, Y)` in `AddCommGrpCat.{v}` when `J : Type v` is a
nonempty directed preorder covering `Y` and `X` is finitely generated. -/
noncomputable def IsFGObject.colimitPreadditiveCoyonedaIso [HasSubobjectAB5 A] {X Y : A}
    [IsFGObject X] {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    (s : J → Subobject Y) (hs : Monotone s) (hlub : IsLUB (Set.range s) ⊤) :
    colimit (Subobject.directedDiagram s hs ⋙ preadditiveCoyoneda.obj (op X)) ≅
      (preadditiveCoyoneda.obj (op X)).obj Y :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (IsFGObject.isColimitPreadditiveCoyonedaDirectedCocone s hs hlub)

@[simp, reassoc]
theorem IsFGObject.ι_colimitPreadditiveCoyonedaIso_hom [HasSubobjectAB5 A] {X Y : A}
    [IsFGObject X] {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    (s : J → Subobject Y) (hs : Monotone s) (hlub : IsLUB (Set.range s) ⊤) (j : J) :
    colimit.ι (Subobject.directedDiagram s hs ⋙ preadditiveCoyoneda.obj (op X)) j ≫
        (IsFGObject.colimitPreadditiveCoyonedaIso s hs hlub).hom =
      ((preadditiveCoyoneda.obj (op X)).mapCocone (Subobject.directedCocone s hs)).ι.app j :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (IsFGObject.isColimitPreadditiveCoyonedaDirectedCocone s hs hlub) j

/-- Double limit-colimit hom isomorphism `Hom(X, Y) ≅ lim_i colim_j Hom(u i, s j)` in
`AddCommGrpCat.{v}` when `u` covers `X` by finitely generated subobjects and `s` covers `Y`. -/
noncomputable def Subobject.homIsoLimitColimit [∀ Z : A, HasSubobjectLUB Z] [HasSubobjectAB5 A]
    {X Y : A} {I J : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    [Preorder J] [Nonempty J] [IsDirectedOrder J]
    (u : I → Subobject X) (hu : Monotone u) (hlubX : IsLUB (Set.range u) ⊤)
    (hfg : ∀ i : I, IsFGObject (u i : A))
    (s : J → Subobject Y) (hs : Monotone s) (hlubY : IsLUB (Set.range s) ⊤) :
    (preadditiveYoneda.obj Y).obj (op X) ≅
      limit ((Subobject.directedDiagram u hu).op ⋙
        (preadditiveCoyoneda ⋙
          (Functor.whiskeringLeft J A AddCommGrpCat.{v}).obj (Subobject.directedDiagram s hs) ⋙
          colim)) := by
  let hcX : IsLimit ((preadditiveYoneda.obj Y).mapCone (Subobject.directedCocone u hu).op) :=
    isLimitOfPreserves (preadditiveYoneda.obj Y) (Subobject.isColimitDirectedCocone u hu hlubX).op
  let bridge (Z : A) :
      (preadditiveYoneda.obj Y).obj (op Z) ≅ (preadditiveCoyoneda.obj (op Z)).obj Y :=
    AddEquiv.toAddCommGrpIso (AddEquiv.refl (Z ⟶ Y))
  refine hcX.conePointUniqueUpToIso (limit.isLimit _) ≪≫ HasLimit.isoOfNatIso ?_
  refine NatIso.ofComponents (fun i ↦ ?_) (fun {i₁ i₂} φ ↦ ?_)
  · have : IsFGObject ((Subobject.directedDiagram u hu).obj i.unop) := hfg i.unop
    exact bridge _ ≪≫ (IsFGObject.colimitPreadditiveCoyonedaIso s hs hlubY).symm
  · have : IsFGObject ((Subobject.directedDiagram u hu).obj i₁.unop) := hfg i₁.unop
    have : IsFGObject ((Subobject.directedDiagram u hu).obj i₂.unop) := hfg i₂.unop
    let e₁ := IsFGObject.colimitPreadditiveCoyonedaIso
      (X := (Subobject.directedDiagram u hu).obj i₁.unop) s hs hlubY
    let e₂ := IsFGObject.colimitPreadditiveCoyonedaIso
      (X := (Subobject.directedDiagram u hu).obj i₂.unop) s hs hlubY
    let b₁ := bridge ((Subobject.directedDiagram u hu).obj i₁.unop)
    let b₂ := bridge ((Subobject.directedDiagram u hu).obj i₂.unop)
    change ((Subobject.directedDiagram u hu).op ⋙ preadditiveYoneda.obj Y).map φ ≫
        (b₂ ≪≫ e₂.symm).hom = (b₁ ≪≫ e₁.symm).hom ≫ colim.map _
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    rw [← cancel_mono e₂.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi b₁.inv, Iso.inv_hom_id_assoc, ← cancel_epi e₁.hom, Iso.hom_inv_id_assoc]
    refine colimit.hom_ext fun j ↦ ?_
    have hj₁ := IsFGObject.ι_colimitPreadditiveCoyonedaIso_hom
      (X := (Subobject.directedDiagram u hu).obj i₁.unop) s hs hlubY j
    have hj₂ := IsFGObject.ι_colimitPreadditiveCoyonedaIso_hom
      (X := (Subobject.directedDiagram u hu).obj i₂.unop) s hs hlubY j
    change _ ≫ e₁.hom = _ at hj₁
    change _ ≫ e₂.hom = _ at hj₂
    rw [colimit.ι_map_assoc, ← Category.assoc, hj₁, hj₂]
    refine AddCommGrpCat.ext fun (_ : (Subobject.directedDiagram u hu).obj i₁.unop ⟶ (s j : A)) ↦ ?_
    dsimp [b₁, b₂, bridge, preadditiveYoneda, preadditiveCoyoneda]
    exact (Category.assoc _ _ _).symm

end DirectedColimitAndHomBijections

end SubobjectAB5AndHomBijections

end CategoryTheory
