/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Functor.HigherRelationTransformer

/-!
# Strict Component Alignment and Transport for Relation Transformer Fixpoints

Under standard Lean axioms, this module develops initiality of the empty $\omega$-cocontinuous
functor, strict carrier transport for relation transformers, and definitional component alignment
for least fixpoints of $\omega$-cocontinuous higher-order relation transformers.

## Main definitions

* `CategoryTheory.isColimitPushforward`: pushforward of a colimit cocone along a natural
  isomorphism of diagrams.
* `CategoryTheory.OmegaCocontFunctor.isInitialZeroType`,
  `CategoryTheory.OmegaCocontFunctor.initialIsoZeroType`: initiality of the constant empty functor
  `OmegaCocontFunctor.zeroType` and its canonical isomorphism with the chosen initial object.
* `CategoryTheory.RelTransformer.transportIso`,
  `CategoryTheory.RelTransformer.transportIsoEquiv`: transport of a relation transformer along
  component natural isomorphisms `e₁ : M.fst ≅ F₁` and `e₂ : M.snd ≅ F₂` so that the transported
  components equal `F₁` and `F₂` by `rfl`.
* `CategoryTheory.OmegaCocontHigherOrderRelTransformer.initialChainFstIso`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.initialChainSndIso`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muFstIso`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muSndIso`: natural isomorphisms identifying
  the projected initial $\omega$-chains and least fixpoint components of `T` with the Adámek
  chains and initial algebras of `T.fst` and `T.snd`.
* `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAligned`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedIso`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedIn`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedFold`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedMap`: component-aligned least
  fixpoint whose left and right components equal `(adamekAlgebra T.fst).a` and
  `(adamekAlgebra T.snd).a` by `rfl`, together with its initial algebra structure, catamorphism,
  and functorial action.

## Main results

* `CategoryTheory.OmegaCocontFunctor.not_isInitial_oneType`: non-degeneracy witness that
  `oneType C` is not initial whenever `C` is nonempty.
* `CategoryTheory.RelTransformer.preservesFilteredColimitsOfSize_transportIso`: carrier transport
  preserves $(u, u)$-filtered colimits.
* `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muIn_fst_comm`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muIn_snd_comm`: the component isomorphisms
  `muFstIso` and `muSndIso` intertwine `T.muIn` with `(adamekAlgebra T.fst).str` and
  `(adamekAlgebra T.snd).str`.
* `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedFold_comm`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedFold_uniq`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedFold_fst`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedFold_snd`: initial-algebra
  universality of `muAligned` and agreement of its projections with the Adámek catamorphisms.
* `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedMap_id`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedMap_comp`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedMap_fst`,
  `CategoryTheory.OmegaCocontHigherOrderRelTransformer.muAlignedMap_snd`: functoriality and
  componentwise characterization of `muAlignedMap`.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series **189**, Cambridge University Press, 1994, ISBN 0-521-42261-2,
  doi:10.1017/cbo9780511600579.
* F. Bonchi, D. Petrişan, D. Pous, and J. Rot, *Coinduction up-to in a fibrational setting*,
  CSL-LICS 2014, doi:10.1145/2603088.2603149.

## Tags

relation transformer, Adámek omega-chain, initial algebra, fixpoint alignment, filtered colimit
-/

public section

namespace CategoryTheory

open Limits ConcreteCategory
open PaperLib.CategoryTheory (BinaryRel)

universe w' w v₁ u₁ u

section Helpers

private instance instPreservesFilteredColimitsPiEvalPi₁ (k : ℕ) (i : Fin k) :
    PreservesFilteredColimitsOfSize.{w', w}
      (Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u}) where
  preserves_filtered_colimits J _ _ := by
    have := preservesColimitsOfShape_piEval (fun _ : Fin k ↦ BinaryRel.{u}) i J
    infer_instance

private instance instPreservesFilteredColimitsPiEvalPi₂ (k : ℕ) (i : Fin k) :
    PreservesFilteredColimitsOfSize.{w', w}
      (Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u}) where
  preserves_filtered_colimits J _ _ := by
    have := preservesColimitsOfShape_piEval (fun _ : Fin k ↦ BinaryRel.{u}) i J
    infer_instance

private def tuplePi₁ (k : ℕ) : (Fin k → BinaryRel.{u}) ⥤ (Fin k → Type u) :=
  Functor.pi' (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u})

private def tuplePi₂ (k : ℕ) : (Fin k → BinaryRel.{u}) ⥤ (Fin k → Type u) :=
  Functor.pi' (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u})

private instance instPreservesFilteredColimitsTuplePi₁ (k : ℕ) :
    PreservesFilteredColimitsOfSize.{w', w} (tuplePi₁.{u} k) :=
  preservesFilteredColimitsOfSize_pi'.{w', w}
    (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u})

private instance instPreservesFilteredColimitsTuplePi₂ (k : ℕ) :
    PreservesFilteredColimitsOfSize.{w', w} (tuplePi₂.{u} k) :=
  preservesFilteredColimitsOfSize_pi'.{w', w}
    (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u})

private def pullCoconeOfNatIso {J C D : Type*} [Category* J] [Category* C] [Category* D]
    {K : J ⥤ C} {F G : C ⥤ D} (e : F ≅ G) (s : Cocone (K ⋙ F)) : Cocone (K ⋙ G) where
  pt := s.pt
  ι :=
    { app := fun j ↦ e.inv.app (K.obj j) ≫ s.ι.app j
      naturality := fun j₁ j₂ u ↦ by
        have hnat := s.ι.naturality u
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
          Functor.const_obj_map] at hnat ⊢
        rw [Category.comp_id] at hnat ⊢
        rw [← Category.assoc, e.inv.naturality (K.map u), Category.assoc, hnat] }

private noncomputable def isColimitMapCoconeOfNatIso {J C D : Type*} [Category* J] [Category* C]
    [Category* D] {K : J ⥤ C} {F G : C ⥤ D} (e : F ≅ G) {c : Cocone K}
    (hc : IsColimit (G.mapCocone c)) : IsColimit (F.mapCocone c) where
  desc s := e.hom.app c.pt ≫ hc.desc (pullCoconeOfNatIso e s)
  fac s j := by
    have hfac := hc.fac (pullCoconeOfNatIso e s) j
    have hnat : F.map (c.ι.app j) ≫ e.hom.app c.pt = e.hom.app (K.obj j) ≫ G.map (c.ι.app j) :=
      e.hom.naturality (c.ι.app j)
    dsimp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app, pullCoconeOfNatIso] at hfac ⊢
    rw [← Category.assoc, hnat, Category.assoc, hfac, ← Category.assoc, e.hom_inv_id_app]
    exact Category.id_comp _
  uniq s m hm := by
    have huniq := hc.uniq (pullCoconeOfNatIso e s) (e.inv.app c.pt ≫ m) fun j ↦ by
      have hnat : G.map (c.ι.app j) ≫ e.inv.app c.pt = e.inv.app (K.obj j) ≫ F.map (c.ι.app j) :=
        e.inv.naturality (c.ι.app j)
      have hmj : F.map (c.ι.app j) ≫ m = s.ι.app j := hm j
      dsimp only [Functor.mapCocone_ι_app, pullCoconeOfNatIso]
      rw [← Category.assoc, hnat, Category.assoc, hmj]
    have h := congrArg (e.hom.app c.pt ≫ ·) huniq
    have hcancel : e.hom.app c.pt ≫ e.inv.app c.pt ≫ m = m :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ m) (e.hom_inv_id_app c.pt)).trans (Category.id_comp _))
    exact hcancel.symm.trans h

private def precomposeCocone {J C : Type*} [Category* J] [Category* C]
    {K L : J ⥤ C} (α : K ⟶ L) (s : Cocone L) : Cocone K where
  pt := s.pt
  ι :=
    { app := fun j ↦ α.app j ≫ s.ι.app j
      naturality := fun j₁ j₂ u ↦ by
        have hs := s.ι.naturality u
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at hs ⊢
        rw [Category.comp_id] at hs ⊢
        rw [← Category.assoc, α.naturality u, Category.assoc, hs] }

/-- Pushforward of a colimit cocone along a natural isomorphism of diagrams. -/
@[expose] noncomputable def isColimitPushforward {J C : Type*} [Category* J] [Category* C]
    {K L : J ⥤ C} (e : K ≅ L) {c : Cocone K} (hc : IsColimit c) :
    IsColimit
      { pt := c.pt
        ι :=
          { app := fun j ↦ e.inv.app j ≫ c.ι.app j
            naturality := fun j₁ j₂ u ↦ by
              have hc' := c.ι.naturality u
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at hc' ⊢
              rw [Category.comp_id] at hc' ⊢
              rw [← Category.assoc, e.inv.naturality u, Category.assoc, hc'] } } where
  desc s := hc.desc
    { pt := s.pt
      ι :=
        { app := fun j ↦ e.hom.app j ≫ s.ι.app j
          naturality := fun j₁ j₂ u ↦ by
            have hs := s.ι.naturality u
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at hs ⊢
            rw [Category.comp_id] at hs ⊢
            rw [← Category.assoc, e.hom.naturality u, Category.assoc, hs] } }
  fac s j := by
    have hfac := hc.fac (precomposeCocone e.hom s) j
    dsimp only [precomposeCocone] at hfac ⊢
    rw [Category.assoc, hfac, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  uniq s m hm := by
    refine hc.uniq (precomposeCocone e.hom s) m fun j ↦ ?_
    have hm' := congrArg (e.hom.app j ≫ ·) (hm j)
    dsimp only [precomposeCocone] at hm' ⊢
    rwa [← Category.assoc, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at hm'

/-- Naturality of a componentwise isomorphism between `ℕ`-indexed chains from its single-step
squares. -/
private lemma natIso_chain_naturality {C : Type*} [Category* C] {K L : ℕ ⥤ C}
    (e : ∀ n : ℕ, K.obj n ≅ L.obj n)
    (hstep : ∀ n : ℕ, K.map (homOfLE (Nat.le_succ n)) ≫ (e (n + 1)).hom =
      (e n).hom ≫ L.map (homOfLE (Nat.le_succ n)))
    {m n : ℕ} (f : m ⟶ n) : K.map f ≫ (e n).hom = (e m).hom ≫ L.map f := by
  have hmn : m ≤ n := leOfHom f
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    obtain rfl : f = 𝟙 0 := Subsingleton.elim _ _
    simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · obtain rfl : f = 𝟙 (n + 1) := Subsingleton.elim _ _
      simp
    · have hmk : m ≤ n := Nat.le_of_lt_succ hlt
      obtain rfl : f = homOfLE hmk ≫ homOfLE (Nat.le_succ n) := Subsingleton.elim _ _
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, hstep n, ← Category.assoc,
        ih (homOfLE hmk) hmk, Category.assoc]

private lemma eqToHom_symm_comp_assoc {C : Type*} [Category* C] {X Y Z W : C}
    (h : X = Y) (f : Y ⟶ Z) (g : Z ⟶ W) :
    eqToHom h.symm ≫ (eqToHom h ≫ f) ≫ g = f ≫ g := by
  rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma eqToHom_symm_comp_sandwich {C : Type*} [Category* C] {X Y Z W U : C}
    (h₁ : X = Y) (f : Y ⟶ Z) (h₂ : W = Z) (g : Z ⟶ U) :
    eqToHom h₁.symm ≫ ((eqToHom h₁ ≫ f ≫ eqToHom h₂.symm) ≫ (eqToHom h₂ ≫ g)) = f ≫ g := by
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma iso_hom_inv_cancel_left {C : Type*} [Category* C] {X Y Z W : C}
    (e : X ≅ Y) {f : X ⟶ Z} {g : Z ⟶ W} {k : Y ⟶ W}
    (h : (e.inv ≫ f) ≫ g = k) : f ≫ g = e.hom ≫ k := by
  rw [← h, ← Category.assoc, ← Category.assoc, e.hom_inv_id, Category.id_comp]

end Helpers

/-! ### 1. Initiality of `OmegaCocontFunctor.zeroType` -/

namespace OmegaCocontFunctor

/-- `zeroType C` is initial in `OmegaCocontFunctor.{w', w} C (Type u)`. -/
@[expose] def isInitialZeroType (C : Type u₁) [Category.{v₁} C] :
    IsInitial (zeroType.{w', w} C) :=
  IsInitial.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦ ↾PEmpty.elim
        naturality := fun _ _ _ ↦
          TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ PEmpty.elim x)) })
    fun _ _ ↦ hom_ext fun _ ↦
      TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ PEmpty.elim x))

/-- Explicit formula for the unique morphism out of `zeroType C`. -/
theorem isInitialZeroType_to_app (C : Type u₁) [Category.{v₁} C]
    (F : OmegaCocontFunctor.{w', w} C (Type u)) (X : C) :
    ((isInitialZeroType.{w', w} C).to F).app X = ↾PEmpty.elim := rfl

noncomputable instance instHasInitial (C : Type u₁) [Category.{v₁} C] :
    HasInitial (OmegaCocontFunctor.{w', w} C (Type u)) :=
  (isInitialZeroType C).hasInitial

/-- Canonical isomorphism `⊥_ (OmegaCocontFunctor.{w', w} C (Type u)) ≅ zeroType.{w', w} C`. -/
@[expose] noncomputable def initialIsoZeroType (C : Type u₁) [Category.{v₁} C] :
    ⊥_ (OmegaCocontFunctor.{w', w} C (Type u)) ≅ zeroType.{w', w} C :=
  initialIsInitial.uniqueUpToIso (isInitialZeroType C)

/-- Negative non-degeneracy witness: `oneType C` is not initial when `C` is nonempty. -/
theorem not_isInitial_oneType (C : Type u₁) [Category.{v₁} C] [Nonempty C] :
    IsEmpty (IsInitial (oneType.{w', w} C)) :=
  ⟨fun h ↦ by
    let x₀ : C := Classical.arbitrary C
    let f : oneType.{w', w} C ⟶ zeroType.{w', w} C := h.to (zeroType.{w', w} C)
    exact PEmpty.elim (f.app x₀ PUnit.unit)⟩

end OmegaCocontFunctor

/-! ### 2. Strict-Carrier Transport for Relation Transformers -/

namespace RelTransformer

section Transport

variable {k : ℕ} (M : RelTransformer.{u} k)
  {F₁ F₂ : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
  (e₁ : M.fst ≅ F₁) (e₂ : M.snd ≅ F₂)

/-- Underlying pulled-back relation family for `M.transportIso e₁ e₂`. -/
@[expose] def transportIsoRelSet (R : Fin k → BinaryRel.{u}) :
    SetRel (F₁.obj (fun i ↦ (R i).fst)) (F₂.obj (fun i ↦ (R i).snd)) :=
  { p | (e₁.inv.app (fun i ↦ (R i).fst) p.1, e₂.inv.app (fun i ↦ (R i).snd) p.2) ∈
    (M.applyRel R).rel }

/-- Definitional unfolding of `transportIsoRelSet`. -/
theorem transportIsoRelSet_def (R : Fin k → BinaryRel.{u}) :
    transportIsoRelSet M e₁ e₂ R =
      { p | (e₁.inv.app (fun i ↦ (R i).fst) p.1, e₂.inv.app (fun i ↦ (R i).snd) p.2) ∈
        (M.applyRel R).rel } := rfl

/-- Functoriality of the pulled-back relation family `transportIsoRelSet`. -/
theorem transportIsoRelSet_map {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S)
    {x : F₁.obj (fun i ↦ (R i).fst)} {y : F₂.obj (fun i ↦ (R i).snd)}
    (hxy : (x, y) ∈ transportIsoRelSet M e₁ e₂ R) :
    (F₁.map (fun i ↦ ↾(f i).fst) x, F₂.map (fun i ↦ ↾(f i).snd) y) ∈
      transportIsoRelSet M e₁ e₂ S := by
  have hn₁ : e₁.inv.app (fun i ↦ (S i).fst) (F₁.map (fun i ↦ ↾(f i).fst) x) =
      M.fst.map (fun i ↦ ↾(f i).fst) (e₁.inv.app (fun i ↦ (R i).fst) x) :=
    congr_hom (e₁.inv.naturality (fun i ↦ ↾(f i).fst)) x
  have hn₂ : e₂.inv.app (fun i ↦ (S i).snd) (F₂.map (fun i ↦ ↾(f i).snd) y) =
      M.snd.map (fun i ↦ ↾(f i).snd) (e₂.inv.app (fun i ↦ (R i).snd) y) :=
    congr_hom (e₂.inv.naturality (fun i ↦ ↾(f i).snd)) y
  change (e₁.inv.app (fun i ↦ (S i).fst) (F₁.map (fun i ↦ ↾(f i).fst) x),
      e₂.inv.app (fun i ↦ (S i).snd) (F₂.map (fun i ↦ ↾(f i).snd) y)) ∈ (M.applyRel S).rel
  rw [hn₁, hn₂]
  exact (M.applyRelMap f).map_rel hxy

/-- Carrier transport along component natural isomorphisms preserves `(u, u)`-filtered colimits. -/
theorem preservesFilteredColimitsOfSize_transportIso :
    PreservesFilteredColimitsOfSize.{u, u}
      (relFunctorOfSetRel F₁ F₂ (transportIsoRelSet M e₁ e₂) (transportIsoRelSet_map M e₁ e₂)) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
    have hc₁ := isColimitOfPreserves (tuplePi₁.{u} k) hc
    have hc₂ := isColimitOfPreserves (tuplePi₂.{u} k) hc
    have hF₁ := isColimitOfPreserves F₁.toFunctor hc₁
    have hF₂ := isColimitOfPreserves F₂.toFunctor hc₂
    have hMrel := isColimitOfPreserves M.rel.toFunctor hc
    have hMapply := isColimitMapCoconeOfNatIso M.applyRelNatIso hMrel
    refine BinaryRel.isColimitOfForget _
      (IsColimit.ofIsoColimit hF₁ (Cocone.ext (Iso.refl _) fun _ ↦ rfl))
      (IsColimit.ofIsoColimit hF₂ (Cocone.ext (Iso.refl _) fun _ ↦ rfl))
      fun x y hxy ↦ ?_
    obtain ⟨j, a', b', ha', hb', hab'⟩ :=
      (BinaryRel.rel_of_isColimit hMapply (e₁.inv.app _ x) (e₂.inv.app _ y)).mp hxy
    refine ⟨j, e₁.hom.app _ a', e₂.hom.app _ b', ?_, ?_, ?_⟩
    · have hn₁ := congr_hom (e₁.hom.naturality (fun i ↦ ↾(c.ι.app j i).fst)).symm a'
      have hx := congr_hom (NatTrans.congr_app e₁.inv_hom_id _) x
      exact hn₁.trans ((congrArg (e₁.hom.app _) ha').trans hx)
    · have hn₂ := congr_hom (e₂.hom.naturality (fun i ↦ ↾(c.ι.app j i).snd)).symm b'
      have hy := congr_hom (NatTrans.congr_app e₂.inv_hom_id _) y
      exact hn₂.trans ((congrArg (e₂.hom.app _) hb').trans hy)
    · have ha₀ : e₁.inv.app _ (e₁.hom.app _ a') = a' :=
        congr_hom (NatTrans.congr_app e₁.hom_inv_id _) a'
      have hb₀ : e₂.inv.app _ (e₂.hom.app _ b') = b' :=
        congr_hom (NatTrans.congr_app e₂.hom_inv_id _) b'
      change (e₁.inv.app _ (e₁.hom.app _ a'), e₂.inv.app _ (e₂.hom.app _ b')) ∈
        (M.applyRel (K.obj j)).rel
      rw [ha₀, hb₀]
      exact hab'⟩⟩⟩

/-- Transport a relation transformer `M : RelTransformer.{u} k` along natural isomorphisms
`e₁ : M.fst ≅ F₁` and `e₂ : M.snd ≅ F₂` so that the resulting transformer has *strictly equal*
components `.fst = F₁` and `.snd = F₂` (`rfl`). -/
@[expose] def transportIso : RelTransformer.{u} k :=
  mkOfRel F₁ F₂ (transportIsoRelSet M e₁ e₂) (transportIsoRelSet_map M e₁ e₂)
    (preservesFilteredColimitsOfSize_transportIso M e₁ e₂)

/-- Definitional unfolding of `RelTransformer.transportIso`. -/
theorem transportIso_def :
    M.transportIso e₁ e₂ = mkOfRel F₁ F₂ (transportIsoRelSet M e₁ e₂)
      (transportIsoRelSet_map M e₁ e₂) (preservesFilteredColimitsOfSize_transportIso M e₁ e₂) := rfl

@[simp] theorem transportIso_fst : (M.transportIso e₁ e₂).fst = F₁ := rfl

@[simp] theorem transportIso_snd : (M.transportIso e₁ e₂).snd = F₂ := rfl

@[simp, grind =] theorem mem_transportIso_applyRel_iff (R : Fin k → BinaryRel.{u})
    (x : F₁.obj (fun i ↦ (R i).fst)) (y : F₂.obj (fun i ↦ (R i).snd)) :
    (x, y) ∈ ((M.transportIso e₁ e₂).applyRel R).rel ↔
      (e₁.inv.app (fun i ↦ (R i).fst) x, e₂.inv.app (fun i ↦ (R i).snd) y) ∈
        (M.applyRel R).rel := Iff.rfl

/-- Canonical isomorphism `M ≅ M.transportIso e₁ e₂` in `RelTransformer.{u} k`. -/
@[expose] def transportIsoEquiv : M ≅ M.transportIso e₁ e₂ :=
  isoMk e₁ e₂ fun R x y ↦ by
    have hx : e₁.inv.app (fun i ↦ (R i).fst) (e₁.hom.app (fun i ↦ (R i).fst) x) = x :=
      congr_hom (NatTrans.congr_app e₁.hom_inv_id _) x
    have hy : e₂.inv.app (fun i ↦ (R i).snd) (e₂.hom.app (fun i ↦ (R i).snd) y) = y :=
      congr_hom (NatTrans.congr_app e₂.hom_inv_id _) y
    change (x, y) ∈ (M.applyRel R).rel ↔
      (e₁.inv.app (fun i ↦ (R i).fst) (e₁.hom.app (fun i ↦ (R i).fst) x),
        e₂.inv.app (fun i ↦ (R i).snd) (e₂.hom.app (fun i ↦ (R i).snd) y)) ∈ (M.applyRel R).rel
    rw [hx, hy]
    rfl

@[simp] theorem transportIsoEquiv_hom_fst : (M.transportIsoEquiv e₁ e₂).hom.fst = e₁.hom := rfl

@[simp] theorem transportIsoEquiv_hom_snd : (M.transportIsoEquiv e₁ e₂).hom.snd = e₂.hom := rfl

@[simp] theorem transportIsoEquiv_inv_fst : (M.transportIsoEquiv e₁ e₂).inv.fst = e₁.inv := rfl

@[simp] theorem transportIsoEquiv_inv_snd : (M.transportIsoEquiv e₁ e₂).inv.snd = e₂.inv := rfl

end Transport

end RelTransformer

/-! ### 3. Strict Alignment of Higher-Order Fixpoints with Adámek Algebras -/

namespace OmegaCocontHigherOrderRelTransformer

variable {k : ℕ}

instance instPreservesColimitsOfShapeNatFst (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    PreservesColimitsOfShape ℕ T.fst :=
  preservesColimitsOfShape_nat_of_preservesFilteredColimitsOfSize T.fst

instance instPreservesColimitsOfShapeNatSnd (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    PreservesColimitsOfShape ℕ T.snd :=
  preservesColimitsOfShape_nat_of_preservesFilteredColimitsOfSize T.snd

/-- Initial object isomorphism `(⊥_ RelTransformer.{u} k).fst ≅ ⊥_ (OmegaCocontFunctor ...)`. -/
@[expose] noncomputable def fstInitialIso (k : ℕ) :
    (⊥_ RelTransformer.{u} k).fst ≅
      ⊥_ (OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)) :=
  (RelTransformer.fstFunctor.{u} k).mapIso
      (initialIsInitial.uniqueUpToIso (RelTransformer.isInitialInitial k)) ≪≫
    eqToIso (RelTransformer.initial_fst k) ≪≫
    (OmegaCocontFunctor.initialIsoZeroType.{u, u} (Fin k → Type u)).symm

/-- Initial object isomorphism `(⊥_ RelTransformer.{u} k).snd ≅ ⊥_ (OmegaCocontFunctor ...)`. -/
@[expose] noncomputable def sndInitialIso (k : ℕ) :
    (⊥_ RelTransformer.{u} k).snd ≅
      ⊥_ (OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)) :=
  (RelTransformer.sndFunctor.{u} k).mapIso
      (initialIsInitial.uniqueUpToIso (RelTransformer.isInitialInitial k)) ≪≫
    eqToIso (RelTransformer.initial_snd k) ≪≫
    (OmegaCocontFunctor.initialIsoZeroType.{u, u} (Fin k → Type u)).symm

private noncomputable def isInitialFstBot (k : ℕ) :
    IsInitial ((⊥_ RelTransformer.{u} k).fst) :=
  IsInitial.ofIso initialIsInitial (fstInitialIso k).symm

private noncomputable def isInitialSndBot (k : ℕ) :
    IsInitial ((⊥_ RelTransformer.{u} k).snd) :=
  IsInitial.ofIso initialIsInitial (sndInitialIso k).symm

/-- Stage-wise isomorphism
`(adamekOmegaChainObj T.toFunctor n).fst ≅ adamekOmegaChainObj T.fst n`. -/
@[expose] noncomputable def initialChainFstIsoObj
    (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    ∀ n : ℕ, (adamekOmegaChainObj T.toFunctor n).fst ≅ adamekOmegaChainObj T.fst n
  | 0 => fstInitialIso k
  | n + 1 => eqToIso (T.fst_eq (adamekOmegaChainObj T.toFunctor n)) ≪≫
      T.fst.mapIso (initialChainFstIsoObj T n)

private lemma initialChainFstIso_step (T : OmegaCocontHigherOrderRelTransformer.{u} k) (n : ℕ) :
    (adamekOmegaChainStep T.toFunctor n).fst ≫ (initialChainFstIsoObj T (n + 1)).hom =
      (initialChainFstIsoObj T n).hom ≫ adamekOmegaChainStep T.fst n := by
  induction n with
  | zero => exact (isInitialFstBot k).hom_ext _ _
  | succ n ih =>
    dsimp only [adamekOmegaChainStep_succ, initialChainFstIsoObj, Iso.trans_hom, eqToIso.hom,
      Functor.mapIso_hom]
    change (T.toFunctor.map (adamekOmegaChainStep T.toFunctor n)).fst ≫
        (eqToHom (T.fst_eq (adamekOmegaChainObj T.toFunctor (n + 1))) ≫
          T.fst.map (initialChainFstIsoObj T (n + 1)).hom) =
      (eqToHom (T.fst_eq (adamekOmegaChainObj T.toFunctor n)) ≫
          T.fst.map (initialChainFstIsoObj T n).hom) ≫
        T.fst.map (adamekOmegaChainStep T.fst n)
    rw [T.map_fst_eq, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, ← T.fst.map_comp, ih, T.fst.map_comp, Category.assoc]

/-- Natural isomorphism between `adamekOmegaChain T.toFunctor ⋙ RelTransformer.fstFunctor k` and
`adamekOmegaChain T.fst`. -/
@[expose] noncomputable def initialChainFstIso (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    adamekOmegaChain T.toFunctor ⋙ RelTransformer.fstFunctor.{u} k ≅ adamekOmegaChain T.fst :=
  NatIso.ofComponents (initialChainFstIsoObj T) fun f ↦ by
    refine natIso_chain_naturality
      (K := adamekOmegaChain T.toFunctor ⋙ RelTransformer.fstFunctor.{u} k)
      (L := adamekOmegaChain T.fst) (initialChainFstIsoObj T) (fun n ↦ ?_) f
    change (adamekOmegaChainMap T.toFunctor (Nat.le_succ n)).fst ≫
        (initialChainFstIsoObj T (n + 1)).hom =
      (initialChainFstIsoObj T n).hom ≫ adamekOmegaChainMap T.fst (Nat.le_succ n)
    rw [adamekOmegaChainMap_succ_self, adamekOmegaChainMap_succ_self]
    exact initialChainFstIso_step T n

/-- Component of `(initialChainFstIso T).hom` at stage `n`. -/
theorem initialChainFstIso_hom_app (T : OmegaCocontHigherOrderRelTransformer.{u} k) (n : ℕ) :
    (initialChainFstIso T).hom.app n = (initialChainFstIsoObj T n).hom := rfl

/-- Zero-stage component of `(initialChainFstIso T).hom`. -/
theorem initialChainFstIso_hom_app_zero (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    (initialChainFstIso T).hom.app 0 = (fstInitialIso k).hom := rfl

/-- Successor-stage recurrence for `(initialChainFstIso T).hom`. -/
theorem initialChainFstIso_hom_app_succ (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    (n : ℕ) :
    (initialChainFstIso T).hom.app (n + 1) =
      eqToHom (T.fst_eq (adamekOmegaChainObj T.toFunctor n)) ≫
        T.fst.map ((initialChainFstIso T).hom.app n) := rfl

/-- Stage-wise isomorphism
`(adamekOmegaChainObj T.toFunctor n).snd ≅ adamekOmegaChainObj T.snd n`. -/
@[expose] noncomputable def initialChainSndIsoObj
    (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    ∀ n : ℕ, (adamekOmegaChainObj T.toFunctor n).snd ≅ adamekOmegaChainObj T.snd n
  | 0 => sndInitialIso k
  | n + 1 => eqToIso (T.snd_eq (adamekOmegaChainObj T.toFunctor n)) ≪≫
      T.snd.mapIso (initialChainSndIsoObj T n)

private lemma initialChainSndIso_step (T : OmegaCocontHigherOrderRelTransformer.{u} k) (n : ℕ) :
    (adamekOmegaChainStep T.toFunctor n).snd ≫ (initialChainSndIsoObj T (n + 1)).hom =
      (initialChainSndIsoObj T n).hom ≫ adamekOmegaChainStep T.snd n := by
  induction n with
  | zero => exact (isInitialSndBot k).hom_ext _ _
  | succ n ih =>
    dsimp only [adamekOmegaChainStep_succ, initialChainSndIsoObj, Iso.trans_hom, eqToIso.hom,
      Functor.mapIso_hom]
    change (T.toFunctor.map (adamekOmegaChainStep T.toFunctor n)).snd ≫
        (eqToHom (T.snd_eq (adamekOmegaChainObj T.toFunctor (n + 1))) ≫
          T.snd.map (initialChainSndIsoObj T (n + 1)).hom) =
      (eqToHom (T.snd_eq (adamekOmegaChainObj T.toFunctor n)) ≫
          T.snd.map (initialChainSndIsoObj T n).hom) ≫
        T.snd.map (adamekOmegaChainStep T.snd n)
    rw [T.map_snd_eq, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, ← T.snd.map_comp, ih, T.snd.map_comp, Category.assoc]

/-- Natural isomorphism between `adamekOmegaChain T.toFunctor ⋙ RelTransformer.sndFunctor k` and
`adamekOmegaChain T.snd`. -/
@[expose] noncomputable def initialChainSndIso (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    adamekOmegaChain T.toFunctor ⋙ RelTransformer.sndFunctor.{u} k ≅ adamekOmegaChain T.snd :=
  NatIso.ofComponents (initialChainSndIsoObj T) fun f ↦ by
    refine natIso_chain_naturality
      (K := adamekOmegaChain T.toFunctor ⋙ RelTransformer.sndFunctor.{u} k)
      (L := adamekOmegaChain T.snd) (initialChainSndIsoObj T) (fun n ↦ ?_) f
    change (adamekOmegaChainMap T.toFunctor (Nat.le_succ n)).snd ≫
        (initialChainSndIsoObj T (n + 1)).hom =
      (initialChainSndIsoObj T n).hom ≫ adamekOmegaChainMap T.snd (Nat.le_succ n)
    rw [adamekOmegaChainMap_succ_self, adamekOmegaChainMap_succ_self]
    exact initialChainSndIso_step T n

/-- Component of `(initialChainSndIso T).hom` at stage `n`. -/
theorem initialChainSndIso_hom_app (T : OmegaCocontHigherOrderRelTransformer.{u} k) (n : ℕ) :
    (initialChainSndIso T).hom.app n = (initialChainSndIsoObj T n).hom := rfl

/-- Zero-stage component of `(initialChainSndIso T).hom`. -/
theorem initialChainSndIso_hom_app_zero (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    (initialChainSndIso T).hom.app 0 = (sndInitialIso k).hom := rfl

/-- Successor-stage recurrence for `(initialChainSndIso T).hom`. -/
theorem initialChainSndIso_hom_app_succ (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    (n : ℕ) :
    (initialChainSndIso T).hom.app (n + 1) =
      eqToHom (T.snd_eq (adamekOmegaChainObj T.toFunctor n)) ≫
        T.snd.map ((initialChainSndIso T).hom.app n) := rfl

/-- Canonical isomorphism `T.mu.fst ≅ (adamekAlgebra T.fst).a`. -/
@[expose] noncomputable def muFstIso (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.mu.fst ≅ (adamekAlgebra T.fst).a :=
  let hcFst : IsColimit ((RelTransformer.fstFunctor.{u} k).mapCocone
      (adamekInitialCocone T.toFunctor)) :=
    isColimitOfPreserves (RelTransformer.fstFunctor.{u} k)
      (isColimitAdamekInitialCocone T.toFunctor)
  let hcShift := isColimitPushforward (initialChainFstIso T) hcFst
  IsColimit.coconePointUniqueUpToIso hcShift (isColimitAdamekInitialCocone T.fst)

/-- Definitional unfolding of `muFstIso`. -/
theorem muFstIso_def (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muFstIso =
      IsColimit.coconePointUniqueUpToIso
        (isColimitPushforward (initialChainFstIso T)
          (isColimitOfPreserves (RelTransformer.fstFunctor.{u} k)
            (isColimitAdamekInitialCocone T.toFunctor)))
        (isColimitAdamekInitialCocone T.fst) := rfl

/-- Action of `T.muFstIso.hom` on the `n`-th colimit cocone leg of `T.toFunctor`. -/
theorem ι_app_muFstIso_hom (T : OmegaCocontHigherOrderRelTransformer.{u} k) (n : ℕ) :
    ((adamekInitialCocone T.toFunctor).ι.app n).fst ≫ T.muFstIso.hom =
      (initialChainFstIso T).hom.app n ≫ (adamekInitialCocone T.fst).ι.app n := by
  let hcFst : IsColimit ((RelTransformer.fstFunctor.{u} k).mapCocone
      (adamekInitialCocone T.toFunctor)) :=
    isColimitOfPreserves (RelTransformer.fstFunctor.{u} k)
      (isColimitAdamekInitialCocone T.toFunctor)
  let hcShift := isColimitPushforward (initialChainFstIso T) hcFst
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom hcShift
    (isColimitAdamekInitialCocone T.fst) n
  dsimp only [Functor.mapCocone_ι_app, RelTransformer.fstFunctor_map] at h
  exact iso_hom_inv_cancel_left ((initialChainFstIso T).app n) h

/-- Canonical isomorphism `T.mu.snd ≅ (adamekAlgebra T.snd).a`. -/
@[expose] noncomputable def muSndIso (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.mu.snd ≅ (adamekAlgebra T.snd).a :=
  let hcSnd : IsColimit ((RelTransformer.sndFunctor.{u} k).mapCocone
      (adamekInitialCocone T.toFunctor)) :=
    isColimitOfPreserves (RelTransformer.sndFunctor.{u} k)
      (isColimitAdamekInitialCocone T.toFunctor)
  let hcShift := isColimitPushforward (initialChainSndIso T) hcSnd
  IsColimit.coconePointUniqueUpToIso hcShift (isColimitAdamekInitialCocone T.snd)

/-- Definitional unfolding of `muSndIso`. -/
theorem muSndIso_def (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muSndIso =
      IsColimit.coconePointUniqueUpToIso
        (isColimitPushforward (initialChainSndIso T)
          (isColimitOfPreserves (RelTransformer.sndFunctor.{u} k)
            (isColimitAdamekInitialCocone T.toFunctor)))
        (isColimitAdamekInitialCocone T.snd) := rfl

/-- Action of `T.muSndIso.hom` on the `n`-th colimit cocone leg of `T.toFunctor`. -/
theorem ι_app_muSndIso_hom (T : OmegaCocontHigherOrderRelTransformer.{u} k) (n : ℕ) :
    ((adamekInitialCocone T.toFunctor).ι.app n).snd ≫ T.muSndIso.hom =
      (initialChainSndIso T).hom.app n ≫ (adamekInitialCocone T.snd).ι.app n := by
  let hcSnd : IsColimit ((RelTransformer.sndFunctor.{u} k).mapCocone
      (adamekInitialCocone T.toFunctor)) :=
    isColimitOfPreserves (RelTransformer.sndFunctor.{u} k)
      (isColimitAdamekInitialCocone T.toFunctor)
  let hcShift := isColimitPushforward (initialChainSndIso T) hcSnd
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom hcShift
    (isColimitAdamekInitialCocone T.snd) n
  dsimp only [Functor.mapCocone_ι_app, RelTransformer.sndFunctor_map] at h
  exact iso_hom_inv_cancel_left ((initialChainSndIso T).app n) h

/-- `T.muFstIso` intertwines the left component of `T.muIn` with `(adamekAlgebra T.fst).str`. -/
theorem muIn_fst_comm (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    eqToHom (T.fst_eq T.mu).symm ≫ T.muIn.fst ≫ T.muFstIso.hom =
      T.fst.map T.muFstIso.hom ≫ (adamekAlgebra T.fst).str := by
  have hcFst := isColimitOfPreserves (RelTransformer.fstFunctor.{u} k)
    (isColimitAdamekInitialCocone T.toFunctor)
  apply (isColimitOfPreserves T.fst hcFst).hom_ext
  intro n
  dsimp only [Functor.mapCocone_ι_app, RelTransformer.fstFunctor_map]
  let ιn : adamekOmegaChainObj T.toFunctor n ⟶ T.mu :=
    (adamekInitialCocone T.toFunctor).ι.app n
  have hmap : T.fst.map ιn.fst ≫ eqToHom (T.fst_eq T.mu).symm =
      eqToHom (T.fst_eq (adamekOmegaChainObj T.toFunctor n)).symm ≫ (T.toFunctor.map ιn).fst := by
    have he := congrArg (eqToHom (T.fst_eq (adamekOmegaChainObj T.toFunctor n)).symm ≫ ·)
      (T.map_fst_eq ιn)
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at he
    exact he.symm
  have hfac : (T.toFunctor.map ιn).fst ≫ T.muIn.fst =
      ((adamekInitialCocone T.toFunctor).ι.app (n + 1)).fst :=
    congrArg RelTransformer.Hom.fst (T.ι_app_muIn n)
  have h1 : T.fst.map ιn.fst ≫ eqToHom (T.fst_eq T.mu).symm ≫ T.muIn.fst ≫ T.muFstIso.hom =
      eqToHom (T.fst_eq (adamekOmegaChainObj T.toFunctor n)).symm ≫
        ((adamekInitialCocone T.toFunctor).ι.app (n + 1)).fst ≫ T.muFstIso.hom := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ T.muIn.fst ≫ T.muFstIso.hom) hmap).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.muFstIso.hom) hfac)
  have h2 : eqToHom (T.fst_eq (adamekOmegaChainObj T.toFunctor n)).symm ≫
        ((adamekInitialCocone T.toFunctor).ι.app (n + 1)).fst ≫ T.muFstIso.hom =
      T.fst.map ((initialChainFstIso T).hom.app n) ≫ (adamekInitialCocone T.fst).ι.app (n + 1) := by
    refine (congrArg (_ ≫ ·) (ι_app_muFstIso_hom T (n + 1))).trans ?_
    rw [initialChainFstIso_hom_app_succ]
    exact eqToHom_symm_comp_assoc (T.fst_eq (adamekOmegaChainObj T.toFunctor n)) _ _
  have h3 : T.fst.map ((initialChainFstIso T).hom.app n) ≫
        (adamekInitialCocone T.fst).ι.app (n + 1) =
      T.fst.map ιn.fst ≫ T.fst.map T.muFstIso.hom ≫ (adamekAlgebra T.fst).str := by
    refine (congrArg (_ ≫ ·) (adamekAlgebra_str_fac T.fst n).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (adamekAlgebra T.fst).str) ?_).trans (Category.assoc _ _ _)
    exact (T.fst.map_comp _ _).symm.trans
      ((congrArg T.fst.map (ι_app_muFstIso_hom T n).symm).trans (T.fst.map_comp _ _))
  exact h1.trans (h2.trans h3)

/-- `T.muSndIso` intertwines the right component of `T.muIn` with `(adamekAlgebra T.snd).str`. -/
theorem muIn_snd_comm (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    eqToHom (T.snd_eq T.mu).symm ≫ T.muIn.snd ≫ T.muSndIso.hom =
      T.snd.map T.muSndIso.hom ≫ (adamekAlgebra T.snd).str := by
  have hcSnd := isColimitOfPreserves (RelTransformer.sndFunctor.{u} k)
    (isColimitAdamekInitialCocone T.toFunctor)
  apply (isColimitOfPreserves T.snd hcSnd).hom_ext
  intro n
  dsimp only [Functor.mapCocone_ι_app, RelTransformer.sndFunctor_map]
  let ιn : adamekOmegaChainObj T.toFunctor n ⟶ T.mu :=
    (adamekInitialCocone T.toFunctor).ι.app n
  have hmap : T.snd.map ιn.snd ≫ eqToHom (T.snd_eq T.mu).symm =
      eqToHom (T.snd_eq (adamekOmegaChainObj T.toFunctor n)).symm ≫ (T.toFunctor.map ιn).snd := by
    have he := congrArg (eqToHom (T.snd_eq (adamekOmegaChainObj T.toFunctor n)).symm ≫ ·)
      (T.map_snd_eq ιn)
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at he
    exact he.symm
  have hfac : (T.toFunctor.map ιn).snd ≫ T.muIn.snd =
      ((adamekInitialCocone T.toFunctor).ι.app (n + 1)).snd :=
    congrArg RelTransformer.Hom.snd (T.ι_app_muIn n)
  have h1 : T.snd.map ιn.snd ≫ eqToHom (T.snd_eq T.mu).symm ≫ T.muIn.snd ≫ T.muSndIso.hom =
      eqToHom (T.snd_eq (adamekOmegaChainObj T.toFunctor n)).symm ≫
        ((adamekInitialCocone T.toFunctor).ι.app (n + 1)).snd ≫ T.muSndIso.hom := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ T.muIn.snd ≫ T.muSndIso.hom) hmap).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.muSndIso.hom) hfac)
  have h2 : eqToHom (T.snd_eq (adamekOmegaChainObj T.toFunctor n)).symm ≫
        ((adamekInitialCocone T.toFunctor).ι.app (n + 1)).snd ≫ T.muSndIso.hom =
      T.snd.map ((initialChainSndIso T).hom.app n) ≫ (adamekInitialCocone T.snd).ι.app (n + 1) := by
    refine (congrArg (_ ≫ ·) (ι_app_muSndIso_hom T (n + 1))).trans ?_
    rw [initialChainSndIso_hom_app_succ]
    exact eqToHom_symm_comp_assoc (T.snd_eq (adamekOmegaChainObj T.toFunctor n)) _ _
  have h3 : T.snd.map ((initialChainSndIso T).hom.app n) ≫
        (adamekInitialCocone T.snd).ι.app (n + 1) =
      T.snd.map ιn.snd ≫ T.snd.map T.muSndIso.hom ≫ (adamekAlgebra T.snd).str := by
    refine (congrArg (_ ≫ ·) (adamekAlgebra_str_fac T.snd n).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (adamekAlgebra T.snd).str) ?_).trans (Category.assoc _ _ _)
    exact (T.snd.map_comp _ _).symm.trans
      ((congrArg T.snd.map (ι_app_muSndIso_hom T n).symm).trans (T.snd.map_comp _ _))
  exact h1.trans (h2.trans h3)

/-- Strict-component-aligned fixpoint `T.muAligned : RelTransformer.{u} k`, isomorphic to `T.mu`
with `T.muAligned.fst = (adamekAlgebra T.fst).a` and `T.muAligned.snd = (adamekAlgebra T.snd).a`
by `rfl`. -/
@[expose] noncomputable def muAligned (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    RelTransformer.{u} k :=
  T.mu.transportIso T.muFstIso T.muSndIso

/-- Definitional unfolding of `muAligned`. -/
theorem muAligned_def (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muAligned = T.mu.transportIso T.muFstIso T.muSndIso := rfl

@[simp] theorem muAligned_fst (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muAligned.fst = (adamekAlgebra T.fst).a := rfl

@[simp] theorem muAligned_snd (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muAligned.snd = (adamekAlgebra T.snd).a := rfl

/-- Canonical isomorphism `T.mu ≅ T.muAligned`. -/
@[expose] noncomputable def muTransportIso (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.mu ≅ T.muAligned :=
  T.mu.transportIsoEquiv T.muFstIso T.muSndIso

private lemma hor_map_id (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    (X : RelTransformer.{u} k) : T.map (𝟙 X) = 𝟙 (T.obj X) :=
  T.toFunctor.map_id X

private lemma hor_map_comp (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X Y Z : RelTransformer.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    T.map (f ≫ g) = T.map f ≫ T.map g :=
  T.toFunctor.map_comp f g

/-- Fixpoint isomorphism `T.obj T.muAligned ≅ T.muAligned`. -/
@[expose] noncomputable def muAlignedIso (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.obj T.muAligned ≅ T.muAligned :=
  (T.toFunctor.mapIso T.muTransportIso.symm : T.obj T.muAligned ≅ T.obj T.mu) ≪≫
    T.muIso ≪≫ T.muTransportIso

/-- Initial algebra structure morphism `T.obj T.muAligned ⟶ T.muAligned`. -/
@[expose] noncomputable def muAlignedIn (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.obj T.muAligned ⟶ T.muAligned :=
  T.muAlignedIso.hom

/-- Definitional unfolding of `muAlignedIn`. -/
theorem muAlignedIn_def (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muAlignedIn = T.muAlignedIso.hom := rfl

/-- Left component of the aligned initial algebra structure morphism `T.muAlignedIn`. -/
theorem muAlignedIn_fst (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muAlignedIn.fst = eqToHom (T.fst_eq T.muAligned) ≫ (adamekAlgebra T.fst).str := by
  simp only [muAlignedIn, muAlignedIso, HigherOrderRelTransformer.obj_def, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, RelTransformer.comp_fst]
  rw [T.map_fst_eq T.muTransportIso.inv]
  simp only [muTransportIso, RelTransformer.transportIsoEquiv_inv_fst, Category.assoc]
  have hcomp : T.fst.map T.muFstIso.inv ≫ eqToHom (T.fst_eq T.mu).symm ≫ T.muIn.fst ≫
      T.muFstIso.hom = (adamekAlgebra T.fst).str := by
    rw [muIn_fst_comm T, ← Category.assoc, ← T.fst.map_comp, Iso.inv_hom_id, T.fst.map_id,
      Category.id_comp]
  exact congrArg (eqToHom (T.fst_eq T.muAligned) ≫ ·) hcomp

/-- Right component of the aligned initial algebra structure morphism `T.muAlignedIn`. -/
theorem muAlignedIn_snd (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    T.muAlignedIn.snd = eqToHom (T.snd_eq T.muAligned) ≫ (adamekAlgebra T.snd).str := by
  simp only [muAlignedIn, muAlignedIso, HigherOrderRelTransformer.obj_def, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, RelTransformer.comp_snd]
  rw [T.map_snd_eq T.muTransportIso.inv]
  simp only [muTransportIso, RelTransformer.transportIsoEquiv_inv_snd, Category.assoc]
  have hcomp : T.snd.map T.muSndIso.inv ≫ eqToHom (T.snd_eq T.mu).symm ≫ T.muIn.snd ≫
      T.muSndIso.hom = (adamekAlgebra T.snd).str := by
    rw [muIn_snd_comm T, ← Category.assoc, ← T.snd.map_comp, Iso.inv_hom_id, T.snd.map_id,
      Category.id_comp]
  exact congrArg (eqToHom (T.snd_eq T.muAligned) ≫ ·) hcomp

/-- Catamorphism `T.muAligned ⟶ X` for any `T`-algebra `α : T.obj X ⟶ X`. -/
@[expose] noncomputable def muAlignedFold (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) : T.muAligned ⟶ X :=
  T.muTransportIso.inv ≫ T.muFold α

/-- Definitional unfolding of `muAlignedFold`. -/
theorem muAlignedFold_def (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) :
    T.muAlignedFold α = T.muTransportIso.inv ≫ T.muFold α := rfl

/-- `T.muAlignedFold α` is a `T`-algebra homomorphism from `(T.muAligned, T.muAlignedIn)` to
`(X, α)`. -/
theorem muAlignedFold_comm (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) :
    T.muAlignedIn ≫ T.muAlignedFold α = T.map (T.muAlignedFold α) ≫ α := by
  change (T.map T.muTransportIso.inv ≫ T.muIn ≫ T.muTransportIso.hom) ≫
      (T.muTransportIso.inv ≫ T.muFold α) =
    T.map (T.muTransportIso.inv ≫ T.muFold α) ≫ α
  calc (T.map T.muTransportIso.inv ≫ T.muIn ≫ T.muTransportIso.hom) ≫
        (T.muTransportIso.inv ≫ T.muFold α)
      = T.map T.muTransportIso.inv ≫ T.muIn ≫
          (T.muTransportIso.hom ≫ T.muTransportIso.inv) ≫ T.muFold α := by
        simp only [Category.assoc]
    _ = T.map T.muTransportIso.inv ≫ T.muIn ≫ T.muFold α := by
        rw [Iso.hom_inv_id, Category.id_comp]
    _ = T.map T.muTransportIso.inv ≫ T.map (T.muFold α) ≫ α := by
        rw [T.muFold_comm α]
    _ = T.map (T.muTransportIso.inv ≫ T.muFold α) ≫ α := by
        rw [← Category.assoc, ← hor_map_comp]

/-- Uniqueness of the `T`-algebra homomorphism out of `(T.muAligned, T.muAlignedIn)`. -/
theorem muAlignedFold_uniq (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) (h : T.muAligned ⟶ X)
    (hh : T.muAlignedIn ≫ h = T.map h ≫ α) : h = T.muAlignedFold α := by
  have hh' : T.muIn ≫ (T.muTransportIso.hom ≫ h) = T.map (T.muTransportIso.hom ≫ h) ≫ α := by
    have heq := congrArg (T.map T.muTransportIso.hom ≫ ·) hh
    change T.map T.muTransportIso.hom ≫
        (T.map T.muTransportIso.inv ≫ T.muIn ≫ T.muTransportIso.hom) ≫ h =
      T.map T.muTransportIso.hom ≫ T.map h ≫ α at heq
    calc T.muIn ≫ (T.muTransportIso.hom ≫ h)
        = T.map T.muTransportIso.hom ≫
            (T.map T.muTransportIso.inv ≫ T.muIn ≫ T.muTransportIso.hom) ≫ h := by
          simp only [← Category.assoc, ← hor_map_comp, Iso.hom_inv_id, hor_map_id, Category.id_comp]
      _ = T.map T.muTransportIso.hom ≫ T.map h ≫ α := heq
      _ = T.map (T.muTransportIso.hom ≫ h) ≫ α := by
          rw [← Category.assoc, ← hor_map_comp]
  have hfold := T.muFold_uniq α (T.muTransportIso.hom ≫ h) hh'
  rw [muAlignedFold_def, ← hfold, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The left component of `T.muAlignedFold α` equals the initial `T.fst`-algebra catamorphism. -/
theorem muAlignedFold_fst (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) :
    (T.muAlignedFold α).fst =
      ((isInitialAdamekAlgebra T.fst).to
        ⟨X.fst, eqToHom (T.fst_eq X).symm ≫ α.fst⟩).f := by
  let B : Endofunctor.Algebra T.fst := ⟨X.fst, eqToHom (T.fst_eq X).symm ≫ α.fst⟩
  let f : adamekAlgebra T.fst ⟶ B :=
    { f := (T.muAlignedFold α).fst
      h := by
        have hc := congrArg (fun u ↦ eqToHom (T.fst_eq T.muAligned).symm ≫ u.fst)
          (T.muAlignedFold_comm α)
        change eqToHom (T.fst_eq T.muAligned).symm ≫
            (T.muAlignedIn.fst ≫ (T.muAlignedFold α).fst) =
          eqToHom (T.fst_eq T.muAligned).symm ≫
            ((T.toFunctor.map (T.muAlignedFold α)).fst ≫ α.fst) at hc
        rw [muAlignedIn_fst, T.map_fst_eq (T.muAlignedFold α)] at hc
        have hL : eqToHom (T.fst_eq T.muAligned).symm ≫
            ((eqToHom (T.fst_eq T.muAligned) ≫ (adamekAlgebra T.fst).str) ≫
              (T.muAlignedFold α).fst) =
            (adamekAlgebra T.fst).str ≫ (T.muAlignedFold α).fst :=
          eqToHom_symm_comp_assoc (T.fst_eq T.muAligned) _ _
        have hR : eqToHom (T.fst_eq T.muAligned).symm ≫
            ((eqToHom (T.fst_eq T.muAligned) ≫ T.fst.map (T.muAlignedFold α).fst ≫
              eqToHom (T.fst_eq X).symm) ≫ α.fst) =
            T.fst.map (T.muAlignedFold α).fst ≫ B.str :=
          (eqToHom_symm_comp_assoc (T.fst_eq T.muAligned) _ _).trans (Category.assoc _ _ _)
        exact hR.symm.trans (hc.symm.trans hL) }
  exact congrArg Endofunctor.Algebra.Hom.f ((isInitialAdamekAlgebra T.fst).hom_ext f _)

/-- The right component of `T.muAlignedFold α` equals the initial `T.snd`-algebra catamorphism. -/
theorem muAlignedFold_snd (T : OmegaCocontHigherOrderRelTransformer.{u} k)
    {X : RelTransformer.{u} k} (α : T.obj X ⟶ X) :
    (T.muAlignedFold α).snd =
      ((isInitialAdamekAlgebra T.snd).to
        ⟨X.snd, eqToHom (T.snd_eq X).symm ≫ α.snd⟩).f := by
  let B : Endofunctor.Algebra T.snd := ⟨X.snd, eqToHom (T.snd_eq X).symm ≫ α.snd⟩
  let f : adamekAlgebra T.snd ⟶ B :=
    { f := (T.muAlignedFold α).snd
      h := by
        have hc := congrArg (fun u ↦ eqToHom (T.snd_eq T.muAligned).symm ≫ u.snd)
          (T.muAlignedFold_comm α)
        change eqToHom (T.snd_eq T.muAligned).symm ≫
            (T.muAlignedIn.snd ≫ (T.muAlignedFold α).snd) =
          eqToHom (T.snd_eq T.muAligned).symm ≫
            ((T.toFunctor.map (T.muAlignedFold α)).snd ≫ α.snd) at hc
        rw [muAlignedIn_snd, T.map_snd_eq (T.muAlignedFold α)] at hc
        have hL : eqToHom (T.snd_eq T.muAligned).symm ≫
            ((eqToHom (T.snd_eq T.muAligned) ≫ (adamekAlgebra T.snd).str) ≫
              (T.muAlignedFold α).snd) =
            (adamekAlgebra T.snd).str ≫ (T.muAlignedFold α).snd :=
          eqToHom_symm_comp_assoc (T.snd_eq T.muAligned) _ _
        have hR : eqToHom (T.snd_eq T.muAligned).symm ≫
            ((eqToHom (T.snd_eq T.muAligned) ≫ T.snd.map (T.muAlignedFold α).snd ≫
              eqToHom (T.snd_eq X).symm) ≫ α.snd) =
            T.snd.map (T.muAlignedFold α).snd ≫ B.str :=
          (eqToHom_symm_comp_assoc (T.snd_eq T.muAligned) _ _).trans (Category.assoc _ _ _)
        exact hR.symm.trans (hc.symm.trans hL) }
  exact congrArg Endofunctor.Algebra.Hom.f ((isInitialAdamekAlgebra T.snd).hom_ext f _)

/-- Functorial action `T₁.muAligned ⟶ T₂.muAligned` induced by a morphism
`α : T₁.toHigherOrderRelTransformer ⟶ T₂.toHigherOrderRelTransformer`. -/
@[expose] noncomputable def muAlignedMap {T₁ T₂ : OmegaCocontHigherOrderRelTransformer.{u} k}
    (α : T₁.toHigherOrderRelTransformer ⟶ T₂.toHigherOrderRelTransformer) :
    T₁.muAligned ⟶ T₂.muAligned :=
  T₁.muAlignedFold (α.toNatTrans.app T₂.muAligned ≫ T₂.muAlignedIn)

/-- Definitional unfolding of `muAlignedMap`. -/
theorem muAlignedMap_def {T₁ T₂ : OmegaCocontHigherOrderRelTransformer.{u} k}
    (α : T₁.toHigherOrderRelTransformer ⟶ T₂.toHigherOrderRelTransformer) :
    muAlignedMap α = T₁.muAlignedFold (α.toNatTrans.app T₂.muAligned ≫ T₂.muAlignedIn) := rfl

/-- `muAlignedMap` preserves identity morphisms. -/
theorem muAlignedMap_id (T : OmegaCocontHigherOrderRelTransformer.{u} k) :
    muAlignedMap (𝟙 T.toHigherOrderRelTransformer) = 𝟙 T.muAligned := by
  symm
  apply T.muAlignedFold_uniq
  change T.muAlignedIn ≫ 𝟙 T.muAligned =
    T.map (𝟙 T.muAligned) ≫ 𝟙 (T.obj T.muAligned) ≫ T.muAlignedIn
  rw [hor_map_id, Category.id_comp, Category.comp_id, Category.id_comp]

/-- `muAlignedMap` preserves composition of morphisms. -/
theorem muAlignedMap_comp {T₁ T₂ T₃ : OmegaCocontHigherOrderRelTransformer.{u} k}
    (α : T₁.toHigherOrderRelTransformer ⟶ T₂.toHigherOrderRelTransformer)
    (β : T₂.toHigherOrderRelTransformer ⟶ T₃.toHigherOrderRelTransformer) :
    muAlignedMap (α ≫ β) = muAlignedMap α ≫ muAlignedMap β := by
  symm
  apply T₁.muAlignedFold_uniq
  let α₂ : T₁.obj T₂.muAligned ⟶ T₂.obj T₂.muAligned := α.toNatTrans.app T₂.muAligned
  let α₃ : T₁.obj T₃.muAligned ⟶ T₂.obj T₃.muAligned := α.toNatTrans.app T₃.muAligned
  let β₃ : T₂.obj T₃.muAligned ⟶ T₃.obj T₃.muAligned := β.toNatTrans.app T₃.muAligned
  have hα : T₁.muAlignedIn ≫ muAlignedMap α = T₁.map (muAlignedMap α) ≫ α₂ ≫ T₂.muAlignedIn :=
    T₁.muAlignedFold_comm (α₂ ≫ T₂.muAlignedIn)
  have hβ : T₂.muAlignedIn ≫ muAlignedMap β = T₂.map (muAlignedMap β) ≫ β₃ ≫ T₃.muAlignedIn :=
    T₂.muAlignedFold_comm (β₃ ≫ T₃.muAlignedIn)
  have hnat : T₁.map (muAlignedMap β) ≫ α₃ = α₂ ≫ T₂.map (muAlignedMap β) :=
    α.toNatTrans.naturality (muAlignedMap β)
  calc T₁.muAlignedIn ≫ (muAlignedMap α ≫ muAlignedMap β)
      = (T₁.muAlignedIn ≫ muAlignedMap α) ≫ muAlignedMap β := (Category.assoc _ _ _).symm
    _ = T₁.map (muAlignedMap α) ≫ α₂ ≫ (T₂.muAlignedIn ≫ muAlignedMap β) := by
        rw [hα, Category.assoc, Category.assoc]
    _ = T₁.map (muAlignedMap α) ≫ (α₂ ≫ T₂.map (muAlignedMap β)) ≫ (β₃ ≫ T₃.muAlignedIn) := by
        rw [hβ, Category.assoc]
    _ = T₁.map (muAlignedMap α) ≫ (T₁.map (muAlignedMap β) ≫ α₃) ≫ (β₃ ≫ T₃.muAlignedIn) := by
        rw [← hnat]
    _ = T₁.map (muAlignedMap α ≫ muAlignedMap β) ≫ (α₃ ≫ β₃) ≫ T₃.muAlignedIn := by
        rw [hor_map_comp, Category.assoc, Category.assoc, Category.assoc]

/-- Left component of `muAlignedMap α` as the induced morphism between initial Adámek algebras. -/
theorem muAlignedMap_fst {T₁ T₂ : OmegaCocontHigherOrderRelTransformer.{u} k}
    (α : T₁.toHigherOrderRelTransformer ⟶ T₂.toHigherOrderRelTransformer) :
    (muAlignedMap α).fst =
      ((isInitialAdamekAlgebra T₁.fst).to
        ⟨(adamekAlgebra T₂.fst).a,
          α.fst.app (adamekAlgebra T₂.fst).a ≫ (adamekAlgebra T₂.fst).str⟩).f := by
  rw [muAlignedMap_def, muAlignedFold_fst]
  have hw' : (α.toNatTrans.app T₂.muAligned).fst =
      eqToHom (T₁.fst_eq T₂.muAligned) ≫ α.fst.app T₂.muAligned.fst ≫
        eqToHom (T₂.fst_eq T₂.muAligned).symm := by
    simpa only [Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_obj,
      RelTransformer.fstFunctor_obj, RelTransformer.fstFunctor_map, NatTrans.comp_app,
      eqToHom_app] using NatTrans.congr_app α.whisker_fst T₂.muAligned
  have hfst : eqToHom (T₁.fst_eq T₂.muAligned).symm ≫
      ((α.toNatTrans.app T₂.muAligned).fst ≫ T₂.muAlignedIn.fst) =
      α.fst.app (adamekAlgebra T₂.fst).a ≫ (adamekAlgebra T₂.fst).str :=
    (congrArg (eqToHom (T₁.fst_eq T₂.muAligned).symm ≫ ·)
      (congrArg₂ (· ≫ ·) hw' (muAlignedIn_fst T₂))).trans
      (eqToHom_symm_comp_sandwich (T₁.fst_eq T₂.muAligned) (α.fst.app T₂.muAligned.fst)
        (T₂.fst_eq T₂.muAligned) (adamekAlgebra T₂.fst).str)
  have halg : ∀ {s₁ s₂ : T₁.fst.obj (adamekAlgebra T₂.fst).a ⟶ (adamekAlgebra T₂.fst).a},
      s₁ = s₂ →
      ((isInitialAdamekAlgebra T₁.fst).to ⟨(adamekAlgebra T₂.fst).a, s₁⟩).f =
        ((isInitialAdamekAlgebra T₁.fst).to ⟨(adamekAlgebra T₂.fst).a, s₂⟩).f := by
    intro _ _ hs; rw [hs]
  exact halg hfst

/-- Right component of `muAlignedMap α` as the induced morphism between initial Adámek algebras. -/
theorem muAlignedMap_snd {T₁ T₂ : OmegaCocontHigherOrderRelTransformer.{u} k}
    (α : T₁.toHigherOrderRelTransformer ⟶ T₂.toHigherOrderRelTransformer) :
    (muAlignedMap α).snd =
      ((isInitialAdamekAlgebra T₁.snd).to
        ⟨(adamekAlgebra T₂.snd).a,
          α.snd.app (adamekAlgebra T₂.snd).a ≫ (adamekAlgebra T₂.snd).str⟩).f := by
  rw [muAlignedMap_def, muAlignedFold_snd]
  have hw' : (α.toNatTrans.app T₂.muAligned).snd =
      eqToHom (T₁.snd_eq T₂.muAligned) ≫ α.snd.app T₂.muAligned.snd ≫
        eqToHom (T₂.snd_eq T₂.muAligned).symm := by
    simpa only [Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_obj,
      RelTransformer.sndFunctor_obj, RelTransformer.sndFunctor_map, NatTrans.comp_app,
      eqToHom_app] using NatTrans.congr_app α.whisker_snd T₂.muAligned
  have hsnd : eqToHom (T₁.snd_eq T₂.muAligned).symm ≫
      ((α.toNatTrans.app T₂.muAligned).snd ≫ T₂.muAlignedIn.snd) =
      α.snd.app (adamekAlgebra T₂.snd).a ≫ (adamekAlgebra T₂.snd).str :=
    (congrArg (eqToHom (T₁.snd_eq T₂.muAligned).symm ≫ ·)
      (congrArg₂ (· ≫ ·) hw' (muAlignedIn_snd T₂))).trans
      (eqToHom_symm_comp_sandwich (T₁.snd_eq T₂.muAligned) (α.snd.app T₂.muAligned.snd)
        (T₂.snd_eq T₂.muAligned) (adamekAlgebra T₂.snd).str)
  have halg : ∀ {s₁ s₂ : T₁.snd.obj (adamekAlgebra T₂.snd).a ⟶ (adamekAlgebra T₂.snd).a},
      s₁ = s₂ →
      ((isInitialAdamekAlgebra T₁.snd).to ⟨(adamekAlgebra T₂.snd).a, s₁⟩).f =
        ((isInitialAdamekAlgebra T₁.snd).to ⟨(adamekAlgebra T₂.snd).a, s₂⟩).f := by
    intro _ _ hs; rw [hs]
  exact halg hsnd

/-- Positive non-degeneracy witness: the aligned fixpoint of the identity higher-order relation
transformer has left component `(OmegaCocontHigherOrderRelTransformer.id k).muAligned.fst` equal to
`(adamekAlgebra (𝟭 _)).a` and admits a fixpoint isomorphism. -/
theorem muAligned_id_fst (k : ℕ) :
    (OmegaCocontHigherOrderRelTransformer.id.{u} k).muAligned.fst =
      (adamekAlgebra (𝟭 (OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)))).a ∧
      Nonempty ((id.{u} k).obj (id.{u} k).muAligned ≅ (id.{u} k).muAligned) :=
  ⟨rfl, ⟨(id.{u} k).muAlignedIso⟩⟩

end OmegaCocontHigherOrderRelTransformer

end CategoryTheory
