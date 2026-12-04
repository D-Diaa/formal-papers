module

public import Mathlib.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Bi-Heyting Sieves, Subfunctors, and Pullback Frame Homomorphisms

This module develops the intuitionistic and co-intuitionistic lattice structure on sieves and
subfunctors:

- **Bi-Heyting (`CompleteDistribLattice`) structure on `Sieve X` and `Subfunctor F`**:
  explicit Heyting implication `Sieve.himp` (`(S ⇨ T) f ↔ ∀ g, S (g ≫ f) → T (g ≫ f)`) and
  co-Heyting difference `Sieve.sdiff'` (`Sieve.generate (fun _ f ↦ T f ∧ ¬ S f)`) extend the
  canonical `CompleteLattice (Sieve X)` without lattice diamonds. Pullback along `u : W ⟶ X`
  commutes with `⇨` and `ᶜ` (`Sieve.pullback_himp`, `Sieve.pullback_compl`) and assembles into a
  frame homomorphism `Sieve.pullbackFrameHom u : FrameHom (Sieve X) (Sieve W)`. Parallel explicit
  operations equip `Subfunctor F` with a diamond-free `CompleteDistribLattice` structure for any
  `F : C ⥤ Type w`, and `Sieve.orderIsoSubfunctorYoneda X : Sieve X ≃o Subfunctor (yoneda.obj X)`
  intertwines all lattice, Heyting, and co-Heyting operations.
- **Intuitionistic and co-Heyting separation witnesses on `Fin 2`**:
  explicit witnesses on `Sieve (1 : Fin 2)` prove that excluded middle fails (`S ⊔ Sᶜ < ⊤`) and
  that co-Heyting difference does not commute with pullback
  (`(T \ S).pullback u ≠ T.pullback u \ S.pullback u`).

## Main declarations

- `CategoryTheory.Sieve.himp`, `CategoryTheory.Sieve.sdiff'`,
  `CategoryTheory.Sieve.instCompleteDistribLattice`,
  `CategoryTheory.Sieve.mem_himp_iff_pullback_le`,
  `CategoryTheory.Sieve.mem_compl_iff_pullback_eq_bot`,
  `CategoryTheory.Sieve.compl_eq_bot_iff`,
  `CategoryTheory.Sieve.sdiff_eq_generate`,
  `CategoryTheory.Sieve.pullback_himp`, `CategoryTheory.Sieve.pullback_compl`,
  `CategoryTheory.Sieve.pullbackFrameHom`: bi-Heyting structure and pullback frame homomorphisms on
  `Sieve X`.
- `CategoryTheory.Subfunctor.himp`, `CategoryTheory.Subfunctor.sdiff'`,
  `CategoryTheory.Subfunctor.instCompleteDistribLattice`,
  `CategoryTheory.Sieve.orderIsoSubfunctorYoneda`: bi-Heyting structure on `Subfunctor F` and
  canonical isomorphism `Sieve X ≃o Subfunctor (yoneda.obj X)`.
- `CategoryTheory.Sieve.finTwoBotArrowSieve`,
  `CategoryTheory.Sieve.exists_sieve_sup_compl_lt_top`,
  `CategoryTheory.Sieve.exists_sieve_pullback_sdiff_ne`: intuitionistic and co-Heyting separation
  witnesses on `Fin 2`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Category Opposite

/-! ### 1. Bi-Heyting structure on `Sieve X` and `Subfunctor F` -/

namespace Sieve

section Biheyting

variable {C : Type u} [Category.{v} C] {W X Y Z : C}

/-- Explicit Heyting implication of two sieves on `X`: an arrow `f : Y ⟶ X` belongs to `S.himp T`
iff for every precomposition `g : Z ⟶ Y`, `S (g ≫ f)` implies `T (g ≫ f)`. -/
def himp (S T : Sieve X) : Sieve X where
  arrows Y f := ∀ ⦃Z : C⦄ (g : Z ⟶ Y), S (g ≫ f) → T (g ≫ f)
  downward_closed hf h _ g hS := by
    simpa only [Category.assoc] using hf (g ≫ h) (by simpa only [Category.assoc] using hS)

/-- Definitional expansion of `Sieve.himp`. -/
theorem himp_def (S T : Sieve X) :
    (S.himp T).arrows = fun Y f ↦ ∀ ⦃Z : C⦄ (g : Z ⟶ Y), S (g ≫ f) → T (g ≫ f) := rfl

/-- Evaluation of `S.himp T` on a morphism `f : Y ⟶ X`. -/
@[grind =]
theorem himp_apply (S T : Sieve X) (f : Y ⟶ X) :
    S.himp T f ↔ ∀ ⦃Z : C⦄ (g : Z ⟶ Y), S (g ≫ f) → T (g ≫ f) := Iff.rfl

/-- Membership of `f : Y ⟶ X` in `S.himp T` is equivalent to `S.pullback f ≤ T.pullback f`. -/
theorem himp_apply_iff_pullback_le (S T : Sieve X) (f : Y ⟶ X) :
    S.himp T f ↔ S.pullback f ≤ T.pullback f := Iff.rfl

/-- Explicit co-Heyting difference of two sieves on `X`, generated as a sieve by the arrows in `T`
that do not belong to `S`. -/
def sdiff' (T S : Sieve X) : Sieve X := Sieve.generate (fun _ f ↦ T f ∧ ¬ S f)

/-- Definitional expansion of `Sieve.sdiff'`. -/
theorem sdiff'_def (T S : Sieve X) : T.sdiff' S = Sieve.generate (fun _ f ↦ T f ∧ ¬ S f) := rfl

/-- Sieves on `X` form a complete bi-Heyting algebra (`CompleteDistribLattice`), extending the
canonical `CompleteLattice (Sieve X)` with explicit Heyting implication `Sieve.himp` and co-Heyting
difference `Sieve.sdiff'`. -/
instance instCompleteDistribLattice : CompleteDistribLattice (Sieve X) where
  __ := (inferInstance : CompleteLattice (Sieve X))
  himp := Sieve.himp
  compl S := S.himp ⊥
  le_himp_iff R S T :=
    ⟨fun h _ f ⟨hR, hS⟩ ↦ by simpa using h f hR (𝟙 _) (by simpa using hS),
      fun h _ f hR _ g hS ↦ h (g ≫ f) ⟨R.downward_closed hR g, hS⟩⟩
  himp_bot _ := rfl
  sdiff := Sieve.sdiff'
  hnot S := Sieve.sdiff' ⊤ S
  sdiff_le_iff T S R := by
    rw [sdiff'_def, Sieve.generate_le_iff]
    exact ⟨fun h Y f hT ↦ (Classical.em (S f)).imp_right fun hS ↦ h Y f ⟨hT, hS⟩,
      fun h Y f ⟨hT, hS⟩ ↦ (h f hT).resolve_left hS⟩
  top_sdiff _ := rfl

/-- The Heyting implication `S ⇨ T` on `Sieve X` is definitionally `S.himp T`. -/
theorem himp_eq (S T : Sieve X) : S ⇨ T = S.himp T := rfl

/-- Membership characterization for the Heyting implication `S ⇨ T` of sieves. -/
@[grind =]
theorem mem_himp_iff {S T : Sieve X} (f : Y ⟶ X) :
    (S ⇨ T) f ↔ ∀ ⦃Z : C⦄ (g : Z ⟶ Y), S (g ≫ f) → T (g ≫ f) := Iff.rfl

/-- An arrow `f : Y ⟶ X` belongs to `S ⇨ T` iff `S.pullback f ≤ T.pullback f`. -/
theorem mem_himp_iff_pullback_le {S T : Sieve X} (f : Y ⟶ X) :
    (S ⇨ T) f ↔ S.pullback f ≤ T.pullback f := Iff.rfl

/-- Membership characterization for the Heyting pseudocomplement `Sᶜ` of a sieve. -/
@[grind =]
theorem mem_compl_iff {S : Sieve X} (f : Y ⟶ X) :
    Sᶜ f ↔ ∀ ⦃Z : C⦄ (g : Z ⟶ Y), ¬ S (g ≫ f) := Iff.rfl

/-- An arrow `f : Y ⟶ X` belongs to `Sᶜ` iff `S.pullback f = ⊥`. -/
theorem mem_compl_iff_pullback_eq_bot {S : Sieve X} (f : Y ⟶ X) :
    Sᶜ f ↔ S.pullback f = ⊥ := by
  rw [← himp_bot, mem_himp_iff_pullback_le, pullback_bot, le_bot_iff]

/-- The Heyting pseudocomplement `Sᶜ` vanishes if and only if every arrow to `X` can be further
refined into `S`, i.e., `S` is dense on `X`. -/
theorem compl_eq_bot_iff {S : Sieve X} :
    Sᶜ = ⊥ ↔ ∀ ⦃Y : C⦄ (f : Y ⟶ X), ∃ (Z : C) (g : Z ⟶ Y), S (g ≫ f) := by
  simp only [Sieve.ext_iff, mem_compl_iff, bot_apply, iff_false]; push Not; rfl

/-- The co-Heyting difference `T \ S` of two sieves is generated by arrows in `T` not in `S`. -/
theorem sdiff_eq_generate (T S : Sieve X) :
    T \ S = Sieve.generate (fun _ f ↦ T f ∧ ¬ S f) := rfl

/-- The co-Heyting negation `￢S` of a sieve is the sieve generated by arrows not in `S`. -/
theorem hnot_eq_generate (S : Sieve X) : ￢S = Sieve.generate (fun _ f ↦ ¬ S f) := by
  ext Y f; simp [← top_sdiff', sdiff_eq_generate, top_apply]

/-- Membership characterization for the co-Heyting difference `T \ S` of sieves. -/
@[grind =]
theorem mem_sdiff_iff {T S : Sieve X} (f : Y ⟶ X) :
    (T \ S) f ↔ ∃ (Z : C) (h : Y ⟶ Z) (g : Z ⟶ X), (T g ∧ ¬ S g) ∧ h ≫ g = f := Iff.rfl

/-- Membership characterization for the co-Heyting negation `￢S` of a sieve. -/
@[grind =]
theorem mem_hnot_iff {S : Sieve X} (f : Y ⟶ X) :
    (￢S) f ↔ ∃ (Z : C) (h : Y ⟶ Z) (g : Z ⟶ X), ¬ S g ∧ h ≫ g = f := by simp [hnot_eq_generate]

/-! #### Pullback compatibility and `FrameHom` -/

/-- Pulling back sieves along `u : W ⟶ X` commutes with binary joins `⊔`. -/
@[simp] theorem pullback_sup (u : W ⟶ X) (S T : Sieve X) :
    (S ⊔ T).pullback u = S.pullback u ⊔ T.pullback u := Sieve.ext fun _ _ ↦ Iff.rfl

/-- Pulling back sieves along `u : W ⟶ X` commutes with arbitrary suprema `sSup`. -/
@[simp] theorem pullback_sSup (u : W ⟶ X) (𝒮 : Set (Sieve X)) :
    (sSup 𝒮).pullback u = sSup (Sieve.pullback u '' 𝒮) := by ext; simp

/-- Pulling back sieves along `u : W ⟶ X` commutes with arbitrary infima `sInf`. -/
@[simp] theorem pullback_sInf (u : W ⟶ X) (𝒮 : Set (Sieve X)) :
    (sInf 𝒮).pullback u = sInf (Sieve.pullback u '' 𝒮) := by ext; simp

/-- Pulling back sieves along `u : W ⟶ X` commutes with indexed suprema `iSup`. -/
@[simp] theorem pullback_iSup {ι : Sort*} (u : W ⟶ X) (S : ι → Sieve X) :
    (⨆ i, S i).pullback u = ⨆ i, (S i).pullback u := by ext; simp [iSup]

/-- Pulling back sieves along `u : W ⟶ X` commutes with indexed infima `iInf`. -/
@[simp] theorem pullback_iInf {ι : Sort*} (u : W ⟶ X) (S : ι → Sieve X) :
    (⨅ i, S i).pullback u = ⨅ i, (S i).pullback u := by ext; simp [iInf]

/-- Pulling back sieves along `u : W ⟶ X` commutes with Heyting implication `⇨`. -/
@[simp] theorem pullback_himp (u : W ⟶ X) (S T : Sieve X) :
    (S ⇨ T).pullback u = S.pullback u ⇨ T.pullback u := by ext; simp [mem_himp_iff, Category.assoc]

/-- Pulling back sieves along `u : W ⟶ X` commutes with Heyting pseudocomplementation `ᶜ`. -/
@[simp] theorem pullback_compl (u : W ⟶ X) (S : Sieve X) :
    Sᶜ.pullback u = (S.pullback u)ᶜ := by
  rw [← himp_bot, ← himp_bot, pullback_himp, pullback_bot]

/-- Pullback of sieves along `u : W ⟶ X` packaged as `FrameHom (Sieve X) (Sieve W)`. -/
def pullbackFrameHom (u : W ⟶ X) : FrameHom (Sieve X) (Sieve W) where
  toFun := Sieve.pullback u
  map_inf' S T := Sieve.pullback_inter S T
  map_top' := Sieve.pullback_top
  map_sSup' := Sieve.pullback_sSup u

/-- Definitional expansion of `Sieve.pullbackFrameHom`. -/
theorem pullbackFrameHom_def (u : W ⟶ X) :
    pullbackFrameHom u =
      ⟨⟨⟨Sieve.pullback u, fun S T ↦ Sieve.pullback_inter S T⟩, Sieve.pullback_top⟩,
        Sieve.pullback_sSup u⟩ := rfl

/-- Evaluation of `Sieve.pullbackFrameHom u` on a sieve `S : Sieve X`. -/
@[simp, grind =] theorem pullbackFrameHom_apply (u : W ⟶ X) (S : Sieve X) :
    pullbackFrameHom u S = S.pullback u := rfl

/-- `Sieve.pullbackFrameHom (𝟙 X)` is the identity frame homomorphism on `Sieve X`. -/
@[simp] theorem pullbackFrameHom_id (X : C) :
    pullbackFrameHom (𝟙 X) = FrameHom.id (Sieve X) := FrameHom.ext fun _ ↦ Sieve.pullback_id

/-- Functoriality of `Sieve.pullbackFrameHom` with respect to morphism composition. -/
theorem pullbackFrameHom_comp {V : C} (v : V ⟶ W) (u : W ⟶ X) :
    pullbackFrameHom (v ≫ u) = (pullbackFrameHom v).comp (pullbackFrameHom u) :=
  FrameHom.ext fun S ↦ Sieve.pullback_comp S

end Biheyting

end Sieve

namespace Subfunctor

section Biheyting

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w}

/-- Explicit Heyting implication on `Subfunctor F`: a section `x ∈ F.obj U` lies in
`(G₁.himp G₂).obj U` if and only if for every morphism `i : U ⟶ V`, `F.map i x ∈ G₁.obj V`
implies `F.map i x ∈ G₂.obj V`. -/
def himp (G₁ G₂ : Subfunctor F) : Subfunctor F where
  obj U := { x : F.obj U | ∀ ⦃V : C⦄ (i : U ⟶ V), F.map i x ∈ G₁.obj V → F.map i x ∈ G₂.obj V }
  map := fun f x hx _ i h₁ ↦ by
    have hcomp : F.map (f ≫ i) x = F.map i (F.map f x) := by simp
    rw [← hcomp] at h₁ ⊢; exact hx (f ≫ i) h₁

/-- Definitional expansion of `(G₁.himp G₂).obj U`. -/
theorem himp_def (G₁ G₂ : Subfunctor F) (U : C) :
    (G₁.himp G₂).obj U =
      { x : F.obj U | ∀ ⦃V : C⦄ (i : U ⟶ V), F.map i x ∈ G₁.obj V → F.map i x ∈ G₂.obj V } := rfl

/-- Membership characterization for `(G₁.himp G₂).obj U`. -/
@[grind =] theorem mem_himp_obj {G₁ G₂ : Subfunctor F} {U : C} {x : F.obj U} :
    x ∈ (G₁.himp G₂).obj U ↔
      ∀ ⦃V : C⦄ (i : U ⟶ V), F.map i x ∈ G₁.obj V → F.map i x ∈ G₂.obj V := Iff.rfl

/-- Explicit co-Heyting difference on `Subfunctor F`, generated by sections in `G₁` not in `G₂`. -/
def sdiff' (G₁ G₂ : Subfunctor F) : Subfunctor F where
  obj V := { y : F.obj V |
    ∃ (U : C) (i : U ⟶ V) (x : F.obj U), (x ∈ G₁.obj U ∧ x ∉ G₂.obj U) ∧ F.map i x = y }
  map := fun f _ ⟨U, i, x, hx, hmap⟩ ↦ ⟨U, i ≫ f, x, hx, by simp [hmap]⟩

/-- Definitional expansion of `(G₁.sdiff' G₂).obj V`. -/
theorem sdiff'_def (G₁ G₂ : Subfunctor F) (V : C) :
    (G₁.sdiff' G₂).obj V = { y : F.obj V |
      ∃ (U : C) (i : U ⟶ V) (x : F.obj U), (x ∈ G₁.obj U ∧ x ∉ G₂.obj U) ∧ F.map i x = y } := rfl

/-- Subfunctors of any functor `F : C ⥤ Type w` form a complete bi-Heyting algebra
(`CompleteDistribLattice`), extending `CompleteLattice (Subfunctor F)` without lattice diamonds. -/
instance instCompleteDistribLattice : CompleteDistribLattice (Subfunctor F) where
  __ := (inferInstance : CompleteLattice (Subfunctor F))
  himp := Subfunctor.himp
  compl G := G.himp ⊥
  le_himp_iff H G₁ G₂ :=
    ⟨fun h U x ⟨hxH, hx₁⟩ ↦ by simpa using h U hxH (𝟙 U) (by simpa using hx₁),
      fun h U x hxH V i hx₁ ↦ h V ⟨H.map i hxH, hx₁⟩⟩
  himp_bot _ := rfl
  sdiff := Subfunctor.sdiff'
  hnot G := Subfunctor.sdiff' ⊤ G
  sdiff_le_iff G₁ G₂ H :=
    ⟨fun h U x hx₁ ↦ (Classical.em (x ∈ G₂.obj U)).imp_right fun hx₂ ↦
      h U ⟨U, 𝟙 U, x, ⟨hx₁, hx₂⟩, by simp⟩,
     fun h V _ ⟨U, i, x, ⟨hx₁, hx₂⟩, hmap⟩ ↦
      (h U hx₁).elim (fun hx₂' ↦ absurd hx₂' hx₂) (fun hxH ↦ hmap ▸ H.map i hxH)⟩
  top_sdiff _ := rfl

/-- Membership characterization for the Heyting implication `(G₁ ⇨ G₂).obj U` of subfunctors. -/
@[grind =] theorem mem_himp_iff {G₁ G₂ : Subfunctor F} {U : C} {x : F.obj U} :
    x ∈ (G₁ ⇨ G₂).obj U ↔
      ∀ ⦃V : C⦄ (i : U ⟶ V), F.map i x ∈ G₁.obj V → F.map i x ∈ G₂.obj V := Iff.rfl

/-- Membership characterization for the Heyting pseudocomplement `Gᶜ.obj U` of a subfunctor. -/
@[grind =] theorem mem_compl_iff {G : Subfunctor F} {U : C} {x : F.obj U} :
    x ∈ Gᶜ.obj U ↔ ∀ ⦃V : C⦄ (i : U ⟶ V), F.map i x ∉ G.obj V := Iff.rfl

/-- Membership characterization for the co-Heyting difference `(G₁ \ G₂).obj V` of subfunctors. -/
@[grind =] theorem mem_sdiff_iff {G₁ G₂ : Subfunctor F} {V : C} {y : F.obj V} :
    y ∈ (G₁ \ G₂).obj V ↔
      ∃ (U : C) (i : U ⟶ V) (x : F.obj U), (x ∈ G₁.obj U ∧ x ∉ G₂.obj U) ∧ F.map i x = y := Iff.rfl

/-- Membership characterization for the co-Heyting negation `(￢G).obj V` of a subfunctor. -/
@[grind =] theorem mem_hnot_iff {G : Subfunctor F} {V : C} {y : F.obj V} :
    y ∈ (￢G).obj V ↔ ∃ (U : C) (i : U ⟶ V) (x : F.obj U), x ∉ G.obj U ∧ F.map i x = y := by
  simp [← top_sdiff', mem_sdiff_iff]

end Biheyting

end Subfunctor

namespace Sieve

section YonedaSubfunctor

variable {C : Type u} [Category.{v} C]

/-- Canonical order isomorphism identifying sieves on `X` with subfunctors of the representable
presheaf `yoneda.obj X`. -/
def orderIsoSubfunctorYoneda (X : C) : Sieve X ≃o Subfunctor (yoneda.obj X) where
  toFun S :=
    { obj Y := { f : Y.unop ⟶ X | S f }
      map := fun i _ hf ↦ S.downward_closed hf i.unop }
  invFun G :=
    { arrows Y f := f ∈ G.obj (op Y)
      downward_closed := fun hf g ↦ G.map g.op hf }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h _ _ hf ↦ h _ hf, fun h _ _ hf ↦ h _ hf⟩

/-- Objectwise set underlying `Sieve.orderIsoSubfunctorYoneda X S`. -/
theorem orderIsoSubfunctorYoneda_apply_obj {X : C} (S : Sieve X) (Y : Cᵒᵖ) :
    (orderIsoSubfunctorYoneda X S).obj Y = { f : Y.unop ⟶ X | S f } := rfl

/-- Membership in `(Sieve.orderIsoSubfunctorYoneda X S).obj Y` coincides with membership in `S`. -/
@[simp, grind =]
theorem mem_orderIsoSubfunctorYoneda_apply {X : C} (S : Sieve X) {Y : Cᵒᵖ} (f : Y.unop ⟶ X) :
    f ∈ (orderIsoSubfunctorYoneda X S).obj Y ↔ S f := Iff.rfl

/-- Evaluation of the inverse `(Sieve.orderIsoSubfunctorYoneda X).symm G` on a morphism `f`. -/
@[simp, grind =]
theorem orderIsoSubfunctorYoneda_symm_apply {X : C} (G : Subfunctor (yoneda.obj X)) {Y : C}
    (f : Y ⟶ X) : (orderIsoSubfunctorYoneda X).symm G f ↔ f ∈ G.obj (op Y) := Iff.rfl

/-- `Sieve.orderIsoSubfunctorYoneda` preserves `⊤`. -/
theorem orderIsoSubfunctorYoneda_top (X : C) :
    orderIsoSubfunctorYoneda X ⊤ = ⊤ := map_top (orderIsoSubfunctorYoneda X)

/-- `Sieve.orderIsoSubfunctorYoneda` preserves `⊥`. -/
theorem orderIsoSubfunctorYoneda_bot (X : C) :
    orderIsoSubfunctorYoneda X ⊥ = ⊥ := map_bot (orderIsoSubfunctorYoneda X)

/-- `Sieve.orderIsoSubfunctorYoneda` preserves binary meets `⊓`. -/
theorem orderIsoSubfunctorYoneda_inf {X : C} (S T : Sieve X) :
    orderIsoSubfunctorYoneda X (S ⊓ T) =
      orderIsoSubfunctorYoneda X S ⊓ orderIsoSubfunctorYoneda X T :=
  map_inf (orderIsoSubfunctorYoneda X) S T

/-- `Sieve.orderIsoSubfunctorYoneda` preserves binary joins `⊔`. -/
theorem orderIsoSubfunctorYoneda_sup {X : C} (S T : Sieve X) :
    orderIsoSubfunctorYoneda X (S ⊔ T) =
      orderIsoSubfunctorYoneda X S ⊔ orderIsoSubfunctorYoneda X T :=
  map_sup (orderIsoSubfunctorYoneda X) S T

/-- `Sieve.orderIsoSubfunctorYoneda` preserves Heyting implication `⇨`. -/
theorem orderIsoSubfunctorYoneda_himp {X : C} (S T : Sieve X) :
    orderIsoSubfunctorYoneda X (S ⇨ T) =
      orderIsoSubfunctorYoneda X S ⇨ orderIsoSubfunctorYoneda X T :=
  eq_of_forall_le_iff fun _ ↦ by
    rw [← (orderIsoSubfunctorYoneda X).symm_apply_le, le_himp_iff, le_himp_iff,
      ← (orderIsoSubfunctorYoneda X).symm_apply_le, map_inf, OrderIso.symm_apply_apply]

/-- `Sieve.orderIsoSubfunctorYoneda` preserves Heyting pseudocomplementation `ᶜ`. -/
theorem orderIsoSubfunctorYoneda_compl {X : C} (S : Sieve X) :
    orderIsoSubfunctorYoneda X Sᶜ = (orderIsoSubfunctorYoneda X S)ᶜ := by
  rw [← himp_bot, ← himp_bot, orderIsoSubfunctorYoneda_himp, map_bot]

/-- `Sieve.orderIsoSubfunctorYoneda` preserves co-Heyting difference `\`. -/
theorem orderIsoSubfunctorYoneda_sdiff {X : C} (T S : Sieve X) :
    orderIsoSubfunctorYoneda X (T \ S) =
      orderIsoSubfunctorYoneda X T \ orderIsoSubfunctorYoneda X S :=
  eq_of_forall_ge_iff fun _ ↦ by
    rw [← (orderIsoSubfunctorYoneda X).le_symm_apply, sdiff_le_iff, sdiff_le_iff,
      ← (orderIsoSubfunctorYoneda X).le_symm_apply, map_sup, OrderIso.symm_apply_apply]

/-- `Sieve.orderIsoSubfunctorYoneda` preserves co-Heyting negation `￢`. -/
theorem orderIsoSubfunctorYoneda_hnot {X : C} (S : Sieve X) :
    orderIsoSubfunctorYoneda X (￢S) = ￢orderIsoSubfunctorYoneda X S := by
  rw [← top_sdiff', ← top_sdiff', orderIsoSubfunctorYoneda_sdiff, map_top]

end YonedaSubfunctor

section FinTwoWitnesses

/-- The intermediate sieve on `(1 : Fin 2)` consisting exclusively of the non-identity arrow
`0 ⟶ 1`. -/
def finTwoBotArrowSieve : Sieve (1 : Fin 2) where
  arrows Y _ := Y = 0
  downward_closed hY g := nonpos_iff_eq_zero.mp (hY ▸ leOfHom g)

/-- Evaluation of `finTwoBotArrowSieve` on any morphism into `(1 : Fin 2)`. -/
@[simp] theorem finTwoBotArrowSieve_apply {Y : Fin 2} (f : Y ⟶ (1 : Fin 2)) :
    finTwoBotArrowSieve f ↔ Y = 0 := Iff.rfl

/-- The pseudocomplement of `finTwoBotArrowSieve` in `Sieve (1 : Fin 2)` is `⊥`. -/
@[simp] theorem finTwoBotArrowSieve_compl : finTwoBotArrowSieveᶜ = (⊥ : Sieve (1 : Fin 2)) :=
  compl_eq_bot_iff.2 fun Y _ ↦ ⟨0, homOfLE (Fin.zero_le Y), rfl⟩

/-- Intuitionistic separation witness: `finTwoBotArrowSieve` violates the law of excluded middle
`S ⊔ Sᶜ = ⊤` inside `Sieve (1 : Fin 2)`. -/
theorem finTwoBotArrowSieve_sup_compl_lt_top :
    finTwoBotArrowSieve ⊔ finTwoBotArrowSieveᶜ < (⊤ : Sieve (1 : Fin 2)) := by
  rw [finTwoBotArrowSieve_compl, sup_bot_eq, lt_top_iff_ne_top]
  intro h
  have hid : finTwoBotArrowSieve (𝟙 (1 : Fin 2)) := by rw [h]; trivial
  exact (by decide : (1 : Fin 2) ≠ 0) ((finTwoBotArrowSieve_apply (𝟙 (1 : Fin 2))).1 hid)

/-- Non-Boolean Heyting algebra witness on the `[Nontrivial]` carrier `Sieve (1 : Fin 2)`: there
exists a sieve `S` with `S ⊔ Sᶜ < ⊤`. -/
theorem exists_sieve_sup_compl_lt_top : ∃ S : Sieve (1 : Fin 2), S ⊔ Sᶜ < ⊤ :=
  ⟨finTwoBotArrowSieve, finTwoBotArrowSieve_sup_compl_lt_top⟩

/-- Co-Heyting separation witness: pulling back `(⊤ \ finTwoBotArrowSieve)` along `0 ⟶ 1` in
`Fin 2` yields `⊤`, whereas `⊤.pullback u \ finTwoBotArrowSieve.pullback u = ⊥`. -/
theorem finTwoBotArrowSieve_pullback_sdiff_ne :
    ((⊤ : Sieve (1 : Fin 2)) \ finTwoBotArrowSieve).pullback
        (homOfLE (Fin.zero_le (1 : Fin 2))) ≠
      (⊤ : Sieve (1 : Fin 2)).pullback (homOfLE (Fin.zero_le (1 : Fin 2))) \
        finTwoBotArrowSieve.pullback (homOfLE (Fin.zero_le (1 : Fin 2))) := by
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le 1)
  have hsdiff_top : (⊤ : Sieve (1 : Fin 2)) \ finTwoBotArrowSieve = ⊤ :=
    (id_mem_iff_eq_top (S := ⊤ \ finTwoBotArrowSieve)).1
      (mem_sdiff_iff (𝟙 1) |>.2 ⟨1, 𝟙 1, 𝟙 1, ⟨trivial, by simp⟩, Category.id_comp _⟩)
  rw [hsdiff_top, pullback_top, pullback_eq_top_of_mem finTwoBotArrowSieve (f := u) (by simp),
    sdiff_self]
  exact top_ne_bot

/-- Co-Heyting difference does not commute with sieve pullback in general. -/
theorem exists_sieve_pullback_sdiff_ne :
    ∃ (u : (0 : Fin 2) ⟶ 1) (T S : Sieve (1 : Fin 2)),
      (T \ S).pullback u ≠ T.pullback u \ S.pullback u :=
  ⟨homOfLE (Fin.zero_le 1), ⊤, finTwoBotArrowSieve, finTwoBotArrowSieve_pullback_sdiff_ne⟩

end FinTwoWitnesses

end Sieve

end CategoryTheory
