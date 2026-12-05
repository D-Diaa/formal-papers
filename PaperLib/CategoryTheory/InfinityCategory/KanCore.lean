module

public import PaperLib.CategoryTheory.InfinityCategory.EssentialImage
public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic
public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Coslice
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn
public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
import TauCeti.CategoryTheory.Codiscrete

/-!
# Joyal's Groupoid Criterion, Kan Cores, Mapping Spaces, and Conservative Maps

Joyal's groupoid criterion, maximal Kan cores and the coreflective adjunction `KanSSet ⥤ QCat`,
Kan right/left mapping spaces and fibration fibers, and conservative maps of simplicial sets.

## Main declarations

* `SSet.kanComplex_of_isEquivalence_edges`, `SSet.kanComplex_tfae`: Joyal's groupoid criterion.
* `SSet.core.isEquivalence_edge`, `SSet.core.kanComplex`, `SSet.core.isGreatest_kanComplex`,
  `SSet.CatInftyΔ.kanComplex_sHom`, `SSet.catInfty.quasicategory`, `SSet.KanSSet`,
  `SSet.KanSSet.toQCat`, `SSet.core.map`, `SSet.QCat.coreFunctor`,
  `SSet.KanSSet.toQCatCoreAdjunction`, `SSet.KanSSet.instCoreflectiveToQCat`: maximal Kan core,
  `catInfty`, and coreflective groupoid adjunction.
* `SSet.rightMappingSpace.kanComplex`, `SSet.leftMappingSpace`, `SSet.leftMappingSpace.obj₀Equiv`,
  `SSet.leftMappingSpace.map`, `SSet.leftMappingSpace.kanComplex`,
  `SSet.rightMappingSpace.π₀EquivHomotopyCategory`, `SSet.leftFibration_tfae_of_isTerminal`,
  `SSet.fiber.kanComplex_of_leftFibration`, `SSet.fiber.kanComplex_of_rightFibration`: Kan mapping
  spaces, `π₀` bijection, full/faithful `ho(f)`, and Kan fibers of left and right fibrations.
* `SSet.IsConservative`, `SSet.isConservative_iff_core_eq_preimage`,
  `SSet.isConservative_iff_reflectsIsomorphisms_mapHomotopyCategory`,
  `CategoryTheory.nerve.isConservative_nerveMap_iff`, `SSet.categoricalFibration_of_leftFibration`,
  `SSet.categoricalFibration_of_rightFibration`: conservative maps and `[Nontrivial]` witnesses.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed

open scoped SSet.modelCategoryQuillen

universe u v

namespace SSet

/-! ### Joyal's groupoid criterion for Kan complexes -/

section JoyalGroupoidCriterion

private lemma homMk_surjective_of_quasicategory {X : SSet.{u}} [Quasicategory X]
    {x₀ x₁ : X _⦋0⦌} (g : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₁) :
    ∃ e : X.Edge x₀ x₁, HomotopyCategory.homMk e = g := by
  let X₂ := (truncation 2).obj X
  let G := Truncated.HomotopyCategory.toHomotopyCategory₂ X₂
  have hfaith : G.Faithful := by
    have hinv := (Truncated.HomotopyCategory₂.equivalence X₂).fullyFaithfulInverse.faithful
    rwa [Truncated.HomotopyCategory₂.equivalence_inverse] at hinv
  obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₀).symm ≫
      G.map g ≫ eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₁))
  refine ⟨Edge.ofTruncated e, hfaith.map_injective ?_⟩
  change G.map (Truncated.HomotopyCategory.homMk e) = G.map g
  rw [Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk, he]; simp [G, X₂]

/-- **Joyal's Groupoid Criterion** (`1`-simplex form): a quasicategory whose `1`-simplices are all
equivalences is a Kan complex. -/
theorem kanComplex_of_isEquivalence_mk' {X : SSet.{u}} [Quasicategory X]
    (h : ∀ s : X _⦋1⦌, (Edge.mk' s).IsEquivalence) : KanComplex X := by
  rw [KanComplex.iff]; intro n i f hf
  have of_simplex (x : X _⦋n + 1⦌) (hx : ∀ j hj, X.δ j x = yonedaEquiv (f j hj)) :
      ∃ φ : Δ[n + 1] ⟶ X, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj :=
    ⟨yonedaEquiv.symm x, fun j hj ↦ by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, hx, Equiv.symm_apply_apply]⟩
  obtain _ | m := n
  · fin_cases i
    · refine of_simplex (X.σ 0 (yonedaEquiv (f 1 (by decide)))) fun j hj ↦ ?_
      fin_cases j; exacts [absurd rfl hj, δ_comp_σ_succ_apply 0 _]
    · refine of_simplex (X.σ 0 (yonedaEquiv (f 0 (by decide)))) fun j hj ↦ ?_
      fin_cases j; exacts [δ_comp_σ_self_apply 0 _, absurd rfl hj]
  · have of_horn {σ : Δ[m + 2] ⟶ X} (hσ : hf.desc = Λ[m + 2, i].ι ≫ σ) :
        ∃ φ : Δ[m + 2] ⟶ X, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj :=
      ⟨σ, fun j hj ↦ by rw [← horn.ι_ι i j hj, Category.assoc, ← hσ, hf.ι_desc]⟩
    by_cases h0 : i = 0
    · subst h0; exact let ⟨σ, hσ⟩ := Quasicategory.hornFilling_zero hf.desc (h _); of_horn hσ
    · by_cases hlast : i = Fin.last (m + 2)
      · subst hlast; exact let ⟨σ, hσ⟩ := Quasicategory.hornFilling_last hf.desc (h _); of_horn hσ
      · obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (Fin.pos_iff_ne_zero.2 h0)
          (Fin.lt_last_iff_ne_last.2 hlast) hf.desc
        exact of_horn hσ

/-- **Joyal's Groupoid Criterion**: a quasicategory whose edges are equivalences is Kan. -/
theorem kanComplex_of_isEquivalence_edges {X : SSet.{u}} [Quasicategory X]
    (h : ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y), e.IsEquivalence) : KanComplex X :=
  kanComplex_of_isEquivalence_mk' fun s ↦ h (Edge.mk' s)

/-- `X : SSet` is a Kan complex iff `X` is a quasicategory whose edges are all equivalences. -/
theorem kanComplex_iff_quasicategory_and_forall_isEquivalence (X : SSet.{u}) :
    KanComplex X ↔ Quasicategory X ∧ ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y), e.IsEquivalence :=
  ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ Edge.isEquivalence_of_kanComplex⟩,
    fun ⟨_, h⟩ ↦ kanComplex_of_isEquivalence_edges h⟩

/-- `KanComplex X` holds iff `Quasicategory X` holds and every `s : X _⦋1⦌` is an equivalence. -/
theorem kanComplex_iff_quasicategory_and_forall_mk'_isEquivalence (X : SSet.{u}) :
    KanComplex X ↔ Quasicategory X ∧ ∀ s : X _⦋1⦌, (Edge.mk' s).IsEquivalence :=
  ⟨fun _ ↦ ⟨inferInstance, fun s ↦ Edge.isEquivalence_of_kanComplex (Edge.mk' s)⟩,
    fun ⟨_, h⟩ ↦ kanComplex_of_isEquivalence_mk' h⟩

/-- A simplicial set `X` is a Kan complex iff `X` is a quasicategory with `X.core = ⊤`. -/
theorem kanComplex_iff_quasicategory_and_core_eq_top (X : SSet.{u}) :
    KanComplex X ↔ Quasicategory X ∧ X.core = ⊤ := by
  rw [kanComplex_iff_quasicategory_and_forall_mk'_isEquivalence, core_eq_top_iff]

/-- The homotopy category `X.HomotopyCategory` of a Kan complex `X` has all morphisms invertible. -/
instance HomotopyCategory.isGroupoid (X : SSet.{u}) [KanComplex X] :
    IsGroupoid X.HomotopyCategory where
  all_isIso {a b} f := by
    induction a using HomotopyCategory.rec with | mk x₀ => ?_
    induction b using HomotopyCategory.rec with | mk x₁ => ?_
    obtain ⟨e, rfl⟩ := homMk_surjective_of_quasicategory f
    exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1
      (Edge.isEquivalence_of_kanComplex e)

/-- Canonical `Groupoid` structure on `X.HomotopyCategory` for a Kan complex `X`. -/
@[instance_reducible] noncomputable def HomotopyCategory.groupoid (X : SSet.{u}) [KanComplex X] :
    Groupoid X.HomotopyCategory := Groupoid.ofIsGroupoid

/-- `KanComplex X` iff `Quasicategory X` and every morphism of `X.HomotopyCategory` is `IsIso`. -/
theorem kanComplex_iff_quasicategory_and_forall_isIso_homotopyCategory (X : SSet.{u}) :
    KanComplex X ↔ Quasicategory X ∧ ∀ ⦃a b : X.HomotopyCategory⦄ (f : a ⟶ b), IsIso f := by
  rw [kanComplex_iff_quasicategory_and_forall_isEquivalence]
  refine ⟨fun ⟨hQ, hE⟩ ↦ ⟨hQ, fun {a b} f ↦ ?_⟩, fun ⟨hQ, hI⟩ ↦ ⟨hQ, fun x y e ↦ ?_⟩⟩
  · have : KanComplex X := kanComplex_of_isEquivalence_edges hE; infer_instance
  · exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2 (hI (HomotopyCategory.homMk e))

/-- `KanComplex X` holds iff `Quasicategory X` and `IsGroupoid X.HomotopyCategory`. -/
theorem kanComplex_iff_quasicategory_and_isGroupoid_homotopyCategory (X : SSet.{u}) :
    KanComplex X ↔ Quasicategory X ∧ IsGroupoid X.HomotopyCategory := by
  rw [kanComplex_iff_quasicategory_and_forall_isIso_homotopyCategory]
  exact and_congr_right' ⟨fun h ↦ ⟨fun f ↦ h f⟩, fun h _ _ f ↦ @IsGroupoid.all_isIso _ _ h _ _ f⟩

/-- **Joyal's 4-Way Groupoid Criterion**: `KanComplex X`, quasicategory with equivalence edges,
quasicategory with `X.core = ⊤`, and quasicategory with groupoid homotopy category are TFAE. -/
theorem kanComplex_tfae (X : SSet.{u}) : List.TFAE [KanComplex X,
       Quasicategory X ∧ ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y), e.IsEquivalence,
       Quasicategory X ∧ X.core = ⊤,
       Quasicategory X ∧ ∀ ⦃a b : X.HomotopyCategory⦄ (f : a ⟶ b), IsIso f] := by
  tfae_have 1 ↔ 2 := kanComplex_iff_quasicategory_and_forall_isEquivalence X
  tfae_have 1 ↔ 3 := kanComplex_iff_quasicategory_and_core_eq_top X
  tfae_have 1 ↔ 4 := kanComplex_iff_quasicategory_and_forall_isIso_homotopyCategory X
  tfae_finish

end JoyalGroupoidCriterion

/-! ### Maximal Kan core and the coreflective groupoid adjunction -/

section MaximalKanCore

private lemma compStruct_mem_core {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌}
    {e₀₁ : X.Edge x₀ x₁} {e₁₂ : X.Edge x₁ x₂} {e₀₂ : X.Edge x₀ x₂}
    (c : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (h₀₁ : e₀₁.IsEquivalence) (h₁₂ : e₁₂.IsEquivalence) (h₀₂ : e₀₂.IsEquivalence) :
    c.simplex ∈ X.core.obj (op ⦋2⦌) := by
  rw [mem_core_iff]; intro f
  obtain rfl | rfl | rfl | ⟨k, rfl⟩ := SimplexCategory.eq_of_one_to_two' f
  · exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e₁₂) c.d₀).2 h₁₂
  · exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e₀₂) c.d₁).2 h₀₂
  · exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e₀₁) c.d₂).2 h₀₁
  · exact Edge.isEquivalence_mk'_map_of_eq _ _ rfl

/-- Every edge of `X.core` is an equivalence inside `X.core`. -/
theorem core.isEquivalence_edge {X : SSet.{u}} {x₀ x₁ : (X.core : SSet.{u}) _⦋0⦌}
    (e : (X.core : SSet.{u}).Edge x₀ x₁) : e.IsEquivalence := by
  have he : (e.map X.core.ι).IsEquivalence := (Edge.edge_mem_core_iff (e.map X.core.ι)).1 e.edge.2
  let I := he.invStruct
  have hinv_eq : I.inv.IsEquivalence := Edge.InvStruct.isEquivalence
    { inv := e.map X.core.ι, homInvId := I.invHomId, invHomId := I.homInvId }
  have hinv_mem : I.inv.edge ∈ X.core.obj (op ⦋1⦌) := (Edge.edge_mem_core_iff I.inv).2 hinv_eq
  exact Edge.InvStruct.isEquivalence
    { inv := (I.inv.toSubcomplex X.core hinv_mem).ofEq (Subtype.ext rfl) (Subtype.ext rfl)
      homInvId := (I.homInvId.toSubcomplex X.core
        (compStruct_mem_core I.homInvId he hinv_eq (Edge.isEquivalence_id _))).ofEq
        (Subtype.ext rfl) (Subtype.ext rfl) (Subtype.ext rfl)
      invHomId := (I.invHomId.toSubcomplex X.core
        (compStruct_mem_core I.invHomId hinv_eq he (Edge.isEquivalence_id _))).ofEq
        (Subtype.ext rfl) (Subtype.ext rfl) (Subtype.ext rfl) }

/-- The core `X.core` of any quasicategory `X` is a Kan complex. -/
instance core.kanComplex {X : SSet.{u}} [Quasicategory X] : KanComplex (X.core : SSet.{u}) :=
  kanComplex_of_isEquivalence_edges fun _ _ e ↦ core.isEquivalence_edge e

/-- The mapping simplicial sets of `SSet.CatInftyΔ` are Kan complexes. -/
instance CatInftyΔ.kanComplex_sHom (A B : CatInftyΔ.{u}) :
    KanComplex (SimplicialCategory.sHom A B) :=
  have := B.property
  have : Quasicategory (SimplicialCategory.sHom A.obj.toSSet B.obj.toSSet) :=
    inferInstanceAs (Quasicategory ((ihom A.obj.toSSet).obj B.obj.toSSet))
  core.kanComplex

/-- The simplicial nerve `SSet.catInfty` of `SSet.CatInftyΔ` is a quasicategory. -/
instance catInfty.quasicategory : Quasicategory catInfty.{u} :=
  CategoryTheory.SimplicialNerve.quasicategory CatInftyΔ.{u}

/-- A subcomplex `A` of `X` is a Kan complex iff `A` is a Kan complex contained in `X.core`. -/
theorem kanComplex_subcomplex_iff_le_core {X : SSet.{u}} (A : X.Subcomplex) :
    KanComplex (A : SSet.{u}) ↔ KanComplex (A : SSet.{u}) ∧ A ≤ X.core :=
  ⟨fun h ↦ ⟨h, @le_core_of_kanComplex X A h⟩, fun h ↦ h.1⟩

/-- For a quasicategory `X`, the core `X.core` is the greatest Kan subcomplex of `X`. -/
theorem core.isGreatest_kanComplex (X : SSet.{u}) [Quasicategory X] :
    IsGreatest (Set.ofPred fun A : X.Subcomplex ↦ KanComplex (A : SSet.{u})) X.core :=
  ⟨core.kanComplex, fun A hA ↦ @le_core_of_kanComplex X A hA⟩

/-- The full subcategory `KanSSet` of `SSet` spanned by Kan complexes. -/
abbrev KanSSet := ObjectProperty.FullSubcategory KanComplex

namespace KanSSet

/-- The canonical full inclusion functor `KanSSet ⥤ QCat` from Kan complexes to quasicategories. -/
abbrev toQCat : KanSSet.{u} ⥤ QCat.{u} :=
  ObjectProperty.ιOfLE fun X hX ↦ by have : KanComplex X := hX; infer_instance

/-- Propositional unfolding of `SSet.KanSSet.toQCat`. -/
lemma toQCat_def :
    toQCat.{u} = ObjectProperty.ιOfLE fun X hX ↦ by have : KanComplex X := hX; infer_instance := rfl

end KanSSet

namespace core

/-- Functorial action of `f : X ⟶ Y` on cores `(X.core : SSet) ⟶ (Y.core : SSet)`. -/
def map {X Y : SSet.{u}} (f : X ⟶ Y) : (X.core : SSet.{u}) ⟶ (Y.core : SSet.{u}) :=
  Subcomplex.lift (X.core.ι ≫ f) (by rw [← Subcomplex.image_eq_range]; exact image_core_le f)

/-- Propositional unfolding of `SSet.core.map`. -/
lemma map_def {X Y : SSet.{u}} (f : X ⟶ Y) : map f = Subcomplex.lift (X.core.ι ≫ f)
      (by rw [← Subcomplex.image_eq_range]; exact image_core_le f) := by rfl

@[reassoc (attr := simp)]
lemma map_ι {X Y : SSet.{u}} (f : X ⟶ Y) : map f ≫ Y.core.ι = X.core.ι ≫ f := by
  rw [map_def, Subcomplex.lift_ι]

@[simp, grind =] lemma map_app_coe {X Y : SSet.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (s : (X.core : SSet.{u}).obj n) :
    dsimp% ((map f).app n s).1 = f.app n s.1 := by rw [map_def, Subcomplex.lift_app_coe]; rfl

@[simp] lemma map_id (X : SSet.{u}) : map (𝟙 X) = 𝟙 (X.core : SSet.{u}) := by
  rw [← cancel_mono X.core.ι, map_ι, Category.id_comp, Category.comp_id]

@[simp, reassoc]
lemma map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g := by
  rw [← cancel_mono Z.core.ι, map_ι, Category.assoc, map_ι, map_ι_assoc]

end core

/-- The core functor `QCat ⥤ KanSSet` sending `X` to `X.core` and `f` to `core.map f`. -/
@[expose, implicit_reducible] def QCat.coreFunctor : QCat.{u} ⥤ KanSSet.{u} where
  obj X := ⟨(X.obj.core : SSet.{u}), @core.kanComplex _ X.property⟩
  map f := ObjectProperty.homMk (core.map f.hom)
  map_id X := ObjectProperty.hom_ext _ (core.map_id X.obj)
  map_comp f g := ObjectProperty.hom_ext _ (core.map_comp f.hom g.hom)

@[simp] lemma QCat.coreFunctor_obj (X : QCat.{u}) :
    (QCat.coreFunctor.obj X).obj = (X.obj.core : SSet.{u}) := rfl

@[simp] lemma QCat.coreFunctor_map_hom {X Y : QCat.{u}} (f : X ⟶ Y) :
    (QCat.coreFunctor.map f).hom = core.map f.hom := rfl

private def liftToCoreOfKan {K X : SSet.{u}} [KanComplex K] (f : K ⟶ X) : K ⟶ (X.core : SSet.{u}) :=
  Subcomplex.lift f (by rw [← Subcomplex.image_top, ← core_eq_top]; exact image_core_le f)

private lemma liftToCoreOfKan_ι {K X : SSet.{u}} [KanComplex K] (f : K ⟶ X) :
    liftToCoreOfKan f ≫ X.core.ι = f := by rw [liftToCoreOfKan, Subcomplex.lift_ι]

namespace KanSSet

/-- Natural bijection `(toQCat.obj K ⟶ X) ≃ (K ⟶ QCat.coreFunctor.obj X)`. -/
def toQCatCoreHomEquiv (K : KanSSet.{u}) (X : QCat.{u}) :
    (toQCat.obj K ⟶ X) ≃ (K ⟶ QCat.coreFunctor.obj X) where
  toFun f := ObjectProperty.homMk (@liftToCoreOfKan K.obj X.obj K.property f.hom)
  invFun g := ObjectProperty.homMk (g.hom ≫ X.obj.core.ι)
  left_inv f := ObjectProperty.hom_ext _ (@liftToCoreOfKan_ι K.obj X.obj K.property f.hom)
  right_inv g := ObjectProperty.hom_ext _ ((cancel_mono X.obj.core.ι).1
    (@liftToCoreOfKan_ι K.obj X.obj K.property (g.hom ≫ X.obj.core.ι)))

@[simp] lemma toQCatCoreHomEquiv_apply_ι (K : KanSSet.{u}) (X : QCat.{u}) (f : toQCat.obj K ⟶ X) :
    (toQCatCoreHomEquiv K X f).hom ≫ X.obj.core.ι = f.hom :=
  @liftToCoreOfKan_ι K.obj X.obj K.property f.hom

@[simp] lemma toQCatCoreHomEquiv_symm_apply_hom (K : KanSSet.{u}) (X : QCat.{u})
    (g : K ⟶ QCat.coreFunctor.obj X) :
    ((toQCatCoreHomEquiv K X).symm g).hom = g.hom ≫ X.obj.core.ι := by rfl

/-- The coreflective adjunction `KanSSet.toQCat ⊣ QCat.coreFunctor`. -/
def toQCatCoreAdjunction : toQCat.{u} ⊣ QCat.coreFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := toQCatCoreHomEquiv
      homEquiv_naturality_left_symm f g := ObjectProperty.hom_ext _ (Category.assoc f.hom g.hom _)
      homEquiv_naturality_right {K Y Y'} f g := ObjectProperty.hom_ext _
        ((cancel_mono (Subcomplex.ι _)).1 (by
          dsimp [toQCatCoreHomEquiv]
          rw [Category.assoc, core.map_ι,
            @liftToCoreOfKan_ι K.obj Y'.obj K.property (f.hom ≫ g.hom),
            ← Category.assoc, @liftToCoreOfKan_ι K.obj Y.obj K.property f.hom])) }

@[simp] lemma toQCatCoreAdjunction_unit_app_ι (K : KanSSet.{u}) :
    (toQCatCoreAdjunction.unit.app K).hom ≫ K.obj.core.ι = 𝟙 K.obj := by
  dsimp [toQCatCoreAdjunction, Adjunction.mkOfHomEquiv]
  exact toQCatCoreHomEquiv_apply_ι K (toQCat.obj K) (𝟙 (toQCat.obj K))

@[simp] lemma toQCatCoreAdjunction_counit_app_hom (X : QCat.{u}) :
    (toQCatCoreAdjunction.counit.app X).hom = X.obj.core.ι := by
  simp [toQCatCoreAdjunction, Adjunction.mkOfHomEquiv]

/-- The unit of `toQCatCoreAdjunction` is a natural isomorphism. -/
instance isIso_toQCatCoreAdjunction_unit : IsIso toQCatCoreAdjunction.{u}.unit := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K ↦ (ObjectProperty.isIso_hom_iff _).1
    ⟨⟨K.obj.core.ι, toQCatCoreAdjunction_unit_app_ι K, (cancel_mono K.obj.core.ι).1 ?_⟩⟩
  change (K.obj.core.ι ≫ (toQCatCoreAdjunction.unit.app K).hom) ≫ K.obj.core.ι = _
  rw [Category.assoc, toQCatCoreAdjunction_unit_app_ι, Category.comp_id, Category.id_comp]

/-- The full inclusion `KanSSet.toQCat : KanSSet ⥤ QCat` is coreflective. -/
instance instCoreflectiveToQCat : Coreflective toQCat.{u} :=
  { R := QCat.coreFunctor.{u}, adj := toQCatCoreAdjunction.{u} }

end KanSSet

end MaximalKanCore

/-! ### Kan mapping spaces and Kan fibers of left and right fibrations -/

section MappingSpacesAndFibers

namespace rightMappingSpace

private def liftFaceZero {X : SSet.{u}} {x y : X _⦋0⦌} {m : ℕ}
    (σ₀ : (Λ[m + 2, 0] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (k : Fin (m + 4)) (hk : k ≠ 0) : X _⦋m + 2⦌ :=
  if h : k = Fin.last (m + 3) then X.map (SimplexCategory.const ⦋m + 2⦌ ⦋0⦌ 0).op x
  else (σ₀.app _ (horn.face 0 (k.castPred h)
    (fun h0 ↦ hk (by rw [← Fin.castSucc_zero, ← h0, Fin.castSucc_castPred])))).1

private lemma liftFaceZero_last {X : SSet.{u}} {x y : X _⦋0⦌} {m : ℕ}
    (σ₀ : (Λ[m + 2, 0] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (hk : Fin.last (m + 3) ≠ 0) :
    liftFaceZero σ₀ (Fin.last (m + 3)) hk = X.map (SimplexCategory.const ⦋m + 2⦌ ⦋0⦌ 0).op x := by
  simp [liftFaceZero]

private lemma liftFaceZero_castSucc {X : SSet.{u}} {x y : X _⦋0⦌} {m : ℕ}
    (σ₀ : (Λ[m + 2, 0] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (j : Fin (m + 3)) (hj : j ≠ 0) (hk : j.castSucc ≠ 0) :
    liftFaceZero σ₀ j.castSucc hk = (σ₀.app _ (horn.face 0 j hj)).1 := by
  simp only [liftFaceZero, Fin.castSucc_ne_last, ↓reduceDIte]; rfl

/-- In `X.rightMappingSpace x y` for `[Quasicategory X]`, every initial horn `Λ[n + 1, 0]` extends
to `Δ[n + 1]` (via `Quasicategory.hornFilling_zero` on `Λ[m + 3, 0] ⟶ X` for `n = m + 1`). -/
theorem hornFilling_zero {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} {n : ℕ}
    (σ₀ : (Λ[n + 1, 0] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    ∃ σ : Δ[n + 1] ⟶ (X.rightMappingSpace x y : SSet.{u}), σ₀ = Λ[n + 1, 0].ι ≫ σ := by
  obtain _ | m := n
  · let v : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌ := σ₀.app _ (horn.face 0 1 (by decide))
    let s := SimplicialObject.σ (X.rightMappingSpace x y : SSet.{u}) 0 v
    refine ⟨yonedaEquiv.symm s, horn.hom_ext _ _ fun j hj ↦ ?_⟩
    have hR : (Λ[1, 0].ι ≫ yonedaEquiv.symm s).app _ (horn.face 0 j hj) =
        SimplicialObject.δ (X.rightMappingSpace x y : SSet.{u}) j s := by
      rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, horn.ι_ι_assoc,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    rw [hR]; fin_cases j; exacts [absurd rfl hj, (δ_comp_σ_succ_apply 0 v).symm]
  · have hcompat : horn.IsCompatible (i := (0 : Fin (m + 4)))
        (fun k hk ↦ yonedaEquiv.symm (liftFaceZero σ₀ k hk)) := by
      rw [horn.isCompatible_iff]; intro j k hj hk hjk
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]; congr 1
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      have hj' : j' ≠ 0 := fun h ↦ hj (by rw [h, Fin.castSucc_zero])
      rw [liftFaceZero_castSucc σ₀ j' hj']
      cases k using Fin.lastCases with
      | last =>
        rw [liftFaceZero_last, Fin.pred_last,
          ((mem_rightMappingSpace_iff _).1 (σ₀.app _ (horn.face 0 j' hj')).2).1,
          SimplicialObject.δ, map_map_const_zero]
      | cast k' =>
        have hk' : k' ≠ 0 := fun h ↦ hk (by rw [h, Fin.castSucc_zero])
        rw [liftFaceZero_castSucc σ₀ k' hk']
        have h := congrArg yonedaEquiv
          ((horn.IsCompatible.of_hom (σ₀ ≫ Subcomplex.ι _)).δ_pred_comp j' k' hj' hk'
            (Fin.castSucc_lt_castSucc_iff.1 hjk))
        rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp,
          yonedaEquiv_comp, horn.yonedaEquiv_ι, horn.yonedaEquiv_ι] at h
        exact (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ _) _).symm.trans
          (h.trans (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ _) _))
    have hedge : horn.edge.{u} (m + 3) 0 0 1 (Fin.zero_le _) (by simp) =
        (horn.ι 0 (Fin.last (m + 3)) (Fin.last_pos.ne')).app _
          (stdSimplex.edge (m + 2) 0 1 (Fin.zero_le _)) :=
      (horn.ι_app_edge 0 (Fin.last (m + 3)) (Fin.last_pos.ne') 0 1 (Fin.zero_le _)).symm.trans
        (congrArg _ (by ext a; fin_cases a <;> simp))
    have hinit : (Edge.mk' (hcompat.desc.app _
        (horn.edge (m + 3) 0 0 1 (Fin.zero_le _) (by simp)))).IsEquivalence := by
      rw [hedge, hcompat.desc_app_ι_app]
      obtain ⟨g, hg⟩ := stdSimplex.objEquiv.symm.surjective
        (stdSimplex.edge.{u} (m + 2) 0 1 (Fin.zero_le _))
      have happ : (yonedaEquiv.symm (liftFaceZero σ₀ (Fin.last (m + 3)) (Fin.last_pos.ne'))).app _
          (stdSimplex.edge (m + 2) 0 1 (Fin.zero_le _)) = (Edge.id x).edge := by
        rw [← hg, liftFaceZero_last, yonedaEquiv_symm_app_objEquiv_symm, map_map_const_zero,
          Edge.id_edge, SimplicialObject.σ_def,
          Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
      exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := Edge.id x) happ).2
        (Edge.isEquivalence_id x)
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling_zero hcompat.desc hinit
    let t : X _⦋m + 3⦌ := yonedaEquiv τ
    have hface (k : Fin (m + 4)) (hk : k ≠ 0) : X.δ k t = liftFaceZero σ₀ k hk := by
      simpa [t] using hcompat.δ_yonedaEquiv_of_desc_eq hτ k hk
    have hmem : t ∈ (X.rightMappingSpace x y).obj (op ⦋m + 2⦌) := by
      refine (mem_rightMappingSpace_iff _).2 ⟨?_, ?_⟩
      · rw [hface (Fin.last (m + 3)) (Fin.last_pos.ne'), liftFaceZero_last]
      · have h1 : (1 : Fin (m + 3)).castSucc ≠ (0 : Fin (m + 4)) := by simp
        have h1' : (1 : Fin (m + 3)) ≠ 0 := by simp
        have hy := ((mem_rightMappingSpace_iff _).1 (σ₀.app _ (horn.face 0 1 h1')).2).2
        rw [← liftFaceZero_castSucc σ₀ 1 h1' h1, ← hface _ h1, SimplicialObject.δ,
          ← Functor.map_comp_apply, ← op_comp] at hy
        rw [← SimplexCategory.joinVertexInr_mk] at hy ⊢
        exact (congrArg (fun g ↦ X.map g.op t)
          (SimplexCategory.joinVertexInr_comp_δ_castSucc 1)).symm.trans hy
    let s : (X.rightMappingSpace x y : SSet.{u}) _⦋m + 2⦌ := ⟨t, hmem⟩
    refine ⟨yonedaEquiv.symm s, horn.hom_ext _ _ fun j hj ↦ Subtype.ext ?_⟩
    have hR : (Λ[m + 2, 0].ι ≫ yonedaEquiv.symm s).app _ (horn.face 0 j hj) =
        SimplicialObject.δ (X.rightMappingSpace x y : SSet.{u}) j s := by
      rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
    have hj_cs : j.castSucc ≠ (0 : Fin (m + 4)) :=
      fun h ↦ hj (Fin.castSucc_injective _ (h.trans Fin.castSucc_zero.symm))
    rw [hR, coe_δ, hface j.castSucc hj_cs, liftFaceZero_castSucc σ₀ j hj]

/-- For a quasicategory `X` and `x y : X _⦋0⦌`, `X.rightMappingSpace x y` is a Kan complex. -/
instance kanComplex {X : SSet.{u}} [Quasicategory X] (x y : X _⦋0⦌) :
    KanComplex (X.rightMappingSpace x y : SSet.{u}) := by
  rw [KanComplex.iff]; intro n i f hf
  by_cases hi : i = 0
  · subst hi; obtain ⟨σ, hσ⟩ := hornFilling_zero hf.desc
    exact ⟨σ, fun j hj ↦ by rw [← horn.ι_ι 0 j hj, Category.assoc, ← hσ, hf.ι_desc]⟩
  · obtain ⟨σ, hσ⟩ := hornFilling hi hf.desc
    exact ⟨σ, fun j hj ↦ by rw [← horn.ι_ι i j hj, Category.assoc, ← hσ, hf.ι_desc]⟩

private lemma nonempty_edge_iff_homotopyR {X : SSet.{u}} {x y : X _⦋0⦌}
    (v w : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    Nonempty ((X.rightMappingSpace x y : SSet.{u}).Edge v w) ↔
      Nonempty (Edge.HomotopyR (obj₀Equiv w) (obj₀Equiv v)) := by
  constructor
  · rintro ⟨e⟩
    have h2 : X.δ 2 (e.edge.1 : X _⦋2⦌) = (Edge.id x).edge := by
      have hm := ((mem_rightMappingSpace_iff _).1 e.edge.2).1
      rwa [Edge.id_edge, SimplicialObject.σ_def,
        Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
    have h0 : X.δ 0 (e.edge.1 : X _⦋2⦌) = (obj₀Equiv w).edge := by
      have ht := congrArg Subtype.val e.tgt_eq; rwa [coe_δ, ← obj₀Equiv_apply_edge] at ht
    have h1 : X.δ 1 (e.edge.1 : X _⦋2⦌) = (obj₀Equiv v).edge := by
      have hs := congrArg Subtype.val e.src_eq; rwa [coe_δ, ← obj₀Equiv_apply_edge] at hs
    exact ⟨Edge.CompStruct.mk e.edge.1 h2 h0 h1⟩
  · rintro ⟨c⟩
    have hmem : c.simplex ∈ (X.rightMappingSpace x y).obj (op ⦋1⦌) := by
      refine (mem_rightMappingSpace_iff _).2 ⟨?_, ?_⟩
      · rw [show Fin.last 2 = (2 : Fin 3) from rfl, c.d₂, Edge.id_edge, SimplicialObject.σ_def,
          Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
      · have hd := congrArg (X.δ 0) c.d₀
        rw [(obj₀Equiv w).tgt_eq, SimplicialObject.δ, SimplicialObject.δ,
          ← Functor.map_comp_apply, ← op_comp,
          show SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.δ (n := 1) 0 =
            SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2) by ext j; fin_cases j; rfl] at hd
        exact hd
    exact ⟨Edge.mk ⟨c.simplex, hmem⟩
      (Subtype.ext (((coe_δ 1 ⟨c.simplex, hmem⟩).trans c.d₁).trans (obj₀Equiv_apply_edge v)))
      (Subtype.ext (((coe_δ 0 ⟨c.simplex, hmem⟩).trans c.d₀).trans (obj₀Equiv_apply_edge w)))⟩

private lemma homMk_eq_iff_homotopicR {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (e e' : X.Edge x y) :
    HomotopyCategory.homMk e = HomotopyCategory.homMk e' ↔ Nonempty (Edge.HomotopyR e e') := by
  let F := Truncated.HomotopyCategory₂.toHomotopyCategory ((truncation 2).obj X)
  have hff : F.map (Truncated.HomotopyCategory₂.homMk e.toTruncated) =
      F.map (Truncated.HomotopyCategory₂.homMk e'.toTruncated) ↔
      Truncated.HomotopyCategory₂.homMk e.toTruncated =
        Truncated.HomotopyCategory₂.homMk e'.toTruncated :=
    ⟨fun h ↦ F.map_injective h, congrArg F.map⟩
  rw [Truncated.HomotopyCategory₂.toHomotopyCategory_map_homMk,
    Truncated.HomotopyCategory₂.toHomotopyCategory_map_homMk] at hff
  simp only [cancel_epi, cancel_mono] at hff
  exact hff.trans Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR

private noncomputable def homToHomotopyCategory₂ {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    Truncated.HomotopyCategory₂.mk (X := (truncation 2).obj X) x ⟶
      Truncated.HomotopyCategory₂.mk (X := (truncation 2).obj X) y :=
  let X₂ := (truncation 2).obj X
  eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x).symm ≫
    (Truncated.HomotopyCategory.toHomotopyCategory₂ X₂).map f ≫
    eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ y)

private lemma homToHomotopyCategory₂_homMk {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    homToHomotopyCategory₂ (HomotopyCategory.homMk e) =
      Truncated.HomotopyCategory₂.homMk e.toTruncated := by
  dsimp [homToHomotopyCategory₂, HomotopyCategory.homMk]
  rw [Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk]; simp

/-- Bijection `π₀ (X.rightMappingSpace x y) ≃ (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)`. -/
noncomputable def π₀EquivHomotopyCategory {X : SSet.{u}} [Quasicategory X] (x y : X _⦋0⦌) :
    π₀ (X.rightMappingSpace x y : SSet.{u}) ≃
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) where
  toFun := π₀.lift (fun v ↦ HomotopyCategory.homMk (obj₀Equiv v)) fun v w e ↦
    let ⟨c⟩ := (nonempty_edge_iff_homotopyR v w).1 ⟨e⟩
    ((homMk_eq_iff_homotopicR _ _).2 ⟨c⟩).symm
  invFun f := Quotient.liftOn' (homToHomotopyCategory₂ f)
    (fun e ↦ π₀.mk (obj₀Equiv.symm (Edge.ofTruncated e))) fun _ _ h ↦ by
      rw [π₀.mk_eq_mk_iff_nonempty_edge, nonempty_edge_iff_homotopyR,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨h.homotopicR.symm.some⟩
  left_inv c := by
    induction c using π₀.rec with | mk v => ?_
    dsimp; rw [homToHomotopyCategory₂_homMk]
    exact congrArg π₀.mk (obj₀Equiv.injective ((Equiv.apply_symm_apply _ _).trans (Edge.ext rfl)))
  right_inv f := by
    obtain ⟨e, rfl⟩ := homMk_surjective_of_quasicategory f
    dsimp; rw [homToHomotopyCategory₂_homMk]
    change HomotopyCategory.homMk (obj₀Equiv (obj₀Equiv.symm (Edge.ofTruncated e.toTruncated))) = _
    rw [Equiv.apply_symm_apply]; rfl

@[simp, grind =] lemma π₀EquivHomotopyCategory_mk {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (v : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    π₀EquivHomotopyCategory x y (π₀.mk v) = HomotopyCategory.homMk (obj₀Equiv v) := by
  rw [π₀EquivHomotopyCategory]; rfl

@[simp, grind =]
lemma π₀EquivHomotopyCategory_symm_homMk {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    (π₀EquivHomotopyCategory x y).symm (HomotopyCategory.homMk e) = π₀.mk (obj₀Equiv.symm e) := by
  apply (π₀EquivHomotopyCategory x y).injective
  rw [Equiv.apply_symm_apply, π₀EquivHomotopyCategory_mk, Equiv.apply_symm_apply]

/-- Naturality of `π₀EquivHomotopyCategory` under morphisms `f : X ⟶ Y` of quasicategories. -/
@[simp]
lemma π₀EquivHomotopyCategory_naturality {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (f : X ⟶ Y) (x y : X _⦋0⦌) (c : π₀ (X.rightMappingSpace x y : SSet.{u})) :
    π₀EquivHomotopyCategory (f.app _ x) (f.app _ y) (mapπ₀ (map x y f) c) =
      (mapHomotopyCategory f).map (π₀EquivHomotopyCategory x y c) := by
  induction c using π₀.rec with | mk v => ?_
  rw [mapπ₀_mk, π₀EquivHomotopyCategory_mk, π₀EquivHomotopyCategory_mk, obj₀Equiv_map_app,
    mapHomotopyCategory_map_homMk]

end rightMappingSpace

/-- The left mapping space `Hom^L_X(x, y) = (Hom^R_{Xᵒᵖ}(y, x))ᵒᵖ` between `x` and `y` in `X`. -/
abbrev leftMappingSpace (X : SSet.{u}) (x y : X _⦋0⦌) : SSet.{u} :=
  ((X.op.rightMappingSpace (X.opObjEquiv.symm y) (X.opObjEquiv.symm x) : SSet.{u})).op

/-- Propositional unfolding of `SSet.leftMappingSpace`. -/
lemma leftMappingSpace_def (X : SSet.{u}) (x y : X _⦋0⦌) : X.leftMappingSpace x y =
      ((X.op.rightMappingSpace (X.opObjEquiv.symm y) (X.opObjEquiv.symm x) : SSet.{u})).op := rfl

namespace leftMappingSpace

/-- Equivalence between the vertices of `X.leftMappingSpace x y` and the edges `X.Edge x y`. -/
def obj₀Equiv {X : SSet.{u}} {x y : X _⦋0⦌} : (X.leftMappingSpace x y) _⦋0⦌ ≃ X.Edge x y :=
  opObjEquiv.trans (rightMappingSpace.obj₀Equiv.trans Edge.opEquiv.symm)

@[simp, grind =]
lemma obj₀Equiv_apply_edge {X : SSet.{u}} {x y : X _⦋0⦌} (s : (X.leftMappingSpace x y) _⦋0⦌) :
    (obj₀Equiv s).edge = X.opObjEquiv (opObjEquiv s).1 := by
  rw [obj₀Equiv, Equiv.trans_apply, Equiv.trans_apply, Edge.opEquiv_symm_edge,
    rightMappingSpace.obj₀Equiv_apply_edge]; rfl

@[simp, grind =] lemma obj₀Equiv_symm_apply {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    obj₀Equiv.symm e = opObjEquiv.symm (rightMappingSpace.obj₀Equiv.symm (Edge.opEquiv e)) := by
  rw [obj₀Equiv]; rfl

/-- Functorial action of `f : X ⟶ Y` on left mapping spaces. -/
@[expose] def map {X Y : SSet.{u}} (x y : X _⦋0⦌) (f : X ⟶ Y) :
    X.leftMappingSpace x y ⟶ Y.leftMappingSpace (f.app _ x) (f.app _ y) :=
  opFunctor.map (rightMappingSpace.map (X.opObjEquiv.symm y) (X.opObjEquiv.symm x)
    (opFunctor.map f))

/-- Propositional unfolding of `SSet.leftMappingSpace.map`. -/
lemma map_def {X Y : SSet.{u}} (x y : X _⦋0⦌) (f : X ⟶ Y) :
    map x y f = opFunctor.map (rightMappingSpace.map (X.opObjEquiv.symm y) (X.opObjEquiv.symm x)
      (opFunctor.map f)) := rfl

private lemma map_app_opObjEquiv_coe {X Y : SSet.{u}} {x y : X _⦋0⦌} (f : X ⟶ Y) {n : ℕ}
    (s : (X.leftMappingSpace x y) _⦋n⦌) :
    Y.opObjEquiv ((opObjEquiv ((map x y f).app _ s)).1 : Y.op _⦋n + 1⦌) =
      f.app _ (X.opObjEquiv ((opObjEquiv s).1 : X.op _⦋n + 1⦌)) := by
  have h1 : opObjEquiv ((map x y f).app _ s) =
      (rightMappingSpace.map (X.opObjEquiv.symm y) (X.opObjEquiv.symm x) (opFunctor.map f)).app _
        (opObjEquiv s) := opObjEquiv.symm.injective (opFunctor_map _ s)
  rw [h1, rightMappingSpace.map_app_coe, opFunctor_map, Equiv.apply_symm_apply]; rfl

@[simp]
lemma map_id {X : SSet.{u}} (x y : X _⦋0⦌) : map x y (𝟙 X) = 𝟙 (X.leftMappingSpace x y) := by
  ext ⟨⟨n⟩⟩ s
  exact opObjEquiv.injective (Subtype.ext (X.opObjEquiv.injective (map_app_opObjEquiv_coe (𝟙 X) s)))

@[simp, reassoc] lemma map_comp {X Y Z : SSet.{u}} (x y : X _⦋0⦌) (f : X ⟶ Y) (g : Y ⟶ Z) :
    map x y (f ≫ g) = map x y f ≫ map (f.app _ x) (f.app _ y) g := by
  ext ⟨⟨n⟩⟩ s
  refine opObjEquiv.injective (Subtype.ext (Z.opObjEquiv.injective ?_))
  exact (map_app_opObjEquiv_coe (f ≫ g) s).trans
    (((NatTrans.comp_app_apply f g _ _).trans
      (congrArg (g.app _) (map_app_opObjEquiv_coe f s).symm)).trans
      (map_app_opObjEquiv_coe g ((map x y f).app _ s)).symm)

@[simp, grind =] lemma obj₀Equiv_map_app {X Y : SSet.{u}} {x y : X _⦋0⦌} (f : X ⟶ Y)
    (s : (X.leftMappingSpace x y) _⦋0⦌) :
    obj₀Equiv ((map x y f).app _ s) = (obj₀Equiv s).map f := by
  apply Edge.ext
  rw [obj₀Equiv_apply_edge, Edge.map_edge, obj₀Equiv_apply_edge]
  exact map_app_opObjEquiv_coe f s

/-- For a quasicategory `X` and `x y : X _⦋0⦌`, `X.leftMappingSpace x y` is a Kan complex. -/
instance kanComplex {X : SSet.{u}} [Quasicategory X] (x y : X _⦋0⦌) :
    KanComplex (X.leftMappingSpace x y) := inferInstance

end leftMappingSpace

namespace IsFullyFaithful

/-- A fully faithful map `f` between quasicategories induces `(mapHomotopyCategory f).Full`. -/
instance full_mapHomotopyCategory {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (f : X ⟶ Y) [IsFullyFaithful f] : (mapHomotopyCategory f).Full where
  map_surjective {a b} g := by
    induction a using HomotopyCategory.rec with | mk x => ?_
    induction b using HomotopyCategory.rec with | mk y => ?_
    let g' : HomotopyCategory.mk (f.app _ x) ⟶ HomotopyCategory.mk (f.app _ y) := g
    obtain ⟨c, hc⟩ := (bijective_mapπ₀_of_weakEquivalence (rightMappingSpace.map x y f)).2
      ((rightMappingSpace.π₀EquivHomotopyCategory (f.app _ x) (f.app _ y)).symm g')
    refine ⟨rightMappingSpace.π₀EquivHomotopyCategory x y c, ?_⟩
    change (mapHomotopyCategory f).map (rightMappingSpace.π₀EquivHomotopyCategory x y c) = g'
    rw [← rightMappingSpace.π₀EquivHomotopyCategory_naturality, hc, Equiv.apply_symm_apply]

/-- A fully faithful map `f` between quasicategories induces `(mapHomotopyCategory f).Faithful`. -/
instance faithful_mapHomotopyCategory {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (f : X ⟶ Y) [IsFullyFaithful f] : (mapHomotopyCategory f).Faithful where
  map_injective {a b} g₁ g₂ hg := by
    induction a using HomotopyCategory.rec with | mk x => ?_
    induction b using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨c₁, rfl⟩ := (rightMappingSpace.π₀EquivHomotopyCategory x y).surjective g₁
    obtain ⟨c₂, rfl⟩ := (rightMappingSpace.π₀EquivHomotopyCategory x y).surjective g₂
    rw [← rightMappingSpace.π₀EquivHomotopyCategory_naturality,
      ← rightMappingSpace.π₀EquivHomotopyCategory_naturality] at hg
    exact congrArg _ ((bijective_mapπ₀_of_weakEquivalence (rightMappingSpace.map x y f)).1
      ((rightMappingSpace.π₀EquivHomotopyCategory (f.app _ x) (f.app _ y)).injective hg))

end IsFullyFaithful

/-- A map `p : E ⟶ T` into a terminal simplicial set `T` is a left fibration iff `KanComplex E`. -/
theorem leftFibration_iff_kanComplex_of_isTerminal {E T : SSet.{u}} (p : E ⟶ T)
    (hT : IsTerminal T) : LeftFibration p ↔ KanComplex E := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := quasicategory_of_isTerminal hT
    have := quasicategory_of_innerFibration p
    have := kanComplex_of_isTerminal hT
    exact kanComplex_of_isEquivalence_edges fun _ _ e ↦
      (Edge.isEquivalence_map_iff_of_leftFibration p e).1 (Edge.isEquivalence_of_kanComplex _)
  · have : Fibration p := (isFibrant_iff_of_isTerminal p hT).1 ‹_›; infer_instance

/-- A map `p : E ⟶ T` into a terminal simplicial set `T` is a right fibration iff `KanComplex E`. -/
theorem rightFibration_iff_kanComplex_of_isTerminal {E T : SSet.{u}} (p : E ⟶ T)
    (hT : IsTerminal T) : RightFibration p ↔ KanComplex E := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := quasicategory_of_isTerminal hT
    have := quasicategory_of_innerFibration p
    have := kanComplex_of_isTerminal hT
    exact kanComplex_of_isEquivalence_edges fun _ _ e ↦
      (Edge.isEquivalence_map_iff_of_rightFibration p e).1 (Edge.isEquivalence_of_kanComplex _)
  · have : Fibration p := (isFibrant_iff_of_isTerminal p hT).1 ‹_›; infer_instance

/-- Over a terminal simplicial set `T`, `LeftFibration p ↔ RightFibration p`. -/
theorem leftFibration_iff_rightFibration_of_isTerminal {E T : SSet.{u}} (p : E ⟶ T)
    (hT : IsTerminal T) : LeftFibration p ↔ RightFibration p :=
  (leftFibration_iff_kanComplex_of_isTerminal p hT).trans
    (rightFibration_iff_kanComplex_of_isTerminal p hT).symm

/-- Over a terminal target `T`, `LeftFibration p`, `RightFibration p`, and `KanComplex E` TFAE. -/
theorem leftFibration_tfae_of_isTerminal {E T : SSet.{u}} (p : E ⟶ T) (hT : IsTerminal T) :
    List.TFAE [LeftFibration p, RightFibration p, KanComplex E] := by
  tfae_have 1 ↔ 3 := leftFibration_iff_kanComplex_of_isTerminal p hT
  tfae_have 2 ↔ 3 := rightFibration_iff_kanComplex_of_isTerminal p hT
  tfae_finish

/-- Restriction of a left fibration `q : X ⟶ Y` over `A : Y.Subcomplex` is a left fibration. -/
instance Subcomplex.leftFibration_fromPreimage {X Y : SSet.{u}} (q : X ⟶ Y) [LeftFibration q]
    (A : Y.Subcomplex) : LeftFibration (A.fromPreimage q) := by
  rw [leftFibration_iff_hasLiftingProperty]; intro n i hn
  have := (leftFibration_iff_hasLiftingProperty q).1 ‹_› i hn; infer_instance

/-- Restriction of a right fibration `q : X ⟶ Y` over `A : Y.Subcomplex` is a right fibration. -/
instance Subcomplex.rightFibration_fromPreimage {X Y : SSet.{u}} (q : X ⟶ Y) [RightFibration q]
    (A : Y.Subcomplex) : RightFibration (A.fromPreimage q) := by
  rw [rightFibration_iff_hasLiftingProperty]; intro n i h0
  have := (rightFibration_iff_hasLiftingProperty q).1 ‹_› i h0; infer_instance

private lemma fiber_eq_preimage_ofSimplex {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌) :
    fiber p b = (Subcomplex.ofSimplex b).preimage p := by
  ext n x
  rw [mem_fiber_iff, Subcomplex.preimage_obj, Set.mem_preimage, Subcomplex.mem_ofSimplex₀_obj_iff]

/-- Every fiber `SSet.fiber p b` of a left fibration `p : E ⟶ B` over `b : B _⦋0⦌` is Kan. -/
instance fiber.kanComplex_of_leftFibration {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p]
    (b : B _⦋0⦌) : KanComplex (fiber p b : SSet.{u}) := by
  rw [fiber_eq_preimage_ofSimplex]
  exact (leftFibration_iff_kanComplex_of_isTerminal ((Subcomplex.ofSimplex b).fromPreimage p)
    (Subcomplex.isTerminalOfSimplex b)).1 inferInstance

/-- Every fiber `SSet.fiber p b` of a right fibration `p : E ⟶ B` over `b : B _⦋0⦌` is Kan. -/
instance fiber.kanComplex_of_rightFibration {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p]
    (b : B _⦋0⦌) : KanComplex (fiber p b : SSet.{u}) := by
  rw [fiber_eq_preimage_ofSimplex]
  exact (rightFibration_iff_kanComplex_of_isTerminal ((Subcomplex.ofSimplex b).fromPreimage p)
    (Subcomplex.isTerminalOfSimplex b)).1 inferInstance

end MappingSpacesAndFibers

/-! ### Conservative maps of simplicial sets -/

section ConservativeMaps

/-- A morphism of simplicial sets `f : X ⟶ Y` is *conservative* when it reflects equivalences. -/
@[mk_iff]
class IsConservative {X Y : SSet.{u}} (f : X ⟶ Y) : Prop where
  /-- If `e.map f` is an equivalence in `Y`, then `e` is an equivalence in `X`. -/
  isEquivalence_of_map ⦃x₀ x₁ : X _⦋0⦌⦄ (e : X.Edge x₀ x₁) :
    (e.map f).IsEquivalence → e.IsEquivalence

/-- Propositional equality characterization of `SSet.IsConservative`. -/
lemma isConservative_def {X Y : SSet.{u}} (f : X ⟶ Y) : IsConservative f =
      ∀ ⦃x₀ x₁ : X _⦋0⦌⦄ (e : X.Edge x₀ x₁), (e.map f).IsEquivalence → e.IsEquivalence :=
  propext (isConservative_iff f)

attribute [simp, grind =] isConservative_iff

variable {X Y Z : SSet.{u}}

/-- Along a conservative map `f`, an edge `e` is an equivalence iff `e.map f` is an equivalence. -/
lemma Edge.isEquivalence_map_iff_of_isConservative {f : X ⟶ Y} [IsConservative f]
    {x₀ x₁ : X _⦋0⦌} (e : X.Edge x₀ x₁) :
    (e.map f).IsEquivalence ↔ e.IsEquivalence :=
  ⟨IsConservative.isEquivalence_of_map e, fun h ↦ h.map f⟩

namespace IsConservative

/-- Every isomorphism of simplicial sets is conservative. -/
instance of_isIso (f : X ⟶ Y) [IsIso f] : IsConservative f := ⟨fun _ _ e he ↦
  (Edge.isEquivalence_iff_of_edge_eq (e := (e.map f).map (inv f)) (e' := e)
    (by simp [Edge.map_edge])).1 (he.map (inv f))⟩

/-- Conservative morphisms of simplicial sets are closed under composition. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsConservative f] [IsConservative g] :
    IsConservative (f ≫ g) := ⟨fun _ _ e he ↦ isEquivalence_of_map e (isEquivalence_of_map (e.map f)
  ((Edge.isEquivalence_iff_of_edge_eq (e := e.map (f ≫ g)) (e' := (e.map f).map g) rfl).1 he))⟩

/-- Left cancellation: if `f ≫ g` is conservative, then `f` is conservative. -/
theorem of_comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsConservative (f ≫ g)) : IsConservative f :=
  ⟨fun _ _ e he ↦ h.isEquivalence_of_map e
    ((Edge.isEquivalence_iff_of_edge_eq (e := (e.map f).map g) (e' := e.map (f ≫ g)) rfl).1
      (he.map g))⟩

/-- Conservative morphisms are closed under binary Cartesian products `f₁ ⊗ₘ f₂`. -/
instance tensorHom {X₁ Y₁ X₂ Y₂ : SSet.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    [IsConservative f₁] [IsConservative f₂] : IsConservative (f₁ ⊗ₘ f₂) where
  isEquivalence_of_map _ _ e he := by
    rw [Edge.isEquivalence_tensor_iff] at he ⊢
    exact ⟨isEquivalence_of_map (f := f₁) (e.map (fst X₁ X₂))
        ((Edge.isEquivalence_iff_of_edge_eq (e := (e.map (f₁ ⊗ₘ f₂)).map (fst Y₁ Y₂))
          (e' := (e.map (fst X₁ X₂)).map f₁) rfl).1 he.1),
      isEquivalence_of_map (f := f₂) (e.map (snd X₁ X₂))
        ((Edge.isEquivalence_iff_of_edge_eq (e := (e.map (f₁ ⊗ₘ f₂)).map (snd Y₁ Y₂))
          (e' := (e.map (snd X₁ X₂)).map f₂) rfl).1 he.2)⟩

end IsConservative

/-- A morphism `f : X ⟶ Y` is conservative iff `X.core = Y.core.preimage f`. -/
theorem isConservative_iff_core_eq_preimage (f : X ⟶ Y) :
    IsConservative f ↔ X.core = Y.core.preimage f := by
  rw [isConservative_iff]
  refine ⟨fun h ↦ le_antisymm ((Subcomplex.image_le_iff _ _ _).1 (image_core_le f)) ?_,
    fun h x₀ x₁ e he ↦ ?_⟩
  · rw [le_core_iff]; intro s hs
    exact h (Edge.mk' s) ((Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' (f.app _ s))
      (e' := (Edge.mk' s).map f) rfl).1 ((Edge.edge_mem_core_iff (Edge.mk' (f.app _ s))).1 hs))
  · rw [← Edge.edge_mem_core_iff, h]; exact (Edge.edge_mem_core_iff (e.map f)).2 he

/-- Taking opposites preserves and reflects conservative morphisms. -/
theorem isConservative_opFunctor_map_iff (f : X ⟶ Y) :
    IsConservative (opFunctor.map f) ↔ IsConservative f := by
  rw [isConservative_iff_core_eq_preimage, isConservative_iff_core_eq_preimage]
  have h1 : (opFunctor.obj X).core = X.core.op := (Subcomplex.op_core X).symm
  have h2 : (opFunctor.obj Y).core.preimage (opFunctor.map f) = (Y.core.preimage f).op := by
    change Y.op.core.preimage (opFunctor.map f) = (Y.core.preimage f).op
    rw [← Subcomplex.op_core]; rfl
  rw [h1, h2]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg Subcomplex.op h⟩
  ext n s
  exact Set.ext_iff.1 (congrArg (fun A : X.op.Subcomplex ↦ A.obj n) h) (X.opObjEquiv.symm s)

/-- The opposite of a conservative morphism is conservative. -/
instance IsConservative.opFunctor_map (f : X ⟶ Y) [IsConservative f] :
    IsConservative (opFunctor.map f) := (isConservative_opFunctor_map_iff f).2 ‹_›

/-- Between quasicategories, `IsConservative f ↔ (mapHomotopyCategory f).ReflectsIsomorphisms`. -/
theorem isConservative_iff_reflectsIsomorphisms_mapHomotopyCategory [Quasicategory X]
    [Quasicategory Y] (f : X ⟶ Y) :
    IsConservative f ↔ (mapHomotopyCategory f).ReflectsIsomorphisms := by
  rw [isConservative_iff]
  refine ⟨fun h ↦ ⟨fun {a b} g hg ↦ ?_⟩, fun h x₀ x₁ e he ↦ ?_⟩
  · induction a using HomotopyCategory.rec with | mk x₀ => ?_
    induction b using HomotopyCategory.rec with | mk x₁ => ?_
    obtain ⟨e, rfl⟩ := homMk_surjective_of_quasicategory g
    rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    exact h e ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 hg)
  · rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at he ⊢
    rw [← mapHomotopyCategory_map_homMk] at he
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (mapHomotopyCategory f) he h

namespace IsConservative

/-- Every left fibration `p : X ⟶ Y` from a quasicategory `X` is conservative. -/
instance of_leftFibration [Quasicategory X] (p : X ⟶ Y) [LeftFibration p] : IsConservative p :=
  ⟨fun _ _ e he ↦ (Edge.isEquivalence_map_iff_of_leftFibration p e).1 he⟩

/-- Every right fibration `p : X ⟶ Y` from a quasicategory `X` is conservative. -/
instance of_rightFibration [Quasicategory X] (p : X ⟶ Y) [RightFibration p] : IsConservative p :=
  ⟨fun _ _ e he ↦ (Edge.isEquivalence_map_iff_of_rightFibration p e).1 he⟩

/-- The core inclusion `X.core.ι` of any simplicial set `X` is conservative. -/
instance core_ι (X : SSet.{u}) : IsConservative X.core.ι :=
  ⟨fun _ _ e _ ↦ core.isEquivalence_edge e⟩

/-- Every full enhanced subcategory inclusion `(X.fullEnhancedSubcategory P).ι` is conservative. -/
instance fullEnhancedSubcategory_ι (X : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    IsConservative (X.fullEnhancedSubcategory P).ι :=
  ⟨fun _ _ e he ↦ (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e).1 he⟩

/-- Every fully faithful morphism `f : X ⟶ Y` between quasicategories is conservative. -/
instance of_isFullyFaithful [Quasicategory X] [Quasicategory Y] (f : X ⟶ Y) [IsFullyFaithful f] :
    IsConservative f :=
  (isConservative_iff_reflectsIsomorphisms_mapHomotopyCategory f).2 inferInstance

end IsConservative

/-- Every left fibration `p : X ⟶ Y` from a quasicategory `X` is a categorical fibration. -/
theorem categoricalFibration_of_leftFibration [Quasicategory X] (p : X ⟶ Y) [LeftFibration p] :
    CategoricalFibration p where
  mem := mem_innerFibrations p
  exists_isEquivalence_lift x₀ _ e he := by
    have := (leftFibration_iff_hasLiftingProperty p).1 inferInstance (0 : Fin 2) (by decide)
    obtain ⟨g, hsrc, hpg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₀ p x₀ e.edge e.src_eq
    let e' : X.Edge x₀ (X.δ 0 g) := Edge.mk g hsrc rfl
    exact ⟨X.δ 0 g, e', IsConservative.isEquivalence_of_map (f := p) e'
      ((Edge.isEquivalence_iff_of_edge_eq (e := e) (e' := e'.map p) hpg.symm).1 he), hpg⟩

/-- Every right fibration `p : X ⟶ Y` from a quasicategory `X` is a categorical fibration. -/
theorem categoricalFibration_of_rightFibration [Quasicategory X] (p : X ⟶ Y) [RightFibration p] :
    CategoricalFibration p where
  mem := mem_innerFibrations p
  exists_isEquivalence_lift x₀ _ e he := by
    have hc : horn.IsCompatible (fun (j : Fin 2) (_ : j ≠ 0) ↦ yonedaEquiv.symm x₀) :=
      (horn.isCompatible_zero_iff_true _).2 trivial
    have sq : CommSq hc.desc Λ[1, 0].ι p (yonedaEquiv.symm e.edge) := ⟨horn.hom_ext' fun j hj ↦ by
      obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [hc.ι_desc_assoc, horn.ι_ι_assoc, yonedaEquiv_symm_comp,
        stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]⟩
    have hb : (Edge.mk' (yonedaEquiv (yonedaEquiv.symm e.edge))).IsEquivalence := by
      rw [yonedaEquiv.apply_symm_apply]
      exact (Edge.isEquivalence_iff_of_edge_eq (e := e) (e' := Edge.mk' e.edge) rfl).1 he
    have := RightFibration.hasLift_of_isEquivalence p sq hb
    let g : X _⦋1⦌ := yonedaEquiv sq.lift
    have hsrc : X.δ 1 g = x₀ := by
      have h1 := congrArg yonedaEquiv (horn.ι 0 1 (by decide) ≫= sq.fac_left)
      rwa [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, hc.ι_desc, Equiv.apply_symm_apply] at h1
    have hpg : p.app _ g = e.edge := by
      have h2 := congrArg yonedaEquiv sq.fac_right
      rwa [yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    let e' : X.Edge x₀ (X.δ 0 g) := Edge.mk g hsrc rfl
    exact ⟨X.δ 0 g, e', IsConservative.isEquivalence_of_map (f := p) e'
      ((Edge.isEquivalence_iff_of_edge_eq (e := e) (e' := e'.map p) hpg.symm).1 he), hpg⟩

end ConservativeMaps

end SSet

namespace CategoryTheory.nerve

open SSet

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- For `F : C ⥤ D`, `IsConservative (nerveMap F) ↔ F.ReflectsIsomorphisms`. -/
theorem isConservative_nerveMap_iff (F : C ⥤ D) :
    SSet.IsConservative (nerveMap F) ↔ F.ReflectsIsomorphisms := by
  rw [SSet.isConservative_iff]
  refine ⟨fun h ↦ ⟨fun {a b} g hg ↦ ?_⟩, fun h x₀ x₁ e he ↦ ?_⟩
  · rw [← isEquivalence_edgeMk_iff]
    exact h (edgeMk g) ((Edge.isEquivalence_iff_of_edge_eq (e := edgeMk (F.map g))
      (e' := (edgeMk g).map (nerveMap F)) (nerveMap_app_mk₁ F g).symm).1
      ((isEquivalence_edgeMk_iff (F.map g)).2 hg))
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x₀
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x₁
    obtain ⟨g, rfl⟩ := edgeMk_surjective e
    have hFg : IsIso (F.map g) := (isEquivalence_edgeMk_iff (F.map g)).1
      ((Edge.isEquivalence_iff_of_edge_eq (e := (edgeMk g).map (nerveMap F))
        (e' := edgeMk (F.map g)) (nerveMap_app_mk₁ F g)).1 he)
    exact (isEquivalence_edgeMk_iff g).2 (@isIso_of_reflects_iso _ _ _ _ _ _ g F hFg h)

end CategoryTheory.nerve

namespace SSet

/-! ### Non-vacuity and separating witnesses on nontrivial carriers -/

section Witnesses

/-- Negative `[Nontrivial]` witness: `terminal.from Δ[1]` is not conservative. -/
theorem not_isConservative_terminal_from_stdSimplex_one :
    ¬ IsConservative (terminal.from (Δ[1] : SSet.{u})) := by
  intro h
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let e₀₁ : Edge v₀ v₁ := Edge.mk (yonedaEquiv (𝟙 Δ[1]))
    (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
    (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  have : KanComplex (⊤_ SSet.{u}) := kanComplex_of_isTerminal terminalIsTerminal
  have he : e₀₁.IsEquivalence := h.isEquivalence_of_map e₀₁ (Edge.isEquivalence_of_kanComplex _)
  have hne : Nonempty (Edge v₁ v₀) := ⟨he.invStruct.inv⟩
  rw [stdSimplex.nonempty_edge_iff] at hne
  exact absurd hne (by decide)

/-- On `Δ[1]`, `terminal.from Δ[1]` is an inner and categorical fibration, yet not conservative. -/
theorem innerFibration_and_categoricalFibration_and_not_isConservative_stdSimplex_one :
    Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) ∧ InnerFibration (terminal.from (Δ[1] : SSet.{u})) ∧
      CategoricalFibration (terminal.from (Δ[1] : SSet.{u})) ∧
      ¬ IsConservative (terminal.from (Δ[1] : SSet.{u})) :=
  ⟨inferInstance, inferInstance, inferInstance, not_isConservative_terminal_from_stdSimplex_one⟩

/-- Positive `[Nontrivial]` witness: the non-iso `terminal.from coherentIso` is conservative. -/
theorem isConservative_terminal_from_coherentIso : Nontrivial (coherentIso.{u} _⦋0⦌) ∧
      IsConservative (terminal.from coherentIso.{u}) ∧
      ¬ IsIso (terminal.from coherentIso.{u}) := by
  have : KanComplex coherentIso.{u} := inferInstance
  refine ⟨inferInstance, ⟨fun _ _ e _ ↦ Edge.isEquivalence_of_kanComplex e⟩, fun hIso ↦ ?_⟩
  have hbij : Function.Bijective ((terminal.from coherentIso.{u}).app (op ⦋0⦌)) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso ((terminal.from coherentIso.{u}).app _)))
  have hterm : IsTerminal (⊤_ SSet.{u}) := terminalIsTerminal
  have hsub : Subsingleton ((⊤_ SSet.{u}) _⦋0⦌) :=
    ⟨fun a b ↦ yonedaEquiv.symm.injective
      (hterm.hom_ext (yonedaEquiv.symm a) (yonedaEquiv.symm b))⟩
  exact coherentIso.hornFilling_last.1 (hbij.1 (hsub.elim _ _))

end Witnesses

end SSet
