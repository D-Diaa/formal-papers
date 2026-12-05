module

public import PaperLib.CategoryTheory.Galois.Basic
public import PaperLib.CategoryTheory.Galois.Restriction.Basic
public import Mathlib.CategoryTheory.Galois.Equivalence
public import TauCeti.CategoryTheory.Galois.Topology

import PaperLib.CategoryTheory.Galois.Restriction.Dictionary
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Galois.Connected

/-!
# Exact Functors Between Galois Categories and Homomorphisms of Fundamental Groups

This module formalizes exact functors between Grothendieck pre-Galois and Galois categories together
with the dictionary relating categorical properties of an exact functor `P : D ⥤ C` to topological
and group-theoretic properties of the induced continuous fundamental group homomorphism
`piOne P α : Aut F →ₜ* Aut G` along a path `α : P ⋙ F ≅ G`:

1. **Exact functors and induced fundamental group homomorphisms**:
   `PreGaloisCategory.IsExactFunctor`, preservation of finite limits and universe-polymorphic
   finite-group quotients, closure under identity, composition, equivalences, natural isomorphisms,
   and `ContAction.res`, together with `piOneWhisker` and `piOne`.
2. **Fiber-functor characterizations, conservativity, and Grothendieck intertwining**:
   reflection of initial objects, `FiberFunctor (P ⋙ F)` (proved via `(G3)` direct-summand
   complements and pullback diagonals), `tfae_isExactFunctor`, reflection of isomorphisms,
   monomorphisms, and epimorphisms, faithfulness, degree preservation `GaloisCategory.degree_obj`,
   functoriality (`piOne_id`, `piOne_comp`, `piOne_trans`), and `functorToContActionCompIso`.
3. **Dictionary between exact functors and profinite group homomorphisms**:
   characterizations of surjectivity (`PreservesIsConnected P`, `P.Full`), injectivity
   (`IsClosedEmbedding`, monomorphic embeddings, strong-epi subquotients of Galois objects, and
   finite-group quotients of Galois subobjects), bijectivity (`P.IsEquivalence` and
   `piOneContinuousMulEquiv`), and triviality (`IsSplitTrivial (P.obj Y)`).
4. **Exactness criterion for sequences of fundamental groups** and **`[Nontrivial]` witnesses**:
   `comp_piOne_eq_one_iff_forall_isSplitTrivial`, `range_piOne_eq_ker_piOne_iff` for composable
   exact functors `E ⥤ D ⥤ C`, and domain-authentic `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `PreGaloisCategory.IsExactFunctor`, `PreGaloisCategory.IsExactFunctor.of_iso`,
  `PreGaloisCategory.isExactFunctor_of_fiberFunctor_comp`, `ContAction.instIsExactFunctorRes`
- `PreGaloisCategory.piOneWhisker`, `PreGaloisCategory.piOne`, `PreGaloisCategory.piOne_id`,
  `PreGaloisCategory.piOne_comp`, `PreGaloisCategory.piOne_trans`
- `PreGaloisCategory.instFiberFunctorComp`, `PreGaloisCategory.tfae_isExactFunctor`,
  `GaloisCategory.degree_obj`, `PreGaloisCategory.functorToContActionCompIso`
- `PreGaloisCategory.tfae_surjective_piOne`, `PreGaloisCategory.tfae_injective_piOne`,
  `PreGaloisCategory.isEquivalence_iff_bijective_piOne`,
  `PreGaloisCategory.piOneContinuousMulEquiv`,
  `PreGaloisCategory.piOne_eq_one_iff_forall_isSplitTrivial`
- `PreGaloisCategory.comp_piOne_eq_one_iff_forall_isSplitTrivial`,
  `PreGaloisCategory.range_piOne_eq_ker_piOne_iff`,
  `PreGaloisCategory.exists_nontrivial_isExactFunctor_not_isEquivalence`,
  `PreGaloisCategory.exists_nontrivial_not_isExactFunctor`
-/

@[expose] public section

universe u₁ u₂ u₃ u₄ u₅ u₆ w

namespace CategoryTheory

open Limits CategoryTheory.Functor PreGaloisCategory FintypeCatDiscrete

/-! ### 1. Exact Functors and Induced Fundamental Group Homomorphisms -/

namespace PreGaloisCategory

section IsExactFunctorDef

/-- A functor `P : D ⥤ C` between pre-Galois categories is *exact* if it preserves terminal objects,
pullbacks, finite coproducts, epimorphisms, and categorical quotients by finite groups. -/
class IsExactFunctor {D : Type u₃} [Category.{u₄} D] [PreGaloisCategory D]
    {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C] (P : D ⥤ C) : Prop where
  /-- `P` preserves terminal objects. -/
  preservesTerminalObjects :
    PreservesLimitsOfShape (CategoryTheory.Discrete PEmpty.{1}) P := by infer_instance
  /-- `P` preserves pullbacks. -/
  preservesPullbacks : PreservesLimitsOfShape WalkingCospan P := by infer_instance
  /-- `P` preserves finite coproducts. -/
  preservesFiniteCoproducts : PreservesFiniteCoproducts P := by infer_instance
  /-- `P` preserves epimorphisms. -/
  preservesEpis : Functor.PreservesEpimorphisms P := by infer_instance
  /-- `P` preserves categorical quotients by finite groups. -/
  preservesQuotientsByFiniteGroups (Γ : Type u₄) [Group Γ] [Finite Γ] :
    PreservesColimitsOfShape (SingleObj Γ) P := by infer_instance

namespace IsExactFunctor

attribute [instance] preservesTerminalObjects preservesPullbacks preservesFiniteCoproducts
  preservesEpis preservesQuotientsByFiniteGroups

variable {D : Type u₃} [Category.{u₄} D] [PreGaloisCategory D]
  {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C]

/-- Every exact functor between pre-Galois categories preserves all finite limits. -/
noncomputable instance instPreservesFiniteLimits (P : D ⥤ C) [IsExactFunctor P] :
    PreservesFiniteLimits P :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks P

/-- Every exact functor preserves quotients by finite groups in arbitrary universes. -/
instance instPreservesColimitsOfShapeSingleObj (P : D ⥤ C) [IsExactFunctor P]
    {Γ : Type*} [Group Γ] [Finite Γ] : PreservesColimitsOfShape (SingleObj Γ) P := by
  obtain ⟨Γ', hG, hF, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv Γ
  exact Limits.preservesColimitsOfShape_of_equiv e.toSingleObjEquiv.symm P

/-- Transport of `IsExactFunctor` along a natural isomorphism of functors. -/
theorem of_iso {P P' : D ⥤ C} [IsExactFunctor P] (e : P ≅ P') : IsExactFunctor P' where
  preservesTerminalObjects := preservesLimitsOfShape_of_natIso e
  preservesPullbacks := preservesLimitsOfShape_of_natIso e
  preservesFiniteCoproducts := ⟨fun _ ↦ preservesColimitsOfShape_of_natIso e⟩
  preservesEpis := Functor.PreservesEpimorphisms.of_iso e
  preservesQuotientsByFiniteGroups _ := preservesColimitsOfShape_of_natIso e

end IsExactFunctor

section BasicInstances

variable {E : Type u₅} [Category.{u₆} E] [PreGaloisCategory E]
  {D : Type u₃} [Category.{u₄} D] [PreGaloisCategory D]
  {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C]

/-- `IsExactFunctor` is invariant under natural isomorphism. -/
theorem isExactFunctor_congr {P P' : D ⥤ C} (e : P ≅ P') :
    IsExactFunctor P ↔ IsExactFunctor P' :=
  ⟨fun _ ↦ IsExactFunctor.of_iso e, fun _ ↦ IsExactFunctor.of_iso e.symm⟩

/-- The identity functor on a pre-Galois category is exact. -/
instance instIsExactFunctorId : IsExactFunctor (𝟭 C) where
  preservesFiniteCoproducts := ⟨fun _ ↦ inferInstance⟩
  preservesQuotientsByFiniteGroups _ := inferInstance

/-- The composition of two exact functors between pre-Galois categories is exact. -/
instance instIsExactFunctorComp (Q : E ⥤ D) (P : D ⥤ C) [IsExactFunctor Q] [IsExactFunctor P] :
    IsExactFunctor (Q ⋙ P) where
  preservesQuotientsByFiniteGroups _ := inferInstance

/-- Every equivalence of pre-Galois categories is an exact functor. -/
instance instIsExactFunctorOfIsEquivalence (P : D ⥤ C) [P.IsEquivalence] :
    IsExactFunctor P where
  preservesFiniteCoproducts := ⟨fun _ ↦ inferInstance⟩
  preservesQuotientsByFiniteGroups _ := inferInstance

/-- If `F` is a fiber functor on `C` and `P ⋙ F` is a fiber functor on `D`, then `P` is exact. -/
theorem isExactFunctor_of_fiberFunctor_comp {P : D ⥤ C} (F : C ⥤ FintypeCat.{w})
    [FiberFunctor F] [FiberFunctor (P ⋙ F)] : IsExactFunctor P where
  preservesTerminalObjects := preservesLimitsOfShape_of_reflects_of_preserves P F
  preservesPullbacks := preservesLimitsOfShape_of_reflects_of_preserves P F
  preservesFiniteCoproducts := preservesFiniteCoproducts_of_reflects_of_preserves P F
  preservesEpis := Functor.preservesEpimorphisms_of_preserves_of_reflects P F
  preservesQuotientsByFiniteGroups Γ :=
    have : ReflectsColimitsOfShape (SingleObj Γ) F :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    preservesColimitsOfShape_of_reflects_of_preserves P F

end BasicInstances

section PiOneDef

variable {E : Type u₅} [Category.{u₆} E] {D : Type u₃} [Category.{u₄} D]
  {C : Type u₁} [Category.{u₂} C]

/-- Continuous homomorphism `Aut F →ₜ* Aut (P ⋙ F)` induced by precomposition (left whiskering)
along a functor `P : D ⥤ C`. -/
def piOneWhisker (P : D ⥤ C) (F : C ⥤ FintypeCat.{w}) : Aut F →ₜ* Aut (P ⋙ F) :=
  ⟨((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F,
    continuous_mapAut_whiskeringLeft P F⟩

/-- Defining equation for `piOneWhisker P F`. -/
theorem piOneWhisker_def (P : D ⥤ C) (F : C ⥤ FintypeCat.{w}) :
    piOneWhisker P F =
      ⟨((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F,
        continuous_mapAut_whiskeringLeft P F⟩ := rfl

/-- Evaluation of `(piOneWhisker P F σ).asIso.hom` at `Y : D` and `y : (P ⋙ F).obj Y`. -/
@[grind =]
theorem piOneWhisker_hom_app_apply (P : D ⥤ C) (F : C ⥤ FintypeCat.{w}) (σ : Aut F) (Y : D)
    (y : (P ⋙ F).obj Y) :
    (piOneWhisker P F σ).asIso.hom.app Y y = σ.asIso.hom.app (P.obj Y) y := rfl

/-- Evaluation of `(piOneWhisker P F σ).asIso.inv` at `Y : D` and `y : (P ⋙ F).obj Y`. -/
@[grind =]
theorem piOneWhisker_inv_app_apply (P : D ⥤ C) (F : C ⥤ FintypeCat.{w}) (σ : Aut F) (Y : D)
    (y : (P ⋙ F).obj Y) :
    (piOneWhisker P F σ).asIso.inv.app Y y = σ.asIso.inv.app (P.obj Y) y := rfl

/-- Action of `piOneWhisker P F σ` on `y : (P ⋙ F).obj Y`. -/
@[simp, grind =]
theorem piOneWhisker_smul (P : D ⥤ C) (F : C ⥤ FintypeCat.{w}) (σ : Aut F) {Y : D}
    (y : (P ⋙ F).obj Y) :
    piOneWhisker P F σ • y = σ.asIso.hom.app (P.obj Y) y := rfl

/-- Induced continuous fundamental group homomorphism `Aut F →ₜ* Aut G` attached to `P : D ⥤ C` and
a path `α : P ⋙ F ≅ G`, acting by `α_Y ∘ σ_{P(Y)} ∘ α_Y⁻¹` on each fiber `G.obj Y`. -/
noncomputable def piOne (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (α : P ⋙ F ≅ G) : Aut F →ₜ* Aut G :=
  (α.continuousConjAut : Aut (P ⋙ F) →ₜ* Aut G).comp (piOneWhisker P F)

/-- Defining equation for `piOne P α`. -/
theorem piOne_def (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (α : P ⋙ F ≅ G) :
    piOne P α = (α.continuousConjAut : Aut (P ⋙ F) →ₜ* Aut G).comp (piOneWhisker P F) := rfl

/-- Evaluation of `(piOne P α σ).asIso.hom` at `Y : D` and `y : G.obj Y`. -/
@[simp, grind =]
theorem piOne_hom_app_apply (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (α : P ⋙ F ≅ G) (σ : Aut F) (Y : D) (y : G.obj Y) :
    (piOne P α σ).asIso.hom.app Y y =
      α.hom.app Y (σ.asIso.hom.app (P.obj Y) (α.inv.app Y y)) := by
  have h1 : piOne P α σ = α.continuousConjAut (piOneWhisker P F σ) := rfl
  rw [h1, Iso.continuousConjAut_apply]
  simp only [Iso.conjAut_apply, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    FintypeCat.comp_apply]
  rfl

/-- Action of `piOne P α σ` on `y : G.obj Y`. -/
@[simp, grind =]
theorem piOne_smul (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (α : P ⋙ F ≅ G) (σ : Aut F) {Y : D} (y : G.obj Y) :
    piOne P α σ • y = α.hom.app Y (σ.asIso.hom.app (P.obj Y) (α.inv.app Y y)) := by
  rw [mulAction_def, piOne_hom_app_apply]

/-- Equivariance of `α.hom.app Y : F.obj (P.obj Y) ⟶ G.obj Y` with respect to `piOne P α`. -/
theorem piOne_smul_hom_app (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    (α : P ⋙ F ≅ G) (σ : Aut F) {Y : D} (x : F.obj (P.obj Y)) :
    piOne P α σ • α.hom.app Y x = α.hom.app Y (σ • x) := by
  rw [piOne_smul]
  have hinv : α.inv.app Y (α.hom.app Y x) = x := FintypeCat.hom_inv_id_apply (α.app Y) x
  rw [hinv, mulAction_def]

/-- Along the trivial path `Iso.refl (P ⋙ F)`, `piOne` agrees with `piOneWhisker`. -/
@[simp]
theorem piOne_refl (P : D ⥤ C) (F : C ⥤ FintypeCat.{w}) :
    piOne P (Iso.refl (P ⋙ F)) = piOneWhisker P F := by
  ext σ Y y
  simp only [piOne_hom_app_apply, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    FintypeCat.id_apply]
  rfl

/-- Functoriality of `piOne` on the identity functor `𝟭 C` along `Functor.leftUnitor F`. -/
@[simp]
theorem piOne_id (F : C ⥤ FintypeCat.{w}) :
    piOne (𝟭 C) (Functor.leftUnitor F) = ContinuousMonoidHom.id (Aut F) := by
  ext σ X x
  simp

/-- Functoriality of `piOne` under composition `Q ⋙ P` of functors `E ⥤ D ⥤ C`. -/
theorem piOne_comp (Q : E ⥤ D) (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}}
    {H : E ⥤ FintypeCat.{w}} (α : P ⋙ F ≅ G) (β : Q ⋙ G ≅ H) :
    piOne (Q ⋙ P) ((Functor.associator Q P F).symm ≪≫ Functor.isoWhiskerLeft Q α ≪≫ β) =
      (piOne Q β).comp (piOne P α) := by
  ext σ Z z
  simp

/-- Path-conjugation compatibility for `piOne` under postcomposition with `γ : G ≅ G'`. -/
theorem piOne_trans (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}} {G G' : D ⥤ FintypeCat.{w}}
    (α : P ⋙ F ≅ G) (γ : G ≅ G') :
    piOne P (α ≪≫ γ) = (γ.continuousConjAut : Aut G →ₜ* Aut G').comp (piOne P α) := by
  ext σ Y y
  simp [Iso.conjAut_apply]

/-- `piOne P α` is injective if and only if it is a closed topological embedding. -/
theorem injective_piOne_iff_isClosedEmbedding (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} (α : P ⋙ F ≅ G) :
    Function.Injective (piOne P α) ↔ Topology.IsClosedEmbedding (piOne P α) :=
  (ProfiniteGrp.isClosedEmbedding_iff_injective (piOne P α)).symm

end PiOneDef

end IsExactFunctorDef

end PreGaloisCategory

namespace ContAction

section ExactRes

variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Restriction `ContAction.res FintypeCat.{w} φ` along any continuous group homomorphism between
topological groups is an exact functor of Galois categories. -/
instance instIsExactFunctorRes (φ : G →ₜ* H) :
    IsExactFunctor (ContAction.res FintypeCat.{w} φ) := by
  let F_G := forget₂ (ContAction FintypeCat.{w} G) FintypeCat.{w}
  let F_H := forget₂ (ContAction FintypeCat.{w} H) FintypeCat.{w}
  let e : F_H ≅ ContAction.res FintypeCat.{w} φ ⋙ F_G :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  have : FiberFunctor (ContAction.res FintypeCat.{w} φ ⋙ F_G) := FiberFunctor.of_iso e
  exact isExactFunctor_of_fiberFunctor_comp F_G

end ExactRes

end ContAction

/-! ### 2. Conservativity, Fiber-Functor Characterizations, and Grothendieck Intertwining -/

namespace PreGaloisCategory

section Characterization

variable {D : Type u₃} [Category.{u₄} D] [GaloisCategory D]
  {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Every exact functor `P : D ⥤ C` between Galois categories reflects initial objects. -/
theorem isInitial_of_isInitial_obj (P : D ⥤ C) [IsExactFunctor P] {Y : D}
    (hPY : IsInitial (P.obj Y)) : Nonempty (IsInitial Y) := by
  by_contra hni
  have hnotInit : IsInitial Y → False := fun hY ↦ hni ⟨hY⟩
  let G₀ := CategoryTheory.GaloisCategory.getFiberFunctor D
  have : Nonempty (G₀.obj Y) := (not_initial_iff_fiber_nonempty G₀ Y).mp hnotInit
  let t : Y ⟶ ⊤_ D := terminal.from Y
  have : Epi t := epi_of_nonempty_of_isConnected G₀ t
  have : Epi (P.map t) := inferInstance
  let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
  have hEmpty : IsEmpty (F₀.obj (P.obj Y)) := (initial_iff_fiber_empty F₀ (P.obj Y)).mp ⟨hPY⟩
  have hTerm : IsTerminal (P.obj (⊤_ D)) := terminalIsTerminal.isTerminalObj P (⊤_ D)
  let hU : Unique (F₀.obj (P.obj (⊤_ D))) :=
    Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj (F₀ ⋙ FintypeCat.incl) _ hTerm)
  obtain ⟨x, _⟩ := surjective_on_fiber_of_epi F₀ (P.map t) hU.default
  exact hEmpty.false x

private theorem isIso_of_mono_of_isIso_comp_map (P : D ⥤ C) [IsExactFunctor P]
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {A B : D} (i : A ⟶ B) [Mono i]
    [IsIso ((P ⋙ F).map i)] : IsIso i := by
  obtain ⟨Z, u, ⟨hc⟩⟩ := PreGaloisCategory.monoInducesIsoOnDirectSummand i
  let e : A ⨿ Z ≅ B := colimit.isoColimitCocone ⟨BinaryCofan.mk i u, hc⟩
  let eC : P.obj B ≅ P.obj A ⨿ P.obj Z :=
    P.mapIso e.symm ≪≫ (PreservesColimitPair.iso P A Z).symm
  have hcardB : Nat.card ((P ⋙ F).obj B) =
      Nat.card ((P ⋙ F).obj A) + Nat.card ((P ⋙ F).obj Z) :=
    (card_fiber_eq_of_iso F eC).trans (card_fiber_coprod_eq_sum F (P.obj A) (P.obj Z))
  have hcardA : Nat.card ((P ⋙ F).obj A) = Nat.card ((P ⋙ F).obj B) :=
    Nat.card_congr (FintypeCat.equivEquivIso.symm (asIso ((P ⋙ F).map i)))
  have hcardZ : Nat.card (F.obj (P.obj Z)) = 0 := by
    have : Nat.card ((P ⋙ F).obj Z) = 0 := by omega
    exact this
  have hEmptyZ : IsEmpty (F.obj (P.obj Z)) := Finite.card_eq_zero_iff.mp hcardZ
  obtain ⟨hPZ⟩ := (initial_iff_fiber_empty F (P.obj Z)).mpr hEmptyZ
  obtain ⟨hZ⟩ := isInitial_of_isInitial_obj P hPZ
  let r : B ⟶ A := BinaryCofan.IsColimit.desc hc (𝟙 A) (hZ.to A)
  have hinl : i ≫ r = 𝟙 A := BinaryCofan.IsColimit.inl_desc hc (𝟙 A) (hZ.to A)
  refine ⟨⟨r, hinl, ?_⟩⟩
  refine BinaryCofan.IsColimit.hom_ext hc ?_ (hZ.hom_ext _ _)
  change i ≫ r ≫ i = i ≫ 𝟙 B
  rw [← Category.assoc, hinl, Category.id_comp, Category.comp_id]

/-- Precomposing any fiber functor `F` on `C` with an exact functor `P : D ⥤ C` between Galois
categories yields a fiber functor `P ⋙ F` on `D`. -/
noncomputable instance instFiberFunctorComp (P : D ⥤ C) [IsExactFunctor P]
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] : FiberFunctor (P ⋙ F) where
  preservesQuotientsByFiniteGroups _ := inferInstance
  reflectsIsos := ⟨fun {Y₁ Y₂} f _ ↦ by
    let Δ : Y₁ ⟶ pullback f f := pullback.diagonal f
    have hΔ_eq : (P ⋙ F).map Δ ≫ (PreservesPullback.iso (P ⋙ F) f f).hom =
        pullback.diagonal ((P ⋙ F).map f) := by
      apply pullback.hom_ext
      · rw [Category.assoc, PreservesPullback.iso_hom_fst, ← (P ⋙ F).map_comp,
          pullback.diagonal_fst, Functor.map_id, pullback.diagonal_fst]
      · rw [Category.assoc, PreservesPullback.iso_hom_snd, ← (P ⋙ F).map_comp,
          pullback.diagonal_snd, Functor.map_id, pullback.diagonal_snd]
    have : IsIso ((P ⋙ F).map Δ ≫ (PreservesPullback.iso (P ⋙ F) f f).hom) := by
      rw [hΔ_eq]
      infer_instance
    have : IsIso ((P ⋙ F).map Δ) :=
      IsIso.of_isIso_comp_right ((P ⋙ F).map Δ) (PreservesPullback.iso (P ⋙ F) f f).hom
    have : IsIso Δ := isIso_of_mono_of_isIso_comp_map P F Δ
    have : Mono f := (pullback.isIso_diagonal_iff f).mp this
    exact isIso_of_mono_of_isIso_comp_map P F f⟩

/-- A functor `P : D ⥤ C` between Galois categories is exact if and only if `P ⋙ F` is a fiber
functor on `D` for every fiber functor `F : C ⥤ FintypeCat.{w}`. -/
theorem isExactFunctor_iff_forall_fiberFunctor_comp (P : D ⥤ C) :
    IsExactFunctor P ↔
      ∀ (F : C ⥤ FintypeCat.{w}) [FiberFunctor F], Nonempty (FiberFunctor (P ⋙ F)) := by
  refine ⟨fun _ F _ ↦ ⟨inferInstance⟩, fun h ↦ ?_⟩
  let F : C ⥤ FintypeCat.{w} :=
    CategoryTheory.GaloisCategory.getFiberFunctor C ⋙ FintypeCat.uSwitch.{u₂, w}
  obtain ⟨hPF⟩ := h F
  exact isExactFunctor_of_fiberFunctor_comp F

/-- A functor `P : D ⥤ C` between Galois categories is exact if and only if `P ⋙ F` is a fiber
functor on `D` for some fiber functor `F : C ⥤ FintypeCat.{w}`. -/
theorem isExactFunctor_iff_exists_fiberFunctor_comp (P : D ⥤ C) :
    IsExactFunctor P ↔
      ∃ (F : C ⥤ FintypeCat.{w}) (_ : FiberFunctor F), Nonempty (FiberFunctor (P ⋙ F)) := by
  refine ⟨fun _ ↦ ?_, fun ⟨F, _, ⟨_⟩⟩ ↦ isExactFunctor_of_fiberFunctor_comp F⟩
  let F : C ⥤ FintypeCat.{w} :=
    CategoryTheory.GaloisCategory.getFiberFunctor C ⋙ FintypeCat.uSwitch.{u₂, w}
  exact ⟨F, inferInstance, ⟨inferInstance⟩⟩

/-- Three-way equivalence characterizing exact functors `P : D ⥤ C` between Galois categories via
postcomposition with fiber functors into `FintypeCat.{w}`. -/
theorem tfae_isExactFunctor (P : D ⥤ C) :
    List.TFAE
      [IsExactFunctor P,
        ∀ (F : C ⥤ FintypeCat.{w}) [FiberFunctor F], Nonempty (FiberFunctor (P ⋙ F)),
        ∃ (F : C ⥤ FintypeCat.{w}) (_ : FiberFunctor F), Nonempty (FiberFunctor (P ⋙ F))] := by
  have h1 := isExactFunctor_iff_forall_fiberFunctor_comp.{u₁, u₂, u₃, u₄, w} P
  have h2 := isExactFunctor_iff_exists_fiberFunctor_comp.{u₁, u₂, u₃, u₄, w} P
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← h1, ← h2, iff_self, and_self]

namespace IsExactFunctor

/-- Every exact functor between Galois categories is conservative (reflects isomorphisms). -/
instance instReflectsIsomorphisms (P : D ⥤ C) [IsExactFunctor P] : P.ReflectsIsomorphisms where
  reflects {_ _} f _ :=
    let F := CategoryTheory.GaloisCategory.getFiberFunctor C
    have : IsIso ((P ⋙ F).map f) := F.map_isIso (P.map f)
    isIso_of_reflects_iso f (P ⋙ F)

/-- Every exact functor between Galois categories is faithful. -/
instance instFaithful (P : D ⥤ C) [IsExactFunctor P] : P.Faithful :=
  Functor.Faithful.of_comp P (CategoryTheory.GaloisCategory.getFiberFunctor C)

/-- Every exact functor between Galois categories reflects monomorphisms. -/
instance instReflectsMonomorphisms (P : D ⥤ C) [IsExactFunctor P] : P.ReflectsMonomorphisms :=
  Functor.reflectsMonomorphisms_of_faithful P

/-- Every exact functor between Galois categories reflects epimorphisms. -/
instance instReflectsEpimorphisms (P : D ⥤ C) [IsExactFunctor P] : P.ReflectsEpimorphisms :=
  Functor.reflectsEpimorphisms_of_faithful P

end IsExactFunctor

end Characterization

section GrothendieckIntertwining

variable {D : Type u₃} [Category.{u₄} D] {C : Type u₁} [Category.{u₂} C]

/-- Natural isomorphism intertwining Grothendieck's equivalences `functorToContAction F` and
`functorToContAction G` with restriction along `piOne P α`. -/
noncomputable def functorToContActionCompIso (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}}
    {G : D ⥤ FintypeCat.{w}} (α : P ⋙ F ≅ G) :
    P ⋙ functorToContAction F ≅
      functorToContAction G ⋙ ContAction.res FintypeCat.{w} (piOne P α) :=
  NatIso.ofComponents
    (fun Y ↦ ObjectProperty.isoMk _ (Action.mkIso (α.app Y) fun σ ↦
      FintypeCat.hom_ext _ _ fun (x : F.obj (P.obj Y)) ↦ by
        change α.hom.app Y (σ.asIso.hom.app (P.obj Y) x) =
          (piOne P α σ).asIso.hom.app Y (α.hom.app Y x)
        rw [piOne_hom_app_apply]
        have hinv : α.inv.app Y (α.hom.app Y x) = x :=
          FintypeCat.hom_inv_id_apply (α.app Y) x
        rw [hinv]))
    (fun {Y₁ Y₂} f ↦ by
      ext : 2
      exact α.hom.naturality f)

/-- Underlying finite-set map of `(functorToContActionCompIso P α).hom.app Y` is `α.hom.app Y`. -/
@[simp]
theorem functorToContActionCompIso_hom_app_hom_hom (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}}
    {G : D ⥤ FintypeCat.{w}} (α : P ⋙ F ≅ G) (Y : D) :
    ((functorToContActionCompIso P α).hom.app Y).hom.hom = α.hom.app Y := rfl

/-- Underlying finite-set map of `(functorToContActionCompIso P α).inv.app Y` is `α.inv.app Y`. -/
@[simp]
theorem functorToContActionCompIso_inv_app_hom_hom (P : D ⥤ C) {F : C ⥤ FintypeCat.{w}}
    {G : D ⥤ FintypeCat.{w}} (α : P ⋙ F ≅ G) (Y : D) :
    ((functorToContActionCompIso P α).inv.app Y).hom.hom = α.inv.app Y := rfl

end GrothendieckIntertwining

end PreGaloisCategory

namespace GaloisCategory

/-- Every exact functor `P : D ⥤ C` between Galois categories preserves intrinsic degrees. -/
@[simp, grind =]
theorem degree_obj {D : Type u₃} [Category.{u₄} D] [GaloisCategory D]
    {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (P : D ⥤ C) [IsExactFunctor P] (Y : D) :
    degree (P.obj Y) = degree Y := by
  let F := getFiberFunctor C
  rw [← card_fiber_eq_degree F (P.obj Y), ← card_fiber_eq_degree (P ⋙ F) Y]
  rfl

end GaloisCategory

/-! ### 3. Dictionary Between Exact Functors and Profinite Group Homomorphisms -/

namespace PreGaloisCategory

section Dictionary

variable {D : Type u₃} [Category.{u₄} D] [GaloisCategory D]
  {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

private theorem preservesIsConnected_iff_res (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    PreservesIsConnected P ↔
      PreservesIsConnected (ContAction.res FintypeCat.{w} (piOne P α)) := by
  let Φ_C := functorToContAction F
  let Φ_D := functorToContAction G
  let R := ContAction.res FintypeCat.{w} (piOne P α)
  let e := functorToContActionCompIso P α
  constructor
  · intro hP
    refine ⟨fun {W} _ ↦ ?_⟩
    let Y := Φ_D.objPreimage W
    let u : Φ_D.obj Y ≅ W := Φ_D.objObjPreimageIso W
    have : IsConnected (Φ_D.obj Y) := IsConnected.of_iso u.symm
    have : IsConnected Y := (Φ_D.isConnected_obj_iff Y).mp this
    have : IsConnected (P.obj Y) := @PreservesIsConnected.preserves _ _ _ _ P hP Y this
    have : IsConnected ((P ⋙ Φ_C).obj Y) :=
      show IsConnected (Φ_C.obj (P.obj Y)) from PreservesIsConnected.preserves
    have : IsConnected (R.obj (Φ_D.obj Y)) :=
      show IsConnected ((Φ_D ⋙ R).obj Y) from IsConnected.of_iso (e.app Y)
    exact IsConnected.of_iso (R.mapIso u)
  · intro hR
    refine ⟨fun {Y} _ ↦ ?_⟩
    have : IsConnected (Φ_D.obj Y) := PreservesIsConnected.preserves
    have : IsConnected ((Φ_D ⋙ R).obj Y) :=
      show IsConnected (R.obj (Φ_D.obj Y)) from
        @PreservesIsConnected.preserves _ _ _ _ R hR (Φ_D.obj Y) this
    have hPC : IsConnected (Φ_C.obj (P.obj Y)) :=
      show IsConnected ((P ⋙ Φ_C).obj Y) from IsConnected.of_iso (e.app Y).symm
    exact (Φ_C.isConnected_obj_iff (P.obj Y)).mp hPC

private theorem full_iff_full_res (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    P.Full ↔ (ContAction.res FintypeCat.{w} (piOne P α)).Full := by
  let Φ_C := functorToContAction F
  let Φ_D := functorToContAction G
  let R := ContAction.res FintypeCat.{w} (piOne P α)
  let e := functorToContActionCompIso P α
  constructor
  · intro hP
    refine ⟨fun {W₁ W₂} g ↦ ?_⟩
    let Y₁ := Φ_D.objPreimage W₁
    let Y₂ := Φ_D.objPreimage W₂
    let u₁ : Φ_D.obj Y₁ ≅ W₁ := Φ_D.objObjPreimageIso W₁
    let u₂ : Φ_D.obj Y₂ ≅ W₂ := Φ_D.objObjPreimageIso W₂
    let g' : Φ_C.obj (P.obj Y₁) ⟶ Φ_C.obj (P.obj Y₂) :=
      (e.app Y₁).hom ≫ R.map u₁.hom ≫ g ≫ R.map u₂.inv ≫ (e.app Y₂).inv
    obtain ⟨fC, hfC⟩ := Φ_C.map_surjective g'
    obtain ⟨fD, hfD⟩ := hP.map_surjective fC
    refine ⟨u₁.inv ≫ Φ_D.map fD ≫ u₂.hom, ?_⟩
    have hnat : R.map (Φ_D.map fD) =
        (e.app Y₁).inv ≫ Φ_C.map (P.map fD) ≫ (e.app Y₂).hom := by
      rw [Iso.eq_inv_comp]
      exact (e.hom.naturality fD).symm
    have hmap : R.map (Φ_D.map fD) = R.map u₁.hom ≫ g ≫ R.map u₂.inv := by
      rw [hnat, hfD, hfC]
      dsimp only [g']
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [R.map_comp, R.map_comp, hmap]
    have hu₁ : R.map u₁.inv ≫ R.map u₁.hom = 𝟙 _ := by rw [← R.map_comp, u₁.inv_hom_id, R.map_id]
    have hu₂ : R.map u₂.inv ≫ R.map u₂.hom = 𝟙 _ := by rw [← R.map_comp, u₂.inv_hom_id, R.map_id]
    rw [Category.assoc, Category.assoc, hu₂, Category.comp_id, ← Category.assoc, hu₁,
      Category.id_comp]
  · intro hR
    refine ⟨fun {Y₁ Y₂} g ↦ ?_⟩
    let gR : R.obj (Φ_D.obj Y₁) ⟶ R.obj (Φ_D.obj Y₂) :=
      (e.app Y₁).inv ≫ Φ_C.map g ≫ (e.app Y₂).hom
    obtain ⟨h, hh⟩ := hR.map_surjective gR
    obtain ⟨f, hf⟩ := Φ_D.map_surjective h
    refine ⟨f, Φ_C.map_injective ?_⟩
    have hnat : Φ_C.map (P.map f) ≫ (e.app Y₂).hom = (e.app Y₁).hom ≫ R.map (Φ_D.map f) :=
      e.hom.naturality f
    rw [← cancel_mono (e.app Y₂).hom, hnat, hf, hh]
    simp [gR]

/-- `piOne P α` is surjective if and only if `P` preserves connected objects. -/
theorem surjective_piOne_iff_preservesIsConnected (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    Function.Surjective (piOne P α) ↔ PreservesIsConnected P :=
  (ContAction.surjective_iff_preservesIsConnected_res.{w} (piOne P α)).trans
    (preservesIsConnected_iff_res P α).symm

/-- `piOne P α` is surjective if and only if `P` is full. -/
theorem surjective_piOne_iff_full (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    Function.Surjective (piOne P α) ↔ P.Full :=
  (ContAction.surjective_iff_full_res.{w} (piOne P α)).trans (full_iff_full_res P α).symm

/-- An exact functor `P : D ⥤ C` between Galois categories is full if and only if it preserves
connected objects. -/
theorem full_iff_preservesIsConnected (P : D ⥤ C) [IsExactFunctor P] :
    P.Full ↔ PreservesIsConnected P := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  exact (surjective_piOne_iff_full P (Iso.refl (P ⋙ F))).symm.trans
    (surjective_piOne_iff_preservesIsConnected P (Iso.refl (P ⋙ F)))

/-- Three-way equivalence characterizing surjectivity of `piOne P α` along `α : P ⋙ F ≅ G`. -/
theorem tfae_surjective_piOne (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    List.TFAE
      [Function.Surjective (piOne P α),
        PreservesIsConnected P,
        P.Full] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← surjective_piOne_iff_preservesIsConnected P α, ← surjective_piOne_iff_full P α,
    iff_self, and_self]

/-- `piOne P α` is injective if and only if every object `X : C` admits a monomorphism into
`P.obj Y` for some `Y : D`. -/
theorem injective_piOne_iff_forall_mono (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    Function.Injective (piOne P α) ↔
      ∀ X : C, ∃ (Y : D) (i : X ⟶ P.obj Y), Mono i := by
  rw [ContAction.injective_iff_forall_mono_res.{w} (piOne P α)]
  let Φ_C := functorToContAction F
  let Φ_D := functorToContAction G
  let R := ContAction.res FintypeCat.{w} (piOne P α)
  let e := functorToContActionCompIso P α
  constructor
  · intro h X
    obtain ⟨W, i_act, _⟩ := h (Φ_C.obj X)
    let Y := Φ_D.objPreimage W
    let u : Φ_D.obj Y ≅ W := Φ_D.objObjPreimageIso W
    let m : Φ_C.obj X ⟶ Φ_C.obj (P.obj Y) := i_act ≫ R.map u.inv ≫ (e.app Y).inv
    have hm : Mono m := mono_comp _ _
    obtain ⟨i, hi⟩ := Φ_C.map_surjective m
    exact ⟨Y, i, Φ_C.mono_of_mono_map (hi ▸ hm)⟩
  · intro h V
    let X := Φ_C.objPreimage V
    let uX : Φ_C.obj X ≅ V := Φ_C.objObjPreimageIso V
    obtain ⟨Y, i, _⟩ := h X
    exact ⟨Φ_D.obj Y, uX.inv ≫ Φ_C.map i ≫ (e.app Y).hom, mono_comp _ _⟩

/-- Every morphism `q : S₀ ⟶ X` from a Galois object `S₀` to a connected object `X` in a Galois
category exhibits `X` as the categorical quotient of `S₀` by the subgroup of `Aut S₀` over `X`. -/
private theorem nonempty_colimit_autOver_iso_of_isGalois {S₀ X : C} [IsGalois S₀] [IsConnected X]
    (q : S₀ ⟶ X) :
    ∃ H : Subgroup (Aut S₀),
      Nonempty (colimit (SingleObj.functor (Aut.toEnd.comp H.subtype)) ≅ X) := by
  let H : Subgroup (Aut S₀) :=
    { carrier := {σ : Aut S₀ | σ.asIso.hom ≫ q = q}
      one_mem' := Category.id_comp q
      mul_mem' := fun {σ τ} hσ hτ ↦ by
        change (τ.asIso.hom ≫ σ.asIso.hom) ≫ q = q
        rw [Category.assoc, hσ, hτ]
      inv_mem' := fun {σ} hσ ↦ by
        change σ.asIso.inv ≫ q = q
        rw [Iso.inv_comp_eq, hσ] }
  let J : SingleObj H ⥤ C := SingleObj.functor (Aut.toEnd.comp H.subtype)
  let cX : Cocone J :=
    { pt := X
      ι :=
        { app := fun _ ↦ q
          naturality := fun _ _ h ↦ h.property.trans (Category.comp_id q).symm } }
  let desc_q : colimit J ⟶ X := colimit.desc J cX
  have hfac : colimit.ι J (SingleObj.star H) ≫ desc_q = q := colimit.ι_desc cX (SingleObj.star H)
  let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
  have : Epi q := epi_of_nonempty_of_isConnected F₀ q
  have hsurj_q : Function.Surjective (F₀.map q) := surjective_on_fiber_of_epi F₀ q
  have hsurj : Function.Surjective (F₀.map desc_q) := fun x ↦ by
    obtain ⟨s, hs⟩ := hsurj_q x
    refine ⟨F₀.map (colimit.ι J (SingleObj.star H)) s, ?_⟩
    rw [← FintypeCat.comp_apply, ← F₀.map_comp, hfac, hs]
  have hinj : Function.Injective (F₀.map desc_q) := by
    let K := F₀ ⋙ FintypeCat.incl
    let hcK : IsColimit (K.mapCocone (colimit.cocone J)) :=
      isColimitOfPreserves K (colimit.isColimit J)
    let isoK : K.obj (colimit J) ≅ colimit (J ⋙ K) := preservesColimitIso K J
    intro c₁ c₂ hc
    obtain ⟨⟨⟩, s₁, hs₁⟩ := Types.jointly_surjective (J ⋙ K) hcK c₁
    obtain ⟨⟨⟩, s₂, hs₂⟩ := Types.jointly_surjective (J ⋙ K) hcK c₂
    let s₁' : F₀.obj S₀ := s₁
    let s₂' : F₀.obj S₀ := s₂
    have hs₁' : F₀.map (colimit.ι J (SingleObj.star H)) s₁' = c₁ := hs₁
    have hs₂' : F₀.map (colimit.ι J (SingleObj.star H)) s₂' = c₂ := hs₂
    rw [← hs₁', ← hs₂'] at hc ⊢
    have hqs : F₀.map q s₁' = F₀.map q s₂' := by
      simpa [← hfac] using hc
    obtain ⟨σ, hσ : F₀.map σ.asIso.hom s₁' = s₂'⟩ := MulAction.exists_smul_eq (Aut S₀) s₁' s₂'
    have hσH : σ ∈ H := by
      apply evaluation_injective_of_isConnected F₀ S₀ X s₁'
      change F₀.map (σ.asIso.hom ≫ q) s₁' = F₀.map q s₁'
      rw [F₀.map_comp, FintypeCat.comp_apply, hσ, hqs]
    have hcolim : colimit.ι (J ⋙ K) (SingleObj.star H) s₁' =
        colimit.ι (J ⋙ K) (SingleObj.star H) s₂' :=
      Types.colimit_sound (⟨σ, hσH⟩ : SingleObj.star H ⟶ SingleObj.star H) hσ
    apply isoK.toEquiv.injective
    have hι (s : F₀.obj S₀) :
        isoK.toEquiv (F₀.map (colimit.ι J (SingleObj.star H)) s) =
          colimit.ι (J ⋙ K) (SingleObj.star H) s :=
      ConcreteCategory.congr_hom (ι_preservesColimitIso_hom K J (SingleObj.star H)) s
    rw [hι s₁', hι s₂', hcolim]
  have : IsIso desc_q := (FiberFunctor.isIso_iff_bijective F₀ desc_q).mpr ⟨hinj, hsurj⟩
  exact ⟨H, ⟨asIso desc_q⟩⟩

/-- `piOne P α` is injective if and only if every connected `X : C` is a strong-epimorphic image of
a subobject of `P.obj Y` for some Galois object `Y : D`. -/
theorem injective_piOne_iff_forall_galois_subquotient (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    Function.Injective (piOne P α) ↔
      ∀ X : C, IsConnected X →
        ∃ (Y : D) (_ : IsGalois Y) (S : C) (i : S ⟶ P.obj Y) (q : S ⟶ X),
          Mono i ∧ StrongEpi q := by
  rw [ContAction.injective_iff_forall_galois_subquotient_res.{w} (piOne P α)]
  let Φ_C := functorToContAction F
  let Φ_D := functorToContAction G
  let R := ContAction.res FintypeCat.{w} (piOne P α)
  let e := functorToContActionCompIso P α
  constructor
  · intro h X hX
    have hXC : IsConnected (Φ_C.obj X) := (Φ_C.isConnected_obj_iff X).mpr hX
    obtain ⟨Y_act, hYgal, Z_act, i_act, q_act, _, _⟩ := h (Φ_C.obj X) hXC
    let Y := Φ_D.objPreimage Y_act
    let uY : Φ_D.obj Y ≅ Y_act := Φ_D.objObjPreimageIso Y_act
    have hY : IsGalois Y := (Φ_D.isGalois_obj_iff Y).mp (IsGalois.of_iso uY.symm)
    let S := Φ_C.objPreimage Z_act
    let uS : Φ_C.obj S ≅ Z_act := Φ_C.objObjPreimageIso Z_act
    let m : Φ_C.obj S ⟶ Φ_C.obj (P.obj Y) := uS.hom ≫ i_act ≫ R.map uY.inv ≫ (e.app Y).inv
    have hm : Mono m := mono_comp _ _
    obtain ⟨i, hi⟩ := Φ_C.map_surjective m
    obtain ⟨q, hq⟩ := Φ_C.map_surjective (uS.hom ≫ q_act)
    have hq_epi : Epi q := Φ_C.epi_of_epi_map (hq ▸ inferInstance)
    exact ⟨Y, hY, S, i, q, Φ_C.mono_of_mono_map (hi ▸ hm), GaloisCategory.strongEpi_of_epi q⟩
  · intro h W hW
    let X := Φ_C.objPreimage W
    let uX : Φ_C.obj X ≅ W := Φ_C.objObjPreimageIso W
    have hX : IsConnected X := (Φ_C.isConnected_obj_iff X).mp (IsConnected.of_iso uX.symm)
    obtain ⟨Y, _, S, i, q, _, hq⟩ := h X hX
    have : Epi q := hq.epi
    exact ⟨Φ_D.obj Y, (Φ_D.isGalois_obj_iff Y).mpr inferInstance, Φ_C.obj S,
      Φ_C.map i ≫ (e.app Y).hom, Φ_C.map q ≫ uX.hom, mono_comp _ _, inferInstance⟩

/-- `piOne P α` is injective if and only if every connected `X : C` is isomorphic to the quotient
by a finite group of automorphisms of a Galois subobject `S₀ ↪ P.obj Y` with `Y : D` Galois. -/
theorem injective_piOne_iff_forall_galois_quotient_subobject (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    Function.Injective (piOne P α) ↔
      ∀ X : C, IsConnected X →
        ∃ (Y : D) (_ : IsGalois Y) (S₀ : C) (_ : IsGalois S₀) (i : S₀ ⟶ P.obj Y)
          (H : Subgroup (Aut S₀)),
          Mono i ∧ Nonempty (colimit (SingleObj.functor (Aut.toEnd.comp H.subtype)) ≅ X) := by
  let φ := piOne P α
  let Φ_C := functorToContAction F
  let Φ_D := functorToContAction G
  let R := ContAction.res FintypeCat.{w} φ
  let e := functorToContActionCompIso P α
  refine ⟨fun hφ X hX ↦ ?_, fun h ↦ ?_⟩
  · have hXC : IsConnected (Φ_C.obj X) := (Φ_C.isConnected_obj_iff X).mpr hX
    obtain ⟨x⟩ := ((ContAction.isConnected_iff_isPretransitive (Φ_C.obj X)).mp hXC).1
    let U : OpenSubgroup (Aut F) := ⟨MulAction.stabilizer (Aut F) x,
      have : ContinuousSMul (Aut F) (Φ_C.obj X).obj.V := (Φ_C.obj X).property
      stabilizer_isOpen (Aut F) x⟩
    obtain ⟨N, hNle⟩ := ProfiniteGrp.exists_openNormalSubgroup_comap_le_of_injective hφ U
    let N_F : OpenNormalSubgroup (Aut F) :=
      { toOpenSubgroup := N.toOpenSubgroup.comap φ.toMonoidHom φ.continuous
        isNormal' := Subgroup.Normal.comap N.isNormal' φ.toMonoidHom }
    let Y_act : ContAction FintypeCat.{w} (Aut G) := ContAction.quotient.{w} N.toOpenSubgroup
    let Z_act : ContAction FintypeCat.{w} (Aut F) := ContAction.quotient.{w} N_F.toOpenSubgroup
    have : IsGalois Z_act := ContAction.isGalois_quotient_of_normal N_F
    let i_map : Aut F ⧸ N_F.toSubgroup → Aut G ⧸ N.toSubgroup :=
      Quotient.lift (fun σ ↦ (φ σ : Aut G ⧸ N.toSubgroup)) fun a b hab ↦
        Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
          have hmem : φ (a⁻¹ * b) ∈ N.toSubgroup := QuotientGroup.leftRel_apply.mp hab
          rwa [map_mul, _root_.map_inv] at hmem
    let f_raw : Z_act.obj.V ⟶ (R.obj Y_act).obj.V :=
      FintypeCat.homMk fun z ↦
        show (R.obj Y_act).obj.V from
          (ContAction.quotientEquiv.{w} N.toOpenSubgroup).symm
            (i_map (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup z))
    let i_act : Z_act ⟶ R.obj Y_act :=
      ObjectProperty.homMk
        { hom := f_raw
          comm := fun σ ↦ FintypeCat.hom_ext _ _ fun z ↦
            (ContAction.quotientEquiv.{w} N.toOpenSubgroup).injective <| by
              change ContAction.quotientEquiv.{w} N.toOpenSubgroup
                  ((ContAction.quotientEquiv.{w} N.toOpenSubgroup).symm
                    (i_map (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup (σ • z)))) =
                ContAction.quotientEquiv.{w} N.toOpenSubgroup
                  (φ σ • (ContAction.quotientEquiv.{w} N.toOpenSubgroup).symm
                    (i_map (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup z)))
              rw [Equiv.apply_symm_apply, ContAction.quotientEquiv_smul,
                ContAction.quotientEquiv_smul, Equiv.apply_symm_apply]
              obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
                (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup z)
              rw [← ha]
              change (φ (σ * a) : Aut G ⧸ N.toSubgroup) = φ σ • (φ a : Aut G ⧸ N.toSubgroup)
              rw [map_mul]
              rfl }
    have hi_mono : Mono i_act := by
      let F_A := forget₂ (ContAction FintypeCat.{w} (Aut F)) FintypeCat.{w}
      refine F_A.mono_of_mono_map (ConcreteCategory.mono_of_injective _ fun z₁ z₂ hz ↦ ?_)
      apply (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup).injective
      have hz' := (ContAction.quotientEquiv.{w} N.toOpenSubgroup).symm.injective hz
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
        (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup z₁)
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective
        (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup z₂)
      rw [← ha, ← hb] at hz' ⊢
      change (φ a : Aut G ⧸ N.toSubgroup) = (φ b : Aut G ⧸ N.toSubgroup) at hz'
      rw [QuotientGroup.eq, ← _root_.map_inv, ← map_mul] at hz'
      exact QuotientGroup.eq.mpr hz'
    let q_map : Aut F ⧸ N_F.toSubgroup → Aut F ⧸ U.toSubgroup :=
      Quotient.lift (fun σ ↦ (σ : Aut F ⧸ U.toSubgroup)) fun a b hab ↦
        Quotient.sound <| QuotientGroup.leftRel_apply.mpr <|
          hNle (QuotientGroup.leftRel_apply.mp hab)
    let q_U : Z_act ⟶ ContAction.quotient.{w} U :=
      ObjectProperty.homMk
        { hom := FintypeCat.homMk fun z ↦
            (ContAction.quotientEquiv.{w} U).symm
              (q_map (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup z))
          comm := fun σ ↦ FintypeCat.hom_ext _ _ fun z ↦
            (ContAction.quotientEquiv.{w} U).injective <| by
              change ContAction.quotientEquiv.{w} U
                  ((ContAction.quotientEquiv.{w} U).symm
                    (q_map (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup (σ • z)))) =
                ContAction.quotientEquiv.{w} U
                  (σ • (ContAction.quotientEquiv.{w} U).symm
                    (q_map (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup z)))
              rw [Equiv.apply_symm_apply, ContAction.quotientEquiv_smul,
                ContAction.quotientEquiv_smul, Equiv.apply_symm_apply]
              obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
                (ContAction.quotientEquiv.{w} N_F.toOpenSubgroup z)
              rw [← ha]
              rfl }
    let Y := Φ_D.objPreimage Y_act
    let uY : Φ_D.obj Y ≅ Y_act := Φ_D.objObjPreimageIso Y_act
    have hY : IsGalois Y := (Φ_D.isGalois_obj_iff Y).mp (IsGalois.of_iso uY.symm)
    let S₀ := Φ_C.objPreimage Z_act
    let uS : Φ_C.obj S₀ ≅ Z_act := Φ_C.objObjPreimageIso Z_act
    have hS₀ : IsGalois S₀ := (Φ_C.isGalois_obj_iff S₀).mp (IsGalois.of_iso uS.symm)
    let m : Φ_C.obj S₀ ⟶ Φ_C.obj (P.obj Y) := uS.hom ≫ i_act ≫ R.map uY.inv ≫ (e.app Y).inv
    have hm : Mono m := mono_comp _ _
    obtain ⟨i, hi⟩ := Φ_C.map_surjective m
    obtain ⟨q, _⟩ := Φ_C.map_surjective
      (uS.hom ≫ q_U ≫ (ContAction.isoQuotientStabilizer (Φ_C.obj X) x).inv)
    obtain ⟨H, hH⟩ := nonempty_colimit_autOver_iso_of_isGalois q
    exact ⟨Y, hY, S₀, hS₀, i, H, Φ_C.mono_of_mono_map (hi ▸ hm), hH⟩
  · rw [injective_piOne_iff_forall_galois_subquotient P α]
    intro X hX
    obtain ⟨Y, hY, S₀, hS₀, i, H, hi, ⟨u⟩⟩ := h X hX
    let J : SingleObj H ⥤ C := SingleObj.functor (Aut.toEnd.comp H.subtype)
    let q : S₀ ⟶ X := colimit.ι J (SingleObj.star H) ≫ u.hom
    have : Epi q := epi_of_nonempty_of_isConnected F q
    exact ⟨Y, hY, S₀, i, q, hi, GaloisCategory.strongEpi_of_epi q⟩

/-- Five-way equivalence characterizing injectivity of `piOne P α` along `α : P ⋙ F ≅ G`. -/
theorem tfae_injective_piOne (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    List.TFAE
      [Function.Injective (piOne P α),
        Topology.IsClosedEmbedding (piOne P α),
        ∀ X : C, ∃ (Y : D) (i : X ⟶ P.obj Y), Mono i,
        ∀ X : C, IsConnected X →
          ∃ (Y : D) (_ : IsGalois Y) (S : C) (i : S ⟶ P.obj Y) (q : S ⟶ X),
            Mono i ∧ StrongEpi q,
        ∀ X : C, IsConnected X →
          ∃ (Y : D) (_ : IsGalois Y) (S₀ : C) (_ : IsGalois S₀) (i : S₀ ⟶ P.obj Y)
            (H : Subgroup (Aut S₀)),
            Mono i ∧ Nonempty (colimit (SingleObj.functor (Aut.toEnd.comp H.subtype)) ≅ X)] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← injective_piOne_iff_isClosedEmbedding P α, ← injective_piOne_iff_forall_mono P α,
    ← injective_piOne_iff_forall_galois_subquotient P α,
    ← injective_piOne_iff_forall_galois_quotient_subobject P α, iff_self, and_self]

/-- Given a path `α : P ⋙ F ≅ G` between fiber functors on Galois categories, `P : D ⥤ C` is an
equivalence of categories if and only if `piOne P α` is bijective. -/
theorem isEquivalence_iff_bijective_piOne (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    P.IsEquivalence ↔ Function.Bijective (piOne P α) := by
  rw [← ContAction.isEquivalence_res_iff_bijective.{w} (piOne P α)]
  let Φ_C := functorToContAction F
  let Φ_D := functorToContAction G
  let R := ContAction.res FintypeCat.{w} (piOne P α)
  let e := functorToContActionCompIso P α
  constructor
  · intro _
    have : (Φ_D ⋙ R).IsEquivalence := Functor.isEquivalence_of_iso e
    exact Functor.isEquivalence_of_comp_left Φ_D R
  · intro _
    have : (P ⋙ Φ_C).IsEquivalence := Functor.isEquivalence_of_iso e.symm
    exact Functor.isEquivalence_of_comp_right P Φ_C

/-- Topological group isomorphism `Aut F ≃ₜ* Aut G` induced by an equivalence `P : D ⥤ C` of
Galois categories and a path `α : P ⋙ F ≅ G`. -/
noncomputable def piOneContinuousMulEquiv (P : D ⥤ C) [P.IsEquivalence]
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) : Aut F ≃ₜ* Aut G :=
  let e_mul : Aut F ≃* Aut G :=
    MulEquiv.ofBijective (piOne P α).toMonoidHom
      ((isEquivalence_iff_bijective_piOne P α).mp inferInstance)
  { e_mul with
    continuous_toFun := (piOne P α).continuous
    continuous_invFun :=
      (piOne P α).continuous.continuous_symm_of_equiv_compact_to_t2 (f := e_mul.toEquiv) }

/-- Applying `piOneContinuousMulEquiv P α` agrees with `piOne P α`. -/
@[simp, grind =]
theorem piOneContinuousMulEquiv_apply (P : D ⥤ C) [P.IsEquivalence]
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) (σ : Aut F) :
    piOneContinuousMulEquiv P α σ = piOne P α σ := rfl

/-- Coercing `piOneContinuousMulEquiv P α` to a continuous monoid homomorphism recovers
`piOne P α`. -/
@[simp]
theorem toContinuousMonoidHom_piOneContinuousMulEquiv (P : D ⥤ C) [P.IsEquivalence]
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    (piOneContinuousMulEquiv P α : Aut F →ₜ* Aut G) = piOne P α := by
  ext σ
  rfl

end Dictionary

section SplitTrivialHelper

variable {D : Type u₃} [Category.{u₄} D] {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

private theorem isSplitTrivial_obj_iff_forall_piOne_smul_eq (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F]
    (α : P ⋙ F ≅ G) (Y : D) :
    IsSplitTrivial (P.obj Y) ↔ ∀ (σ : Aut F) (y : G.obj Y), piOne P α σ • y = y := by
  rw [isSplitTrivial_iff_forall_aut_smul_eq F (P.obj Y)]
  constructor
  · intro h σ y
    have hy : α.hom.app Y (α.inv.app Y y) = y := FintypeCat.inv_hom_id_apply (α.app Y) y
    rw [← hy, piOne_smul_hom_app, h σ (α.inv.app Y y)]
  · intro h σ x
    have h1 := h σ (α.hom.app Y x)
    rw [piOne_smul_hom_app] at h1
    exact (FintypeCat.equivEquivIso.symm (α.app Y)).injective h1

end SplitTrivialHelper

section TrivialityDictionary

variable {D : Type u₃} [Category.{u₄} D] [GaloisCategory D]
  {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- `piOne P α = 1` if and only if `P.obj Y` is split-trivial in `C` for every `Y : D`. -/
theorem piOne_eq_one_iff_forall_isSplitTrivial (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    piOne P α = 1 ↔ ∀ Y : D, IsSplitTrivial (P.obj Y) := by
  rw [ContAction.eq_one_iff_forall_res_smul_eq.{w} (piOne P α)]
  let Φ_D := functorToContAction G
  let F_D := forget₂ (ContAction FintypeCat.{w} (Aut G)) FintypeCat.{w}
  constructor
  · intro h Y
    exact (isSplitTrivial_obj_iff_forall_piOne_smul_eq P α Y).mpr fun σ y ↦ h (Φ_D.obj Y) σ y
  · intro h W σ w
    let Y := Φ_D.objPreimage W
    let u : Φ_D.obj Y ≅ W := Φ_D.objObjPreimageIso W
    let y₀ : G.obj Y := u.inv.hom.hom w
    have hy : piOne P α σ • y₀ = y₀ :=
      (isSplitTrivial_obj_iff_forall_piOne_smul_eq P α Y).mp (h Y) σ y₀
    have hcomm : u.hom.hom.hom (piOne P α σ • y₀) = piOne P α σ • u.hom.hom.hom y₀ :=
      ConcreteCategory.congr_hom (u.hom.hom.comm (piOne P α σ)) y₀
    have hinv : u.hom.hom.hom y₀ = w := FintypeCat.inv_hom_id_apply (F_D.mapIso u) w
    rw [hy, hinv] at hcomm
    exact hcomm.symm

/-- `piOne P α = 1` if and only if `P.obj Y` is split-trivial for every connected `Y : D`. -/
theorem piOne_eq_one_iff_forall_isConnected_isSplitTrivial (P : D ⥤ C)
    {F : C ⥤ FintypeCat.{w}} {G : D ⥤ FintypeCat.{w}} [FiberFunctor F] [FiberFunctor G]
    (α : P ⋙ F ≅ G) :
    piOne P α = 1 ↔ ∀ Y : D, IsConnected Y → IsSplitTrivial (P.obj Y) := by
  rw [ContAction.eq_one_iff_forall_isConnected_res_smul_eq.{w} (piOne P α)]
  let Φ_D := functorToContAction G
  let F_D := forget₂ (ContAction FintypeCat.{w} (Aut G)) FintypeCat.{w}
  constructor
  · intro h Y hY
    have hYD : IsConnected (Φ_D.obj Y) := (Φ_D.isConnected_obj_iff Y).mpr hY
    exact (isSplitTrivial_obj_iff_forall_piOne_smul_eq P α Y).mpr fun σ y ↦ h (Φ_D.obj Y) hYD σ y
  · intro h W hW σ w
    let Y := Φ_D.objPreimage W
    let u : Φ_D.obj Y ≅ W := Φ_D.objObjPreimageIso W
    have hY : IsConnected Y := (Φ_D.isConnected_obj_iff Y).mp (IsConnected.of_iso u.symm)
    let y₀ : G.obj Y := u.inv.hom.hom w
    have hy : piOne P α σ • y₀ = y₀ :=
      (isSplitTrivial_obj_iff_forall_piOne_smul_eq P α Y).mp (h Y hY) σ y₀
    have hcomm : u.hom.hom.hom (piOne P α σ • y₀) = piOne P α σ • u.hom.hom.hom y₀ :=
      ConcreteCategory.congr_hom (u.hom.hom.comm (piOne P α σ)) y₀
    have hinv : u.hom.hom.hom y₀ = w := FintypeCat.inv_hom_id_apply (F_D.mapIso u) w
    rw [hy, hinv] at hcomm
    exact hcomm.symm

end TrivialityDictionary

/-! ### 4. Exactness Criterion for Sequences of Fundamental Groups -/

section ExactSequence

variable {E : Type u₅} [Category.{u₆} E] [GaloisCategory E]
  {D : Type u₃} [Category.{u₄} D]
  {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

private theorem nonempty_top_hom_iff_exists_aut_fixed (F_C : C ⥤ FintypeCat.{w}) [FiberFunctor F_C]
    (X : C) :
    Nonempty (⊤_ C ⟶ X) ↔ ∃ x : F_C.obj X, ∀ σ : Aut F_C, σ • x = x := by
  let H := functorToAction F_C
  let hU : Unique (F_C.obj (⊤_ C)) :=
    Types.isTerminalEquivUnique _
      (IsTerminal.isTerminalObj (F_C ⋙ FintypeCat.incl) (⊤_ C) terminalIsTerminal)
  constructor
  · rintro ⟨f⟩
    refine ⟨F_C.map f hU.default, fun σ ↦ ?_⟩
    rw [mulAction_naturality, hU.uniq (σ • hU.default)]
  · rintro ⟨x, hx⟩
    let g : H.obj (⊤_ C) ⟶ H.obj X :=
      { hom := FintypeCat.homMk fun _ ↦ x
        comm := fun σ ↦ FintypeCat.hom_ext _ _ fun _ ↦ (hx σ).symm }
    obtain ⟨f, _⟩ := H.map_surjective g
    exact ⟨f⟩

/-- Along fiber-functor paths `α : P ⋙ F_C ≅ F_D` and `β : Q ⋙ F_D ≅ F_E`, the composite
`(piOne Q β).comp (piOne P α)` is trivial if and only if `P.obj (Q.obj Z)` is split-trivial in `C`
for every `Z : E`. -/
theorem comp_piOne_eq_one_iff_forall_isSplitTrivial (Q : E ⥤ D) (P : D ⥤ C)
    {F_C : C ⥤ FintypeCat.{w}} {F_D : D ⥤ FintypeCat.{w}} {F_E : E ⥤ FintypeCat.{w}}
    [FiberFunctor F_C] [FiberFunctor F_E]
    (α : P ⋙ F_C ≅ F_D) (β : Q ⋙ F_D ≅ F_E) :
    (piOne Q β).comp (piOne P α) = 1 ↔ ∀ Z : E, IsSplitTrivial (P.obj (Q.obj Z)) := by
  rw [← piOne_comp Q P α β, piOne_eq_one_iff_forall_isSplitTrivial]
  rfl

variable [GaloisCategory D] in
/-- For functors `Q : E ⥤ D` and `P : D ⥤ C` between Galois categories equipped with fiber-functor
paths `α : P ⋙ F_C ≅ F_D` and `β : Q ⋙ F_D ≅ F_E` satisfying `(piOne Q β).comp (piOne P α) = 1`,
exactness `(piOne P α).range = (piOne Q β).ker` holds if and only if every connected `Y : D`
admitting a global section `⊤_ C ⟶ P.obj Y` embeds monomorphically into `Q.obj Z` for some
`Z : E`. -/
theorem range_piOne_eq_ker_piOne_iff (Q : E ⥤ D) (P : D ⥤ C)
    {F_C : C ⥤ FintypeCat.{w}} {F_D : D ⥤ FintypeCat.{w}} {F_E : E ⥤ FintypeCat.{w}}
    [FiberFunctor F_C] [FiberFunctor F_D] [FiberFunctor F_E]
    (α : P ⋙ F_C ≅ F_D) (β : Q ⋙ F_D ≅ F_E)
    (hcomp : (piOne Q β).comp (piOne P α) = 1) :
    (piOne P α).toMonoidHom.range = (piOne Q β).toMonoidHom.ker ↔
      ∀ Y : D, IsConnected Y → Nonempty (⊤_ C ⟶ P.obj Y) →
        ∃ (Z : E) (i : Y ⟶ Q.obj Z), Mono i := by
  rw [ContAction.range_eq_ker_iff_forall_isConnected_mono_res.{w} (piOne P α) (piOne Q β) hcomp]
  let Φ_D := functorToContAction F_D
  let Φ_E := functorToContAction F_E
  let R_Q := ContAction.res FintypeCat.{w} (piOne Q β)
  let e_Q := functorToContActionCompIso Q β
  have hfixed_iff (Y : D) :
      Nonempty (⊤_ C ⟶ P.obj Y) ↔ ∃ y : F_D.obj Y, ∀ σ : Aut F_C, piOne P α σ • y = y := by
    rw [nonempty_top_hom_iff_exists_aut_fixed F_C (P.obj Y)]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨α.hom.app Y x, fun σ ↦ ?_⟩
      rw [piOne_smul_hom_app, hx σ]
    · rintro ⟨y, hy⟩
      refine ⟨α.inv.app Y y, fun σ ↦ ?_⟩
      apply (FintypeCat.equivEquivIso.symm (α.app Y)).injective
      change α.hom.app Y (σ • (show F_C.obj (P.obj Y) from α.inv.app Y y)) =
        α.hom.app Y (α.inv.app Y y)
      have hy' : α.hom.app Y (α.inv.app Y y) = y := FintypeCat.inv_hom_id_apply (α.app Y) y
      rw [← piOne_smul_hom_app, hy', hy σ]
  constructor
  · intro h Y hY hsec
    have hYD : IsConnected (Φ_D.obj Y) := (Φ_D.isConnected_obj_iff Y).mpr hY
    obtain ⟨W, i_act, _⟩ := h (Φ_D.obj Y) hYD ((hfixed_iff Y).mp hsec)
    let Z := Φ_E.objPreimage W
    let uZ : Φ_E.obj Z ≅ W := Φ_E.objObjPreimageIso W
    let m : Φ_D.obj Y ⟶ Φ_D.obj (Q.obj Z) := i_act ≫ R_Q.map uZ.inv ≫ (e_Q.app Z).inv
    have hm : Mono m := mono_comp _ _
    obtain ⟨i, hi⟩ := Φ_D.map_surjective m
    exact ⟨Z, i, Φ_D.mono_of_mono_map (hi ▸ hm)⟩
  · intro h V hV ⟨v, hv⟩
    let Y := Φ_D.objPreimage V
    let uY : Φ_D.obj Y ≅ V := Φ_D.objObjPreimageIso V
    have hY : IsConnected Y := (Φ_D.isConnected_obj_iff Y).mp (IsConnected.of_iso uY.symm)
    have hsec : Nonempty (⊤_ C ⟶ P.obj Y) := by
      let y₀ : F_D.obj Y := uY.inv.hom.hom v
      refine (hfixed_iff Y).mpr ⟨y₀, fun σ ↦ ?_⟩
      have hcomm : (uY.inv.hom.hom (piOne P α σ • v) : F_D.obj Y) = piOne P α σ • y₀ :=
        ConcreteCategory.congr_hom (uY.inv.hom.comm (piOne P α σ)) v
      rw [← hcomm, hv σ]
    obtain ⟨Z, i, _⟩ := h Y hY hsec
    exact ⟨Φ_E.obj Z, uY.inv ≫ Φ_D.map i ≫ (e_Q.app Z).hom, mono_comp _ _⟩

end ExactSequence

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private abbrev Z2Grp : Type := Multiplicative (ZMod 2)

private local instance instFiniteZ2Grp : Finite Z2Grp :=
  Finite.of_equiv (ZMod 2) Multiplicative.ofAdd

private local instance instTopologicalSpaceZ2Grp : TopologicalSpace Z2Grp := ⊥

private local instance instDiscreteTopologyZ2Grp : DiscreteTopology Z2Grp := ⟨rfl⟩

private local instance instIsTopologicalGroupZ2Grp : IsTopologicalGroup Z2Grp := ⟨⟩

private local instance instCompactSpaceZ2Grp : CompactSpace Z2Grp := Finite.compactSpace

private theorem one_ne_gen_z2Grp : (1 : Z2Grp) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by
  decide

private theorem nontrivial_z2Grp : Nontrivial Z2Grp :=
  ⟨1, Multiplicative.ofAdd (1 : ZMod 2), one_ne_gen_z2Grp⟩

/-- Positive `[Nontrivial]` witness: restriction along `Z2 →ₜ* Z2 × Z2` is an exact functor
between nontrivial Galois categories that is not an equivalence of categories. -/
theorem exists_nontrivial_isExactFunctor_not_isEquivalence :
    ∃ (G H : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (_ : Nontrivial G)
      (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (_ : TotallyDisconnectedSpace H) (_ : Nontrivial H)
      (P : ContAction FintypeCat.{w} H ⥤ ContAction FintypeCat.{w} G),
      IsExactFunctor P ∧ ¬ P.IsEquivalence := by
  have hnt : Nontrivial Z2Grp := nontrivial_z2Grp
  let φ : Z2Grp →ₜ* Z2Grp × Z2Grp := ContinuousMonoidHom.inl Z2Grp Z2Grp
  have hnsurj : ¬ Function.Surjective φ := fun hsurj ↦ by
    obtain ⟨x, hx⟩ := hsurj (1, Multiplicative.ofAdd (1 : ZMod 2))
    have hx' : (x, (1 : Z2Grp)) = (1, Multiplicative.ofAdd (1 : ZMod 2)) := hx
    have h2 : (1 : Z2Grp) = Multiplicative.ofAdd (1 : ZMod 2) := (Prod.mk.inj hx').2
    exact one_ne_gen_z2Grp h2
  refine ⟨Z2Grp, Z2Grp × Z2Grp, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hnt, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ContAction.res FintypeCat.{w} φ, inferInstance, ?_⟩
  rw [ContAction.isEquivalence_res_iff_bijective.{w} φ]
  exact fun hbij ↦ hnsurj hbij.2

/-- Negative `[Nontrivial]` witness: the diagonal binary-coproduct endofunctor `X ↦ X ⨿ X` on the
nontrivial Galois category `Action FintypeCat.{0} (Equiv.Perm (Fin 3))` is not exact because it
doubles intrinsic degrees (`degree (⊤_ ⨿ ⊤_) = 2 ≠ 1`). -/
theorem exists_nontrivial_not_isExactFunctor :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : GaloisCategory C)
      (X : C) (_ : Nontrivial (X ⟶ X)) (P : C ⥤ C),
      ¬ IsExactFunctor P := by
  let C := Action FintypeCat.{0} (Equiv.Perm (Fin 3))
  let X : C := GaloisCategory.trivTwoPermThreeAction
  let swapHom : X ⟶ X :=
    { hom := FintypeCat.homMk (Equiv.swap (0 : Fin 2) 1)
      comm := fun _ ↦ rfl }
  have hne : (𝟙 X : X ⟶ X) ≠ swapHom := fun h ↦ by
    have h0 : (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 :=
      ConcreteCategory.congr_hom (congrArg Action.Hom.hom h) (0 : Fin 2)
    exact absurd h0 (by decide)
  have hntHom : Nontrivial (X ⟶ X) := ⟨𝟙 X, swapHom, hne⟩
  let P : C ⥤ C :=
    { obj := fun A ↦ A ⨿ A
      map := fun f ↦ coprod.map f f
      map_id := fun _ ↦ coprod.hom_ext (by simp) (by simp)
      map_comp := fun _ _ ↦ coprod.hom_ext (by simp) (by simp) }
  refine ⟨C, inferInstance, inferInstance, X, hntHom, P, fun hExact ↦ ?_⟩
  have hdeg : GaloisCategory.degree (P.obj (⊤_ C)) = GaloisCategory.degree (⊤_ C) :=
    @GaloisCategory.degree_obj C _ _ C _ _ P hExact (⊤_ C)
  have hdeg2 : GaloisCategory.degree (P.obj (⊤_ C)) = 2 := by
    change GaloisCategory.degree ((⊤_ C) ⨿ (⊤_ C)) = 2
    rw [GaloisCategory.degree_coprod, GaloisCategory.degree_top]
  rw [hdeg2, GaloisCategory.degree_top] at hdeg
  exact absurd hdeg (by decide)

end Witnesses

end PreGaloisCategory

end CategoryTheory

end
