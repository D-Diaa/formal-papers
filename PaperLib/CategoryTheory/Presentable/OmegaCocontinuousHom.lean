/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Presentable.OmegaCocontinuous

/-!
# Universe Smallness for $\omega$-Cocontinuous Natural Transformations

We prove, unconditionally under standard Lean axioms, that every natural transformation `α : F ⟶ G`
between `k`-ary $\omega$-cocontinuous functors
`F, G : CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)` is uniquely determined
by its components at finite-cardinal tuples `fun i ↦ ULift.{u} (Fin (n i))` (`hom_ext_fin`), and
deduce that the morphism type `F ⟶ G` is `u`-small (`instSmallHom`, `instSmallHomUnary`).

## Main definitions

- `PaperLib.CategoryTheory.OmegaCocontFunctor.finRestrict`: restriction of a natural transformation
  `α : F ⟶ G` to finite-cardinal tuples `fun i ↦ ULift.{u} (Fin (n i))`.

## Main results

- `PaperLib.CategoryTheory.OmegaCocontFunctor.exists_fin_factorization`: every element
  `x : F.obj A` factors through some finite-cardinal tuple `fun i ↦ ULift.{u} (Fin (n i))`.
- `PaperLib.CategoryTheory.OmegaCocontFunctor.finRestrict_def`,
  `PaperLib.CategoryTheory.OmegaCocontFunctor.finRestrict_id`,
  `PaperLib.CategoryTheory.OmegaCocontFunctor.finRestrict_comp`,
  `PaperLib.CategoryTheory.OmegaCocontFunctor.finRestrict_eq_iff`: unfolding, identity,
  composition, and equality lemmas for `finRestrict`.
- `PaperLib.CategoryTheory.OmegaCocontFunctor.hom_ext_fin`: finite-cardinal extensionality for
  morphisms `α, β : F ⟶ G`.
- `PaperLib.CategoryTheory.OmegaCocontFunctor.finRestrict_injective`: injectivity of
  `finRestrict`.
- `PaperLib.CategoryTheory.OmegaCocontFunctor.instSmallHom`,
  `PaperLib.CategoryTheory.OmegaCocontFunctor.instSmallHomUnary`: `Small.{u} (F ⟶ G)` instances for
  `k`-ary and unary $\omega$-cocontinuous functors on `Type u`.

## References

* [J. Adámek and J. Rosický, *Locally presentable and accessible categories*][Adamek_Rosicky_1994]
  (1994), London Mathematical Society Lecture Note Series 189, xiv+316, Chapters 1–2,
  doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2, MR1294136.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics 50, Chapter 2, Section 2.13, ISBN 0-521-44178-1.

## Tags

category theory, locally presentable category, filtered colimit, omega-cocontinuous functor,
smallness, natural transformation
-/

public section

open CategoryTheory Limits ConcreteCategory

namespace PaperLib.CategoryTheory.OmegaCocontFunctor

universe u

section FinTupleColimit

private structure FinsetTupleIdx {k : ℕ} (A : Fin k → Type u) : Type u where
  sets : ∀ i : Fin k, Finset (A i)

private instance instCategoryFinsetTupleIdx {k : ℕ} (A : Fin k → Type u) :
    Category.{0, u} (FinsetTupleIdx A) where
  Hom s t := PLift (∀ i : Fin k, s.sets i ≤ t.sets i)
  id _ := ⟨fun _ ↦ le_rfl⟩
  comp f g := ⟨fun i ↦ (f.down i).trans (g.down i)⟩

private instance instIsFilteredFinsetTupleIdx {k : ℕ} (A : Fin k → Type u) :
    IsFiltered (FinsetTupleIdx A) where
  cocone_objs s t := by
    classical
    exact ⟨⟨fun i ↦ s.sets i ∪ t.sets i⟩, ⟨fun _ ↦ Finset.subset_union_left⟩,
      ⟨fun _ ↦ Finset.subset_union_right⟩, ⟨⟩⟩
  cocone_maps {_ _} _ _ := ⟨_, ⟨fun _ ↦ le_rfl⟩, rfl⟩
  nonempty := ⟨⟨fun _ ↦ ∅⟩⟩

private def finsetTupleDiagram {k : ℕ} (A : Fin k → Type u) :
    FinsetTupleIdx A ⥤ (Fin k → Type u) where
  obj s i := ↥(s.sets i : Set (A i))
  map f i := ↾fun a ↦ ⟨a.1, f.down i a.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def finsetTupleCocone {k : ℕ} (A : Fin k → Type u) :
    Cocone (finsetTupleDiagram A) where
  pt := A
  ι :=
    { app s i := ↾(Subtype.val : ↥(s.sets i : Set (A i)) → A i)
      naturality _ _ _ := rfl }

private def evalCocone {k : ℕ} {A : Fin k → Type u}
    (s : Cocone (finsetTupleDiagram A)) (i : Fin k) :
    Cocone (finsetTupleDiagram A ⋙ Pi.eval (fun _ : Fin k ↦ Type u) i) where
  pt := s.pt i
  ι :=
    { app j := s.ι.app j i
      naturality _ _ u := (congrFun (s.w u) i).trans (Category.comp_id _).symm }

private noncomputable def isColimitFinsetTupleCocone {k : ℕ} (A : Fin k → Type u) :
    IsColimit (finsetTupleCocone A) := by
  have hc : ∀ i : Fin k,
      IsColimit ((Pi.eval (fun _ : Fin k ↦ Type u) i).mapCocone (finsetTupleCocone A)) := by
    intro i
    refine Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun s a₁ a₂ hab ↦ ?_
    · classical
      let x' : A i := x
      let s₀ : FinsetTupleIdx A := ⟨fun j ↦ if h : j = i then {h ▸ x'} else ∅⟩
      refine ⟨s₀, ⟨x', ?_⟩, rfl⟩
      dsimp [s₀]
      simp
    · exact ⟨s, ⟨fun _ ↦ le_rfl⟩, Subtype.ext hab⟩
  exact
    { desc s i := (hc i).desc (evalCocone s i)
      fac s j := funext fun i ↦ (hc i).fac (evalCocone s i) j
      uniq s m hm := funext fun i ↦
        (hc i).uniq (evalCocone s i) (m i) fun j ↦ congrFun (hm j) i }

end FinTupleColimit

section FiniteDeterminationAndSmall

variable {k : ℕ}

/-- Every element `x : F.obj A` of a `k`-ary $\omega$-cocontinuous functor
`F : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)` factors through a
finite-cardinal tuple `fun i ↦ ULift.{u} (Fin (n i))`. -/
theorem exists_fin_factorization
    (F : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
    (A : Fin k → Type u) (x : F.obj A) :
    ∃ (n : Fin k → ℕ) (φ : (fun i ↦ ULift.{u} (Fin (n i))) ⟶ A)
      (y : F.obj (fun i ↦ ULift.{u} (Fin (n i)))), F.map φ y = x := by
  have : PreservesFilteredColimitsOfSize.{0, u} F.toFunctor :=
    preservesFilteredColimitsOfSize_of_univLE.{u, u, 0, u} F.toFunctor
  have hF := isColimitOfPreserves F.toFunctor (isColimitFinsetTupleCocone A)
  obtain ⟨s, x₀, hx₀⟩ := Types.jointly_surjective_of_isColimit hF
    (x : (F.toFunctor.mapCocone (finsetTupleCocone A)).pt)
  let n : Fin k → ℕ := fun i ↦ (s.sets i).card
  let e : ∀ i : Fin k, ↥(s.sets i : Set (A i)) ≃ ULift.{u} (Fin (n i)) :=
    fun i ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe (s.sets i))).trans Equiv.ulift.symm
  let ψ : (finsetTupleDiagram A).obj s ⟶ (fun i ↦ ULift.{u} (Fin (n i))) :=
    fun i ↦ ↾(e i)
  let φ : (fun i ↦ ULift.{u} (Fin (n i))) ⟶ A :=
    fun i ↦ ↾fun z ↦ ((e i).symm z).1
  have hcomp : ψ ≫ φ = (finsetTupleCocone A).ι.app s := by
    funext i
    ext a
    exact congrArg Subtype.val ((e i).symm_apply_apply a)
  refine ⟨n, φ, F.map ψ x₀, ?_⟩
  have hmap : F.map φ (F.map ψ x₀) = F.map (ψ ≫ φ) x₀ := by
    rw [F.map_comp]; rfl
  rw [hmap, hcomp]
  exact hx₀

/-- Finite-cardinal restriction of a natural transformation `α : F ⟶ G`. -/
@[expose] def finRestrict
    {F G : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    (α : F ⟶ G) (n : Fin k → ℕ) (y : F.obj (fun i ↦ ULift.{u} (Fin (n i)))) :
    G.obj (fun i ↦ ULift.{u} (Fin (n i))) :=
  α.app (fun i ↦ ULift.{u} (Fin (n i))) y

/-- Definitional unfolding of `PaperLib.CategoryTheory.OmegaCocontFunctor.finRestrict`. -/
theorem finRestrict_def
    {F G : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    (α : F ⟶ G) :
    finRestrict α = fun (n : Fin k → ℕ) y ↦ α.app (fun i ↦ ULift.{u} (Fin (n i))) y := rfl

/-- Restricting the identity natural transformation `𝟙 F` acts as the identity at every
finite-cardinal tuple. -/
@[simp]
theorem finRestrict_id
    (F : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
    (n : Fin k → ℕ) (y : F.obj (fun i ↦ ULift.{u} (Fin (n i)))) :
    finRestrict (𝟙 F) n y = y := rfl

/-- Restricting a composite natural transformation `α ≫ β` equals composing the restrictions. -/
@[simp]
theorem finRestrict_comp
    {F G H : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    (α : F ⟶ G) (β : G ⟶ H) (n : Fin k → ℕ) (y : F.obj (fun i ↦ ULift.{u} (Fin (n i)))) :
    finRestrict (α ≫ β) n y = finRestrict β n (finRestrict α n y) := rfl

/-- Two natural transformations `α, β : F ⟶ G` between `k`-ary $\omega$-cocontinuous functors
are equal whenever they agree at all finite-cardinal tuples `fun i ↦ ULift.{u} (Fin (n i))`. -/
theorem hom_ext_fin
    {F G : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    {α β : F ⟶ G}
    (h : ∀ n : Fin k → ℕ,
      α.app (fun i ↦ ULift.{u} (Fin (n i))) = β.app (fun i ↦ ULift.{u} (Fin (n i)))) :
    α = β := by
  refine _root_.CategoryTheory.OmegaCocontFunctor.hom_ext fun A ↦
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ ?_))
  obtain ⟨n, φ, y, hy⟩ := exists_fin_factorization F A x
  have hα : α.app A (F.map φ y) = G.map φ (α.app (fun i ↦ ULift.{u} (Fin (n i))) y) :=
    congr_hom (α.naturality φ) y
  have hβ : β.app A (F.map φ y) = G.map φ (β.app (fun i ↦ ULift.{u} (Fin (n i))) y) :=
    congr_hom (β.naturality φ) y
  change α.app A x = β.app A x
  rw [← hy, hα, h n, ← hβ]

/-- Finite-cardinal restriction `finRestrict` is injective on morphisms `F ⟶ G`. -/
theorem finRestrict_injective
    {F G : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)} :
    Function.Injective (finRestrict (F := F) (G := G)) := by
  intro α β hab
  refine hom_ext_fin fun n ↦ ?_
  ext y
  exact congrFun (congrFun hab n) y

/-- Two natural transformations `α, β : F ⟶ G` are equal if and only if their finite-cardinal
restrictions agree. -/
theorem finRestrict_eq_iff
    {F G : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)}
    {α β : F ⟶ G} :
    finRestrict α = finRestrict β ↔ α = β :=
  finRestrict_injective.eq_iff

/-- The morphism space `F ⟶ G` between `k`-ary $\omega$-cocontinuous functors on `Type u` is
`u`-small (`Small.{u} (F ⟶ G)`). -/
instance instSmallHom
    (F G : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)) :
    Small.{u} (F ⟶ G) :=
  small_of_injective finRestrict_injective

/-- The morphism space `F ⟶ G` between unary $\omega$-cocontinuous functors on `Type u` is
`u`-small (`Small.{u} (F ⟶ G)`). -/
instance instSmallHomUnary
    (F G : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Type u) (Type u)) :
    Small.{u} (F ⟶ G) := by
  let E : _root_.CategoryTheory.OmegaCocontFunctor.{u, u} (Fin 1 → Type u) (Type u) :=
    _root_.CategoryTheory.OmegaCocontFunctor.piEval (fun _ : Fin 1 ↦ Type u) 0
  refine small_of_injective (α := F ⟶ G) (β := E.comp F ⟶ E.comp G)
    (f := fun α ↦ Functor.whiskerLeft E.toFunctor α) fun α β hab ↦ ?_
  exact _root_.CategoryTheory.OmegaCocontFunctor.hom_ext fun X ↦
    NatTrans.congr_app hab (fun _ ↦ X)

-- Positive non-vacuity and negative sharpness checks:
-- `idTypeWitness.{u} ⟶ idTypeWitness.{u}` is canonically `u`-small (admitting `Shrink.{u}`),
-- whereas `Type u` itself is not `u`-small.
example :
    Nonempty (Shrink.{u} (_root_.CategoryTheory.OmegaCocontFunctor.idTypeWitness.{u} ⟶
      _root_.CategoryTheory.OmegaCocontFunctor.idTypeWitness.{u})) ∧
      Nonempty ((_root_.CategoryTheory.OmegaCocontFunctor.idTypeWitness.{u} ⟶
          _root_.CategoryTheory.OmegaCocontFunctor.idTypeWitness.{u}) ≃
        Shrink.{u} (_root_.CategoryTheory.OmegaCocontFunctor.idTypeWitness.{u} ⟶
          _root_.CategoryTheory.OmegaCocontFunctor.idTypeWitness.{u})) :=
  ⟨⟨equivShrink _ (𝟙 _)⟩, ⟨equivShrink _⟩⟩

example : ¬ Small.{u} (Type u) :=
  not_small_type.{u}

end FiniteDeterminationAndSmall

end PaperLib.CategoryTheory.OmegaCocontFunctor
