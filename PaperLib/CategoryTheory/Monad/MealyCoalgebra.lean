module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Mealy Endofunctors, Lambek Coalgebra Fixed Points, and Terminal Strategy Coalgebras

This module develops the categorical coalgebra interface for deterministic state-output
interaction functors (Mealy endofunctors) and Lambek's fixed-point characterization of
terminal coalgebra morphisms under standard Lean axioms.

Given objects `A` and `B` in a monoidal closed category `C` with `Closed A`, the Mealy
endofunctor `PaperLib.CategoryTheory.mealyEndofunctor A B` sends a state object `X` to the
internal hom `A ⟹ B ⊗ X`. In contrast, the exponential assignment `X ↦ (X ⟹ B)` defines a
contravariant functor `Cᵒᵖ ⥤ C` (`PaperLib.CategoryTheory.expContravariantFunctor B`).

For any covariant endofunctor `F : C ⥤ C` admitting a terminal coalgebra `(T, τ)`, Lambek's
lemma yields a canonical isomorphism `T ≅ F(T)` and identifies coalgebra homomorphisms
`(X, γ) ⟶ (T, τ)` with the unique fixed points of the operator `η ↦ γ ≫ F.map η ≫ τ⁻¹`. In
`Type u`, the concrete Mealy endofunctor `X ↦ (A → B × X)` admits a canonical terminal
coalgebra carried by causal history functions `PaperLib.CategoryTheory.MealyStrategy A B`.

## Main definitions

* `PaperLib.CategoryTheory.mealyEndofunctor`: the covariant Mealy interaction endofunctor
  `X ↦ (A ⟹ B ⊗ X)` on a monoidal closed category.
* `PaperLib.CategoryTheory.expContravariantFunctor`: the contravariant exponential functor
  `Xᵒᵖ ↦ (X ⟹ B)` on a monoidal closed category.
* `PaperLib.CategoryTheory.terminalCoalgebraFixedPointIso`: Lambek's isomorphism `T.V ≅ F.obj T.V`
  for a terminal `F`-coalgebra `T`.
* `PaperLib.CategoryTheory.mealyTypeFunctor`: the concrete Mealy endofunctor `X ↦ (A → B × X)`
  on `Type u`.
* `PaperLib.CategoryTheory.MealyStrategy`: extensional causal strategy structure wrapping
  `A × List A → B` from nonempty finite input histories to outputs.
* `PaperLib.CategoryTheory.mealyTerminalCoalgebra`: the canonical `mealyTypeFunctor A B`-coalgebra
  on `MealyStrategy A B`.
* `PaperLib.CategoryTheory.mealyAnamorphism`: coinductive unfolding from any transition map
  `X → A → B × X` into `MealyStrategy A B`.

## Main results

* `PaperLib.CategoryTheory.coalgebraHom_iff_lambekFixedPoint`: a morphism `η : G.V ⟶ T.V` into a
  terminal `F`-coalgebra is a coalgebra homomorphism if and only if
  `η = G.str ≫ F.map η ≫ Terminal.strInv hT`.
* `PaperLib.CategoryTheory.existsUnique_lambekFixedPoint`: existence and uniqueness of the
  Lambek coalgebra fixed-point morphism out of any `F`-coalgebra `G`.
* `PaperLib.CategoryTheory.mealyAnamorphism_unique`: uniqueness of the coinductive causal-strategy
  unfolding on `Type u`.
* `PaperLib.CategoryTheory.isTerminalMealyCoalgebra`: `mealyTerminalCoalgebra A B` is a terminal
  coalgebra for `mealyTypeFunctor A B`.

## References

* J. Lambek, *A fixpoint theorem for complete categories*, Mathematische Zeitschrift **103**
  (1968), 151–161, `doi:10.1007/BF01110627`.
* J. J. M. M. Rutten, *Universal coalgebra: a theory of systems*, Theoretical Computer Science
  **249** (2000), no. 1, 3–80, `doi:10.1016/S0304-3975(00)00056-6`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace PaperLib.CategoryTheory

universe u v

section MonoidalClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- The covariant Mealy interaction endofunctor `X ↦ (A ⟹ B ⊗ X)` on a monoidal category `C`
with `Closed A`, modeling one-step transitions producing an output in `B` and next state in `X`
from an input in `A`. -/
@[expose]
def mealyEndofunctor (A B : C) [Closed A] : C ⥤ C :=
  tensorLeft B ⋙ ihom A

@[simp]
theorem mealyEndofunctor_obj (A B : C) [Closed A] (X : C) :
    (mealyEndofunctor A B).obj X = (ihom A).obj (B ⊗ X) := by
  rfl

@[simp]
theorem mealyEndofunctor_map (A B : C) [Closed A] {X Y : C} (f : X ⟶ Y) :
    (mealyEndofunctor A B).map f = (ihom A).map (B ◁ f) := by
  rfl

/-- The contravariant exponential functor `Xᵒᵖ ↦ (X ⟹ B)` on a monoidal closed category `C`,
acting on morphisms by precomposition via `MonoidalClosed.pre`. -/
@[expose]
def expContravariantFunctor [MonoidalClosed C] (B : C) : Cᵒᵖ ⥤ C :=
  MonoidalClosed.internalHom.flip.obj B

@[simp]
theorem expContravariantFunctor_obj [MonoidalClosed C] (B : C) (X : Cᵒᵖ) :
    (expContravariantFunctor B).obj X = (ihom X.unop).obj B := by
  rfl

end MonoidalClosed

section LambekFixedPoint

variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

/-- Lambek's isomorphism `T.V ≅ F.obj T.V` for a terminal `F`-coalgebra `T`. -/
noncomputable def terminalCoalgebraFixedPointIso {T : Endofunctor.Coalgebra F}
    (hT : Limits.IsTerminal T) : T.V ≅ F.obj T.V where
  hom := T.str
  inv := Endofunctor.Coalgebra.Terminal.strInv hT
  hom_inv_id := Endofunctor.Coalgebra.Terminal.right_inv hT
  inv_hom_id := Endofunctor.Coalgebra.Terminal.left_inv hT

@[simp]
theorem terminalCoalgebraFixedPointIso_hom {T : Endofunctor.Coalgebra F}
    (hT : Limits.IsTerminal T) :
    (terminalCoalgebraFixedPointIso hT).hom = T.str := by
  rfl

@[simp]
theorem terminalCoalgebraFixedPointIso_inv {T : Endofunctor.Coalgebra F}
    (hT : Limits.IsTerminal T) :
    (terminalCoalgebraFixedPointIso hT).inv = Endofunctor.Coalgebra.Terminal.strInv hT := by
  rfl

/-- A morphism `η : G.V ⟶ T.V` from a coalgebra `G` into the carrier of a terminal `F`-coalgebra
`T` satisfies the coalgebra homomorphism square `G.str ≫ F.map η = η ≫ T.str` if and only if it
satisfies the Lambek fixed-point equation `η = G.str ≫ F.map η ≫ strInv hT`. -/
theorem coalgebraHom_iff_lambekFixedPoint {T : Endofunctor.Coalgebra F}
    (hT : Limits.IsTerminal T) (G : Endofunctor.Coalgebra F) (η : G.V ⟶ T.V) :
    G.str ≫ F.map η = η ≫ T.str ↔
      η = G.str ≫ F.map η ≫ Endofunctor.Coalgebra.Terminal.strInv hT := by
  let e := terminalCoalgebraFixedPointIso hT
  change G.str ≫ F.map η = η ≫ e.hom ↔ η = G.str ≫ F.map η ≫ e.inv
  constructor
  · intro h
    calc
      η = η ≫ 𝟙 T.V := (Category.comp_id η).symm
      _ = η ≫ e.hom ≫ e.inv := by rw [e.hom_inv_id]
      _ = (η ≫ e.hom) ≫ e.inv := (Category.assoc η e.hom e.inv).symm
      _ = (G.str ≫ F.map η) ≫ e.inv := by rw [h]
      _ = G.str ≫ F.map η ≫ e.inv := Category.assoc G.str (F.map η) e.inv
  · intro h
    calc
      G.str ≫ F.map η = (G.str ≫ F.map η) ≫ 𝟙 (F.obj T.V) :=
        (Category.comp_id (G.str ≫ F.map η)).symm
      _ = (G.str ≫ F.map η) ≫ e.inv ≫ e.hom := by rw [e.inv_hom_id]
      _ = (G.str ≫ F.map η ≫ e.inv) ≫ e.hom := by simp only [Category.assoc]
      _ = η ≫ e.hom := by rw [← h]

/-- For every `F`-coalgebra `G` and terminal `F`-coalgebra `T`, there exists a unique morphism
`η : G.V ⟶ T.V` satisfying the Lambek fixed-point equation
`η = G.str ≫ F.map η ≫ strInv hT`. -/
theorem existsUnique_lambekFixedPoint {T : Endofunctor.Coalgebra F}
    (hT : Limits.IsTerminal T) (G : Endofunctor.Coalgebra F) :
    ∃! η : G.V ⟶ T.V, η = G.str ≫ F.map η ≫ Endofunctor.Coalgebra.Terminal.strInv hT := by
  refine ⟨(hT.from G).f,
    (coalgebraHom_iff_lambekFixedPoint hT G (hT.from G).f).mp (hT.from G).h, ?_⟩
  intro η hη
  have hhom : G.str ≫ F.map η = η ≫ T.str :=
    (coalgebraHom_iff_lambekFixedPoint hT G η).mpr hη
  let φ : G ⟶ T := ⟨η, hhom⟩
  have h_eq : φ = hT.from G := hT.hom_ext φ (hT.from G)
  exact congrArg Endofunctor.Coalgebra.Hom.f h_eq

end LambekFixedPoint

section TypeMealy

/-- The concrete Mealy endofunctor `X ↦ (A → B × X)` on `Type u`. -/
@[expose]
def mealyTypeFunctor (A B : Type u) : Type u ⥤ Type u where
  obj X := A → B × X
  map f := TypeCat.ofHom fun g a ↦ ((g a).1, f ((g a).2))
  map_id _ := by
    ext g <;> simp
  map_comp _ _ := by
    ext h <;> simp

@[simp]
theorem mealyTypeFunctor_obj (A B X : Type u) :
    (mealyTypeFunctor A B).obj X = (A → B × X) := by
  rfl

@[simp]
theorem mealyTypeFunctor_map_apply {A B X Y : Type u} (f : X ⟶ Y) (g : A → B × X) (a : A) :
    (mealyTypeFunctor A B).map f g a = ((g a).1, f ((g a).2)) := by
  rfl

/-- Causal strategy structure mapping nonempty finite input histories `(a₀, [a₁, …, aₖ])` in `A`
to outputs in `B`, serving as the carrier of the terminal coalgebra of `mealyTypeFunctor A B`. -/
@[ext]
structure MealyStrategy (A B : Type u) : Type u where
  /-- Evaluates the causal strategy on initial input `p.1` and subsequent history `p.2`. -/
  run : A × List A → B

instance {A B : Type u} [Inhabited B] : Inhabited (MealyStrategy A B) :=
  ⟨⟨fun _ ↦ default⟩⟩

/-- One-step coalgebraic unfolding of a causal strategy `σ : MealyStrategy A B` upon receiving
initial input `a₀ : A`: emits immediate output `σ.run (a₀, [])` together with the residual
strategy `(a₁, as) ↦ σ.run (a₀, a₁ :: as)`. -/
def mealyStrategyUnfold (A B : Type u) (σ : MealyStrategy A B) (a₀ : A) :
    B × MealyStrategy A B :=
  (σ.run (a₀, []), ⟨fun p ↦ σ.run (a₀, p.1 :: p.2)⟩)

@[simp]
theorem mealyStrategyUnfold_fst (A B : Type u) (σ : MealyStrategy A B) (a₀ : A) :
    (mealyStrategyUnfold A B σ a₀).1 = σ.run (a₀, []) := by
  rfl

@[simp]
theorem mealyStrategyUnfold_snd_run (A B : Type u) (σ : MealyStrategy A B)
    (a₀ a₁ : A) (as : List A) :
    (mealyStrategyUnfold A B σ a₀).2.run (a₁, as) = σ.run (a₀, a₁ :: as) := by
  rfl

/-- The canonical coalgebra structure `(MealyStrategy A B, mealyStrategyUnfold A B)` for
`mealyTypeFunctor A B`. -/
def mealyTerminalCoalgebra (A B : Type u) : Endofunctor.Coalgebra (mealyTypeFunctor A B) where
  V := MealyStrategy A B
  str := TypeCat.ofHom (mealyStrategyUnfold A B)

private def mealyAnamorphismAux {A B X : Type u} (γ : X → A → B × X) :
    List A → X → A → B
  | [], x, a₀ => (γ x a₀).1
  | a₁ :: as, x, a₀ => mealyAnamorphismAux γ as (γ x a₀).2 a₁

/-- The coinductive unfolding (anamorphism) assigning to each initial state `x : X` of a Mealy
transition system `γ : X → A → B × X` its induced causal strategy in `MealyStrategy A B`. -/
def mealyAnamorphism {A B X : Type u} (γ : X → A → B × X) (x : X) : MealyStrategy A B where
  run p := mealyAnamorphismAux γ p.2 x p.1

@[simp]
theorem mealyAnamorphism_run_nil {A B X : Type u} (γ : X → A → B × X) (x : X) (a₀ : A) :
    (mealyAnamorphism γ x).run (a₀, []) = (γ x a₀).1 := by
  rfl

@[simp]
theorem mealyAnamorphism_run_cons {A B X : Type u} (γ : X → A → B × X) (x : X)
    (a₀ a₁ : A) (as : List A) :
    (mealyAnamorphism γ x).run (a₀, a₁ :: as) =
      (mealyAnamorphism γ (γ x a₀).2).run (a₁, as) := by
  rfl

/-- `mealyAnamorphism γ` commutes with one-step unfolding `mealyStrategyUnfold`. -/
theorem mealyAnamorphism_unfold {A B X : Type u} (γ : X → A → B × X) (x : X) (a₀ : A) :
    mealyStrategyUnfold A B (mealyAnamorphism γ x) a₀ =
      ((γ x a₀).1, mealyAnamorphism γ (γ x a₀).2) := by
  ext : 1
  · rfl
  · ext ⟨a₁, as⟩
    rfl

/-- Uniqueness of the coinductive causal-strategy unfolding: any map `η : X → MealyStrategy A B`
commuting with `mealyStrategyUnfold` and `γ` equals `mealyAnamorphism γ`. -/
theorem mealyAnamorphism_unique {A B X : Type u} (γ : X → A → B × X)
    (η : X → MealyStrategy A B)
    (hη : ∀ x a₀, mealyStrategyUnfold A B (η x) a₀ = ((γ x a₀).1, η (γ x a₀).2)) :
    η = mealyAnamorphism γ := by
  have haux : ∀ (as : List A) (x : X) (a₀ : A),
      (η x).run (a₀, as) = (mealyAnamorphism γ x).run (a₀, as) := by
    intro as
    induction as with
    | nil =>
      intro x a₀
      have h1 := congrArg Prod.fst (hη x a₀)
      simpa only [mealyStrategyUnfold_fst, mealyAnamorphism_run_nil] using h1
    | cons a₁ tail ih =>
      intro x a₀
      have h2 := congrFun (congrArg (MealyStrategy.run ∘ Prod.snd) (hη x a₀)) (a₁, tail)
      simp only [Function.comp_apply, mealyStrategyUnfold_snd_run,
        mealyAnamorphism_run_cons] at h2 ⊢
      exact h2.trans (ih (γ x a₀).2 a₁)
  funext x
  ext ⟨a₀, as⟩
  exact haux as x a₀

/-- `mealyTerminalCoalgebra A B` is a terminal coalgebra for `mealyTypeFunctor A B`. -/
noncomputable def isTerminalMealyCoalgebra (A B : Type u) :
    Limits.IsTerminal (mealyTerminalCoalgebra A B) :=
  Limits.IsTerminal.ofUniqueHom
    (fun G ↦
      { f := TypeCat.ofHom (mealyAnamorphism fun x a ↦ G.str x a)
        h := by
          apply ConcreteCategory.hom_ext
          intro x
          funext a
          exact (mealyAnamorphism_unfold (fun z b ↦ G.str z b) x a).symm })
    (fun G m ↦ by
      ext : 1
      apply ConcreteCategory.hom_ext
      intro x
      have hm : ∀ z a₀,
          mealyStrategyUnfold A B (m.f z) a₀ = ((G.str z a₀).1, m.f (G.str z a₀).2) := by
        intro z a₀
        have hstep := congrFun (ConcreteCategory.congr_hom m.h z) a₀
        exact hstep.symm
      exact congrFun (mealyAnamorphism_unique (fun z b ↦ G.str z b) (fun z ↦ m.f z) hm) x)

end TypeMealy

end PaperLib.CategoryTheory
