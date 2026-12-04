module

public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.Meta.Megatheorem

import PaperLib.CategoryTheory.HigherToposAlgebra.ParamExchange
import PaperLib.CategoryTheory.HigherToposAlgebra.SimplicialOperad.Basic
import TauCeti.AlgebraicTopology.SimplicialNerve.Basic

/-!
# Coherent Six-Functor Formalisms and Relative Poincaré–Verdier Duality

Foundations (under standard Lean axioms) for geometric edge classes, three-functor formalisms,
six-functor extensions,
the Mann–Liu–Zheng coherent six-functor megatheorem, relative Poincaré–Verdier duality for
cohomologically proper smooth morphisms, and (under standard Lean axioms) base-case and sharpness
witnesses.

## Main declarations

* **Partial application, simplicial identities, and square edges**: `SSet.fixFirstArg`,
  `SSet.fixSecondArg`, `SSet.AreEquivalentVertices.fixSecondArg`,
  `SSet.AreEquivalentVertices.fixFirstArg`, `SSet.δ_zero_σ_zero`, `SSet.δ_one_σ_zero`,
  `SSet.δ_zero_δ_two`, `SSet.δ_one_δ_two`, `SSet.δ_zero_δ_zero`,
  `SSet.isEquivalence_edge_σ_zero`, `SSet.Square.topEdge`, `SSet.Square.bottomEdge`,
  `SSet.Square.leftEdge`, `SSet.Square.rightEdge`, `SSet.cospanRightEdge`,
  `SSet.cospanBottomEdge`.
* **Geometric edge classes and formalisms**: `SSet.IsGeometricEdgeClass`,
  `SSet.IsGeometricEdgeClass.σ_zero_mem`, `SSet.HasCorrOperadPresentation`,
  `SSet.IsThreeFunctorFormalism`, `SSet.IsThreeFunctorFormalism.quasicategory`,
  `SSet.IsThreeFunctorFormalism.projFormula_pointwise`, `SSet.IsSixFunctorExtension`.
* **Dualizing objects and Poincaré–Verdier duality**: `SSet.dualizingObject`,
  `SSet.verdierDualFunctor`, `SSet.relativeVerdierDualFunctor`, `SSet.IsTensorInvertibleObject`,
  `SSet.IsCohomologicallyProper`, `SSet.IsCohomologicallySmooth`,
  `SSet.SatisfiesPoincareVerdierDuality`,
  `SSet.satisfiesPoincareVerdierDuality_of_sixFunctorExtension`.
* **Canonical megatheorem and corollaries**: `SSet.mann_liu_zheng_six_functor`,
  `SSet.exists_sixFunctorExtension_and_poincare_verdier_duality`,
  `SSet.exists_internalHom_of_threeFunctorFormalism`,
  `SSet.exists_exceptionalInverseImage_of_threeFunctorFormalism`.
* **Base-case and sharpness witnesses (under standard Lean axioms)**:
  `SSet.isGeometricEdgeClass_univ_stdSimplex_zero`,
  `SSet.isGeometricEdgeClass_univ_nerve_discrete`, `SSet.not_isGeometricEdgeClass_empty`,
  `SSet.not_isGeometricEdgeClass_empty_stdSimplex_zero`,
  `SSet.not_isGeometricEdgeClass_of_not_quasicategory`,
  `SSet.not_isGeometricEdgeClass_missing_composition_stdSimplex_two`.
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

universe u

namespace SSet

/-! ### 1. Partial application and commutative-square edge helpers -/

section PartialApplication

private lemma braiding_hom_app_apply {A B : SSet.{u}} {Δ : SimplexCategoryᵒᵖ}
    (x : A.obj Δ) (y : B.obj Δ) :
    ((β_ A B).hom.app Δ ((x, y) : (A ⊗ B).obj Δ)) = ((y, x) : (B ⊗ A).obj Δ) :=
  (congrArg (fun f : A ⊗ B ⟶ B ⊗ A ↦ f.app Δ ((x, y) : (A ⊗ B).obj Δ))
    (CartesianMonoidalCategory.hom_ext (β_ A B).hom (lift (snd A B) (fst A B))
      (by simp) (by simp))).trans
    (lift_app_apply (snd A B) (fst A B) ((x, y) : (A ⊗ B).obj Δ))

private lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const (X := X) y).app (op ⦋0⦌) x = y := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [const_app, h0, op_id]; exact Y.map_id (op ⦋0⦌) ▸ rfl

/-- Partial evaluation `F(a, -) : B ⟶ C` of a binary map `F : A ⊗ B ⟶ C` at a vertex `a`. -/
noncomputable def fixFirstArg {A B C : SSet.{u}} (F : A ⊗ B ⟶ C) (a : A _⦋0⦌) : B ⟶ C :=
  lift (const a) (𝟙 B) ≫ F
/-- Propositional unfolding of `SSet.fixFirstArg`. -/
lemma fixFirstArg_def {A B C : SSet.{u}} (F : A ⊗ B ⟶ C) (a : A _⦋0⦌) :
    fixFirstArg F a = lift (const a) (𝟙 B) ≫ F := by rfl
/-- Partial evaluation `F(-, b) : A ⟶ C` of a binary map `F : A ⊗ B ⟶ C` at a vertex `b`. -/
noncomputable def fixSecondArg {A B C : SSet.{u}} (F : A ⊗ B ⟶ C) (b : B _⦋0⦌) : A ⟶ C :=
  lift (𝟙 A) (const b) ≫ F
/-- Propositional unfolding of `SSet.fixSecondArg`. -/
lemma fixSecondArg_def {A B C : SSet.{u}} (F : A ⊗ B ⟶ C) (b : B _⦋0⦌) :
    fixSecondArg F b = lift (𝟙 A) (const b) ≫ F := by rfl

@[simp, grind =] lemma fixFirstArg_app_zero {A B C : SSet.{u}} (F : A ⊗ B ⟶ C)
    (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (fixFirstArg F a).app (op ⦋0⦌) b = F.app (op ⦋0⦌) ((a, b) : (A ⊗ B) _⦋0⦌) := by
  rw [fixFirstArg_def, SSet.comp_app, CategoryTheory.comp_apply, lift_app_apply, const_app_zero]
  rfl

@[simp, grind =] lemma fixSecondArg_app_zero {A B C : SSet.{u}} (F : A ⊗ B ⟶ C)
    (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (fixSecondArg F b).app (op ⦋0⦌) a = F.app (op ⦋0⦌) ((a, b) : (A ⊗ B) _⦋0⦌) := by
  rw [fixSecondArg_def, SSet.comp_app, CategoryTheory.comp_apply, lift_app_apply, const_app_zero]
  rfl

/-- Fixing the first argument equals fixing the second argument after braiding the factors. -/
lemma fixFirstArg_eq_fixSecondArg_braiding {A B C : SSet.{u}} (F : A ⊗ B ⟶ C) (a : A _⦋0⦌) :
    fixFirstArg F a = fixSecondArg ((β_ B A).hom ≫ F) a := by
  rw [fixFirstArg_def, fixSecondArg_def, ← Category.assoc]; congr 1

/-- Evaluating `curry F : B ⟶ (ihom A).obj C` at a vertex `b` corresponds to `fixSecondArg F b`. -/
@[simp] lemma ihomObj₀Equiv_curry_app {A B C : SSet.{u}} (F : A ⊗ B ⟶ C) (b : B _⦋0⦌) :
    ihomObj₀Equiv A C ((curry F).app (op ⦋0⦌) b) = fixSecondArg F b := by
  rw [ihomObj₀Equiv_apply, ← const_comp, lift_curry_ihom_ev_app, fixSecondArg_def]

/-- On vertices, `curry F` sends `b` to the image of `fixSecondArg F b` under
`(ihomObj₀Equiv A C).symm`. -/
lemma curry_app_eq_ihomObj₀Equiv_symm {A B C : SSet.{u}} (F : A ⊗ B ⟶ C) (b : B _⦋0⦌) :
    (curry F).app (op ⦋0⦌) b = (ihomObj₀Equiv A C).symm (fixSecondArg F b) :=
  (ihomObj₀Equiv A C).injective (by simp)

/-- Equivalent second arguments induce naturally equivalent partial applications `F(-, b)`. -/
theorem AreEquivalentVertices.fixSecondArg {A B C : SSet.{u}} (F : A ⊗ B ⟶ C)
    {b₁ b₂ : B _⦋0⦌} (h : AreEquivalentVertices B b₁ b₂) :
    AreNaturallyEquivalent (fixSecondArg F b₁) (fixSecondArg F b₂) := by
  have hm := h.map (curry F)
  rw [curry_app_eq_ihomObj₀Equiv_symm, curry_app_eq_ihomObj₀Equiv_symm] at hm
  exact (areNaturallyEquivalent_iff _ _).2 ((areEquivalentVertices_iff _ _ _).1 hm)

/-- Equivalent first arguments induce naturally equivalent partial applications `F(a, -)`. -/
theorem AreEquivalentVertices.fixFirstArg {A B C : SSet.{u}} (F : A ⊗ B ⟶ C)
    {a₁ a₂ : A _⦋0⦌} (h : AreEquivalentVertices A a₁ a₂) :
    AreNaturallyEquivalent (fixFirstArg F a₁) (fixFirstArg F a₂) := by
  rw [fixFirstArg_eq_fixSecondArg_braiding, fixFirstArg_eq_fixSecondArg_braiding]
  exact h.fixSecondArg ((β_ B A).hom ≫ F)

/-- The top edge `(0, 0) → (1, 0)` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
noncomputable def Square.topEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ)
lemma Square.topEdge_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    Square.topEdge σ = yonedaEquiv (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ) := by
  rfl
/-- The bottom edge `(0, 1) → (1, 1)` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
noncomputable def Square.bottomEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ)
lemma Square.bottomEdge_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    Square.bottomEdge σ =
      yonedaEquiv (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ) := by rfl
/-- The left edge `(0, 0) → (0, 1)` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
noncomputable def Square.leftEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋1⦌ :=
  yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ σ)
lemma Square.leftEdge_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    Square.leftEdge σ = yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ σ) := by
  rfl
/-- The right edge `(1, 0) → (1, 1)` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
noncomputable def Square.rightEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋1⦌ :=
  yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ)
lemma Square.rightEdge_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    Square.rightEdge σ =
      yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ) := by rfl
/-- The right leg `0 → 2` of a cospan `p : Λ[2, 2] ⟶ C`. -/
def cospanRightEdge {C : SSet.{u}} (p : (Λ[2, 2] : SSet.{u}) ⟶ C) : C _⦋1⦌ :=
  p.app (op ⦋1⦌) (horn.face (2 : Fin 3) 1 (by decide))
lemma cospanRightEdge_def {C : SSet.{u}} (p : (Λ[2, 2] : SSet.{u}) ⟶ C) :
    cospanRightEdge p = p.app (op ⦋1⦌) (horn.face (2 : Fin 3) 1 (by decide)) := by rfl
/-- The bottom leg `1 → 2` of a cospan `p : Λ[2, 2] ⟶ C`. -/
def cospanBottomEdge {C : SSet.{u}} (p : (Λ[2, 2] : SSet.{u}) ⟶ C) : C _⦋1⦌ :=
  p.app (op ⦋1⦌) (horn.face (2 : Fin 3) 0 (by decide))
lemma cospanBottomEdge_def {C : SSet.{u}} (p : (Λ[2, 2] : SSet.{u}) ⟶ C) :
    cospanBottomEdge p = p.app (op ⦋1⦌) (horn.face (2 : Fin 3) 0 (by decide)) := by rfl

private lemma δ_yonedaEquiv {C : SSet.{u}} (i : Fin 2) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    C.δ i (yonedaEquiv f) = yonedaEquiv (stdSimplex.δ i ≫ f) := by
  have h := stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv f) i
  rw [Equiv.symm_apply_apply] at h
  exact (yonedaEquiv.apply_symm_apply _).symm.trans (congrArg yonedaEquiv h.symm)

private lemma stdSimplex_δ_eq_const_zero :
    stdSimplex.δ (1 : Fin 2) = const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
private lemma stdSimplex_δ_eq_const_one :
    stdSimplex.δ (0 : Fin 2) = const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

private lemma square_incidence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (i j : Fin 2) (u v : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (h1 : stdSimplex.δ i ≫ u ≫ fst Δ[1] Δ[1] = stdSimplex.δ j ≫ v ≫ fst Δ[1] Δ[1])
    (h2 : stdSimplex.δ i ≫ u ≫ snd Δ[1] Δ[1] = stdSimplex.δ j ≫ v ≫ snd Δ[1] Δ[1]) :
    C.δ i (yonedaEquiv (u ≫ σ)) = C.δ j (yonedaEquiv (v ≫ σ)) := by
  rw [δ_yonedaEquiv, δ_yonedaEquiv, ← Category.assoc, ← Category.assoc]
  congr 2; exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h1) (by simpa using h2)

/-- The top and left edges of a square share their source vertex `(0, 0)`. -/
lemma Square.topEdge_src_eq_leftEdge_src {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.δ 1 (Square.topEdge σ) = C.δ 1 (Square.leftEdge σ) :=
  square_incidence σ 1 1 _ _ (by simp [stdSimplex_δ_eq_const_zero])
    (by simp [stdSimplex_δ_eq_const_zero])
/-- The target of the top edge equals the source of the right edge at `(1, 0)`. -/
lemma Square.topEdge_tgt_eq_rightEdge_src {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.δ 0 (Square.topEdge σ) = C.δ 1 (Square.rightEdge σ) :=
  square_incidence σ 0 1 _ _ (by simp [stdSimplex_δ_eq_const_one])
    (by simp [stdSimplex_δ_eq_const_zero])
/-- The target of the left edge equals the source of the bottom edge at `(0, 1)`. -/
lemma Square.leftEdge_tgt_eq_bottomEdge_src {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.δ 0 (Square.leftEdge σ) = C.δ 1 (Square.bottomEdge σ) :=
  square_incidence σ 0 1 _ _ (by simp [stdSimplex_δ_eq_const_zero])
    (by simp [stdSimplex_δ_eq_const_one])
/-- The right and bottom edges of a square share their target vertex `(1, 1)`. -/
lemma Square.rightEdge_tgt_eq_bottomEdge_tgt {C : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    C.δ 0 (Square.rightEdge σ) = C.δ 0 (Square.bottomEdge σ) :=
  square_incidence σ 0 0 _ _ (by simp [stdSimplex_δ_eq_const_one])
    (by simp [stdSimplex_δ_eq_const_one])

/-- Simplicial identity `d₀(s₀(S)) = S` on a `0`-simplex. -/
lemma δ_zero_σ_zero {C : SSet.{u}} (S : C _⦋0⦌) : C.δ 0 (C.σ 0 S) = S :=
  ConcreteCategory.congr_hom (C.δ_comp_σ_self (n := 0) (i := 0)) S

/-- Simplicial identity `d₁(s₀(S)) = S` on a `0`-simplex. -/
lemma δ_one_σ_zero {C : SSet.{u}} (S : C _⦋0⦌) : C.δ 1 (C.σ 0 S) = S :=
  ConcreteCategory.congr_hom (C.δ_comp_σ_succ (n := 0) (i := 0)) S

/-- Simplicial identity `d₀(d₂(σ)) = d₁(d₀(σ))` (middle vertex `v₁`) on a `2`-simplex. -/
lemma δ_zero_δ_two {C : SSet.{u}} (σ : C _⦋2⦌) : C.δ 0 (C.δ 2 σ) = C.δ 1 (C.δ 0 σ) :=
  ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)) σ

/-- Simplicial identity `d₁(d₂(σ)) = d₁(d₁(σ))` (initial vertex `v₀`) on a `2`-simplex. -/
lemma δ_one_δ_two {C : SSet.{u}} (σ : C _⦋2⦌) : C.δ 1 (C.δ 2 σ) = C.δ 1 (C.δ 1 σ) :=
  ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide)) σ

/-- Simplicial identity `d₀(d₀(σ)) = d₀(d₁(σ))` (final vertex `v₂`) on a `2`-simplex. -/
lemma δ_zero_δ_zero {C : SSet.{u}} (σ : C _⦋2⦌) : C.δ 0 (C.δ 0 σ) = C.δ 0 (C.δ 1 σ) :=
  (ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide)) σ).symm

/-- Every degenerate identity edge `C.σ 0 S` is an equivalence edge in `C`. -/
lemma isEquivalence_edge_σ_zero {C : SSet.{u}} (S : C _⦋0⦌) :
    (Edge.mk' (C.σ 0 S)).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id S) (e' := Edge.mk' (C.σ 0 S)) rfl).1
    (Edge.isEquivalence_id S)

end PartialApplication

/-! ### 2. Geometric edge classes, three-functor formalisms, and six-functor extensions -/

section SixFunctorFormalism

/-- A class `E ⊆ C _⦋1⦌` of edges in `C` is a *geometric edge class* when `C` is a quasicategory,
`E` contains all equivalence edges of `C`, `E` is closed under composition (`2`-simplices), and
every cospan with right leg in `E` admits a pullback square in `C` whose opposite (left) edge lies
in `E`. -/
def IsGeometricEdgeClass (C : SSet.{u}) (E : Set (C _⦋1⦌)) : Prop :=
  Quasicategory C ∧ (∀ e : C _⦋1⦌, (Edge.mk' e).IsEquivalence → e ∈ E) ∧
    (∀ σ : C _⦋2⦌, C.δ 2 σ ∈ E → C.δ 0 σ ∈ E → C.δ 1 σ ∈ E) ∧
    (∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, cospanRightEdge p ∈ E →
      ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
        cospanOfSquare σ = p ∧ IsPullbackSquare σ ∧ Square.leftEdge σ ∈ E)
@[simp, grind =] lemma isGeometricEdgeClass_iff (C : SSet.{u}) (E : Set (C _⦋1⦌)) :
    IsGeometricEdgeClass C E ↔
      Quasicategory C ∧ (∀ e : C _⦋1⦌, (Edge.mk' e).IsEquivalence → e ∈ E) ∧
        (∀ σ : C _⦋2⦌, C.δ 2 σ ∈ E → C.δ 0 σ ∈ E → C.δ 1 σ ∈ E) ∧
        (∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, cospanRightEdge p ∈ E →
          ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
            cospanOfSquare σ = p ∧ IsPullbackSquare σ ∧ Square.leftEdge σ ∈ E) := by rfl

/-- Every geometric edge class contains all degenerate identity edges `C.σ 0 S`. -/
lemma IsGeometricEdgeClass.σ_zero_mem {C : SSet.{u}} {E : Set (C _⦋1⦌)}
    (hE : IsGeometricEdgeClass C E) (S : C _⦋0⦌) : C.σ 0 S ∈ E :=
  hE.2.1 (C.σ 0 S) (isEquivalence_edge_σ_zero S)

/-- Existence of a lax symmetric monoidal correspondence $\infty$-operad presentation
$\mathcal{D}^\otimes : \mathrm{Corr}(\mathcal{C}, E)^\otimes \to
(\mathcal{C}\mathrm{at}_\infty)^\otimes$ encoding `D`, `upperStar`, and `lowerShriek`, with
degenerate edges carried to equivalence edges in the correspondence $\infty$-category. -/
def HasCorrOperadPresentation {C : SSet.{u}} (E : Set (C _⦋1⦌)) (D : C _⦋0⦌ → SSet.{u + 1})
    (upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g))
    (lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1)) : Prop :=
  ∃ (corrTotal : SSet.{u}) (corrProj : corrTotal ⟶ nerve PointedFinSet.{u})
    (corrVertex : C _⦋0⦌ → corrTotal _⦋0⦌) (corrBackEdge : C _⦋1⦌ → corrTotal _⦋1⦌)
    (corrFwdEdge : E → corrTotal _⦋1⦌) (catTotal : SSet.{u + 2})
    (catProj : catTotal ⟶ nerve PointedFinSet.{u + 2})
    (catUnderlying : (operadFiber catProj 1 : SSet.{u + 2}) ⟶ catInfty.{u + 1})
    (laxFunctor : uliftFunctor.{u + 2, u + 1}.obj (uliftFunctor.{u + 1, u}.obj corrTotal) ⟶
      catTotal),
    let encodesEdge {A B : SSet.{u + 1}} (eCorr : corrTotal _⦋1⦌) (F : A ⟶ B) : Prop :=
      ∃ (e₁ : (operadFiber catProj 1 : SSet.{u + 2}) _⦋1⦌) (X Y : CatInftyΔ.{u + 1})
        (hX : X.obj.toSSet = A) (hY : Y.obj.toSSet = B)
        (hsrc : catInfty.{u + 1}.δ 1 (catUnderlying.app (op ⦋1⦌) e₁) =
          (SimplicialNerve.vertexEquiv CatInftyΔ.{u + 1}).symm X)
        (htgt : catInfty.{u + 1}.δ 0 (catUnderlying.app (op ⦋1⦌) e₁) =
          (SimplicialNerve.vertexEquiv CatInftyΔ.{u + 1}).symm Y),
        e₁.1 = laxFunctor.app (op ⦋1⦌) (ULift.up (ULift.up eCorr)) ∧
        AreNaturallyEquivalent
          (eqToHom hX.symm ≫ (SimplicialNerve.homEquiv
            (Edge.mk (catUnderlying.app (op ⦋1⦌) e₁) hsrc htgt)).hom.hom ≫ eqToHom hY) F
    IsSymmetricMonoidalInfinityCat corrProj ∧
      ∃ hCat : IsSymmetricMonoidalInfinityCat catProj,
        have : InnerFibration catProj :=
          ((isSymmetricMonoidalInfinityCat_iff catProj).1 hCat).1.innerFibration
        IsCategoricalEquivalenceMap catUnderlying ∧
        IsInfinityOperadMorphism (liftOperadProj (liftOperadProj corrProj)) catProj laxFunctor ∧
        (∀ S : C _⦋0⦌, ∃ v₁ : (operadFiber catProj 1 : SSet.{u + 2}) _⦋0⦌,
          v₁.1 = laxFunctor.app (op ⦋0⦌) (ULift.up (ULift.up (corrVertex S))) ∧
          (SimplicialNerve.vertexEquiv CatInftyΔ.{u + 1}
            (catUnderlying.app (op ⦋0⦌) v₁)).obj.toSSet = D S) ∧
        (∀ g : C _⦋1⦌, corrTotal.δ 1 (corrBackEdge g) = corrVertex (C.δ 0 g) ∧
          corrTotal.δ 0 (corrBackEdge g) = corrVertex (C.δ 1 g) ∧
          encodesEdge (corrBackEdge g) (upperStar g)) ∧
        (∀ f : E, corrTotal.δ 1 (corrFwdEdge f) = corrVertex (C.δ 1 f.1) ∧
          corrTotal.δ 0 (corrFwdEdge f) = corrVertex (C.δ 0 f.1) ∧
          encodesEdge (corrFwdEdge f) (lowerShriek f)) ∧
        (∀ S : C _⦋0⦌, (Edge.mk' (corrBackEdge (C.σ 0 S))).IsEquivalence ∧
          ∀ hσ : C.σ 0 S ∈ E, (Edge.mk' (corrFwdEdge ⟨C.σ 0 S, hσ⟩)).IsEquivalence)

/-- A Mann–Liu–Zheng symmetric monoidal three-functor formalism `((-)⊗(-), (-)^*, (-)_!)` over a
geometric edge class `(C, E)`: presentably symmetric monoidal fibers `D S`, colimit-preserving
symmetric monoidal pullbacks `upperStar` with unitality and `2`-simplex composition functoriality,
colimit-preserving lower-shriek functors `lowerShriek` with unitality, `2`-simplex composition
functoriality, the joint bifunctor projection formula, and base change along pullback squares,
together with a lax symmetric monoidal correspondence $\infty$-operad presentation. -/
def IsThreeFunctorFormalism {C : SSet.{u}} (E : Set (C _⦋1⦌)) (D : C _⦋0⦌ → SSet.{u + 1})
    (tensor : ∀ S, D S ⊗ D S ⟶ D S) (unitObj : ∀ S, (D S) _⦋0⦌)
    (upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g))
    (lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1)) : Prop :=
  IsGeometricEdgeClass C E ∧
    (∀ S : C _⦋0⦌, IsPresentable (D S) ∧
      AreNaturallyEquivalent ((β_ (D S) (D S)).hom ≫ tensor S) (tensor S) ∧
      AreNaturallyEquivalent (fixFirstArg (tensor S) (unitObj S)) (𝟙 (D S)) ∧
      AreNaturallyEquivalent (fixSecondArg (tensor S) (unitObj S)) (𝟙 (D S)) ∧
      ∀ A : (D S) _⦋0⦌, PreservesSmallColimits (fixFirstArg (tensor S) A)) ∧
    (∀ g : C _⦋1⦌, PreservesSmallColimits (upperStar g) ∧
      AreEquivalentVertices (D (C.δ 1 g)) ((upperStar g).app (op ⦋0⦌) (unitObj (C.δ 0 g)))
        (unitObj (C.δ 1 g)) ∧
      AreNaturallyEquivalent (tensor (C.δ 0 g) ≫ upperStar g)
        ((upperStar g ⊗ₘ upperStar g) ≫ tensor (C.δ 1 g))) ∧
    (∀ S : C _⦋0⦌,
      AreNaturallyEquivalent (upperStar (C.σ 0 S))
        (eqToHom (congrArg D ((δ_zero_σ_zero S).trans (δ_one_σ_zero S).symm)))) ∧
    (∀ σ : C _⦋2⦌,
      AreNaturallyEquivalent
        (upperStar (C.δ 0 σ) ≫ eqToHom (congrArg D (δ_zero_δ_two σ).symm) ≫
          upperStar (C.δ 2 σ))
        (eqToHom (congrArg D (δ_zero_δ_zero σ)) ≫ upperStar (C.δ 1 σ) ≫
          eqToHom (congrArg D (δ_one_δ_two σ).symm))) ∧
    (∀ f : E, PreservesSmallColimits (lowerShriek f) ∧
      AreNaturallyEquivalent
        (((𝟙 (D (C.δ 1 f.1)) ⊗ₘ upperStar f.1) ≫ tensor (C.δ 1 f.1)) ≫ lowerShriek f)
        ((lowerShriek f ⊗ₘ 𝟙 (D (C.δ 0 f.1))) ≫ tensor (C.δ 0 f.1)) ∧
      (∀ (sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (f' : E)
        (hf : Square.rightEdge sq = f.1) (hf' : Square.leftEdge sq = f'.1),
        IsPullbackSquare sq →
        AreNaturallyEquivalent
          (lowerShriek f ≫ eqToHom (congrArg D ((congrArg (C.δ 0) hf.symm).trans
            (Square.rightEdge_tgt_eq_bottomEdge_tgt sq))) ≫ upperStar (Square.bottomEdge sq))
          (eqToHom (congrArg D ((congrArg (C.δ 1) hf.symm).trans
            (Square.topEdge_tgt_eq_rightEdge_src sq).symm)) ≫ upperStar (Square.topEdge sq) ≫
            eqToHom (congrArg D ((Square.topEdge_src_eq_leftEdge_src sq).trans
              (congrArg (C.δ 1) hf'))) ≫ lowerShriek f' ≫
            eqToHom (congrArg D ((congrArg (C.δ 0) hf'.symm).trans
              (Square.leftEdge_tgt_eq_bottomEdge_src sq)))))) ∧
    (∀ (S : C _⦋0⦌) (hσ : C.σ 0 S ∈ E),
      AreNaturallyEquivalent (lowerShriek ⟨C.σ 0 S, hσ⟩)
        (eqToHom (congrArg D ((δ_one_σ_zero S).trans (δ_zero_σ_zero S).symm)))) ∧
    (∀ (σ : C _⦋2⦌) (h2 : C.δ 2 σ ∈ E) (h0 : C.δ 0 σ ∈ E) (h1 : C.δ 1 σ ∈ E),
      AreNaturallyEquivalent
        (lowerShriek ⟨C.δ 2 σ, h2⟩ ≫ eqToHom (congrArg D (δ_zero_δ_two σ)) ≫
          lowerShriek ⟨C.δ 0 σ, h0⟩)
        (eqToHom (congrArg D (δ_one_δ_two σ)) ≫ lowerShriek ⟨C.δ 1 σ, h1⟩ ≫
          eqToHom (congrArg D (δ_zero_δ_zero σ).symm))) ∧
    HasCorrOperadPresentation E D upperStar lowerShriek

/-- Every fiber `D S` of a three-functor formalism is a quasicategory. -/
lemma IsThreeFunctorFormalism.quasicategory {C : SSet.{u}} {E : Set (C _⦋1⦌)}
    {D : C _⦋0⦌ → SSet.{u + 1}} {tensor : ∀ S, D S ⊗ D S ⟶ D S} {unitObj : ∀ S, (D S) _⦋0⦌}
    {upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g)}
    {lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1)}
    (hD : IsThreeFunctorFormalism E D tensor unitObj upperStar lowerShriek) (S : C _⦋0⦌) :
    Quasicategory (D S) := ((isPresentable_iff (D S)).1 (hD.2.1 S).1).1

/-- Pointwise-in-`B` projection formula `f_!(- ⊗ f^* B) ≃ f_!(-) ⊗ B`, deduced from the joint
bifunctor projection formula by precomposing with `lift (𝟙 _) (const B)`. -/
lemma IsThreeFunctorFormalism.projFormula_pointwise {C : SSet.{u}} {E : Set (C _⦋1⦌)}
    {D : C _⦋0⦌ → SSet.{u + 1}} {tensor : ∀ S, D S ⊗ D S ⟶ D S} {unitObj : ∀ S, (D S) _⦋0⦌}
    {upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g)}
    {lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1)}
    (hD : IsThreeFunctorFormalism E D tensor unitObj upperStar lowerShriek)
    (f : E) (B : (D (C.δ 0 f.1)) _⦋0⦌) :
    AreNaturallyEquivalent
      (fixSecondArg (tensor (C.δ 1 f.1)) ((upperStar f.1).app (op ⦋0⦌) B) ≫ lowerShriek f)
      (lowerShriek f ≫ fixSecondArg (tensor (C.δ 0 f.1)) B) := by
  have h := (hD.2.2.2.2.2.1 f).2.1.whiskerLeft (lift (𝟙 (D (C.δ 1 f.1))) (const B))
  have hl : lift (𝟙 (D (C.δ 1 f.1))) (const B) ≫
      (((𝟙 (D (C.δ 1 f.1)) ⊗ₘ upperStar f.1) ≫ tensor (C.δ 1 f.1)) ≫ lowerShriek f) =
      fixSecondArg (tensor (C.δ 1 f.1)) ((upperStar f.1).app (op ⦋0⦌) B) ≫ lowerShriek f := by
    rw [fixSecondArg_def, ← Category.assoc, ← Category.assoc]
    congr 2
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [const_comp])
  have hr : lift (𝟙 (D (C.δ 1 f.1))) (const B) ≫
      ((lowerShriek f ⊗ₘ 𝟙 (D (C.δ 0 f.1))) ≫ tensor (C.δ 0 f.1)) =
      lowerShriek f ≫ fixSecondArg (tensor (C.δ 0 f.1)) B := by
    rw [fixSecondArg_def, ← Category.assoc, ← Category.assoc]
    congr 1
  rwa [hl, hr] at h

/-- Right-adjoint six-functor extension `(ihomMap, lowerStar, upperShriek)` of a three-functor
formalism: closed internal Hom `A ⊗ - ⊣ Hom_S(A, -)` with unit law and contravariant invariance,
direct images `g^* ⊣ g_*`, exceptional inverse images `f_! ⊣ f^!`, and the three coherent
Hom-exchange equivalences for every `f ∈ E`. -/
def IsSixFunctorExtension {C : SSet.{u}} (E : Set (C _⦋1⦌)) (D : C _⦋0⦌ → SSet.{u + 1})
    (tensor : ∀ S, D S ⊗ D S ⟶ D S) (unitObj : ∀ S, (D S) _⦋0⦌)
    (upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g))
    (lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1))
    (ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S) (lowerStar : ∀ g : C _⦋1⦌, D (C.δ 1 g) ⟶ D (C.δ 0 g))
    (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)) : Prop :=
  ∃ hq : ∀ S : C _⦋0⦌, Quasicategory (D S),
    have := hq
    (∀ (S : C _⦋0⦌) (A : (D S) _⦋0⦌),
      IsInfinityAdjunction (fixFirstArg (tensor S) A)
        (fixFirstArg (ihomMap S) (opObjEquiv.symm A))) ∧
    (∀ S : C _⦋0⦌,
      AreNaturallyEquivalent (fixFirstArg (ihomMap S) (opObjEquiv.symm (unitObj S))) (𝟙 (D S))) ∧
    (∀ (S : C _⦋0⦌) (c : (D S) _⦋0⦌) {T : SSet.{u + 1}} {u w : T ⟶ D S},
      AreNaturallyEquivalent u w →
        AreNaturallyEquivalent (opFunctor.map w ≫ fixSecondArg (ihomMap S) c)
          (opFunctor.map u ≫ fixSecondArg (ihomMap S) c)) ∧
    (∀ g : C _⦋1⦌, IsInfinityAdjunction (upperStar g) (lowerStar g)) ∧
    (∀ f : E, IsInfinityAdjunction (lowerShriek f) (upperShriek f)) ∧
    ∀ f : E,
      (∀ B : (D (C.δ 0 f.1)) _⦋0⦌,
        AreNaturallyEquivalent
          (fixFirstArg (ihomMap (C.δ 1 f.1)) (opObjEquiv.symm ((upperStar f.1).app (op ⦋0⦌) B)) ≫
            lowerStar f.1)
          (lowerStar f.1 ≫ fixFirstArg (ihomMap (C.δ 0 f.1)) (opObjEquiv.symm B))) ∧
      (∀ c : (D (C.δ 0 f.1)) _⦋0⦌,
        AreNaturallyEquivalent
          (fixSecondArg (ihomMap (C.δ 1 f.1)) ((upperShriek f).app (op ⦋0⦌) c) ≫ lowerStar f.1)
          (opFunctor.map (lowerShriek f) ≫ fixSecondArg (ihomMap (C.δ 0 f.1)) c)) ∧
      (∀ B : (D (C.δ 0 f.1)) _⦋0⦌,
        AreNaturallyEquivalent
          (fixFirstArg (ihomMap (C.δ 0 f.1)) (opObjEquiv.symm B) ≫ upperShriek f)
          (upperShriek f ≫
            fixFirstArg (ihomMap (C.δ 1 f.1)) (opObjEquiv.symm ((upperStar f.1).app (op ⦋0⦌) B))))

end SixFunctorFormalism

/-! ### 3. Dualizing objects, properness, smoothness, and Poincaré–Verdier duality -/

section PoincareVerdierDuality

/-- A vertex `w` of `X` is $\otimes$-invertible with respect to `(tensor, unitObj)` when it admits
a two-sided tensor inverse up to equivalence. -/
def IsTensorInvertibleObject {X : SSet.{u}} (tensor : X ⊗ X ⟶ X) (unitObj w : X _⦋0⦌) : Prop :=
  ∃ invW : X _⦋0⦌, AreEquivalentVertices X (tensor.app (op ⦋0⦌) (w, invW)) unitObj ∧
    AreEquivalentVertices X (tensor.app (op ⦋0⦌) (invW, w)) unitObj
@[simp, grind =] lemma isTensorInvertibleObject_iff {X : SSet.{u}} (tensor : X ⊗ X ⟶ X)
    (unitObj w : X _⦋0⦌) :
    IsTensorInvertibleObject tensor unitObj w ↔
      ∃ invW : X _⦋0⦌, AreEquivalentVertices X (tensor.app (op ⦋0⦌) (w, invW)) unitObj ∧
        AreEquivalentVertices X (tensor.app (op ⦋0⦌) (invW, w)) unitObj := by rfl

/-- The Verdier dualizing functor $\mathbb{D}_S(-) \coloneqq \underline{\mathrm{Hom}}_S(-, 1_S)$ on
`D S`. -/
noncomputable def verdierDualFunctor {C : SSet.{u}} {D : C _⦋0⦌ → SSet.{u + 1}}
    (ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S) (unitObj : ∀ S, (D S) _⦋0⦌) (S : C _⦋0⦌) :
    (D S).op ⟶ D S := fixSecondArg (ihomMap S) (unitObj S)
lemma verdierDualFunctor_def {C : SSet.{u}} {D : C _⦋0⦌ → SSet.{u + 1}}
    (ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S) (unitObj : ∀ S, (D S) _⦋0⦌) (S : C _⦋0⦌) :
    verdierDualFunctor ihomMap unitObj S = fixSecondArg (ihomMap S) (unitObj S) := by rfl

section RelativeDuality

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {D : C _⦋0⦌ → SSet.{u + 1}}

/-- The relative dualizing object $\omega_f \coloneqq f^! 1_S \in \mathcal{D}(X)_0$ of `f : E`. -/
def dualizingObject (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1))
    (unitObj : ∀ S, (D S) _⦋0⦌) (f : E) : (D (C.δ 1 f.1)) _⦋0⦌ :=
  (upperShriek f).app (op ⦋0⦌) (unitObj (C.δ 0 f.1))
lemma dualizingObject_def (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1))
    (unitObj : ∀ S, (D S) _⦋0⦌) (f : E) :
    dualizingObject upperShriek unitObj f =
      (upperShriek f).app (op ⦋0⦌) (unitObj (C.δ 0 f.1)) := by rfl

/-- The relative Verdier dualizing functor
$\mathbb{D}_X^\omega(-) \coloneqq \underline{\mathrm{Hom}}_X(-, \omega_f)$ associated to `f : E`. -/
noncomputable def relativeVerdierDualFunctor (ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S)
    (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)) (unitObj : ∀ S, (D S) _⦋0⦌) (f : E) :
    (D (C.δ 1 f.1)).op ⟶ D (C.δ 1 f.1) :=
  fixSecondArg (ihomMap (C.δ 1 f.1)) (dualizingObject upperShriek unitObj f)
lemma relativeVerdierDualFunctor_def (ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S)
    (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)) (unitObj : ∀ S, (D S) _⦋0⦌) (f : E) :
    relativeVerdierDualFunctor ihomMap upperShriek unitObj f =
      fixSecondArg (ihomMap (C.δ 1 f.1)) (dualizingObject upperShriek unitObj f) := by rfl

/-- A shriekable edge `f : E` is *cohomologically proper* when $f_! \simeq f_*$. -/
def IsCohomologicallyProper (lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1))
    (lowerStar : ∀ g : C _⦋1⦌, D (C.δ 1 g) ⟶ D (C.δ 0 g)) (f : E) : Prop :=
  AreNaturallyEquivalent (lowerShriek f) (lowerStar f.1)
@[simp, grind =] lemma isCohomologicallyProper_iff
    (lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1))
    (lowerStar : ∀ g : C _⦋1⦌, D (C.δ 1 g) ⟶ D (C.δ 0 g)) (f : E) :
    IsCohomologicallyProper lowerShriek lowerStar f ↔
      AreNaturallyEquivalent (lowerShriek f) (lowerStar f.1) := by rfl

/-- A shriekable edge `f : E` is *cohomologically smooth* when its dualizing object
$\omega_f = f^! 1_S$ is $\otimes$-invertible and $f^*(-) \otimes \omega_f \simeq f^!(-)$. -/
def IsCohomologicallySmooth (tensor : ∀ S, D S ⊗ D S ⟶ D S) (unitObj : ∀ S, (D S) _⦋0⦌)
    (upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g))
    (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)) (f : E) : Prop :=
  IsTensorInvertibleObject (tensor (C.δ 1 f.1)) (unitObj (C.δ 1 f.1))
      (dualizingObject upperShriek unitObj f) ∧
    AreNaturallyEquivalent
      (upperStar f.1 ≫ fixSecondArg (tensor (C.δ 1 f.1)) (dualizingObject upperShriek unitObj f))
      (upperShriek f)
@[simp, grind =] lemma isCohomologicallySmooth_iff (tensor : ∀ S, D S ⊗ D S ⟶ D S)
    (unitObj : ∀ S, (D S) _⦋0⦌) (upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g))
    (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)) (f : E) :
    IsCohomologicallySmooth tensor unitObj upperStar upperShriek f ↔
      IsTensorInvertibleObject (tensor (C.δ 1 f.1)) (unitObj (C.δ 1 f.1))
        (dualizingObject upperShriek unitObj f) ∧
      AreNaturallyEquivalent
        (upperStar f.1 ≫ fixSecondArg (tensor (C.δ 1 f.1)) (dualizingObject upperShriek unitObj f))
        (upperShriek f) := by rfl

/-- The five natural and pointwise relative Poincaré–Verdier duality equivalences for `f : E`. -/
def SatisfiesPoincareVerdierDuality (tensor : ∀ S, D S ⊗ D S ⟶ D S) (unitObj : ∀ S, (D S) _⦋0⦌)
    (upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g))
    (ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S) (lowerStar : ∀ g : C _⦋1⦌, D (C.δ 1 g) ⟶ D (C.δ 0 g))
    (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)) (f : E) : Prop :=
  AreNaturallyEquivalent
      (relativeVerdierDualFunctor ihomMap upperShriek unitObj f ≫ lowerStar f.1)
      (opFunctor.map (lowerStar f.1) ≫ verdierDualFunctor ihomMap unitObj (C.δ 0 f.1)) ∧
    (∀ (A : (D (C.δ 1 f.1)) _⦋0⦌) (B : (D (C.δ 0 f.1)) _⦋0⦌),
      AreEquivalentVertices (D (C.δ 0 f.1))
        ((lowerStar f.1).app (op ⦋0⦌)
          ((fixSecondArg (ihomMap (C.δ 1 f.1))
            ((tensor (C.δ 1 f.1)).app (op ⦋0⦌)
              (dualizingObject upperShriek unitObj f,
                (upperStar f.1).app (op ⦋0⦌) B))).app (op ⦋0⦌) (opObjEquiv.symm A)))
        ((fixSecondArg (ihomMap (C.δ 0 f.1)) B).app (op ⦋0⦌)
          (opObjEquiv.symm ((lowerStar f.1).app (op ⦋0⦌) A)))) ∧
    (∀ A : (D (C.δ 1 f.1)) _⦋0⦌,
      AreEquivalentVertices (D (C.δ 0 f.1))
        ((lowerStar f.1).app (op ⦋0⦌)
          ((relativeVerdierDualFunctor ihomMap upperShriek unitObj f).app (op ⦋0⦌)
            (opObjEquiv.symm A)))
        ((verdierDualFunctor ihomMap unitObj (C.δ 0 f.1)).app (op ⦋0⦌)
          (opObjEquiv.symm ((lowerStar f.1).app (op ⦋0⦌) A)))) ∧
    (∀ B : (D (C.δ 0 f.1)) _⦋0⦌,
      AreEquivalentVertices (D (C.δ 0 f.1))
        ((lowerStar f.1).app (op ⦋0⦌)
          ((tensor (C.δ 1 f.1)).app (op ⦋0⦌)
            ((upperStar f.1).app (op ⦋0⦌) B, dualizingObject upperShriek unitObj f)))
        ((tensor (C.δ 0 f.1)).app (op ⦋0⦌)
          (B, (lowerStar f.1).app (op ⦋0⦌) (dualizingObject upperShriek unitObj f)))) ∧
    AreEquivalentVertices (D (C.δ 0 f.1))
      ((verdierDualFunctor ihomMap unitObj (C.δ 0 f.1)).app (op ⦋0⦌)
        (opObjEquiv.symm ((lowerStar f.1).app (op ⦋0⦌) (unitObj (C.δ 1 f.1)))))
      ((lowerStar f.1).app (op ⦋0⦌) (dualizingObject upperShriek unitObj f))

end RelativeDuality

private lemma tensor_symm_app {X : SSet.{u}} {tensor : X ⊗ X ⟶ X}
    (hSym : AreNaturallyEquivalent ((β_ X X).hom ≫ tensor) tensor) (x y : X _⦋0⦌) :
    AreEquivalentVertices X (tensor.app (op ⦋0⦌) (y, x)) (tensor.app (op ⦋0⦌) (x, y)) := by
  have h := hSym.app ((x, y) : (X ⊗ X) _⦋0⦌)
  rwa [show (((β_ X X).hom ≫ tensor).app (op ⦋0⦌)) ((x, y) : (X ⊗ X) _⦋0⦌) =
      tensor.app (op ⦋0⦌) ((y, x) : (X ⊗ X) _⦋0⦌) from
    congrArg (tensor.app (op ⦋0⦌)) (braiding_hom_app_apply x y)] at h

/-- Under standard Lean axioms, deduction of relative Poincaré–Verdier duality for any
cohomologically proper smooth
morphism `f : E` in any six-functor extension of a three-functor formalism. -/
theorem satisfiesPoincareVerdierDuality_of_sixFunctorExtension
    {C : SSet.{u}} {E : Set (C _⦋1⦌)} {D : C _⦋0⦌ → SSet.{u + 1}}
    {tensor : ∀ S, D S ⊗ D S ⟶ D S} {unitObj : ∀ S, (D S) _⦋0⦌}
    {upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g)}
    {lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1)}
    {ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S}
    {lowerStar : ∀ g : C _⦋1⦌, D (C.δ 1 g) ⟶ D (C.δ 0 g)}
    {upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)}
    (hD : IsThreeFunctorFormalism E D tensor unitObj upperStar lowerShriek)
    (hE6 : IsSixFunctorExtension E D tensor unitObj upperStar lowerShriek
      ihomMap lowerStar upperShriek)
    (f : E) (hProp : IsCohomologicallyProper lowerShriek lowerStar f)
    (hSmooth : IsCohomologicallySmooth tensor unitObj upperStar upperShriek f) :
    SatisfiesPoincareVerdierDuality tensor unitObj upperStar ihomMap lowerStar upperShriek f := by
  obtain ⟨hq, -, hUnitIhom, hContra, -, -, hExch⟩ := hE6
  let S := C.δ 0 f.1; let X := C.δ 1 f.1; let ω := dualizingObject upperShriek unitObj f
  have : Quasicategory (D S) := hq S; have : Quasicategory (D X) := hq X
  have hRel : AreNaturallyEquivalent
      (relativeVerdierDualFunctor ihomMap upperShriek unitObj f ≫ lowerStar f.1)
      (opFunctor.map (lowerStar f.1) ≫ verdierDualFunctor ihomMap unitObj S) :=
    ((hExch f).2.1 (unitObj S)).trans (hContra S (unitObj S) hProp).symm
  have hRelObj (A : (D X) _⦋0⦌) : AreEquivalentVertices (D S)
      ((lowerStar f.1).app (op ⦋0⦌) ((relativeVerdierDualFunctor ihomMap upperShriek unitObj f).app
        (op ⦋0⦌) (opObjEquiv.symm A)))
      ((verdierDualFunctor ihomMap unitObj S).app (op ⦋0⦌)
        (opObjEquiv.symm ((lowerStar f.1).app (op ⦋0⦌) A))) := by
    simpa [opFunctor_map] using hRel.app (opObjEquiv.symm A)
  refine ⟨hRel, fun A B ↦ ?_, hRelObj, fun B ↦ ?_, ?_⟩
  · have hSymm := tensor_symm_app (hD.2.1 X).2.1 ((upperStar f.1).app (op ⦋0⦌) B) ω
    have hSmB : AreEquivalentVertices (D X)
        ((tensor X).app (op ⦋0⦌) ((upperStar f.1).app (op ⦋0⦌) B, ω))
        ((upperShriek f).app (op ⦋0⦌) B) := by simpa [ω] using hSmooth.2.app B
    have hNat := (((hSymm.trans hSmB).fixSecondArg (ihomMap X)).whiskerRight (lowerStar f.1)).trans
      (((hExch f).2.1 B).trans (hContra S B hProp).symm)
    simpa [opFunctor_map] using hNat.app (opObjEquiv.symm A)
  · let p := (tensor X).app (op ⦋0⦌) (ω, (upperStar f.1).app (op ⦋0⦌) B)
    have h1 := (tensor_symm_app (hD.2.1 X).2.1 ω ((upperStar f.1).app (op ⦋0⦌) B)).map
      (lowerStar f.1)
    have h3 : AreEquivalentVertices (D S) ((lowerShriek f).app (op ⦋0⦌) p)
        ((tensor S).app (op ⦋0⦌) ((lowerShriek f).app (op ⦋0⦌) ω, B)) := by
      simpa [p] using (hD.projFormula_pointwise f B).app ω
    have h4 : AreEquivalentVertices (D S)
        ((tensor S).app (op ⦋0⦌) ((lowerShriek f).app (op ⦋0⦌) ω, B))
        ((tensor S).app (op ⦋0⦌) ((lowerStar f.1).app (op ⦋0⦌) ω, B)) := by
      simpa using (hProp.app ω).map (fixSecondArg (tensor S) B)
    exact (((h1.trans (hProp.app p).symm).trans h3).trans h4).trans
      (tensor_symm_app (hD.2.1 S).2.1 B ((lowerStar f.1).app (op ⦋0⦌) ω))
  · have hId : AreEquivalentVertices (D X)
        ((relativeVerdierDualFunctor ihomMap upperShriek unitObj f).app (op ⦋0⦌)
          (opObjEquiv.symm (unitObj X))) ω := by
      rw [relativeVerdierDualFunctor_def, fixSecondArg_app_zero, ← fixFirstArg_app_zero]
      simpa using (hUnitIhom X).app ω
    exact (hRelObj (unitObj X)).symm.trans (hId.map (lowerStar f.1))

end PoincareVerdierDuality

/-! ### 4. Mann–Liu–Zheng six-functor megatheorem and corollaries -/

section Megatheorem

variable {C : SSet.{u}} (E : Set (C _⦋1⦌)) (D : C _⦋0⦌ → SSet.{u + 1})
  (tensor : ∀ S, D S ⊗ D S ⟶ D S) (unitObj : ∀ S, (D S) _⦋0⦌)
  (upperStar : ∀ g : C _⦋1⦌, D (C.δ 0 g) ⟶ D (C.δ 1 g))
  (lowerShriek : ∀ f : E, D (C.δ 1 f.1) ⟶ D (C.δ 0 f.1))

/-- **Mann–Liu–Zheng Coherent Six-Functor Formalism**: every symmetric monoidal three-functor
formalism `((-)⊗(-), (-)^*, (-)_!)` over a geometric edge class `(C, E)` extends canonically to a
full six-functor formalism equipping each fiber with internal Hom `ihomMap`, each morphism with
direct image `lowerStar`, and each shriekable morphism with exceptional inverse image
`upperShriek`, satisfying all right adjunctions and coherent Hom-exchange equivalences. -/
theorem mann_liu_zheng_six_functor
    (hD : IsThreeFunctorFormalism E D tensor unitObj upperStar lowerShriek) :
    ∃ (ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S) (lowerStar : ∀ g : C _⦋1⦌, D (C.δ 1 g) ⟶ D (C.δ 0 g))
      (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)),
      IsSixFunctorExtension E D tensor unitObj upperStar lowerShriek
        ihomMap lowerStar upperShriek := by
  have hq : ∀ S : C _⦋0⦌, Quasicategory (D S) := hD.quasicategory
  have hls : ∀ S : C _⦋0⦌, IsLocallySmall.{u} (D S) :=
    fun S ↦ ((isPresentable_iff (D S)).1 (hD.2.1 S).1).2.1
  have hSec : ∀ S : C _⦋0⦌, ∃ s : (D S).op ⊗ D S ⟶ MParam (tensor S),
      s ≫ pParam (tensor S) = 𝟙 ((D S).op ⊗ D S) ∧
      ∀ (a : (D S).op _⦋0⦌) (c : (D S) _⦋0⦌),
        IsTerminalMParamVertex (tensor S) (s.app (op ⦋0⦌) (a, c)) := by
    intro S
    have : Quasicategory (D S) := hq S
    have : IsLocallySmall.{u} (D S) := hls S
    exact exists_terminalSection_mParam (tensor S) fun a c ↦
      exists_terminalVertex_pullback_slice_of_isPresentable (hD.2.1 S).1
        (lift (const a) (𝟙 (D S)) ≫ tensor S)
        (by rw [← fixFirstArg_def]; exact (hD.2.1 S).2.2.2.2 a) c
  let s : ∀ S, (D S).op ⊗ D S ⟶ MParam (tensor S) := fun S ↦ (hSec S).choose
  have hs_p : ∀ S, s S ≫ pParam (tensor S) = 𝟙 ((D S).op ⊗ D S) :=
    fun S ↦ (hSec S).choose_spec.1
  have hs_term : ∀ (S : C _⦋0⦌) (a : (D S).op _⦋0⦌) (c : (D S) _⦋0⦌),
      IsTerminalMParamVertex (tensor S) ((s S).app (op ⦋0⦌) (a, c)) :=
    fun S ↦ (hSec S).choose_spec.2
  let ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S := fun S ↦ s S ≫ bParam (tensor S)
  have hLS : ∀ g : C _⦋1⦌, ∃ G : D (C.δ 1 g) ⟶ D (C.δ 0 g),
      have : Quasicategory (D (C.δ 0 g)) := hq (C.δ 0 g)
      have : Quasicategory (D (C.δ 1 g)) := hq (C.δ 1 g)
      IsInfinityAdjunction (upperStar g) G := by
    intro g
    have : Quasicategory (D (C.δ 1 g)) := hq (C.δ 1 g)
    have : IsLocallySmall.{u} (D (C.δ 1 g)) := hls (C.δ 1 g)
    exact exists_rightAdjoint_of_preservesSmallColimits (hD.2.1 (C.δ 0 g)).1
      (upperStar g) (hD.2.2.1 g).1
  let lowerStar : ∀ g : C _⦋1⦌, D (C.δ 1 g) ⟶ D (C.δ 0 g) := fun g ↦ (hLS g).choose
  have hAdjStar : ∀ g : C _⦋1⦌,
      have : Quasicategory (D (C.δ 0 g)) := hq (C.δ 0 g)
      have : Quasicategory (D (C.δ 1 g)) := hq (C.δ 1 g)
      IsInfinityAdjunction (upperStar g) (lowerStar g) := fun g ↦ (hLS g).choose_spec
  have hUS : ∀ f : E, ∃ G : D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1),
      have : Quasicategory (D (C.δ 1 f.1)) := hq (C.δ 1 f.1)
      have : Quasicategory (D (C.δ 0 f.1)) := hq (C.δ 0 f.1)
      IsInfinityAdjunction (lowerShriek f) G := by
    intro f
    have : Quasicategory (D (C.δ 0 f.1)) := hq (C.δ 0 f.1)
    have : IsLocallySmall.{u} (D (C.δ 0 f.1)) := hls (C.δ 0 f.1)
    exact exists_rightAdjoint_of_preservesSmallColimits (hD.2.1 (C.δ 1 f.1)).1
      (lowerShriek f) (hD.2.2.2.2.2.1 f).1
  let upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1) := fun f ↦ (hUS f).choose
  have hAdjShriek : ∀ f : E,
      have : Quasicategory (D (C.δ 1 f.1)) := hq (C.δ 1 f.1)
      have : Quasicategory (D (C.δ 0 f.1)) := hq (C.δ 0 f.1)
      IsInfinityAdjunction (lowerShriek f) (upperShriek f) := fun f ↦ (hUS f).choose_spec
  have hFiber : ∀ (S : C _⦋0⦌) (A : (D S) _⦋0⦌),
      have : Quasicategory (D S) := hq S
      IsInfinityAdjunction (fixFirstArg (tensor S) A)
        (fixFirstArg (ihomMap S) (opObjEquiv.symm A)) := fun S A ↦ by
    have : Quasicategory (D S) := hq S
    rw [fixFirstArg_def, fixFirstArg_def]
    exact mParam_fiber_isInfinityAdjunction (s S) (hs_p S) (hs_term S) A
  refine ⟨ihomMap, lowerStar, upperShriek, hq, hFiber, ?_, ?_, hAdjStar, hAdjShriek,
    fun f ↦ ⟨?_, ?_, ?_⟩⟩
  · intro S
    have : Quasicategory (D S) := hq S
    exact (hFiber S (unitObj S)).rightAdjoint_unique
      ((isInfinityAdjunction_id (D S)).of_areNaturallyEquivalent_left (hD.2.1 S).2.2.1.symm)
  · intro S c T u w huw
    have : Quasicategory (D S) := hq S
    exact huw.opFunctor_map.whiskerRight (fixSecondArg (ihomMap S) c)
  · intro B
    let S := C.δ 0 f.1; let X := C.δ 1 f.1
    have : Quasicategory (D S) := hq S; have : Quasicategory (D X) := hq X
    have hMon : AreNaturallyEquivalent
        (fixFirstArg (tensor S) B ≫ upperStar f.1)
        (upperStar f.1 ≫ fixFirstArg (tensor X) ((upperStar f.1).app (op ⦋0⦌) B)) := by
      have hm := (hD.2.2.1 f.1).2.2.whiskerLeft (lift (const B) (𝟙 (D S)))
      have hl : lift (const B) (𝟙 (D S)) ≫ (tensor S ≫ upperStar f.1) =
          fixFirstArg (tensor S) B ≫ upperStar f.1 := by
        rw [fixFirstArg_def, Category.assoc]
      have hr : lift (const B) (𝟙 (D S)) ≫ ((upperStar f.1 ⊗ₘ upperStar f.1) ≫ tensor X) =
          upperStar f.1 ≫ fixFirstArg (tensor X) ((upperStar f.1).app (op ⦋0⦌) B) := by
        rw [fixFirstArg_def, ← Category.assoc _ _ (tensor X), ← Category.assoc _ _ (tensor X)]
        refine congrArg (· ≫ tensor X) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, const_comp,
            Category.assoc, lift_fst, comp_const]
        · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp,
            Category.assoc, lift_snd, Category.comp_id]
      rwa [hl, hr] at hm
    exact ((hAdjStar f.1).comp (hFiber X ((upperStar f.1).app (op ⦋0⦌) B))).rightAdjoint_unique
      (((hFiber S B).comp (hAdjStar f.1)).of_areNaturallyEquivalent_left hMon)
  · intro c
    let S := C.δ 0 f.1; let X := C.δ 1 f.1
    have : Quasicategory (D S) := hq S; have : Quasicategory (D X) := hq X
    have : IsLocallySmall.{u} (D S) := hls S; have : IsLocallySmall.{u} (D X) := hls X
    have hTerm₁' : ∀ (a : (D X) _⦋0⦌) (c₀ : (D X) _⦋0⦌),
        ∃ t : (PullbackSlice (lift (const a) (𝟙 (D S)) ≫
          ((𝟙 (D X) ⊗ₘ upperStar f.1) ≫ tensor X)) c₀) _⦋0⦌,
          (PullbackSlice (lift (const a) (𝟙 (D S)) ≫
            ((𝟙 (D X) ⊗ₘ upperStar f.1) ≫ tensor X)) c₀).IsTerminalVertex t := by
      intro a c₀
      have hEqF : lift (const a) (𝟙 (D S)) ≫ ((𝟙 (D X) ⊗ₘ upperStar f.1) ≫ tensor X) =
          upperStar f.1 ≫ fixFirstArg (tensor X) a := by
        rw [fixFirstArg_def, ← Category.assoc _ _ (tensor X), ← Category.assoc _ _ (tensor X)]
        refine congrArg (· ≫ tensor X) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.comp_id,
            Category.assoc, lift_fst, comp_const]
        · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp,
            Category.assoc, lift_snd, Category.comp_id]
      have hPres : PreservesSmallColimits (lift (const a) (𝟙 (D S)) ≫
          ((𝟙 (D X) ⊗ₘ upperStar f.1) ≫ tensor X)) := by
        rw [hEqF]
        exact (hD.2.2.1 f.1).1.comp ((hD.2.1 X).2.2.2.2 a)
      exact exists_terminalVertex_pullback_slice_of_isPresentable (hD.2.1 S).1 _ hPres c₀
    have hTerm₁'' : ∀ (a : (D X) _⦋0⦌) (c₀ : (D S) _⦋0⦌),
        ∃ t : (PullbackSlice (lift (const a) (𝟙 (D S)) ≫
          (((𝟙 (D X) ⊗ₘ upperStar f.1) ≫ tensor X) ≫ lowerShriek f)) c₀) _⦋0⦌,
          (PullbackSlice (lift (const a) (𝟙 (D S)) ≫
            (((𝟙 (D X) ⊗ₘ upperStar f.1) ≫ tensor X) ≫ lowerShriek f)) c₀).IsTerminalVertex t := by
      intro a c₀
      have hEqF : lift (const a) (𝟙 (D S)) ≫
          (((𝟙 (D X) ⊗ₘ upperStar f.1) ≫ tensor X) ≫ lowerShriek f) =
          (upperStar f.1 ≫ fixFirstArg (tensor X) a) ≫ lowerShriek f := by
        rw [fixFirstArg_def, ← Category.assoc _ _ (lowerShriek f),
          ← Category.assoc _ _ (tensor X), ← Category.assoc _ _ (tensor X)]
        refine congrArg (fun k ↦ (k ≫ tensor X) ≫ lowerShriek f)
          (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.comp_id,
            Category.assoc, lift_fst, comp_const]
        · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp,
            Category.assoc, lift_snd, Category.comp_id]
      have hPres : PreservesSmallColimits (lift (const a) (𝟙 (D S)) ≫
          (((𝟙 (D X) ⊗ₘ upperStar f.1) ≫ tensor X) ≫ lowerShriek f)) := by
        rw [hEqF]
        exact ((hD.2.2.1 f.1).1.comp ((hD.2.1 X).2.2.2.2 a)).comp (hD.2.2.2.2.2.1 f).1
      exact exists_terminalVertex_pullback_slice_of_isPresentable (hD.2.1 S).1 _ hPres c₀
    have hEx := (mParam_hom_exchange (tensor X) (tensor S) (hAdjStar f.1) (hAdjShriek f)
      (lowerShriek f) (hD.2.2.2.2.2.1 f).2.1 (s X) (hs_p X) (hs_term X)
      (s S) (hs_p S) (hs_term S) hTerm₁' hTerm₁'').whiskerLeft
        (lift (𝟙 (D X).op) (const c))
    have hl : lift (𝟙 (D X).op) (const c) ≫
        ((𝟙 (D X).op ⊗ₘ upperShriek f) ≫ (ihomMap X) ≫ lowerStar f.1) =
        fixSecondArg (ihomMap X) ((upperShriek f).app (op ⦋0⦌) c) ≫ lowerStar f.1 := by
      rw [fixSecondArg_def, Category.assoc,
        ← Category.assoc (lift (𝟙 (D X).op) (const c)) (𝟙 (D X).op ⊗ₘ upperShriek f)]
      refine congrArg (· ≫ ihomMap X ≫ lowerStar f.1)
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, lift_fst, Category.comp_id]
      · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, lift_snd, const_comp]
    have hr : lift (𝟙 (D X).op) (const c) ≫
        ((opFunctor.map (lowerShriek f) ⊗ₘ 𝟙 (D S)) ≫ ihomMap S) =
        opFunctor.map (lowerShriek f) ≫ fixSecondArg (ihomMap S) c := by
      rw [fixSecondArg_def, ← Category.assoc _ _ (ihomMap S), ← Category.assoc _ _ (ihomMap S)]
      refine congrArg (· ≫ ihomMap S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.id_comp,
          Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.comp_id,
          Category.assoc, lift_snd, comp_const]
    rwa [hl, hr] at hEx
  · intro B
    let S := C.δ 0 f.1; let X := C.δ 1 f.1
    have : Quasicategory (D S) := hq S; have : Quasicategory (D X) := hq X
    have hSym (T : C _⦋0⦌) (a : (D T) _⦋0⦌) :
        AreNaturallyEquivalent (fixFirstArg (tensor T) a) (fixSecondArg (tensor T) a) := by
      have h := (hD.2.1 T).2.1.whiskerLeft (lift (𝟙 (D T)) (const a))
      have hl : lift (𝟙 (D T)) (const a) ≫ ((β_ (D T) (D T)).hom ≫ tensor T) =
          fixFirstArg (tensor T) a := by
        rw [fixFirstArg_def, ← Category.assoc, lift_braiding_hom]
      rwa [hl, ← fixSecondArg_def] at h
    have hPF : AreNaturallyEquivalent
        (fixFirstArg (tensor X) ((upperStar f.1).app (op ⦋0⦌) B) ≫ lowerShriek f)
        (lowerShriek f ≫ fixFirstArg (tensor S) B) :=
      ((hSym X ((upperStar f.1).app (op ⦋0⦌) B)).whiskerRight (lowerShriek f)).trans
        ((hD.projFormula_pointwise f B).trans
          ((hSym S B).symm.whiskerLeft (lowerShriek f)))
    exact ((hAdjShriek f).comp (hFiber S B)).rightAdjoint_unique
      (((hFiber X ((upperStar f.1).app (op ⦋0⦌) B)).comp
        (hAdjShriek f)).of_areNaturallyEquivalent_left hPF)

/-- **Relative Poincaré–Verdier Duality**: every symmetric monoidal three-functor formalism extends
to a six-functor formalism in which every cohomologically proper smooth morphism satisfies all five
relative Poincaré–Verdier duality equivalences. -/
theorem exists_sixFunctorExtension_and_poincare_verdier_duality
    (hD : IsThreeFunctorFormalism E D tensor unitObj upperStar lowerShriek) :
    ∃ (ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S) (lowerStar : ∀ g : C _⦋1⦌, D (C.δ 1 g) ⟶ D (C.δ 0 g))
      (upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1)),
      IsSixFunctorExtension E D tensor unitObj upperStar lowerShriek ihomMap lowerStar upperShriek ∧
      ∀ f : E, IsCohomologicallyProper lowerShriek lowerStar f →
        IsCohomologicallySmooth tensor unitObj upperStar upperShriek f →
        SatisfiesPoincareVerdierDuality tensor unitObj upperStar ihomMap lowerStar
          upperShriek f := by
  obtain ⟨ihomMap, lowerStar, upperShriek, hE6⟩ :=
    mann_liu_zheng_six_functor E D tensor unitObj upperStar lowerShriek hD
  exact ⟨ihomMap, lowerStar, upperShriek, hE6, fun f hProp hSmooth ↦
    satisfiesPoincareVerdierDuality_of_sixFunctorExtension hD hE6 f hProp hSmooth⟩

/-- Every symmetric monoidal three-functor formalism equips each fiber `D S` with closed internal
Hom right adjoint to `A ⊗ -` and satisfying the monoidal unit identity. -/
theorem exists_internalHom_of_threeFunctorFormalism
    (hD : IsThreeFunctorFormalism E D tensor unitObj upperStar lowerShriek) :
    ∃ ihomMap : ∀ S, (D S).op ⊗ D S ⟶ D S,
      have := hD.quasicategory
      (∀ (S : C _⦋0⦌) (A : (D S) _⦋0⦌),
        IsInfinityAdjunction (fixFirstArg (tensor S) A)
          (fixFirstArg (ihomMap S) (opObjEquiv.symm A))) ∧
      (∀ S : C _⦋0⦌,
        AreNaturallyEquivalent (fixFirstArg (ihomMap S) (opObjEquiv.symm (unitObj S)))
          (𝟙 (D S))) := by
  obtain ⟨ihomMap, _, _, _, hAdj, hUnit, _⟩ :=
    mann_liu_zheng_six_functor E D tensor unitObj upperStar lowerShriek hD
  exact ⟨ihomMap, hAdj, hUnit⟩

/-- Every symmetric monoidal three-functor formalism equips every shriekable morphism `f : E` with
an exceptional inverse image functor `f^!` right adjoint to `f_!`. -/
theorem exists_exceptionalInverseImage_of_threeFunctorFormalism
    (hD : IsThreeFunctorFormalism E D tensor unitObj upperStar lowerShriek) :
    ∃ upperShriek : ∀ f : E, D (C.δ 0 f.1) ⟶ D (C.δ 1 f.1),
      have := hD.quasicategory
      ∀ f : E, IsInfinityAdjunction (lowerShriek f) (upperShriek f) := by
  obtain ⟨_, _, upperShriek, _, _, _, _, _, hShriek, _⟩ :=
    mann_liu_zheng_six_functor E D tensor unitObj upperStar lowerShriek hD
  exact ⟨upperShriek, hShriek⟩

end Megatheorem

/-! ### 5. Base-case and sharpness witnesses (under standard Lean axioms) -/

section Witnesses

private lemma isTerminalVertex_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (x : X _⦋0⦌) :
    X.IsTerminalVertex x := by
  let e : (Δ[0] : SSet.{u}) ≅ X := IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ hX
  exact (yonedaEquiv.symm.injective (hX.hom_ext _ _) :
    e.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x) ▸
    (stdSimplex.isTerminalVertex_last 0).map_iso e

/-- Base-case witness: on `Δ[0]`, `Set.univ` is a geometric edge class. -/
theorem isGeometricEdgeClass_univ_stdSimplex_zero :
    IsGeometricEdgeClass (Δ[0] : SSet.{u}) Set.univ := by
  refine ⟨inferInstance, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ ↦ ?_⟩
  let hT₀ := stdSimplex.isTerminalObj₀.{u}
  have hS : IsTerminal (slice (cospanOfSquare (hT₀.from ((Δ[1] : SSet.{u}) ⊗ Δ[1])))) :=
    IsTerminal.ofUniqueHom (fun _ ↦ slice.homEquiv.symm ⟨hT₀.from _, hT₀.hom_ext _ _⟩)
      (fun _ _ ↦ slice.hom_ext (hT₀.hom_ext _ _))
  exact ⟨hT₀.from _, hT₀.hom_ext _ _, (isPullbackSquare_iff _).2
    ((slice.isLimit_iff _).2 (isTerminalVertex_of_isTerminal hS _)), trivial⟩

private lemma discrete_composableArrows_eq_const {α : Type u} {n : ℕ}
    (s : (nerve (Discrete α)) _⦋n⦌) (a : α) (hv : ∀ i : Fin (n + 1), (s.obj i).as = a) :
    s = (nerve (Discrete α)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
      (nerveEquiv.symm (Discrete.mk a)) :=
  ComposableArrows.ext (fun i ↦ Discrete.ext (hv i)) (fun _ _ ↦ Subsingleton.elim _ _)

private lemma hom_to_nerve_discrete_eq_const {α : Type u} {X : SSet.{u}}
    (f : X ⟶ nerve (Discrete α)) (a : α)
    (hv : ∀ (n : ℕ) (x : X _⦋n⦌) (i : Fin (n + 1)), ((f.app (op ⦋n⦌) x).obj i).as = a) :
    f = const (nerveEquiv.symm (Discrete.mk a)) :=
  NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    cases n using SimplexCategory.rec with | _ n =>
    exact discrete_composableArrows_eq_const (f.app (op ⦋n⦌) x) a (hv n x))

private lemma cospan_to_nerve_discrete_eq_const {α : Type u}
    (p : (Λ[2, 2] : SSet.{u}) ⟶ nerve (Discrete α)) :
    ∃ a : α, p = const (nerveEquiv.symm (Discrete.mk a)) := by
  let eR := p.app (op ⦋1⦌) (horn.face (2 : Fin 3) 1 (by decide))
  let eB := p.app (op ⦋1⦌) (horn.face (2 : Fin 3) 0 (by decide))
  let a : α := (eR.obj 1).as
  have hR0 : (eR.obj 0).as = a := Discrete.eq_of_hom (eR.map' 0 1)
  have hδ0 : (Λ[2, 2] : SSet.{u}).δ 0 (horn.face (2 : Fin 3) 1 (by decide)) =
      (Λ[2, 2] : SSet.{u}).δ 0 (horn.face (2 : Fin 3) 0 (by decide)) := Subtype.ext <| by
    change (Δ[2] : SSet.{u}).δ 0 (yonedaEquiv (stdSimplex.δ (1 : Fin 3))) =
      (Δ[2] : SSet.{u}).δ 0 (yonedaEquiv (stdSimplex.δ (0 : Fin 3)))
    rw [δ_yonedaEquiv, δ_yonedaEquiv]
    exact congrArg yonedaEquiv
      (yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl))
  have hB1 : (eB.obj 1).as = a :=
    (congrArg (fun z : (nerve (Discrete α)) _⦋0⦌ ↦ (z.obj 0).as)
      (δ_naturality_apply p 0 (horn.face (2 : Fin 3) 0 (by decide)))).symm.trans
      ((congrArg (fun z ↦ ((p.app (op ⦋0⦌) z).obj 0).as) hδ0.symm).trans
        (congrArg (fun z : (nerve (Discrete α)) _⦋0⦌ ↦ (z.obj 0).as)
          (δ_naturality_apply p 0 (horn.face (2 : Fin 3) 1 (by decide)))))
  refine ⟨a, horn.hom_ext p (const (nerveEquiv.symm (Discrete.mk a))) fun j hj ↦ ?_⟩
  fin_cases j
  · exact discrete_composableArrows_eq_const eB a fun i ↦ by
      fin_cases i; exacts [(Discrete.eq_of_hom (eB.map' 0 1)).trans hB1, hB1]
  · exact discrete_composableArrows_eq_const eR a fun i ↦ by fin_cases i; exacts [hR0, rfl]
  · exact absurd rfl hj

private lemma join_vertex_eq_inl_or_inr {K L : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ join K L) :
    (∃ g : Δ[0] ⟶ K, s = g ≫ join.inl K L) ∨ (∃ l : Δ[0] ⟶ L, s = l ≫ join.inr K L) := by
  rcases join.exists_eq_comp_inr_or_exists_eq_comp_map s with ⟨l, hl⟩ | ⟨t, g, rfl⟩
  · exact Or.inr ⟨l, hl⟩
  · by_cases h0 : yonedaEquiv (join.homEquiv t).p 0 = 0
    · refine Or.inl ⟨g, ?_⟩
      have ht : t = join.inl Δ[0] L := join.homEquiv.injective <| JoinData.ext
        (yonedaEquiv.injective (stdSimplex.ext _ _ fun k ↦ by
          fin_cases k
          exact h0.trans (by rw [join.homEquiv_p, join.inl_π, yonedaEquiv_const]; rfl)))
        (fun _ _ _ _ ↦ stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        (fun ⟨n⟩ x hx _ ↦ False.elim <| by
          cases n using SimplexCategory.rec with | _ n =>
          have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0)
            (NatTrans.naturality_apply (join.homEquiv t).p (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x)
          rw [show (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x =
              stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) from
            stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm] at h1
          exact Fin.zero_ne_one (h0.symm.trans (h1.trans ((mem_joinFiber_iff _ 1 x).1 hx 0))))
      rw [ht, join.inl_map]
    · obtain ⟨l, rfl⟩ := join.exists_eq_comp_inr t h0
      exact Or.inr ⟨l, by rw [Category.assoc, join.inr_map, Category.id_comp]⟩

/-- Base-case witness on arbitrary discrete categories (including the `[Nontrivial]` carrier
`nerve (Discrete (ULift Bool))`): `Set.univ` is a geometric edge class on `nerve (Discrete α)`. -/
theorem isGeometricEdgeClass_univ_nerve_discrete (α : Type u) :
    IsGeometricEdgeClass (nerve (Discrete α)) Set.univ := by
  refine ⟨inferInstance, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun p _ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := cospan_to_nerve_discrete_eq_const p
  let b : (nerve (Discrete α)) _⦋0⦌ := nerveEquiv.symm (Discrete.mk a)
  have hT : IsTerminal (slice (const b : (Λ[2, 2] : SSet.{u}) ⟶ nerve (Discrete α))) := by
    refine IsTerminal.ofUniqueHom (fun _ ↦ slice.homEquiv.symm ⟨const b, rfl⟩)
      (fun Z u ↦ slice.homEquiv.injective (Subtype.ext ?_))
    rw [Equiv.apply_symm_apply]
    let v2 : (Λ[2, 2] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm (2 : Fin 3),
      (mem_horn_iff_notMem_range _ _).2 ⟨0, by decide, fun ⟨j, hj⟩ ↦ by fin_cases j; simp at hj⟩⟩
    refine hom_to_nerve_discrete_eq_const (slice.homEquiv u).1 a fun n x i ↦
      (congrArg (fun z : (nerve (Discrete α)) _⦋0⦌ ↦ (z.obj 0).as)
        (NatTrans.naturality_apply (slice.homEquiv u).1
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x)).symm.trans ?_
    let w := (join Z (Λ[2, 2] : SSet.{u})).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x
    rcases join_vertex_eq_inl_or_inr (yonedaEquiv.symm w) with ⟨g, hw⟩ | ⟨l, hl⟩
    · let e := join.coneEdgeEquiv b ((slice.homEquiv u).1.app (op ⦋0⦌) w)
        ⟨join.map g (const v2) ≫ (slice.homEquiv u).1,
          by rw [← Category.assoc, join.inl_map, ← hw, yonedaEquiv_symm_comp]
             exact yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const]),
          by rw [← Category.assoc, join.inr_map, Category.assoc, (slice.homEquiv u).2, comp_const]⟩
      exact (congrArg (fun z : (nerve (Discrete α)) _⦋0⦌ ↦ (z.obj 0).as) e.src_eq).symm.trans
        ((Discrete.eq_of_hom (e.edge.map' 0 1)).trans
          (congrArg (fun z : (nerve (Discrete α)) _⦋0⦌ ↦ (z.obj 0).as) e.tgt_eq))
    · have hcomp := congrArg (fun q : Δ[0] ⟶ nerve (Discrete α) ↦ ((yonedaEquiv q).obj 0).as)
        (show yonedaEquiv.symm w ≫ (slice.homEquiv u).1 = const b by
          rw [hl, Category.assoc, (slice.homEquiv u).2, comp_const])
      rwa [yonedaEquiv_symm_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_eq_app_id,
        const_app_zero] at hcomp
  exact ⟨const b, rfl, (isPullbackSquare_iff _).2
    ((slice.isLimit_iff _).2 (isTerminalVertex_of_isTerminal hT _)), trivial⟩

/-- Sharpness witness: on any nonempty simplicial set `C`, the empty set `∅` is not a geometric
edge class (it omits identity equivalence edges). -/
theorem not_isGeometricEdgeClass_empty (C : SSet.{u}) [C.Nonempty] :
    ¬ IsGeometricEdgeClass C ∅ := fun h ↦ by
  obtain ⟨x⟩ := ‹C.Nonempty›
  exact h.2.1 (Edge.id x).edge
    ((Edge.isEquivalence_iff_of_edge_eq (e := Edge.id x) (e' := Edge.mk' (Edge.id x).edge) rfl).1
      (Edge.isEquivalence_id x))

/-- Sharpness witness: on `Δ[0]`, the empty edge class `∅` is not a geometric edge class. -/
theorem not_isGeometricEdgeClass_empty_stdSimplex_zero :
    ¬ IsGeometricEdgeClass (Δ[0] : SSet.{u}) ∅ := not_isGeometricEdgeClass_empty (Δ[0] : SSet.{u})

/-- Sharpness witness: the inner horn `Λ[2, 1]` is not a quasicategory, hence `(Λ[2, 1], Set.univ)`
is not a geometric edge class. -/
theorem not_isGeometricEdgeClass_of_not_quasicategory :
    ¬ IsGeometricEdgeClass (Λ[2, 1] : SSet.{u}) Set.univ := fun h ↦ by
  have : Quasicategory (Λ[2, 1] : SSet.{u}) := h.1
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (S := (Λ[2, 1] : SSet.{u}))
    (n := 2) (i := (1 : Fin 3)) (by decide) (by decide) (𝟙 (Λ[2, 1] : SSet.{u}))
  have hv (k : Fin 3) : (yonedaEquiv σ).1 k = k := by
    let vk : (Λ[2, 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm k,
      (mem_horn_iff_notMem_range _ _).2 ⟨if k = 0 then 2 else 0, by split_ifs <;> decide,
        fun ⟨j, hj⟩ ↦ by fin_cases j; split_ifs at hj with hk <;> simp_all⟩⟩
    have happ := congrArg (fun f : (Λ[2, 1] : SSet.{u}) ⟶ Λ[2, 1] ↦ (f.app (op ⦋0⦌) vk).1 0) hσ.symm
    have hnat := congrArg (fun z : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ z.1 0)
      (NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)))
    change (σ.app (op ⦋0⦌) (Λ[2, 1].ι.app (op ⦋0⦌) vk)).1 0 = k at happ
    rw [show Λ[2, 1].ι.app (op ⦋0⦌) vk = (Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) from
      stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl] at happ
    exact (congrArg (fun z : (Λ[2, 1] : SSet.{u}) _⦋2⦌ ↦ z.1 k)
      (stdSimplex.yonedaEquiv_eq_app_id σ)).trans (hnat.symm.trans happ)
  exact objEquiv_symm_notMem_horn_of_isIso (n := 2) (1 : Fin 3) (𝟙 ⦋2⦌)
    ((stdSimplex.ext _ _ hv : (yonedaEquiv σ).1 = stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) ▸
      (yonedaEquiv σ).2)

/-- Sharpness witness on the `[Nontrivial]` quasicategory `Δ[2]`: omitting the composite edge
`0 → 2` preserves all equivalence edges yet fails closure under composition, hence does not form a
geometric edge class. -/
theorem not_isGeometricEdgeClass_missing_composition_stdSimplex_two :
    let E : Set ((Δ[2] : SSet.{u}) _⦋1⦌) := { e | e ≠ stdSimplex.edge 2 0 2 (by decide) }
    (∀ e : (Δ[2] : SSet.{u}) _⦋1⦌, (Edge.mk' e).IsEquivalence → e ∈ E) ∧
      ¬ IsGeometricEdgeClass (Δ[2] : SSet.{u}) E := by
  intro E; refine ⟨fun e he hEq ↦ ?_, fun hG ↦ ?_⟩
  · have hle : e 1 ≤ e 0 := (stdSimplex.nonempty_edge_iff (e 1) (e 0)).1
      ⟨he.invStruct.inv.ofEq (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
        (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)⟩
    rw [hEq] at hle; exact absurd hle (by decide)
  · let σ : (Δ[2] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
    exact hG.2.2.1 σ
      (fun h ↦ absurd (congrArg (fun x : (Δ[2] : SSet.{u}) _⦋1⦌ ↦ x 1) h) (by decide))
      (fun h ↦ absurd (congrArg (fun x : (Δ[2] : SSet.{u}) _⦋1⦌ ↦ x 0) h) (by decide))
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)

end Witnesses

end SSet
