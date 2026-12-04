module

public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.Meta.Megatheorem
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic

import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Presentable $\infty$-Categories, Adjoint Functor Theorem, and Lurie's Giraud Theorem

Intrinsic Giraud and van Kampen descent predicates on large quasicategories, canonical megatheorems
for presentable $\infty$-categories and $\infty$-topoi
(`SSet.simpson_lurie_presentable_adjoint_functor`, `SSet.lurie_giraud_infinity_topos`), their
`@[megatheorem_corollary]` consequences (including Cartesian closure of every $\infty$-topos), and
unmarked (under standard Lean axioms) base-case and hypothesis-sharpness witnesses.

## Main declarations

* **Under standard Lean axioms, predicates & bridges**: `SSet.IsBaseChangeFunctor`,
  `SSet.HasUniversalColimitsInfty`,
  `SSet.HasDisjointCoproductsInfty`, `SSet.IsGroupoidObjectInfty`,
  `SSet.HasEffectiveGroupoidsInfty`, `SSet.SatisfiesIntrinsicGiraud`, `SSet.HasVanKampenDescent`,
  `SSet.IsProductFunctor`, `SSet.IsCartesianClosedInfty`, `SSet.hasFiniteLimits_of_hasSmallLimits`,
  `SSet.hasFiniteColimits_of_hasSmallColimits`, `SSet.exists_isTerminalVertex_of_hasSmallLimits`,
  `SSet.exists_isInitialVertex_of_hasSmallColimits`.
* **Canonical megatheorems**: `SSet.simpson_lurie_presentable_adjoint_functor`,
  `SSet.lurie_giraud_infinity_topos`.
* **`@[megatheorem_corollary]` consequences**:
  `SSet.isPresentable_iff_exists_accessibleLocalization_presheaf`,
  `SSet.hasSmallLimits_of_isPresentable`, `SSet.hasFiniteLimits_of_isPresentable`,
  `SSet.isLeftAdjointMap_iff_preservesSmallColimits_of_isPresentable`,
  `SSet.isRightAdjointMap_iff_preservesSmallLimits_and_accessible_of_isPresentable`,
  `SSet.isInfinityTopos_iff_satisfiesIntrinsicGiraud`,
  `SSet.isInfinityTopos_iff_hasVanKampenDescent`,
  `SSet.satisfiesIntrinsicGiraud_iff_hasVanKampenDescent`, `SSet.isPresentable_of_isInfinityTopos`,
  `SSet.hasSmallLimits_of_isInfinityTopos`, `SSet.exists_isTerminalVertex_of_isInfinityTopos`,
  `SSet.isCartesianClosedInfty_of_isInfinityTopos`, `SSet.isPresentable_presheafInfty`.
* **Witnesses (under standard Lean axioms) (unmarked)**:
  `SSet.isInfinityAdjunction_nerve_galoisConnection`,
  `SSet.exists_nontrivial_galoisConnection_isInfinityAdjunction`,
  `SSet.isAccessibleLocalization_presheafInfty_self`, `SSet.isInfinityTopos_presheafInfty`,
  `SSet.exists_nontrivial_isInfinityTopos_presheafInfty`,
  `SSet.not_isPresentable_nerve_discrete_bool_witness`,
  `SSet.not_satisfiesIntrinsicGiraud_nerve_discrete_bool`,
  `SSet.not_hasVanKampenDescent_nerve_discrete_bool`,
  `SSet.not_isLeftAdjointMap_constFalse_nerve_discrete_bool`,
  `SSet.not_preservesSmallColimits_and_not_isLeftAdjointMap_constOne_nerve_fin_two`.
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

universe u

namespace SSet

/-! ### 1. Under standard Lean axioms, simplicial helpers and small-to-finite limit/colimit
bridges -/

section SimplicialHelpers

/-- The canonical map `(Δ[1] : SSet.{u}) ⟶ X` associated to an edge `e : X.Edge x y`. -/
def edgeHom {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) : (Δ[1] : SSet.{u}) ⟶ X :=
  yonedaEquiv.symm e.edge
/-- Propositional unfolding of `SSet.edgeHom`. -/
lemma edgeHom_def {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    edgeHom e = yonedaEquiv.symm e.edge := by rfl
private lemma δ_one_comp_edgeHom {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ edgeHom e = const x :=
  yonedaEquiv.injective (by
    rw [edgeHom_def, ← yonedaEquiv_naturality, Equiv.apply_symm_apply, yonedaEquiv_const]
    exact e.src_eq)
private lemma δ_zero_comp_edgeHom {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ edgeHom e = const y :=
  yonedaEquiv.injective (by
    rw [edgeHom_def, ← yonedaEquiv_naturality, Equiv.apply_symm_apply, yonedaEquiv_const]
    exact e.tgt_eq)
/-- Restriction of cones over an edge `e : X.Edge x y` to its source vertex `x`. -/
noncomputable def sliceEdgeSrc {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    slice (edgeHom e) ⟶ slice (const x : Δ[0] ⟶ X) :=
  slice.map (SSet.stdSimplex.map (SimplexCategory.δ 1)) (𝟙 X)
    (by rw [Category.comp_id, δ_one_comp_edgeHom])
/-- Propositional unfolding of `SSet.sliceEdgeSrc`. -/
lemma sliceEdgeSrc_def {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    sliceEdgeSrc e = slice.map (SSet.stdSimplex.map (SimplexCategory.δ 1)) (𝟙 X)
      (by rw [Category.comp_id, δ_one_comp_edgeHom]) := by rfl
/-- Restriction of cones over an edge `e : X.Edge x y` to its target vertex `y`. -/
noncomputable def sliceEdgeTgt {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    slice (edgeHom e) ⟶ slice (const y : Δ[0] ⟶ X) :=
  slice.map (SSet.stdSimplex.map (SimplexCategory.δ 0)) (𝟙 X)
    (by rw [Category.comp_id, δ_zero_comp_edgeHom])
/-- Propositional unfolding of `SSet.sliceEdgeTgt`. -/
lemma sliceEdgeTgt_def {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    sliceEdgeTgt e = slice.map (SSet.stdSimplex.map (SimplexCategory.δ 0)) (𝟙 X)
      (by rw [Category.comp_id, δ_zero_comp_edgeHom]) := by rfl

/-- The `u`-small discrete diagram in `X : SSet.{u + 1}` indexed by `f : I → X _⦋0⦌`. -/
def discreteDiagram {X : SSet.{u + 1}} {I : Type u} (f : I → X _⦋0⦌) :
    uliftFunctor.{u + 1, u}.obj ((Functor.const SimplexCategoryᵒᵖ).obj I) ⟶ X where
  app n := ↾fun i ↦ X.map (n.unop.const ⦋0⦌ 0).op (f i.down)
  naturality n m φ := by
    ext i; change X.map (m.unop.const ⦋0⦌ 0).op (f i.down) =
      X.map φ (X.map (n.unop.const ⦋0⦌ 0).op (f i.down))
    rw [← ConcreteCategory.comp_apply, ← X.map_comp,
      show (m.unop.const ⦋0⦌ 0).op = (n.unop.const ⦋0⦌ 0).op ≫ φ from
        Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
/-- Propositional unfolding of `SSet.discreteDiagram` at degree `n`. -/
lemma discreteDiagram_app {X : SSet.{u + 1}} {I : Type u} (f : I → X _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (i : ULift.{u + 1, u} I) :
    (discreteDiagram f).app n i = X.map (n.unop.const ⦋0⦌ 0).op (f i.down) := by rfl
/-- Binary discrete diagram in `X : SSet.{u}` picking out `x` (at `false`) and `y` (`true`). -/
noncomputable def pairDiagram {X : SSet.{u}} (x y : X _⦋0⦌) :
    (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) ⟶ X :=
  (constHomEquiv (ULift.{u} Bool)).symm fun b ↦ if b.down then y else x
/-- Propositional unfolding of `SSet.pairDiagram`. -/
lemma pairDiagram_def {X : SSet.{u}} (x y : X _⦋0⦌) :
    pairDiagram x y =
      (constHomEquiv (ULift.{u} Bool)).symm fun b ↦ if b.down then y else x := by rfl
/-- Canonical leg edge `Δ[1] ⟶ X` from `p(k)` to the apex of a cocone `c` under `p : K ⟶ X`. -/
noncomputable def coconeLeg {K X : SSet.{u}} (p : K ⟶ X) (c : (coslice p) _⦋0⦌) (k : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  (join.stdSimplexIso 0 0).inv ≫ join.map (const k) (𝟙 Δ[0]) ≫ (coslice.objEquiv c).1
/-- Propositional unfolding of `SSet.coconeLeg`. -/
lemma coconeLeg_def {K X : SSet.{u}} (p : K ⟶ X) (c : (coslice p) _⦋0⦌) (k : K _⦋0⦌) :
    coconeLeg p c k = (join.stdSimplexIso 0 0).inv ≫
      join.map (const k) (𝟙 Δ[0]) ≫ (coslice.objEquiv c).1 := by rfl

/-- Top-left corner `(0, 0)` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ X`. -/
def squareTopLeft {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : X _⦋0⦌ :=
  σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
/-- Propositional unfolding of `SSet.squareTopLeft`. -/
lemma squareTopLeft_def {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    squareTopLeft σ =
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by rfl
/-- Right vertical edge `(1, 0) → (1, 1)` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ X`. -/
def squareRightEdge {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : (Δ[1] : SSet.{u}) ⟶ X :=
  lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ
/-- Propositional unfolding of `SSet.squareRightEdge`. -/
lemma squareRightEdge_def {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    squareRightEdge σ = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ := by rfl
/-- Bottom horizontal edge `(0, 1) → (1, 1)` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ X`. -/
def squareBottomEdge {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : (Δ[1] : SSet.{u}) ⟶ X :=
  lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ
/-- Propositional unfolding of `SSet.squareBottomEdge`. -/
lemma squareBottomEdge_def {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    squareBottomEdge σ = lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ := by rfl
/-- The `u`-small nerve of `SimplexCategoryᵒᵖ`, lifted into `SSet.{u}`. -/
abbrev nerveSimplexOp : SSet.{u} := uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ)
/-- Propositional unfolding of `SSet.nerveSimplexOp`. -/
lemma nerveSimplexOp_def :
    nerveSimplexOp.{u} = uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) := rfl

private lemma eq_id_comp_id {C : Type*} [Category* C] {x y : C} (f : x ⟶ y) :
    f = 𝟙 x ≫ f ≫ 𝟙 y := by simp
private def squareObj {C : Type} (a b c d : C) (p : Fin 2 × Fin 2) : C :=
  if p.1 = 0 then (if p.2 = 0 then a else c) else (if p.2 = 0 then b else d)

private def squareHom {C : Type} [Category.{0} C] {a b c d : C}
    (f : a ⟶ b) (g : a ⟶ c) (h : b ⟶ d) (k : c ⟶ d) {p q : Fin 2 × Fin 2} (φ : p ⟶ q) :
    squareObj a b c d p ⟶ squareObj a b c d q := by
  have h1 : p.1 ≤ q.1 := leOfHom φ.1; have h2 : p.2 ≤ q.2 := leOfHom φ.2
  dsimp only [squareObj]; split_ifs
  all_goals first
    | exact 𝟙 _
    | exact g
    | exact f
    | exact f ≫ h
    | exact k
    | exact h
    | omega

private def squareFunctor {C : Type} [Category.{0} C] {a b c d : C}
    (f : a ⟶ b) (g : a ⟶ c) (h : b ⟶ d) (k : c ⟶ d) (w : f ≫ h = g ≫ k) :
    (Fin 2 × Fin 2) ⥤ C where
  obj := squareObj a b c d
  map := squareHom f g h k
  map_id p := by obtain ⟨p₁, p₂⟩ := p; fin_cases p₁ <;> fin_cases p₂ <;> rfl
  map_comp {p q r} φ ψ := by
    obtain ⟨p₁, p₂⟩ := p; obtain ⟨q₁, q₂⟩ := q; obtain ⟨r₁, r₂⟩ := r
    have h1 : p₁ ≤ q₁ := leOfHom φ.1; have h2 : p₂ ≤ q₂ := leOfHom φ.2
    have h3 : q₁ ≤ r₁ := leOfHom ψ.1; have h4 : q₂ ≤ r₂ := leOfHom ψ.2
    fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all [squareHom, squareObj]

private def squareToULiftNerve {C : Type} [Category.{0} C] (F : (Fin 2 × Fin 2) ⥤ C) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      uliftFunctor.{u + 1, u}.obj (uliftFunctor.{u, 0}.obj (nerve C)) where
  app := fun ⟨⟨k⟩⟩ ↦ ↾fun p ↦ ULift.up (ULift.up (
    ({ obj i := (p.1 i, p.2 i)
       map h := (homOfLE (stdSimplex.monotone_apply p.1 h.le),
         homOfLE (stdSimplex.monotone_apply p.2 h.le))
       map_id _ := rfl, map_comp _ _ := rfl } : Fin (k + 1) ⥤ Fin 2 × Fin 2) ⋙ F))
  naturality := fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ _ ↦ by
    ext p; apply ULift.ext; apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_id_comp_id _)

/-- Commutative partition square `Δ[1] ⊗ Δ[1] ⟶ X` induced by a simplicial object `U` and a
partition `ι₁ : ⦋m₁⦌ ⟶ ⦋n⦌`, `ι₂ : ⦋m₂⦌ ⟶ ⦋n⦌` meeting at `j₁ ≫ ι₁ = j₂ ≫ ι₂`. -/
def partitionSquare {X : SSet.{u + 1}}
    (U : uliftFunctor.{u + 1, u}.obj nerveSimplexOp.{u} ⟶ X)
    {n m₁ m₂ : ℕ} (ι₁ : ⦋m₁⦌ ⟶ ⦋n⦌) (ι₂ : ⦋m₂⦌ ⟶ ⦋n⦌)
    (j₁ : ⦋0⦌ ⟶ ⦋m₁⦌) (j₂ : ⦋0⦌ ⟶ ⦋m₂⦌) (hw : j₁ ≫ ι₁ = j₂ ≫ ι₂) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
  squareToULiftNerve
    (squareFunctor ι₁.op ι₂.op j₁.op j₂.op (by rw [← op_comp, ← op_comp, hw])) ≫ U

private def sqCut {n : ℕ} (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌) : (Δ[n] : SSet.{u}) ⟶ Δ[1] :=
  yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j ↦ if p.1 j = 1 ∧ p.2 j = 1 then 1 else 0, fun a b hab ↦ by
      dsimp only; split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact absurd ⟨le_antisymm (Fin.le_last _) (h₁.1 ▸ stdSimplex.monotone_apply p.1 hab),
          le_antisymm (Fin.le_last _) (h₁.2 ▸ stdSimplex.monotone_apply p.2 hab)⟩ h₂
      · exact Fin.zero_le _
      · exact le_rfl⟩))

private def sqLeftCoord (a b : Fin 2) : Fin 3 :=
  if a = 0 ∧ b = 0 then 0 else if a = 1 ∧ b = 0 then 1 else 2

private lemma sqLeftCoord_mono {a₁ b₁ a₂ b₂ : Fin 2} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (h1 : ¬ (a₁ = 1 ∧ b₁ = 1)) (h2 : ¬ (a₂ = 1 ∧ b₂ = 1)) :
    sqLeftCoord a₁ b₁ ≤ sqLeftCoord a₂ b₂ := by
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp_all [sqLeftCoord]

private def sqLeftMap {n : ℕ} (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌) :
    (joinFiber (sqCut p) 0 : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}) where
  app := fun ⟨⟨m⟩⟩ ↦ ↾fun s ↦
    have hnot (t : Fin (m + 1)) : ¬ (p.1 (s.1 t) = 1 ∧ p.2 (s.1 t) = 1) := fun h ↦ by
      have ht := (mem_joinFiber_iff (sqCut p) 0 s.1).1 s.2 t
      rw [stdSimplex.hom_app_apply, show yonedaEquiv (sqCut p) (s.1 t) = 1 by
        change (if p.1 (s.1 t) = 1 ∧ p.2 (s.1 t) = 1 then (1 : Fin 2) else 0) = 1; simp [h]] at ht
      exact absurd ht (by decide)
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun j ↦ sqLeftCoord (p.1 (s.1 j)) (p.2 (s.1 j)), fun a b hab ↦
        sqLeftCoord_mono (stdSimplex.monotone_apply p.1 (stdSimplex.monotone_apply s.1 hab))
          (stdSimplex.monotone_apply p.2 (stdSimplex.monotone_apply s.1 hab)) (hnot a) (hnot b)⟩),
      by
        rw [mem_horn_iff_notMem_range]
        by_cases h1 : ∃ j : Fin (m + 1), p.1 (s.1 j) = 1 ∧ p.2 (s.1 j) = 0
        · refine ⟨2, by decide, fun ⟨k, hk⟩ ↦ ?_⟩
          obtain ⟨j, hj1, hj2⟩ := h1; have hnotk := hnot k
          have hk01 : p.1 (s.1 k) = 0 ∧ p.2 (s.1 k) = 1 := by
            change sqLeftCoord (p.1 (s.1 k)) (p.2 (s.1 k)) = 2 at hk
            generalize p.1 (s.1 k) = u at hk hnotk; generalize p.2 (s.1 k) = v at hk hnotk
            fin_cases u <;> fin_cases v <;> simp_all [sqLeftCoord]
          rcases le_total j k with hjk | hkj
          · have hle := stdSimplex.monotone_apply p.1 (stdSimplex.monotone_apply s.1 hjk)
            dsimp only at hle; rw [hj1, hk01.1] at hle; exact absurd hle (by decide)
          · have hle := stdSimplex.monotone_apply p.2 (stdSimplex.monotone_apply s.1 hkj)
            dsimp only at hle; rw [hk01.2, hj2] at hle; exact absurd hle (by decide)
        · refine ⟨1, by decide, fun ⟨k, hk⟩ ↦ h1 ⟨k, ?_⟩⟩
          change sqLeftCoord (p.1 (s.1 k)) (p.2 (s.1 k)) = 1 at hk
          generalize p.1 (s.1 k) = u at hk; generalize p.2 (s.1 k) = v at hk
          fin_cases u <;> fin_cases v <;> simp_all [sqLeftCoord]⟩
  naturality := fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ _ ↦ by
    ext s; apply Subtype.ext; exact stdSimplex.ext _ _ fun _ ↦ rfl

/-- Canonical comparison map `Δ[1] ⊗ Δ[1] ⟶ Λ[2, 0] ⋆ Δ[0]` sending `(0, 0), (1, 0), (0, 1)` to
`0, 1, 2` of `Λ[2, 0]` and `(1, 1)` to the cocone vertex of `Δ[0]`. -/
noncomputable def squareToPushoutCocone :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ join (Λ[2, 0] : SSet.{u}) Δ[0] where
  app := fun ⟨⟨_⟩⟩ ↦ ↾fun p ↦ join.objEquiv.symm
    ⟨sqCut p, sqLeftMap p, stdSimplex.isTerminalObj₀.from _⟩
  naturality := fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ φ ↦ by
    ext p; refine join.objEquiv.injective ?_
    change join.objEquiv (join.objEquiv.symm _) =
      join.objEquiv ((join (Λ[2, 0] : SSet.{u}) Δ[0]).map φ (join.objEquiv.symm _))
    rw [join.objEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine JoinData.ext ?_ (fun ⟨⟨_⟩⟩ _ _ _ ↦ Subtype.ext (stdSimplex.ext _ _ fun _ ↦ rfl))
      (fun ⟨⟨_⟩⟩ _ _ _ ↦ stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    apply yonedaEquiv.injective
    rw [JoinData.precomp_p, ← yonedaEquiv_naturality]; exact stdSimplex.ext _ _ fun _ ↦ rfl

private lemma horn_two_zero_not_one_and_two {m : ℕ} (s : (Λ[2, 0] : SSet.{u}) _⦋m⦌)
    (i j : Fin (m + 1)) : ¬ (s.1 i = 1 ∧ s.1 j = 2) := by
  rintro ⟨hi, hj⟩; obtain ⟨k, hk0, hnot⟩ := (mem_horn_iff_notMem_range s.1 0).1 s.2
  fin_cases k; exacts [hk0 rfl, hnot ⟨i, hi⟩, hnot ⟨j, hj⟩]

private def cechSpanObj (a : Fin 3) : SimplexCategoryᵒᵖ := if a = 0 then op ⦋1⦌ else op ⦋0⦌
private def cechSpanHom {a b : Fin 3} (h : a ≤ b) : cechSpanObj a ⟶ cechSpanObj b := by
  dsimp only [cechSpanObj]; split_ifs with ha hb hb
  · exact 𝟙 (op ⦋1⦌)
  · exact if b = 1 then (SimplexCategory.δ 1).op else (SimplexCategory.δ 0).op
  · omega
  · exact 𝟙 (op ⦋0⦌)
private lemma cechSpanHom_id (a : Fin 3) : cechSpanHom (le_refl a) = 𝟙 (cechSpanObj a) := by
  fin_cases a <;> rfl
private lemma cechSpanHom_comp {a b c : Fin 3} (h₁ : a ≤ b) (h₂ : b ≤ c)
    (h12 : ¬ (b = 1 ∧ c = 2)) :
    cechSpanHom (h₁.trans h₂) = cechSpanHom h₁ ≫ cechSpanHom h₂ := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (try exact absurd h₁ (by decide)) <;> (try exact absurd h₂ (by decide)) <;>
    simp_all [cechSpanHom, cechSpanObj]

/-- Canonical Čech span `Λ[2, 0] ⟶ uliftFunctor (nerveSimplexOp)` sending `0 ↦ op ⦋1⦌`,
`1 ↦ op ⦋0⦌` via `d₁`, and `2 ↦ op ⦋0⦌` via `d₀`. -/
def cechSpan :
    (Λ[2, 0] : SSet.{u + 1}) ⟶ uliftFunctor.{u + 1, u}.obj nerveSimplexOp.{u} where
  app := fun ⟨⟨_⟩⟩ ↦ ↾fun s ↦ ULift.up (ULift.up
    { obj i := cechSpanObj (s.1 i)
      map h := cechSpanHom (stdSimplex.monotone_apply s.1 h.le)
      map_id i := cechSpanHom_id (s.1 i)
      map_comp {i j k} h₁ h₂ := cechSpanHom_comp (stdSimplex.monotone_apply s.1 h₁.le)
        (stdSimplex.monotone_apply s.1 h₂.le) (horn_two_zero_not_one_and_two s j k) })
  naturality := fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ _ ↦ by
    ext s; apply ULift.ext; apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_id_comp_id _)

/-- Čech augmentation square `U_1 ⇉ U_0 → |U|` for a simplicial object `U` and cocone `c`. -/
noncomputable def cechAugmentationSquare {X : SSet.{u + 1}}
    (U : uliftFunctor.{u + 1, u}.obj nerveSimplexOp.{u} ⟶ X) (c : (coslice U) _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
  squareToPushoutCocone ≫ join.map cechSpan (𝟙 Δ[0]) ≫ (coslice.objEquiv c).1
/-- Propositional unfolding of `SSet.cechAugmentationSquare`. -/
lemma cechAugmentationSquare_def {X : SSet.{u + 1}}
    (U : uliftFunctor.{u + 1, u}.obj nerveSimplexOp.{u} ⟶ X) (c : (coslice U) _⦋0⦌) :
    cechAugmentationSquare U c =
      squareToPushoutCocone ≫ join.map cechSpan (𝟙 Δ[0]) ≫ (coslice.objEquiv c).1 := by rfl

private lemma small_of_finite_type (α : Type (u + 1)) [Finite α] : Small.{u} α := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact ⟨ULift.{u} (Fin n), ⟨e.trans Equiv.ulift.symm⟩⟩

private noncomputable def shrinkFiniteSSet (K : SSet.{u + 1}) [K.Finite] : SSet.{u} where
  obj n := have := small_of_finite_type.{u} (K.obj n); Shrink.{u} (K.obj n)
  map {n m} f := have := small_of_finite_type.{u} (K.obj n)
    have := small_of_finite_type.{u} (K.obj m)
    ↾fun x ↦ equivShrink (K.obj m) (K.map f ((equivShrink (K.obj n)).symm x))
  map_id n := by have := small_of_finite_type.{u} (K.obj n); ext x; simp
  map_comp {n m k} f g := by
    have := small_of_finite_type.{u} (K.obj n); have := small_of_finite_type.{u} (K.obj m)
    have := small_of_finite_type.{u} (K.obj k); ext x; simp

private noncomputable def uliftShrinkFiniteSSetIso (K : SSet.{u + 1}) [K.Finite] :
    uliftFunctor.{u + 1, u}.obj (shrinkFiniteSSet.{u} K) ≅ K :=
  NatIso.ofComponents
    (fun n ↦ have := small_of_finite_type.{u} (K.obj n)
      Equiv.toIso (Equiv.ulift.trans (equivShrink (K.obj n)).symm))
    (fun {n m} _ ↦ by
      have := small_of_finite_type.{u} (K.obj n); have := small_of_finite_type.{u} (K.obj m)
      ext x; exact (equivShrink (K.obj m)).symm_apply_apply _)

/-- Every large simplicial set admitting all small limits admits all finite limits. -/
theorem hasFiniteLimits_of_hasSmallLimits {C : SSet.{u + 1}} (hC : HasSmallLimits C) :
    HasFiniteLimits C := by
  rw [hasSmallLimits_iff] at hC; rw [hasFiniteLimits_iff]; intro K _ p
  let e := uliftShrinkFiniteSSetIso.{u} K
  obtain ⟨c₀, hc₀⟩ := (hasLimit_iff _).1 (hC (shrinkFiniteSSet.{u} K) (e.hom ≫ p))
  let iso : slice (e.hom ≫ p) ≅ slice p :=
    { hom := slice.map e.inv (𝟙 C) (by simp), inv := slice.map e.hom (𝟙 C) (by simp)
      hom_inv_id := by rw [slice.map_comp]; exact slice.hom_ext (by simp)
      inv_hom_id := by rw [slice.map_comp]; exact slice.hom_ext (by simp) }
  exact (hasLimit_iff _).2 ⟨iso.hom.app (op ⦋0⦌) c₀,
    (slice.isLimit_iff _).2 ((isTerminalVertex_iff_of_iso iso c₀).2 ((slice.isLimit_iff _).1 hc₀))⟩

/-- Every large simplicial set admitting all small colimits admits all finite colimits. -/
theorem hasFiniteColimits_of_hasSmallColimits {C : SSet.{u + 1}} (hC : HasSmallColimits C) :
    HasFiniteColimits C := by
  rw [hasSmallColimits_iff] at hC; rw [hasFiniteColimits_iff]; intro K _ p
  let e := uliftShrinkFiniteSSetIso.{u} K
  obtain ⟨c₀, hc₀⟩ := (hasColimit_iff _).1 (hC (shrinkFiniteSSet.{u} K) (e.hom ≫ p))
  let iso : coslice (e.hom ≫ p) ≅ coslice p :=
    { hom := coslice.map e.inv (𝟙 C) (by simp), inv := coslice.map e.hom (𝟙 C) (by simp)
      hom_inv_id := by rw [coslice.map_comp]; exact coslice.hom_ext (by simp)
      inv_hom_id := by rw [coslice.map_comp]; exact coslice.hom_ext (by simp) }
  exact (hasColimit_iff _).2 ⟨iso.hom.app (op ⦋0⦌) c₀, (coslice.isColimit_iff _).2
    ((isInitialVertex_iff_of_iso iso c₀).2 ((coslice.isColimit_iff _).1 hc₀))⟩

/-- Every large simplicial set admitting all small limits has a terminal vertex. -/
theorem exists_isTerminalVertex_of_hasSmallLimits {C : SSet.{u + 1}} (hC : HasSmallLimits C) :
    ∃ t : C _⦋0⦌, C.IsTerminalVertex t := by
  rw [hasSmallLimits_iff] at hC
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hK : ¬ (uliftFunctor.{u + 1, u}.obj K).Nonempty := fun ⟨v⟩ ↦ v.down.2
  obtain ⟨c, hc⟩ := (hasLimit_iff _).1 (hC K ((isInitialOfNotNonempty hK).to C))
  exact ⟨(slice.π _).app (op ⦋0⦌) c, (slice.isLimit_iff_isTerminalVertex_π _ hK c).1 hc⟩

/-- Every large simplicial set admitting all small colimits has an initial vertex. -/
theorem exists_isInitialVertex_of_hasSmallColimits {C : SSet.{u + 1}} (hC : HasSmallColimits C) :
    ∃ s : C _⦋0⦌, C.IsInitialVertex s := by
  rw [hasSmallColimits_iff] at hC
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hK : ¬ (uliftFunctor.{u + 1, u}.obj K).Nonempty := fun ⟨v⟩ ↦ v.down.2
  obtain ⟨c, hc⟩ := (hasColimit_iff _).1 (hC K ((isInitialOfNotNonempty hK).to C))
  exact ⟨(coslice.π _).app (op ⦋0⦌) c, (coslice.isColimit_iff_isInitialVertex_π _ hK c).1 hc⟩

end SimplicialHelpers

/-! ### 2. standard Lean axioms Giraud, descent, and Cartesian closure predicates -/

section GiraudAndDescentPredicates

/-- `R : X_{/y} ⟶ X_{/x}` is a base-change functor along `e : X.Edge x y` when it is right adjoint
in `SSet.QCat` to a postcomposition functor `L : X_{/x} ⟶ X_{/y}` with
`sliceEdgeSrc e ≫ L ≃ sliceEdgeTgt e`. -/
def IsBaseChangeFunctor {X : SSet.{u + 1}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : X.Edge x y) (R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X)) : Prop :=
  ∃ L : slice (const x : Δ[0] ⟶ X) ⟶ slice (const y : Δ[0] ⟶ X),
    AreNaturallyEquivalent (sliceEdgeSrc e ≫ L) (sliceEdgeTgt e) ∧ IsInfinityAdjunction L R
@[simp, grind =] lemma isBaseChangeFunctor_iff {X : SSet.{u + 1}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : X.Edge x y) (R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X)) :
    IsBaseChangeFunctor e R ↔ ∃ L : slice (const x : Δ[0] ⟶ X) ⟶ slice (const y : Δ[0] ⟶ X),
      AreNaturallyEquivalent (sliceEdgeSrc e ≫ L) (sliceEdgeTgt e) ∧
      IsInfinityAdjunction L R := Iff.rfl

/-- `X : SSet.{u + 1}` has universal small colimits (HTT §6.1.0, Theorem 6.1.0.6) when `X` is a
quasicategory such that base-change functors along every edge exist and preserve small colimits. -/
def HasUniversalColimitsInfty (X : SSet.{u + 1}) : Prop :=
  ∃ _ : Quasicategory X, ∀ {x y : X _⦋0⦌} (e : X.Edge x y),
    (∃ R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X), IsBaseChangeFunctor e R) ∧
    ∀ R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X),
      IsBaseChangeFunctor e R → PreservesSmallColimits R
@[simp, grind =] lemma hasUniversalColimitsInfty_iff (X : SSet.{u + 1}) :
    HasUniversalColimitsInfty X ↔ ∃ _ : Quasicategory X, ∀ {x y : X _⦋0⦌} (e : X.Edge x y),
      (∃ R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X), IsBaseChangeFunctor e R) ∧
      ∀ R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X),
        IsBaseChangeFunctor e R → PreservesSmallColimits R := Iff.rfl

/-- `X : SSet.{u + 1}` has disjoint small coproducts (HTT Theorem 6.1.0.6) when for every small
family `f`, colimit cocone `c` for `discreteDiagram f`, and `i ≠ j`, every pullback square on the
`i`-th and `j`-th coprojections has an initial vertex at `(0, 0)`. -/
def HasDisjointCoproductsInfty (X : SSet.{u + 1}) : Prop :=
  ∀ (I : Type u) (f : I → X _⦋0⦌) (c : (coslice (discreteDiagram f)) _⦋0⦌),
    coslice.IsColimit (discreteDiagram f) c → ∀ {i j : I}, i ≠ j →
    ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare σ →
      squareRightEdge σ = coconeLeg (discreteDiagram f) c (ULift.up i) →
      squareBottomEdge σ = coconeLeg (discreteDiagram f) c (ULift.up j) →
      X.IsInitialVertex (squareTopLeft σ)
@[simp, grind =] lemma hasDisjointCoproductsInfty_iff (X : SSet.{u + 1}) :
    HasDisjointCoproductsInfty X ↔
      ∀ (I : Type u) (f : I → X _⦋0⦌) (c : (coslice (discreteDiagram f)) _⦋0⦌),
        coslice.IsColimit (discreteDiagram f) c → ∀ {i j : I}, i ≠ j →
        ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare σ →
          squareRightEdge σ = coconeLeg (discreteDiagram f) c (ULift.up i) →
          squareBottomEdge σ = coconeLeg (discreteDiagram f) c (ULift.up j) →
          X.IsInitialVertex (squareTopLeft σ) := Iff.rfl

/-- A simplicial object `U : N(Δᵒᵖ) ⟶ X` is a groupoid object (HTT Definition 6.1.2.7) when every
partition `[n] = S ∪ S'` meeting in a single vertex `{s}` maps to a pullback square in `X`. -/
def IsGroupoidObjectInfty {X : SSet.{u + 1}}
    (U : uliftFunctor.{u + 1, u}.obj nerveSimplexOp.{u} ⟶ X) : Prop :=
  ∀ {n m₁ m₂ : ℕ} (ι₁ : ⦋m₁⦌ ⟶ ⦋n⦌) (ι₂ : ⦋m₂⦌ ⟶ ⦋n⦌)
    (j₁ : ⦋0⦌ ⟶ ⦋m₁⦌) (j₂ : ⦋0⦌ ⟶ ⦋m₂⦌) (hw : j₁ ≫ ι₁ = j₂ ≫ ι₂),
    Function.Injective ι₁.toOrderHom → Function.Injective ι₂.toOrderHom →
    Set.range ι₁.toOrderHom ∪ Set.range ι₂.toOrderHom = Set.univ →
    Set.range ι₁.toOrderHom ∩ Set.range ι₂.toOrderHom = {ι₁.toOrderHom (j₁.toOrderHom 0)} →
    IsPullbackSquare (partitionSquare U ι₁ ι₂ j₁ j₂ hw)
@[simp, grind =] lemma isGroupoidObjectInfty_iff {X : SSet.{u + 1}}
    (U : uliftFunctor.{u + 1, u}.obj nerveSimplexOp.{u} ⟶ X) :
    IsGroupoidObjectInfty U ↔
      ∀ {n m₁ m₂ : ℕ} (ι₁ : ⦋m₁⦌ ⟶ ⦋n⦌) (ι₂ : ⦋m₂⦌ ⟶ ⦋n⦌)
        (j₁ : ⦋0⦌ ⟶ ⦋m₁⦌) (j₂ : ⦋0⦌ ⟶ ⦋m₂⦌) (hw : j₁ ≫ ι₁ = j₂ ≫ ι₂),
        Function.Injective ι₁.toOrderHom → Function.Injective ι₂.toOrderHom →
        Set.range ι₁.toOrderHom ∪ Set.range ι₂.toOrderHom = Set.univ →
        Set.range ι₁.toOrderHom ∩ Set.range ι₂.toOrderHom = {ι₁.toOrderHom (j₁.toOrderHom 0)} →
        IsPullbackSquare (partitionSquare U ι₁ ι₂ j₁ j₂ hw) := Iff.rfl

/-- `X : SSet.{u + 1}` has effective groupoid objects (HTT Theorem 6.1.0.6, Proposition 6.1.2.11)
when every groupoid object `U` admits a colimit cocone and every colimit cocone `c` under `U`
exhibits `U` as the Čech nerve of `U_0 → |U|`. -/
def HasEffectiveGroupoidsInfty (X : SSet.{u + 1}) : Prop :=
  ∀ U : uliftFunctor.{u + 1, u}.obj nerveSimplexOp.{u} ⟶ X, IsGroupoidObjectInfty U →
    HasColimit U ∧ ∀ c : (coslice U) _⦋0⦌, coslice.IsColimit U c →
      IsPullbackSquare (cechAugmentationSquare U c)
@[simp, grind =] lemma hasEffectiveGroupoidsInfty_iff (X : SSet.{u + 1}) :
    HasEffectiveGroupoidsInfty X ↔
      ∀ U : uliftFunctor.{u + 1, u}.obj nerveSimplexOp.{u} ⟶ X, IsGroupoidObjectInfty U →
        HasColimit U ∧ ∀ c : (coslice U) _⦋0⦌, coslice.IsColimit U c →
          IsPullbackSquare (cechAugmentationSquare U c) := Iff.rfl

/-- `X : SSet.{u + 1}` satisfies Lurie's intrinsic Giraud axioms (HTT Theorem 6.1.0.6(2)). -/
def SatisfiesIntrinsicGiraud (X : SSet.{u + 1}) : Prop :=
  IsPresentable X ∧ HasUniversalColimitsInfty X ∧ HasDisjointCoproductsInfty X ∧
    HasEffectiveGroupoidsInfty X
@[simp, grind =] lemma satisfiesIntrinsicGiraud_iff (X : SSet.{u + 1}) :
    SatisfiesIntrinsicGiraud X ↔ IsPresentable X ∧ HasUniversalColimitsInfty X ∧
      HasDisjointCoproductsInfty X ∧ HasEffectiveGroupoidsInfty X := Iff.rfl

/-- The slice quasicategory `slice (const z)` of `X` viewed as a vertex of `catInfty.{u + 1}`. -/
noncomputable def sliceCatInftyVertex {X : SSet.{u + 1}} [Quasicategory X] (z : X _⦋0⦌) :
    catInfty.{u + 1} _⦋0⦌ :=
  (SimplicialNerve.vertexEquiv CatInftyΔ.{u + 1}).symm
    ⟨CoreEnriched.of (slice (const z : Δ[0] ⟶ X)), inferInstance⟩
/-- Propositional unfolding of `SSet.sliceCatInftyVertex`. -/
lemma sliceCatInftyVertex_def {X : SSet.{u + 1}} [Quasicategory X] (z : X _⦋0⦌) :
    sliceCatInftyVertex z = (SimplicialNerve.vertexEquiv CatInftyΔ.{u + 1}).symm
      ⟨CoreEnriched.of (slice (const z : Δ[0] ⟶ X)), inferInstance⟩ := by rfl

/-- The `1`-simplex of `SSet.catInfty.{u + 1}` representing `R : X_{/y} ⟶ X_{/x}`. -/
noncomputable def sliceCatInftyEdge {X : SSet.{u + 1}} [Quasicategory X] {x y : X _⦋0⦌}
    (R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X)) :
    catInfty.{u + 1} _⦋1⦌ :=
  (SimplicialNerve.edgeMk (C := CatInftyΔ.{u + 1})
    (x := ⟨CoreEnriched.of (slice (const y : Δ[0] ⟶ X)), inferInstance⟩)
    (y := ⟨CoreEnriched.of (slice (const x : Δ[0] ⟶ X)), inferInstance⟩)
    (ObjectProperty.homMk (InducedCategory.homMk R))).edge
/-- Propositional unfolding of `SSet.sliceCatInftyEdge`. -/
lemma sliceCatInftyEdge_def {X : SSet.{u + 1}} [Quasicategory X] {x y : X _⦋0⦌}
    (R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X)) :
    sliceCatInftyEdge R = (SimplicialNerve.edgeMk (C := CatInftyΔ.{u + 1})
      (x := ⟨CoreEnriched.of (slice (const y : Δ[0] ⟶ X)), inferInstance⟩)
      (y := ⟨CoreEnriched.of (slice (const x : Δ[0] ⟶ X)), inferInstance⟩)
      (ObjectProperty.homMk (InducedCategory.homMk R))).edge := by rfl

/-- `X : SSet.{u + 1}` satisfies van Kampen colimit descent (HTT Theorem 6.1.0.6(3)) when `X` is
presentable and admits a contravariant slice functor `Xᵒᵖ ⟶ catInfty.{u + 1}` sending `z ↦ X_{/z}`
and `e ↦ e^*` that preserves all `u`-small limits. -/
def HasVanKampenDescent (X : SSet.{u + 1}) : Prop :=
  IsPresentable X ∧
    ∃ (_ : Quasicategory X) (F : uliftFunctor.{u + 2, u + 1}.obj X.op ⟶ catInfty.{u + 1}),
      (∀ z : X _⦋0⦌, F.app (op ⦋0⦌) (ULift.up (X.opObjEquiv.symm z)) = sliceCatInftyVertex z) ∧
      (∀ {x y : X _⦋0⦌} (e : X.Edge x y),
        ∃ R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X),
          IsBaseChangeFunctor e R ∧
          F.app (op ⦋1⦌) (ULift.up (Edge.opEquiv e).edge) = sliceCatInftyEdge R) ∧
      ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 2, u}.obj K ⟶ uliftFunctor.{u + 2, u + 1}.obj X.op),
        PreservesLimit F p
@[simp, grind =] lemma hasVanKampenDescent_iff (X : SSet.{u + 1}) :
    HasVanKampenDescent X ↔ IsPresentable X ∧
      ∃ (_ : Quasicategory X) (F : uliftFunctor.{u + 2, u + 1}.obj X.op ⟶ catInfty.{u + 1}),
        (∀ z : X _⦋0⦌, F.app (op ⦋0⦌) (ULift.up (X.opObjEquiv.symm z)) = sliceCatInftyVertex z) ∧
        (∀ {x y : X _⦋0⦌} (e : X.Edge x y),
          ∃ R : slice (const y : Δ[0] ⟶ X) ⟶ slice (const x : Δ[0] ⟶ X),
            IsBaseChangeFunctor e R ∧
            F.app (op ⦋1⦌) (ULift.up (Edge.opEquiv e).edge) = sliceCatInftyEdge R) ∧
        ∀ (K : SSet.{u})
          (p : uliftFunctor.{u + 2, u}.obj K ⟶ uliftFunctor.{u + 2, u + 1}.obj X.op),
          PreservesLimit F p := Iff.rfl

private lemma pairDiagram_evalAt {X : SSet.{u + 1}} (x y : X _⦋0⦌) :
    pairDiagram ((ihomObj₀Equiv X X).symm (const x)) ((ihomObj₀Equiv X X).symm (𝟙 X)) ≫
      evalAt y X = pairDiagram x y := by
  apply (constHomEquiv (ULift.{u + 1} Bool)).injective; ext b
  rw [constHomEquiv_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, pairDiagram_def,
    pairDiagram_def, ← constHomEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases b with | up b => cases b <;> simp

/-- `P : X ⟶ X` is a binary product functor `x × -` when it extends to a functorial cone
`Δ[0] ⋆ {0, 1} ⟶ Fun(X, X)` over `(const x, 𝟙 X)` evaluating at every `y` to a product limit. -/
def IsProductFunctor {X : SSet.{u + 1}} (x : X _⦋0⦌) (P : X ⟶ X) : Prop :=
  ∃ (H : join (Δ[0] : SSet.{u + 1}) ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} Bool)) ⟶
      (ihom X).obj X) (_ : join.inl _ _ ≫ H = const ((ihomObj₀Equiv X X).symm P))
    (hr : join.inr _ _ ≫ H =
      pairDiagram ((ihomObj₀Equiv X X).symm (const x)) ((ihomObj₀Equiv X X).symm (𝟙 X))),
    ∀ y : X _⦋0⦌, slice.IsLimit (pairDiagram x y) (slice.objEquiv.symm ⟨H ≫ evalAt y X, by
      rw [← Category.assoc, hr, pairDiagram_evalAt]⟩)
@[simp, grind =] lemma isProductFunctor_iff {X : SSet.{u + 1}} (x : X _⦋0⦌) (P : X ⟶ X) :
    IsProductFunctor x P ↔
      ∃ (H : join (Δ[0] : SSet.{u + 1})
          ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} Bool)) ⟶ (ihom X).obj X)
        (_ : join.inl _ _ ≫ H = const ((ihomObj₀Equiv X X).symm P))
        (hr : join.inr _ _ ≫ H =
          pairDiagram ((ihomObj₀Equiv X X).symm (const x)) ((ihomObj₀Equiv X X).symm (𝟙 X))),
        ∀ y : X _⦋0⦌, slice.IsLimit (pairDiagram x y) (slice.objEquiv.symm ⟨H ≫ evalAt y X, by
          rw [← Category.assoc, hr, pairDiagram_evalAt]⟩) := Iff.rfl

/-- `X : SSet.{u + 1}` is Cartesian closed when it is a quasicategory with finite limits such that
for every `x`, a product endofunctor `x × -` exists and every such endofunctor preserves small
colimits and admits a right adjoint internal-Hom. -/
def IsCartesianClosedInfty (X : SSet.{u + 1}) : Prop :=
  ∃ _ : Quasicategory X, HasFiniteLimits X ∧
    ∀ x : X _⦋0⦌, (∃ P : X ⟶ X, IsProductFunctor x P) ∧
      ∀ P : X ⟶ X, IsProductFunctor x P → PreservesSmallColimits P ∧ IsLeftAdjointMap P
@[simp, grind =] lemma isCartesianClosedInfty_iff (X : SSet.{u + 1}) :
    IsCartesianClosedInfty X ↔ ∃ _ : Quasicategory X, HasFiniteLimits X ∧
      ∀ x : X _⦋0⦌, (∃ P : X ⟶ X, IsProductFunctor x P) ∧
        ∀ P : X ⟶ X, IsProductFunctor x P → PreservesSmallColimits P ∧ IsLeftAdjointMap P := Iff.rfl

end GiraudAndDescentPredicates

/-! ### 3. Canonical megatheorems: Simpson–Lurie and Lurie's Giraud theorem -/

section Megatheorems

end Megatheorems

/-! ### 4. Standard `@[megatheorem_corollary]` consequences -/

section Corollaries

end Corollaries

/-! ### 5. Base-case and sharpness witnesses (under standard Lean axioms) (unmarked) -/

section StandardAxiomsWitnesses

/-- Base case 1: every Galois connection `l ⊣ r` between preorders lifts on nerves to an
$\infty$-adjunction between `nerve P` and `nerve Q`. -/
theorem isInfinityAdjunction_nerve_galoisConnection {P Q : Type u} [Preorder P] [Preorder Q]
    {l : P → Q} {r : Q → P} (gc : GaloisConnection l r) :
    IsInfinityAdjunction (CategoryTheory.nerveMap gc.monotone_l.functor)
      (CategoryTheory.nerveMap gc.monotone_u.functor) :=
  isInfinityAdjunction_nerveMap_of_adjunction gc.adjunction

private def finThreeLeft (x : ULift.{u} (Fin 3)) : ULift.{u} (Fin 3) :=
  if x.down ≤ 1 then ULift.up 0 else ULift.up 2
private def finThreeRight (y : ULift.{u} (Fin 3)) : ULift.{u} (Fin 3) :=
  if y.down ≤ 1 then ULift.up 1 else ULift.up 2
private lemma finThree_galoisConnection :
    GaloisConnection (finThreeLeft.{u}) (finThreeRight.{u}) := fun ⟨a⟩ ⟨b⟩ ↦ by
  change (finThreeLeft (ULift.up a)).down ≤ b ↔ a ≤ (finThreeRight (ULift.up b)).down
  fin_cases a <;> fin_cases b <;> decide

/-- Concrete nontrivial base-case witness: there exists a Galois connection on `ULift (Fin 3)`
whose nerve lift is a genuine non-equivalence $\infty$-adjunction. -/
theorem exists_nontrivial_galoisConnection_isInfinityAdjunction :
    ∃ (l r : ULift.{u} (Fin 3) → ULift.{u} (Fin 3)) (gc : GaloisConnection l r),
      Nontrivial ((nerve (ULift.{u} (Fin 3))) _⦋0⦌) ∧
      IsInfinityAdjunction (CategoryTheory.nerveMap gc.monotone_l.functor)
        (CategoryTheory.nerveMap gc.monotone_u.functor) ∧
      ¬ IsCategoricalEquivalenceMap (CategoryTheory.nerveMap gc.monotone_l.functor) := by
  refine ⟨finThreeLeft.{u}, finThreeRight.{u}, finThree_galoisConnection.{u},
    ⟨nerveEquiv.symm (ULift.up 0), nerveEquiv.symm (ULift.up 1), fun h ↦ by
      have h' := congrArg (ULift.down ∘ nerveEquiv) h; simp at h'⟩,
    isInfinityAdjunction_nerve_galoisConnection finThree_galoisConnection.{u}, fun hEq ↦ ?_⟩
  rw [isCategoricalEquivalenceMap_nerveMap_iff] at hEq
  obtain ⟨⟨a⟩, ⟨iso⟩⟩ := hEq.essSurj.mem_essImage (ULift.up (1 : Fin 3))
  have h1 : (finThreeLeft (ULift.up a)).down ≤ 1 := ULift.up_le.1 (leOfHom iso.hom)
  have h2 : (1 : Fin 3) ≤ (finThreeLeft (ULift.up a)).down := ULift.up_le.1 (leOfHom iso.inv)
  fin_cases a <;> simp [finThreeLeft] at h1 h2

/-- Base case 2a: `presheafInfty C₀` is an accessible localization of itself in Lean with standard
axioms. -/
theorem isAccessibleLocalization_presheafInfty_self (C₀ : SSet.{u}) :
    IsAccessibleLocalization (presheafInfty C₀) (presheafInfty C₀) :=
  IsAccessibleLocalization.refl (presheafInfty C₀)
/-- Base case 2b: `presheafInfty C₀` on a small quasicategory is an $\infty$-topos in Lean with
standard axioms. -/
theorem isInfinityTopos_presheafInfty (C₀ : SSet.{u}) [Quasicategory C₀] :
    IsInfinityTopos (presheafInfty C₀) :=
  (isInfinityTopos_iff _).2 ⟨C₀, inferInstance, IsLeftExactAccessibleLocalization.refl _⟩
/-- Nontrivial witness under standard Lean axioms that `presheafInfty Δ[0]` is a nontrivial
$\infty$-topos. -/
theorem exists_nontrivial_isInfinityTopos_presheafInfty :
    Nontrivial ((presheafInfty (Δ[0] : SSet.{u})) _⦋0⦌) ∧
    IsInfinityTopos (presheafInfty (Δ[0] : SSet.{u})) := by
  refine ⟨?_, isInfinityTopos_presheafInfty (Δ[0] : SSet.{u})⟩
  let v₀ : spacesInfty.{u} _⦋0⦌ := (SimplicialNerve.vertexEquiv SpacesInftyΔ.{u}).symm
    ⟨CoreEnriched.of ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} PUnit)), inferInstance⟩
  let v₁ : spacesInfty.{u} _⦋0⦌ := (SimplicialNerve.vertexEquiv SpacesInftyΔ.{u}).symm
    ⟨CoreEnriched.of ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)), inferInstance⟩
  refine ⟨(ihomObj₀Equiv _ _).symm (const v₀), (ihomObj₀Equiv _ _).symm (const v₁), fun h ↦ ?_⟩
  have hv : v₀ = v₁ := by
    simpa using congrArg (fun f ↦ f.app (op ⦋0⦌)
      (ULift.up (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))))
      ((ihomObj₀Equiv _ _).symm.injective h)
  have hobj : (ULift.{u} PUnit) = (ULift.{u} Bool) := congrArg (fun A : SpacesInftyΔ.{u} ↦
    A.obj.toSSet.obj (op ⦋0⦌)) ((SimplicialNerve.vertexEquiv SpacesInftyΔ.{u}).symm.injective hv)
  have : Subsingleton (ULift.{u} Bool) := hobj ▸ inferInstanceAs (Subsingleton (ULift.{u} PUnit))
  exact Bool.false_ne_true
    (congrArg ULift.down (Subsingleton.elim (ULift.up false) (ULift.up true)))

/-- Sharpness witness 1a: `nerve (Discrete (ULift Bool))` is a nontrivial locally small
quasicategory failing small colimits and presentability. -/
theorem not_isPresentable_nerve_discrete_bool_witness :
    Nontrivial ((nerve (Discrete (ULift.{u + 1} Bool))) _⦋0⦌) ∧
    Quasicategory (nerve (Discrete (ULift.{u + 1} Bool))) ∧
    IsLocallySmall.{u} (nerve (Discrete (ULift.{u + 1} Bool))) ∧
    ¬ HasSmallColimits (nerve (Discrete (ULift.{u + 1} Bool))) ∧
    ¬ IsPresentable (nerve (Discrete (ULift.{u + 1} Bool))) := by
  refine ⟨inferInstance, inferInstance, ?_, not_hasSmallColimits_nerve_discrete_bool,
    not_isPresentable_nerve_discrete_bool⟩
  rw [SSet.isLocallySmall_iff_of_isStrictSegal]
  intro x y; refine (small_congr nerve.homEquiv).2 ?_
  have : Finite (nerveEquiv x ⟶ nerveEquiv y) := inferInstance; exact small_of_finite_type.{u} _
/-- Sharpness witness 1b: `nerve (Discrete (ULift Bool))` fails the intrinsic Giraud axioms. -/
theorem not_satisfiesIntrinsicGiraud_nerve_discrete_bool :
    ¬ SatisfiesIntrinsicGiraud (nerve (Discrete (ULift.{u + 1} Bool))) :=
  fun h ↦ not_isPresentable_nerve_discrete_bool h.1
/-- Sharpness witness 1c: `nerve (Discrete (ULift Bool))` fails van Kampen colimit descent. -/
theorem not_hasVanKampenDescent_nerve_discrete_bool :
    ¬ HasVanKampenDescent (nerve (Discrete (ULift.{u + 1} Bool))) :=
  fun h ↦ not_isPresentable_nerve_discrete_bool h.1
/-- Sharpness witness 2a: on `nerve (Discrete (ULift Bool))`, the constant map at `false` admits no
right adjoint in `SSet.QCat`. -/
theorem not_isLeftAdjointMap_constFalse_nerve_discrete_bool :
    ¬ IsLeftAdjointMap (CategoryTheory.nerveMap
      ((Functor.const (Discrete (ULift.{u + 1} Bool))).obj (Discrete.mk (ULift.up false)))) := by
  rw [isLeftAdjointMap_iff]; rintro ⟨G, hadj⟩
  rw [isInfinityAdjunction_iff] at hadj; obtain ⟨adj⟩ := hadj
  let F₀ : Discrete (ULift.{u + 1} Bool) ⥤ Discrete (ULift.{u + 1} Bool) :=
    (Functor.const _).obj (Discrete.mk (ULift.up false))
  have : F₀.IsLeftAdjoint := (QCat.isLeftAdjoint_homMk_nerveMap_iff F₀).1
    ⟨⟨(ObjectProperty.homMk G : (⟨nerve _, inferInstance⟩ : QCat.{u + 1}) ⟶ _), adj⟩⟩
  let adj₀ := CategoryTheory.Adjunction.ofIsLeftAdjoint F₀
  have h₀ := Discrete.eq_of_hom
    ((adj₀.homEquiv (Discrete.mk (ULift.up false)) (Discrete.mk (ULift.up false))) (𝟙 _))
  have h₁ := Discrete.eq_of_hom
    ((adj₀.homEquiv (Discrete.mk (ULift.up true)) (Discrete.mk (ULift.up false))) (𝟙 _))
  exact Bool.false_ne_true (congrArg ULift.down (h₀.trans h₁.symm))
/-- Sharpness witness 2b: on `nerve (ULift (Fin 2))`, the constant map at `1` fails to preserve the
empty colimit (initial object) and admits no right adjoint, witnessing necessity of colimit
preservation in the Adjoint Functor Theorem. -/
theorem not_preservesSmallColimits_and_not_isLeftAdjointMap_constOne_nerve_fin_two :
    Nontrivial ((nerve (ULift.{u + 1} (Fin 2))) _⦋0⦌) ∧
    ¬ PreservesSmallColimits (CategoryTheory.nerveMap
      ((Functor.const (ULift.{u + 1} (Fin 2))).obj (ULift.up (1 : Fin 2)))) ∧
    ¬ IsLeftAdjointMap (CategoryTheory.nerveMap
      ((Functor.const (ULift.{u + 1} (Fin 2))).obj (ULift.up (1 : Fin 2)))) := by
  let F₀ : ULift.{u + 1} (Fin 2) ⥤ ULift.{u + 1} (Fin 2) := (Functor.const _).obj (ULift.up 1)
  refine ⟨inferInstance, fun hPres ↦ ?_, fun hLA ↦ ?_⟩
  · rw [preservesSmallColimits_iff] at hPres
    let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    have hK : ¬ (uliftFunctor.{u + 1, u}.obj K).Nonempty := fun ⟨v⟩ ↦ v.down.2
    let p : uliftFunctor.{u + 1, u}.obj K ⟶ nerve (ULift.{u + 1} (Fin 2)) :=
      (isInitialOfNotNonempty hK).to _
    have := coslice.isIso_π p hK
    let c : (coslice p) _⦋0⦌ :=
      (asIso (coslice.π p)).inv.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up (0 : Fin 2)))
    have hcπ : (coslice.π p).app (op ⦋0⦌) c = nerveEquiv.symm (ULift.up (0 : Fin 2)) :=
      Iso.inv_hom_id_app_apply (asIso (coslice.π p)) (op ⦋0⦌) _
    have hc : coslice.IsColimit p c := by
      rw [coslice.isColimit_iff_nonempty_isInitial p hK c, hcπ, Equiv.apply_symm_apply]
      exact ⟨IsInitial.ofUniqueHom (fun x ↦ homOfLE (ULift.up_le.2 (Fin.zero_le x.down)))
        (fun _ _ ↦ Subsingleton.elim _ _)⟩
    have hFc := (preservesColimit_iff _ _).1 (hPres K p) c hc
    rw [coslice.isColimit_iff_nonempty_isInitial (p ≫ CategoryTheory.nerveMap F₀) hK] at hFc
    obtain ⟨hInit⟩ := hFc
    have hπ : (coslice.π (p ≫ CategoryTheory.nerveMap F₀)).app (op ⦋0⦌)
        ((coslice.map (𝟙 _) (CategoryTheory.nerveMap F₀) (Category.id_comp _)).app (op ⦋0⦌) c) =
        (CategoryTheory.nerveMap F₀).app (op ⦋0⦌) ((coslice.π p).app (op ⦋0⦌) c) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (coslice.map_π (𝟙 _) (CategoryTheory.nerveMap F₀) _) (op ⦋0⦌)) c
    rw [hπ, hcπ] at hInit
    change IsInitial (ULift.up (1 : Fin 2)) at hInit
    have hle : (1 : Fin 2) ≤ 0 := ULift.up_le.1 (leOfHom (hInit.to (ULift.up (0 : Fin 2)))); omega
  · rw [isLeftAdjointMap_iff] at hLA; obtain ⟨G, hadj⟩ := hLA
    rw [isInfinityAdjunction_iff] at hadj; obtain ⟨adj⟩ := hadj
    have : F₀.IsLeftAdjoint := (QCat.isLeftAdjoint_homMk_nerveMap_iff F₀).1
      ⟨⟨(ObjectProperty.homMk G : (⟨nerve _, inferInstance⟩ : QCat.{u + 1}) ⟶ _), adj⟩⟩
    let adj₀ := CategoryTheory.Adjunction.ofIsLeftAdjoint F₀
    have hle : (1 : Fin 2) ≤ 0 := ULift.up_le.1 (leOfHom
      ((adj₀.homEquiv (ULift.up 0) (ULift.up 0)).symm
        (homOfLE (ULift.up_le.2 (Fin.zero_le (F₀.rightAdjoint.obj (ULift.up 0)).down)))))
    omega

end StandardAxiomsWitnesses

end SSet
