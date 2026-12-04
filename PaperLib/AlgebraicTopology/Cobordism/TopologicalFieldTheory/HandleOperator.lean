module

public import PaperLib.CategoryTheory.Monoidal.SeparableAlgebra

/-!
# Symmetric and Commutative Frobenius Monoid Objects, Handle Operators, and Closed Surfaces

This module develops the categorical cobordism calculus of symmetric, commutative, and special
Frobenius monoid objects, handle (window) operators, Euler morphisms, punctured surfaces, and
genus-`g` closed-surface partition functions in monoidal, braided, and symmetric monoidal
categories:

- Symmetric and commutative Frobenius monoid objects (`IsSymmetricFrobeniusMonObj`,
  `IsCommFrobeniusMonObj`) in braided monoidal categories, unit instances
  (`isSymmetricFrobeniusMonObj_unit`, `isCommFrobeniusMonObj_unit`), transport along monoid-comonoid
  isomorphisms (`IsSymmetricFrobeniusMonObj.of_iso`, `IsCommFrobeniusMonObj.of_iso`), symmetry of
  commutative Frobenius monoids (`IsCommFrobeniusMonObj.instIsSymmetricFrobeniusMonObj`), braiding
  invariance of Frobenius coevaluation (`one_comul_braiding`), and the Abrams--Kock equivalence
  between commutativity and cocommutativity in symmetric monoidal categories
  (`isCommMonObj_iff_isCommComonObj`).
- The handle operator (`handleOp`), Euler morphism (`eulerHom`), iterated handle powers
  (`handlePow`), outgoing and incoming genus-`g` punctured surface morphisms (`outPuncturedSurface`,
  `inPuncturedSurface`), and genus-`g` closed-surface partition functions
  (`closedSurfaceInvariant`) in arbitrary monoidal categories.
- Module-endomorphism and comodule-endomorphism laws of `handleOp`, centrality of `eulerHom`
  (`mul_handleOp_eq_whiskerLeft`, `mul_handleOp_eq_whiskerRight`, `handleOp_comul_eq_whiskerLeft`,
  `handleOp_comul_eq_whiskerRight`, `leftUnitor_inv_eulerHom_mul`, `rightUnitor_inv_eulerHom_mul`,
  `eulerHom_central`), genus-addition neck-cutting and cylinder-gluing identities
  (`handlePow_add`, `outPuncturedSurface_comp_inPuncturedSurface`,
  `outPuncturedSurface_tensor_gluing`), and sphere and torus evaluations
  (`closedSurfaceInvariant_zero`, `closedSurfaceInvariant_one_eq_coevaluation_evaluation`).
- Special Frobenius monoid objects (`IsSpecialFrobeniusMonObj`), genus independence of special
  Frobenius invariants, and explicit separable bimodule splittings for special and
  window-invertible Frobenius monoid objects (`separableSplittingOfIsSpecialFrobeniusMonObj`,
  `isSeparableMonObj_of_isSpecialFrobeniusMonObj`, `separableSplittingOfIsIsoHandleOp`,
  `isSeparableMonObj_of_isIso_handleOp`), together with `ModuleCat` coalgebra/commutativity helpers
  (`PaperLib.ModuleCat.isCommMonObj_of_commRing`,
  `PaperLib.ModuleCat.comonObjOfCoalgebra_comul_hom`,
  `PaperLib.ModuleCat.comonObjOfCoalgebra_counit_hom`) and nontrivial positive and negative
  separation witnesses in `ModuleCat ℚ`.

## Main definitions

- `PaperLib.CategoryTheory.IsSymmetricFrobeniusMonObj`,
  `PaperLib.CategoryTheory.IsCommFrobeniusMonObj`,
  `PaperLib.CategoryTheory.IsSpecialFrobeniusMonObj`: symmetric, commutative, and special Frobenius
  monoid objects.
- `PaperLib.CategoryTheory.handleOp`, `PaperLib.CategoryTheory.eulerHom`,
  `PaperLib.CategoryTheory.handlePow`, `PaperLib.CategoryTheory.outPuncturedSurface`,
  `PaperLib.CategoryTheory.inPuncturedSurface`, `PaperLib.CategoryTheory.closedSurfaceInvariant`:
  handle operators, Euler morphisms, punctured surfaces, and closed-surface partition functions.
- `PaperLib.CategoryTheory.separableSplittingOfIsSpecialFrobeniusMonObj`,
  `PaperLib.CategoryTheory.separableSplittingOfIsIsoHandleOp`: explicit separable bimodule
  splittings of multiplication.

## Main results

- `PaperLib.CategoryTheory.one_comul_braiding`,
  `PaperLib.CategoryTheory.isCommMonObj_iff_isCommComonObj`: braiding invariance of Frobenius
  coevaluation and the Abrams--Kock equivalence between commutativity and cocommutativity.
- `PaperLib.CategoryTheory.mul_handleOp_eq_whiskerLeft`,
  `PaperLib.CategoryTheory.mul_handleOp_eq_whiskerRight`,
  `PaperLib.CategoryTheory.handleOp_comul_eq_whiskerLeft`,
  `PaperLib.CategoryTheory.handleOp_comul_eq_whiskerRight`,
  `PaperLib.CategoryTheory.eulerHom_central`: module-endomorphism and comodule-endomorphism laws
  of `handleOp` and centrality of `eulerHom`.
- `PaperLib.CategoryTheory.outPuncturedSurface_comp_inPuncturedSurface`,
  `PaperLib.CategoryTheory.outPuncturedSurface_tensor_gluing`,
  `PaperLib.CategoryTheory.closedSurfaceInvariant_one_eq_coevaluation_evaluation`: neck-cutting,
  cylinder gluing, and genus-`1` partition function evaluation.
- `PaperLib.CategoryTheory.isSeparableMonObj_of_isSpecialFrobeniusMonObj`,
  `PaperLib.CategoryTheory.isSeparableMonObj_of_isIso_handleOp`: separability of special and
  window-invertible Frobenius monoid objects.
- `PaperLib.ModuleCat.isCommMonObj_of_commRing`,
  `PaperLib.ModuleCat.comonObjOfCoalgebra_comul_hom`,
  `PaperLib.ModuleCat.comonObjOfCoalgebra_counit_hom`: `ModuleCat` commutativity and coalgebra
  structure bridges.

## References

- L. Abrams, *Two-dimensional topological quantum field theories and Frobenius algebras*,
  Journal of Knot Theory and Its Ramifications (1996), `doi:10.1142/s0218216596000333`.
- M. Atiyah, *Topological quantum field theory*,
  Publications Mathématiques de l'IHÉS (1988), `doi:10.1007/bf02698547`.
- J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Cambridge University
  Press (2004), ISBN `0-521-83267-5`, `doi:10.1017/cbo9780511615443`.

## Tags

Frobenius monoid object, handle operator, Euler morphism, topological field theory,
separable monoid
-/

public section

universe v u

section

open _root_.CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace PaperLib.CategoryTheory

/-! ### Symmetric and commutative Frobenius monoid objects in braided categories -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object $A$ equipped with internal monoid and comonoid structures in a braided monoidal
category is a symmetric Frobenius monoid object if it is a Frobenius monoid object and its
Frobenius evaluation pairing $\varepsilon_A \circ \mu_A : A \otimes A \to \mathbf{1}_C$ is
invariant under the braiding $\beta_{A,A}$. -/
class IsSymmetricFrobeniusMonObj (A : C) [MonObj A] [ComonObj A] : Prop
    extends IsFrobeniusMonObj A where
  /-- Braiding invariance `(β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]` of the Frobenius evaluation
  pairing. -/
  braiding_mul_counit : (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]

attribute [reassoc] IsSymmetricFrobeniusMonObj.braiding_mul_counit

/-- Unfolding characterization of `IsSymmetricFrobeniusMonObj A`. -/
@[grind =]
theorem isSymmetricFrobeniusMonObj_iff {A : C} [MonObj A] [ComonObj A] :
    IsSymmetricFrobeniusMonObj A ↔
      IsFrobeniusMonObj A ∧ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] :=
  ⟨fun h ↦ ⟨h.toIsFrobeniusMonObj, h.braiding_mul_counit⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsFrobeniusMonObj := h₁, braiding_mul_counit := h₂ }⟩

/-- An object $A$ equipped with internal monoid and comonoid structures in a braided monoidal
category is a commutative Frobenius monoid object if it is both a Frobenius monoid object and a
commutative monoid object. -/
class IsCommFrobeniusMonObj (A : C) [MonObj A] [ComonObj A] : Prop
    extends IsFrobeniusMonObj A where
  /-- Commutativity of the underlying internal monoid object. -/
  toIsCommMonObj : IsCommMonObj A

/-- Unfolding characterization of `IsCommFrobeniusMonObj A`. -/
@[grind =]
theorem isCommFrobeniusMonObj_iff {A : C} [MonObj A] [ComonObj A] :
    IsCommFrobeniusMonObj A ↔ IsFrobeniusMonObj A ∧ IsCommMonObj A :=
  ⟨fun h ↦ ⟨h.toIsFrobeniusMonObj, h.toIsCommMonObj⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsFrobeniusMonObj := h₁, toIsCommMonObj := h₂ }⟩

/-- Scoped projection from `IsCommFrobeniusMonObj A` to `IsCommMonObj A`. -/
scoped instance IsCommFrobeniusMonObj.instIsCommMonObj (A : C) [MonObj A] [ComonObj A]
    [h : IsCommFrobeniusMonObj A] : IsCommMonObj A := h.toIsCommMonObj

namespace IsCommFrobeniusMonObj

/-- Every commutative Frobenius monoid object in a braided monoidal category is a symmetric
Frobenius monoid object. -/
instance instIsSymmetricFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsCommFrobeniusMonObj A] : IsSymmetricFrobeniusMonObj A where
  braiding_mul_counit := by rw [IsCommMonObj.mul_comm_assoc]

end IsCommFrobeniusMonObj

attribute [local instance] ComonObj.instTensorUnit in
/-- The monoidal unit $\mathbf{1}_C$, equipped with its canonical monoid and comonoid structures,
is a commutative Frobenius monoid object. -/
theorem isCommFrobeniusMonObj_unit : IsCommFrobeniusMonObj (𝟙_ C) where
  toIsFrobeniusMonObj := isFrobeniusMonObj_unit
  toIsCommMonObj := inferInstance

attribute [local instance] ComonObj.instTensorUnit in
/-- The monoidal unit $\mathbf{1}_C$, equipped with its canonical monoid and comonoid structures,
is a symmetric Frobenius monoid object. -/
theorem isSymmetricFrobeniusMonObj_unit : IsSymmetricFrobeniusMonObj (𝟙_ C) :=
  have : IsCommFrobeniusMonObj (𝟙_ C) := isCommFrobeniusMonObj_unit
  inferInstance

/-- Transport `IsSymmetricFrobeniusMonObj` along an isomorphism whose forward map is both a monoid
morphism and a comonoid morphism. -/
theorem IsSymmetricFrobeniusMonObj.of_iso {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    (e : A ≅ B) [IsSymmetricFrobeniusMonObj A] [IsMonHom e.hom] [IsComonHom e.hom] :
    IsSymmetricFrobeniusMonObj B where
  toIsFrobeniusMonObj := IsFrobeniusMonObj.of_iso e
  braiding_mul_counit := by
    rw [← cancel_epi (e.hom ⊗ₘ e.hom)]
    calc
      (e.hom ⊗ₘ e.hom) ≫ (β_ B B).hom ≫ μ[B] ≫ ε[B]
        = (β_ A A).hom ≫ (e.hom ⊗ₘ e.hom) ≫ μ[B] ≫ ε[B] := by
            rw [BraidedCategory.braiding_naturality_assoc]
      _ = (β_ A A).hom ≫ μ[A] ≫ e.hom ≫ ε[B] := by
            rw [← IsMonHom.mul_hom_assoc]
      _ = (β_ A A).hom ≫ μ[A] ≫ ε[A] := by
            rw [IsComonHom.hom_counit]
      _ = μ[A] ≫ ε[A] := IsSymmetricFrobeniusMonObj.braiding_mul_counit
      _ = μ[A] ≫ e.hom ≫ ε[B] := by rw [← IsComonHom.hom_counit e.hom]
      _ = (e.hom ⊗ₘ e.hom) ≫ μ[B] ≫ ε[B] := by rw [IsMonHom.mul_hom_assoc]

/-- Isomorphism invariance of `IsSymmetricFrobeniusMonObj` along an isomorphism compatible with the
monoid and comonoid structures. -/
theorem isSymmetricFrobeniusMonObj_iff_of_iso {A B : C} [MonObj A] [ComonObj A] [MonObj B]
    [ComonObj B] (e : A ≅ B) [IsMonHom e.hom] [IsComonHom e.hom] :
    IsSymmetricFrobeniusMonObj A ↔ IsSymmetricFrobeniusMonObj B :=
  ⟨fun h ↦ @IsSymmetricFrobeniusMonObj.of_iso C _ _ _ A B _ _ _ _ e h _ _,
    fun h ↦
      have hMon : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
      have hComon : IsComonHom e.symm.hom := inferInstanceAs (IsComonHom e.inv)
      @IsSymmetricFrobeniusMonObj.of_iso C _ _ _ B A _ _ _ _ e.symm h hMon hComon⟩

private lemma isCommMonObj_of_iso {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A]
    (e : A ≅ B) [IsMonHom e.hom] : IsCommMonObj B where
  mul_comm := by
    rw [← cancel_epi (e.hom ⊗ₘ e.hom), BraidedCategory.braiding_naturality_assoc,
      ← IsMonHom.mul_hom, IsCommMonObj.mul_comm_assoc, IsMonHom.mul_hom]

/-- Transport `IsCommFrobeniusMonObj` along an isomorphism whose forward map is both a monoid
morphism and a comonoid morphism. -/
theorem IsCommFrobeniusMonObj.of_iso {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    (e : A ≅ B) [IsCommFrobeniusMonObj A] [IsMonHom e.hom] [IsComonHom e.hom] :
    IsCommFrobeniusMonObj B where
  toIsFrobeniusMonObj := IsFrobeniusMonObj.of_iso e
  toIsCommMonObj := isCommMonObj_of_iso e

/-- Isomorphism invariance of `IsCommFrobeniusMonObj` along an isomorphism compatible with the
monoid and comonoid structures. -/
theorem isCommFrobeniusMonObj_iff_of_iso {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    (e : A ≅ B) [IsMonHom e.hom] [IsComonHom e.hom] :
    IsCommFrobeniusMonObj A ↔ IsCommFrobeniusMonObj B :=
  ⟨fun h ↦ @IsCommFrobeniusMonObj.of_iso C _ _ _ A B _ _ _ _ e h _ _,
    fun h ↦
      have hMon : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
      have hComon : IsComonHom e.symm.hom := inferInstanceAs (IsComonHom e.inv)
      @IsCommFrobeniusMonObj.of_iso C _ _ _ B A _ _ _ _ e.symm h hMon hComon⟩

end Braided

/-! ### Coevaluation symmetry and the Abrams--Kock equivalence in symmetric categories -/

section SnakeExt

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma exactPairing_coeval_snake_ext {A : C} [ExactPairing A A] {f₁ f₂ : 𝟙_ C ⟶ A ⊗ A}
    (h : A ◁ f₁ ≫ (α_ A A A).inv ≫ ε_ A A ▷ A = A ◁ f₂ ≫ (α_ A A A).inv ≫ ε_ A A ▷ A) :
    f₁ = f₂ :=
  (tensorLeftHomEquiv (𝟙_ C) A A A).symm.injective (by
    change A ◁ f₁ ≫ (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom =
      A ◁ f₂ ≫ (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom
    rw [reassoc_of% h])

private lemma exactPairing_eval_snake_ext {A : C} [ExactPairing A A] {g₁ g₂ : A ⊗ A ⟶ 𝟙_ C}
    (h : η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ g₁ = η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ g₂) :
    g₁ = g₂ :=
  (tensorLeftHomEquiv A A A (𝟙_ C)).injective (by
    change (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ g₁ =
      (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ g₂
    rw [h])

end SnakeExt

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

private lemma symmetric_braiding_assoc_hom (A : C) :
    (β_ A (A ⊗ A)).hom ≫ (α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom =
      A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A := by
  calc
    (β_ A (A ⊗ A)).hom ≫ (α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom
      = ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ≫
          ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
            A ◁ (β_ A A).hom ≫ (α_ A A A).inv) := by
          rw [BraidedCategory.braiding_tensor_right_hom]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom) ≫
            A ◁ (β_ A A).hom ≫ (α_ A A A).inv := by
          simp only [Category.assoc]
    _ = (A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
          (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv := by
          rw [BraidedCategory.yang_baxter]
    _ = A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A := by
          simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id,
            Category.comp_id]

private lemma symmetric_braiding_assoc_inv (A : C) :
    (β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv ≫ (β_ (A ⊗ A) A).hom =
      (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom := by
  calc
    (β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv ≫ (β_ (A ⊗ A) A).hom
      = ((α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A) ≫
          ((α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫
            (β_ A A).hom ▷ A ≫ (α_ A A A).hom) := by
          rw [BraidedCategory.braiding_tensor_left_hom]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (α_ A A A).hom ≫ (A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
          (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ≫
            (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom := by
          simp only [Category.assoc]
    _ = (α_ A A A).hom ≫ ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom) ≫
            (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom := by
          rw [← BraidedCategory.yang_baxter]
    _ = (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
            SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
            Category.comp_id]

/-- In a symmetric monoidal category, the Frobenius coevaluation $\Delta_A \circ \eta_A$ of a
symmetric Frobenius monoid object $A$ is invariant under the braiding $\beta_{A,A}$. -/
@[reassoc]
theorem one_comul_braiding (A : C) [MonObj A] [ComonObj A] [IsSymmetricFrobeniusMonObj A] :
    η[A] ≫ Δ[A] ≫ (β_ A A).hom = η[A] ≫ Δ[A] := by
  let _ : ExactPairing A A := exactPairingOfIsFrobeniusMonObj A
  rw [← Category.assoc]
  apply exactPairing_coeval_snake_ext
  have hev : (β_ A A).hom ≫ ε_ A A = ε_ A A := by
    rw [exactPairingOfIsFrobeniusMonObj_evaluation]
    exact IsSymmetricFrobeniusMonObj.braiding_mul_counit
  rw [← exactPairingOfIsFrobeniusMonObj_coevaluation]
  calc
    A ◁ (η_ A A ≫ (β_ A A).hom) ≫ (α_ A A A).inv ≫ ε_ A A ▷ A
      = A ◁ η_ A A ≫ (A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A) ≫
          ε_ A A ▷ A := by
          nth_rw 1 [← hev]
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = (A ◁ η_ A A ≫ (β_ A (A ⊗ A)).hom) ≫ (α_ A A A).hom ≫
          ((β_ A (A ⊗ A)).hom ≫ ε_ A A ▷ A) := by
          rw [← symmetric_braiding_assoc_hom]
          simp only [Category.assoc]
    _ = (β_ A (𝟙_ C)).hom ≫ (η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ ε_ A A) ≫
          (β_ A (𝟙_ C)).hom := by
          rw [BraidedCategory.braiding_naturality_right A (η_ A A),
            ← BraidedCategory.braiding_naturality_right A (ε_ A A)]
          simp only [Category.assoc]
    _ = (β_ A (𝟙_ C)).hom ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (β_ A (𝟙_ C)).hom := by
          rw [ExactPairing.evaluation_coevaluation]
    _ = (ρ_ A).hom ≫ (λ_ A).inv := by
          simp only [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc]
    _ = A ◁ η_ A A ≫ (α_ A A A).inv ≫ ε_ A A ▷ A := by
          rw [ExactPairing.coevaluation_evaluation]

/-- **Abrams--Kock Theorem (commutativity implies cocommutativity).** In a symmetric monoidal
category, every commutative Frobenius monoid object is a cocommutative comonoid object. -/
theorem isCommComonObj_of_isCommFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsCommFrobeniusMonObj A] : IsCommComonObj A where
  comul_comm := by
    have hΔL : Δ[A] = (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
      calc
        Δ[A] = (λ_ A).inv ≫ (η[A] ▷ A ≫ μ[A]) ≫ Δ[A] := by
            rw [MonObj.one_mul, Iso.inv_hom_id_assoc]
        _ = (λ_ A).inv ≫ η[A] ▷ A ≫ FrobeniusMonObj.left A := by
            rw [Category.assoc, ← FrobeniusMonObj.left_eq_mul_comp_comul]
        _ = (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
            rw [FrobeniusMonObj.left_def, comp_whiskerRight_assoc]
    have hΔR : Δ[A] = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
      calc
        Δ[A] = (ρ_ A).inv ≫ (A ◁ η[A] ≫ μ[A]) ≫ Δ[A] := by
            rw [MonObj.mul_one, Iso.inv_hom_id_assoc]
        _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ FrobeniusMonObj.right A := by
            rw [Category.assoc, ← FrobeniusMonObj.right_eq_mul_comp_comul]
        _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
            rw [FrobeniusMonObj.right_def, MonoidalCategory.whiskerLeft_comp_assoc]
    calc
      Δ[A] ≫ (β_ A A).hom
        = (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ (A ◁ μ[A] ≫ (β_ A A).hom) := by
            nth_rw 1 [hΔL]
            simp only [Category.assoc]
      _ = ((ρ_ A).inv ≫ (β_ A (𝟙_ C)).hom ≫ (η[A] ≫ Δ[A]) ▷ A) ≫
            (α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom ≫ μ[A] ▷ A := by
            rw [← rightUnitor_inv_braiding, BraidedCategory.braiding_naturality_right]
            simp only [Category.assoc]
      _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫
            ((β_ A (A ⊗ A)).hom ≫ (α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom) ≫ μ[A] ▷ A := by
            rw [← BraidedCategory.braiding_naturality_right A (η[A] ≫ Δ[A])]
            simp only [Category.assoc]
      _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A] ≫ (β_ A A).hom) ≫
            (α_ A A A).inv ≫ ((β_ A A).hom ≫ μ[A]) ▷ A := by
            rw [symmetric_braiding_assoc_hom]
            simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
      _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
            have : IsCommMonObj A := IsCommFrobeniusMonObj.instIsCommMonObj A
            rw [one_comul_braiding, IsCommMonObj.mul_comm]
      _ = Δ[A] := hΔR.symm

/-- **Abrams--Kock Theorem (cocommutativity implies commutativity).** In a symmetric monoidal
category, every cocommutative Frobenius monoid object is a commutative monoid object. -/
theorem isCommMonObj_of_isFrobeniusMonObj_isCommComonObj (A : C) [MonObj A] [ComonObj A]
    [IsFrobeniusMonObj A] [IsCommComonObj A] : IsCommMonObj A where
  mul_comm := by
    let _ : ExactPairing A A := exactPairingOfIsFrobeniusMonObj A
    have hcoev : η_ A A ≫ (β_ A A).hom = η_ A A := by
      rw [exactPairingOfIsFrobeniusMonObj_coevaluation, Category.assoc, IsCommComonObj.comul_comm]
    have hev : (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
      rw [← exactPairingOfIsFrobeniusMonObj_evaluation]
      apply exactPairing_eval_snake_ext
      calc
        η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ ((β_ A A).hom ≫ ε_ A A)
          = η_ A A ▷ A ≫ ((β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ≫
              A ◁ ε_ A A := by
              nth_rw 1 [← hcoev]
              simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        _ = (η_ A A ▷ A ≫ (β_ (A ⊗ A) A).hom) ≫ (α_ A A A).inv ≫
              ((β_ (A ⊗ A) A).hom ≫ A ◁ ε_ A A) := by
              rw [← symmetric_braiding_assoc_inv]
              simp only [Category.assoc]
        _ = (β_ (𝟙_ C) A).hom ≫ (A ◁ η_ A A ≫ (α_ A A A).inv ≫ ε_ A A ▷ A) ≫
              (β_ (𝟙_ C) A).hom := by
              rw [BraidedCategory.braiding_naturality_left (η_ A A) A,
                ← BraidedCategory.braiding_naturality_left (ε_ A A) A]
              simp only [Category.assoc]
        _ = (β_ (𝟙_ C) A).hom ≫ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (β_ (𝟙_ C) A).hom := by
              rw [ExactPairing.coevaluation_evaluation]
        _ = (λ_ A).hom ≫ (ρ_ A).inv := by
              simp only [braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc]
        _ = η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ ε_ A A := by
              rw [ExactPairing.evaluation_coevaluation]
    have hμL : μ[A] = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom := by
      calc
        μ[A] = (μ[A] ≫ Δ[A]) ≫ A ◁ ε[A] ≫ (ρ_ A).hom := by
            rw [Category.assoc, ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]
        _ = FrobeniusMonObj.left A ≫ A ◁ ε[A] ≫ (ρ_ A).hom := by
            rw [← FrobeniusMonObj.left_eq_mul_comp_comul]
        _ = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom := by
            rw [FrobeniusMonObj.left_def]
            simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    have hμR : μ[A] = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom := by
      calc
        μ[A] = (μ[A] ≫ Δ[A]) ≫ ε[A] ▷ A ≫ (λ_ A).hom := by
            rw [Category.assoc, ComonObj.counit_comul_assoc, Iso.inv_hom_id, Category.comp_id]
        _ = FrobeniusMonObj.right A ≫ ε[A] ▷ A ≫ (λ_ A).hom := by
            rw [← FrobeniusMonObj.right_eq_mul_comp_comul]
        _ = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom := by
            rw [FrobeniusMonObj.right_def]
            simp only [Category.assoc, comp_whiskerRight_assoc]
    calc
      (β_ A A).hom ≫ μ[A]
        = ((β_ A A).hom ≫ A ◁ Δ[A]) ≫ (α_ A A A).inv ≫
            (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom := by
            nth_rw 1 [hμR]
            simp only [Category.assoc]
      _ = Δ[A] ▷ A ≫ (β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv ≫
            ((μ[A] ≫ ε[A]) ▷ A ≫ (β_ (𝟙_ C) A).hom) ≫ (ρ_ A).hom := by
            rw [← BraidedCategory.braiding_naturality_left Δ[A] A, ← braiding_rightUnitor]
            simp only [Category.assoc]
      _ = Δ[A] ▷ A ≫ ((β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv ≫ (β_ (A ⊗ A) A).hom) ≫
            A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom := by
            rw [BraidedCategory.braiding_naturality_left (μ[A] ≫ ε[A]) A]
            simp only [Category.assoc]
      _ = (Δ[A] ≫ (β_ A A).hom) ▷ A ≫ (α_ A A A).hom ≫
            A ◁ ((β_ A A).hom ≫ μ[A] ≫ ε[A]) ≫ (ρ_ A).hom := by
            rw [symmetric_braiding_assoc_inv]
            simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      _ = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom := by
            rw [IsCommComonObj.comul_comm, hev]
      _ = μ[A] := hμL.symm

/-- **Abrams--Kock Commutativity--Cocommutativity Equivalence.** For a Frobenius monoid object $A$
in a symmetric monoidal category, $A$ is a commutative monoid object if and only if $A$ is a
cocommutative comonoid object. -/
theorem isCommMonObj_iff_isCommComonObj (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    IsCommMonObj A ↔ IsCommComonObj A :=
  ⟨fun h ↦
    let _ : IsCommFrobeniusMonObj A := { toIsCommMonObj := h }
    isCommComonObj_of_isCommFrobeniusMonObj A,
    fun _ ↦ isCommMonObj_of_isFrobeniusMonObj_isCommComonObj A⟩

end Symmetric

/-! ### Handle operator, Euler morphism, punctured surfaces, and closed-surface invariants -/

section HandleDefs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The handle operator (or window morphism) $w_A = \mu_A \circ \Delta_A : A \to A$ of an object
$A$ equipped with internal monoid and comonoid structures in a monoidal category. -/
@[expose]
def handleOp (A : C) [MonObj A] [ComonObj A] : A ⟶ A :=
  Δ[A] ≫ μ[A]

/-- Definitional unfolding of `handleOp`. -/
theorem handleOp_def (A : C) [MonObj A] [ComonObj A] :
    handleOp A = Δ[A] ≫ μ[A] :=
  rfl

/-- Any morphism compatible with both multiplication and comultiplication intertwines `handleOp`. -/
@[reassoc]
theorem hom_handleOp {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    (f : A ⟶ B) [IsMonHom f] [IsComonHom f] :
    f ≫ handleOp B = handleOp A ≫ f := by
  rw [handleOp_def, handleOp_def, IsComonHom.hom_comul_assoc, ← IsMonHom.mul_hom, Category.assoc]

/-- The Euler morphism (or characteristic element)
$e_A = w_A \circ \eta_A = \mu_A \circ \Delta_A \circ \eta_A : \mathbf{1}_C \to A$ of an object $A$
equipped with internal monoid and comonoid structures. -/
@[expose]
def eulerHom (A : C) [MonObj A] [ComonObj A] : 𝟙_ C ⟶ A :=
  η[A] ≫ handleOp A

/-- Definitional unfolding of `eulerHom`. -/
theorem eulerHom_def (A : C) [MonObj A] [ComonObj A] :
    eulerHom A = η[A] ≫ handleOp A :=
  rfl

/-- Explicit expansion `eulerHom A = η[A] ≫ Δ[A] ≫ μ[A]` in terms of unit, comultiplication, and
multiplication. -/
theorem eulerHom_eq_one_comul_mul (A : C) [MonObj A] [ComonObj A] :
    eulerHom A = η[A] ≫ Δ[A] ≫ μ[A] :=
  rfl

/-- The `g`-fold iterated handle power $w_A^{\circ g} : A \to A$, defined recursively by
`handlePow A 0 = 𝟙 A` and `handlePow A (g + 1) = handlePow A g ≫ handleOp A`. -/
@[expose]
def handlePow (A : C) [MonObj A] [ComonObj A] : ℕ → (A ⟶ A)
  | 0 => 𝟙 A
  | g + 1 => handlePow A g ≫ handleOp A

/-- The zeroth iterated handle power is the identity morphism `𝟙 A`. -/
@[simp, grind =]
theorem handlePow_zero (A : C) [MonObj A] [ComonObj A] :
    handlePow A 0 = 𝟙 A :=
  rfl

/-- Successor step for iterated handle powers:
`handlePow A (g + 1) = handlePow A g ≫ handleOp A`. -/
@[simp, grind =]
theorem handlePow_succ (A : C) [MonObj A] [ComonObj A] (g : ℕ) :
    handlePow A (g + 1) = handlePow A g ≫ handleOp A :=
  rfl

/-- The genus-`1` handle power equals `handleOp A`. -/
theorem handlePow_one (A : C) [MonObj A] [ComonObj A] :
    handlePow A 1 = handleOp A :=
  Category.id_comp _

/-- Pre-composing `handleOp A` with `handlePow A g` agrees with `handlePow A (g + 1)`. -/
theorem handlePow_succ' (A : C) [MonObj A] [ComonObj A] (g : ℕ) :
    handlePow A (g + 1) = handleOp A ≫ handlePow A g := by
  induction g with
  | zero => simp
  | succ g ih =>
    nth_rw 1 [handlePow_succ]
    nth_rw 1 [ih]
    rw [Category.assoc, ← handlePow_succ]

/-- Semigroup addition law for iterated handle powers:
`handlePow A (g₁ + g₂) = handlePow A g₁ ≫ handlePow A g₂`. -/
theorem handlePow_add (A : C) [MonObj A] [ComonObj A] (g₁ g₂ : ℕ) :
    handlePow A (g₁ + g₂) = handlePow A g₁ ≫ handlePow A g₂ := by
  induction g₂ with
  | zero => simp
  | succ g₂ ih => rw [Nat.add_succ, handlePow_succ, ih, Category.assoc, ← handlePow_succ]

/-- The outgoing punctured surface morphism
$\sigma_{A,g} = w_A^{\circ g} \circ \eta_A : \mathbf{1}_C \to A$ of genus `g`. -/
@[expose]
def outPuncturedSurface (A : C) [MonObj A] [ComonObj A] (g : ℕ) : 𝟙_ C ⟶ A :=
  η[A] ≫ handlePow A g

/-- Definitional unfolding of `outPuncturedSurface`. -/
theorem outPuncturedSurface_def (A : C) [MonObj A] [ComonObj A] (g : ℕ) :
    outPuncturedSurface A g = η[A] ≫ handlePow A g :=
  rfl

/-- In genus `0`, the outgoing punctured surface morphism equals the unit morphism `η[A]`. -/
@[simp, grind =]
theorem outPuncturedSurface_zero (A : C) [MonObj A] [ComonObj A] :
    outPuncturedSurface A 0 = η[A] := by
  simp [outPuncturedSurface_def]

/-- In genus `1`, the outgoing punctured surface morphism equals the Euler morphism `eulerHom A`. -/
theorem outPuncturedSurface_one (A : C) [MonObj A] [ComonObj A] :
    outPuncturedSurface A 1 = eulerHom A := by
  rw [outPuncturedSurface_def, handlePow_one, eulerHom_def]

/-- The incoming punctured surface morphism
$\tau_{A,g} = \varepsilon_A \circ w_A^{\circ g} : A \to \mathbf{1}_C$ of genus `g`. -/
@[expose]
def inPuncturedSurface (A : C) [MonObj A] [ComonObj A] (g : ℕ) : A ⟶ 𝟙_ C :=
  handlePow A g ≫ ε[A]

/-- Definitional unfolding of `inPuncturedSurface`. -/
theorem inPuncturedSurface_def (A : C) [MonObj A] [ComonObj A] (g : ℕ) :
    inPuncturedSurface A g = handlePow A g ≫ ε[A] :=
  rfl

/-- In genus `0`, the incoming punctured surface morphism equals the counit morphism `ε[A]`. -/
@[simp, grind =]
theorem inPuncturedSurface_zero (A : C) [MonObj A] [ComonObj A] :
    inPuncturedSurface A 0 = ε[A] := by
  simp [inPuncturedSurface_def]

/-- In genus `1`, the incoming punctured surface morphism equals `handleOp A ≫ ε[A]`. -/
theorem inPuncturedSurface_one (A : C) [MonObj A] [ComonObj A] :
    inPuncturedSurface A 1 = handleOp A ≫ ε[A] := by
  rw [inPuncturedSurface_def, handlePow_one]

/-- The genus-`g` closed-surface partition function
$Z_A(\Sigma_g) = \varepsilon_A \circ w_A^{\circ g} \circ \eta_A : \mathbf{1}_C \to \mathbf{1}_C$. -/
@[expose]
def closedSurfaceInvariant (A : C) [MonObj A] [ComonObj A] (g : ℕ) : 𝟙_ C ⟶ 𝟙_ C :=
  η[A] ≫ handlePow A g ≫ ε[A]

/-- Definitional unfolding of `closedSurfaceInvariant`. -/
theorem closedSurfaceInvariant_def (A : C) [MonObj A] [ComonObj A] (g : ℕ) :
    closedSurfaceInvariant A g = η[A] ≫ handlePow A g ≫ ε[A] :=
  rfl

/-- Sewing an outgoing punctured surface of genus `g₁` directly to an incoming punctured surface of
genus `g₂` yields the closed-surface partition function of genus `g₁ + g₂`. -/
@[reassoc]
theorem outPuncturedSurface_comp_inPuncturedSurface (A : C) [MonObj A] [ComonObj A] (g₁ g₂ : ℕ) :
    outPuncturedSurface A g₁ ≫ inPuncturedSurface A g₂ =
      closedSurfaceInvariant A (g₁ + g₂) := by
  rw [outPuncturedSurface_def, inPuncturedSurface_def, closedSurfaceInvariant_def,
    handlePow_add]
  simp only [Category.assoc]

/-- The genus-`0` closed-surface partition function (the $2$-sphere) equals `η[A] ≫ ε[A]`. -/
@[simp, grind =]
theorem closedSurfaceInvariant_zero (A : C) [MonObj A] [ComonObj A] :
    closedSurfaceInvariant A 0 = η[A] ≫ ε[A] := by
  simp [closedSurfaceInvariant_def]

/-- The genus-`1` closed-surface partition function (the $2$-torus) equals
`η[A] ≫ Δ[A] ≫ μ[A] ≫ ε[A]`. -/
theorem closedSurfaceInvariant_one (A : C) [MonObj A] [ComonObj A] :
    closedSurfaceInvariant A 1 = η[A] ≫ Δ[A] ≫ μ[A] ≫ ε[A] := by
  rw [closedSurfaceInvariant_def, handlePow_one, handleOp_def, Category.assoc]

end HandleDefs

/-! ### Module-endomorphism laws, Euler centrality, and cylinder gluing for Frobenius monoids -/

section FrobeniusHandleCalculus

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For a Frobenius monoid object $A$, the handle operator `handleOp A` is a left $A$-module
endomorphism of $A$: `μ[A] ≫ handleOp A = A ◁ handleOp A ≫ μ[A]`. -/
@[reassoc]
theorem mul_handleOp_eq_whiskerLeft (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    μ[A] ≫ handleOp A = A ◁ handleOp A ≫ μ[A] := by
  calc
    μ[A] ≫ handleOp A
      = (μ[A] ≫ Δ[A]) ≫ μ[A] := by rw [handleOp_def, Category.assoc]
    _ = FrobeniusMonObj.right A ≫ μ[A] := by rw [← FrobeniusMonObj.right_eq_mul_comp_comul]
    _ = A ◁ Δ[A] ≫ ((α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]) := by
        rw [FrobeniusMonObj.right_def, Category.assoc, Category.assoc]
    _ = A ◁ Δ[A] ≫ A ◁ μ[A] ≫ μ[A] := by rw [← MonObj.mul_assoc_flip]
    _ = A ◁ handleOp A ≫ μ[A] := by rw [← MonoidalCategory.whiskerLeft_comp_assoc, handleOp_def]

/-- For a Frobenius monoid object $A$, the handle operator `handleOp A` is a right $A$-module
endomorphism of $A$: `μ[A] ≫ handleOp A = handleOp A ▷ A ≫ μ[A]`. -/
@[reassoc]
theorem mul_handleOp_eq_whiskerRight (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    μ[A] ≫ handleOp A = handleOp A ▷ A ≫ μ[A] := by
  calc
    μ[A] ≫ handleOp A
      = (μ[A] ≫ Δ[A]) ≫ μ[A] := by rw [handleOp_def, Category.assoc]
    _ = FrobeniusMonObj.left A ≫ μ[A] := by rw [← FrobeniusMonObj.left_eq_mul_comp_comul]
    _ = Δ[A] ▷ A ≫ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) := by
        rw [FrobeniusMonObj.left_def, Category.assoc, Category.assoc]
    _ = Δ[A] ▷ A ≫ μ[A] ▷ A ≫ μ[A] := by rw [← MonObj.mul_assoc]
    _ = handleOp A ▷ A ≫ μ[A] := by rw [← comp_whiskerRight_assoc, handleOp_def]

/-- For a Frobenius monoid object $A$, the handle operator `handleOp A` is a left $A$-comodule
endomorphism of $A$: `handleOp A ≫ Δ[A] = Δ[A] ≫ A ◁ handleOp A`. -/
@[reassoc]
theorem handleOp_comul_eq_whiskerLeft (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    handleOp A ≫ Δ[A] = Δ[A] ≫ A ◁ handleOp A := by
  calc
    handleOp A ≫ Δ[A]
      = Δ[A] ≫ (μ[A] ≫ Δ[A]) := by rw [handleOp_def, Category.assoc]
    _ = Δ[A] ≫ FrobeniusMonObj.left A := by rw [← FrobeniusMonObj.left_eq_mul_comp_comul]
    _ = (Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom) ≫ A ◁ μ[A] := by
        rw [FrobeniusMonObj.left_def]
        simp only [Category.assoc]
    _ = (Δ[A] ≫ A ◁ Δ[A]) ≫ A ◁ μ[A] := by rw [← ComonObj.comul_assoc]
    _ = Δ[A] ≫ A ◁ handleOp A := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, handleOp_def]

/-- For a Frobenius monoid object $A$, the handle operator `handleOp A` is a right $A$-comodule
endomorphism of $A$: `handleOp A ≫ Δ[A] = Δ[A] ≫ handleOp A ▷ A`. -/
@[reassoc]
theorem handleOp_comul_eq_whiskerRight (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    handleOp A ≫ Δ[A] = Δ[A] ≫ handleOp A ▷ A := by
  calc
    handleOp A ≫ Δ[A]
      = Δ[A] ≫ (μ[A] ≫ Δ[A]) := by rw [handleOp_def, Category.assoc]
    _ = Δ[A] ≫ FrobeniusMonObj.right A := by rw [← FrobeniusMonObj.right_eq_mul_comp_comul]
    _ = (Δ[A] ≫ A ◁ Δ[A] ≫ (α_ A A A).inv) ≫ μ[A] ▷ A := by
        rw [FrobeniusMonObj.right_def]
        simp only [Category.assoc]
    _ = (Δ[A] ≫ Δ[A] ▷ A) ≫ μ[A] ▷ A := by rw [← ComonObj.comul_assoc_flip]
    _ = Δ[A] ≫ handleOp A ▷ A := by
        rw [Category.assoc, ← comp_whiskerRight, handleOp_def]

/-- Left multiplication by the Euler morphism `eulerHom A` equals the handle operator `handleOp A`.
-/
@[reassoc]
theorem leftUnitor_inv_eulerHom_mul (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    (λ_ A).inv ≫ eulerHom A ▷ A ≫ μ[A] = handleOp A := by
  rw [eulerHom_def, comp_whiskerRight_assoc, ← mul_handleOp_eq_whiskerRight,
    MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- Right multiplication by the Euler morphism `eulerHom A` equals the handle operator `handleOp A`.
-/
@[reassoc]
theorem rightUnitor_inv_eulerHom_mul (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    (ρ_ A).inv ≫ A ◁ eulerHom A ≫ μ[A] = handleOp A := by
  rw [eulerHom_def, MonoidalCategory.whiskerLeft_comp_assoc, ← mul_handleOp_eq_whiskerLeft,
    MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- Centrality of the Euler morphism `eulerHom A` in any Frobenius monoid object $A$: left and
right multiplication by `eulerHom A` coincide. -/
theorem eulerHom_central (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    (λ_ A).inv ≫ eulerHom A ▷ A ≫ μ[A] = (ρ_ A).inv ≫ A ◁ eulerHom A ≫ μ[A] := by
  rw [leftUnitor_inv_eulerHom_mul, rightUnitor_inv_eulerHom_mul]

/-- Every handle power `handlePow A g` of a Frobenius monoid object $A$ is a left $A$-module
endomorphism. -/
@[reassoc]
theorem mul_handlePow_eq_whiskerLeft (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A]
    (g : ℕ) :
    μ[A] ≫ handlePow A g = A ◁ handlePow A g ≫ μ[A] := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [handlePow_succ, reassoc_of% ih, mul_handleOp_eq_whiskerLeft,
      MonoidalCategory.whiskerLeft_comp_assoc]

/-- Every handle power `handlePow A g` of a Frobenius monoid object $A$ is a right $A$-module
endomorphism. -/
@[reassoc]
theorem mul_handlePow_eq_whiskerRight (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A]
    (g : ℕ) :
    μ[A] ≫ handlePow A g = handlePow A g ▷ A ≫ μ[A] := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [handlePow_succ, reassoc_of% ih, mul_handleOp_eq_whiskerRight, comp_whiskerRight_assoc]

/-- Cylinder gluing of two outgoing punctured surfaces of genera `g₁` and `g₂` via the Frobenius
evaluation pairing `μ[A] ≫ ε[A]` yields the closed-surface partition function of genus `g₁ + g₂`.
-/
theorem outPuncturedSurface_tensor_gluing (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A]
    (g₁ g₂ : ℕ) :
    (λ_ (𝟙_ C)).inv ≫ (outPuncturedSurface A g₁ ⊗ₘ outPuncturedSurface A g₂) ≫ μ[A] ≫ ε[A] =
      closedSurfaceInvariant A (g₁ + g₂) := by
  have hmul :
      (λ_ (𝟙_ C)).inv ≫ (outPuncturedSurface A g₁ ⊗ₘ outPuncturedSurface A g₂) ≫ μ[A] =
        outPuncturedSurface A (g₁ + g₂) := by
    calc
      (λ_ (𝟙_ C)).inv ≫ (outPuncturedSurface A g₁ ⊗ₘ outPuncturedSurface A g₂) ≫ μ[A]
        = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) ≫
            handlePow A g₁ ▷ A ≫ A ◁ handlePow A g₂ ≫ μ[A] := by
            rw [outPuncturedSurface_def, outPuncturedSurface_def,
              ← tensorHom_comp_tensorHom_assoc,
              tensorHom_def_assoc (handlePow A g₁) (handlePow A g₂)]
      _ = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) ≫
            handlePow A g₁ ▷ A ≫ μ[A] ≫ handlePow A g₂ := by
            rw [← mul_handlePow_eq_whiskerLeft]
      _ = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) ≫
            μ[A] ≫ handlePow A g₁ ≫ handlePow A g₂ := by
            rw [← mul_handlePow_eq_whiskerRight_assoc]
      _ = ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) ≫ μ[A]) ≫ handlePow A (g₁ + g₂) := by
            rw [← handlePow_add]
            simp only [Category.assoc]
      _ = outPuncturedSurface A (g₁ + g₂) := by
            rw [tensorHom_def'_assoc, MonObj.one_mul, ← leftUnitor_inv_naturality_assoc,
              Iso.inv_hom_id, Category.comp_id, outPuncturedSurface_def]
  rw [reassoc_of% hmul, outPuncturedSurface_def, closedSurfaceInvariant_def, Category.assoc]

attribute [local instance] exactPairingOfIsFrobeniusMonObj in
/-- For a Frobenius monoid object $A$, the genus-`1` closed-surface partition function equals the
composite `η_ A A ≫ ε_ A A` of the canonical Frobenius coevaluation and evaluation morphisms. -/
theorem closedSurfaceInvariant_one_eq_coevaluation_evaluation (A : C) [MonObj A] [ComonObj A]
    [IsFrobeniusMonObj A] :
    closedSurfaceInvariant A 1 = η_ A A ≫ ε_ A A := by
  rw [closedSurfaceInvariant_one, exactPairingOfIsFrobeniusMonObj_coevaluation,
    exactPairingOfIsFrobeniusMonObj_evaluation, Category.assoc]

end FrobeniusHandleCalculus

/-! ### Special and window-invertible Frobenius monoid objects and separability -/

section SpecialFrobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object $A$ equipped with internal monoid and comonoid structures in a monoidal category is a
special Frobenius monoid object if it is a Frobenius monoid object and its handle operator
`handleOp A = Δ[A] ≫ μ[A]` equals the identity on $A$. -/
class IsSpecialFrobeniusMonObj (A : C) [MonObj A] [ComonObj A] : Prop
    extends IsFrobeniusMonObj A where
  /-- Speciality `handleOp A = 𝟙 A` of the handle operator. -/
  handleOp_eq_id : handleOp A = 𝟙 A

attribute [simp] IsSpecialFrobeniusMonObj.handleOp_eq_id

/-- Unfolding characterization of `IsSpecialFrobeniusMonObj A`. -/
@[grind =]
theorem isSpecialFrobeniusMonObj_iff {A : C} [MonObj A] [ComonObj A] :
    IsSpecialFrobeniusMonObj A ↔ IsFrobeniusMonObj A ∧ handleOp A = 𝟙 A :=
  ⟨fun h ↦ ⟨h.toIsFrobeniusMonObj, h.handleOp_eq_id⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsFrobeniusMonObj := h₁, handleOp_eq_id := h₂ }⟩

attribute [local instance] ComonObj.instTensorUnit in
/-- The monoidal unit $\mathbf{1}_C$, equipped with its canonical monoid and comonoid structures,
is a special Frobenius monoid object. -/
theorem isSpecialFrobeniusMonObj_unit : IsSpecialFrobeniusMonObj (𝟙_ C) where
  toIsFrobeniusMonObj := isFrobeniusMonObj_unit
  handleOp_eq_id := by
    rw [handleOp_def]
    exact Iso.inv_hom_id (λ_ (𝟙_ C))

/-- Transport `IsSpecialFrobeniusMonObj` along an isomorphism whose forward map is both a monoid
morphism and a comonoid morphism. -/
theorem IsSpecialFrobeniusMonObj.of_iso {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    (e : A ≅ B) [IsSpecialFrobeniusMonObj A] [IsMonHom e.hom] [IsComonHom e.hom] :
    IsSpecialFrobeniusMonObj B where
  toIsFrobeniusMonObj := IsFrobeniusMonObj.of_iso e
  handleOp_eq_id := by
    rw [← cancel_epi e.hom, hom_handleOp, IsSpecialFrobeniusMonObj.handleOp_eq_id,
      Category.id_comp, Category.comp_id]

/-- Isomorphism invariance of `IsSpecialFrobeniusMonObj` along an isomorphism compatible with the
monoid and comonoid structures. -/
theorem isSpecialFrobeniusMonObj_iff_of_iso {A B : C} [MonObj A] [ComonObj A] [MonObj B]
    [ComonObj B] (e : A ≅ B) [IsMonHom e.hom] [IsComonHom e.hom] :
    IsSpecialFrobeniusMonObj A ↔ IsSpecialFrobeniusMonObj B :=
  ⟨fun h ↦ @IsSpecialFrobeniusMonObj.of_iso C _ _ A B _ _ _ _ e h _ _,
    fun h ↦
      have hMon : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
      have hComon : IsComonHom e.symm.hom := inferInstanceAs (IsComonHom e.inv)
      @IsSpecialFrobeniusMonObj.of_iso C _ _ B A _ _ _ _ e.symm h hMon hComon⟩

/-- For a special Frobenius monoid object $A$, every iterated handle power `handlePow A g` equals
the identity morphism `𝟙 A`. -/
@[simp]
theorem handlePow_of_isSpecialFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsSpecialFrobeniusMonObj A] (g : ℕ) :
    handlePow A g = 𝟙 A := by
  induction g with
  | zero => rfl
  | succ g ih => rw [handlePow_succ, ih, IsSpecialFrobeniusMonObj.handleOp_eq_id, Category.id_comp]

/-- For a special Frobenius monoid object $A$, every outgoing punctured surface morphism
`outPuncturedSurface A g` equals the unit morphism `η[A]`. -/
@[simp]
theorem outPuncturedSurface_of_isSpecialFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsSpecialFrobeniusMonObj A] (g : ℕ) :
    outPuncturedSurface A g = η[A] := by
  simp [outPuncturedSurface_def]

/-- For a special Frobenius monoid object $A$, every incoming punctured surface morphism
`inPuncturedSurface A g` equals the counit morphism `ε[A]`. -/
@[simp]
theorem inPuncturedSurface_of_isSpecialFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsSpecialFrobeniusMonObj A] (g : ℕ) :
    inPuncturedSurface A g = ε[A] := by
  simp [inPuncturedSurface_def]

/-- For a special Frobenius monoid object $A$, the closed-surface partition function
`closedSurfaceInvariant A g = η[A] ≫ ε[A]` is independent of the genus `g`. -/
theorem closedSurfaceInvariant_of_isSpecialFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsSpecialFrobeniusMonObj A] (g : ℕ) :
    closedSurfaceInvariant A g = η[A] ≫ ε[A] := by
  simp [closedSurfaceInvariant_def]

/-- For a special Frobenius monoid object $A$, the comultiplication `Δ[A] : A ⟶ A ⊗ A` forms an
explicit separable $A$-$A$-bimodule splitting of `μ[A]`. -/
@[expose, simps]
def separableSplittingOfIsSpecialFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsSpecialFrobeniusMonObj A] : SeparableSplitting A where
  section_ := Δ[A]
  section_mul := by rw [← handleOp_def, IsSpecialFrobeniusMonObj.handleOp_eq_id]
  mul_section_left := by
    rw [← FrobeniusMonObj.right_eq_mul_comp_comul, FrobeniusMonObj.right_def]
  mul_section_right := by
    rw [← FrobeniusMonObj.left_eq_mul_comp_comul, FrobeniusMonObj.left_def]

/-- Every special Frobenius monoid object in a monoidal category is a separable monoid object. -/
theorem isSeparableMonObj_of_isSpecialFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsSpecialFrobeniusMonObj A] : IsSeparableMonObj A :=
  ⟨⟨separableSplittingOfIsSpecialFrobeniusMonObj A⟩⟩

private lemma mul_inv_handleOp_eq_whiskerLeft (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A]
    [IsIso (handleOp A)] :
    μ[A] ≫ inv (handleOp A) = A ◁ inv (handleOp A) ≫ μ[A] := by
  rw [IsIso.comp_inv_eq, Category.assoc, mul_handleOp_eq_whiskerLeft,
    ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp]

private lemma mul_inv_handleOp_eq_whiskerRight (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A]
    [IsIso (handleOp A)] :
    μ[A] ≫ inv (handleOp A) = inv (handleOp A) ▷ A ≫ μ[A] := by
  rw [IsIso.comp_inv_eq, Category.assoc, mul_handleOp_eq_whiskerRight,
    ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- When the handle operator `handleOp A` of a Frobenius monoid object $A$ is an isomorphism,
`inv (handleOp A) ≫ Δ[A] : A ⟶ A ⊗ A` forms an explicit separable $A$-$A$-bimodule splitting of
`μ[A]`. -/
@[expose, simps]
noncomputable def separableSplittingOfIsIsoHandleOp (A : C) [MonObj A] [ComonObj A]
    [IsFrobeniusMonObj A] [IsIso (handleOp A)] : SeparableSplitting A where
  section_ := inv (handleOp A) ≫ Δ[A]
  section_mul := by rw [Category.assoc, ← handleOp_def, IsIso.inv_hom_id]
  mul_section_left := by
    rw [← Category.assoc, mul_inv_handleOp_eq_whiskerLeft, Category.assoc,
      ← FrobeniusMonObj.right_eq_mul_comp_comul, FrobeniusMonObj.right_def,
      MonoidalCategory.whiskerLeft_comp_assoc]
  mul_section_right := by
    rw [← Category.assoc, mul_inv_handleOp_eq_whiskerRight, Category.assoc,
      ← FrobeniusMonObj.left_eq_mul_comp_comul, FrobeniusMonObj.left_def, comp_whiskerRight_assoc]

/-- Any Frobenius monoid object whose handle operator `handleOp A` is an isomorphism is a
separable monoid object. -/
theorem isSeparableMonObj_of_isIso_handleOp (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A]
    [IsIso (handleOp A)] : IsSeparableMonObj A :=
  ⟨⟨separableSplittingOfIsIsoHandleOp A⟩⟩

end SpecialFrobenius

end PaperLib.CategoryTheory

end

/-! ### `ModuleCat` commutativity and coalgebra structure bridges -/

section ModuleCatHelpers

open _root_.CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj ComonObj

namespace PaperLib.ModuleCat

attribute [local instance] PaperLib.ModuleCat.monObjOfAlgebra
  PaperLib.ModuleCat.comonObjOfCoalgebra

/-- Every commutative $R$-algebra $A$ defines a commutative internal monoid object
`ModuleCat.of R A` in `ModuleCat R` under `PaperLib.ModuleCat.monObjOfAlgebra`. -/
theorem isCommMonObj_of_commRing {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] :
    IsCommMonObj (_root_.ModuleCat.of R A) where
  mul_comm := by
    apply _root_.ModuleCat.hom_ext
    apply TensorProduct.ext
    exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ mul_comm v u

/-- The underlying linear map of the comultiplication of `PaperLib.ModuleCat.comonObjOfCoalgebra`
is `Coalgebra.comul`. -/
@[simp]
theorem comonObjOfCoalgebra_comul_hom {R : Type u} [CommRing R] {A : Type u}
    [AddCommGroup A] [Module R A] [Coalgebra R A] :
    (Δ[_root_.ModuleCat.of R A] :
        _root_.ModuleCat.of R A ⟶ _root_.ModuleCat.of R A ⊗ _root_.ModuleCat.of R A).hom =
      Coalgebra.comul (R := R) (A := A) :=
  rfl

/-- The underlying linear map of the counit of `PaperLib.ModuleCat.comonObjOfCoalgebra` is
`Coalgebra.counit`. -/
@[simp]
theorem comonObjOfCoalgebra_counit_hom {R : Type u} [CommRing R] {A : Type u}
    [AddCommGroup A] [Module R A] [Coalgebra R A] :
    (ε[_root_.ModuleCat.of R A] :
        _root_.ModuleCat.of R A ⟶ 𝟙_ (_root_.ModuleCat.{u} R)).hom =
      Coalgebra.counit (R := R) (A := A) :=
  rfl

end PaperLib.ModuleCat

end ModuleCatHelpers

/-! ### Nontrivial positive and negative separation witnesses in `ModuleCat ℚ` -/

section

open _root_.CategoryTheory MonoidalCategory
open scoped MonObj ComonObj TensorProduct

namespace PaperLib.CategoryTheory

section SeparationWitnesses

attribute [local instance] PaperLib.ModuleCat.monObjOfAlgebra
  PaperLib.ModuleCat.comonObjOfCoalgebra

/-- Positive separation witness: the rank-$2$ product algebra-coalgebra
$\mathbb{Q} \times \mathbb{Q}$ defines a commutative Frobenius monoid object in
$\mathrm{ModuleCat}\, \mathbb{Q}$. -/
theorem isCommFrobeniusMonObj_ratProd :
    IsCommFrobeniusMonObj (ModuleCat.of ℚ (ℚ × ℚ)) where
  toIsFrobeniusMonObj := isFrobeniusMonObj_ratProd
  toIsCommMonObj := PaperLib.ModuleCat.isCommMonObj_of_commRing

/-- Positive separation witness: the rank-$2$ product algebra-coalgebra
$\mathbb{Q} \times \mathbb{Q}$ defines a symmetric Frobenius monoid object in
$\mathrm{ModuleCat}\, \mathbb{Q}$. -/
theorem isSymmetricFrobeniusMonObj_ratProd :
    IsSymmetricFrobeniusMonObj (ModuleCat.of ℚ (ℚ × ℚ)) :=
  have : IsCommFrobeniusMonObj (ModuleCat.of ℚ (ℚ × ℚ)) := isCommFrobeniusMonObj_ratProd
  inferInstance

/-- Positive separation witness: the rank-$2$ product algebra-coalgebra
$\mathbb{Q} \times \mathbb{Q}$ defines a special Frobenius monoid object in
$\mathrm{ModuleCat}\, \mathbb{Q}$. -/
theorem isSpecialFrobeniusMonObj_ratProd :
    IsSpecialFrobeniusMonObj (ModuleCat.of ℚ (ℚ × ℚ)) where
  toIsFrobeniusMonObj := isFrobeniusMonObj_ratProd
  handleOp_eq_id := by
    rw [handleOp_def]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply,
      PaperLib.ModuleCat.monObjOfAlgebra_mul_hom,
      PaperLib.ModuleCat.comonObjOfCoalgebra_comul_hom]
    rw [ratProd_comul_apply, map_add]
    change ((a, (0 : ℚ)) : ℚ × ℚ) * (1, 0) + (0, b) * (0, 1) = (a, b)
    ext <;> simp

/-- Negative separation witness: the group algebra $\mathbb{Q}[C_2]$ with its group-like bialgebra
structure is not a symmetric Frobenius monoid object in $\mathrm{ModuleCat}\, \mathbb{Q}$. -/
theorem not_isSymmetricFrobeniusMonObj_monoidAlgebra_zmodTwo :
    ¬ IsSymmetricFrobeniusMonObj (ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) :=
  fun h ↦ not_isFrobeniusMonObj_monoidAlgebra_zmodTwo h.toIsFrobeniusMonObj

/-- Negative separation witness: the group algebra $\mathbb{Q}[C_2]$ with its group-like bialgebra
structure is not a commutative Frobenius monoid object in $\mathrm{ModuleCat}\, \mathbb{Q}$. -/
theorem not_isCommFrobeniusMonObj_monoidAlgebra_zmodTwo :
    ¬ IsCommFrobeniusMonObj (ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) :=
  fun h ↦ not_isFrobeniusMonObj_monoidAlgebra_zmodTwo h.toIsFrobeniusMonObj

/-- Negative separation witness: the group algebra $\mathbb{Q}[C_2]$ with its group-like bialgebra
structure is not a special Frobenius monoid object in $\mathrm{ModuleCat}\, \mathbb{Q}$. -/
theorem not_isSpecialFrobeniusMonObj_monoidAlgebra_zmodTwo :
    ¬ IsSpecialFrobeniusMonObj (ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) :=
  fun h ↦ not_isFrobeniusMonObj_monoidAlgebra_zmodTwo h.toIsFrobeniusMonObj

/-- Existential witness of a nontrivial symmetric Frobenius monoid object in
$\mathrm{ModuleCat}\, \mathbb{Q}$ whose unit morphism from the monoidal unit is not an isomorphism.
-/
theorem exists_nontrivial_isSymmetricFrobeniusMonObj :
    ∃ (X : ModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ @IsSymmetricFrobeniusMonObj _ _ _ _ X instMon instComon ∧
        ¬ IsIso (@MonObj.one _ _ _ X instMon) :=
  ⟨ModuleCat.of ℚ (ℚ × ℚ), inferInstance, inferInstance, inferInstance,
    isSymmetricFrobeniusMonObj_ratProd, not_isIso_one_ratProd⟩

/-- Existential witness of a nontrivial object equipped with monoid and comonoid structures in
$\mathrm{ModuleCat}\, \mathbb{Q}$ that is not a symmetric Frobenius monoid object. -/
theorem exists_nontrivial_not_isSymmetricFrobeniusMonObj :
    ∃ (X : ModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ ¬ @IsSymmetricFrobeniusMonObj _ _ _ _ X instMon instComon :=
  ⟨ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))), inferInstance, inferInstance,
    inferInstance, not_isSymmetricFrobeniusMonObj_monoidAlgebra_zmodTwo⟩

/-- Existential witness of a nontrivial commutative Frobenius monoid object in
$\mathrm{ModuleCat}\, \mathbb{Q}$ whose unit morphism from the monoidal unit is not an isomorphism.
-/
theorem exists_nontrivial_isCommFrobeniusMonObj :
    ∃ (X : ModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ @IsCommFrobeniusMonObj _ _ _ _ X instMon instComon ∧
        ¬ IsIso (@MonObj.one _ _ _ X instMon) :=
  ⟨ModuleCat.of ℚ (ℚ × ℚ), inferInstance, inferInstance, inferInstance,
    isCommFrobeniusMonObj_ratProd, not_isIso_one_ratProd⟩

/-- Existential witness of a nontrivial object equipped with monoid and comonoid structures in
$\mathrm{ModuleCat}\, \mathbb{Q}$ that is not a commutative Frobenius monoid object. -/
theorem exists_nontrivial_not_isCommFrobeniusMonObj :
    ∃ (X : ModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ ¬ @IsCommFrobeniusMonObj _ _ _ _ X instMon instComon :=
  ⟨ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))), inferInstance, inferInstance,
    inferInstance, not_isCommFrobeniusMonObj_monoidAlgebra_zmodTwo⟩

/-- Existential witness of a nontrivial special Frobenius monoid object in
$\mathrm{ModuleCat}\, \mathbb{Q}$ whose unit morphism from the monoidal unit is not an isomorphism.
-/
theorem exists_nontrivial_isSpecialFrobeniusMonObj :
    ∃ (X : ModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ @IsSpecialFrobeniusMonObj _ _ _ X instMon instComon ∧
        ¬ IsIso (@MonObj.one _ _ _ X instMon) :=
  ⟨ModuleCat.of ℚ (ℚ × ℚ), inferInstance, inferInstance, inferInstance,
    isSpecialFrobeniusMonObj_ratProd, not_isIso_one_ratProd⟩

/-- Existential witness of a nontrivial object equipped with monoid and comonoid structures in
$\mathrm{ModuleCat}\, \mathbb{Q}$ that is not a special Frobenius monoid object. -/
theorem exists_nontrivial_not_isSpecialFrobeniusMonObj :
    ∃ (X : ModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ ¬ @IsSpecialFrobeniusMonObj _ _ _ X instMon instComon :=
  ⟨ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))), inferInstance, inferInstance,
    inferInstance, not_isSpecialFrobeniusMonObj_monoidAlgebra_zmodTwo⟩

end SeparationWitnesses

end PaperLib.CategoryTheory

end
