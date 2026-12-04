module

public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.HandleOperator
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric

import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable

/-!
# Atiyah--Segal One-Dimensional Circle Traces, Dual-Pair Sewing, and Dimensional Reduction

This module develops the one-dimensional cobordism trace calculus of explicit exact duality
pairings in monoidal, braided, and symmetric monoidal categories, together with two-to-one
dimensional circle compactification on symmetric and commutative Frobenius monoid objects:

- Explicit unitor-associator expansion (`ExactPairing.rightMate_eq`) of the right adjoint mate
  `ExactPairing.rightMate`, and the local circle trace (`ExactPairing.circleTrace`) and local circle
  dimension (`ExactPairing.circleDim`) attached to an explicit `ExactPairing X Y` in any braided
  monoidal category without global rigidity assumptions.
- Unit normalization (`ExactPairing.circleTrace_unit`, `ExactPairing.circleDim_unit`), left and
  right scalar extraction (`ExactPairing.circleTrace_scalar_whiskerRight_comp`,
  `ExactPairing.circleTrace_comp_scalar_whiskerRight`,
  `ExactPairing.circleTrace_comp_whiskerLeft_scalar`), and preadditive/$R$-linear additivity
  (`ExactPairing.circleTrace_add`, `ExactPairing.circleTrace_zero`, `ExactPairing.circleTrace_neg`,
  `ExactPairing.circleTrace_sub`, `ExactPairing.circleTrace_sum`, `ExactPairing.circleTrace_smul`).
- Atiyah--Segal sewing cyclicity (`ExactPairing.circleTrace_comm`) across distinct exact pairings in
  symmetric monoidal categories, conjugation invariance (`ExactPairing.circleTrace_conj`,
  `ExactPairing.circleTrace_conj_inv`), isomorphism invariance of local circle dimension
  (`ExactPairing.circleDim_congr`), and agreement with the canonical spherical/pivotal trace and
  quantum dimension in symmetric rigid categories (`ExactPairing.circleTrace_eq_trace`,
  `ExactPairing.circleTrace_eq_rightTrace`, `ExactPairing.circleDim_eq_quantumDim`).
- Left-multiplication endomorphisms (`leftMulHom`) of monoid objects and two-to-one-dimensional
  circle compactification on symmetric (hence in particular commutative) Frobenius monoid objects:
  braiding-free circle trace (`circleTrace_of_isSymmetricFrobeniusMonObj`), evaluation of
  `leftMulHom` against the incoming punctured torus (`circleTrace_leftMulHom`,
  `circleTrace_leftMulHom_eq_inPuncturedSurface`), identification of the circle trace of the `g`-th
  handle power with the genus-`(g + 1)` closed-surface partition function
  (`circleTrace_handlePow`, `circleDim_of_isSymmetricFrobeniusMonObj`), and nontrivial witnesses in
  `ModuleCat ℚ` (`circleDim_ratProd_apply_one`, `not_nonempty_rigidCategory_moduleCat_rat`).

## Main definitions

- `PaperLib.CategoryTheory.ExactPairing.circleTrace`: local circle trace (one-dimensional defect
  partition function) of an endomorphism with respect to an explicit exact pairing in a braided
  monoidal category.
- `PaperLib.CategoryTheory.ExactPairing.circleDim`: local circle dimension of an explicit exact
  pairing in a braided monoidal category.
- `PaperLib.CategoryTheory.leftMulHom`: left-multiplication endomorphism of a monoid object by a
  state morphism.

## Main results

- `PaperLib.CategoryTheory.ExactPairing.rightMate_eq`: explicit unitor-associator formula for the
  right adjoint mate of a morphism between exact pairings.
- `PaperLib.CategoryTheory.ExactPairing.circleTrace_comm`,
  `PaperLib.CategoryTheory.ExactPairing.circleTrace_conj`,
  `PaperLib.CategoryTheory.ExactPairing.circleDim_congr`: Atiyah--Segal sewing cyclicity,
  conjugation invariance, and isomorphism invariance of local circle dimension.
- `PaperLib.CategoryTheory.ExactPairing.circleTrace_unit`,
  `PaperLib.CategoryTheory.ExactPairing.circleDim_unit`,
  `PaperLib.CategoryTheory.ExactPairing.circleTrace_scalar_whiskerRight_comp`: unit
  normalization and scalar extraction.
- `PaperLib.CategoryTheory.ExactPairing.circleTrace_eq_trace`,
  `PaperLib.CategoryTheory.ExactPairing.circleTrace_eq_rightTrace`,
  `PaperLib.CategoryTheory.ExactPairing.circleDim_eq_quantumDim`: comparison with canonical
  spherical/pivotal traces and quantum dimension in symmetric rigid categories.
- `PaperLib.CategoryTheory.circleTrace_of_isSymmetricFrobeniusMonObj`,
  `PaperLib.CategoryTheory.circleTrace_leftMulHom`,
  `PaperLib.CategoryTheory.circleTrace_leftMulHom_eq_inPuncturedSurface`,
  `PaperLib.CategoryTheory.circleTrace_handlePow`,
  `PaperLib.CategoryTheory.circleDim_of_isSymmetricFrobeniusMonObj`: circle compactification of
  symmetric and commutative Frobenius monoid objects.
- `PaperLib.CategoryTheory.circleDim_ratProd_apply_one`,
  `PaperLib.CategoryTheory.not_nonempty_rigidCategory_moduleCat_rat`: nontrivial evaluation
  witness in the non-rigid symmetric monoidal category `ModuleCat ℚ`.

## References

- M. Atiyah, *Topological quantum field theory*, Publ. Math. IHÉS **68** (1988), 175--186,
  `doi:10.1007/bf02698547`.
- P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Mathematical Surveys
  and Monographs **205**, American Mathematical Society, 2015, ISBN `978-1-4704-3441-0`.
- J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, London Mathematical
  Society Student Texts **59**, Cambridge University Press, 2004, ISBN `0-521-83267-5`,
  `doi:10.1017/cbo9780511615443`.

## Tags

topological quantum field theory, exact pairing, circle trace, Frobenius monoid,
dimensional reduction
-/

public section

universe v u

section
open _root_.CategoryTheory MonoidalCategory ExactPairing

namespace PaperLib.CategoryTheory.ExactPairing

/-! ### Explicit right adjoint mate formula in monoidal categories -/

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Explicit unitor-associator formula for the right adjoint mate `rightMate p₁ p₂ f : Y₂ ⟶ Y₁` of
`f : X₁ ⟶ X₂` with respect to exact pairings `p₁ : ExactPairing X₁ Y₁` and
`p₂ : ExactPairing X₂ Y₂` in any monoidal category. -/
theorem rightMate_eq {X₁ Y₁ X₂ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (f : X₁ ⟶ X₂) :
    rightMate p₁ p₂ f =
      (ρ_ Y₂).inv ≫ Y₂ ◁ @coevaluation C _ _ X₁ Y₁ p₁ ≫ (α_ Y₂ X₁ Y₁).inv ≫
        (Y₂ ◁ f) ▷ Y₁ ≫ @evaluation C _ _ X₂ Y₂ p₂ ▷ Y₁ ≫ (λ_ Y₁).hom := by
  let _ : ExactPairing X₁ Y₁ := p₁
  let _ : ExactPairing X₂ Y₂ := p₂
  let _ : HasRightDual X₁ := ⟨Y₁⟩
  let _ : HasRightDual X₂ := ⟨Y₂⟩
  calc
    rightMate p₁ p₂ f = fᘁ := (TauCeti.rightAdjointMate_eq_rightMate f).symm
    _ = _ := by
      dsimp only [rightAdjointMate]
      monoidal

end Monoidal

/-! ### Local circle trace, circle dimension, unit normalization, and scalar extraction -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The local circle trace (one-dimensional defect partition function)
$\mathrm{Tr}_{X,Y}(f) = \varepsilon_{X,Y} \circ \beta_{X,Y} \circ (f \otimes \mathrm{id}_Y) \circ
\eta_{X,Y} : \mathbf{1}_C \to \mathbf{1}_C$ of an endomorphism `f : X ⟶ X` with respect to an
explicit exact pairing `p : ExactPairing X Y` in a braided monoidal category. -/
@[expose]
def circleTrace {X Y : C} (p : ExactPairing X Y) (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  @coevaluation C _ _ X Y p ≫ f ▷ Y ≫ (β_ X Y).hom ≫ @evaluation C _ _ X Y p

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExactPairing.circleTrace`. -/
theorem circleTrace_def {X Y : C} (p : ExactPairing X Y) (f : X ⟶ X) :
    circleTrace p f =
      @coevaluation C _ _ X Y p ≫ f ▷ Y ≫ (β_ X Y).hom ≫ @evaluation C _ _ X Y p :=
  rfl

/-- The local circle dimension $\mathrm{dim}_{X,Y} = \mathrm{Tr}_{X,Y}(\mathrm{id}_X)$ of an
explicit exact pairing `p : ExactPairing X Y` in a braided monoidal category. -/
@[expose]
def circleDim {X Y : C} (p : ExactPairing X Y) : 𝟙_ C ⟶ 𝟙_ C :=
  circleTrace p (𝟙 X)

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExactPairing.circleDim`. -/
theorem circleDim_def {X Y : C} (p : ExactPairing X Y) :
    circleDim p = circleTrace p (𝟙 X) :=
  rfl

/-- The local circle trace of the identity morphism `𝟙 X` equals `circleDim p`. -/
@[simp, grind =]
theorem circleTrace_id {X Y : C} (p : ExactPairing X Y) :
    circleTrace p (𝟙 X) = circleDim p :=
  rfl

/-- Explicit braided-loop formula `η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y` for
`PaperLib.CategoryTheory.ExactPairing.circleDim`. -/
theorem circleDim_eq {X Y : C} (p : ExactPairing X Y) :
    circleDim p = @coevaluation C _ _ X Y p ≫ (β_ X Y).hom ≫ @evaluation C _ _ X Y p := by
  rw [circleDim_def, circleTrace_def, id_whiskerRight, Category.id_comp]

/-- On the canonical self-pairing `exactPairingUnit` of the monoidal unit, the local circle trace of
any scalar endomorphism `a : 𝟙_ C ⟶ 𝟙_ C` equals `a`. -/
@[simp, grind =]
theorem circleTrace_unit (a : 𝟙_ C ⟶ 𝟙_ C) :
    circleTrace (exactPairingUnit (C := C)) a = a := by
  rw [circleTrace_def, TauCeti.ExactPairing.unit_coevaluation,
    TauCeti.ExactPairing.unit_evaluation, braiding_tensorUnit_left, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The local circle dimension of the canonical self-pairing `exactPairingUnit` on the monoidal unit
is the identity scalar `𝟙 (𝟙_ C)`. -/
@[simp, grind =]
theorem circleDim_unit :
    circleDim (exactPairingUnit (C := C)) = 𝟙 (𝟙_ C) := by
  rw [circleDim_def, circleTrace_unit]

/-- Scalar extraction (precomposed left scalar action): a scalar `a : 𝟙_ C ⟶ 𝟙_ C` acting from the
left on `X` before `f : X ⟶ X` factors out of `circleTrace p`. -/
theorem circleTrace_scalar_whiskerRight_comp {X Y : C} (p : ExactPairing X Y)
    (a : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ X) :
    circleTrace p ((λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom ≫ f) = a ≫ circleTrace p f := by
  let _ : ExactPairing X Y := p
  have h : η_ X Y ≫ ((λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom ≫ f) ▷ Y = a ≫ η_ X Y ≫ f ▷ Y := by
    calc
      η_ X Y ≫ ((λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom ≫ f) ▷ Y
        = (η_ X Y ≫ (λ_ (X ⊗ Y)).inv) ≫ a ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom ≫ f ▷ Y := by
          monoidal
      _ = a ≫ η_ X Y ≫ f ▷ Y := by
          rw [TauCeti.comp_scalar_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [circleTrace_def, circleTrace_def, reassoc_of% h]

/-- Scalar extraction (postcomposed left scalar action): a scalar `a : 𝟙_ C ⟶ 𝟙_ C` acting from
the left on `X` after `f : X ⟶ X` factors out of `circleTrace p`. -/
theorem circleTrace_comp_scalar_whiskerRight {X Y : C} (p : ExactPairing X Y)
    (f : X ⟶ X) (a : 𝟙_ C ⟶ 𝟙_ C) :
    circleTrace p (f ≫ (λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom) = a ≫ circleTrace p f := by
  have hf : f ≫ (λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom = (λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom ≫ f := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  rw [hf, circleTrace_scalar_whiskerRight_comp]

/-- Scalar extraction (postcomposed right scalar action): a scalar `a : 𝟙_ C ⟶ 𝟙_ C` acting from the
right on `X` after `f : X ⟶ X` factors out of `circleTrace p`. -/
theorem circleTrace_comp_whiskerLeft_scalar {X Y : C} (p : ExactPairing X Y)
    (f : X ⟶ X) (a : 𝟙_ C ⟶ 𝟙_ C) :
    circleTrace p (f ≫ (ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom) = circleTrace p f ≫ a := by
  rw [← TauCeti.leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom,
    circleTrace_comp_scalar_whiskerRight, TauCeti.scalar_comm]

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- Additivity of `circleTrace` in a preadditive braided monoidal category. -/
@[simp, grind =]
theorem circleTrace_add {X Y : C} (p : ExactPairing X Y) (f g : X ⟶ X) :
    circleTrace p (f + g) = circleTrace p f + circleTrace p g := by
  simp [circleTrace_def]

/-- In a preadditive braided monoidal category, the local circle trace of the zero endomorphism is
zero. -/
@[simp, grind =]
theorem circleTrace_zero {X Y : C} (p : ExactPairing X Y) :
    circleTrace p (0 : X ⟶ X) = 0 := by
  simp [circleTrace_def]

/-- Compatibility of `circleTrace` with negation in a preadditive braided monoidal category. -/
@[simp, grind =]
theorem circleTrace_neg {X Y : C} (p : ExactPairing X Y) (f : X ⟶ X) :
    circleTrace p (-f) = -circleTrace p f :=
  eq_neg_of_add_eq_zero_left (by rw [← circleTrace_add, neg_add_cancel, circleTrace_zero])

/-- Compatibility of `circleTrace` with subtraction in a preadditive braided monoidal category. -/
@[simp, grind =]
theorem circleTrace_sub {X Y : C} (p : ExactPairing X Y) (f g : X ⟶ X) :
    circleTrace p (f - g) = circleTrace p f - circleTrace p g := by
  rw [sub_eq_add_neg, circleTrace_add, circleTrace_neg, sub_eq_add_neg]

/-- Compatibility of `circleTrace` with finite sums in a preadditive braided monoidal category. -/
@[simp, grind =]
theorem circleTrace_sum {ι : Type*} {X Y : C} (p : ExactPairing X Y) (s : Finset ι)
    (f : ι → (X ⟶ X)) :
    circleTrace p (∑ i ∈ s, f i) = ∑ i ∈ s, circleTrace p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

variable {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- `R`-linearity of `circleTrace` in an `R`-linear braided monoidal category. -/
@[simp, grind =]
theorem circleTrace_smul {X Y : C} (p : ExactPairing X Y) (r : R) (f : X ⟶ X) :
    circleTrace p (r • f) = r • circleTrace p f := by
  simp [circleTrace_def]

end Linear

end Braided

/-! ### Atiyah--Segal sewing cyclicity and isomorphism invariance in symmetric categories -/

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- **Atiyah--Segal Sewing Cyclicity.** In a symmetric monoidal category, for any two exact pairings
`p₁ : ExactPairing X₁ Y₁` and `p₂ : ExactPairing X₂ Y₂` and morphisms `f : X₁ ⟶ X₂` and
`g : X₂ ⟶ X₁`, sewing the two interval defects along their opposite endpoints satisfies
`circleTrace p₁ (f ≫ g) = circleTrace p₂ (g ≫ f)`. -/
theorem circleTrace_comm {X₁ Y₁ X₂ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₁) :
    circleTrace p₁ (f ≫ g) = circleTrace p₂ (g ≫ f) := by
  let _ : ExactPairing X₁ Y₁ := p₁
  let _ : ExactPairing X₂ Y₂ := p₂
  rw [circleTrace_def, circleTrace_def]
  calc
    η_ X₁ Y₁ ≫ (f ≫ g) ▷ Y₁ ≫ (β_ X₁ Y₁).hom ≫ ε_ X₁ Y₁
      = η_ X₁ Y₁ ≫ f ▷ Y₁ ≫ (g ▷ Y₁ ≫ (β_ X₁ Y₁).hom) ≫ ε_ X₁ Y₁ := by
          simp only [comp_whiskerRight, Category.assoc]
    _ = η_ X₁ Y₁ ≫ f ▷ Y₁ ≫ (β_ X₂ Y₁).hom ≫ (Y₁ ◁ g ≫ ε_ X₁ Y₁) := by
          rw [BraidedCategory.braiding_naturality_left]
          simp only [Category.assoc]
    _ = η_ X₁ Y₁ ≫ f ▷ Y₁ ≫ (β_ X₂ Y₁).hom ≫ rightMate p₂ p₁ g ▷ X₂ ≫ ε_ X₂ Y₂ := by
          rw [← rightMate_comp_evaluation p₂ p₁ g]
    _ = η_ X₁ Y₁ ≫ f ▷ Y₁ ≫ X₂ ◁ rightMate p₂ p₁ g ≫ (β_ X₂ Y₂).hom ≫ ε_ X₂ Y₂ := by
          have hsym :
              (β_ X₂ Y₁).hom ≫ rightMate p₂ p₁ g ▷ X₂ =
                X₂ ◁ rightMate p₂ p₁ g ≫ (β_ X₂ Y₂).hom := by
            rw [← cancel_epi (β_ Y₁ X₂).hom, SymmetricCategory.symmetry_assoc,
              ← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry,
              Category.comp_id]
          rw [reassoc_of% hsym]
    _ = η_ X₂ Y₂ ≫ (g ≫ f) ▷ Y₂ ≫ (β_ X₂ Y₂).hom ≫ ε_ X₂ Y₂ := by
          rw [← whisker_exchange_assoc, ← Category.assoc, coevaluation_comp_rightMate p₂ p₁ g,
            Category.assoc, ← comp_whiskerRight_assoc]

/-- Conjugation invariance of `circleTrace` along an isomorphism `e : X₁ ≅ X₂`
between exact pairings `p₁ : ExactPairing X₁ Y₁` and `p₂ : ExactPairing X₂ Y₂` in a symmetric
monoidal category. -/
theorem circleTrace_conj {X₁ Y₁ X₂ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (e : X₁ ≅ X₂) (h : X₂ ⟶ X₂) :
    circleTrace p₁ (e.hom ≫ h ≫ e.inv) = circleTrace p₂ h := by
  rw [circleTrace_comm p₁ p₂ e.hom (h ≫ e.inv), Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Inverse conjugation invariance of `circleTrace` along `e : X₁ ≅ X₂`. -/
theorem circleTrace_conj_inv {X₁ Y₁ X₂ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (e : X₁ ≅ X₂) (f : X₁ ⟶ X₁) :
    circleTrace p₂ (e.inv ≫ f ≫ e.hom) = circleTrace p₁ f :=
  circleTrace_conj p₂ p₁ e.symm f

/-- Isomorphism invariance of `circleDim`: in a symmetric monoidal category, the local
circle dimension depends only on the isomorphism class of `X` and not on the chosen right dual `Y`
or exact pairing `ExactPairing X Y`. -/
theorem circleDim_congr {X₁ Y₁ X₂ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (e : X₁ ≅ X₂) :
    circleDim p₁ = circleDim p₂ := by
  rw [circleDim_def, circleDim_def, ← e.hom_inv_id, circleTrace_comm p₁ p₂, e.inv_hom_id]

end Symmetric

/-! ### Comparison with canonical spherical and pivotal traces in symmetric rigid categories -/

section SymmetricRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [RigidCategory C]

/-- In a symmetric rigid category equipped with its canonical spherical pivotal structure, the local
circle trace for `HasRightDual.exact` coincides with `TauCeti.trace`. -/
theorem circleTrace_eq_trace {X : C} (f : X ⟶ X) :
    circleTrace (HasRightDual.exact (X := X)) f = TauCeti.trace f := by
  rw [circleTrace_def, TauCeti.trace_eq_braiding]

/-- In a symmetric rigid category equipped with its canonical pivotal structure, the local circle
trace for `HasRightDual.exact` coincides with `TauCeti.rightTrace`. -/
theorem circleTrace_eq_rightTrace {X : C} (f : X ⟶ X) :
    circleTrace (HasRightDual.exact (X := X)) f = TauCeti.rightTrace f := by
  rw [circleTrace_def, TauCeti.rightTrace_eq_braiding]

/-- In a symmetric rigid category equipped with its canonical spherical pivotal structure, the local
circle dimension for `HasRightDual.exact` coincides with `TauCeti.quantumDim`. -/
theorem circleDim_eq_quantumDim (X : C) :
    circleDim (HasRightDual.exact (X := X)) = TauCeti.quantumDim X := by
  rw [circleDim_def, circleTrace_eq_trace, TauCeti.trace_id]

end SymmetricRigid

end PaperLib.CategoryTheory.ExactPairing

end

section
open _root_.CategoryTheory MonoidalCategory
open PaperLib.ModuleCat
open scoped MonObj ComonObj

namespace PaperLib.CategoryTheory

/-! ### Left-multiplication endomorphisms and two-to-one-dimensional circle compactification -/

section LeftMul

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left-multiplication endomorphism
$L_x = \mu_A \circ (x \otimes \mathrm{id}_A) \circ \lambda_A^{-1} : A \to A$ of a monoid object $A$
by a state morphism `x : 𝟙_ C ⟶ A`. -/
@[expose]
def leftMulHom (A : C) [MonObj A] (x : 𝟙_ C ⟶ A) : A ⟶ A :=
  (λ_ A).inv ≫ x ▷ A ≫ μ[A]

/-- Definitional unfolding of `leftMulHom`. -/
theorem leftMulHom_def (A : C) [MonObj A] (x : 𝟙_ C ⟶ A) :
    leftMulHom A x = (λ_ A).inv ≫ x ▷ A ≫ μ[A] :=
  rfl

/-- Left multiplication by the unit morphism `η[A]` is the identity morphism `𝟙 A`. -/
@[simp, grind =]
theorem leftMulHom_one (A : C) [MonObj A] :
    leftMulHom A η[A] = 𝟙 A := by
  rw [leftMulHom_def, MonObj.one_mul, Iso.inv_hom_id]

/-- For a Frobenius monoid object $A$, left multiplication by the Euler morphism `eulerHom A` equals
the handle operator `handleOp A`. -/
theorem leftMulHom_eulerHom (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    leftMulHom A (eulerHom A) = handleOp A := by
  rw [leftMulHom_def, leftUnitor_inv_eulerHom_mul]

end LeftMul

section DimensionalReduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- For a symmetric (hence in particular any commutative) Frobenius monoid object $A$ in a braided
monoidal category, the local circle trace of `f : A ⟶ A` with respect to the canonical Frobenius
self-duality pairing `exactPairingOfIsFrobeniusMonObj A` is given without braiding by
`η[A] ≫ Δ[A] ≫ f ▷ A ≫ μ[A] ≫ ε[A]`. -/
theorem circleTrace_of_isSymmetricFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsSymmetricFrobeniusMonObj A] (f : A ⟶ A) :
    ExactPairing.circleTrace (exactPairingOfIsFrobeniusMonObj A) f =
      η[A] ≫ Δ[A] ≫ f ▷ A ≫ μ[A] ≫ ε[A] := by
  let _ : ExactPairing A A := exactPairingOfIsFrobeniusMonObj A
  rw [ExactPairing.circleTrace_def, exactPairingOfIsFrobeniusMonObj_coevaluation,
    exactPairingOfIsFrobeniusMonObj_evaluation, IsSymmetricFrobeniusMonObj.braiding_mul_counit]
  simp only [Category.assoc]

/-- For a symmetric (hence in particular any commutative) Frobenius monoid object $A$ in a braided
monoidal category and any state `x : 𝟙_ C ⟶ A`, the local circle trace of `leftMulHom A x` equals
`x ≫ handleOp A ≫ ε[A]`. -/
theorem circleTrace_leftMulHom (A : C) [MonObj A] [ComonObj A]
    [IsSymmetricFrobeniusMonObj A] (x : 𝟙_ C ⟶ A) :
    ExactPairing.circleTrace (exactPairingOfIsFrobeniusMonObj A) (leftMulHom A x) =
      x ≫ handleOp A ≫ ε[A] := by
  have hx : η[A] ≫ Δ[A] ≫ leftMulHom A x ▷ A = x ≫ Δ[A] := by
    calc
      η[A] ≫ Δ[A] ≫ leftMulHom A x ▷ A
        = η[A] ≫ (Δ[A] ≫ (λ_ A).inv ▷ A ≫ (x ▷ A) ▷ A ≫ μ[A] ▷ A) := by
            simp only [leftMulHom_def, comp_whiskerRight]
      _ = (η[A] ≫ (λ_ A).inv ≫ x ▷ A) ≫ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A) := by
            have h1 :
                Δ[A] ≫ (λ_ A).inv ▷ A ≫ (x ▷ A) ▷ A =
                  (λ_ A).inv ≫ x ▷ A ≫ A ◁ Δ[A] ≫ (α_ A A A).inv := by
              calc
                Δ[A] ≫ (λ_ A).inv ▷ A ≫ (x ▷ A) ▷ A
                  = (Δ[A] ≫ (λ_ (A ⊗ A)).inv) ≫ x ▷ (A ⊗ A) ≫ (α_ A A A).inv := by
                      rw [leftUnitor_tensor_inv]
                      monoidal
                _ = (λ_ A).inv ≫ ((𝟙_ C) ◁ Δ[A] ≫ x ▷ (A ⊗ A)) ≫ (α_ A A A).inv := by
                      rw [leftUnitor_inv_naturality]
                      simp only [Category.assoc]
                _ = (λ_ A).inv ≫ x ▷ A ≫ A ◁ Δ[A] ≫ (α_ A A A).inv := by
                      rw [whisker_exchange]
                      simp only [Category.assoc]
            rw [reassoc_of% h1]
            simp only [Category.assoc]
      _ = (x ≫ (ρ_ A).inv ≫ (A ◁ η[A] ≫ μ[A])) ≫ Δ[A] := by
            rw [← FrobeniusMonObj.right_def, FrobeniusMonObj.right_eq_mul_comp_comul]
            have h2 : η[A] ≫ (λ_ A).inv ≫ x ▷ A = x ≫ (ρ_ A).inv ≫ A ◁ η[A] := by
              calc
                η[A] ≫ (λ_ A).inv ≫ x ▷ A
                  = (λ_ (𝟙_ C)).inv ≫ ((𝟙_ C) ◁ η[A] ≫ x ▷ A) := by
                      rw [leftUnitor_inv_naturality_assoc]
                _ = ((ρ_ (𝟙_ C)).inv ≫ x ▷ (𝟙_ C)) ≫ A ◁ η[A] := by
                      rw [whisker_exchange, unitors_inv_equal, Category.assoc]
                _ = x ≫ (ρ_ A).inv ≫ A ◁ η[A] := by
                      rw [← rightUnitor_inv_naturality, Category.assoc]
            rw [h2]
            simp only [Category.assoc]
      _ = x ≫ Δ[A] := by
            rw [MonObj.mul_one, Iso.inv_hom_id, Category.comp_id]
  rw [circleTrace_of_isSymmetricFrobeniusMonObj, reassoc_of% hx, handleOp_def, Category.assoc]

/-- The local circle trace of `leftMulHom A x` evaluates `x` against the incoming punctured torus
`inPuncturedSurface A 1`. -/
theorem circleTrace_leftMulHom_eq_inPuncturedSurface (A : C) [MonObj A] [ComonObj A]
    [IsSymmetricFrobeniusMonObj A] (x : 𝟙_ C ⟶ A) :
    ExactPairing.circleTrace (exactPairingOfIsFrobeniusMonObj A) (leftMulHom A x) =
      x ≫ inPuncturedSurface A 1 := by
  rw [circleTrace_leftMulHom, inPuncturedSurface_one]

/-- **Dimensional Reduction of Handle Powers.** For a symmetric (hence in particular any
commutative) Frobenius monoid object $A$ in a braided monoidal category and every genus `g : ℕ`, the
local circle trace of `handlePow A g` equals the genus-`(g + 1)` closed-surface partition function
`closedSurfaceInvariant A (g + 1)`. -/
@[simp, grind =]
theorem circleTrace_handlePow (A : C) [MonObj A] [ComonObj A]
    [IsSymmetricFrobeniusMonObj A] (g : ℕ) :
    ExactPairing.circleTrace (exactPairingOfIsFrobeniusMonObj A) (handlePow A g) =
      closedSurfaceInvariant A (g + 1) := by
  rw [circleTrace_of_isSymmetricFrobeniusMonObj, ← mul_handlePow_eq_whiskerRight_assoc,
    ← reassoc_of% handleOp_def A, ← reassoc_of% handlePow_succ' A g, ← closedSurfaceInvariant_def]

/-- For a symmetric (hence in particular any commutative) Frobenius monoid object $A$ in a braided
monoidal category, the local circle dimension of `exactPairingOfIsFrobeniusMonObj A` equals the
torus partition function `closedSurfaceInvariant A 1`. -/
@[simp, grind =]
theorem circleDim_of_isSymmetricFrobeniusMonObj (A : C) [MonObj A] [ComonObj A]
    [IsSymmetricFrobeniusMonObj A] :
    ExactPairing.circleDim (exactPairingOfIsFrobeniusMonObj A) = closedSurfaceInvariant A 1 := by
  rw [ExactPairing.circleDim_def, ← handlePow_zero A, circleTrace_handlePow]

end DimensionalReduction

/-! ### Nontrivial circle-dimension witness in the non-rigid category `ModuleCat ℚ` -/

section Witnesses

open scoped TensorProduct

attribute [local instance] ModuleCat.monObjOfAlgebra ModuleCat.comonObjOfCoalgebra
attribute [local instance] isFrobeniusMonObj_ratProd

/-- Concrete witness in `ModuleCat ℚ`: the rank-`2` commutative Frobenius monoid object `ℚ × ℚ` has
local circle dimension sending `1 : ℚ` to `2 : ℚ`, even though the ambient symmetric monoidal
category `ModuleCat ℚ` is not globally rigid (`not_nonempty_rigidCategory_moduleCat_rat`). -/
theorem circleDim_ratProd_apply_one :
    (ExactPairing.circleDim
      (exactPairingOfIsFrobeniusMonObj (ModuleCat.of ℚ (ℚ × ℚ)))).hom (1 : ℚ) = (2 : ℚ) := by
  let _ : IsCommFrobeniusMonObj (ModuleCat.of ℚ (ℚ × ℚ)) := isCommFrobeniusMonObj_ratProd
  let _ : IsSpecialFrobeniusMonObj (ModuleCat.of ℚ (ℚ × ℚ)) := isSpecialFrobeniusMonObj_ratProd
  rw [circleDim_of_isSymmetricFrobeniusMonObj, closedSurfaceInvariant_of_isSpecialFrobeniusMonObj,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.monObjOfAlgebra_one_hom,
    comonObjOfCoalgebra_counit_hom]
  change Coalgebra.counit (R := ℚ) ((Algebra.linearMap ℚ (ℚ × ℚ)) (1 : ℚ)) = (2 : ℚ)
  rw [Algebra.linearMap_apply, map_one, Prod.counit_apply]
  norm_num

/-- Non-rigidity witness: the symmetric monoidal category `ModuleCat ℚ` does not admit a global
`RigidCategory` structure because infinite-dimensional `ℚ`-vector spaces such as `ℕ →₀ ℚ` have no
categorical right duals. -/
theorem not_nonempty_rigidCategory_moduleCat_rat :
    ¬ Nonempty (RigidCategory (ModuleCat.{0} ℚ)) := by
  rintro ⟨hRigid⟩
  let _ : RigidCategory (ModuleCat.{0} ℚ) := hRigid
  have hfin : FiniteDimensional ℚ (ℕ →₀ ℚ) :=
    (ModuleCat.finite_projective_of_hasRightDual (ModuleCat.of ℚ (ℕ →₀ ℚ))).1
  let _ : Fintype ℕ :=
    FiniteDimensional.fintypeBasisIndex (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

end Witnesses

end PaperLib.CategoryTheory

end
