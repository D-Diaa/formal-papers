/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.CategoryTheory.GradedObject.Total
import PaperLib.CategoryTheory.Monoidal.GradedObject.SingleMonoidal

/-!
# Monoidal Evaluation and Contravariant Change-of-Grading Functors

Building on the Day convolution monoidal structure on `CategoryTheory.GradedObject I C`, this
module establishes the monoidal functoriality of degree-zero evaluation and contravariant
reindexing on `GradedObject I C`:

1. **Lax and zero-sum-free strong monoidal degree-zero evaluation**: we equip
   `eval (0 : I) : GradedObject I C ⥤ C` with lax monoidal (`evalZeroLaxMonoidal`) and lax
   braided (`evalZeroLaxBraided`) structures extracting degree-zero monoid and commutative monoid
   objects, promote it to strong and braided monoidal (`evalZeroMonoidalOfAddEqZero`,
   `evalZeroBraidedOfAddEqZero`, `evalZeroNatMonoidal`, `evalZeroNatBraided`) when
   `i + j = 0 → i = 0 ∧ j = 0`, and establish both positive (`ℕ`-graded) and negative (`ℤ`-graded)
   `[Nontrivial]` witnesses on `ModuleCat.{u} R` (`isIso_evalZero_μ_nat_moduleCat`,
   `not_isIso_evalZero_μ_int_moduleCat`).
2. **Lax and strong monoidal contravariant reindexing**: we equip `comap C φ` along any additive
   monoid homomorphism `φ` with lax monoidal (`comapLaxMonoidal`) and lax braided
   (`comapLaxBraided`) structures, upgrade `comap C e` along an additive equivalence `e : I ≃+ J`
   to strong (`comapAddEquivMonoidal`) and braided (`comapAddEquivBraided`) monoidal structures,
   and prove that `comapEquiv C e.toEquiv` is a monoidal equivalence (`comapAddEquivIsMonoidal`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedObject.evalZeroLaxMonoidal`,
  `PaperLib.CategoryTheory.GradedObject.evalZeroLaxBraided`: scoped lax monoidal and lax braided
  structures on `eval (0 : I) : GradedObject I C ⥤ C`.
* `PaperLib.CategoryTheory.GradedObject.evalZeroTensorInvOfAddEqZero`,
  `PaperLib.CategoryTheory.GradedObject.evalZeroTensorIsoOfAddEqZero`,
  `PaperLib.CategoryTheory.GradedObject.evalZeroMonoidalOfAddEqZero`,
  `PaperLib.CategoryTheory.GradedObject.evalZeroBraidedOfAddEqZero`,
  `PaperLib.CategoryTheory.GradedObject.evalZeroNatMonoidal`,
  `PaperLib.CategoryTheory.GradedObject.evalZeroNatBraided`: explicit inverse tensorator and
  strong/braided monoidal structures on `eval (0 : I)` when `I` has no nontrivial zero sums.
* `PaperLib.CategoryTheory.GradedObject.comapLaxMonoidal`,
  `PaperLib.CategoryTheory.GradedObject.comapLaxBraided`: scoped lax monoidal and lax braided
  structures on contravariant reindexing `comap C φ`.
* `PaperLib.CategoryTheory.GradedObject.comapAddEquivTensorInv`,
  `PaperLib.CategoryTheory.GradedObject.comapAddEquivMonoidal`,
  `PaperLib.CategoryTheory.GradedObject.comapAddEquivBraided`,
  `PaperLib.CategoryTheory.GradedObject.comapEquivFunctorMonoidal`,
  `PaperLib.CategoryTheory.GradedObject.comapEquivInverseMonoidal`,
  `PaperLib.CategoryTheory.GradedObject.comapAddEquivIsMonoidal`: explicit inverse tensorator,
  strong/braided monoidal reindexing, and monoidal equivalence along an additive equivalence.

## Main results

* `PaperLib.CategoryTheory.GradedObject.evalZero_mapMon_obj_one`,
  `PaperLib.CategoryTheory.GradedObject.evalZero_mapMon_obj_mul`,
  `PaperLib.CategoryTheory.GradedObject.evalZero_mapCommMon_obj_toMon`: identification of
  degree-zero monoid and commutative monoid objects extracted by `eval (0 : I)`.
* `PaperLib.CategoryTheory.GradedObject.isIso_evalZero_μ_of_add_eq_zero`,
  `PaperLib.CategoryTheory.GradedObject.not_isIso_evalZero_μ_single_of_add_eq_zero`,
  `PaperLib.CategoryTheory.GradedObject.isIso_evalZero_μ_nat_moduleCat`,
  `PaperLib.CategoryTheory.GradedObject.exists_not_isZero_and_isIso_evalZero_μ_nat_moduleCat`,
  `PaperLib.CategoryTheory.GradedObject.not_isIso_evalZero_μ_int_moduleCat`: zero-sum-free
  strong monoidality criterion and sharp positive/negative `ModuleCat` realizations.
* `PaperLib.CategoryTheory.GradedObject.isIso_comap_ε`,
  `PaperLib.CategoryTheory.GradedObject.isIso_comap_μ`,
  `PaperLib.CategoryTheory.GradedObject.comapAddEquiv_δ`: invertibility of the lax unit and
  tensorator of `comap C e` along an additive equivalence.

## References

* B. Day, *On closed categories of functors*, Reports of the Midwest Category Seminar IV,
  Lecture Notes in Mathematics 137, Springer, 1970, doi:10.1007/BFb0060438.
* G. B. Im and G. M. Kelly, *A universal property of the convolution monoidal structure*,
  Journal of Pure and Applied Algebra 43 (1986), 75–88, doi:10.1016/0022-4049(86)90005-8.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*,
  CRM Monograph Series 29, AMS, 2010, doi:10.1090/crmm/029.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*,
  London Mathematical Society Lecture Note Series 64, Cambridge University Press, 1982.
* S. Mac Lane, *Categories for the Working Mathematician*,
  Graduate Texts in Mathematics 5, Springer, 1971, doi:10.1007/978-1-4612-9839-7.
-/

public section

noncomputable section

open CategoryTheory Category Limits MonoidalCategory MonObj GradedObject

namespace PaperLib.CategoryTheory.GradedObject

/-! ### 1. Lax and zero-sum-free strong monoidal degree-zero evaluation -/

section EvalZeroMonoidal

variable {I : Type*} [AddMonoid I] [DecidableEq I] {C : Type*} [Category* C] [MonoidalCategory C]
  [HasInitial C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- Degree-zero evaluation `eval (0 : I) : GradedObject I C ⥤ C` is lax monoidal via the `(0, 0)`
convolution summand inclusion. -/
@[expose, instance_reducible, scoped instance]
def evalZeroLaxMonoidal : (eval (0 : I) : GradedObject I C ⥤ C).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    Monoidal.tensorUnit₀.inv
    (fun X Y ↦ Monoidal.ιTensorObj X Y 0 0 0 (zero_add 0))
    (fun {X Y X' Y'} f g ↦ (Monoidal.ι_tensorHom f g 0 0 0 (zero_add 0)).symm)
    (fun X Y Z ↦ by
      dsimp only [eval_obj, eval_map]
      rw [tensorHom_id, id_tensorHom]
      have h := Monoidal.ιTensorObj₃'_associator_hom X Y Z 0 0 0 0 (by simp)
      rw [Monoidal.ιTensorObj₃'_eq X Y Z 0 0 0 0 (by simp) 0 (zero_add 0),
        Monoidal.ιTensorObj₃_eq X Y Z 0 0 0 0 (by simp) 0 (zero_add 0), assoc] at h
      exact h)
    (fun X ↦ by
      have h : Monoidal.tensorUnit₀.inv ▷ X 0 ≫
          Monoidal.ιTensorObj (𝟙_ (GradedObject I C)) X 0 0 0 (zero_add 0) =
          (λ_ (X 0)).hom ≫ (λ_ X).inv 0 :=
        (Iso.inv_comp_eq _).1 (Monoidal.leftUnitor_inv_apply X 0).symm
      dsimp only [eval_obj, eval_map]
      rw [tensorHom_id, reassoc_of% h, Iso.inv_hom_id_eval, comp_id])
    (fun X ↦ by
      have h : X 0 ◁ Monoidal.tensorUnit₀.inv ≫
          Monoidal.ιTensorObj X (𝟙_ (GradedObject I C)) 0 0 0 (add_zero 0) =
          (ρ_ (X 0)).hom ≫ (ρ_ X).inv 0 :=
        (Iso.inv_comp_eq _).1 (Monoidal.rightUnitor_inv_apply X 0).symm
      dsimp only [eval_obj, eval_map]
      rw [id_tensorHom, reassoc_of% h, Iso.inv_hom_id_eval, comp_id])

/-- The lax monoidal unit of `eval (0 : I)` is `Monoidal.tensorUnit₀.inv`. -/
@[scoped simp]
lemma evalZero_eps :
    Functor.LaxMonoidal.ε (eval (0 : I) : GradedObject I C ⥤ C) = Monoidal.tensorUnit₀.inv :=
  rfl

/-- The lax monoidal multiplication of `eval (0 : I)` is the `(0, 0)` convolution inclusion. -/
@[scoped simp]
lemma evalZero_mu (X Y : GradedObject I C) :
    Functor.LaxMonoidal.μ (eval (0 : I) : GradedObject I C ⥤ C) X Y =
      Monoidal.ιTensorObj X Y 0 0 0 (zero_add 0) :=
  rfl

/-- The lax monoidal unit of `eval (0 : I)` is always an isomorphism. -/
scoped instance isIso_evalZero_eps :
    IsIso (Functor.LaxMonoidal.ε (eval (0 : I) : GradedObject I C ⥤ C)) := by
  rw [evalZero_eps]
  infer_instance

/-- On a graded monoid object `A`, the degree-zero monoid object `((eval (0 : I)).mapMon.obj A)`
has underlying object `A.X 0` and unit `A.one`. -/
@[scoped simp]
theorem evalZero_mapMon_obj_one (A : Mon (GradedObject I C)) :
    η[((eval (0 : I)).mapMon.obj A).X] = A.one := by
  change Functor.LaxMonoidal.ε (eval (0 : I)) ≫ η[A.X] 0 = A.one
  rw [evalZero_eps, A.one_eq]

/-- On a graded monoid object `A`, the multiplication of `((eval (0 : I)).mapMon.obj A)` is the
degree-`(0, 0)` homogeneous multiplication `A.mul 0 0` transported along `0 + 0 = 0`. -/
theorem evalZero_mapMon_obj_mul (A : Mon (GradedObject I C)) :
    μ[((eval (0 : I)).mapMon.obj A).X] = A.mul 0 0 ≫ eqToHom (congrArg A.X (zero_add 0)) := by
  change Functor.LaxMonoidal.μ (eval (0 : I)) A.X A.X ≫ μ[A.X] 0 = _
  rw [evalZero_mu, A.ιTensorObj_mul (zero_add 0)]

/-- When `I` has no nontrivial zero sums (`∀ i j, i + j = 0 → i = 0 ∧ j = 0`), this morphism is
the explicit inverse `(X ⊗ Y) 0 ⟶ X 0 ⊗ Y 0` to `μ (eval (0 : I)) X Y`. -/
@[expose]
def evalZeroTensorInvOfAddEqZero (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0)
    (X Y : GradedObject I C) : (X ⊗ Y) 0 ⟶ X 0 ⊗ Y 0 :=
  Monoidal.tensorObjDesc fun i j hij ↦
    eqToHom (congrArg X (hI i j hij).1) ⊗ₘ eqToHom (congrArg Y (hI i j hij).2)

/-- Action of `evalZeroTensorInvOfAddEqZero` on any homogeneous `(i, j)` summand with
`i + j = 0`. -/
@[reassoc (attr := simp)]
lemma iotaTensorObj_evalZeroTensorInvOfAddEqZero (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0)
    (X Y : GradedObject I C) (i j : I) (hij : i + j = 0) :
    Monoidal.ιTensorObj X Y i j 0 hij ≫ evalZeroTensorInvOfAddEqZero hI X Y =
      eqToHom (congrArg X (hI i j hij).1) ⊗ₘ eqToHom (congrArg Y (hI i j hij).2) :=
  Monoidal.ι_tensorObjDesc _ i j hij

/-- Right inverse identity: composing the lax tensorator of `eval (0 : I)` with
`evalZeroTensorInvOfAddEqZero` gives the identity when `I` has no nontrivial zero sums. -/
@[reassoc]
lemma evalZero_mu_evalZeroTensorInvOfAddEqZero (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0)
    (X Y : GradedObject I C) :
    Functor.LaxMonoidal.μ (eval (0 : I)) X Y ≫ evalZeroTensorInvOfAddEqZero hI X Y = 𝟙 _ := by
  simp

/-- Composing `evalZeroTensorInvOfAddEqZero` with the `(0, 0)` convolution inclusion gives the
identity. -/
@[reassoc (attr := simp)]
lemma evalZeroTensorInvOfAddEqZero_iotaTensorObj (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0)
    (X Y : GradedObject I C) :
    evalZeroTensorInvOfAddEqZero hI X Y ≫ Monoidal.ιTensorObj X Y 0 0 0 (zero_add 0) = 𝟙 _ := by
  refine Monoidal.tensorObj_ext _ _ fun i j hij ↦ ?_
  obtain ⟨rfl, rfl⟩ := hI i j hij
  have h0 : hij = zero_add (0 : I) := Subsingleton.elim _ _
  subst h0
  rw [iotaTensorObj_evalZeroTensorInvOfAddEqZero_assoc, eqToHom_refl, eqToHom_refl,
    MonoidalCategory.id_tensorHom_id, id_comp]
  exact (comp_id _).symm

/-- Left inverse identity: composing `evalZeroTensorInvOfAddEqZero` with the lax tensorator of
`eval (0 : I)` gives the identity when `I` has no nontrivial zero sums. -/
@[reassoc]
lemma evalZeroTensorInvOfAddEqZero_evalZero_mu (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0)
    (X Y : GradedObject I C) :
    evalZeroTensorInvOfAddEqZero hI X Y ≫ Functor.LaxMonoidal.μ (eval (0 : I)) X Y = 𝟙 _ :=
  evalZeroTensorInvOfAddEqZero_iotaTensorObj hI X Y

/-- Tensorator isomorphism `X 0 ⊗ Y 0 ≅ (X ⊗ Y) 0` when `I` has no nontrivial zero sums. -/
@[expose, simps]
def evalZeroTensorIsoOfAddEqZero (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0)
    (X Y : GradedObject I C) : X 0 ⊗ Y 0 ≅ (X ⊗ Y) 0 where
  hom := Functor.LaxMonoidal.μ (eval (0 : I)) X Y
  inv := evalZeroTensorInvOfAddEqZero hI X Y
  hom_inv_id := evalZero_mu_evalZeroTensorInvOfAddEqZero hI X Y
  inv_hom_id := evalZeroTensorInvOfAddEqZero_evalZero_mu hI X Y

/-- When `i + j = 0 → i = 0 ∧ j = 0`, the lax monoidal multiplication of `eval (0 : I)` is an
isomorphism on all graded objects `X` and `Y`. -/
theorem isIso_evalZero_mu_of_add_eq_zero (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0)
    (X Y : GradedObject I C) : IsIso (Functor.LaxMonoidal.μ (eval (0 : I)) X Y) :=
  (evalZeroTensorIsoOfAddEqZero hI X Y).isIso_hom

/-- When `I` has no nontrivial zero sums (`∀ i j, i + j = 0 → i = 0 ∧ j = 0`), degree-zero
evaluation `eval (0 : I) : GradedObject I C ⥤ C` upgrades to a strong monoidal functor. -/
@[expose, instance_reducible]
def evalZeroMonoidalOfAddEqZero (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0) :
    (eval (0 : I) : GradedObject I C ⥤ C).Monoidal :=
  have : ∀ X Y : GradedObject I C, IsIso (Functor.LaxMonoidal.μ (eval (0 : I)) X Y) :=
    isIso_evalZero_mu_of_add_eq_zero hI
  Functor.Monoidal.ofLaxMonoidal (eval (0 : I))

/-- In a monoidal category `C` with a zero object and non-zero tensor unit, any nontrivial zero
sum `i + j = 0` (`i ≠ 0`) obstructs invertibility of `μ (eval (0 : I))` on `(single i).obj (𝟙_ C)`
and `(single j).obj (𝟙_ C)`. -/
theorem not_isIso_evalZero_mu_single_of_add_eq_zero [HasZeroObject C] {i j : I} (hi : i ≠ 0)
    (hij : i + j = 0) (hunit : ¬ IsZero (𝟙_ C)) :
    ¬ IsIso (Functor.LaxMonoidal.μ (eval (0 : I))
      ((single i).obj (𝟙_ C)) ((single j).obj (𝟙_ C))) := by
  open ZeroObject in
  intro hμ
  let X : GradedObject I C := (single i).obj (𝟙_ C)
  let Y : GradedObject I C := (single j).obj (𝟙_ C)
  have hX0 : IsInitial (X 0) := isInitialSingleObjApply i (𝟙_ C) 0 hi.symm
  have hXY0 : IsInitial (X 0 ⊗ Y 0) :=
    hX0.isInitialObj ((curriedTensor C).flip.obj (Y 0))
  have hZeroSrc : IsZero (X 0 ⊗ Y 0) :=
    (isZero_zero C).of_iso ((isZero_zero C).isoIsInitial hXY0).symm
  have hZeroMid : IsZero ((X ⊗ Y) 0) :=
    (Iso.isZero_iff (asIso (Functor.LaxMonoidal.μ (eval (0 : I)) X Y))).mp hZeroSrc
  let eUnit : (X ⊗ Y) 0 ≅ 𝟙_ C :=
    (eval (0 : I)).mapIso (singleTensorSingleIso i j (𝟙_ C) (𝟙_ C)) ≪≫
      singleObjApplyIsoOfEq (i + j) (𝟙_ C ⊗ 𝟙_ C) 0 hij.symm ≪≫ λ_ (𝟙_ C)
  exact hunit ((Iso.isZero_iff eUnit).mp hZeroMid)

end EvalZeroMonoidal

section EvalZeroBraidedAndNat

variable {C : Type*} [Category* C] [MonoidalCategory C] [HasInitial C]

section Braided

variable {I : Type*} [AddCommMonoid I] [DecidableEq I] [BraidedCategory C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- When `I` is commutative and `C` is braided, `eval (0 : I) : GradedObject I C ⥤ C` is lax
braided. -/
scoped instance evalZeroLaxBraided : (eval (0 : I) : GradedObject I C ⥤ C).LaxBraided where
  braided X Y := ιTensorObj_braiding_hom X Y 0 0 0 (zero_add 0)

/-- On a graded commutative monoid object `A`, the degree-zero commutative monoid object
`((eval (0 : I)).mapCommMon.obj A)` has underlying monoid object
`((eval (0 : I)).mapMon.obj A.toMon)`. -/
@[scoped simp]
theorem evalZero_mapCommMon_obj_toMon (A : CommMon (GradedObject I C)) :
    ((eval (0 : I)).mapCommMon.obj A).toMon = (eval (0 : I)).mapMon.obj A.toMon :=
  rfl

/-- When `I` is a commutative additive monoid without nontrivial zero sums and `C` is braided,
`eval (0 : I) : GradedObject I C ⥤ C` is a braided strong monoidal functor. -/
@[expose, instance_reducible]
def evalZeroBraidedOfAddEqZero (hI : ∀ i j : I, i + j = 0 → i = 0 ∧ j = 0) :
    (eval (0 : I) : GradedObject I C ⥤ C).Braided :=
  let _ := evalZeroMonoidalOfAddEqZero (C := C) hI
  { braided := Functor.LaxBraided.braided }

end Braided

section Nat

variable
  [∀ (X₁ X₂ : GradedObject ℕ C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℕ C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℕ C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℕ C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- Degree-zero evaluation `eval (0 : ℕ) : GradedObject ℕ C ⥤ C` on `ℕ`-graded objects is strong
monoidal. -/
scoped instance evalZeroNatMonoidal : (eval (0 : ℕ) : GradedObject ℕ C ⥤ C).Monoidal :=
  evalZeroMonoidalOfAddEqZero fun _ _ ↦ Nat.add_eq_zero_iff.mp

/-- Degree-zero evaluation `eval (0 : ℕ) : GradedObject ℕ C ⥤ C` on `ℕ`-graded objects in a
braided monoidal category `C` is a braided strong monoidal functor. -/
scoped instance evalZeroNatBraided [BraidedCategory C] :
    (eval (0 : ℕ) : GradedObject ℕ C ⥤ C).Braided where
  braided := Functor.LaxBraided.braided

end Nat

end EvalZeroBraidedAndNat

section EvalZeroCounterexample

universe u

private lemma not_isZero_tensorUnit_moduleCat {R : Type u} [CommRing R] [Nontrivial R] :
    ¬ IsZero (𝟙_ (ModuleCat.{u} R)) := by
  intro hZero
  have hid : (𝟙 (𝟙_ (ModuleCat.{u} R)) : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R)) = 0 :=
    hZero.eq_of_src _ _
  exact one_ne_zero (congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ f.hom 1) hid)

/-- Positive realization: over any commutative ring `R`, the lax monoidal multiplication of
`eval (0 : ℕ) : GradedObject ℕ (ModuleCat.{u} R) ⥤ ModuleCat.{u} R` is an isomorphism on all
`ℕ`-graded `R`-modules `X` and `Y`. -/
theorem isIso_evalZero_mu_nat_moduleCat {R : Type u} [CommRing R]
    (X Y : GradedObject ℕ (ModuleCat.{u} R)) :
    IsIso (Functor.LaxMonoidal.μ
      (eval (0 : ℕ) : GradedObject ℕ (ModuleCat.{u} R) ⥤ ModuleCat.{u} R) X Y) :=
  inferInstance

/-- Active nontrivial positive witness: over any nontrivial commutative ring `R`, there exist
`ℕ`-graded `R`-modules `X, Y` with non-zero degree-zero tensor product `(X ⊗ Y) 0` on which
`μ (eval (0 : ℕ)) X Y` is an isomorphism. -/
theorem exists_not_isZero_and_isIso_evalZero_mu_nat_moduleCat {R : Type u} [CommRing R]
    [Nontrivial R] :
    ∃ X Y : GradedObject ℕ (ModuleCat.{u} R),
      ¬ IsZero ((X ⊗ Y) 0) ∧
        IsIso (Functor.LaxMonoidal.μ
          (eval (0 : ℕ) : GradedObject ℕ (ModuleCat.{u} R) ⥤ ModuleCat.{u} R) X Y) := by
  refine ⟨(single (0 : ℕ)).obj (ModuleCat.of R R), (single (0 : ℕ)).obj (ModuleCat.of R R),
    fun hZero ↦ ?_, inferInstance⟩
  let eUnit : (((single (0 : ℕ)).obj (ModuleCat.of R R) ⊗
      (single (0 : ℕ)).obj (ModuleCat.of R R)) 0) ≅ 𝟙_ (ModuleCat.{u} R) :=
    (eval (0 : ℕ)).mapIso
      (singleTensorSingleIso (0 : ℕ) 0 (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R))) ≪≫
      singleObjApplyIso (0 : ℕ) (𝟙_ (ModuleCat.{u} R) ⊗ 𝟙_ (ModuleCat.{u} R)) ≪≫
      λ_ (𝟙_ (ModuleCat.{u} R))
  exact not_isZero_tensorUnit_moduleCat ((Iso.isZero_iff eUnit).mp hZero)

/-- Negative nontrivial witness: over any nontrivial commutative ring `R`, the lax monoidal
multiplication of `eval (0 : ℤ) : GradedObject ℤ (ModuleCat.{u} R) ⥤ ModuleCat.{u} R` is not an
isomorphism on `X = (single 1).obj R` and `Y = (single (-1)).obj R`. -/
theorem not_isIso_evalZero_mu_int_moduleCat {R : Type u} [CommRing R] [Nontrivial R] :
    ¬ IsIso (Functor.LaxMonoidal.μ
      (eval (0 : ℤ) : GradedObject ℤ (ModuleCat.{u} R) ⥤ ModuleCat.{u} R)
      ((single (1 : ℤ)).obj (ModuleCat.of R R))
      ((single (-1 : ℤ)).obj (ModuleCat.of R R))) :=
  not_isIso_evalZero_mu_single_of_add_eq_zero (C := ModuleCat.{u} R)
    (i := (1 : ℤ)) (j := (-1 : ℤ)) (by decide) (by decide) not_isZero_tensorUnit_moduleCat

end EvalZeroCounterexample

/-! ### 2. Lax and strong monoidal contravariant reindexing along additive homomorphisms -/

section ComapHelpers

variable {J : Type*} [AddMonoid J] [DecidableEq J] {C : Type*} [Category* C] [MonoidalCategory C]
  [HasInitial C]

private lemma eqToHom_whiskerRight_ιTensorObj
    [∀ (X₁ X₂ : GradedObject J C), HasTensor X₁ X₂]
    [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject J C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    {j₀ j : J} (h0 : j₀ = 0) (X : GradedObject J C) (hj : j₀ + j = j) :
    (eqToHom (congrArg (𝟙_ (GradedObject J C)) h0.symm) ▷ X j) ≫
      Monoidal.ιTensorObj (𝟙_ (GradedObject J C)) X j₀ j j hj =
      Monoidal.ιTensorObj (𝟙_ (GradedObject J C)) X 0 j j (zero_add j) := by
  subst h0
  simp

private lemma whiskerLeft_eqToHom_ιTensorObj
    [∀ (X₁ X₂ : GradedObject J C), HasTensor X₁ X₂]
    [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject J C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    {j₀ j : J} (h0 : j₀ = 0) (X : GradedObject J C) (hj : j + j₀ = j) :
    (X j ◁ eqToHom (congrArg (𝟙_ (GradedObject J C)) h0.symm)) ≫
      Monoidal.ιTensorObj X (𝟙_ (GradedObject J C)) j j₀ j hj =
      Monoidal.ιTensorObj X (𝟙_ (GradedObject J C)) j 0 j (add_zero j) := by
  subst h0
  simp

omit [DecidableEq J] [HasInitial C] in
private lemma eqToHom_tensorHom_ιTensorObj {X Y : GradedObject J C} [HasTensor X Y]
    {a a' b b' n : J} (ha : a' = a) (hb : b' = b) (hab : a + b = n) :
    (eqToHom (congrArg X ha.symm) ⊗ₘ eqToHom (congrArg Y hb.symm)) ≫
      Monoidal.ιTensorObj X Y a' b' n (by rw [ha, hb, hab]) =
      Monoidal.ιTensorObj X Y a b n hab := by
  subst ha
  subst hb
  simp

end ComapHelpers

section ComapLaxMonoidal

variable {I J F : Type*} [AddMonoid I] [AddMonoid J] [DecidableEq I] [DecidableEq J]
  [FunLike F I J] [AddMonoidHomClass F I J]
  {C : Type*} [Category* C] [MonoidalCategory C] [HasInitial C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ : GradedObject J C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject J C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

private def comapLaxUnit (φ : F) :
    𝟙_ (GradedObject I C) ⟶ (comap C φ).obj (𝟙_ (GradedObject J C)) :=
  Monoidal.oneOfDegreeZero ((comap C φ).obj (𝟙_ (GradedObject J C)))
    (Monoidal.tensorUnit₀.inv ≫ eqToHom (congrArg (𝟙_ (GradedObject J C)) (map_zero φ).symm))

private def comapLaxMul (φ : F) (X Y : GradedObject J C) :
    (comap C φ).obj X ⊗ (comap C φ).obj Y ⟶ (comap C φ).obj (X ⊗ Y) :=
  fun n ↦ Monoidal.tensorObjDesc fun a b hab ↦
    Monoidal.ιTensorObj X Y (φ a) (φ b) (φ n) (by rw [← map_add, hab])

private lemma comapLaxMul_naturality (φ : F) {X Y X' Y' : GradedObject J C}
    (f : X ⟶ Y) (g : X' ⟶ Y') :
    ((comap C φ).map f ⊗ₘ (comap C φ).map g) ≫ comapLaxMul (C := C) φ Y Y' =
      comapLaxMul (C := C) φ X X' ≫ (comap C φ).map (f ⊗ₘ g) := by
  ext n
  refine Monoidal.tensorObj_ext _ _ fun a b hab ↦ ?_
  change Monoidal.ιTensorObj ((comap C φ).obj X) ((comap C φ).obj X') a b n hab ≫
    (Monoidal.tensorHom ((comap C φ).map f) ((comap C φ).map g) n ≫ comapLaxMul (C := C) φ Y Y' n) =
    Monoidal.ιTensorObj ((comap C φ).obj X) ((comap C φ).obj X') a b n hab ≫
      (comapLaxMul (C := C) φ X X' n ≫ Monoidal.tensorHom f g (φ n))
  rw [Monoidal.ι_tensorHom_assoc, comapLaxMul, comapLaxMul, Monoidal.ι_tensorObjDesc,
    Monoidal.ι_tensorObjDesc_assoc, Monoidal.ι_tensorHom]
  rfl

private lemma comapLaxMul_associativity (φ : F) (X Y Z : GradedObject J C) :
    (comapLaxMul (C := C) φ X Y ⊗ₘ 𝟙 ((comap C φ).obj Z)) ≫
      comapLaxMul (C := C) φ (X ⊗ Y) Z ≫ (comap C φ).map (α_ X Y Z).hom =
      (α_ ((comap C φ).obj X) ((comap C φ).obj Y) ((comap C φ).obj Z)).hom ≫
        (𝟙 ((comap C φ).obj X) ⊗ₘ comapLaxMul (C := C) φ Y Z) ≫
          comapLaxMul (C := C) φ X (Y ⊗ Z) := by
  ext n
  refine Monoidal.tensorObj₃'_ext _ _ fun a b c habc ↦ ?_
  change Monoidal.ιTensorObj₃' ((comap C φ).obj X) ((comap C φ).obj Y) ((comap C φ).obj Z)
      a b c n habc ≫
    (Monoidal.tensorHom (comapLaxMul (C := C) φ X Y) (𝟙 ((comap C φ).obj Z)) n ≫
      comapLaxMul (C := C) φ (X ⊗ Y) Z n ≫ (Monoidal.associator X Y Z).hom (φ n)) =
    Monoidal.ιTensorObj₃' ((comap C φ).obj X) ((comap C φ).obj Y) ((comap C φ).obj Z)
      a b c n habc ≫
    ((Monoidal.associator _ _ _).hom n ≫
      Monoidal.tensorHom (𝟙 ((comap C φ).obj X)) (comapLaxMul (C := C) φ Y Z) n ≫
        comapLaxMul (C := C) φ X (Y ⊗ Z) n)
  have key := Monoidal.ιTensorObj₃'_associator_hom X Y Z (φ a) (φ b) (φ c) (φ n)
    (by rw [← map_add, ← map_add, habc])
  rw [Monoidal.ιTensorObj₃'_eq X Y Z (φ a) (φ b) (φ c) (φ n) _ (φ (a + b)) (map_add φ a b).symm,
    Monoidal.ιTensorObj₃_eq X Y Z (φ a) (φ b) (φ c) (φ n) _ (φ (b + c)) (map_add φ b c).symm,
    assoc] at key
  conv_lhs =>
    rw [Monoidal.ιTensorObj₃'_eq _ _ _ a b c n habc (a + b) rfl, assoc,
      Monoidal.ι_tensorHom_assoc, categoryOfGradedObjects_id, tensorHom_id,
      ← comp_whiskerRight_assoc, comapLaxMul, comapLaxMul, Monoidal.ι_tensorObjDesc,
      Monoidal.ι_tensorObjDesc_assoc]
  conv_rhs =>
    rw [Monoidal.ιTensorObj₃'_associator_hom_assoc,
      Monoidal.ιTensorObj₃_eq _ _ _ a b c n habc (b + c) rfl, assoc,
      Monoidal.ι_tensorHom_assoc, categoryOfGradedObjects_id, id_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, comapLaxMul, comapLaxMul,
      Monoidal.ι_tensorObjDesc, Monoidal.ι_tensorObjDesc]
  exact key

private lemma comapLax_left_unitality (φ : F) (X : GradedObject J C) :
    (λ_ ((comap C φ).obj X)).hom =
      (comapLaxUnit (C := C) φ ⊗ₘ 𝟙 ((comap C φ).obj X)) ≫
        comapLaxMul (C := C) φ (𝟙_ (GradedObject J C)) X ≫ (comap C φ).map (λ_ X).hom := by
  rw [← cancel_epi (λ_ ((comap C φ).obj X)).inv, Iso.inv_hom_id]
  ext n
  change 𝟙 (X (φ n)) =
    (Monoidal.leftUnitor ((comap C φ).obj X)).inv n ≫
      Monoidal.tensorHom (comapLaxUnit (C := C) φ) (𝟙 ((comap C φ).obj X)) n ≫
        comapLaxMul (C := C) φ (𝟙_ (GradedObject J C)) X n ≫ (λ_ X).hom (φ n)
  rw [Monoidal.leftUnitor_inv_apply, assoc, assoc, Monoidal.ι_tensorHom_assoc,
    comapLaxMul, comapLaxUnit, Monoidal.ι_tensorObjDesc_assoc, Monoidal.oneOfDegreeZero_zero,
    categoryOfGradedObjects_id, tensorHom_id, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc]
  dsimp only [Pi.comap_obj]
  rw [reassoc_of% (eqToHom_whiskerRight_ιTensorObj (map_zero φ) X _)]
  have h : Monoidal.tensorUnit₀.inv ▷ X (φ n) ≫
      Monoidal.ιTensorObj (𝟙_ (GradedObject J C)) X 0 (φ n) (φ n) (zero_add (φ n)) =
      (λ_ (X (φ n))).hom ≫ (λ_ X).inv (φ n) :=
    (Iso.inv_comp_eq _).1 (Monoidal.leftUnitor_inv_apply X (φ n)).symm
  rw [reassoc_of% h, Iso.inv_hom_id_eval, comp_id, Iso.inv_hom_id]

private lemma comapLax_right_unitality (φ : F) (X : GradedObject J C) :
    (ρ_ ((comap C φ).obj X)).hom =
      (𝟙 ((comap C φ).obj X) ⊗ₘ comapLaxUnit (C := C) φ) ≫
        comapLaxMul (C := C) φ X (𝟙_ (GradedObject J C)) ≫ (comap C φ).map (ρ_ X).hom := by
  rw [← cancel_epi (ρ_ ((comap C φ).obj X)).inv, Iso.inv_hom_id]
  ext n
  change 𝟙 (X (φ n)) =
    (Monoidal.rightUnitor ((comap C φ).obj X)).inv n ≫
      Monoidal.tensorHom (𝟙 ((comap C φ).obj X)) (comapLaxUnit (C := C) φ) n ≫
        comapLaxMul (C := C) φ X (𝟙_ (GradedObject J C)) n ≫ (ρ_ X).hom (φ n)
  rw [Monoidal.rightUnitor_inv_apply, assoc, assoc, Monoidal.ι_tensorHom_assoc,
    comapLaxMul, comapLaxUnit, Monoidal.ι_tensorObjDesc_assoc, Monoidal.oneOfDegreeZero_zero,
    categoryOfGradedObjects_id, id_tensorHom, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_inv_hom_assoc]
  dsimp only [Pi.comap_obj]
  rw [reassoc_of% (whiskerLeft_eqToHom_ιTensorObj (map_zero φ) X _)]
  have h : X (φ n) ◁ Monoidal.tensorUnit₀.inv ≫
      Monoidal.ιTensorObj X (𝟙_ (GradedObject J C)) (φ n) 0 (φ n) (add_zero (φ n)) =
      (ρ_ (X (φ n))).hom ≫ (ρ_ X).inv (φ n) :=
    (Iso.inv_comp_eq _).1 (Monoidal.rightUnitor_inv_apply X (φ n)).symm
  rw [reassoc_of% h, Iso.inv_hom_id_eval, comp_id, Iso.inv_hom_id]

variable (C) in
/-- Contravariant reindexing `comap C φ : GradedObject J C ⥤ GradedObject I C` along any additive
monoid homomorphism `φ` is lax monoidal. -/
@[instance_reducible, scoped instance]
def comapLaxMonoidal (φ : F) : (comap C φ).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    (comapLaxUnit (C := C) φ)
    (comapLaxMul (C := C) φ)
    (comapLaxMul_naturality (C := C) φ)
    (comapLaxMul_associativity (C := C) φ)
    (comapLax_left_unitality (C := C) φ)
    (comapLax_right_unitality (C := C) φ)

/-- Degree-zero component of the lax monoidal unit of `comap C φ`. -/
@[scoped simp]
lemma comap_eps_zero (φ : F) :
    Functor.LaxMonoidal.ε (comap C φ) 0 =
      Monoidal.tensorUnit₀.hom ≫ Monoidal.tensorUnit₀.inv ≫
        eqToHom (congrArg (𝟙_ (GradedObject J C)) (map_zero φ).symm) := by
  change Monoidal.oneOfDegreeZero ((comap C φ).obj (𝟙_ (GradedObject J C))) _ 0 = _
  rw [Monoidal.oneOfDegreeZero_zero]

/-- Action of the lax monoidal tensorator of `comap C φ` on each homogeneous summand. -/
@[reassoc (attr := scoped simp)]
lemma iotaTensorObj_comap_mu (φ : F) (X Y : GradedObject J C) (a b n : I) (hab : a + b = n) :
    Monoidal.ιTensorObj ((comap C φ).obj X) ((comap C φ).obj Y) a b n hab ≫
      Functor.LaxMonoidal.μ (comap C φ) X Y n =
      Monoidal.ιTensorObj X Y (φ a) (φ b) (φ n) (by rw [← map_add, hab]) := by
  change Monoidal.ιTensorObj ((comap C φ).obj X) ((comap C φ).obj Y) a b n hab ≫
    comapLaxMul (C := C) φ X Y n = _
  exact Monoidal.ι_tensorObjDesc _ a b hab

end ComapLaxMonoidal

section ComapLaxBraided

variable {I J F : Type*} [AddCommMonoid I] [AddCommMonoid J] [DecidableEq I] [DecidableEq J]
  [FunLike F I J] [AddMonoidHomClass F I J]
  {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [HasInitial C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ : GradedObject J C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject J C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

/-- When `I` and `J` are commutative additive monoids and `C` is braided, contravariant reindexing
`comap C φ` along any additive monoid homomorphism `φ` is lax braided. -/
scoped instance comapLaxBraided (φ : F) : (comap C φ).LaxBraided where
  braided X Y := by
    ext n
    refine Monoidal.tensorObj_ext _ _ fun a b hab ↦ ?_
    dsimp only [categoryOfGradedObjects_comp, Pi.comap_obj, Pi.comap_map]
    rw [iotaTensorObj_comap_mu_assoc, ιTensorObj_braiding_hom, ιTensorObj_braiding_hom_assoc,
      iotaTensorObj_comap_mu]
    rfl

end ComapLaxBraided

section ComapAddEquiv

variable {I J : Type*} [AddMonoid I] [AddMonoid J] [DecidableEq I] [DecidableEq J]
  {C : Type*} [Category* C] [MonoidalCategory C] [HasInitial C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ : GradedObject J C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject J C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

variable (C) in
/-- Explicit inverse to the lax monoidal multiplication of `comap C e` along an additive
equivalence `e : I ≃+ J`. -/
@[expose]
def comapAddEquivTensorInv (e : I ≃+ J) (X Y : GradedObject J C) :
    (comap C e).obj (X ⊗ Y) ⟶ (comap C e).obj X ⊗ (comap C e).obj Y :=
  fun n ↦ Monoidal.tensorObjDesc fun j₁ j₂ hj ↦
    (eqToHom (congrArg X (e.apply_symm_apply j₁).symm) ⊗ₘ
      eqToHom (congrArg Y (e.apply_symm_apply j₂).symm)) ≫
      Monoidal.ιTensorObj ((comap C e).obj X) ((comap C e).obj Y) (e.symm j₁) (e.symm j₂) n
        (by rw [← map_add, hj, e.symm_apply_apply])

/-- Action of `comapAddEquivTensorInv` on each homogeneous `(j₁, j₂)` summand with
`j₁ + j₂ = e n`. -/
@[reassoc (attr := simp)]
lemma iotaTensorObj_comapAddEquivTensorInv (e : I ≃+ J) (X Y : GradedObject J C)
    (j₁ j₂ : J) (n : I) (hj : j₁ + j₂ = e n) :
    Monoidal.ιTensorObj X Y j₁ j₂ (e n) hj ≫ comapAddEquivTensorInv C e X Y n =
      (eqToHom (congrArg X (e.apply_symm_apply j₁).symm) ⊗ₘ
        eqToHom (congrArg Y (e.apply_symm_apply j₂).symm)) ≫
        Monoidal.ιTensorObj ((comap C e).obj X) ((comap C e).obj Y) (e.symm j₁) (e.symm j₂) n
          (by rw [← map_add, hj, e.symm_apply_apply]) :=
  Monoidal.ι_tensorObjDesc _ j₁ j₂ hj

/-- Right inverse identity for `comapAddEquivTensorInv` against `μ (comap C e)`. -/
@[reassoc (attr := simp)]
lemma comap_mu_comapAddEquivTensorInv (e : I ≃+ J) (X Y : GradedObject J C) :
    Functor.LaxMonoidal.μ (comap C e) X Y ≫ comapAddEquivTensorInv C e X Y = 𝟙 _ := by
  refine hom_ext _ _ fun n ↦ Monoidal.tensorObj_ext _ _ fun a b hab ↦ ?_
  change Monoidal.ιTensorObj ((comap C e).obj X) ((comap C e).obj Y) a b n hab ≫
    Functor.LaxMonoidal.μ (comap C e) X Y n ≫ comapAddEquivTensorInv C e X Y n =
    Monoidal.ιTensorObj ((comap C e).obj X) ((comap C e).obj Y) a b n hab ≫ 𝟙 _
  rw [comp_id, iotaTensorObj_comap_mu_assoc, iotaTensorObj_comapAddEquivTensorInv]
  have h1 : e.apply_symm_apply (e a) = congrArg e (e.symm_apply_apply a) := Subsingleton.elim _ _
  have h2 : e.apply_symm_apply (e b) = congrArg e (e.symm_apply_apply b) := Subsingleton.elim _ _
  rw [h1, h2]
  exact eqToHom_tensorHom_ιTensorObj (X := (comap C e).obj X) (Y := (comap C e).obj Y)
    (e.symm_apply_apply a) (e.symm_apply_apply b) hab

/-- Left inverse identity for `comapAddEquivTensorInv` against `μ (comap C e)`. -/
@[reassoc (attr := simp)]
lemma comapAddEquivTensorInv_comap_mu (e : I ≃+ J) (X Y : GradedObject J C) :
    comapAddEquivTensorInv C e X Y ≫ Functor.LaxMonoidal.μ (comap C e) X Y = 𝟙 _ := by
  refine hom_ext _ _ fun n ↦ Monoidal.tensorObj_ext _ _ fun j₁ j₂ hj ↦ ?_
  change Monoidal.ιTensorObj X Y j₁ j₂ (e n) hj ≫
    comapAddEquivTensorInv C e X Y n ≫ Functor.LaxMonoidal.μ (comap C e) X Y n =
    Monoidal.ιTensorObj X Y j₁ j₂ (e n) hj ≫ 𝟙 _
  rw [comp_id, iotaTensorObj_comapAddEquivTensorInv_assoc, iotaTensorObj_comap_mu]
  exact eqToHom_tensorHom_ιTensorObj (e.apply_symm_apply j₁) (e.apply_symm_apply j₂) hj

/-- Along an additive equivalence `e : I ≃+ J`, the lax monoidal unit of `comap C e` is an
isomorphism. -/
scoped instance isIso_comap_eps (e : I ≃+ J) : IsIso (Functor.LaxMonoidal.ε (comap C e)) := by
  have : ∀ i : I, IsIso (Functor.LaxMonoidal.ε (comap C e) i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      rw [comap_eps_zero]
      infer_instance
    · have hei : e i ≠ 0 := fun h ↦ hi (e.injective (h.trans (map_zero e).symm))
      have h₁ := Monoidal.isInitialTensorUnitApply (C := C) i hi
      have h₂ := Monoidal.isInitialTensorUnitApply (C := C) (e i) hei
      exact ⟨⟨h₂.to _, h₁.hom_ext _ _, h₂.hom_ext _ _⟩⟩
  exact isIso_of_isIso_apply _

/-- Along an additive equivalence `e : I ≃+ J`, the lax monoidal multiplication of `comap C e` is
an isomorphism on all graded objects `X` and `Y`. -/
scoped instance isIso_comap_mu (e : I ≃+ J) (X Y : GradedObject J C) :
    IsIso (Functor.LaxMonoidal.μ (comap C e) X Y) :=
  ⟨⟨comapAddEquivTensorInv C e X Y, comap_mu_comapAddEquivTensorInv e X Y,
    comapAddEquivTensorInv_comap_mu e X Y⟩⟩

/-- Contravariant reindexing `comap C e` along an additive equivalence `e : I ≃+ J` is a strong
monoidal functor. -/
@[expose, instance_reducible, scoped instance]
def comapAddEquivMonoidal (e : I ≃+ J) : (comap C e).Monoidal :=
  Functor.Monoidal.ofLaxMonoidal (comap C e)

/-- The oplax tensorator `δ` of `comap C e` coincides with `comapAddEquivTensorInv`. -/
@[scoped simp]
lemma comapAddEquiv_delta (e : I ≃+ J) (X Y : GradedObject J C) :
    Functor.OplaxMonoidal.δ (comap C e) X Y = comapAddEquivTensorInv C e X Y := by
  rw [← Functor.Monoidal.inv_μ]
  exact IsIso.inv_eq_of_hom_inv_id (comap_mu_comapAddEquivTensorInv e X Y)

end ComapAddEquiv

section ComapAddEquivBraided

variable {I J : Type*} [AddCommMonoid I] [AddCommMonoid J] [DecidableEq I] [DecidableEq J]
  {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [HasInitial C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ : GradedObject J C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject J C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

/-- Along an additive equivalence `e : I ≃+ J` between commutative additive monoids, `comap C e`
is a braided strong monoidal functor when `C` is braided. -/
scoped instance comapAddEquivBraided (e : I ≃+ J) : (comap C e).Braided where
  braided := Functor.LaxBraided.braided

end ComapAddEquivBraided

section ComapEquivIsMonoidal

universe w

variable {I J : Type w} [AddMonoid I] [AddMonoid J] [DecidableEq I] [DecidableEq J]
  {C : Type*} [Category* C] [MonoidalCategory C] [HasInitial C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ : GradedObject J C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject J C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject J C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

/-- The forward functor of `comapEquiv C e.toEquiv` inherits the strong monoidal structure of
`comap C e.symm`. -/
@[expose, instance_reducible, scoped instance]
def comapEquivFunctorMonoidal (e : I ≃+ J) :
    (comapEquiv C e.toEquiv).functor.Monoidal :=
  comapAddEquivMonoidal e.symm

/-- The inverse functor of `comapEquiv C e.toEquiv` inherits the strong monoidal structure of
`comap C e`. -/
@[expose, instance_reducible, scoped instance]
def comapEquivInverseMonoidal (e : I ≃+ J) :
    (comapEquiv C e.toEquiv).inverse.Monoidal :=
  comapAddEquivMonoidal e

private lemma comapAddEquiv_isMonoidal_unit (e : I ≃+ J) :
    @Functor.LaxMonoidal.ε _ _ _ _ _ _ (comapEquiv C e.toEquiv).inverse
        (comapEquivInverseMonoidal e).toLaxMonoidal =
      (comapEquiv C e.toEquiv).toAdjunction.unit.app (𝟙_ (GradedObject I C)) ≫
        (comapEquiv C e.toEquiv).inverse.map
          (@Functor.OplaxMonoidal.η _ _ _ _ _ _ (comapEquiv C e.toEquiv).functor
            (comapEquivFunctorMonoidal e).toOplaxMonoidal) := by
  have hηε : (comap C e).map (Functor.OplaxMonoidal.η (comap C e.symm)) ≫
      (comap C e).map (Functor.LaxMonoidal.ε (comap C e.symm)) = 𝟙 _ :=
    Functor.Monoidal.η_ε_map _ _
  let u0 : 𝟙_ (GradedObject I C) ⟶
      (comap C e).obj ((comap C e.symm).obj (𝟙_ (GradedObject I C))) :=
    (comapEquiv C e.toEquiv).unitIso.hom.app (𝟙_ (GradedObject I C))
  change Functor.LaxMonoidal.ε (comap C e) =
    u0 ≫ (comap C e).map (Functor.OplaxMonoidal.η (comap C e.symm))
  rw [← cancel_mono ((comap C e).map (Functor.LaxMonoidal.ε (comap C e.symm))), assoc, hηε,
    comp_id]
  refine Monoidal.tensorUnit_hom_ext _ _ ?_
  have hu0 : u0 0 = eqToHom (congrArg (𝟙_ (GradedObject I C)) (by simp)) := by
    dsimp only [u0, comapEquiv_unitIso, Iso.trans_hom, NatTrans.comp_app,
      comapEq_hom_app, Pi.comapComp_inv_app, categoryOfGradedObjects_comp]
    exact comp_id _
  dsimp only [categoryOfGradedObjects_comp, Pi.comap_map]
  rw [hu0, comap_eps_zero]
  have key : ∀ (j₀ : J) (hj₀ : j₀ = 0),
      Monoidal.tensorUnit₀.hom ≫ Monoidal.tensorUnit₀.inv ≫
        eqToHom (congrArg (𝟙_ (GradedObject J C)) hj₀.symm) ≫
        Functor.LaxMonoidal.ε (comap C e.symm) j₀ =
        eqToHom (congrArg (𝟙_ (GradedObject I C))
          (by rw [hj₀, map_zero])) := by
    rintro j₀ rfl
    simp
  rw [assoc, assoc]
  exact (key (e 0) (map_zero e)).trans (congrArg eqToHom (Subsingleton.elim _ _))

private lemma comapAddEquiv_isMonoidal_tensor (e : I ≃+ J) (X Y : GradedObject J C) :
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ (comapEquiv C e.toEquiv).inverse
        (comapEquivInverseMonoidal e).toLaxMonoidal X Y =
      (comapEquiv C e.toEquiv).toAdjunction.homEquiv _ _
        (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ (comapEquiv C e.toEquiv).functor
          (comapEquivFunctorMonoidal e).toOplaxMonoidal
          ((comapEquiv C e.toEquiv).inverse.obj X) ((comapEquiv C e.toEquiv).inverse.obj Y) ≫
          ((comapEquiv C e.toEquiv).toAdjunction.counit.app X ⊗ₘ
            (comapEquiv C e.toEquiv).toAdjunction.counit.app Y)) := by
  apply ((comapEquiv C e.toEquiv).toAdjunction.homEquiv _ _).symm.injective
  dsimp only [Functor.id_obj]
  rw [Adjunction.homEquiv_counit, Equiv.symm_apply_apply]
  let cApp : ∀ (Z : GradedObject J C),
      (comap C e.symm).obj ((comap C e).obj Z) ⟶ Z :=
    fun Z ↦ (comapEquiv C e.toEquiv).counitIso.hom.app Z
  have hcApp : ∀ (Z : GradedObject J C) (m : J),
      cApp Z m = eqToHom (congrArg Z (e.apply_symm_apply m)) := fun Z m ↦ by
    dsimp only [cApp, comapEquiv_counitIso, Iso.trans_hom, NatTrans.comp_app,
      Pi.comapComp_hom_app, comapEq_hom_app, categoryOfGradedObjects_comp]
    exact id_comp _
  change (comap C e.symm).map (Functor.LaxMonoidal.μ (comap C e) X Y) ≫ cApp (X ⊗ Y) =
    Functor.OplaxMonoidal.δ (comap C e.symm) ((comap C e).obj X) ((comap C e).obj Y) ≫
      Monoidal.tensorHom (cApp X) (cApp Y)
  rw [← cancel_epi (Functor.LaxMonoidal.μ (comap C e.symm)
    ((comap C e).obj X) ((comap C e).obj Y)), Functor.Monoidal.μ_δ_assoc]
  refine hom_ext _ _ fun k ↦ Monoidal.tensorObj_ext _ _ fun j₁ j₂ hjk ↦ ?_
  change Monoidal.ιTensorObj ((comap C e.symm).obj ((comap C e).obj X))
      ((comap C e.symm).obj ((comap C e).obj Y)) j₁ j₂ k hjk ≫
    Functor.LaxMonoidal.μ (comap C e.symm) ((comap C e).obj X) ((comap C e).obj Y) k ≫
    Functor.LaxMonoidal.μ (comap C e) X Y (e.symm k) ≫ cApp (X ⊗ Y) k =
    Monoidal.ιTensorObj ((comap C e.symm).obj ((comap C e).obj X))
      ((comap C e.symm).obj ((comap C e).obj Y)) j₁ j₂ k hjk ≫
    Monoidal.tensorHom (cApp X) (cApp Y) k
  rw [iotaTensorObj_comap_mu_assoc (C := C) e.symm,
    iotaTensorObj_comap_mu_assoc (C := C) e X Y (e.symm j₁) (e.symm j₂) (e.symm k)
      (by rw [← map_add, hjk]),
    Monoidal.ι_tensorHom, hcApp (X ⊗ Y) k, hcApp X j₁, hcApp Y j₂]
  have key : ∀ (j₁' j₂' k' : J) (h₁ : j₁' = j₁) (h₂ : j₂' = j₂) (hk : k' = k),
      Monoidal.ιTensorObj X Y j₁' j₂' k' (by rw [h₁, h₂, hk, hjk]) ≫
        eqToHom (congrArg (X ⊗ Y : GradedObject J C) hk) =
        (eqToHom (congrArg X h₁) ⊗ₘ eqToHom (congrArg Y h₂)) ≫
          Monoidal.ιTensorObj X Y j₁ j₂ k hjk := by
    rintro _ _ _ rfl rfl rfl
    simp
  exact key (e (e.symm j₁)) (e (e.symm j₂)) (e (e.symm k))
    (e.apply_symm_apply j₁) (e.apply_symm_apply j₂) (e.apply_symm_apply k)

/-- For any additive equivalence `e : I ≃+ J`, the categorical equivalence
`comapEquiv C e.toEquiv : GradedObject I C ≌ GradedObject J C` is a monoidal equivalence. -/
scoped instance comapAddEquivIsMonoidal (e : I ≃+ J) :
    (comapEquiv C e.toEquiv).IsMonoidal :=
  @Adjunction.IsMonoidal.mk _ _ _ _ _ _
    (comapEquiv C e.toEquiv).functor (comapEquiv C e.toEquiv).inverse
    (comapEquiv C e.toEquiv).toAdjunction
    (comapEquivFunctorMonoidal e).toOplaxMonoidal
    (comapEquivInverseMonoidal e).toLaxMonoidal
    (by exact comapAddEquiv_isMonoidal_unit e)
    (fun X Y ↦ by exact comapAddEquiv_isMonoidal_tensor e X Y)

end ComapEquivIsMonoidal

end PaperLib.CategoryTheory.GradedObject
