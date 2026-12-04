/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Span

import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Multivariate Polynomial Reverse Derivative Categories, Linear Equivalence, and PID Limits

This module constructs `PaperLib.CategoryTheory.PolyCat R`, the algebraic model of a Cartesian
reverse derivative category over a commutative semiring `R` (Blute–Cockett–Seely 2009; Cockett et
al. 2020), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). We verify
**RD.1**–**RD.7**, derive `cartDeriv`, establish global-element and univariate equivalences,
characterize differential-linear morphisms as matrix maps `PolyCat.ofMatrix`, build `DiffLinCat C`
and `FinMatrixCat R` with equivalence `DiffLinCat (PolyCat R) ≌ FinMatrixCat R` and PID finite
limits, and exhibit concrete quadratic, affine, Frobenius, and bilinear benchmarks.

## Main definitions

* `PaperLib.CategoryTheory.PolyCat`, `PolyCat.ofNat`, `PolyCat.Hom`, `PolyCat.instCategory`,
  `PolyCat.Hom.eval`, `PolyCat.instCartesianMonoidalCategory`, `PolyCat.instSymmetricCategory`,
  `PolyCat.instCartesianLeftAdditiveCategory`, `PolyCat.instCartesianLeftAdditiveGroupCategory`,
  `PolyCat.instCartesianReverseDerivativeCategory`: polynomial CRDC structure (**RD.1**–**RD.7**).
* `PolyCat.globalRingEquiv`, `PolyCat.globalEquiv`, `PolyCat.scalarRingEquiv`,
  `PolyCat.univariateEquiv`, `PolyCat.ofMatrix`, `PaperLib.CategoryTheory.DiffLinCat`,
  `DiffLinCat.dagger`, `PaperLib.CategoryTheory.FinMatrixCat`, `PolyCat.linEquivFinMatrix`:
  global/univariate maps, differential-linear wide subcategory, matrix category, and equivalence.

## Main results

* `PolyCat.pderiv_bind₁`, `PolyCat.revDeriv_poly`, `PolyCat.cartDeriv_poly`,
  `PolyCat.isDiffLinear_iff_exists_matrix`, `PolyCat.isDiffLinear_iff_linearForm`,
  `PolyCat.linearDagger_ofMatrix`, `PolyCat.toFinMatrix_dagger`, `PolyCat.toFinMatrixProdIso`,
  `FinMatrixCat.instHasEqualizers`, `FinMatrixCat.instHasFiniteLimits`,
  `PolyCat.instHasFiniteLimitsDiffLinCat`, `PolyCat.not_isDiffLinear_sqPoly`,
  `PolyCat.not_isDiffLinear_frobeniusPoly`, `PolyCat.not_isDiffLinear_mulPoly`.

## References

* R. F. Blute, J. R. B. Cockett, R. A. G. Seely, *Cartesian Differential Categories*,
  TAC 22(23) (2009), 622–672. DOI: `10.70930/tac/y9rglypb`.
* R. Cockett et al., *Reverse Derivative Categories*, CSL 2020, LIPIcs 152, 18:1–18:16.
  DOI: `10.4230/LIPIcs.CSL.2020.18`.
* S. Mac Lane, *Categories for the Working Mathematician*, GTM 5, Springer, 1971.
  DOI: `10.1007/978-1-4612-9839-7`.
* E. Riehl, *Category Theory in Context*, Dover, 2017. ISBN: `048680903X`.

## Tags

reverse derivative category, Cartesian differential category, multivariate polynomial,
matrix linear morphism, linear dagger, finite limits
-/

public section
noncomputable section

universe v u

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.Limits
open MvPolynomial (bind₁ rename pderiv)

namespace PaperLib.CategoryTheory

/-! ### 1. Objects, morphisms, category structure, and evaluation -/

/-- Objects of the multivariate polynomial category `PolyCat R`: natural-number arities `arity`. -/
@[ext] structure PolyCat (R : Type u) : Type where
  /-- Number of formal indeterminates (`arity`). -/
  arity : ℕ

namespace PolyCat

/-- Construct an object of `PolyCat R` from its natural-number arity `n`. -/
@[expose] def ofNat {R : Type u} (n : ℕ) : PolyCat R := ⟨n⟩
/-- Arity of `PolyCat.ofNat n` is `n`. -/
@[simp, grind =] theorem arity_ofNat {R : Type u} (n : ℕ) : (ofNat (R := R) n).arity = n := rfl
/-- Morphisms `A ⟶ B` in `PolyCat R`: `B.arity`-tuples of polynomials in `A.arity` variables. -/
@[ext] structure Hom {R : Type u} [CommSemiring R] (A B : PolyCat R) : Type u where
  /-- Component polynomials `Fin B.arity → MvPolynomial (Fin A.arity) R`. -/
  poly : Fin B.arity → MvPolynomial (Fin A.arity) R

section SemiringPoly
variable {R : Type u} [CommSemiring R]

/-- Category structure on `PolyCat R` with simultaneous polynomial substitution `bind₁`. -/
instance instCategory : Category.{u} (PolyCat R) :=
  { Hom := Hom, id := fun _ ↦ ⟨MvPolynomial.X⟩
    comp := fun P Q ↦ ⟨fun i ↦ bind₁ P.poly (Q.poly i)⟩
    id_comp := fun _ ↦ Hom.ext <| funext fun _ ↦ DFunLike.congr_fun MvPolynomial.bind₁_X_left _
    comp_id := fun P ↦ Hom.ext <| funext fun i ↦ MvPolynomial.bind₁_X_right P.poly i
    assoc := fun P Q _ ↦ Hom.ext <| funext fun _ ↦ (MvPolynomial.bind₁_bind₁ Q.poly P.poly _).symm }
/-- Componentwise extensionality for morphisms `P Q : A ⟶ B` in `PolyCat R`. -/
@[ext] theorem hom_ext {A B : PolyCat R} {P Q : A ⟶ B} (h : ∀ i, P.poly i = Q.poly i) : P = Q :=
  Hom.ext (funext h)
/-- The polynomial tuple of the identity morphism `𝟙 A` is `MvPolynomial.X`. -/
theorem id_poly_eq (A : PolyCat R) : (𝟙 A : A ⟶ A).poly = MvPolynomial.X := rfl
/-- Component polynomial of the identity morphism `𝟙 A`. -/
@[simp, grind =]
theorem id_poly (A : PolyCat R) (i : Fin A.arity) : (𝟙 A : A ⟶ A).poly i = MvPolynomial.X i := rfl
/-- Component polynomial of composite `P ≫ Q` via `MvPolynomial.bind₁`. -/
@[simp, grind =] theorem comp_poly {A B D : PolyCat R} (P : A ⟶ B) (Q : B ⟶ D) (i : Fin D.arity) :
    (P ≫ Q).poly i = bind₁ P.poly (Q.poly i) := rfl
/-- Evaluate a polynomial morphism `P : A ⟶ B` at an input tuple `x : Fin A.arity → R`. -/
@[expose] def Hom.eval {A B : PolyCat R} (P : Hom A B) (x : Fin A.arity → R) :
    Fin B.arity → R := fun i ↦ MvPolynomial.eval x (P.poly i)
/-- Componentwise formula for `PolyCat.Hom.eval`. -/
@[grind =] theorem Hom.eval_apply {A B : PolyCat R} (P : A ⟶ B) (x : Fin A.arity → R)
    (i : Fin B.arity) : P.eval x i = MvPolynomial.eval x (P.poly i) := rfl
/-- Evaluating the identity polynomial morphism returns the input tuple. -/
@[simp, grind =] theorem Hom.eval_id (A : PolyCat R) (x : Fin A.arity → R) :
    (𝟙 A : A ⟶ A).eval x = x := by ext i; simp [Hom.eval_apply]
/-- Evaluation intertwines morphism composition `P ≫ Q` with function composition. -/
@[simp, grind =] theorem Hom.eval_comp {A B D : PolyCat R} (P : A ⟶ B) (Q : B ⟶ D)
    (x : Fin A.arity → R) : (P ≫ Q).eval x = Q.eval (P.eval x) := by
  ext i; exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id R) x P.poly (Q.poly i)

/-! ### 2. Chosen finite products, braided, and symmetric structure -/

variable (R) in
/-- Chosen terminal limit cone on `PolyCat R` with tip `⟨0⟩`. -/
abbrev terminalLimitCone : LimitCone (Functor.empty.{0} (PolyCat R)) :=
  ⟨asEmptyCone (⟨0⟩ : PolyCat R),
    IsTerminal.ofUniqueHom (fun _ ↦ ⟨Fin.elim0⟩) (fun _ _ ↦ hom_ext fun i ↦ Fin.elim0 i)⟩

variable (R) in
/-- Chosen binary product limit cone on `PolyCat R` with tip `⟨A.arity + B.arity⟩`. -/
abbrev binaryProductLimitCone (A B : PolyCat R) : LimitCone (pair A B) :=
  let fan : BinaryFan A B := BinaryFan.mk (P := ⟨A.arity + B.arity⟩)
    (Hom.mk fun i ↦ MvPolynomial.X (Fin.castAdd B.arity i))
    (Hom.mk fun j ↦ MvPolynomial.X (Fin.natAdd A.arity j))
  ⟨fan, BinaryFan.IsLimit.mk fan (fun f g ↦ Hom.mk (Fin.addCases f.poly g.poly))
    (fun _ _ ↦ hom_ext fun _ ↦ by simp [fan]) (fun _ _ ↦ hom_ext fun _ ↦ by simp [fan])
    (fun _ _ _ hf hg ↦ hom_ext fun k ↦ k.addCases
      (fun i ↦ by simpa [fan] using congrArg (fun h ↦ h.poly i) hf)
      (fun j ↦ by simpa [fan] using congrArg (fun h ↦ h.poly j) hg))⟩

/-- Chosen finite-product `CartesianMonoidalCategory` structure on `PolyCat R`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory (PolyCat R) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts (terminalLimitCone R) (binaryProductLimitCone R)
/-- Canonical braided monoidal structure on `PolyCat R` induced by its Cartesian product. -/
instance instBraidedCategory : BraidedCategory (PolyCat R) := .ofCartesianMonoidalCategory
/-- Canonical symmetric monoidal structure on `PolyCat R`. -/
instance instSymmetricCategory : SymmetricCategory (PolyCat R) := inferInstance
/-- Arity of the monoidal unit `𝟙_ (PolyCat R)` is `0`. -/
@[simp, grind =] theorem tensorUnit_arity : (𝟙_ (PolyCat R)).arity = 0 := rfl
/-- Arity of the binary product `A ⊗ B` is `A.arity + B.arity`. -/
@[simp, grind =]
theorem tensorObj_arity (A B : PolyCat R) : (A ⊗ B).arity = A.arity + B.arity := rfl
/-- Component polynomial of the first projection `fst A B`. -/
@[simp, grind =] theorem fst_poly (A B : PolyCat R) (i : Fin A.arity) :
    (fst A B).poly i = MvPolynomial.X (Fin.castAdd B.arity i) := rfl
/-- Component polynomial of the second projection `snd A B`. -/
@[simp, grind =] theorem snd_poly (A B : PolyCat R) (j : Fin B.arity) :
    (snd A B).poly j = MvPolynomial.X (Fin.natAdd A.arity j) := rfl
/-- Polynomial tuple of the pairing `lift f g`. -/
@[simp, grind =] theorem lift_poly {X A B : PolyCat R} (f : X ⟶ A) (g : X ⟶ B) :
    (lift f g).poly = Fin.addCases f.poly g.poly := rfl
/-- Components of the terminal morphism `toUnit A` are empty (`Fin.elim0`). -/
theorem toUnit_poly (A : PolyCat R) (i : Fin (𝟙_ (PolyCat R)).arity) :
    (toUnit A).poly i = Fin.elim0 i := Fin.elim0 i
/-- Precomposing `f : A ⟶ D` with `fst A B` renames variables along `Fin.castAdd B.arity`. -/
theorem fst_comp_poly {A B D : PolyCat R} (f : A ⟶ D) (i : Fin D.arity) :
    (fst A B ≫ f).poly i = rename (Fin.castAdd B.arity) (f.poly i) :=
  DFunLike.congr_fun (MvPolynomial.rename_eq_aeval (Fin.castAdd B.arity)).symm (f.poly i)
/-- Precomposing `g : B ⟶ D` with `snd A B` renames variables along `Fin.natAdd A.arity`. -/
theorem snd_comp_poly {A B D : PolyCat R} (g : B ⟶ D) (j : Fin D.arity) :
    (snd A B ≫ g).poly j = rename (Fin.natAdd A.arity) (g.poly j) :=
  DFunLike.congr_fun (MvPolynomial.rename_eq_aeval (Fin.natAdd A.arity)).symm (g.poly j)
/-- Combined `Fin.addCases` formula for the component polynomials of `f ⊗ₘ g`. -/
theorem tensorHom_poly {A₁ B₁ A₂ B₂ : PolyCat R} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (k : Fin (B₁.arity + B₂.arity)) :
    (f ⊗ₘ g).poly k = Fin.addCases (fun i ↦ rename (Fin.castAdd A₂.arity) (f.poly i))
      (fun j ↦ rename (Fin.natAdd A₁.arity) (g.poly j)) k := by
  rw [← lift_fst_comp_snd_comp, lift_poly]; cases k using Fin.addCases with
  | left _ => simp only [Fin.addCases_left, fst_comp_poly]
  | right _ => simp only [Fin.addCases_right, snd_comp_poly]
/-- Left-block component polynomial of `f ⊗ₘ g`. -/
@[simp] theorem tensorHom_poly_castAdd {A₁ B₁ A₂ B₂ : PolyCat R} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (i : Fin B₁.arity) :
    (f ⊗ₘ g).poly (Fin.castAdd B₂.arity i) = rename (Fin.castAdd A₂.arity) (f.poly i) := by
  rw [tensorHom_poly, Fin.addCases_left]
/-- Right-block component polynomial of `f ⊗ₘ g`. -/
@[simp] theorem tensorHom_poly_natAdd {A₁ B₁ A₂ B₂ : PolyCat R} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (j : Fin B₂.arity) :
    (f ⊗ₘ g).poly (Fin.natAdd B₁.arity j) = rename (Fin.natAdd A₁.arity) (g.poly j) := by
  rw [tensorHom_poly, Fin.addCases_right]
/-- Component polynomial formula for the symmetry braiding `(β_ A B).hom`. -/
@[simp] theorem braiding_hom_poly (A B : PolyCat R) (k : Fin (B.arity + A.arity)) :
    (β_ A B).hom.poly k = Fin.addCases (fun j ↦ MvPolynomial.X (Fin.natAdd A.arity j))
      (fun i ↦ MvPolynomial.X (Fin.castAdd B.arity i)) k := by
  rw [← CartesianMonoidalCategory.lift_snd_fst]; rfl
/-- Evaluating `fst A B` at `Fin.addCases x y` recovers `x`. -/
@[simp] theorem Hom.eval_fst (A B : PolyCat R) (x : Fin A.arity → R) (y : Fin B.arity → R) :
    (fst A B).eval (Fin.addCases x y) = x := by ext i; simp [Hom.eval_apply]
/-- Evaluating `snd A B` at `Fin.addCases x y` recovers `y`. -/
@[simp] theorem Hom.eval_snd (A B : PolyCat R) (x : Fin A.arity → R) (y : Fin B.arity → R) :
    (snd A B).eval (Fin.addCases x y) = y := by ext j; simp [Hom.eval_apply]
/-- Evaluating `lift f g` at `x` concatenates `f.eval x` and `g.eval x`. -/
@[simp] theorem Hom.eval_lift {X A B : PolyCat R} (f : X ⟶ A) (g : X ⟶ B) (x : Fin X.arity → R) :
    (lift f g).eval x = Fin.addCases (f.eval x) (g.eval x) := by
  ext k; refine k.addCases (fun i ↦ ?_) (fun j ↦ ?_) <;> simp [Hom.eval_apply]
/-- Evaluating `f ⊗ₘ g` at `Fin.addCases x y` concatenates `f.eval x` and `g.eval y`. -/
@[simp] theorem Hom.eval_tensorHom {A₁ B₁ A₂ B₂ : PolyCat R} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (x : Fin A₁.arity → R) (y : Fin A₂.arity → R) :
    (f ⊗ₘ g).eval (Fin.addCases x y) = Fin.addCases (f.eval x) (g.eval y) := by
  rw [← lift_fst_comp_snd_comp, Hom.eval_lift, Hom.eval_comp, Hom.eval_comp, Hom.eval_fst,
    Hom.eval_snd]
/-- Evaluating `toUnit A` yields `Fin.elim0`. -/
@[simp] theorem Hom.eval_toUnit (A : PolyCat R) (x : Fin A.arity → R) :
    (toUnit A).eval x = Fin.elim0 := by ext i; exact Fin.elim0 i

/-! ### 3. Cartesian left-additive and left-additive group structures -/

/-- `PolyCat R` is a `CartesianLeftAdditiveCategory` under componentwise polynomial addition. -/
instance instCartesianLeftAdditiveCategory : CartesianLeftAdditiveCategory (PolyCat R) where
  homMonoid _ _ :=
    { zero := ⟨0⟩, add P Q := ⟨P.poly + Q.poly⟩, nsmul n P := ⟨n • P.poly⟩
      add_assoc _ _ _ := Hom.ext (add_assoc _ _ _), zero_add _ := Hom.ext (zero_add _)
      add_zero _ := Hom.ext (add_zero _), nsmul_zero _ := Hom.ext (zero_smul ℕ _)
      nsmul_succ n _ := Hom.ext (succ_nsmul _ n), add_comm _ _ := Hom.ext (add_comm _ _) }
  comp_add h f g := hom_ext fun i ↦ map_add (bind₁ h.poly) (f.poly i) (g.poly i)
  comp_zero h := hom_ext fun _ ↦ map_zero (bind₁ h.poly)
  add_fst f g := hom_ext fun _ ↦ by
    change bind₁ (f.poly + g.poly) (MvPolynomial.X _) = _ + _; simp
  zero_fst := hom_ext fun i ↦ by change bind₁ 0 (MvPolynomial.X (Fin.castAdd _ i)) = 0; simp
  add_snd f g := hom_ext fun _ ↦ by
    change bind₁ (f.poly + g.poly) (MvPolynomial.X _) = _ + _; simp
  zero_snd := hom_ext fun j ↦ by change bind₁ 0 (MvPolynomial.X (Fin.natAdd _ j)) = 0; simp

/-- Polynomial tuple of the zero morphism. -/
@[simp, grind =] theorem zero_poly {A B : PolyCat R} : (0 : A ⟶ B).poly = 0 := rfl
/-- Polynomial tuple of a sum of morphisms. -/
@[simp, grind =]
theorem add_poly {A B : PolyCat R} (P Q : A ⟶ B) : (P + Q).poly = P.poly + Q.poly := rfl
/-- Polynomial tuple of a natural scalar multiple of a morphism. -/
@[simp, grind =]
theorem nsmul_poly {A B : PolyCat R} (n : ℕ) (P : A ⟶ B) : (n • P).poly = n • P.poly := rfl
/-- Evaluating the zero morphism yields `0`. -/
@[simp] theorem Hom.eval_zero {A B : PolyCat R} (x : Fin A.arity → R) :
    (0 : A ⟶ B).eval x = 0 := by ext i; simp [Hom.eval_apply]
/-- Evaluation distributes over morphism addition. -/
@[simp] theorem Hom.eval_add {A B : PolyCat R} (P Q : A ⟶ B) (x : Fin A.arity → R) :
    (P + Q).eval x = P.eval x + Q.eval x := by ext i; simp [Hom.eval_apply]
/-- Evaluation commutes with natural scalar multiplication. -/
@[simp] theorem Hom.eval_nsmul {A B : PolyCat R} (n : ℕ) (P : A ⟶ B) (x : Fin A.arity → R) :
    (n • P).eval x = n • P.eval x := by ext i; simp [Hom.eval_apply]
/-- Component polynomials of `inlCart A B`. -/
theorem inlCart_poly (A B : PolyCat R) : (inlCart A B).poly = Fin.addCases MvPolynomial.X 0 := by
  rw [inlCart_def, lift_poly, id_poly_eq, zero_poly]
/-- Component polynomials of `inrCart A B`. -/
theorem inrCart_poly (A B : PolyCat R) : (inrCart A B).poly = Fin.addCases 0 MvPolynomial.X := by
  rw [inrCart_def, lift_poly, id_poly_eq, zero_poly]
/-- Evaluating `inlCart A B` at `x` yields `Fin.addCases x 0`. -/
@[simp] theorem Hom.eval_inlCart (A B : PolyCat R) (x : Fin A.arity → R) :
    (inlCart A B).eval x = Fin.addCases x 0 := by
  rw [inlCart_def, Hom.eval_lift, Hom.eval_id, Hom.eval_zero]
/-- Evaluating `inrCart A B` at `y` yields `Fin.addCases 0 y`. -/
@[simp] theorem Hom.eval_inrCart (A B : PolyCat R) (y : Fin B.arity → R) :
    (inrCart A B).eval y = Fin.addCases 0 y := by
  rw [inrCart_def, Hom.eval_lift, Hom.eval_zero, Hom.eval_id]

/-! ### 4. Formal chain rule and Cartesian reverse derivative structure (RD.1–RD.7) -/

/-- Formal multivariable chain rule for `MvPolynomial.pderiv` composed with `MvPolynomial.bind₁`. -/
theorem pderiv_bind₁ {σ τ : Type*} [Fintype τ] (P : τ → MvPolynomial σ R)
    (q : MvPolynomial τ R) (j : σ) :
    pderiv j (bind₁ P q) = ∑ i : τ, bind₁ P (pderiv i q) * pderiv j (P i) :=
  MvPolynomial.pderiv_aeval P j q

private lemma bind₁_rename_eq_rename {σ τ υ : Type*} (f : τ → MvPolynomial υ R) (g : σ → τ)
    (h : σ → υ) (hf : f ∘ g = MvPolynomial.X ∘ h) (p : MvPolynomial σ R) :
    bind₁ f (rename g p) = rename h p := by
  rw [MvPolynomial.bind₁_rename, hf]
  exact DFunLike.congr_fun (MvPolynomial.rename_eq_aeval h).symm p
private lemma bind₁_lift_sum_mul_X {W X Y : PolyCat R} (A : W ⟶ X) (B : W ⟶ Y)
    (f : Fin Y.arity → MvPolynomial (Fin X.arity) R) :
    bind₁ (lift A B).poly (∑ i : Fin Y.arity,
        rename (Fin.castAdd Y.arity) (f i) * MvPolynomial.X (Fin.natAdd X.arity i)) =
      ∑ i : Fin Y.arity, bind₁ A.poly (f i) * B.poly i := by
  have hL : (fun i ↦ Fin.addCases A.poly B.poly i) ∘ Fin.castAdd Y.arity = A.poly :=
    funext fun _ ↦ by simp
  simp only [map_sum, map_mul, MvPolynomial.bind₁_rename, MvPolynomial.bind₁_X_right, lift_poly,
    hL, Fin.addCases_right]
private lemma pderiv_natAdd_rename_castAdd {a b : ℕ} (r : Fin b) (p : MvPolynomial (Fin a) R) :
    pderiv (Fin.natAdd a r) (rename (Fin.castAdd b) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul_X _ _ h₁ =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, h₁, zero_mul, zero_add,
      MvPolynomial.pderiv_X_of_ne (by simp [Fin.ext_iff]; omega), mul_zero]
private lemma pderiv_natAdd_sum_rename_mul_X {a b : ℕ} (g : Fin b → MvPolynomial (Fin a) R)
    (r : Fin b) : pderiv (Fin.natAdd a r) (∑ i : Fin b,
      rename (Fin.castAdd b) (g i) * MvPolynomial.X (Fin.natAdd a i)) =
      rename (Fin.castAdd b) (g r) := by
  rw [map_sum]; refine (Finset.sum_eq_single r (fun i _ hir ↦ ?_)
    (fun hr ↦ absurd (Finset.mem_univ r) hr)).trans ?_
  · rw [MvPolynomial.pderiv_mul, pderiv_natAdd_rename_castAdd, zero_mul, zero_add,
      MvPolynomial.pderiv_X_of_ne (by simp [Fin.ext_iff] at hir ⊢; omega), mul_zero]
  · rw [MvPolynomial.pderiv_mul, pderiv_natAdd_rename_castAdd, zero_mul, zero_add,
      MvPolynomial.pderiv_X_self, mul_one]
private lemma sum_rename_pderiv_X_mul {a b c : ℕ} (emb : Fin a → Fin c)
    (hemb : Function.Injective emb) (j : Fin a) (w : Fin a → MvPolynomial (Fin b) R)
    (f : Fin c → Fin b) : ∑ i : Fin a,
      rename f (pderiv (emb j) (MvPolynomial.X (emb i) : MvPolynomial (Fin c) R)) * w i = w j :=
  (Finset.sum_eq_single j (fun _ _ hij ↦ by
    rw [MvPolynomial.pderiv_X_of_ne (hemb.ne hij), map_zero, zero_mul])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (by simp)

/-- Formal partial reverse derivative of a polynomial morphism `P : A ⟶ B` in `PolyCat R`. -/
@[expose] def polyRevDeriv {A B : PolyCat R} (P : A ⟶ B) : A ⊗ B ⟶ A := ⟨fun j ↦
  ∑ i : Fin B.arity, rename (Fin.castAdd B.arity) (pderiv j (P.poly i)) *
    MvPolynomial.X (Fin.natAdd A.arity i)⟩

private lemma pderiv_natAdd_polyRevDeriv {A B : PolyCat R} (P : A ⟶ B) (j : Fin A.arity)
    (r : Fin B.arity) : pderiv (Fin.natAdd A.arity r) ((polyRevDeriv P).poly j) =
      rename (Fin.castAdd B.arity) (pderiv j (P.poly r)) :=
  pderiv_natAdd_sum_rename_mul_X (fun i ↦ pderiv j (P.poly i)) r
private lemma polyRevDeriv_polyRevDeriv_snd {X Y : PolyCat R} (Q : X ⟶ Y) (i : Fin Y.arity) :
    (polyRevDeriv (polyRevDeriv Q) ≫ snd X Y).poly i = ∑ m : Fin X.arity,
      rename (Fin.castAdd X.arity) (rename (Fin.castAdd Y.arity) (pderiv m (Q.poly i))) *
        MvPolynomial.X (Fin.natAdd (X.arity + Y.arity) m) := by
  simp only [comp_poly, snd_poly, MvPolynomial.bind₁_X_right]
  change ∑ m : Fin X.arity, rename (Fin.castAdd X.arity)
    (pderiv (Fin.natAdd X.arity i) ((polyRevDeriv Q).poly m)) * _ = _
  simp only [pderiv_natAdd_polyRevDeriv]; rfl
private lemma polyCartDeriv_poly_aux {X Y : PolyCat R} (Q : X ⟶ Y) (i : Fin Y.arity) :
    ((inlCart X Y ⊗ₘ 𝟙 X) ≫ polyRevDeriv (polyRevDeriv Q) ≫ snd X Y).poly i =
      ∑ m : Fin X.arity, rename (Fin.castAdd X.arity) (pderiv m (Q.poly i)) *
        MvPolynomial.X (Fin.natAdd X.arity m) := by
  rw [comp_poly, polyRevDeriv_polyRevDeriv_snd, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hn : (inlCart X Y ⊗ₘ 𝟙 X).poly (Fin.natAdd (X.arity + Y.arity) m) =
      MvPolynomial.X (Fin.natAdd X.arity m) := by
    simpa using tensorHom_poly_natAdd (inlCart X Y) (𝟙 X) m
  rw [map_mul, MvPolynomial.bind₁_X_right, hn, MvPolynomial.rename_rename,
    bind₁_rename_eq_rename (inlCart X Y ⊗ₘ 𝟙 X).poly (Fin.castAdd X.arity ∘ Fin.castAdd Y.arity)
      (Fin.castAdd X.arity) (funext fun r ↦ by
        simpa [inlCart_poly] using
          tensorHom_poly_castAdd (inlCart X Y) (𝟙 X) (Fin.castAdd Y.arity r))]
private lemma polyRevDeriv_fst (A B : PolyCat R) :
    polyRevDeriv (fst A B) = snd (A ⊗ B) A ≫ inlCart A B := hom_ext fun k ↦ k.addCases (fun j ↦ by
  simp only [polyRevDeriv, fst_poly, comp_poly, inlCart_poly, Fin.addCases_left,
    MvPolynomial.bind₁_X_right, snd_poly]
  exact sum_rename_pderiv_X_mul _ (Fin.castAdd_injective A.arity B.arity) j _ _) (fun _ ↦ by
  simp only [polyRevDeriv, fst_poly, comp_poly, inlCart_poly, Fin.addCases_right, Pi.zero_apply,
    map_zero]
  exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [MvPolynomial.pderiv_X_of_ne (by simp [Fin.ext_iff]; omega), map_zero, zero_mul])
private lemma polyRevDeriv_snd (A B : PolyCat R) :
    polyRevDeriv (snd A B) = snd (A ⊗ B) B ≫ inrCart A B := hom_ext fun k ↦ k.addCases (fun _ ↦ by
  simp only [polyRevDeriv, snd_poly, comp_poly, inrCart_poly, Fin.addCases_left, Pi.zero_apply,
    map_zero]
  exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [MvPolynomial.pderiv_X_of_ne (by simp [Fin.ext_iff]; omega), map_zero, zero_mul]) (fun j ↦ by
  simp only [polyRevDeriv, snd_poly, comp_poly, inrCart_poly, Fin.addCases_right,
    MvPolynomial.bind₁_X_right]
  exact sum_rename_pderiv_X_mul _ (Fin.natAdd_injective B.arity A.arity) j _ _)
private lemma polyRevDeriv_lift {A B D : PolyCat R} (f : A ⟶ B) (g : A ⟶ D) :
    polyRevDeriv (lift f g) =
      (𝟙 A ⊗ₘ fst B D) ≫ polyRevDeriv f + (𝟙 A ⊗ₘ snd B D) ≫ polyRevDeriv g := by
  refine hom_ext fun j ↦ ?_
  have h1 : 𝟙 A ⊗ₘ fst B D = lift (fst A (B ⊗ D)) (snd A (B ⊗ D) ≫ fst B D) := by ext <;> simp
  have h2 : 𝟙 A ⊗ₘ snd B D = lift (fst A (B ⊗ D)) (snd A (B ⊗ D) ≫ snd B D) := by ext <;> simp
  rw [add_poly, Pi.add_apply, h1, h2, comp_poly, comp_poly]
  change (∑ i : Fin (B.arity + D.arity), _) = _
  rw [Fin.sum_univ_add, polyRevDeriv, polyRevDeriv, bind₁_lift_sum_mul_X, bind₁_lift_sum_mul_X]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
    simp [MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_eq_bind₁] <;> rfl
private lemma polyRevDeriv_comp {A B D : PolyCat R} (f : A ⟶ B) (g : B ⟶ D) :
    polyRevDeriv (f ≫ g) =
      lift (fst A D) (lift (fst A D ≫ f) (snd A D)) ≫ (𝟙 A ⊗ₘ polyRevDeriv g) ≫ polyRevDeriv f := by
  refine hom_ext fun j ↦ ?_
  have hL : lift (fst A D) (lift (fst A D ≫ f) (snd A D)) ≫ (𝟙 A ⊗ₘ polyRevDeriv g) =
      lift (fst A D) (lift (fst A D ≫ f) (snd A D) ≫ polyRevDeriv g) := by ext <;> simp
  rw [← Category.assoc, hL, comp_poly]
  change (∑ k : Fin D.arity, rename (Fin.castAdd D.arity) (pderiv j (bind₁ f.poly (g.poly k))) *
      MvPolynomial.X (Fin.natAdd A.arity k)) =
    bind₁ (lift (fst A D) (lift (fst A D ≫ f) (snd A D) ≫ polyRevDeriv g)).poly
      (∑ i : Fin B.arity, rename (Fin.castAdd B.arity) (pderiv j (f.poly i)) *
        MvPolynomial.X (Fin.natAdd A.arity i))
  rw [bind₁_lift_sum_mul_X]; simp only [pderiv_bind₁, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_poly, polyRevDeriv, bind₁_lift_sum_mul_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : bind₁ (fst A D).poly (pderiv j (f.poly i)) =
      rename (Fin.castAdd D.arity) (pderiv j (f.poly i)) :=
    DFunLike.congr_fun (MvPolynomial.rename_eq_aeval (Fin.castAdd D.arity)).symm _
  have h2 : bind₁ (fst A D ≫ f).poly (pderiv i (g.poly k)) =
      rename (Fin.castAdd D.arity) (bind₁ f.poly (pderiv i (g.poly k))) := by
    rw [MvPolynomial.rename_bind₁]
    exact congrArg (fun h ↦ bind₁ h (pderiv i (g.poly k))) (funext fun m ↦ fst_comp_poly f m)
  rw [h1, h2, snd_poly]; ring
private lemma polyRevDeriv_linear_snd {A B : PolyCat R} (f : A ⟶ B) :
    lift (𝟙 A ⊗ₘ fst A B) ((0 : A ⟶ A) ⊗ₘ snd A B) ≫ ((inlCart A B ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (A ⊗ B)) ≫
        polyRevDeriv (polyRevDeriv (polyRevDeriv f)) ≫ snd (A ⊗ B) A =
      (𝟙 A ⊗ₘ snd A B) ≫ polyRevDeriv f := by
  have hS : lift (𝟙 A ⊗ₘ fst A B) ((0 : A ⟶ A) ⊗ₘ snd A B) ≫ ((inlCart A B ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (A ⊗ B)) =
      lift ((𝟙 A ⊗ₘ fst A B) ≫ (inlCart A B ⊗ₘ 𝟙 A)) ((0 : A ⟶ A) ⊗ₘ snd A B) := by ext <;> simp
  have hR : 𝟙 A ⊗ₘ snd A B = lift (fst A (A ⊗ B)) (snd A (A ⊗ B) ≫ snd A B) := by ext <;> simp
  rw [← Category.assoc (lift _ _) ((inlCart A B ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (A ⊗ B)), hS, hR]
  refine hom_ext fun j ↦ ?_
  rw [comp_poly _ (polyRevDeriv (polyRevDeriv (polyRevDeriv f)) ≫ snd (A ⊗ B) A),
    polyRevDeriv_polyRevDeriv_snd (polyRevDeriv f) j,
    comp_poly (lift (fst A (A ⊗ B)) _) (polyRevDeriv f)]
  have hL := bind₁_lift_sum_mul_X ((𝟙 A ⊗ₘ fst A B) ≫ (inlCart A B ⊗ₘ 𝟙 A))
    ((0 : A ⟶ A) ⊗ₘ snd A B) (fun m ↦ rename (Fin.castAdd A.arity)
      (pderiv m ((polyRevDeriv f).poly j)))
  have hRR := bind₁_lift_sum_mul_X (fst A (A ⊗ B)) (snd A (A ⊗ B) ≫ snd A B)
    (fun i ↦ pderiv j (f.poly i))
  refine hL.trans (Eq.trans ?_ hRR.symm); dsimp only [tensorObj_arity]
  rw [Fin.sum_univ_add, Finset.sum_eq_zero fun _ _ ↦ by simp, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_natAdd_polyRevDeriv, MvPolynomial.bind₁_rename, MvPolynomial.bind₁_rename,
    tensorHom_poly_natAdd, snd_poly, MvPolynomial.rename_X, comp_poly, snd_poly,
    MvPolynomial.bind₁_X_right, snd_poly]
  congr 1; refine congrArg (fun h ↦ bind₁ h (pderiv j (f.poly i))) (funext fun _ ↦ ?_)
  simp only [Function.comp_apply, comp_poly, tensorHom_poly_castAdd, inlCart_poly,
    Fin.addCases_left, MvPolynomial.rename_X, MvPolynomial.bind₁_X_right, id_poly, fst_poly]
private lemma polyRevDeriv_symm {A B : PolyCat R} (f : A ⟶ B) :
    (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫ polyRevDeriv (polyRevDeriv
      ((inlCart A B ⊗ₘ 𝟙 A) ≫ polyRevDeriv (polyRevDeriv f) ≫ snd A B)) ≫ snd (A ⊗ A) B =
    prodInterchange A A A A ≫ (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫ polyRevDeriv (polyRevDeriv
      ((inlCart A B ⊗ₘ 𝟙 A) ≫ polyRevDeriv (polyRevDeriv f) ≫ snd A B)) ≫ snd (A ⊗ A) B := by
  let df : A ⊗ A ⟶ B := (inlCart A B ⊗ₘ 𝟙 A) ≫ polyRevDeriv (polyRevDeriv f) ≫ snd A B
  let ddf : (A ⊗ A) ⊗ (A ⊗ A) ⟶ B :=
    (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫ polyRevDeriv (polyRevDeriv df) ≫ snd (A ⊗ A) B
  have hdf_cast (i : Fin B.arity) (k : Fin A.arity) : pderiv (Fin.castAdd A.arity k) (df.poly i) =
      ∑ j : Fin A.arity, rename (Fin.castAdd A.arity) (pderiv k (pderiv j (f.poly i))) *
        MvPolynomial.X (Fin.natAdd A.arity j) := by
    rw [polyCartDeriv_poly_aux f i, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp [Fin.ext_iff]; omega),
      mul_zero, add_zero, MvPolynomial.pderiv_rename (Fin.castAdd_injective A.arity A.arity)]
  have hdf_nat (i : Fin B.arity) (k : Fin A.arity) : pderiv (Fin.natAdd A.arity k) (df.poly i) =
      rename (Fin.castAdd A.arity) (pderiv k (f.poly i)) := by
    rw [polyCartDeriv_poly_aux f i]
    exact pderiv_natAdd_sum_rename_mul_X (fun j ↦ pderiv j (f.poly i)) k
  refine hom_ext fun i ↦ ?_; change ddf.poly i = (prodInterchange A A A A ≫ ddf).poly i
  rw [comp_poly (prodInterchange A A A A) ddf, polyCartDeriv_poly_aux df i, prodInterchange_def,
    bind₁_lift_sum_mul_X]
  dsimp only [tensorObj_arity]; rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hren (p : MvPolynomial (Fin A.arity) R) :
      bind₁ (fst A A ⊗ₘ fst A A).poly (rename (Fin.castAdd A.arity) p) =
        rename (Fin.castAdd (A.arity + A.arity)) (rename (Fin.castAdd A.arity) p) := by
    rw [MvPolynomial.rename_rename]
    exact bind₁_rename_eq_rename _ _ _ (funext fun _ ↦ by
      simp only [Function.comp_apply, tensorHom_poly_castAdd, fst_poly, MvPolynomial.rename_X]
      rfl) p
  simp only [hdf_cast, hdf_nat, map_sum, map_mul, MvPolynomial.rename_X, Finset.sum_mul,
    MvPolynomial.bind₁_X_right, tensorHom_poly_castAdd, tensorHom_poly_natAdd, fst_poly, snd_poly,
    hren]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.pderiv_comm k j (f.poly i)]; dsimp only [tensorObj_arity]; ring

/-- `PolyCat R` over any commutative semiring `R` is a `CartesianReverseDerivativeCategory`. -/
instance instCartesianReverseDerivativeCategory :
    CartesianReverseDerivativeCategory (PolyCat R) where
  revDeriv := polyRevDeriv
  revDeriv_add _ _ := hom_ext fun _ ↦ by
    simp only [polyRevDeriv, add_poly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  revDeriv_zero := hom_ext fun _ ↦ by simp [polyRevDeriv]
  lift_add_revDeriv _ _ _ _ := hom_ext fun _ ↦ by
    simp only [comp_poly, polyRevDeriv, bind₁_lift_sum_mul_X, add_poly, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  lift_zero_revDeriv _ _ := hom_ext fun _ ↦ by
    simp only [comp_poly, polyRevDeriv, bind₁_lift_sum_mul_X, zero_poly, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  revDeriv_id _ := hom_ext fun j ↦ by
    simp only [polyRevDeriv, id_poly, snd_poly]
    exact sum_rename_pderiv_X_mul id Function.injective_id j _ _
  revDeriv_fst A B := by exact polyRevDeriv_fst A B
  revDeriv_snd A B := by exact polyRevDeriv_snd A B
  revDeriv_lift f g := by exact polyRevDeriv_lift f g
  revDeriv_toUnit _ := hom_ext fun _ ↦ by simp [polyRevDeriv]
  revDeriv_comp f g := by exact polyRevDeriv_comp f g
  revDeriv_linear_snd f := by exact polyRevDeriv_linear_snd f
  revDeriv_symm f := by exact polyRevDeriv_symm f

/-- Explicit component formula for the formal partial reverse derivative `revDeriv P`. -/
@[simp, grind =] theorem revDeriv_poly {A B : PolyCat R} (P : A ⟶ B) (j : Fin A.arity) :
    (revDeriv P).poly j = ∑ i : Fin B.arity,
      rename (Fin.castAdd B.arity) (pderiv j (P.poly i)) * MvPolynomial.X (Fin.natAdd A.arity i) :=
  rfl
/-- Explicit component formula for the induced forward directional derivative `cartDeriv P`. -/
@[simp, grind =] theorem cartDeriv_poly {A B : PolyCat R} (P : A ⟶ B) (i : Fin B.arity) :
    (cartDeriv P).poly i = ∑ j : Fin A.arity,
      rename (Fin.castAdd A.arity) (pderiv j (P.poly i)) *
        MvPolynomial.X (Fin.natAdd A.arity j) := by
  rw [cartDeriv_eq_revDeriv]; exact polyCartDeriv_poly_aux P i
/-- Pointwise evaluation formula for `revDeriv P` on `(x, y)` via `Fin.addCases`. -/
@[simp] theorem Hom.eval_revDeriv {A B : PolyCat R} (P : A ⟶ B)
    (x : Fin A.arity → R) (y : Fin B.arity → R) :
    (revDeriv P).eval (Fin.addCases x y) =
      fun j ↦ ∑ i : Fin B.arity, MvPolynomial.eval x (pderiv j (P.poly i)) * y i := by
  have hx : (fun i ↦ Fin.addCases x y i) ∘ Fin.castAdd B.arity = x := funext fun _ ↦ by simp
  ext j; simp only [Hom.eval_apply, revDeriv_poly, map_sum, map_mul, MvPolynomial.eval_rename,
    MvPolynomial.eval_X, Fin.addCases_right, hx]
/-- Pointwise evaluation formula for `cartDeriv P` on `(x, dx)` via `Fin.addCases`. -/
@[simp] theorem Hom.eval_cartDeriv {A B : PolyCat R} (P : A ⟶ B) (x dx : Fin A.arity → R) :
    (cartDeriv P).eval (Fin.addCases x dx) =
      fun i ↦ ∑ j : Fin A.arity, MvPolynomial.eval x (pderiv j (P.poly i)) * dx j := by
  have hx : (fun i ↦ Fin.addCases x dx i) ∘ Fin.castAdd A.arity = x := funext fun _ ↦ by simp
  ext i; simp only [Hom.eval_apply, cartDeriv_poly, map_sum, map_mul, MvPolynomial.eval_rename,
    MvPolynomial.eval_X, Fin.addCases_right, hx]

/-! ### 5. Global elements, scalar ring equivalence, and univariate polynomials -/

/-- Componentwise commutative semiring structure on global elements `𝟙_ (PolyCat R) ⟶ A`. -/
instance instCommSemiringGlobal (A : PolyCat R) : CommSemiring (𝟙_ (PolyCat R) ⟶ A) :=
  { CartesianLeftAdditiveCategory.homMonoid (𝟙_ (PolyCat R)) A with
    one := ⟨1⟩, mul P Q := ⟨P.poly * Q.poly⟩, npow n P := ⟨P.poly ^ n⟩, natCast n := ⟨n⟩
    natCast_zero := Hom.ext (Nat.cast_zero (R := Fin A.arity → MvPolynomial (Fin 0) R))
    natCast_succ n := Hom.ext (Nat.cast_succ n), npow_zero _ := Hom.ext (pow_zero _)
    npow_succ n _ := Hom.ext (pow_succ _ n), one_mul _ := Hom.ext (one_mul _)
    mul_one _ := Hom.ext (mul_one _), mul_assoc _ _ _ := Hom.ext (mul_assoc _ _ _)
    mul_comm _ _ := Hom.ext (mul_comm _ _), zero_mul _ := Hom.ext (zero_mul _)
    mul_zero _ := Hom.ext (mul_zero _), left_distrib _ _ _ := Hom.ext (left_distrib _ _ _)
    right_distrib _ _ _ := Hom.ext (right_distrib _ _ _) }
/-- Definitional compatibility of `instCommSemiringGlobal` with `homMonoid`. -/
theorem instCommSemiringGlobal_toAddCommMonoid (A : PolyCat R) :
    (instCommSemiringGlobal A).toAddCommMonoid =
      CartesianLeftAdditiveCategory.homMonoid (𝟙_ (PolyCat R)) A := rfl
/-- Polynomial tuple of the multiplicative identity global element `1`. -/
@[simp, grind =] theorem one_poly (A : PolyCat R) : (1 : 𝟙_ (PolyCat R) ⟶ A).poly = 1 := rfl
/-- Polynomial tuple of the product of two global elements. -/
@[simp, grind =] theorem mul_poly {A : PolyCat R} (P Q : 𝟙_ (PolyCat R) ⟶ A) :
    (P * Q).poly = P.poly * Q.poly := rfl
/-- Polynomial tuple of a natural power of a global element. -/
@[simp, grind =] theorem pow_poly {A : PolyCat R} (P : 𝟙_ (PolyCat R) ⟶ A) (n : ℕ) :
    (P ^ n).poly = P.poly ^ n := rfl
/-- Polynomial tuple of a natural number cast as a global element. -/
@[simp, grind =] theorem natCast_poly (A : PolyCat R) (n : ℕ) :
    ((n : 𝟙_ (PolyCat R) ⟶ A)).poly = n := rfl
/-- Evaluating the multiplicative unit global element yields `1`. -/
@[simp] theorem Hom.eval_one (A : PolyCat R) (x : Fin (𝟙_ (PolyCat R)).arity → R) :
    (1 : 𝟙_ (PolyCat R) ⟶ A).eval x = 1 := by ext i; simp [Hom.eval_apply]
/-- Evaluating a product of global elements multiplies their values. -/
@[simp] theorem Hom.eval_mul {A : PolyCat R} (P Q : 𝟙_ (PolyCat R) ⟶ A)
    (x : Fin (𝟙_ (PolyCat R)).arity → R) :
    (P * Q).eval x = P.eval x * Q.eval x := by ext i; simp [Hom.eval_apply]

private lemma C_eval_finZero (p : MvPolynomial (Fin 0) R) :
    MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) = p := by
  nth_rw 1 [MvPolynomial.eq_C_of_isEmpty p]
  rw [MvPolynomial.eval_C, ← MvPolynomial.eq_C_of_isEmpty]

/-- Ring equivalence identifying global elements `𝟙_ (PolyCat R) ⟶ A` with `Fin A.arity → R`. -/
@[expose] def globalRingEquiv (A : PolyCat R) : (𝟙_ (PolyCat R) ⟶ A) ≃+* (Fin A.arity → R) :=
  { toFun := fun P ↦ P.eval Fin.elim0, invFun := fun v ↦ ⟨fun i ↦ MvPolynomial.C (v i)⟩
    left_inv := fun P ↦ by exact hom_ext fun i ↦ C_eval_finZero (P.poly i)
    right_inv := fun v ↦ funext fun i ↦ MvPolynomial.eval_C (v i)
    map_mul' := fun P Q ↦ Hom.eval_mul P Q Fin.elim0
    map_add' := fun P Q ↦ Hom.eval_add P Q Fin.elim0 }
/-- Forward evaluation formula for `PolyCat.globalRingEquiv`. -/
@[grind =] theorem globalRingEquiv_apply (A : PolyCat R) (P : 𝟙_ (PolyCat R) ⟶ A) :
    globalRingEquiv A P = P.eval Fin.elim0 := rfl
/-- Component polynomial of `(globalRingEquiv A).symm v`. -/
@[simp, grind =] theorem globalRingEquiv_symm_poly (A : PolyCat R) (v : Fin A.arity → R)
    (i : Fin A.arity) : ((globalRingEquiv A).symm v).poly i = MvPolynomial.C (v i) := rfl
/-- Evaluating `(globalRingEquiv A).symm v` returns `v`. -/
@[simp] theorem Hom.eval_globalRingEquiv_symm (A : PolyCat R) (v : Fin A.arity → R)
    (x : Fin (𝟙_ (PolyCat R)).arity → R) :
    ((globalRingEquiv A).symm v).eval x = v := by ext i; simp [Hom.eval_apply]
/-- Postcomposing a global element `c` with `P : A ⟶ B` evaluates `P` at `globalRingEquiv A c`. -/
theorem globalRingEquiv_comp {A B : PolyCat R} (c : 𝟙_ (PolyCat R) ⟶ A) (P : A ⟶ B) :
    globalRingEquiv B (c ≫ P) = P.eval (globalRingEquiv A c) := by simp [globalRingEquiv_apply]
/-- Additive equivalence identifying global elements `𝟙_ (PolyCat R) ⟶ A` with `Fin A.arity → R`. -/
@[expose] def globalEquiv (A : PolyCat R) : (𝟙_ (PolyCat R) ⟶ A) ≃+ (Fin A.arity → R) :=
  (globalRingEquiv A).toAddEquiv
/-- Forward evaluation formula for `PolyCat.globalEquiv`. -/
theorem globalEquiv_apply (A : PolyCat R) (P : 𝟙_ (PolyCat R) ⟶ A) :
    globalEquiv A P = P.eval Fin.elim0 := rfl
/-- Inverse evaluation formula for `PolyCat.globalEquiv`. -/
theorem globalEquiv_symm_apply (A : PolyCat R) (v : Fin A.arity → R) :
    (globalEquiv A).symm v = (globalRingEquiv A).symm v := rfl
/-- Ring equivalence identifying scalar global elements `𝟙_ (PolyCat R) ⟶ ⟨1⟩` with `R`. -/
@[expose] def scalarRingEquiv : (𝟙_ (PolyCat R) ⟶ (⟨1⟩ : PolyCat R)) ≃+* R :=
  (globalRingEquiv (⟨1⟩ : PolyCat R)).trans (RingEquiv.piUnique fun _ : Fin 1 ↦ R)
/-- Forward evaluation formula for `PolyCat.scalarRingEquiv`. -/
theorem scalarRingEquiv_apply (P : 𝟙_ (PolyCat R) ⟶ (⟨1⟩ : PolyCat R)) :
    scalarRingEquiv P = P.eval Fin.elim0 0 := rfl
/-- Component polynomial of `scalarRingEquiv.symm r`. -/
@[simp] theorem scalarRingEquiv_symm_poly (r : R) (i : Fin 1) :
    (scalarRingEquiv.symm r).poly i = MvPolynomial.C r := rfl
/-- Evaluating `scalarRingEquiv.symm r` returns the constant tuple `fun _ ↦ r`. -/
@[simp] theorem Hom.eval_scalarRingEquiv_symm (r : R) (x : Fin (𝟙_ (PolyCat R)).arity → R) :
    (scalarRingEquiv.symm r).eval x = fun _ ↦ r := by ext i; simp [Hom.eval_apply]
/-- Additive equivalence between `((⟨1⟩ : PolyCat R) ⟶ ⟨1⟩)` and `Polynomial R`. -/
@[expose] def univariateEquiv : ((⟨1⟩ : PolyCat R) ⟶ ⟨1⟩) ≃+ Polynomial R :=
  { toFun := fun P ↦ MvPolynomial.uniqueAlgEquiv R (Fin 1) (P.poly 0)
    invFun := fun q ↦ ⟨fun _ ↦ (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm q⟩
    left_inv := fun P ↦ hom_ext fun i ↦ by
      rw [Subsingleton.elim i 0]; exact (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm_apply_apply _
    right_inv := (MvPolynomial.uniqueAlgEquiv R (Fin 1)).apply_symm_apply
    map_add' := fun P Q ↦ map_add (MvPolynomial.uniqueAlgEquiv R (Fin 1)) (P.poly 0) (Q.poly 0) }
/-- Component polynomial of `univariateEquiv.symm q`. -/
@[simp] theorem univariateEquiv_symm_poly (q : Polynomial R) (i : Fin 1) :
    (univariateEquiv.symm q).poly i = (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm q := rfl
/-- `univariateEquiv` sends the identity morphism on `⟨1⟩` to `Polynomial.X`. -/
@[simp] theorem univariateEquiv_id :
    univariateEquiv (𝟙 (⟨1⟩ : PolyCat R)) = Polynomial.X := by simp [univariateEquiv]
/-- `PolyCat.univariateEquiv` intertwines `Polynomial.eval` with `PolyCat.Hom.eval`. -/
theorem eval_univariateEquiv (P : (⟨1⟩ : PolyCat R) ⟶ ⟨1⟩) (v : Fin 1 → R) :
    (univariateEquiv P).eval (v 0) = P.eval v 0 :=
  MvPolynomial.eval₂_uniqueAlgEquiv (R := R) (σ := Fin 1) (f := P.poly 0) (φ := RingHom.id R)
    (a := v)
/-- Evaluating `univariateEquiv P` at `x : R` equals `P.eval (fun _ ↦ x) 0`. -/
@[simp] theorem eval_univariateEquiv_const (P : (⟨1⟩ : PolyCat R) ⟶ ⟨1⟩) (x : R) :
    (univariateEquiv P).eval x = P.eval (fun _ ↦ x) 0 := eval_univariateEquiv P (fun _ ↦ x)
/-- Evaluating `univariateEquiv.symm q` at `v` yields `fun _ ↦ q.eval (v 0)`. -/
@[simp] theorem Hom.eval_univariateEquiv_symm (q : Polynomial R) (v : Fin 1 → R) :
    (univariateEquiv.symm q).eval v = fun _ ↦ q.eval (v 0) := by
  ext i; rw [Subsingleton.elim i 0, ← eval_univariateEquiv, AddEquiv.apply_symm_apply]
/-- `PolyCat.univariateEquiv` transports `P ≫ Q` to univariate polynomial composition. -/
theorem univariateEquiv_comp (P Q : (⟨1⟩ : PolyCat R) ⟶ ⟨1⟩) :
    univariateEquiv (P ≫ Q) = (univariateEquiv Q).comp (univariateEquiv P) := by
  change MvPolynomial.uniqueAlgEquiv R (Fin 1) (bind₁ P.poly (Q.poly 0)) =
    (MvPolynomial.uniqueAlgEquiv R (Fin 1) (Q.poly 0)).comp (univariateEquiv P)
  induction Q.poly 0 using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, Polynomial.add_comp]
  | mul_X _ i h₁ =>
    rw [Subsingleton.elim i 0, map_mul, MvPolynomial.bind₁_X_right, map_mul, h₁, map_mul,
      Polynomial.mul_comp]; simp [univariateEquiv]

private lemma uniqueAlgEquiv_pderiv_zero (p : MvPolynomial (Fin 1) R) :
    MvPolynomial.uniqueAlgEquiv R (Fin 1) (pderiv 0 p) =
      (MvPolynomial.uniqueAlgEquiv R (Fin 1) p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | mul_X _ i h₁ =>
    rw [Subsingleton.elim i 0, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one,
      map_add, map_mul, h₁, map_mul, Polynomial.derivative_mul]; simp [add_comm]

/-- `PolyCat.univariateEquiv` intertwines `MvPolynomial.pderiv 0` with `Polynomial.derivative`. -/
theorem univariateEquiv_pderiv (P : (⟨1⟩ : PolyCat R) ⟶ ⟨1⟩) :
    MvPolynomial.uniqueAlgEquiv R (Fin 1) (pderiv 0 (P.poly 0)) =
      (univariateEquiv P).derivative := uniqueAlgEquiv_pderiv_zero (P.poly 0)
/-- Forward differentiation along unit tangent corresponds to `Polynomial.derivative`. -/
theorem univariateEquiv_cartDeriv (P : (⟨1⟩ : PolyCat R) ⟶ ⟨1⟩) :
    univariateEquiv (lift (𝟙 (⟨1⟩ : PolyCat R)) (toUnit (⟨1⟩ : PolyCat R) ≫ 1) ≫ cartDeriv P) =
      (univariateEquiv P).derivative := by
  change MvPolynomial.uniqueAlgEquiv R (Fin 1) _ = _
  rw [comp_poly, cartDeriv_poly, bind₁_lift_sum_mul_X, Fin.sum_univ_one]
  simp only [id_poly_eq, DFunLike.congr_fun MvPolynomial.bind₁_X_left, AlgHom.id_apply, comp_poly,
    one_poly, Pi.one_apply, map_one, mul_one]; exact uniqueAlgEquiv_pderiv_zero (P.poly 0)
/-- Reverse differentiation along unit cotangent corresponds to `Polynomial.derivative`. -/
theorem univariateEquiv_revDeriv (P : (⟨1⟩ : PolyCat R) ⟶ ⟨1⟩) :
    univariateEquiv (lift (𝟙 (⟨1⟩ : PolyCat R)) (toUnit (⟨1⟩ : PolyCat R) ≫ 1) ≫ revDeriv P) =
      (univariateEquiv P).derivative := by
  rw [← univariateEquiv_cartDeriv]; congr 1; refine hom_ext fun i ↦ ?_
  rw [Subsingleton.elim i 0, comp_poly, comp_poly, revDeriv_poly, cartDeriv_poly]
  simp only [Fin.sum_univ_one]

/-! ### 6. Matrix linear morphisms, characterization of `IsDiffLinear`, and linear dagger -/

/-- Homogeneous linear polynomial morphism `(⟨n⟩ : PolyCat R) ⟶ ⟨m⟩` associated to a matrix `M`. -/
@[expose] def ofMatrix {n m : ℕ} (M : Matrix (Fin m) (Fin n) R) : (⟨n⟩ : PolyCat R) ⟶ ⟨m⟩ :=
  ⟨fun i ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j⟩
/-- Component polynomial of `PolyCat.ofMatrix M`. -/
@[simp, grind =] theorem ofMatrix_poly {n m : ℕ} (M : Matrix (Fin m) (Fin n) R) (i : Fin m) :
    (ofMatrix M).poly i = ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j := rfl
/-- Evaluating `PolyCat.ofMatrix M` at `x` computes `M.mulVec x`. -/
@[simp] theorem Hom.eval_ofMatrix {n m : ℕ} (M : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    (ofMatrix M).eval x = M.mulVec x := by ext i; simp [Hom.eval_apply, Matrix.mulVec, dotProduct]
/-- The matrix representation `M ↦ PolyCat.ofMatrix M` is injective over any `CommSemiring R`. -/
theorem ofMatrix_injective {n m : ℕ} :
    Function.Injective (ofMatrix (R := R) (n := n) (m := m)) := by
  intro M₁ M₂ h; ext i j
  have hev := congrFun (congrArg (fun P : (⟨n⟩ : PolyCat R) ⟶ ⟨m⟩ ↦ P.eval (Pi.single j 1)) h) i
  simpa [Hom.eval_ofMatrix, Matrix.mulVec_single] using hev
/-- The zero matrix maps to the zero polynomial morphism. -/
@[simp] theorem ofMatrix_zero {n m : ℕ} :
    ofMatrix (0 : Matrix (Fin m) (Fin n) R) = 0 := hom_ext fun _ ↦ by simp
/-- `PolyCat.ofMatrix` preserves matrix addition. -/
theorem ofMatrix_add {n m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) R) :
    ofMatrix (M₁ + M₂) = ofMatrix M₁ + ofMatrix M₂ :=
  hom_ext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
/-- The identity matrix maps to the identity polynomial morphism. -/
@[simp] theorem ofMatrix_id (n : ℕ) :
    ofMatrix (1 : Matrix (Fin n) (Fin n) R) = 𝟙 (⟨n⟩ : PolyCat R) :=
  hom_ext fun _ ↦ by simp [Matrix.one_apply, apply_ite]
/-- Contravariant functoriality: `ofMatrix N ≫ ofMatrix M = ofMatrix (M * N)`. -/
theorem ofMatrix_comp {l m k : ℕ} (N : Matrix (Fin m) (Fin l) R) (M : Matrix (Fin k) (Fin m) R) :
    ofMatrix N ≫ ofMatrix M = ofMatrix (M * N) := hom_ext fun i ↦ by
  simp only [comp_poly, ofMatrix_poly, map_sum, map_mul, MvPolynomial.bind₁_C_right,
    MvPolynomial.bind₁_X_right, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← mul_assoc, ← MvPolynomial.C_mul]

private lemma pderiv_ofMatrix_poly {n m : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : pderiv j ((ofMatrix M).poly i) = MvPolynomial.C (M i j) := by
  rw [ofMatrix_poly, map_sum]
  refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
    (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
  · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (R := R) (σ := Fin n) hkj, mul_zero]
  · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]

/-- Every matrix polynomial morphism `ofMatrix M` is differential-linear. -/
@[simp] theorem isDiffLinear_ofMatrix {n m : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    IsDiffLinear (ofMatrix M) := by
  rw [isDiffLinear_iff]; refine hom_ext fun i ↦ ?_
  rw [cartDeriv_poly, snd_comp_poly]; simp only [pderiv_ofMatrix_poly]
  simp only [ofMatrix_poly, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]

private lemma bind₁_zero_eq_C_eval {n : ℕ} (q : MvPolynomial (Fin n) R) :
    bind₁ (0 : Fin n → MvPolynomial (Fin n) R) q = MvPolynomial.C (MvPolynomial.eval 0 q) := by
  induction q using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h₁ h₂ => simp [h₁, h₂] | mul_X _ _ _ => simp
private lemma coeff_linearForm {m : ℕ} (f : Fin m → R) (j : Fin m) :
    (∑ k : Fin m, MvPolynomial.C (f k) * MvPolynomial.X k).coeff (Finsupp.single j 1) = f j := by
  classical
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j
    (fun _ _ hk ↦ by simp [MvPolynomial.coeff_C_mul, hk])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]; simp [MvPolynomial.coeff_C_mul]

/-- **Characterization of differential-linear morphisms in `PolyCat R`**: `P : ⟨n⟩ ⟶ ⟨m⟩` is
differential-linear if and only if `P = PolyCat.ofMatrix M` for some matrix `M`. -/
theorem isDiffLinear_iff_exists_matrix {n m : ℕ} {P : (⟨n⟩ : PolyCat R) ⟶ ⟨m⟩} :
    IsDiffLinear P ↔ ∃ M : Matrix (Fin m) (Fin n) R, P = ofMatrix M := by
  refine ⟨fun hP ↦ ?_, fun ⟨M, hM⟩ ↦ hM ▸ isDiffLinear_ofMatrix M⟩
  have hcomp : inrCart (⟨n⟩ : PolyCat R) ⟨n⟩ ≫ cartDeriv P = P := by
    rw [hP.cartDeriv_eq, inrCart_snd_assoc]
  refine ⟨Matrix.of fun i j ↦ MvPolynomial.eval 0 (pderiv j (P.poly i)), hom_ext fun i ↦ ?_⟩
  have hi := congrArg (fun Q : (⟨n⟩ : PolyCat R) ⟶ ⟨m⟩ ↦ Q.poly i) hcomp.symm
  rw [comp_poly, inrCart_def, cartDeriv_poly, bind₁_lift_sum_mul_X] at hi
  simpa [ofMatrix_poly, bind₁_zero_eq_C_eval] using hi
/-- Unique matrix representation of differential-linear morphisms `(⟨n⟩ : PolyCat R) ⟶ ⟨m⟩`. -/
theorem isDiffLinear_iff_existsUnique_matrix {n m : ℕ} {P : (⟨n⟩ : PolyCat R) ⟶ ⟨m⟩} :
    IsDiffLinear P ↔ ∃! M : Matrix (Fin m) (Fin n) R, P = ofMatrix M := by
  rw [isDiffLinear_iff_exists_matrix]
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, hM, fun _ hM' ↦ ofMatrix_injective (hM'.symm.trans hM)⟩,
    fun ⟨M, hM, _⟩ ↦ ⟨M, hM⟩⟩
/-- Linear-form characterization of differential-linear polynomial morphisms. -/
theorem isDiffLinear_iff_linearForm {A B : PolyCat R} (P : A ⟶ B) :
    IsDiffLinear P ↔ ∀ i : Fin B.arity, P.poly i = ∑ j : Fin A.arity,
      MvPolynomial.C ((P.poly i).coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  cases A with | mk n => cases B with | mk m =>
  rw [isDiffLinear_iff_exists_matrix]
  refine ⟨fun ⟨M, hM⟩ i ↦ ?_, fun h ↦
    ⟨Matrix.of fun i j ↦ (P.poly i).coeff (Finsupp.single j 1), hom_ext h⟩⟩
  subst hM; rw [ofMatrix_poly]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_linearForm]
/-- The linear dagger of `PolyCat.ofMatrix M` is `PolyCat.ofMatrix M.transpose`. -/
@[simp] theorem linearDagger_ofMatrix {n m : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    linearDagger (ofMatrix M) = ofMatrix M.transpose := by
  rw [linearDagger_def, inrCart_def]; refine hom_ext fun j ↦ ?_
  rw [comp_poly, revDeriv_poly, bind₁_lift_sum_mul_X, ofMatrix_poly]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [pderiv_ofMatrix_poly, MvPolynomial.bind₁_C_right, id_poly, Matrix.transpose_apply]
end SemiringPoly

section RingPoly
variable {R : Type u} [CommRing R]

/-- Over a commutative ring `R`, `PolyCat R` is a `CartesianLeftAdditiveGroupCategory`. -/
instance instCartesianLeftAdditiveGroupCategory : CartesianLeftAdditiveGroupCategory (PolyCat R) :=
  { homNeg := fun _ _ ↦ ⟨fun P ↦ ⟨-P.poly⟩⟩, homSub := fun _ _ ↦ ⟨fun P Q ↦ ⟨P.poly - Q.poly⟩⟩
    homZSMul := fun _ _ ↦ ⟨fun z P ↦ ⟨z • P.poly⟩⟩
    sub_eq_add_neg := fun _ _ ↦ Hom.ext (sub_eq_add_neg _ _)
    neg_add_cancel := fun _ ↦ Hom.ext (neg_add_cancel _)
    zsmul_zero' := fun _ ↦ Hom.ext (zero_smul ℤ _)
    zsmul_succ' := fun n _ ↦ Hom.ext (SubNegMonoid.zsmul_succ' n _)
    zsmul_neg' := fun n _ ↦ Hom.ext (SubNegMonoid.zsmul_neg' n _) }
/-- Polynomial tuple of the negation of a morphism. -/
@[simp, grind =] theorem neg_poly {A B : PolyCat R} (P : A ⟶ B) : (-P).poly = -P.poly := rfl
/-- Polynomial tuple of the difference of two morphisms. -/
@[simp, grind =]
theorem sub_poly {A B : PolyCat R} (P Q : A ⟶ B) : (P - Q).poly = P.poly - Q.poly := rfl
/-- Polynomial tuple of an integer scalar multiple of a morphism. -/
@[simp, grind =]
theorem zsmul_poly {A B : PolyCat R} (z : ℤ) (P : A ⟶ B) : (z • P).poly = z • P.poly := rfl
/-- Evaluation commutes with morphism negation. -/
@[simp] theorem Hom.eval_neg {A B : PolyCat R} (P : A ⟶ B) (x : Fin A.arity → R) :
    (-P).eval x = -P.eval x := by ext i; simp [Hom.eval_apply]
/-- Evaluation distributes over morphism subtraction. -/
@[simp] theorem Hom.eval_sub {A B : PolyCat R} (P Q : A ⟶ B) (x : Fin A.arity → R) :
    (P - Q).eval x = P.eval x - Q.eval x := by ext i; simp [Hom.eval_apply]
/-- Evaluation commutes with integer scalar multiplication. -/
@[simp] theorem Hom.eval_zsmul {A B : PolyCat R} (z : ℤ) (P : A ⟶ B) (x : Fin A.arity → R) :
    (z • P).eval x = z • P.eval x := by ext i; simp [Hom.eval_apply]
/-- Componentwise commutative ring structure on global elements `𝟙_ (PolyCat R) ⟶ A`. -/
instance instCommRingGlobal (A : PolyCat R) : CommRing (𝟙_ (PolyCat R) ⟶ A) :=
  { instCommSemiringGlobal A,
    CartesianLeftAdditiveGroupCategory.homAddCommGroup (𝟙_ (PolyCat R)) A with
    intCast z := ⟨z⟩, intCast_ofNat n := Hom.ext (Int.cast_natCast n)
    intCast_negSucc n := Hom.ext (Int.cast_negSucc n) }
/-- Definitional compatibility of `instCommRingGlobal` with `homAddCommGroup`. -/
theorem instCommRingGlobal_toAddCommGroup (A : PolyCat R) :
    (instCommRingGlobal A).toAddCommGroup =
      CartesianLeftAdditiveGroupCategory.homAddCommGroup (𝟙_ (PolyCat R)) A := rfl
/-- Definitional compatibility of `instCommRingGlobal` with `instCommSemiringGlobal`. -/
theorem instCommRingGlobal_toCommSemiring (A : PolyCat R) :
    (instCommRingGlobal A).toCommSemiring = instCommSemiringGlobal A := rfl
/-- Polynomial tuple of an integer cast as a global element. -/
@[simp, grind =] theorem intCast_poly (A : PolyCat R) (z : ℤ) :
    ((z : 𝟙_ (PolyCat R) ⟶ A)).poly = z := rfl
/-- `PolyCat.ofMatrix` commutes with matrix negation over a commutative ring. -/
theorem ofMatrix_neg {n m : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    ofMatrix (-M) = -ofMatrix M := hom_ext fun _ ↦ by simp
/-- `PolyCat.ofMatrix` distributes over matrix subtraction over a commutative ring. -/
theorem ofMatrix_sub {n m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) R) :
    ofMatrix (M₁ - M₂) = ofMatrix M₁ - ofMatrix M₂ :=
  hom_ext fun _ ↦ by simp [sub_eq_add_neg, add_mul, Finset.sum_add_distrib]
end RingPoly

end PolyCat

/-! ### 7. Wide differential-linear subcategory, matrix category, equivalence, and PID limits -/

section DiffLinSubcategory
variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianDifferentialCategory C]

/-- The multiplicative `MorphismProperty` selecting differential-linear morphisms in `C`. -/
@[expose] def diffLinearProperty : MorphismProperty C := fun _ _ f ↦ IsDiffLinear f
variable {C} in
/-- Membership in `diffLinearProperty C` is equivalent to `IsDiffLinear`. -/
@[simp, grind =] theorem diffLinearProperty_iff {A B : C} (f : A ⟶ B) :
    diffLinearProperty C f ↔ IsDiffLinear f := Iff.rfl
/-- Identity morphisms belong to `diffLinearProperty C`. -/
instance instContainsIdentitiesDiffLinearProperty :
    (diffLinearProperty C).ContainsIdentities where id_mem A := IsDiffLinear.id A
/-- `diffLinearProperty C` is closed under morphism composition. -/
instance instIsStableUnderCompositionDiffLinearProperty :
    (diffLinearProperty C).IsStableUnderComposition where comp_mem _ _ hf hg := hf.comp hg
/-- `diffLinearProperty C` is a multiplicative morphism property, defining a wide subcategory. -/
instance instIsMultiplicativeDiffLinearProperty : (diffLinearProperty C).IsMultiplicative where
/-- The wide subcategory `DiffLinCat C` of differential-linear morphisms in `C`. -/
abbrev DiffLinCat := WideSubcategory (diffLinearProperty C)

namespace DiffLinCat
variable {C}

/-- Interpret an object `X : C` as an object of `DiffLinCat C`. -/
@[expose] def of (X : C) : DiffLinCat C := ⟨X⟩
/-- Underlying object of `DiffLinCat.of X` is `X`. -/
@[simp] theorem of_obj (X : C) : (of X).obj = X := rfl
/-- Morphisms in `DiffLinCat C` are equal if their underlying morphisms in `C` are equal. -/
@[ext] theorem hom_ext {X Y : DiffLinCat C} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  InducedWideCategory.Hom.ext h
/-- The faithful forgetful functor from `DiffLinCat C` to `C`. -/
@[expose] def inclusion : DiffLinCat C ⥤ C := wideSubcategoryInclusion (diffLinearProperty C)
/-- Action of `DiffLinCat.inclusion` on objects. -/
@[simp] theorem inclusion_obj (X : DiffLinCat C) : (inclusion (C := C)).obj X = X.obj := rfl
/-- Action of `DiffLinCat.inclusion` on morphisms. -/
@[simp] theorem inclusion_map {X Y : DiffLinCat C} (f : X ⟶ Y) :
    (inclusion (C := C)).map f = f.hom := rfl
/-- Bundle a differential-linear morphism `f : X.obj ⟶ Y.obj` as a morphism in `DiffLinCat C`. -/
@[expose] def homMk {X Y : DiffLinCat C} (f : X.obj ⟶ Y.obj) (hf : IsDiffLinear f) : X ⟶ Y :=
  ⟨f, hf⟩
/-- Underlying morphism of `DiffLinCat.homMk f hf` is `f`. -/
@[simp] theorem homMk_hom {X Y : DiffLinCat C} (f : X.obj ⟶ Y.obj) (hf : IsDiffLinear f) :
    (homMk f hf).hom = f := rfl
/-- Chosen terminal limit cone on `DiffLinCat C` with tip `⟨𝟙_ C⟩`. -/
@[expose] def terminalLimitCone : LimitCone (Functor.empty.{0} (DiffLinCat C)) :=
  ⟨asEmptyCone ⟨𝟙_ C⟩, IsTerminal.ofUniqueHom
    (fun X ↦ ⟨toUnit X.obj, IsDiffLinear.toUnit X.obj⟩) (fun _ _ ↦ hom_ext (toUnit_unique _ _))⟩
/-- Chosen binary product limit cone on `DiffLinCat C` with tip `⟨X.obj ⊗ Y.obj⟩`. -/
@[expose] def binaryProductLimitCone (X Y : DiffLinCat C) : LimitCone (pair X Y) :=
  ⟨BinaryFan.mk (P := ⟨X.obj ⊗ Y.obj⟩) ⟨fst X.obj Y.obj, IsDiffLinear.fst _ _⟩
      ⟨snd X.obj Y.obj, IsDiffLinear.snd _ _⟩,
    BinaryFan.IsLimit.mk _ (fun f g ↦ ⟨lift f.hom g.hom, f.property.lift g.property⟩)
      (fun f g ↦ hom_ext (lift_fst f.hom g.hom)) (fun f g ↦ hom_ext (lift_snd f.hom g.hom))
      (fun f g m hf hg ↦ hom_ext <| CartesianMonoidalCategory.hom_ext m.hom (lift f.hom g.hom)
        (by simpa using congrArg InducedWideCategory.Hom.hom hf)
        (by simpa using congrArg InducedWideCategory.Hom.hom hg))⟩
/-- Chosen finite-product `CartesianMonoidalCategory` structure on `DiffLinCat C`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory (DiffLinCat C) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone
/-- Canonical braided monoidal structure on `DiffLinCat C` induced by its Cartesian product. -/
instance instBraidedCategory : BraidedCategory (DiffLinCat C) := .ofCartesianMonoidalCategory
/-- Canonical symmetric monoidal structure on `DiffLinCat C`. -/
instance instSymmetricCategory : SymmetricCategory (DiffLinCat C) := inferInstance

private lemma isDiffLinear_nsmul {A B : C} (n : ℕ) {f : A ⟶ B} (hf : IsDiffLinear f) :
    IsDiffLinear (n • f) :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [succ_nsmul]; exact ih.add hf) n

/-- `DiffLinCat C` inherits the `CartesianLeftAdditiveCategory` structure from `C`. -/
instance instCartesianLeftAdditiveCategory : CartesianLeftAdditiveCategory (DiffLinCat C) :=
  { homMonoid := fun _ _ ↦
      { zero := ⟨0, IsDiffLinear.zero _ _⟩, add f g := ⟨f.hom + g.hom, f.property.add g.property⟩
        nsmul n f := ⟨n • f.hom, by exact isDiffLinear_nsmul n f.property⟩
        add_assoc _ _ _ := hom_ext (add_assoc _ _ _), zero_add _ := hom_ext (zero_add _)
        add_zero _ := hom_ext (add_zero _), nsmul_zero _ := hom_ext (zero_smul ℕ _)
        nsmul_succ n _ := hom_ext (succ_nsmul _ n), add_comm _ _ := hom_ext (add_comm _ _) }
    comp_add := fun h f g ↦ hom_ext (CartesianLeftAdditiveCategory.comp_add h.hom f.hom g.hom)
    comp_zero := fun h ↦ hom_ext (CartesianLeftAdditiveCategory.comp_zero h.hom)
    add_fst := fun f g ↦ hom_ext (CartesianLeftAdditiveCategory.add_fst f.hom g.hom)
    zero_fst := hom_ext CartesianLeftAdditiveCategory.zero_fst
    add_snd := fun f g ↦ hom_ext (CartesianLeftAdditiveCategory.add_snd f.hom g.hom)
    zero_snd := hom_ext CartesianLeftAdditiveCategory.zero_snd }
/-- Underlying object of the monoidal unit in `DiffLinCat C`. -/
@[simp] theorem tensorUnit_obj : (𝟙_ (DiffLinCat C)).obj = 𝟙_ C := rfl
/-- Underlying object of the binary product `X ⊗ Y` in `DiffLinCat C`. -/
@[simp] theorem tensorObj_obj (X Y : DiffLinCat C) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl
/-- Underlying morphism of `fst X Y` in `DiffLinCat C`. -/
@[simp] theorem fst_hom (X Y : DiffLinCat C) : (fst X Y).hom = fst X.obj Y.obj := rfl
/-- Underlying morphism of `snd X Y` in `DiffLinCat C`. -/
@[simp] theorem snd_hom (X Y : DiffLinCat C) : (snd X Y).hom = snd X.obj Y.obj := rfl
/-- Underlying morphism of `lift f g` in `DiffLinCat C`. -/
@[simp] theorem lift_hom {T X Y : DiffLinCat C} (f : T ⟶ X) (g : T ⟶ Y) :
    (lift f g).hom = lift f.hom g.hom := rfl
/-- Underlying morphism of `f ⊗ₘ g` in `DiffLinCat C`. -/
@[simp] theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : DiffLinCat C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := by
  rw [← lift_fst_comp_snd_comp, lift_hom]; exact lift_fst_comp_snd_comp f.hom g.hom
/-- Underlying morphism of `0 : X ⟶ Y` in `DiffLinCat C`. -/
@[simp] theorem zero_hom (X Y : DiffLinCat C) : (0 : X ⟶ Y).hom = 0 := rfl
/-- Underlying morphism of `f + g` in `DiffLinCat C`. -/
@[simp] theorem add_hom {X Y : DiffLinCat C} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
/-- Underlying morphism of `inlCart X Y` in `DiffLinCat C`. -/
@[simp] theorem inlCart_hom (X Y : DiffLinCat C) : (inlCart X Y).hom = inlCart X.obj Y.obj := rfl
/-- Underlying morphism of `inrCart X Y` in `DiffLinCat C`. -/
@[simp] theorem inrCart_hom (X Y : DiffLinCat C) : (inrCart X Y).hom = inrCart X.obj Y.obj := rfl
/-- Composition in `DiffLinCat C` distributes over addition on the left. -/
@[reassoc, simp] theorem add_comp {X Y Z : DiffLinCat C} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    (f + g) ≫ h = f ≫ h + g ≫ h := hom_ext (h.property.add_comp f.hom g.hom)
/-- Composition with zero on the left in `DiffLinCat C` vanishes. -/
@[reassoc, simp] theorem zero_comp {X Y Z : DiffLinCat C} (h : Y ⟶ Z) :
    (0 : X ⟶ Y) ≫ h = 0 := hom_ext h.property.zero_comp

section Dagger
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
  [CartesianLeftAdditiveCategory D] [CartesianReverseDerivativeCategory D]

/-- The canonical dagger involution `f ↦ f†` on morphisms in `DiffLinCat D`. -/
@[expose] def dagger {X Y : DiffLinCat D} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨linearDagger f.hom, isDiffLinear_linearDagger f.hom⟩
/-- Underlying morphism of `DiffLinCat.dagger f` is `linearDagger f.hom`. -/
@[simp] theorem dagger_hom {X Y : DiffLinCat D} (f : X ⟶ Y) :
    (dagger f).hom = linearDagger f.hom := rfl
/-- `dagger` fixes identity morphisms. -/
@[simp] theorem dagger_id (X : DiffLinCat D) : dagger (𝟙 X) = 𝟙 X := hom_ext (linearDagger_id _)
/-- `dagger` is contravariantly functorial on morphisms in `DiffLinCat D`. -/
@[simp] theorem dagger_comp {X Y Z : DiffLinCat D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dagger (f ≫ g) = dagger g ≫ dagger f := hom_ext (linearDagger_comp f.property g.property)
/-- `dagger` is involutive on `DiffLinCat D`. -/
@[simp] theorem dagger_dagger {X Y : DiffLinCat D} (f : X ⟶ Y) : dagger (dagger f) = f :=
  hom_ext (linearDagger_linearDagger f.property)
/-- `dagger` sends zero morphisms to zero morphisms. -/
@[simp] theorem dagger_zero (X Y : DiffLinCat D) : dagger (0 : X ⟶ Y) = 0 :=
  hom_ext linearDagger_zero
/-- `dagger` distributes over morphism addition. -/
@[simp] theorem dagger_add {X Y : DiffLinCat D} (f g : X ⟶ Y) :
    dagger (f + g) = dagger f + dagger g := hom_ext (linearDagger_add f.hom g.hom)
/-- `dagger (fst X Y) = inlCart X Y` in `DiffLinCat D`. -/
@[simp] theorem dagger_fst (X Y : DiffLinCat D) :
    dagger (fst X Y) = inlCart X Y := hom_ext (by simp [linearDagger_def])
/-- `dagger (snd X Y) = inrCart X Y` in `DiffLinCat D`. -/
@[simp] theorem dagger_snd (X Y : DiffLinCat D) :
    dagger (snd X Y) = inrCart X Y := hom_ext (by simp [linearDagger_def])
/-- `dagger (inlCart X Y) = fst X Y` in `DiffLinCat D`. -/
@[simp] theorem dagger_inlCart (X Y : DiffLinCat D) :
    dagger (inlCart X Y) = fst X Y := hom_ext (by simp [linearDagger_def])
/-- `dagger (inrCart X Y) = snd X Y` in `DiffLinCat D`. -/
@[simp] theorem dagger_inrCart (X Y : DiffLinCat D) :
    dagger (inrCart X Y) = snd X Y := hom_ext (by simp [linearDagger_def])
/-- `dagger` commutes with Cartesian products `f ⊗ₘ g` in `DiffLinCat D`. -/
@[simp] theorem dagger_tensorHom {X₁ Y₁ X₂ Y₂ : DiffLinCat D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g := hom_ext (by simp [linearDagger_tensorHom])
end Dagger

end DiffLinCat
end DiffLinSubcategory

section FinMatrixCategory

/-- Concrete category of finite-rank free modules over `R` with matrices as morphisms. -/
@[ext] structure FinMatrixCat (R : Type u) : Type where
  /-- Rank (number of basis coordinates) of the object. -/
  dim : ℕ

namespace FinMatrixCat

/-- Construct an object of `FinMatrixCat R` from a natural-number dimension `n`. -/
@[expose] def of (R : Type u) (n : ℕ) : FinMatrixCat R := ⟨n⟩
/-- Coordinate dimension of `FinMatrixCat.of R n` is `n`. -/
@[simp] theorem of_dim (R : Type u) (n : ℕ) : (of R n).dim = n := rfl

section Semiring
variable {R : Type u} [CommSemiring R]

/-- Category structure on `FinMatrixCat R` with `A ≫ B = B * A`. -/
instance instCategory : Category.{u} (FinMatrixCat R) :=
  { Hom := fun X Y ↦ Matrix (Fin Y.dim) (Fin X.dim) R, id := fun X ↦ (1 : Matrix (Fin X.dim) _ R)
    comp := fun A B ↦ B * A, id_comp := Matrix.mul_one, comp_id := Matrix.one_mul
    assoc := fun A B D ↦ (Matrix.mul_assoc D B A).symm }

/-- Block-row first projection matrix `[I_m  0]` for binary products in `FinMatrixCat R`. -/
@[expose] def projLeft (X Y : FinMatrixCat R) : Matrix (Fin X.dim) (Fin (X.dim + Y.dim)) R :=
  Matrix.submatrix (1 : Matrix (Fin (X.dim + Y.dim)) (Fin (X.dim + Y.dim)) R)
    (Fin.castAdd Y.dim) id
/-- Block-row second projection matrix `[0  I_n]` for binary products in `FinMatrixCat R`. -/
@[expose] def projRight (X Y : FinMatrixCat R) : Matrix (Fin Y.dim) (Fin (X.dim + Y.dim)) R :=
  Matrix.submatrix (1 : Matrix (Fin (X.dim + Y.dim)) (Fin (X.dim + Y.dim)) R)
    (Fin.natAdd X.dim) id
/-- Vertical block-stacking matrix `⟨A, B⟩` for binary product pairing in `FinMatrixCat R`. -/
@[expose] def pairLift {W X Y : FinMatrixCat R}
    (A : Matrix (Fin X.dim) (Fin W.dim) R) (B : Matrix (Fin Y.dim) (Fin W.dim) R) :
    Matrix (Fin (X.dim + Y.dim)) (Fin W.dim) R := Matrix.of (Fin.addCases A B)

private lemma submatrix_id_one_mul {m n p : ℕ} (f : Fin m → Fin n)
    (M : Matrix (Fin n) (Fin p) R) (i : Fin m) (l : Fin p) :
    (Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) f id * M) i l = M (f i) l := by
  change ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) R) (f i) k * M k l = M (f i) l
  rw [Finset.sum_eq_single (f i) (fun _ _ hk ↦ by rw [Matrix.one_apply_ne hk.symm, zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

variable (R) in
/-- Chosen terminal limit cone `(of R 0)` in `FinMatrixCat R`. -/
@[expose] def terminalLimitCone : LimitCone (Functor.empty.{0} (FinMatrixCat R)) :=
  ⟨asEmptyCone ⟨0⟩, IsTerminal.ofUniqueHom (fun X ↦ (0 : Matrix (Fin 0) (Fin X.dim) R))
    (fun _ _ ↦ Matrix.ext fun i ↦ Fin.elim0 i)⟩
/-- Chosen binary product limit cone `(⟨X.dim + Y.dim⟩, projLeft X Y, projRight X Y)`. -/
@[expose] def binaryProductLimitCone (X Y : FinMatrixCat R) : LimitCone (pair X Y) :=
  ⟨BinaryFan.mk (projLeft X Y : (⟨X.dim + Y.dim⟩ : FinMatrixCat R) ⟶ X)
      (projRight X Y : (⟨X.dim + Y.dim⟩ : FinMatrixCat R) ⟶ Y),
    BinaryFan.IsLimit.mk _ (fun A B ↦ pairLift A B)
      (fun _ _ ↦ by
        exact Matrix.ext fun i l ↦ (submatrix_id_one_mul _ _ i l).trans
          (congrFun (Fin.addCases_left (motive := fun _ ↦ Fin _ → R) i) l))
      (fun _ _ ↦ by
        exact Matrix.ext fun j l ↦ (submatrix_id_one_mul _ _ j l).trans
          (congrFun (Fin.addCases_right (motive := fun _ ↦ Fin _ → R) j) l))
      (fun {T} A B M hL hR ↦ by
        let M' : Matrix (Fin (X.dim + Y.dim)) (Fin T.dim) R := M
        refine Matrix.ext fun k l ↦ ?_; cases k using Fin.addCases with
        | left i =>
          have h : (projLeft X Y * M') i l = A i l := congrFun (congrFun hL i) l
          rw [projLeft, submatrix_id_one_mul] at h
          exact h.trans (congrFun (Fin.addCases_left (motive := fun _ ↦ Fin _ → R) i) l).symm
        | right j =>
          have h : (projRight X Y * M') j l = B j l := congrFun (congrFun hR j) l
          rw [projRight, submatrix_id_one_mul] at h
          exact h.trans (congrFun (Fin.addCases_right (motive := fun _ ↦ Fin _ → R) j) l).symm)⟩
/-- Cartesian monoidal structure on `FinMatrixCat R`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory (FinMatrixCat R) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts (terminalLimitCone R) binaryProductLimitCone
/-- Dimension of the monoidal unit in `FinMatrixCat R` is `0`. -/
@[simp] theorem tensorUnit_dim : (𝟙_ (FinMatrixCat R)).dim = 0 := rfl
/-- Dimension of the binary product `X ⊗ Y` in `FinMatrixCat R` is `X.dim + Y.dim`. -/
@[simp] theorem tensorObj_dim (X Y : FinMatrixCat R) : (X ⊗ Y).dim = X.dim + Y.dim := rfl
/-- `CartesianLeftAdditiveCategory` structure on `FinMatrixCat R` via matrix addition. -/
instance instCartesianLeftAdditiveCategory : CartesianLeftAdditiveCategory (FinMatrixCat R) :=
  { homMonoid := fun X Y ↦ (inferInstance : AddCommMonoid (Matrix (Fin Y.dim) (Fin X.dim) R))
    comp_add := fun h f g ↦ Matrix.add_mul f g h, comp_zero := fun h ↦ Matrix.zero_mul h
    add_fst := fun f g ↦ Matrix.mul_add (projLeft _ _) f g, zero_fst := Matrix.mul_zero _
    add_snd := fun f g ↦ Matrix.mul_add (projRight _ _) f g, zero_snd := Matrix.mul_zero _ }
/-- Matrix transpose viewed as a contravariant morphism operation `(X ⟶ Y) → (Y ⟶ X)`. -/
@[expose] def tr {X Y : FinMatrixCat R} (A : X ⟶ Y) : Y ⟶ X := Matrix.transpose A
/-- Entry formula for `FinMatrixCat.tr A`. -/
@[grind =] theorem tr_apply {X Y : FinMatrixCat R} (A : X ⟶ Y) (i : Fin X.dim) (j : Fin Y.dim) :
    tr A i j = A j i := rfl
end Semiring
end FinMatrixCat
end FinMatrixCategory

namespace PolyCat

section MatrixEquivalence
variable (R : Type u) [CommSemiring R]

private lemma coeff_X_single_eq_one_apply {n : ℕ} (a b : Fin n) :
    (MvPolynomial.X a : MvPolynomial (Fin n) R).coeff (Finsupp.single b 1) =
      (1 : Matrix (Fin n) (Fin n) R) a b := by
  classical
  rw [MvPolynomial.coeff_X, Matrix.one_apply]; split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2
    have h := congrArg (fun f : Fin n →₀ ℕ ↦ f a) h1; by_contra hne; simp [hne] at h
  · subst h2; exact absurd rfl h1
  · rfl

/-- Functor extracting the Jacobian coefficient matrix `DiffLinCat (PolyCat R) ⥤ FinMatrixCat R`. -/
@[expose] def toFinMatrix : DiffLinCat (PolyCat R) ⥤ FinMatrixCat R where
  obj X := ⟨X.obj.arity⟩
  map P := Matrix.of fun i j ↦ (P.hom.poly i).coeff (Finsupp.single j 1)
  map_id X := by exact Matrix.ext fun i j ↦ coeff_X_single_eq_one_apply R i j
  map_comp P Q := Matrix.ext fun k j ↦ by
    classical
    change ((P.hom ≫ Q.hom).poly k).coeff (Finsupp.single j 1) =
      (Matrix.of (fun a b ↦ (Q.hom.poly a).coeff (Finsupp.single b 1)) *
        Matrix.of (fun a b ↦ (P.hom.poly a).coeff (Finsupp.single b 1))) k j
    rw [comp_poly, (isDiffLinear_iff_linearForm Q.hom).mp Q.property k, map_sum,
      MvPolynomial.coeff_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [MvPolynomial.coeff_C_mul]

variable {R}
/-- Object dimension of `(toFinMatrix R).obj X`. -/
@[simp] theorem toFinMatrix_obj_dim (X : DiffLinCat (PolyCat R)) :
    ((toFinMatrix R).obj X).dim = X.obj.arity := rfl
/-- Matrix entry formula for `(toFinMatrix R).map P`. -/
@[grind =] theorem toFinMatrix_map_apply {X Y : DiffLinCat (PolyCat R)} (P : X ⟶ Y)
    (i : Fin Y.obj.arity) (j : Fin X.obj.arity) :
    (toFinMatrix R).map P i j = (P.hom.poly i).coeff (Finsupp.single j 1) := rfl
variable (R) in
/-- Functor turning a matrix in `FinMatrixCat R` into a morphism in `DiffLinCat (PolyCat R)`. -/
@[expose] def ofFinMatrix : FinMatrixCat R ⥤ DiffLinCat (PolyCat R) where
  obj X := DiffLinCat.of ⟨X.dim⟩
  map A := DiffLinCat.homMk (ofMatrix A) (isDiffLinear_ofMatrix A)
  map_id X := DiffLinCat.hom_ext (ofMatrix_id X.dim)
  map_comp A B := DiffLinCat.hom_ext (ofMatrix_comp A B).symm
/-- Object dimension of `(ofFinMatrix R).obj X`. -/
@[simp] theorem ofFinMatrix_obj_dim (X : FinMatrixCat R) :
    ((ofFinMatrix R).obj X).obj.arity = X.dim := rfl
/-- Underlying polynomial morphism of `(ofFinMatrix R).map A` is `PolyCat.ofMatrix A`. -/
@[simp] theorem ofFinMatrix_map_hom {X Y : FinMatrixCat R} (A : X ⟶ Y) :
    ((ofFinMatrix R).map A).hom = ofMatrix A := rfl
variable (R) in
/-- Categorical equivalence `DiffLinCat (PolyCat R) ≌ FinMatrixCat R`. -/
@[expose] def linEquivFinMatrix : DiffLinCat (PolyCat R) ≌ FinMatrixCat R where
  functor := toFinMatrix R
  inverse := ofFinMatrix R
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} P ↦
    DiffLinCat.hom_ext <| hom_ext fun i ↦ by
      have hL : (P ≫ 𝟙 Y).hom.poly i = P.hom.poly i :=
        congrArg (fun f ↦ f.hom.poly i) (Category.comp_id P)
      have hR : (𝟙 X ≫ (ofFinMatrix R).map ((toFinMatrix R).map P)).hom.poly i =
          ((ofFinMatrix R).map ((toFinMatrix R).map P)).hom.poly i :=
        congrArg (fun f ↦ f.hom.poly i)
          (Category.id_comp ((ofFinMatrix R).map ((toFinMatrix R).map P)))
      exact hL.trans (((isDiffLinear_iff_linearForm P.hom).mp P.property i).trans hR.symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} A ↦ Matrix.ext fun i j ↦ by
    have hL : ((toFinMatrix R).map ((ofFinMatrix R).map A) ≫ 𝟙 Y) i j =
        (toFinMatrix R).map ((ofFinMatrix R).map A) i j :=
      congrFun (congrFun (Category.comp_id ((toFinMatrix R).map ((ofFinMatrix R).map A))) i) j
    have hR : (𝟙 X ≫ A) i j = A i j := congrFun (congrFun (Category.id_comp A) i) j
    exact hL.trans ((coeff_linearForm (A i) j).trans hR.symm)
  functor_unitIso_comp X := by
    have h : (toFinMatrix R).map (𝟙 X) ≫ 𝟙 ((toFinMatrix R).obj X) = 𝟙 ((toFinMatrix R).obj X) := by
      rw [(toFinMatrix R).map_id, Category.id_comp]
    exact h
/-- Forward functor of `linEquivFinMatrix R` is `toFinMatrix R`. -/
@[simp] theorem linEquivFinMatrix_functor : (linEquivFinMatrix R).functor = toFinMatrix R := rfl
/-- Inverse functor of `linEquivFinMatrix R` is `ofFinMatrix R`. -/
@[simp] theorem linEquivFinMatrix_inverse : (linEquivFinMatrix R).inverse = ofFinMatrix R := rfl
/-- `toFinMatrix R` preserves zero morphisms. -/
@[simp] theorem toFinMatrix_zero (X Y : DiffLinCat (PolyCat R)) :
    (toFinMatrix R).map (0 : X ⟶ Y) = 0 := Matrix.ext fun i j ↦ by
  let i' : Fin Y.obj.arity := i; let j' : Fin X.obj.arity := j
  change ((0 : X ⟶ Y).hom.poly i').coeff (Finsupp.single j' 1) = 0
  rw [DiffLinCat.zero_hom, zero_poly]; simp
/-- `toFinMatrix R` preserves morphism addition. -/
@[simp] theorem toFinMatrix_add {X Y : DiffLinCat (PolyCat R)} (P Q : X ⟶ Y) :
    (toFinMatrix R).map (P + Q) = (toFinMatrix R).map P + (toFinMatrix R).map Q :=
  Matrix.ext fun i j ↦ by
    let i' : Fin Y.obj.arity := i; let j' : Fin X.obj.arity := j
    change ((P + Q).hom.poly i').coeff (Finsupp.single j' 1) =
      (P.hom.poly i').coeff (Finsupp.single j' 1) + (Q.hom.poly i').coeff (Finsupp.single j' 1)
    rw [DiffLinCat.add_hom, add_poly, Pi.add_apply, AddMonoidAlgebra.coeff_add]; rfl
/-- `toFinMatrix R` intertwines `DiffLinCat.dagger` with matrix transposition `FinMatrixCat.tr`. -/
@[simp] theorem toFinMatrix_dagger {X Y : DiffLinCat (PolyCat R)} (P : X ⟶ Y) :
    (toFinMatrix R).map (DiffLinCat.dagger P) = FinMatrixCat.tr ((toFinMatrix R).map P) := by
  let M : Matrix (Fin Y.obj.arity) (Fin X.obj.arity) R := (toFinMatrix R).map P
  have hP : P.hom = ofMatrix M :=
    hom_ext fun i ↦ (isDiffLinear_iff_linearForm P.hom).mp P.property i
  have hdag : (DiffLinCat.dagger P).hom = ofMatrix M.transpose := by
    rw [DiffLinCat.dagger_hom, hP, linearDagger_ofMatrix]
  exact Matrix.ext fun j i ↦ by
    let j' : Fin X.obj.arity := j; let i' : Fin Y.obj.arity := i
    change ((DiffLinCat.dagger P).hom.poly j').coeff (Finsupp.single i' 1) = M i' j'
    rw [hdag, ofMatrix_poly, coeff_linearForm]; rfl
/-- `toFinMatrix R` maps the monoidal unit of `DiffLinCat (PolyCat R)` to `𝟙_ (FinMatrixCat R)`. -/
@[simp] theorem toFinMatrix_tensorUnit :
    (toFinMatrix R).obj (𝟙_ (DiffLinCat (PolyCat R))) = 𝟙_ (FinMatrixCat R) := rfl
/-- `toFinMatrix R` strictly preserves binary products on objects. -/
@[simp] theorem toFinMatrix_tensorObj (X Y : DiffLinCat (PolyCat R)) :
    (toFinMatrix R).obj (X ⊗ Y) = (toFinMatrix R).obj X ⊗ (toFinMatrix R).obj Y := rfl

private lemma toFinMatrix_prodLift_eq_id (X Y : DiffLinCat (PolyCat R)) :
    lift ((toFinMatrix R).map (fst X Y)) ((toFinMatrix R).map (snd X Y)) =
      𝟙 ((toFinMatrix R).obj X ⊗ (toFinMatrix R).obj Y) := by
  let A : Matrix (Fin X.obj.arity) (Fin (X.obj.arity + Y.obj.arity)) R :=
    (toFinMatrix R).map (fst X Y)
  let B : Matrix (Fin Y.obj.arity) (Fin (X.obj.arity + Y.obj.arity)) R :=
    (toFinMatrix R).map (snd X Y)
  change Matrix.of (Fin.addCases A B) = (1 : Matrix _ _ R)
  refine Matrix.ext fun k l ↦ ?_; cases k using Fin.addCases with
  | left i =>
    exact (congrFun (Fin.addCases_left (motive := fun _ ↦ Fin _ → R) i) l).trans
      (coeff_X_single_eq_one_apply R (Fin.castAdd Y.obj.arity i) l)
  | right j =>
    exact (congrFun (Fin.addCases_right (motive := fun _ ↦ Fin _ → R) j) l).trans
      (coeff_X_single_eq_one_apply R (Fin.natAdd X.obj.arity j) l)
/-- Canonical unitary comparison isomorphism `(toFinMatrix R).obj (X ⊗ Y) ≅ ...`. -/
@[expose] def toFinMatrixProdIso (X Y : DiffLinCat (PolyCat R)) :
    (toFinMatrix R).obj (X ⊗ Y) ≅ (toFinMatrix R).obj X ⊗ (toFinMatrix R).obj Y where
  hom := lift ((toFinMatrix R).map (fst X Y)) ((toFinMatrix R).map (snd X Y))
  inv := FinMatrixCat.tr (lift ((toFinMatrix R).map (fst X Y)) ((toFinMatrix R).map (snd X Y)))
  hom_inv_id := by
    let H : Matrix (Fin (X.obj.arity + Y.obj.arity)) (Fin (X.obj.arity + Y.obj.arity)) R :=
      lift ((toFinMatrix R).map (fst X Y)) ((toFinMatrix R).map (snd X Y))
    change Matrix.transpose H * H = 1
    rw [show H = 1 from toFinMatrix_prodLift_eq_id X Y, Matrix.transpose_one, Matrix.one_mul]
  inv_hom_id := by
    let H : Matrix (Fin (X.obj.arity + Y.obj.arity)) (Fin (X.obj.arity + Y.obj.arity)) R :=
      lift ((toFinMatrix R).map (fst X Y)) ((toFinMatrix R).map (snd X Y))
    change H * Matrix.transpose H = 1
    rw [show H = 1 from toFinMatrix_prodLift_eq_id X Y, Matrix.transpose_one, Matrix.one_mul]
/-- Unfolding formula for the inverse of `toFinMatrixProdIso` as matrix transpose. -/
theorem toFinMatrixProdIso_inv_eq_tr (X Y : DiffLinCat (PolyCat R)) :
    (toFinMatrixProdIso X Y).inv = FinMatrixCat.tr (toFinMatrixProdIso X Y).hom := rfl
/-- `toFinMatrixProdIso` intertwines `fst` with `(toFinMatrix R).map (fst X Y)`. -/
@[simp] theorem toFinMatrixProdIso_hom_fst (X Y : DiffLinCat (PolyCat R)) :
    (toFinMatrixProdIso X Y).hom ≫ fst ((toFinMatrix R).obj X) ((toFinMatrix R).obj Y) =
      (toFinMatrix R).map (fst X Y) := lift_fst _ _
/-- `toFinMatrixProdIso` intertwines `snd` with `(toFinMatrix R).map (snd X Y)`. -/
@[simp] theorem toFinMatrixProdIso_hom_snd (X Y : DiffLinCat (PolyCat R)) :
    (toFinMatrixProdIso X Y).hom ≫ snd ((toFinMatrix R).obj X) ((toFinMatrix R).obj Y) =
      (toFinMatrix R).map (snd X Y) := lift_snd _ _
/-- `toFinMatrix R` preserves binary product pairing `lift` up to `toFinMatrixProdIso`. -/
@[simp] theorem toFinMatrix_lift_comp {W X Y : DiffLinCat (PolyCat R)} (P : W ⟶ X) (Q : W ⟶ Y) :
    (toFinMatrix R).map (lift P Q) ≫ (toFinMatrixProdIso X Y).hom =
      lift ((toFinMatrix R).map P) ((toFinMatrix R).map Q) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, toFinMatrixProdIso_hom_fst, ← (toFinMatrix R).map_comp, lift_fst, lift_fst]
  · rw [Category.assoc, toFinMatrixProdIso_hom_snd, ← (toFinMatrix R).map_comp, lift_snd, lift_snd]
/-- `toFinMatrix R` preserves Cartesian monoidal products `P ⊗ₘ Q` up to `toFinMatrixProdIso`. -/
@[simp] theorem toFinMatrix_tensorHom_conj {X₁ Y₁ X₂ Y₂ : DiffLinCat (PolyCat R)}
    (P : X₁ ⟶ Y₁) (Q : X₂ ⟶ Y₂) :
    (toFinMatrixProdIso X₁ X₂).inv ≫ (toFinMatrix R).map (P ⊗ₘ Q) ≫
        (toFinMatrixProdIso Y₁ Y₂).hom = (toFinMatrix R).map P ⊗ₘ (toFinMatrix R).map Q := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, toFinMatrixProdIso_hom_fst, ← (toFinMatrix R).map_comp,
      tensorHom_fst, (toFinMatrix R).map_comp, ← toFinMatrixProdIso_hom_fst X₁ X₂,
      ← Category.assoc, Iso.inv_hom_id_assoc, tensorHom_fst]
  · rw [Category.assoc, Category.assoc, toFinMatrixProdIso_hom_snd, ← (toFinMatrix R).map_comp,
      tensorHom_snd, (toFinMatrix R).map_comp, ← toFinMatrixProdIso_hom_snd X₁ X₂,
      ← Category.assoc, Iso.inv_hom_id_assoc, tensorHom_snd]
/-- `toFinMatrix R` preserves `inlCart` up to `toFinMatrixProdIso`. -/
@[simp] theorem toFinMatrix_inlCart_comp (X Y : DiffLinCat (PolyCat R)) :
    (toFinMatrix R).map (inlCart X Y) ≫ (toFinMatrixProdIso X Y).hom =
      inlCart ((toFinMatrix R).obj X) ((toFinMatrix R).obj Y) := by
  rw [inlCart_def, toFinMatrix_lift_comp, (toFinMatrix R).map_id, toFinMatrix_zero, inlCart_def]
/-- `toFinMatrix R` preserves `inrCart` up to `toFinMatrixProdIso`. -/
@[simp] theorem toFinMatrix_inrCart_comp (X Y : DiffLinCat (PolyCat R)) :
    (toFinMatrix R).map (inrCart X Y) ≫ (toFinMatrixProdIso X Y).hom =
      inrCart ((toFinMatrix R).obj X) ((toFinMatrix R).obj Y) := by
  rw [inrCart_def, toFinMatrix_lift_comp, toFinMatrix_zero, (toFinMatrix R).map_id, inrCart_def]
/-- `toFinMatrix R` preserves all finite limits (and hence finite products). -/
instance instPreservesFiniteLimitsToFinMatrix : PreservesFiniteLimits (toFinMatrix R) :=
  ⟨fun _J ↦ let _ : (toFinMatrix R).IsEquivalence := (linEquivFinMatrix R).isEquivalence_functor
    inferInstance⟩
/-- `ofFinMatrix R` preserves zero morphisms. -/
@[simp] theorem ofFinMatrix_zero (X Y : FinMatrixCat R) :
    (ofFinMatrix R).map (0 : X ⟶ Y) = 0 := DiffLinCat.hom_ext ofMatrix_zero
/-- `ofFinMatrix R` preserves morphism addition. -/
@[simp] theorem ofFinMatrix_add {X Y : FinMatrixCat R} (A B : X ⟶ Y) :
    (ofFinMatrix R).map (A + B) = (ofFinMatrix R).map A + (ofFinMatrix R).map B :=
  DiffLinCat.hom_ext (ofMatrix_add A B)
/-- `ofFinMatrix R` intertwines matrix transposition `FinMatrixCat.tr` with `DiffLinCat.dagger`. -/
theorem ofFinMatrix_tr {X Y : FinMatrixCat R} (A : X ⟶ Y) :
    (ofFinMatrix R).map (FinMatrixCat.tr A) = DiffLinCat.dagger ((ofFinMatrix R).map A) :=
  DiffLinCat.hom_ext (linearDagger_ofMatrix A).symm
end MatrixEquivalence

end PolyCat

section PIDFiniteLimits
variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

private def finMatrixEqualizerCone {X Y : FinMatrixCat R} (A B : X ⟶ Y) :
    LimitCone (parallelPair A B) := by
  classical
  let A' : Matrix (Fin Y.dim) (Fin X.dim) R := A; let B' : Matrix (Fin Y.dim) (Fin X.dim) R := B
  let K : Submodule R (Fin X.dim → R) := LinearMap.ker (A' - B').mulVecLin
  obtain ⟨d, bK⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin X.dim)) K
  let pt : FinMatrixCat R := ⟨d⟩
  let ιLin : (Fin d → R) →ₗ[R] (Fin X.dim → R) := K.subtype.comp bK.equivFun.symm.toLinearMap
  let E' : Matrix (Fin X.dim) (Fin d) R := LinearMap.toMatrix' ιLin
  have hE_lin : E'.mulVecLin = ιLin := by rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hE_inj : Function.Injective ιLin := Subtype.val_injective.comp bK.equivFun.symm.injective
  have hcond : (E' : pt ⟶ X) ≫ A = (E' : pt ⟶ X) ≫ B := by
    change A' * E' = B' * E'; rw [← sub_eq_zero, ← Matrix.sub_mul]; apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_mul, hE_lin, Matrix.toLin'_apply',
      Matrix.mulVecLin_zero]; exact LinearMap.ext fun v ↦ (bK.equivFun.symm v).2
  have hsK (s : Fork A B) (v : Fin s.pt.dim → R) : s.ι.mulVecLin v ∈ K := by
    let sι : Matrix (Fin X.dim) (Fin s.pt.dim) R := s.ι
    rw [LinearMap.mem_ker]; change ((A' - B').mulVecLin ∘ₗ sι.mulVecLin) v = 0
    rw [← Matrix.mulVecLin_mul, Matrix.sub_mul, show A' * sι = B' * sι from s.condition,
      sub_self, Matrix.mulVecLin_zero, LinearMap.zero_apply]
  refine ⟨Fork.ofι (E' : pt ⟶ X) hcond, Fork.IsLimit.mk _ (fun s ↦ (LinearMap.toMatrix'
      (bK.equivFun.toLinearMap.comp (LinearMap.codRestrict K s.ι.mulVecLin (hsK s))) : s.pt ⟶ pt))
    (fun s ↦ by
      apply Matrix.toLin'.injective; change (E' * LinearMap.toMatrix' _).mulVecLin = s.ι.mulVecLin
      rw [Matrix.mulVecLin_mul, hE_lin, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, ιLin, LinearEquiv.coe_coe, bK.equivFun.symm_apply_apply]
        rfl)
    (fun s m hm ↦ by
      let m' : Matrix (Fin d) (Fin s.pt.dim) R := m
      let sι : Matrix (Fin X.dim) (Fin s.pt.dim) R := s.ι
      change m' = _; apply Matrix.toLin'.injective
      change Matrix.toLin' m' = Matrix.toLin' (LinearMap.toMatrix' _)
      rw [Matrix.toLin'_apply', Matrix.toLin'_toMatrix']; refine LinearMap.ext fun v ↦ hE_inj ?_
      have hv : ιLin (m'.mulVecLin v) = sι.mulVecLin v := by
        rw [← hE_lin]; change (E'.mulVecLin ∘ₗ m'.mulVecLin) v = _
        rw [← Matrix.mulVecLin_mul, show E' * m' = sι from hm]
      exact hv.trans (by change s.ι.mulVecLin v = _; simp [ιLin]))⟩
/-- Over a principal ideal domain `R`, `FinMatrixCat R` has all equalizers. -/
instance FinMatrixCat.instHasEqualizers : HasEqualizers (FinMatrixCat R) :=
  let _ : ∀ {X Y : FinMatrixCat R} (A B : X ⟶ Y), HasLimit (parallelPair A B) :=
    fun A B ↦ ⟨⟨finMatrixEqualizerCone A B⟩⟩
  hasEqualizers_of_hasLimit_parallelPair (FinMatrixCat R)
/-- Over a principal ideal domain `R`, `FinMatrixCat R` has all finite limits. -/
instance FinMatrixCat.instHasFiniteLimits : HasFiniteLimits (FinMatrixCat R) :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products
/-- Over a principal ideal domain `R`, `DiffLinCat (PolyCat R)` has all finite limits. -/
instance PolyCat.instHasFiniteLimitsDiffLinCat : HasFiniteLimits (DiffLinCat (PolyCat R)) :=
  ⟨fun _J ↦ let _ := (PolyCat.linEquivFinMatrix R).isEquivalence_functor
    Adjunction.hasLimitsOfShape_of_equivalence (PolyCat.linEquivFinMatrix R).functor⟩
end PIDFiniteLimits

/-! ### 8. Concrete nonlinear, positive-characteristic, bilinear, and integer benchmarks -/

namespace PolyCat
section Benchmarks
variable {R : Type u}
private lemma not_isDiffLinear_of_coeff_ne_zero [CommSemiring R] {m : ℕ}
    {P : (⟨m⟩ : PolyCat R) ⟶ ⟨1⟩} (h : IsDiffLinear P) (α : Fin m →₀ ℕ)
    (hα : ∀ j : Fin m, Finsupp.single j 1 ≠ α) (hc : (P.poly 0).coeff α ≠ 0) : False := by
  have hcoeff := congrArg (fun p : MvPolynomial (Fin m) R ↦ p.coeff α)
    ((isDiffLinear_iff_linearForm P).mp h 0)
  rw [MvPolynomial.coeff_sum] at hcoeff
  exact hc (hcoeff.trans (Finset.sum_eq_zero fun j _ ↦ by
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hα j]))

/-- Concrete differential-linear scaling morphism `x ↦ 2 x` on `(⟨1⟩ : PolyCat ℤ) ⟶ ⟨1⟩`. -/
theorem isDiffLinear_doubleInt :
    IsDiffLinear (ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℤ))) := isDiffLinear_ofMatrix _
/-- Squaring polynomial morphism `x ↦ x ^ 2` on `(⟨1⟩ : PolyCat R) ⟶ ⟨1⟩`. -/
@[expose] def sqPoly [CommSemiring R] : (⟨1⟩ : PolyCat R) ⟶ ⟨1⟩ := ⟨fun _ ↦ MvPolynomial.X 0 ^ 2⟩
/-- Component polynomial of `sqPoly`. -/
@[simp] theorem sqPoly_poly [CommSemiring R] (i : Fin 1) :
    (sqPoly (R := R)).poly i = MvPolynomial.X 0 ^ 2 := rfl
/-- Reverse derivative of `sqPoly` is `(x, y) ↦ 2 x y`. -/
theorem revDeriv_sqPoly [CommSemiring R] : revDeriv (sqPoly (R := R)) =
    ⟨fun _ ↦ (2 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R)⟩ :=
  hom_ext fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0; simp [Fin.castAdd, Fin.natAdd, map_ofNat]
/-- Forward derivative of `sqPoly` is `(x, v) ↦ 2 x v`. -/
theorem cartDeriv_sqPoly [CommSemiring R] : cartDeriv (sqPoly (R := R)) =
    ⟨fun _ ↦ (2 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R)⟩ :=
  hom_ext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; simp [Fin.castAdd, Fin.natAdd, map_ofNat]
/-- The linear dagger of `sqPoly` vanishes: `(sqPoly)† = 0`. -/
theorem linearDagger_sqPoly [CommSemiring R] : linearDagger (sqPoly (R := R)) = 0 :=
  hom_ext fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [linearDagger_def, inrCart_def, comp_poly, revDeriv_poly, bind₁_lift_sum_mul_X]; simp
/-- Over any nontrivial commutative semiring `R`, `sqPoly` is nonzero. -/
theorem sqPoly_ne_zero [CommSemiring R] [Nontrivial R] : sqPoly (R := R) ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun p : MvPolynomial (Fin 1) R ↦ p.coeff (Finsupp.single 0 2))
    (congrArg (fun P : (⟨1⟩ : PolyCat R) ⟶ ⟨1⟩ ↦ P.poly 0) h)
  simp [sqPoly_poly, MvPolynomial.coeff_X_pow] at h0
/-- Over any nontrivial commutative semiring `R`, `sqPoly` is not differential-linear. -/
theorem not_isDiffLinear_sqPoly [CommSemiring R] [Nontrivial R] :
    ¬ IsDiffLinear (sqPoly (R := R)) := fun hlin ↦
  not_isDiffLinear_of_coeff_ne_zero hlin (Finsupp.single 0 2)
    (fun j h ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp [Finsupp.ext_iff] at h)
    (by simp [sqPoly_poly, MvPolynomial.coeff_X_pow])
/-- Double linear dagger of `sqPoly` fails to recover `sqPoly` when `R` is nontrivial. -/
theorem linearDagger_linearDagger_sqPoly_ne_self [CommSemiring R] [Nontrivial R] :
    linearDagger (linearDagger (sqPoly (R := R))) ≠ sqPoly (R := R) := by
  rw [linearDagger_sqPoly, linearDagger_zero]; exact (sqPoly_ne_zero (R := R)).symm
/-- The univariate squaring morphism `x ↦ x ^ 2` on `(⟨1⟩ : PolyCat ℤ) ⟶ ⟨1⟩`. -/
@[expose] def sqHom : (⟨1⟩ : PolyCat ℤ) ⟶ ⟨1⟩ := sqPoly (R := ℤ)
/-- Negative benchmark: `sqHom` (`x ↦ x ^ 2`) in `PolyCat ℤ` is not differential-linear. -/
theorem not_isDiffLinear_sqHom : ¬ IsDiffLinear sqHom := not_isDiffLinear_sqPoly
/-- The inhomogeneous affine shift `x ↦ x + 1` on `(⟨1⟩ : PolyCat ℤ) ⟶ ⟨1⟩`. -/
@[expose] def affineShiftHom : (⟨1⟩ : PolyCat ℤ) ⟶ ⟨1⟩ := ⟨fun _ ↦ MvPolynomial.X 0 + 1⟩
/-- Negative benchmark: `affineShiftHom` (`x ↦ x + 1`) is not differential-linear. -/
theorem not_isDiffLinear_affineShiftHom : ¬ IsDiffLinear affineShiftHom := fun h ↦ by
  have h0 := congrFun (congrArg (fun P : (⟨1⟩ : PolyCat ℤ) ⟶ ⟨1⟩ ↦ P.eval 0)
    (h.zero_comp (X := (⟨1⟩ : PolyCat ℤ)))) 0
  simp [affineShiftHom, Hom.eval_apply] at h0
/-- Concrete non-symmetric `2 × 2` upper-triangular integer matrix. -/
@[expose] def upperTriMatInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i < j then 1 else 0
/-- The linear dagger of `ofMatrix upperTriMatInt` is distinct from `ofMatrix upperTriMatInt`. -/
theorem linearDagger_ofMatrix_upperTriMatInt_ne :
    linearDagger (ofMatrix upperTriMatInt : (⟨2⟩ : PolyCat ℤ) ⟶ ⟨2⟩) ≠ ofMatrix upperTriMatInt := by
  rw [linearDagger_ofMatrix]; intro h
  have h01 := congrFun (congrFun (ofMatrix_injective h) 0) 1; simp [upperTriMatInt] at h01
/-- Frobenius monomial morphism `x ↦ x ^ p` in `PolyCat (ZMod p)`. -/
@[expose] def frobeniusPoly (p : ℕ) : (⟨1⟩ : PolyCat (ZMod p)) ⟶ ⟨1⟩ :=
  ⟨fun _ ↦ MvPolynomial.X 0 ^ p⟩
/-- Component polynomial of `frobeniusPoly p`. -/
@[simp] theorem frobeniusPoly_poly (p : ℕ) (i : Fin 1) :
    (frobeniusPoly p).poly i = MvPolynomial.X 0 ^ p := rfl
private lemma pderiv_X_zero_pow_zmod (p : ℕ) :
    pderiv (0 : Fin 1) (MvPolynomial.X 0 ^ p : MvPolynomial (Fin 1) (ZMod p)) = 0 := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
    show (p : MvPolynomial (Fin 1) (ZMod p)) = MvPolynomial.C (p : ZMod p) from
      (map_natCast MvPolynomial.C p).symm, ZMod.natCast_self, map_zero, zero_mul]
private lemma single_one_ne_prime {p : ℕ} [hp : Fact (Nat.Prime p)] (j : Fin 1) :
    Finsupp.single j 1 ≠ Finsupp.single 0 p := fun heq ↦ by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have h := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq
  simp only [Finsupp.single_eq_same] at h; exact hp.out.ne_one h.symm
/-- Reverse derivative of the Frobenius morphism `x ↦ x ^ p` vanishes over `ZMod p`. -/
theorem revDeriv_frobeniusPoly (p : ℕ) : revDeriv (frobeniusPoly p) = 0 := hom_ext fun j ↦ by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [revDeriv_poly, zero_poly, Pi.zero_apply, Fin.sum_univ_one, frobeniusPoly_poly,
    pderiv_X_zero_pow_zmod, map_zero, zero_mul]
/-- Forward derivative of the Frobenius morphism `x ↦ x ^ p` vanishes over `ZMod p`. -/
theorem cartDeriv_frobeniusPoly (p : ℕ) : cartDeriv (frobeniusPoly p) = 0 := hom_ext fun i ↦ by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [cartDeriv_poly, zero_poly, Pi.zero_apply, Fin.sum_univ_one, frobeniusPoly_poly,
    pderiv_X_zero_pow_zmod, map_zero, zero_mul]
/-- For every prime `p`, `frobeniusPoly p` is not differential-linear. -/
theorem not_isDiffLinear_frobeniusPoly (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ¬ IsDiffLinear (frobeniusPoly p) := fun hlin ↦
  not_isDiffLinear_of_coeff_ne_zero hlin (Finsupp.single 0 p) (single_one_ne_prime (p := p))
    (by simp [frobeniusPoly_poly, MvPolynomial.coeff_X_pow])
/-- Perturbed Frobenius morphism `x ↦ x + x ^ p` in `PolyCat (ZMod p)`. -/
@[expose] def frobeniusAddIdPoly (p : ℕ) : (⟨1⟩ : PolyCat (ZMod p)) ⟶ ⟨1⟩ :=
  𝟙 (⟨1⟩ : PolyCat (ZMod p)) + frobeniusPoly p
/-- Component polynomial of `frobeniusAddIdPoly p`. -/
@[simp] theorem frobeniusAddIdPoly_poly (p : ℕ) (i : Fin 1) :
    (frobeniusAddIdPoly p).poly i = MvPolynomial.X 0 + MvPolynomial.X 0 ^ p := by
  obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
/-- Forward derivative of `x ↦ x + x ^ p` over `ZMod p` equals `snd`. -/
theorem cartDeriv_frobeniusAddIdPoly (p : ℕ) :
    cartDeriv (frobeniusAddIdPoly p) = snd (⟨1⟩ : PolyCat (ZMod p)) ⟨1⟩ := by
  change cartDeriv (𝟙 (⟨1⟩ : PolyCat (ZMod p)) + frobeniusPoly p) = _
  rw [cartDeriv_add, cartDeriv_id, cartDeriv_frobeniusPoly, add_zero]
/-- For every prime `p`, `x ↦ x + x ^ p` over `ZMod p` is not differential-linear. -/
theorem not_isDiffLinear_frobeniusAddIdPoly (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ¬ IsDiffLinear (frobeniusAddIdPoly p) := fun hlin ↦
  not_isDiffLinear_of_coeff_ne_zero hlin (Finsupp.single 0 p) (single_one_ne_prime (p := p)) (by
    rw [frobeniusAddIdPoly_poly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (single_one_ne_prime (p := p) 0 h)),
      ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne rfl)), zero_add]; exact one_ne_zero)
/-- Bilinear multiplication morphism `(x₀, x₁) ↦ x₀ * x₁` from `⟨2⟩` to `⟨1⟩`. -/
@[expose] def mulPoly [CommSemiring R] : (⟨2⟩ : PolyCat R) ⟶ ⟨1⟩ :=
  ⟨fun _ ↦ MvPolynomial.X 0 * MvPolynomial.X 1⟩
/-- Component polynomial of `mulPoly`. -/
@[simp] theorem mulPoly_poly [CommSemiring R] (i : Fin 1) :
    (mulPoly (R := R)).poly i = MvPolynomial.X 0 * MvPolynomial.X 1 := rfl
/-- First component of `revDeriv mulPoly` is `(x₀, x₁, y) ↦ x₁ * y`. -/
theorem revDeriv_mulPoly_zero [CommSemiring R] : (revDeriv (mulPoly (R := R))).poly 0 =
    (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) R) := by
  simp [revDeriv_poly, Fin.castAdd, Fin.natAdd]
/-- Second component of `revDeriv mulPoly` is `(x₀, x₁, y) ↦ x₀ * y`. -/
theorem revDeriv_mulPoly_one [CommSemiring R] : (revDeriv (mulPoly (R := R))).poly 1 =
    (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) R) := by
  simp [revDeriv_poly, Fin.castAdd, Fin.natAdd]
/-- Forward derivative of `mulPoly` is `((x₀, x₁), (v₀, v₁)) ↦ x₁ * v₀ + x₀ * v₁`. -/
theorem cartDeriv_mulPoly [CommSemiring R] : (cartDeriv (mulPoly (R := R))).poly 0 =
    (MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 :
      MvPolynomial (Fin 4) R) := by
  simp [cartDeriv_poly, Fin.sum_univ_two, Fin.castAdd, Fin.natAdd]
/-- First coordinate of `revDeriv (revDeriv mulPoly) ≫ fst` is `y * v₁`. -/
theorem revDeriv_revDeriv_mulPoly_fst_zero [CommSemiring R] :
    (revDeriv (revDeriv (mulPoly (R := R))) ≫ fst (⟨2⟩ : PolyCat R) ⟨1⟩).poly 0 =
      (MvPolynomial.X 2 * MvPolynomial.X 4 : MvPolynomial (Fin 5) R) := by
  rw [comp_poly, fst_poly, MvPolynomial.bind₁_X_right, revDeriv_poly, Fin.sum_univ_two,
    revDeriv_mulPoly_zero, revDeriv_mulPoly_one, show Fin.castAdd 1 (0 : Fin 2) = 0 from rfl]
  simp [Fin.castAdd, Fin.natAdd]
/-- Second coordinate of `revDeriv (revDeriv mulPoly) ≫ fst` is `y * v₀`. -/
theorem revDeriv_revDeriv_mulPoly_fst_one [CommSemiring R] :
    (revDeriv (revDeriv (mulPoly (R := R))) ≫ fst (⟨2⟩ : PolyCat R) ⟨1⟩).poly 1 =
      (MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 5) R) := by
  rw [comp_poly, fst_poly, MvPolynomial.bind₁_X_right, revDeriv_poly, Fin.sum_univ_two,
    revDeriv_mulPoly_zero, revDeriv_mulPoly_one, show Fin.castAdd 1 (1 : Fin 2) = 1 from rfl]
  simp [Fin.castAdd, Fin.natAdd]
/-- Over any nontrivial commutative semiring `R`, `mulPoly` is not differential-linear. -/
theorem not_isDiffLinear_mulPoly [CommSemiring R] [Nontrivial R] :
    ¬ IsDiffLinear (mulPoly (R := R)) := fun hlin ↦
  not_isDiffLinear_of_coeff_ne_zero hlin (Finsupp.single 0 1 + Finsupp.single 1 1)
    (fun j h ↦ by fin_cases j <;> simp [Finsupp.ext_iff] at h) (by
      rw [mulPoly_poly, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne rfl))]
      exact one_ne_zero)
end Benchmarks
end PolyCat
end PaperLib.CategoryTheory
