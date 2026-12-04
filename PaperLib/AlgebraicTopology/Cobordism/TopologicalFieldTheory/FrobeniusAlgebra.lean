module

public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.HandleOperator
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.KnotTheory.Khovanov.Frobenius

/-!
# Frobenius Coalgebra Handle Operators, Product Diagonalization, and the Khovanov Torus Formula

This module specializes two-dimensional topological field theory operators from abstract monoidal
categories to algebras equipped with coalgebra structures over a commutative semiring `R`, proves
direct-product Frobenius stability and additive surface-scalar diagonalization, and computes the
closed-surface partition scalars of the Khovanov dual-numbers Frobenius algebra `R[ε]`:

- The handle linear map (`PaperLib.Coalgebra.handleMap`), Euler element
  (`PaperLib.Coalgebra.eulerElem`), and genus-`g` closed-surface partition scalar
  (`PaperLib.Coalgebra.surfaceScalar`) of an `R`-algebra and `R`-coalgebra `A`.
- Nondegeneracy (`PaperLib.Coalgebra.IsFrobenius.isFrobeniusFunctional_counit`) and commutative
  symmetry (`PaperLib.Coalgebra.IsFrobenius.isSymmetricFrobeniusFunctional_counit`) of the counit
  of a Frobenius coalgebra, left and right Euler-multiplication identities and centrality
  (`PaperLib.Coalgebra.eulerElem_mem_center`), iterated handle-power and genus-addition formulas
  (`PaperLib.Coalgebra.surfaceScalar_eq_counit_eulerElem_pow`,
  `PaperLib.Coalgebra.surfaceScalar_add`), and concrete `PaperLib.ModuleCat` bridges to
  `PaperLib.CategoryTheory.handleOp`, `PaperLib.CategoryTheory.eulerHom`,
  `PaperLib.CategoryTheory.handlePow`, and `PaperLib.CategoryTheory.closedSurfaceInvariant`.
- Direct-product Frobenius coalgebras (`PaperLib.Prod.instCoalgebraIsFrobenius`), componentwise
  decomposition of `PaperLib.Coalgebra.handleMap` and `PaperLib.Coalgebra.eulerElem`, additive
  diagonalization of `PaperLib.Coalgebra.surfaceScalar`, and evaluations on `R` and `R × R`.
- Explicit handle map, nilpotent Euler element `2 * ε`, sphere (`0`), torus (`2`), and higher-genus
  (`0` for `g + 2`) surface scalars in `PaperLib.Khovanov`, together with the `ModuleCat ℚ`
  structural contrast between the special separable algebra `ℚ × ℚ` and the non-special
  non-separable Khovanov dual-numbers algebra `ℚ[ε]`.

## Main definitions

- `PaperLib.Coalgebra.handleMap`: handle linear map `μ ∘ Δ : A →ₗ[R] A` of an `R`-algebra and
  `R`-coalgebra `A`.
- `PaperLib.Coalgebra.eulerElem`: Euler element `W(1) = μ(Δ(1)) : A` of an `R`-algebra and
  `R`-coalgebra `A`.
- `PaperLib.Coalgebra.surfaceScalar`: genus-`g` closed-surface partition scalar `ε(W^g(1)) : R`.
- `PaperLib.Prod.instCoalgebraIsFrobenius`: direct-product Frobenius coalgebra instance on `A × B`.

## Main results

- `PaperLib.Coalgebra.IsFrobenius.isFrobeniusFunctional_counit`,
  `PaperLib.Coalgebra.IsFrobenius.isSymmetricFrobeniusFunctional_counit`,
  `PaperLib.Coalgebra.handleMap_apply_eq_mul_eulerElem`,
  `PaperLib.Coalgebra.handleMap_apply_eq_eulerElem_mul`, `PaperLib.Coalgebra.eulerElem_mem_center`,
  `PaperLib.Coalgebra.handleMap_pow_apply_eq_mul_pow`,
  `PaperLib.Coalgebra.handleMap_pow_apply_eq_pow_mul`, `PaperLib.Coalgebra.handleMap_pow_one`,
  `PaperLib.Coalgebra.surfaceScalar_eq_counit_eulerElem_pow`,
  `PaperLib.Coalgebra.surfaceScalar_add`: Frobenius counit functional, Euler centrality, and power
  formulas.
- `PaperLib.ModuleCat.handleOp_hom`, `PaperLib.ModuleCat.eulerHom_apply_one`,
  `PaperLib.ModuleCat.handlePow_hom`, `PaperLib.ModuleCat.closedSurfaceInvariant_apply_one`:
  module-category bridges to categorical cobordism operators.
- `PaperLib.Coalgebra.handleMap_prod_apply`, `PaperLib.Coalgebra.eulerElem_prod`,
  `PaperLib.Coalgebra.surfaceScalar_prod`, `PaperLib.Coalgebra.handleMap_self`,
  `PaperLib.Coalgebra.eulerElem_self`, `PaperLib.Coalgebra.surfaceScalar_self`,
  `PaperLib.Coalgebra.eulerElem_self_prod`, `PaperLib.Coalgebra.surfaceScalar_self_prod`:
  direct-product decomposition and split rank-`2` invariants.
- `PaperLib.Khovanov.handleMap_apply`, `PaperLib.Khovanov.handleMap_one`,
  `PaperLib.Khovanov.handleMap_eps`, `PaperLib.Khovanov.eulerElem_eq`,
  `PaperLib.Khovanov.eulerElem_sq`, `PaperLib.Khovanov.handleMap_sq`,
  `PaperLib.Khovanov.surfaceScalar_zero`, `PaperLib.Khovanov.surfaceScalar_one`,
  `PaperLib.Khovanov.surfaceScalar_add_two`, `PaperLib.Khovanov.isCommFrobeniusMonObj_khovanov`,
  `PaperLib.Khovanov.not_isSpecialFrobeniusMonObj_khovanov`,
  `PaperLib.Khovanov.ratProd_and_khovanov_contrast`: Khovanov dual-numbers surface invariants and
  `ℚ`-contrast with `ℚ × ℚ`.

## References

- L. Abrams, *Two-dimensional topological quantum field theories and Frobenius algebras*,
  J. Knot Theory Ramifications **5** (1996), no. 5, 569–587, `doi:10.1142/s0218216596000333`.
- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000), no. 3,
  359–426, `doi:10.1215/s0012-7094-00-10131-7`.
- J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, London Mathematical
  Society Student Texts, vol. 59, Cambridge University Press, 2004, ISBN `0-521-83267-5`,
  `doi:10.1017/cbo9780511615443`.

## Tags

`Frobenius algebra`, `Frobenius coalgebra`, `topological field theory`, `handle operator`,
`Euler element`, `Khovanov homology`, `dual numbers`
-/

public section

universe u

open scoped TensorProduct

/-! ### Handle linear map, Euler element, and genus-`g` partition scalar -/

section CoalgebraSection

open _root_.Coalgebra

namespace PaperLib.Coalgebra

section Defs

/-- The handle linear map $W_{R,A} = \mu_A \circ \Delta : A \to A$ of an $R$-algebra $A$ equipped
with an $R$-coalgebra structure. -/
@[expose]
def handleMap (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A] :
    A →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ comul

/-- Definitional unfolding of `PaperLib.Coalgebra.handleMap` as
`LinearMap.mul' R A ∘ₗ Coalgebra.comul`. -/
theorem handleMap_def (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A] :
    handleMap R A = LinearMap.mul' R A ∘ₗ comul :=
  rfl

/-- Evaluation of `PaperLib.Coalgebra.handleMap R A` on an element `a : A`. -/
@[simp low, grind =]
theorem handleMap_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A]
    (a : A) : handleMap R A a = LinearMap.mul' R A (comul a) :=
  rfl

/-- The Euler (or handle) element $e_{R,A} = W_{R,A}(1_A) = \mu_A(\Delta(1_A)) \in A$ of an
$R$-algebra $A$ equipped with an $R$-coalgebra structure. -/
@[expose]
def eulerElem (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A] : A :=
  handleMap R A 1

/-- Definitional unfolding of `PaperLib.Coalgebra.eulerElem` as `handleMap R A 1`. -/
theorem eulerElem_def (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A] :
    eulerElem R A = handleMap R A 1 :=
  rfl

/-- Applying `PaperLib.Coalgebra.handleMap R A` to `1` yields
`PaperLib.Coalgebra.eulerElem R A`. -/
@[simp, grind =]
theorem handleMap_one_eq_eulerElem (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] : handleMap R A 1 = eulerElem R A :=
  rfl

/-- Expansion of `PaperLib.Coalgebra.eulerElem R A` as
`LinearMap.mul' R A (Coalgebra.comul (1 : A))`. -/
theorem eulerElem_eq_mul_comul_one (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] : eulerElem R A = LinearMap.mul' R A (comul (1 : A)) :=
  rfl

/-- The genus-`g` closed-surface partition scalar
$Z_{R,A}(g) = \varepsilon(W_{R,A}^g(1_A)) \in R$ of an $R$-algebra $A$ equipped with an
$R$-coalgebra structure. -/
@[expose]
def surfaceScalar (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A]
    (g : ℕ) : R :=
  counit ((handleMap R A ^ g) 1)

/-- Definitional unfolding of `PaperLib.Coalgebra.surfaceScalar`. -/
theorem surfaceScalar_def (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] (g : ℕ) :
    surfaceScalar R A g = counit ((handleMap R A ^ g) 1) :=
  rfl

/-- In genus `0`, the closed-surface partition scalar equals `Coalgebra.counit (1 : A)`. -/
@[simp low, grind =]
theorem surfaceScalar_zero (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] : surfaceScalar R A 0 = counit (1 : A) :=
  rfl

/-- In genus `1`, the closed-surface partition scalar equals `Coalgebra.counit (eulerElem R A)`. -/
theorem surfaceScalar_one (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] : surfaceScalar R A 1 = counit (eulerElem R A) :=
  rfl

end Defs

/-! ### Frobenius counit functional, Euler centrality, and power formulas -/

namespace IsFrobenius

/-- For any Frobenius coalgebra $A$ over a commutative semiring $R$, the counit
$\varepsilon : A \to R$ is a Frobenius linear functional on $A$. -/
theorem isFrobeniusFunctional_counit {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] [_root_.Coalgebra.IsFrobenius R A] :
    (counit (R := R) (A := A)).IsFrobeniusFunctional :=
  LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun _ ↦ _root_.Coalgebra.IsFrobenius.forall_counit_mul_left_eq_zero_iff.mp,
      fun _ ↦ _root_.Coalgebra.IsFrobenius.forall_counit_mul_right_eq_zero_iff.mp⟩

/-- For any commutative Frobenius coalgebra $A$ over a commutative semiring $R$, the counit
$\varepsilon : A \to R$ is a symmetric Frobenius linear functional on $A$. -/
theorem isSymmetricFrobeniusFunctional_counit {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [Coalgebra R A] [_root_.Coalgebra.IsFrobenius R A] :
    (counit (R := R) (A := A)).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := isFrobeniusFunctional_counit
  apply_mul_comm a b := by rw [mul_comm]

end IsFrobenius

section FrobeniusCalculus

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A]
  [_root_.Coalgebra.IsFrobenius R A]

/-- On a Frobenius coalgebra $A$, the handle linear map acts on every $a \in A$ by right
multiplication by the Euler element `eulerElem R A`. -/
theorem handleMap_apply_eq_mul_eulerElem (a : A) :
    handleMap R A a = a * eulerElem R A := by
  have hmul : ∀ t : A ⊗[R] A,
      LinearMap.mul' R A
          ((LinearMap.mul' R A).rTensor A
            ((_root_.TensorProduct.assoc R A A A).symm (a ⊗ₜ[R] t))) =
        a * LinearMap.mul' R A t := fun t ↦ by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      simp only [_root_.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, mul_assoc]
    | add u v hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, hu, hv]
  have hFrob :=
    congrArg (LinearMap.mul' R A)
      (congr($_root_.Coalgebra.IsFrobenius.right_eq_comul_comp_mul' (a ⊗ₜ[R] (1 : A))))
  simp only [_root_.Coalgebra.IsFrobenius.right_def, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, mul_one, LinearEquiv.coe_coe] at hFrob
  rw [handleMap_apply, ← hFrob, hmul, eulerElem_eq_mul_comul_one]

/-- On a Frobenius coalgebra $A$, the handle linear map acts on every $a \in A$ by left
multiplication by the Euler element `eulerElem R A`. -/
theorem handleMap_apply_eq_eulerElem_mul (a : A) :
    handleMap R A a = eulerElem R A * a := by
  have hmul : ∀ t : A ⊗[R] A,
      LinearMap.mul' R A
          ((LinearMap.mul' R A).lTensor A
            (_root_.TensorProduct.assoc R A A A (t ⊗ₜ[R] a))) =
        LinearMap.mul' R A t * a := fun t ↦ by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      simp only [_root_.TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        mul_assoc]
    | add u v hu hv => simp only [_root_.TensorProduct.add_tmul, map_add, add_mul, hu, hv]
  have hFrob :=
    congrArg (LinearMap.mul' R A)
      (congr($_root_.Coalgebra.IsFrobenius.left_eq_comul_comp_mul' ((1 : A) ⊗ₜ[R] a)))
  simp only [_root_.Coalgebra.IsFrobenius.left_def, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, one_mul, LinearEquiv.coe_coe] at hFrob
  rw [handleMap_apply, ← hFrob, hmul, eulerElem_eq_mul_comul_one]

/-- The Euler element `eulerElem R A` of a Frobenius coalgebra $A$ belongs to the center
`Subalgebra.center R A`. -/
theorem eulerElem_mem_center : eulerElem R A ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  rw [← handleMap_apply_eq_mul_eulerElem, ← handleMap_apply_eq_eulerElem_mul]

/-- For every $g \in \mathbb{N}$ and $a \in A$, the $g$-th iterate of `handleMap R A` acts by right
multiplication by `eulerElem R A ^ g`. -/
theorem handleMap_pow_apply_eq_mul_pow (g : ℕ) (a : A) :
    (handleMap R A ^ g) a = a * eulerElem R A ^ g := by
  induction g generalizing a with
  | zero => simp
  | succ g ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, handleMap_apply_eq_mul_eulerElem, mul_assoc,
      ← pow_succ]

/-- For every $g \in \mathbb{N}$ and $a \in A$, the $g$-th iterate of `handleMap R A` acts by left
multiplication by `eulerElem R A ^ g`. -/
theorem handleMap_pow_apply_eq_pow_mul (g : ℕ) (a : A) :
    (handleMap R A ^ g) a = eulerElem R A ^ g * a := by
  induction g generalizing a with
  | zero => simp
  | succ g ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, handleMap_apply_eq_eulerElem_mul, ← mul_assoc,
      ← pow_succ]

/-- For a Frobenius coalgebra $A$, `(handleMap R A ^ g) 1 = eulerElem R A ^ g`. -/
@[simp, grind =]
theorem handleMap_pow_one (g : ℕ) : (handleMap R A ^ g) 1 = eulerElem R A ^ g := by
  rw [handleMap_pow_apply_eq_mul_pow, one_mul]

/-- For a Frobenius coalgebra $A$, the genus-`g` closed-surface partition scalar equals
`Coalgebra.counit (eulerElem R A ^ g)`. -/
theorem surfaceScalar_eq_counit_eulerElem_pow (g : ℕ) :
    surfaceScalar R A g = counit (eulerElem R A ^ g) := by
  rw [surfaceScalar_def, handleMap_pow_one]

/-- Genus-addition factorization for Frobenius surface scalars:
`surfaceScalar R A (g₁ + g₂) = Coalgebra.counit (eulerElem R A ^ g₁ * eulerElem R A ^ g₂)`. -/
theorem surfaceScalar_add (g₁ g₂ : ℕ) :
    surfaceScalar R A (g₁ + g₂) =
      counit (eulerElem R A ^ g₁ * eulerElem R A ^ g₂) := by
  rw [surfaceScalar_eq_counit_eulerElem_pow, pow_add]

end FrobeniusCalculus

end PaperLib.Coalgebra

end CoalgebraSection

/-! ### `ModuleCat` bridges to categorical cobordism operators -/

section ModuleCatBridges

open _root_.CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open PaperLib.CategoryTheory PaperLib.ModuleCat

namespace PaperLib.ModuleCat

attribute [local instance]
  PaperLib.ModuleCat.monObjOfAlgebra PaperLib.ModuleCat.comonObjOfCoalgebra

/-- The underlying linear map of the categorical handle operator on `ModuleCat.of R A` is
`PaperLib.Coalgebra.handleMap R A`. -/
@[simp]
theorem handleOp_hom {R : Type u} [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    [Coalgebra R A] :
    (PaperLib.CategoryTheory.handleOp (_root_.ModuleCat.of R A)).hom =
      PaperLib.Coalgebra.handleMap R A := by
  rw [PaperLib.CategoryTheory.handleOp_def]
  rfl

/-- Evaluating the categorical Euler morphism on `1 : R` recovers
`PaperLib.Coalgebra.eulerElem R A`. -/
@[simp]
theorem eulerHom_apply_one {R : Type u} [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    [Coalgebra R A] :
    (PaperLib.CategoryTheory.eulerHom (_root_.ModuleCat.of R A)).hom 1 =
      PaperLib.Coalgebra.eulerElem R A := by
  rw [PaperLib.CategoryTheory.eulerHom_def, _root_.ModuleCat.hom_comp, handleOp_hom,
    LinearMap.comp_apply, PaperLib.ModuleCat.monObjOfAlgebra_one_hom,
    Algebra.linearMap_apply R A 1, map_one, PaperLib.Coalgebra.handleMap_one_eq_eulerElem]

/-- The underlying linear map of the `g`-th categorical handle power on `ModuleCat.of R A` is
`PaperLib.Coalgebra.handleMap R A ^ g`. -/
@[simp]
theorem handlePow_hom {R : Type u} [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    [Coalgebra R A] (g : ℕ) :
    (PaperLib.CategoryTheory.handlePow (_root_.ModuleCat.of R A) g).hom =
      PaperLib.Coalgebra.handleMap R A ^ g := by
  induction g with
  | zero =>
    rw [PaperLib.CategoryTheory.handlePow_zero, _root_.ModuleCat.hom_id, pow_zero]
    rfl
  | succ g ih =>
    rw [PaperLib.CategoryTheory.handlePow_succ, _root_.ModuleCat.hom_comp, ih,
      handleOp_hom, pow_succ']
    rfl

/-- Evaluating the genus-`g` categorical closed-surface invariant on `1 : R` recovers
`PaperLib.Coalgebra.surfaceScalar R A g`. -/
@[simp]
theorem closedSurfaceInvariant_apply_one {R : Type u} [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] [Coalgebra R A] (g : ℕ) :
    (PaperLib.CategoryTheory.closedSurfaceInvariant (_root_.ModuleCat.of R A) g).hom 1 =
      PaperLib.Coalgebra.surfaceScalar R A g := by
  rw [PaperLib.CategoryTheory.closedSurfaceInvariant_def, _root_.ModuleCat.hom_comp,
    _root_.ModuleCat.hom_comp, handlePow_hom, PaperLib.ModuleCat.comonObjOfCoalgebra_counit_hom,
    LinearMap.comp_apply, LinearMap.comp_apply, PaperLib.ModuleCat.monObjOfAlgebra_one_hom,
    Algebra.linearMap_apply R A 1, map_one, PaperLib.Coalgebra.surfaceScalar_def]

end PaperLib.ModuleCat

end ModuleCatBridges

/-! ### Direct-product Frobenius coalgebras and additive diagonalization of surface scalars -/

section ProdFrobenius

variable {R : Type*} [CommSemiring R]

private lemma lTensor_mul'_assoc_map {C M : Type*} [Semiring C] [Algebra R C]
    [Semiring M] [Algebra R M] (f : M →ₗ[R] C) (c : C) (m : M)
    (hmul : ∀ y : M, f y * c = f (y * m)) (t : M ⊗[R] M) :
    (LinearMap.mul' R C).lTensor C
        (TensorProduct.assoc R C C C (TensorProduct.map f f t ⊗ₜ[R] c)) =
      TensorProduct.map f f
        ((LinearMap.mul' R M).lTensor M (TensorProduct.assoc R M M M (t ⊗ₜ[R] m))) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, hmul]
  | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]

private lemma rTensor_mul'_assoc_symm_map {C M : Type*} [Semiring C] [Algebra R C]
    [Semiring M] [Algebra R M] (f : M →ₗ[R] C) (c : C) (m : M)
    (hmul : ∀ x : M, c * f x = f (m * x)) (t : M ⊗[R] M) :
    (LinearMap.mul' R C).rTensor C
        ((TensorProduct.assoc R C C C).symm (c ⊗ₜ[R] TensorProduct.map f f t)) =
      TensorProduct.map f f
        ((LinearMap.mul' R M).rTensor M ((TensorProduct.assoc R M M M).symm (m ⊗ₜ[R] t))) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, hmul]
  | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]

variable {A B : Type*}
  [Semiring A] [Algebra R A] [Coalgebra R A]
  [Semiring B] [Algebra R B] [Coalgebra R B]

private lemma prod_frobenius_left_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    _root_.Coalgebra.IsFrobenius.left R (A × B) ((a₁, b₁) ⊗ₜ[R] (a₂, b₂)) =
      TensorProduct.map (.inl R A B) (.inl R A B)
          (_root_.Coalgebra.IsFrobenius.left R A (a₁ ⊗ₜ[R] a₂)) +
        TensorProduct.map (.inr R A B) (.inr R A B)
          (_root_.Coalgebra.IsFrobenius.left R B (b₁ ⊗ₜ[R] b₂)) := by
  simp only [_root_.Coalgebra.IsFrobenius.left_def, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    _root_.Prod.comul_apply, TensorProduct.add_tmul, map_add, LinearEquiv.coe_coe]
  rw [lTensor_mul'_assoc_map (.inl R A B) (a₂, b₂) a₂ (fun _ ↦ by ext <;> simp),
    lTensor_mul'_assoc_map (.inr R A B) (a₂, b₂) b₂ (fun _ ↦ by ext <;> simp)]

private lemma prod_frobenius_right_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    _root_.Coalgebra.IsFrobenius.right R (A × B) ((a₁, b₁) ⊗ₜ[R] (a₂, b₂)) =
      TensorProduct.map (.inl R A B) (.inl R A B)
          (_root_.Coalgebra.IsFrobenius.right R A (a₁ ⊗ₜ[R] a₂)) +
        TensorProduct.map (.inr R A B) (.inr R A B)
          (_root_.Coalgebra.IsFrobenius.right R B (b₁ ⊗ₜ[R] b₂)) := by
  simp only [_root_.Coalgebra.IsFrobenius.right_def, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    _root_.Prod.comul_apply, TensorProduct.tmul_add, map_add, LinearEquiv.coe_coe]
  rw [rTensor_mul'_assoc_symm_map (.inl R A B) (a₁, b₁) a₁ (fun _ ↦ by ext <;> simp),
    rTensor_mul'_assoc_symm_map (.inr R A B) (a₁, b₁) b₁ (fun _ ↦ by ext <;> simp)]

namespace PaperLib.Prod

/-- If `A` and `B` satisfy the Frobenius equation over `R`, then their direct product `A × B`,
equipped with its componentwise `R`-algebra and `R`-coalgebra structures, satisfies the Frobenius
equation over `R`. -/
scoped instance instCoalgebraIsFrobenius
    [_root_.Coalgebra.IsFrobenius R A] [_root_.Coalgebra.IsFrobenius R B] :
    _root_.Coalgebra.IsFrobenius R (A × B) where
  left_eq_right := by
    apply TensorProduct.ext
    apply LinearMap.ext; rintro ⟨a₁, b₁⟩
    apply LinearMap.ext; rintro ⟨a₂, b₂⟩
    change _root_.Coalgebra.IsFrobenius.left R (A × B) ((a₁, b₁) ⊗ₜ[R] (a₂, b₂)) =
      _root_.Coalgebra.IsFrobenius.right R (A × B) ((a₁, b₁) ⊗ₜ[R] (a₂, b₂))
    rw [prod_frobenius_left_tmul, prod_frobenius_right_tmul,
      _root_.Coalgebra.IsFrobenius.left_eq_right (R := R) (A := A),
      _root_.Coalgebra.IsFrobenius.left_eq_right (R := R) (A := B)]

end PaperLib.Prod

end ProdFrobenius

namespace PaperLib.Coalgebra

section ProdAndSelf

private lemma mul'_tensorMap {R C M : Type*} [CommSemiring R] [Semiring C] [Algebra R C]
    [Semiring M] [Algebra R M] (f : M →ₗ[R] C) (hf : ∀ x y : M, f x * f y = f (x * y))
    (z : M ⊗[R] M) :
    LinearMap.mul' R C (_root_.TensorProduct.map f f z) = f (LinearMap.mul' R M z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x y => simp [hf]
  | add u v hu hv => simp [map_add, hu, hv]

variable {R A B : Type*} [CommSemiring R]
  [Semiring A] [Algebra R A] [Coalgebra R A]
  [Semiring B] [Algebra R B] [Coalgebra R B]

/-- The handle linear map on a direct product `A × B` acts componentwise. -/
@[simp, grind =]
theorem handleMap_prod_apply (a : A) (b : B) :
    handleMap R (A × B) (a, b) = (handleMap R A a, handleMap R B b) := by
  rw [handleMap_apply, _root_.Prod.comul_apply, map_add,
    mul'_tensorMap (.inl R A B) (fun _ _ ↦ by ext <;> simp),
    mul'_tensorMap (.inr R A B) (fun _ _ ↦ by ext <;> simp),
    handleMap_apply, handleMap_apply]
  ext <;> simp

private lemma handleMap_prod_pow_apply (g : ℕ) (a : A) (b : B) :
    (handleMap R (A × B) ^ g) (a, b) = ((handleMap R A ^ g) a, (handleMap R B ^ g) b) := by
  induction g generalizing a b with
  | zero => rfl
  | succ g ih =>
    rw [pow_succ', mul_apply_eq_comp, handleMap_prod_apply, ih, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← pow_succ', ← pow_succ']

variable (R A B) in
/-- The Euler element of a direct product `A × B` is the pair of component Euler elements. -/
@[simp, grind =]
theorem eulerElem_prod :
    eulerElem R (A × B) = (eulerElem R A, eulerElem R B) := by
  rw [eulerElem_def, _root_.Prod.one_eq_mk, handleMap_prod_apply, handleMap_one_eq_eulerElem,
    handleMap_one_eq_eulerElem]

variable (R A B) in
/-- The genus-`g` closed-surface partition scalar of a direct product `A × B` is the sum of the
component partition scalars. -/
@[simp, grind =]
theorem surfaceScalar_prod (g : ℕ) :
    surfaceScalar R (A × B) g = surfaceScalar R A g + surfaceScalar R B g := by
  rw [surfaceScalar_def, _root_.Prod.one_eq_mk, handleMap_prod_pow_apply, _root_.Prod.counit_apply,
    surfaceScalar_def, surfaceScalar_def]

variable (R) in
/-- The handle linear map of the base ring `R` over itself is the identity map. -/
@[simp, grind =]
theorem handleMap_self : handleMap R R = LinearMap.id := by
  apply LinearMap.ext
  intro r
  simp [handleMap_apply]

variable (R) in
/-- The Euler element of the base ring `R` over itself is `1`. -/
@[simp, grind =]
theorem eulerElem_self : eulerElem R R = 1 := by
  simp [eulerElem_def]

variable (R) in
/-- Every closed-surface partition scalar of the base ring `R` over itself equals `1`. -/
@[simp, grind =]
theorem surfaceScalar_self (g : ℕ) : surfaceScalar R R g = 1 := by
  simp [surfaceScalar_def]

variable (R) in
/-- For the split rank-`2` Frobenius algebra-coalgebra `R × R`, the Euler element is `(1, 1)`. -/
theorem eulerElem_self_prod : eulerElem R (R × R) = (1, 1) := by
  rw [eulerElem_prod, eulerElem_self]

variable (R) in
/-- For the split rank-`2` Frobenius algebra-coalgebra `R × R`, the genus-`g` closed-surface
partition scalar equals `2` for every `g : ℕ`. -/
theorem surfaceScalar_self_prod (g : ℕ) : surfaceScalar R (R × R) g = 2 := by
  rw [surfaceScalar_prod, surfaceScalar_self, one_add_one_eq_two]

end ProdAndSelf

end PaperLib.Coalgebra

/-! ### Khovanov dual-numbers Frobenius algebra and vanishing of higher-genus surface invariants -/

section KhovanovSection

open scoped _root_.TauCeti.Khovanov DualNumber
open _root_.CategoryTheory
open PaperLib

namespace PaperLib.Khovanov

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- For every dual number $x = a + b\varepsilon \in R[\varepsilon]$, the Khovanov handle linear map
evaluates to $W_{R,R[\varepsilon]}(x) = (2a) \cdot \varepsilon$. -/
theorem handleMap_apply (x : R[ε]) :
    PaperLib.Coalgebra.handleMap R R[ε] x = (2 * x.fst) • (DualNumber.eps : R[ε]) := by
  rw [PaperLib.Coalgebra.handleMap_apply, DualNumber.khovanov_comul_apply]
  simp only [map_add, map_smul, LinearMap.mul'_apply, one_mul, mul_one, DualNumber.eps_mul_eps,
    smul_zero, add_zero]
  rw [← two_smul R (DualNumber.eps : R[ε]), smul_smul, mul_comm]

variable (R)

/-- On the identity element `1 ∈ R[ε]`, the Khovanov handle linear map evaluates to `2 * ε`. -/
theorem handleMap_one :
    PaperLib.Coalgebra.handleMap R R[ε] 1 = 2 * (DualNumber.eps : R[ε]) := by
  rw [handleMap_apply]
  simp [two_smul, two_mul]

/-- The Khovanov handle linear map annihilates `DualNumber.eps`. -/
@[simp]
theorem handleMap_eps :
    PaperLib.Coalgebra.handleMap R R[ε] DualNumber.eps = 0 := by
  rw [handleMap_apply]
  simp

/-- The Euler element of the Khovanov Frobenius algebra `R[ε]` is `2 * ε`. -/
theorem eulerElem_eq :
    PaperLib.Coalgebra.eulerElem R R[ε] = 2 * (DualNumber.eps : R[ε]) := by
  rw [PaperLib.Coalgebra.eulerElem_def, handleMap_one]

/-- The square of the Khovanov Euler element vanishes. -/
@[simp]
theorem eulerElem_sq :
    PaperLib.Coalgebra.eulerElem R R[ε] ^ 2 = 0 := by
  rw [eulerElem_eq, mul_pow, sq (DualNumber.eps : R[ε]), DualNumber.eps_mul_eps, mul_zero]

/-- The square of the Khovanov handle linear map vanishes. -/
@[simp]
theorem handleMap_sq :
    PaperLib.Coalgebra.handleMap R R[ε] ^ 2 = 0 := by
  apply LinearMap.ext
  intro x
  simp [sq, handleMap_apply]

/-- The sphere (`g = 0`) partition scalar of the Khovanov `2`-dimensional TFT vanishes. -/
@[simp]
theorem surfaceScalar_zero :
    PaperLib.Coalgebra.surfaceScalar R R[ε] 0 = 0 := by
  simp [PaperLib.Coalgebra.surfaceScalar_zero]

/-- The torus (`g = 1`) partition scalar of the Khovanov `2`-dimensional TFT equals `2`. -/
@[simp]
theorem surfaceScalar_one :
    PaperLib.Coalgebra.surfaceScalar R R[ε] 1 = 2 := by
  rw [PaperLib.Coalgebra.surfaceScalar_one, eulerElem_eq, two_mul, map_add,
    DualNumber.khovanov_counit_apply, DualNumber.snd_eps, one_add_one_eq_two]

/-- Every closed surface of genus `g + 2 ≥ 2` has vanishing partition scalar in the Khovanov
`2`-dimensional TFT. -/
@[simp]
theorem surfaceScalar_add_two (g : ℕ) :
    PaperLib.Coalgebra.surfaceScalar R R[ε] (g + 2) = 0 := by
  rw [PaperLib.Coalgebra.surfaceScalar_def, pow_add, handleMap_sq, mul_zero,
    LinearMap.zero_apply, map_zero]

end CommSemiring

section ModuleCatContrast

attribute [local instance]
  PaperLib.ModuleCat.monObjOfAlgebra PaperLib.ModuleCat.comonObjOfCoalgebra

/-- Over any commutative ring `R`, the Khovanov coalgebra structure on the dual numbers `R[ε]`
makes `ModuleCat.of R R[ε]` a commutative Frobenius monoid object in `ModuleCat R`. -/
theorem isCommFrobeniusMonObj_khovanov (R : Type u) [CommRing R] :
    PaperLib.CategoryTheory.IsCommFrobeniusMonObj (_root_.ModuleCat.of R R[ε]) where
  toIsFrobeniusMonObj :=
    (PaperLib.ModuleCat.isFrobeniusMonObj_iff_coalgebraIsFrobenius R[ε]).mpr inferInstance
  toIsCommMonObj := PaperLib.ModuleCat.isCommMonObj_of_commRing

/-- Over any nontrivial commutative ring `R`, the Khovanov Frobenius monoid object `R[ε]` in
`ModuleCat R` is not a special Frobenius monoid object. -/
theorem not_isSpecialFrobeniusMonObj_khovanov (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ PaperLib.CategoryTheory.IsSpecialFrobeniusMonObj (_root_.ModuleCat.of R R[ε]) := by
  intro h
  have hsep : PaperLib.CategoryTheory.IsSeparableMonObj (_root_.ModuleCat.of R R[ε]) :=
    PaperLib.CategoryTheory.isSeparableMonObj_of_isSpecialFrobeniusMonObj
      (_root_.ModuleCat.of R R[ε])
  exact PaperLib.CategoryTheory.not_isSeparableMonObj_dualNumber R hsep

/-- Structural contrast over `ℚ` between the split `2`-dimensional commutative Frobenius algebra
`ℚ × ℚ` and the `2`-dimensional Khovanov dual-numbers Frobenius algebra `ℚ[ε]`: both have
`finrank = 2` and torus invariant `surfaceScalar ℚ _ 1 = 2`, whereas `ℚ × ℚ` is special and
separable with constant partition scalar `2` across all genera while `ℚ[ε]` is neither special nor
separable and has vanishing sphere and higher-genus (`g + 2`) partition scalars. -/
theorem ratProd_and_khovanov_contrast :
    Module.finrank ℚ (ℚ × ℚ) = 2 ∧
      Module.finrank ℚ ℚ[ε] = 2 ∧
      PaperLib.CategoryTheory.IsCommFrobeniusMonObj (_root_.ModuleCat.of ℚ (ℚ × ℚ)) ∧
      PaperLib.CategoryTheory.IsCommFrobeniusMonObj (_root_.ModuleCat.of ℚ ℚ[ε]) ∧
      PaperLib.Coalgebra.surfaceScalar ℚ (ℚ × ℚ) 1 = 2 ∧
      PaperLib.Coalgebra.surfaceScalar ℚ ℚ[ε] 1 = 2 ∧
      PaperLib.CategoryTheory.IsSpecialFrobeniusMonObj (_root_.ModuleCat.of ℚ (ℚ × ℚ)) ∧
      PaperLib.CategoryTheory.IsSeparableMonObj (_root_.ModuleCat.of ℚ (ℚ × ℚ)) ∧
      (∀ g : ℕ, PaperLib.Coalgebra.surfaceScalar ℚ (ℚ × ℚ) g = 2) ∧
      ¬ PaperLib.CategoryTheory.IsSpecialFrobeniusMonObj (_root_.ModuleCat.of ℚ ℚ[ε]) ∧
      ¬ PaperLib.CategoryTheory.IsSeparableMonObj (_root_.ModuleCat.of ℚ ℚ[ε]) ∧
      PaperLib.Coalgebra.surfaceScalar ℚ ℚ[ε] 0 = 0 ∧
      (∀ g : ℕ, PaperLib.Coalgebra.surfaceScalar ℚ ℚ[ε] (g + 2) = 0) := by
  have hfinProd : Module.finrank ℚ (ℚ × ℚ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self, one_add_one_eq_two]
  have hfinDual : Module.finrank ℚ ℚ[ε] = 2 := by
    rw [Module.finrank_eq_card_basis (TauCeti.dualNumberBasis ℚ), Fintype.card_fin]
  exact ⟨hfinProd, hfinDual, PaperLib.CategoryTheory.isCommFrobeniusMonObj_ratProd,
    isCommFrobeniusMonObj_khovanov ℚ, PaperLib.Coalgebra.surfaceScalar_self_prod ℚ 1,
    surfaceScalar_one ℚ, PaperLib.CategoryTheory.isSpecialFrobeniusMonObj_ratProd,
    PaperLib.CategoryTheory.isSeparableMonObj_prod ℚ,
    PaperLib.Coalgebra.surfaceScalar_self_prod ℚ, not_isSpecialFrobeniusMonObj_khovanov ℚ,
    PaperLib.CategoryTheory.not_isSeparableMonObj_dualNumber ℚ, surfaceScalar_zero ℚ,
    surfaceScalar_add_two ℚ⟩

end ModuleCatContrast

end PaperLib.Khovanov

end KhovanovSection
