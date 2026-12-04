module

public import PaperLib.RingTheory.NoncommutativeGeometry.DoubleDerivation
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# Van den Bergh Double Brackets, Double Poisson Algebras, and Tensor Algebras

Following Van den Bergh's theory of double Poisson algebras, a double bracket on an associative
unital `R`-algebra `A` is an `R`-bilinear map `B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)` satisfying
skew-symmetry `B b a = -algTensorSwap R A (B a b)` and the outer `A`-bimodule Leibniz rule in the
second argument (equivalently, each `B a` is a `TauCeti.DoubleDerivation R A`). Postcomposing
with multiplication `LinearMap.mul' R A` produces the associated single bracket `singleBracket B`
(`{a, b} = μ({{a, b}})`), which is an associative derivation in the second argument and vanishes
on `commutatorSubmodule R A` in the first argument, descending canonically to an action
`cyclicAction` and a skew-symmetric bracket `cyclicBracket` on `cyclicQuotient R A = A / [A, A]`.

When `B` additionally satisfies the double Jacobi identity `doubleTripleBracket B a b c = 0`
(`IsDoublePoissonBracket B`), `singleBracket B` satisfies the Loday–Leibniz identity
`{a, {b, c}} - {b, {a, c}} = {{a, b}, c}` and `cyclicBracket` satisfies the Jacobi identity on
`cyclicQuotient R A`.

On `TensorAlgebra R V`, every bilinear form `ω : V →ₗ[R] V →ₗ[R] R` induces an explicit bilinear
bracket `tensorDoubleBracket ω` determined by `tensorDoubleBracket ω (ι R v) (ι R w) =
ω v w • (1 ⊗ₜ 1)` and the outer/inner Leibniz rules; it satisfies `IsDoubleBracket` (and
automatically `IsDoublePoissonBracket`) if and only if `ω` is skew-symmetric. On monomial words it
recovers the explicit cyclic double-sum formula.

## Main declarations

* `TauCeti.algTensorSwap`, `TauCeti.tensorCycle3`, `TauCeti.tripleOuterLeftMul`,
  `TauCeti.tripleOuterRightMul`, and `TauCeti.tripleMul`: tensor permutation, cyclic shift, outer
  bimodule actions, and triple multiplication on `A ⊗[R] A` and `(A ⊗[R] A) ⊗[R] A`.
* `TauCeti.IsDoubleBracket`: Van den Bergh double bracket predicate with automatic
  `map_one_right`, `map_one_left`, `leibniz_left`, `toDoubleDerivation`, and
  `toDoubleDerivationBimoduleDerivation`.
* `TauCeti.singleBracket`, `TauCeti.IsDoubleBracket.singleBracketBimoduleDerivation`,
  `TauCeti.IsDoubleBracket.singleBracketDerivation`, `TauCeti.IsDoubleBracket.cyclicAction`,
  `TauCeti.IsDoubleBracket.cyclicActionBimoduleDerivation`,
  `TauCeti.IsDoubleBracket.cyclicActionDerivation`, and `TauCeti.IsDoubleBracket.cyclicBracket`:
  associated single bracket, derivation lifts, commutator vanishing, and cyclic quotient descent.
* `TauCeti.doubleBracketLeft`, `TauCeti.doubleTripleBracket`, and
  `TauCeti.IsDoublePoissonBracket`: left extension, cyclic triple bracket (with Van den Bergh's
  outer derivation property and `tripleMul_doubleTripleBracket_sub`), double Poisson predicate,
  and Van den Bergh's induced Loday–Leibniz and Jacobi identities.
* `TauCeti.BimoduleDerivation.tensorAlgebraEquiv` and `TauCeti.DoubleDerivation.tensorAlgebraEquiv`:
  generator-evaluation isomorphisms on `TensorAlgebra R V`.
* `TauCeti.tensorDoubleBracket`: explicit double bracket on `TensorAlgebra R V` induced by
  `ω : V →ₗ[R] V →ₗ[R] R`, with `isDoubleBracket_tensorDoubleBracket_iff`,
  `isDoublePoissonBracket_tensorDoubleBracket_iff`, `tensorDoubleBracket_listProd_ι`,
  `tensorSingleBracket_listProd_ι`, and `tensorDoubleBracket_listProd_listProd`.
* `TauCeti.symplecticForm2`, `TauCeti.symmetricForm2`, and `TauCeti.quadraticDoubleBracket`:
  nontrivial witnesses separating `IsDoublePoissonBracket`, `IsDoubleBracket`, and non-double
  brackets over `ℚ`.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

universe u v w

/-! ### Tensor swap, cyclic shift, and triple multiplication maps -/

section TensorOperators
variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]

private theorem tmul_eq {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (A ⊗[R] A) →ₗ[R] M} (h : ∀ x y : A, f (x ⊗ₜ[R] y) = g (x ⊗ₜ[R] y)) (z : A ⊗[R] A) :
    f z = g z := DFunLike.congr_fun (TensorProduct.ext' h) z

/-- The `R`-linear tensor swap `x ⊗ₜ y ↦ y ⊗ₜ x` on `A ⊗[R] A`. -/
def algTensorSwap : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) := (TensorProduct.comm R A A).toLinearMap

/-- Explicit `TensorProduct.comm` formula for `TauCeti.algTensorSwap`. -/
theorem tensorSwap_def : algTensorSwap R A = (TensorProduct.comm R A A).toLinearMap := (rfl)

@[simp, grind =] theorem tensorSwap_tmul (x y : A) :
    algTensorSwap R A (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := (rfl)

/-- `algTensorSwap` is an involution as an `R`-linear endomorphism of `A ⊗[R] A`. -/
theorem tensorSwap_comp_self : (algTensorSwap R A).comp (algTensorSwap R A) = LinearMap.id := by
  ext x y; rfl

@[simp, grind =] theorem algTensorSwap_algTensorSwap (z : A ⊗[R] A) :
    algTensorSwap R A (algTensorSwap R A z) = z := DFunLike.congr_fun (tensorSwap_comp_self R A) z

/-- `algTensorSwap` intertwines `outerLeftMul` with `innerLeftMul`. -/
theorem tensorSwap_outerLeftMul (a : A) (z : A ⊗[R] A) :
    algTensorSwap R A (outerLeftMul R A a z) = innerLeftMul R A a (algTensorSwap R A z) :=
  tmul_eq R A (f := (algTensorSwap R A).comp (outerLeftMul R A a))
    (g := (innerLeftMul R A a).comp (algTensorSwap R A)) (fun _ _ ↦ by simp) z

/-- `algTensorSwap` intertwines `outerRightMul` with `innerRightMul`. -/
theorem tensorSwap_outerRightMul (b : A) (z : A ⊗[R] A) :
    algTensorSwap R A (outerRightMul R A b z) = innerRightMul R A b (algTensorSwap R A z) :=
  tmul_eq R A (f := (algTensorSwap R A).comp (outerRightMul R A b))
    (g := (innerRightMul R A b).comp (algTensorSwap R A)) (fun _ _ ↦ by simp) z

/-- `algTensorSwap` intertwines `innerLeftMul` with `outerLeftMul`. -/
theorem tensorSwap_innerLeftMul (c : A) (z : A ⊗[R] A) :
    algTensorSwap R A (innerLeftMul R A c z) = outerLeftMul R A c (algTensorSwap R A z) :=
  tmul_eq R A (f := (algTensorSwap R A).comp (innerLeftMul R A c))
    (g := (outerLeftMul R A c).comp (algTensorSwap R A)) (fun _ _ ↦ by simp) z

/-- `algTensorSwap` intertwines `innerRightMul` with `outerRightMul`. -/
theorem tensorSwap_innerRightMul (d : A) (z : A ⊗[R] A) :
    algTensorSwap R A (innerRightMul R A d z) = outerRightMul R A d (algTensorSwap R A z) :=
  tmul_eq R A (f := (algTensorSwap R A).comp (innerRightMul R A d))
    (g := (outerRightMul R A d).comp (algTensorSwap R A)) (fun _ _ ↦ by simp) z

/-- Multiplication `LinearMap.mul'` intertwines `outerLeftMul` with left multiplication. -/
theorem mul'_outerLeftMul (a : A) (z : A ⊗[R] A) :
    LinearMap.mul' R A (outerLeftMul R A a z) = a * LinearMap.mul' R A z :=
  tmul_eq R A (f := (LinearMap.mul' R A).comp (outerLeftMul R A a))
    (g := (LinearMap.mulLeft R a).comp (LinearMap.mul' R A)) (fun _ _ ↦ by simp [mul_assoc]) z

/-- Multiplication `LinearMap.mul'` intertwines `outerRightMul` with right multiplication. -/
theorem mul'_outerRightMul (b : A) (z : A ⊗[R] A) :
    LinearMap.mul' R A (outerRightMul R A b z) = LinearMap.mul' R A z * b :=
  tmul_eq R A (f := (LinearMap.mul' R A).comp (outerRightMul R A b))
    (g := (LinearMap.mulRight R b).comp (LinearMap.mul' R A)) (fun _ _ ↦ by simp [mul_assoc]) z

/-- Multiplication `LinearMap.mul'` identifies `innerLeftMul` and `innerRightMul`. -/
theorem mul'_innerLeftMul_eq_innerRightMul (c : A) (z : A ⊗[R] A) :
    LinearMap.mul' R A (innerLeftMul R A c z) = LinearMap.mul' R A (innerRightMul R A c z) :=
  tmul_eq R A (f := (LinearMap.mul' R A).comp (innerLeftMul R A c))
    (g := (LinearMap.mul' R A).comp (innerRightMul R A c)) (fun _ _ ↦ by simp [mul_assoc]) z

/-- Cyclic right permutation `(x ⊗ₜ y) ⊗ₜ z ↦ (z ⊗ₜ x) ⊗ₜ y` on `(A ⊗[R] A) ⊗[R] A`. -/
def tensorCycle3 : ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  ((TensorProduct.comm R (A ⊗[R] A) A).trans (TensorProduct.assoc R A A A).symm).toLinearMap

/-- Explicit formula for `TauCeti.tensorCycle3`. -/
theorem tensorCycle3_def :
    tensorCycle3 R A =
      ((TensorProduct.comm R (A ⊗[R] A) A).trans (TensorProduct.assoc R A A A).symm).toLinearMap :=
  (rfl)

@[simp, grind =] theorem tensorCycle3_tmul (x y z : A) :
    tensorCycle3 R A ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (z ⊗ₜ[R] x) ⊗ₜ[R] y := (rfl)

@[simp, grind =] theorem tensorCycle3_cube (w : (A ⊗[R] A) ⊗[R] A) :
    tensorCycle3 R A (tensorCycle3 R A (tensorCycle3 R A w)) = w := by
  have h : (tensorCycle3 R A).comp ((tensorCycle3 R A).comp (tensorCycle3 R A)) = LinearMap.id :=
    TensorProduct.ext' fun u z ↦ tmul_eq R A
      (f := ((tensorCycle3 R A).comp ((tensorCycle3 R A).comp (tensorCycle3 R A))).comp
        (TensorProduct.mk R (A ⊗[R] A) A |>.flip z))
      (g := TensorProduct.mk R (A ⊗[R] A) A |>.flip z) (fun _ _ ↦ rfl) u
  exact DFunLike.congr_fun h w

/-- `tensorCycle3 R A` is injective (of order three). -/
theorem tensorCycle3_injective : Function.Injective (tensorCycle3 R A) :=
  Function.LeftInverse.injective (g := fun w ↦ tensorCycle3 R A (tensorCycle3 R A w))
    (tensorCycle3_cube R A)

/-- Outer left `A`-multiplication `((x ⊗ₜ y) ⊗ₜ z) ↦ ((a * x) ⊗ₜ y) ⊗ₜ z`. -/
def tripleOuterLeftMul (a : A) : ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  (outerLeftMul R A a).rTensor A

/-- Explicit `rTensor` formula for `TauCeti.tripleOuterLeftMul`. -/
theorem tripleOuterLeftMul_def (a : A) :
    tripleOuterLeftMul R A a = (outerLeftMul R A a).rTensor A := (rfl)

@[simp, grind =] theorem tripleOuterLeftMul_tmul_left (a : A) (u : A ⊗[R] A) (z : A) :
    tripleOuterLeftMul R A a (u ⊗ₜ[R] z) = (outerLeftMul R A a u) ⊗ₜ[R] z := (rfl)

/-- Evaluating `tripleOuterLeftMul R A a` on a pure triple tensor `(x ⊗ₜ y) ⊗ₜ z`. -/
theorem tripleOuterLeftMul_tmul (a x y z : A) :
    tripleOuterLeftMul R A a ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = ((a * x) ⊗ₜ[R] y) ⊗ₜ[R] z := by
  rw [tripleOuterLeftMul_tmul_left, outerLeftMul_tmul]

/-- Outer right `A`-multiplication `((x ⊗ₜ y) ⊗ₜ z) ↦ (x ⊗ₜ y) ⊗ₜ (z * b)`. -/
def tripleOuterRightMul (b : A) : ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  (LinearMap.mulRight R b).lTensor (A ⊗[R] A)

/-- Explicit `lTensor` formula for `TauCeti.tripleOuterRightMul`. -/
theorem tripleOuterRightMul_def (b : A) :
    tripleOuterRightMul R A b = (LinearMap.mulRight R b).lTensor (A ⊗[R] A) := (rfl)

@[simp, grind =] theorem tripleOuterRightMul_tmul_left (b : A) (u : A ⊗[R] A) (z : A) :
    tripleOuterRightMul R A b (u ⊗ₜ[R] z) = u ⊗ₜ[R] (z * b) := (rfl)

/-- Evaluating `tripleOuterRightMul R A b` on a pure triple tensor `(x ⊗ₜ y) ⊗ₜ z`. -/
theorem tripleOuterRightMul_tmul (b x y z : A) :
    tripleOuterRightMul R A b ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (x ⊗ₜ[R] y) ⊗ₜ[R] (z * b) := (rfl)

/-- Triple multiplication `(x ⊗ₜ y) ⊗ₜ z ↦ x * y * z` on `(A ⊗[R] A) ⊗[R] A`. -/
def tripleMul : ((A ⊗[R] A) ⊗[R] A) →ₗ[R] A :=
  (LinearMap.mul' R A).comp ((LinearMap.mul' R A).rTensor A)

/-- Explicit composition formula for `TauCeti.tripleMul`. -/
theorem tripleMul_def :
    tripleMul R A = (LinearMap.mul' R A).comp ((LinearMap.mul' R A).rTensor A) := (rfl)

@[simp, grind =] theorem tripleMul_tmul (x y z : A) :
    tripleMul R A ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = x * y * z := (rfl)

/-- Triple multiplication evaluated on `u ⊗ₜ z` equals `mul' u * z`. -/
theorem tripleMul_tmul_left (u : A ⊗[R] A) (z : A) :
    tripleMul R A (u ⊗ₜ[R] z) = LinearMap.mul' R A u * z :=
  tmul_eq R A (f := (tripleMul R A).comp ((TensorProduct.mk R (A ⊗[R] A) A).flip z))
    (g := (LinearMap.mulRight R z).comp (LinearMap.mul' R A)) (fun _ _ ↦ rfl) u

/-- Triple multiplication after one cyclic shift evaluates `u ⊗ₜ z` to `z * mul' u`. -/
theorem tripleMul_cycle3_tmul (u : A ⊗[R] A) (z : A) :
    tripleMul R A (tensorCycle3 R A (u ⊗ₜ[R] z)) = z * LinearMap.mul' R A u :=
  tmul_eq R A
    (f := (tripleMul R A).comp ((tensorCycle3 R A).comp ((TensorProduct.mk R (A ⊗[R] A) A).flip z)))
    (g := (LinearMap.mulLeft R z).comp (LinearMap.mul' R A)) (fun _ _ ↦ by simp [mul_assoc]) u

/-- Triple multiplication after two cyclic shifts evaluates `u ⊗ₜ z` via `innerRightMul` and
`algTensorSwap`. -/
theorem tripleMul_cycle3_sq_tmul (u : A ⊗[R] A) (z : A) :
    tripleMul R A (tensorCycle3 R A (tensorCycle3 R A (u ⊗ₜ[R] z))) =
      LinearMap.mul' R A (innerRightMul R A z (algTensorSwap R A u)) :=
  tmul_eq R A
    (f := (tripleMul R A).comp ((tensorCycle3 R A).comp
      ((tensorCycle3 R A).comp ((TensorProduct.mk R (A ⊗[R] A) A).flip z))))
    (g := (LinearMap.mul' R A).comp ((innerRightMul R A z).comp (algTensorSwap R A)))
    (fun _ _ ↦ by simp) u

private theorem cycle3_tmul_innerLeftMul (a : A) (u : A ⊗[R] A) (z : A) :
    tensorCycle3 R A (u ⊗ₜ[R] (a * z)) =
      tripleOuterLeftMul R A a (tensorCycle3 R A (u ⊗ₜ[R] z)) :=
  tmul_eq R A (f := (tensorCycle3 R A).comp ((TensorProduct.mk R (A ⊗[R] A) A).flip (a * z)))
    (g := (tripleOuterLeftMul R A a).comp
      ((tensorCycle3 R A).comp ((TensorProduct.mk R (A ⊗[R] A) A).flip z)))
    (fun _ _ ↦ by simp) u

private theorem cycle3_outerRightMul_tmul (b : A) (u : A ⊗[R] A) (z : A) :
    tensorCycle3 R A ((outerRightMul R A b u) ⊗ₜ[R] z) =
      tripleOuterRightMul R A b (tensorCycle3 R A (u ⊗ₜ[R] z)) :=
  tmul_eq R A
    (f := (tensorCycle3 R A).comp
      (((TensorProduct.mk R (A ⊗[R] A) A).flip z).comp (outerRightMul R A b)))
    (g := (tripleOuterRightMul R A b).comp
      ((tensorCycle3 R A).comp ((TensorProduct.mk R (A ⊗[R] A) A).flip z)))
    (fun _ _ ↦ by simp) u

private theorem cycle3_sq_innerLeftMul_tmul (a : A) (u : A ⊗[R] A) (z : A) :
    tensorCycle3 R A (tensorCycle3 R A ((innerLeftMul R A a u) ⊗ₜ[R] z)) =
      tripleOuterLeftMul R A a (tensorCycle3 R A (tensorCycle3 R A (u ⊗ₜ[R] z))) :=
  tmul_eq R A
    (f := (tensorCycle3 R A).comp ((tensorCycle3 R A).comp
      (((TensorProduct.mk R (A ⊗[R] A) A).flip z).comp (innerLeftMul R A a))))
    (g := (tripleOuterLeftMul R A a).comp ((tensorCycle3 R A).comp
      ((tensorCycle3 R A).comp ((TensorProduct.mk R (A ⊗[R] A) A).flip z))))
    (fun _ _ ↦ by simp) u

private theorem cycle3_sq_innerRightMul_tmul (b : A) (u : A ⊗[R] A) (z : A) :
    tensorCycle3 R A (tensorCycle3 R A ((innerRightMul R A b u) ⊗ₜ[R] z)) =
      tripleOuterRightMul R A b (tensorCycle3 R A (tensorCycle3 R A (u ⊗ₜ[R] z))) :=
  tmul_eq R A
    (f := (tensorCycle3 R A).comp ((tensorCycle3 R A).comp
      (((TensorProduct.mk R (A ⊗[R] A) A).flip z).comp (innerRightMul R A b))))
    (g := (tripleOuterRightMul R A b).comp ((tensorCycle3 R A).comp
      ((tensorCycle3 R A).comp ((TensorProduct.mk R (A ⊗[R] A) A).flip z))))
    (fun _ _ ↦ by simp) u

private def tripleMidMul : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  TensorProduct.lift
    { toFun α :=
        { toFun β := TensorProduct.lift
            { toFun u :=
                { toFun v := (α ⊗ₜ[R] (β * u)) ⊗ₜ[R] v
                  map_add' _ _ := TensorProduct.tmul_add _ _ _
                  map_smul' _ _ := by simp [TensorProduct.tmul_smul] }
              map_add' _ _ := by ext; simp [mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
              map_smul' _ _ := by ext; simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
          map_add' _ _ := by ext; simp [add_mul, TensorProduct.tmul_add, TensorProduct.add_tmul]
          map_smul' _ _ := by ext; simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
      map_add' _ _ := by ext; simp [TensorProduct.add_tmul]
      map_smul' _ _ := by ext; simp [TensorProduct.smul_tmul'] }

private theorem outerRightMul_tmul_eq_tripleMidMul (w : A ⊗[R] A) (u v : A) :
    (outerRightMul R A u w) ⊗ₜ[R] v = tripleMidMul R A w (u ⊗ₜ[R] v) :=
  tmul_eq R A
    (f := ((TensorProduct.mk R (A ⊗[R] A) A).flip v).comp (outerRightMul R A u))
    (g := (tripleMidMul R A).flip (u ⊗ₜ[R] v)) (fun _ _ ↦ by simp [tripleMidMul]) w

private theorem cycle3_outerLeftMul_tmul_eq_tripleMidMul (p q : A) (z : A ⊗[R] A) :
    tensorCycle3 R A ((outerLeftMul R A p z) ⊗ₜ[R] q) = tripleMidMul R A (q ⊗ₜ[R] p) z :=
  tmul_eq R A
    (f := (tensorCycle3 R A).comp
      (((TensorProduct.mk R (A ⊗[R] A) A).flip q).comp (outerLeftMul R A p)))
    (g := tripleMidMul R A (q ⊗ₜ[R] p)) (fun _ _ ↦ by simp [tripleMidMul]) z

end TensorOperators

section CommutatorHelper
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- For all `z : A ⊗[R] A`, `mul' z - mul' (algTensorSwap z)` lies in `commutatorSubmodule R A`. -/
theorem mul'_sub_mul'_tensorSwap_mem_commutatorSubmodule (z : A ⊗[R] A) :
    LinearMap.mul' R A z - LinearMap.mul' R A (algTensorSwap R A z) ∈
      commutatorSubmodule R A := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact mul_sub_mul_mem_commutatorSubmodule R A x y
  | add u v hu hv =>
    convert add_mem hu hv using 1
    simp only [map_add]; abel

end CommutatorHelper

/-! ### Associated single bracket, left extension, and double triple bracket -/

section SingleBracketDef
variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Associated single bracket `{a, b} = μ({{a, b}})` of a bilinear map `B : A → A → A ⊗[R] A`. -/
def singleBracket (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) : A →ₗ[R] A →ₗ[R] A where
  toFun a := (LinearMap.mul' R A).comp (B a)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Explicit composition formula for `TauCeti.singleBracket`. -/
theorem singleBracket_def (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a : A) :
    singleBracket B a = (LinearMap.mul' R A).comp (B a) := (rfl)

@[simp, grind =] theorem singleBracket_apply (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a b : A) :
    singleBracket B a b = LinearMap.mul' R A (B a b) := (rfl)

/-- Left extension `a, x ⊗ₜ y ↦ B a x ⊗ₜ y` to `(A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A)`. -/
def doubleBracketLeft (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) :
    A →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) where
  toFun a := (B a).rTensor A
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.smul_tmul']

/-- Explicit `rTensor` formula for `TauCeti.doubleBracketLeft`. -/
theorem doubleBracketLeft_def (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a : A) :
    doubleBracketLeft B a = (B a).rTensor A := (rfl)

@[simp, grind =] theorem doubleBracketLeft_tmul (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a x y : A) :
    doubleBracketLeft B a (x ⊗ₜ[R] y) = (B a x) ⊗ₜ[R] y := (rfl)

/-- The cyclic double triple bracket (double Jacobiator)
`{{a, {{b, c}}}}_L + σ({{b, {{c, a}}}}_L) + σ²({{c, {{a, b}}}}_L)` in `(A ⊗[R] A) ⊗[R] A`. -/
def doubleTripleBracket (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a b c : A) :
    (A ⊗[R] A) ⊗[R] A :=
  doubleBracketLeft B a (B b c) +
    tensorCycle3 R A (doubleBracketLeft B b (B c a)) +
    tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c (B a b)))

/-- Explicit expansion formula for `TauCeti.doubleTripleBracket`. -/
theorem doubleTripleBracket_def (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a b c : A) :
    doubleTripleBracket B a b c =
      doubleBracketLeft B a (B b c) +
        tensorCycle3 R A (doubleBracketLeft B b (B c a)) +
        tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c (B a b))) := (rfl)

/-- Cyclic symmetry of `doubleTripleBracket`. -/
theorem doubleTripleBracket_cycle (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a b c : A) :
    doubleTripleBracket B a b c = tensorCycle3 R A (doubleTripleBracket B b c a) := by
  simp only [doubleTripleBracket_def, map_add, tensorCycle3_cube]; ac_rfl

/-- Additivity of `doubleTripleBracket` in the third argument. -/
theorem doubleTripleBracket_add_third (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a b c₁ c₂ : A) :
    doubleTripleBracket B a b (c₁ + c₂) =
      doubleTripleBracket B a b c₁ + doubleTripleBracket B a b c₂ := by
  simp only [doubleTripleBracket_def, map_add, LinearMap.add_apply]; ac_rfl

/-- `R`-scalar homogeneity of `doubleTripleBracket` in the third argument. -/
theorem doubleTripleBracket_smul_third (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (r : R) (a b c : A) :
    doubleTripleBracket B a b (r • c) = r • doubleTripleBracket B a b c := by
  simp only [doubleTripleBracket_def, map_smul, LinearMap.smul_apply, smul_add]

end SingleBracketDef

/-! ### General double brackets (`IsDoubleBracket`) and cyclic descent -/

section DoubleBracket
variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- A Van den Bergh **double bracket** on an associative unital `R`-algebra `A` is an `R`-bilinear
map `B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)` satisfying skew-symmetry `B b a = -(algTensorSwap R A (B a b))`
and the outer `A`-bimodule Leibniz rule in the second slot. -/
structure IsDoubleBracket (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) : Prop where
  /-- Skew-symmetry under exchanging inputs and swapping tensor factors. -/
  skew : ∀ a b : A, B b a = -(algTensorSwap R A (B a b))
  /-- Outer `A`-bimodule Leibniz rule in the second slot. -/
  leibniz_right : ∀ a b c : A,
    B a (b * c) = outerLeftMul R A b (B a c) + outerRightMul R A c (B a b)

/-- Characterization of `IsDoubleBracket B`. -/
theorem isDoubleBracket_iff (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) :
    IsDoubleBracket B ↔
      (∀ a b : A, B b a = -(algTensorSwap R A (B a b))) ∧
      (∀ a b c : A, B a (b * c) = outerLeftMul R A b (B a c) + outerRightMul R A c (B a b)) :=
  ⟨fun h ↦ ⟨h.skew, h.leibniz_right⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The zero bilinear map is a double bracket. -/
theorem isDoubleBracket_zero : IsDoubleBracket (0 : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) where
  skew _ _ := by simp
  leibniz_right _ _ _ := by simp

namespace IsDoubleBracket
variable {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}

/-- Sum of two double brackets is a double bracket. -/
theorem add {B₁ B₂ : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (h₁ : IsDoubleBracket B₁) (h₂ : IsDoubleBracket B₂) : IsDoubleBracket (B₁ + B₂) where
  skew a b := by
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      map_add, neg_add, h₁.skew a b, h₂.skew a b]
  leibniz_right a b c := by
    simp only [LinearMap.add_apply, map_add]
    rw [h₁.leibniz_right, h₂.leibniz_right]
    abel

/-- Scalar multiple of a double bracket is a double bracket. -/
theorem smul (r : R) (hB : IsDoubleBracket B) : IsDoubleBracket (r • B) where
  skew a b := by
    simp only [LinearMap.smul_apply, map_smul]
    rw [hB.skew a b, smul_neg]
  leibniz_right a b c := by
    simp only [LinearMap.smul_apply, map_smul]
    rw [hB.leibniz_right, smul_add]

/-- Every double bracket vanishes on `1` in the second slot. -/
theorem map_one_right (hB : IsDoubleBracket B) (a : A) : B a 1 = 0 := by
  have h := hB.leibniz_right a 1 1
  simp only [mul_one, outerLeftMul_one, outerRightMul_one] at h
  exact (left_eq_add.mp h)

/-- Every double bracket vanishes on `1` in the first slot. -/
theorem map_one_left (hB : IsDoubleBracket B) (a : A) : B 1 a = 0 := by
  rw [hB.skew a 1, hB.map_one_right a, map_zero, neg_zero]

/-- Every double bracket vanishes on scalars `algebraMap R A r` in the second slot. -/
theorem map_algebraMap_right (hB : IsDoubleBracket B) (a : A) (r : R) :
    B a (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hB.map_one_right, smul_zero]

/-- Every double bracket vanishes on scalars `algebraMap R A r` in the first slot. -/
theorem map_algebraMap_left (hB : IsDoubleBracket B) (r : R) (a : A) :
    B (algebraMap R A r) a = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, hB.map_one_left, smul_zero]

/-- Automatic inner `A`-bimodule Leibniz rule in the first slot of a double bracket. -/
theorem leibniz_left (hB : IsDoubleBracket B) (a b c : A) :
    B (a * b) c = innerLeftMul R A a (B b c) + innerRightMul R A b (B a c) := by
  rw [hB.skew c (a * b), hB.leibniz_right c a b, map_add,
    tensorSwap_outerLeftMul, tensorSwap_outerRightMul, neg_add,
    ← LinearMap.map_neg (innerLeftMul R A a), ← LinearMap.map_neg (innerRightMul R A b),
    ← hB.skew c b, ← hB.skew c a]

/-- For fixed `a : A`, `B a` lifts to a `TauCeti.DoubleDerivation R A`. -/
def toDoubleDerivation (hB : IsDoubleBracket B) (a : A) : DoubleDerivation R A where
  toLinearMap := B a
  map_one_eq_zero' := hB.map_one_right a
  leibniz' := hB.leibniz_right a

@[simp, grind =] theorem toDoubleDerivation_apply (hB : IsDoubleBracket B) (a b : A) :
    hB.toDoubleDerivation a b = B a b := (rfl)

/-- A double bracket lifts to `BimoduleDerivation R A (DoubleDerivation R A)` for the inner
`A`-bimodule structure on `DoubleDerivation R A`. -/
def toDoubleDerivationBimoduleDerivation (hB : IsDoubleBracket B) :
    BimoduleDerivation R A (DoubleDerivation R A) where
  toLinearMap :=
    { toFun := hB.toDoubleDerivation
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  map_one_eq_zero' := by ext b; exact hB.map_one_left b
  leibniz' a b := by
    ext c
    change B (a * b) c =
      (a • hB.toDoubleDerivation b) c + (op b • hB.toDoubleDerivation a) c
    exact hB.leibniz_left a b c

@[simp, grind =] theorem toDoubleDerivationBimoduleDerivation_apply
    (hB : IsDoubleBracket B) (a b : A) :
    hB.toDoubleDerivationBimoduleDerivation a b = B a b := (rfl)

/-- The single bracket satisfies the associative Leibniz rule in the second slot. -/
theorem singleBracket_leibniz_right (hB : IsDoubleBracket B) (a b c : A) :
    singleBracket B a (b * c) = b * singleBracket B a c + singleBracket B a b * c := by
  simp only [singleBracket_apply, hB.leibniz_right, map_add,
    mul'_outerLeftMul, mul'_outerRightMul]

/-- The single bracket vanishes on `1` in the second slot. -/
theorem singleBracket_map_one_right (hB : IsDoubleBracket B) (a : A) :
    singleBracket B a 1 = 0 := by
  rw [singleBracket_apply, hB.map_one_right, map_zero]

/-- The single bracket vanishes on `1` in the first slot. -/
theorem singleBracket_map_one_left (hB : IsDoubleBracket B) (a : A) :
    singleBracket B 1 a = 0 := by
  rw [singleBracket_apply, hB.map_one_left, map_zero]

/-- For fixed `a : A`, `singleBracket B a` is an associative `BimoduleDerivation R A A`. -/
def singleBracketBimoduleDerivation (hB : IsDoubleBracket B) (a : A) :
    BimoduleDerivation R A A where
  toLinearMap := singleBracket B a
  map_one_eq_zero' := hB.singleBracket_map_one_right a
  leibniz' b c := by
    simpa only [smul_eq_mul, op_smul_eq_mul] using hB.singleBracket_leibniz_right a b c

@[simp, grind =] theorem singleBracketBimoduleDerivation_apply
    (hB : IsDoubleBracket B) (a b : A) :
    hB.singleBracketBimoduleDerivation a b = singleBracket B a b := (rfl)

/-- The single bracket takes equal values on `a * b` and `b * a` in the first slot. -/
theorem singleBracket_mul_comm_left (hB : IsDoubleBracket B) (a b c : A) :
    singleBracket B (a * b) c = singleBracket B (b * a) c := by
  simp only [singleBracket_apply, hB.leibniz_left, map_add,
    mul'_innerLeftMul_eq_innerRightMul]
  exact add_comm _ _

/-- The single bracket vanishes on additive commutators in the first slot. -/
theorem singleBracket_commutator_left (hB : IsDoubleBracket B) (a b c : A) :
    singleBracket B (a * b - b * a) c = 0 := by
  rw [map_sub, LinearMap.sub_apply, hB.singleBracket_mul_comm_left, sub_self]

/-- `commutatorSubmodule R A` lies in the kernel of `singleBracket B` in the first slot. -/
theorem commutatorSubmodule_le_ker_singleBracket (hB : IsDoubleBracket B) :
    commutatorSubmodule R A ≤ LinearMap.ker (singleBracket B) :=
  (commutatorSubmodule_le_ker_iff (singleBracket B)).mpr fun a b ↦
    LinearMap.ext (hB.singleBracket_mul_comm_left a b)

/-- Skew-symmetry of the single bracket modulo `commutatorSubmodule R A`. -/
theorem singleBracket_skew_mem_commutator (hB : IsDoubleBracket B) (a b : A) :
    singleBracket B a b + singleBracket B b a ∈ commutatorSubmodule R A := by
  rw [singleBracket_apply, singleBracket_apply, hB.skew a b, map_neg, ← sub_eq_add_neg]
  exact mul'_sub_mul'_tensorSwap_mem_commutatorSubmodule R A (B a b)

/-- Every single bracket operator `{a, -}` preserves `commutatorSubmodule R A`. -/
theorem singleBracket_mem_commutator_right (hB : IsDoubleBracket B) (a : A) {b : A}
    (hb : b ∈ commutatorSubmodule R A) :
    singleBracket B a b ∈ commutatorSubmodule R A := by
  have hle : commutatorSubmodule R A ≤
      LinearMap.ker ((commutatorSubmodule R A).mkQ.comp (singleBracket B a)) := by
    rw [commutatorSubmodule_le_ker_iff]
    intro x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    have h : singleBracket B a (x * y) - singleBracket B a (y * x) =
        (x * singleBracket B a y - singleBracket B a y * x) +
          (singleBracket B a x * y - y * singleBracket B a x) := by
      rw [hB.singleBracket_leibniz_right, hB.singleBracket_leibniz_right]; abel
    rw [h]
    exact add_mem (mul_sub_mul_mem_commutatorSubmodule R A x _)
      (mul_sub_mul_mem_commutatorSubmodule R A _ y)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp (hle hb))

/-- Canonical descent of `singleBracket B` in the first slot to `cyclicQuotient R A`. -/
def cyclicAction (hB : IsDoubleBracket B) : cyclicQuotient R A →ₗ[R] (A →ₗ[R] A) :=
  Submodule.liftQ (commutatorSubmodule R A) (singleBracket B)
    hB.commutatorSubmodule_le_ker_singleBracket

/-- Explicit `Submodule.liftQ` formula for `IsDoubleBracket.cyclicAction`. -/
theorem cyclicAction_def (hB : IsDoubleBracket B) :
    hB.cyclicAction = Submodule.liftQ (commutatorSubmodule R A) (singleBracket B)
      hB.commutatorSubmodule_le_ker_singleBracket := (rfl)

@[simp, grind =] theorem cyclicAction_mk (hB : IsDoubleBracket B) (a b : A) :
    hB.cyclicAction (Submodule.Quotient.mk a) b = singleBracket B a b := (rfl)

/-- For every cyclic class `x : cyclicQuotient R A`, `cyclicAction hB x` is a derivation on `A`. -/
theorem cyclicAction_leibniz (hB : IsDoubleBracket B) (x : cyclicQuotient R A) (b c : A) :
    hB.cyclicAction x (b * c) = b * hB.cyclicAction x c + hB.cyclicAction x b * c := by
  induction x using Submodule.Quotient.induction_on with
  | _ a => exact hB.singleBracket_leibniz_right a b c

/-- Canonical `R`-linear map `cyclicQuotient R A →ₗ[R] BimoduleDerivation R A A`. -/
def cyclicActionBimoduleDerivation (hB : IsDoubleBracket B) :
    cyclicQuotient R A →ₗ[R] BimoduleDerivation R A A where
  toFun x :=
    { toLinearMap := hB.cyclicAction x
      map_one_eq_zero' := by
        induction x using Submodule.Quotient.induction_on with
        | _ a => exact hB.singleBracket_map_one_right a
      leibniz' b c := by
        simpa only [smul_eq_mul, op_smul_eq_mul] using hB.cyclicAction_leibniz x b c }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =] theorem cyclicActionBimoduleDerivation_mk (hB : IsDoubleBracket B) (a b : A) :
    hB.cyclicActionBimoduleDerivation (Submodule.Quotient.mk a) b = singleBracket B a b := (rfl)

/-- Canonical bracket on `cyclicQuotient R A = A / [A, A]` descended from `singleBracket B`. -/
def cyclicBracket (hB : IsDoubleBracket B) :
    cyclicQuotient R A →ₗ[R] cyclicQuotient R A →ₗ[R] cyclicQuotient R A :=
  Submodule.liftQ (commutatorSubmodule R A)
    { toFun a := Submodule.liftQ (commutatorSubmodule R A)
        ((commutatorSubmodule R A).mkQ.comp (singleBracket B a)) (fun b hb ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact hB.singleBracket_mem_commutator_right a hb)
      map_add' _ _ := Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
    ((commutatorSubmodule_le_ker_iff _).mpr fun a b ↦
      Submodule.linearMap_qext _ <| LinearMap.ext fun c ↦
        congrArg Submodule.Quotient.mk (hB.singleBracket_mul_comm_left a b c))

@[simp, grind =] theorem cyclicBracket_mk (hB : IsDoubleBracket B) (a b : A) :
    hB.cyclicBracket (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (singleBracket B a b) := (rfl)

/-- Skew-symmetry of `cyclicBracket` on `cyclicQuotient R A`. -/
theorem cyclicBracket_skew (hB : IsDoubleBracket B) (x y : cyclicQuotient R A) :
    hB.cyclicBracket y x = -hB.cyclicBracket x y := by
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
    induction y using Submodule.Quotient.induction_on with
    | _ b =>
      rw [cyclicBracket_mk, cyclicBracket_mk, eq_neg_iff_add_eq_zero, add_comm,
        ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      exact hB.singleBracket_skew_mem_commutator a b

/-- When `2` is invertible in `R`, `cyclicBracket` is alternating (`{x, x} = 0`). -/
theorem cyclicBracket_self [Invertible (2 : R)] (hB : IsDoubleBracket B)
    (x : cyclicQuotient R A) :
    hB.cyclicBracket x x = 0 := by
  have h2 : (2 : R) • hB.cyclicBracket x x = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp (hB.cyclicBracket_skew x x)]
  calc hB.cyclicBracket x x
      = (⅟(2 : R) * 2) • hB.cyclicBracket x x := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • hB.cyclicBracket x x) := by rw [mul_smul]
    _ = 0 := by rw [h2, smul_zero]

/-! #### Van den Bergh derivation rule and triple-multiplication identity -/

/-- `doubleTripleBracket` vanishes when the third argument is `1`. -/
theorem doubleTripleBracket_map_one_third (hB : IsDoubleBracket B) (a b : A) :
    doubleTripleBracket B a b 1 = 0 := by
  have h1 : doubleBracketLeft B 1 (B a b) = 0 := by
    induction B a b using TensorProduct.inductionOn with
    | tmul _ _ => simp [hB.map_one_left]
    | add _ _ hu hv => simp [hu, hv]
  simp only [doubleTripleBracket_def, hB.map_one_right, hB.map_one_left, map_zero, h1, add_zero]

/-- `doubleTripleBracket` vanishes when the first argument is `1`. -/
theorem doubleTripleBracket_map_one_first (hB : IsDoubleBracket B) (b c : A) :
    doubleTripleBracket B 1 b c = 0 := by
  rw [doubleTripleBracket_cycle, hB.doubleTripleBracket_map_one_third, map_zero]

/-- `doubleTripleBracket` vanishes when the second argument is `1`. -/
theorem doubleTripleBracket_map_one_second (hB : IsDoubleBracket B) (a c : A) :
    doubleTripleBracket B a 1 c = 0 := by
  rw [doubleTripleBracket_cycle, doubleTripleBracket_cycle,
    hB.doubleTripleBracket_map_one_third, map_zero, map_zero]

private theorem doubleBracketLeft_outerLeftMul (hB : IsDoubleBracket B)
    (a c : A) (z : A ⊗[R] A) :
    doubleBracketLeft B a (outerLeftMul R A c z) =
      tripleOuterLeftMul R A c (doubleBracketLeft B a z) + tripleMidMul R A (B a c) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    rw [outerLeftMul_tmul, doubleBracketLeft_tmul, hB.leibniz_right a c u,
      TensorProduct.add_tmul, doubleBracketLeft_tmul, tripleOuterLeftMul_tmul_left,
      outerRightMul_tmul_eq_tripleMidMul]
  | add _ _ h₁ h₂ => simp [h₁, h₂, add_add_add_comm]

private theorem doubleBracketLeft_outerRightMul (a c : A) (z : A ⊗[R] A) :
    doubleBracketLeft B a (outerRightMul R A c z) =
      tripleOuterRightMul R A c (doubleBracketLeft B a z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]

private theorem cycle3_doubleBracketLeft_innerLeftMul (b c : A) (z : A ⊗[R] A) :
    tensorCycle3 R A (doubleBracketLeft B b (innerLeftMul R A c z)) =
      tripleOuterLeftMul R A c (tensorCycle3 R A (doubleBracketLeft B b z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    rw [innerLeftMul_tmul, doubleBracketLeft_tmul, doubleBracketLeft_tmul, cycle3_tmul_innerLeftMul]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

private theorem cycle3_doubleBracketLeft_innerRightMul (hB : IsDoubleBracket B)
    (b c : A) (z : A ⊗[R] A) :
    tensorCycle3 R A (doubleBracketLeft B b (innerRightMul R A c z)) =
      tripleMidMul R A (algTensorSwap R A z) (B b c) +
        tripleOuterRightMul R A c (tensorCycle3 R A (doubleBracketLeft B b z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
    rw [innerRightMul_tmul, doubleBracketLeft_tmul, hB.leibniz_right b p c,
      TensorProduct.add_tmul, map_add, tensorSwap_tmul,
      cycle3_outerLeftMul_tmul_eq_tripleMidMul, cycle3_outerRightMul_tmul, doubleBracketLeft_tmul]
  | add _ _ h₁ h₂ => simp [h₁, h₂, add_add_add_comm]

private theorem cycle3_sq_doubleBracketLeft_mul (hB : IsDoubleBracket B)
    (c₁ c₂ : A) (z : A ⊗[R] A) :
    tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B (c₁ * c₂) z)) =
      tripleOuterLeftMul R A c₁ (tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c₂ z))) +
        tripleOuterRightMul R A c₂
          (tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c₁ z))) := by
  induction z using TensorProduct.inductionOn with
  | tmul γ _ =>
    rw [doubleBracketLeft_tmul, hB.leibniz_left c₁ c₂ γ, TensorProduct.add_tmul,
      map_add, map_add, cycle3_sq_innerLeftMul_tmul, cycle3_sq_innerRightMul_tmul,
      doubleBracketLeft_tmul, doubleBracketLeft_tmul]
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂, map_add, map_add, map_add, map_add, map_add, map_add,
      map_add, map_add, add_add_add_comm]

/-- Van den Bergh's outer derivation property for `doubleTripleBracket` in the third slot. -/
theorem doubleTripleBracket_leibniz_third (hB : IsDoubleBracket B) (a b c₁ c₂ : A) :
    doubleTripleBracket B a b (c₁ * c₂) =
      tripleOuterLeftMul R A c₁ (doubleTripleBracket B a b c₂) +
        tripleOuterRightMul R A c₂ (doubleTripleBracket B a b c₁) := by
  rw [doubleTripleBracket_def, doubleTripleBracket_def, doubleTripleBracket_def,
    hB.leibniz_right b c₁ c₂, hB.leibniz_left c₁ c₂ a]
  simp only [map_add]
  rw [hB.doubleBracketLeft_outerLeftMul a c₁ (B b c₂),
    doubleBracketLeft_outerRightMul a c₂ (B b c₁),
    cycle3_doubleBracketLeft_innerLeftMul b c₁ (B c₂ a),
    hB.cycle3_doubleBracketLeft_innerRightMul b c₂ (B c₁ a),
    hB.cycle3_sq_doubleBracketLeft_mul c₁ c₂ (B a b)]
  have hswap : algTensorSwap R A (B c₁ a) = -(B a c₁) := by
    rw [hB.skew a c₁, map_neg, algTensorSwap_algTensorSwap]
  rw [hswap, map_neg, LinearMap.neg_apply]
  abel

private theorem tripleMul_doubleBracketLeft_add_cycle3 (hB : IsDoubleBracket B)
    (a : A) (z : A ⊗[R] A) :
    tripleMul R A (doubleBracketLeft B a z) +
        tripleMul R A (tensorCycle3 R A (doubleBracketLeft B a (algTensorSwap R A z))) =
      singleBracket B a (LinearMap.mul' R A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    rw [tensorSwap_tmul, doubleBracketLeft_tmul, doubleBracketLeft_tmul,
      tripleMul_tmul_left, tripleMul_cycle3_tmul, LinearMap.mul'_apply,
      hB.singleBracket_leibniz_right a u v, singleBracket_apply, singleBracket_apply, add_comm]
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
      add_add_add_comm, h₁, h₂]

private theorem tripleMul_cycle3_sq_add_swap (hB : IsDoubleBracket B) (c : A) (z : A ⊗[R] A) :
    tripleMul R A (tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c z))) +
        tripleMul R A (tensorCycle3 R A (tensorCycle3 R A
          (doubleBracketLeft B c (algTensorSwap R A z)))) =
      -(singleBracket B (LinearMap.mul' R A z) c) := by
  induction z using TensorProduct.inductionOn with
  | tmul γ δ =>
    rw [tensorSwap_tmul, doubleBracketLeft_tmul, doubleBracketLeft_tmul,
      tripleMul_cycle3_sq_tmul, tripleMul_cycle3_sq_tmul, LinearMap.mul'_apply,
      singleBracket_apply, hB.leibniz_left γ δ c, map_add, neg_add]
    have h1 : algTensorSwap R A (B c γ) = -(B γ c) := by rw [hB.skew c γ, neg_neg]
    have h2 : algTensorSwap R A (B c δ) = -(B δ c) := by rw [hB.skew c δ, neg_neg]
    rw [h1, h2, map_neg, map_neg, map_neg, map_neg,
      ← mul'_innerLeftMul_eq_innerRightMul R A γ (B δ c), add_comm]
  | add _ _ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, neg_add]
    rw [add_add_add_comm, h₁, h₂]

/-- Fundamental Van den Bergh identity relating `tripleMul` of `doubleTripleBracket` to the
Loday–Leibniz defect of `singleBracket B`. -/
theorem tripleMul_doubleTripleBracket_sub (hB : IsDoubleBracket B) (a b c : A) :
    tripleMul R A (doubleTripleBracket B a b c) -
        tripleMul R A (doubleTripleBracket B b a c) =
      singleBracket B a (singleBracket B b c) -
        singleBracket B b (singleBracket B a c) -
        singleBracket B (singleBracket B a b) c := by
  have h1 : tripleMul R A (doubleBracketLeft B a (B b c)) -
      tripleMul R A (tensorCycle3 R A (doubleBracketLeft B a (B c b))) =
      singleBracket B a (singleBracket B b c) := by
    rw [hB.skew b c, map_neg, map_neg, map_neg, sub_neg_eq_add]
    exact hB.tripleMul_doubleBracketLeft_add_cycle3 a (B b c)
  have h2 : tripleMul R A (doubleBracketLeft B b (B a c)) -
      tripleMul R A (tensorCycle3 R A (doubleBracketLeft B b (B c a))) =
      singleBracket B b (singleBracket B a c) := by
    rw [hB.skew a c, map_neg, map_neg, map_neg, sub_neg_eq_add]
    exact hB.tripleMul_doubleBracketLeft_add_cycle3 b (B a c)
  have h3 : tripleMul R A (tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c (B a b)))) -
      tripleMul R A (tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c (B b a)))) =
      -(singleBracket B (singleBracket B a b) c) := by
    rw [hB.skew a b, map_neg, map_neg, map_neg, map_neg, sub_neg_eq_add]
    exact hB.tripleMul_cycle3_sq_add_swap c (B a b)
  simp only [doubleTripleBracket_def, map_add]
  rw [← sub_eq_zero]
  have hcomb :
      (tripleMul R A (doubleBracketLeft B a (B b c)) -
        tripleMul R A (tensorCycle3 R A (doubleBracketLeft B a (B c b)))) -
      (tripleMul R A (doubleBracketLeft B b (B a c)) -
        tripleMul R A (tensorCycle3 R A (doubleBracketLeft B b (B c a)))) +
      (tripleMul R A (tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c (B a b)))) -
        tripleMul R A (tensorCycle3 R A (tensorCycle3 R A (doubleBracketLeft B c (B b a))))) =
      singleBracket B a (singleBracket B b c) - singleBracket B b (singleBracket B a c) -
        singleBracket B (singleBracket B a b) c := by
    rw [h1, h2, h3, ← sub_eq_add_neg]
  rw [← hcomb]; abel

end IsDoubleBracket

/-! ### Double Poisson brackets (`IsDoublePoissonBracket`) and Van den Bergh's Jacobi theorem -/

/-- A Van den Bergh **double Poisson bracket** on an associative unital `R`-algebra `A` is a double
bracket `B` satisfying the double Jacobi identity `doubleTripleBracket B a b c = 0`. -/
structure IsDoublePoissonBracket (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) : Prop
    extends IsDoubleBracket B where
  /-- The double Jacobi identity in `(A ⊗[R] A) ⊗[R] A`. -/
  jacobi : ∀ a b c : A, doubleTripleBracket B a b c = 0

/-- Characterization of `IsDoublePoissonBracket B`. -/
theorem isDoublePoissonBracket_iff (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) :
    IsDoublePoissonBracket B ↔
      IsDoubleBracket B ∧ ∀ a b c : A, doubleTripleBracket B a b c = 0 :=
  ⟨fun h ↦ ⟨h.toIsDoubleBracket, h.jacobi⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The zero bilinear map is a double Poisson bracket. -/
theorem isDoublePoissonBracket_zero :
    IsDoublePoissonBracket (0 : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) where
  toIsDoubleBracket := isDoubleBracket_zero
  jacobi _ _ _ := by simp [doubleTripleBracket_def]

namespace IsDoublePoissonBracket
variable {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}

/-- Van den Bergh's left-action Loday–Leibniz identity:
`{a, {b, c}} - {b, {a, c}} = {{a, b}, c}`. -/
theorem singleBracket_leibniz_bracket (hB : IsDoublePoissonBracket B) (a b c : A) :
    singleBracket B a (singleBracket B b c) - singleBracket B b (singleBracket B a c) =
      singleBracket B (singleBracket B a b) c := by
  have h := hB.toIsDoubleBracket.tripleMul_doubleTripleBracket_sub a b c
  rw [hB.jacobi a b c, hB.jacobi b a c, map_zero, sub_self] at h
  exact sub_eq_zero.mp h.symm

/-- Equivalent derivation form: `{a, {b, c}} = {{a, b}, c} + {b, {a, c}}`. -/
theorem singleBracket_loday (hB : IsDoublePoissonBracket B) (a b c : A) :
    singleBracket B a (singleBracket B b c) =
      singleBracket B (singleBracket B a b) c + singleBracket B b (singleBracket B a c) := by
  rw [← hB.singleBracket_leibniz_bracket a b c, sub_add_cancel]

/-- The action `cyclicAction` of `cyclicQuotient R A` on `A` is a Lie-algebra representation. -/
theorem cyclicAction_lie (hB : IsDoublePoissonBracket B) (x y : cyclicQuotient R A) (c : A) :
    hB.toIsDoubleBracket.cyclicAction (hB.toIsDoubleBracket.cyclicBracket x y) c =
      hB.toIsDoubleBracket.cyclicAction x (hB.toIsDoubleBracket.cyclicAction y c) -
        hB.toIsDoubleBracket.cyclicAction y (hB.toIsDoubleBracket.cyclicAction x c) := by
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
    induction y using Submodule.Quotient.induction_on with
    | _ b => exact (hB.singleBracket_leibniz_bracket a b c).symm

/-- The induced bracket on `cyclicQuotient R A` satisfies the Leibniz identity. -/
theorem cyclicBracket_leibniz (hB : IsDoublePoissonBracket B)
    (x y z : cyclicQuotient R A) :
    hB.toIsDoubleBracket.cyclicBracket x (hB.toIsDoubleBracket.cyclicBracket y z) =
      hB.toIsDoubleBracket.cyclicBracket (hB.toIsDoubleBracket.cyclicBracket x y) z +
        hB.toIsDoubleBracket.cyclicBracket y (hB.toIsDoubleBracket.cyclicBracket x z) := by
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
    induction y using Submodule.Quotient.induction_on with
    | _ b =>
      induction z using Submodule.Quotient.induction_on with
      | _ c =>
        simp only [IsDoubleBracket.cyclicBracket_mk, ← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (hB.singleBracket_loday a b c)

/-- Van den Bergh's Jacobi theorem: `cyclicBracket` satisfies the Jacobi identity on
`cyclicQuotient R A`. -/
theorem cyclicBracket_jacobi (hB : IsDoublePoissonBracket B) (x y z : cyclicQuotient R A) :
    hB.toIsDoubleBracket.cyclicBracket x (hB.toIsDoubleBracket.cyclicBracket y z) +
      hB.toIsDoubleBracket.cyclicBracket y (hB.toIsDoubleBracket.cyclicBracket z x) +
      hB.toIsDoubleBracket.cyclicBracket z (hB.toIsDoubleBracket.cyclicBracket x y) = 0 := by
  rw [hB.cyclicBracket_leibniz x y z,
    hB.toIsDoubleBracket.cyclicBracket_skew x z, map_neg,
    hB.toIsDoubleBracket.cyclicBracket_skew (hB.toIsDoubleBracket.cyclicBracket x y) z]
  abel

end IsDoublePoissonBracket

end DoubleBracket

section CommRingAlgebra
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- When `A` is commutative, `singleBracket B a` lifts to a Mathlib `Derivation R A A`. -/
def IsDoubleBracket.singleBracketDerivation {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (hB : IsDoubleBracket B) (a : A) : Derivation R A A where
  toLinearMap := singleBracket B a
  map_one_eq_zero' := hB.singleBracket_map_one_right a
  leibniz' b c := by
    simpa only [smul_eq_mul, mul_comm _ c] using hB.singleBracket_leibniz_right a b c

@[simp, grind =] theorem IsDoubleBracket.singleBracketDerivation_apply
    {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)} (hB : IsDoubleBracket B) (a b : A) :
    hB.singleBracketDerivation a b = singleBracket B a b := (rfl)

/-- When `A` is commutative, `cyclicAction` lifts to `cyclicQuotient R A →ₗ[R] Derivation R A A`. -/
def IsDoubleBracket.cyclicActionDerivation {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (hB : IsDoubleBracket B) : cyclicQuotient R A →ₗ[R] Derivation R A A where
  toFun x :=
    { toLinearMap := hB.cyclicAction x
      map_one_eq_zero' := by
        induction x using Submodule.Quotient.induction_on with
        | _ a => exact hB.singleBracket_map_one_right a
      leibniz' b c := by
        simpa only [smul_eq_mul, mul_comm _ c] using hB.cyclicAction_leibniz x b c }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =] theorem IsDoubleBracket.cyclicActionDerivation_mk
    {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)} (hB : IsDoubleBracket B) (a b : A) :
    hB.cyclicActionDerivation (Submodule.Quotient.mk a) b = singleBracket B a b := (rfl)

end CommRingAlgebra

/-! ### Derivations and explicit double brackets on `TensorAlgebra R V` -/

section TensorAlgebraDerivations

namespace DoubleDerivation
variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Ground-semiring scalar multiplication commutes with inner left `A`-multiplication. -/
instance instSMulCommClassLeft : SMulCommClass R A (DoubleDerivation R A) where
  smul_comm r c Θ := by
    ext a
    exact ((innerLeftMul R A c).map_smul r (Θ a)).symm

/-- Ground-semiring scalar multiplication commutes with inner right `Aᵐᵒᵖ`-multiplication. -/
instance instSMulCommClassRight : SMulCommClass R Aᵐᵒᵖ (DoubleDerivation R A) where
  smul_comm r d Θ := by
    ext a
    exact ((innerRightMul R A d.unop).map_smul r (Θ a)).symm

end DoubleDerivation

namespace BimoduleDerivation
variable (R : Type u) (V : Type v) (M : Type w)
  [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid M] [Module R M]
  [Module (TensorAlgebra R V) M] [Module (TensorAlgebra R V)ᵐᵒᵖ M]
  [IsScalarTower R (TensorAlgebra R V) M] [IsScalarTower R (TensorAlgebra R V)ᵐᵒᵖ M]
  [SMulCommClass (TensorAlgebra R V) (TensorAlgebra R V)ᵐᵒᵖ M]
  [SMulCommClass R (TensorAlgebra R V) M] [SMulCommClass R (TensorAlgebra R V)ᵐᵒᵖ M]

private def toTrivSqZeroExtHom (D : BimoduleDerivation R (TensorAlgebra R V) M) :
    TensorAlgebra R V →ₐ[R] TrivSqZeroExt (TensorAlgebra R V) M where
  toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
  map_one' := by simp
  map_mul' a b := by ext <;> simp [D.leibniz, add_comm]
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp
  commutes' r := by
    ext
    · simp [Algebra.algebraMap_eq_smul_one]
    · rw [Algebra.algebraMap_eq_smul_one (A := TrivSqZeroExt (TensorAlgebra R V) M) r]; simp

private def mkTrivSqZeroExtGen (f : V →ₗ[R] M) :
    V →ₗ[R] TrivSqZeroExt (TensorAlgebra R V) M where
  toFun v := TrivSqZeroExt.inl (TensorAlgebra.ι R v) + TrivSqZeroExt.inr (f v)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Evaluation on `TensorAlgebra.ι R` defines an `R`-linear isomorphism
`BimoduleDerivation R (TensorAlgebra R V) M ≃ₗ[R] (V →ₗ[R] M)`. -/
def tensorAlgebraEquiv :
    BimoduleDerivation R (TensorAlgebra R V) M ≃ₗ[R] (V →ₗ[R] M) where
  toFun D := D.toLinearMap.comp (TensorAlgebra.ι R)
  invFun f :=
    let Φ := TensorAlgebra.lift R (mkTrivSqZeroExtGen R V M f)
    have hfst : (TrivSqZeroExt.fstHom R (TensorAlgebra R V) M).comp Φ =
        AlgHom.id R (TensorAlgebra R V) :=
      TensorAlgebra.hom_ext <| LinearMap.ext fun v ↦ by simp [Φ, mkTrivSqZeroExtGen]
    have hfst_apply : ∀ a : TensorAlgebra R V, (Φ a).fst = a := fun a ↦ congr($hfst a)
    { toLinearMap :=
        ((TrivSqZeroExt.sndHom (TensorAlgebra R V) M).restrictScalars R).comp Φ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' a b := by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
          TrivSqZeroExt.sndHom_apply, map_mul, TrivSqZeroExt.snd_mul, hfst_apply] }
  left_inv D := by
    ext a
    have hΦ : TensorAlgebra.lift R (mkTrivSqZeroExtGen R V M
        (D.toLinearMap.comp (TensorAlgebra.ι R))) = toTrivSqZeroExtHom R V M D :=
      TensorAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
        simp [mkTrivSqZeroExtGen, toTrivSqZeroExtHom]
    simpa [toTrivSqZeroExtHom] using congrArg TrivSqZeroExt.snd congr($hΦ a)
  right_inv f := LinearMap.ext fun v ↦ by simp [mkTrivSqZeroExtGen]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem tensorAlgebraEquiv_apply
    (D : BimoduleDerivation R (TensorAlgebra R V) M) (v : V) :
    tensorAlgebraEquiv R V M D v = D (TensorAlgebra.ι R v) := (rfl)

@[simp, grind =] theorem tensorAlgebraEquiv_symm_ι (f : V →ₗ[R] M) (v : V) :
    (tensorAlgebraEquiv R V M).symm f (TensorAlgebra.ι R v) = f v :=
  DFunLike.congr_fun ((tensorAlgebraEquiv R V M).apply_symm_apply f) v

/-- Two bimodule derivations on `TensorAlgebra R V` agree if they agree on all generators. -/
theorem tensorAlgebra_ext {D₁ D₂ : BimoduleDerivation R (TensorAlgebra R V) M}
    (h : ∀ v : V, D₁ (TensorAlgebra.ι R v) = D₂ (TensorAlgebra.ι R v)) : D₁ = D₂ :=
  (tensorAlgebraEquiv R V M).injective <| LinearMap.ext h

end BimoduleDerivation

namespace DoubleDerivation
variable (R : Type u) (V : Type v) [CommRing R] [AddCommMonoid V] [Module R V]

/-- Evaluation on `TensorAlgebra.ι R` defines an `R`-linear isomorphism
`DoubleDerivation R (TensorAlgebra R V) ≃ₗ[R] (V →ₗ[R] (TensorAlgebra R V ⊗[R] TensorAlgebra R V))`.
-/
noncomputable def tensorAlgebraEquiv :
    DoubleDerivation R (TensorAlgebra R V) ≃ₗ[R]
      (V →ₗ[R] (TensorAlgebra R V ⊗[R] TensorAlgebra R V)) :=
  let T := TensorAlgebra R V
  let e : EnvelopingBimodule R T (T ⊗[R] Tᵐᵒᵖ) ≃ₗ[R] (T ⊗[R] T) :=
    (EnvelopingBimodule.of R T (T ⊗[R] Tᵐᵒᵖ)).symm.trans (tensorEquivEnveloping R T).symm
  ((equivBimoduleDerivationEnveloping R T).trans
    (BimoduleDerivation.tensorAlgebraEquiv R V (EnvelopingBimodule R T (T ⊗[R] Tᵐᵒᵖ)))).trans
    { toFun g := e.toLinearMap.comp g
      invFun g := e.symm.toLinearMap.comp g
      left_inv g := LinearMap.ext fun v ↦ e.symm_apply_apply (g v)
      right_inv g := LinearMap.ext fun v ↦ e.apply_symm_apply (g v)
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := LinearMap.ext fun _ ↦ by simp }

@[simp, grind =] theorem tensorAlgebraEquiv_apply
    (Θ : DoubleDerivation R (TensorAlgebra R V)) (v : V) :
    tensorAlgebraEquiv R V Θ v = Θ (TensorAlgebra.ι R v) := by
  simp [tensorAlgebraEquiv]

@[simp, grind =] theorem tensorAlgebraEquiv_symm_ι
    (f : V →ₗ[R] (TensorAlgebra R V ⊗[R] TensorAlgebra R V)) (v : V) :
    (tensorAlgebraEquiv R V).symm f (TensorAlgebra.ι R v) = f v := by
  have h := DFunLike.congr_fun ((tensorAlgebraEquiv R V).apply_symm_apply f) v
  simpa only [tensorAlgebraEquiv_apply] using h

/-- Two double derivations on `TensorAlgebra R V` agree if they agree on all generators. -/
theorem tensorAlgebra_ext {Θ₁ Θ₂ : DoubleDerivation R (TensorAlgebra R V)}
    (h : ∀ v : V, Θ₁ (TensorAlgebra.ι R v) = Θ₂ (TensorAlgebra.ι R v)) : Θ₁ = Θ₂ :=
  (tensorAlgebraEquiv R V).injective <| LinearMap.ext fun v ↦ by simp [h v]

end DoubleDerivation

end TensorAlgebraDerivations

section TensorAlgebraDoubleBracket
variable {R : Type u} {V : Type v} [CommRing R] [AddCommMonoid V] [Module R V]

private noncomputable def tensorDoubleBracketGen (ω : V →ₗ[R] V →ₗ[R] R) :
    V →ₗ[R] DoubleDerivation R (TensorAlgebra R V) where
  toFun v := (DoubleDerivation.tensorAlgebraEquiv R V).symm
    ((ω v).smulRight ((1 : TensorAlgebra R V) ⊗ₜ[R] (1 : TensorAlgebra R V)))
  map_add' _ _ := DoubleDerivation.tensorAlgebra_ext R V fun _ ↦ by simp [add_smul]
  map_smul' _ _ := DoubleDerivation.tensorAlgebra_ext R V fun _ ↦ by simp [mul_smul]

/-- Bimodule derivation `TensorAlgebra R V → DoubleDerivation R (TensorAlgebra R V)` induced by a
bilinear form `ω : V →ₗ[R] V →ₗ[R] R`. -/
noncomputable def tensorDoubleBracketDeriv (ω : V →ₗ[R] V →ₗ[R] R) :
    BimoduleDerivation R (TensorAlgebra R V) (DoubleDerivation R (TensorAlgebra R V)) :=
  (BimoduleDerivation.tensorAlgebraEquiv R V (DoubleDerivation R (TensorAlgebra R V))).symm
    (tensorDoubleBracketGen ω)

/-- The explicit Van den Bergh double bracket on `TensorAlgebra R V` induced by ANY bilinear form
`ω : V →ₗ[R] V →ₗ[R] R`, uniquely characterized by the outer/inner Leibniz rules and
`tensorDoubleBracket ω (ι R v) (ι R w) = ω v w • (1 ⊗ₜ 1)`. -/
noncomputable def tensorDoubleBracket (ω : V →ₗ[R] V →ₗ[R] R) :
    TensorAlgebra R V →ₗ[R] TensorAlgebra R V →ₗ[R]
      (TensorAlgebra R V ⊗[R] TensorAlgebra R V) where
  toFun a := (tensorDoubleBracketDeriv ω a).toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Explicit definition formula for `TauCeti.tensorDoubleBracket`. -/
theorem tensorDoubleBracket_def (ω : V →ₗ[R] V →ₗ[R] R) (a : TensorAlgebra R V) :
    tensorDoubleBracket ω a = (tensorDoubleBracketDeriv ω a).toLinearMap := (rfl)

@[simp, grind =] theorem tensorDoubleBracket_ι_ι (ω : V →ₗ[R] V →ₗ[R] R) (v w : V) :
    tensorDoubleBracket ω (TensorAlgebra.ι R v) (TensorAlgebra.ι R w) =
      ω v w • ((1 : TensorAlgebra R V) ⊗ₜ[R] (1 : TensorAlgebra R V)) := by
  change tensorDoubleBracketDeriv ω (TensorAlgebra.ι R v) (TensorAlgebra.ι R w) = _
  rw [tensorDoubleBracketDeriv, BimoduleDerivation.tensorAlgebraEquiv_symm_ι]
  simp [tensorDoubleBracketGen]

@[simp, grind =] theorem tensorDoubleBracket_map_one_right (ω : V →ₗ[R] V →ₗ[R] R)
    (a : TensorAlgebra R V) :
    tensorDoubleBracket ω a 1 = 0 :=
  (tensorDoubleBracketDeriv ω a).map_one_eq_zero

@[simp, grind =] theorem tensorDoubleBracket_map_one_left (ω : V →ₗ[R] V →ₗ[R] R)
    (b : TensorAlgebra R V) :
    tensorDoubleBracket ω 1 b = 0 := by
  change (tensorDoubleBracketDeriv ω 1) b = 0
  rw [BimoduleDerivation.map_one_eq_zero]; rfl

@[simp, grind =] theorem tensorDoubleBracket_map_algebraMap_right (ω : V →ₗ[R] V →ₗ[R] R)
    (a : TensorAlgebra R V) (r : R) :
    tensorDoubleBracket ω a (algebraMap R (TensorAlgebra R V) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, tensorDoubleBracket_map_one_right, smul_zero]

@[simp, grind =] theorem tensorDoubleBracket_map_algebraMap_left (ω : V →ₗ[R] V →ₗ[R] R)
    (r : R) (b : TensorAlgebra R V) :
    tensorDoubleBracket ω (algebraMap R (TensorAlgebra R V) r) b = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
    tensorDoubleBracket_map_one_left, smul_zero]

/-- Outer Leibniz rule in the second slot of `tensorDoubleBracket ω` (valid for any `ω`). -/
theorem tensorDoubleBracket_leibniz_right (ω : V →ₗ[R] V →ₗ[R] R)
    (a b c : TensorAlgebra R V) :
    tensorDoubleBracket ω a (b * c) =
      outerLeftMul R (TensorAlgebra R V) b (tensorDoubleBracket ω a c) +
        outerRightMul R (TensorAlgebra R V) c (tensorDoubleBracket ω a b) :=
  (tensorDoubleBracketDeriv ω a).leibniz b c

/-- Inner Leibniz rule in the first slot of `tensorDoubleBracket ω` (valid for any `ω`). -/
theorem tensorDoubleBracket_leibniz_left (ω : V →ₗ[R] V →ₗ[R] R)
    (a b c : TensorAlgebra R V) :
    tensorDoubleBracket ω (a * b) c =
      innerLeftMul R (TensorAlgebra R V) a (tensorDoubleBracket ω b c) +
        innerRightMul R (TensorAlgebra R V) b (tensorDoubleBracket ω a c) := by
  change (tensorDoubleBracketDeriv ω (a * b)) c = _
  rw [BimoduleDerivation.leibniz]; rfl

/-- On `TensorAlgebra R V`, a bilinear map satisfying the inner/outer Leibniz rules and vanishing
on `1` is skew-symmetric if and only if it is skew-symmetric on generators. -/
theorem skew_of_tensorAlgebra_generators
    (B : TensorAlgebra R V →ₗ[R] TensorAlgebra R V →ₗ[R]
      (TensorAlgebra R V ⊗[R] TensorAlgebra R V))
    (h1r : ∀ a, B a 1 = 0) (h1l : ∀ b, B 1 b = 0)
    (hR : ∀ a b c, B a (b * c) = outerLeftMul R (TensorAlgebra R V) b (B a c) +
      outerRightMul R (TensorAlgebra R V) c (B a b))
    (hL : ∀ a b c, B (a * b) c = innerLeftMul R (TensorAlgebra R V) a (B b c) +
      innerRightMul R (TensorAlgebra R V) b (B a c))
    (hgen : ∀ v w : V, B (TensorAlgebra.ι R w) (TensorAlgebra.ι R v) =
      -(algTensorSwap R (TensorAlgebra R V) (B (TensorAlgebra.ι R v) (TensorAlgebra.ι R w))))
    (a b : TensorAlgebra R V) :
    B b a = -(algTensorSwap R (TensorAlgebra R V) (B a b)) := by
  induction a using TensorAlgebra.induction generalizing b with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, h1r, h1l]
  | add _ _ ha₁ ha₂ =>
    simp only [map_add, LinearMap.add_apply, neg_add, ha₁, ha₂]
  | mul a₁ a₂ ha₁ ha₂ =>
    rw [hR b a₁ a₂, hL a₁ a₂ b, ha₁ b, ha₂ b, map_add, neg_add,
      tensorSwap_innerLeftMul, tensorSwap_innerRightMul, LinearMap.map_neg, LinearMap.map_neg]
  | ι v =>
    induction b using TensorAlgebra.induction with
    | algebraMap r =>
      simp [Algebra.algebraMap_eq_smul_one, h1r, h1l]
    | add _ _ hb₁ hb₂ =>
      simp only [map_add, LinearMap.add_apply, neg_add, hb₁, hb₂]
    | mul b₁ b₂ hb₁ hb₂ =>
      rw [hL b₁ b₂, hR (TensorAlgebra.ι R v) b₁ b₂, hb₁, hb₂, map_add, neg_add,
        tensorSwap_outerLeftMul, tensorSwap_outerRightMul, LinearMap.map_neg, LinearMap.map_neg]
    | ι w => exact hgen v w

/-- `tensorDoubleBracket ω` is a double bracket if `ω` is skew-symmetric. -/
theorem tensorDoubleBracket_isDoubleBracket (ω : V →ₗ[R] V →ₗ[R] R)
    (hω : ∀ v w : V, ω w v = -ω v w) :
    IsDoubleBracket (tensorDoubleBracket ω) where
  skew a b := skew_of_tensorAlgebra_generators (tensorDoubleBracket ω)
    (tensorDoubleBracket_map_one_right ω) (tensorDoubleBracket_map_one_left ω)
    (tensorDoubleBracket_leibniz_right ω) (tensorDoubleBracket_leibniz_left ω)
    (fun v w ↦ by
      rw [tensorDoubleBracket_ι_ι, tensorDoubleBracket_ι_ι, map_smul, tensorSwap_tmul,
        hω v w, neg_smul])
    a b
  leibniz_right := tensorDoubleBracket_leibniz_right ω

/-- Exact characterization: `tensorDoubleBracket ω` is a double bracket if and only if `ω` is
skew-symmetric. -/
theorem isDoubleBracket_tensorDoubleBracket_iff (ω : V →ₗ[R] V →ₗ[R] R) :
    IsDoubleBracket (tensorDoubleBracket ω) ↔ ∀ v w : V, ω w v = -ω v w := by
  refine ⟨fun h v w ↦ ?_, tensorDoubleBracket_isDoubleBracket ω⟩
  have hs := h.skew (TensorAlgebra.ι R v) (TensorAlgebra.ι R w)
  rw [tensorDoubleBracket_ι_ι, tensorDoubleBracket_ι_ι, map_smul, tensorSwap_tmul, ← neg_smul] at hs
  have hev := congrArg (fun z ↦ TensorAlgebra.algebraMapInv (LinearMap.mul' R _ z)) hs
  simpa only [map_smul, LinearMap.mul'_apply, mul_one, map_one, smul_eq_mul, mul_one] using hev

/-- On `TensorAlgebra R V`, a double bracket `B` is double Poisson if and only if
`doubleTripleBracket B` vanishes on all triples of generators `TensorAlgebra.ι R`. -/
theorem isDoublePoissonBracket_of_tensorAlgebra_generators
    {B : TensorAlgebra R V →ₗ[R] TensorAlgebra R V →ₗ[R]
      (TensorAlgebra R V ⊗[R] TensorAlgebra R V)}
    (hB : IsDoubleBracket B)
    (hgen : ∀ u v w : V,
      doubleTripleBracket B (TensorAlgebra.ι R u) (TensorAlgebra.ι R v) (TensorAlgebra.ι R w) = 0) :
    IsDoublePoissonBracket B where
  toIsDoubleBracket := hB
  jacobi a b c := by
    have step : ∀ x y : TensorAlgebra R V,
        (∀ w : V, doubleTripleBracket B x y (TensorAlgebra.ι R w) = 0) →
        ∀ z : TensorAlgebra R V, doubleTripleBracket B x y z = 0 := by
      intro x y hw z
      induction z using TensorAlgebra.induction with
      | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, doubleTripleBracket_smul_third,
          hB.doubleTripleBracket_map_one_third, smul_zero]
      | ι w => exact hw w
      | mul z₁ z₂ hz₁ hz₂ =>
        rw [hB.doubleTripleBracket_leibniz_third x y z₁ z₂, hz₁, hz₂, map_zero, map_zero, add_zero]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [doubleTripleBracket_add_third, hz₁, hz₂, add_zero]
    refine step a b (fun w ↦ ?_) c
    rw [doubleTripleBracket_cycle]
    suffices h1 : doubleTripleBracket B b (TensorAlgebra.ι R w) a = 0 by rw [h1, map_zero]
    refine step b (TensorAlgebra.ι R w) (fun u ↦ ?_) a
    rw [doubleTripleBracket_cycle]
    suffices h2 : doubleTripleBracket B (TensorAlgebra.ι R w) (TensorAlgebra.ι R u) b = 0 by
      rw [h2, map_zero]
    exact step (TensorAlgebra.ι R w) (TensorAlgebra.ι R u) (fun v ↦ hgen w u v) b

/-- `tensorDoubleBracket ω` is a double Poisson bracket whenever `ω` is skew-symmetric. -/
theorem tensorDoubleBracket_isDoublePoissonBracket (ω : V →ₗ[R] V →ₗ[R] R)
    (hω : ∀ v w : V, ω w v = -ω v w) :
    IsDoublePoissonBracket (tensorDoubleBracket ω) := by
  refine isDoublePoissonBracket_of_tensorAlgebra_generators
    (tensorDoubleBracket_isDoubleBracket ω hω) fun u v w ↦ ?_
  simp only [doubleTripleBracket_def, tensorDoubleBracket_ι_ι, map_smul,
    doubleBracketLeft_tmul, tensorDoubleBracket_map_one_right, TensorProduct.zero_tmul,
    smul_zero, map_zero, add_zero]

/-- Exact characterization: `tensorDoubleBracket ω` is a double Poisson bracket if and only if
`ω` is skew-symmetric. -/
theorem isDoublePoissonBracket_tensorDoubleBracket_iff (ω : V →ₗ[R] V →ₗ[R] R) :
    IsDoublePoissonBracket (tensorDoubleBracket ω) ↔ ∀ v w : V, ω w v = -ω v w :=
  ⟨fun h ↦ (isDoubleBracket_tensorDoubleBracket_iff ω).mp h.toIsDoubleBracket,
    tensorDoubleBracket_isDoublePoissonBracket ω⟩

/-! ### Explicit word-product formulas on `TensorAlgebra R V` -/

private theorem sum_fin_cons {M : Type*} [AddCommMonoid M] {α : Type*} (x : α) (l : List α)
    (f : Fin (x :: l).length → M) :
    ∑ i : Fin (x :: l).length, f i =
      f ⟨0, Nat.zero_lt_succ _⟩ + ∑ i : Fin l.length, f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
  Fin.sum_univ_succ (n := l.length) fun i ↦ f ⟨i.val, i.isLt⟩

/-- Double bracket of a monomial word `(l.map (TensorAlgebra.ι R)).prod` with a generator
`TensorAlgebra.ι R w`. -/
theorem tensorDoubleBracket_listProd_ι (ω : V →ₗ[R] V →ₗ[R] R) (l : List V) (w : V) :
    tensorDoubleBracket ω (l.map (TensorAlgebra.ι R)).prod (TensorAlgebra.ι R w) =
      ∑ i : Fin l.length, ω l[i] w •
        (((l.drop (i.val + 1)).map (TensorAlgebra.ι R)).prod ⊗ₜ[R]
          ((l.take i.val).map (TensorAlgebra.ι R)).prod) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, tensorDoubleBracket_leibniz_left, ih,
      tensorDoubleBracket_ι_ι, map_sum, map_smul, innerLeftMul_tmul, innerRightMul_tmul, one_mul]
    rw [add_comm, sum_fin_cons]
    simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero, List.take_zero, List.map_nil,
      List.prod_nil, List.take_succ_cons, List.map_cons, List.prod_cons]
    rfl

/-- Single bracket of a monomial word `(l.map (TensorAlgebra.ι R)).prod` with a generator
`TensorAlgebra.ι R w`, expressed as the cyclic suffix-times-prefix sum. -/
theorem tensorSingleBracket_listProd_ι (ω : V →ₗ[R] V →ₗ[R] R) (l : List V) (w : V) :
    singleBracket (tensorDoubleBracket ω) (l.map (TensorAlgebra.ι R)).prod (TensorAlgebra.ι R w) =
      ∑ i : Fin l.length, ω l[i] w •
        (((l.drop (i.val + 1)).map (TensorAlgebra.ι R)).prod *
          ((l.take i.val).map (TensorAlgebra.ι R)).prod) := by
  rw [singleBracket_apply, tensorDoubleBracket_listProd_ι, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Full Van den Bergh double bracket formula on two monomial words in `TensorAlgebra R V`. -/
theorem tensorDoubleBracket_listProd_listProd (ω : V →ₗ[R] V →ₗ[R] R) (l m : List V) :
    tensorDoubleBracket ω (l.map (TensorAlgebra.ι R)).prod (m.map (TensorAlgebra.ι R)).prod =
      ∑ i : Fin l.length, ∑ j : Fin m.length, ω l[i] m[j] •
        ((((m.take j.val).map (TensorAlgebra.ι R)).prod *
            ((l.drop (i.val + 1)).map (TensorAlgebra.ι R)).prod) ⊗ₜ[R]
          (((l.take i.val).map (TensorAlgebra.ι R)).prod *
            ((m.drop (j.val + 1)).map (TensorAlgebra.ι R)).prod)) := by
  induction m with
  | nil => simp
  | cons w m ih =>
    simp only [List.map_cons, List.prod_cons, tensorDoubleBracket_leibniz_right, ih,
      tensorDoubleBracket_listProd_ι, map_sum, map_smul, outerLeftMul_tmul, outerRightMul_tmul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm, sum_fin_cons]
    simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero, List.take_zero, List.map_nil,
      List.prod_nil, one_mul, List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc]
    rfl

end TensorAlgebraDoubleBracket

/-! ### Nontrivial witnesses separating double Poisson, double, and non-double brackets -/

section Witnesses

/-- Standard 2D symplectic bilinear form `ω(v, w) = v 0 * w 1 - v 1 * w 0` on `Fin 2 → ℚ`. -/
def symplecticForm2 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun v w ↦ v 0 * w 1 - v 1 * w 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp, grind =] theorem symplecticForm2_apply (v w : Fin 2 → ℚ) :
    symplecticForm2 v w = v 0 * w 1 - v 1 * w 0 := (rfl)

/-- Skew-symmetry of the standard 2D symplectic form on `Fin 2 → ℚ`. -/
theorem symplecticForm2_skew (v w : Fin 2 → ℚ) : symplecticForm2 w v = -symplecticForm2 v w := by
  simp only [symplecticForm2_apply]; ring

/-- Positive witness: `tensorDoubleBracket symplecticForm2` is a double Poisson bracket on
`TensorAlgebra ℚ (Fin 2 → ℚ)`. -/
theorem isDoublePoissonBracket_tensorDoubleBracket_symplecticForm2 :
    IsDoublePoissonBracket (tensorDoubleBracket symplecticForm2) :=
  tensorDoubleBracket_isDoublePoissonBracket symplecticForm2 symplecticForm2_skew

/-- Non-vanishing of the symplectic single bracket on standard basis generators. -/
theorem singleBracket_symplecticForm2_basis :
    singleBracket (tensorDoubleBracket symplecticForm2)
      (TensorAlgebra.ι ℚ (Pi.single (0 : Fin 2) (1 : ℚ)))
      (TensorAlgebra.ι ℚ (Pi.single (1 : Fin 2) (1 : ℚ))) = 1 := by
  rw [singleBracket_apply, tensorDoubleBracket_ι_ι, symplecticForm2_apply]
  have h01 : (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 0 *
      (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 -
      (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 *
      (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 0 = 1 := by simp
  rw [h01, one_smul, LinearMap.mul'_apply, mul_one]

/-- The symplectic single bracket on `TensorAlgebra ℚ (Fin 2 → ℚ)` is nonzero. -/
theorem singleBracket_symplecticForm2_ne_zero :
    singleBracket (tensorDoubleBracket symplecticForm2) ≠ 0 := by
  intro h
  have h1 : (1 : TensorAlgebra ℚ (Fin 2 → ℚ)) = 0 := by
    rw [← singleBracket_symplecticForm2_basis, h]; rfl
  have h01 := congrArg (TensorAlgebra.algebraMapInv (R := ℚ) (M := Fin 2 → ℚ)) h1
  simp at h01

/-- Symmetric nonzero bilinear form `(v, w) ↦ v 0 * w 0` on `Fin 2 → ℚ`. -/
def symmetricForm2 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun v w ↦ v 0 * w 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp, grind =] theorem symmetricForm2_apply (v w : Fin 2 → ℚ) :
    symmetricForm2 v w = v 0 * w 0 := (rfl)

/-- Negative witness: `tensorDoubleBracket symmetricForm2` fails `IsDoubleBracket`. -/
theorem not_isDoubleBracket_tensorDoubleBracket_symmetricForm2 :
    ¬ IsDoubleBracket (tensorDoubleBracket symmetricForm2) := by
  rw [isDoubleBracket_tensorDoubleBracket_iff]
  intro h
  have h0 := h (Pi.single 0 1) (Pi.single 0 1)
  simp only [symmetricForm2_apply, Pi.single_eq_same, mul_one] at h0
  norm_num at h0

private noncomputable def quadraticGenTensor : TensorAlgebra ℚ ℚ ⊗[ℚ] TensorAlgebra ℚ ℚ :=
  let x : TensorAlgebra ℚ ℚ := TensorAlgebra.ι ℚ 1
  (x * x) ⊗ₜ[ℚ] (1 : TensorAlgebra ℚ ℚ) - (1 : TensorAlgebra ℚ ℚ) ⊗ₜ[ℚ] (x * x)

private noncomputable def quadraticDoubleDeriv : DoubleDerivation ℚ (TensorAlgebra ℚ ℚ) :=
  (DoubleDerivation.tensorAlgebraEquiv ℚ ℚ).symm
    ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight quadraticGenTensor)

private noncomputable def quadraticBracketDeriv :
    BimoduleDerivation ℚ (TensorAlgebra ℚ ℚ) (DoubleDerivation ℚ (TensorAlgebra ℚ ℚ)) :=
  (BimoduleDerivation.tensorAlgebraEquiv ℚ ℚ (DoubleDerivation ℚ (TensorAlgebra ℚ ℚ))).symm
    ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight quadraticDoubleDeriv)

/-- Quadratic double bracket on `TensorAlgebra ℚ ℚ` with generator value
`B x x = x ^ 2 ⊗ₜ 1 - 1 ⊗ₜ x ^ 2`, separating `IsDoubleBracket` from `IsDoublePoissonBracket`. -/
noncomputable def quadraticDoubleBracket :
    TensorAlgebra ℚ ℚ →ₗ[ℚ] TensorAlgebra ℚ ℚ →ₗ[ℚ]
      (TensorAlgebra ℚ ℚ ⊗[ℚ] TensorAlgebra ℚ ℚ) where
  toFun a := (quadraticBracketDeriv a).toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem quadraticDoubleBracket_ι_ι (s t : ℚ) :
    quadraticDoubleBracket (TensorAlgebra.ι ℚ s) (TensorAlgebra.ι ℚ t) =
      (s * t) • quadraticGenTensor := by
  change (quadraticBracketDeriv (TensorAlgebra.ι ℚ s)) (TensorAlgebra.ι ℚ t) = _
  rw [quadraticBracketDeriv, BimoduleDerivation.tensorAlgebraEquiv_symm_ι]
  simp [quadraticDoubleDeriv, mul_smul]

/-- `quadraticDoubleBracket` is a valid Van den Bergh double bracket. -/
theorem isDoubleBracket_quadraticDoubleBracket : IsDoubleBracket quadraticDoubleBracket := by
  have hR : ∀ a b c, quadraticDoubleBracket a (b * c) =
      outerLeftMul ℚ (TensorAlgebra ℚ ℚ) b (quadraticDoubleBracket a c) +
        outerRightMul ℚ (TensorAlgebra ℚ ℚ) c (quadraticDoubleBracket a b) :=
    fun a b c ↦ (quadraticBracketDeriv a).leibniz b c
  have hz : algTensorSwap ℚ (TensorAlgebra ℚ ℚ) quadraticGenTensor = -quadraticGenTensor := by
    simp only [quadraticGenTensor, map_sub, tensorSwap_tmul, neg_sub]
  refine ⟨skew_of_tensorAlgebra_generators quadraticDoubleBracket
    (fun a ↦ (quadraticBracketDeriv a).map_one_eq_zero)
    (fun b ↦ by
      change (quadraticBracketDeriv 1) b = 0; rw [BimoduleDerivation.map_one_eq_zero]; rfl)
    hR
    (fun a b c ↦ by
      change (quadraticBracketDeriv (a * b)) c = _; rw [BimoduleDerivation.leibniz]; rfl)
    (fun v w ↦ by
      rw [quadraticDoubleBracket_ι_ι, quadraticDoubleBracket_ι_ι, map_smul, mul_comm v w,
        hz, smul_neg, neg_neg]), hR⟩

/-- Separation witness: `quadraticDoubleBracket` is a double bracket that fails the double Jacobi
identity (`¬ IsDoublePoissonBracket quadraticDoubleBracket`). -/
theorem not_isDoublePoissonBracket_quadraticDoubleBracket :
    ¬ IsDoublePoissonBracket quadraticDoubleBracket := by
  intro hP
  let x : TensorAlgebra ℚ ℚ := TensorAlgebra.ι ℚ 1
  have hxx : quadraticDoubleBracket x x =
      (x * x) ⊗ₜ[ℚ] (1 : TensorAlgebra ℚ ℚ) - (1 : TensorAlgebra ℚ ℚ) ⊗ₜ[ℚ] (x * x) := by
    simpa [quadraticGenTensor] using quadraticDoubleBracket_ι_ι 1 1
  have hxx2 : quadraticDoubleBracket x (x * x) =
      (x * (x * x)) ⊗ₜ[ℚ] (1 : TensorAlgebra ℚ ℚ) - x ⊗ₜ[ℚ] (x * x) +
        ((x * x) ⊗ₜ[ℚ] x - (1 : TensorAlgebra ℚ ℚ) ⊗ₜ[ℚ] (x * x * x)) := by
    rw [isDoubleBracket_quadraticDoubleBracket.leibniz_right x x x, hxx]
    simp [outerLeftMul_tmul, outerRightMul_tmul]
  have hxx1 : quadraticDoubleBracket x 1 = 0 :=
    isDoubleBracket_quadraticDoubleBracket.map_one_right x
  let ev : ℚ → TensorAlgebra ℚ ℚ →ₐ[ℚ] ℚ := fun c ↦
    TensorAlgebra.lift ℚ ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight c)
  let φ : ((TensorAlgebra ℚ ℚ ⊗[ℚ] TensorAlgebra ℚ ℚ) ⊗[ℚ] TensorAlgebra ℚ ℚ) →ₗ[ℚ] ℚ :=
    (tripleMul ℚ ℚ).comp
      (TensorProduct.map (TensorProduct.map (ev 0).toLinearMap (ev 1).toLinearMap)
        (ev 2).toLinearMap)
  have hφ : ∀ a b c : TensorAlgebra ℚ ℚ,
      φ ((a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] c) = ev 0 a * ev 1 b * ev 2 c := fun _ _ _ ↦ rfl
  have hev_x : ∀ c : ℚ, ev c x = c := fun c ↦ by simp [ev, x]
  have hj := congrArg φ (hP.jacobi x x x)
  rw [doubleTripleBracket_def, hxx, map_sub, doubleBracketLeft_tmul, doubleBracketLeft_tmul,
    hxx2, hxx1, TensorProduct.zero_tmul, sub_zero] at hj
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, map_add, map_sub,
    tensorCycle3_tmul, hφ, map_mul, map_one, hev_x, map_zero] at hj
  norm_num at hj

end Witnesses

end TauCeti
