module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RingTheory.HochschildCohomology.Coboundary

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.TFAE
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Separable Algebras via Casimir Operators, Relative Maschke Splitting, and Hochschild Vanishing

Auslander--Goldman and DeMeyer--Ingraham theory of separable algebras on `Mathlib` and `TauCeti`:
`EnvelopingRegularBimodule`, `envelopingMulMap`, `IsSeparabilityIdempotent`,
`HasFiniteSeparabilityCasimir`, Casimir projections onto `Mᴬ`, relative Maschke splitting and
semisimplicity, Casimir derivation witnesses and `Hⁿ = 0` (`n ≥ 1`) with Hochschild's converse,
base-change/tensor permanence, and matrix/polynomial witnesses under standard Lean axioms.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace RingTheory.MotzkinKaplanskySeparable

universe u v w x

/-! ### 1. Enveloping Regular Bimodule, Separability Idempotents, and Casimir Equivalence -/

section EnvelopingBimodule

/-- Wrapper equipping `A` with its `(A ⊗[R] Aᵐᵒᵖ)`-bimodule structure via
`AlgHom.mulLeftRight R A`, avoiding global `Module (A ⊗[R] Aᵐᵒᵖ) A` instances on `A`. -/
@[ext] structure EnvelopingRegularBimodule (R : Type u) (A : Type v) where
  /-- Underlying element of `A`. -/
  val : A

namespace EnvelopingRegularBimodule

instance instAddCommMonoid {R : Type u} {A : Type v} [AddCommMonoid A] :
    AddCommMonoid (EnvelopingRegularBimodule R A) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := (by ext; exact zero_nsmul _); nsmul_succ _ _ := (by ext; exact succ_nsmul _ _)
  add_assoc _ _ _ := (by ext; exact add_assoc _ _ _); zero_add _ := (by ext; exact zero_add _)
  add_zero _ := (by ext; exact add_zero _); add_comm _ _ := (by ext; exact add_comm _ _)

instance instAddCommGroup {R : Type u} {A : Type v} [AddCommGroup A] :
    AddCommGroup (EnvelopingRegularBimodule R A) where
  neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩; zsmul z x := ⟨z • x.val⟩
  zsmul_zero' _ := (by ext; exact zero_zsmul _)
  zsmul_succ' _ x := (by ext; exact SubNegMonoid.zsmul_succ' _ x.val)
  zsmul_neg' _ x := (by ext; exact SubNegMonoid.zsmul_neg' _ x.val)
  neg_add_cancel _ := (by ext; exact neg_add_cancel _); sub_eq_add_neg _ _ := by
    ext; exact sub_eq_add_neg _ _

instance instModuleGround {R : Type u} {A : Type v} [Semiring R] [AddCommMonoid A] [Module R A] :
    Module R (EnvelopingRegularBimodule R A) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := (by ext; exact one_smul R _); mul_smul r s _ := (by ext; exact mul_smul r s _)
  smul_zero r := (by ext; exact smul_zero r); smul_add r _ _ := (by ext; exact smul_add r _ _)
  add_smul r s _ := (by ext; exact add_smul r s _); zero_smul _ := (by ext; exact zero_smul R _)

@[simp] private theorem val_add {R : Type u} {A : Type v} [AddCommMonoid A]
    (x y : EnvelopingRegularBimodule R A) : (x + y).val = x.val + y.val := rfl

variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Canonical `R`-linear carrier equivalence `A ≃ₗ[R] EnvelopingRegularBimodule R A`. -/
@[expose] def of : A ≃ₗ[R] EnvelopingRegularBimodule R A where
  toFun := mk; invFun := val; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Unwrapping `EnvelopingRegularBimodule.of R A a` recovers `a`. -/
@[simp, grind =] theorem val_of (a : A) : (of R A a).val = a := rfl

/-- Wrapping `x.val` recovers `x`. -/
@[simp, grind =] theorem of_val (x : EnvelopingRegularBimodule R A) : of R A x.val = x := rfl

/-- The `R`-algebra action `(A ⊗[R] Aᵐᵒᵖ) →ₐ[R] Module.End R (EnvelopingRegularBimodule R A)`. -/
@[expose] noncomputable def toEnd :
    (A ⊗[R] Aᵐᵒᵖ) →ₐ[R] Module.End R (EnvelopingRegularBimodule R A) where
  toFun z := (of R A).toLinearMap ∘ₗ AlgHom.mulLeftRight R A z ∘ₗ (of R A).symm.toLinearMap
  map_one' := (by ext; simp [of]); map_zero' := (by ext; simp [of])
  map_mul' _ _ := (by ext; simp [of, map_mul]); map_add' _ _ := (by ext; simp [of, map_add])
  commutes' r := by
    ext; change AlgHom.mulLeftRight R A (algebraMap R _ r) _ = _; rw [AlgHom.commutes]; rfl

noncomputable instance instModuleEnveloping :
    Module (A ⊗[R] Aᵐᵒᵖ) (EnvelopingRegularBimodule R A) :=
  Module.compHom (EnvelopingRegularBimodule R A) (toEnd R A).toRingHom

instance instIsScalarTowerEnveloping :
    IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) (EnvelopingRegularBimodule R A) where
  smul_assoc r z x := by
    ext; change AlgHom.mulLeftRight R A (r • z) x.val = r • AlgHom.mulLeftRight R A z x.val
    rw [map_smul]; rfl

variable {R A}

/-- Explicit action of `z : A ⊗[R] Aᵐᵒᵖ` on `x : EnvelopingRegularBimodule R A`. -/
@[grind =] theorem smul_def (z : A ⊗[R] Aᵐᵒᵖ) (x : EnvelopingRegularBimodule R A) :
    z • x = of R A (AlgHom.mulLeftRight R A z x.val) := rfl

/-- Pure tensor action `(a ⊗ₜ b) • of R A x = of R A (a * x * b.unop)`. -/
@[simp, grind =] theorem smul_tmul_of (a : A) (b : Aᵐᵒᵖ) (x : A) :
    (a ⊗ₜ[R] b) • of R A x = of R A (a * x * b.unop) := by
  rw [smul_def, val_of, AlgHom.mulLeftRight_apply]

end EnvelopingRegularBimodule

end EnvelopingBimodule

section SeparabilityDefs

variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The `R`-linear enveloping multiplication map `A ⊗[R] Aᵐᵒᵖ →ₗ[R] A`, `a ⊗ₜ b ↦ a * b.unop`. -/
noncomputable def mulOpLinear : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A :=
  _root_.TensorProduct.lift ((LinearMap.mul R A).compl₂ (opLinearEquiv R).symm.toLinearMap)

/-- Evaluation of `mulOpLinear R A` on `a ⊗ₜ b` gives `a * b.unop`. -/
@[simp, grind =] theorem mulOpLinear_tmul (a : A) (b : Aᵐᵒᵖ) :
    mulOpLinear R A (a ⊗ₜ[R] b) = a * b.unop := by simp [mulOpLinear]

/-- `mulOpLinear R A 1 = 1`. -/
@[simp, grind =] theorem mulOpLinear_one : mulOpLinear R A 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, mulOpLinear_tmul, unop_one, mul_one]

private theorem mulOpLinear_tmul_one_mul (a : A) (z : A ⊗[R] Aᵐᵒᵖ) :
    mulOpLinear R A ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) = a * mulOpLinear R A z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add _ _ hx hy => simp [mul_add, hx, hy]

private theorem mulOpLinear_one_tmul_op_mul (b : A) (z : A ⊗[R] Aᵐᵒᵖ) :
    mulOpLinear R A (((1 : A) ⊗ₜ[R] op b) * z) = mulOpLinear R A z * b := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add _ _ hx hy => simp [mul_add, add_mul, hx, hy]

/-- The `(A ⊗[R] Aᵐᵒᵖ)`-linear enveloping multiplication map `z ↦ z • of R A 1`. -/
noncomputable def envelopingMulMap :
    (A ⊗[R] Aᵐᵒᵖ) →ₗ[A ⊗[R] Aᵐᵒᵖ] EnvelopingRegularBimodule R A where
  toFun z := z • EnvelopingRegularBimodule.of R A 1
  map_add' x y := add_smul x y _; map_smul' z x := mul_smul z x _

/-- Evaluation of `envelopingMulMap R A` on a pure tensor `u ⊗ₜ v`. -/
@[simp, grind =] theorem envelopingMulMap_tmul (u : A) (v : Aᵐᵒᵖ) :
    envelopingMulMap R A (u ⊗ₜ[R] v) = EnvelopingRegularBimodule.of R A (u * v.unop) := by
  simp [envelopingMulMap]

/-- `envelopingMulMap R A z` agrees with wrapping `mulOpLinear R A z`. -/
theorem envelopingMulMap_eq_of_mulOpLinear (z : A ⊗[R] Aᵐᵒᵖ) :
    envelopingMulMap R A z = EnvelopingRegularBimodule.of R A (mulOpLinear R A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- `envelopingMulMap R A` is surjective. -/
theorem envelopingMulMap_surjective : Function.Surjective (envelopingMulMap R A) := fun x ↦
  ⟨x.val ⊗ₜ[R] (1 : Aᵐᵒᵖ), by simp [envelopingMulMap_tmul]⟩

variable {A}

/-- `e : A ⊗[R] Aᵐᵒᵖ` is an enveloping separability idempotent of `A` over `R`. -/
def IsSeparabilityIdempotent (e : A ⊗[R] Aᵐᵒᵖ) : Prop :=
  mulOpLinear R A e = 1 ∧ ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e = ((1 : A) ⊗ₜ[R] op a) * e

/-- Characterization of `IsSeparabilityIdempotent R e`. -/
@[simp, grind =] theorem isSeparabilityIdempotent_iff (e : A ⊗[R] Aᵐᵒᵖ) :
    IsSeparabilityIdempotent R e ↔
      mulOpLinear R A e = 1 ∧ ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e = ((1 : A) ⊗ₜ[R] op a) * e :=
  Iff.rfl

variable {R}

/-- Left absorption: `z * e = (mulOpLinear R A z ⊗ₜ 1) * e` for every `z : A ⊗[R] Aᵐᵒᵖ`. -/
theorem IsSeparabilityIdempotent.mul_eq_mulOpLinear_tmul_one_mul {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) (z : A ⊗[R] Aᵐᵒᵖ) :
    z * e = (mulOpLinear R A z ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have h1 : (a ⊗ₜ[R] b) * e = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (((1 : A) ⊗ₜ[R] op b.unop) * e) := by
      rw [op_unop, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, ← he.2 b.unop, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      mulOpLinear_tmul]
  | add _ _ hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.add_tmul, add_mul]

/-- Every enveloping separability idempotent is an idempotent element of `A ⊗[R] Aᵐᵒᵖ`. -/
theorem IsSeparabilityIdempotent.isIdempotentElem {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) : IsIdempotentElem e := by
  simpa [IsIdempotentElem, he.1, ← Algebra.TensorProduct.one_def] using
    he.mul_eq_mulOpLinear_tmul_one_mul e

variable (R A)

/-- An `R`-algebra `A` is separable if `EnvelopingRegularBimodule R A` is projective over `Aᵉ`. -/
class IsSeparableAlgebra : Prop where
  /-- Projectivity of `EnvelopingRegularBimodule R A` over `A ⊗[R] Aᵐᵒᵖ`. -/
  projective_envelopingBimodule : Module.Projective (A ⊗[R] Aᵐᵒᵖ) (EnvelopingRegularBimodule R A)

attribute [instance] IsSeparableAlgebra.projective_envelopingBimodule

/-- An associative `R`-algebra `A` admits a finite separability Casimir family `(u, v)`. -/
def HasFiniteSeparabilityCasimir : Prop :=
  ∃ (k : ℕ) (u v : Fin k → A), (∑ i : Fin k, u i * v i = 1) ∧
    ∀ a : A, (∑ i : Fin k, (a * u i) ⊗ₜ[R] op (v i)) = ∑ i : Fin k, u i ⊗ₜ[R] op (v i * a)

/-- Characterization of `HasFiniteSeparabilityCasimir R A`. -/
@[simp, grind =] theorem hasFiniteSeparabilityCasimir_iff :
    HasFiniteSeparabilityCasimir R A ↔
      ∃ (k : ℕ) (u v : Fin k → A), (∑ i : Fin k, u i * v i = 1) ∧
        ∀ a : A, (∑ i : Fin k, (a * u i) ⊗ₜ[R] op (v i)) = ∑ i : Fin k, u i ⊗ₜ[R] op (v i * a) :=
  Iff.rfl

/-- The enveloping tensor `∑ i, u i ⊗ₜ[R] op (v i)` associated to `u v : Fin k → A`. -/
noncomputable def finiteCasimirTensor {k : ℕ} (u v : Fin k → A) : A ⊗[R] Aᵐᵒᵖ :=
  ∑ i : Fin k, u i ⊗ₜ[R] op (v i)

/-- `mulOpLinear R A` evaluates `finiteCasimirTensor R A u v` to `∑ i, u i * v i`. -/
@[simp, grind =] theorem mulOpLinear_finiteCasimirTensor {k : ℕ} (u v : Fin k → A) :
    mulOpLinear R A (finiteCasimirTensor R A u v) = ∑ i : Fin k, u i * v i := by
  simp [finiteCasimirTensor]

/-- `finiteCasimirTensor R A u v` is a separability idempotent iff `(u, v)` is Casimir. -/
@[grind =] theorem isSeparabilityIdempotent_finiteCasimirTensor_iff {k : ℕ} (u v : Fin k → A) :
    IsSeparabilityIdempotent R (finiteCasimirTensor R A u v) ↔
      (∑ i : Fin k, u i * v i = 1) ∧ ∀ a : A,
        (∑ i : Fin k, (a * u i) ⊗ₜ[R] op (v i)) = ∑ i : Fin k, u i ⊗ₜ[R] op (v i * a) := by
  rw [isSeparabilityIdempotent_iff, mulOpLinear_finiteCasimirTensor]
  refine and_congr Iff.rfl (forall_congr' fun a ↦ ?_)
  simp [finiteCasimirTensor, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]

/-- Explicit `(A ⊗[R] Aᵐᵒᵖ)`-linear section `x ↦ (1 ⊗ₜ op x.val) * e` of `envelopingMulMap`. -/
noncomputable def IsSeparabilityIdempotent.envelopingMulSection {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) :
    EnvelopingRegularBimodule R A →ₗ[A ⊗[R] Aᵐᵒᵖ] A ⊗[R] Aᵐᵒᵖ where
  toFun x := ((1 : A) ⊗ₜ[R] op x.val) * e
  map_add' x y := by
    change ((1 : A) ⊗ₜ[R] op (x.val + y.val)) * e = _
    rw [op_add, TensorProduct.tmul_add, add_mul]
  map_smul' z x := by
    rw [RingHom.id_apply, smul_eq_mul]
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have h1 : ((1 : A) ⊗ₜ[R] (b * (op x.val * op a))) * e =
          ((1 : A) ⊗ₜ[R] b) * (((1 : A) ⊗ₜ[R] op x.val) * (((1 : A) ⊗ₜ[R] op a) * e)) := by
        simp [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
      have hc : ((1 : A) ⊗ₜ[R] op x.val) * ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e) =
          (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (((1 : A) ⊗ₜ[R] op x.val) * e) := by
        simp [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
      rw [EnvelopingRegularBimodule.smul_def, EnvelopingRegularBimodule.val_of,
        AlgHom.mulLeftRight_apply, op_mul, op_mul, op_unop, h1, ← he.2 a, hc]
      simp [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
    | add _ _ h₁ h₂ =>
      rw [add_smul, EnvelopingRegularBimodule.val_add, op_add, TensorProduct.tmul_add,
        add_mul, h₁, h₂, add_mul]

/-- `he.envelopingMulSection` is a right inverse to `envelopingMulMap R A`. -/
@[simp] theorem IsSeparabilityIdempotent.envelopingMulMap_comp_section {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) :
    (envelopingMulMap R A).comp he.envelopingMulSection = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    change envelopingMulMap R A (((1 : A) ⊗ₜ[R] op x.val) * e) = x
    rw [envelopingMulMap_eq_of_mulOpLinear, mulOpLinear_one_tmul_op_mul, he.1, one_mul,
      EnvelopingRegularBimodule.of_val]

/-- Projectivity of `EnvelopingRegularBimodule R A` over `A ⊗[R] Aᵐᵒᵖ` is equivalent to
existence of a separability idempotent. -/
theorem projective_envelopingBimodule_iff_exists_isSeparabilityIdempotent :
    Module.Projective (A ⊗[R] Aᵐᵒᵖ) (EnvelopingRegularBimodule R A) ↔
      ∃ e : A ⊗[R] Aᵐᵒᵖ, IsSeparabilityIdempotent R e := by
  refine ⟨fun _ ↦ ?_, fun ⟨e, he⟩ ↦ Module.Projective.of_split
    he.envelopingMulSection (envelopingMulMap R A) he.envelopingMulMap_comp_section⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property
    (envelopingMulMap R A) LinearMap.id (envelopingMulMap_surjective R A)
  refine ⟨σ (EnvelopingRegularBimodule.of R A 1), ?_, fun a ↦ ?_⟩
  · simpa [envelopingMulMap_eq_of_mulOpLinear] using congrArg EnvelopingRegularBimodule.val
      (DFunLike.congr_fun hσ (EnvelopingRegularBimodule.of R A 1))
  · rw [← smul_eq_mul, ← smul_eq_mul, ← σ.map_smul, ← σ.map_smul,
      EnvelopingRegularBimodule.smul_tmul_of, EnvelopingRegularBimodule.smul_tmul_of]
    simp [mul_one, one_mul]

/-- An associative `R`-algebra `A` is separable over `R` iff it has a separability idempotent. -/
theorem isSeparableAlgebra_iff_exists_isSeparabilityIdempotent :
    IsSeparableAlgebra R A ↔ ∃ e : A ⊗[R] Aᵐᵒᵖ, IsSeparabilityIdempotent R e :=
  ⟨fun h ↦ (projective_envelopingBimodule_iff_exists_isSeparabilityIdempotent R A).mp
      h.projective_envelopingBimodule,
    fun h ↦ ⟨(projective_envelopingBimodule_iff_exists_isSeparabilityIdempotent R A).mpr h⟩⟩

/-- Existence of a separability idempotent is equivalent to `HasFiniteSeparabilityCasimir R A`. -/
theorem exists_isSeparabilityIdempotent_iff_hasFiniteSeparabilityCasimir :
    (∃ e : A ⊗[R] Aᵐᵒᵖ, IsSeparabilityIdempotent R e) ↔ HasFiniteSeparabilityCasimir R A := by
  rw [hasFiniteSeparabilityCasimir_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨k, u, v, h1, h2⟩ ↦ ⟨finiteCasimirTensor R A u v,
    (isSeparabilityIdempotent_finiteCasimirTensor_iff R A u v).mpr ⟨h1, h2⟩⟩⟩
  obtain ⟨k, u, w, he_eq⟩ := TensorProduct.exists_sum_tmul_eq e
  have hfin : finiteCasimirTensor R A u (fun i ↦ (w i).unop) = e := by
    rw [finiteCasimirTensor, he_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [op_unop]
  exact ⟨k, u, _, (isSeparabilityIdempotent_finiteCasimirTensor_iff R A u _).mp (hfin.symm ▸ he)⟩

/-- Chosen enveloping separability idempotent of a separable `R`-algebra `A`. -/
noncomputable def envelopingSeparabilityIdempotent [IsSeparableAlgebra R A] : A ⊗[R] Aᵐᵒᵖ :=
  ((isSeparableAlgebra_iff_exists_isSeparabilityIdempotent R A).mp inferInstance).choose

/-- `envelopingSeparabilityIdempotent R A` satisfies `IsSeparabilityIdempotent R`. -/
theorem isSeparabilityIdempotent_envelopingSeparabilityIdempotent [IsSeparableAlgebra R A] :
    IsSeparabilityIdempotent R (envelopingSeparabilityIdempotent R A) :=
  ((isSeparableAlgebra_iff_exists_isSeparabilityIdempotent R A).mp inferInstance).choose_spec

/-- Four-way `TFAE` for separable algebras over any commutative semiring `R`. -/
theorem tfae_isSeparableAlgebra_casimir : List.TFAE
    [Module.Projective (A ⊗[R] Aᵐᵒᵖ) (EnvelopingRegularBimodule R A), IsSeparableAlgebra R A,
      ∃ e : A ⊗[R] Aᵐᵒᵖ, IsSeparabilityIdempotent R e, HasFiniteSeparabilityCasimir R A] := by
  tfae_have 1 ↔ 2 := ⟨fun h ↦ ⟨h⟩, fun h ↦ h.projective_envelopingBimodule⟩
  tfae_have 2 ↔ 3 := isSeparableAlgebra_iff_exists_isSeparabilityIdempotent R A
  tfae_have 3 ↔ 4 := exists_isSeparabilityIdempotent_iff_hasFiniteSeparabilityCasimir R A
  tfae_finish

end SeparabilityDefs

/-- **Main separability equivalence (`isSeparableAlgebra_iff_separabilityIdempotent`)**:
projectivity of `EnvelopingRegularBimodule R A`, `IsSeparableAlgebra R A`, existence of a
separability idempotent, and `HasFiniteSeparabilityCasimir R A` are equivalent. -/
theorem isSeparableAlgebra_iff_separabilityIdempotent
    (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] :
    (Module.Projective (A ⊗[R] Aᵐᵒᵖ) (EnvelopingRegularBimodule R A) ↔ IsSeparableAlgebra R A) ∧
      (IsSeparableAlgebra R A ↔ ∃ e : A ⊗[R] Aᵐᵒᵖ, IsSeparabilityIdempotent R e) ∧
      (IsSeparableAlgebra R A ↔ HasFiniteSeparabilityCasimir R A) :=
  ⟨⟨fun h ↦ ⟨h⟩, fun h ↦ h.projective_envelopingBimodule⟩,
    isSeparableAlgebra_iff_exists_isSeparabilityIdempotent R A,
    (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent R A).trans
      (exists_isSeparabilityIdempotent_iff_hasFiniteSeparabilityCasimir R A)⟩

/-! ### 2. Casimir Bimodule Operator, Center Retraction, and Relative Maschke Splitting -/

section CasimirBimodule

variable (R : Type u) (A : Type v) (M : Type w)
  [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The `R`-submodule `Mᴬ = {m ∈ M | ∀ a : A, a • m = op a • m}` of central elements of `M`. -/
def hochschildBimoduleCenter : Submodule R M where
  carrier := {m : M | ∀ a : A, a • m = op a • m}
  add_mem' h₁ h₂ a := by simp only [Set.mem_ofPred_eq] at h₁ h₂; rw [smul_add, smul_add, h₁ a, h₂ a]
  zero_mem' _ := by simp only [smul_zero]
  smul_mem' r _ hm a := by
    simp only [Set.mem_ofPred_eq] at hm
    rw [smul_algebra_smul_comm r a _, smul_algebra_smul_comm r (op a) _, hm a]

variable {R A M} in
/-- Membership in `hochschildBimoduleCenter R A M`. -/
@[simp, grind =] theorem mem_hochschildBimoduleCenter_iff {m : M} :
    m ∈ hochschildBimoduleCenter R A M ↔ ∀ a : A, a • m = op a • m := Iff.rfl

private noncomputable def casimirBimoduleOpBilin : A →ₗ[R] Aᵐᵒᵖ →ₗ[R] (M →ₗ[R] M) where
  toFun u :=
    ⟨⟨fun v ↦ ⟨⟨fun m ↦ u • (v • m), fun _ _ ↦ by rw [smul_add, smul_add]⟩,
      fun _ _ ↦ by simp [smul_algebra_smul_comm]⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul, smul_add]⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_assoc, smul_algebra_smul_comm]⟩
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_assoc]

/-- The Casimir bimodule operator `M →ₗ[R] M` induced by `e : A ⊗[R] Aᵐᵒᵖ`. -/
noncomputable def casimirBimoduleOp (e : A ⊗[R] Aᵐᵒᵖ) : M →ₗ[R] M :=
  _root_.TensorProduct.lift (casimirBimoduleOpBilin R A M) e

/-- Evaluation of `casimirBimoduleOp R A M` on `u ⊗ₜ v`. -/
@[simp, grind =] theorem casimirBimoduleOp_tmul (u : A) (v : Aᵐᵒᵖ) (m : M) :
    casimirBimoduleOp R A M (u ⊗ₜ[R] v) m = u • (v • m) := by
  simp [casimirBimoduleOp, casimirBimoduleOpBilin]

private theorem casimirBimoduleOp_add (z₁ z₂ : A ⊗[R] Aᵐᵒᵖ) (m : M) :
    casimirBimoduleOp R A M (z₁ + z₂) m =
      casimirBimoduleOp R A M z₁ m + casimirBimoduleOp R A M z₂ m := by simp [casimirBimoduleOp]

variable {R A M}

/-- Every central element `m ∈ Mᴬ` is fixed by `casimirBimoduleOp R A M e`. -/
theorem casimirBimoduleOp_eq_self_of_mem_center {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) {m : M} (hm : m ∈ hochschildBimoduleCenter R A M) :
    casimirBimoduleOp R A M e m = m := by
  have hz (z : A ⊗[R] Aᵐᵒᵖ) : casimirBimoduleOp R A M z m = mulOpLinear R A z • m := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [casimirBimoduleOp_tmul, mulOpLinear_tmul]; nth_rw 1 [← op_unop v]
      rw [← hm v.unop, mul_smul]
    | add _ _ hx hy => rw [casimirBimoduleOp_add, map_add, add_smul, hx, hy]
  rw [hz e, he.1, one_smul]

variable (R A M) [SMulCommClass A Aᵐᵒᵖ M]

/-- Multiplicativity of `casimirBimoduleOp R A M`. -/
theorem casimirBimoduleOp_mul (z₁ z₂ : A ⊗[R] Aᵐᵒᵖ) (m : M) :
    casimirBimoduleOp R A M (z₁ * z₂) m =
      casimirBimoduleOp R A M z₁ (casimirBimoduleOp R A M z₂ m) := by
  induction z₁ using TensorProduct.inductionOn with
  | tmul u₁ v₁ => induction z₂ using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, casimirBimoduleOp_tmul, mul_smul]
      rw [smul_comm u₂ v₁ (v₂ • m)]
    | add _ _ hx hy => rw [mul_add, casimirBimoduleOp_add, casimirBimoduleOp_add, map_add, hx, hy]
  | add _ _ hx hy => rw [add_mul, casimirBimoduleOp_add, casimirBimoduleOp_add, hx, hy]

variable {R A M}

/-- When `e` is a separability idempotent, `casimirBimoduleOp R A M e m` lies in `Mᴬ`. -/
theorem casimirBimoduleOp_mem_center {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) (m : M) :
    casimirBimoduleOp R A M e m ∈ hochschildBimoduleCenter R A M := fun a ↦ by
  simpa [casimirBimoduleOp_mul] using congrArg (fun z ↦ casimirBimoduleOp R A M z m) (he.2 a)

/-- For a separability idempotent `e`, `casimirBimoduleOp R A M e` is idempotent. -/
theorem casimirBimoduleOp_idempotent {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) (m : M) :
    casimirBimoduleOp R A M e (casimirBimoduleOp R A M e m) = casimirBimoduleOp R A M e m := by
  rw [← casimirBimoduleOp_mul, he.isIdempotentElem.eq]

variable (R A M)

/-- Casimir center retraction `M →ₗ[R] Mᴬ` splitting `hochschildBimoduleCenter R A M → M`. -/
noncomputable def casimirCenterProjection {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) : M →ₗ[R] hochschildBimoduleCenter R A M :=
  (casimirBimoduleOp R A M e).codRestrict
    (hochschildBimoduleCenter R A M) (casimirBimoduleOp_mem_center he)

/-- `casimirCenterProjection R A M he` splits the inclusion of `hochschildBimoduleCenter`. -/
@[simp] theorem casimirCenterProjection_comp_subtype {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) :
    (casimirCenterProjection R A M he).comp (hochschildBimoduleCenter R A M).subtype =
      LinearMap.id :=
  LinearMap.ext fun c ↦ Subtype.ext (casimirBimoduleOp_eq_self_of_mem_center he c.2)

end CasimirBimodule

section CasimirHomAveraging

variable (R : Type u) (A : Type v) (M : Type w) (N : Type x)
  [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

private noncomputable def casimirHomAvgBilin (f : M →ₗ[R] N) :
    A →ₗ[R] Aᵐᵒᵖ →ₗ[R] (M →ₗ[R] N) where
  toFun u :=
    ⟨⟨fun v ↦ ⟨⟨fun m ↦ u • f (v.unop • m), fun _ _ ↦ by rw [smul_add, map_add, smul_add]⟩,
      fun _ _ ↦ by simp [smul_algebra_smul_comm]⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [unop_add, add_smul, map_add, smul_add]⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [unop_smul, smul_assoc, smul_algebra_smul_comm]⟩
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_assoc]

/-- Casimir Hom-averaging operator sending `e` and `f : M →ₗ[R] N` to `u • f (v • ·)`. -/
noncomputable def casimirHomAvg (e : A ⊗[R] Aᵐᵒᵖ) (f : M →ₗ[R] N) : M →ₗ[R] N :=
  _root_.TensorProduct.lift (casimirHomAvgBilin R A M N f) e

/-- Evaluation of `casimirHomAvg R A M N` on `u ⊗ₜ v`. -/
@[simp, grind =] theorem casimirHomAvg_tmul (u : A) (v : Aᵐᵒᵖ) (f : M →ₗ[R] N) (m : M) :
    casimirHomAvg R A M N (u ⊗ₜ[R] v) f m = u • f (v.unop • m) := by
  simp [casimirHomAvg, casimirHomAvgBilin]

private theorem casimirHomAvg_add (z₁ z₂ : A ⊗[R] Aᵐᵒᵖ) (f : M →ₗ[R] N) (m : M) :
    casimirHomAvg R A M N (z₁ + z₂) f m =
      casimirHomAvg R A M N z₁ f m + casimirHomAvg R A M N z₂ f m := by simp [casimirHomAvg]

variable {R A M N}

/-- For a separability idempotent `e`, `casimirHomAvg R A M N e f` is left `A`-equivariant. -/
theorem casimirHomAvg_map_smul {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) (f : M →ₗ[R] N) (a : A) (m : M) :
    casimirHomAvg R A M N e f (a • m) = a • casimirHomAvg R A M N e f m := by
  have hL (z : A ⊗[R] Aᵐᵒᵖ) : a • casimirHomAvg R A M N z f m =
      casimirHomAvg R A M N ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) f m := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_smul]
    | add _ _ hx hy => rw [casimirHomAvg_add, smul_add, mul_add, casimirHomAvg_add, hx, hy]
  have hR (z : A ⊗[R] Aᵐᵒᵖ) : casimirHomAvg R A M N z f (a • m) =
      casimirHomAvg R A M N (((1 : A) ⊗ₜ[R] op a) * z) f m := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_smul]
    | add _ _ hx hy => rw [casimirHomAvg_add, mul_add, casimirHomAvg_add, hx, hy]
  rw [hR e, ← he.2 a, ← hL e]

variable (R A M N)

/-- Upgrade of `casimirHomAvg` to a left `A`-linear map `M →ₗ[A] N`. -/
noncomputable def casimirHomAvgLinear {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) (f : M →ₗ[R] N) : M →ₗ[A] N where
  toFun m := casimirHomAvg R A M N e f m
  map_add' m₁ m₂ := (casimirHomAvg R A M N e f).map_add m₁ m₂
  map_smul' a m := by rw [RingHom.id_apply, casimirHomAvg_map_smul he f a m]

/-- Pointwise evaluation of `casimirHomAvgLinear R A M N he f`. -/
@[simp, grind =] theorem coe_casimirHomAvgLinear_apply {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) (f : M →ₗ[R] N) (m : M) :
    casimirHomAvgLinear R A M N he f m = casimirHomAvg R A M N e f m := by
  simp [casimirHomAvgLinear]

/-- If `g : M →ₗ[A] N` is already `A`-linear, `casimirHomAvg` fixes `g`. -/
theorem casimirHomAvg_eq_self_of_aLinear {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) (g : M →ₗ[A] N) (m : M) :
    casimirHomAvg R A M N e (g.restrictScalars R) m = g m := by
  have hz (z : A ⊗[R] Aᵐᵒᵖ) :
      casimirHomAvg R A M N z (g.restrictScalars R) m = mulOpLinear R A z • g m := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [g.map_smul, ← mul_smul]
    | add _ _ hx hy => rw [casimirHomAvg_add, map_add, add_smul, hx, hy]
  rw [hz e, he.1, one_smul]

end CasimirHomAveraging

private theorem splitExact_of_sec {A L M N : Type*} [Semiring A]
    [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {ι : L →ₗ[A] M} {π : M →ₗ[A] N}
    (hinj : Function.Injective ι) (hexact : LinearMap.range ι = LinearMap.ker π)
    (hs : ∃ s : N →ₗ[A] M, π.comp s = LinearMap.id) :
    (∃ s : N →ₗ[A] M, π.comp s = LinearMap.id) ∧
      (∃ r : M →ₗ[A] L, r.comp ι = LinearMap.id) ∧ Nonempty (M ≃ₗ[A] L × N) :=
  let ⟨s, hs⟩ := hs
  let ⟨e, he1, _⟩ := (LinearMap.exact_iff.mpr hexact.symm).splitSurjectiveEquiv hinj ⟨s, hs⟩
  ⟨⟨s, hs⟩, ⟨(LinearMap.fst A L N).comp e.toLinearMap, by ext x; simp [he1]⟩, ⟨e⟩⟩

section RelativeMaschke

variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Relative Maschke section theorem: an `R`-linear section averages to an `A`-linear section. -/
theorem casimirHomAvgLinear_comp_rightInverse {M N : Type*}
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsSeparabilityIdempotent R e)
    (π : M →ₗ[A] N) (s : N →ₗ[R] M) (hs : (π.restrictScalars R).comp s = LinearMap.id) :
    π.comp (casimirHomAvgLinear R A N M he s) = LinearMap.id := by
  have hcomp (z : A ⊗[R] Aᵐᵒᵖ) (y : N) : π (casimirHomAvg R A N M z s y) =
      casimirHomAvg R A N N z ((π.restrictScalars R).comp s) y := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [π.map_smul]
    | add _ _ h₁ h₂ => rw [casimirHomAvg_add, casimirHomAvg_add, map_add, h₁, h₂]
  ext y; rw [LinearMap.comp_apply, coe_casimirHomAvgLinear_apply, hcomp, hs]
  simpa using casimirHomAvg_eq_self_of_aLinear R A N N he LinearMap.id y

/-- Relative Maschke retraction theorem: `R`-linear retractions average to `A`-linear ones. -/
theorem casimirHomAvgLinear_comp_leftInverse {M N : Type*}
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsSeparabilityIdempotent R e)
    (ι : M →ₗ[A] N) (r : N →ₗ[R] M) (hr : r.comp (ι.restrictScalars R) = LinearMap.id) :
    (casimirHomAvgLinear R A N M he r).comp ι = LinearMap.id := by
  have hcomp (z : A ⊗[R] Aᵐᵒᵖ) (x : M) : casimirHomAvg R A N M z r (ι x) =
      casimirHomAvg R A M M z (r.comp (ι.restrictScalars R)) x := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [ι.map_smul]
    | add _ _ h₁ h₂ => rw [casimirHomAvg_add, casimirHomAvg_add, h₁, h₂]
  ext x; rw [LinearMap.comp_apply, coe_casimirHomAvgLinear_apply, hcomp, hr]
  simpa using casimirHomAvg_eq_self_of_aLinear R A M M he LinearMap.id x

variable [IsSeparableAlgebra R A]

/-- Relative Maschke splitting for `R`-split surjections over a separable algebra. -/
theorem exists_aLinear_section_of_rLinear_section {M N : Type*}
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (π : M →ₗ[A] N) (hs : ∃ s : N →ₗ[R] M, (π.restrictScalars R).comp s = LinearMap.id) :
    ∃ s' : N →ₗ[A] M, π.comp s' = LinearMap.id :=
  ⟨_, casimirHomAvgLinear_comp_rightInverse R A
    (isSeparabilityIdempotent_envelopingSeparabilityIdempotent R A) π hs.choose hs.choose_spec⟩

/-- Relative Maschke splitting for `R`-split injections over a separable algebra. -/
theorem exists_aLinear_retraction_of_rLinear_retraction {M N : Type*}
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (ι : M →ₗ[A] N) (hr : ∃ r : N →ₗ[R] M, r.comp (ι.restrictScalars R) = LinearMap.id) :
    ∃ r' : N →ₗ[A] M, r'.comp ι = LinearMap.id :=
  ⟨_, casimirHomAvgLinear_comp_leftInverse R A
    (isSeparabilityIdempotent_envelopingSeparabilityIdempotent R A) ι hr.choose hr.choose_spec⟩

/-- Relative Maschke splitting for `R`-split exact sequences `0 → L →[ι] M →[π] N → 0`. -/
theorem splitExact_of_rLinear_section {L M N : Type*} [AddCommGroup L] [Module A L]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {ι : L →ₗ[A] M} {π : M →ₗ[A] N}
    (hinj : Function.Injective ι) (hexact : LinearMap.range ι = LinearMap.ker π)
    (hs : ∃ s : N →ₗ[R] M, (π.restrictScalars R).comp s = LinearMap.id) :
    (∃ s' : N →ₗ[A] M, π.comp s' = LinearMap.id) ∧
      (∃ r' : M →ₗ[A] L, r'.comp ι = LinearMap.id) ∧ Nonempty (M ≃ₗ[A] L × N) :=
  splitExact_of_sec hinj hexact (exists_aLinear_section_of_rLinear_section R A π hs)

end RelativeMaschke

section GlobalSemisimplicity
variable (R : Type u) (A : Type v) [CommRing R] [IsSemisimpleRing R] [Ring A] [Algebra R A]
  [IsSeparableAlgebra R A]

include R in
/-- Over a commutative semisimple ring `R`, every `A`-linear surjection splits `A`-linearly. -/
theorem exists_aLinear_section_of_surjective {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (π : M →ₗ[A] N) (hsurj : Function.Surjective π) :
    ∃ s : N →ₗ[A] M, π.comp s = LinearMap.id := by
  let _ : Module R M := Module.compHom M (algebraMap R A)
  let _ : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Projective R N := Module.projective_of_isSemisimpleRing R N
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (π.restrictScalars R) LinearMap.id hsurj
  exact exists_aLinear_section_of_rLinear_section R A π ⟨s, hs⟩

include R in
/-- Over a commutative semisimple ring `R`, every `A`-linear injection splits `A`-linearly. -/
theorem exists_aLinear_retraction_of_injective {M N : Type w} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (ι : M →ₗ[A] N) (hinj : Function.Injective ι) :
    ∃ r : N →ₗ[A] M, r.comp ι = LinearMap.id := by
  let _ : Module R M := Module.compHom M (algebraMap R A)
  let _ : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A N := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨r, hr⟩ := (Module.injective_of_isSemisimpleRing R M).out
    (ι.restrictScalars R) hinj LinearMap.id
  exact exists_aLinear_retraction_of_rLinear_retraction R A ι ⟨r, LinearMap.ext hr⟩

include R in
/-- Over a commutative semisimple ring `R`, every short exact sequence of `A`-modules splits. -/
theorem split_shortExact_of_isSeparableAlgebra {L M N : Type*} [AddCommGroup L] [Module A L]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {ι : L →ₗ[A] M} {π : M →ₗ[A] N}
    (hinj : Function.Injective ι) (hexact : LinearMap.range ι = LinearMap.ker π)
    (hsurj : Function.Surjective π) :
    (∃ s : N →ₗ[A] M, π.comp s = LinearMap.id) ∧
      (∃ r : M →ₗ[A] L, r.comp ι = LinearMap.id) ∧ Nonempty (M ≃ₗ[A] L × N) :=
  splitExact_of_sec hinj hexact (exists_aLinear_section_of_surjective R A π hsurj)

include R in
/-- Global semisimplicity: over a commutative semisimple ring `R`, `A`-modules are semisimple. -/
theorem isSemisimpleModule_of_isSeparableAlgebra (M : Type w) [AddCommGroup M] [Module A M] :
    IsSemisimpleModule A M := by
  rw [isSemisimpleModule_iff]; refine ⟨fun P ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_aLinear_retraction_of_injective R A P.subtype P.injective_subtype
  refine ⟨LinearMap.ker r, ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxP, hxker⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩⟩
  · simpa [LinearMap.mem_ker.mp hxker] using
      congrArg Subtype.val (DFunLike.congr_fun hr ⟨x, hxP⟩).symm
  · have hker : x - (r x : M) ∈ LinearMap.ker r := by
      rw [LinearMap.mem_ker, map_sub]
      simpa using sub_eq_zero.mpr (DFunLike.congr_fun hr (r x)).symm
    simpa [add_sub_cancel] using Submodule.add_mem_sup (r x).2 hker

include R in
/-- Over a commutative semisimple ring `R`, a separable `R`-algebra `A` is a semisimple ring. -/
theorem isSemisimpleRing_of_isSeparableAlgebra : IsSemisimpleRing A :=
  isSemisimpleModule_of_isSeparableAlgebra R A A

include R in
/-- Over a commutative semisimple ring `R`, every left `A`-module is projective. -/
theorem projective_of_isSeparableAlgebra_of_isSemisimpleRing (M : Type w)
    [AddCommGroup M] [Module A M] : Module.Projective A M :=
  let _ : IsSemisimpleRing A := isSemisimpleRing_of_isSeparableAlgebra R A
  Module.projective_of_isSemisimpleRing A M

end GlobalSemisimplicity

section FieldSemisimplicity
variable (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] [IsSeparableAlgebra K A]

include K in
/-- Over a field `K`, every separable `K`-algebra `A` is a semisimple ring. -/
theorem isSemisimpleRing_of_isSeparableAlgebra_field : IsSemisimpleRing A :=
  isSemisimpleRing_of_isSeparableAlgebra K A

include K in
/-- Over a field `K`, every left `A`-module is semisimple and projective. -/
theorem isSemisimpleModule_of_isSeparableAlgebra_field
    (M : Type w) [AddCommGroup M] [Module A M] : IsSemisimpleModule A M ∧ Module.Projective A M :=
  ⟨isSemisimpleModule_of_isSeparableAlgebra K A M,
    projective_of_isSeparableAlgebra_of_isSemisimpleRing K A M⟩

end FieldSemisimplicity

/-! ### 3. Hochschild Cohomology, Contracting Homotopy, and Casimir Inner Derivations -/

section HochschildCohomologyDef
variable (R : Type u) (A : Type v) (M : Type w)
  [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The `R`-submodule of degree-`n` Hochschild cocycles `ker(δⁿ)` on `A` with values in `M`. -/
def hochschildBimoduleCocycles (n : ℕ) : Submodule R ((Fin n → A) →ₘₗ[R] M) :=
  LinearMap.ker (TauCeti.hochschildBimoduleCoboundary R A M n)

/-- The `R`-submodule of degree-`n` Hochschild coboundaries. -/
def hochschildBimoduleCoboundaries : (n : ℕ) → Submodule R ((Fin n → A) →ₘₗ[R] M)
  | 0 => ⊥ | m + 1 => LinearMap.range (TauCeti.hochschildBimoduleCoboundary R A M m)

/-- Every Hochschild coboundary is a cocycle when left and right actions commute. -/
theorem hochschildBimoduleCoboundaries_le_cocycles [SMulCommClass A Aᵐᵒᵖ M] (n : ℕ) :
    hochschildBimoduleCoboundaries R A M n ≤ hochschildBimoduleCocycles R A M n := by
  cases n with | zero => exact bot_le | succ _ =>
    rintro _ ⟨ψ, rfl⟩; exact TauCeti.hochschildBimoduleCoboundary_hochschildBimoduleCoboundary ψ

/-- The coboundaries submodule viewed inside `hochschildBimoduleCocycles R A M n`. -/
def hochschildBimoduleCoboundariesInCocycles (n : ℕ) :
    Submodule R (hochschildBimoduleCocycles R A M n) :=
  (hochschildBimoduleCoboundaries R A M n).comap (hochschildBimoduleCocycles R A M n).subtype

/-- The `n`-th Hochschild cohomology `Hⁿ(A, M) = Zⁿ(A, M) ⧸ Bⁿ(A, M)`. -/
abbrev hochschildBimoduleCohomology (n : ℕ) : Type (max v w) :=
  hochschildBimoduleCocycles R A M n ⧸ hochschildBimoduleCoboundariesInCocycles R A M n

/-- Quotient class of a Hochschild cocycle `z` in `hochschildBimoduleCohomology R A M n`. -/
def hochschildBimoduleCohomology.mk (n : ℕ) (z : hochschildBimoduleCocycles R A M n) :
    hochschildBimoduleCohomology R A M n := Submodule.Quotient.mk z

/-- Surjectivity of `hochschildBimoduleCohomology.mk`. -/
theorem hochschildBimoduleCohomology.mk_surjective (n : ℕ) :
    Function.Surjective (hochschildBimoduleCohomology.mk R A M n) :=
  Submodule.Quotient.mk_surjective _

/-- A cocycle class vanishes in `Hⁿ(A, M)` iff its underlying cochain is a coboundary. -/
@[simp] theorem hochschildBimoduleCohomology.mk_eq_zero_iff (n : ℕ)
    (z : hochschildBimoduleCocycles R A M n) : hochschildBimoduleCohomology.mk R A M n z = 0 ↔
      z.1 ∈ hochschildBimoduleCoboundaries R A M n := Submodule.Quotient.mk_eq_zero _

end HochschildCohomologyDef

section SeparableHomotopy

private lemma fin_cons_update_any {A : Type v} {n : ℕ} [DecidableEq (Fin n)]
    (y : A) (a : Fin n → A) (i : Fin n) (u : A) :
    (Fin.cons y (Function.update a i u) : Fin (n + 1) → A) =
      Function.update (Fin.cons y a : Fin (n + 1) → A) i.succ u := by
  ext k; cases k using Fin.cases with | zero => rfl | succ j => by_cases hj : j = i <;> simp [hj]

variable (R : Type u) (A : Type v) (M : Type w)
  [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

private def separableHomotopyAux (n : ℕ) (ω : (Fin (n + 1) → A) →ₘₗ[R] M) :
    A →ₗ[R] Aᵐᵒᵖ →ₗ[R] ((Fin n → A) →ₘₗ[R] M) where
  toFun x :=
    ⟨⟨fun y ↦ ⟨fun a ↦ x • ω (Fin.cons y.unop a),
      fun _ _ _ _ ↦ by simp only [fin_cons_update_any, ω.map_update_add, smul_add],
      fun _ _ _ _ ↦ by simp only [fin_cons_update_any, ω.map_update_smul, smul_algebra_smul_comm]⟩,
      fun _ _ ↦ MultilinearMap.ext fun _ ↦ by simp [unop_add, ω.cons_add, smul_add]⟩,
      fun _ _ ↦ MultilinearMap.ext fun _ ↦ by
        simp [unop_smul, ω.cons_smul, smul_algebra_smul_comm]⟩
  map_add' _ _ := LinearMap.ext fun _ ↦ MultilinearMap.ext fun _ ↦ by simp [add_smul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ MultilinearMap.ext fun _ ↦ by simp [smul_assoc]

/-- Contracting homotopy operator `Cⁿ⁺¹(A, M) →ₗ[R] Cⁿ(A, M)` induced by `e : A ⊗[R] Aᵐᵒᵖ`. -/
noncomputable def separableHomotopy (e : A ⊗[R] Aᵐᵒᵖ) (n : ℕ) :
    ((Fin (n + 1) → A) →ₘₗ[R] M) →ₗ[R] ((Fin n → A) →ₘₗ[R] M) where
  toFun ω := _root_.TensorProduct.lift (separableHomotopyAux R A M n ω) e
  map_add' _ _ := by induction e using TensorProduct.inductionOn with
    | tmul _ _ => ext _; simp [separableHomotopyAux, smul_add]
    | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂, add_add_add_comm]
  map_smul' _ _ := by induction e using TensorProduct.inductionOn with
    | tmul _ _ => ext _; simp [separableHomotopyAux, smul_algebra_smul_comm]
    | add _ _ h₁ h₂ => simp only [map_add, RingHom.id_apply] at h₁ h₂ ⊢; rw [h₁, h₂, smul_add]

variable {R A M}
/-- Evaluation of `separableHomotopy` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =] theorem separableHomotopy_tmul (x : A) (y : Aᵐᵒᵖ) (n : ℕ)
    (ω : (Fin (n + 1) → A) →ₘₗ[R] M) (a : Fin n → A) :
    separableHomotopy R A M (x ⊗ₜ[R] y) n ω a = x • ω (Fin.cons y.unop a) := by
  simp [separableHomotopy, separableHomotopyAux]

/-- `separableHomotopy` is additive in the enveloping tensor. -/
@[simp] theorem separableHomotopy_add (z₁ z₂ : A ⊗[R] Aᵐᵒᵖ) (n : ℕ) :
    separableHomotopy R A M (z₁ + z₂) n =
      separableHomotopy R A M z₁ n + separableHomotopy R A M z₂ n :=
  LinearMap.ext fun _ ↦ by simp [separableHomotopy]

variable (R A M) [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

private theorem coboundary_separableHomotopy_tmul [SMulCommClass A Aᵐᵒᵖ M]
    (x : A) (y : Aᵐᵒᵖ) (n : ℕ) (ω : (Fin (n + 1) → A) →ₘₗ[R] M) (a : Fin (n + 1) → A) :
    (TauCeti.hochschildBimoduleCoboundary R A M n (separableHomotopy R A M (x ⊗ₜ[R] y) n ω) +
      separableHomotopy R A M (x ⊗ₜ[R] y) (n + 1)
        (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω)) a =
      mulOpLinear R A (x ⊗ₜ[R] y) • ω a +
        (separableHomotopy R A M ((a 0 ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (x ⊗ₜ[R] y)) n ω (Fin.tail a) -
          separableHomotopy R A M (((1 : A) ⊗ₜ[R] op (a 0)) * (x ⊗ₜ[R] y)) n ω
            (Fin.tail a)) := by
  rw [add_apply, TauCeti.hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp only [separableHomotopy_tmul, mulOpLinear_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, unop_mul, unop_op]
  rw [TauCeti.hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_succ]
  have hinner : (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
      (x • ω (Fin.cons y.unop (Fin.contractNth j.castSucc (· * ·) a)))) + x •
      (∑ j : Fin n, (-1 : ℤ) ^ ((j.succ : ℕ) + 1) •
        ω (Fin.contractNth j.succ.castSucc (· * ·) (Fin.cons y.unop a))) = 0 := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    cases n with | zero => exact j.elim0 | succ _ =>
      rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, Fin.val_succ, pow_succ' (-1 : ℤ)
        ((j : ℕ) + 1), neg_one_mul, neg_smul, smul_neg, smul_comm x ((-1 : ℤ) ^ ((j : ℕ) + 1)),
        add_neg_cancel]
  have hinit : Fin.init (α := fun _ : Fin (n + 2) ↦ A) (Fin.cons y.unop a) =
      Fin.cons (α := fun _ : Fin (n + 1) ↦ A) y.unop (Fin.init a) :=
    funext fun i ↦ by cases i using Fin.cases <;> rfl
  have hlast : (-1 : ℤ) ^ (n + 1) • op (a (Fin.last n)) • (x • ω (Fin.cons y.unop (Fin.init a))) +
      x • ((-1 : ℤ) ^ (n + 1 + 1) • op (a (Fin.last n)) •
        ω (Fin.init (α := fun _ : Fin (n + 2) ↦ A) (Fin.cons y.unop a))) = 0 := by
    rw [hinit, pow_succ' (-1 : ℤ) (n + 1), neg_one_mul, neg_smul, smul_neg,
      smul_comm x ((-1 : ℤ) ^ (n + 1)), smul_comm x (op (a (Fin.last n))), add_neg_cancel]
  rw [Fin.cons_zero, Fin.tail_cons, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero,
    Fin.contractNth_zero_cons]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, smul_add, smul_neg, ← mul_smul]
  have hz := congrArg₂ (· + ·) hinner hlast; rw [add_zero] at hz
  rw [← add_zero ((x * y.unop) • ω a + ((a 0 * x) • ω (Fin.cons y.unop (Fin.tail a)) -
    x • ω (Fin.cons (y.unop * a 0) (Fin.tail a)))), ← hz]; abel

/-- Contracting homotopy: `δₙ (sₙ ω) + sₙ₊₁ (δₙ₊₁ ω) = ω` for a separability idempotent. -/
theorem coboundary_separableHomotopy_add [SMulCommClass A Aᵐᵒᵖ M]
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsSeparabilityIdempotent R e)
    (n : ℕ) (ω : (Fin (n + 1) → A) →ₘₗ[R] M) :
    TauCeti.hochschildBimoduleCoboundary R A M n (separableHomotopy R A M e n ω) +
        separableHomotopy R A M e (n + 1)
          (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω) = ω := by
  let F (z : A ⊗[R] Aᵐᵒᵖ) := TauCeti.hochschildBimoduleCoboundary R A M n
    (separableHomotopy R A M z n ω) + separableHomotopy R A M z (n + 1)
    (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω)
  have hgen (z : A ⊗[R] Aᵐᵒᵖ) (a : Fin (n + 1) → A) : F z a = mulOpLinear R A z • ω a +
      (separableHomotopy R A M ((a 0 ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) n ω (Fin.tail a) -
        separableHomotopy R A M (((1 : A) ⊗ₜ[R] op (a 0)) * z) n ω (Fin.tail a)) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact coboundary_separableHomotopy_tmul R A M x y n ω a
    | add z₁ z₂ h₁ h₂ =>
      have hF : F (z₁ + z₂) a = F z₁ a + F z₂ a := by
        simp only [F, separableHomotopy_add, LinearMap.add_apply, map_add, add_apply]; abel
      rw [hF, h₁, h₂]; simp only [map_add, add_smul, mul_add, separableHomotopy_add,
        LinearMap.add_apply, add_apply]; abel
  ext a; exact (hgen e a).trans (by rw [he.1, one_smul, he.2 (a 0), sub_self, add_zero])

end SeparableHomotopy

section CasimirDerivationAndH1
variable (R : Type u) (A : Type v) (M : Type w) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M]

private noncomputable def casimirDerivationBilin (D : TauCeti.BimoduleDerivation R A M) :
    A →ₗ[R] Aᵐᵒᵖ →ₗ[R] M where
  toFun u := ⟨⟨fun v ↦ u • D v.unop, fun _ _ ↦ by rw [unop_add, map_add, smul_add]⟩,
    fun _ _ ↦ by simp [unop_smul, smul_algebra_smul_comm]⟩
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_smul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_assoc]

/-- Casimir derivation element `∑ u_i • D (v_i)` associated to `e` and `D`. -/
noncomputable def casimirDerivationElement (e : A ⊗[R] Aᵐᵒᵖ)
    (D : TauCeti.BimoduleDerivation R A M) : M :=
  _root_.TensorProduct.lift (casimirDerivationBilin R A M D) e

/-- Evaluation of `casimirDerivationElement` on `u ⊗ₜ v`. -/
@[simp, grind =] theorem casimirDerivationElement_tmul (u : A) (v : Aᵐᵒᵖ)
    (D : TauCeti.BimoduleDerivation R A M) :
    casimirDerivationElement R A M (u ⊗ₜ[R] v) D = u • D v.unop := by
  simp [casimirDerivationElement, casimirDerivationBilin]

private theorem casimirDerivationElement_add (z₁ z₂ : A ⊗[R] Aᵐᵒᵖ)
    (D : TauCeti.BimoduleDerivation R A M) : casimirDerivationElement R A M (z₁ + z₂) D =
      casimirDerivationElement R A M z₁ D + casimirDerivationElement R A M z₂ D := by
  simp [casimirDerivationElement]

end CasimirDerivationAndH1

section HochschildVanishing
variable (R : Type u) (A : Type v) (M : Type w)
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [SMulCommClass A Aᵐᵒᵖ M]

/-- Explicit Casimir inner-derivation formula: `D a = a • m - op a • m`. -/
theorem isInner_of_isSeparabilityIdempotent {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) (D : TauCeti.BimoduleDerivation R A M) (a : A) :
    D a = a • casimirDerivationElement R A M e D -
      op a • casimirDerivationElement R A M e D := by
  have hL (z : A ⊗[R] Aᵐᵒᵖ) : a • casimirDerivationElement R A M z D =
      casimirDerivationElement R A M ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) D := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_smul]
    | add _ _ hx hy =>
      rw [casimirDerivationElement_add, smul_add, mul_add, casimirDerivationElement_add, hx, hy]
  have hR (z : A ⊗[R] Aᵐᵒᵖ) : casimirDerivationElement R A M (((1 : A) ⊗ₜ[R] op a) * z) D =
      mulOpLinear R A z • D a + op a • casimirDerivationElement R A M z D := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, casimirDerivationElement_tmul,
        unop_mul, unop_op, D.leibniz, smul_add, ← mul_smul, mulOpLinear_tmul,
        smul_comm u (op a) (D v.unop), casimirDerivationElement_tmul]
    | add _ _ hx hy =>
      rw [mul_add, casimirDerivationElement_add, casimirDerivationElement_add, hx, hy, map_add,
        add_smul, smul_add]; abel
  exact eq_sub_of_add_eq (by rw [← one_smul A (D a), ← he.1, ← hR e, ← he.2 a, ← hL e])

variable [IsScalarTower R Aᵐᵒᵖ M]

/-- Positive-degree Hochschild vanishing: `Hⁿ(A, M)` is subsingleton for every `n ≥ 1`. -/
theorem subsingleton_hochschildBimoduleCohomology_of_isSeparableAlgebra [IsSeparableAlgebra R A]
    (n : ℕ) (hn : 1 ≤ n) : Subsingleton (hochschildBimoduleCohomology R A M n) := by
  cases n with | zero => exact absurd hn (by omega) | succ m =>
    refine subsingleton_iff_forall_eq 0 |>.2 fun x ↦ ?_
    obtain ⟨z, rfl⟩ := hochschildBimoduleCohomology.mk_surjective R A M (m + 1) x
    rw [hochschildBimoduleCohomology.mk_eq_zero_iff]
    refine ⟨separableHomotopy R A M (envelopingSeparabilityIdempotent R A) m z.1, ?_⟩
    have hz : TauCeti.hochschildBimoduleCoboundary R A M (m + 1) z.1 = 0 := z.2
    simpa [hz] using coboundary_separableHomotopy_add R A M
      (isSeparabilityIdempotent_envelopingSeparabilityIdempotent R A) m z.1

/-- **Main Hochschild vanishing and inner-derivation theorem
(`separableAlgebra_hochschildH1_derivationInner`)**: every bimodule derivation is explicitly inner
via `casimirDerivationElement`, and `Hⁿ(A, M)` is subsingleton for all `n ≥ 1`. -/
theorem separableAlgebra_hochschildH1_derivationInner [IsSeparableAlgebra R A] :
    (∀ D : TauCeti.BimoduleDerivation R A M, ∀ a : A,
      D a = a • casimirDerivationElement R A M (envelopingSeparabilityIdempotent R A) D -
          op a • casimirDerivationElement R A M (envelopingSeparabilityIdempotent R A) D) ∧
    (∀ D : TauCeti.BimoduleDerivation R A M, ∃ m : M, ∀ a : A, D a = a • m - op a • m) ∧
    (∀ n : ℕ, 1 ≤ n → Subsingleton (hochschildBimoduleCohomology R A M n)) :=
  have he := isSeparabilityIdempotent_envelopingSeparabilityIdempotent R A
  ⟨fun D a ↦ isInner_of_isSeparabilityIdempotent R A M he D a,
    fun D ↦ ⟨_, fun a ↦ isInner_of_isSeparabilityIdempotent R A M he D a⟩,
    fun n hn ↦ subsingleton_hochschildBimoduleCohomology_of_isSeparableAlgebra R A M n hn⟩

omit [SMulCommClass A Aᵐᵒᵖ M] in
/-- `H¹(A, M)` is subsingleton iff every `TauCeti.BimoduleDerivation R A M` is inner. -/
theorem subsingleton_hochschildH1_iff_forall_derivation_inner :
    Subsingleton (hochschildBimoduleCohomology R A M 1) ↔
      ∀ D : TauCeti.BimoduleDerivation R A M, ∃ m : M, ∀ a : A, D a = a • m - op a • m := by
  refine ⟨fun h D ↦ ?_, fun h ↦ subsingleton_iff_forall_eq 0 |>.2 fun x ↦ ?_⟩
  · let φ : (Fin 1 → A) →ₘₗ[R] M := MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 D
    have h0 : hochschildBimoduleCohomology.mk R A M 1 ⟨φ,
        TauCeti.BimoduleDerivation.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero D⟩ = 0 :=
      Subsingleton.elim _ _
    rw [hochschildBimoduleCohomology.mk_eq_zero_iff] at h0; obtain ⟨ψ, hψ⟩ := h0
    refine ⟨ψ 0, fun a ↦ ?_⟩
    have hψeq : ψ = MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (ψ 0) :=
      MultilinearMap.ext fun v ↦ by simp [Subsingleton.elim v 0]
    have ha := DFunLike.congr_fun hψ (fun _ : Fin 1 ↦ a)
    rw [hψeq, TauCeti.hochschildBimoduleCoboundary_constOfIsEmpty] at ha; simpa [φ] using ha.symm
  · obtain ⟨z, rfl⟩ := hochschildBimoduleCohomology.mk_surjective R A M 1 x
    rw [hochschildBimoduleCohomology.mk_eq_zero_iff]
    let f : A →ₗ[R] M := (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0).symm z.1
    have hfz : MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 f = z.1 := by simp [f]
    have hleib := (TauCeti.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff f).mp
      (hfz.symm ▸ z.2)
    have h11 := hleib 1 1; rw [mul_one, one_smul, op_one, one_smul] at h11
    obtain ⟨m, hm⟩ := h (TauCeti.BimoduleDerivation.mk f (left_eq_add.mp h11) hleib)
    refine ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) m, ?_⟩
    ext v; have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Fin.eq_zero i)
    rw [TauCeti.hochschildBimoduleCoboundary_constOfIsEmpty, ← hm (v 0), hv, ← hfz]; rfl

end HochschildVanishing

section HochschildConverse
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

@[ext] private structure UForm where
  val : A ⊗[R] Aᵐᵒᵖ
  mem_ker : mulOpLinear R A val = 0

section
variable {R A}

private lemma uext {x y : UForm R A} (h : x.val = y.val) : x = y := UForm.ext h

private instance instAddCommGroupUForm : AddCommGroup (UForm R A) where
  add x y := ⟨x.val + y.val, by rw [map_add, x.mem_ker, y.mem_ker, add_zero]⟩
  zero := ⟨0, map_zero _⟩; neg x := ⟨-x.val, by rw [map_neg, x.mem_ker, neg_zero]⟩
  sub x y := ⟨x.val - y.val, by rw [map_sub, x.mem_ker, y.mem_ker, sub_zero]⟩
  nsmul n x := ⟨n • x.val, by rw [map_nsmul, x.mem_ker, smul_zero]⟩
  zsmul z x := ⟨z • x.val, by rw [map_zsmul, x.mem_ker, smul_zero]⟩
  nsmul_zero _ := uext (zero_nsmul _); nsmul_succ _ _ := uext (succ_nsmul _ _)
  zsmul_zero' _ := uext (zero_zsmul _); zsmul_succ' _ x := uext (SubNegMonoid.zsmul_succ' _ x.val)
  zsmul_neg' _ x := uext (SubNegMonoid.zsmul_neg' _ x.val)
  add_assoc _ _ _ := uext (add_assoc _ _ _); zero_add _ := uext (zero_add _)
  add_zero _ := uext (add_zero _); add_comm _ _ := uext (add_comm _ _)
  neg_add_cancel _ := uext (neg_add_cancel _); sub_eq_add_neg _ _ := uext (sub_eq_add_neg _ _)

private instance instModuleRUForm : Module R (UForm R A) where
  smul r x := ⟨r • x.val, by rw [map_smul, x.mem_ker, smul_zero]⟩
  one_smul _ := uext (one_smul R _); mul_smul r s _ := uext (mul_smul r s _)
  smul_zero r := uext (smul_zero r); smul_add r _ _ := uext (smul_add r _ _)
  add_smul r s _ := uext (add_smul r s _); zero_smul _ := uext (zero_smul R _)

private lemma u_smulR (r : R) (x : UForm R A) : (r • x).val = r • x.val := rfl

private instance instModuleAUForm : Module A (UForm R A) where
  smul a x := ⟨(a ⊗ₜ[R] 1) * x.val, by rw [mulOpLinear_tmul_one_mul, x.mem_ker, mul_zero]⟩
  one_smul x := uext (one_mul x.val); smul_zero _ := uext (mul_zero _)
  smul_add _ x y := uext (mul_add _ x.val y.val)
  mul_smul a b x := uext (by
    change ((a * b) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * x.val = (a ⊗ₜ[R] 1) * ((b ⊗ₜ[R] 1) * x.val)
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one])
  add_smul a b x := uext (by
    change ((a + b) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * x.val = (a ⊗ₜ[R] 1) * x.val + (b ⊗ₜ[R] 1) * x.val
    rw [TensorProduct.add_tmul, add_mul])
  zero_smul x := uext (by change ((0 : A) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * x.val = 0; simp)

private lemma u_smulA (a : A) (x : UForm R A) : (a • x).val = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * x.val := rfl

private instance instModuleAOpUForm : Module Aᵐᵒᵖ (UForm R A) where
  smul b x := ⟨((1 : A) ⊗ₜ[R] b) * x.val, by
    rw [← op_unop b, mulOpLinear_one_tmul_op_mul, x.mem_ker, zero_mul]⟩
  one_smul x := uext (one_mul x.val); smul_zero _ := uext (mul_zero _)
  smul_add _ x y := uext (mul_add _ x.val y.val)
  mul_smul b₁ b₂ x := uext (by
    change ((1 : A) ⊗ₜ[R] (b₁ * b₂)) * x.val = ((1 : A) ⊗ₜ[R] b₁) * (((1 : A) ⊗ₜ[R] b₂) * x.val)
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul])
  add_smul b₁ b₂ x := uext (by
    change ((1 : A) ⊗ₜ[R] (b₁ + b₂)) * x.val = (1 ⊗ₜ[R] b₁) * x.val + (1 ⊗ₜ[R] b₂) * x.val
    rw [TensorProduct.tmul_add, add_mul])
  zero_smul x := uext (by change ((1 : A) ⊗ₜ[R] (0 : Aᵐᵒᵖ)) * x.val = 0; simp)

private lemma u_smulOp (b : Aᵐᵒᵖ) (x : UForm R A) : (b • x).val = ((1 : A) ⊗ₜ[R] b) * x.val := rfl

private instance instTowerLeftUForm : IsScalarTower R A (UForm R A) where
  smul_assoc r a x := uext (by
    simp [u_smulR, u_smulA, TensorProduct.smul_tmul, TensorProduct.tmul_smul])

private instance instTowerRightUForm : IsScalarTower R Aᵐᵒᵖ (UForm R A) where
  smul_assoc r b x := uext (by simp [u_smulR, u_smulOp, TensorProduct.tmul_smul])

private instance instSMulCommUForm : SMulCommClass A Aᵐᵒᵖ (UForm R A) where
  smul_comm a b x := uext (by
    simp [u_smulA, u_smulOp, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul])

end

private noncomputable def uFormDeriv : TauCeti.BimoduleDerivation R A (UForm R A) where
  toLinearMap :=
    { toFun a := ⟨(1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ), by simp⟩
      map_add' a b := uext (by
        change (1 : A) ⊗ₜ[R] op (a + b) - (a + b) ⊗ₜ[R] (1 : Aᵐᵒᵖ) =
          ((1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] 1) + ((1 : A) ⊗ₜ[R] op b - b ⊗ₜ[R] 1)
        simp only [op_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel)
      map_smul' r a := uext (by
        change (1 : A) ⊗ₜ[R] op (r • a) - (r • a) ⊗ₜ[R] (1 : Aᵐᵒᵖ) =
          r • ((1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ))
        simp [op_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_sub]) }
  map_one_eq_zero' := uext (sub_self _)
  leibniz' a b := uext (by
    change (1 : A) ⊗ₜ[R] op (a * b) - (a * b) ⊗ₜ[R] (1 : Aᵐᵒᵖ) =
      (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[R] op b - b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) +
        ((1 : A) ⊗ₜ[R] op b) * ((1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ))
    simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, op_mul]; abel)

/-- Hochschild's converse: if every bimodule derivation into every `M : Type v` is inner, then `A`
is separable over `R`. -/
theorem isSeparableAlgebra_of_forall_derivation_inner
    (h : ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
      [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
      (D : TauCeti.BimoduleDerivation R A M), ∃ m : M, ∀ a : A, D a = a • m - op a • m) :
    IsSeparableAlgebra R A := by
  obtain ⟨ω, hω⟩ := h (UForm.{u, v} R A) (uFormDeriv.{u, v} R A)
  rw [isSeparableAlgebra_iff_exists_isSeparabilityIdempotent]
  refine ⟨1 + ω.val, by rw [map_add, mulOpLinear_one, ω.mem_ker, add_zero], fun a ↦ ?_⟩
  have ha : (1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ) =
      (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * ω.val - ((1 : A) ⊗ₜ[R] op a) * ω.val := congrArg UForm.val (hω a)
  rw [mul_add, mul_add, mul_one, mul_one, add_comm (a ⊗ₜ[R] (1 : Aᵐᵒᵖ))]
  exact (sub_eq_sub_iff_add_eq_add.mp ha).symm

/-- `A` is separable over `R` iff every bimodule derivation into every `M : Type v` is inner. -/
theorem isSeparableAlgebra_iff_forall_derivation_inner : IsSeparableAlgebra R A ↔
    ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
      [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
      (D : TauCeti.BimoduleDerivation R A M), ∃ m : M, ∀ a : A, D a = a • m - op a • m :=
  ⟨fun _ _ _ _ _ _ _ _ _ D ↦ (separableAlgebra_hochschildH1_derivationInner R A _).2.1 D,
    isSeparableAlgebra_of_forall_derivation_inner R A⟩

/-- `A` is separable over `R` iff `H¹(A, M)` vanishes for every `R`-central `A`-bimodule `M`. -/
theorem isSeparableAlgebra_iff_hochschildH1_subsingleton : IsSeparableAlgebra R A ↔
    ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
      [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M],
      Subsingleton (hochschildBimoduleCohomology R A M 1) := by
  rw [isSeparableAlgebra_iff_forall_derivation_inner R A]
  exact forall_congr' fun M ↦
    ⟨fun h _ _ _ _ _ _ _ ↦ (subsingleton_hochschildH1_iff_forall_derivation_inner R A M).mpr h,
      fun h _ _ _ _ _ _ _ ↦ (subsingleton_hochschildH1_iff_forall_derivation_inner R A M).mp h⟩

end HochschildConverse

/-! ### 4. Stability under Arbitrary Base Change and Tensor Products -/

section BaseChangeAndTensor
variable (R : Type u) (S : Type w) (A : Type v)
  [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A] [Algebra R A]

/-- Canonical `S`-algebra equivalence `S ⊗[R] Aᵉ ≃ₐ[S] (S ⊗[R] A)ᵉ`. -/
noncomputable def baseChangeEnvelopingAlgEquiv :
    S ⊗[R] (A ⊗[R] Aᵐᵒᵖ) ≃ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
  (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A Aᵐᵒᵖ).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A)
      (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R S A))

/-- Pure-tensor action of `baseChangeEnvelopingAlgEquiv`. -/
@[simp, grind =] theorem baseChangeEnvelopingAlgEquiv_tmul (s : S) (a : A) (b : Aᵐᵒᵖ) :
    baseChangeEnvelopingAlgEquiv R S A (s ⊗ₜ[R] (a ⊗ₜ[R] b)) =
      (s ⊗ₜ[R] a) ⊗ₜ[S] op ((1 : S) ⊗ₜ[R] b.unop) := by simp [baseChangeEnvelopingAlgEquiv]

/-- Canonical ring homomorphism `A ⊗[R] Aᵐᵒᵖ →+* (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ`. -/
noncomputable def baseChangeEnvelopingHom : A ⊗[R] Aᵐᵒᵖ →+* (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
  (baseChangeEnvelopingAlgEquiv R S A).toAlgHom.toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

/-- Evaluation of `baseChangeEnvelopingHom` on `a ⊗ₜ b`. -/
@[simp, grind =] theorem baseChangeEnvelopingHom_tmul (a : A) (b : Aᵐᵒᵖ) :
    baseChangeEnvelopingHom R S A (a ⊗ₜ[R] b) =
      ((1 : S) ⊗ₜ[R] a) ⊗ₜ[S] op ((1 : S) ⊗ₜ[R] b.unop) := by simp [baseChangeEnvelopingHom]

/-- `baseChangeEnvelopingHom R S A` preserves separability idempotents. -/
theorem isSeparabilityIdempotent_baseChangeEnvelopingHom {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsSeparabilityIdempotent R e) :
    IsSeparabilityIdempotent S (baseChangeEnvelopingHom R S A e) := by
  have hmul (w : A ⊗[R] Aᵐᵒᵖ) : mulOpLinear S (S ⊗[R] A) (baseChangeEnvelopingHom R S A w) =
      (1 : S) ⊗ₜ[R] mulOpLinear R A w := by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add _ _ hu hv => simp [map_add, TensorProduct.tmul_add, hu, hv]
  refine ⟨by rw [hmul, he.1, Algebra.TensorProduct.one_def], fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    have hs : op (s ⊗ₜ[R] a) = s • op ((1 : S) ⊗ₜ[R] a) :=
      unop_injective (by simp [TensorProduct.smul_tmul'])
    have hL : (s ⊗ₜ[R] a) ⊗ₜ[S] (1 : (S ⊗[R] A)ᵐᵒᵖ) =
        s • baseChangeEnvelopingHom R S A (a ⊗ₜ[R] 1) := by
      simp [← Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
    have hR : (1 : S ⊗[R] A) ⊗ₜ[S] op (s ⊗ₜ[R] a) =
        s • baseChangeEnvelopingHom R S A (1 ⊗ₜ[R] op a) := by
      rw [hs, TensorProduct.tmul_smul]; simp [← Algebra.TensorProduct.one_def]
    rw [hL, hR, smul_mul_assoc, smul_mul_assoc, ← map_mul, ← map_mul, he.2 a]
  | add _ _ hx hy =>
    rw [TensorProduct.add_tmul, add_mul, op_add, TensorProduct.tmul_add, add_mul, hx, hy]

/-- Base change `S ⊗[R] A` of a separable `R`-algebra `A` is separable over `S`. -/
instance instIsSeparableAlgebraBaseChange [IsSeparableAlgebra R A] :
    IsSeparableAlgebra S (S ⊗[R] A) :=
  (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent S _).mpr ⟨_,
    isSeparabilityIdempotent_baseChangeEnvelopingHom R S A
      (isSeparabilityIdempotent_envelopingSeparabilityIdempotent R A)⟩

end BaseChangeAndTensor

section TensorProductEnveloping
variable (R : Type u) (A : Type v) (B : Type w)
  [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Canonical `R`-algebra equivalence `Aᵉ ⊗[R] Bᵉ ≃ₐ[R] (A ⊗[R] B)ᵉ`. -/
noncomputable def tensorEnvelopingAlgEquiv :
    (A ⊗[R] Aᵐᵒᵖ) ⊗[R] (B ⊗[R] Bᵐᵒᵖ) ≃ₐ[R] (A ⊗[R] B) ⊗[R] (A ⊗[R] B)ᵐᵒᵖ :=
  (Algebra.TensorProduct.tensorTensorTensorComm R R R R A Aᵐᵒᵖ B Bᵐᵒᵖ).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.opAlgEquiv R R A B))

/-- Pure-tensor action of `tensorEnvelopingAlgEquiv R A B`. -/
@[simp, grind =] theorem tensorEnvelopingAlgEquiv_tmul (a₁ : A) (a₂ : Aᵐᵒᵖ) (b₁ : B) (b₂ : Bᵐᵒᵖ) :
    tensorEnvelopingAlgEquiv R A B ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (b₁ ⊗ₜ[R] b₂)) =
      (a₁ ⊗ₜ[R] b₁) ⊗ₜ[R] op (a₂.unop ⊗ₜ[R] b₂.unop) := by simp [tensorEnvelopingAlgEquiv]

/-- Tensor products of separability idempotents map under `tensorEnvelopingAlgEquiv`. -/
theorem isSeparabilityIdempotent_tensorEnvelopingAlgEquiv {eA : A ⊗[R] Aᵐᵒᵖ} {eB : B ⊗[R] Bᵐᵒᵖ}
    (heA : IsSeparabilityIdempotent R eA) (heB : IsSeparabilityIdempotent R eB) :
    IsSeparabilityIdempotent R (tensorEnvelopingAlgEquiv R A B (eA ⊗ₜ[R] eB)) := by
  have hmul (u : A ⊗[R] Aᵐᵒᵖ) (v : B ⊗[R] Bᵐᵒᵖ) :
      mulOpLinear R (A ⊗[R] B) (tensorEnvelopingAlgEquiv R A B (u ⊗ₜ[R] v)) =
        mulOpLinear R A u ⊗ₜ[R] mulOpLinear R B v := by
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => induction v using TensorProduct.inductionOn with
      | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
  refine ⟨by rw [hmul, heA.1, heB.1, Algebra.TensorProduct.one_def], fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have hL : (a ⊗ₜ[R] b) ⊗ₜ[R] (1 : (A ⊗[R] B)ᵐᵒᵖ) = tensorEnvelopingAlgEquiv R A B
        ((a ⊗ₜ[R] 1) ⊗ₜ[R] (b ⊗ₜ[R] 1)) := by simp [← Algebra.TensorProduct.one_def]
    have hR : (1 : A ⊗[R] B) ⊗ₜ[R] op (a ⊗ₜ[R] b) = tensorEnvelopingAlgEquiv R A B
        ((1 ⊗ₜ[R] op a) ⊗ₜ[R] (1 ⊗ₜ[R] op b)) := by simp [Algebra.TensorProduct.one_def]
    rw [hL, hR, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, heA.2 a, heB.2 b]
  | add _ _ hx hy =>
    rw [TensorProduct.add_tmul, add_mul, op_add, TensorProduct.tmul_add, add_mul, hx, hy]

/-- Tensor products of separable `R`-algebras are separable over `R`. -/
instance instIsSeparableAlgebraTensorProduct [IsSeparableAlgebra R A] [IsSeparableAlgebra R B] :
    IsSeparableAlgebra R (A ⊗[R] B) :=
  (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent R _).mpr ⟨_,
    isSeparabilityIdempotent_tensorEnvelopingAlgEquiv R A B
      (isSeparabilityIdempotent_envelopingSeparabilityIdempotent R A)
      (isSeparabilityIdempotent_envelopingSeparabilityIdempotent R B)⟩

end TensorProductEnveloping

/-- **Stability under arbitrary base change and tensor products
(`separableAlgebra_baseChange_tensorClosed`)**: scalar extensions and tensor products preserve
separability. -/
theorem separableAlgebra_baseChange_tensorClosed
    (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] [IsSeparableAlgebra R A] :
    (∀ (S : Type w) [CommRing S] [Algebra R S], IsSeparableAlgebra S (S ⊗[R] A)) ∧
    (∀ (B : Type x) [Ring B] [Algebra R B] [IsSeparableAlgebra R B],
      IsSeparableAlgebra R (A ⊗[R] B)) :=
  ⟨fun _ _ _ ↦ inferInstance, fun _ _ _ _ ↦ inferInstance⟩

/-! ### 5. Matrix Algebra Separability Idempotent, Casimir Projection, and Witnesses -/

section MatrixSeparability
open Matrix

/-- Explicit `k`-th column-row enveloping separability idempotent for `Matrix n n R`. -/
noncomputable def matrixEnvelopingIdempotent (R : Type u) [CommSemiring R]
    {n : Type v} [Fintype n] [DecidableEq n] (k : n) : Matrix n n R ⊗[R] (Matrix n n R)ᵐᵒᵖ :=
  ∑ j : n, Matrix.single j k (1 : R) ⊗ₜ[R] op (Matrix.single k j (1 : R))


/-- `matrixEnvelopingIdempotent R k` is a separability idempotent for `Matrix n n R` over `R`. -/
theorem isSeparabilityIdempotent_matrixEnvelopingIdempotent
    (R : Type u) [CommSemiring R] {n : Type v} [Fintype n] [DecidableEq n] (k : n) :
    IsSeparabilityIdempotent R (matrixEnvelopingIdempotent R k) := by
  refine ⟨?_, fun X ↦ ?_⟩
  · rw [matrixEnvelopingIdempotent, map_sum]
    simp only [mulOpLinear_tmul, unop_op, Matrix.single_mul_single_same, mul_one]
    ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun _ _ hxi ↦ by simp [hxi])]; simp [Matrix.one_apply, Matrix.single_apply]
  · have hsingle (p q : n) : (Matrix.single p q (1 : R) ⊗ₜ[R] (1 : (Matrix n n R)ᵐᵒᵖ)) *
        matrixEnvelopingIdempotent R k = ((1 : Matrix n n R) ⊗ₜ[R] op
          (Matrix.single p q (1 : R))) * matrixEnvelopingIdempotent R k := by
      rw [matrixEnvelopingIdempotent, Finset.mul_sum, Finset.mul_sum]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]
      rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q) (fun _ _ hxq ↦ by
          rw [Matrix.single_mul_single_of_ne 1 p q _ hxq.symm 1, TensorProduct.zero_tmul]),
        Finset.sum_eq_single_of_mem p (Finset.mem_univ p) (fun _ _ hxp ↦ by
          rw [Matrix.single_mul_single_of_ne 1 k _ p hxp 1, op_zero, TensorProduct.tmul_zero])]
      simp [Matrix.single_mul_single_same]
    let fL : Matrix n n R →ₗ[R] Matrix n n R ⊗[R] (Matrix n n R)ᵐᵒᵖ :=
      ⟨⟨fun M ↦ (M ⊗ₜ[R] 1) * matrixEnvelopingIdempotent R k,
        fun _ _ ↦ by rw [TensorProduct.add_tmul, add_mul]⟩,
        fun _ _ ↦ by dsimp; rw [← smul_mul_assoc, ← TensorProduct.smul_tmul']⟩
    let fR : Matrix n n R →ₗ[R] Matrix n n R ⊗[R] (Matrix n n R)ᵐᵒᵖ :=
      ⟨⟨fun M ↦ (1 ⊗ₜ[R] op M) * matrixEnvelopingIdempotent R k,
        fun _ _ ↦ by dsimp; rw [TensorProduct.tmul_add, add_mul]⟩,
        fun _ _ ↦ by dsimp; rw [TensorProduct.tmul_smul, smul_mul_assoc]⟩
    exact DFunLike.congr_fun ((Matrix.stdBasis R n n).ext fun ⟨p, q⟩ ↦ by
      change fL (Matrix.stdBasis R n n (p, q)) = fR (Matrix.stdBasis R n n (p, q))
      simpa [fL, fR, Matrix.stdBasis_eq_single] using hsingle p q) X

/-- Every matrix algebra `Matrix n n R` over a finite nonempty index type `n` is separable. -/
instance instIsSeparableAlgebraMatrix (R : Type u) [CommSemiring R]
    (n : Type v) [Fintype n] [DecidableEq n] [Nonempty n] : IsSeparableAlgebra R (Matrix n n R) :=
  let ⟨k⟩ := ‹Nonempty n›
  (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent R _).mpr
    ⟨matrixEnvelopingIdempotent R k, isSeparabilityIdempotent_matrixEnvelopingIdempotent R k⟩

/-- Explicit Casimir averaging `∑ j, single j k 1 * X * single k j 1 = X k k • 1`. -/
theorem matrixAlgebra_casimir_mul_single (R : Type u) [CommSemiring R]
    {n : Type v} [Fintype n] [DecidableEq n] (k : n) (X : Matrix n n R) :
    ∑ j : n, Matrix.single j k (1 : R) * X * Matrix.single k j (1 : R) =
      X k k • (1 : Matrix n n R) := by
  ext a b; simp only [Matrix.sum_apply, Matrix.single_mul_mul_single, one_mul, mul_one,
    Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp [Finset.sum_ite_eq']
  · simp only [hab, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ (hab (h.1.symm.trans h.2)).elim

/-- **Explicit matrix algebra separability idempotent and Casimir witness
(`matrixAlgebra_explicitSeparabilityIdemp_witness`)**:
`e_k = ∑ j, single j k 1 ⊗ₜ op (single k j 1)` is a separability idempotent for `Matrix n n R`
and projects `X` to `X k k • 1`. -/
theorem matrixAlgebra_explicitSeparabilityIdemp_witness
    (R : Type u) [CommRing R] {n : Type v} [Fintype n] [DecidableEq n] [Nonempty n] (k : n) :
    IsSeparabilityIdempotent R
        (∑ j : n, Matrix.single j k (1 : R) ⊗ₜ[R] op (Matrix.single k j (1 : R))) ∧
      IsSeparableAlgebra R (Matrix n n R) ∧ mulOpLinear R (Matrix n n R)
        (∑ j : n, Matrix.single j k (1 : R) ⊗ₜ[R] op (Matrix.single k j (1 : R))) = 1 ∧
      IsIdempotentElem (∑ j : n, Matrix.single j k (1 : R) ⊗ₜ[R] op (Matrix.single k j (1 : R))) ∧
      ∀ X : Matrix n n R, ∑ j : n, Matrix.single j k (1 : R) * X * Matrix.single k j (1 : R) =
        X k k • (1 : Matrix n n R) :=
  have he := isSeparabilityIdempotent_matrixEnvelopingIdempotent R k
  ⟨he, inferInstance, he.1, he.isIdempotentElem, matrixAlgebra_casimir_mul_single R k⟩

end MatrixSeparability

section ConcreteWitnesses
open Polynomial

/-- Positive witness on `M₂(ℤ)`: separable, finite Casimir family, and `Hⁿ = 0` (`n ≥ 1`). -/
theorem matrix_fin2_int_separable_and_hochschildZero :
    IsSeparableAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      HasFiniteSeparabilityCasimir ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      ∀ (M : Type w) [AddCommGroup M] [Module (Matrix (Fin 2) (Fin 2) ℤ) M]
        [Module (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ M] [IsScalarTower ℤ (Matrix (Fin 2) (Fin 2) ℤ) M]
        [IsScalarTower ℤ (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ M]
        [SMulCommClass (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ M] (n : ℕ),
        1 ≤ n → Subsingleton (hochschildBimoduleCohomology ℤ (Matrix (Fin 2) (Fin 2) ℤ) M n) :=
  ⟨inferInstance, (isSeparableAlgebra_iff_separabilityIdempotent ℤ _).2.2.mp inferInstance,
    fun M _ _ _ _ _ _ n hn ↦ (separableAlgebra_hochschildH1_derivationInner ℤ _ M).2.2 n hn⟩

/-- Positive witness on `M₂(ℚ)`: separable, semisimple ring/modules, and `Hⁿ = 0` (`n ≥ 1`). -/
theorem matrix_fin2_rat_separable_semisimple_and_hochschildZero :
    IsSeparableAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      (∀ (M : Type w) [AddCommGroup M] [Module (Matrix (Fin 2) (Fin 2) ℚ) M],
        IsSemisimpleModule (Matrix (Fin 2) (Fin 2) ℚ) M ∧
          Module.Projective (Matrix (Fin 2) (Fin 2) ℚ) M) ∧
      ∀ (M : Type w) [AddCommGroup M] [Module ℚ M] [Module (Matrix (Fin 2) (Fin 2) ℚ) M]
        [Module (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ M] [IsScalarTower ℚ (Matrix (Fin 2) (Fin 2) ℚ) M]
        [IsScalarTower ℚ (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ M]
        [SMulCommClass (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ M] (n : ℕ),
        1 ≤ n → Subsingleton (hochschildBimoduleCohomology ℚ (Matrix (Fin 2) (Fin 2) ℚ) M n) :=
  ⟨inferInstance, isSemisimpleRing_of_isSeparableAlgebra_field ℚ _,
    fun M _ _ ↦ isSemisimpleModule_of_isSeparableAlgebra_field ℚ _ M,
    fun M _ _ _ _ _ _ _ n hn ↦ (separableAlgebra_hochschildH1_derivationInner ℚ _ M).2.2 n hn⟩

/-- Negative witness: over any nontrivial commutative ring `R`, `R[X]` is not separable. -/
theorem not_isSeparableAlgebra_polynomial (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsSeparableAlgebra R R[X] ∧ ¬ HasFiniteSeparabilityCasimir R R[X] := by
  have hnot : ¬ IsSeparableAlgebra R R[X] := by
    rw [isSeparableAlgebra_iff_exists_isSeparabilityIdempotent]; rintro ⟨e, he⟩
    let ev0 : R[X] →ₐ[R] R := Polynomial.aeval 0
    let φ : R[X] ⊗[R] R[X]ᵐᵒᵖ →ₐ[R] R[X] := Algebra.TensorProduct.productMap (AlgHom.id R R[X])
      ((Polynomial.CAlgHom.comp ev0).comp (AlgEquiv.toOpposite R R[X]).symm.toAlgHom)
    have hmul (z : R[X] ⊗[R] R[X]ᵐᵒᵖ) : ev0 (φ z) = ev0 (mulOpLinear R R[X] z) := by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [φ, ev0] | add _ _ hx hy => simp [map_add, hx, hy]
    have hX : X * φ e = 0 := by simpa [φ, ev0, map_mul] using congrArg φ (he.2 X)
    have hφe : φ e = 0 := by
      ext n; simpa [coeff_X_mul] using congrArg (fun p : R[X] ↦ p.coeff (n + 1)) hX
    have he1 : ev0 (φ e) = 1 := (hmul e).trans (by rw [he.1, map_one])
    rw [hφe, map_zero] at he1; exact zero_ne_one he1
  exact ⟨hnot, fun h ↦ hnot ((isSeparableAlgebra_iff_separabilityIdempotent R R[X]).2.2.mpr h)⟩

/-- Negative witness for `ℤ[X]` over `ℤ` with nontrivial `H¹(ℤ[X], ℤ[X])` via `derivative`. -/
theorem not_isSeparableAlgebra_int_polynomial :
    ¬ IsSeparableAlgebra ℤ (Polynomial ℤ) ∧ ¬ HasFiniteSeparabilityCasimir ℤ (Polynomial ℤ) ∧
      ¬ Subsingleton (hochschildBimoduleCohomology ℤ (Polynomial ℤ) (Polynomial ℤ) 1) := by
  refine ⟨(not_isSeparableAlgebra_polynomial ℤ).1, (not_isSeparableAlgebra_polynomial ℤ).2,
    fun h ↦ ?_⟩
  let D : TauCeti.BimoduleDerivation ℤ (Polynomial ℤ) (Polynomial ℤ) :=
    ⟨Polynomial.derivative, Polynomial.derivative_one, fun _ _ ↦ by
      rw [Polynomial.derivative_mul, smul_eq_mul, op_smul_eq_mul, add_comm]⟩
  obtain ⟨m, hm⟩ := (subsingleton_hochschildH1_iff_forall_derivation_inner ℤ ℤ[X] ℤ[X]).mp h D
  have h1 := hm (X : ℤ[X]); have hDX : D (X : ℤ[X]) = (1 : ℤ[X]) := derivative_X
  rw [hDX, smul_eq_mul, op_smul_eq_mul, mul_comm m, sub_self] at h1; exact one_ne_zero h1

end ConcreteWitnesses

end RingTheory.MotzkinKaplanskySeparable
