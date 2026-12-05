module

public import PaperLib.Algebra.NonAssoc.BinaryLie.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar Extension (Base Change) of Binary Lie Superalgebras

Extension of scalars `S ⊗[R] 𝒪` of an `R`-superalgebra `(S, 𝒮)` along a commutative `R`-algebra
`𝒪`:

1. **The base-change carrier `BaseChange R S 𝒪`**: type synonym for `S ⊗[R] 𝒪` carrying canonical
   `NonUnitalNonAssocRing`, `Module 𝒪`, `IsScalarTower 𝒪`, and `SMulCommClass 𝒪` structures with
   `of (x ⊗ₜ f) * of (y ⊗ₜ g) = of ((x * y) ⊗ₜ (f * g))`.
2. **Induced `ZMod 2`-grading `baseChangeGrading 𝒮 𝒪`**: defined via the `𝒪`-linear base-change
   projections `baseChangeProj 𝒮 𝒪 i`, with computable `DirectSum.Decomposition` and
   `tmul_mem_baseChangeGrading`.
3. **Preservation of the binary Lie superalgebra axioms (`instIsBinaryLieSuperalgebraBaseChange`)**:
   by multilinearity of multiplication and `sblExpr` and commutativity of `𝒪`, every base change of
   a binary Lie superalgebra is again a binary Lie superalgebra over `𝒪`.
4. **Universal `𝒪`-linear extension (`extendLinear`)**: any `R`-linear functional
   `f : ↥(𝒮 i) →ₗ[R] 𝒪` extends canonically to an `𝒪`-linear functional
   `extendLinear 𝒮 𝒪 i f : ↥(baseChangeGrading 𝒮 𝒪 i) →ₗ[𝒪] 𝒪` satisfying
   `extendLinear 𝒮 𝒪 i f (x ⊗ₜ c) = c * f x`, without requiring any basis or freeness assumption.

## Main declarations

- `BinaryLie.BaseChange`, `BinaryLie.BaseChange.of`, `BinaryLie.BaseChange.toTensor`,
  `BinaryLie.BaseChange.tmul`, `BinaryLie.BaseChange.tmul_mul_tmul`
- `BinaryLie.baseChangeProj`, `BinaryLie.baseChangeGrading`,
  `BinaryLie.instDecompositionBaseChangeGrading`, `BinaryLie.tmul_mem_baseChangeGrading`
- `BinaryLie.instIsBinaryLieSuperalgebraBaseChange`
- `BinaryLie.extendLinear`, `BinaryLie.extendLinear_tmul`
-/

@[expose] public section

namespace BinaryLie

open Superalgebra TensorProduct

/-! ### 1. Carrier and algebraic structure of `BaseChange R S 𝒪` -/

/-- Type synonym for the scalar extension `S ⊗[R] 𝒪` of an `R`-module (or non-associative
`R`-algebra) `S` along a commutative `R`-algebra `𝒪`, avoiding orphan `Mul` instances on
`TensorProduct`. -/
def BaseChange (R S 𝒪 : Type*) [CommRing R] [AddCommGroup S] [Module R S] [CommRing 𝒪]
    [Algebra R 𝒪] : Type _ :=
  𝒪 ⊗[R] S

namespace BaseChange

section Module
variable {R S 𝒪 : Type*} [CommRing R] [AddCommGroup S] [Module R S] [CommRing 𝒪] [Algebra R 𝒪]

/-- Wraps an element of `𝒪 ⊗[R] S` into `BaseChange R S 𝒪`. -/
def of (z : 𝒪 ⊗[R] S) : BaseChange R S 𝒪 := z

/-- Unwraps an element of `BaseChange R S 𝒪` back to `𝒪 ⊗[R] S`. -/
def toTensor (z : BaseChange R S 𝒪) : 𝒪 ⊗[R] S := z

@[simp] theorem toTensor_of (z : 𝒪 ⊗[R] S) : toTensor (of z) = z := rfl

@[simp] theorem of_toTensor (z : BaseChange R S 𝒪) : of (toTensor z) = z := rfl

/-- Pure tensor `x ⊗ₜ f` inside `BaseChange R S 𝒪` (with algebra element `x : S` and scalar
`f : 𝒪`). -/
def tmul (x : S) (f : 𝒪) : BaseChange R S 𝒪 := of (f ⊗ₜ[R] x)

theorem tmul_def (x : S) (f : 𝒪) : tmul (R := R) x f = of (f ⊗ₜ[R] x) := rfl

/-- Additive commutative group structure on `BaseChange R S 𝒪` inherited from `𝒪 ⊗[R] S`. -/
instance instAddCommGroup : AddCommGroup (BaseChange R S 𝒪) :=
  inferInstanceAs (AddCommGroup (𝒪 ⊗[R] S))

/-- `𝒪`-module structure on `BaseChange R S 𝒪` inherited from `𝒪 ⊗[R] S`. -/
instance instModuleO : Module 𝒪 (BaseChange R S 𝒪) :=
  inferInstanceAs (Module 𝒪 (𝒪 ⊗[R] S))

/-- `R`-module structure on `BaseChange R S 𝒪` inherited from `𝒪 ⊗[R] S`. -/
instance instModuleR : Module R (BaseChange R S 𝒪) :=
  inferInstanceAs (Module R (𝒪 ⊗[R] S))

/-- Scalar tower compatibility between `R` and `𝒪` on `BaseChange R S 𝒪`. -/
instance instIsScalarTowerRO : IsScalarTower R 𝒪 (BaseChange R S 𝒪) :=
  inferInstanceAs (IsScalarTower R 𝒪 (𝒪 ⊗[R] S))

@[simp] theorem of_zero : of (0 : 𝒪 ⊗[R] S) = 0 := rfl

@[simp] theorem toTensor_zero : toTensor (0 : BaseChange R S 𝒪) = 0 := rfl

@[simp] theorem of_add (a b : 𝒪 ⊗[R] S) : of (a + b) = of a + of b := rfl

@[simp] theorem toTensor_add (a b : BaseChange R S 𝒪) :
    toTensor (a + b) = toTensor a + toTensor b := rfl

@[simp] theorem of_neg (a : 𝒪 ⊗[R] S) : of (-a) = -of a := rfl

@[simp] theorem toTensor_neg (a : BaseChange R S 𝒪) : toTensor (-a) = -toTensor a := rfl

@[simp] theorem of_sub (a b : 𝒪 ⊗[R] S) : of (a - b) = of a - of b := rfl

@[simp] theorem toTensor_sub (a b : BaseChange R S 𝒪) :
    toTensor (a - b) = toTensor a - toTensor b := rfl

@[simp] theorem of_smul (c : 𝒪) (a : 𝒪 ⊗[R] S) : of (c • a) = c • of a := rfl

@[simp] theorem toTensor_smul (c : 𝒪) (a : BaseChange R S 𝒪) :
    toTensor (c • a) = c • toTensor a := rfl

@[simp, grind =] theorem zero_tmul (f : 𝒪) : tmul (R := R) (0 : S) f = 0 :=
  congrArg of (TensorProduct.tmul_zero S f)

@[simp, grind =] theorem tmul_zero (x : S) : tmul (R := R) x (0 : 𝒪) = 0 :=
  congrArg of (TensorProduct.zero_tmul 𝒪 x)

theorem add_tmul (x y : S) (f : 𝒪) :
    tmul (R := R) (x + y) f = tmul x f + tmul y f :=
  congrArg of (TensorProduct.tmul_add f x y)

theorem tmul_add (x : S) (f g : 𝒪) :
    tmul (R := R) x (f + g) = tmul x f + tmul x g :=
  congrArg of (TensorProduct.add_tmul f g x)

@[simp, grind =] theorem neg_tmul (x : S) (f : 𝒪) : tmul (R := R) (-x) f = -tmul x f :=
  congrArg of (TensorProduct.tmul_neg f x)

@[simp, grind =] theorem tmul_neg (x : S) (f : 𝒪) : tmul (R := R) x (-f) = -tmul x f :=
  congrArg of (TensorProduct.neg_tmul f x)

@[simp, grind =] theorem smul_tmul (c : 𝒪) (x : S) (f : 𝒪) :
    c • tmul (R := R) x f = tmul x (c * f) := rfl

theorem rsmul_tmul (r : R) (x : S) (f : 𝒪) :
    tmul (R := R) (r • x) f = tmul x (algebraMap R 𝒪 r * f) := by
  change of (f ⊗ₜ[R] (r • x)) = of ((algebraMap R 𝒪 r * f) ⊗ₜ[R] x)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]

/-- Induction principle for `BaseChange R S 𝒪` by pure tensors `tmul x f` and sums. -/
@[elab_as_elim] theorem induction_on {motive : BaseChange R S 𝒪 → Prop} (z : BaseChange R S 𝒪)
    (tmul : ∀ x : S, ∀ f : 𝒪, motive (tmul x f))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive z :=
  TensorProduct.inductionOn (motive := fun w ↦ motive (of w)) (toTensor z)
    (fun f x ↦ tmul x f) (fun a b ha hb ↦ add (of a) (of b) ha hb)

/-- Canonical `𝒪`-linear equivalence `BaseChange R S 𝒪 ≃ₗ[𝒪] 𝒪 ⊗[R] S`. -/
def linearEquivTensor : BaseChange R S 𝒪 ≃ₗ[𝒪] 𝒪 ⊗[R] S := LinearEquiv.refl 𝒪 (𝒪 ⊗[R] S)

@[simp] theorem linearEquivTensor_apply (z : BaseChange R S 𝒪) :
    linearEquivTensor z = toTensor z := rfl

@[simp] theorem linearEquivTensor_symm_apply (z : 𝒪 ⊗[R] S) :
    (linearEquivTensor (R := R) (S := S) (𝒪 := 𝒪)).symm z = of z := rfl

end Module

section Ring
variable {R S 𝒪 : Type*} [CommRing R] [NonUnitalNonAssocRing S] [Module R S]
variable [IsScalarTower R S S] [SMulCommClass R S S] [CommRing 𝒪] [Algebra R 𝒪]

/-- The `𝒪`-bilinear multiplication map on `𝒪 ⊗[R] S` sending
`(f ⊗ₜ x, g ⊗ₜ y)` to `(f * g) ⊗ₜ (x * y)`. -/
def mulBilin : (𝒪 ⊗[R] S) →ₗ[𝒪] (𝒪 ⊗[R] S) →ₗ[𝒪] (𝒪 ⊗[R] S) :=
  AlgebraTensorModule.lift
    { toFun := fun f ↦
        { toFun := fun x ↦
            AlgebraTensorModule.lift
              { toFun := fun g ↦
                  { toFun := fun y ↦ (f * g) ⊗ₜ[R] (x * y)
                    map_add' := fun y₁ y₂ ↦ by rw [mul_add, TensorProduct.tmul_add]
                    map_smul' := fun r y ↦ by
                      simp only [RingHom.id_apply, mul_smul_comm, TensorProduct.tmul_smul] }
                map_add' := fun g₁ g₂ ↦ LinearMap.ext fun y ↦ by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, mul_add,
                    TensorProduct.add_tmul]
                map_smul' := fun c g ↦ LinearMap.ext fun y ↦ by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                    RingHom.id_apply, smul_eq_mul, mul_left_comm f c g, TensorProduct.smul_tmul'] }
          map_add' := fun x₁ x₂ ↦ AlgebraTensorModule.ext fun g y ↦ by
            simp only [AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.add_apply, add_mul, TensorProduct.tmul_add]
          map_smul' := fun r x ↦ AlgebraTensorModule.ext fun g y ↦ by
            simp only [AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.smul_apply, RingHom.id_apply, smul_mul_assoc, TensorProduct.tmul_smul,
              TensorProduct.smul_tmul'] }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun x ↦ AlgebraTensorModule.ext fun g y ↦ by
        simp only [AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, add_mul, TensorProduct.add_tmul]
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ AlgebraTensorModule.ext fun g y ↦ by
        simp only [AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
          TensorProduct.smul_tmul'] }

/-- Non-unital non-associative ring structure on `BaseChange R S 𝒪` with multiplication
`tmul x f * tmul y g = tmul (x * y) (f * g)`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BaseChange R S 𝒪) :=
  { (inferInstance : AddCommGroup (BaseChange R S 𝒪)) with
    mul := fun a b ↦ of (mulBilin (toTensor a) (toTensor b))
    left_distrib := fun a b c ↦ map_add (mulBilin (toTensor a)) (toTensor b) (toTensor c)
    right_distrib := fun a b c ↦ by
      change of (mulBilin (toTensor a + toTensor b) (toTensor c)) = _
      rw [map_add, LinearMap.add_apply]; rfl
    zero_mul := fun a ↦ by
      change of (mulBilin 0 (toTensor a)) = 0
      rw [map_zero, LinearMap.zero_apply]; rfl
    mul_zero := fun a ↦ map_zero (mulBilin (toTensor a)) }

/-- Multiplication of pure tensors in `BaseChange R S 𝒪`. -/
@[simp, grind =] theorem tmul_mul_tmul (x y : S) (f g : 𝒪) :
    tmul (R := R) x f * tmul y g = tmul (x * y) (f * g) := rfl

/-- Left `𝒪`-scalar compatibility for multiplication on `BaseChange R S 𝒪`. -/
instance instIsScalarTowerO :
    IsScalarTower 𝒪 (BaseChange R S 𝒪) (BaseChange R S 𝒪) :=
  ⟨fun c a b ↦ by
    change of (mulBilin (c • toTensor a) (toTensor b)) = c • of (mulBilin (toTensor a) (toTensor b))
    rw [map_smul, LinearMap.smul_apply]; rfl⟩

/-- Right `𝒪`-scalar compatibility for multiplication on `BaseChange R S 𝒪`. -/
instance instSMulCommClassO :
    SMulCommClass 𝒪 (BaseChange R S 𝒪) (BaseChange R S 𝒪) :=
  ⟨fun c a b ↦ by
    change c • of (mulBilin (toTensor a) (toTensor b)) = of (mulBilin (toTensor a) (c • toTensor b))
    rw [map_smul]; rfl⟩

end Ring

end BaseChange

/-! ### 2. Base-change `ZMod 2`-grading and `DirectSum.Decomposition` -/

section Grading
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
variable (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮]
variable (𝒪 : Type*) [CommRing 𝒪] [Algebra R 𝒪]

/-- The `𝒪`-linear homogeneous projection on `BaseChange R S 𝒪` induced by
`Superalgebra.proj 𝒮 i`. -/
def baseChangeProj (i : ZMod 2) : BaseChange R S 𝒪 →ₗ[𝒪] BaseChange R S 𝒪 :=
  (proj 𝒮 i).baseChange 𝒪

theorem baseChangeProj_def (i : ZMod 2) :
    baseChangeProj 𝒮 𝒪 i = (proj 𝒮 i).baseChange 𝒪 := rfl

@[simp, grind =] theorem baseChangeProj_tmul (i : ZMod 2) (x : S) (f : 𝒪) :
    baseChangeProj 𝒮 𝒪 i (BaseChange.tmul (R := R) x f) = BaseChange.tmul (proj 𝒮 i x) f := rfl

@[simp, grind =] theorem baseChangeProj_comp_self (i : ZMod 2) (z : BaseChange R S 𝒪) :
    baseChangeProj 𝒮 𝒪 i (baseChangeProj 𝒮 𝒪 i z) = baseChangeProj 𝒮 𝒪 i z := by
  induction z using BaseChange.induction_on with
  | tmul x f => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- Distinct homogeneous projections on `BaseChange R S 𝒪` compose to zero. -/
theorem baseChangeProj_comp_of_ne {i j : ZMod 2} (hij : i ≠ j) (z : BaseChange R S 𝒪) :
    baseChangeProj 𝒮 𝒪 i (baseChangeProj 𝒮 𝒪 j z) = 0 := by
  induction z using BaseChange.induction_on with
  | tmul x f =>
    rw [baseChangeProj_tmul, baseChangeProj_tmul, proj_proj_of_ne 𝒮 hij, BaseChange.zero_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

@[simp, grind =] theorem baseChangeProj_zero_add_one (z : BaseChange R S 𝒪) :
    baseChangeProj 𝒮 𝒪 0 z + baseChangeProj 𝒮 𝒪 1 z = z := by
  induction z using BaseChange.induction_on with
  | tmul x f => rw [baseChangeProj_tmul, baseChangeProj_tmul, ← BaseChange.add_tmul,
      proj_zero_add_proj_one]
  | add a b ha hb => rw [map_add, map_add, add_add_add_comm, ha, hb]

/-- The induced `ZMod 2`-grading on `BaseChange R S 𝒪`, whose degree-`i` component is the range
of `baseChangeProj 𝒮 𝒪 i`. -/
def baseChangeGrading (i : ZMod 2) : Submodule 𝒪 (BaseChange R S 𝒪) :=
  LinearMap.range (baseChangeProj 𝒮 𝒪 i)

theorem baseChangeGrading_def (i : ZMod 2) :
    baseChangeGrading 𝒮 𝒪 i = LinearMap.range (baseChangeProj 𝒮 𝒪 i) := rfl

/-- An element `z : BaseChange R S 𝒪` lies in `baseChangeGrading 𝒮 𝒪 i` iff it is fixed by
`baseChangeProj 𝒮 𝒪 i`. -/
@[simp, grind =] theorem mem_baseChangeGrading_iff {i : ZMod 2} {z : BaseChange R S 𝒪} :
    z ∈ baseChangeGrading 𝒮 𝒪 i ↔ baseChangeProj 𝒮 𝒪 i z = z :=
  ⟨fun ⟨w, hw⟩ ↦ by rw [← hw, baseChangeProj_comp_self], fun h ↦ ⟨z, h⟩⟩

/-- For homogeneous `x ∈ 𝒮 i` and any `f : 𝒪`, `tmul x f` belongs to `baseChangeGrading 𝒮 𝒪 i`. -/
theorem tmul_mem_baseChangeGrading {i : ZMod 2} {x : S} (hx : x ∈ 𝒮 i) (f : 𝒪) :
    BaseChange.tmul (R := R) x f ∈ baseChangeGrading 𝒮 𝒪 i := by
  rw [mem_baseChangeGrading_iff, baseChangeProj_tmul, proj_of_mem_same 𝒮 hx]

/-- Every element of `baseChangeGrading 𝒮 𝒪 i` is an `𝒪`-linear combination of pure tensors
`tmul x f` with `x ∈ 𝒮 i`. -/
theorem baseChangeGrading_induction_on {i : ZMod 2}
    {motive : ∀ z : BaseChange R S 𝒪, z ∈ baseChangeGrading 𝒮 𝒪 i → Prop}
    {z : BaseChange R S 𝒪} (hz : z ∈ baseChangeGrading 𝒮 𝒪 i)
    (tmul : ∀ x (hx : x ∈ 𝒮 i) (f : 𝒪),
      motive (BaseChange.tmul x f) (tmul_mem_baseChangeGrading 𝒮 𝒪 hx f))
    (add : ∀ a b ha hb, motive a ha → motive b hb → motive (a + b) (add_mem ha hb)) :
    motive z hz := by
  have hproj : ∀ w : BaseChange R S 𝒪,
      motive (baseChangeProj 𝒮 𝒪 i w) ⟨w, rfl⟩ := fun w ↦ by
    induction w using BaseChange.induction_on with
    | tmul x f => exact tmul (proj 𝒮 i x) (proj_mem 𝒮 i x) f
    | add a b ha hb =>
      have hadd : baseChangeProj 𝒮 𝒪 i (a + b) =
          baseChangeProj 𝒮 𝒪 i a + baseChangeProj 𝒮 𝒪 i b := map_add _ _ _
      simpa only [hadd] using add _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ha hb
  have heq : baseChangeProj 𝒮 𝒪 i z = z := (mem_baseChangeGrading_iff 𝒮 𝒪).mp hz
  simpa only [heq] using hproj z

/-- Computable internal direct-sum decomposition of `BaseChange R S 𝒪` along
`baseChangeGrading 𝒮 𝒪`. -/
instance instDecompositionBaseChangeGrading :
    DirectSum.Decomposition (baseChangeGrading 𝒮 𝒪) :=
  let p (i : ZMod 2) : BaseChange R S 𝒪 →ₗ[𝒪] ↥(baseChangeGrading 𝒮 𝒪 i) :=
    (baseChangeProj 𝒮 𝒪 i).codRestrict (baseChangeGrading 𝒮 𝒪 i) fun z ↦ ⟨z, rfl⟩
  DirectSum.Decomposition.ofLinearMap (baseChangeGrading 𝒮 𝒪)
    ((DirectSum.lof 𝒪 (ZMod 2) (fun i ↦ ↥(baseChangeGrading 𝒮 𝒪 i)) 0).comp (p 0) +
      (DirectSum.lof 𝒪 (ZMod 2) (fun i ↦ ↥(baseChangeGrading 𝒮 𝒪 i)) 1).comp (p 1))
    (LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      exact baseChangeProj_zero_add_one 𝒮 𝒪 z)
    (DirectSum.linearMap_ext 𝒪 fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : baseChangeProj 𝒮 𝒪 0 (y : BaseChange R S 𝒪) = y :=
          (mem_baseChangeGrading_iff 𝒮 𝒪).mp y.2
        have h0 : p 0 (y : BaseChange R S 𝒪) = y := Subtype.ext hy
        have h1 : p 1 (y : BaseChange R S 𝒪) = 0 := Subtype.ext <| by
          change baseChangeProj 𝒮 𝒪 1 (y : BaseChange R S 𝒪) = 0
          rw [← hy]; exact baseChangeProj_comp_of_ne 𝒮 𝒪 (by decide) _
        rw [h0, h1, map_zero, add_zero]
      · have hy : baseChangeProj 𝒮 𝒪 1 (y : BaseChange R S 𝒪) = y :=
          (mem_baseChangeGrading_iff 𝒮 𝒪).mp y.2
        have h0 : p 0 (y : BaseChange R S 𝒪) = 0 := Subtype.ext <| by
          change baseChangeProj 𝒮 𝒪 0 (y : BaseChange R S 𝒪) = 0
          rw [← hy]; exact baseChangeProj_comp_of_ne 𝒮 𝒪 (by decide) _
        have h1 : p 1 (y : BaseChange R S 𝒪) = y := Subtype.ext hy
        rw [h0, h1, map_zero, zero_add])

/-- The Superalgebra projection on `baseChangeGrading 𝒮 𝒪` coincides with `baseChangeProj 𝒮 𝒪`. -/
@[simp, grind =] theorem proj_baseChangeGrading (i : ZMod 2) (z : BaseChange R S 𝒪) :
    proj (baseChangeGrading 𝒮 𝒪) i z = baseChangeProj 𝒮 𝒪 i z := by
  have hsum : baseChangeProj 𝒮 𝒪 0 z + baseChangeProj 𝒮 𝒪 1 z = z :=
    baseChangeProj_zero_add_one 𝒮 𝒪 z
  have h0 : baseChangeProj 𝒮 𝒪 0 z ∈ baseChangeGrading 𝒮 𝒪 0 := ⟨z, rfl⟩
  have h1 : baseChangeProj 𝒮 𝒪 1 z ∈ baseChangeGrading 𝒮 𝒪 1 := ⟨z, rfl⟩
  conv_lhs => rw [← hsum]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

end Grading

/-! ### 3. Extension of scalars preserves binary Lie superalgebras -/

section BinaryLieBaseChange
variable {R S : Type*} [CommRing R] [NonUnitalNonAssocRing S] [Module R S]
variable [IsScalarTower R S S] [SMulCommClass R S S]
variable (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮]
variable [IsBinaryLieSuperalgebra R 𝒮]
variable (𝒪 : Type*) [CommRing 𝒪] [Algebra R 𝒪]

/-- On pure tensors, `sblExpr` factors as `tmul (sblExpr i j k l x y z t) (f * g * h * e)` by
commutativity of `𝒪`. -/
theorem sblExpr_tmul (i j k l : ZMod 2) (x y z t : S) (f g h e : 𝒪) :
    sblExpr i j k l (BaseChange.tmul (R := R) x f) (BaseChange.tmul y g)
        (BaseChange.tmul z h) (BaseChange.tmul t e) =
      BaseChange.tmul (sblExpr i j k l x y z t) (f * g * h * e) := by
  have hu : ∀ (u : ℤˣ) (a : S) (c : 𝒪),
      u • BaseChange.tmul (R := R) a c = BaseChange.tmul (u • a) c := fun u a c ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  simp only [sblExpr_apply, BaseChange.tmul_mul_tmul]
  have hc1 : f * (g * (h * e)) = f * g * h * e := by ring
  have hc2 : g * (f * h * e) = f * g * h * e := by ring
  have hc3 : g * (f * (h * e)) = f * g * h * e := by ring
  have hc4 : g * (f * h) * e = f * g * h * e := by ring
  have hc5 : f * (g * e * h) = f * g * h * e := by ring
  have hc6 : f * g * e * h = f * g * h * e := by ring
  have hc7 : f * (g * e) * h = f * g * h * e := by ring
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  simp only [← BaseChange.add_tmul, sub_eq_add_neg, ← BaseChange.neg_tmul, hu]

/-- Extension of scalars `S ⊗[R] 𝒪` of a binary Lie superalgebra over `R` along any commutative
`R`-algebra `𝒪` is a binary Lie superalgebra over `𝒪`. -/
instance instIsBinaryLieSuperalgebraBaseChange :
    IsBinaryLieSuperalgebra 𝒪 (baseChangeGrading 𝒮 𝒪) where
  mul_mem_grading := fun {i j a b} ha hb ↦ by
    refine baseChangeGrading_induction_on (motive := fun a _ ↦
        a * b ∈ baseChangeGrading 𝒮 𝒪 (i + j)) 𝒮 𝒪 ha (fun x hx f ↦ ?_)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
    refine baseChangeGrading_induction_on (motive := fun b _ ↦
        BaseChange.tmul x f * b ∈ baseChangeGrading 𝒮 𝒪 (i + j)) 𝒮 𝒪 hb (fun y hy g ↦ ?_)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
    rw [BaseChange.tmul_mul_tmul]
    exact tmul_mem_baseChangeGrading 𝒮 𝒪 (IsBinaryLieSuperalgebra.mul_mem_grading hx hy) _
  mul_skew := fun {i j a b} ha hb ↦ by
    refine baseChangeGrading_induction_on (motive := fun a _ ↦
        a * b = -(koszulSign i j • (b * a))) 𝒮 𝒪 ha (fun x hx f ↦ ?_)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, smul_add, neg_add, h₁, h₂])
    refine baseChangeGrading_induction_on (motive := fun b _ ↦
        BaseChange.tmul x f * b = -(koszulSign i j • (b * BaseChange.tmul x f))) 𝒮 𝒪 hb
      (fun y hy g ↦ ?_)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, smul_add, neg_add, h₁, h₂])
    rw [BaseChange.tmul_mul_tmul, BaseChange.tmul_mul_tmul, mul_comm f g,
      IsBinaryLieSuperalgebra.mul_skew (R := R) (𝒮 := 𝒮) hx hy, BaseChange.neg_tmul]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]
  sbl_eq_zero := fun {i j k l a b c d} ha hb hc hd ↦ by
    refine baseChangeGrading_induction_on (motive := fun a _ ↦
        sblExpr i j k l a b c d = 0) 𝒮 𝒪 ha (fun x hx f ↦ ?_)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [sblExpr_add_1, h₁, h₂, add_zero])
    refine baseChangeGrading_induction_on (motive := fun b _ ↦
        sblExpr i j k l (BaseChange.tmul x f) b c d = 0) 𝒮 𝒪 hb (fun y hy g ↦ ?_)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [sblExpr_add_2, h₁, h₂, add_zero])
    refine baseChangeGrading_induction_on (motive := fun c _ ↦
        sblExpr i j k l (BaseChange.tmul x f) (BaseChange.tmul y g) c d = 0) 𝒮 𝒪 hc
      (fun z hz h ↦ ?_) (fun _ _ _ _ h₁ h₂ ↦ by rw [sblExpr_add_3, h₁, h₂, add_zero])
    refine baseChangeGrading_induction_on (motive := fun d _ ↦
        sblExpr i j k l (BaseChange.tmul x f) (BaseChange.tmul y g) (BaseChange.tmul z h) d = 0)
      𝒮 𝒪 hd (fun t ht e ↦ ?_) (fun _ _ _ _ h₁ h₂ ↦ by rw [sblExpr_add_4, h₁, h₂, add_zero])
    rw [sblExpr_tmul,
      IsBinaryLieSuperalgebra.sbl_eq_zero (R := R) (𝒮 := 𝒮) hx hy hz ht,
      BaseChange.zero_tmul]

end BinaryLieBaseChange

/-! ### 4. Universal `𝒪`-linear extension of functionals on homogeneous pieces -/

section ExtendLinear
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
variable (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮]
variable (𝒪 : Type*) [CommRing 𝒪] [Algebra R 𝒪]

/-- Canonical `𝒪`-linear extension of an `R`-linear functional `φ : ↥(𝒮 i) →ₗ[R] 𝒪` to the
degree-`i` submodule `baseChangeGrading 𝒮 𝒪 i` of `BaseChange R S 𝒪`, sending `tmul x c` to
`c * φ ⟨x, hx⟩` (requires no basis or freeness assumption on `S`). -/
def extendLinear (i : ZMod 2) (φ : ↥(𝒮 i) →ₗ[R] 𝒪) :
    ↥(baseChangeGrading 𝒮 𝒪 i) →ₗ[𝒪] 𝒪 :=
  let φAmbient : S →ₗ[R] 𝒪 := φ.comp ((proj 𝒮 i).codRestrict (𝒮 i) (proj_mem 𝒮 i))
  let totalMap : BaseChange R S 𝒪 →ₗ[𝒪] 𝒪 :=
    AlgebraTensorModule.lift
      { toFun := fun c ↦ c • φAmbient
        map_add' := fun c₁ c₂ ↦ by ext x; simp [add_mul]
        map_smul' := fun c d ↦ by ext x; simp [mul_assoc] }
  totalMap.comp (baseChangeGrading 𝒮 𝒪 i).subtype

/-- Evaluation of `extendLinear` on a homogeneous pure tensor `tmul x c`. -/
@[simp, grind =] theorem extendLinear_tmul (i : ZMod 2) (φ : ↥(𝒮 i) →ₗ[R] 𝒪)
    {x : S} (hx : x ∈ 𝒮 i) (c : 𝒪) :
    extendLinear 𝒮 𝒪 i φ ⟨BaseChange.tmul x c, tmul_mem_baseChangeGrading 𝒮 𝒪 hx c⟩ =
      c * φ ⟨x, hx⟩ := by
  change c • φ ⟨proj 𝒮 i x, proj_mem 𝒮 i x⟩ = c * φ ⟨x, hx⟩
  have hpx : (⟨proj 𝒮 i x, proj_mem 𝒮 i x⟩ : ↥(𝒮 i)) = ⟨x, hx⟩ :=
    Subtype.ext (proj_of_mem_same 𝒮 hx)
  rw [hpx, smul_eq_mul]

/-- Evaluation of `extendLinear` on `tmul x 1` recovers `φ ⟨x, hx⟩`. -/
theorem extendLinear_tmul_one (i : ZMod 2) (φ : ↥(𝒮 i) →ₗ[R] 𝒪)
    {x : S} (hx : x ∈ 𝒮 i) :
    extendLinear 𝒮 𝒪 i φ ⟨BaseChange.tmul x 1, tmul_mem_baseChangeGrading 𝒮 𝒪 hx 1⟩ =
      φ ⟨x, hx⟩ := by
  rw [extendLinear_tmul, one_mul]

/-- Uniqueness of `extendLinear`: two `𝒪`-linear maps out of `baseChangeGrading 𝒮 𝒪 i` agree if
they agree on pure tensors `tmul x 1` for `x ∈ 𝒮 i`. -/
theorem baseChangeGrading_linearMap_ext {M : Type*} [AddCommGroup M] [Module 𝒪 M] {i : ZMod 2}
    {f g : ↥(baseChangeGrading 𝒮 𝒪 i) →ₗ[𝒪] M}
    (h : ∀ x (hx : x ∈ 𝒮 i),
      f ⟨BaseChange.tmul x 1, tmul_mem_baseChangeGrading 𝒮 𝒪 hx 1⟩ =
        g ⟨BaseChange.tmul x 1, tmul_mem_baseChangeGrading 𝒮 𝒪 hx 1⟩) : f = g := by
  ext ⟨z, hz⟩
  refine baseChangeGrading_induction_on (motive := fun z hz ↦ f ⟨z, hz⟩ = g ⟨z, hz⟩) 𝒮 𝒪 hz
    (fun x hx c ↦ ?_) (fun a b ha hb ih₁ ih₂ ↦ ?_)
  · have hmul : (⟨BaseChange.tmul x c, tmul_mem_baseChangeGrading 𝒮 𝒪 hx c⟩ :
        ↥(baseChangeGrading 𝒮 𝒪 i)) =
        c • ⟨BaseChange.tmul x 1, tmul_mem_baseChangeGrading 𝒮 𝒪 hx 1⟩ := by
      ext; change BaseChange.tmul x c = c • BaseChange.tmul x 1
      rw [BaseChange.smul_tmul, mul_one]
    rw [hmul, map_smul, map_smul, h x hx]
  · change f (⟨a, ha⟩ + ⟨b, hb⟩) = g (⟨a, ha⟩ + ⟨b, hb⟩)
    rw [map_add, map_add, ih₁, ih₂]

end ExtendLinear

end BinaryLie
