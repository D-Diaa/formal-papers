module

public import PaperLib.Algebra.QuantumGroup.Quasitriangular.WeakRMatrix
public import Mathlib.RingTheory.Bialgebra.TensorProduct

import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Bicrossed Coproduct Bialgebras

Given `R`-bialgebras `B₁`, `B₂` over a commutative semiring `R` and a weak $R$-matrix
`r : WeakRMatrix R B₁ B₂`, we construct Chen's bicrossed coproduct `Bialgebra.BicrossedCoproduct r`,
carrying the tensor-product algebra structure of `B₁ ⊗[R] B₂` and the twisted comultiplication
`Δ̄(z) = r₂₃ * Δ(z) * r₂₃⁻¹` (with `r₂₃ = swapMidUnit r`), together with the canonical bialgebra
projections onto `B₁` and `B₂`.

## Main declarations

- `Bialgebra.BicrossedCoproduct`, `Bialgebra.BicrossedCoproduct.tensorEquiv`,
  `Bialgebra.BicrossedCoproduct.toTensorAlgEquiv`, `Bialgebra.BicrossedCoproduct.pure`,
  `Bialgebra.BicrossedCoproduct.induction_on`: carrier type and tensor-product algebra instances.
- `Bialgebra.BicrossedCoproduct.swapMidAlgHom`, `Bialgebra.BicrossedCoproduct.swapMidUnit`:
  middle-leg embedding `b₁ ⊗ₜ b₂ ↦ (1 ⊗ₜ b₂) ⊗ₜ (b₁ ⊗ₜ 1)` and unit `r₂₃`.
- `Bialgebra.BicrossedCoproduct.comulAlgHom`, `Bialgebra.BicrossedCoproduct.counitAlgHom`,
  `Bialgebra.BicrossedCoproduct.instBialgebra`, `Bialgebra.BicrossedCoproduct.comul_ofTensor_eq`,
  `Bialgebra.BicrossedCoproduct.comul_ofTensor_tmul`,
  `Bialgebra.BicrossedCoproduct.comul_ofTensor_tmul_sum`: twisted bialgebra structure and
  Sweedler-sum coproduct formula.
- `Bialgebra.BicrossedCoproduct.projLeft`, `Bialgebra.BicrossedCoproduct.projLeft_surjective`,
  `Bialgebra.BicrossedCoproduct.projRight`, `Bialgebra.BicrossedCoproduct.projRight_surjective`:
  canonical surjective `R`-bialgebra projections onto `B₁` and `B₂`.
-/

public section

open scoped TensorProduct

namespace Bialgebra

section Carrier
/-- Bicrossed coproduct of `R`-bialgebras `B₁` and `B₂` along `r : WeakRMatrix R B₁ B₂`,
carrying the tensor-product `R`-algebra structure on `B₁ ⊗[R] B₂`. -/
structure BicrossedCoproduct {R B₁ B₂ : Type*} [CommSemiring R] [Semiring B₁] [Bialgebra R B₁]
    [Semiring B₂] [Bialgebra R B₂] (r : WeakRMatrix R B₁ B₂) where
  /-- Wraps an element of `B₁ ⊗[R] B₂` into `BicrossedCoproduct r`. -/ ofTensor ::
  /-- Unwraps an element of `BicrossedCoproduct r` back into `B₁ ⊗[R] B₂`. -/ toTensor : B₁ ⊗[R] B₂

namespace BicrossedCoproduct
section Basic
variable {R B₁ B₂ : Type*} [CommSemiring R] [Semiring B₁] [Bialgebra R B₁] [Semiring B₂]
  [Bialgebra R B₂] {r : WeakRMatrix R B₁ B₂}

/-- Extensionality for `BicrossedCoproduct r` via `toTensor`. -/
@[ext] theorem ext {x y : BicrossedCoproduct r} (h : x.toTensor = y.toTensor) : x = y := by
  cases x; cases y; congr

/-- Wrapping an unwrapped element of `BicrossedCoproduct r` recovers `x`. -/
@[simp] theorem ofTensor_toTensor (x : BicrossedCoproduct r) : ofTensor x.toTensor = x := rfl

/-- Unwrapping a wrapped element of `BicrossedCoproduct r` recovers `z`. -/
@[simp] theorem toTensor_ofTensor (z : B₁ ⊗[R] B₂) :
    (ofTensor z : BicrossedCoproduct r).toTensor = z := rfl

/-- Canonical type equivalence `BicrossedCoproduct r ≃ B₁ ⊗[R] B₂`. -/
def tensorEquiv : BicrossedCoproduct r ≃ B₁ ⊗[R] B₂ :=
  ⟨toTensor, ofTensor, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `BicrossedCoproduct.tensorEquiv`. -/
@[simp, grind =] theorem tensorEquiv_apply (x : BicrossedCoproduct r) :
    tensorEquiv x = x.toTensor := by rfl

/-- Inverse evaluation of `BicrossedCoproduct.tensorEquiv`. -/
@[simp, grind =] theorem tensorEquiv_symm_apply (z : B₁ ⊗[R] B₂) :
    (tensorEquiv (r := r)).symm z = ofTensor z := by rfl

/-- Two elements of `BicrossedCoproduct r` are equal iff their unwrapped tensors coincide. -/
@[simp, grind =] theorem toTensor_inj {x y : BicrossedCoproduct r} :
    x.toTensor = y.toTensor ↔ x = y := (tensorEquiv (r := r)).injective.eq_iff

/-- Two wrapped tensors coincide iff their underlying tensors in `B₁ ⊗[R] B₂` coincide. -/
theorem ofTensor_inj {u v : B₁ ⊗[R] B₂} :
    (ofTensor u : BicrossedCoproduct r) = ofTensor v ↔ u = v :=
  (tensorEquiv (r := r)).symm.injective.eq_iff

/-- `BicrossedCoproduct r` inherits nontriviality from `B₁ ⊗[R] B₂`. -/
instance instNontrivial [Nontrivial (B₁ ⊗[R] B₂)] : Nontrivial (BicrossedCoproduct r) :=
  (tensorEquiv (r := r)).nontrivial

/-- `BicrossedCoproduct r` inherits subsingleton structure from `B₁ ⊗[R] B₂`. -/
instance instSubsingleton [Subsingleton (B₁ ⊗[R] B₂)] : Subsingleton (BicrossedCoproduct r) :=
  (tensorEquiv (r := r)).subsingleton

/-- `BicrossedCoproduct r` inherits uniqueness from `B₁ ⊗[R] B₂`. -/
instance instUnique [Unique (B₁ ⊗[R] B₂)] : Unique (BicrossedCoproduct r) :=
  (tensorEquiv (r := r)).unique

/-- `BicrossedCoproduct r` inherits decidable equality from `B₁ ⊗[R] B₂`. -/
instance instDecidableEq [DecidableEq (B₁ ⊗[R] B₂)] : DecidableEq (BicrossedCoproduct r) :=
  (tensorEquiv (r := r)).decidableEq

/-- Additive commutative monoid structure on `BicrossedCoproduct r`. -/
instance instAddCommMonoid : AddCommMonoid (BicrossedCoproduct r) where
  zero := ofTensor 0; add x y := ofTensor (x.toTensor + y.toTensor)
  nsmul n x := ofTensor (n • x.toTensor); add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_smul ℕ _); nsmul_succ n _ := ext (succ_nsmul _ n)
  add_comm _ _ := ext (add_comm _ _)

/-- Associative unital semiring structure on `BicrossedCoproduct r`. -/
instance instSemiring : Semiring (BicrossedCoproduct r) where
  __ := instAddCommMonoid
  one := ofTensor 1; mul x y := ofTensor (x.toTensor * y.toTensor)
  npow n x := ofTensor (x.toTensor ^ n); natCast n := ofTensor n
  natCast_zero := ext Nat.cast_zero; natCast_succ n := ext (Nat.cast_succ n)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _); one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _); zero_mul _ := ext (zero_mul _); mul_zero _ := ext (mul_zero _)
  left_distrib _ _ _ := ext (mul_add _ _ _); right_distrib _ _ _ := ext (add_mul _ _ _)
  npow_zero _ := ext (pow_zero _); npow_succ n _ := ext (pow_succ _ n)

/-- `BicrossedCoproduct r` inherits characteristic zero from `B₁ ⊗[R] B₂`. -/
instance instCharZero [CharZero (B₁ ⊗[R] B₂)] : CharZero (BicrossedCoproduct r) where
  cast_injective _ _ h := Nat.cast_injective (congrArg toTensor h)

/-- `R`-module structure on `BicrossedCoproduct r`. -/
instance instModule : Module R (BicrossedCoproduct r) where
  smul s x := ofTensor (s • x.toTensor); one_smul _ := ext (one_smul R _)
  mul_smul s t _ := ext (mul_smul s t _); smul_zero s := ext (smul_zero s)
  smul_add s _ _ := ext (smul_add s _ _); add_smul s t _ := ext (add_smul s t _)
  zero_smul _ := ext (zero_smul R _)

/-- `R`-algebra structure on `BicrossedCoproduct r` induced by `B₁ ⊗[R] B₂`. -/
instance instAlgebra : Algebra R (BicrossedCoproduct r) where
  algebraMap :=
    { toFun s := ofTensor (algebraMap R (B₁ ⊗[R] B₂) s)
      map_one' := ext (map_one _), map_mul' _ _ := ext (map_mul _ _ _)
      map_zero' := ext (map_zero _), map_add' _ _ := ext (map_add _ _ _) }
  commutes' s _ := ext (Algebra.commutes s _); smul_def' s _ := ext (Algebra.smul_def s _)

/-- Unwrapping `0 : BicrossedCoproduct r` yields `0 : B₁ ⊗[R] B₂`. -/
@[simp, grind =] theorem toTensor_zero : (0 : BicrossedCoproduct r).toTensor = 0 := by rfl

/-- Unwrapping `1 : BicrossedCoproduct r` yields `1 : B₁ ⊗[R] B₂`. -/
@[simp, grind =] theorem toTensor_one : (1 : BicrossedCoproduct r).toTensor = 1 := by rfl

/-- Unwrapping commutes with addition in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem toTensor_add (x y : BicrossedCoproduct r) :
    (x + y).toTensor = x.toTensor + y.toTensor := by rfl

/-- Unwrapping commutes with multiplication in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem toTensor_mul (x y : BicrossedCoproduct r) :
    (x * y).toTensor = x.toTensor * y.toTensor := by rfl

/-- Unwrapping commutes with scalar multiplication in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem toTensor_smul (s : R) (x : BicrossedCoproduct r) :
    (s • x).toTensor = s • x.toTensor := by rfl

/-- Wrapping `0 : B₁ ⊗[R] B₂` yields `0 : BicrossedCoproduct r`. -/
@[simp, grind =] theorem ofTensor_zero : (ofTensor 0 : BicrossedCoproduct r) = 0 := by rfl

/-- Wrapping `1 : B₁ ⊗[R] B₂` yields `1 : BicrossedCoproduct r`. -/
@[simp, grind =] theorem ofTensor_one : (ofTensor 1 : BicrossedCoproduct r) = 1 := by rfl

/-- Wrapping commutes with addition in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem ofTensor_add (u v : B₁ ⊗[R] B₂) :
    (ofTensor (u + v) : BicrossedCoproduct r) = ofTensor u + ofTensor v := by rfl

/-- Wrapping commutes with multiplication in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem ofTensor_mul (u v : B₁ ⊗[R] B₂) :
    (ofTensor (u * v) : BicrossedCoproduct r) = ofTensor u * ofTensor v := by rfl

/-- Wrapping commutes with scalar multiplication in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem ofTensor_smul (s : R) (u : B₁ ⊗[R] B₂) :
    (ofTensor (s • u) : BicrossedCoproduct r) = s • ofTensor u := by rfl

/-- Canonical `R`-algebra isomorphism `BicrossedCoproduct r ≃ₐ[R] B₁ ⊗[R] B₂`. -/
def toTensorAlgEquiv : BicrossedCoproduct r ≃ₐ[R] B₁ ⊗[R] B₂ where
  toFun := toTensor; invFun := ofTensor; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl

/-- Forward evaluation of `BicrossedCoproduct.toTensorAlgEquiv`. -/
@[simp, grind =] theorem toTensorAlgEquiv_apply (x : BicrossedCoproduct r) :
    toTensorAlgEquiv x = x.toTensor := by rfl

/-- Inverse evaluation of `BicrossedCoproduct.toTensorAlgEquiv`. -/
@[simp, grind =] theorem toTensorAlgEquiv_symm_apply (z : B₁ ⊗[R] B₂) :
    (toTensorAlgEquiv (r := r)).symm z = ofTensor z := by rfl

/-- Unwrapping commutes with finite sums in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem toTensor_sum {ι : Type*} (s : Finset ι) (f : ι → BicrossedCoproduct r) :
    (∑ i ∈ s, f i).toTensor = ∑ i ∈ s, (f i).toTensor := map_sum (toTensorAlgEquiv (r := r)) f s

/-- Pure tensor wrapper `pure b₁ b₂ = ofTensor (b₁ ⊗ₜ[R] b₂)` in `BicrossedCoproduct r`. -/
def pure (b₁ : B₁) (b₂ : B₂) : BicrossedCoproduct r := ofTensor (b₁ ⊗ₜ[R] b₂)

/-- Equational definition of `BicrossedCoproduct.pure`. -/
theorem pure_def (b₁ : B₁) (b₂ : B₂) :
    (pure b₁ b₂ : BicrossedCoproduct r) = ofTensor (b₁ ⊗ₜ[R] b₂) := by rfl

/-- Unwrapping `BicrossedCoproduct.pure b₁ b₂` yields `b₁ ⊗ₜ[R] b₂`. -/
@[simp, grind =] theorem toTensor_pure (b₁ : B₁) (b₂ : B₂) :
    (pure b₁ b₂ : BicrossedCoproduct r).toTensor = b₁ ⊗ₜ[R] b₂ := by rfl

/-- Induction principle on `BicrossedCoproduct r` via pure tensors and addition. -/
@[elab_as_elim]
theorem induction_on {motive : BicrossedCoproduct r → Prop} (x : BicrossedCoproduct r)
    (tmul : ∀ b₁ b₂, motive (ofTensor (b₁ ⊗ₜ[R] b₂)))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨z⟩
  induction z using _root_.TensorProduct.inductionOn with
  | tmul b₁ b₂ => exact tmul b₁ b₂
  | add u v hu hv => exact add (ofTensor u) (ofTensor v) hu hv
end Basic

section Ring
variable {R B₁ B₂ : Type*} [CommRing R] [Ring B₁] [Bialgebra R B₁] [Ring B₂] [Bialgebra R B₂]
  {r : WeakRMatrix R B₁ B₂}
/-- Unital ring structure on `BicrossedCoproduct r` over `CommRing R` and rings `B₁, B₂`. -/
instance instRing : Ring (BicrossedCoproduct r) where
  __ := instSemiring
  neg x := ofTensor (-x.toTensor); sub x y := ofTensor (x.toTensor - y.toTensor)
  zsmul z x := ofTensor (z • x.toTensor); intCast z := ofTensor z
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' n _ := ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := ext (neg_add_cancel _); intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)

/-- Unwrapping commutes with negation in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem toTensor_neg (x : BicrossedCoproduct r) :
    (-x).toTensor = -x.toTensor := by rfl

/-- Unwrapping commutes with subtraction in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem toTensor_sub (x y : BicrossedCoproduct r) :
    (x - y).toTensor = x.toTensor - y.toTensor := by rfl

/-- Wrapping commutes with negation in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem ofTensor_neg (u : B₁ ⊗[R] B₂) :
    (ofTensor (-u) : BicrossedCoproduct r) = -ofTensor u := by rfl

/-- Wrapping commutes with subtraction in `BicrossedCoproduct r`. -/
@[simp, grind =] theorem ofTensor_sub (u v : B₁ ⊗[R] B₂) :
    (ofTensor (u - v) : BicrossedCoproduct r) = ofTensor u - ofTensor v := by rfl
end Ring
end BicrossedCoproduct
end Carrier

namespace BicrossedCoproduct

open Algebra.TensorProduct
open PaperLib.Algebra.TensorProduct

section Helpers
private abbrev T4 (R B₁ B₂ : Type*) [CommSemiring R] [Semiring B₁] [Algebra R B₁] [Semiring B₂]
    [Algebra R B₂] := (B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂)

private abbrev T6 (R B₁ B₂ : Type*) [CommSemiring R] [Semiring B₁] [Algebra R B₁] [Semiring B₂]
    [Algebra R B₂] := (B₁ ⊗[R] B₂) ⊗[R] T4 R B₁ B₂

variable {R B₁ B₂ : Type*} [CommSemiring R] [Semiring B₁] [Bialgebra R B₁] [Semiring B₂]
  [Bialgebra R B₂]

private lemma eq_comp_tmul {A B C D : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]
    {f : C →ₐ[R] D} {g : A ⊗[R] B →ₐ[R] C} {h : A ⊗[R] B →ₐ[R] D}
    (ht : ∀ a b, f (g (a ⊗ₜ[R] b)) = h (a ⊗ₜ[R] b)) (w : A ⊗[R] B) : f (g w) = h w :=
  AlgHom.congr_fun (Algebra.TensorProduct.ext' ht : f.comp g = h) w

private def leg3 {A : Type*} [Semiring A] [Algebra R A] (i : Fin 3) :
    A →ₐ[R] A ⊗[R] (A ⊗[R] A) := match i with
  | 0 => includeFirst R A A | 1 => includeSecond R A A | 2 => includeThird R A A

private lemma comm_leg3 {A : Type*} [Semiring A] [Algebra R A] {i j : Fin 3} (h : i ≠ j)
    (a b : A) : Commute (leg3 (R := R) i a) (leg3 j b) := by
  fin_cases i <;> fin_cases j <;>
    [ exact absurd rfl h; exact commute_includeFirst_includeSecond _ _
    ; exact commute_includeFirst_includeThird _ _
    ; exact (commute_includeFirst_includeSecond _ _).symm; exact absurd rfl h
    ; exact commute_includeSecond_includeThird _ _
    ; exact (commute_includeFirst_includeThird _ _).symm
    ; exact (commute_includeSecond_includeThird _ _).symm; exact absurd rfl h ]

private def jE (i : Fin 3) : B₁ →ₐ[R] T6 R B₁ B₂ := (leg3 (R := R) i).comp includeLeft

private def jO (i : Fin 3) : B₂ →ₐ[R] T6 R B₁ B₂ := (leg3 (R := R) i).comp includeRight

private lemma cmLR (a : B₁) (b : B₂) :
    Commute ((includeLeft : B₁ →ₐ[R] B₁ ⊗[R] B₂) a) (includeRight b) := by
  simp [Commute, SemiconjBy, tmul_mul_tmul]

private lemma cmEE {i j : Fin 3} (h : i ≠ j) (a b : B₁) :
    Commute (jE (R := R) (B₁ := B₁) (B₂ := B₂) i a) (jE j b) := comm_leg3 h _ _

private lemma cmOO {i j : Fin 3} (h : i ≠ j) (a b : B₂) :
    Commute (jO (R := R) (B₁ := B₁) (B₂ := B₂) i a) (jO j b) := comm_leg3 h _ _

private lemma cmEO (i j : Fin 3) (a : B₁) (b : B₂) :
    Commute (jE (R := R) (B₁ := B₁) (B₂ := B₂) i a) (jO j b) := by
  rcases eq_or_ne i j with rfl | h
  · exact (cmLR a b).map (leg3 (R := R) i)
  · exact comm_leg3 h _ _

private lemma cmOE (i j : Fin 3) (a : B₂) (b : B₁) :
    Commute (jO (R := R) (B₁ := B₁) (B₂ := B₂) i a) (jE j b) := (cmEO j i b a).symm

private noncomputable def kEO (i j : Fin 3) : B₁ ⊗[R] B₂ →ₐ[R] T6 R B₁ B₂ :=
  Algebra.TensorProduct.lift (jE i) (jO j) (cmEO i j)

private lemma comm_lift {A₁ B₁' A₂ B₂' : Type*} [Semiring A₁] [Algebra R A₁]
    [Semiring B₁'] [Algebra R B₁'] [Semiring A₂] [Algebra R A₂] [Semiring B₂'] [Algebra R B₂']
    {f₁ : A₁ →ₐ[R] T6 R B₁ B₂} {g₁ : B₁' →ₐ[R] T6 R B₁ B₂} (h₁ : ∀ a b, Commute (f₁ a) (g₁ b))
    {f₂ : A₂ →ₐ[R] T6 R B₁ B₂} {g₂ : B₂' →ₐ[R] T6 R B₁ B₂} (h₂ : ∀ a b, Commute (f₂ a) (g₂ b))
    (h11 : ∀ a c, Commute (f₁ a) (f₂ c)) (h12 : ∀ a d, Commute (f₁ a) (g₂ d))
    (h21 : ∀ b c, Commute (g₁ b) (f₂ c)) (h22 : ∀ b d, Commute (g₁ b) (g₂ d))
    (u : A₁ ⊗[R] B₁') (v : A₂ ⊗[R] B₂') :
    Algebra.TensorProduct.lift f₁ g₁ h₁ u * Algebra.TensorProduct.lift f₂ g₂ h₂ v =
      Algebra.TensorProduct.lift f₂ g₂ h₂ v * Algebra.TensorProduct.lift f₁ g₁ h₁ u := by
  refine Commute.eq ?_
  induction u using _root_.TensorProduct.inductionOn with
  | tmul a b => induction v using _root_.TensorProduct.inductionOn with
    | tmul c d =>
      simp only [Algebra.TensorProduct.lift_tmul]
      exact ((h11 a c).mul_right (h12 a d)).mul_left ((h21 b c).mul_right (h22 b d))
    | add _ _ hv₁ hv₂ => rw [map_add]; exact hv₁.add_right hv₂
  | add _ _ hu₁ hu₂ => rw [map_add]; exact hu₁.add_left hu₂

private lemma comm_kEO_kEO {i₁ j₁ i₂ j₂ : Fin 3} (hi : i₁ ≠ i₂ := by decide)
    (hj : j₁ ≠ j₂ := by decide) (u v : B₁ ⊗[R] B₂) :
    kEO (R := R) (B₁ := B₁) (B₂ := B₂) i₁ j₁ u * kEO i₂ j₂ v = kEO i₂ j₂ v * kEO i₁ j₁ u :=
  comm_lift (cmEO i₁ j₁) (cmEO i₂ j₂) (cmEE hi) (cmEO i₁ j₂) (cmOE j₁ i₂) (cmOO hj) u v

private noncomputable def LEEO (i₀ i₁ j₀ : Fin 3) (h : i₀ ≠ i₁ := by decide) :
    B₁ ⊗[R] (B₁ ⊗[R] B₂) →ₐ[R] T6 R B₁ B₂ :=
  liftThree (jE i₀) (jE i₁) (jO j₀) (cmEE h) (cmEO i₀ j₀) (cmEO i₁ j₀)

private noncomputable def LEOO (i₀ j₀ j₁ : Fin 3) (h : j₀ ≠ j₁ := by decide) :
    B₁ ⊗[R] (B₂ ⊗[R] B₂) →ₐ[R] T6 R B₁ B₂ :=
  liftThree (jE i₀) (jO j₀) (jO j₁) (cmEO i₀ j₀) (cmEO i₀ j₁) (cmOO h)

private lemma LEEO_13 {i₀ i₁ j₀ : Fin 3} {h : i₀ ≠ i₁} (w : B₁ ⊗[R] B₂) :
    LEEO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ i₁ j₀ h (include13 B₁ w) = kEO i₀ j₀ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEEO, kEO]) w

private lemma LEEO_23 {i₀ i₁ j₀ : Fin 3} {h : i₀ ≠ i₁} (w : B₁ ⊗[R] B₂) :
    LEEO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ i₁ j₀ h (include23 B₁ w) = kEO i₁ j₀ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEEO, kEO]) w

private lemma LEOO_12 {i₀ j₀ j₁ : Fin 3} {h : j₀ ≠ j₁} (w : B₁ ⊗[R] B₂) :
    LEOO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ j₀ j₁ h (include12 B₂ w) = kEO i₀ j₀ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEOO, kEO]) w

private lemma LEOO_13 {i₀ j₀ j₁ : Fin 3} {h : j₀ ≠ j₁} (w : B₁ ⊗[R] B₂) :
    LEOO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ j₀ j₁ h (include13 B₂ w) = kEO i₀ j₁ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEOO, kEO]) w

private def conjAlgHom {A : Type*} [Semiring A] [Algebra R A] (u : Aˣ) : A →ₐ[R] A where
  toFun x := u.val * x * (u⁻¹).val
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_add' _ _ := by simp [mul_add, add_mul]
  commutes' _ := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

private lemma conjAlgHom_apply {A : Type*} [Semiring A] [Algebra R A] (u : Aˣ) (x : A) :
    conjAlgHom (R := R) u x = u.val * x * (u⁻¹).val := rfl

private lemma sum_perm_4 {α β γ δ M : Type*} [AddCommMonoid M] (s₁ : Finset α) (s₂ : Finset β)
    (s₃ : Finset γ) (s₄ : Finset δ) (f : α → β → γ → δ → M) :
    ∑ d ∈ s₄, ∑ c ∈ s₃, ∑ b ∈ s₂, ∑ a ∈ s₁, f a b c d =
      ∑ a ∈ s₁, ∑ d ∈ s₄, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c d := by
  trans ∑ d ∈ s₄, ∑ a ∈ s₁, ∑ c ∈ s₃, ∑ b ∈ s₂, f a b c d
  · exact Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
end Helpers

section Bialgebra
variable {R B₁ B₂ : Type*} [CommSemiring R] [Semiring B₁] [Bialgebra R B₁] [Semiring B₂]
  [Bialgebra R B₂]

/-- Algebra homomorphism `B₁ ⊗[R] B₂ →ₐ[R] (B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂)` swapping the two
factors into the middle slots: `b₁ ⊗ₜ b₂ ↦ (1 ⊗ₜ b₂) ⊗ₜ (b₁ ⊗ₜ 1)`. -/
def swapMidAlgHom : B₁ ⊗[R] B₂ →ₐ[R] (B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂) :=
  Algebra.TensorProduct.lift (includeRight.comp includeLeft) (includeLeft.comp includeRight)
    fun x y ↦ show Commute ((includeRight.comp includeLeft) x)
        ((includeLeft.comp includeRight) y) from
      (Commute.one_left ((1 : B₁) ⊗ₜ[R] y)).tmul (Commute.one_right (x ⊗ₜ[R] (1 : B₂)))

/-- Equational definition of `BicrossedCoproduct.swapMidAlgHom`. -/
theorem swapMidAlgHom_def :
    swapMidAlgHom (R := R) (B₁ := B₁) (B₂ := B₂) =
      Algebra.TensorProduct.lift (includeRight.comp includeLeft) (includeLeft.comp includeRight)
        fun x y ↦ show Commute ((includeRight.comp includeLeft) x)
            ((includeLeft.comp includeRight) y) from
          (Commute.one_left ((1 : B₁) ⊗ₜ[R] y)).tmul (Commute.one_right (x ⊗ₜ[R] (1 : B₂))) := by
  rfl

/-- Evaluation of `swapMidAlgHom` on a pure tensor `b₁ ⊗ₜ[R] b₂`. -/
@[simp, grind =] theorem swapMidAlgHom_tmul (b₁ : B₁) (b₂ : B₂) :
    swapMidAlgHom (R := R) (b₁ ⊗ₜ[R] b₂) = (1 ⊗ₜ[R] b₂) ⊗ₜ[R] (b₁ ⊗ₜ[R] 1) := by
  rw [swapMidAlgHom_def, Algebra.TensorProduct.lift_tmul]; simp [tmul_mul_tmul]

/-- Invertible middle-swapped weak $R$-matrix `swapMidAlgHom r.rUnit` in
`((B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂))ˣ`. -/
def swapMidUnit (r : WeakRMatrix R B₁ B₂) : ((B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂))ˣ :=
  Units.map (swapMidAlgHom (R := R) (B₁ := B₁) (B₂ := B₂)).toMonoidHom r.rUnit

/-- Equational definition of `BicrossedCoproduct.swapMidUnit`. -/
theorem swapMidUnit_def (r : WeakRMatrix R B₁ B₂) :
    swapMidUnit r = Units.map (swapMidAlgHom (R := R) (B₁ := B₁) (B₂ := B₂)).toMonoidHom
      r.rUnit := by rfl

/-- Coercion of `swapMidUnit r` to `(B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂)` is `swapMidAlgHom r.rElem`. -/
@[simp, grind =] theorem coe_swapMidUnit (r : WeakRMatrix R B₁ B₂) :
    (swapMidUnit r : (B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂)) = swapMidAlgHom r.rElem := by
  rw [swapMidUnit_def, r.rElem_def]; rfl

/-- Coercion of `(swapMidUnit r)⁻¹` is `swapMidAlgHom r.invElem`. -/
@[simp, grind =] theorem coe_inv_swapMidUnit (r : WeakRMatrix R B₁ B₂) :
    (((swapMidUnit r)⁻¹ : ((B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂))ˣ) :
        (B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂)) = swapMidAlgHom r.invElem := by
  rw [swapMidUnit_def, r.invElem_def]; rfl

private noncomputable def l02 : B₁ ⊗[R] B₁ →ₐ[R] T4 R B₁ B₂ :=
  Algebra.TensorProduct.map includeLeft includeLeft

private noncomputable def l13 : B₂ ⊗[R] B₂ →ₐ[R] T4 R B₁ B₂ :=
  Algebra.TensorProduct.map includeRight includeRight

private lemma comul_tmul_one (b₁ : B₁) :
    Coalgebra.comul (R := R) (b₁ ⊗ₜ[R] (1 : B₂)) = l02 (Coalgebra.comul b₁) := by
  rw [Bialgebra.TensorProduct.comul_eq_algHom_toLinearMap]
  change (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom
      (Bialgebra.comulAlgHom R B₁ b₁ ⊗ₜ[R] Bialgebra.comulAlgHom R B₂ 1) = _
  rw [map_one]
  exact eq_comp_tmul (f := (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom)
    (g := includeLeft) (fun _ _ ↦ rfl) _

private lemma comul_one_tmul (b₂ : B₂) :
    Coalgebra.comul (R := R) ((1 : B₁) ⊗ₜ[R] b₂) = l13 (Coalgebra.comul b₂) := by
  rw [Bialgebra.TensorProduct.comul_eq_algHom_toLinearMap]
  change (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom
      (Bialgebra.comulAlgHom R B₁ 1 ⊗ₜ[R] Bialgebra.comulAlgHom R B₂ b₂) = _
  rw [map_one]
  exact eq_comp_tmul (f := (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom)
    (g := includeRight) (fun _ _ ↦ rfl) _

private lemma projectLeft_eq_rid {A C : Type*} [Semiring A] [Bialgebra R A] [Semiring C]
    [Bialgebra R C] (z : A ⊗[R] C) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) z =
      _root_.TensorProduct.rid R A (Coalgebra.counit.lTensor A z) :=
  _root_.TensorProduct.inductionOn z (fun _ _ ↦ by simp)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma projectRight_eq_lid {A C : Type*} [Semiring A] [Bialgebra R A] [Semiring C]
    [Bialgebra R C] (z : A ⊗[R] C) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) z =
      _root_.TensorProduct.lid R C (Coalgebra.counit.rTensor C z) :=
  _root_.TensorProduct.inductionOn z (fun _ _ ↦ by simp)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma projectLeft_rElem (r : WeakRMatrix R B₁ B₂) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) r.rElem = 1 :=
  (projectLeft_eq_rid r.rElem).trans r.rid_lTensor_counit_rElem

private lemma projectRight_rElem (r : WeakRMatrix R B₁ B₂) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) r.rElem = 1 :=
  (projectRight_eq_lid r.rElem).trans r.lid_rTensor_counit_rElem

private lemma projectLeft_invElem (r : WeakRMatrix R B₁ B₂) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) r.invElem = 1 :=
  (projectLeft_eq_rid r.invElem).trans r.rid_lTensor_counit_invElem

private lemma projectRight_invElem (r : WeakRMatrix R B₁ B₂) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) r.invElem = 1 :=
  (projectRight_eq_lid r.invElem).trans r.lid_rTensor_counit_invElem

private noncomputable def comulBase (r : WeakRMatrix R B₁ B₂) : B₁ ⊗[R] B₂ →ₐ[R] T4 R B₁ B₂ :=
  (conjAlgHom (swapMidUnit r)).comp (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂))

private lemma comulBase_rTensor_counit (r : WeakRMatrix R B₁ B₂) :
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (B₁ ⊗[R] B₂)) (AlgHom.id R _)).comp
        (comulBase r) = (Algebra.TensorProduct.lid R (B₁ ⊗[R] B₂)).symm.toAlgHom := by
  let pL := (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  let Λ := Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (B₁ ⊗[R] B₂))
    (AlgHom.id R (B₁ ⊗[R] B₂))
  have hs : Λ.comp (swapMidAlgHom (R := R) (B₁ := B₁) (B₂ := B₂)) =
      ((Algebra.TensorProduct.lid R (B₁ ⊗[R] B₂)).symm.toAlgHom.comp includeLeft).comp pL :=
    Algebra.TensorProduct.ext' fun a b ↦ by
      suffices Coalgebra.counit (R := R) b ⊗ₜ[R] (a ⊗ₜ[R] (1 : B₂)) =
          Coalgebra.counit (R := R) b • (1 : R) ⊗ₜ[R] (a ⊗ₜ[R] (1 : B₂)) by
        simpa [Λ, Bialgebra.TensorProduct.counit_eq_algHom_toLinearMap, Bialgebra.counit_one, pL]
      rw [show (Coalgebra.counit (R := R) b : R) ⊗ₜ[R] (a ⊗ₜ[R] (1 : B₂)) =
          (Coalgebra.counit (R := R) b • (1 : R)) ⊗ₜ[R] (a ⊗ₜ[R] (1 : B₂)) by simp,
        _root_.TensorProduct.smul_tmul']
  have hz {z : B₁ ⊗[R] B₂} (h : TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) z = 1) :
      Λ (swapMidAlgHom z) = 1 := by
    rw [← AlgHom.comp_apply, hs, AlgHom.comp_apply]; simp [pL, h, ← one_def]
  refine Algebra.TensorProduct.ext' fun a b ↦ ?_
  change Λ (conjAlgHom (R := R) (swapMidUnit r) (Coalgebra.comul (R := R) (a ⊗ₜ[R] b))) = _
  rw [conjAlgHom_apply, map_mul, map_mul, coe_swapMidUnit, coe_inv_swapMidUnit,
    hz (projectLeft_rElem r), hz (projectLeft_invElem r), one_mul, mul_one,
    ← AlgHom.coe_toLinearMap, (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      Λ.toLinearMap = Coalgebra.counit.rTensor (B₁ ⊗[R] B₂)),
    Coalgebra.rTensor_counit_comul]; rfl

private lemma comulBase_lTensor_counit (r : WeakRMatrix R B₁ B₂) :
    (Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.counitAlgHom R (B₁ ⊗[R] B₂))).comp
        (comulBase r) = (Algebra.TensorProduct.rid R R (B₁ ⊗[R] B₂)).symm.toAlgHom := by
  let pR := (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  let Ρ := Algebra.TensorProduct.map (AlgHom.id R (B₁ ⊗[R] B₂))
    (Bialgebra.counitAlgHom R (B₁ ⊗[R] B₂))
  have hs : Ρ.comp (swapMidAlgHom (R := R) (B₁ := B₁) (B₂ := B₂)) =
      ((Algebra.TensorProduct.rid R R (B₁ ⊗[R] B₂)).symm.toAlgHom.comp includeRight).comp pR :=
    Algebra.TensorProduct.ext' fun a b ↦ by
      suffices ((1 : B₁) ⊗ₜ[R] b) ⊗ₜ[R] Coalgebra.counit (R := R) a =
          Coalgebra.counit (R := R) a • ((1 : B₁) ⊗ₜ[R] b) ⊗ₜ[R] (1 : R) by
        simpa [Ρ, Bialgebra.TensorProduct.counit_eq_algHom_toLinearMap, Bialgebra.counit_one, pR]
      rw [show ((1 : B₁) ⊗ₜ[R] b) ⊗ₜ[R] (Coalgebra.counit (R := R) a : R) =
          ((1 : B₁) ⊗ₜ[R] b) ⊗ₜ[R] (Coalgebra.counit (R := R) a • (1 : R)) by simp,
        _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul,
        _root_.TensorProduct.smul_tmul']
  have hz {z : B₁ ⊗[R] B₂} (h : TauCeti.Bialgebra.TensorProduct.projectRight (R := R) z = 1) :
      Ρ (swapMidAlgHom z) = 1 := by
    rw [← AlgHom.comp_apply, hs, AlgHom.comp_apply]; simp [pR, h, ← one_def]
  refine Algebra.TensorProduct.ext' fun a b ↦ ?_
  change Ρ (conjAlgHom (R := R) (swapMidUnit r) (Coalgebra.comul (R := R) (a ⊗ₜ[R] b))) = _
  rw [conjAlgHom_apply, map_mul, map_mul, coe_swapMidUnit, coe_inv_swapMidUnit,
    hz (projectRight_rElem r), hz (projectRight_invElem r), one_mul, mul_one,
    ← AlgHom.coe_toLinearMap, (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      Ρ.toLinearMap = Coalgebra.counit.lTensor (B₁ ⊗[R] B₂)),
    Coalgebra.lTensor_counit_comul]; rfl

private lemma assoc_map_conj_id {A : Type*} [Semiring A] [Algebra R A] (u : (A ⊗[R] A)ˣ)
    (w : (A ⊗[R] A) ⊗[R] A) :
    Algebra.TensorProduct.assoc R R R A A A
        (Algebra.TensorProduct.map (conjAlgHom (R := R) u) (AlgHom.id R A) w) =
      include12 A u.val * Algebra.TensorProduct.assoc R R R A A A w * include12 A (u⁻¹).val := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul x y =>
    have ha (v : A ⊗[R] A) : Algebra.TensorProduct.assoc R R R A A A (v ⊗ₜ[R] y) =
        include12 A v * includeThird R A A y := by
      rw [← mul_one v, ← one_mul y, ← tmul_mul_tmul, map_mul, mul_one, one_mul]; rfl
    change Algebra.TensorProduct.assoc R R R A A A ((u.val * x * (u⁻¹).val) ⊗ₜ[R] y) = _
    rw [ha, ha, map_mul, map_mul, mul_assoc, mul_assoc, (commute_include12_includeThird _ _).eq]
    simp only [mul_assoc]
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]

private lemma map_id_conj {A : Type*} [Semiring A] [Algebra R A] (u : (A ⊗[R] A)ˣ)
    (w : A ⊗[R] (A ⊗[R] A)) :
    Algebra.TensorProduct.map (AlgHom.id R A) (conjAlgHom (R := R) u) w =
      include23 A u.val * w * include23 A (u⁻¹).val := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a z =>
    change a ⊗ₜ[R] (u.val * z * (u⁻¹).val) = (1 ⊗ₜ[R] u.val) * (a ⊗ₜ[R] z) * (1 ⊗ₜ[R] (u⁻¹).val)
    simp [tmul_mul_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]

private lemma assoc_map_comul_swapMid :
    (Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂)) (AlgHom.id R _)).comp
          swapMidAlgHom) =
      (LEOO (R := R) (B₁ := B₁) (B₂ := B₂) 2 0 1).comp
        (Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) := by
  have hl : ((Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)
        (B₁ ⊗[R] B₂)).toAlgHom.comp (Algebra.TensorProduct.map l13 includeLeft)).comp
      (Algebra.TensorProduct.comm R B₁ (B₂ ⊗[R] B₂)).toAlgHom =
      LEOO (R := R) (B₁ := B₁) (B₂ := B₂) 2 0 1 := by
    refine ext_three ?_ ?_ ?_
    · rw [LEOO, liftThree_comp_includeFirst]; ext _
      simp [l13, jE, leg3, includeFirst_apply, includeThird_apply, includeLeft_apply, one_def]
    · rw [LEOO, liftThree_comp_includeSecond]; ext _
      simp [l13, jO, leg3, includeSecond_apply, includeFirst_apply, includeRight_apply, one_def]
    · rw [LEOO, liftThree_comp_includeThird]; ext _
      simp [l13, jO, leg3, includeThird_apply, includeSecond_apply, includeRight_apply, one_def]
  refine Algebra.TensorProduct.ext' fun b₁ b₂ ↦ ?_
  simp only [AlgHom.comp_apply, swapMidAlgHom_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Bialgebra.comulAlgHom_apply, comul_one_tmul, ← hl,
    AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.comm_tmul]; rfl

private lemma map_id_comul_swapMid :
    (Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂))).comp
        (swapMidAlgHom (R := R) (B₁ := B₁) (B₂ := B₂)) =
      (LEEO (R := R) (B₁ := B₁) (B₂ := B₂) 1 2 0).comp
        ((Algebra.TensorProduct.assoc R R R B₁ B₁ B₂).toAlgHom.comp
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂))) := by
  have hl : ((Algebra.TensorProduct.map (includeRight (R := R) (A := B₁) (B := B₂))
        (l02 (R := R) (B₁ := B₁) (B₂ := B₂))).comp
      (Algebra.TensorProduct.comm R (B₁ ⊗[R] B₁) B₂).toAlgHom).comp
      (Algebra.TensorProduct.assoc R R R B₁ B₁ B₂).symm.toAlgHom =
      LEEO (R := R) (B₁ := B₁) (B₂ := B₂) 1 2 0 := by
    refine ext_three ?_ ?_ ?_
    · rw [LEEO, liftThree_comp_includeFirst]; ext _
      simp [l02, jE, leg3, includeFirst_apply, includeSecond_apply, includeLeft_apply, one_def]
    · rw [LEEO, liftThree_comp_includeSecond]; ext _
      simp [l02, jE, leg3, includeSecond_apply, includeThird_apply, includeLeft_apply, one_def]
    · rw [LEEO, liftThree_comp_includeThird]; ext _
      simp [l02, jO, leg3, includeThird_apply, includeFirst_apply, includeRight_apply, one_def]
  refine Algebra.TensorProduct.ext' fun b₁ b₂ ↦ ?_
  simp only [AlgHom.comp_apply, swapMidAlgHom_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Bialgebra.comulAlgHom_apply, comul_tmul_one, ← hl, AlgEquiv.toAlgHom_apply,
    AlgEquiv.symm_apply_apply, Algebra.TensorProduct.comm_tmul, includeRight_apply]

private lemma comulBase_coassoc_unit (r : WeakRMatrix R B₁ B₂) :
    include12 (B₁ ⊗[R] B₂) (swapMidUnit r : T4 R B₁ B₂) * Algebra.TensorProduct.assoc R R R _ _ _
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R _) (AlgHom.id R _)
          (swapMidUnit r : T4 R B₁ B₂)) =
      include23 (B₁ ⊗[R] B₂) (swapMidUnit r : T4 R B₁ B₂) *
        Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.comulAlgHom R _)
          (swapMidUnit r : T4 R B₁ B₂) := by
  have h12 : include12 (B₁ ⊗[R] B₂) (swapMidAlgHom r.rElem) = kEO 1 0 r.rElem := by
    induction r.rElem using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      rw [swapMidAlgHom_tmul, include12_tmul, kEO, Algebra.TensorProduct.lift_tmul]
      dsimp only [jE, jO, leg3]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, includeLeft_apply, includeRight_apply,
        includeSecond_apply, includeFirst_apply]
      symm; simp only [one_def, tmul_mul_tmul, one_mul, mul_one]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h23 : include23 (B₁ ⊗[R] B₂) (swapMidAlgHom r.rElem) = kEO 2 1 r.rElem := by
    induction r.rElem using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      rw [swapMidAlgHom_tmul, include23_tmul, kEO, Algebra.TensorProduct.lift_tmul]
      dsimp only [jE, jO, leg3]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, includeLeft_apply, includeRight_apply,
        includeThird_apply, includeSecond_apply]
      symm; simp only [one_def, tmul_mul_tmul, one_mul, mul_one]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hlhs : Algebra.TensorProduct.assoc R R R _ _ _ (Algebra.TensorProduct.map
      (Bialgebra.comulAlgHom R _) (AlgHom.id R _) (swapMidAlgHom r.rElem)) =
      kEO 2 1 r.rElem * kEO 2 0 r.rElem := by
    simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, r.comul_right_rElem, map_mul,
      LEOO_13, LEOO_12] using
      AlgHom.congr_fun (assoc_map_comul_swapMid (R := R) (B₁ := B₁) (B₂ := B₂)) r.rElem
  have hrhs : Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.comulAlgHom R _)
      (swapMidAlgHom r.rElem) = kEO 1 0 r.rElem * kEO 2 0 r.rElem := by
    have h := AlgHom.congr_fun (map_id_comul_swapMid (R := R) (B₁ := B₁) (B₂ := B₂)) r.rElem
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, r.comul_left_rElem, map_mul,
      LEEO_13, LEEO_23] at h
    exact h
  rw [coe_swapMidUnit, h12, h23, hlhs, hrhs, ← mul_assoc (kEO 1 0 r.rElem),
    comm_kEO_kEO (by decide) (by decide) r.rElem r.rElem, mul_assoc]

private lemma comulBase_coassoc (r : WeakRMatrix R B₁ B₂) :
    (Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulBase r) (AlgHom.id R _)).comp (comulBase r)) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (comulBase r)).comp (comulBase r) := by
  let Δ₀ := Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂); let u := swapMidUnit r
  let α := Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)
  let φL := α.toAlgHom.comp (Algebra.TensorProduct.map Δ₀ (AlgHom.id R (B₁ ⊗[R] B₂)))
  let φR := Algebra.TensorProduct.map (AlgHom.id R (B₁ ⊗[R] B₂)) Δ₀
  have hu : Units.map (include12 (B₁ ⊗[R] B₂) (R := R) (A := B₁ ⊗[R] B₂)).toMonoidHom u *
      Units.map φL.toMonoidHom u =
      Units.map (include23 (B₁ ⊗[R] B₂) (R := R) (B := B₁ ⊗[R] B₂)).toMonoidHom u *
        Units.map φR.toMonoidHom u := Units.ext (comulBase_coassoc_unit r)
  have hinv := congrArg (fun x : (T6 R B₁ B₂)ˣ ↦ (x⁻¹).val) hu
  have hu' := congrArg Units.val hu
  simp only [mul_inv_rev, Units.val_mul, ← map_inv, Units.coe_map, AlgHom.toRingHom_eq_coe,
    RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom, AlgHom.coe_toMonoidHom] at hu' hinv
  refine Algebra.TensorProduct.ext' fun a b ↦ ?_
  change α (Algebra.TensorProduct.map (comulBase r) (AlgHom.id R _) (u.val * Δ₀ (a ⊗ₜ[R] b) *
      (u⁻¹).val)) = Algebra.TensorProduct.map (AlgHom.id R _) (comulBase r) (u.val *
      Δ₀ (a ⊗ₜ[R] b) * (u⁻¹).val)
  rw [show Algebra.TensorProduct.map (comulBase r) (AlgHom.id R _) =
        (Algebra.TensorProduct.map (conjAlgHom (R := R) u) (AlgHom.id R _)).comp
          (Algebra.TensorProduct.map Δ₀ (AlgHom.id R _)) from
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl,
    show Algebra.TensorProduct.map (AlgHom.id R _) (comulBase r) =
        (Algebra.TensorProduct.map (AlgHom.id R _) (conjAlgHom (R := R) u)).comp φR from
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl,
    AlgHom.comp_apply, AlgHom.comp_apply, assoc_map_conj_id, map_id_conj]
  change (include12 (B₁ ⊗[R] B₂)) u.val * φL (u.val * Δ₀ (a ⊗ₜ[R] b) * (u⁻¹).val) *
      (include12 (B₁ ⊗[R] B₂)) (u⁻¹).val = (include23 (B₁ ⊗[R] B₂)) u.val *
      φR (u.val * Δ₀ (a ⊗ₜ[R] b) * (u⁻¹).val) * (include23 (B₁ ⊗[R] B₂)) (u⁻¹).val
  simp only [map_mul, ← mul_assoc]
  rw [hu', show φL (Δ₀ (a ⊗ₜ[R] b)) = φR (Δ₀ (a ⊗ₜ[R] b)) from
    Coalgebra.coassoc_apply (R := R) (a ⊗ₜ[R] b)]
  simp only [mul_assoc, hinv]

/-- Twisted comultiplication `R`-algebra homomorphism on `BicrossedCoproduct r`. -/
noncomputable def comulAlgHom {r : WeakRMatrix R B₁ B₂} :
    BicrossedCoproduct r →ₐ[R] BicrossedCoproduct r ⊗[R] BicrossedCoproduct r :=
  ((Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
    (toTensorAlgEquiv (r := r)).symm.toAlgHom).comp (comulBase r)).comp
    (toTensorAlgEquiv (r := r)).toAlgHom

/-- Counit `R`-algebra homomorphism on `BicrossedCoproduct r`, inherited from `B₁ ⊗[R] B₂`. -/
noncomputable def counitAlgHom {r : WeakRMatrix R B₁ B₂} : BicrossedCoproduct r →ₐ[R] R :=
  (Bialgebra.counitAlgHom R (B₁ ⊗[R] B₂)).comp (toTensorAlgEquiv (r := r)).toAlgHom

private lemma map_toTensor_symm_cancel (r : WeakRMatrix R B₁ B₂) (w : T4 R B₁ B₂) :
    Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).toAlgHom
      (toTensorAlgEquiv (r := r)).toAlgHom (Algebra.TensorProduct.map
        (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (toTensorAlgEquiv (r := r)).symm.toAlgHom w) = w :=
  _root_.TensorProduct.inductionOn w (fun _ _ ↦ rfl)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma map_comulAlgHom_left (r : WeakRMatrix R B₁ B₂)
    (Δ : BicrossedCoproduct r →ₐ[R] BicrossedCoproduct r ⊗[R] BicrossedCoproduct r)
    (hΔ : Δ = ((Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
      (toTensorAlgEquiv (r := r)).symm.toAlgHom).comp (comulBase r)).comp
      (toTensorAlgEquiv (r := r)).toAlgHom) :
    ((Algebra.TensorProduct.assoc R R R (BicrossedCoproduct r) (BicrossedCoproduct r)
        (BicrossedCoproduct r)).toAlgHom.comp
        (Algebra.TensorProduct.map Δ (AlgHom.id R _))).comp
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom) =
      (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom)).comp
        ((Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)).toAlgHom.comp
          (Algebra.TensorProduct.map (comulBase r) (AlgHom.id R _))) := by
  subst hΔ; refine Algebra.TensorProduct.ext' fun a b ↦ ?_
  have hw (w : T4 R B₁ B₂) : Algebra.TensorProduct.assoc R R R _ _ _ (Algebra.TensorProduct.map
      (toTensorAlgEquiv (r := r)).symm.toAlgHom (toTensorAlgEquiv (r := r)).symm.toAlgHom w ⊗ₜ[R]
      (toTensorAlgEquiv (r := r)).symm b) =
      Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom)
        (Algebra.TensorProduct.assoc R R R _ _ _ (w ⊗ₜ[R] b)) := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ hu hv => simp only [_root_.TensorProduct.add_tmul, map_add, hu, hv]
  exact hw (comulBase r a)

/-- Canonical `R`-bialgebra structure on the bicrossed coproduct `BicrossedCoproduct r`. -/
noncomputable instance instBialgebra {r : WeakRMatrix R B₁ B₂} :
    Bialgebra R (BicrossedCoproduct r) :=
  Bialgebra.ofAlgHom (comulAlgHom (r := r)) (counitAlgHom (r := r))
    (AlgHom.ext fun x ↦ by
      let e := toTensorAlgEquiv (r := r)
      let e2 := Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
      let e3 := Algebra.TensorProduct.map e.symm.toAlgHom e2
      have hc : comulAlgHom (r := r) = (e2.comp (comulBase r)).comp e.toAlgHom := by
        rw [comulAlgHom]
      have hL := AlgHom.congr_fun (map_comulAlgHom_left r comulAlgHom hc) (comulBase r (e x))
      have hR : (Algebra.TensorProduct.map (AlgHom.id R (BicrossedCoproduct r))
          (comulAlgHom (r := r))).comp e2 =
          e3.comp (Algebra.TensorProduct.map (AlgHom.id R _) (comulBase r)) :=
        Algebra.TensorProduct.ext' fun _ _ ↦ by
          change _ = e3 (_ ⊗ₜ[R] comulBase r _); rw [hc]; rfl
      change _ = (Algebra.TensorProduct.map (AlgHom.id R _) (comulAlgHom (r := r)))
        (comulAlgHom x)
      have hx : comulAlgHom (r := r) x = e2 (comulBase r (e x)) := by rw [hc]; rfl
      rw [hx]
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hL ⊢
      exact hL.trans ((congrArg e3 (AlgHom.congr_fun (comulBase_coassoc r) (e x))).trans
        (AlgHom.congr_fun hR (comulBase r (e x))).symm))
    (AlgHom.ext fun x ↦ by
      let e := toTensorAlgEquiv (r := r)
      let e2 := Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
      have hL := AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        (Algebra.TensorProduct.map (counitAlgHom (r := r)) (AlgHom.id R _)).comp e2 =
          (Algebra.TensorProduct.map (AlgHom.id R R) e.symm.toAlgHom).comp
            (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R _) (AlgHom.id R _)))
        (comulBase r (e x))
      have hx : comulAlgHom (r := r) x = e2 (comulBase r (e x)) := by rw [comulAlgHom]; rfl
      change ((Algebra.TensorProduct.map (counitAlgHom (r := r)) (AlgHom.id R _))
        (comulAlgHom x)) = _
      rw [hx]
      have hL' : (Algebra.TensorProduct.map (counitAlgHom (r := r)) (AlgHom.id R _))
          (e2 (comulBase r (e x))) =
          (Algebra.TensorProduct.map (AlgHom.id R R) e.symm.toAlgHom)
            ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom R _) (AlgHom.id R _))
              (comulBase r (e x))) := hL
      rw [hL']
      change (Algebra.TensorProduct.map (AlgHom.id R R) e.symm.toAlgHom)
        (((Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (B₁ ⊗[R] B₂))
          (AlgHom.id R (B₁ ⊗[R] B₂))).comp (comulBase r)) (e x)) = _
      rw [comulBase_rTensor_counit r]; rfl)
    (AlgHom.ext fun x ↦ by
      let e := toTensorAlgEquiv (r := r)
      let e2 := Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
      have hL := AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        (Algebra.TensorProduct.map (AlgHom.id R _) (counitAlgHom (r := r))).comp e2 =
          (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id R R)).comp
            (Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.counitAlgHom R _)))
        (comulBase r (e x))
      have hx : comulAlgHom (r := r) x = e2 (comulBase r (e x)) := by rw [comulAlgHom]; rfl
      change ((Algebra.TensorProduct.map (AlgHom.id R _) (counitAlgHom (r := r)))
        (comulAlgHom x)) = _
      rw [hx]
      have hL' : (Algebra.TensorProduct.map (AlgHom.id R _) (counitAlgHom (r := r)))
          (e2 (comulBase r (e x))) =
          (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id R R))
            ((Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.counitAlgHom R _))
              (comulBase r (e x))) := hL
      rw [hL']
      change (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id R R))
        (((Algebra.TensorProduct.map (AlgHom.id R (B₁ ⊗[R] B₂))
          (Bialgebra.counitAlgHom R (B₁ ⊗[R] B₂))).comp (comulBase r)) (e x)) = _
      rw [comulBase_lTensor_counit r]; rfl)

/-- Conjugation formula for the comultiplication of `ofTensor z` in `BicrossedCoproduct r`. -/
theorem comul_ofTensor_eq {r : WeakRMatrix R B₁ B₂} (z : B₁ ⊗[R] B₂) :
    Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).toAlgHom
        (toTensorAlgEquiv (r := r)).toAlgHom
        (Coalgebra.comul (ofTensor z : BicrossedCoproduct r)) =
      (swapMidUnit r : (B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂)) * Coalgebra.comul z *
        (((swapMidUnit r)⁻¹ : ((B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂))ˣ) :
          (B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂)) := by
  change Algebra.TensorProduct.map _ _ (comulAlgHom (ofTensor z)) = _
  rw [comulAlgHom]; exact map_toTensor_symm_cancel r (comulBase r z)

/-- Evaluation of the counit on `ofTensor z : BicrossedCoproduct r`. -/
@[simp, grind =] theorem counit_ofTensor {r : WeakRMatrix R B₁ B₂} (z : B₁ ⊗[R] B₂) :
    Coalgebra.counit (R := R) (ofTensor z : BicrossedCoproduct r) = Coalgebra.counit z := by
  change counitAlgHom (ofTensor z) = _; rw [counitAlgHom]; rfl

/-- Evaluation of the counit on a pure tensor `pure b₁ b₂ : BicrossedCoproduct r`. -/
@[simp, grind =] theorem counit_pure {r : WeakRMatrix R B₁ B₂} (b₁ : B₁) (b₂ : B₂) :
    Coalgebra.counit (R := R) (pure b₁ b₂ : BicrossedCoproduct r) =
      Coalgebra.counit b₁ * Coalgebra.counit b₂ := by
  simp [pure_def, Bialgebra.TensorProduct.counit_eq_algHom_toLinearMap, mul_comm]

/-- Comultiplication of a pure tensor `ofTensor (b₁ ⊗ₜ[R] b₂)` in `BicrossedCoproduct r`. -/
theorem comul_ofTensor_tmul {r : WeakRMatrix R B₁ B₂} (b₁ : B₁) (b₂ : B₂) :
    Coalgebra.comul (ofTensor (b₁ ⊗ₜ[R] b₂) : BicrossedCoproduct r) =
      Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (toTensorAlgEquiv (r := r)).symm.toAlgHom (swapMidAlgHom r.rElem *
          tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂
            (Coalgebra.comul b₁ ⊗ₜ[R] Coalgebra.comul b₂) *
          swapMidAlgHom r.invElem) := by
  let e := toTensorAlgEquiv (r := r)
  have h := congrArg (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom)
    (comul_ofTensor_eq (r := r) (b₁ ⊗ₜ[R] b₂))
  rw [← AlgHom.comp_apply, (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
      (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).comp
        (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) = AlgHom.id R _),
    AlgHom.id_apply] at h
  rw [h, coe_swapMidUnit, coe_inv_swapMidUnit, Bialgebra.TensorProduct.comul_eq_algHom_toLinearMap]
  rfl

private lemma map_toTensor_symm_tmul {r : WeakRMatrix R B₁ B₂} (u v : B₁ ⊗[R] B₂) :
    Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
      (toTensorAlgEquiv (r := r)).symm.toAlgHom (u ⊗ₜ[R] v) = ofTensor u ⊗ₜ[R] ofTensor v := rfl

/-- Explicit finite-sum formula for `Coalgebra.comul (ofTensor (b₁ ⊗ₜ[R] b₂))`. -/
theorem comul_ofTensor_tmul_sum {r : WeakRMatrix R B₁ B₂} {ι₁ ι₂ κ₁ κ₂ : Type*}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂} {u₁ : Finset κ₁} {u₂ : Finset κ₂}
    {x₁ : ι₁ → B₁} {y₁ : ι₁ → B₂} {x₂ : ι₂ → B₁} {y₂ : ι₂ → B₂}
    {a₁ a₂ : κ₁ → B₁} {c₁ c₂ : κ₂ → B₂}
    (hr : r.rElem = ∑ i ∈ s₁, x₁ i ⊗ₜ[R] y₁ i) (hinv : r.invElem = ∑ j ∈ s₂, x₂ j ⊗ₜ[R] y₂ j)
    {b₁ : B₁} {b₂ : B₂} (hb₁ : Coalgebra.comul (R := R) b₁ = ∑ p ∈ u₁, a₁ p ⊗ₜ[R] a₂ p)
    (hb₂ : Coalgebra.comul (R := R) b₂ = ∑ q ∈ u₂, c₁ q ⊗ₜ[R] c₂ q) :
    Coalgebra.comul (ofTensor (b₁ ⊗ₜ[R] b₂) : BicrossedCoproduct r) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ p ∈ u₁, ∑ q ∈ u₂,
        (ofTensor (a₁ p ⊗ₜ[R] (y₁ i * c₁ q * y₂ j)) : BicrossedCoproduct r) ⊗ₜ[R]
          ofTensor ((x₁ i * a₂ p * x₂ j) ⊗ₜ[R] c₂ q) := by
  rw [comul_ofTensor_tmul, hr, hinv, hb₁, hb₂]
  simp only [map_sum, swapMidAlgHom_tmul, _root_.TensorProduct.sum_tmul,
    _root_.TensorProduct.tmul_sum, tensorTensorTensorComm_tmul, Finset.sum_mul, Finset.mul_sum,
    tmul_mul_tmul, one_mul, mul_one, map_toTensor_symm_tmul]
  exact sum_perm_4 (M := BicrossedCoproduct r ⊗[R] BicrossedCoproduct r) s₁ u₁ u₂ s₂
    fun i p q j ↦ (ofTensor (a₁ p ⊗ₜ[R] (y₁ i * c₁ q * y₂ j)) : BicrossedCoproduct r) ⊗ₜ[R]
      ofTensor ((x₁ i * a₂ p * x₂ j) ⊗ₜ[R] c₂ q)

private noncomputable def mkProjBialgHom {C : Type*} [Semiring C] [Bialgebra R C]
    (r : WeakRMatrix R B₁ B₂) (p : B₁ ⊗[R] B₂ →ₐc[R] C)
    (hr : Algebra.TensorProduct.map p.toAlgHom p.toAlgHom (swapMidAlgHom r.rElem) = 1)
    (hi : Algebra.TensorProduct.map p.toAlgHom p.toAlgHom (swapMidAlgHom r.invElem) = 1) :
    BicrossedCoproduct r →ₐc[R] C :=
  let e := toTensorAlgEquiv (r := r)
  let f : BicrossedCoproduct r →ₐ[R] C := p.toAlgHom.comp e.toAlgHom
  { toLinearMap := f.toLinearMap, map_one' := f.map_one, map_mul' := f.map_mul
    counit_comp := by ext x; exact LinearMap.congr_fun p.counit_comp x.toTensor
    map_comp_comul := by
      ext x
      have hcom := comul_ofTensor_eq (r := r) x.toTensor; rw [ofTensor_toTensor] at hcom
      change (_root_.TensorProduct.map (p.toAlgHom.toLinearMap ∘ₗ e.toAlgHom.toLinearMap)
          (p.toAlgHom.toLinearMap ∘ₗ e.toAlgHom.toLinearMap)) (Coalgebra.comul x) = _
      rw [_root_.TensorProduct.map_comp, LinearMap.comp_apply]
      change Algebra.TensorProduct.map p.toAlgHom p.toAlgHom
          (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul x)) = _
      rw [hcom, coe_swapMidUnit, coe_inv_swapMidUnit, map_mul, map_mul, hr, hi, one_mul, mul_one]
      exact LinearMap.congr_fun p.map_comp_comul x.toTensor }

private lemma pL2_swapMid_eq (z : B₁ ⊗[R] B₂)
    (hz : TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) z = 1) :
    Algebra.TensorProduct.map
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (swapMidAlgHom z) = 1 := by
  let pL := (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  rw [eq_comp_tmul (h := (includeRight : B₁ →ₐ[R] B₁ ⊗[R] B₁).comp pL)
    (fun _ _ ↦ by simp [pL, _root_.TensorProduct.smul_tmul']), AlgHom.comp_apply]
  simp [pL, hz, one_def]

private lemma pR2_swapMid_eq (z : B₁ ⊗[R] B₂)
    (hz : TauCeti.Bialgebra.TensorProduct.projectRight (R := R) z = 1) :
    Algebra.TensorProduct.map
        (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (swapMidAlgHom z) = 1 := by
  let pR := (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  rw [eq_comp_tmul (h := (includeLeft : B₂ →ₐ[R] B₂ ⊗[R] B₂).comp pR)
    (fun _ _ ↦ by simp [pR, _root_.TensorProduct.smul_tmul']), AlgHom.comp_apply]
  simp [pR, hz, one_def]

/-- Left bialgebra projection `BicrossedCoproduct r →ₐc[R] B₁` sending
`ofTensor (b₁ ⊗ₜ b₂) ↦ ε₂(b₂) • b₁`. -/
noncomputable def projLeft {r : WeakRMatrix R B₁ B₂} : BicrossedCoproduct r →ₐc[R] B₁ :=
  mkProjBialgHom r TauCeti.Bialgebra.TensorProduct.projectLeft
    (pL2_swapMid_eq r.rElem (projectLeft_rElem r))
    (pL2_swapMid_eq r.invElem (projectLeft_invElem r))

/-- Evaluation of `projLeft` on `ofTensor (b₁ ⊗ₜ[R] b₂)`. -/
@[simp, grind =] theorem projLeft_ofTensor {r : WeakRMatrix R B₁ B₂} (b₁ : B₁) (b₂ : B₂) :
    projLeft (ofTensor (b₁ ⊗ₜ[R] b₂) : BicrossedCoproduct r) =
      Coalgebra.counit (R := R) b₂ • b₁ := by
  change TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (b₁ ⊗ₜ[R] b₂) = _; simp

/-- Evaluation of `projLeft` on `pure b₁ b₂`. -/
@[simp, grind =] theorem projLeft_pure {r : WeakRMatrix R B₁ B₂} (b₁ : B₁) (b₂ : B₂) :
    projLeft (pure b₁ b₂ : BicrossedCoproduct r) = Coalgebra.counit (R := R) b₂ • b₁ :=
  projLeft_ofTensor b₁ b₂

/-- `projLeft : BicrossedCoproduct r →ₐc[R] B₁` is surjective. -/
theorem projLeft_surjective (r : WeakRMatrix R B₁ B₂) :
    Function.Surjective (projLeft (r := r)) := fun b₁ ↦ ⟨ofTensor (b₁ ⊗ₜ[R] 1), by simp⟩

/-- Right bialgebra projection `BicrossedCoproduct r →ₐc[R] B₂` sending
`ofTensor (b₁ ⊗ₜ b₂) ↦ ε₁(b₁) • b₂`. -/
noncomputable def projRight {r : WeakRMatrix R B₁ B₂} : BicrossedCoproduct r →ₐc[R] B₂ :=
  mkProjBialgHom r TauCeti.Bialgebra.TensorProduct.projectRight
    (pR2_swapMid_eq r.rElem (projectRight_rElem r))
    (pR2_swapMid_eq r.invElem (projectRight_invElem r))

/-- Evaluation of `projRight` on `ofTensor (b₁ ⊗ₜ[R] b₂)`. -/
@[simp, grind =] theorem projRight_ofTensor {r : WeakRMatrix R B₁ B₂} (b₁ : B₁) (b₂ : B₂) :
    projRight (ofTensor (b₁ ⊗ₜ[R] b₂) : BicrossedCoproduct r) =
      Coalgebra.counit (R := R) b₁ • b₂ := by
  change TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (b₁ ⊗ₜ[R] b₂) = _; simp

/-- Evaluation of `projRight` on `pure b₁ b₂`. -/
@[simp, grind =] theorem projRight_pure {r : WeakRMatrix R B₁ B₂} (b₁ : B₁) (b₂ : B₂) :
    projRight (pure b₁ b₂ : BicrossedCoproduct r) = Coalgebra.counit (R := R) b₁ • b₂ :=
  projRight_ofTensor b₁ b₂

/-- `projRight : BicrossedCoproduct r →ₐc[R] B₂` is surjective. -/
theorem projRight_surjective (r : WeakRMatrix R B₁ B₂) :
    Function.Surjective (projRight (r := r)) := fun b₂ ↦ ⟨ofTensor (1 ⊗ₜ[R] b₂), by simp⟩
end Bialgebra

end BicrossedCoproduct

end Bialgebra
