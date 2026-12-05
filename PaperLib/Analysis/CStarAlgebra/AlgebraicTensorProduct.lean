/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Algebraic tensor $\ast$-algebra of unital $C^*$-algebras

Given two unital complex $C^*$-algebras `A : Type u` and `B : Type v`, this module constructs the
algebraic tensor $\ast$-algebra `CStarAlgebra.AlgTensorProduct A B : Type (max u v)` over `ℂ`,
together with its elementary tensors `tmul`, canonical commuting unital $\ast$-homomorphism
inclusions `inl` and `inr`, induction principle `induction_on`, and universal property `lift` for
pairs of commuting unital $\ast$-algebra homomorphisms.

All constructions and proofs use only standard Lean axioms.

## Main declarations

* `CStarAlgebra.AlgTensorProduct`: algebraic tensor $\ast$-algebra of two unital $C^*$-algebras.
* `CStarAlgebra.AlgTensorProduct.tmul`: elementary tensor `a ⊗ b` in `AlgTensorProduct A B`.
* `CStarAlgebra.AlgTensorProduct.inl`, `CStarAlgebra.AlgTensorProduct.inr`: canonical left and
  right unital $\ast$-algebra inclusions with commuting ranges.
* `CStarAlgebra.AlgTensorProduct.lift`: universal property for pairs of commuting unital
  $\ast$-homomorphisms into any complex unital $\ast$-algebra `C : Type*`.
* `CStarAlgebra.AlgTensorProduct.hom_ext`, `CStarAlgebra.AlgTensorProduct.lift_unique`:
  extensionality and uniqueness for unital $\ast$-homomorphisms out of `AlgTensorProduct A B`.
-/

public section

open scoped TensorProduct

namespace CStarAlgebra

universe u v

/-- Wrapper around the complex algebraic tensor product `A ⊗[ℂ] B` of two unital $C^*$-algebras,
carrying its canonical unital complex $\ast$-algebra structure. -/
@[ext]
structure AlgTensorProduct (A : Type u) (B : Type v) [CStarAlgebra A] [CStarAlgebra B] where
  /-- The underlying algebraic tensor in `A ⊗[ℂ] B`. -/
  toTensor : A ⊗[ℂ] B

namespace AlgTensorProduct

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]

noncomputable instance instZero : Zero (AlgTensorProduct A B) := ⟨⟨0⟩⟩

noncomputable instance instOne : One (AlgTensorProduct A B) := ⟨⟨1⟩⟩

noncomputable instance instAdd : Add (AlgTensorProduct A B) :=
  ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩

noncomputable instance instNeg : Neg (AlgTensorProduct A B) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩

noncomputable instance instSub : Sub (AlgTensorProduct A B) :=
  ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩

noncomputable instance instMul : Mul (AlgTensorProduct A B) :=
  ⟨fun x y ↦ ⟨x.toTensor * y.toTensor⟩⟩

noncomputable instance instSMulNat : SMul ℕ (AlgTensorProduct A B) :=
  ⟨fun n x ↦ ⟨n • x.toTensor⟩⟩

noncomputable instance instSMulInt : SMul ℤ (AlgTensorProduct A B) :=
  ⟨fun n x ↦ ⟨n • x.toTensor⟩⟩

noncomputable instance instPowNat : Pow (AlgTensorProduct A B) ℕ :=
  ⟨fun x n ↦ ⟨x.toTensor ^ n⟩⟩

noncomputable instance instNatCast : NatCast (AlgTensorProduct A B) := ⟨fun n ↦ ⟨n⟩⟩

noncomputable instance instIntCast : IntCast (AlgTensorProduct A B) := ⟨fun n ↦ ⟨n⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (AlgTensorProduct A B) :=
  ⟨fun c x ↦ ⟨c • x.toTensor⟩⟩

noncomputable instance instStar : Star (AlgTensorProduct A B) := ⟨fun x ↦ ⟨star x.toTensor⟩⟩

/-- Projection `toTensor` maps `0` to `0`. -/
@[simp] theorem toTensor_zero : (0 : AlgTensorProduct A B).toTensor = 0 := by rfl

/-- Projection `toTensor` maps `1` to `1`. -/
@[simp] theorem toTensor_one : (1 : AlgTensorProduct A B).toTensor = 1 := by rfl

/-- Projection `toTensor` preserves addition. -/
@[simp] theorem toTensor_add (x y : AlgTensorProduct A B) :
    (x + y).toTensor = x.toTensor + y.toTensor := by rfl

/-- Projection `toTensor` preserves negation. -/
@[simp] theorem toTensor_neg (x : AlgTensorProduct A B) :
    (-x).toTensor = -x.toTensor := by rfl

/-- Projection `toTensor` preserves subtraction. -/
@[simp] theorem toTensor_sub (x y : AlgTensorProduct A B) :
    (x - y).toTensor = x.toTensor - y.toTensor := by rfl

/-- Projection `toTensor` preserves multiplication. -/
@[simp] theorem toTensor_mul (x y : AlgTensorProduct A B) :
    (x * y).toTensor = x.toTensor * y.toTensor := by rfl

/-- Projection `toTensor` preserves complex scalar multiplication. -/
@[simp] theorem toTensor_smul (c : ℂ) (x : AlgTensorProduct A B) :
    (c • x).toTensor = c • x.toTensor := by rfl

/-- Projection `toTensor` preserves the involution `star`. -/
@[simp] theorem toTensor_star (x : AlgTensorProduct A B) :
    (star x).toTensor = star x.toTensor := by rfl

noncomputable instance instRing : Ring (AlgTensorProduct A B) :=
  Function.Injective.ring AlgTensorProduct.toTensor
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg AlgTensorProduct.mk h)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance instAlgebra : Algebra ℂ (AlgTensorProduct A B) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ (A ⊗[ℂ] B) c⟩
      map_one' := by ext; exact map_one _
      map_mul' := fun c d ↦ by ext; exact map_mul _ c d
      map_zero' := by ext; exact map_zero _
      map_add' := fun c d ↦ by ext; exact map_add _ c d }
  commutes' c x := by ext; exact Algebra.commutes c x.toTensor
  smul_def' c x := by ext; exact Algebra.smul_def c x.toTensor

/-- Projection `toTensor` commutes with `algebraMap ℂ`. -/
@[simp] theorem toTensor_algebraMap (c : ℂ) :
    (algebraMap ℂ (AlgTensorProduct A B) c).toTensor = algebraMap ℂ (A ⊗[ℂ] B) c := by rfl

noncomputable instance instStarRing : StarRing (AlgTensorProduct A B) where
  star_involutive x := by ext; exact star_star _
  star_mul x y := by ext; exact star_mul _ _
  star_add x y := by ext; exact star_add _ _

noncomputable instance instStarModule : StarModule ℂ (AlgTensorProduct A B) where
  star_smul c x := by ext; exact star_smul c x.toTensor

/-- Elementary tensor `a ⊗ b` in `AlgTensorProduct A B`. -/
noncomputable def tmul (a : A) (b : B) : AlgTensorProduct A B := ⟨a ⊗ₜ[ℂ] b⟩

/-- Definitional characterization of `AlgTensorProduct.tmul`. -/
theorem tmul_def (a : A) (b : B) : tmul a b = ⟨a ⊗ₜ[ℂ] b⟩ := by rfl

/-- Underlying tensor of `tmul a b`. -/
@[simp] theorem toTensor_tmul (a : A) (b : B) : (tmul a b).toTensor = a ⊗ₜ[ℂ] b := by rfl

/-- Multiplication of elementary tensors in `AlgTensorProduct A B`. -/
@[simp] theorem tmul_mul_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    tmul a₁ b₁ * tmul a₂ b₂ = tmul (a₁ * a₂) (b₁ * b₂) := by
  ext; exact Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂

/-- Involution of an elementary tensor in `AlgTensorProduct A B`. -/
@[simp] theorem star_tmul (a : A) (b : B) :
    star (tmul a b) = tmul (star a) (star b) := by
  ext; exact TensorProduct.star_tmul a b

/-- The elementary tensor `1 ⊗ 1` equals `1`. -/
@[simp] theorem tmul_one_one : tmul (1 : A) (1 : B) = 1 := by
  ext; exact (Algebra.TensorProduct.one_def (R := ℂ) (A := A) (B := B)).symm

/-- Elementary tensor with `0` on the right is `0`. -/
@[simp] theorem tmul_zero (a : A) : tmul a (0 : B) = 0 := by
  ext; simp

/-- Elementary tensor with `0` on the left is `0`. -/
@[simp] theorem zero_tmul (b : B) : tmul (0 : A) b = 0 := by
  ext; simp

/-- Additivity of `tmul` in the second argument. -/
theorem tmul_add (a : A) (b₁ b₂ : B) :
    tmul a (b₁ + b₂) = tmul a b₁ + tmul a b₂ := by
  ext; exact TensorProduct.tmul_add a b₁ b₂

/-- Additivity of `tmul` in the first argument. -/
theorem add_tmul (a₁ a₂ : A) (b : B) :
    tmul (a₁ + a₂) b = tmul a₁ b + tmul a₂ b := by
  ext; exact TensorProduct.add_tmul a₁ a₂ b

/-- Scalar linearity of `tmul` in the first argument. -/
@[simp] theorem smul_tmul (c : ℂ) (a : A) (b : B) :
    tmul (c • a) b = c • tmul a b := by
  ext; exact TensorProduct.smul_tmul' c a b

/-- Scalar linearity of `tmul` in the second argument. -/
@[simp] theorem tmul_smul (c : ℂ) (a : A) (b : B) :
    tmul a (c • b) = c • tmul a b := by
  ext; exact TensorProduct.tmul_smul c a b

/-- Induction principle for `AlgTensorProduct A B` over `0`, elementary tensors, and sums
(intentionally without `@[elab_as_elim]` so bare term elaboration succeeds cleanly). -/
theorem induction_on {motive : AlgTensorProduct A B → Prop} (x : AlgTensorProduct A B)
    (zero : motive 0) (tmul : ∀ a b, motive (tmul a b))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  by_cases hx : x = 0
  · exact hx ▸ zero
  · rcases x with ⟨t⟩
    refine TensorProduct.inductionOn (motive := fun u ↦ motive ⟨u⟩) t
      (fun a b ↦ by simpa [tmul_def] using tmul a b)
      (fun u v hu hv ↦ add ⟨u⟩ ⟨v⟩ hu hv)

/-- Canonical left unital $\ast$-homomorphism `a ↦ a ⊗ 1` into `AlgTensorProduct A B`. -/
noncomputable def inl : A →⋆ₐ[ℂ] AlgTensorProduct A B where
  toFun a := tmul a 1
  map_one' := tmul_one_one
  map_mul' a₁ a₂ := by simp
  map_zero' := zero_tmul 1
  map_add' a₁ a₂ := add_tmul a₁ a₂ 1
  commutes' c := by
    ext
    exact (Algebra.TensorProduct.algebraMap_apply (R := ℂ) (S := ℂ) (A := A) (B := B) c).symm
  map_star' a := by simp

/-- Definitional formula for `AlgTensorProduct.inl`. -/
theorem inl_def : (inl : A →⋆ₐ[ℂ] AlgTensorProduct A B).toFun = fun a ↦ tmul a 1 := by rfl

/-- Evaluation of `AlgTensorProduct.inl`. -/
theorem inl_apply (a : A) : inl (B := B) a = tmul a 1 := by rfl

/-- Canonical right unital $\ast$-homomorphism `b ↦ 1 ⊗ b` into `AlgTensorProduct A B`. -/
noncomputable def inr : B →⋆ₐ[ℂ] AlgTensorProduct A B where
  toFun b := tmul 1 b
  map_one' := tmul_one_one
  map_mul' b₁ b₂ := by simp
  map_zero' := tmul_zero 1
  map_add' b₁ b₂ := tmul_add 1 b₁ b₂
  commutes' c := by
    ext
    exact (Algebra.TensorProduct.algebraMap_apply' (R := ℂ) (A := A) (B := B) c).symm
  map_star' b := by simp

/-- Definitional formula for `AlgTensorProduct.inr`. -/
theorem inr_def : (inr : B →⋆ₐ[ℂ] AlgTensorProduct A B).toFun = fun b ↦ tmul 1 b := by rfl

/-- Evaluation of `AlgTensorProduct.inr`. -/
theorem inr_apply (b : B) : inr (A := A) b = tmul 1 b := by rfl

/-- The left and right inclusions into `AlgTensorProduct A B` have commuting ranges. -/
theorem commute_inl_inr (a : A) (b : B) : Commute (inl a) (inr b) := by
  change tmul a 1 * tmul 1 b = tmul 1 b * tmul a 1
  simp

/-- Every elementary tensor factors as `inl a * inr b`. -/
@[simp] theorem inl_mul_inr_eq_tmul (a : A) (b : B) : inl a * inr b = tmul a b := by
  change tmul a 1 * tmul 1 b = tmul a b
  simp

/-- Universal property of `AlgTensorProduct A B`: any pair of commuting unital $\ast$-homomorphisms
from `A` and `B` into a complex unital $\ast$-algebra `C` lifts uniquely to a unital
$\ast$-homomorphism `AlgTensorProduct A B →⋆ₐ[ℂ] C`. -/
noncomputable def lift {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) :
    AlgTensorProduct A B →⋆ₐ[ℂ] C where
  toFun x := Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm x.toTensor
  map_one' := map_one (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm)
  map_mul' x y := map_mul (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm) x.toTensor
    y.toTensor
  map_zero' := map_zero (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm)
  map_add' x y := map_add (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm) x.toTensor
    y.toTensor
  commutes' c := (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm).commutes c
  map_star' x := by
    induction x using AlgTensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm (star a ⊗ₜ[ℂ] star b) =
        star (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm (a ⊗ₜ[ℂ] b))
      simp only [Algebra.TensorProduct.lift_tmul, StarAlgHom.coe_toAlgHom, map_star, star_mul]
      have h := congrArg star (hcomm a b).eq
      simpa [star_mul] using h.symm
    | add x y hx hy =>
      simp only [toTensor_add, toTensor_star, map_add, star_add] at hx hy ⊢
      rw [hx, hy]

/-- Definitional formula for `AlgTensorProduct.lift`. -/
theorem lift_def {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b))
    (x : AlgTensorProduct A B) :
    lift f g hcomm x = Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hcomm x.toTensor := by
  rfl

/-- Evaluation of `AlgTensorProduct.lift` on elementary tensors. -/
@[simp] theorem lift_tmul {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) (a : A) (b : B) :
    lift f g hcomm (tmul a b) = f a * g b := by
  rw [lift_def, toTensor_tmul, Algebra.TensorProduct.lift_tmul]
  rfl

/-- Evaluation of `AlgTensorProduct.lift` on `inl`. -/
@[simp] theorem lift_inl {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) (a : A) :
    lift f g hcomm (inl a) = f a := by
  simp [inl_apply]

/-- Evaluation of `AlgTensorProduct.lift` on `inr`. -/
@[simp] theorem lift_inr {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) (b : B) :
    lift f g hcomm (inr b) = g b := by
  simp [inr_apply]

/-- Composition of `AlgTensorProduct.lift` with `inl`. -/
@[simp] theorem lift_comp_inl {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) :
    (lift f g hcomm).comp inl = f :=
  StarAlgHom.ext fun a ↦ lift_inl f g hcomm a

/-- Composition of `AlgTensorProduct.lift` with `inr`. -/
@[simp] theorem lift_comp_inr {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) :
    (lift f g hcomm).comp inr = g :=
  StarAlgHom.ext fun b ↦ lift_inr f g hcomm b

/-- Extensionality for unital $\ast$-homomorphisms out of `AlgTensorProduct A B`. -/
theorem hom_ext {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    ⦃φ ψ : AlgTensorProduct A B →⋆ₐ[ℂ] C⦄
    (hl : φ.comp inl = ψ.comp inl) (hr : φ.comp inr = ψ.comp inr) : φ = ψ := by
  ext x
  induction x using AlgTensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [← inl_mul_inr_eq_tmul, map_mul, map_mul]
    have ha : φ (inl a) = ψ (inl a) := congr($hl a)
    have hb : φ (inr b) = ψ (inr b) := congr($hr b)
    rw [ha, hb]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Uniqueness part of the universal property of `AlgTensorProduct A B`. -/
theorem lift_unique {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b))
    (φ : AlgTensorProduct A B →⋆ₐ[ℂ] C) (hl : φ.comp inl = f) (hr : φ.comp inr = g) :
    φ = lift f g hcomm :=
  hom_ext (by rw [hl, lift_comp_inl]) (by rw [hr, lift_comp_inr])

end AlgTensorProduct

end CStarAlgebra
