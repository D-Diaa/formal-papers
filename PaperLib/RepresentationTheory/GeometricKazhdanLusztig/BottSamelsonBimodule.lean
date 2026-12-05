module

public import PaperLib.RepresentationTheory.KazhdanLusztig.NilHecke
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Soergel Wall Bimodules, Quadratic Bott–Samelson Splittings, and Homomorphism Duality

Characteristic-free Soergel bimodule theory for `D : NilHecke.DemazureOperator R` over `CommRing R`:
wall and two-step Bott–Samelson bimodules, Frobenius rank-two left/right bases, quadratic splitting
with `ℤ`-grading, rank-one `(R, R)`-bimodule `Hom` spaces, and concrete witnesses on `prodSwap ℤ`.

## Main declarations
* `NilHecke.DemazureOperator.WallBimodule`, `NilHecke.DemazureOperator.wallTmul`,
  `NilHecke.DemazureOperator.mulHom`, `NilHecke.DemazureOperator.twistedDiag`,
  `NilHecke.DemazureOperator.TwoStepBottSamelson`, `NilHecke.DemazureOperator.twoStepTmul`
* `NilHecke.DemazureOperator.wallLeftEquiv`, `NilHecke.DemazureOperator.wallLeftBasis`,
  `NilHecke.DemazureOperator.wallRightEquiv`, `NilHecke.DemazureOperator.wallRightBasis`
* `NilHecke.DemazureOperator.bottSamelsonSplitEquiv`, `NilHecke.IsWallBimoduleHom`,
  `NilHecke.wallBimoduleHomSubmodule`, `NilHecke.DemazureOperator.homWallToRingEquiv`,
  `NilHecke.DemazureOperator.central_wallBimodule_iff`,
  `NilHecke.DemazureOperator.homRingToWallEquiv`,
  `NilHecke.DemazureOperator.mem_twoStepDegreeSubgroup_iff`
-/

public section

open MulOpposite
open scoped TensorProduct

namespace NilHecke
section BimoduleHomClass
variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P]

/-- Predicate class asserting that `φ : M →ₗ[R] N` is also right `Rᵐᵒᵖ`-equivariant. -/
class IsWallBimoduleHom (φ : M →ₗ[R] N) : Prop where
  /-- Right `R`-action equivariance `φ (op r • m) = op r • φ m`. -/
  map_op_smul : ∀ (r : R) (m : M), φ (op r • m) = op r • φ m

/-- Definitional characterization of `NilHecke.IsWallBimoduleHom`. -/
@[simp, grind =] lemma isWallBimoduleHom_iff (φ : M →ₗ[R] N) :
    IsWallBimoduleHom φ ↔ ∀ (r : R) (m : M), φ (op r • m) = op r • φ m :=
  ⟨fun h ↦ h.map_op_smul, fun h ↦ ⟨h⟩⟩

/-- The zero linear map is an `(R, R)`-bimodule homomorphism. -/
instance instIsWallBimoduleHomZero : IsWallBimoduleHom (0 : M →ₗ[R] N) := ⟨fun _ _ ↦ by simp⟩

/-- Sums of `(R, R)`-bimodule homomorphisms are `(R, R)`-bimodule homomorphisms. -/
instance instIsWallBimoduleHomAdd (φ ψ : M →ₗ[R] N) [IsWallBimoduleHom φ] [IsWallBimoduleHom ψ] :
    IsWallBimoduleHom (φ + ψ) :=
  ⟨fun r m ↦ by simp only [LinearMap.add_apply, IsWallBimoduleHom.map_op_smul r m, smul_add]⟩

/-- Negatives of `(R, R)`-bimodule homomorphisms are `(R, R)`-bimodule homomorphisms. -/
instance instIsWallBimoduleHomNeg (φ : M →ₗ[R] N) [IsWallBimoduleHom φ] : IsWallBimoduleHom (-φ) :=
  ⟨fun r m ↦ by simp only [LinearMap.neg_apply, IsWallBimoduleHom.map_op_smul r m, smul_neg]⟩

/-- Scalar multiples of `(R, R)`-bimodule homomorphisms remain `(R, R)`-bimodule homomorphisms. -/
instance instIsWallBimoduleHomSMul [SMulCommClass R Rᵐᵒᵖ N] (c : R) (φ : M →ₗ[R] N)
    [IsWallBimoduleHom φ] : IsWallBimoduleHom (c • φ) :=
  ⟨fun r m ↦ by simp only [LinearMap.smul_apply, IsWallBimoduleHom.map_op_smul, smul_comm c]⟩

/-- The identity map is an `(R, R)`-bimodule homomorphism. -/
instance instIsWallBimoduleHomId : IsWallBimoduleHom (LinearMap.id : M →ₗ[R] M) := ⟨fun _ _ ↦ rfl⟩

/-- Compositions of `(R, R)`-bimodule homomorphisms are `(R, R)`-bimodule homomorphisms. -/
instance instIsWallBimoduleHomComp (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N) [IsWallBimoduleHom ψ]
    [IsWallBimoduleHom φ] : IsWallBimoduleHom (ψ.comp φ) :=
  ⟨fun r m ↦ by simp only [LinearMap.comp_apply, IsWallBimoduleHom.map_op_smul]⟩

variable (R M N) in
/-- The `R`-submodule `Hom_{R-R}(M, N)` of `(R, R)`-bimodule homomorphisms inside `M →ₗ[R] N`. -/
def wallBimoduleHomSubmodule [SMulCommClass R Rᵐᵒᵖ N] : Submodule R (M →ₗ[R] N) :=
  { carrier := {φ : M →ₗ[R] N | IsWallBimoduleHom φ}, zero_mem' := inferInstance,
    add_mem' := fun {φ ψ} hφ hψ ↦ @instIsWallBimoduleHomAdd R M N _ _ _ _ _ _ _ φ ψ hφ hψ,
    smul_mem' := fun c {φ} hφ ↦ @instIsWallBimoduleHomSMul R M N _ _ _ _ _ _ _ _ c φ hφ }

variable (R M N) in
/-- Definitional unfolding of `NilHecke.wallBimoduleHomSubmodule`. -/
lemma wallBimoduleHomSubmodule_def [SMulCommClass R Rᵐᵒᵖ N] : wallBimoduleHomSubmodule R M N =
    { carrier := {φ : M →ₗ[R] N | IsWallBimoduleHom φ}, zero_mem' := instIsWallBimoduleHomZero,
      add_mem' := fun {φ ψ} hφ hψ ↦ @instIsWallBimoduleHomAdd R M N _ _ _ _ _ _ _ φ ψ hφ hψ,
      smul_mem' := fun c {φ} hφ ↦ @instIsWallBimoduleHomSMul R M N _ _ _ _ _ _ _ _ c φ hφ } := (rfl)

/-- Membership in `NilHecke.wallBimoduleHomSubmodule` is equivalent to right `Rᵐᵒᵖ`-equivariance. -/
@[simp, grind =] lemma mem_wallBimoduleHomSubmodule_iff [SMulCommClass R Rᵐᵒᵖ N] (φ : M →ₗ[R] N) :
    φ ∈ wallBimoduleHomSubmodule R M N ↔ ∀ (r : R) (m : M), φ (op r • m) = op r • φ m :=
  isWallBimoduleHom_iff φ
end BimoduleHomClass

namespace DemazureOperator
section CoreBimodules
variable {R : Type*} [CommRing R] (D : DemazureOperator R)

/-- The Soergel wall bimodule `B_D := R ⊗_{R^s} R` over `D.invariantSubring`. -/
@[expose] def WallBimodule : Type _ := TensorProduct D.invariantSubring R R

/-- Definitional equality `D.WallBimodule = TensorProduct D.invariantSubring R R`. -/
lemma wallBimodule_def : D.WallBimodule = TensorProduct D.invariantSubring R R := rfl

/-- Additive commutative group structure on `D.WallBimodule`. -/
instance instAddCommGroupWallBimodule : AddCommGroup D.WallBimodule :=
  inferInstanceAs (AddCommGroup (TensorProduct D.invariantSubring R R))

/-- Ground `D.invariantSubring`-module structure on `D.WallBimodule`. -/
instance instModuleInvariantSubringWallBimodule : Module D.invariantSubring D.WallBimodule :=
  inferInstanceAs (Module D.invariantSubring (TensorProduct D.invariantSubring R R))

/-- Left `R`-module structure on `D.WallBimodule` acting on the first tensor factor. -/
instance instModuleLeftWallBimodule : Module R D.WallBimodule :=
  inferInstanceAs (Module R (TensorProduct D.invariantSubring R R))

/-- Left scalar tower `D.invariantSubring → R → D.WallBimodule`. -/
instance instIsScalarTowerLeftWallBimodule : IsScalarTower D.invariantSubring R D.WallBimodule :=
  inferInstanceAs (IsScalarTower D.invariantSubring R (TensorProduct D.invariantSubring R R))

/-- Left `R`-action and ground `D.invariantSubring`-action commute on `D.WallBimodule`. -/
instance instSMulCommClassLeftInvariantWallBimodule :
    SMulCommClass R D.invariantSubring D.WallBimodule :=
  inferInstanceAs (SMulCommClass R D.invariantSubring (TensorProduct D.invariantSubring R R))

/-- Ring homomorphism `Rᵐᵒᵖ →+* End_{R^s}(R ⊗_{R^s} R)` acting on the second tensor factor. -/
def wallRightEndHom :
    Rᵐᵒᵖ →+* Module.End D.invariantSubring (TensorProduct D.invariantSubring R R) where
  toFun b := TensorProduct.map LinearMap.id (LinearMap.mulRight D.invariantSubring (unop b))
  map_zero' := TensorProduct.ext' fun _ _ ↦ by simp
  map_one' := TensorProduct.ext' fun _ _ ↦ by simp
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [mul_add, TensorProduct.tmul_add]
  map_mul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc]

/-- Right `Rᵐᵒᵖ`-module structure on `D.WallBimodule` acting on the second tensor factor. -/
instance instModuleRightWallBimodule : Module Rᵐᵒᵖ D.WallBimodule :=
  Module.compHom (TensorProduct D.invariantSubring R R) D.wallRightEndHom

/-- Pure tensor `f ⊗_{R^s} g` in `D.WallBimodule`. -/
@[expose] def wallTmul (f g : R) : D.WallBimodule :=
  (f ⊗ₜ[D.invariantSubring] g : TensorProduct D.invariantSubring R R)

/-- Definitional unfolding of `D.wallTmul f g` as `f ⊗ₜ[D.invariantSubring] g`. -/
lemma wallTmul_def (f g : R) :
    D.wallTmul f g = (f ⊗ₜ[D.invariantSubring] g : TensorProduct D.invariantSubring R R) := rfl

/-- Induction principle on `D.WallBimodule` generated by pure tensors `D.wallTmul f g` and `+`. -/
@[elab_as_elim] theorem wall_induction_on {P : D.WallBimodule → Prop} (z : D.WallBimodule)
    (htmul : ∀ f g : R, P (D.wallTmul f g))
    (hadd : ∀ x y : D.WallBimodule, P x → P y → P (x + y)) : P z :=
  TensorProduct.inductionOn z htmul hadd

/-- Pure tensor with `0` in the left factor vanishes. -/
@[simp, grind =] lemma zero_wallTmul (g : R) : D.wallTmul 0 g = 0 := TensorProduct.zero_tmul R g

/-- Pure tensor with `0` in the right factor vanishes. -/
@[simp, grind =] lemma wallTmul_zero (f : R) : D.wallTmul f 0 = 0 := TensorProduct.tmul_zero R f

/-- Additivity of `D.wallTmul` in the left factor. -/
lemma add_wallTmul (f₁ f₂ g : R) : D.wallTmul (f₁ + f₂) g = D.wallTmul f₁ g + D.wallTmul f₂ g :=
  TensorProduct.add_tmul f₁ f₂ g

/-- Additivity of `D.wallTmul` in the right factor. -/
lemma wallTmul_add (f g₁ g₂ : R) : D.wallTmul f (g₁ + g₂) = D.wallTmul f g₁ + D.wallTmul f g₂ :=
  TensorProduct.tmul_add f g₁ g₂

/-- Negation in the left factor of `D.wallTmul`. -/
@[simp, grind =] lemma neg_wallTmul (f g : R) : D.wallTmul (-f) g = -D.wallTmul f g :=
  TensorProduct.neg_tmul f g

/-- Negation in the right factor of `D.wallTmul`. -/
@[simp, grind =] lemma wallTmul_neg (f g : R) : D.wallTmul f (-g) = -D.wallTmul f g :=
  TensorProduct.tmul_neg f g

/-- Subtraction in the left factor of `D.wallTmul`. -/
lemma sub_wallTmul (f₁ f₂ g : R) : D.wallTmul (f₁ - f₂) g = D.wallTmul f₁ g - D.wallTmul f₂ g := by
  rw [sub_eq_add_neg, add_wallTmul, neg_wallTmul, ← sub_eq_add_neg]

/-- Subtraction in the right factor of `D.wallTmul`. -/
lemma wallTmul_sub (f g₁ g₂ : R) : D.wallTmul f (g₁ - g₂) = D.wallTmul f g₁ - D.wallTmul f g₂ := by
  rw [sub_eq_add_neg, wallTmul_add, wallTmul_neg, ← sub_eq_add_neg]

/-- Left `R`-scalar multiplication on a pure tensor `D.wallTmul f g`. -/
@[simp, grind =] lemma smul_wallTmul (a f g : R) : a • D.wallTmul f g = D.wallTmul (a * f) g := rfl

/-- Right `Rᵐᵒᵖ`-scalar multiplication on a pure tensor `D.wallTmul f g`. -/
@[simp, grind =] lemma op_smul_wallTmul (b f g : R) :
    op b • D.wallTmul f g = D.wallTmul f (g * b) :=
  TensorProduct.map_tmul LinearMap.id (LinearMap.mulRight D.invariantSubring b) f g

/-- Ground `D.invariantSubring`-scalar multiplication on a pure tensor `D.wallTmul f g`. -/
@[simp, grind =] lemma invariant_smul_wallTmul (p : D.invariantSubring) (f g : R) :
    p • D.wallTmul f g = D.wallTmul ((p : R) * f) g := rfl

/-- Balancing an element of `D.invariantSubring` across `D.wallTmul`. -/
theorem wallTmul_mul_invariant {p : R} (hp : p ∈ D.invariantSubring) (f g : R) :
    D.wallTmul (f * p) g = D.wallTmul f (p * g) := by
  let q : D.invariantSubring := ⟨p, hp⟩
  change (f * p) ⊗ₜ[D.invariantSubring] g = f ⊗ₜ[D.invariantSubring] (q • g)
  rw [show f * p = q • f from mul_comm f p, TensorProduct.smul_tmul]

/-- Balancing an `s`-invariant element `p ∈ R` (`D.s p = p`) across `D.wallTmul`. -/
theorem wallTmul_mul_of_s_eq {p : R} (hp : D.s p = p) (f g : R) :
    D.wallTmul (f * p) g = D.wallTmul f (p * g) := D.wallTmul_mul_invariant hp f g

private lemma wallTmul_invariant_smul_right (p : D.invariantSubring) (f g : R) :
    D.wallTmul f ((p : R) * g) = p • D.wallTmul f g := by
  rw [← D.wallTmul_mul_invariant p.prop f g, mul_comm f (p : R), invariant_smul_wallTmul]

/-- Commutativity of the left `R`-action and right `Rᵐᵒᵖ`-action on `D.WallBimodule`. -/
instance instSMulCommClassLeftRightWallBimodule : SMulCommClass R Rᵐᵒᵖ D.WallBimodule :=
  ⟨fun a b z ↦ D.wall_induction_on z (fun _ _ ↦ by
      rw [← op_unop b, op_smul_wallTmul, smul_wallTmul, smul_wallTmul, op_smul_wallTmul])
    fun _ _ hx hy ↦ by simp only [smul_add, hx, hy]⟩

/-- Commutativity of the right `Rᵐᵒᵖ`-action and left `R`-action on `D.WallBimodule`. -/
instance instSMulCommClassRightLeftWallBimodule : SMulCommClass Rᵐᵒᵖ R D.WallBimodule :=
  SMulCommClass.symm R Rᵐᵒᵖ D.WallBimodule

/-- Right `Rᵐᵒᵖ`-action and ground `D.invariantSubring`-action commute on `D.WallBimodule`. -/
instance instSMulCommClassRightInvariantWallBimodule :
    SMulCommClass Rᵐᵒᵖ D.invariantSubring D.WallBimodule :=
  ⟨fun b p z ↦ D.wall_induction_on z (fun _ _ ↦ by
      rw [← op_unop b, invariant_smul_wallTmul, op_smul_wallTmul, op_smul_wallTmul,
        invariant_smul_wallTmul]) fun _ _ hx hy ↦ by simp only [smul_add, hx, hy]⟩

/-- Ground `D.invariantSubring`-action and right `Rᵐᵒᵖ`-action commute on `D.WallBimodule`. -/
instance instSMulCommClassInvariantRightWallBimodule :
    SMulCommClass D.invariantSubring Rᵐᵒᵖ D.WallBimodule :=
  SMulCommClass.symm Rᵐᵒᵖ D.invariantSubring D.WallBimodule

/-- Elements of `D.invariantSubring` act identically on the left and right of `D.WallBimodule`. -/
theorem invariant_smul_eq_op_smul {p : R} (hp : D.s p = p) (z : D.WallBimodule) :
    p • z = op p • z := D.wall_induction_on z
  (fun f g ↦ by
    rw [smul_wallTmul, op_smul_wallTmul, mul_comm p f, D.wallTmul_mul_of_s_eq hp, mul_comm p g])
  fun _ _ hx hy ↦ by simp only [smul_add, hx, hy]

/-- `D.invariantSubring`-linear maps out of `D.WallBimodule` agree on pure tensors. -/
@[ext] theorem wall_hom_ext {M : Type*} [AddCommGroup M] [Module D.invariantSubring M]
    {φ ψ : D.WallBimodule →ₗ[D.invariantSubring] M}
    (h : ∀ f g : R, φ (D.wallTmul f g) = ψ (D.wallTmul f g)) : φ = ψ := TensorProduct.ext' h

/-- Left `R`-linear maps out of `D.WallBimodule` agree if they agree on `D.wallTmul 1 g`. -/
@[ext high] theorem wall_left_hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : D.WallBimodule →ₗ[R] M} (h : ∀ g : R, φ (D.wallTmul 1 g) = ψ (D.wallTmul 1 g)) :
    φ = ψ := LinearMap.ext fun z ↦ D.wall_induction_on z
  (fun f g ↦ by rw [show D.wallTmul f g = f • D.wallTmul 1 g by rw [smul_wallTmul, mul_one],
      map_smul, map_smul, h g]) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

private def mulHomBilin : R →ₗ[R] R →ₗ[D.invariantSubring] R :=
  ⟨⟨LinearMap.mulLeft D.invariantSubring, fun f₁ f₂ ↦ LinearMap.ext (add_mul f₁ f₂)⟩,
    fun a f ↦ LinearMap.ext (mul_assoc a f)⟩

/-- Multiplication `(R, R)`-bimodule map `D.WallBimodule →ₗ[R] R` sending `f ⊗ g ↦ f * g`. -/
def mulHom : D.WallBimodule →ₗ[R] R := TensorProduct.AlgebraTensorModule.lift (mulHomBilin D)

/-- Evaluation of `D.mulHom` on a pure tensor `D.wallTmul f g`. -/
@[simp, grind =] lemma mulHom_wallTmul (f g : R) : D.mulHom (D.wallTmul f g) = f * g := (rfl)

/-- Right `Rᵐᵒᵖ`-equivariance of `D.mulHom`. -/
@[simp, grind =] lemma mulHom_op_smul (b : R) (z : D.WallBimodule) :
    D.mulHom (op b • z) = D.mulHom z * b := D.wall_induction_on z
  (fun _ _ ↦ by rw [op_smul_wallTmul, mulHom_wallTmul, mulHom_wallTmul, mul_assoc])
  fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, hx, hy, add_mul]

/-- `D.mulHom` is an `(R, R)`-bimodule homomorphism `D.WallBimodule →ₗ[R] R`. -/
instance instIsWallBimoduleHomMulHom : IsWallBimoduleHom D.mulHom :=
  ⟨fun r z ↦ by rw [D.mulHom_op_smul r z]; rfl⟩

/-- The twisted diagonal element `β_{D, Λ} := Λ ⊗ 1 - 1 ⊗ D.s Λ ∈ D.WallBimodule`. -/
@[expose] def twistedDiag (Λ : R) : D.WallBimodule := D.wallTmul Λ 1 - D.wallTmul 1 (D.s Λ)

/-- Definitional unfolding of `D.twistedDiag Λ`. -/
lemma twistedDiag_def (Λ : R) : D.twistedDiag Λ = D.wallTmul Λ 1 - D.wallTmul 1 (D.s Λ) := rfl

/-- Applying `D.mulHom` to `D.twistedDiag Λ` yields `Λ - D.s Λ`. -/
@[simp, grind =] lemma mulHom_twistedDiag (Λ : R) : D.mulHom (D.twistedDiag Λ) = Λ - D.s Λ := by
  rw [twistedDiag_def, map_sub, mulHom_wallTmul, mulHom_wallTmul, mul_one, one_mul]

/-- Expresses `D.twistedDiag Λ` in `{1 ⊗ 1, 1 ⊗ Λ}` as `(-D.s Λ) • (1 ⊗ 1) + 1 ⊗ Λ`. -/
theorem twistedDiag_eq_smul_add (Λ : R) :
    D.twistedDiag Λ = (-D.s Λ) • D.wallTmul 1 1 + D.wallTmul 1 Λ := by
  have hsΛ : D.wallTmul 1 (D.s Λ) = D.wallTmul Λ 1 + D.wallTmul (D.s Λ) 1 - D.wallTmul 1 Λ := by
    calc D.wallTmul 1 (D.s Λ) = D.wallTmul 1 ((Λ + D.s Λ) * 1 - Λ) := by congr 1; ring
      _ = D.wallTmul Λ 1 + D.wallTmul (D.s Λ) 1 - D.wallTmul 1 Λ := by
        rw [wallTmul_sub, ← D.wallTmul_mul_invariant (D.add_s_mem_invariantSubring Λ) 1 1,
          one_mul, add_wallTmul]
  rw [twistedDiag_def, hsΛ, smul_wallTmul, neg_mul, mul_one, neg_wallTmul]; abel

/-- Quadratic identity in `D.WallBimodule` expanding `1 ⊗ (Λ * Λ)` in `{1 ⊗ 1, 1 ⊗ Λ}`. -/
theorem wallTmul_one_mul_self (Λ : R) :
    D.wallTmul 1 (Λ * Λ) = (-(Λ * D.s Λ)) • D.wallTmul 1 1 + (Λ + D.s Λ) • D.wallTmul 1 Λ := by
  rw [show Λ * Λ = (Λ + D.s Λ) * Λ - (Λ * D.s Λ) * 1 by ring, wallTmul_sub,
    ← D.wallTmul_mul_invariant (D.add_s_mem_invariantSubring Λ) 1 Λ,
    ← D.wallTmul_mul_invariant (D.mul_s_mem_invariantSubring Λ) 1 1,
    one_mul, one_mul, smul_wallTmul, smul_wallTmul, neg_mul, mul_one, mul_one, neg_wallTmul]; abel

/-- The two-step Bott–Samelson `(R, R)`-bimodule `B_D ⊗_R B_D`. -/
@[expose] def TwoStepBottSamelson : Type _ :=
  TauCeti.BalancedTensorProduct D.invariantSubring R D.WallBimodule D.WallBimodule

/-- Definitional equality for `D.TwoStepBottSamelson`. -/
lemma twoStepBottSamelson_def : D.TwoStepBottSamelson =
    TauCeti.BalancedTensorProduct D.invariantSubring R D.WallBimodule D.WallBimodule := rfl

/-- Additive commutative group structure on `D.TwoStepBottSamelson`. -/
instance instAddCommGroupTwoStepBottSamelson : AddCommGroup D.TwoStepBottSamelson :=
  inferInstanceAs (AddCommGroup
    (TauCeti.BalancedTensorProduct D.invariantSubring R D.WallBimodule D.WallBimodule))

/-- Ground `D.invariantSubring`-module structure on `D.TwoStepBottSamelson`. -/
instance instModuleInvariantSubringTwoStepBottSamelson :
    Module D.invariantSubring D.TwoStepBottSamelson := inferInstanceAs (Module D.invariantSubring
  (TauCeti.BalancedTensorProduct D.invariantSubring R D.WallBimodule D.WallBimodule))

/-- Outer left `R`-module action on `D.TwoStepBottSamelson`. -/
instance instModuleLeftTwoStepBottSamelson : Module R D.TwoStepBottSamelson :=
  TauCeti.BalancedTensorProduct.leftModule
    (k := D.invariantSubring) (A := R) (M := D.WallBimodule) (N := D.WallBimodule) R

/-- Outer right `Rᵐᵒᵖ`-module action on `D.TwoStepBottSamelson`. -/
instance instModuleRightTwoStepBottSamelson : Module Rᵐᵒᵖ D.TwoStepBottSamelson :=
  TauCeti.BalancedTensorProduct.rightModule
    (k := D.invariantSubring) (A := R) (M := D.WallBimodule) (N := D.WallBimodule) Rᵐᵒᵖ

/-- Outer left `R`-action and outer right `Rᵐᵒᵖ`-action commute on `D.TwoStepBottSamelson`. -/
instance instSMulCommClassLeftRightTwoStepBottSamelson :
    SMulCommClass R Rᵐᵒᵖ D.TwoStepBottSamelson :=
  TauCeti.BalancedTensorProduct.outerSMulCommClass R Rᵐᵒᵖ

/-- Left scalar tower `D.invariantSubring → R → D.TwoStepBottSamelson`. -/
instance instIsScalarTowerLeftTwoStepBottSamelson :
    IsScalarTower D.invariantSubring R D.TwoStepBottSamelson :=
  TauCeti.BalancedTensorProduct.leftIsScalarTower R

/-- Pure balanced tensor `x ⊗_R y` in `D.TwoStepBottSamelson`. -/
@[expose] def twoStepTmul (x y : D.WallBimodule) : D.TwoStepBottSamelson :=
  TauCeti.BalancedTensorProduct.tmul D.invariantSubring R x y

/-- Definitional unfolding of `D.twoStepTmul x y`. -/
lemma twoStepTmul_def (x y : D.WallBimodule) :
    D.twoStepTmul x y = TauCeti.BalancedTensorProduct.tmul D.invariantSubring R x y := rfl

/-- Induction principle on `D.TwoStepBottSamelson` generated by `D.twoStepTmul x y` and `+`. -/
@[elab_as_elim] theorem twoStep_induction_on {P : D.TwoStepBottSamelson → Prop}
    (w : D.TwoStepBottSamelson) (htmul : ∀ x y : D.WallBimodule, P (D.twoStepTmul x y))
    (hadd : ∀ u v : D.TwoStepBottSamelson, P u → P v → P (u + v)) : P w :=
  TauCeti.BalancedTensorProduct.induction_on D.invariantSubring R w htmul hadd

/-- Balanced pure tensor with `0` in the left factor vanishes. -/
@[simp, grind =] lemma zero_twoStepTmul (y : D.WallBimodule) : D.twoStepTmul 0 y = 0 :=
  TauCeti.BalancedTensorProduct.zero_tmul D.invariantSubring R y

/-- Balanced pure tensor with `0` in the right factor vanishes. -/
@[simp, grind =] lemma twoStepTmul_zero (x : D.WallBimodule) : D.twoStepTmul x 0 = 0 :=
  TauCeti.BalancedTensorProduct.tmul_zero D.invariantSubring R x

/-- Additivity of `D.twoStepTmul` in the left factor. -/
lemma add_twoStepTmul (x₁ x₂ y : D.WallBimodule) :
    D.twoStepTmul (x₁ + x₂) y = D.twoStepTmul x₁ y + D.twoStepTmul x₂ y :=
  TauCeti.BalancedTensorProduct.add_tmul D.invariantSubring R x₁ x₂ y

/-- Additivity of `D.twoStepTmul` in the right factor. -/
lemma twoStepTmul_add (x y₁ y₂ : D.WallBimodule) :
    D.twoStepTmul x (y₁ + y₂) = D.twoStepTmul x y₁ + D.twoStepTmul x y₂ :=
  TauCeti.BalancedTensorProduct.tmul_add D.invariantSubring R x y₁ y₂

/-- Outer left `R`-scalar multiplication on `D.twoStepTmul x y`. -/
@[simp, grind =] lemma smul_twoStepTmul (a : R) (x y : D.WallBimodule) :
    a • D.twoStepTmul x y = D.twoStepTmul (a • x) y :=
  TauCeti.BalancedTensorProduct.smul_tmul_left (A := R) R a x y

/-- Outer right `Rᵐᵒᵖ`-scalar multiplication on `D.twoStepTmul x y`. -/
@[simp, grind =] lemma op_smul_twoStepTmul (b : R) (x y : D.WallBimodule) :
    op b • D.twoStepTmul x y = D.twoStepTmul x (op b • y) :=
  TauCeti.BalancedTensorProduct.smul_tmul_right (A := R) Rᵐᵒᵖ (op b) x y

/-- Ground `D.invariantSubring`-scalar multiplication on `D.twoStepTmul x y`. -/
@[simp, grind =] lemma invariant_smul_twoStepTmul (p : D.invariantSubring) (x y : D.WallBimodule) :
    p • D.twoStepTmul x y = D.twoStepTmul (p • x) y :=
  (TauCeti.BalancedTensorProduct.smul_tmul D.invariantSubring R p x y).symm

/-- Middle `R`-balancing `(op r • x) ⊗_R y = x ⊗_R (r • y)` in `D.TwoStepBottSamelson`. -/
theorem twoStepTmul_balance (r : R) (x y : D.WallBimodule) :
    D.twoStepTmul (op r • x) y = D.twoStepTmul x (r • y) :=
  TauCeti.BalancedTensorProduct.balance D.invariantSubring R r x y

/-- Nested pure tensor balancing `(f ⊗ g₁) ⊗_R (g₂ ⊗ h) = (f ⊗ (g₁ * g₂)) ⊗_R (1 ⊗ h)`. -/
theorem twoStepTmul_wallTmul_balance (f g₁ g₂ h : R) :
    D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h) =
      D.twoStepTmul (D.wallTmul f (g₁ * g₂)) (D.wallTmul 1 h) := by
  rw [show D.wallTmul g₂ h = g₂ • D.wallTmul 1 h by rw [smul_wallTmul, mul_one],
    ← D.twoStepTmul_balance g₂ (D.wallTmul f g₁) (D.wallTmul 1 h), op_smul_wallTmul]

/-- Left `R`-linear maps out of `D.TwoStepBottSamelson` agree on nested pure tensors. -/
@[ext high] theorem twoStep_left_hom_ext {P : Type*} [AddCommGroup P] [Module R P]
    {φ ψ : D.TwoStepBottSamelson →ₗ[R] P}
    (h : ∀ f g₁ g₂ h : R, φ (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h)) =
      ψ (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h))) : φ = ψ :=
  LinearMap.ext fun w ↦ D.twoStep_induction_on w (fun x y ↦ D.wall_induction_on x
    (fun f g₁ ↦ D.wall_induction_on y (h f g₁)
      fun _ _ hy₁ hy₂ ↦ by rw [twoStepTmul_add, map_add, map_add, hy₁, hy₂])
    fun _ _ hx₁ hx₂ ↦ by rw [add_twoStepTmul, map_add, map_add, hx₁, hx₂])
    fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv]

private def remainderLinearMap (Λ : R) : R →ₗ[D.invariantSubring] R :=
  LinearMap.id - (LinearMap.mulRight D.invariantSubring Λ).comp D.demazureLinearMap

private def wallLeftCoords (Λ : R) : D.WallBimodule →ₗ[R] R × R :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun f ↦ ((LinearMap.mulLeft D.invariantSubring f).comp (remainderLinearMap D Λ)).prod
        ((LinearMap.mulLeft D.invariantSubring f).comp D.demazureLinearMap)
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ Prod.ext
        (add_mul f₁ f₂ (remainderLinearMap D Λ g)) (add_mul f₁ f₂ (D.demazure g))
      map_smul' := fun a f ↦ LinearMap.ext fun g ↦ Prod.ext
        (mul_assoc a f (remainderLinearMap D Λ g)) (mul_assoc a f (D.demazure g)) }

private def wallLeftSpan (Λ : R) : (R × R) →ₗ[R] D.WallBimodule :=
  (LinearMap.toSpanSingleton R D.WallBimodule (D.wallTmul 1 1)).coprod
    (LinearMap.toSpanSingleton R D.WallBimodule (D.wallTmul 1 Λ))

/-- Explicit rank-two left `R`-linear isomorphism `(R × R) ≃ₗ[R] D.WallBimodule` when
`D.demazure Λ = 1`. -/
def wallLeftEquiv {Λ : R} (hΛ : D.demazure Λ = 1) : (R × R) ≃ₗ[R] D.WallBimodule :=
  LinearEquiv.ofLinearMap (wallLeftSpan D Λ) (wallLeftCoords D Λ) (D.wall_left_hom_ext fun g ↦ by
      change (1 * (g - D.demazure g * Λ)) • D.wallTmul 1 1 +
          (1 * D.demazure g) • D.wallTmul 1 Λ = D.wallTmul 1 g
      rw [smul_wallTmul, smul_wallTmul, mul_one, mul_one,
        D.wallTmul_mul_invariant (D.sub_demazure_mul_mem_invariantSubring hΛ g) 1 1,
        D.wallTmul_mul_invariant (D.s_demazure g) 1 Λ, ← wallTmul_add]; congr 1; ring)
    (LinearMap.ext fun p ↦ by
      change wallLeftCoords D Λ (p.1 • D.wallTmul 1 1 + p.2 • D.wallTmul 1 Λ) = p
      simp only [map_add, map_smul]
      change p.1 • ((1 : R) * (1 - D.demazure 1 * Λ), (1 : R) * D.demazure 1) +
          p.2 • ((1 : R) * (Λ - D.demazure Λ * Λ), (1 : R) * D.demazure Λ) = p
      rw [D.demazure_one, hΛ]; ext <;> dsimp <;> ring)

/-- Evaluation formula for `D.wallLeftEquiv hΛ` on a pair `p : R × R`. -/
@[simp, grind =] lemma wallLeftEquiv_apply {Λ : R} (hΛ : D.demazure Λ = 1) (p : R × R) :
    D.wallLeftEquiv hΛ p = p.1 • D.wallTmul 1 1 + p.2 • D.wallTmul 1 Λ := (rfl)

/-- Inverse left coordinates of a pure tensor `D.wallTmul f g` under `D.wallLeftEquiv hΛ`. -/
@[simp, grind =] lemma wallLeftEquiv_symm_wallTmul {Λ : R} (hΛ : D.demazure Λ = 1) (f g : R) :
    (D.wallLeftEquiv hΛ).symm (D.wallTmul f g) =
      (f * (g - D.demazure g * Λ), f * D.demazure g) := (rfl)

/-- Left coordinates of `D.twistedDiag Λ` under `(D.wallLeftEquiv hΛ).symm` are `(-D.s Λ, 1)`. -/
@[simp, grind =] lemma wallLeftEquiv_symm_twistedDiag {Λ : R} (hΛ : D.demazure Λ = 1) :
    (D.wallLeftEquiv hΛ).symm (D.twistedDiag Λ) = (-D.s Λ, 1) :=
  (D.wallLeftEquiv hΛ).injective <| by
    rw [(D.wallLeftEquiv hΛ).apply_symm_apply, wallLeftEquiv_apply, one_smul,
      D.twistedDiag_eq_smul_add Λ]

/-- Unique left `R`-coordinate decomposition `z = a₀ • (1 ⊗ 1) + a₁ • (1 ⊗ Λ)`. -/
theorem existsUnique_wallLeft_decomp {Λ : R} (hΛ : D.demazure Λ = 1) (z : D.WallBimodule) :
    ∃! p : R × R, z = p.1 • D.wallTmul 1 1 + p.2 • D.wallTmul 1 Λ := ⟨(D.wallLeftEquiv hΛ).symm z,
  by simpa only [wallLeftEquiv_apply] using ((D.wallLeftEquiv hΛ).apply_symm_apply z).symm,
  fun p hp ↦ (D.wallLeftEquiv hΛ).injective <| by
    rw [(D.wallLeftEquiv hΛ).apply_symm_apply, hp, wallLeftEquiv_apply]⟩

/-- Explicit `Fin 2`-indexed left `R`-basis `{1 ⊗ 1, 1 ⊗ Λ}` of `D.WallBimodule`. -/
noncomputable def wallLeftBasis {Λ : R} (hΛ : D.demazure Λ = 1) :
    Module.Basis (Fin 2) R D.WallBimodule :=
  Module.Basis.ofEquivFun ((D.wallLeftEquiv hΛ).symm.trans (NilHecke.finTwoEquivProd R).symm)

/-- Definitional unfolding of `D.wallLeftBasis hΛ`. -/
lemma wallLeftBasis_def {Λ : R} (hΛ : D.demazure Λ = 1) : D.wallLeftBasis hΛ =
    Module.Basis.ofEquivFun ((D.wallLeftEquiv hΛ).symm.trans (NilHecke.finTwoEquivProd R).symm) :=
  (rfl)

/-- The `0`-th vector of `D.wallLeftBasis hΛ` is `D.wallTmul 1 1`. -/
@[simp, grind =] lemma wallLeftBasis_zero {Λ : R} (hΛ : D.demazure Λ = 1) :
    D.wallLeftBasis hΛ 0 = D.wallTmul 1 1 := by
  rw [wallLeftBasis_def, Module.Basis.coe_ofEquivFun]
  change D.wallLeftEquiv hΛ (NilHecke.finTwoEquivProd R (Pi.single 0 1)) = D.wallTmul 1 1
  rw [show NilHecke.finTwoEquivProd R (Pi.single 0 1) = (1, 0) by ext <;> simp,
    wallLeftEquiv_apply, one_smul, zero_smul, add_zero]

/-- The `1`-st vector of `D.wallLeftBasis hΛ` is `D.wallTmul 1 Λ`. -/
@[simp, grind =] lemma wallLeftBasis_one {Λ : R} (hΛ : D.demazure Λ = 1) :
    D.wallLeftBasis hΛ 1 = D.wallTmul 1 Λ := by
  rw [wallLeftBasis_def, Module.Basis.coe_ofEquivFun]
  change D.wallLeftEquiv hΛ (NilHecke.finTwoEquivProd R (Pi.single 1 1)) = D.wallTmul 1 Λ
  rw [show NilHecke.finTwoEquivProd R (Pi.single 1 1) = (0, 1) by ext <;> simp,
    wallLeftEquiv_apply, zero_smul, one_smul, zero_add]

/-- When `[Nontrivial R]` and `D.demazure Λ = 1`, `D.WallBimodule` has left `R`-rank `2`. -/
theorem finrank_wallBimodule_left [Nontrivial R] {Λ : R} (hΛ : D.demazure Λ = 1) :
    Module.finrank R D.WallBimodule = 2 := by
  rw [Module.finrank_eq_card_basis (D.wallLeftBasis hΛ), Fintype.card_fin]

private def wallRightCoordBilin (Λ : R) :
    R →ₗ[D.invariantSubring] R →ₗ[D.invariantSubring] R × R where
  toFun f := (LinearMap.mulLeft D.invariantSubring (remainderLinearMap D Λ f)).prod
    (LinearMap.mulLeft D.invariantSubring (D.demazure f))
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ Prod.ext
    (show remainderLinearMap D Λ (f₁ + f₂) * g = _ * g + _ * g by rw [map_add, add_mul])
    (show D.demazure (f₁ + f₂) * g = D.demazure f₁ * g + D.demazure f₂ * g by rw [map_add, add_mul])
  map_smul' p f := LinearMap.ext fun g ↦ Prod.ext
    (show remainderLinearMap D Λ (p • f) * g = (p : R) * (_ * g) by
      rw [map_smul]; exact mul_assoc (p : R) _ g)
    (show D.demazure ((p : R) * f) * g = (p : R) * (D.demazure f * g) by
      rw [D.demazure_mul_of_s_eq_left p.prop f, mul_assoc])

private def wallRightCoords (Λ : R) : D.WallBimodule →ₗ[Rᵐᵒᵖ] R × R where
  toFun := TensorProduct.lift (wallRightCoordBilin D Λ)
  map_add' := map_add _
  map_smul' b z := by
    let F : D.WallBimodule →ₗ[D.invariantSubring] R × R :=
      TensorProduct.lift (wallRightCoordBilin D Λ)
    exact D.wall_induction_on (P := fun z ↦ F (b • z) = b • F z) z
      (fun f g ↦ by
        rw [← op_unop b, op_smul_wallTmul]
        ext <;> dsimp [F, wallRightCoordBilin, remainderLinearMap] <;> exact (mul_assoc _ g _).symm)
      fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, smul_add, hx, hy]

private def prodOpLinearEquiv : (R × R) ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ × Rᵐᵒᵖ :=
  (opLinearEquiv Rᵐᵒᵖ).prodCongr (opLinearEquiv Rᵐᵒᵖ)

private def wallRightSpan (Λ : R) : (R × R) →ₗ[Rᵐᵒᵖ] D.WallBimodule :=
  ((LinearMap.toSpanSingleton Rᵐᵒᵖ D.WallBimodule (D.wallTmul 1 1)).coprod
    (LinearMap.toSpanSingleton Rᵐᵒᵖ D.WallBimodule (D.wallTmul Λ 1))).comp
      prodOpLinearEquiv.toLinearMap

/-- Explicit rank-two right `Rᵐᵒᵖ`-linear isomorphism `(R × R) ≃ₗ[Rᵐᵒᵖ] D.WallBimodule` when
`D.demazure Λ = 1`. -/
def wallRightEquiv {Λ : R} (hΛ : D.demazure Λ = 1) : (R × R) ≃ₗ[Rᵐᵒᵖ] D.WallBimodule :=
  LinearEquiv.ofLinearMap (wallRightSpan D Λ) (wallRightCoords D Λ)
    (LinearMap.ext fun z ↦ D.wall_induction_on z
      (fun f g ↦ by
        change op ((f - D.demazure f * Λ) * g) • D.wallTmul 1 1 +
            op (D.demazure f * g) • D.wallTmul Λ 1 = D.wallTmul f g
        rw [op_smul_wallTmul, op_smul_wallTmul, one_mul, one_mul,
          ← D.wallTmul_mul_invariant (D.sub_demazure_mul_mem_invariantSubring hΛ f) 1 g,
          ← D.wallTmul_mul_invariant (D.s_demazure f) Λ g, one_mul, ← add_wallTmul]; congr 1; ring)
      fun _ _ hx hy ↦ by simp only [map_add, LinearMap.comp_apply] at hx hy ⊢; rw [hx, hy])
    (LinearMap.ext fun p ↦ by
      change wallRightCoords D Λ (op p.1 • D.wallTmul 1 1 + op p.2 • D.wallTmul Λ 1) = p
      simp only [map_add, map_smul]
      change op p.1 • (((1 : R) - D.demazure 1 * Λ) * 1, D.demazure 1 * 1) +
          op p.2 • ((Λ - D.demazure Λ * Λ) * 1, D.demazure Λ * 1) = p
      rw [D.demazure_one, hΛ]; ext
      · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, op_smul_eq_mul, op_smul_eq_mul]; ring
      · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, op_smul_eq_mul, op_smul_eq_mul]; ring)

/-- Evaluation formula for `D.wallRightEquiv hΛ` on a pair `p : R × R`. -/
@[simp, grind =] lemma wallRightEquiv_apply {Λ : R} (hΛ : D.demazure Λ = 1) (p : R × R) :
    D.wallRightEquiv hΛ p = op p.1 • D.wallTmul 1 1 + op p.2 • D.wallTmul Λ 1 := (rfl)

/-- Inverse right coordinates of a pure tensor `D.wallTmul f g` under `D.wallRightEquiv hΛ`. -/
@[simp, grind =] lemma wallRightEquiv_symm_wallTmul {Λ : R} (hΛ : D.demazure Λ = 1) (f g : R) :
    (D.wallRightEquiv hΛ).symm (D.wallTmul f g) =
      ((f - D.demazure f * Λ) * g, D.demazure f * g) := (rfl)

/-- Unique right `R`-coordinate decomposition `z = op b₀ • (1 ⊗ 1) + op b₁ • (Λ ⊗ 1)`. -/
theorem existsUnique_wallRight_decomp {Λ : R} (hΛ : D.demazure Λ = 1) (z : D.WallBimodule) :
    ∃! p : R × R, z = op p.1 • D.wallTmul 1 1 + op p.2 • D.wallTmul Λ 1 :=
  ⟨(D.wallRightEquiv hΛ).symm z,
    by simpa only [wallRightEquiv_apply] using ((D.wallRightEquiv hΛ).apply_symm_apply z).symm,
    fun p hp ↦ (D.wallRightEquiv hΛ).injective <| by
      rw [(D.wallRightEquiv hΛ).apply_symm_apply, hp, wallRightEquiv_apply]⟩

/-- Explicit `Fin 2`-indexed right `Rᵐᵒᵖ`-basis `{1 ⊗ 1, Λ ⊗ 1}` of `D.WallBimodule`. -/
noncomputable def wallRightBasis {Λ : R} (hΛ : D.demazure Λ = 1) :
    Module.Basis (Fin 2) Rᵐᵒᵖ D.WallBimodule :=
  Module.Basis.ofEquivFun (((D.wallRightEquiv hΛ).symm.trans prodOpLinearEquiv).trans
    (NilHecke.finTwoEquivProd Rᵐᵒᵖ).symm)

/-- The `0`-th vector of `D.wallRightBasis hΛ` is `D.wallTmul 1 1`. -/
@[simp, grind =] lemma wallRightBasis_zero {Λ : R} (hΛ : D.demazure Λ = 1) :
    D.wallRightBasis hΛ 0 = D.wallTmul 1 1 := by
  dsimp only [wallRightBasis]; rw [Module.Basis.coe_ofEquivFun]
  refine (congrArg (D.wallRightEquiv hΛ) (show prodOpLinearEquiv.symm
    (NilHecke.finTwoEquivProd Rᵐᵒᵖ (Pi.single 0 1)) = (1, 0) by
      ext <;> simp [prodOpLinearEquiv])).trans (by simp)

/-- The `1`-st vector of `D.wallRightBasis hΛ` is `D.wallTmul Λ 1`. -/
@[simp, grind =] lemma wallRightBasis_one {Λ : R} (hΛ : D.demazure Λ = 1) :
    D.wallRightBasis hΛ 1 = D.wallTmul Λ 1 := by
  dsimp only [wallRightBasis]; rw [Module.Basis.coe_ofEquivFun]
  refine (congrArg (D.wallRightEquiv hΛ) (show prodOpLinearEquiv.symm
    (NilHecke.finTwoEquivProd Rᵐᵒᵖ (Pi.single 1 1)) = (0, 1) by
      ext <;> simp [prodOpLinearEquiv])).trans (by simp)

/-- When `[Nontrivial R]` and `D.demazure Λ = 1`, `D.WallBimodule` has right `Rᵐᵒᵖ`-rank `2`. -/
theorem finrank_wallBimodule_right [Nontrivial R] {Λ : R} (hΛ : D.demazure Λ = 1) :
    Module.finrank Rᵐᵒᵖ D.WallBimodule = 2 := by
  rw [Module.finrank_eq_card_basis (D.wallRightBasis hΛ), Fintype.card_fin]

private def bottSamelsonMidBilin (ψ : R →ₗ[D.invariantSubring] R) :
    D.WallBimodule →ₗ[D.invariantSubring] D.WallBimodule →ₗ[D.invariantSubring] D.WallBimodule :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g₁ ↦ TensorProduct.map
            (((LinearMap.mulLeft D.invariantSubring f).comp ψ).comp
              (LinearMap.mulLeft D.invariantSubring g₁)) LinearMap.id
          map_add' := fun g₁ g₁' ↦ D.wall_hom_ext fun g₂ h ↦
            show D.wallTmul (f * ψ ((g₁ + g₁') * g₂)) h =
                D.wallTmul (f * ψ (g₁ * g₂)) h + D.wallTmul (f * ψ (g₁' * g₂)) h by
              rw [add_mul, map_add, mul_add, add_wallTmul]
          map_smul' := fun p g₁ ↦ D.wall_hom_ext fun g₂ h ↦
            show D.wallTmul (f * ψ (((p : R) * g₁) * g₂)) h =
                p • D.wallTmul (f * ψ (g₁ * g₂)) h by
              rw [show ((p : R) * g₁) * g₂ = p • (g₁ * g₂) from mul_assoc (p : R) g₁ g₂, map_smul,
                invariant_smul_wallTmul]; exact congrArg (D.wallTmul · h)
                (mul_left_comm (p : R) f (ψ (g₁ * g₂))).symm }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g₁ ↦ D.wall_hom_ext fun g₂ h ↦
        show D.wallTmul ((f₁ + f₂) * ψ (g₁ * g₂)) h =
            D.wallTmul (f₁ * ψ (g₁ * g₂)) h + D.wallTmul (f₂ * ψ (g₁ * g₂)) h by
          rw [add_mul, add_wallTmul]
      map_smul' := fun p f ↦ LinearMap.ext fun g₁ ↦ D.wall_hom_ext fun g₂ h ↦
        show D.wallTmul (((p : R) * f) * ψ (g₁ * g₂)) h =
            p • D.wallTmul (f * ψ (g₁ * g₂)) h by rw [invariant_smul_wallTmul, mul_assoc] }

private lemma bottSamelsonMidBilin_balance (ψ : R →ₗ[D.invariantSubring] R) (r : R)
    (x y : D.WallBimodule) :
    bottSamelsonMidBilin D ψ (op r • x) y = bottSamelsonMidBilin D ψ x (r • y) :=
  D.wall_induction_on x (fun f g₁ ↦ D.wall_induction_on y
    (fun g₂ h ↦ by
      rw [op_smul_wallTmul, smul_wallTmul]
      exact congrArg (fun u ↦ D.wallTmul (f * ψ u) h) (mul_assoc g₁ r g₂))
    fun _ _ hy₁ hy₂ ↦ by simp only [smul_add, map_add, hy₁, hy₂])
    fun _ _ hx₁ hx₂ ↦ by simp only [smul_add, map_add, LinearMap.add_apply, hx₁, hx₂]

private def bottSamelsonMidMap (ψ : R →ₗ[D.invariantSubring] R) :
    D.TwoStepBottSamelson →ₗ[R] D.WallBimodule where
  toFun := TauCeti.BalancedTensorProduct.lift (bottSamelsonMidBilin D ψ)
    (bottSamelsonMidBilin_balance D ψ)
  map_add' := map_add _
  map_smul' a w := TauCeti.BalancedTensorProduct.lift_smul_left (A := R) R
    (bottSamelsonMidBilin D ψ) (bottSamelsonMidBilin_balance D ψ)
    (fun s x y ↦ D.wall_induction_on x (fun f g₁ ↦ D.wall_induction_on y
      (fun g₂ h ↦ show D.wallTmul ((s * f) * ψ (g₁ * g₂)) h = s • D.wallTmul (f * ψ (g₁ * g₂)) h by
        rw [smul_wallTmul, mul_assoc])
      fun _ _ hy₁ hy₂ ↦ by simp only [map_add, smul_add, hy₁, hy₂])
      fun _ _ hx₁ hx₂ ↦ by simp only [smul_add, map_add, LinearMap.add_apply, hx₁, hx₂]) a w

private lemma bottSamelsonMidMap_twoStepTmul (ψ : R →ₗ[D.invariantSubring] R) (f g₁ g₂ h : R) :
    bottSamelsonMidMap D ψ (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h)) =
      D.wallTmul (f * ψ (g₁ * g₂)) h :=
  TauCeti.BalancedTensorProduct.lift_tmul (bottSamelsonMidBilin D ψ)
    (bottSamelsonMidBilin_balance D ψ) (D.wallTmul f g₁) (D.wallTmul g₂ h)

private lemma bottSamelsonMidMap_op_smul (ψ : R →ₗ[D.invariantSubring] R) (b : R)
    (w : D.TwoStepBottSamelson) :
    bottSamelsonMidMap D ψ (op b • w) = op b • bottSamelsonMidMap D ψ w :=
  D.twoStep_induction_on w (fun x y ↦ D.wall_induction_on x (fun f g₁ ↦ D.wall_induction_on y
    (fun g₂ h ↦ by
      rw [op_smul_twoStepTmul, op_smul_wallTmul, bottSamelsonMidMap_twoStepTmul,
        bottSamelsonMidMap_twoStepTmul, op_smul_wallTmul])
    fun _ _ hy₁ hy₂ ↦ by rw [twoStepTmul_add, smul_add, map_add, map_add, smul_add, hy₁, hy₂])
    fun _ _ hx₁ hx₂ ↦ by rw [add_twoStepTmul, smul_add, map_add, map_add, smul_add, hx₁, hx₂])
    fun _ _ hu hv ↦ by rw [smul_add, map_add, map_add, smul_add, hu, hv]

/-- First quadratic Bott–Samelson `(R, R)`-bimodule projection. -/
def bottSamelsonProjOne : D.TwoStepBottSamelson →ₗ[R] D.WallBimodule :=
  bottSamelsonMidMap D D.demazureLinearMap

/-- Action of `D.bottSamelsonProjOne` on nested pure tensors. -/
@[simp, grind =] lemma bottSamelsonProjOne_twoStepTmul (f g₁ g₂ h : R) :
    D.bottSamelsonProjOne (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h)) =
      D.wallTmul (f * D.demazure (g₁ * g₂)) h :=
  bottSamelsonMidMap_twoStepTmul D D.demazureLinearMap f g₁ g₂ h

/-- Outer right `Rᵐᵒᵖ`-equivariance of `D.bottSamelsonProjOne`. -/
@[simp, grind =] lemma bottSamelsonProjOne_op_smul (b : R) (w : D.TwoStepBottSamelson) :
    D.bottSamelsonProjOne (op b • w) = op b • D.bottSamelsonProjOne w :=
  bottSamelsonMidMap_op_smul D D.demazureLinearMap b w

/-- Second quadratic Bott–Samelson `(R, R)`-bimodule projection. -/
def bottSamelsonProjTwo (Λ : R) : D.TwoStepBottSamelson →ₗ[R] D.WallBimodule :=
  bottSamelsonMidMap D (remainderLinearMap D Λ)

/-- Action of `D.bottSamelsonProjTwo Λ` on nested pure tensors. -/
@[simp, grind =] lemma bottSamelsonProjTwo_twoStepTmul (Λ f g₁ g₂ h : R) :
    D.bottSamelsonProjTwo Λ (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h)) =
      D.wallTmul (f * (g₁ * g₂ - D.demazure (g₁ * g₂) * Λ)) h :=
  bottSamelsonMidMap_twoStepTmul D (remainderLinearMap D Λ) f g₁ g₂ h

/-- Outer right `Rᵐᵒᵖ`-equivariance of `D.bottSamelsonProjTwo Λ`. -/
@[simp, grind =] lemma bottSamelsonProjTwo_op_smul (Λ b : R) (w : D.TwoStepBottSamelson) :
    D.bottSamelsonProjTwo Λ (op b • w) = op b • D.bottSamelsonProjTwo Λ w :=
  bottSamelsonMidMap_op_smul D (remainderLinearMap D Λ) b w

private def bottSamelsonInclAt (u₀ : R) : D.WallBimodule →ₗ[R] D.TwoStepBottSamelson :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun f ↦
        { toFun := fun h ↦ D.twoStepTmul (D.wallTmul f u₀) (D.wallTmul 1 h)
          map_add' := fun _ _ ↦ by rw [wallTmul_add, twoStepTmul_add]
          map_smul' := fun p h ↦ by
            change D.twoStepTmul (D.wallTmul f u₀) (D.wallTmul 1 ((p : R) * h)) = _
            rw [wallTmul_invariant_smul_right D p 1 h]
            exact TauCeti.BalancedTensorProduct.tmul_smul D.invariantSubring R p _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by dsimp; rw [add_wallTmul, add_twoStepTmul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        dsimp; rw [← smul_wallTmul, ← smul_twoStepTmul] }

private lemma bottSamelsonInclAt_op_smul (u₀ b : R) (z : D.WallBimodule) :
    bottSamelsonInclAt D u₀ (op b • z) = op b • bottSamelsonInclAt D u₀ z :=
  D.wall_induction_on z (fun f h ↦ by
      rw [op_smul_wallTmul]
      change D.twoStepTmul (D.wallTmul f u₀) (D.wallTmul 1 (h * b)) =
        op b • D.twoStepTmul (D.wallTmul f u₀) (D.wallTmul 1 h)
      rw [op_smul_twoStepTmul, op_smul_wallTmul])
    fun _ _ hx hy ↦ by simp only [smul_add, map_add, hx, hy]

/-- First Bott–Samelson `(R, R)`-bimodule inclusion sending `f ⊗ h ↦ (f ⊗ Λ) ⊗_R (1 ⊗ h)`. -/
def bottSamelsonInclOne (Λ : R) : D.WallBimodule →ₗ[R] D.TwoStepBottSamelson :=
  bottSamelsonInclAt D Λ

/-- Action of `D.bottSamelsonInclOne Λ` on a pure tensor `D.wallTmul f h`. -/
@[simp, grind =] lemma bottSamelsonInclOne_wallTmul (Λ f h : R) :
    D.bottSamelsonInclOne Λ (D.wallTmul f h) =
      D.twoStepTmul (D.wallTmul f Λ) (D.wallTmul 1 h) := (rfl)

/-- Outer right `Rᵐᵒᵖ`-equivariance of `D.bottSamelsonInclOne Λ`. -/
@[simp, grind =] lemma bottSamelsonInclOne_op_smul (Λ b : R) (z : D.WallBimodule) :
    D.bottSamelsonInclOne Λ (op b • z) = op b • D.bottSamelsonInclOne Λ z :=
  bottSamelsonInclAt_op_smul D Λ b z

/-- Second Bott–Samelson `(R, R)`-bimodule inclusion sending `f ⊗ h ↦ (f ⊗ 1) ⊗_R (1 ⊗ h)`. -/
def bottSamelsonInclTwo : D.WallBimodule →ₗ[R] D.TwoStepBottSamelson := bottSamelsonInclAt D 1

/-- Action of `D.bottSamelsonInclTwo` on a pure tensor `D.wallTmul f h`. -/
@[simp, grind =] lemma bottSamelsonInclTwo_wallTmul (f h : R) :
    D.bottSamelsonInclTwo (D.wallTmul f h) =
      D.twoStepTmul (D.wallTmul f 1) (D.wallTmul 1 h) := (rfl)

/-- Outer right `Rᵐᵒᵖ`-equivariance of `D.bottSamelsonInclTwo`. -/
@[simp, grind =] lemma bottSamelsonInclTwo_op_smul (b : R) (z : D.WallBimodule) :
    D.bottSamelsonInclTwo (op b • z) = op b • D.bottSamelsonInclTwo z :=
  bottSamelsonInclAt_op_smul D 1 b z

/-- Characteristic-free quadratic Bott–Samelson `(R, R)`-bimodule decomposition
`B_D ⊗_R B_D ≃ₗ[R] B_D × B_D` when `D.demazure Λ = 1`. -/
def bottSamelsonSplitEquiv {Λ : R} (hΛ : D.demazure Λ = 1) :
    D.TwoStepBottSamelson ≃ₗ[R] D.WallBimodule × D.WallBimodule :=
  LinearEquiv.ofLinearMap (D.bottSamelsonProjOne.prod (D.bottSamelsonProjTwo Λ))
    ((D.bottSamelsonInclOne Λ).coprod D.bottSamelsonInclTwo)
    (LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
      (by
        change D.bottSamelsonProjOne (D.bottSamelsonInclOne Λ u + D.bottSamelsonInclTwo v) = u
        rw [map_add, D.wall_induction_on
            (P := fun x ↦ D.bottSamelsonProjOne (D.bottSamelsonInclOne Λ x) = x) u
            (fun _ _ ↦ by simp [hΛ]) fun _ _ hx hy ↦ by simp only [map_add, hx, hy],
          D.wall_induction_on (P := fun y ↦ D.bottSamelsonProjOne (D.bottSamelsonInclTwo y) = 0) v
            (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by simp only [map_add, hx, hy, add_zero], add_zero])
      (by
        change D.bottSamelsonProjTwo Λ (D.bottSamelsonInclOne Λ u + D.bottSamelsonInclTwo v) = v
        rw [map_add, D.wall_induction_on
            (P := fun x ↦ D.bottSamelsonProjTwo Λ (D.bottSamelsonInclOne Λ x) = 0) u
            (fun _ _ ↦ by simp [hΛ]) fun _ _ hx hy ↦ by simp only [map_add, hx, hy, add_zero],
          D.wall_induction_on (P := fun y ↦ D.bottSamelsonProjTwo Λ (D.bottSamelsonInclTwo y) = y) v
            (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by simp only [map_add, hx, hy], zero_add]))
    (D.twoStep_left_hom_ext fun f g₁ g₂ h ↦ by
      change D.bottSamelsonInclOne Λ
          (D.bottSamelsonProjOne (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h))) +
        D.bottSamelsonInclTwo
          (D.bottSamelsonProjTwo Λ (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h))) = _
      rw [bottSamelsonProjOne_twoStepTmul, bottSamelsonProjTwo_twoStepTmul,
        bottSamelsonInclOne_wallTmul, bottSamelsonInclTwo_wallTmul,
        D.twoStepTmul_wallTmul_balance f g₁ g₂ h,
        D.wallTmul_mul_invariant (D.s_demazure (g₁ * g₂)) f Λ,
        D.wallTmul_mul_invariant (D.sub_demazure_mul_mem_invariantSubring hΛ (g₁ * g₂)) f 1,
        ← add_twoStepTmul, ← wallTmul_add]; congr 2; ring)

/-- Componentwise evaluation of `D.bottSamelsonSplitEquiv hΛ`. -/
lemma bottSamelsonSplitEquiv_apply {Λ : R} (hΛ : D.demazure Λ = 1) (w : D.TwoStepBottSamelson) :
    D.bottSamelsonSplitEquiv hΛ w = (D.bottSamelsonProjOne w, D.bottSamelsonProjTwo Λ w) := (rfl)

/-- Action of `D.bottSamelsonSplitEquiv hΛ` on nested pure tensors. -/
@[simp, grind =] lemma bottSamelsonSplitEquiv_twoStepTmul {Λ : R} (hΛ : D.demazure Λ = 1)
    (f g₁ g₂ h : R) :
    D.bottSamelsonSplitEquiv hΛ (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h)) =
      (D.wallTmul (f * D.demazure (g₁ * g₂)) h,
        D.wallTmul (f * (g₁ * g₂ - D.demazure (g₁ * g₂) * Λ)) h) := by
  rw [bottSamelsonSplitEquiv_apply, bottSamelsonProjOne_twoStepTmul,
    bottSamelsonProjTwo_twoStepTmul]

/-- Evaluation of `(D.bottSamelsonSplitEquiv hΛ).symm` on a pair of wall bimodule elements. -/
@[simp, grind =] lemma bottSamelsonSplitEquiv_symm_apply {Λ : R} (hΛ : D.demazure Λ = 1)
    (p : D.WallBimodule × D.WallBimodule) :
    (D.bottSamelsonSplitEquiv hΛ).symm p =
      D.bottSamelsonInclOne Λ p.1 + D.bottSamelsonInclTwo p.2 := (rfl)

/-- Outer right `Rᵐᵒᵖ`-equivariance of `NilHecke.DemazureOperator.bottSamelsonSplitEquiv`. -/
@[simp, grind =] theorem bottSamelsonSplitEquiv_op_smul {Λ : R} (hΛ : D.demazure Λ = 1) (b : R)
    (w : D.TwoStepBottSamelson) :
    D.bottSamelsonSplitEquiv hΛ (op b • w) = op b • D.bottSamelsonSplitEquiv hΛ w :=
  Prod.ext (D.bottSamelsonProjOne_op_smul b w) (D.bottSamelsonProjTwo_op_smul Λ b w)

/-- Outer right `Rᵐᵒᵖ`-equivariance of `(D.bottSamelsonSplitEquiv hΛ).symm`. -/
@[grind =] lemma bottSamelsonSplitEquiv_symm_op_smul {Λ : R} (hΛ : D.demazure Λ = 1) (b : R)
    (p : D.WallBimodule × D.WallBimodule) :
    (D.bottSamelsonSplitEquiv hΛ).symm (op b • p) =
      op b • (D.bottSamelsonSplitEquiv hΛ).symm p := by simp [smul_add]

/-- `D.bottSamelsonSplitEquiv hΛ` is an `(R, R)`-bimodule homomorphism. -/
instance instIsWallBimoduleHomBottSamelsonSplit {Λ : R} (hΛ : D.demazure Λ = 1) :
    IsWallBimoduleHom (D.bottSamelsonSplitEquiv hΛ).toLinearMap :=
  ⟨D.bottSamelsonSplitEquiv_op_smul hΛ⟩

/-- `(D.bottSamelsonSplitEquiv hΛ).symm` is an `(R, R)`-bimodule homomorphism. -/
instance instIsWallBimoduleHomBottSamelsonSplitSymm {Λ : R} (hΛ : D.demazure Λ = 1) :
    IsWallBimoduleHom (D.bottSamelsonSplitEquiv hΛ).symm.toLinearMap :=
  ⟨D.bottSamelsonSplitEquiv_symm_op_smul hΛ⟩

/-- Unconditional `R`-linear isomorphism `Hom_{R-R}(B_D, R) ≃ₗ[R] R` via evaluation at `1 ⊗ 1`. -/
def homWallToRingEquiv : wallBimoduleHomSubmodule R D.WallBimodule R ≃ₗ[R] R where
  toFun φ := φ.1 (D.wallTmul 1 1)
  invFun c := ⟨c • D.mulHom, (mem_wallBimoduleHomSubmodule_iff (c • D.mulHom)).2
    (IsWallBimoduleHom.map_op_smul (φ := c • D.mulHom))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| D.wall_left_hom_ext fun g ↦ by
    rw [LinearMap.smul_apply, mulHom_wallTmul, one_mul,
      show D.wallTmul 1 g = op g • D.wallTmul 1 1 by rw [op_smul_wallTmul, one_mul],
      ((mem_wallBimoduleHomSubmodule_iff φ.1).1 φ.2) g (D.wallTmul 1 1)]; rfl
  right_inv c := by change c * D.mulHom (D.wallTmul 1 1) = c; rw [mulHom_wallTmul, mul_one, mul_one]

/-- Evaluation of `D.homWallToRingEquiv` at `φ` is `φ.1 (D.wallTmul 1 1)`. -/
@[simp, grind =] lemma homWallToRingEquiv_apply (φ : wallBimoduleHomSubmodule R D.WallBimodule R) :
    D.homWallToRingEquiv φ = φ.1 (D.wallTmul 1 1) := (rfl)

/-- The inverse `D.homWallToRingEquiv.symm` sends `c : R` to `c • D.mulHom`. -/
@[simp, grind =] lemma homWallToRingEquiv_symm_apply (c : R) :
    (D.homWallToRingEquiv.symm c).1 = c • D.mulHom := (rfl)

/-- When `[Nontrivial R]`, `Hom_{R-R}(B_D, R)` is free of rank `1` over `R`. -/
theorem finrank_homWallToRing [Nontrivial R] :
    Module.finrank R (wallBimoduleHomSubmodule R D.WallBimodule R) = 1 := by
  rw [LinearEquiv.finrank_eq D.homWallToRingEquiv, Module.finrank_self]

private lemma op_Lambda_smul_wallLeftEquiv {Λ : R} (hΛ : D.demazure Λ = 1) (a₀ a₁ : R) :
    op Λ • D.wallLeftEquiv hΛ (a₀, a₁) =
      D.wallLeftEquiv hΛ (-(a₁ * Λ * D.s Λ), a₀ + a₁ * (Λ + D.s Λ)) := by
  rw [wallLeftEquiv_apply, smul_add, smul_comm (op Λ) a₀, smul_comm (op Λ) a₁, op_smul_wallTmul,
    op_smul_wallTmul, one_mul, D.wallTmul_one_mul_self Λ, smul_add, ← mul_smul, ← mul_smul,
    wallLeftEquiv_apply, show -(a₁ * Λ * D.s Λ) = a₁ * -(Λ * D.s Λ) by ring, add_smul]; abel

/-- When `D.demazure Λ = 1`, `D.twistedDiag Λ` is `R`-central in `D.WallBimodule`. -/
theorem smul_twistedDiag_eq_op_smul {Λ : R} (hΛ : D.demazure Λ = 1) (r : R) :
    r • D.twistedDiag Λ = op r • D.twistedDiag Λ := by
  have hL : Λ • D.twistedDiag Λ = op Λ • D.twistedDiag Λ := by
    rw [show D.twistedDiag Λ = D.wallLeftEquiv hΛ (-D.s Λ, 1) by
      rw [wallLeftEquiv_apply, one_smul, D.twistedDiag_eq_smul_add Λ],
      ← map_smul, op_Lambda_smul_wallLeftEquiv D hΛ (-D.s Λ) 1]; congr 1; ext <;> dsimp <;> ring
  rw [show r = (r - D.demazure r * Λ) + D.demazure r * Λ by ring, add_smul, mul_smul, op_add,
    add_smul, op_mul, mul_comm (op Λ) (op (D.demazure r)), mul_smul,
    D.invariant_smul_eq_op_smul (D.sub_demazure_mul_mem_invariantSubring hΛ r),
    D.invariant_smul_eq_op_smul (D.s_demazure r), hL]

/-- Exact coordinate characterization of `R`-central elements of `D.WallBimodule`. -/
theorem central_wallBimodule_iff_eq_snd_smul {Λ : R} (hΛ : D.demazure Λ = 1)
    (z : D.WallBimodule) :
    (∀ r : R, r • z = op r • z) ↔ z = ((D.wallLeftEquiv hΛ).symm z).2 • D.twistedDiag Λ := by
  refine ⟨fun hz ↦ ?_, fun hz r ↦ ?_⟩
  · set p := (D.wallLeftEquiv hΛ).symm z
    have hzp : z = D.wallLeftEquiv hΛ (p.1, p.2) := ((D.wallLeftEquiv hΛ).apply_symm_apply z).symm
    have hL := hz Λ; rw [hzp, ← map_smul, op_Lambda_smul_wallLeftEquiv D hΛ p.1 p.2] at hL
    have h2 : Λ * p.2 = p.1 + p.2 * (Λ + D.s Λ) :=
      congrArg Prod.snd ((D.wallLeftEquiv hΛ).injective hL)
    have hp1 : p.1 = p.2 * -D.s Λ := sub_eq_zero.mp <| by
      rw [show p.1 - p.2 * -D.s Λ = p.1 + p.2 * (Λ + D.s Λ) - Λ * p.2 by ring, ← h2, sub_self]
    rw [hzp, wallLeftEquiv_apply, hp1, D.twistedDiag_eq_smul_add Λ, smul_add, mul_smul]
  · rw [hz, smul_comm r, smul_comm (op r), D.smul_twistedDiag_eq_op_smul hΛ r]

/-- When `D.demazure Λ = 1`, `∀ r : R, r • z = op r • z` iff `∃ c : R, z = c • D.twistedDiag Λ`. -/
theorem central_wallBimodule_iff {Λ : R} (hΛ : D.demazure Λ = 1) (z : D.WallBimodule) :
    (∀ r : R, r • z = op r • z) ↔ ∃ c : R, z = c • D.twistedDiag Λ := by
  rw [D.central_wallBimodule_iff_eq_snd_smul hΛ z]
  refine ⟨fun hz ↦ ⟨((D.wallLeftEquiv hΛ).symm z).2, hz⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  rw [hc, map_smul, wallLeftEquiv_symm_twistedDiag, Prod.smul_snd, smul_eq_mul, mul_one]

/-- Uniqueness of the `R`-central scalar coordinate `z = c • D.twistedDiag Λ`. -/
theorem existsUnique_eq_smul_twistedDiag_of_central {Λ : R} (hΛ : D.demazure Λ = 1)
    {z : D.WallBimodule} (hz : ∀ r : R, r • z = op r • z) : ∃! c : R, z = c • D.twistedDiag Λ :=
  ⟨((D.wallLeftEquiv hΛ).symm z).2, (D.central_wallBimodule_iff_eq_snd_smul hΛ z).1 hz,
    fun _ hc ↦ by
      simpa only [map_smul, wallLeftEquiv_symm_twistedDiag, Prod.smul_snd, smul_eq_mul, mul_one]
        using (congrArg (fun x ↦ ((D.wallLeftEquiv hΛ).symm x).2) hc).symm⟩

/-- Canonical left `R`-linear map `R →ₗ[R] D.WallBimodule` sending `r ↦ r • D.twistedDiag Λ`. -/
def twistedDiagHom (Λ : R) : R →ₗ[R] D.WallBimodule :=
  LinearMap.toSpanSingleton R D.WallBimodule (D.twistedDiag Λ)

/-- Definitional unfolding of `D.twistedDiagHom Λ`. -/
lemma twistedDiagHom_def (Λ : R) :
    D.twistedDiagHom Λ = LinearMap.toSpanSingleton R D.WallBimodule (D.twistedDiag Λ) := (rfl)

/-- Evaluation of `D.twistedDiagHom Λ` at `r : R` is `r • D.twistedDiag Λ`. -/
@[simp, grind =] lemma twistedDiagHom_apply (Λ r : R) :
    D.twistedDiagHom Λ r = r • D.twistedDiag Λ := (rfl)

/-- When `D.demazure Λ = 1`, `D.twistedDiagHom Λ` is an `(R, R)`-bimodule homomorphism. -/
theorem isWallBimoduleHom_twistedDiagHom {Λ : R} (hΛ : D.demazure Λ = 1) :
    IsWallBimoduleHom (D.twistedDiagHom Λ) := ⟨fun r x ↦ by
  rw [op_smul_eq_mul, twistedDiagHom_apply, twistedDiagHom_apply, mul_smul,
    D.smul_twistedDiag_eq_op_smul hΛ r, smul_comm x (op r)]⟩

/-- Explicit `R`-linear isomorphism `Hom_{R-R}(R, B_D) ≃ₗ[R] R` when `D.demazure Λ = 1`. -/
def homRingToWallEquiv {Λ : R} (hΛ : D.demazure Λ = 1) :
    wallBimoduleHomSubmodule R R D.WallBimodule ≃ₗ[R] R where
  toFun η := ((D.wallLeftEquiv hΛ).symm (η.1 1)).2
  invFun c := ⟨c • D.twistedDiagHom Λ, by
    have _ : IsWallBimoduleHom (D.twistedDiagHom Λ) := D.isWallBimoduleHom_twistedDiagHom hΛ
    exact (mem_wallBimoduleHomSubmodule_iff (c • D.twistedDiagHom Λ)).2
      (IsWallBimoduleHom.map_op_smul (φ := c • D.twistedDiagHom Λ))⟩
  map_add' η₁ η₂ := by
    change ((D.wallLeftEquiv hΛ).symm (η₁.1 1 + η₂.1 1)).2 = _; rw [map_add, Prod.snd_add]
  map_smul' a η := by
    change ((D.wallLeftEquiv hΛ).symm (a • η.1 1)).2 = a • _; rw [map_smul, Prod.smul_snd]
  left_inv η := Subtype.ext <| LinearMap.ext fun r ↦ by
    have hcent : ∀ s : R, s • η.1 1 = op s • η.1 1 := fun s ↦ by
      rw [← η.1.map_smul s 1, show s • (1 : R) = op s • (1 : R) from mul_comm s 1,
        ((mem_wallBimoduleHomSubmodule_iff η.1).1 η.2) s 1]
    rw [LinearMap.smul_apply, twistedDiagHom_apply, smul_comm _ r,
      ← (D.central_wallBimodule_iff_eq_snd_smul hΛ (η.1 1)).1 hcent, ← η.1.map_smul r 1,
      smul_eq_mul, mul_one]
  right_inv c := by
    change ((D.wallLeftEquiv hΛ).symm ((c • D.twistedDiagHom Λ) 1)).2 = c
    rw [LinearMap.smul_apply, twistedDiagHom_apply, one_smul, map_smul,
      wallLeftEquiv_symm_twistedDiag, Prod.smul_snd, smul_eq_mul, mul_one]

/-- Evaluation of `D.homRingToWallEquiv hΛ` extracts the second left coordinate of `η.1 1`. -/
@[simp, grind =] lemma homRingToWallEquiv_apply {Λ : R} (hΛ : D.demazure Λ = 1)
    (η : wallBimoduleHomSubmodule R R D.WallBimodule) :
    D.homRingToWallEquiv hΛ η = ((D.wallLeftEquiv hΛ).symm (η.1 1)).2 := (rfl)

/-- The inverse `(D.homRingToWallEquiv hΛ).symm` sends `c : R` to `c • D.twistedDiagHom Λ`. -/
@[simp, grind =] lemma homRingToWallEquiv_symm_apply {Λ : R} (hΛ : D.demazure Λ = 1) (c : R) :
    ((D.homRingToWallEquiv hΛ).symm c).1 = c • D.twistedDiagHom Λ := (rfl)

/-- When `[Nontrivial R]` and `D.demazure Λ = 1`, `Hom_{R-R}(R, B_D)` has rank `1` over `R`. -/
theorem finrank_homRingToWall [Nontrivial R] {Λ : R} (hΛ : D.demazure Λ = 1) :
    Module.finrank R (wallBimoduleHomSubmodule R R D.WallBimodule) = 1 := by
  rw [LinearEquiv.finrank_eq (D.homRingToWallEquiv hΛ), Module.finrank_self]
end CoreBimodules

section GradedDegreeTracking
variable {k R : Type*} [CommRing k] [CommRing R] [Module k R] (D : DemazureOperator R)

/-- Homogeneous degree-`n` additive subgroup of `D.WallBimodule` for `𝒜 : ℤ → Submodule k R`. -/
def wallDegreeSubgroup (𝒜 : ℤ → Submodule k R) (n : ℤ) : AddSubgroup D.WallBimodule :=
  AddSubgroup.closure {z : D.WallBimodule | ∃ (p q : ℤ) (f g : R),
    f ∈ 𝒜 p ∧ g ∈ 𝒜 q ∧ p + q = n ∧ z = D.wallTmul f g}

/-- Definitional unfolding of `D.wallDegreeSubgroup 𝒜 n`. -/
lemma wallDegreeSubgroup_def (𝒜 : ℤ → Submodule k R) (n : ℤ) :
    D.wallDegreeSubgroup 𝒜 n = AddSubgroup.closure {z : D.WallBimodule | ∃ (p q : ℤ) (f g : R),
      f ∈ 𝒜 p ∧ g ∈ 𝒜 q ∧ p + q = n ∧ z = D.wallTmul f g} := (rfl)

/-- Pure tensors of homogeneous elements of degrees `p` and `q` have degree `p + q`. -/
theorem wallTmul_mem_wallDegreeSubgroup {𝒜 : ℤ → Submodule k R} {p q : ℤ} {f g : R}
    (hf : f ∈ 𝒜 p) (hg : g ∈ 𝒜 q) : D.wallTmul f g ∈ D.wallDegreeSubgroup 𝒜 (p + q) :=
  AddSubgroup.subset_closure ⟨p, q, f, g, hf, hg, rfl, rfl⟩

/-- Left multiplication by `a ∈ 𝒜 d` shifts `D.wallDegreeSubgroup 𝒜` by `+ d`. -/
theorem smul_mem_wallDegreeSubgroup {𝒜 : ℤ → Submodule k R} [SetLike.GradedMul 𝒜]
    {d n : ℤ} {a : R} {z : D.WallBimodule} (ha : a ∈ 𝒜 d) (hz : z ∈ D.wallDegreeSubgroup 𝒜 n) :
    a • z ∈ D.wallDegreeSubgroup 𝒜 (d + n) :=
  (AddSubgroup.closure_le (K := (D.wallDegreeSubgroup 𝒜 (d + n)).comap
    (DistribSMul.toAddMonoidHom D.WallBimodule a))).2 (by
      rintro _ ⟨p, q, f, g, hf, hg, rfl, rfl⟩
      change a • D.wallTmul f g ∈ D.wallDegreeSubgroup 𝒜 (d + (p + q))
      rw [smul_wallTmul, ← add_assoc]
      exact D.wallTmul_mem_wallDegreeSubgroup (SetLike.GradedMul.mul_mem ha hf) hg) hz

/-- Right multiplication by `op b` (`b ∈ 𝒜 d`) shifts `D.wallDegreeSubgroup 𝒜` by `+ d`. -/
theorem op_smul_mem_wallDegreeSubgroup {𝒜 : ℤ → Submodule k R} [SetLike.GradedMul 𝒜]
    {n d : ℤ} {z : D.WallBimodule} {b : R} (hz : z ∈ D.wallDegreeSubgroup 𝒜 n) (hb : b ∈ 𝒜 d) :
    op b • z ∈ D.wallDegreeSubgroup 𝒜 (n + d) :=
  (AddSubgroup.closure_le (K := (D.wallDegreeSubgroup 𝒜 (n + d)).comap
    (DistribSMul.toAddMonoidHom D.WallBimodule (op b)))).2 (by
      rintro _ ⟨p, q, f, g, hf, hg, rfl, rfl⟩
      change op b • D.wallTmul f g ∈ D.wallDegreeSubgroup 𝒜 (p + q + d)
      rw [op_smul_wallTmul, add_assoc]
      exact D.wallTmul_mem_wallDegreeSubgroup hf (SetLike.GradedMul.mul_mem hg hb)) hz

/-- The multiplication map `D.mulHom` preserves homogeneous degree. -/
theorem mulHom_mem_graded {𝒜 : ℤ → Submodule k R} [SetLike.GradedMul 𝒜] {n : ℤ}
    {z : D.WallBimodule} (hz : z ∈ D.wallDegreeSubgroup 𝒜 n) : D.mulHom z ∈ 𝒜 n := by
  refine (AddSubgroup.closure_le (K := (𝒜 n).toAddSubgroup.comap D.mulHom.toAddMonoidHom)).2 ?_ hz
  rintro _ ⟨_, _, _, _, hf, hg, rfl, rfl⟩; exact SetLike.GradedMul.mul_mem hf hg

/-- When `D.s` preserves degree and `Λ ∈ 𝒜 2`, `D.twistedDiag Λ` lies in degree `2`. -/
theorem twistedDiag_mem_wallDegreeSubgroup {𝒜 : ℤ → Submodule k R} [SetLike.GradedOne 𝒜]
    (hs : ∀ n (x : R), x ∈ 𝒜 n → D.s x ∈ 𝒜 n) {Λ : R} (hΛ₂ : Λ ∈ 𝒜 2) :
    D.twistedDiag Λ ∈ D.wallDegreeSubgroup 𝒜 2 :=
  AddSubgroup.sub_mem _
    (by simpa only [add_zero] using D.wallTmul_mem_wallDegreeSubgroup hΛ₂ SetLike.GradedOne.one_mem)
    (by simpa only [zero_add] using
      D.wallTmul_mem_wallDegreeSubgroup SetLike.GradedOne.one_mem (hs 2 Λ hΛ₂))

/-- Homogeneous degree-`n` additive subgroup of `D.TwoStepBottSamelson`. -/
def twoStepDegreeSubgroup (𝒜 : ℤ → Submodule k R) (n : ℤ) : AddSubgroup D.TwoStepBottSamelson :=
  AddSubgroup.closure {w : D.TwoStepBottSamelson | ∃ (p q : ℤ) (x y : D.WallBimodule),
    x ∈ D.wallDegreeSubgroup 𝒜 p ∧ y ∈ D.wallDegreeSubgroup 𝒜 q ∧ p + q = n ∧ w = D.twoStepTmul x y}

/-- Definitional unfolding of `D.twoStepDegreeSubgroup 𝒜 n`. -/
lemma twoStepDegreeSubgroup_def (𝒜 : ℤ → Submodule k R) (n : ℤ) :
    D.twoStepDegreeSubgroup 𝒜 n = AddSubgroup.closure
      {w : D.TwoStepBottSamelson | ∃ (p q : ℤ) (x y : D.WallBimodule),
        x ∈ D.wallDegreeSubgroup 𝒜 p ∧ y ∈ D.wallDegreeSubgroup 𝒜 q ∧
          p + q = n ∧ w = D.twoStepTmul x y} := (rfl)

/-- Balanced tensors of homogeneous wall elements of degrees `p` and `q` have degree `p + q`. -/
theorem twoStepTmul_mem_twoStepDegreeSubgroup {𝒜 : ℤ → Submodule k R} {p q : ℤ}
    {x y : D.WallBimodule} (hx : x ∈ D.wallDegreeSubgroup 𝒜 p)
    (hy : y ∈ D.wallDegreeSubgroup 𝒜 q) :
    D.twoStepTmul x y ∈ D.twoStepDegreeSubgroup 𝒜 (p + q) :=
  AddSubgroup.subset_closure ⟨p, q, x, y, hx, hy, rfl, rfl⟩

private lemma map_twoStep_mem_wallDegreeSubgroup {𝒜 : ℤ → Submodule k R}
    (F : D.TwoStepBottSamelson →ₗ[R] D.WallBimodule) (d : ℤ)
    (hF : ∀ {p₁ q₁ p₂ q₂ : ℤ} {f g₁ g₂ h : R},
      f ∈ 𝒜 p₁ → g₁ ∈ 𝒜 q₁ → g₂ ∈ 𝒜 p₂ → h ∈ 𝒜 q₂ →
        F (D.twoStepTmul (D.wallTmul f g₁) (D.wallTmul g₂ h)) ∈
          D.wallDegreeSubgroup 𝒜 (p₁ + q₁ + (p₂ + q₂) + d))
    {n : ℤ} {w : D.TwoStepBottSamelson} (hw : w ∈ D.twoStepDegreeSubgroup 𝒜 n) :
    F w ∈ D.wallDegreeSubgroup 𝒜 (n + d) := by
  refine (AddSubgroup.closure_le (K := (D.wallDegreeSubgroup 𝒜 (n + d)).comap F.toAddMonoidHom)).2
    ?_ (by rwa [twoStepDegreeSubgroup_def] at hw)
  rintro _ ⟨p, q, x, y, hx, hy, rfl, rfl⟩
  let L : D.WallBimodule →+ D.WallBimodule :=
    { toFun := fun x' ↦ F (D.twoStepTmul x' y), map_zero' := by rw [zero_twoStepTmul, map_zero],
      map_add' := fun _ _ ↦ by rw [add_twoStepTmul, map_add] }
  refine (AddSubgroup.closure_le (K := (D.wallDegreeSubgroup 𝒜 (p + q + d)).comap L)).2 ?_
    (by rwa [wallDegreeSubgroup_def] at hx)
  rintro _ ⟨p₁, q₁, f, g₁, hf, hg₁, rfl, rfl⟩
  let Rmap : D.WallBimodule →+ D.WallBimodule :=
    { toFun := fun y' ↦ F (D.twoStepTmul (D.wallTmul f g₁) y'),
      map_zero' := by rw [twoStepTmul_zero, map_zero],
      map_add' := fun _ _ ↦ by rw [twoStepTmul_add, map_add] }
  refine (AddSubgroup.closure_le
    (K := (D.wallDegreeSubgroup 𝒜 (p₁ + q₁ + q + d)).comap Rmap)).2 ?_
    (by rwa [wallDegreeSubgroup_def] at hy)
  rintro _ ⟨p₂, q₂, g₂, h, hg₂, hh, rfl, rfl⟩; exact hF hf hg₁ hg₂ hh

/-- When `D.demazure` shifts degrees by `-2`, `D.bottSamelsonProjOne` has degree `-2`. -/
theorem bottSamelsonProjOne_mem_wallDegreeSubgroup {𝒜 : ℤ → Submodule k R} [SetLike.GradedMul 𝒜]
    (hdem : ∀ m (x : R), x ∈ 𝒜 m → D.demazure x ∈ 𝒜 (m - 2)) {n : ℤ}
    {w : D.TwoStepBottSamelson} (hw : w ∈ D.twoStepDegreeSubgroup 𝒜 n) :
    D.bottSamelsonProjOne w ∈ D.wallDegreeSubgroup 𝒜 (n - 2) :=
  map_twoStep_mem_wallDegreeSubgroup D D.bottSamelsonProjOne (-2)
    (fun {p₁ q₁ p₂ q₂ _ _ _ _} hf hg₁ hg₂ hh ↦ by
      rw [bottSamelsonProjOne_twoStepTmul,
        show p₁ + q₁ + (p₂ + q₂) + -2 = p₁ + (q₁ + p₂ - 2) + q₂ by omega]
      exact D.wallTmul_mem_wallDegreeSubgroup
        (SetLike.GradedMul.mul_mem hf (hdem _ _ (SetLike.GradedMul.mul_mem hg₁ hg₂))) hh) hw

/-- When `D.demazure` shifts degrees by `-2` and `Λ ∈ 𝒜 2`, `D.bottSamelsonProjTwo Λ` has
degree `0`. -/
theorem bottSamelsonProjTwo_mem_wallDegreeSubgroup {𝒜 : ℤ → Submodule k R} [SetLike.GradedMul 𝒜]
    (hdem : ∀ m (x : R), x ∈ 𝒜 m → D.demazure x ∈ 𝒜 (m - 2)) {Λ : R} (hΛ₂ : Λ ∈ 𝒜 2) {n : ℤ}
    {w : D.TwoStepBottSamelson} (hw : w ∈ D.twoStepDegreeSubgroup 𝒜 n) :
    D.bottSamelsonProjTwo Λ w ∈ D.wallDegreeSubgroup 𝒜 n := by
  simpa only [add_zero] using map_twoStep_mem_wallDegreeSubgroup D (D.bottSamelsonProjTwo Λ) 0
    (fun {p₁ q₁ p₂ q₂ _ g₁ g₂ _} hf hg₁ hg₂ hh ↦ by
      rw [bottSamelsonProjTwo_twoStepTmul,
        show p₁ + q₁ + (p₂ + q₂) + 0 = p₁ + (q₁ + p₂) + q₂ by omega]
      have hgg := SetLike.GradedMul.mul_mem hg₁ hg₂
      have hdΛ := SetLike.GradedMul.mul_mem (hdem (q₁ + p₂) (g₁ * g₂) hgg) hΛ₂
      rw [show q₁ + p₂ - 2 + 2 = q₁ + p₂ by omega] at hdΛ
      exact D.wallTmul_mem_wallDegreeSubgroup
        (SetLike.GradedMul.mul_mem hf (Submodule.sub_mem _ hgg hdΛ)) hh) hw

private lemma bottSamelsonInclAt_mem_twoStepDegreeSubgroup {𝒜 : ℤ → Submodule k R}
    [SetLike.GradedOne 𝒜] {u₀ : R} {d n : ℤ} (hu₀ : u₀ ∈ 𝒜 d) {z : D.WallBimodule}
    (hz : z ∈ D.wallDegreeSubgroup 𝒜 n) :
    bottSamelsonInclAt D u₀ z ∈ D.twoStepDegreeSubgroup 𝒜 (n + d) := by
  refine (AddSubgroup.closure_le
    (K := (D.twoStepDegreeSubgroup 𝒜 (n + d)).comap (bottSamelsonInclAt D u₀).toAddMonoidHom)).2
      ?_ (by rwa [wallDegreeSubgroup_def] at hz)
  rintro _ ⟨p, q, f, h, hf, hh, rfl, rfl⟩
  change D.twoStepTmul (D.wallTmul f u₀) (D.wallTmul 1 h) ∈ D.twoStepDegreeSubgroup 𝒜 (p + q + d)
  rw [show p + q + d = p + d + (0 + q) by omega]
  exact D.twoStepTmul_mem_twoStepDegreeSubgroup (D.wallTmul_mem_wallDegreeSubgroup hf hu₀)
    (D.wallTmul_mem_wallDegreeSubgroup SetLike.GradedOne.one_mem hh)

/-- When `Λ ∈ 𝒜 2`, `D.bottSamelsonInclOne Λ` has homogeneous degree `+2`. -/
theorem bottSamelsonInclOne_mem_twoStepDegreeSubgroup {𝒜 : ℤ → Submodule k R}
    [SetLike.GradedOne 𝒜] {Λ : R} (hΛ₂ : Λ ∈ 𝒜 2) {n : ℤ} {u : D.WallBimodule}
    (hu : u ∈ D.wallDegreeSubgroup 𝒜 n) :
    D.bottSamelsonInclOne Λ u ∈ D.twoStepDegreeSubgroup 𝒜 (n + 2) :=
  bottSamelsonInclAt_mem_twoStepDegreeSubgroup D hΛ₂ hu

/-- The inclusion `D.bottSamelsonInclTwo` has homogeneous degree `0`. -/
theorem bottSamelsonInclTwo_mem_twoStepDegreeSubgroup {𝒜 : ℤ → Submodule k R}
    [SetLike.GradedOne 𝒜] {n : ℤ} {v : D.WallBimodule} (hv : v ∈ D.wallDegreeSubgroup 𝒜 n) :
    D.bottSamelsonInclTwo v ∈ D.twoStepDegreeSubgroup 𝒜 n := by
  change bottSamelsonInclAt D 1 v ∈ D.twoStepDegreeSubgroup 𝒜 n
  simpa only [add_zero] using
    bottSamelsonInclAt_mem_twoStepDegreeSubgroup D SetLike.GradedOne.one_mem hv

/-- Bilateral graded Bott–Samelson decomposition `(B_D ⊗_R B_D)_n ↔ (B_D)_{n - 2} × (B_D)_n`. -/
theorem mem_twoStepDegreeSubgroup_iff {𝒜 : ℤ → Submodule k R} [SetLike.GradedOne 𝒜]
    [SetLike.GradedMul 𝒜] (hdem : ∀ m (x : R), x ∈ 𝒜 m → D.demazure x ∈ 𝒜 (m - 2))
    {Λ : R} (hΛ : D.demazure Λ = 1) (hΛ₂ : Λ ∈ 𝒜 2) (n : ℤ) (w : D.TwoStepBottSamelson) :
    w ∈ D.twoStepDegreeSubgroup 𝒜 n ↔
      (D.bottSamelsonSplitEquiv hΛ w).1 ∈ D.wallDegreeSubgroup 𝒜 (n - 2) ∧
        (D.bottSamelsonSplitEquiv hΛ w).2 ∈ D.wallDegreeSubgroup 𝒜 n := by
  refine ⟨fun hw ↦ ⟨D.bottSamelsonProjOne_mem_wallDegreeSubgroup hdem hw,
    D.bottSamelsonProjTwo_mem_wallDegreeSubgroup hdem hΛ₂ hw⟩, fun ⟨hw₁, hw₂⟩ ↦ ?_⟩
  rw [← (D.bottSamelsonSplitEquiv hΛ).symm_apply_apply w, bottSamelsonSplitEquiv_symm_apply]
  have h1 := D.bottSamelsonInclOne_mem_twoStepDegreeSubgroup hΛ₂ hw₁
  rw [show n - 2 + 2 = n by omega] at h1
  exact AddSubgroup.add_mem _ h1 (D.bottSamelsonInclTwo_mem_twoStepDegreeSubgroup hw₂)
end GradedDegreeTracking

section ProdSwapRealization
/-- Over `ℤ × ℤ`, `(prodSwap ℤ).WallBimodule` is free of left `(ℤ × ℤ)`-rank `2`. -/
theorem prodSwap_int_finrank_wallBimodule_left :
    Module.finrank (ℤ × ℤ) (prodSwap ℤ).WallBimodule = 2 :=
  (prodSwap ℤ).finrank_wallBimodule_left (prodSwap_demazure_one_zero ℤ)

/-- Over `ℤ × ℤ`, `(prodSwap ℤ).WallBimodule` is free of right `(ℤ × ℤ)ᵐᵒᵖ`-rank `2`. -/
theorem prodSwap_int_finrank_wallBimodule_right :
    Module.finrank (ℤ × ℤ)ᵐᵒᵖ (prodSwap ℤ).WallBimodule = 2 :=
  (prodSwap ℤ).finrank_wallBimodule_right (prodSwap_demazure_one_zero ℤ)

/-- Over `ℤ × ℤ` with `Λ = (1, 0)`, `1 ⊗ (1, 0) ≠ (1, 0) ⊗ 1` in `(prodSwap ℤ).WallBimodule`. -/
theorem prodSwap_int_wallTmul_one_ne_swap :
    (prodSwap ℤ).wallTmul 1 (1, 0) ≠ (prodSwap ℤ).wallTmul (1, 0) 1 := fun h ↦ by
  have hcoord :=
    congrArg (fun z ↦ (((prodSwap ℤ).wallLeftEquiv (prodSwap_demazure_one_zero ℤ)).symm z).2.1) h
  simp only [wallLeftEquiv_symm_wallTmul, prodSwap_demazure_one_zero, demazure_one, mul_one,
    mul_zero] at hcoord
  exact one_ne_zero hcoord

/-- Over `ℤ × ℤ` with `Λ = (1, 0)`, `D.mulHom (D.twistedDiag (1, 0)) = (1, -1)`. -/
theorem prodSwap_int_mulHom_twistedDiag :
    (prodSwap ℤ).mulHom ((prodSwap ℤ).twistedDiag (1, 0)) = (1, -1) := by
  rw [mulHom_twistedDiag, prodSwap_s_apply]; ext <;> simp

/-- Over `ℤ × ℤ`, `D.mulHom (D.twistedDiag (1, 0))` is nonzero. -/
theorem prodSwap_int_mulHom_twistedDiag_ne_zero :
    (prodSwap ℤ).mulHom ((prodSwap ℤ).twistedDiag (1, 0)) ≠ 0 := by
  rw [prodSwap_int_mulHom_twistedDiag]; exact fun h ↦ one_ne_zero (congrArg Prod.fst h)

/-- Over `ℤ × ℤ`, the twisted diagonal element `(prodSwap ℤ).twistedDiag (1, 0)` is nonzero. -/
theorem prodSwap_int_twistedDiag_ne_zero : (prodSwap ℤ).twistedDiag (1, 0) ≠ 0 := fun h ↦
  prodSwap_int_mulHom_twistedDiag_ne_zero (by rw [h, map_zero])

/-- Nonzero `(ℤ × ℤ)`-central witness in `(prodSwap ℤ).WallBimodule`. -/
theorem exists_nonzero_central_prodSwap_int :
    ∃ z : (prodSwap ℤ).WallBimodule, z ≠ 0 ∧ ∀ r : ℤ × ℤ, r • z = op r • z :=
  ⟨(prodSwap ℤ).twistedDiag (1, 0), prodSwap_int_twistedDiag_ne_zero,
    (prodSwap ℤ).smul_twistedDiag_eq_op_smul (prodSwap_demazure_one_zero ℤ)⟩

/-- Negative witness: `1 ⊗ 1` in `(prodSwap ℤ).WallBimodule` is not `(ℤ × ℤ)`-central. -/
theorem not_central_prodSwap_int_wallTmul_one_one :
    ¬∀ r : ℤ × ℤ, r • (prodSwap ℤ).wallTmul 1 1 = op r • (prodSwap ℤ).wallTmul 1 1 := fun h ↦ by
  have h10 := h (1, 0); rw [smul_wallTmul, mul_one, op_smul_wallTmul, one_mul] at h10
  exact prodSwap_int_wallTmul_one_ne_swap h10.symm

/-- Nonzero positive witness for `NilHecke.IsWallBimoduleHom` on `(prodSwap ℤ).WallBimodule`. -/
theorem exists_nonzero_isWallBimoduleHom_prodSwap_int :
    ∃ φ : (prodSwap ℤ).WallBimodule →ₗ[ℤ × ℤ] (ℤ × ℤ), φ ≠ 0 ∧ IsWallBimoduleHom φ :=
  ⟨(prodSwap ℤ).mulHom, fun h ↦ prodSwap_int_mulHom_twistedDiag_ne_zero
    (by rw [h, LinearMap.zero_apply]), inferInstance⟩

/-- Negative witness for `NilHecke.IsWallBimoduleHom` on `(prodSwap ℤ).WallBimodule`. -/
theorem exists_not_isWallBimoduleHom_prodSwap_int :
    ∃ φ : (prodSwap ℤ).WallBimodule →ₗ[ℤ × ℤ] (ℤ × ℤ), ¬IsWallBimoduleHom φ := by
  let φ : (prodSwap ℤ).WallBimodule →ₗ[ℤ × ℤ] (ℤ × ℤ) :=
    (LinearMap.snd (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ)).comp
      ((prodSwap ℤ).wallLeftEquiv (prodSwap_demazure_one_zero ℤ)).symm.toLinearMap
  refine ⟨φ, fun h ↦ ?_⟩
  have heq := h.map_op_smul (1, 0) ((prodSwap ℤ).wallTmul 1 1)
  rw [show φ (op ((1 : ℤ), (0 : ℤ)) • (prodSwap ℤ).wallTmul 1 1) = (1, 1) by
      rw [op_smul_wallTmul, one_mul]
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.snd_apply,
        wallLeftEquiv_symm_wallTmul, prodSwap_demazure_one_zero, mul_one]; rfl,
    show op ((1 : ℤ), (0 : ℤ)) • φ ((prodSwap ℤ).wallTmul 1 1) = (0, 0) by
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.snd_apply,
        wallLeftEquiv_symm_wallTmul, demazure_one, mul_zero, op_smul_eq_mul, zero_mul]; rfl] at heq
  exact one_ne_zero (congrArg Prod.fst heq)
end ProdSwapRealization
end DemazureOperator
end NilHecke
