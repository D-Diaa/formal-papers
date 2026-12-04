/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DirectSum.GradedExtension
public import PaperLib.Algebra.Superalgebra.CommutationFactor

import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Color Opposites, Color Commutators, and Scheunert Twisting of Graded Algebras

This module develops graded algebra operations governed by multiplicative bicharacters and
commutation factors, proved unconditionally under standard Lean axioms:

1. **Color opposite `PaperLib.ColorAlgebra.colorOp`**: for a commutation factor
   `ε : CommutationFactor Γ R` and bilinear map `B : M →ₗ[R] M →ₗ[R] N`,
   `(colorOp ℳ ε B) x y = (ε a b : R) • B y x` on homogeneous `x ∈ ℳ a`, `y ∈ ℳ b`, preserving
   evenness and satisfying `(B^{ε-op})^{ε-op} = B`.
2. **Color commutator `PaperLib.ColorAlgebra.colorCommutator`**: for an internally `Γ`-graded
   associative `R`-algebra `A = ⨁ a, 𝒜 a`, `[x, y]_ε = x * y - (ε a b : R) • (y * x)` is even
   bilinear, color skew-symmetric, and satisfies the color Jacobi identity.
3. **Scheunert algebra twist `PaperLib.ColorAlgebra.ScheunertTwist`**: twisting the multiplication
   of an internally `Γ`-graded algebra `A` by a bicharacter `β : Bicharacter Γ R` via
   `μ^β(x, y) = (β a b : R) • (x * y)` yields an internally `Γ`-graded associative unital
   `R`-algebra `(A, μ^β, 1_A)` whose `(ε * ε_β)`-commutator is the `β`-twist of `[·, ·]_ε`.
4. **Non-symmetric quantum-torus example**: twisting `AddMonoidAlgebra ℚ (ℤ × ℤ)` by
   `β((a₁, a₂), (b₁, b₂)) = 2 ^ (a₁ * b₂)` produces a non-commutative associative `ℚ`-algebra with
   vanishing `ε_β`-commutator for the non-symmetric factor `ε_β = skewExpIntProd 2`.

## Main definitions

* `PaperLib.ColorAlgebra.colorOp`: the `ε`-opposite `B^{ε-op}` of a bilinear map out of an
  internally `Γ`-graded module.
* `PaperLib.ColorAlgebra.colorCommutator`: the `ε`-commutator `LinearMap.mul R A - colorOp ...` on
  an internally `Γ`-graded `R`-algebra `A`.
* `PaperLib.ColorAlgebra.scheunertTwistMul`: the bicharacter-twisted bilinear multiplication `μ^β`
  on an internally `Γ`-graded `R`-algebra `A`.
* `PaperLib.ColorAlgebra.ScheunertTwist`, `PaperLib.ColorAlgebra.ScheunertTwist.equiv`,
  `PaperLib.ColorAlgebra.ScheunertTwist.grade`,
  `PaperLib.ColorAlgebra.ScheunertTwist.decomposeFun`,
  `PaperLib.ColorAlgebra.ScheunertTwist.decompositionGrade`,
  `PaperLib.ColorAlgebra.ScheunertTwist.instSemiring`,
  `PaperLib.ColorAlgebra.ScheunertTwist.instAlgebra`,
  `PaperLib.ColorAlgebra.ScheunertTwist.instRing`,
  `PaperLib.ColorAlgebra.ScheunertTwist.instGradedAlgebra`: the Scheunert twisted graded algebra
  `A^β` and its transported `Γ`-grading.

## Main results

* `PaperLib.ColorAlgebra.colorOp_of_mem`, `PaperLib.ColorAlgebra.IsEvenBilinear.colorOp`,
  `PaperLib.ColorAlgebra.colorOp_colorOp`: homogeneous evaluation, evenness preservation, and
  involutivity of `colorOp`.
* `PaperLib.ColorAlgebra.colorCommutator_isEvenBilinear`,
  `PaperLib.ColorAlgebra.colorCommutator_skew`,
  `PaperLib.ColorAlgebra.colorCommutator_jacobi`: evenness, color skew-symmetry, and the color
  Jacobi identity for `colorCommutator`.
* `PaperLib.ColorAlgebra.scheunertTwistMul_isEvenBilinear`,
  `PaperLib.ColorAlgebra.scheunertTwistMul_assoc`,
  `PaperLib.ColorAlgebra.scheunertTwistMul_one_left`,
  `PaperLib.ColorAlgebra.scheunertTwistMul_one_right`: graded closure, associativity, and
  unitality of `scheunertTwistMul`.
* `PaperLib.ColorAlgebra.ScheunertTwist.colorCommutator_scheunertTwist_of_mem`,
  `PaperLib.ColorAlgebra.ScheunertTwist.colorCommutator_scheunertTwist`: comparison identifying
  the `(ε * ε_β)`-commutator of `ScheunertTwist 𝒜 β` with the `β`-twist of `colorCommutator`.
* `PaperLib.ColorAlgebra.exists_not_isSymmetric_noncommutative_colorCommutator_eq_zero`:
  existence of a non-symmetric commutation factor `ε` and a non-commutative graded `ℚ`-algebra
  whose `ε`-commutator vanishes identically.

## References

* M. Scheunert, *Generalized Lie algebras* (1979), Journal of Mathematical Physics 20(4), 712-720,
  doi:10.1063/1.524113.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings* (1993), CBMS Regional Conference Series
  in Mathematics 82, doi:10.1090/cbms/082, ISBN 978-0-8218-0738-5.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

color algebra, color commutator, Scheunert twist, bicharacter, commutation factor, graded algebra
-/

public section

open scoped DirectSum
open _root_.ColorAlgebra

namespace PaperLib.ColorAlgebra

/-! ### 1. Color opposite `B^{ε-op}` -/

section ColorOp

variable {R Γ M N : Type*}
  [CommSemiring R] [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  (ℳ : Γ → Submodule R M) [DirectSum.Decomposition ℳ]
  (ε : CommutationFactor Γ R)

/-- The `ε`-opposite `B^{ε-op}` of an `R`-bilinear map `B : M →ₗ[R] M →ₗ[R] N`, characterized on
homogeneous elements `x ∈ ℳ a` and `y ∈ ℳ b` by `(ε a b : R) • B y x`. -/
noncomputable def colorOp (B : M →ₗ[R] M →ₗ[R] N) : M →ₗ[R] M →ₗ[R] N :=
  gradedTwist₂ ℳ ℳ (fun a b ↦ ((ε a b : Rˣ) : R)) B.flip

/-- Evaluating `colorOp ℳ ε B` on homogeneous elements `x ∈ ℳ a` and `y ∈ ℳ b` yields
`(ε a b : R) • B y x`. -/
theorem colorOp_of_mem (B : M →ₗ[R] M →ₗ[R] N) {a b : Γ} {x y : M}
    (hx : x ∈ ℳ a) (hy : y ∈ ℳ b) :
    colorOp ℳ ε B x y = ((ε a b : Rˣ) : R) • B y x := by
  rw [colorOp, gradedTwist₂_of_mem ℳ ℳ _ _ hx hy, LinearMap.flip_apply]

/-- Evaluating `colorOp ℳ ε B` on homogeneous subtypes `x : ℳ a` and `y : ℳ b` yields
`(ε a b : R) • B y x`. -/
@[simp, grind =]
theorem colorOp_coe (B : M →ₗ[R] M →ₗ[R] N) {a b : Γ} (x : ℳ a) (y : ℳ b) :
    colorOp ℳ ε B x y = ((ε a b : Rˣ) : R) • B y x :=
  colorOp_of_mem ℳ ε B x.2 y.2

/-- Taking the `ε`-opposite twice is the identity on `M →ₗ[R] M →ₗ[R] N`. -/
@[simp]
theorem colorOp_colorOp (B : M →ₗ[R] M →ₗ[R] N) :
    colorOp ℳ ε (colorOp ℳ ε B) = B := by
  rw [homogeneous_bilinearMap_ext ℳ ℳ]
  intro a b x y hx hy
  rw [colorOp_of_mem ℳ ε _ hx hy, colorOp_of_mem ℳ ε _ hy hx, smul_smul, ← Units.val_mul,
    ε.mul_swap, Units.val_one, one_smul]

end ColorOp

section ColorOpEven

variable {R Γ M N : Type*}
  [CommSemiring R] [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Taking the `ε`-opposite preserves evenness of bilinear maps. -/
theorem IsEvenBilinear.colorOp {ℳ : Γ → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝒩 : Γ → Submodule R N} {B : M →ₗ[R] M →ₗ[R] N} (ε : CommutationFactor Γ R)
    (hB : IsEvenBilinear ℳ ℳ 𝒩 B) :
    IsEvenBilinear ℳ ℳ 𝒩 (colorOp ℳ ε B) := by
  intro a b x y hx hy
  rw [colorOp_of_mem ℳ ε B hx hy, add_comm a b]
  exact Submodule.smul_mem _ _ (hB hy hx)

end ColorOpEven

/-! ### 2. Color commutator `[·, ·]_ε` -/

section ColorCommutator

variable {R Γ A : Type*}
  [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [Ring A] [Algebra R A]
  (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
  (ε : CommutationFactor Γ R)

/-- The `ε`-commutator `LinearMap.mul R A - colorOp 𝒜 ε (LinearMap.mul R A)` on an internally
`Γ`-graded associative `R`-algebra `A`. -/
noncomputable def colorCommutator : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mul R A - colorOp 𝒜 ε (LinearMap.mul R A)

/-- Definitional expansion of `colorCommutator`. -/
theorem colorCommutator_def :
    colorCommutator 𝒜 ε = LinearMap.mul R A - colorOp 𝒜 ε (LinearMap.mul R A) := by
  rfl

/-- Evaluating `colorCommutator 𝒜 ε` on homogeneous elements `x ∈ 𝒜 a` and `y ∈ 𝒜 b` yields
`x * y - (ε a b : R) • (y * x)`. -/
theorem colorCommutator_of_mem {a b : Γ} {x y : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    colorCommutator 𝒜 ε x y = x * y - ((ε a b : Rˣ) : R) • (y * x) := by
  simp only [colorCommutator, LinearMap.sub_apply, LinearMap.mul_apply',
    colorOp_of_mem 𝒜 ε _ hx hy]

/-- Evaluating `colorCommutator 𝒜 ε` on homogeneous subtypes `x : 𝒜 a` and `y : 𝒜 b`. -/
@[simp, grind =]
theorem colorCommutator_coe {a b : Γ} (x : 𝒜 a) (y : 𝒜 b) :
    colorCommutator 𝒜 ε x y = (x : A) * (y : A) - ((ε a b : Rˣ) : R) • ((y : A) * (x : A)) :=
  colorCommutator_of_mem 𝒜 ε x.2 y.2

/-- When `𝒜` is closed under multiplication, `colorCommutator 𝒜 ε` is even bilinear. -/
theorem colorCommutator_isEvenBilinear [SetLike.GradedMul 𝒜] :
    IsEvenBilinear 𝒜 𝒜 𝒜 (colorCommutator 𝒜 ε) := by
  intro a b x y hx hy
  rw [colorCommutator_of_mem 𝒜 ε hx hy]
  exact Submodule.sub_mem _ (SetLike.mul_mem_graded hx hy)
    (add_comm a b ▸ Submodule.smul_mem _ _ (SetLike.mul_mem_graded hy hx))

/-- Color skew-symmetry: `[x, y]_ε = -((ε a b : R) • [y, x]_ε)` for `x ∈ 𝒜 a`, `y ∈ 𝒜 b`. -/
theorem colorCommutator_skew {a b : Γ} {x y : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    colorCommutator 𝒜 ε x y = -(((ε a b : Rˣ) : R) • colorCommutator 𝒜 ε y x) := by
  rw [colorCommutator_of_mem 𝒜 ε hx hy, colorCommutator_of_mem 𝒜 ε hy hx,
    smul_sub, smul_smul, ← Units.val_mul, ε.mul_swap, Units.val_one, one_smul, neg_sub]

private lemma colorCommutator_jacobi_homogeneous [SetLike.GradedMul 𝒜]
    {a b c : Γ} {x y z : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) (hz : z ∈ 𝒜 c) :
    colorCommutator 𝒜 ε x (colorCommutator 𝒜 ε y z) =
      colorCommutator 𝒜 ε (colorCommutator 𝒜 ε x y) z +
        ((ε a b : Rˣ) : R) • colorCommutator 𝒜 ε y (colorCommutator 𝒜 ε x z) := by
  -- Step 1: Unfold nested `colorCommutator` applications using evenness on homogeneous inputs.
  have hyz : colorCommutator 𝒜 ε y z ∈ 𝒜 (b + c) :=
    colorCommutator_isEvenBilinear 𝒜 ε hy hz
  have hxy : colorCommutator 𝒜 ε x y ∈ 𝒜 (a + b) :=
    colorCommutator_isEvenBilinear 𝒜 ε hx hy
  have hxz : colorCommutator 𝒜 ε x z ∈ 𝒜 (a + c) :=
    colorCommutator_isEvenBilinear 𝒜 ε hx hz
  rw [colorCommutator_of_mem 𝒜 ε hx hyz, colorCommutator_of_mem 𝒜 ε hxy hz,
    colorCommutator_of_mem 𝒜 ε hy hxz, colorCommutator_of_mem 𝒜 ε hy hz,
    colorCommutator_of_mem 𝒜 ε hx hy, colorCommutator_of_mem 𝒜 ε hx hz]
  -- Step 2: Expand both sides into the same signed sum of triple products in `A`.
  have hab : ((ε a b : Rˣ) : R) * ((ε b a : Rˣ) : R) = 1 := ε.coe_mul_swap a b
  have hac : ((ε a (b + c) : Rˣ) : R) = ((ε a b : Rˣ) : R) * ((ε a c : Rˣ) : R) := by
    rw [ε.map_add_right, Units.val_mul]
  have hbc : ((ε (a + b) c : Rˣ) : R) = ((ε a c : Rˣ) : R) * ((ε b c : Rˣ) : R) := by
    rw [ε.map_add_left, Units.val_mul]
  have hbac : ((ε b (a + c) : Rˣ) : R) = ((ε b a : Rˣ) : R) * ((ε b c : Rˣ) : R) := by
    rw [ε.map_add_right, Units.val_mul]
  have hlhs :
      x * (y * z - ((ε b c : Rˣ) : R) • (z * y)) -
        ((ε a (b + c) : Rˣ) : R) • ((y * z - ((ε b c : Rˣ) : R) • (z * y)) * x) =
      x * y * z - ((ε b c : Rˣ) : R) • (x * z * y) -
        (((ε a b : Rˣ) : R) * ((ε a c : Rˣ) : R)) • (y * z * x) +
        (((ε a b : Rˣ) : R) * ((ε a c : Rˣ) : R) * ((ε b c : Rˣ) : R)) • (z * y * x) := by
    rw [hac]
    simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub,
      smul_smul, mul_assoc]
    abel
  have hrhs :
      (x * y - ((ε a b : Rˣ) : R) • (y * x)) * z -
        ((ε (a + b) c : Rˣ) : R) • (z * (x * y - ((ε a b : Rˣ) : R) • (y * x))) +
      ((ε a b : Rˣ) : R) •
        (y * (x * z - ((ε a c : Rˣ) : R) • (z * x)) -
          ((ε b (a + c) : Rˣ) : R) • ((x * z - ((ε a c : Rˣ) : R) • (z * x)) * y)) =
      x * y * z - ((ε b c : Rˣ) : R) • (x * z * y) -
        (((ε a b : Rˣ) : R) * ((ε a c : Rˣ) : R)) • (y * z * x) +
        (((ε a b : Rˣ) : R) * ((ε a c : Rˣ) : R) * ((ε b c : Rˣ) : R)) • (z * y * x) := by
    rw [hbc, hbac]
    simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub,
      smul_smul, mul_assoc]
    have t1 :
        (((ε a b : Rˣ) : R) * (((ε b a : Rˣ) : R) * ((ε b c : Rˣ) : R))) • (x * (z * y)) =
        ((ε b c : Rˣ) : R) • (x * (z * y)) := by
      rw [← mul_assoc, hab, one_mul]
    have t2 :
        (((ε a b : Rˣ) : R) *
            (((ε b a : Rˣ) : R) * (((ε b c : Rˣ) : R) * ((ε a c : Rˣ) : R)))) • (z * (x * y)) =
        (((ε a c : Rˣ) : R) * ((ε b c : Rˣ) : R)) • (z * (x * y)) := by
      rw [← mul_assoc, hab, one_mul, mul_comm ((ε b c : Rˣ) : R)]
    have t3 :
        (((ε a b : Rˣ) : R) * (((ε a c : Rˣ) : R) * ((ε b c : Rˣ) : R))) • (z * (y * x)) =
        (((ε a c : Rˣ) : R) * (((ε b c : Rˣ) : R) * ((ε a b : Rˣ) : R))) • (z * (y * x)) := by
      congr 1
      ring
    rw [t1, t2, t3]
    abel
  rw [hlhs, hrhs]

/-- Color Jacobi identity for the `ε`-commutator on an internally graded associative `R`-algebra
`A` (`[x, [y, z]_ε]_ε = [[x, y]_ε, z]_ε + (ε a b : R) • [y, [x, z]_ε]_ε`). -/
theorem colorCommutator_jacobi [SetLike.GradedMul 𝒜] {a b : Γ} {x y : A}
    (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) (z : A) :
    colorCommutator 𝒜 ε x (colorCommutator 𝒜 ε y z) =
      colorCommutator 𝒜 ε (colorCommutator 𝒜 ε x y) z +
        ((ε a b : Rˣ) : R) • colorCommutator 𝒜 ε y (colorCommutator 𝒜 ε x z) := by
  induction z using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous c z => exact colorCommutator_jacobi_homogeneous 𝒜 ε hx hy z.2
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, smul_add] at hz₁ hz₂ ⊢
    rw [hz₁, hz₂]
    abel

end ColorCommutator

/-! ### 3. Scheunert algebra twist `(A, μ^β, 1_A)` -/

section TwistMul

variable {R Γ A : Type*}
  [CommSemiring R] [AddCommGroup Γ] [DecidableEq Γ]
  [Semiring A] [Algebra R A]
  (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
  (β : Bicharacter Γ R)

/-- The bicharacter-twisted multiplication `μ^β` on an internally `Γ`-graded `R`-algebra `A`,
acting on homogeneous `x ∈ 𝒜 a` and `y ∈ 𝒜 b` as `(β a b : R) • (x * y)`. -/
noncomputable def scheunertTwistMul : A →ₗ[R] A →ₗ[R] A :=
  gradedTwist₂ 𝒜 𝒜 (fun a b ↦ ((β a b : Rˣ) : R)) (LinearMap.mul R A)

/-- Evaluating `scheunertTwistMul 𝒜 β x y` on `x ∈ 𝒜 a`, `y ∈ 𝒜 b`. -/
theorem scheunertTwistMul_of_mem {a b : Γ} {x y : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    scheunertTwistMul 𝒜 β x y = ((β a b : Rˣ) : R) • (x * y) := by
  rw [scheunertTwistMul, gradedTwist₂_of_mem 𝒜 𝒜 _ _ hx hy, LinearMap.mul_apply']

/-- Evaluating `scheunertTwistMul 𝒜 β x y` on homogeneous subtypes `x : 𝒜 a`, `y : 𝒜 b`. -/
@[simp, grind =]
theorem scheunertTwistMul_coe {a b : Γ} (x : 𝒜 a) (y : 𝒜 b) :
    scheunertTwistMul 𝒜 β x y = ((β a b : Rˣ) : R) • ((x : A) * (y : A)) :=
  scheunertTwistMul_of_mem 𝒜 β x.2 y.2

/-- `scheunertTwistMul 𝒜 β` is even bilinear whenever `𝒜` is closed under multiplication. -/
theorem scheunertTwistMul_isEvenBilinear [SetLike.GradedMul 𝒜] :
    IsEvenBilinear 𝒜 𝒜 𝒜 (scheunertTwistMul 𝒜 β) := by
  intro a b x y hx hy
  rw [scheunertTwistMul_of_mem 𝒜 β hx hy]
  exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded hx hy)

/-- Associativity of the bicharacter-twisted multiplication `scheunertTwistMul`. -/
theorem scheunertTwistMul_assoc [SetLike.GradedMul 𝒜] (x y z : A) :
    scheunertTwistMul 𝒜 β (scheunertTwistMul 𝒜 β x y) z =
      scheunertTwistMul 𝒜 β x (scheunertTwistMul 𝒜 β y z) := by
  -- Step 1: Package both triple associations as `R`-trilinear maps on `A`.
  let L : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R
      (fun u v ↦ scheunertTwistMul 𝒜 β (scheunertTwistMul 𝒜 β u v))
      (fun u₁ u₂ v ↦ by ext w; simp)
      (fun r u v ↦ by ext w; simp)
      (fun u v₁ v₂ ↦ by ext w; simp)
      (fun r u v ↦ by ext w; simp)
  let Rmap : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R
      (fun u v ↦ (scheunertTwistMul 𝒜 β u).comp (scheunertTwistMul 𝒜 β v))
      (fun u₁ u₂ v ↦ by ext w; simp)
      (fun r u v ↦ by ext w; simp)
      (fun u v₁ v₂ ↦ by ext w; simp)
      (fun r u v ↦ by ext w; simp)
  -- Step 2: Check equality on homogeneous triples via bicharacter multiplicativity.
  have heq : L = Rmap := by
    rw [homogeneous_trilinearMap_ext 𝒜 𝒜 𝒜]
    intro a b c u v w hu hv hw
    dsimp only [L, Rmap, LinearMap.mk₂_apply, LinearMap.comp_apply]
    have huv : scheunertTwistMul 𝒜 β u v ∈ 𝒜 (a + b) :=
      scheunertTwistMul_isEvenBilinear 𝒜 β hu hv
    have hvw : scheunertTwistMul 𝒜 β v w ∈ 𝒜 (b + c) :=
      scheunertTwistMul_isEvenBilinear 𝒜 β hv hw
    rw [scheunertTwistMul_of_mem 𝒜 β huv hw, scheunertTwistMul_of_mem 𝒜 β hu hv,
      scheunertTwistMul_of_mem 𝒜 β hu hvw, scheunertTwistMul_of_mem 𝒜 β hv hw,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul,
      ← Units.val_mul, ← Units.val_mul, β.map_add_left, β.map_add_right,
      mul_right_comm (β a c) (β b c) (β a b), mul_comm (β a c) (β a b), mul_assoc,
      mul_assoc u v w]
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun heq x) y) z

/-- `1 : A` is a left identity for `scheunertTwistMul` when `1 ∈ 𝒜 0`. -/
theorem scheunertTwistMul_one_left [SetLike.GradedOne 𝒜] (x : A) :
    scheunertTwistMul 𝒜 β 1 x = x := by
  have heq : scheunertTwistMul 𝒜 β 1 = LinearMap.id := by
    rw [homogeneous_linearMap_ext 𝒜]
    intro a y hy
    rw [LinearMap.id_apply, scheunertTwistMul_of_mem 𝒜 β (SetLike.one_mem_graded 𝒜) hy,
      β.map_zero_left, Units.val_one, one_smul, one_mul]
  exact LinearMap.congr_fun heq x

/-- `1 : A` is a right identity for `scheunertTwistMul` when `1 ∈ 𝒜 0`. -/
theorem scheunertTwistMul_one_right [SetLike.GradedOne 𝒜] (x : A) :
    scheunertTwistMul 𝒜 β x 1 = x := by
  have heq : (scheunertTwistMul 𝒜 β).flip 1 = LinearMap.id := by
    rw [homogeneous_linearMap_ext 𝒜]
    intro a y hy
    rw [LinearMap.id_apply, LinearMap.flip_apply,
      scheunertTwistMul_of_mem 𝒜 β hy (SetLike.one_mem_graded 𝒜),
      β.map_zero_right, Units.val_one, one_smul, mul_one]
  exact LinearMap.congr_fun heq x

end TwistMul

/-- Type synonym for an internally `Γ`-graded associative `R`-algebra `A` equipped with the
Scheunert twisted multiplication `scheunertTwistMul 𝒜 β`. -/
structure ScheunertTwist {R Γ A : Type*} [CommSemiring R] [AddCommGroup Γ]
    [AddCommMonoid A] [Module R A] (𝒜 : Γ → Submodule R A) (β : Bicharacter Γ R) where
  /-- The underlying element of `A`. -/
  val : A

namespace ScheunertTwist

section Linear

variable {R Γ A : Type*} [CommSemiring R] [AddCommGroup Γ]
  [AddCommMonoid A] [Module R A] (𝒜 : Γ → Submodule R A) (β : Bicharacter Γ R)

/-- Extensionality for `ScheunertTwist`: two elements are equal iff their underlying `A` values are
equal. -/
@[ext]
theorem ext {x y : ScheunertTwist 𝒜 β} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Additive commutative monoid structure on `ScheunertTwist 𝒜 β` transported from `A`. -/
instance instAddCommMonoid : AddCommMonoid (ScheunertTwist 𝒜 β) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := ext 𝒜 β (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := ext 𝒜 β (zero_add x.val)
  add_zero x := ext 𝒜 β (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := ext 𝒜 β (zero_nsmul x.val)
  nsmul_succ n x := ext 𝒜 β (succ_nsmul x.val n)
  add_comm x y := ext 𝒜 β (add_comm x.val y.val)

/-- `R`-module structure on `ScheunertTwist 𝒜 β` transported from `A`. -/
instance instModule : Module R (ScheunertTwist 𝒜 β) where
  smul r x := ⟨r • x.val⟩
  one_smul x := ext 𝒜 β (one_smul R x.val)
  mul_smul r s x := ext 𝒜 β (mul_smul r s x.val)
  smul_zero r := ext 𝒜 β (smul_zero r)
  smul_add r x y := ext 𝒜 β (smul_add r x.val y.val)
  add_smul r s x := ext 𝒜 β (add_smul r s x.val)
  zero_smul x := ext 𝒜 β (zero_smul R x.val)

/-- Underlying-value `R`-linear equivalence `ScheunertTwist 𝒜 β ≃ₗ[R] A`. -/
def equiv : ScheunertTwist 𝒜 β ≃ₗ[R] A where
  toFun := ScheunertTwist.val
  invFun a := ⟨a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `(ScheunertTwist.equiv 𝒜 β) x` returns `x.val`. -/
@[simp, grind =]
theorem equiv_apply (x : ScheunertTwist 𝒜 β) : equiv 𝒜 β x = x.val := by
  rfl

/-- Evaluating `(ScheunertTwist.equiv 𝒜 β).symm a` wraps `a` as `⟨a⟩`. -/
@[simp, grind =]
theorem equiv_symm_apply (a : A) : (equiv 𝒜 β).symm a = ⟨a⟩ := by
  rfl

/-- Zero element of `ScheunertTwist 𝒜 β` has underlying value `0`. -/
@[simp, grind =]
theorem val_zero : (0 : ScheunertTwist 𝒜 β).val = 0 := rfl

/-- Underlying value of a sum in `ScheunertTwist 𝒜 β`. -/
@[simp, grind =]
theorem val_add (x y : ScheunertTwist 𝒜 β) : (x + y).val = x.val + y.val := rfl

/-- Underlying value of an `R`-scalar multiple in `ScheunertTwist 𝒜 β`. -/
@[simp, grind =]
theorem val_smul (r : R) (x : ScheunertTwist 𝒜 β) : (r • x).val = r • x.val := rfl

/-- The `Γ`-graded submodules of `ScheunertTwist 𝒜 β` transported from `𝒜` along
`(ScheunertTwist.equiv 𝒜 β).symm`. -/
def grade (a : Γ) : Submodule R (ScheunertTwist 𝒜 β) :=
  Submodule.map (equiv 𝒜 β).symm.toLinearMap (𝒜 a)

/-- Membership in `ScheunertTwist.grade 𝒜 β a` reduces to membership of `.val` in `𝒜 a`. -/
@[simp, grind =]
theorem mem_grade_iff {a : Γ} {x : ScheunertTwist 𝒜 β} : x ∈ grade 𝒜 β a ↔ x.val ∈ 𝒜 a := by
  simp [grade]

end Linear

section OneInstance

variable {R Γ A : Type*} [CommSemiring R] [AddCommGroup Γ]
  [AddCommMonoid A] [One A] [Module R A] (𝒜 : Γ → Submodule R A) (β : Bicharacter Γ R)

/-- Multiplicative unit `1 : ScheunertTwist 𝒜 β` inherited from `1 : A`. -/
instance instOne : One (ScheunertTwist 𝒜 β) where
  one := ⟨1⟩

/-- Underlying value of `1 : ScheunertTwist 𝒜 β`. -/
@[simp, grind =]
theorem val_one : (1 : ScheunertTwist 𝒜 β).val = 1 := rfl

end OneInstance

section AlgebraInstances

variable {R Γ A : Type*} [CommSemiring R] [AddCommGroup Γ] [DecidableEq Γ]
  [Semiring A] [Algebra R A] (𝒜 : Γ → Submodule R A) (β : Bicharacter Γ R)

/-- Multiplication on `ScheunertTwist 𝒜 β` given by `scheunertTwistMul 𝒜 β`. -/
noncomputable instance instMul [DirectSum.Decomposition 𝒜] : Mul (ScheunertTwist 𝒜 β) where
  mul x y := ⟨scheunertTwistMul 𝒜 β x.val y.val⟩

/-- Underlying value of multiplication in `ScheunertTwist 𝒜 β`. -/
@[simp, grind =]
theorem val_mul [DirectSum.Decomposition 𝒜] (x y : ScheunertTwist 𝒜 β) :
    (x * y).val = scheunertTwistMul 𝒜 β x.val y.val := rfl

/-- Semiring structure on `ScheunertTwist 𝒜 β` for an internally graded `R`-algebra `A`. -/
noncomputable instance instSemiring [GradedAlgebra 𝒜] : Semiring (ScheunertTwist 𝒜 β) where
  toAddCommMonoid := instAddCommMonoid 𝒜 β
  toMul := instMul 𝒜 β
  toOne := instOne 𝒜 β
  zero_mul x := ext 𝒜 β (by simp)
  mul_zero x := ext 𝒜 β (by simp)
  left_distrib x y z := ext 𝒜 β (by simp)
  right_distrib x y z := ext 𝒜 β (by simp)
  one_mul x := ext 𝒜 β (scheunertTwistMul_one_left 𝒜 β x.val)
  mul_one x := ext 𝒜 β (scheunertTwistMul_one_right 𝒜 β x.val)
  mul_assoc x y z := ext 𝒜 β (scheunertTwistMul_assoc 𝒜 β x.val y.val z.val)
  natCast n := ⟨n⟩
  natCast_zero := ext 𝒜 β Nat.cast_zero
  natCast_succ n := ext 𝒜 β (Nat.cast_succ n)

/-- `R`-algebra structure on `ScheunertTwist 𝒜 β` with scalar embedding inherited from `A`. -/
noncomputable instance instAlgebra [GradedAlgebra 𝒜] : Algebra R (ScheunertTwist 𝒜 β) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R A r⟩
      map_one' := ext 𝒜 β (map_one (algebraMap R A))
      map_mul' := fun r s ↦ ext 𝒜 β (by
        change algebraMap R A (r * s) =
          scheunertTwistMul 𝒜 β (algebraMap R A r) (algebraMap R A s)
        rw [scheunertTwistMul_of_mem 𝒜 β (SetLike.algebraMap_mem_graded 𝒜 r)
            (SetLike.algebraMap_mem_graded 𝒜 s),
          β.map_zero_left, Units.val_one, one_smul, map_mul])
      map_zero' := ext 𝒜 β (map_zero (algebraMap R A))
      map_add' := fun r s ↦ ext 𝒜 β (map_add (algebraMap R A) r s) }
  commutes' := fun r x ↦ ext 𝒜 β (by
    have heq : scheunertTwistMul 𝒜 β (algebraMap R A r) =
        (scheunertTwistMul 𝒜 β).flip (algebraMap R A r) := by
      rw [homogeneous_linearMap_ext 𝒜]
      intro a y hy
      rw [LinearMap.flip_apply,
        scheunertTwistMul_of_mem 𝒜 β (SetLike.algebraMap_mem_graded 𝒜 r) hy,
        scheunertTwistMul_of_mem 𝒜 β hy (SetLike.algebraMap_mem_graded 𝒜 r),
        β.map_zero_left, β.map_zero_right, Units.val_one, one_smul, one_smul,
        Algebra.commutes]
    exact LinearMap.congr_fun heq x.val)
  smul_def' := fun r x ↦ ext 𝒜 β (by
    have heq : r • LinearMap.id = scheunertTwistMul 𝒜 β (algebraMap R A r) := by
      rw [homogeneous_linearMap_ext 𝒜]
      intro a y hy
      rw [LinearMap.smul_apply, LinearMap.id_apply,
        scheunertTwistMul_of_mem 𝒜 β (SetLike.algebraMap_mem_graded 𝒜 r) hy,
        β.map_zero_left, Units.val_one, one_smul, Algebra.smul_def]
    exact LinearMap.congr_fun heq x.val)

/-- Underlying value of `algebraMap R (ScheunertTwist 𝒜 β) r`. -/
@[simp, grind =]
theorem val_algebraMap [GradedAlgebra 𝒜] (r : R) :
    (algebraMap R (ScheunertTwist 𝒜 β) r).val = algebraMap R A r := rfl

end AlgebraInstances

section RingInstances

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [Ring A] [Algebra R A] (𝒜 : Γ → Submodule R A) (β : Bicharacter Γ R)

/-- Ring structure on `ScheunertTwist 𝒜 β` when `R` is a commutative ring and `A` is a ring. -/
noncomputable instance instRing [GradedAlgebra 𝒜] : Ring (ScheunertTwist 𝒜 β) where
  toSemiring := instSemiring 𝒜 β
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := ext 𝒜 β (sub_eq_add_neg x.val y.val)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := ext 𝒜 β (zero_zsmul x.val)
  zsmul_succ' n x := ext 𝒜 β (by
    change (n.succ : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext 𝒜 β (by
    change Int.negSucc n • x.val = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel x := ext 𝒜 β (neg_add_cancel x.val)
  intCast n := ⟨n⟩
  intCast_ofNat n := ext 𝒜 β (Int.cast_natCast n)
  intCast_negSucc n := ext 𝒜 β (Int.cast_negSucc n)

/-- Underlying value of negation in `ScheunertTwist 𝒜 β`. -/
@[simp, grind =]
theorem val_neg [GradedAlgebra 𝒜] (x : ScheunertTwist 𝒜 β) : (-x).val = -x.val := rfl

/-- Underlying value of subtraction in `ScheunertTwist 𝒜 β`. -/
@[simp, grind =]
theorem val_sub [GradedAlgebra 𝒜] (x y : ScheunertTwist 𝒜 β) :
    (x - y).val = x.val - y.val := rfl

end RingInstances

section GradedInstance

variable {R Γ A : Type*} [CommSemiring R] [AddCommGroup Γ] [DecidableEq Γ]
  [Semiring A] [Algebra R A] (𝒜 : Γ → Submodule R A) (β : Bicharacter Γ R)

/-- Decomposition homomorphism `ScheunertTwist 𝒜 β →ₗ[R] ⨁ a, grade 𝒜 β a` transported from
`DirectSum.decomposeLinearEquiv 𝒜`. -/
noncomputable def decomposeFun [DirectSum.Decomposition 𝒜] :
    ScheunertTwist 𝒜 β →ₗ[R] ⨁ a : Γ, grade 𝒜 β a :=
  let inc : ∀ a : Γ, 𝒜 a →ₗ[R] grade 𝒜 β a := fun _ ↦
    { toFun := fun x ↦ ⟨⟨x.1⟩, (mem_grade_iff 𝒜 β).mpr x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let piece : ∀ a : Γ, 𝒜 a →ₗ[R] ⨁ b : Γ, grade 𝒜 β b := fun a ↦
    (DirectSum.lof R Γ (fun b ↦ grade 𝒜 β b) a).comp (inc a)
  (DirectSum.toModule R Γ (⨁ b : Γ, grade 𝒜 β b) piece).comp
    ((DirectSum.decomposeLinearEquiv 𝒜).toLinearMap.comp (equiv 𝒜 β).toLinearMap)

/-- Summation of the direct-sum decomposition `decomposeFun 𝒜 β` recovers the identity map. -/
theorem coeLinearMap_decomposeFun [DirectSum.Decomposition 𝒜] :
    (DirectSum.coeLinearMap (grade 𝒜 β)).comp (decomposeFun 𝒜 β) = LinearMap.id := by
  rw [LinearMap.ext_iff]
  intro y
  rcases y with ⟨a⟩
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero =>
    change DirectSum.coeLinearMap (grade 𝒜 β) (decomposeFun 𝒜 β 0) = 0
    simp
  | @homogeneous g m =>
    change DirectSum.coeLinearMap (grade 𝒜 β) (decomposeFun 𝒜 β ⟨m.1⟩) = ⟨m.1⟩
    simp only [decomposeFun, LinearMap.comp_apply, LinearEquiv.coe_coe, equiv_apply]
    rw [DirectSum.decomposeLinearEquiv_apply_coe 𝒜 g m, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.coeLinearMap_lof]
  | add x₁ x₂ hx₁ hx₂ =>
    have hadd : (⟨x₁ + x₂⟩ : ScheunertTwist 𝒜 β) = ⟨x₁⟩ + ⟨x₂⟩ := rfl
    rw [hadd, LinearMap.comp_apply, map_add, map_add]
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx₁ hx₂ ⊢
    rw [hx₁, hx₂]

/-- Decomposing the summation of a direct-sum element recovers the identity map. -/
theorem decomposeFun_coeLinearMap [DirectSum.Decomposition 𝒜] :
    (decomposeFun 𝒜 β).comp (DirectSum.coeLinearMap (grade 𝒜 β)) = LinearMap.id := by
  refine DirectSum.linearMap_ext R fun a ↦ LinearMap.ext fun y ↦ ?_
  have hy : y.1.val ∈ 𝒜 a := (mem_grade_iff 𝒜 β).mp y.2
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, decomposeFun, LinearEquiv.coe_coe,
    equiv_apply, LinearMap.id_apply]
  change (DirectSum.toModule R Γ (⨁ b : Γ, grade 𝒜 β b) _)
      (DirectSum.decomposeLinearEquiv 𝒜 ((⟨y.1.val, hy⟩ : 𝒜 a) : A)) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe 𝒜 a ⟨y.1.val, hy⟩, DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Internal direct-sum decomposition of `ScheunertTwist 𝒜 β` along `ScheunertTwist.grade 𝒜 β`. -/
@[expose, instance_reducible]
noncomputable def decompositionGrade [DirectSum.Decomposition 𝒜] :
    DirectSum.Decomposition (grade 𝒜 β) :=
  DirectSum.Decomposition.ofLinearMap (grade 𝒜 β) (decomposeFun 𝒜 β)
    (coeLinearMap_decomposeFun 𝒜 β) (decomposeFun_coeLinearMap 𝒜 β)

/-- Internal `Γ`-graded algebra instance on `ScheunertTwist 𝒜 β` along `ScheunertTwist.grade`. -/
noncomputable instance instGradedAlgebra [GradedAlgebra 𝒜] : GradedAlgebra (grade 𝒜 β) where
  one_mem := (mem_grade_iff 𝒜 β).mpr (SetLike.one_mem_graded 𝒜)
  mul_mem := fun {i j x y} hx hy ↦ by
    rw [mem_grade_iff] at hx hy ⊢
    exact scheunertTwistMul_isEvenBilinear 𝒜 β hx hy
  decompose' := decomposeFun 𝒜 β
  left_inv x := LinearMap.congr_fun (coeLinearMap_decomposeFun 𝒜 β) x
  right_inv d := LinearMap.congr_fun (decomposeFun_coeLinearMap 𝒜 β) d

end GradedInstance

section CommutatorIdentity

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [Ring A] [Algebra R A] (𝒜 : Γ → Submodule R A) [GradedAlgebra 𝒜]
  (ε : CommutationFactor Γ R) (β : Bicharacter Γ R)

/-- On homogeneous elements `x ∈ 𝒜 a` and `y ∈ 𝒜 b`, the `(ε * ε_β)`-commutator in the
Scheunert twist `ScheunertTwist 𝒜 β` equals `(β a b : R) • [x, y]_ε`. -/
theorem colorCommutator_scheunertTwist_of_mem {a b : Γ} {x y : A}
    (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    (colorCommutator (grade 𝒜 β) (ε * CommutationFactor.ofBicharacter β)
        (⟨x⟩ : ScheunertTwist 𝒜 β) ⟨y⟩).val =
      ((β a b : Rˣ) : R) • colorCommutator 𝒜 ε x y := by
  have hx' : (⟨x⟩ : ScheunertTwist 𝒜 β) ∈ grade 𝒜 β a := (mem_grade_iff 𝒜 β).mpr hx
  have hy' : (⟨y⟩ : ScheunertTwist 𝒜 β) ∈ grade 𝒜 β b := (mem_grade_iff 𝒜 β).mpr hy
  rw [colorCommutator_of_mem (grade 𝒜 β) _ hx' hy', val_sub, val_smul, val_mul, val_mul,
    scheunertTwistMul_of_mem 𝒜 β hx hy, scheunertTwistMul_of_mem 𝒜 β hy hx,
    colorCommutator_of_mem 𝒜 ε hx hy, smul_sub, smul_smul, smul_smul,
    CommutationFactor.mul_apply, CommutationFactor.ofBicharacter_apply]
  have hcoef :
      (((ε a b * (β a b * (β b a)⁻¹) : Rˣ) : R) * ((β b a : Rˣ) : R)) =
        ((β a b : Rˣ) : R) * ((ε a b : Rˣ) : R) := by
    rw [← Units.val_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_comm, Units.val_mul]
  rw [hcoef]

/-- Globally, the `(ε * ε_β)`-commutator of `ScheunertTwist 𝒜 β` coincides with the `β`-twist
`gradedTwist₂` of `colorCommutator 𝒜 ε`. -/
theorem colorCommutator_scheunertTwist (x y : A) :
    (colorCommutator (grade 𝒜 β) (ε * CommutationFactor.ofBicharacter β)
        (⟨x⟩ : ScheunertTwist 𝒜 β) ⟨y⟩).val =
      gradedTwist₂ 𝒜 𝒜 (fun a b ↦ ((β a b : Rˣ) : R)) (colorCommutator 𝒜 ε) x y := by
  let L : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R
      (fun u v ↦
        (colorCommutator (grade 𝒜 β) (ε * CommutationFactor.ofBicharacter β)
          (⟨u⟩ : ScheunertTwist 𝒜 β) ⟨v⟩).val)
      (fun u₁ u₂ v ↦ by
        change (colorCommutator (grade 𝒜 β) _
          ((⟨u₁⟩ : ScheunertTwist 𝒜 β) + ⟨u₂⟩) ⟨v⟩).val = _
        simp)
      (fun r u v ↦ by
        change (colorCommutator (grade 𝒜 β) _
          (r • (⟨u⟩ : ScheunertTwist 𝒜 β)) ⟨v⟩).val = _
        simp)
      (fun u v₁ v₂ ↦ by
        change (colorCommutator (grade 𝒜 β) _
          (⟨u⟩ : ScheunertTwist 𝒜 β) (⟨v₁⟩ + ⟨v₂⟩)).val = _
        simp)
      (fun r u v ↦ by
        change (colorCommutator (grade 𝒜 β) _
          (⟨u⟩ : ScheunertTwist 𝒜 β) (r • ⟨v⟩)).val = _
        simp)
  have heq : L = gradedTwist₂ 𝒜 𝒜 (fun a b ↦ ((β a b : Rˣ) : R)) (colorCommutator 𝒜 ε) := by
    rw [homogeneous_bilinearMap_ext 𝒜 𝒜]
    intro a b u v hu hv
    dsimp only [L, LinearMap.mk₂_apply]
    rw [gradedTwist₂_of_mem 𝒜 𝒜 _ _ hu hv]
    exact colorCommutator_scheunertTwist_of_mem 𝒜 ε β hu hv
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

end CommutatorIdentity

end ScheunertTwist

/-! ### 4. Non-symmetric Scheunert twist example -/

section NonSymmetricExample

/-- Twisting the commutative group algebra `AddMonoidAlgebra ℚ (ℤ × ℤ)` by the quantum-torus
bicharacter `β((a₁, a₂), (b₁, b₂)) = 2 ^ (a₁ * b₂)` yields an associative unital graded algebra
`B` that is non-commutative (`x * y ≠ y * x`) yet has vanishing `ε_β`-color commutator for the
non-symmetric commutation factor `ε_β = CommutationFactor.skewExpIntProd 2`. -/
theorem exists_not_isSymmetric_noncommutative_colorCommutator_eq_zero :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra ℚ B)
      (ℬ : (ℤ × ℤ) → Submodule ℚ B) (_ : GradedAlgebra ℬ)
      (ε : CommutationFactor (ℤ × ℤ) ℚ) (x y : B),
      ¬ ε.IsSymmetric ∧ x * y ≠ y * x ∧ colorCommutator ℬ ε = 0 := by
  -- Step 1: Construct the quantum-torus bicharacter twist `B` over `ℚ[ℤ × ℤ]`.
  let q : ℚˣ := Units.mk0 2 (by norm_num)
  let β : Bicharacter (ℤ × ℤ) ℚ :=
    { toFun := fun a b ↦ q ^ (a.1 * b.2)
      map_add_left' := fun a b c ↦ by rw [Prod.fst_add, add_mul, zpow_add]
      map_add_right' := fun a b c ↦ by rw [Prod.snd_add, mul_add, zpow_add] }
  let 𝒜 : (ℤ × ℤ) → Submodule ℚ (AddMonoidAlgebra ℚ (ℤ × ℤ)) := AddMonoidAlgebra.grade ℚ
  let B := ScheunertTwist 𝒜 β
  let ε : CommutationFactor (ℤ × ℤ) ℚ := CommutationFactor.ofBicharacter β
  let x : B := ⟨AddMonoidAlgebra.single (1, 0) 1⟩
  let y : B := ⟨AddMonoidAlgebra.single (0, 1) 1⟩
  -- Step 2: Verify `ε = skewExpIntProd q` is non-symmetric and `x * y ≠ y * x` in `B`.
  have hε_eq : ε = CommutationFactor.skewExpIntProd q := by
    refine CommutationFactor.ext fun a b ↦ ?_
    rw [CommutationFactor.ofBicharacter_apply, CommutationFactor.skewExpIntProd_apply]
    change q ^ (a.1 * b.2) * (q ^ (b.1 * a.2))⁻¹ = q ^ (a.1 * b.2 - a.2 * b.1)
    rw [← zpow_neg, ← zpow_add, mul_comm b.1 a.2, sub_eq_add_neg]
  have hnonsym : ¬ ε.IsSymmetric := by
    rw [hε_eq]
    refine CommutationFactor.not_isSymmetric_skewExpIntProd ?_
    intro h
    have hv : ((q ^ 2 : ℚˣ) : ℚ) = 1 := congrArg Units.val h
    norm_num [q] at hv
  have hxmem : (AddMonoidAlgebra.single (1, 0) (1 : ℚ)) ∈ 𝒜 (1, 0) :=
    AddMonoidAlgebra.single_mem_grade _ _
  have hymem : (AddMonoidAlgebra.single (0, 1) (1 : ℚ)) ∈ 𝒜 (0, 1) :=
    AddMonoidAlgebra.single_mem_grade _ _
  have hxy : x * y = ⟨2 • AddMonoidAlgebra.single ((1, 0) + (0, 1)) 1⟩ := by
    apply ScheunertTwist.ext
    rw [ScheunertTwist.val_mul, scheunertTwistMul_of_mem 𝒜 β hxmem hymem,
      AddMonoidAlgebra.single_mul_single, one_mul]
    simp [β, q]
  have hyx : y * x = ⟨AddMonoidAlgebra.single ((1, 0) + (0, 1)) 1⟩ := by
    apply ScheunertTwist.ext
    rw [ScheunertTwist.val_mul, scheunertTwistMul_of_mem 𝒜 β hymem hxmem,
      AddMonoidAlgebra.single_mul_single, one_mul, add_comm (0, 1) (1, 0)]
    simp [β]
  have hne : x * y ≠ y * x := by
    intro h
    have hv := congrArg (fun z : B ↦ z.val.coeff ((1, 0) + (0, 1))) h
    rw [hxy, hyx] at hv
    simp at hv
  -- Step 3: Show the `ε`-commutator on `B` vanishes via Scheunert's commutator identity.
  have hcomm0 : colorCommutator (ScheunertTwist.grade 𝒜 β) ε = 0 := by
    rw [homogeneous_bilinearMap_ext (ScheunertTwist.grade 𝒜 β) (ScheunertTwist.grade 𝒜 β)]
    intro a b u v hu hv
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    apply ScheunertTwist.ext
    rw [ScheunertTwist.val_zero]
    have hcomm_eq :
        colorCommutator (ScheunertTwist.grade 𝒜 β) ε u v =
          colorCommutator (ScheunertTwist.grade 𝒜 β) (1 * ε) ⟨u.val⟩ ⟨v.val⟩ := by
      rw [one_mul]
    rw [hcomm_eq, ScheunertTwist.colorCommutator_scheunertTwist_of_mem 𝒜 1 β
      ((ScheunertTwist.mem_grade_iff 𝒜 β).mp hu) ((ScheunertTwist.mem_grade_iff 𝒜 β).mp hv)]
    have h0 : colorCommutator 𝒜 (1 : CommutationFactor (ℤ × ℤ) ℚ) u.val v.val = 0 := by
      rw [colorCommutator_of_mem 𝒜 _ ((ScheunertTwist.mem_grade_iff 𝒜 β).mp hu)
        ((ScheunertTwist.mem_grade_iff 𝒜 β).mp hv),
        CommutationFactor.one_apply, Units.val_one, one_smul, mul_comm, sub_self]
    rw [h0, smul_zero]
  exact ⟨B, ScheunertTwist.instRing 𝒜 β, ScheunertTwist.instAlgebra 𝒜 β,
    ScheunertTwist.grade 𝒜 β, ScheunertTwist.instGradedAlgebra 𝒜 β, ε, x, y,
    hnonsym, hne, hcomm0⟩

end NonSymmetricExample

end PaperLib.ColorAlgebra
