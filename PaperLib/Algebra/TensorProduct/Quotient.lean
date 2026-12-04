/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.TensorProduct.Ideal
public import TauCeti.RingTheory.Ideal.Operations

import Mathlib.Data.Matrix.Basis

/-!
# Noncommutative Two-Sided Tensor Ideals and Quotient Algebras

This module extends `TauCeti.Algebra.TensorProduct.Ideal` (`Ideal.leftTensorIdeal` and
`Ideal.rightTensorIdeal`) to noncommutative associative unital algebras over a commutative base:

1. **Boundary, span, flip, and two-sidedness laws**: preservation of `⊥`, `⊤`, `Ideal.span`, flip
   symmetry under `Algebra.TensorProduct.comm`, and preservation of `Ideal.IsTwoSided` without
   surjectivity over semiring algebras.
2. **Multiplicativity and retraction faithfulness**: ideal products, commutativity of extended
   two-sided ideals from disjoint factors, and `Ideal.comap` recovery and injectivity under unital
   `R`-linear retractions.
3. **Choice-free noncommutative quotient equivalences**: explicit `AlgEquiv`s for `(A ⧸ I) ⊗[R] B`,
   `A ⊗[R] (B ⧸ J)` (over `R` and compatible `S`), and `(A ⧸ I) ⊗[R] (B ⧸ J)` with flip symmetry.
4. **Matrix examples**: nontriviality of `(2)` and failure of two-sidedness for
   `PaperLib.Ideal.matrixColOneZeroIdeal` on `Matrix (Fin 2) (Fin 2) ℤ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Ideal.instIsTwoSidedLeftTensorIdeal`, `PaperLib.Ideal.instIsTwoSidedRightTensorIdeal`:
  scoped `IsTwoSided` instances for extended tensor ideals over noncommutative semiring algebras
  (activated by `open PaperLib`).
* `PaperLib.Algebra.TensorProduct.leftQuotientToAlgHom`,
  `PaperLib.Algebra.TensorProduct.leftQuotientInvAlgHom`,
  `PaperLib.Algebra.TensorProduct.leftQuotientAlgEquiv`,
  `PaperLib.Algebra.TensorProduct.rightQuotientScalarToAlgHom`,
  `PaperLib.Algebra.TensorProduct.rightQuotientScalarInvAlgHom`,
  `PaperLib.Algebra.TensorProduct.rightQuotientScalarAlgEquiv`,
  `PaperLib.Algebra.TensorProduct.rightQuotientAlgEquiv`,
  `PaperLib.Algebra.TensorProduct.twoSidedQuotientToAlgHom`,
  `PaperLib.Algebra.TensorProduct.twoSidedQuotientInvAlgHom`,
  `PaperLib.Algebra.TensorProduct.twoSidedQuotientAlgEquiv`: choice-free noncommutative
  quotient-tensor `AlgHom`s and `AlgEquiv`s.
* `PaperLib.Ideal.instIsTwoSidedSpanTwoMatrixInt`, `PaperLib.Ideal.matrixColOneZeroIdeal`:
  scoped `IsTwoSided` instance for `(2)` and left ideal of vanishing second column on
  `Matrix (Fin 2) (Fin 2) ℤ`.

## Main results

* `PaperLib.Ideal.leftTensorIdeal_bot`, `PaperLib.Ideal.leftTensorIdeal_top`,
  `PaperLib.Ideal.rightTensorIdeal_bot`, `PaperLib.Ideal.rightTensorIdeal_top`,
  `PaperLib.Ideal.leftTensorIdeal_span`, `PaperLib.Ideal.rightTensorIdeal_span`: boundary and
  generator-span laws for extended tensor ideals.
* `PaperLib.Ideal.map_comm_leftTensorIdeal`, `PaperLib.Ideal.map_comm_rightTensorIdeal`,
  `PaperLib.Ideal.map_comm_leftTensorIdeal_sup_rightTensorIdeal`: flip symmetry along
  `Algebra.TensorProduct.comm`.
* `PaperLib.Ideal.leftTensorIdeal_mul`, `PaperLib.Ideal.rightTensorIdeal_mul`,
  `PaperLib.Ideal.leftTensorIdeal_mul_rightTensorIdeal_eq_span`,
  `PaperLib.Ideal.rightTensorIdeal_mul_leftTensorIdeal_eq_span`,
  `PaperLib.Ideal.leftTensorIdeal_mul_rightTensorIdeal_comm`,
  `PaperLib.Ideal.leftTensorIdeal_mul_rightTensorIdeal_le_inf`,
  `PaperLib.Ideal.rightTensorIdeal_mul_leftTensorIdeal_le_inf`: multiplicative homomorphicity and
  disjoint-factor commutativity.
* `PaperLib.Ideal.comap_includeLeft_leftTensorIdeal_of_apply_one_eq_one`,
  `PaperLib.Ideal.leftTensorIdeal_le_leftTensorIdeal_iff_of_apply_one_eq_one`,
  `PaperLib.Ideal.leftTensorIdeal_injective_of_apply_one_eq_one`,
  `PaperLib.Ideal.comap_includeRight_rightTensorIdeal_of_apply_one_eq_one`,
  `PaperLib.Ideal.rightTensorIdeal_le_rightTensorIdeal_iff_of_apply_one_eq_one`,
  `PaperLib.Ideal.rightTensorIdeal_injective_of_apply_one_eq_one`: faithfulness under unital
  `R`-linear retractions.
* `PaperLib.Algebra.TensorProduct.leftQuotientAlgEquiv_comm`,
  `PaperLib.Algebra.TensorProduct.twoSidedQuotientAlgEquiv_comm`: tensor-flip compatibility of
  quotient-tensor equivalences.
* `PaperLib.Ideal.bot_lt_leftTensorIdeal_span_two_matrix_int`,
  `PaperLib.Ideal.leftTensorIdeal_span_two_matrix_int_lt_top`,
  `PaperLib.Ideal.not_isTwoSided_matrixColOneZeroIdeal`,
  `PaperLib.Ideal.not_isTwoSided_leftTensorIdeal_matrixColOneZeroIdeal`: nontriviality and
  non-two-sidedness examples on `Matrix (Fin 2) (Fin 2) ℤ`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  Sections 1, 4, ISBN 3-540-64243-9, Zbl 0904.00001.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Springer New York, NY,
  doi:10.1007/978-1-4612-0525-8.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XVI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

tensor product, two-sided ideal, quotient algebra, noncommutative ring, retraction
-/

public section

open scoped TensorProduct Pointwise

universe u v w

namespace PaperLib

/-! ### 1. Boundary laws, generator spans, flip symmetry, and two-sidedness -/

namespace Ideal

open _root_.Ideal

section LeftBasic

variable (R : Type u) {A : Type v} (B : Type w)
variable [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Extending the bottom left ideal of `A` to `A ⊗[R] B` yields the bottom ideal. -/
theorem leftTensorIdeal_bot : leftTensorIdeal R B (⊥ : Ideal A) = ⊥ := by
  rw [leftTensorIdeal_def, Ideal.map_bot]

scoped[PaperLib] attribute [simp, grind =] PaperLib.Ideal.leftTensorIdeal_bot

/-- Extending the top ideal of `A` to `A ⊗[R] B` yields the top ideal. -/
theorem leftTensorIdeal_top : leftTensorIdeal R B (⊤ : Ideal A) = ⊤ := by
  rw [leftTensorIdeal_def, Ideal.map_top]

scoped[PaperLib] attribute [simp, grind =] PaperLib.Ideal.leftTensorIdeal_top

/-- Extending the left ideal generated by `s : Set A` to `A ⊗[R] B` yields the left ideal generated
by the image of `s` under the left tensor inclusion. -/
theorem leftTensorIdeal_span (s : Set A) : leftTensorIdeal R B (Ideal.span s) =
      Ideal.span
        ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)) '' s) := by
  rw [leftTensorIdeal_def, Ideal.map_span]
  rfl

end LeftBasic

section RightBasic

variable (R : Type u) (A : Type v) {B : Type w}
variable [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Extending the bottom left ideal of `B` to `A ⊗[R] B` yields the bottom ideal. -/
theorem rightTensorIdeal_bot : rightTensorIdeal R A (⊥ : Ideal B) = ⊥ := by
  rw [rightTensorIdeal_def, Ideal.map_bot]

scoped[PaperLib] attribute [simp, grind =] PaperLib.Ideal.rightTensorIdeal_bot

/-- Extending the top ideal of `B` to `A ⊗[R] B` yields the top ideal. -/
theorem rightTensorIdeal_top : rightTensorIdeal R A (⊤ : Ideal B) = ⊤ := by
  rw [rightTensorIdeal_def, Ideal.map_top]

scoped[PaperLib] attribute [simp, grind =] PaperLib.Ideal.rightTensorIdeal_top

/-- Extending the left ideal generated by `s : Set B` to `A ⊗[R] B` yields the left ideal generated
by the image of `s` under the right tensor inclusion. -/
theorem rightTensorIdeal_span (s : Set B) : rightTensorIdeal R A (Ideal.span s) =
      Ideal.span
        ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)) '' s) := by
  rw [rightTensorIdeal_def, Ideal.map_span]
  rfl

end RightBasic

section SymmetryAndTwoSided

variable (R : Type u) {A : Type v} {B : Type w}
variable [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

variable (B) in
/-- Pushing a left tensor ideal forward along the canonical tensor flip exchanges it with the
corresponding right tensor ideal. -/
theorem map_comm_leftTensorIdeal (I : Ideal A) :
    Ideal.map (Algebra.TensorProduct.comm R A B : (A ⊗[R] B) →+* (B ⊗[R] A))
        (I.leftTensorIdeal R B) = I.rightTensorIdeal R B := by
  rw [leftTensorIdeal_def, rightTensorIdeal_def, Ideal.map_map]
  rfl

scoped[PaperLib] attribute [simp, grind =] PaperLib.Ideal.map_comm_leftTensorIdeal

variable (A) in
/-- Pushing a right tensor ideal forward along the canonical tensor flip exchanges it with the
corresponding left tensor ideal. -/
theorem map_comm_rightTensorIdeal (J : Ideal B) :
    Ideal.map (Algebra.TensorProduct.comm R A B : (A ⊗[R] B) →+* (B ⊗[R] A))
        (J.rightTensorIdeal R A) = J.leftTensorIdeal R A := by
  rw [rightTensorIdeal_def, leftTensorIdeal_def, Ideal.map_map]
  rfl

scoped[PaperLib] attribute [simp, grind =] PaperLib.Ideal.map_comm_rightTensorIdeal

/-- Pushing the sum of a left tensor ideal and a right tensor ideal forward along the canonical
tensor flip exchanges the two summands. -/
theorem map_comm_leftTensorIdeal_sup_rightTensorIdeal (I : Ideal A) (J : Ideal B) :
    Ideal.map (Algebra.TensorProduct.comm R A B : (A ⊗[R] B) →+* (B ⊗[R] A))
        (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) =
      J.leftTensorIdeal R A ⊔ I.rightTensorIdeal R B := by
  rw [Ideal.map_sup, map_comm_leftTensorIdeal, map_comm_rightTensorIdeal, sup_comm]

section
open scoped PaperLib

variable (B) in
/-- Extending a two-sided ideal of `A` along the left tensor inclusion yields a two-sided ideal of
`A ⊗[R] B`, without requiring surjectivity of the inclusion. -/
theorem instIsTwoSidedLeftTensorIdeal (I : Ideal A) [I.IsTwoSided] :
    (I.leftTensorIdeal R B).IsTwoSided where
  mul_mem_of_left {z} u hz := by
    induction u using TensorProduct.inductionOn with
    | tmul a' b' =>
      rw [← Ideal.span_eq I, leftTensorIdeal_span] at hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨a, ha, rfl⟩
        rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact tmul_mem_leftTensorIdeal R B (I.mul_mem_right a' ha) b'
      | zero => rw [zero_mul]; exact (I.leftTensorIdeal R B).zero_mem
      | add x y _ _ hx hy => rw [add_mul]; exact (I.leftTensorIdeal R B).add_mem hx hy
      | smul w x _ hx =>
        rw [smul_eq_mul, mul_assoc]
        exact (I.leftTensorIdeal R B).mul_mem_left w hx
    | add u₁ u₂ hu₁ hu₂ =>
      rw [mul_add]
      exact (I.leftTensorIdeal R B).add_mem hu₁ hu₂

scoped[PaperLib] attribute [instance] PaperLib.Ideal.instIsTwoSidedLeftTensorIdeal

variable (A) in
/-- Extending a two-sided ideal of `B` along the right tensor inclusion yields a two-sided ideal of
`A ⊗[R] B`, without requiring surjectivity of the inclusion. -/
theorem instIsTwoSidedRightTensorIdeal (J : Ideal B) [J.IsTwoSided] :
    (J.rightTensorIdeal R A).IsTwoSided where
  mul_mem_of_left {z} u hz := by
    let σ := Algebra.TensorProduct.comm R A B
    have hz' : σ z ∈ J.leftTensorIdeal R A := by
      rw [← map_comm_rightTensorIdeal R A J]
      exact Ideal.mem_map_of_mem (σ : (A ⊗[R] B) →+* (B ⊗[R] A)) hz
    have hmul : σ (z * u) ∈ J.leftTensorIdeal R A := by
      rw [map_mul]
      exact Ideal.mul_mem_right (σ u) (J.leftTensorIdeal R A) hz'
    have hback : Algebra.TensorProduct.comm R B A (σ (z * u)) ∈ J.rightTensorIdeal R A := by
      rw [← map_comm_leftTensorIdeal R A J]
      exact Ideal.mem_map_of_mem
        (Algebra.TensorProduct.comm R B A : (B ⊗[R] A) →+* (A ⊗[R] B)) hmul
    rwa [← Algebra.TensorProduct.comm_symm, AlgEquiv.symm_apply_apply] at hback

scoped[PaperLib] attribute [instance] PaperLib.Ideal.instIsTwoSidedRightTensorIdeal

end

end SymmetryAndTwoSided

/-! ### 2. Multiplicativity, disjoint-factor commutativity, and linear-retraction faithfulness -/

section MulAndRetract

open scoped PaperLib

private lemma map_mul_of_isTwoSided {S T : Type*} [Semiring S] [Semiring T] (f : S →+* T)
    (I₁ I₂ : Ideal S) [I₁.IsTwoSided] [(Ideal.map f I₁).IsTwoSided] :
    Ideal.map f (I₁ * I₂) = Ideal.map f I₁ * Ideal.map f I₂ := by
  have : (Ideal.span (I₁ : Set S)).IsTwoSided := by rwa [Ideal.span_eq]
  have : (Ideal.span (f '' (I₁ : Set S))).IsTwoSided := by
    rwa [← Ideal.map_span, Ideal.span_eq]
  rw [← Ideal.span_eq I₁, ← Ideal.span_eq I₂, Ideal.span_mul_span, Ideal.map_span,
    Ideal.map_span, Ideal.map_span, Set.image_mul, Ideal.span_mul_span]

section Mul

variable (R : Type u) {A : Type v} {B : Type w}
variable [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

variable (B) in
/-- Extending left ideals of `A` to `A ⊗[R] B` preserves ideal products whenever the first factor is
two-sided. -/
theorem leftTensorIdeal_mul (I₁ I₂ : Ideal A) [I₁.IsTwoSided] :
    (I₁ * I₂).leftTensorIdeal R B = I₁.leftTensorIdeal R B * I₂.leftTensorIdeal R B := by
  have :
      (Ideal.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)).toRingHom
        I₁).IsTwoSided := by
    rw [← leftTensorIdeal_def]; infer_instance
  rw [leftTensorIdeal_def, leftTensorIdeal_def, leftTensorIdeal_def]
  exact map_mul_of_isTwoSided _ I₁ I₂

variable (A) in
/-- Extending left ideals of `B` to `A ⊗[R] B` preserves ideal products whenever the first factor is
two-sided. -/
theorem rightTensorIdeal_mul (J₁ J₂ : Ideal B) [J₁.IsTwoSided] :
    (J₁ * J₂).rightTensorIdeal R A = J₁.rightTensorIdeal R A * J₂.rightTensorIdeal R A := by
  have :
      (Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom
        J₁).IsTwoSided := by
    rw [← rightTensorIdeal_def]; infer_instance
  rw [rightTensorIdeal_def, rightTensorIdeal_def, rightTensorIdeal_def]
  exact map_mul_of_isTwoSided _ J₁ J₂

/-- The product `I.leftTensorIdeal R B * J.rightTensorIdeal R A` equals the left ideal of `A ⊗[R] B`
generated by pure tensors `a ⊗ₜ b` with `a ∈ I` and `b ∈ J` whenever `I` is two-sided. -/
theorem leftTensorIdeal_mul_rightTensorIdeal_eq_span (I : Ideal A) [I.IsTwoSided] (J : Ideal B) :
    I.leftTensorIdeal R B * J.rightTensorIdeal R A =
      Ideal.span {z : A ⊗[R] B | ∃ a ∈ I, ∃ b ∈ J, z = a ⊗ₜ[R] b} := by
  have :
      (Ideal.span
        ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)) ''
          (I : Set A))).IsTwoSided := by
    rw [← leftTensorIdeal_span, Ideal.span_eq]; infer_instance
  conv_lhs =>
    rw [← Ideal.span_eq I, ← Ideal.span_eq J, leftTensorIdeal_span, rightTensorIdeal_span,
      Ideal.span_mul_span]
  congr 1; ext z; simp [Set.mem_mul, eq_comm]

/-- The product `J.rightTensorIdeal R A * I.leftTensorIdeal R B` equals the left ideal of `A ⊗[R] B`
generated by pure tensors `a ⊗ₜ b` with `a ∈ I` and `b ∈ J` whenever `J` is two-sided. -/
theorem rightTensorIdeal_mul_leftTensorIdeal_eq_span (I : Ideal A) (J : Ideal B) [J.IsTwoSided] :
    J.rightTensorIdeal R A * I.leftTensorIdeal R B =
      Ideal.span {z : A ⊗[R] B | ∃ a ∈ I, ∃ b ∈ J, z = a ⊗ₜ[R] b} := by
  have :
      (Ideal.span
        ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)) ''
          (J : Set B))).IsTwoSided := by
    rw [← rightTensorIdeal_span, Ideal.span_eq]; infer_instance
  conv_lhs =>
    rw [← Ideal.span_eq I, ← Ideal.span_eq J, leftTensorIdeal_span, rightTensorIdeal_span,
      Ideal.span_mul_span]
  congr 1; ext z
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, by simp⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨1 ⊗ₜ[R] b, ⟨b, hb, rfl⟩, a ⊗ₜ[R] 1, ⟨a, ha, rfl⟩, by simp⟩

/-- Extended two-sided ideals from the left and right tensor factors commute under ideal
multiplication in `A ⊗[R] B`. -/
theorem leftTensorIdeal_mul_rightTensorIdeal_comm (I : Ideal A) [I.IsTwoSided]
    (J : Ideal B) [J.IsTwoSided] :
    I.leftTensorIdeal R B * J.rightTensorIdeal R A =
      J.rightTensorIdeal R A * I.leftTensorIdeal R B := by
  rw [leftTensorIdeal_mul_rightTensorIdeal_eq_span, rightTensorIdeal_mul_leftTensorIdeal_eq_span]

/-- The product `I.leftTensorIdeal R B * J.rightTensorIdeal R A` is contained in the intersection of
the two extended tensor ideals whenever `I` is two-sided. -/
theorem leftTensorIdeal_mul_rightTensorIdeal_le_inf (I : Ideal A) [I.IsTwoSided] (J : Ideal B) :
    I.leftTensorIdeal R B * J.rightTensorIdeal R A ≤
      I.leftTensorIdeal R B ⊓ J.rightTensorIdeal R A :=
  Ideal.mul_le_inf

/-- The product `J.rightTensorIdeal R A * I.leftTensorIdeal R B` is contained in the intersection
`I.leftTensorIdeal R B ⊓ J.rightTensorIdeal R A` whenever `J` is two-sided. -/
theorem rightTensorIdeal_mul_leftTensorIdeal_le_inf (I : Ideal A) (J : Ideal B) [J.IsTwoSided] :
    J.rightTensorIdeal R A * I.leftTensorIdeal R B ≤
      I.leftTensorIdeal R B ⊓ J.rightTensorIdeal R A :=
  Ideal.mul_le_inf.trans (inf_comm _ _).le

end Mul

section Retract

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- In the presence of an `R`-linear functional `ε : B →ₗ[R] R` with `ε 1 = 1`, pulling back
`I.leftTensorIdeal R B` along `Algebra.TensorProduct.includeLeft` recovers any left ideal `I` of
`A`. -/
theorem comap_includeLeft_leftTensorIdeal_of_apply_one_eq_one {ε : B →ₗ[R] R} (hε : ε 1 = 1)
    (I : Ideal A) :
    Ideal.comap
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)).toRingHom
        (I.leftTensorIdeal R B) = I := by
  refine le_antisymm (fun a ha ↦ ?_) (by rw [leftTensorIdeal_def]; exact Ideal.le_comap_map)
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeLeft_apply, mem_leftTensorIdeal_iff] at ha
  rcases ha with ⟨w, hw⟩
  let slice : A ⊗[R] B →ₗ[R] A := (TensorProduct.rid R A).toLinearMap ∘ₗ LinearMap.lTensor A ε
  have hslice : ∀ u : I.restrictScalars R ⊗[R] B,
      slice (((I.restrictScalars R).subtype.rTensor B) u) ∈ I := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul x b =>
      simpa only [slice, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
        Submodule.coe_subtype, LinearMap.rTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def]
        using I.mul_mem_left (algebraMap R A (ε b)) x.2
    | add u₁ u₂ hu₁ hu₂ => simpa only [map_add] using I.add_mem hu₁ hu₂
  have hmem := hslice w
  have hval : slice (a ⊗ₜ[R] (1 : B)) = a := by
    simp only [slice, LinearMap.comp_apply, LinearMap.lTensor_tmul, hε,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul]
  rwa [hw, hval] at hmem

/-- Under an `R`-linear functional `ε : B →ₗ[R] R` with `ε 1 = 1`, `Ideal.leftTensorIdeal R B`
reflects and preserves inclusion of left ideals of `A`. -/
theorem leftTensorIdeal_le_leftTensorIdeal_iff_of_apply_one_eq_one {ε : B →ₗ[R] R}
    (hε : ε 1 = 1) {I₁ I₂ : Ideal A} :
    I₁.leftTensorIdeal R B ≤ I₂.leftTensorIdeal R B ↔ I₁ ≤ I₂ :=
  ⟨fun h ↦ by
    have h' := Ideal.comap_mono
      (f := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)).toRingHom) h
    rwa [comap_includeLeft_leftTensorIdeal_of_apply_one_eq_one hε,
      comap_includeLeft_leftTensorIdeal_of_apply_one_eq_one hε] at h',
    leftTensorIdeal_mono R B⟩

/-- Under an `R`-linear functional `ε : B →ₗ[R] R` with `ε 1 = 1`, left ideal extension
`Ideal.leftTensorIdeal R B` is injective on `Ideal A`. -/
theorem leftTensorIdeal_injective_of_apply_one_eq_one {ε : B →ₗ[R] R} (hε : ε 1 = 1) :
    Function.Injective (Ideal.leftTensorIdeal R B (A := A)) := fun I₁ I₂ h ↦ by
  have h' := congrArg
    (Ideal.comap
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)).toRingHom) h
  rwa [comap_includeLeft_leftTensorIdeal_of_apply_one_eq_one hε,
    comap_includeLeft_leftTensorIdeal_of_apply_one_eq_one hε] at h'

/-- In the presence of an `R`-linear functional `η : A →ₗ[R] R` with `η 1 = 1`, pulling back
`J.rightTensorIdeal R A` along `Algebra.TensorProduct.includeRight` recovers any left ideal `J` of
`B`. -/
theorem comap_includeRight_rightTensorIdeal_of_apply_one_eq_one {η : A →ₗ[R] R} (hη : η 1 = 1)
    (J : Ideal B) :
    Ideal.comap
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom
        (J.rightTensorIdeal R A) = J := by
  refine le_antisymm (fun b hb ↦ ?_) (by rw [rightTensorIdeal_def]; exact Ideal.le_comap_map)
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, mem_rightTensorIdeal_iff] at hb
  rcases hb with ⟨w, hw⟩
  let slice : A ⊗[R] B →ₗ[R] B := (TensorProduct.lid R B).toLinearMap ∘ₗ LinearMap.rTensor B η
  have hslice : ∀ u : A ⊗[R] J.restrictScalars R,
      slice (((J.restrictScalars R).subtype.lTensor A) u) ∈ J := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul a y =>
      simpa only [slice, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
        Submodule.coe_subtype, LinearMap.lTensor_tmul, TensorProduct.lid_tmul, Algebra.smul_def]
        using J.mul_mem_left (algebraMap R B (η a)) y.2
    | add u₁ u₂ hu₁ hu₂ => simpa only [map_add] using J.add_mem hu₁ hu₂
  have hmem := hslice w
  have hval : slice ((1 : A) ⊗ₜ[R] b) = b := by
    simp only [slice, LinearMap.comp_apply, LinearMap.rTensor_tmul, hη,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]
  rwa [hw, hval] at hmem

/-- Under an `R`-linear functional `η : A →ₗ[R] R` with `η 1 = 1`, `Ideal.rightTensorIdeal R A`
reflects and preserves inclusion of left ideals of `B`. -/
theorem rightTensorIdeal_le_rightTensorIdeal_iff_of_apply_one_eq_one {η : A →ₗ[R] R}
    (hη : η 1 = 1) {J₁ J₂ : Ideal B} :
    J₁.rightTensorIdeal R A ≤ J₂.rightTensorIdeal R A ↔ J₁ ≤ J₂ :=
  ⟨fun h ↦ by
    have h' := Ideal.comap_mono
      (f := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom) h
    rwa [comap_includeRight_rightTensorIdeal_of_apply_one_eq_one hη,
      comap_includeRight_rightTensorIdeal_of_apply_one_eq_one hη] at h',
    rightTensorIdeal_mono R A⟩

/-- Under an `R`-linear functional `η : A →ₗ[R] R` with `η 1 = 1`, right ideal extension
`Ideal.rightTensorIdeal R A` is injective on `Ideal B`. -/
theorem rightTensorIdeal_injective_of_apply_one_eq_one {η : A →ₗ[R] R} (hη : η 1 = 1) :
    Function.Injective (Ideal.rightTensorIdeal R A (B := B)) := fun J₁ J₂ h ↦ by
  have h' := congrArg
    (Ideal.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom) h
  rwa [comap_includeRight_rightTensorIdeal_of_apply_one_eq_one hη,
    comap_includeRight_rightTensorIdeal_of_apply_one_eq_one hη] at h'

end Retract

end MulAndRetract

end Ideal

/-! ### 3. Explicit noncommutative quotient-algebra equivalences -/

namespace Algebra.TensorProduct

open _root_.Algebra.TensorProduct
open scoped PaperLib

private lemma liftₐ_mk {R₁ A B : Type*} [CommSemiring R₁] [Ring A] [Semiring B]
    [Algebra R₁ A] [Algebra R₁ B] (I : Ideal A) [I.IsTwoSided]
    (f : A →ₐ[R₁] B) (hI : ∀ a : A, a ∈ I → f a = 0) (a : A) :
    Ideal.Quotient.liftₐ I f hI (Ideal.Quotient.mk I a) = f a :=
  DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I f hI) a

section LeftQuotient

variable (R : Type u) {A : Type v} (B : Type w)
variable [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- Canonical forward `R`-algebra homomorphism `(A ⧸ I) ⊗[R] B →ₐ[R] (A ⊗[R] B) ⧸ I.leftTensorIdeal
R B` for a two-sided ideal `I` of a not necessarily commutative `R`-algebra `A`. -/
def leftQuotientToAlgHom (I : Ideal A) [I.IsTwoSided] :
    (A ⧸ I) ⊗[R] B →ₐ[R] (A ⊗[R] B) ⧸ I.leftTensorIdeal R B :=
  lift
    (Ideal.Quotient.liftₐ I
      ((Ideal.Quotient.mkₐ R (I.leftTensorIdeal R B)).comp
        (includeLeft (R := R) (S := R) (A := A) (B := B)))
      fun _ ha ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.includeLeft_mem_leftTensorIdeal R B ha)
    ((Ideal.Quotient.mkₐ R (I.leftTensorIdeal R B)).comp
      (includeRight (R := R) (A := A) (B := B)))
    fun x b ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (((Commute.one_right a).tmul (Commute.one_left b)).map
        (Ideal.Quotient.mk (I.leftTensorIdeal R B)))

/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.leftQuotientToAlgHom` on its right
factor inclusion. -/
theorem leftQuotientToAlgHom_def (I : Ideal A) [I.IsTwoSided] :
    (leftQuotientToAlgHom R B I).comp includeRight =
      (Ideal.Quotient.mkₐ R (I.leftTensorIdeal R B)).comp
        (includeRight (R := R) (A := A) (B := B)) :=
  lift_comp_includeRight' _ _ _

/-- Evaluating `leftQuotientToAlgHom` on a pure tensor `Quotient.mk I a ⊗ₜ b` yields the class of
`a ⊗ₜ b` modulo `I.leftTensorIdeal R B`. -/
@[simp, grind =] theorem leftQuotientToAlgHom_tmul (I : Ideal A) [I.IsTwoSided] (a : A) (b : B) :
    leftQuotientToAlgHom R B I (Ideal.Quotient.mk I a ⊗ₜ[R] b) =
      Ideal.Quotient.mk (I.leftTensorIdeal R B) (a ⊗ₜ[R] b) := by
  rw [leftQuotientToAlgHom, lift_tmul, liftₐ_mk]
  simp [← map_mul]

/-- Canonical inverse `R`-algebra homomorphism `(A ⊗[R] B) ⧸ I.leftTensorIdeal R B →ₐ[R] (A ⧸ I)
⊗[R] B` for a two-sided ideal `I` of `A`. -/
def leftQuotientInvAlgHom (I : Ideal A) [I.IsTwoSided] :
    (A ⊗[R] B) ⧸ I.leftTensorIdeal R B →ₐ[R] (A ⧸ I) ⊗[R] B :=
  Ideal.Quotient.liftₐ (I.leftTensorIdeal R B)
    (map (Ideal.Quotient.mkₐ R I) (AlgHom.id R B))
    ((Ideal.leftTensorIdeal_le_iff R B (J := RingHom.ker
      (map (Ideal.Quotient.mkₐ R I) (AlgHom.id R B)).toRingHom)).mpr fun a ha ↦ by
      change Ideal.Quotient.mk I a ⊗ₜ[R] (1 : B) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.zero_tmul])

/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.leftQuotientInvAlgHom` along the
quotient projection. -/
theorem leftQuotientInvAlgHom_def (I : Ideal A) [I.IsTwoSided] :
    (leftQuotientInvAlgHom R B I).comp (Ideal.Quotient.mkₐ R (I.leftTensorIdeal R B)) =
      map (Ideal.Quotient.mkₐ R I) (AlgHom.id R B) :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- Evaluating `leftQuotientInvAlgHom` on the quotient class of `z` applies
`map (Ideal.Quotient.mkₐ R I) (AlgHom.id R B)` to `z`. -/
@[simp, grind =] theorem leftQuotientInvAlgHom_mk (I : Ideal A) [I.IsTwoSided] (z : A ⊗[R] B) :
    leftQuotientInvAlgHom R B I (Ideal.Quotient.mk (I.leftTensorIdeal R B) z) =
      map (Ideal.Quotient.mkₐ R I) (AlgHom.id R B) z := by
  rfl

/-- Canonical choice-free `R`-algebra isomorphism `(A ⧸ I) ⊗[R] B ≃ₐ[R] (A ⊗[R] B) ⧸
I.leftTensorIdeal R B` for a two-sided ideal `I` of a not necessarily commutative `R`-algebra `A`
and an arbitrary `R`-algebra `B`. -/
def leftQuotientAlgEquiv (I : Ideal A) [I.IsTwoSided] :
    (A ⧸ I) ⊗[R] B ≃ₐ[R] (A ⊗[R] B) ⧸ I.leftTensorIdeal R B :=
  AlgEquiv.ofAlgHom (leftQuotientToAlgHom R B I) (leftQuotientInvAlgHom R B I)
    (Ideal.Quotient.algHom_ext _ <| ext' fun a b ↦ by simp)
    (ext' fun x b ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; simp)

/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.leftQuotientAlgEquiv` via its
underlying forward `R`-algebra homomorphism. -/
theorem leftQuotientAlgEquiv_def (I : Ideal A) [I.IsTwoSided] :
    (leftQuotientAlgEquiv R B I).toAlgHom = leftQuotientToAlgHom R B I := by
  rfl

/-- Explicit characterization of the inverse of
`PaperLib.Algebra.TensorProduct.leftQuotientAlgEquiv` via `leftQuotientInvAlgHom`. -/
theorem leftQuotientAlgEquiv_symm_def (I : Ideal A) [I.IsTwoSided] :
    (leftQuotientAlgEquiv R B I).symm.toAlgHom = leftQuotientInvAlgHom R B I := by
  rfl

/-- Evaluating `leftQuotientAlgEquiv` on `Quotient.mk I a ⊗ₜ b` yields the class of `a ⊗ₜ b`
modulo `I.leftTensorIdeal R B`. -/
@[simp, grind =] theorem leftQuotientAlgEquiv_tmul (I : Ideal A) [I.IsTwoSided] (a : A) (b : B) :
    leftQuotientAlgEquiv R B I (Ideal.Quotient.mk I a ⊗ₜ[R] b) =
      Ideal.Quotient.mk (I.leftTensorIdeal R B) (a ⊗ₜ[R] b) :=
  leftQuotientToAlgHom_tmul R B I a b

/-- Evaluating `leftQuotientAlgEquiv` on `1 ⊗ₜ b` yields the class of `1 ⊗ₜ b` modulo
`I.leftTensorIdeal R B`. -/
@[simp, grind =] theorem leftQuotientAlgEquiv_one_tmul (I : Ideal A) [I.IsTwoSided] (b : B) :
    leftQuotientAlgEquiv R B I (1 ⊗ₜ[R] b) =
      Ideal.Quotient.mk (I.leftTensorIdeal R B) (1 ⊗ₜ[R] b) := by
  simpa only [map_one] using leftQuotientAlgEquiv_tmul R B I 1 b

/-- Evaluating the inverse of `leftQuotientAlgEquiv` on the quotient class of `z` applies
`map (Ideal.Quotient.mkₐ R I) (AlgHom.id R B)` to `z`. -/
@[simp, grind =] theorem leftQuotientAlgEquiv_symm_mk (I : Ideal A) [I.IsTwoSided] (z : A ⊗[R] B) :
    (leftQuotientAlgEquiv R B I).symm (Ideal.Quotient.mk (I.leftTensorIdeal R B) z) =
      map (Ideal.Quotient.mkₐ R I) (AlgHom.id R B) z := by
  rfl

end LeftQuotient

section RightQuotient

variable (R : Type u) {S : Type*} (A : Type v) {B : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [Ring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
variable [Ring B] [Algebra R B]

variable (S) in
/-- Canonical forward `S`-algebra homomorphism `A ⊗[R] (B ⧸ J) →ₐ[S] (A ⊗[R] B) ⧸ J.rightTensorIdeal
R A` for a two-sided ideal `J` of a not necessarily commutative `R`-algebra `B` and an associative
`S`-algebra `A` compatible with `R` (in particular when `A` is a commutative `S`-algebra). -/
def rightQuotientScalarToAlgHom (J : Ideal B) [J.IsTwoSided] :
    A ⊗[R] (B ⧸ J) →ₐ[S] (A ⊗[R] B) ⧸ J.rightTensorIdeal R A :=
  lift
    ((Ideal.Quotient.mkₐ S (J.rightTensorIdeal R A)).comp
      (includeLeft (R := R) (S := S) (A := A) (B := B)))
    (Ideal.Quotient.liftₐ J
      ((Ideal.Quotient.mkₐ R (J.rightTensorIdeal R A)).comp
        (includeRight (R := R) (A := A) (B := B)))
      fun _ hb ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.includeRight_mem_rightTensorIdeal R A hb)
    fun a y ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (((Commute.one_right a).tmul (Commute.one_left b)).map
        (Ideal.Quotient.mk (J.rightTensorIdeal R A)))

variable (S) in
/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.rightQuotientScalarToAlgHom` on its
left factor `S`-algebra inclusion. -/
theorem rightQuotientScalarToAlgHom_def (J : Ideal B) [J.IsTwoSided] :
    (rightQuotientScalarToAlgHom R S A J).comp includeLeft =
      (Ideal.Quotient.mkₐ S (J.rightTensorIdeal R A)).comp
        (includeLeft (R := R) (S := S) (A := A) (B := B)) :=
  lift_comp_includeLeft _ _ _

variable (S) in
/-- Evaluating `rightQuotientScalarToAlgHom` on `a ⊗ₜ Quotient.mk J b` yields the class of
`a ⊗ₜ b` modulo `J.rightTensorIdeal R A`. -/
@[simp, grind =]
theorem rightQuotientScalarToAlgHom_tmul (J : Ideal B) [J.IsTwoSided] (a : A) (b : B) :
    rightQuotientScalarToAlgHom R S A J (a ⊗ₜ[R] Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (J.rightTensorIdeal R A) (a ⊗ₜ[R] b) := by
  rw [rightQuotientScalarToAlgHom, lift_tmul, liftₐ_mk]
  simp [← map_mul]

variable (S) in
/-- Canonical inverse `S`-algebra homomorphism `(A ⊗[R] B) ⧸ J.rightTensorIdeal R A →ₐ[S] A ⊗[R] (B
⧸ J)` for a two-sided ideal `J` of `B`. -/
def rightQuotientScalarInvAlgHom (J : Ideal B) [J.IsTwoSided] :
    (A ⊗[R] B) ⧸ J.rightTensorIdeal R A →ₐ[S] A ⊗[R] (B ⧸ J) :=
  Ideal.Quotient.liftₐ (J.rightTensorIdeal R A)
    (map (AlgHom.id S A) (Ideal.Quotient.mkₐ R J))
    ((Ideal.rightTensorIdeal_le_iff R A (J := RingHom.ker
      (map (AlgHom.id S A) (Ideal.Quotient.mkₐ R J)).toRingHom)).mpr fun b hb ↦ by
      change (1 : A) ⊗ₜ[R] Ideal.Quotient.mk J b = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, TensorProduct.tmul_zero])

variable (S) in
/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.rightQuotientScalarInvAlgHom` along
the quotient projection. -/
theorem rightQuotientScalarInvAlgHom_def (J : Ideal B) [J.IsTwoSided] :
    (rightQuotientScalarInvAlgHom R S A J).comp (Ideal.Quotient.mkₐ S (J.rightTensorIdeal R A)) =
      map (AlgHom.id S A) (Ideal.Quotient.mkₐ R J) :=
  Ideal.Quotient.liftₐ_comp _ _ _

variable (S) in
/-- Evaluating `rightQuotientScalarInvAlgHom` on the quotient class of `z` applies
`map (AlgHom.id S A) (Ideal.Quotient.mkₐ R J)` to `z`. -/
@[simp, grind =]
theorem rightQuotientScalarInvAlgHom_mk (J : Ideal B) [J.IsTwoSided] (z : A ⊗[R] B) :
    rightQuotientScalarInvAlgHom R S A J (Ideal.Quotient.mk (J.rightTensorIdeal R A) z) =
      map (AlgHom.id S A) (Ideal.Quotient.mkₐ R J) z := by
  rfl

variable (S) in
/-- Canonical choice-free `S`-algebra isomorphism `A ⊗[R] (B ⧸ J) ≃ₐ[S] (A ⊗[R] B) ⧸
J.rightTensorIdeal R A` when `A` is an `S`-algebra compatible with `R` (in particular when `A` is
commutative) and `B` is an arbitrary noncommutative `R`-algebra with two-sided ideal `J`. -/
def rightQuotientScalarAlgEquiv (J : Ideal B) [J.IsTwoSided] :
    A ⊗[R] (B ⧸ J) ≃ₐ[S] (A ⊗[R] B) ⧸ J.rightTensorIdeal R A :=
  AlgEquiv.ofAlgHom (rightQuotientScalarToAlgHom R S A J) (rightQuotientScalarInvAlgHom R S A J)
    (Ideal.Quotient.algHom_ext _ <| ext' fun a b ↦ by simp)
    (ext' fun a y ↦ by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y; simp)

variable (S) in
/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.rightQuotientScalarAlgEquiv` via
`rightQuotientScalarToAlgHom`. -/
theorem rightQuotientScalarAlgEquiv_def (J : Ideal B) [J.IsTwoSided] :
    (rightQuotientScalarAlgEquiv R S A J).toAlgHom = rightQuotientScalarToAlgHom R S A J := by
  rfl

variable (S) in
/-- Explicit characterization of the inverse of
`PaperLib.Algebra.TensorProduct.rightQuotientScalarAlgEquiv` via `rightQuotientScalarInvAlgHom`. -/
theorem rightQuotientScalarAlgEquiv_symm_def (J : Ideal B) [J.IsTwoSided] :
    (rightQuotientScalarAlgEquiv R S A J).symm.toAlgHom =
      rightQuotientScalarInvAlgHom R S A J := by
  rfl

variable (S) in
/-- Evaluating `rightQuotientScalarAlgEquiv` on `a ⊗ₜ Quotient.mk J b` yields the class of
`a ⊗ₜ b` modulo `J.rightTensorIdeal R A`. -/
@[simp, grind =]
theorem rightQuotientScalarAlgEquiv_tmul (J : Ideal B) [J.IsTwoSided] (a : A) (b : B) :
    rightQuotientScalarAlgEquiv R S A J (a ⊗ₜ[R] Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (J.rightTensorIdeal R A) (a ⊗ₜ[R] b) :=
  rightQuotientScalarToAlgHom_tmul R S A J a b

variable (S) in
/-- Evaluating `rightQuotientScalarAlgEquiv` on `a ⊗ₜ 1` yields the class of `a ⊗ₜ 1` modulo
`J.rightTensorIdeal R A`. -/
@[simp, grind =] theorem rightQuotientScalarAlgEquiv_tmul_one (J : Ideal B) [J.IsTwoSided] (a : A) :
    rightQuotientScalarAlgEquiv R S A J (a ⊗ₜ[R] 1) =
      Ideal.Quotient.mk (J.rightTensorIdeal R A) (a ⊗ₜ[R] 1) := by
  simpa only [map_one] using rightQuotientScalarAlgEquiv_tmul R S A J a 1

variable (S) in
/-- Evaluating the inverse of `rightQuotientScalarAlgEquiv` on the quotient class of `z` applies
`map (AlgHom.id S A) (Ideal.Quotient.mkₐ R J)` to `z`. -/
@[simp, grind =]
theorem rightQuotientScalarAlgEquiv_symm_mk (J : Ideal B) [J.IsTwoSided] (z : A ⊗[R] B) :
    (rightQuotientScalarAlgEquiv R S A J).symm
        (Ideal.Quotient.mk (J.rightTensorIdeal R A) z) =
      map (AlgHom.id S A) (Ideal.Quotient.mkₐ R J) z := by
  rfl

end RightQuotient

section RightQuotientBase

variable (R : Type u) (A : Type v) {B : Type w}
variable [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- Canonical choice-free `R`-algebra isomorphism `A ⊗[R] (B ⧸ J) ≃ₐ[R] (A ⊗[R] B) ⧸
J.rightTensorIdeal R A` for arbitrary noncommutative `R`-algebras `A` and `B` and a two-sided ideal
`J` of `B`. -/
def rightQuotientAlgEquiv (J : Ideal B) [J.IsTwoSided] :
    A ⊗[R] (B ⧸ J) ≃ₐ[R] (A ⊗[R] B) ⧸ J.rightTensorIdeal R A :=
  rightQuotientScalarAlgEquiv R R A J

/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.rightQuotientAlgEquiv` as the
`S = R` specialization of `rightQuotientScalarAlgEquiv`. -/
theorem rightQuotientAlgEquiv_def (J : Ideal B) [J.IsTwoSided] :
    rightQuotientAlgEquiv R A J = rightQuotientScalarAlgEquiv R R A J := by
  rfl

/-- Explicit characterization of the inverse of
`PaperLib.Algebra.TensorProduct.rightQuotientAlgEquiv` via `rightQuotientScalarInvAlgHom`. -/
theorem rightQuotientAlgEquiv_symm_def (J : Ideal B) [J.IsTwoSided] :
    (rightQuotientAlgEquiv R A J).symm.toAlgHom = rightQuotientScalarInvAlgHom R R A J := by
  rfl

/-- Evaluating `rightQuotientAlgEquiv` on `a ⊗ₜ Quotient.mk J b` yields the class of `a ⊗ₜ b`
modulo `J.rightTensorIdeal R A`. -/
@[simp, grind =] theorem rightQuotientAlgEquiv_tmul (J : Ideal B) [J.IsTwoSided] (a : A) (b : B) :
    rightQuotientAlgEquiv R A J (a ⊗ₜ[R] Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (J.rightTensorIdeal R A) (a ⊗ₜ[R] b) :=
  rightQuotientScalarAlgEquiv_tmul R R A J a b

/-- Evaluating `rightQuotientAlgEquiv` on `a ⊗ₜ 1` yields the class of `a ⊗ₜ 1` modulo
`J.rightTensorIdeal R A`. -/
@[simp, grind =] theorem rightQuotientAlgEquiv_tmul_one (J : Ideal B) [J.IsTwoSided] (a : A) :
    rightQuotientAlgEquiv R A J (a ⊗ₜ[R] 1) =
      Ideal.Quotient.mk (J.rightTensorIdeal R A) (a ⊗ₜ[R] 1) :=
  rightQuotientScalarAlgEquiv_tmul_one R R A J a

/-- Evaluating the inverse of `rightQuotientAlgEquiv` on the quotient class of `z` applies
`map (AlgHom.id R A) (Ideal.Quotient.mkₐ R J)` to `z`. -/
@[simp, grind =] theorem rightQuotientAlgEquiv_symm_mk (J : Ideal B) [J.IsTwoSided] (z : A ⊗[R] B) :
    (rightQuotientAlgEquiv R A J).symm (Ideal.Quotient.mk (J.rightTensorIdeal R A) z) =
      map (AlgHom.id R A) (Ideal.Quotient.mkₐ R J) z := by
  rfl

/-- Restricting scalars from `S` to `R` on `rightQuotientScalarAlgEquiv` recovers
`rightQuotientAlgEquiv`. -/
@[simp] theorem restrictScalars_rightQuotientScalarAlgEquiv {S : Type*} [CommRing S] [Algebra R S]
    [Algebra S A] [IsScalarTower R S A] (J : Ideal B) [J.IsTwoSided] :
    (rightQuotientScalarAlgEquiv R S A J).restrictScalars R = rightQuotientAlgEquiv R A J := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine ext' fun a y ↦ ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp

end RightQuotientBase

section TwoSidedQuotient

variable (R : Type u) {A : Type v} {B : Type w}
variable [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- Canonical forward `R`-algebra homomorphism `(A ⧸ I) ⊗[R] (B ⧸ J) →ₐ[R] (A ⊗[R] B) ⧸
(I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)` for two-sided ideals `I` of `A` and `J` of `B`. -/
def twoSidedQuotientToAlgHom (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided] :
    (A ⧸ I) ⊗[R] (B ⧸ J) →ₐ[R]
      (A ⊗[R] B) ⧸ (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) :=
  lift
    (Ideal.Quotient.liftₐ I
      ((Ideal.Quotient.mkₐ R (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)).comp
        (includeLeft (R := R) (S := R) (A := A) (B := B)))
      fun _ ha ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_sup_left (Ideal.includeLeft_mem_leftTensorIdeal R B ha))
    (Ideal.Quotient.liftₐ J
      ((Ideal.Quotient.mkₐ R (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)).comp
        (includeRight (R := R) (A := A) (B := B)))
      fun _ hb ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_sup_right (Ideal.includeRight_mem_rightTensorIdeal R A hb))
    fun x y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (((Commute.one_right a).tmul (Commute.one_left b)).map
        (Ideal.Quotient.mk (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)))

/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.twoSidedQuotientToAlgHom` along the
factorwise quotient projections. -/
theorem twoSidedQuotientToAlgHom_def (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided] :
    (twoSidedQuotientToAlgHom R I J).comp (map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)) =
      Ideal.Quotient.mkₐ R (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) := by
  refine ext' fun a b ↦ ?_
  rw [AlgHom.comp_apply, map_tmul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
    twoSidedQuotientToAlgHom, lift_tmul, liftₐ_mk, liftₐ_mk]
  simp [← map_mul]

/-- Evaluating `twoSidedQuotientToAlgHom` on `Quotient.mk I a ⊗ₜ Quotient.mk J b` yields the class
of `a ⊗ₜ b` modulo `I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A`. -/
@[simp, grind =]
theorem twoSidedQuotientToAlgHom_tmul (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided]
    (a : A) (b : B) :
    twoSidedQuotientToAlgHom R I J (Ideal.Quotient.mk I a ⊗ₜ[R] Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) (a ⊗ₜ[R] b) := by
  rw [twoSidedQuotientToAlgHom, lift_tmul, liftₐ_mk, liftₐ_mk]
  simp [← map_mul]

/-- Canonical inverse `R`-algebra homomorphism `(A ⊗[R] B) ⧸ (I.leftTensorIdeal R B ⊔
J.rightTensorIdeal R A) →ₐ[R] (A ⧸ I) ⊗[R] (B ⧸ J)` for two-sided ideals `I` of `A` and `J` of `B`.
-/
def twoSidedQuotientInvAlgHom (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided] :
    (A ⊗[R] B) ⧸ (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) →ₐ[R] (A ⧸ I) ⊗[R] (B ⧸ J) :=
  Ideal.Quotient.liftₐ (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)
    (map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J))
    (sup_le
      ((Ideal.leftTensorIdeal_le_iff R B (J := RingHom.ker
        (map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)).toRingHom)).mpr fun a ha ↦ by
        change Ideal.Quotient.mk I a ⊗ₜ[R] Ideal.Quotient.mk J 1 = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.zero_tmul])
      ((Ideal.rightTensorIdeal_le_iff R A (J := RingHom.ker
        (map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)).toRingHom)).mpr fun b hb ↦ by
        change Ideal.Quotient.mk I 1 ⊗ₜ[R] Ideal.Quotient.mk J b = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, TensorProduct.tmul_zero]))

/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.twoSidedQuotientInvAlgHom` along
the quotient projection. -/
theorem twoSidedQuotientInvAlgHom_def (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided] :
    (twoSidedQuotientInvAlgHom R I J).comp
        (Ideal.Quotient.mkₐ R (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)) =
      map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J) :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- Evaluating `twoSidedQuotientInvAlgHom` on the quotient class of `z` applies
`map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)` to `z`. -/
@[simp, grind =]
theorem twoSidedQuotientInvAlgHom_mk (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided]
    (z : A ⊗[R] B) :
    twoSidedQuotientInvAlgHom R I J
        (Ideal.Quotient.mk (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) z) =
      map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J) z := by
  rfl

/-- Canonical choice-free `R`-algebra isomorphism `(A ⧸ I) ⊗[R] (B ⧸ J) ≃ₐ[R] (A ⊗[R] B) ⧸
(I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)` for two-sided ideals `I` and `J` of arbitrary
noncommutative `R`-algebras `A` and `B`. -/
def twoSidedQuotientAlgEquiv (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided] :
    (A ⧸ I) ⊗[R] (B ⧸ J) ≃ₐ[R]
      (A ⊗[R] B) ⧸ (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) :=
  AlgEquiv.ofAlgHom (twoSidedQuotientToAlgHom R I J) (twoSidedQuotientInvAlgHom R I J)
    (Ideal.Quotient.algHom_ext _ <| ext' fun a b ↦ by simp)
    (ext' fun x y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp)

/-- Explicit characterization of `PaperLib.Algebra.TensorProduct.twoSidedQuotientAlgEquiv` via
`twoSidedQuotientToAlgHom`. -/
theorem twoSidedQuotientAlgEquiv_def (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided] :
    (twoSidedQuotientAlgEquiv R I J).toAlgHom = twoSidedQuotientToAlgHom R I J := by
  rfl

/-- Explicit characterization of the inverse of
`PaperLib.Algebra.TensorProduct.twoSidedQuotientAlgEquiv` via `twoSidedQuotientInvAlgHom`. -/
theorem twoSidedQuotientAlgEquiv_symm_def (I : Ideal A) [I.IsTwoSided]
    (J : Ideal B) [J.IsTwoSided] :
    (twoSidedQuotientAlgEquiv R I J).symm.toAlgHom = twoSidedQuotientInvAlgHom R I J := by
  rfl

/-- Evaluating `twoSidedQuotientAlgEquiv` on `Quotient.mk I a ⊗ₜ Quotient.mk J b` yields the class
of `a ⊗ₜ b` modulo `I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A`. -/
@[simp, grind =]
theorem twoSidedQuotientAlgEquiv_tmul (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided]
    (a : A) (b : B) :
    twoSidedQuotientAlgEquiv R I J (Ideal.Quotient.mk I a ⊗ₜ[R] Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) (a ⊗ₜ[R] b) :=
  twoSidedQuotientToAlgHom_tmul R I J a b

/-- Evaluating `twoSidedQuotientAlgEquiv` on `Quotient.mk I a ⊗ₜ 1` yields the class of `a ⊗ₜ 1`
modulo `I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A`. -/
@[simp, grind =] theorem twoSidedQuotientAlgEquiv_tmul_one (I : Ideal A) [I.IsTwoSided]
    (J : Ideal B) [J.IsTwoSided] (a : A) :
    twoSidedQuotientAlgEquiv R I J (Ideal.Quotient.mk I a ⊗ₜ[R] 1) =
      Ideal.Quotient.mk (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) (a ⊗ₜ[R] 1) := by
  simpa only [map_one] using twoSidedQuotientAlgEquiv_tmul R I J a 1

/-- Evaluating `twoSidedQuotientAlgEquiv` on `1 ⊗ₜ Quotient.mk J b` yields the class of `1 ⊗ₜ b`
modulo `I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A`. -/
@[simp, grind =] theorem twoSidedQuotientAlgEquiv_one_tmul (I : Ideal A) [I.IsTwoSided]
    (J : Ideal B) [J.IsTwoSided] (b : B) :
    twoSidedQuotientAlgEquiv R I J (1 ⊗ₜ[R] Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) (1 ⊗ₜ[R] b) := by
  simpa only [map_one] using twoSidedQuotientAlgEquiv_tmul R I J 1 b

/-- Evaluating the inverse of `twoSidedQuotientAlgEquiv` on the quotient class of `z` applies
`map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)` to `z`. -/
@[simp, grind =] theorem twoSidedQuotientAlgEquiv_symm_mk (I : Ideal A) [I.IsTwoSided]
    (J : Ideal B) [J.IsTwoSided] (z : A ⊗[R] B) :
    (twoSidedQuotientAlgEquiv R I J).symm
        (Ideal.Quotient.mk (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A) z) =
      map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J) z := by
  rfl

variable (B) in
/-- The canonical tensor flip intertwines `leftQuotientAlgEquiv` with `rightQuotientAlgEquiv` and
the quotient isomorphism induced by `Algebra.TensorProduct.comm R A B`. -/
theorem leftQuotientAlgEquiv_comm (I : Ideal A) [I.IsTwoSided] :
    (Algebra.TensorProduct.comm R (A ⧸ I) B).trans (rightQuotientAlgEquiv R B I) =
      (leftQuotientAlgEquiv R B I).trans
        (Ideal.quotientEquivAlg (I.leftTensorIdeal R B) (I.rightTensorIdeal R B)
          (Algebra.TensorProduct.comm R A B)
          (Ideal.map_comm_leftTensorIdeal R B I).symm) := by
  refine AlgEquiv.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x b =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, comm_tmul, rightQuotientAlgEquiv_tmul,
      leftQuotientAlgEquiv_tmul]
    rfl
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]

/-- The canonical tensor flip on `(A ⧸ I) ⊗[R] (B ⧸ J)` intertwines `twoSidedQuotientAlgEquiv` with
the quotient isomorphism induced on `(A ⊗[R] B) ⧸ (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)`
by `Algebra.TensorProduct.comm R A B`. -/
theorem twoSidedQuotientAlgEquiv_comm (I : Ideal A) [I.IsTwoSided] (J : Ideal B) [J.IsTwoSided] :
    (Algebra.TensorProduct.comm R (A ⧸ I) (B ⧸ J)).trans (twoSidedQuotientAlgEquiv R J I) =
      (twoSidedQuotientAlgEquiv R I J).trans
        (Ideal.quotientEquivAlg
          (I.leftTensorIdeal R B ⊔ J.rightTensorIdeal R A)
          (J.leftTensorIdeal R A ⊔ I.rightTensorIdeal R B)
          (Algebra.TensorProduct.comm R A B)
          (Ideal.map_comm_leftTensorIdeal_sup_rightTensorIdeal R I J).symm) := by
  refine AlgEquiv.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, comm_tmul, twoSidedQuotientAlgEquiv_tmul,
      twoSidedQuotientAlgEquiv_tmul]
    rfl
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]

end TwoSidedQuotient

end Algebra.TensorProduct

/-! ### 4. Concrete `2 × 2` integer matrix examples -/

namespace Ideal

open _root_.Ideal

private def matrixEntryZeroZeroLinearMap : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ where
  toFun X := X 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma matrixEntryZeroZeroLinearMap_one : matrixEntryZeroZeroLinearMap 1 = 1 :=
  rfl

/-- On the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`, the principal left ideal generated by
`(2 : Matrix (Fin 2) (Fin 2) ℤ)` is two-sided. -/
theorem instIsTwoSidedSpanTwoMatrixInt :
    (Ideal.span {(2 : Matrix (Fin 2) (Fin 2) ℤ)}).IsTwoSided where
  mul_mem_of_left {X} Y hX := by
    rw [Ideal.mem_span_singleton'] at hX ⊢
    rcases hX with ⟨A, rfl⟩
    exact ⟨A * Y, by rw [mul_two (A * Y), mul_two A, add_mul]⟩

scoped[PaperLib] attribute [instance] PaperLib.Ideal.instIsTwoSidedSpanTwoMatrixInt

/-- For `I = Ideal.span {(2 : Matrix (Fin 2) (Fin 2) ℤ)}`, the extended two-sided ideal
`I.leftTensorIdeal ℤ (Matrix (Fin 2) (Fin 2) ℤ)` is strictly larger than `⊥`. -/
theorem bot_lt_leftTensorIdeal_span_two_matrix_int : ⊥ <
      (Ideal.span {(2 : Matrix (Fin 2) (Fin 2) ℤ)}).leftTensorIdeal ℤ
        (Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  rw [← leftTensorIdeal_bot ℤ (Matrix (Fin 2) (Fin 2) ℤ)] at hbot
  have hspan : Ideal.span {(2 : Matrix (Fin 2) (Fin 2) ℤ)} = ⊥ :=
    leftTensorIdeal_injective_of_apply_one_eq_one matrixEntryZeroZeroLinearMap_one hbot
  have hmem : (2 : Matrix (Fin 2) (Fin 2) ℤ) ∈ (⊥ : Ideal (Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [← hspan]; exact Ideal.mem_span_singleton_self _
  rw [Submodule.mem_bot] at hmem
  have hval : (2 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := congr(($hmem) 0 0)
  have htwo : (2 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 2 := rfl
  omega

/-- For `I = Ideal.span {(2 : Matrix (Fin 2) (Fin 2) ℤ)}`, the extended two-sided ideal
`I.leftTensorIdeal ℤ (Matrix (Fin 2) (Fin 2) ℤ)` is strictly smaller than `⊤`. -/
theorem leftTensorIdeal_span_two_matrix_int_lt_top :
    (Ideal.span {(2 : Matrix (Fin 2) (Fin 2) ℤ)}).leftTensorIdeal ℤ
        (Matrix (Fin 2) (Fin 2) ℤ) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  rw [← leftTensorIdeal_top ℤ (Matrix (Fin 2) (Fin 2) ℤ)] at htop
  have hspan : Ideal.span {(2 : Matrix (Fin 2) (Fin 2) ℤ)} = ⊤ :=
    leftTensorIdeal_injective_of_apply_one_eq_one matrixEntryZeroZeroLinearMap_one htop
  have hmem : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ Ideal.span {(2 : Matrix (Fin 2) (Fin 2) ℤ)} := by
    rw [hspan]; exact Submodule.mem_top
  rw [Ideal.mem_span_singleton'] at hmem
  rcases hmem with ⟨A, hA⟩
  have hval : (A + A) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by rw [← mul_two A, hA]
  change A 0 0 + A 0 0 = 1 at hval
  omega

/-- The left ideal of `Matrix (Fin 2) (Fin 2) ℤ` consisting of matrices whose second column vanishes
identically (`∀ i, X i 1 = 0`). -/
def matrixColOneZeroIdeal : Ideal (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {X : Matrix (Fin 2) (Fin 2) ℤ | ∀ i : Fin 2, X i 1 = 0}
  zero_mem' _ := rfl
  add_mem' {X Y} hX hY i := by change X i 1 + Y i 1 = 0; rw [hX i, hY i, add_zero]
  smul_mem' A {X} hX i := by
    change (A * X) i 1 = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hX k, mul_zero]

/-- Explicit carrier characterization of `PaperLib.Ideal.matrixColOneZeroIdeal`. -/
theorem matrixColOneZeroIdeal_def : (matrixColOneZeroIdeal : Set (Matrix (Fin 2) (Fin 2) ℤ)) =
      {X : Matrix (Fin 2) (Fin 2) ℤ | ∀ i : Fin 2, X i 1 = 0} := by
  rfl

/-- A `2 × 2` integer matrix lies in `PaperLib.Ideal.matrixColOneZeroIdeal` if and only if its
second column vanishes identically. -/
theorem mem_matrixColOneZeroIdeal_iff {X : Matrix (Fin 2) (Fin 2) ℤ} :
    X ∈ matrixColOneZeroIdeal ↔ ∀ i : Fin 2, X i 1 = 0 :=
  Iff.rfl

/-- The left ideal `PaperLib.Ideal.matrixColOneZeroIdeal` of `Matrix (Fin 2) (Fin 2) ℤ` is not
two-sided. -/
theorem not_isTwoSided_matrixColOneZeroIdeal : ¬ matrixColOneZeroIdeal.IsTwoSided := by
  intro h
  have hE00 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) ∈ matrixColOneZeroIdeal :=
    fun i ↦ Matrix.single_apply_of_col_ne 0 i (by decide) 1
  have hE01 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) ∈ matrixColOneZeroIdeal := by
    have hmul := h.mul_mem_of_left (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)) hE00
    rwa [Matrix.single_mul_single_same, one_mul] at hmul
  have hval := hE01 0
  rw [Matrix.single_apply_same] at hval
  exact one_ne_zero hval

/-- Without two-sidedness of the base left ideal, the extended left tensor ideal
`matrixColOneZeroIdeal.leftTensorIdeal ℤ (Matrix (Fin 2) (Fin 2) ℤ)` in
`Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ` fails to be two-sided. -/
theorem not_isTwoSided_leftTensorIdeal_matrixColOneZeroIdeal :
    ¬ (matrixColOneZeroIdeal.leftTensorIdeal ℤ (Matrix (Fin 2) (Fin 2) ℤ)).IsTwoSided := by
  intro h
  let E00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let ι := Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ)
    (A := Matrix (Fin 2) (Fin 2) ℤ) (B := Matrix (Fin 2) (Fin 2) ℤ)
  have hE00 : E00 ∈ matrixColOneZeroIdeal :=
    fun i ↦ Matrix.single_apply_of_col_ne 0 i (by decide) 1
  have hmul :
      ι E00 * ι E01 ∈ matrixColOneZeroIdeal.leftTensorIdeal ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
    h.mul_mem_of_left (ι E01)
      (includeLeft_mem_leftTensorIdeal ℤ (Matrix (Fin 2) (Fin 2) ℤ) hE00)
  have hprod : E00 * E01 = E01 := by
    simpa only [E00, E01, one_mul] using
      (Matrix.single_mul_single_same (1 : ℤ) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : ℤ))
  rw [← map_mul, hprod] at hmul
  have hcomap :
      E01 ∈ Ideal.comap ι.toRingHom
        (matrixColOneZeroIdeal.leftTensorIdeal ℤ (Matrix (Fin 2) (Fin 2) ℤ)) := hmul
  rw [comap_includeLeft_leftTensorIdeal_of_apply_one_eq_one matrixEntryZeroZeroLinearMap_one,
    mem_matrixColOneZeroIdeal_iff] at hcomap
  have hval := hcomap 0
  have hone : E01 0 1 = 1 := Matrix.single_apply_same 0 1 1
  omega

end Ideal

end PaperLib
