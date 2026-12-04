module

public import PaperLib.RingTheory.MvPowerSeries.DifferentialOperator
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.Cohomology.SubringSpreadOut
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Differential Operator Base Change and Spreading Out

This module develops base change, isomorphism transport, and generic spreading-out results for
algebraic differential operators in `DifferentialOperator.derivationMulSubalgebra` and operator
polynomials over finite-type algebras over finitely generated `ℤ`-subalgebras of a field.

## Main declarations

- `DifferentialOperator.derivationBaseChange`, `DifferentialOperator.coe_derivationBaseChange`:
  base change of `A`-derivations on `R` to `B`-derivations on `B ⊗[A] R`.
- `DifferentialOperator.derivationMulSubalgebraBaseChange`,
  `DifferentialOperator.derivationMulSubalgebraCongr`,
  `DifferentialOperator.derivationMulSubalgebraBaseChangeTower`:
  base-change, isomorphism transport, and scalar-tower functoriality for
  `DifferentialOperator.derivationMulSubalgebra`.
- `DifferentialOperator.exists_derivationMulSubalgebra_model`,
  `DifferentialOperator.exists_derivationMulSubalgebra_poly_model`:
  spreading out finite tuples of differential operators and operator polynomials from
  `k ⊗[A] R_A` to an enlarged finitely generated `ℤ`-subalgebra `A' ⊆ k`.
-/

public section

open scoped TensorProduct

universe u

/-! ### 1. Differential Operator Base Change and Spreading -/

namespace DifferentialOperator

section BaseChange

private noncomputable def endBaseChange (A B R : Type*) [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] :
    Module.End A R →ₐ[A] Module.End B (B ⊗[A] R) where
  toFun f := f.baseChange B
  map_one' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b r
    rfl
  map_mul' f g := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b r
    rfl
  map_zero' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b r
    simp
  map_add' f g := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b r
    simp
  commutes' a := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b r
    rw [LinearMap.baseChange_tmul, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']

/-- Base change of an `A`-derivation `D : Derivation A R R` to a `B`-derivation on `B ⊗[A] R`. -/
noncomputable def derivationBaseChange (B : Type*) {A R : Type*} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] (D : Derivation A R R) :
    Derivation B (B ⊗[A] R) (B ⊗[A] R) where
  toLinearMap := (D : Module.End A R).baseChange B
  map_one_eq_zero' := by
    change (D : Module.End A R).baseChange B ((1 : B) ⊗ₜ[A] (1 : R)) = 0
    rw [LinearMap.baseChange_tmul]
    change (1 : B) ⊗ₜ[A] D 1 = 0
    rw [D.map_one_eq_zero, TensorProduct.tmul_zero]
  leibniz' x y := by
    induction x using TensorProduct.inductionOn with
    | tmul b₁ r₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₂ r₂ =>
        change (D : Module.End A R).baseChange B ((b₁ ⊗ₜ[A] r₁) * (b₂ ⊗ₜ[A] r₂)) =
          (b₁ ⊗ₜ[A] r₁) • (D : Module.End A R).baseChange B (b₂ ⊗ₜ[A] r₂) +
            (b₂ ⊗ₜ[A] r₂) • (D : Module.End A R).baseChange B (b₁ ⊗ₜ[A] r₁)
        rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        change (b₁ * b₂) ⊗ₜ[A] D (r₁ * r₂) =
          (b₁ ⊗ₜ[A] r₁) * (b₂ ⊗ₜ[A] D r₂) + (b₂ ⊗ₜ[A] r₂) * (b₁ ⊗ₜ[A] D r₁)
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, TensorProduct.tmul_add,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm b₂ b₁]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [mul_add, map_add, smul_add, add_smul, hy₁, hy₂]
        abel
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, map_add, add_smul, smul_add, hx₁, hx₂]
      abel

@[simp]
theorem coe_derivationBaseChange (B : Type*) {A R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] (D : Derivation A R R) :
    (derivationBaseChange B D : Module.End B (B ⊗[A] R)) = (D : Module.End A R).baseChange B := by
  rfl

private theorem endBaseChange_lsmul (A B R : Type*) [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] (r : R) :
    endBaseChange A B R (Algebra.lsmul A A R r) =
      Algebra.lsmul B B (B ⊗[A] R) ((1 : B) ⊗ₜ[A] r) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b s
  change b ⊗ₜ[A] (r * s) = ((1 : B) ⊗ₜ[A] r) * (b ⊗ₜ[A] s)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem endBaseChange_mem_derivationMulSubalgebra (A B R : Type*) [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] {P : Module.End A R}
    (hP : P ∈ derivationMulSubalgebra A R) :
    endBaseChange A B R P ∈ derivationMulSubalgebra B (B ⊗[A] R) := by
  have hle : Subalgebra.map (endBaseChange A B R) (derivationMulSubalgebra A R) ≤
      (derivationMulSubalgebra B (B ⊗[A] R)).restrictScalars A := by
    rw [derivationMulSubalgebra_def, Subalgebra.map_le, Algebra.adjoin_le_iff]
    rintro _ (⟨r, rfl⟩ | ⟨D, rfl⟩)
    · change endBaseChange A B R (Algebra.lsmul A A R r) ∈ derivationMulSubalgebra B (B ⊗[A] R)
      rw [endBaseChange_lsmul]
      exact lsmul_mem_derivationMulSubalgebra ((1 : B) ⊗ₜ[A] r)
    · change endBaseChange A B R (D : Module.End A R) ∈ derivationMulSubalgebra B (B ⊗[A] R)
      have hD : endBaseChange A B R (D : Module.End A R) =
          (derivationBaseChange B D : Module.End B (B ⊗[A] R)) := by rfl
      rw [hD]
      exact derivation_mem_derivationMulSubalgebra (derivationBaseChange B D)
  exact (Subalgebra.mem_restrictScalars A).mp (hle ⟨P, hP, rfl⟩)

/-- Base-change `A`-algebra homomorphism on differential operators
`derivationMulSubalgebra A R →ₐ[A] derivationMulSubalgebra B (B ⊗[A] R)`. -/
noncomputable def derivationMulSubalgebraBaseChange (A B R : Type*) [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] :
    derivationMulSubalgebra A R →ₐ[A] derivationMulSubalgebra B (B ⊗[A] R) where
  toFun P := ⟨endBaseChange A B R P.1, endBaseChange_mem_derivationMulSubalgebra A B R P.2⟩
  map_one' := Subtype.ext (endBaseChange A B R).map_one
  map_mul' P Q := Subtype.ext ((endBaseChange A B R).map_mul P.1 Q.1)
  map_zero' := Subtype.ext (endBaseChange A B R).map_zero
  map_add' P Q := Subtype.ext ((endBaseChange A B R).map_add P.1 Q.1)
  commutes' a := Subtype.ext ((endBaseChange A B R).commutes a)

@[simp]
theorem coe_derivationMulSubalgebraBaseChange {A B R : Type*} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] (P : derivationMulSubalgebra A R) :
    (derivationMulSubalgebraBaseChange A B R P : Module.End B (B ⊗[A] R)) =
      (P : Module.End A R).baseChange B := by
  rfl

/-- Evaluation of a base-changed differential operator on a pure tensor `b ⊗ₜ[A] r`. -/
theorem derivationMulSubalgebraBaseChange_apply {A B R : Type*} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] (P : derivationMulSubalgebra A R)
    (b : B) (r : R) :
    (derivationMulSubalgebraBaseChange A B R P : Module.End B (B ⊗[A] R)) (b ⊗ₜ[A] r) =
      b ⊗ₜ[A] ((P : Module.End A R) r) :=
  LinearMap.baseChange_tmul (P : Module.End A R) b r

/-- Base change sends `lsmulAlgHom A R r` to `lsmulAlgHom B (B ⊗[A] R) (1 ⊗ₜ[A] r)`. -/
@[simp]
theorem derivationMulSubalgebraBaseChange_lsmulAlgHom {A B R : Type*} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] (r : R) :
    derivationMulSubalgebraBaseChange A B R (lsmulAlgHom A R r) =
      lsmulAlgHom B (B ⊗[A] R) ((1 : B) ⊗ₜ[A] r) := by
  apply Subtype.ext
  rw [coe_derivationMulSubalgebraBaseChange, coe_lsmulAlgHom_apply, coe_lsmulAlgHom_apply]
  exact endBaseChange_lsmul A B R r

/-- Base change sends a derivation `D : Derivation A R R` to `derivationBaseChange B D`. -/
theorem derivationMulSubalgebraBaseChange_derivation {A B R : Type*} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] (D : Derivation A R R) :
    derivationMulSubalgebraBaseChange A B R ⟨D, derivation_mem_derivationMulSubalgebra D⟩ =
      ⟨derivationBaseChange B D, derivation_mem_derivationMulSubalgebra _⟩ := by
  rfl

/-- Base change of scalar multiplication by `algebraMap A R a` yields `algebraMap A` in the target
operator algebra. -/
theorem derivationMulSubalgebraBaseChange_algebraMap {A B R : Type*} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] (a : A) :
    derivationMulSubalgebraBaseChange A B R (lsmulAlgHom A R (algebraMap A R a)) =
      lsmulAlgHom B (B ⊗[A] R) (algebraMap A B a ⊗ₜ[A] (1 : R)) := by
  rw [derivationMulSubalgebraBaseChange_lsmulAlgHom, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- Base-changed differential operators act on base scalars `algebraMap B (B ⊗[A] R) b` via
`b ⊗ₜ[A] (P 1)`. -/
theorem derivationMulSubalgebraBaseChange_evalScalar {A B R : Type*} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] (P : derivationMulSubalgebra A R) (b : B) :
    (derivationMulSubalgebraBaseChange A B R P : Module.End B (B ⊗[A] R))
        (algebraMap B (B ⊗[A] R) b) =
      b ⊗ₜ[A] ((P : Module.End A R) 1) := by
  rw [Algebra.TensorProduct.algebraMap_apply, derivationMulSubalgebraBaseChange_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

private def conjEndAlgHom (B : Type*) {R₁ R₂ : Type*} [CommRing B] [CommRing R₁] [CommRing R₂]
    [Algebra B R₁] [Algebra B R₂] (e : R₁ ≃ₐ[B] R₂) :
    Module.End B R₁ →ₐ[B] Module.End B R₂ where
  toFun T := e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp
  map_zero' := by ext x; simp
  map_add' _ _ := by ext x; simp
  commutes' _ := by ext x; simp

private def conjDerivation (B : Type*) {R₁ R₂ : Type*} [CommRing B] [CommRing R₁] [CommRing R₂]
    [Algebra B R₁] [Algebra B R₂] (e : R₁ ≃ₐ[B] R₂) (D : Derivation B R₁ R₁) :
    Derivation B R₂ R₂ where
  toLinearMap := e.toLinearMap ∘ₗ (D : Module.End B R₁) ∘ₗ e.symm.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply, smul_eq_mul, smul_eq_mul]

private theorem conjEndAlgHom_mem_derivationMulSubalgebra (B : Type*) {R₁ R₂ : Type*} [CommRing B]
    [CommRing R₁] [CommRing R₂] [Algebra B R₁] [Algebra B R₂] (e : R₁ ≃ₐ[B] R₂)
    {T : Module.End B R₁} (hT : T ∈ derivationMulSubalgebra B R₁) :
    conjEndAlgHom B e T ∈ derivationMulSubalgebra B R₂ := by
  have hle : Subalgebra.map (conjEndAlgHom B e) (derivationMulSubalgebra B R₁) ≤
      derivationMulSubalgebra B R₂ := by
    rw [derivationMulSubalgebra_def, Subalgebra.map_le, Algebra.adjoin_le_iff]
    rintro _ (⟨r, rfl⟩ | ⟨D, rfl⟩)
    · have hl : conjEndAlgHom B e (Algebra.lsmul B B R₁ r) = Algebra.lsmul B B R₂ (e r) := by
        ext x
        change e (r * e.symm x) = e r * x
        rw [map_mul, e.apply_symm_apply]
      change conjEndAlgHom B e (Algebra.lsmul B B R₁ r) ∈ derivationMulSubalgebra B R₂
      rw [hl]
      exact lsmul_mem_derivationMulSubalgebra (e r)
    · have hd : conjEndAlgHom B e (D : Module.End B R₁) =
          (conjDerivation B e D : Module.End B R₂) := rfl
      change conjEndAlgHom B e (D : Module.End B R₁) ∈ derivationMulSubalgebra B R₂
      rw [hd]
      exact derivation_mem_derivationMulSubalgebra (conjDerivation B e D)
  exact hle ⟨T, hT, rfl⟩

/-- Transport of `derivationMulSubalgebra B R₁` along a `B`-algebra isomorphism `R₁ ≃ₐ[B] R₂`. -/
noncomputable def derivationMulSubalgebraCongr (B : Type*) {R₁ R₂ : Type*} [CommRing B]
    [CommRing R₁] [CommRing R₂] [Algebra B R₁] [Algebra B R₂] (e : R₁ ≃ₐ[B] R₂) :
    derivationMulSubalgebra B R₁ ≃ₐ[B] derivationMulSubalgebra B R₂ :=
  let fwd : derivationMulSubalgebra B R₁ →ₐ[B] derivationMulSubalgebra B R₂ :=
    { toFun := fun P ↦ ⟨conjEndAlgHom B e P.1,
        conjEndAlgHom_mem_derivationMulSubalgebra B e P.2⟩
      map_one' := Subtype.ext (conjEndAlgHom B e).map_one
      map_mul' := fun P Q ↦ Subtype.ext ((conjEndAlgHom B e).map_mul P.1 Q.1)
      map_zero' := Subtype.ext (conjEndAlgHom B e).map_zero
      map_add' := fun P Q ↦ Subtype.ext ((conjEndAlgHom B e).map_add P.1 Q.1)
      commutes' := fun b ↦ Subtype.ext ((conjEndAlgHom B e).commutes b) }
  let bwd : derivationMulSubalgebra B R₂ →ₐ[B] derivationMulSubalgebra B R₁ :=
    { toFun := fun P ↦ ⟨conjEndAlgHom B e.symm P.1,
        conjEndAlgHom_mem_derivationMulSubalgebra B e.symm P.2⟩
      map_one' := Subtype.ext (conjEndAlgHom B e.symm).map_one
      map_mul' := fun P Q ↦ Subtype.ext ((conjEndAlgHom B e.symm).map_mul P.1 Q.1)
      map_zero' := Subtype.ext (conjEndAlgHom B e.symm).map_zero
      map_add' := fun P Q ↦ Subtype.ext ((conjEndAlgHom B e.symm).map_add P.1 Q.1)
      commutes' := fun b ↦ Subtype.ext ((conjEndAlgHom B e.symm).commutes b) }
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun P ↦ Subtype.ext <| by ext x; simp [fwd, bwd, conjEndAlgHom])
    (AlgHom.ext fun P ↦ Subtype.ext <| by ext x; simp [fwd, bwd, conjEndAlgHom])

@[simp]
theorem derivationMulSubalgebraCongr_apply (B : Type*) {R₁ R₂ : Type*} [CommRing B]
    [CommRing R₁] [CommRing R₂] [Algebra B R₁] [Algebra B R₂] (e : R₁ ≃ₐ[B] R₂)
    (P : derivationMulSubalgebra B R₁) (x : R₂) :
    (derivationMulSubalgebraCongr B e P : Module.End B R₂) x =
      e ((P : Module.End B R₁) (e.symm x)) := by
  rfl

/-- Functoriality of `derivationMulSubalgebraBaseChange` along a scalar tower `A → B → C`. -/
theorem derivationMulSubalgebraBaseChange_comp (A B C R : Type*) [CommRing A] [CommRing B]
    [CommRing C] [CommRing R] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra A R] (P : derivationMulSubalgebra A R) :
    derivationMulSubalgebraCongr C (Algebra.TensorProduct.cancelBaseChange A B C C R)
        (derivationMulSubalgebraBaseChange B C (B ⊗[A] R)
          (derivationMulSubalgebraBaseChange A B R P)) =
      derivationMulSubalgebraBaseChange A C R P := by
  apply Subtype.ext
  apply TensorProduct.AlgebraTensorModule.ext
  intro c r
  change Algebra.TensorProduct.cancelBaseChange A B C C R
      ((derivationMulSubalgebraBaseChange B C (B ⊗[A] R)
        (derivationMulSubalgebraBaseChange A B R P) : Module.End C (C ⊗[B] (B ⊗[A] R)))
        ((Algebra.TensorProduct.cancelBaseChange A B C C R).symm (c ⊗ₜ[A] r))) =
    (derivationMulSubalgebraBaseChange A C R P : Module.End C (C ⊗[A] R)) (c ⊗ₜ[A] r)
  rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul, derivationMulSubalgebraBaseChange_apply,
    derivationMulSubalgebraBaseChange_apply, derivationMulSubalgebraBaseChange_apply,
    Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

/-- Base-change ring homomorphism on differential operators over `B ⊗[A] R` along `B → C`. -/
noncomputable def derivationMulSubalgebraBaseChangeTower (A B C R : Type*) [CommRing A]
    [CommRing B] [CommRing C] [CommRing R] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [Algebra A R] :
    derivationMulSubalgebra B (B ⊗[A] R) →+* derivationMulSubalgebra C (C ⊗[A] R) :=
  (derivationMulSubalgebraCongr C
    (Algebra.TensorProduct.cancelBaseChange A B C C R)).toAlgHom.toRingHom.comp
    (derivationMulSubalgebraBaseChange B C (B ⊗[A] R)).toRingHom

private lemma cancelBaseChange_one_tmul_map {A B C R : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing R] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra A R] (z : B ⊗[A] R) :
    Algebra.TensorProduct.cancelBaseChange A B C C R ((1 : C) ⊗ₜ[B] z) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A R) z := by
  induction z using TensorProduct.inductionOn with
  | tmul b r =>
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
      Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Evaluation of `derivationMulSubalgebraBaseChangeTower` on the image of `z : B ⊗[A] R`. -/
theorem derivationMulSubalgebraBaseChangeTower_apply_map {A B C R : Type*} [CommRing A]
    [CommRing B] [CommRing C] [CommRing R] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [Algebra A R] (P : derivationMulSubalgebra B (B ⊗[A] R))
    (z : B ⊗[A] R) :
    (derivationMulSubalgebraBaseChangeTower A B C R P : Module.End C (C ⊗[A] R))
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A R) z) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A R)
        ((P : Module.End B (B ⊗[A] R)) z) := by
  change Algebra.TensorProduct.cancelBaseChange A B C C R
      ((derivationMulSubalgebraBaseChange B C (B ⊗[A] R) P : Module.End C (C ⊗[B] (B ⊗[A] R)))
        ((Algebra.TensorProduct.cancelBaseChange A B C C R).symm
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A R) z))) = _
  rw [← cancelBaseChange_one_tmul_map, AlgEquiv.symm_apply_apply,
    derivationMulSubalgebraBaseChange_apply, cancelBaseChange_one_tmul_map]

/-- Compatibility of `derivationMulSubalgebraBaseChangeTower` with
`derivationMulSubalgebraBaseChange`. -/
theorem derivationMulSubalgebraBaseChangeTower_comp (A B C R : Type*) [CommRing A] [CommRing B]
    [CommRing C] [CommRing R] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra A R] (P : derivationMulSubalgebra A R) :
    derivationMulSubalgebraBaseChangeTower A B C R (derivationMulSubalgebraBaseChange A B R P) =
      derivationMulSubalgebraBaseChange A C R P :=
  derivationMulSubalgebraBaseChange_comp A B C R P

/-- Transitivity of `derivationMulSubalgebraBaseChangeTower` along a tower `A → B → C → D`. -/
theorem derivationMulSubalgebraBaseChangeTower_trans (A B C D R : Type*) [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [CommRing R] [Algebra A B] [Algebra B C] [Algebra C D] [Algebra A C]
    [Algebra A D] [Algebra B D] [IsScalarTower A B C] [IsScalarTower B C D] [IsScalarTower A C D]
    [IsScalarTower A B D] [Algebra A R] (P : derivationMulSubalgebra B (B ⊗[A] R)) :
    derivationMulSubalgebraBaseChangeTower A C D R
        (derivationMulSubalgebraBaseChangeTower A B C R P) =
      derivationMulSubalgebraBaseChangeTower A B D R P := by
  apply Subtype.ext
  apply TensorProduct.AlgebraTensorModule.ext
  intro d r
  change (derivationMulSubalgebraBaseChangeTower A C D R
      (derivationMulSubalgebraBaseChangeTower A B C R P) : Module.End D (D ⊗[A] R)) (d ⊗ₜ[A] r) =
    (derivationMulSubalgebraBaseChangeTower A B D R P : Module.End D (D ⊗[A] R)) (d ⊗ₜ[A] r)
  have hsmul : d ⊗ₜ[A] r = d • ((1 : D) ⊗ₜ[A] r) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsmul, map_smul, map_smul]
  congr 1
  let incBC := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A R)
  let incCD := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A C D) (AlgHom.id A R)
  let incBD := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B D) (AlgHom.id A R)
  have hz0 : (1 : D) ⊗ₜ[A] r = incCD (incBC ((1 : B) ⊗ₜ[A] r)) := by
    simp [incBC, incCD]
  have hz1 : (1 : D) ⊗ₜ[A] r = incBD ((1 : B) ⊗ₜ[A] r) := by
    simp [incBD]
  have hcomp : ∀ w : B ⊗[A] R, incCD (incBC w) = incBD w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul b s =>
      simp [incBC, incCD, incBD, IsScalarTower.algebraMap_apply B C D]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  calc (derivationMulSubalgebraBaseChangeTower A C D R
          (derivationMulSubalgebraBaseChangeTower A B C R P) : Module.End D (D ⊗[A] R))
          ((1 : D) ⊗ₜ[A] r)
      = incCD ((derivationMulSubalgebraBaseChangeTower A B C R P : Module.End C (C ⊗[A] R))
          (incBC ((1 : B) ⊗ₜ[A] r))) := by
        conv_lhs => rw [hz0]
        exact derivationMulSubalgebraBaseChangeTower_apply_map
          (derivationMulSubalgebraBaseChangeTower A B C R P) _
    _ = incCD (incBC ((P : Module.End B (B ⊗[A] R)) ((1 : B) ⊗ₜ[A] r))) := by
        rw [derivationMulSubalgebraBaseChangeTower_apply_map]
    _ = incBD ((P : Module.End B (B ⊗[A] R)) ((1 : B) ⊗ₜ[A] r)) := hcomp _
    _ = (derivationMulSubalgebraBaseChangeTower A B D R P : Module.End D (D ⊗[A] R))
          ((1 : D) ⊗ₜ[A] r) := by
        conv_rhs => rw [hz1]
        exact (derivationMulSubalgebraBaseChangeTower_apply_map P _).symm

/-- `derivationMulSubalgebraBaseChangeTower` preserves left multiplication operators. -/
theorem derivationMulSubalgebraBaseChangeTower_lsmulAlgHom {A B C R : Type*} [CommRing A]
    [CommRing B] [CommRing C] [CommRing R] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [Algebra A R] (z : B ⊗[A] R) :
    derivationMulSubalgebraBaseChangeTower A B C R (lsmulAlgHom B (B ⊗[A] R) z) =
      lsmulAlgHom C (C ⊗[A] R)
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A R) z) := by
  apply Subtype.ext
  apply TensorProduct.AlgebraTensorModule.ext
  intro c r
  have hsmul : c ⊗ₜ[A] r = c • ((1 : C) ⊗ₜ[A] r) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change (derivationMulSubalgebraBaseChangeTower A B C R
      (lsmulAlgHom B (B ⊗[A] R) z) : Module.End C (C ⊗[A] R)) (c ⊗ₜ[A] r) =
    (lsmulAlgHom C (C ⊗[A] R)
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A R) z) :
      Module.End C (C ⊗[A] R)) (c ⊗ₜ[A] r)
  rw [hsmul, map_smul, map_smul]
  congr 1
  have hz1 : (1 : C) ⊗ₜ[A] r =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A R)
        ((1 : B) ⊗ₜ[A] r) := by
    simp
  rw [hz1, derivationMulSubalgebraBaseChangeTower_apply_map, coe_lsmulAlgHom_apply,
    Algebra.lsmul_apply, smul_eq_mul, map_mul, coe_lsmulAlgHom_apply, Algebra.lsmul_apply,
    smul_eq_mul]

end BaseChange

section Spreading

open AlgebraicGeometry

private lemma tensorMap_ofId_comp {k : Type u} [Field k] {A A₁ B : Subalgebra ℤ k}
    [Algebra A A₁] [Algebra A B] [Algebra A₁ B] [IsScalarTower A A₁ B] [IsScalarTower A A₁ k]
    [IsScalarTower A B k] [IsScalarTower A₁ B k] {R : Type u} [CommRing R] [Algebra A R]
    (w : A₁ ⊗[A] R) :
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B k) (AlgHom.id A R)
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ B) (AlgHom.id A R) w) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ k) (AlgHom.id A R) w := by
  induction w using TensorProduct.inductionOn with
  | tmul a r =>
    simp only [Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
      AlgHom.id_apply, ← IsScalarTower.algebraMap_apply A₁ B k]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private noncomputable def mvDeriv {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : MvPolynomial (Fin m) R →ₐ[R] S) (w : Fin m → S) :
    MvPolynomial (Fin m) R →ₗ[R] S where
  toFun p := ∑ i : Fin m, w i * q (MvPolynomial.pderiv i p)
  map_add' p₁ p₂ := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change w i * q ((MvPolynomial.pderiv i).toLinearMap (r • p)) =
      r • (w i * q ((MvPolynomial.pderiv i).toLinearMap p))
    rw [LinearMap.map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, mul_left_comm]

private lemma mvDeriv_C {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : MvPolynomial (Fin m) R →ₐ[R] S) (w : Fin m → S) (r : R) :
    mvDeriv q w (MvPolynomial.C r) = 0 := by
  simp [mvDeriv]

private lemma mvDeriv_X {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : MvPolynomial (Fin m) R →ₐ[R] S) (w : Fin m → S) (j : Fin m) :
    mvDeriv q w (MvPolynomial.X j) = w j := by
  classical
  simp only [mvDeriv, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma mvDeriv_mul {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : MvPolynomial (Fin m) R →ₐ[R] S) (w : Fin m → S) (p₁ p₂ : MvPolynomial (Fin m) R) :
    mvDeriv q w (p₁ * p₂) = q p₁ * mvDeriv q w p₂ + q p₂ * mvDeriv q w p₁ := by
  simp only [mvDeriv, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul,
    map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma mvDeriv_one {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : MvPolynomial (Fin m) R →ₐ[R] S) (w : Fin m → S) :
    mvDeriv q w 1 = 0 := by
  rw [← MvPolynomial.C_1, mvDeriv_C]

private lemma mvDeriv_baseChange_eq {k : Type u} [Field k] (A A₁ : Subalgebra ℤ k)
    [Algebra A A₁] [IsScalarTower A A₁ k] {R_A : Type u} [CommRing R_A] [Algebra A R_A]
    (D : Derivation k (k ⊗[A] R_A) (k ⊗[A] R_A)) {m : ℕ} (gen : Fin m → R_A)
    (w : Fin m → A₁ ⊗[A] R_A)
    (hw : ∀ i, Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ k) (AlgHom.id A R_A)
      (w i) = D ((1 : k) ⊗ₜ[A] gen i))
    (p : MvPolynomial (Fin m) A) :
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ k) (AlgHom.id A R_A)
        (mvDeriv (MvPolynomial.aeval fun i ↦ (1 : A₁) ⊗ₜ[A] gen i) w
          (MvPolynomial.map (algebraMap A A₁) p)) =
      D ((1 : k) ⊗ₜ[A] MvPolynomial.aeval gen p) := by
  let q₁ : MvPolynomial (Fin m) A₁ →ₐ[A₁] A₁ ⊗[A] R_A :=
    MvPolynomial.aeval fun i ↦ (1 : A₁) ⊗ₜ[A] gen i
  let inc₁ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ k) (AlgHom.id A R_A)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, mvDeriv_C, map_zero, MvPolynomial.aeval_C]
    have halg : (1 : k) ⊗ₜ[A] algebraMap A R_A a =
        algebraMap k (k ⊗[A] R_A) (algebraMap A k a) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [halg, Derivation.map_algebraMap]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, map_add, map_add, TensorProduct.tmul_add, map_add, hp₁, hp₂]
  | mul_X p₁ i hp₁ =>
    rw [map_mul, MvPolynomial.map_X, mvDeriv_mul, map_add, map_mul, map_mul,
      mvDeriv_X, hw i, hp₁]
    have hq₁_map : q₁ (MvPolynomial.map (algebraMap A A₁) p₁) =
        (1 : A₁) ⊗ₜ[A] MvPolynomial.aeval gen p₁ := by
      dsimp only [q₁]
      rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_one_tmul]
    have hqX : q₁ (MvPolynomial.X i) = (1 : A₁) ⊗ₜ[A] gen i := MvPolynomial.aeval_X _ i
    change inc₁ (q₁ (MvPolynomial.map (algebraMap A A₁) p₁)) * D ((1 : k) ⊗ₜ[A] gen i) +
        inc₁ (q₁ (MvPolynomial.X i)) * D ((1 : k) ⊗ₜ[A] MvPolynomial.aeval gen p₁) = _
    rw [hq₁_map, hqX]
    have hinc_p : inc₁ ((1 : A₁) ⊗ₜ[A] MvPolynomial.aeval gen p₁) =
        (1 : k) ⊗ₜ[A] MvPolynomial.aeval gen p₁ := by
      simp [inc₁]
    have hinc_X : inc₁ ((1 : A₁) ⊗ₜ[A] gen i) = (1 : k) ⊗ₜ[A] gen i := by
      simp [inc₁]
    rw [hinc_p, hinc_X, map_mul, MvPolynomial.aeval_X]
    have htmul_mul : (1 : k) ⊗ₜ[A] (MvPolynomial.aeval gen p₁ * gen i) =
        ((1 : k) ⊗ₜ[A] MvPolynomial.aeval gen p₁) * ((1 : k) ⊗ₜ[A] gen i) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [htmul_mul, D.leibniz, smul_eq_mul, smul_eq_mul]

private lemma mvPolynomial_aeval_surjective_and_ker {A R_A : Type u} [CommRing A] [CommRing R_A]
    [Algebra A R_A] [Algebra.FiniteType A R_A] [IsNoetherianRing A] :
    ∃ (m : ℕ) (gen : Fin m → R_A) (G : Finset (MvPolynomial (Fin m) A)),
      Function.Surjective (MvPolynomial.aeval gen : MvPolynomial (Fin m) A →ₐ[A] R_A) ∧
        Ideal.span (G : Set (MvPolynomial (Fin m) A)) =
          RingHom.ker (MvPolynomial.aeval gen : MvPolynomial (Fin m) A →ₐ[A] R_A).toRingHom := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType A R_A›.out
  let m := s.card
  let gen : Fin m → R_A := fun i ↦ (s.equivFin.symm i).1
  have hsurj : Function.Surjective (MvPolynomial.aeval gen : MvPolynomial (Fin m) A →ₐ[A] R_A) := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, eq_top_iff, ← hs]
    refine Algebra.adjoin_le fun b hb ↦ Algebra.subset_adjoin ?_
    exact ⟨s.equivFin ⟨b, hb⟩, by simp [gen]⟩
  obtain ⟨G, hG⟩ := Ideal.fg_of_isNoetherianRing
    (RingHom.ker (MvPolynomial.aeval gen : MvPolynomial (Fin m) A →ₐ[A] R_A).toRingHom)
  exact ⟨m, gen, G, hsurj, hG⟩

private lemma mvDeriv_descend_on_quotient {A A₁ A₂ R_A : Type u} [CommRing A] [CommRing A₁]
    [CommRing A₂] [CommRing R_A] [Algebra A A₁] [Algebra A A₂] [Algebra A₁ A₂]
    [IsScalarTower A A₁ A₂] [Algebra A R_A] {m : ℕ} (gen : Fin m → R_A)
    (hsurj : Function.Surjective (MvPolynomial.aeval gen : MvPolynomial (Fin m) A →ₐ[A] R_A))
    (G : Finset (MvPolynomial (Fin m) A))
    (hG : Ideal.span (G : Set (MvPolynomial (Fin m) A)) =
      RingHom.ker (MvPolynomial.aeval gen : MvPolynomial (Fin m) A →ₐ[A] R_A).toRingHom)
    (w : Fin m → A₁ ⊗[A] R_A)
    (hkill : ∀ g ∈ G, ∃ u : A₁, IsUnit (algebraMap A₁ A₂ u) ∧
      u • mvDeriv (MvPolynomial.aeval fun i ↦ (1 : A₁) ⊗ₜ[A] gen i) w
        (MvPolynomial.map (algebraMap A A₁) g) = 0) :
    ∃ D' : Derivation A₂ (A₂ ⊗[A] R_A) (A₂ ⊗[A] R_A),
      ∀ p : MvPolynomial (Fin m) A,
        D' ((1 : A₂) ⊗ₜ[A] MvPolynomial.aeval gen p) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A R_A)
            (mvDeriv (MvPolynomial.aeval fun i ↦ (1 : A₁) ⊗ₜ[A] gen i) w
              (MvPolynomial.map (algebraMap A A₁) p)) := by
  classical
  let π : MvPolynomial (Fin m) A →ₐ[A] R_A := MvPolynomial.aeval gen
  let I : Ideal (MvPolynomial (Fin m) A) := RingHom.ker π.toRingHom
  let q₁ : MvPolynomial (Fin m) A₁ →ₐ[A₁] A₁ ⊗[A] R_A :=
    MvPolynomial.aeval fun i ↦ (1 : A₁) ⊗ₜ[A] gen i
  let q₂ : MvPolynomial (Fin m) A₂ →ₐ[A₂] A₂ ⊗[A] R_A :=
    MvPolynomial.aeval fun i ↦ (1 : A₂) ⊗ₜ[A] gen i
  let inc₁₂ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A R_A)
  let w₂ : Fin m → A₂ ⊗[A] R_A := fun i ↦ inc₁₂ (w i)
  let D₂ : MvPolynomial (Fin m) A₂ →ₗ[A₂] A₂ ⊗[A] R_A := mvDeriv q₂ w₂
  have hq₂_map : ∀ p : MvPolynomial (Fin m) A,
      q₂ (MvPolynomial.map (algebraMap A A₂) p) = (1 : A₂) ⊗ₜ[A] π p := fun p ↦ by
    dsimp only [q₂, π]
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_one_tmul]
  have hD₂_inc : ∀ p : MvPolynomial (Fin m) A,
      D₂ (MvPolynomial.map (algebraMap A A₂) p) =
        inc₁₂ (mvDeriv q₁ w (MvPolynomial.map (algebraMap A A₁) p)) := fun p ↦ by
    simp only [D₂, mvDeriv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
      MvPolynomial.pderiv_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    dsimp only [q₂, q₁]
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_one_tmul,
      MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_one_tmul]
    simp [inc₁₂]
  let e₀ : (MvPolynomial (Fin m) A ⧸ I) ≃ₐ[A] R_A := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let E₂ : (MvPolynomial (Fin m) A₂ ⧸ I.map (MvPolynomial.map (algebraMap A A₂))) ≃ₐ[A₂]
      A₂ ⊗[A] R_A :=
    (AlgebraicGeometry.mvPolynomialQuotientBaseChangeEquiv I).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl e₀)
  have hE₂_mk : ∀ p : MvPolynomial (Fin m) A₂, E₂ (Ideal.Quotient.mk _ p) = q₂ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 : Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap A A₂)))
          (MvPolynomial.C a) = algebraMap A₂ _ a := rfl
      rw [h1, AlgEquiv.commutes, MvPolynomial.aeval_C]
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
    | mul_X p₁ i hp₁ =>
      rw [map_mul, map_mul, map_mul, hp₁, MvPolynomial.aeval_X]
      congr 1
      have hsymm : (AlgebraicGeometry.mvPolynomialQuotientBaseChangeEquiv (B := A₂) I).symm
          (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
          (1 : A₂) ⊗ₜ[A] Ideal.Quotient.mk I (MvPolynomial.X i) := by
        apply (AlgebraicGeometry.mvPolynomialQuotientBaseChangeEquiv (B := A₂) I).injective
        rw [AlgEquiv.apply_symm_apply, AlgebraicGeometry.mvPolynomialQuotientBaseChangeEquiv_tmul,
          MvPolynomial.C_1, one_mul, MvPolynomial.map_X]
      change (Algebra.TensorProduct.congr AlgEquiv.refl e₀)
          ((AlgebraicGeometry.mvPolynomialQuotientBaseChangeEquiv (B := A₂) I).symm
            (Ideal.Quotient.mk _ (MvPolynomial.X i))) = (1 : A₂) ⊗ₜ[A] gen i
      rw [hsymm, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      change (1 : A₂) ⊗ₜ[A] e₀ (Ideal.Quotient.mk I (MvPolynomial.X i)) = (1 : A₂) ⊗ₜ[A] gen i
      congr 1
      exact (Ideal.quotientKerAlgEquivOfSurjective_mk hsurj (MvPolynomial.X i)).trans
        (MvPolynomial.aeval_X gen i)
  have hq₂_surj : Function.Surjective q₂ := fun x ↦ by
    obtain ⟨y, rfl⟩ := E₂.surjective x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨p, (hE₂_mk p).symm⟩
  have hq₂_ker : RingHom.ker q₂.toRingHom =
      I.map (MvPolynomial.map (algebraMap A A₂)) := by
    ext p
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hE₂_mk p]
    refine ⟨fun hp ↦ Ideal.Quotient.eq_zero_iff_mem.mp (E₂.injective (hp.trans (map_zero E₂).symm)),
      fun hp ↦ by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]⟩
  have hD₂_ker : ∀ p ∈ LinearMap.ker q₂.toLinearMap, D₂ p = 0 := by
    have hD₂_ind : ∀ p ∈ Ideal.span (MvPolynomial.map (algebraMap A A₂) '' G),
        p ∈ LinearMap.ker q₂.toLinearMap ∧ D₂ p = 0 := by
      intro p hp
      refine Submodule.span_induction ?_ ⟨Submodule.zero_mem _, map_zero D₂⟩
        (fun _ _ _ _ ⟨ha_ker, ha0⟩ ⟨hb_ker, hb0⟩ ↦
          ⟨Submodule.add_mem _ ha_ker hb_ker, by rw [map_add, ha0, hb0, add_zero]⟩)
        (fun r a _ ⟨ha_ker, ha0⟩ ↦ ?_) hp
      · rintro _ ⟨g, hg, rfl⟩
        refine ⟨?_, ?_⟩
        · change MvPolynomial.map (algebraMap A A₂) g ∈ RingHom.ker q₂.toRingHom
          rw [hq₂_ker]
          dsimp only [I, π]
          rw [← hG, Ideal.map_span]
          exact Ideal.subset_span ⟨g, hg, rfl⟩
        · obtain ⟨u, hunit_u, hu_kill⟩ := hkill g hg
          have hsmul0 : algebraMap A₁ A₂ u • D₂ (MvPolynomial.map (algebraMap A A₂) g) = 0 := by
            rw [hD₂_inc g, ← AlgebraicGeometry.tensorMap_smul_eq u, hu_kill, map_zero]
          exact hunit_u.smul_eq_zero.mp hsmul0
      · have hqa : q₂ a = 0 := ha_ker
        refine ⟨?_, ?_⟩
        · change q₂ (r • a) = 0
          rw [smul_eq_mul, map_mul, hqa, mul_zero]
        · change D₂ (r * a) = 0
          dsimp only [D₂]
          rw [mvDeriv_mul, hqa, zero_mul, add_zero]
          change q₂ r * D₂ a = 0
          rw [ha0, mul_zero]
    intro p hp
    have hp' : p ∈ Ideal.span (MvPolynomial.map (algebraMap A A₂) '' G) := by
      have hp'' : p ∈ RingHom.ker q₂.toRingHom := hp
      rw [hq₂_ker] at hp''
      dsimp only [I, π] at hp''
      rwa [← hG, Ideal.map_span] at hp''
    exact (hD₂_ind p hp').2
  let eQ : (MvPolynomial (Fin m) A₂ ⧸ LinearMap.ker q₂.toLinearMap) ≃ₗ[A₂] (A₂ ⊗[A] R_A) :=
    q₂.toLinearMap.quotKerEquivOfSurjective hq₂_surj
  let lD : (MvPolynomial (Fin m) A₂ ⧸ LinearMap.ker q₂.toLinearMap) →ₗ[A₂] (A₂ ⊗[A] R_A) :=
    (LinearMap.ker q₂.toLinearMap).liftQ D₂ hD₂_ker
  let D_lin : (A₂ ⊗[A] R_A) →ₗ[A₂] (A₂ ⊗[A] R_A) := lD.comp eQ.symm.toLinearMap
  have hD_lin : ∀ p : MvPolynomial (Fin m) A₂, D_lin (q₂ p) = D₂ p := fun p ↦ by
    have hq_mk : eQ (Submodule.Quotient.mk p) = q₂ p := rfl
    rw [← hq_mk]
    simp only [D_lin, LinearMap.comp_apply, LinearEquiv.coe_coe, eQ.symm_apply_apply]
    rfl
  let D' : Derivation A₂ (A₂ ⊗[A] R_A) (A₂ ⊗[A] R_A) :=
    { toLinearMap := D_lin
      map_one_eq_zero' := by
        have h1 : (1 : A₂ ⊗[A] R_A) = q₂ 1 := (map_one q₂).symm
        rw [h1, hD_lin]
        exact mvDeriv_one q₂ w₂
      leibniz' := fun x y ↦ by
        obtain ⟨px, rfl⟩ := hq₂_surj x
        obtain ⟨py, rfl⟩ := hq₂_surj y
        rw [← map_mul q₂, hD_lin, mvDeriv_mul, ← hD_lin, ← hD_lin, smul_eq_mul, smul_eq_mul] }
  refine ⟨D', fun p ↦ ?_⟩
  change D_lin ((1 : A₂) ⊗ₜ[A] π p) = _
  rw [← hq₂_map p, hD_lin, hD₂_inc p]

private lemma tensorMap_toAlgHom_eq_ofId {k : Type u} [Field k] (A A₁ : Subalgebra ℤ k)
    [Algebra A A₁] [IsScalarTower A A₁ k] {R : Type u} [CommRing R] [Algebra A R]
    (z : A₁ ⊗[A] R) :
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ k) (AlgHom.id A R) z =
      Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A R) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a r => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma derivation_model_eq_aux {A A₁ A₂ K R_A : Type u} [CommRing A] [CommRing A₁]
    [CommRing A₂] [CommRing K] [CommRing R_A] [Algebra A A₁] [Algebra A A₂] [Algebra A₁ A₂]
    [Algebra A K] [Algebra A₁ K] [Algebra A₂ K] [IsScalarTower A A₁ A₂] [IsScalarTower A A₁ K]
    [IsScalarTower A A₂ K] [IsScalarTower A₁ A₂ K] [Algebra A R_A] {m : ℕ}
    (gen : Fin m → R_A)
    (hsurj : Function.Surjective (MvPolynomial.aeval gen : MvPolynomial (Fin m) A →ₐ[A] R_A))
    (w : Fin m → A₁ ⊗[A] R_A) (D : Derivation K (K ⊗[A] R_A) (K ⊗[A] R_A))
    (D' : Derivation A₂ (A₂ ⊗[A] R_A) (A₂ ⊗[A] R_A))
    (hD₁_k : ∀ p : MvPolynomial (Fin m) A,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ K) (AlgHom.id A R_A)
        (mvDeriv (MvPolynomial.aeval fun i ↦ (1 : A₁) ⊗ₜ[A] gen i) w
          (MvPolynomial.map (algebraMap A A₁) p)) =
      D ((1 : K) ⊗ₜ[A] MvPolynomial.aeval gen p))
    (hD' : ∀ p : MvPolynomial (Fin m) A,
      D' ((1 : A₂) ⊗ₜ[A] MvPolynomial.aeval gen p) =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A R_A)
          (mvDeriv (MvPolynomial.aeval fun i ↦ (1 : A₁) ⊗ₜ[A] gen i) w
            (MvPolynomial.map (algebraMap A A₁) p))) :
    derivationMulSubalgebraBaseChangeTower A A₂ K R_A
      ⟨D', derivation_mem_derivationMulSubalgebra D'⟩ =
      ⟨D, derivation_mem_derivationMulSubalgebra D⟩ := by
  have hcomp : ∀ z : A₁ ⊗[A] R_A,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₂ K) (AlgHom.id A R_A)
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A R_A) z) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ K) (AlgHom.id A R_A) z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a r =>
      simp only [Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
        AlgHom.id_apply, ← IsScalarTower.algebraMap_apply A₁ A₂ K]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  apply Subtype.ext
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul c r =>
    let E : Module.End K (K ⊗[A] R_A) :=
      (derivationMulSubalgebraBaseChangeTower A A₂ K R_A
        ⟨D', derivation_mem_derivationMulSubalgebra D'⟩).1
    change E (c ⊗ₜ[A] r) = (D : Module.End K (K ⊗[A] R_A)) (c ⊗ₜ[A] r)
    have hsmulL : c ⊗ₜ[A] r = c • ((1 : K) ⊗ₜ[A] r) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmulL, E.map_smul c, (D : Module.End K (K ⊗[A] R_A)).map_smul c]
    congr 1
    obtain ⟨p, rfl⟩ := hsurj r
    let inc₂ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₂ K) (AlgHom.id A R_A)
    have h1k' : (1 : K) ⊗ₜ[A] MvPolynomial.aeval gen p =
        inc₂ ((1 : A₂) ⊗ₜ[A] MvPolynomial.aeval gen p) := by
      simp [inc₂]
    calc E ((1 : K) ⊗ₜ[A] MvPolynomial.aeval gen p)
        = E (inc₂ ((1 : A₂) ⊗ₜ[A] MvPolynomial.aeval gen p)) := congrArg E h1k'
      _ = inc₂ (((⟨D', derivation_mem_derivationMulSubalgebra D'⟩ :
            derivationMulSubalgebra A₂ (A₂ ⊗[A] R_A)) :
            Module.End A₂ (A₂ ⊗[A] R_A)) ((1 : A₂) ⊗ₜ[A] MvPolynomial.aeval gen p)) :=
          derivationMulSubalgebraBaseChangeTower_apply_map (A := A) (B := A₂) (C := K) (R := R_A)
            ⟨D', derivation_mem_derivationMulSubalgebra D'⟩
            ((1 : A₂) ⊗ₜ[A] MvPolynomial.aeval gen p)
      _ = inc₂ (D' ((1 : A₂) ⊗ₜ[A] MvPolynomial.aeval gen p)) := rfl
      _ = D ((1 : K) ⊗ₜ[A] MvPolynomial.aeval gen p) := by
          rw [hD' p]
          exact (hcomp _).trans (hD₁_k p)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem exists_derivationMulSubalgebra_model_derivation {k : Type u} [Field k]
    (A : Subalgebra ℤ k) (hA : A.FG) {R_A : Type u} [CommRing R_A] [Algebra A R_A]
    [Algebra.FiniteType A R_A] (D : Derivation k (k ⊗[A] R_A) (k ⊗[A] R_A)) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k) (P' : derivationMulSubalgebra A' (A' ⊗[A] R_A)),
      A'.FG ∧ derivationMulSubalgebraBaseChangeTower A A' k R_A P' =
        ⟨D, derivation_mem_derivationMulSubalgebra D⟩ := by
  classical
  have _ : IsNoetherianRing A := AlgebraicGeometry.isNoetherianRing_of_fg hA
  obtain ⟨m, gen, G, hsurj, hG⟩ := mvPolynomial_aeval_surjective_and_ker (A := A) (R_A := R_A)
  obtain ⟨A₁, _, _, _, w, hfg₁, hw⟩ :=
    exists_subalgebra_lift_fin_tmul A hA m (fun i ↦ D ((1 : k) ⊗ₜ[A] gen i))
  have hw' : ∀ i, Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ k) (AlgHom.id A R_A)
      (w i) = D ((1 : k) ⊗ₜ[A] gen i) :=
    fun i ↦ (tensorMap_toAlgHom_eq_ofId A A₁ (w i)).trans (hw i)
  have hD₁_k := mvDeriv_baseChange_eq A A₁ D gen w hw'
  have hkill : ∀ g ∈ G, ∃ u : A₁, u ≠ 0 ∧
      u • mvDeriv (MvPolynomial.aeval fun i ↦ (1 : A₁) ⊗ₜ[A] gen i) w
        (MvPolynomial.map (algebraMap A A₁) g) = 0 := by
    intro g hg
    have hg0 : MvPolynomial.aeval gen g = 0 := by
      change g ∈ RingHom.ker (MvPolynomial.aeval gen : MvPolynomial (Fin m) A →ₐ[A] R_A).toRingHom
      rw [← hG]
      exact Ideal.subset_span hg
    refine exists_smul_eq_zero_of_baseChange_eq_zero ?_
    rw [← tensorMap_toAlgHom_eq_ofId A A₁, hD₁_k g, hg0, TensorProduct.tmul_zero, map_zero]
  choose u hu_ne hu_kill using hkill
  let fprod : A₁ := G.attach.prod fun g ↦ u g.1 g.2
  have hfprod_ne : fprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hu_ne g.1 g.2
  obtain ⟨A₂, hAA₂, hA₁A₂, hAA₁A₂, hZA₂, hA₂k, hA₁A₂k, hfg₂, hunit_f⟩ :=
    exists_adjoinInv_over A A₁ hfg₁ hfprod_ne
  obtain ⟨D', hD'⟩ := mvDeriv_descend_on_quotient (A := A) (A₁ := A₁) (A₂ := A₂) gen hsurj G hG w
    fun g hg ↦
      ⟨u g hg, isUnit_of_dvd_unit (map_dvd (algebraMap A₁ A₂)
        (Finset.dvd_prod_of_mem (fun q : {x // x ∈ G} ↦ u q.1 q.2)
          (Finset.mem_attach G ⟨g, hg⟩))) hunit_f, hu_kill g hg⟩
  exact ⟨A₂, hAA₂, hZA₂, hA₂k, ⟨D', derivation_mem_derivationMulSubalgebra D'⟩, hfg₂,
    @derivation_model_eq_aux A A₁ A₂ k R_A _ _ _ _ _ _ hAA₂ hA₁A₂ _ _ _ hAA₁A₂ _ hA₂k hA₁A₂k _
      m gen hsurj w D D' hD₁_k hD'⟩

private theorem exists_sup_over_subalgebra {k : Type u} [Field k] (A A₁ A₂ : Subalgebra ℤ k)
    [Algebra A A₁] [Algebra A A₂] [IsScalarTower A A₁ k] [IsScalarTower A A₂ k]
    (hA₁ : A₁.FG) (hA₂ : A₂.FG) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : Algebra A₁ B) (_ : Algebra A₂ B)
      (_ : IsScalarTower A A₁ B) (_ : IsScalarTower A A₂ B)
      (_ : IsScalarTower ℤ A B) (_ : IsScalarTower A B k)
      (_ : IsScalarTower A₁ B k) (_ : IsScalarTower A₂ B k), B.FG := by
  obtain ⟨B, _, _, _, _, _, _, hB_fg⟩ := exists_sup_subalgebra A₁ A₂ hA₁ hA₂
  have hAB_le : A ≤ B := fun a ha ↦ by
    have h1 : ((algebraMap A₁ B (algebraMap A A₁ ⟨a, ha⟩) : B) : k) = a := by
      rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
    exact h1 ▸ (algebraMap A₁ B (algebraMap A A₁ ⟨a, ha⟩)).2
  let _ : Algebra A B := (Subalgebra.inclusion hAB_le).toRingHom.toAlgebra
  have _ : IsScalarTower A A₁ B := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A₁ B (algebraMap A A₁ a) : B) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  have _ : IsScalarTower A A₂ B := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A₂ B (algebraMap A A₂ a) : B) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  have _ : IsScalarTower ℤ A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hB_fg⟩

private theorem tower_sup_add_aux {A B₁ B₂ B C R : Type u} [CommRing A] [CommRing B₁]
    [CommRing B₂] [CommRing B] [CommRing C] [CommRing R] [Algebra A B₁] [Algebra A B₂]
    [Algebra A B] [Algebra A C] [Algebra B₁ B] [Algebra B₂ B] [Algebra B₁ C] [Algebra B₂ C]
    [Algebra B C] [IsScalarTower A B₁ B] [IsScalarTower A B₂ B] [IsScalarTower B₁ B C]
    [IsScalarTower B₂ B C] [IsScalarTower A B₁ C] [IsScalarTower A B₂ C] [IsScalarTower A B C]
    [Algebra A R] (P₁ : derivationMulSubalgebra B₁ (B₁ ⊗[A] R))
    (P₂ : derivationMulSubalgebra B₂ (B₂ ⊗[A] R)) {x y : Module.End C (C ⊗[A] R)}
    (hx : (derivationMulSubalgebraBaseChangeTower A B₁ C R P₁ : Module.End C (C ⊗[A] R)) = x)
    (hy : (derivationMulSubalgebraBaseChangeTower A B₂ C R P₂ : Module.End C (C ⊗[A] R)) = y) :
    (derivationMulSubalgebraBaseChangeTower A B C R
      (derivationMulSubalgebraBaseChangeTower A B₁ B R P₁ +
       derivationMulSubalgebraBaseChangeTower A B₂ B R P₂) : Module.End C (C ⊗[A] R)) =
      x + y := by
  have hmap : derivationMulSubalgebraBaseChangeTower A B C R
      (derivationMulSubalgebraBaseChangeTower A B₁ B R P₁ +
       derivationMulSubalgebraBaseChangeTower A B₂ B R P₂) =
      derivationMulSubalgebraBaseChangeTower A B C R
        (derivationMulSubalgebraBaseChangeTower A B₁ B R P₁) +
      derivationMulSubalgebraBaseChangeTower A B C R
        (derivationMulSubalgebraBaseChangeTower A B₂ B R P₂) :=
    (derivationMulSubalgebraBaseChangeTower A B C R).map_add _ _
  rw [hmap, derivationMulSubalgebraBaseChangeTower_trans A B₁ B C R P₁,
    derivationMulSubalgebraBaseChangeTower_trans A B₂ B C R P₂]
  change (derivationMulSubalgebraBaseChangeTower A B₁ C R P₁ : Module.End C (C ⊗[A] R)) +
      (derivationMulSubalgebraBaseChangeTower A B₂ C R P₂ : Module.End C (C ⊗[A] R)) = x + y
  rw [hx, hy]

private theorem tower_sup_mul_aux {A B₁ B₂ B C R : Type u} [CommRing A] [CommRing B₁]
    [CommRing B₂] [CommRing B] [CommRing C] [CommRing R] [Algebra A B₁] [Algebra A B₂]
    [Algebra A B] [Algebra A C] [Algebra B₁ B] [Algebra B₂ B] [Algebra B₁ C] [Algebra B₂ C]
    [Algebra B C] [IsScalarTower A B₁ B] [IsScalarTower A B₂ B] [IsScalarTower B₁ B C]
    [IsScalarTower B₂ B C] [IsScalarTower A B₁ C] [IsScalarTower A B₂ C] [IsScalarTower A B C]
    [Algebra A R] (P₁ : derivationMulSubalgebra B₁ (B₁ ⊗[A] R))
    (P₂ : derivationMulSubalgebra B₂ (B₂ ⊗[A] R)) {x y : Module.End C (C ⊗[A] R)}
    (hx : (derivationMulSubalgebraBaseChangeTower A B₁ C R P₁ : Module.End C (C ⊗[A] R)) = x)
    (hy : (derivationMulSubalgebraBaseChangeTower A B₂ C R P₂ : Module.End C (C ⊗[A] R)) = y) :
    (derivationMulSubalgebraBaseChangeTower A B C R
      (derivationMulSubalgebraBaseChangeTower A B₁ B R P₁ *
       derivationMulSubalgebraBaseChangeTower A B₂ B R P₂) : Module.End C (C ⊗[A] R)) =
      x * y := by
  have hmap : derivationMulSubalgebraBaseChangeTower A B C R
      (derivationMulSubalgebraBaseChangeTower A B₁ B R P₁ *
       derivationMulSubalgebraBaseChangeTower A B₂ B R P₂) =
      derivationMulSubalgebraBaseChangeTower A B C R
        (derivationMulSubalgebraBaseChangeTower A B₁ B R P₁) *
      derivationMulSubalgebraBaseChangeTower A B C R
        (derivationMulSubalgebraBaseChangeTower A B₂ B R P₂) :=
    (derivationMulSubalgebraBaseChangeTower A B C R).map_mul _ _
  rw [hmap, derivationMulSubalgebraBaseChangeTower_trans A B₁ B C R P₁,
    derivationMulSubalgebraBaseChangeTower_trans A B₂ B C R P₂]
  change (derivationMulSubalgebraBaseChangeTower A B₁ C R P₁ : Module.End C (C ⊗[A] R)) *
      (derivationMulSubalgebraBaseChangeTower A B₂ C R P₂ : Module.End C (C ⊗[A] R)) = x * y
  rw [hx, hy]

private lemma mem_nonUnitalClosure_of_mem_derivationMulSubalgebra {K S : Type u} [CommRing K]
    [CommRing S] [Algebra K S] {T : Module.End K S} (hT : T ∈ derivationMulSubalgebra K S) :
    T ∈ NonUnitalSubsemiring.closure
      (Set.range (fun a : S ↦ Algebra.lsmul K K S a) ∪
        Set.range (fun D : Derivation K S S ↦ (D : Module.End K S))) := by
  let G : Set (Module.End K S) :=
    Set.range (fun a : S ↦ Algebra.lsmul K K S a) ∪
      Set.range (fun D : Derivation K S S ↦ (D : Module.End K S))
  let C := NonUnitalSubsemiring.closure G
  let B : Subalgebra K (Module.End K S) :=
    { carrier := C
      mul_mem' := C.mul_mem
      one_mem' := NonUnitalSubsemiring.subset_closure <|
        Or.inl ⟨1, map_one (Algebra.lsmul K K S)⟩
      add_mem' := C.add_mem
      zero_mem' := C.zero_mem
      algebraMap_mem' := fun c ↦ NonUnitalSubsemiring.subset_closure <|
        Or.inl ⟨algebraMap K S c, by
          ext x
          rw [Algebra.lsmul_apply, Module.algebraMap_end_apply, smul_eq_mul, Algebra.smul_def]⟩ }
  have hle : derivationMulSubalgebra K S ≤ B := by
    rw [derivationMulSubalgebra_def]
    exact Algebra.adjoin_le fun x hx ↦ NonUnitalSubsemiring.subset_closure hx
  exact hle hT

private lemma tower_self_zero_aux {A K R : Type u} [CommRing A] [CommRing K] [CommRing R]
    [Algebra A K] [Algebra A R] :
    (derivationMulSubalgebraBaseChangeTower A A K R 0 : Module.End K (K ⊗[A] R)) = 0 := by
  rw [map_zero, ZeroMemClass.coe_zero]

private def HasSubalgebraModel {k : Type u} [Field k] (A : Subalgebra ℤ k)
    (R_A : Type u) [CommRing R_A] [Algebra A R_A] (T : Module.End k (k ⊗[A] R_A)) : Prop :=
  ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
    (_ : IsScalarTower A A' k) (P' : derivationMulSubalgebra A' (A' ⊗[A] R_A)),
    A'.FG ∧ (derivationMulSubalgebraBaseChangeTower A A' k R_A P' :
      Module.End k (k ⊗[A] R_A)) = T

private lemma hasSubalgebraModel_lsmul {k : Type u} [Field k] (A : Subalgebra ℤ k) (hA : A.FG)
    {R_A : Type u} [CommRing R_A] [Algebra A R_A] (z : k ⊗[A] R_A) :
    HasSubalgebraModel A R_A (Algebra.lsmul k k (k ⊗[A] R_A) z) := by
  obtain ⟨A', hAA', hZA', hA'k, w, hfg, hw⟩ :=
    exists_subalgebra_lift_fin_tmul A hA 1 (fun _ ↦ z)
  refine ⟨A', hAA', hZA', hA'k, lsmulAlgHom A' (A' ⊗[A] R_A) (w 0), hfg, ?_⟩
  rw [derivationMulSubalgebraBaseChangeTower_lsmulAlgHom, tensorMap_toAlgHom_eq_ofId A A', hw 0,
    coe_lsmulAlgHom_apply]

private lemma hasSubalgebraModel_derivation {k : Type u} [Field k] (A : Subalgebra ℤ k)
    (hA : A.FG) {R_A : Type u} [CommRing R_A] [Algebra A R_A] [Algebra.FiniteType A R_A]
    (D : Derivation k (k ⊗[A] R_A) (k ⊗[A] R_A)) :
    HasSubalgebraModel A R_A (D : Module.End k (k ⊗[A] R_A)) := by
  obtain ⟨A', hAA', hZA', hA'k, P', hfg, hP'⟩ :=
    exists_derivationMulSubalgebra_model_derivation A hA D
  exact ⟨A', hAA', hZA', hA'k, P', hfg, congrArg Subtype.val hP'⟩

private lemma hasSubalgebraModel_zero {k : Type u} [Field k] (A : Subalgebra ℤ k) (hA : A.FG)
    {R_A : Type u} [CommRing R_A] [Algebra A R_A] :
    HasSubalgebraModel A R_A 0 :=
  ⟨A, Algebra.id A, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, 0, hA, tower_self_zero_aux⟩

private lemma hasSubalgebraModel_add {k : Type u} [Field k] (A : Subalgebra ℤ k)
    {R_A : Type u} [CommRing R_A] [Algebra A R_A] {x y : Module.End k (k ⊗[A] R_A)}
    (ih₁ : HasSubalgebraModel A R_A x) (ih₂ : HasSubalgebraModel A R_A y) :
    HasSubalgebraModel A R_A (x + y) := by
  rcases ih₁ with ⟨A₁, _, _, _, P₁, hfg₁, hP₁⟩
  rcases ih₂ with ⟨A₂, _, _, _, P₂, hfg₂, hP₂⟩
  obtain ⟨B, hAB, _, _, _, _, hZAB, hABk, _, _, hB_fg⟩ :=
    exists_sup_over_subalgebra A A₁ A₂ hfg₁ hfg₂
  exact ⟨B, hAB, hZAB, hABk,
    derivationMulSubalgebraBaseChangeTower A A₁ B R_A P₁ +
      derivationMulSubalgebraBaseChangeTower A A₂ B R_A P₂,
    hB_fg, tower_sup_add_aux P₁ P₂ hP₁ hP₂⟩

private lemma hasSubalgebraModel_mul {k : Type u} [Field k] (A : Subalgebra ℤ k)
    {R_A : Type u} [CommRing R_A] [Algebra A R_A] {x y : Module.End k (k ⊗[A] R_A)}
    (ih₁ : HasSubalgebraModel A R_A x) (ih₂ : HasSubalgebraModel A R_A y) :
    HasSubalgebraModel A R_A (x * y) := by
  rcases ih₁ with ⟨A₁, _, _, _, P₁, hfg₁, hP₁⟩
  rcases ih₂ with ⟨A₂, _, _, _, P₂, hfg₂, hP₂⟩
  obtain ⟨B, hAB, _, _, _, _, hZAB, hABk, _, _, hB_fg⟩ :=
    exists_sup_over_subalgebra A A₁ A₂ hfg₁ hfg₂
  exact ⟨B, hAB, hZAB, hABk,
    derivationMulSubalgebraBaseChangeTower A A₁ B R_A P₁ *
      derivationMulSubalgebraBaseChangeTower A A₂ B R_A P₂,
    hB_fg, tower_sup_mul_aux P₁ P₂ hP₁ hP₂⟩

private theorem exists_derivationMulSubalgebra_model_one {k : Type u} [Field k]
    (A : Subalgebra ℤ k) (hA : A.FG) {R_A : Type u} [CommRing R_A] [Algebra A R_A]
    [Algebra.FiniteType A R_A] (P : derivationMulSubalgebra k (k ⊗[A] R_A)) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k) (P' : derivationMulSubalgebra A' (A' ⊗[A] R_A)),
      A'.FG ∧ derivationMulSubalgebraBaseChangeTower A A' k R_A P' = P := by
  have hmem := mem_nonUnitalClosure_of_mem_derivationMulSubalgebra P.2
  have hmod : ∀ T : Module.End k (k ⊗[A] R_A),
      T ∈ NonUnitalSubsemiring.closure
        (Set.range (fun a : k ⊗[A] R_A ↦ Algebra.lsmul k k (k ⊗[A] R_A) a) ∪
          Set.range (fun D : Derivation k (k ⊗[A] R_A) (k ⊗[A] R_A) ↦
            (D : Module.End k (k ⊗[A] R_A)))) →
      HasSubalgebraModel A R_A T := by
    intro T hT
    induction hT using NonUnitalSubsemiring.closure_induction with
    | mem Q hQ =>
      rcases hQ with ⟨z, rfl⟩ | ⟨D, rfl⟩
      · exact hasSubalgebraModel_lsmul A hA z
      · exact hasSubalgebraModel_derivation A hA D
    | zero => exact hasSubalgebraModel_zero A hA
    | add _ _ _ _ ih₁ ih₂ => exact hasSubalgebraModel_add A ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => exact hasSubalgebraModel_mul A ih₁ ih₂
  obtain ⟨A', h1, h2, h3, P', hfg, hEq⟩ := hmod P.1 hmem
  exact ⟨A', h1, h2, h3, P', hfg, Subtype.ext hEq⟩

private theorem snoc_tower_eq_aux {A B₁ B₂ B C R : Type u} [CommRing A] [CommRing B₁]
    [CommRing B₂] [CommRing B] [CommRing C] [CommRing R] [Algebra A B₁] [Algebra A B₂]
    [Algebra A B] [Algebra A C] [Algebra B₁ B] [Algebra B₂ B] [Algebra B₁ C] [Algebra B₂ C]
    [Algebra B C] [IsScalarTower A B₁ B] [IsScalarTower A B₂ B] [IsScalarTower B₁ B C]
    [IsScalarTower B₂ B C] [IsScalarTower A B₁ C] [IsScalarTower A B₂ C] [IsScalarTower A B C]
    [Algebra A R] {n : ℕ} (P₁ : Fin n → derivationMulSubalgebra B₁ (B₁ ⊗[A] R))
    (P₂ : derivationMulSubalgebra B₂ (B₂ ⊗[A] R))
    (P : Fin (n + 1) → derivationMulSubalgebra C (C ⊗[A] R))
    (hP₁ : ∀ j : Fin n, derivationMulSubalgebraBaseChangeTower A B₁ C R (P₁ j) = P j.castSucc)
    (hP₂ : derivationMulSubalgebraBaseChangeTower A B₂ C R P₂ = P (Fin.last n)) (i : Fin (n + 1)) :
    derivationMulSubalgebraBaseChangeTower A B C R
        (Fin.snoc (α := fun _ ↦ derivationMulSubalgebra B (B ⊗[A] R))
          (fun j ↦ derivationMulSubalgebraBaseChangeTower A B₁ B R (P₁ j))
          (derivationMulSubalgebraBaseChangeTower A B₂ B R P₂) i) = P i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, derivationMulSubalgebraBaseChangeTower_trans A B₂ B C R P₂, hP₂]
  · rw [Fin.snoc_castSucc, derivationMulSubalgebraBaseChangeTower_trans A B₁ B C R (P₁ j), hP₁ j]

/-- **Spreading out differential operators.** Given a finitely generated `ℤ`-subalgebra `A ⊆ k`
of a field `k`, a finite-type `A`-algebra `R_A`, and finitely many differential operators
`P : Fin n → derivationMulSubalgebra k (k ⊗[A] R_A)`, there exist an enlarged finitely generated
`ℤ`-subalgebra `A' ⊆ k` over `A` and operators
`P' : Fin n → derivationMulSubalgebra A' (A' ⊗[A] R_A)` whose base change to `k` recovers `P`. -/
theorem exists_derivationMulSubalgebra_model {k : Type u} [Field k]
    (A : Subalgebra ℤ k) (hA : A.FG) {R_A : Type u} [CommRing R_A] [Algebra A R_A]
    [Algebra.FiniteType A R_A] :
    ∀ {n : ℕ} (P : Fin n → derivationMulSubalgebra k (k ⊗[A] R_A)),
      ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
        (_ : IsScalarTower A A' k) (P' : Fin n → derivationMulSubalgebra A' (A' ⊗[A] R_A)),
        A'.FG ∧ ∀ i, derivationMulSubalgebraBaseChangeTower A A' k R_A (P' i) = P i
  | 0, _ => ⟨A, inferInstance, inferInstance, inferInstance, Fin.elim0, hA, fun i ↦ i.elim0⟩
  | n + 1, P => by
    obtain ⟨A₁, _, _, _, P₁, hfg₁, hP₁⟩ :=
      exists_derivationMulSubalgebra_model A hA (fun i : Fin n ↦ P i.castSucc)
    obtain ⟨A₂, _, _, _, P₂, hfg₂, hP₂⟩ :=
      exists_derivationMulSubalgebra_model_one A hA (P (Fin.last n))
    obtain ⟨B, hAB, _, _, _, _, hZAB, hABk, _, _, hB_fg⟩ :=
      exists_sup_over_subalgebra A A₁ A₂ hfg₁ hfg₂
    exact ⟨B, hAB, hZAB, hABk,
      Fin.snoc (α := fun _ ↦ derivationMulSubalgebra B (B ⊗[A] R_A))
        (fun i ↦ derivationMulSubalgebraBaseChangeTower A A₁ B R_A (P₁ i))
        (derivationMulSubalgebraBaseChangeTower A A₂ B R_A P₂),
      hB_fg, snoc_tower_eq_aux P₁ P₂ P hP₁ hP₂⟩

/-- **Spreading out differential-operator polynomials.** Given a polynomial
`Q : (derivationMulSubalgebra k (k ⊗[A] R_A))[X]`, there exist an enlarged finitely generated
`ℤ`-subalgebra `A' ⊆ k` over `A` and a polynomial
`Q' : (derivationMulSubalgebra A' (A' ⊗[A] R_A))[X]` whose mapped polynomial under base change
equals `Q`. -/
theorem exists_derivationMulSubalgebra_poly_model {k : Type u} [Field k]
    (A : Subalgebra ℤ k) (hA : A.FG) {R_A : Type u} [CommRing R_A] [Algebra A R_A]
    [Algebra.FiniteType A R_A] (Q : Polynomial (derivationMulSubalgebra k (k ⊗[A] R_A))) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k)
      (Q' : Polynomial (derivationMulSubalgebra A' (A' ⊗[A] R_A))),
      A'.FG ∧
        Q'.map (derivationMulSubalgebraBaseChangeTower A A' k R_A) = Q := by
  obtain ⟨A', hAA', hZA', hA'k, P', hA'_fg, hP'⟩ :=
    exists_derivationMulSubalgebra_model A hA (fun i : Fin (Q.natDegree + 1) ↦ Q.coeff i)
  let Q' : Polynomial (derivationMulSubalgebra A' (A' ⊗[A] R_A)) :=
    ∑ i : Fin (Q.natDegree + 1), Polynomial.monomial (i : ℕ) (P' i)
  refine ⟨A', hAA', hZA', hA'k, Q', hA'_fg, ?_⟩
  ext n : 2
  change (Q'.map (derivationMulSubalgebraBaseChangeTower A A' k R_A)).coeff n = Q.coeff n
  rw [Polynomial.coeff_map]
  have hcoeff : Q'.coeff n =
      ∑ i : Fin (Q.natDegree + 1), (Polynomial.monomial (i : ℕ) (P' i)).coeff n := by
    change (Polynomial.lcoeff _ n) (∑ i : Fin (Q.natDegree + 1), _) = _
    exact map_sum (Polynomial.lcoeff _ n) _ Finset.univ
  rw [hcoeff]
  simp only [Polynomial.coeff_monomial_apply]
  by_cases hn : n < Q.natDegree + 1
  · have hsum : (∑ x : Fin (Q.natDegree + 1), if (x : ℕ) = n then P' x else 0) = P' ⟨n, hn⟩ := by
      rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hb
        exact ite_eq_right_iff.mpr fun hbn ↦ absurd (Fin.ext hbn) hb
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum, hP' ⟨n, hn⟩]
  · have hsum : (∑ x : Fin (Q.natDegree + 1), if (x : ℕ) = n then P' x else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun hbn ↦ by omega
    rw [hsum, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

end Spreading

end DifferentialOperator


