module

public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Exterior-Power Base-Change Helpers for Logarithmic de Rham Complexes

Shared exterior-power base-change infrastructure used by the divided-power Koszul–de Rham complex
and the coordinate logarithmic de Rham complex:

1. **Degree-wise base-change equivalence (`extBaseChangeEquiv`, `coe_extBaseChangeEquiv`)**:
   identifies `A ⊗[R] ⋀[R]^q M` as an `R`-module with the base-changed homogeneous submodule
   `((⋀[R]^q M).baseChange A).restrictScalars R` inside `A ⊗[R] ExteriorAlgebra R M`.
2. **Degree-restricted linear lifts (`liftExtDegree`, `baseChange_subtype_liftExtDegree`)**:
   restricts an `R`-linear endomorphism of `A ⊗[R] ExteriorAlgebra R M` carrying degree `q` into
   degree `s` to a linear map `(A ⊗[R] ⋀[R]^q M) →ₗ[R] (A ⊗[R] ⋀[R]^s M)`.
3. **Grade involution and degree-zero scalars (`involute_mem_baseChange`,
   `mem_exteriorPower_zero_algebraMap`)**: evaluates the exterior parity involution on homogeneous
   base-changed forms of degree `q` as multiplication by `(-1 : R) ^ q`, and identifies elements of
   `⋀[R]^0 M` with scalar multiples of `1`.

## Main declarations

- `TauCeti.ExteriorAlgebra.extBaseChangeEquiv`
- `TauCeti.ExteriorAlgebra.coe_extBaseChangeEquiv`
- `TauCeti.ExteriorAlgebra.liftExtDegree`
- `TauCeti.ExteriorAlgebra.baseChange_subtype_liftExtDegree`
- `TauCeti.ExteriorAlgebra.involute_mem_baseChange`
- `TauCeti.ExteriorAlgebra.mem_exteriorPower_zero_algebraMap`
-/

public section

open scoped TensorProduct

namespace TauCeti.ExteriorAlgebra

section BaseChange

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- The canonical `R`-linear equivalence identifying `A ⊗[R] ⋀[R]^q M` with the base-changed
degree-`q` submodule `((⋀[R]^q M).baseChange A).restrictScalars R` of
`A ⊗[R] ExteriorAlgebra R M`, induced by the direct-sum grading of the exterior algebra. -/
noncomputable def extBaseChangeEquiv (q : ℕ) :
    (A ⊗[R] ⋀[R]^q M) ≃ₗ[R] ((⋀[R]^q M).baseChange A).restrictScalars R :=
  (LinearEquiv.ofBijective ((⋀[R]^q M).toBaseChange A)
    (DirectSum.toBaseChange_bijective (fun i ↦ ⋀[R]^i M) q)).restrictScalars R

/-- Evaluating `extBaseChangeEquiv q` and forgetting subtype membership agrees with the base-changed
inclusion `LinearMap.baseChange A (⋀[R]^q M).subtype`. -/
@[simp]
theorem coe_extBaseChangeEquiv (q : ℕ) (z : A ⊗[R] ⋀[R]^q M) :
    (extBaseChangeEquiv q z : A ⊗[R] ExteriorAlgebra R M) =
      LinearMap.baseChange A (⋀[R]^q M).subtype z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => rw [map_add, Submodule.coe_add, map_add, hx, hy]

/-- Lifts an `R`-linear endomorphism `f` of `A ⊗[R] ExteriorAlgebra R M` that carries pure tensors
in degree `q` into `(⋀[R]^s M).baseChange A` to an `R`-linear map
`(A ⊗[R] ⋀[R]^q M) →ₗ[R] (A ⊗[R] ⋀[R]^s M)`. -/
noncomputable def liftExtDegree {q s : ℕ}
    (f : (A ⊗[R] ExteriorAlgebra R M) →ₗ[R] (A ⊗[R] ExteriorAlgebra R M))
    (hf : ∀ (a : A) (ω : ExteriorAlgebra R M), ω ∈ ⋀[R]^q M →
      f (a ⊗ₜ[R] ω) ∈ (⋀[R]^s M).baseChange A) :
    (A ⊗[R] ⋀[R]^q M) →ₗ[R] (A ⊗[R] ⋀[R]^s M) :=
  (extBaseChangeEquiv s).symm.toLinearMap ∘ₗ
    (f ∘ₗ (LinearMap.baseChange A (⋀[R]^q M).subtype).restrictScalars R).codRestrict
      (((⋀[R]^s M).baseChange A).restrictScalars R) fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a ω => exact hf a ω.1 ω.2
        | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- Applying the base-changed degree-`s` inclusion after `liftExtDegree f hf` recovers `f`
applied to the base-changed degree-`q` inclusion. -/
@[simp]
theorem baseChange_subtype_liftExtDegree {q s : ℕ}
    (f : (A ⊗[R] ExteriorAlgebra R M) →ₗ[R] (A ⊗[R] ExteriorAlgebra R M))
    (hf : ∀ (a : A) (ω : ExteriorAlgebra R M), ω ∈ ⋀[R]^q M →
      f (a ⊗ₜ[R] ω) ∈ (⋀[R]^s M).baseChange A) (z : A ⊗[R] ⋀[R]^q M) :
    LinearMap.baseChange A (⋀[R]^s M).subtype (liftExtDegree f hf z) =
      f (LinearMap.baseChange A (⋀[R]^q M).subtype z) := by
  rw [← coe_extBaseChangeEquiv]
  exact congrArg Subtype.val ((extBaseChangeEquiv s).apply_symm_apply _)

/-- The exterior grade involution tensored with the identity on `A` acts on every element of the
base-changed degree-`q` exterior power `(⋀[R]^q M).baseChange A` as scalar multiplication by
`(-1 : R) ^ q`. -/
theorem involute_mem_baseChange {q : ℕ} {α : A ⊗[R] ExteriorAlgebra R M}
    (hα : α ∈ (⋀[R]^q M).baseChange A) :
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A)
        (CliffordAlgebra.involuteEquiv (Q := (0 : QuadraticForm R M))) α = (-1 : R) ^ q • α := by
  obtain ⟨u, hu⟩ := (extBaseChangeEquiv q).surjective ⟨α, hα⟩
  have hα_eq : α = LinearMap.baseChange A (⋀[R]^q M).subtype u := by
    simpa only [coe_extBaseChangeEquiv] using (congrArg Subtype.val hu).symm
  rw [hα_eq]
  clear hu hα_eq
  induction u using TensorProduct.inductionOn with
  | tmul f ω =>
    change f ⊗ₜ[R] CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) ω.1 =
      (-1 : R) ^ q • (f ⊗ₜ[R] ω.1)
    rw [involute_of_mem_exteriorPower ω.2, TensorProduct.tmul_smul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]

end BaseChange

section DegreeZero

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every element of the zeroth exterior power `⋀[R]^0 M` inside `ExteriorAlgebra R M` is the
algebra-map image of a scalar in `R`. -/
theorem mem_exteriorPower_zero_algebraMap {ω : ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^0 M) :
    ∃ c : R, ω = algebraMap R (ExteriorAlgebra R M) c := by
  obtain ⟨c, hc⟩ := (exteriorPower.zeroEquiv R M).symm.surjective ⟨ω, hω⟩
  have hval := (congrArg Subtype.val hc).symm
  rw [exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply, ← Algebra.algebraMap_eq_smul_one] at hval
  exact ⟨c, hval⟩

end DegreeZero

end TauCeti.ExteriorAlgebra
