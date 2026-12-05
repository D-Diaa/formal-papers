module

public import PaperLib.RingTheory.NoncommutativeGeometry.DoublePoisson
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Fox Derivatives, Fox Pairings, Hochschild 2-Cocycles, and Hopf Double Brackets

For an associative unital bialgebra or Hopf algebra `A` over a commutative ring `R`, this module
develops the Massuyeau–Turaev theory of left and right Fox derivatives, Fox pairings, their
antipode transposes, inner and partial-inner Fox pairings, the associated Hochschild 2-cocycle and
square-zero extension algebra `FoxPairingExt`, the induced Van den Bergh double bracket
`foxDoubleBracket` and single bracket `foxBracket` on involutive Hopf algebras, and vanishing of
the single and cyclic brackets for inner and partial-inner Fox pairings.

## Main declarations

* `TauCeti.sum_outerLeftMul_antipode_rTensor_comul_mul`,
  `TauCeti.sum_innerRightMul_antipode_rTensor_comul_mul`,
  `TauCeti.sum_cocomm_innerRightMul_antipode_rTensor_comul_mul`, `TauCeti.sum_counit_outerLeftMul`,
  `TauCeti.sum_counit_outerRightMul`, `TauCeti.sum_counit_innerRightMul`: Hopf-tensor contraction
  identities for outer and inner `A`-bimodule actions.
* `TauCeti.IsLeftFoxDeriv`, `TauCeti.IsRightFoxDeriv`: left and right Fox derivatives.
* `TauCeti.IsFoxPairing`, `TauCeti.innerFoxPairing`, `TauCeti.leftPartialInnerFoxPairing`,
  `TauCeti.rightPartialInnerFoxPairing`, `TauCeti.foxPairingTranspose`, `TauCeti.IsSkewFoxPairing`:
  Fox pairings, inner and partial-inner Fox pairings, antipode transpose, and skew-symmetry.
* `TauCeti.foxPairingBimoduleLeft`, `TauCeti.foxPairingBimoduleRight`,
  `TauCeti.foxPairingCocycle`, `TauCeti.foxPairingCocycle_cocycle`, `TauCeti.FoxPairingExt`:
  Hochschild 2-cocycle and square-zero extension algebra (`fstAlgHom`, `inr`).
* `TauCeti.counitLeftTensor`, `TauCeti.foxDoubleBracket`, `TauCeti.foxBracket`,
  `TauCeti.counit_lTensor_foxDoubleBracket`, `TauCeti.foxDoubleBracket_leibniz_right`,
  `TauCeti.foxDoubleBracket_leibniz_left`, `TauCeti.isDoubleBracket_foxDoubleBracket`,
  `TauCeti.foxDoubleBracket_innerFoxPairing`, `TauCeti.foxBracket_innerFoxPairing`,
  `TauCeti.mkQ_foxBracket_innerFoxPairing`, `TauCeti.foxDoubleBracket_leftPartialInnerFoxPairing`,
  `TauCeti.foxBracket_leftPartialInnerFoxPairing_mem_commutator`,
  `TauCeti.mkQ_foxBracket_leftPartialInnerFoxPairing`,
  `TauCeti.foxDoubleBracket_rightPartialInnerFoxPairing`,
  `TauCeti.foxBracket_rightPartialInnerFoxPairing`,
  `TauCeti.mkQ_foxBracket_rightPartialInnerFoxPairing`: Massuyeau–Turaev double bracket, single
  bracket, and cyclic quotient vanishing theorems.
* `TauCeti.laurentAugFoxDeriv`, `TauCeti.laurentSkewInnerFoxPairing`: nontrivial positive,
  separation, and negative witnesses on `MonoidAlgebra ℤ (Multiplicative ℤ)`.
-/

public section

open Coalgebra HopfAlgebra
open scoped TensorProduct

namespace TauCeti

universe u v

/-! ### Private tensor-action helpers and public Hopf contraction identities -/

section PrivateHelpers

private def outerAction (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A] :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) :=
  TensorProduct.lift
    { toFun u :=
        { toFun v := (outerLeftMul R A u).comp (outerRightMul R A v)
          map_add' _ _ := LinearMap.ext fun _ ↦ by simp [outerRightMul_add]
          map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [outerRightMul_smul] }
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [outerLeftMul_add]
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [outerLeftMul_smul] }

private def innerAction (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A] :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) :=
  TensorProduct.lift
    { toFun u :=
        { toFun v := (innerRightMul R A u).comp (innerLeftMul R A v)
          map_add' _ _ := LinearMap.ext fun _ ↦ by simp [innerLeftMul_add]
          map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [innerLeftMul_smul] }
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [innerRightMul_add]
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [innerRightMul_smul] }

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

@[simp] private theorem outerAction_tmul (u v : A) (w : A ⊗[R] A) :
    outerAction R A (u ⊗ₜ[R] v) w = outerLeftMul R A u (outerRightMul R A v w) := (rfl)

@[simp] private theorem innerAction_tmul (u v : A) (w : A ⊗[R] A) :
    innerAction R A (u ⊗ₜ[R] v) w = innerRightMul R A u (innerLeftMul R A v w) := (rfl)

private theorem outerLeftMul_outerAction (b : A) (z w : A ⊗[R] A) :
    outerLeftMul R A b (outerAction R A z w) = outerAction R A (outerLeftMul R A b z) w :=
  DFunLike.congr_fun (show (outerLeftMul R A b).comp ((outerAction R A).flip w) =
    ((outerAction R A).flip w).comp (outerLeftMul R A b) from
      TensorProduct.ext' fun _ _ ↦ by simp [outerLeftMul_mul]) z

private theorem innerRightMul_innerAction (a : A) (z w : A ⊗[R] A) :
    innerRightMul R A a (innerAction R A z w) = innerAction R A (innerRightMul R A a z) w :=
  DFunLike.congr_fun (show (innerRightMul R A a).comp ((innerAction R A).flip w) =
    ((innerAction R A).flip w).comp (innerRightMul R A a) from
      TensorProduct.ext' fun _ _ ↦ by simp [innerRightMul_mul]) z

end PrivateHelpers

section HopfContraction

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

private theorem sum_counit_right_smul {ι : Type*} {a : A} (ra : Coalgebra.Repr R a ι) :
    ∑ i ∈ ra.index, Coalgebra.counit (R := R) (ra.right i) • ra.left i = a := by
  have h := congrArg (TensorProduct.rid R A) (Coalgebra.sum_tmul_counit_eq ra)
  rw [map_sum, TensorProduct.rid_tmul, one_smul] at h; simpa only [TensorProduct.rid_tmul] using h

private theorem sum_counit_lin {M : Type*} [AddCommMonoid M] [Module R M]
    (f : A →ₗ[R] M) (a : A) :
    ∑ i ∈ (ℛ R a).index, Coalgebra.counit (R := R) ((ℛ R a).right i) • f ((ℛ R a).left i) =
      f a := by
  have h := congrArg f (sum_counit_right_smul (ℛ R a))
  rw [map_sum] at h; simpa only [map_smul] using h

/-- Right-counit Sweedler contraction for `TauCeti.outerLeftMul`. -/
theorem sum_counit_outerLeftMul (a : A) (w : A ⊗[R] A) :
    ∑ i ∈ (ℛ R a).index, Coalgebra.counit (R := R) ((ℛ R a).right i) •
      outerLeftMul R A ((ℛ R a).left i) w = outerLeftMul R A a w :=
  sum_counit_lin ⟨⟨fun x ↦ outerLeftMul R A x w, fun _ _ ↦ outerLeftMul_add R A _ _ w⟩,
    fun _ _ ↦ outerLeftMul_smul R A _ _ w⟩ a

/-- Right-counit Sweedler contraction for `TauCeti.outerRightMul`. -/
theorem sum_counit_outerRightMul (a : A) (w : A ⊗[R] A) :
    ∑ i ∈ (ℛ R a).index, Coalgebra.counit (R := R) ((ℛ R a).right i) •
      outerRightMul R A ((ℛ R a).left i) w = outerRightMul R A a w :=
  sum_counit_lin ⟨⟨fun x ↦ outerRightMul R A x w, fun _ _ ↦ outerRightMul_add R A _ _ w⟩,
    fun _ _ ↦ outerRightMul_smul R A _ _ w⟩ a

/-- Right-counit Sweedler contraction for `TauCeti.innerRightMul`. -/
theorem sum_counit_innerRightMul (a : A) (w : A ⊗[R] A) :
    ∑ i ∈ (ℛ R a).index, Coalgebra.counit (R := R) ((ℛ R a).right i) •
      innerRightMul R A ((ℛ R a).left i) w = innerRightMul R A a w :=
  sum_counit_lin ⟨⟨fun x ↦ innerRightMul R A x w, fun _ _ ↦ innerRightMul_add R A _ _ w⟩,
    fun _ _ ↦ innerRightMul_smul R A _ _ w⟩ a

private def antipodeComul (x : A) : A ⊗[R] A :=
  (HopfAlgebra.antipode R).rTensor A (Coalgebra.comul x)

private theorem antipodeComul_mul_outer (x y : A) :
    antipodeComul (R := R) (x * y) =
      outerAction R A (antipodeComul (R := R) y) (antipodeComul (R := R) x) := by
  rw [antipodeComul, antipodeComul, antipodeComul, Bialgebra.comul_mul, ← (ℛ R x).eq,
    ← (ℛ R y).eq, Finset.sum_mul_sum]
  simp only [map_sum, LinearMap.sum_apply, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.rTensor_tmul, HopfAlgebra.antipode_mul_antidistrib, outerAction_tmul,
    outerLeftMul_tmul, outerRightMul_tmul]

private theorem antipodeComul_mul_inner (x y : A) :
    antipodeComul (R := R) (x * y) =
      innerAction R A (antipodeComul (R := R) x) (antipodeComul (R := R) y) := by
  rw [antipodeComul, antipodeComul, antipodeComul, Bialgebra.comul_mul, ← (ℛ R x).eq,
    ← (ℛ R y).eq, Finset.sum_mul_sum]
  simp only [map_sum, LinearMap.sum_apply, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.rTensor_tmul, HopfAlgebra.antipode_mul_antidistrib, innerAction_tmul,
    innerRightMul_tmul, innerLeftMul_tmul]; exact Finset.sum_comm

private theorem mul_antipode_rTensor_comm_comul
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (a : A) :
    LinearMap.mul' R A
        ((HopfAlgebra.antipode R).rTensor A (TensorProduct.comm R A A (Coalgebra.comul a))) =
      algebraMap R A (Coalgebra.counit a) := by
  apply hS.injective
  have h := DFunLike.congr_fun (show (HopfAlgebra.antipode R).comp ((LinearMap.mul' R A).comp
      (((HopfAlgebra.antipode R).rTensor A).comp (TensorProduct.comm R A A).toLinearMap)) =
      (LinearMap.mul' R A).comp ((HopfAlgebra.antipode R).rTensor A) from
    TensorProduct.ext' fun _ y ↦ by simp [HopfAlgebra.antipode_mul_antidistrib, hS y])
    (Coalgebra.comul (R := R) a)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    HopfAlgebra.mul_antipode_rTensor_comul_apply] at h
  rw [h, Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]

private theorem mul_antipode_lTensor_comm_comul
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (a : A) :
    LinearMap.mul' R A
        ((HopfAlgebra.antipode R).lTensor A (TensorProduct.comm R A A (Coalgebra.comul a))) =
      algebraMap R A (Coalgebra.counit a) := by
  apply hS.injective
  have h := DFunLike.congr_fun (show (HopfAlgebra.antipode R).comp ((LinearMap.mul' R A).comp
      (((HopfAlgebra.antipode R).lTensor A).comp (TensorProduct.comm R A A).toLinearMap)) =
      (LinearMap.mul' R A).comp ((HopfAlgebra.antipode R).lTensor A) from
    TensorProduct.ext' fun x _ ↦ by simp [HopfAlgebra.antipode_mul_antidistrib, hS x])
    (Coalgebra.comul (R := R) a)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    HopfAlgebra.mul_antipode_lTensor_comul_apply] at h
  rw [h, Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]

private theorem sum_contract_left_comul (M : (A ⊗[R] A) →ₗ[R] A)
    (hM : M ∘ₗ Coalgebra.comul (R := R) = Algebra.linearMap R A ∘ₗ Coalgebra.counit) (a : A) :
    ∑ i ∈ (ℛ R a).index, (M.rTensor A) ((TensorProduct.assoc R A A A).symm
        ((ℛ R a).left i ⊗ₜ[R] Coalgebra.comul ((ℛ R a).right i))) = (1 : A) ⊗ₜ[R] a := by
  rw [show ∑ i ∈ (ℛ R a).index, (M.rTensor A) ((TensorProduct.assoc R A A A).symm
      ((ℛ R a).left i ⊗ₜ[R] Coalgebra.comul ((ℛ R a).right i))) =
      (M.rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap)
        ((Coalgebra.comul (R := R)).lTensor A (Coalgebra.comul a)) by
    rw [← (ℛ R a).eq, map_sum, map_sum]; rfl]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.coassoc_symm_apply,
    ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hM, LinearMap.rTensor_comp,
    LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul,
    Algebra.linearMap_apply, map_one]

private theorem sum_outerLeftMul_antipodeComul (b : A) :
    ∑ j ∈ (ℛ R b).index, outerLeftMul R A ((ℛ R b).left j)
        (antipodeComul (R := R) ((ℛ R b).right j)) = (1 : A) ⊗ₜ[R] b := by
  rw [← sum_contract_left_comul (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).lTensor A)
    (by rw [LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul]) b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [antipodeComul, ← (ℛ R ((ℛ R b).right j)).eq, TensorProduct.tmul_sum]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem sum_innerRightMul_antipodeComul_of
    (hM : (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A ∘ₗ
      (TensorProduct.comm R A A).toLinearMap) ∘ₗ Coalgebra.comul (R := R) =
      Algebra.linearMap R A ∘ₗ Coalgebra.counit) (a : A) :
    ∑ i ∈ (ℛ R a).index, innerRightMul R A ((ℛ R a).left i)
        (antipodeComul (R := R) ((ℛ R a).right i)) = (1 : A) ⊗ₜ[R] a := by
  rw [← sum_contract_left_comul _ hM a]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [antipodeComul, ← (ℛ R ((ℛ R a).right i)).eq, TensorProduct.tmul_sum]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Hopf-algebra contraction `∑ b' ·_out (S ⊗ id) Δ(x * b'') = ((S ⊗ id) Δ(x)) ·_out b`. -/
theorem sum_outerLeftMul_antipode_rTensor_comul_mul (x b : A) :
    ∑ j ∈ (ℛ R b).index, outerLeftMul R A ((ℛ R b).left j)
        ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul (x * (ℛ R b).right j))) =
      outerRightMul R A b ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul x)) := by
  change ∑ j ∈ (ℛ R b).index, outerLeftMul R A ((ℛ R b).left j)
      (antipodeComul (R := R) (x * (ℛ R b).right j)) =
    outerRightMul R A b (antipodeComul (R := R) x)
  simp_rw [antipodeComul_mul_outer, outerLeftMul_outerAction, ← LinearMap.sum_apply, ← map_sum,
    sum_outerLeftMul_antipodeComul, outerAction_tmul, outerLeftMul_one]

/-- Involutive Hopf-algebra contraction
`∑ ((S ⊗ id) Δ(a'' * y)) ·_in a' = a ·_in ((S ⊗ id) Δ(y))`. -/
theorem sum_innerRightMul_antipode_rTensor_comul_mul
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (a y : A) :
    ∑ i ∈ (ℛ R a).index, innerRightMul R A ((ℛ R a).left i)
        ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul ((ℛ R a).right i * y))) =
      innerLeftMul R A a ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul y)) := by
  change ∑ i ∈ (ℛ R a).index, innerRightMul R A ((ℛ R a).left i)
      (antipodeComul (R := R) ((ℛ R a).right i * y)) =
    innerLeftMul R A a (antipodeComul (R := R) y)
  simp_rw [antipodeComul_mul_inner, innerRightMul_innerAction, ← LinearMap.sum_apply, ← map_sum,
    sum_innerRightMul_antipodeComul_of (LinearMap.ext fun t ↦ mul_antipode_rTensor_comm_comul hS t),
    innerAction_tmul, innerRightMul_one]

/-- Cocommutative Hopf-algebra contraction
`∑ ((S ⊗ id) Δ(a'' * y)) ·_in a' = a ·_in ((S ⊗ id) Δ(y))`. -/
theorem sum_cocomm_innerRightMul_antipode_rTensor_comul_mul
    [Coalgebra.IsCocomm R A] (a y : A) :
    ∑ i ∈ (ℛ R a).index, innerRightMul R A ((ℛ R a).left i)
        ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul ((ℛ R a).right i * y))) =
      innerLeftMul R A a ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul y)) := by
  change ∑ i ∈ (ℛ R a).index, innerRightMul R A ((ℛ R a).left i)
      (antipodeComul (R := R) ((ℛ R a).right i * y)) =
    innerLeftMul R A a (antipodeComul (R := R) y)
  simp_rw [antipodeComul_mul_inner, innerRightMul_innerAction, ← LinearMap.sum_apply, ← map_sum,
    sum_innerRightMul_antipodeComul_of (R := R) (A := A) (LinearMap.ext fun t : A ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.comm_comul R t,
        HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.linearMap_apply]),
    innerAction_tmul, innerRightMul_one]

private theorem sum_triple_contract_apply {M : Type*} [AddCommMonoid M] [Module R M]
    (Mop : (A ⊗[R] A) →ₗ[R] A)
    (hM : Mop ∘ₗ Coalgebra.comul (R := R) = Algebra.linearMap R A ∘ₗ Coalgebra.counit)
    (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] M) (a : A) :
    ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R ((ℛ R a).right i)).index,
        ∑ k ∈ (ℛ R ((ℛ R ((ℛ R a).right i)).left j)).index,
          f (Mop ((ℛ R a).left i ⊗ₜ[R] (ℛ R ((ℛ R ((ℛ R a).right i)).left j)).left k))
            ((ℛ R ((ℛ R ((ℛ R a).right i)).left j)).right k) ((ℛ R ((ℛ R a).right i)).right j) =
      ∑ i ∈ (ℛ R a).index, f 1 ((ℛ R a).left i) ((ℛ R a).right i) := by
  let L : A ⊗[R] (A ⊗[R] (A ⊗[R] A)) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    Mop.rTensor (A ⊗[R] A) ∘ₗ (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap
  have hLcomm (x : A) (z : A ⊗[R] A) :
      L (x ⊗ₜ[R] ((Coalgebra.comul (R := R)).lTensor A z)) = (Coalgebra.comul (R := R)).lTensor A
        ((Mop.rTensor A) ((TensorProduct.assoc R A A A).symm (x ⊗ₜ[R] z))) :=
    DFunLike.congr_fun (show L.comp ((TensorProduct.mk R A (A ⊗[R] (A ⊗[R] A)) x).comp
        ((Coalgebra.comul (R := R)).lTensor A)) = ((Coalgebra.comul (R := R)).lTensor A).comp
        ((Mop.rTensor A).comp ((TensorProduct.assoc R A A A).symm.toLinearMap.comp
          (TensorProduct.mk R A (A ⊗[R] A) x))) from TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
        TensorProduct.mk_apply, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
      exact DFunLike.congr_fun
        (show L.comp ((TensorProduct.mk R A (A ⊗[R] (A ⊗[R] A)) x).comp
            (TensorProduct.mk R A (A ⊗[R] A) u)) =
            TensorProduct.mk R A (A ⊗[R] A) (Mop (x ⊗ₜ[R] u)) from
          TensorProduct.ext' fun _ _ ↦ by simp [L]) (Coalgebra.comul (R := R) v)) z
  have h1 (i) :
      ∑ j ∈ (ℛ R ((ℛ R a).right i)).index, ∑ k ∈ (ℛ R ((ℛ R ((ℛ R a).right i)).left j)).index,
          Mop ((ℛ R a).left i ⊗ₜ[R] (ℛ R ((ℛ R ((ℛ R a).right i)).left j)).left k) ⊗ₜ[R]
            ((ℛ R ((ℛ R ((ℛ R a).right i)).left j)).right k ⊗ₜ[R]
              (ℛ R ((ℛ R a).right i)).right j) =
        (Coalgebra.comul (R := R)).lTensor A ((Mop.rTensor A) ((TensorProduct.assoc R A A A).symm
          ((ℛ R a).left i ⊗ₜ[R] Coalgebra.comul ((ℛ R a).right i)))) := by
    rw [← hLcomm, ← Coalgebra.coassoc_apply, ← (ℛ R ((ℛ R a).right i)).eq, map_sum, map_sum,
      TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.rTensor_tmul, ← (ℛ R _).eq, TensorProduct.sum_tmul, map_sum,
      TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [L]
  let F : A ⊗[R] (A ⊗[R] A) →ₗ[R] M := TensorProduct.lift
    { toFun u := TensorProduct.lift (f u)
      map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp
      map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp }
  have htriple :
      ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R ((ℛ R a).right i)).index,
          ∑ k ∈ (ℛ R ((ℛ R ((ℛ R a).right i)).left j)).index,
            Mop ((ℛ R a).left i ⊗ₜ[R] (ℛ R ((ℛ R ((ℛ R a).right i)).left j)).left k) ⊗ₜ[R]
              ((ℛ R ((ℛ R ((ℛ R a).right i)).left j)).right k ⊗ₜ[R]
                (ℛ R ((ℛ R a).right i)).right j) = (1 : A) ⊗ₜ[R] Coalgebra.comul (R := R) a := by
    simp_rw [h1]
    rw [← map_sum ((Coalgebra.comul (R := R)).lTensor A), sum_contract_left_comul Mop hM a,
      LinearMap.lTensor_tmul]
  simpa only [map_sum, ← (ℛ R a).eq, TensorProduct.tmul_sum, F, TensorProduct.lift.tmul,
    LinearMap.coe_mk, AddHom.coe_mk] using congrArg F htriple

end HopfContraction

/-! ### 1. Left and right Fox derivatives -/

section FoxDeriv

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Bialgebra R A]

/-- `d : A →ₗ[R] A` is a **left Fox derivative** if `d (a * b) = a * d b + ε b • d a`. -/
def IsLeftFoxDeriv (d : A →ₗ[R] A) : Prop :=
  ∀ a b : A, d (a * b) = a * d b + Coalgebra.counit (R := R) b • d a

/-- `d : A →ₗ[R] A` is a **right Fox derivative** if `d (a * b) = d a * b + ε a • d b`. -/
def IsRightFoxDeriv (d : A →ₗ[R] A) : Prop :=
  ∀ a b : A, d (a * b) = d a * b + Coalgebra.counit (R := R) a • d b

theorem isLeftFoxDeriv_def (d : A →ₗ[R] A) :
    IsLeftFoxDeriv R d =
      (∀ a b : A, d (a * b) = a * d b + Coalgebra.counit (R := R) b • d a) := (rfl)

theorem isLeftFoxDeriv_iff (d : A →ₗ[R] A) :
    IsLeftFoxDeriv R d ↔
      ∀ a b : A, d (a * b) = a * d b + Coalgebra.counit (R := R) b • d a := Iff.rfl

/-- Definitional unfolding of `IsRightFoxDeriv`. -/
theorem isRightFoxDeriv_def (d : A →ₗ[R] A) :
    IsRightFoxDeriv R d =
      (∀ a b : A, d (a * b) = d a * b + Coalgebra.counit (R := R) a • d b) := (rfl)

theorem isRightFoxDeriv_iff (d : A →ₗ[R] A) :
    IsRightFoxDeriv R d ↔
      ∀ a b : A, d (a * b) = d a * b + Coalgebra.counit (R := R) a • d b := Iff.rfl

/-- The zero `R`-linear map is a left Fox derivative. -/
theorem isLeftFoxDeriv_zero : IsLeftFoxDeriv R (0 : A →ₗ[R] A) := fun _ _ ↦ by simp

/-- The zero `R`-linear map is a right Fox derivative. -/
theorem isRightFoxDeriv_zero : IsRightFoxDeriv R (0 : A →ₗ[R] A) := fun _ _ ↦ by simp

variable {R}

/-- Left Fox derivative Leibniz rule on a product `a * b`. -/
theorem IsLeftFoxDeriv.map_mul {d : A →ₗ[R] A} (hd : IsLeftFoxDeriv R d) (a b : A) :
    d (a * b) = a * d b + Coalgebra.counit (R := R) b • d a := hd a b

/-- Right Fox derivative Leibniz rule on a product `a * b`. -/
theorem IsRightFoxDeriv.map_mul {d : A →ₗ[R] A} (hd : IsRightFoxDeriv R d) (a b : A) :
    d (a * b) = d a * b + Coalgebra.counit (R := R) a • d b := hd a b

/-- Every left Fox derivative vanishes at `1`. -/
theorem IsLeftFoxDeriv.map_one {d : A →ₗ[R] A} (hd : IsLeftFoxDeriv R d) : d 1 = 0 := by
  have h := hd 1 1; simp only [mul_one, one_mul, Bialgebra.counit_one, one_smul] at h
  exact left_eq_add.mp h

/-- Every right Fox derivative vanishes at `1`. -/
theorem IsRightFoxDeriv.map_one {d : A →ₗ[R] A} (hd : IsRightFoxDeriv R d) : d 1 = 0 := by
  have h := hd 1 1; simp only [mul_one, Bialgebra.counit_one, one_smul] at h
  exact left_eq_add.mp h

/-- Every left Fox derivative vanishes on `algebraMap R A r`. -/
theorem IsLeftFoxDeriv.map_algebraMap {d : A →ₗ[R] A} (hd : IsLeftFoxDeriv R d) (r : R) :
    d (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hd.map_one, smul_zero]

/-- Every right Fox derivative vanishes on `algebraMap R A r`. -/
theorem IsRightFoxDeriv.map_algebraMap {d : A →ₗ[R] A} (hd : IsRightFoxDeriv R d) (r : R) :
    d (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hd.map_one, smul_zero]

/-- The sum of two left Fox derivatives is a left Fox derivative. -/
theorem IsLeftFoxDeriv.add {d₁ d₂ : A →ₗ[R] A} (h₁ : IsLeftFoxDeriv R d₁)
    (h₂ : IsLeftFoxDeriv R d₂) : IsLeftFoxDeriv R (d₁ + d₂) := fun a b ↦ by
  simp only [LinearMap.add_apply, h₁.map_mul, h₂.map_mul, mul_add, smul_add]; ac_rfl

/-- An `R`-scalar multiple of a left Fox derivative is a left Fox derivative. -/
theorem IsLeftFoxDeriv.smul {d : A →ₗ[R] A} (r : R) (hd : IsLeftFoxDeriv R d) :
    IsLeftFoxDeriv R (r • d) := fun a b ↦ by
  simp only [LinearMap.smul_apply, hd.map_mul, smul_add, mul_smul_comm, smul_comm r]

/-- The negation of a left Fox derivative is a left Fox derivative. -/
theorem IsLeftFoxDeriv.neg {d : A →ₗ[R] A} (hd : IsLeftFoxDeriv R d) :
    IsLeftFoxDeriv R (-d) := fun a b ↦ by
  simp only [LinearMap.neg_apply, hd.map_mul, mul_neg, smul_neg, neg_add]

/-- The sum of two right Fox derivatives is a right Fox derivative. -/
theorem IsRightFoxDeriv.add {d₁ d₂ : A →ₗ[R] A} (h₁ : IsRightFoxDeriv R d₁)
    (h₂ : IsRightFoxDeriv R d₂) : IsRightFoxDeriv R (d₁ + d₂) := fun a b ↦ by
  simp only [LinearMap.add_apply, h₁.map_mul, h₂.map_mul, add_mul, smul_add]; ac_rfl

/-- An `R`-scalar multiple of a right Fox derivative is a right Fox derivative. -/
theorem IsRightFoxDeriv.smul {d : A →ₗ[R] A} (r : R) (hd : IsRightFoxDeriv R d) :
    IsRightFoxDeriv R (r • d) := fun a b ↦ by
  simp only [LinearMap.smul_apply, hd.map_mul, smul_add, smul_mul_assoc, smul_comm r]

/-- The negation of a right Fox derivative is a right Fox derivative. -/
theorem IsRightFoxDeriv.neg {d : A →ₗ[R] A} (hd : IsRightFoxDeriv R d) :
    IsRightFoxDeriv R (-d) := fun a b ↦ by
  simp only [LinearMap.neg_apply, hd.map_mul, neg_mul, smul_neg, neg_add]

end FoxDeriv

section FoxDerivAntipode

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [HopfAlgebra R A]

private theorem IsLeftFoxDeriv.map_antipode {d : A →ₗ[R] A} (hd : IsLeftFoxDeriv R d)
    {ι : Type*} {a : A} (ra : Coalgebra.Repr R a ι) :
    d (HopfAlgebra.antipode R a) =
      -∑ i ∈ ra.index, HopfAlgebra.antipode R (ra.left i) * d (ra.right i) := by
  have h0 : d (∑ i ∈ ra.index, HopfAlgebra.antipode R (ra.left i) * ra.right i) = 0 := by
    rw [HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit ra, hd.map_algebraMap]
  rw [map_sum] at h0
  simp_rw [hd.map_mul, Finset.sum_add_distrib, ← map_smul, ← map_sum,
    sum_counit_right_smul ra] at h0
  exact eq_neg_of_add_eq_zero_right h0

private theorem IsRightFoxDeriv.map_antipode_involutive {d : A →ₗ[R] A}
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    (hd : IsRightFoxDeriv R d) {ι : Type*} {b : A} (rb : Coalgebra.Repr R b ι) :
    d (HopfAlgebra.antipode R b) =
      -∑ i ∈ rb.index, d (rb.right i) * HopfAlgebra.antipode R (rb.left i) := by
  have h0 : d (∑ i ∈ rb.index, rb.right i * HopfAlgebra.antipode R (rb.left i)) = 0 := by
    rw [show ∑ i ∈ rb.index, rb.right i * HopfAlgebra.antipode R (rb.left i) =
      algebraMap R A (Coalgebra.counit b) by
        simpa [← rb.eq, map_sum] using mul_antipode_lTensor_comm_comul hS b, hd.map_algebraMap]
  rw [map_sum] at h0
  simp_rw [hd.map_mul, Finset.sum_add_distrib, ← map_smul, ← map_sum,
    sum_counit_right_smul rb] at h0
  exact eq_neg_of_add_eq_zero_right h0

end FoxDerivAntipode

/-! ### 2. Fox pairings, transpose, skew-symmetry, inner and partial-inner pairings -/

section FoxPairingBialgebra

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Bialgebra R A]

/-- `ρ : A →ₗ[R] A →ₗ[R] A` is a **Fox pairing** if it is a left Fox derivative in its first
argument and a right Fox derivative in its second argument. -/
def IsFoxPairing (ρ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ c : A, IsLeftFoxDeriv R (ρ.flip c)) ∧ (∀ a : A, IsRightFoxDeriv R (ρ a))

theorem isFoxPairing_def (ρ : A →ₗ[R] A →ₗ[R] A) :
    IsFoxPairing R ρ =
      ((∀ c : A, IsLeftFoxDeriv R (ρ.flip c)) ∧ (∀ a : A, IsRightFoxDeriv R (ρ a))) := (rfl)

theorem isFoxPairing_iff (ρ : A →ₗ[R] A →ₗ[R] A) :
    IsFoxPairing R ρ ↔
      (∀ a b c : A, ρ (a * b) c = a * ρ b c + Coalgebra.counit (R := R) b • ρ a c) ∧
      (∀ a b c : A, ρ a (b * c) = ρ a b * c + Coalgebra.counit (R := R) b • ρ a c) :=
  ⟨fun ⟨hL, hR⟩ ↦ ⟨fun a b c ↦ hL c a b, fun a b c ↦ hR a b c⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun c a b ↦ hL a b c, fun a b c ↦ hR a b c⟩⟩

/-- The zero `R`-bilinear pairing is a Fox pairing. -/
theorem isFoxPairing_zero : IsFoxPairing R (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ ↦ isLeftFoxDeriv_zero R, fun _ ↦ isRightFoxDeriv_zero R⟩

private theorem aug_mul_left (a b : A) :
    a * b - algebraMap R A (Coalgebra.counit (a * b)) =
      a * (b - algebraMap R A (Coalgebra.counit b)) +
        Coalgebra.counit (R := R) b • (a - algebraMap R A (Coalgebra.counit a)) := by
  simp only [Bialgebra.counit_mul, map_mul, mul_sub, Algebra.smul_def]
  rw [Algebra.commutes (Coalgebra.counit (R := R) b) a,
    Algebra.commutes (Coalgebra.counit (R := R) b) (algebraMap R A (Coalgebra.counit a))]; abel

private theorem aug_mul_right (b c : A) :
    b * c - algebraMap R A (Coalgebra.counit (b * c)) =
      (b - algebraMap R A (Coalgebra.counit b)) * c +
        Coalgebra.counit (R := R) b • (c - algebraMap R A (Coalgebra.counit c)) := by
  simp only [Bialgebra.counit_mul, map_mul, sub_mul, Algebra.smul_def, mul_sub]; abel

/-- The **inner Fox pairing** attached to `g : A`, given by
`(a - algebraMap R A (ε a)) * g * (b - algebraMap R A (ε b))`. -/
def innerFoxPairing (g : A) : A →ₗ[R] A →ₗ[R] A :=
  let aug : A →ₗ[R] A := LinearMap.id - (Algebra.linearMap R A).comp (Coalgebra.counit (R := R))
  (LinearMap.mul R A).compl₁₂ ((LinearMap.mulRight R g).comp aug) aug

@[simp, grind =] theorem innerFoxPairing_apply (g a b : A) :
    innerFoxPairing R g a b =
      (a - algebraMap R A (Coalgebra.counit a)) * g *
        (b - algebraMap R A (Coalgebra.counit b)) := (rfl)

/-- Every inner Fox pairing is a Fox pairing. -/
theorem isFoxPairing_innerFoxPairing (g : A) : IsFoxPairing R (innerFoxPairing R g) := by
  rw [isFoxPairing_iff]; refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [innerFoxPairing_apply, aug_mul_left R a b, add_mul, mul_assoc, smul_mul_assoc]
  · simp only [innerFoxPairing_apply, aug_mul_right R b c, mul_add, mul_assoc, mul_smul_comm]

/-- Left partial-inner Fox pairing attached to `dL : A →ₗ[R] A`, given by
`dL a * (b - algebraMap R A (ε b))`. -/
def leftPartialInnerFoxPairing (dL : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  let aug : A →ₗ[R] A := LinearMap.id - (Algebra.linearMap R A).comp (Coalgebra.counit (R := R))
  (LinearMap.mul R A).compl₁₂ dL aug

@[simp, grind =] theorem leftPartialInnerFoxPairing_apply (dL : A →ₗ[R] A) (a b : A) :
    leftPartialInnerFoxPairing R dL a b = dL a * (b - algebraMap R A (Coalgebra.counit b)) := (rfl)

/-- Every left Fox derivative `dL` induces a Fox pairing `leftPartialInnerFoxPairing R dL`. -/
theorem isFoxPairing_leftPartialInnerFoxPairing {dL : A →ₗ[R] A} (hdL : IsLeftFoxDeriv R dL) :
    IsFoxPairing R (leftPartialInnerFoxPairing R dL) := by
  rw [isFoxPairing_iff]; refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [leftPartialInnerFoxPairing_apply, hdL.map_mul, add_mul, mul_assoc, smul_mul_assoc]
  · simp only [leftPartialInnerFoxPairing_apply, aug_mul_right R b c, mul_add, mul_assoc,
      mul_smul_comm]

/-- Right partial-inner Fox pairing attached to `dR : A →ₗ[R] A`, given by
`(a - algebraMap R A (ε a)) * dR b`. -/
def rightPartialInnerFoxPairing (dR : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  let aug : A →ₗ[R] A := LinearMap.id - (Algebra.linearMap R A).comp (Coalgebra.counit (R := R))
  (LinearMap.mul R A).compl₁₂ aug dR

@[simp, grind =] theorem rightPartialInnerFoxPairing_apply (dR : A →ₗ[R] A) (a b : A) :
    rightPartialInnerFoxPairing R dR a b =
      (a - algebraMap R A (Coalgebra.counit a)) * dR b := (rfl)

/-- Every right Fox derivative `dR` induces a Fox pairing `rightPartialInnerFoxPairing R dR`. -/
theorem isFoxPairing_rightPartialInnerFoxPairing {dR : A →ₗ[R] A} (hdR : IsRightFoxDeriv R dR) :
    IsFoxPairing R (rightPartialInnerFoxPairing R dR) := by
  rw [isFoxPairing_iff]; refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [rightPartialInnerFoxPairing_apply, aug_mul_left R a b, add_mul, mul_assoc,
      smul_mul_assoc]
  · simp only [rightPartialInnerFoxPairing_apply, hdR.map_mul, mul_add, mul_assoc, mul_smul_comm]

variable {R}

/-- Left Fox derivative rule in the first argument of a Fox pairing. -/
theorem IsFoxPairing.map_mul_left {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsFoxPairing R ρ) (a b c : A) :
    ρ (a * b) c = a * ρ b c + Coalgebra.counit (R := R) b • ρ a c := hρ.1 c a b

/-- Right Fox derivative rule in the second argument of a Fox pairing. -/
theorem IsFoxPairing.map_mul_right {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsFoxPairing R ρ) (a b c : A) :
    ρ a (b * c) = ρ a b * c + Coalgebra.counit (R := R) b • ρ a c := hρ.2 a b c

/-- Every Fox pairing vanishes when its first argument is `1`. -/
theorem IsFoxPairing.map_one_left {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsFoxPairing R ρ) (b : A) :
    ρ 1 b = 0 := (hρ.1 b).map_one

/-- Every Fox pairing vanishes when its second argument is `1`. -/
theorem IsFoxPairing.map_one_right {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsFoxPairing R ρ) (a : A) :
    ρ a 1 = 0 := (hρ.2 a).map_one

/-- The sum of two Fox pairings is a Fox pairing. -/
theorem IsFoxPairing.add {ρ₁ ρ₂ : A →ₗ[R] A →ₗ[R] A} (h₁ : IsFoxPairing R ρ₁)
    (h₂ : IsFoxPairing R ρ₂) : IsFoxPairing R (ρ₁ + ρ₂) :=
  ⟨fun c ↦ (h₁.1 c).add (h₂.1 c), fun a ↦ (h₁.2 a).add (h₂.2 a)⟩

/-- An `R`-scalar multiple of a Fox pairing is a Fox pairing. -/
theorem IsFoxPairing.smul {ρ : A →ₗ[R] A →ₗ[R] A} (r : R) (hρ : IsFoxPairing R ρ) :
    IsFoxPairing R (r • ρ) := ⟨fun c ↦ (hρ.1 c).smul r, fun a ↦ (hρ.2 a).smul r⟩

/-- The negation of a Fox pairing is a Fox pairing. -/
theorem IsFoxPairing.neg {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsFoxPairing R ρ) :
    IsFoxPairing R (-ρ) := ⟨fun c ↦ (hρ.1 c).neg, fun a ↦ (hρ.2 a).neg⟩

end FoxPairingBialgebra

section FoxPairingHopf

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The **transpose** of `ρ : A →ₗ[R] A →ₗ[R] A`, given by
`(foxPairingTranspose R ρ) a b = S (ρ (S b) (S a))`. -/
def foxPairingTranspose (ρ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun a := (HopfAlgebra.antipode R).comp ((ρ.flip (HopfAlgebra.antipode R a)).comp
    (HopfAlgebra.antipode R))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional unfolding of `foxPairingTranspose R ρ a`. -/
theorem foxPairingTranspose_def (ρ : A →ₗ[R] A →ₗ[R] A) (a : A) :
    foxPairingTranspose R ρ a = (HopfAlgebra.antipode R).comp
      ((ρ.flip (HopfAlgebra.antipode R a)).comp (HopfAlgebra.antipode R)) := (rfl)

@[simp, grind =] theorem foxPairingTranspose_apply (ρ : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    foxPairingTranspose R ρ a b =
      HopfAlgebra.antipode R (ρ (HopfAlgebra.antipode R b) (HopfAlgebra.antipode R a)) := (rfl)

/-- On an involutive Hopf algebra, the transpose of a Fox pairing is a Fox pairing. -/
theorem isFoxPairing_foxPairingTranspose
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsFoxPairing R ρ) :
    IsFoxPairing R (foxPairingTranspose R ρ) := by
  rw [isFoxPairing_iff]; refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [foxPairingTranspose_apply, HopfAlgebra.antipode_mul_antidistrib,
      hρ.map_mul_right, map_add, map_smul, HopfAlgebra.counit_antipode, hS a]
  · simp only [foxPairingTranspose_apply, HopfAlgebra.antipode_mul_antidistrib,
      hρ.map_mul_left, map_add, map_smul, HopfAlgebra.counit_antipode, hS c]

/-- On an involutive Hopf algebra, `foxPairingTranspose R` is an involution. -/
theorem foxPairingTranspose_involutive
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) :
    Function.Involutive (foxPairingTranspose R (A := A)) := fun ρ ↦ by
  ext a b; simp only [foxPairingTranspose_apply, hS a, hS b, hS (ρ a b)]

/-- A Fox pairing `ρ` on a Hopf algebra `A` is **skew-symmetric** if its transpose equals `-ρ`. -/
def IsSkewFoxPairing (ρ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsFoxPairing R ρ ∧ foxPairingTranspose R ρ = -ρ

/-- Definitional unfolding of `IsSkewFoxPairing`. -/
theorem isSkewFoxPairing_def (ρ : A →ₗ[R] A →ₗ[R] A) :
    IsSkewFoxPairing R ρ = (IsFoxPairing R ρ ∧ foxPairingTranspose R ρ = -ρ) := (rfl)

theorem isSkewFoxPairing_iff (ρ : A →ₗ[R] A →ₗ[R] A) :
    IsSkewFoxPairing R ρ ↔ IsFoxPairing R ρ ∧ foxPairingTranspose R ρ = -ρ := Iff.rfl

/-- The zero pairing is a skew-symmetric Fox pairing. -/
theorem isSkewFoxPairing_zero : IsSkewFoxPairing R (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨isFoxPairing_zero R, by ext a b; simp⟩

/-- On an involutive Hopf algebra, the transpose of `innerFoxPairing R g` is
`innerFoxPairing R (antipode R g)`. -/
theorem foxPairingTranspose_innerFoxPairing
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (g : A) :
    foxPairingTranspose R (innerFoxPairing R g) =
      innerFoxPairing R (HopfAlgebra.antipode R g) := by
  ext a b
  simp only [foxPairingTranspose_apply, innerFoxPairing_apply, HopfAlgebra.counit_antipode,
    HopfAlgebra.antipode_mul_antidistrib, map_sub, hS a, hS b, Algebra.algebraMap_eq_smul_one,
    map_smul, HopfAlgebra.antipode_one, mul_assoc]

/-- On an involutive Hopf algebra, if `S g = -g`, then `innerFoxPairing R g` is skew-symmetric. -/
theorem isSkewFoxPairing_innerFoxPairing
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) {g : A}
    (hg : HopfAlgebra.antipode R g = -g) : IsSkewFoxPairing R (innerFoxPairing R g) := by
  refine ⟨isFoxPairing_innerFoxPairing R g, ?_⟩
  rw [foxPairingTranspose_innerFoxPairing R hS g, hg]
  ext a b; simp only [innerFoxPairing_apply, LinearMap.neg_apply, mul_neg, neg_mul]

end FoxPairingHopf

/-! ### 3. Fox-pairing 2-cocycle and square-zero extension algebra -/

section FoxPairingCocycle

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Bialgebra R A]

private def foxLeftActHom : A ⊗[R] A →ₐ[R] A :=
  Algebra.TensorProduct.lift ((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R A)) (AlgHom.id R A)
    fun x y ↦ Algebra.commutes (Coalgebra.counit (R := R) x) y

private def foxRightActHom : A ⊗[R] A →ₐ[R] A :=
  Algebra.TensorProduct.lift (AlgHom.id R A) ((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R A))
    fun x y ↦ (Algebra.commutes (Coalgebra.counit (R := R) y) x).symm

@[simp] private theorem foxLeftActHom_tmul (f g : A) :
    foxLeftActHom R (f ⊗ₜ[R] g) = Coalgebra.counit (R := R) f • g := by
  change algebraMap R A (Coalgebra.counit f) * g = _; rw [Algebra.smul_def]

@[simp] private theorem foxRightActHom_tmul (h k : A) :
    foxRightActHom R (h ⊗ₜ[R] k) = Coalgebra.counit (R := R) k • h := by
  change h * algebraMap R A (Coalgebra.counit k) = _; rw [← Algebra.commutes, Algebra.smul_def]

/-- Left `(A ⊗[R] A)`-bimodule action on `A`, sending `(f ⊗ₜ g, m) ↦ ε(f) • (g * m)`. -/
def foxPairingBimoduleLeft : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).comp (foxLeftActHom R).toLinearMap

/-- Right `(A ⊗[R] A)`-bimodule action on `A`, sending `(m, h ⊗ₜ k) ↦ ε(k) • (m * h)`. -/
def foxPairingBimoduleRight : A →ₗ[R] (A ⊗[R] A) →ₗ[R] A :=
  (LinearMap.mul R A).compl₂ (foxRightActHom R).toLinearMap

@[simp, grind =] theorem foxPairingBimoduleLeft_tmul (f g m : A) :
    foxPairingBimoduleLeft R (f ⊗ₜ[R] g) m = Coalgebra.counit (R := R) f • (g * m) := by
  change foxLeftActHom R (f ⊗ₜ[R] g) * m = _; rw [foxLeftActHom_tmul, smul_mul_assoc]

@[simp, grind =] theorem foxPairingBimoduleRight_tmul (m h k : A) :
    foxPairingBimoduleRight R m (h ⊗ₜ[R] k) = Coalgebra.counit (R := R) k • (m * h) := by
  change m * foxRightActHom R (h ⊗ₜ[R] k) = _; rw [foxRightActHom_tmul, mul_smul_comm]

@[simp, grind =] theorem foxPairingBimoduleLeft_one (m : A) :
    foxPairingBimoduleLeft R (1 : A ⊗[R] A) m = m := by
  change foxLeftActHom R 1 * m = m; rw [map_one, one_mul]

@[simp, grind =] theorem foxPairingBimoduleRight_one (m : A) :
    foxPairingBimoduleRight R m (1 : A ⊗[R] A) = m := by
  change m * foxRightActHom R 1 = m; rw [map_one, mul_one]

/-- Associativity of the left `(A ⊗[R] A)`-bimodule action on `A`. -/
theorem foxPairingBimoduleLeft_mul (z₁ z₂ : A ⊗[R] A) (m : A) :
    foxPairingBimoduleLeft R (z₁ * z₂) m =
      foxPairingBimoduleLeft R z₁ (foxPairingBimoduleLeft R z₂ m) := by
  change foxLeftActHom R (z₁ * z₂) * m = foxLeftActHom R z₁ * (foxLeftActHom R z₂ * m)
  rw [map_mul, mul_assoc]

/-- Associativity of the right `(A ⊗[R] A)`-bimodule action on `A`. -/
theorem foxPairingBimoduleRight_mul (m : A) (z₁ z₂ : A ⊗[R] A) :
    foxPairingBimoduleRight R m (z₁ * z₂) =
      foxPairingBimoduleRight R (foxPairingBimoduleRight R m z₁) z₂ := by
  change m * foxRightActHom R (z₁ * z₂) = m * foxRightActHom R z₁ * foxRightActHom R z₂
  rw [map_mul, mul_assoc]

/-- Commutation of the left and right `(A ⊗[R] A)`-bimodule actions on `A`. -/
theorem foxPairingBimoduleLeft_right (z₁ : A ⊗[R] A) (m : A) (z₂ : A ⊗[R] A) :
    foxPairingBimoduleLeft R z₁ (foxPairingBimoduleRight R m z₂) =
      foxPairingBimoduleRight R (foxPairingBimoduleLeft R z₁ m) z₂ :=
  (mul_assoc (foxLeftActHom R z₁) m (foxRightActHom R z₂)).symm

/-- The Hochschild 2-cocycle `(A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A` attached to `ρ`, sending
`(a₁ ⊗ₜ b₁, a₂ ⊗ₜ b₂) ↦ (ε a₁ * ε b₂) • ρ b₁ a₂`. -/
def foxPairingCocycle (ρ : A →ₗ[R] A →ₗ[R] A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A :=
  ρ.compl₁₂ (foxLeftActHom R).toLinearMap (foxRightActHom R).toLinearMap

@[simp, grind =] theorem foxPairingCocycle_tmul (ρ : A →ₗ[R] A →ₗ[R] A) (a₁ b₁ a₂ b₂ : A) :
    foxPairingCocycle R ρ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) =
      (Coalgebra.counit (R := R) a₁ * Coalgebra.counit (R := R) b₂) • ρ b₁ a₂ := by
  change ρ (foxLeftActHom R (a₁ ⊗ₜ[R] b₁)) (foxRightActHom R (a₂ ⊗ₜ[R] b₂)) = _
  simp only [foxLeftActHom_tmul, foxRightActHom_tmul, map_smul, LinearMap.smul_apply, smul_smul,
    mul_comm]

/-- For every Fox pairing `ρ`, `foxPairingCocycle R ρ` satisfies the Hochschild 2-cocycle
identity. -/
theorem foxPairingCocycle_cocycle {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsFoxPairing R ρ)
    (z₁ z₂ z₃ : A ⊗[R] A) :
    foxPairingBimoduleLeft R z₁ (foxPairingCocycle R ρ z₂ z₃) +
        foxPairingCocycle R ρ z₁ (z₂ * z₃) =
      foxPairingCocycle R ρ (z₁ * z₂) z₃ +
        foxPairingBimoduleRight R (foxPairingCocycle R ρ z₁ z₂) z₃ := by
  have hε (z : A ⊗[R] A) : Coalgebra.counit (R := R) (foxLeftActHom R z) =
      Coalgebra.counit (R := R) (foxRightActHom R z) :=
    DFunLike.congr_fun (show (Coalgebra.counit (R := R)).comp (foxLeftActHom R).toLinearMap =
        (Coalgebra.counit (R := R)).comp (foxRightActHom R).toLinearMap from
      TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]) z
  change foxLeftActHom R z₁ * ρ (foxLeftActHom R z₂) (foxRightActHom R z₃) +
      ρ (foxLeftActHom R z₁) (foxRightActHom R (z₂ * z₃)) =
    ρ (foxLeftActHom R (z₁ * z₂)) (foxRightActHom R z₃) +
      ρ (foxLeftActHom R z₁) (foxRightActHom R z₂) * foxRightActHom R z₃
  rw [map_mul (foxLeftActHom R), map_mul (foxRightActHom R), hρ.map_mul_left, hρ.map_mul_right,
    hε z₂]; ac_rfl

/-- The square-zero extension algebra `(A ⊗[R] A) ⊕ A` attached to a Fox pairing `ρ`, with
multiplication deformed by `foxPairingCocycle R ρ`. -/
@[ext] structure FoxPairingExt (ρ : A →ₗ[R] A →ₗ[R] A) (hρ : IsFoxPairing R ρ) where
  /-- The tensor-square component in `A ⊗[R] A`. -/
  fst : A ⊗[R] A
  /-- The square-zero ideal component in `A`. -/
  snd : A

namespace FoxPairingExt

variable {R} {ρ : A →ₗ[R] A →ₗ[R] A} {hρ : IsFoxPairing R ρ}

private theorem cocycle_one_left (hρ : IsFoxPairing R ρ) (z : A ⊗[R] A) :
    foxPairingCocycle R ρ 1 z = 0 := by
  change ρ (foxLeftActHom R 1) (foxRightActHom R z) = 0; rw [map_one, hρ.map_one_left]

private theorem cocycle_one_right (hρ : IsFoxPairing R ρ) (z : A ⊗[R] A) :
    foxPairingCocycle R ρ z 1 = 0 := by
  change ρ (foxLeftActHom R z) (foxRightActHom R 1) = 0; rw [map_one, hρ.map_one_right]

/-- Additive identity `⟨0, 0⟩` on `FoxPairingExt R ρ hρ`. -/
instance instZero : Zero (FoxPairingExt R ρ hρ) := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity `⟨1, 0⟩` on `FoxPairingExt R ρ hρ`. -/
instance instOne : One (FoxPairingExt R ρ hρ) := ⟨⟨1, 0⟩⟩

/-- Componentwise addition on `FoxPairingExt R ρ hρ`. -/
instance instAdd : Add (FoxPairingExt R ρ hρ) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Componentwise negation on `FoxPairingExt R ρ hρ`. -/
instance instNeg : Neg (FoxPairingExt R ρ hρ) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise subtraction on `FoxPairingExt R ρ hρ`. -/
instance instSub : Sub (FoxPairingExt R ρ hρ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Square-zero extension multiplication on `FoxPairingExt R ρ hρ`, deformed by
`foxPairingCocycle R ρ`. -/
instance instMul : Mul (FoxPairingExt R ρ hρ) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, foxPairingBimoduleLeft R x.fst y.snd +
    foxPairingBimoduleRight R x.snd y.fst + foxPairingCocycle R ρ x.fst y.fst⟩⟩

/-- Componentwise `R`-scalar multiplication on `FoxPairingExt R ρ hρ`. -/
instance instSMul : SMul R (FoxPairingExt R ρ hρ) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : FoxPairingExt R ρ hρ).fst = 0 := (rfl)

@[simp, grind =] theorem zero_snd : (0 : FoxPairingExt R ρ hρ).snd = 0 := (rfl)

@[simp, grind =] theorem one_fst : (1 : FoxPairingExt R ρ hρ).fst = 1 := (rfl)

@[simp, grind =] theorem one_snd : (1 : FoxPairingExt R ρ hρ).snd = 0 := (rfl)

@[simp, grind =] theorem add_fst (x y : FoxPairingExt R ρ hρ) : (x + y).fst = x.fst + y.fst := (rfl)

@[simp, grind =] theorem add_snd (x y : FoxPairingExt R ρ hρ) : (x + y).snd = x.snd + y.snd := (rfl)

@[simp, grind =] theorem neg_fst (x : FoxPairingExt R ρ hρ) : (-x).fst = -x.fst := (rfl)

@[simp, grind =] theorem neg_snd (x : FoxPairingExt R ρ hρ) : (-x).snd = -x.snd := (rfl)

@[simp, grind =] theorem sub_fst (x y : FoxPairingExt R ρ hρ) : (x - y).fst = x.fst - y.fst := (rfl)

@[simp, grind =] theorem sub_snd (x y : FoxPairingExt R ρ hρ) : (x - y).snd = x.snd - y.snd := (rfl)

@[simp, grind =] theorem smul_fst (r : R) (x : FoxPairingExt R ρ hρ) :
    (r • x).fst = r • x.fst := (rfl)

@[simp, grind =] theorem smul_snd (r : R) (x : FoxPairingExt R ρ hρ) :
    (r • x).snd = r • x.snd := (rfl)

@[simp, grind =] theorem mul_fst (x y : FoxPairingExt R ρ hρ) : (x * y).fst = x.fst * y.fst := (rfl)

@[simp, grind =] theorem mul_snd (x y : FoxPairingExt R ρ hρ) :
    (x * y).snd = foxPairingBimoduleLeft R x.fst y.snd + foxPairingBimoduleRight R x.snd y.fst +
      foxPairingCocycle R ρ x.fst y.fst := (rfl)

/-- Associative unital ring structure on `FoxPairingExt R ρ hρ`. -/
instance instRing : Ring (FoxPairingExt R ρ hρ) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec; zsmul := zsmulRec
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  one_mul _ := by ext <;> simp [cocycle_one_left hρ]
  mul_one _ := by ext <;> simp [cocycle_one_right hρ]
  left_distrib _ _ _ := by ext <;> simp [mul_add]; abel
  right_distrib _ _ _ := by ext <;> simp [add_mul]; abel
  mul_assoc x y z := FoxPairingExt.ext (mul_assoc x.fst y.fst z.fst) (by
    simp only [mul_snd, mul_fst, map_add, LinearMap.add_apply, foxPairingBimoduleLeft_mul,
      foxPairingBimoduleRight_mul, foxPairingBimoduleLeft_right]
    apply eq_of_sub_eq_zero
    trans (foxPairingCocycle R ρ (x.fst * y.fst) z.fst +
        foxPairingBimoduleRight R (foxPairingCocycle R ρ x.fst y.fst) z.fst) -
        (foxPairingBimoduleLeft R x.fst (foxPairingCocycle R ρ y.fst z.fst) +
        foxPairingCocycle R ρ x.fst (y.fst * z.fst))
    · abel
    · exact sub_eq_zero.mpr (foxPairingCocycle_cocycle R hρ x.fst y.fst z.fst).symm)

/-- `R`-algebra structure on `FoxPairingExt R ρ hρ`. -/
instance instAlgebra : Algebra R (FoxPairingExt R ρ hρ) where
  algebraMap :=
    { toFun r := ⟨algebraMap R (A ⊗[R] A) r, 0⟩
      map_one' := FoxPairingExt.ext (map_one _) rfl
      map_mul' r s := FoxPairingExt.ext (map_mul _ r s)
        (by simp [Algebra.algebraMap_eq_smul_one, cocycle_one_left hρ])
      map_zero' := FoxPairingExt.ext (map_zero _) rfl
      map_add' r s := FoxPairingExt.ext (map_add _ r s) (add_zero (0 : A)).symm }
  commutes' r x := FoxPairingExt.ext (Algebra.commutes r x.fst)
    (by simp [Algebra.algebraMap_eq_smul_one, cocycle_one_left hρ, cocycle_one_right hρ])
  smul_def' r x := FoxPairingExt.ext (Algebra.smul_def r x.fst)
    (by simp [Algebra.algebraMap_eq_smul_one, cocycle_one_left hρ])

@[simp, grind =] theorem algebraMap_fst (r : R) :
    (algebraMap R (FoxPairingExt R ρ hρ) r).fst = algebraMap R (A ⊗[R] A) r := (rfl)

@[simp, grind =] theorem algebraMap_snd (r : R) :
    (algebraMap R (FoxPairingExt R ρ hρ) r).snd = 0 := (rfl)

/-- Canonical `R`-algebra projection `FoxPairingExt R ρ hρ →ₐ[R] A ⊗[R] A`. -/
def fstAlgHom : FoxPairingExt R ρ hρ →ₐ[R] (A ⊗[R] A) where
  toFun := FoxPairingExt.fst
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

@[simp, grind =] theorem fstAlgHom_apply (x : FoxPairingExt R ρ hρ) : fstAlgHom x = x.fst := (rfl)

/-- Canonical `R`-linear inclusion `A →ₗ[R] FoxPairingExt R ρ hρ` into the square-zero ideal. -/
def inr : A →ₗ[R] FoxPairingExt R ρ hρ where
  toFun m := ⟨0, m⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem inr_fst (m : A) : (inr (hρ := hρ) m).fst = 0 := (rfl)

@[simp, grind =] theorem inr_snd (m : A) : (inr (hρ := hρ) m).snd = m := (rfl)

/-- The image of `inr` is a square-zero ideal inside `FoxPairingExt R ρ hρ`. -/
@[simp, grind =] theorem inr_mul_inr (x y : A) : inr (hρ := hρ) x * inr (hρ := hρ) y = 0 := by
  ext <;> simp

end FoxPairingExt

end FoxPairingCocycle

/-! ### 4. Massuyeau–Turaev Fox pairing to double bracket and cyclic vanishing -/

section CounitLeftTensor

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Bialgebra R A]

private def counitLeftTensorMap : (A ⊗[R] A) →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap.comp ((Coalgebra.counit (R := R) (A := A)).rTensor A)

@[simp] private theorem counitLeftTensorMap_tmul (x y : A) :
    counitLeftTensorMap (R := R) (x ⊗ₜ[R] y) = Coalgebra.counit (R := R) x • y := (rfl)

/-- Contracting the first tensor leg of `B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)` with `ε`:
`counitLeftTensor B a b = (ε ⊗ id) (B a b)`. -/
def counitLeftTensor (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) : A →ₗ[R] A →ₗ[R] A where
  toFun a := (counitLeftTensorMap (R := R) (A := A)).comp (B a)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =] theorem counitLeftTensor_apply (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) (a b : A) :
    counitLeftTensor B a b =
      TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := A)).rTensor A (B a b)) := (rfl)

end CounitLeftTensor

section FoxDoubleBracket

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [HopfAlgebra R A]

private def foxBracketCore (ρ : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) :=
  TensorProduct.lift
    { toFun a₁ :=
        { toFun a₂ := TensorProduct.lift
            { toFun b₁ := (outerLeftMul R A b₁).comp ((innerRightMul R A a₁).comp
                (((HopfAlgebra.antipode R).rTensor A).comp
                  ((Coalgebra.comul (R := R)).comp (ρ a₂))))
              map_add' _ _ := LinearMap.ext fun _ ↦ outerLeftMul_add R A _ _ _
              map_smul' _ _ := LinearMap.ext fun _ ↦ outerLeftMul_smul R A _ _ _ }
          map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp
          map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp }
      map_add' _ _ := LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [innerRightMul_add]
      map_smul' _ _ := LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp [innerRightMul_smul] }

/-- The Massuyeau–Turaev double bracket associated to `ρ : A →ₗ[R] A →ₗ[R] A` on a Hopf algebra
`A`, given in Sweedler notation by `b' * S(ρ(a'', b'')') * a' ⊗ₜ ρ(a'', b'')''`. -/
def foxDoubleBracket (ρ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] (A ⊗[R] A) :=
  (foxBracketCore R ρ).compl₁₂ (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R))

/-- The single bracket `A →ₗ[R] A →ₗ[R] A` induced by `ρ` via `LinearMap.mul' R A` applied to
`foxDoubleBracket R ρ`. -/
def foxBracket (ρ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  singleBracket (foxDoubleBracket R ρ)

theorem foxBracket_def (ρ : A →ₗ[R] A →ₗ[R] A) :
    foxBracket R ρ = singleBracket (foxDoubleBracket R ρ) := (rfl)

@[simp, grind =] theorem foxBracket_apply (ρ : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    foxBracket R ρ a b = LinearMap.mul' R A (foxDoubleBracket R ρ a b) :=
  singleBracket_apply (foxDoubleBracket R ρ) a b

/-- Explicit Sweedler-sum expansion of `TauCeti.foxDoubleBracket`. -/
theorem foxDoubleBracket_eq_sum (ρ : A →ₗ[R] A →ₗ[R] A) {ι κ : Type*} {a b : A}
    (ra : Coalgebra.Repr R a ι) (rb : Coalgebra.Repr R b κ) :
    foxDoubleBracket R ρ a b =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        outerLeftMul R A (rb.left j) (innerRightMul R A (ra.left i)
          ((HopfAlgebra.antipode R).rTensor A
            (Coalgebra.comul (ρ (ra.right i) (rb.right j))))) := by
  change foxBracketCore R ρ (Coalgebra.comul a) (Coalgebra.comul b) = _
  rw [← ra.eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← rb.eq, map_sum]; rfl

/-- Applying `ε ⊗ id` to `foxDoubleBracket R ρ` recovers `ρ` for every bilinear map `ρ`. -/
theorem counit_lTensor_foxDoubleBracket (ρ : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    counitLeftTensor (foxDoubleBracket R ρ) a b = ρ a b := by
  have haux (x y z : A) :
      counitLeftTensorMap (R := R) (outerLeftMul R A x (innerRightMul R A y
          ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul z)))) =
        (Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y) • z := by
    have hEq : (counitLeftTensorMap (R := R)).comp ((outerLeftMul R A x).comp
        ((innerRightMul R A y).comp ((HopfAlgebra.antipode R).rTensor A))) =
        (Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y) •
          counitLeftTensorMap (R := R) :=
      TensorProduct.ext' fun _ _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, innerRightMul_tmul,
          outerLeftMul_tmul, counitLeftTensorMap_tmul, Bialgebra.counit_mul,
          HopfAlgebra.counit_antipode, LinearMap.smul_apply, smul_smul]; congr 1; ring
    have hεz : counitLeftTensorMap (R := R) (Coalgebra.comul z) = z := by
      rw [← (ℛ R z).eq, map_sum]; simp [Coalgebra.sum_counit_smul (ℛ R z)]
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, hεz] using
      DFunLike.congr_fun hEq (Coalgebra.comul (R := R) z)
  change counitLeftTensorMap (R := R) (foxDoubleBracket R ρ a b) = ρ a b
  rw [foxDoubleBracket_eq_sum R ρ (ℛ R a) (ℛ R b), map_sum]; simp_rw [map_sum, haux]
  calc ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R b).index,
        (Coalgebra.counit (R := R) ((ℛ R b).left j) *
          Coalgebra.counit (R := R) ((ℛ R a).left i)) •
          ρ ((ℛ R a).right i) ((ℛ R b).right j)
      = ∑ i ∈ (ℛ R a).index, Coalgebra.counit (R := R) ((ℛ R a).left i) •
          ρ ((ℛ R a).right i) (∑ j ∈ (ℛ R b).index,
            Coalgebra.counit (R := R) ((ℛ R b).left j) • (ℛ R b).right j) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_smul, mul_comm]
    _ = ρ (∑ i ∈ (ℛ R a).index,
            Coalgebra.counit (R := R) ((ℛ R a).left i) • (ℛ R a).right i) b := by
        rw [Coalgebra.sum_counit_smul (ℛ R b), map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, LinearMap.smul_apply]
    _ = ρ a b := by rw [Coalgebra.sum_counit_smul (ℛ R a)]

/-- For every right Fox derivative in the second slot of `ρ`, `foxDoubleBracket R ρ` satisfies the
outer `A`-bimodule Leibniz rule in its second argument. -/
theorem foxDoubleBracket_leibniz_right {ρ : A →ₗ[R] A →ₗ[R] A}
    (hρ : ∀ a : A, IsRightFoxDeriv R (ρ a)) (a b c : A) :
    foxDoubleBracket R ρ a (b * c) =
      outerLeftMul R A b (foxDoubleBracket R ρ a c) +
        outerRightMul R A c (foxDoubleBracket R ρ a b) := by
  rw [foxDoubleBracket_eq_sum R ρ (ℛ R a) ((ℛ R b).mul (ℛ R c))]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product, (hρ _).map_mul, map_add, map_smul, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  · rw [foxDoubleBracket_eq_sum R ρ (ℛ R a) (ℛ R c), map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [outerLeftMul_mul, sum_counit_outerLeftMul]
  · rw [foxDoubleBracket_eq_sum R ρ (ℛ R a) (ℛ R b), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [outerLeftMul_mul, ← map_sum (outerLeftMul R A ((ℛ R b).left j)),
      ← innerRightMul_outerLeftMul, ← map_sum (innerRightMul R A ((ℛ R a).left i)),
      sum_outerLeftMul_antipode_rTensor_comul_mul, innerRightMul_outerRightMul,
      outerLeftMul_outerRightMul, innerRightMul_outerLeftMul]

/-- On an involutive Hopf algebra, if `ρ` is a left Fox derivative in its first slot, then
`foxDoubleBracket R ρ` satisfies the inner `A`-bimodule Leibniz rule in its first argument. -/
theorem foxDoubleBracket_leibniz_left
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : ∀ c : A, IsLeftFoxDeriv R (ρ.flip c)) (a b c : A) :
    foxDoubleBracket R ρ (a * b) c =
      innerLeftMul R A a (foxDoubleBracket R ρ b c) +
        innerRightMul R A b (foxDoubleBracket R ρ a c) := by
  have hL (x y z : A) : ρ (x * y) z = x * ρ y z + Coalgebra.counit (R := R) y • ρ x z :=
    (hρ z).map_mul x y
  rw [foxDoubleBracket_eq_sum R ρ ((ℛ R a).mul (ℛ R b)) (ℛ R c)]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product, hL, map_add, map_smul, Finset.sum_add_distrib]
  congr 1
  · rw [foxDoubleBracket_eq_sum R ρ (ℛ R b) (ℛ R c), map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [innerRightMul_mul, ← map_sum (outerLeftMul R A ((ℛ R c).left k)),
      ← map_sum (innerRightMul R A ((ℛ R b).left j)),
      sum_innerRightMul_antipode_rTensor_comul_mul hS, ← innerLeftMul_innerRightMul,
      ← innerLeftMul_outerLeftMul]
  · rw [foxDoubleBracket_eq_sum R ρ (ℛ R a) (ℛ R c), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [innerRightMul_mul, ← map_smul (outerLeftMul R A ((ℛ R c).left k)),
        ← map_sum (outerLeftMul R A ((ℛ R c).left k)), sum_counit_innerRightMul,
        innerRightMul_outerLeftMul]

private theorem antipodeComul_antipode
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (z : A) :
    antipodeComul (R := R) (HopfAlgebra.antipode R z) =
      algTensorSwap R A (antipodeComul (R := R) z) := by
  simp only [antipodeComul, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
  induction Coalgebra.comul (R := R) z using TensorProduct.inductionOn with
  | tmul _ y => simp [hS y]
  | add _ _ hu hv => simp [hu, hv]

private theorem foxPairing_antipode
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsFoxPairing R ρ) (x y : A) :
    ρ (HopfAlgebra.antipode R x) (HopfAlgebra.antipode R y) =
      ∑ p ∈ (ℛ R x).index, ∑ q ∈ (ℛ R y).index,
        HopfAlgebra.antipode R ((ℛ R x).left p) * ρ ((ℛ R x).right p) ((ℛ R y).right q) *
          HopfAlgebra.antipode R ((ℛ R y).left q) := by
  have hL := (hρ.1 (HopfAlgebra.antipode R y)).map_antipode (ℛ R x)
  simp only [LinearMap.flip_apply] at hL; rw [hL, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(hρ.2 ((ℛ R x).right p)).map_antipode_involutive hS (ℛ R y), mul_neg, neg_neg,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

private theorem antipodeComul_triple
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (u w v : A) :
    antipodeComul (R := R) (HopfAlgebra.antipode R u * w * HopfAlgebra.antipode R v) =
      ∑ k ∈ (ℛ R u).index, ∑ l ∈ (ℛ R v).index,
        innerLeftMul R A (HopfAlgebra.antipode R ((ℛ R u).left k))
          (outerRightMul R A (HopfAlgebra.antipode R ((ℛ R v).left l))
            (outerLeftMul R A ((ℛ R v).right l)
              (innerRightMul R A ((ℛ R u).right k) (antipodeComul (R := R) w)))) := by
  rw [antipodeComul_mul_outer, antipodeComul_mul_inner, antipodeComul_antipode R hS u,
    antipodeComul_antipode R hS v, antipodeComul, antipodeComul, ← (ℛ R u).eq, ← (ℛ R v).eq]
  simp only [map_sum, LinearMap.rTensor_tmul, tensorSwap_tmul, LinearMap.sum_apply,
    outerAction_tmul, innerAction_tmul]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← innerLeftMul_innerRightMul, ← innerLeftMul_outerRightMul, ← innerLeftMul_outerLeftMul,
    outerLeftMul_outerRightMul]

private theorem foxDoubleBracket_skew
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsSkewFoxPairing R ρ) (a b : A) :
    foxDoubleBracket R ρ b a = -algTensorSwap R A (foxDoubleBracket R ρ a b) := by
  have hskew (x y : A) :
      ρ y x = -HopfAlgebra.antipode R (ρ (HopfAlgebra.antipode R x) (HopfAlgebra.antipode R y)) :=
    neg_eq_iff_eq_neg.mp (by simpa only [foxPairingTranspose_apply, LinearMap.neg_apply] using
      (DFunLike.congr_fun (DFunLike.congr_fun hρ.2 y) x).symm)
  rw [foxDoubleBracket_eq_sum R ρ (ℛ R b) (ℛ R a)]
  trans -algTensorSwap R A (∑ j ∈ (ℛ R a).index, ∑ i ∈ (ℛ R b).index,
      innerLeftMul R A ((ℛ R a).left j) (outerRightMul R A ((ℛ R b).left i)
        (antipodeComul (R := R) (ρ (HopfAlgebra.antipode R ((ℛ R a).right j))
          (HopfAlgebra.antipode R ((ℛ R b).right i))))))
  · rw [Finset.sum_comm, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hskew ((ℛ R a).right j) ((ℛ R b).right i), map_neg, map_neg, map_neg, map_neg]; congr 1
    rw [show (HopfAlgebra.antipode R).rTensor A (Coalgebra.comul (HopfAlgebra.antipode R _)) =
        algTensorSwap R A (antipodeComul (R := R) _) from antipodeComul_antipode R hS _,
      tensorSwap_innerLeftMul, tensorSwap_outerRightMul]
  congr 2
  let fB (x y z : A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] (A ⊗[R] A) :=
    { toFun u :=
        { toFun v := (innerLeftMul R A x).comp ((outerRightMul R A u).comp
            ((outerLeftMul R A v).comp ((innerRightMul R A y).comp
              (((HopfAlgebra.antipode R).rTensor A).comp ((Coalgebra.comul (R := R)).comp (ρ z))))))
          map_add' _ _ := LinearMap.ext fun _ ↦ by simp [outerLeftMul_add]
          map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [outerLeftMul_smul] }
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [outerRightMul_add]
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [outerRightMul_smul] }
  let hB (x y z : A) := sum_triple_contract_apply
    (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A ∘ₗ
      (TensorProduct.comm R A A).toLinearMap)
    (LinearMap.ext fun t ↦ mul_antipode_rTensor_comm_comul hS t) (fB x y z) b
  trans ∑ j ∈ (ℛ R a).index, ∑ p ∈ (ℛ R ((ℛ R a).right j)).index,
      ∑ k ∈ (ℛ R ((ℛ R ((ℛ R a).right j)).left p)).index, ∑ i ∈ (ℛ R b).index,
        innerLeftMul R A ((ℛ R a).left j *
            HopfAlgebra.antipode R ((ℛ R ((ℛ R ((ℛ R a).right j)).left p)).left k))
          (outerLeftMul R A ((ℛ R b).left i)
            (innerRightMul R A ((ℛ R ((ℛ R ((ℛ R a).right j)).left p)).right k)
              (antipodeComul (R := R) (ρ ((ℛ R ((ℛ R a).right j)).right p) ((ℛ R b).right i)))))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [foxPairing_antipode R hS hρ.1, antipodeComul, map_sum]
    change ∑ i ∈ (ℛ R b).index, ∑ p ∈ (ℛ R ((ℛ R a).right j)).index,
        ∑ q ∈ (ℛ R ((ℛ R b).right i)).index, innerLeftMul R A ((ℛ R a).left j)
          (outerRightMul R A ((ℛ R b).left i) (antipodeComul (R := R) _)) = _
    simp_rw [antipodeComul_triple R hS, map_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc _ = ∑ i ∈ (ℛ R b).index, ∑ k ∈ (ℛ R ((ℛ R ((ℛ R a).right j)).left p)).index,
          ∑ q ∈ (ℛ R ((ℛ R b).right i)).index,
          ∑ l ∈ (ℛ R ((ℛ R ((ℛ R b).right i)).left q)).index,
            fB ((ℛ R a).left j *
                HopfAlgebra.antipode R ((ℛ R ((ℛ R ((ℛ R a).right j)).left p)).left k))
              ((ℛ R ((ℛ R ((ℛ R a).right j)).left p)).right k) ((ℛ R ((ℛ R a).right j)).right p)
              (HopfAlgebra.antipode R ((ℛ R ((ℛ R ((ℛ R b).right i)).left q)).left l) *
                (ℛ R b).left i)
              ((ℛ R ((ℛ R ((ℛ R b).right i)).left q)).right l)
              ((ℛ R ((ℛ R b).right i)).right q) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ ?_
            simp only [fB, antipodeComul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
              ← innerLeftMul_outerRightMul, innerLeftMul_mul, outerRightMul_mul]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simpa only [fB, antipodeComul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
            LinearMap.mul'_apply, outerRightMul_one] using hB _ _ _
  let fA : A →ₗ[R] A →ₗ[R] A →ₗ[R] (A ⊗[R] A) :=
    { toFun u :=
        { toFun v := ∑ i ∈ (ℛ R b).index, (innerLeftMul R A u).comp
            ((outerLeftMul R A ((ℛ R b).left i)).comp ((innerRightMul R A v).comp
              (((HopfAlgebra.antipode R).rTensor A).comp
                ((Coalgebra.comul (R := R)).comp (ρ.flip ((ℛ R b).right i))))))
          map_add' _ _ := LinearMap.ext fun _ ↦ by simp [innerRightMul_add, Finset.sum_add_distrib]
          map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [innerRightMul_smul, Finset.smul_sum] }
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [innerLeftMul_add, Finset.sum_add_distrib]
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [innerLeftMul_smul, Finset.smul_sum] }
  rw [foxDoubleBracket_eq_sum R ρ (ℛ R a) (ℛ R b)]
  simpa only [fA, antipodeComul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    innerLeftMul_one] using
    sum_triple_contract_apply (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).lTensor A)
      (by rw [LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul]) fA a

/-- **Massuyeau–Turaev Theorem**: on an involutive Hopf algebra `A`, every skew-symmetric Fox
pairing `ρ` induces a Van den Bergh double bracket `foxDoubleBracket R ρ`. -/
theorem isDoubleBracket_foxDoubleBracket
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsSkewFoxPairing R ρ) :
    IsDoubleBracket (foxDoubleBracket R ρ) where
  skew a b := foxDoubleBracket_skew R hS hρ a b
  leibniz_right a b c := foxDoubleBracket_leibniz_right R hρ.1.2 a b c

/-- Explicit four-term formula for the double bracket induced by an inner Fox pairing
`innerFoxPairing R g` on an involutive Hopf algebra. -/
theorem foxDoubleBracket_innerFoxPairing
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (g a b : A) :
    foxDoubleBracket R (innerFoxPairing R g) a b =
      let z := (HopfAlgebra.antipode R).rTensor A (Coalgebra.comul g)
      innerLeftMul R A a (outerRightMul R A b z) +
        outerLeftMul R A b (innerRightMul R A a z) -
        outerLeftMul R A b (innerLeftMul R A a z) -
        innerRightMul R A a (outerRightMul R A b z) := by
  have hsplit (x y : A) :
      innerFoxPairing R g x y =
        x * g * y - Coalgebra.counit (R := R) y • (x * g) -
          Coalgebra.counit (R := R) x • (g * y) +
          (Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y) • g := by
    simp only [innerFoxPairing_apply, sub_mul, mul_sub, Algebra.smul_def, map_mul, mul_assoc]
    rw [Algebra.commutes (Coalgebra.counit (R := R) y) (x * g), mul_assoc x g,
      Algebra.commutes (Coalgebra.counit (R := R) y) g]; abel
  rw [foxDoubleBracket_eq_sum R (innerFoxPairing R g) (ℛ R a) (ℛ R b)]
  simp_rw [hsplit, map_add, map_sub, map_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  trans innerLeftMul R A a
        (outerRightMul R A b ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul g))) -
      outerLeftMul R A b
        (innerLeftMul R A a ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul g))) -
      innerRightMul R A a
        (outerRightMul R A b ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul g))) +
      outerLeftMul R A b
        (innerRightMul R A a ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul g)))
  · refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
    · simp_rw [← innerRightMul_outerLeftMul, ← map_sum (innerRightMul R A _),
        sum_outerLeftMul_antipode_rTensor_comul_mul, innerRightMul_outerRightMul,
        ← map_sum (outerRightMul R A b), sum_innerRightMul_antipode_rTensor_comul_mul hS,
        ← innerLeftMul_outerRightMul]
    · simp_rw [sum_counit_outerLeftMul, ← map_sum (outerLeftMul R A b),
        sum_innerRightMul_antipode_rTensor_comul_mul hS]
    · rw [Finset.sum_comm]
      simp_rw [← map_smul (outerLeftMul R A _), ← map_sum (outerLeftMul R A _),
        sum_counit_innerRightMul, ← innerRightMul_outerLeftMul,
        ← map_sum (innerRightMul R A a), sum_outerLeftMul_antipode_rTensor_comul_mul]
    · simp_rw [mul_smul, ← Finset.smul_sum, sum_counit_outerLeftMul,
        ← map_smul (outerLeftMul R A b), ← map_sum (outerLeftMul R A b), sum_counit_innerRightMul]
  · abel

/-- On an involutive Hopf algebra, the single bracket associated to an inner Fox pairing vanishes
identically in `A`. -/
theorem foxBracket_innerFoxPairing
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (g a b : A) :
    foxBracket R (innerFoxPairing R g) a b = 0 := by
  have hL : (LinearMap.mul' R A).comp
      ((innerLeftMul R A a).comp (outerRightMul R A b) +
        (outerLeftMul R A b).comp (innerRightMul R A a) -
        (outerLeftMul R A b).comp (innerLeftMul R A a) -
        (innerRightMul R A a).comp (outerRightMul R A b)) = 0 :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc]
  simpa only [foxBracket_apply, foxDoubleBracket_innerFoxPairing R hS g a b, map_add, map_sub,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun hL ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul g))

/-- On an involutive Hopf algebra, the cyclic bracket induced on `cyclicQuotient R A` by an inner
Fox pairing vanishes identically. -/
theorem mkQ_foxBracket_innerFoxPairing
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (g a b : A) :
    (commutatorSubmodule R A).mkQ (foxBracket R (innerFoxPairing R g) a b) = 0 := by
  rw [foxBracket_innerFoxPairing R hS g a b, map_zero]

/-- Explicit commutator formula for the double bracket induced by a left partial-inner pairing
`leftPartialInnerFoxPairing R dL` on an arbitrary Hopf algebra `A`. -/
theorem foxDoubleBracket_leftPartialInnerFoxPairing (dL : A →ₗ[R] A) (a b : A) :
    foxDoubleBracket R (leftPartialInnerFoxPairing R dL) a b =
      let w := ∑ i ∈ (ℛ R a).index, innerRightMul R A ((ℛ R a).left i)
        ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul (dL ((ℛ R a).right i))))
      outerRightMul R A b w - outerLeftMul R A b w := by
  have hsplit (x y : A) :
      leftPartialInnerFoxPairing R dL x y =
        dL x * y - Coalgebra.counit (R := R) y • dL x := by
    simp only [leftPartialInnerFoxPairing_apply, mul_sub, Algebra.smul_def,
      ← Algebra.commutes (Coalgebra.counit (R := R) y)]
  rw [foxDoubleBracket_eq_sum R (leftPartialInnerFoxPairing R dL) (ℛ R a) (ℛ R b)]
  simp_rw [hsplit, map_sub, map_smul, Finset.sum_sub_distrib, map_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← innerRightMul_outerLeftMul, ← map_sum (innerRightMul R A _),
      sum_outerLeftMul_antipode_rTensor_comul_mul, innerRightMul_outerRightMul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_counit_outerLeftMul b _

/-- The single bracket of a left partial-inner pairing `leftPartialInnerFoxPairing R dL` lies in
`commutatorSubmodule R A`. -/
theorem foxBracket_leftPartialInnerFoxPairing_mem_commutator (dL : A →ₗ[R] A) (a b : A) :
    foxBracket R (leftPartialInnerFoxPairing R dL) a b ∈ commutatorSubmodule R A := by
  rw [foxBracket_apply, foxDoubleBracket_leftPartialInnerFoxPairing R dL a b, map_sub]
  have hR (w : A ⊗[R] A) : LinearMap.mul' R A (outerRightMul R A b w) = LinearMap.mul' R A w * b :=
    DFunLike.congr_fun (show (LinearMap.mul' R A).comp (outerRightMul R A b) =
      (LinearMap.mulRight R b).comp (LinearMap.mul' R A) from
        TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc]) w
  have hL (w : A ⊗[R] A) : LinearMap.mul' R A (outerLeftMul R A b w) = b * LinearMap.mul' R A w :=
    DFunLike.congr_fun (show (LinearMap.mul' R A).comp (outerLeftMul R A b) =
      (LinearMap.mulLeft R b).comp (LinearMap.mul' R A) from
        TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc]) w
  rw [hR, hL]
  exact mul_sub_mul_mem_commutatorSubmodule R A _ b

/-- The cyclic bracket induced on `cyclicQuotient R A` by `leftPartialInnerFoxPairing R dL`
vanishes identically. -/
theorem mkQ_foxBracket_leftPartialInnerFoxPairing (dL : A →ₗ[R] A) (a b : A) :
    (commutatorSubmodule R A).mkQ (foxBracket R (leftPartialInnerFoxPairing R dL) a b) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    (foxBracket_leftPartialInnerFoxPairing_mem_commutator R dL a b)

/-- Explicit inner-action difference formula for the double bracket induced by a right
partial-inner pairing `rightPartialInnerFoxPairing R dR` on an involutive Hopf algebra `A`. -/
theorem foxDoubleBracket_rightPartialInnerFoxPairing
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (dR : A →ₗ[R] A) (a b : A) :
    foxDoubleBracket R (rightPartialInnerFoxPairing R dR) a b =
      let u := ∑ j ∈ (ℛ R b).index, outerLeftMul R A ((ℛ R b).left j)
        ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul (dR ((ℛ R b).right j))))
      innerLeftMul R A a u - innerRightMul R A a u := by
  have hsplit (x y : A) :
      rightPartialInnerFoxPairing R dR x y =
        x * dR y - Coalgebra.counit (R := R) x • dR y := by
    simp only [rightPartialInnerFoxPairing_apply, sub_mul, Algebra.smul_def]
  rw [foxDoubleBracket_eq_sum R (rightPartialInnerFoxPairing R dR) (ℛ R a) (ℛ R b)]
  simp_rw [hsplit, map_sub, map_smul, Finset.sum_sub_distrib, map_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (ℛ R a).index)]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← map_sum (outerLeftMul R A _), sum_innerRightMul_antipode_rTensor_comul_mul hS,
      innerLeftMul_outerLeftMul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← map_smul (outerLeftMul R A _), ← map_sum (outerLeftMul R A _),
      sum_counit_innerRightMul, innerRightMul_outerLeftMul]

/-- On an involutive Hopf algebra, the single bracket of `rightPartialInnerFoxPairing R dR`
vanishes identically in `A`. -/
theorem foxBracket_rightPartialInnerFoxPairing
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (dR : A →ₗ[R] A) (a b : A) :
    foxBracket R (rightPartialInnerFoxPairing R dR) a b = 0 := by
  have hL : (LinearMap.mul' R A).comp (innerLeftMul R A a - innerRightMul R A a) = 0 :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc]
  simpa only [foxBracket_apply, foxDoubleBracket_rightPartialInnerFoxPairing R hS dR a b,
    map_sub, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun hL (∑ j ∈ (ℛ R b).index, outerLeftMul R A ((ℛ R b).left j)
      ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul (dR ((ℛ R b).right j)))))

/-- On an involutive Hopf algebra, the cyclic bracket induced on `cyclicQuotient R A` by
`rightPartialInnerFoxPairing R dR` vanishes identically. -/
theorem mkQ_foxBracket_rightPartialInnerFoxPairing
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A))) (dR : A →ₗ[R] A) (a b : A) :
    (commutatorSubmodule R A).mkQ (foxBracket R (rightPartialInnerFoxPairing R dR) a b) = 0 := by
  rw [foxBracket_rightPartialInnerFoxPairing R hS dR a b, map_zero]

end FoxDoubleBracket

/-! ### 5. Nontrivial witnesses on `MonoidAlgebra ℤ (Multiplicative ℤ)` -/

section Witnesses

local notation "LaurentZ" => MonoidAlgebra ℤ (Multiplicative ℤ)

private noncomputable def laurentGen : LaurentZ :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ)

private theorem counit_laurentGen : Coalgebra.counit (R := ℤ) laurentGen = 1 := by
  simp [laurentGen]

private theorem coeff_laurentGen (k : ℤ) :
    laurentGen.coeff (Multiplicative.ofAdd k) = if 1 = k then 1 else 0 := by
  simp [laurentGen, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Augmentation projection `a ↦ a - algebraMap ℤ _ (ε a)` on `MonoidAlgebra ℤ (Multiplicative ℤ)`,
serving as a nonzero left and right Fox derivative witness. -/
noncomputable def laurentAugFoxDeriv : LaurentZ →ₗ[ℤ] LaurentZ :=
  LinearMap.id - (Algebra.linearMap ℤ LaurentZ).comp (Coalgebra.counit (R := ℤ))

@[simp, grind =] theorem laurentAugFoxDeriv_apply (a : LaurentZ) :
    laurentAugFoxDeriv a = a - algebraMap ℤ LaurentZ (Coalgebra.counit a) := (rfl)

/-- Positive witness: `laurentAugFoxDeriv` is a nonzero left Fox derivative. -/
theorem isLeftFoxDeriv_laurentAugFoxDeriv :
    IsLeftFoxDeriv ℤ laurentAugFoxDeriv ∧ laurentAugFoxDeriv ≠ 0 := by
  refine ⟨fun a b ↦ ?_, fun h ↦ ?_⟩
  · simp only [laurentAugFoxDeriv_apply, Bialgebra.counit_mul, map_mul, mul_sub, Algebra.smul_def]
    ring
  · have hc := congrArg (fun f : LaurentZ ↦ f.coeff (Multiplicative.ofAdd (1 : ℤ)))
      (DFunLike.congr_fun h laurentGen)
    rw [laurentAugFoxDeriv_apply, counit_laurentGen, map_one] at hc
    simp [coeff_laurentGen, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, ← ofAdd_zero] at hc

/-- Positive witness: `laurentAugFoxDeriv` is a nonzero right Fox derivative. -/
theorem isRightFoxDeriv_laurentAugFoxDeriv :
    IsRightFoxDeriv ℤ laurentAugFoxDeriv ∧ laurentAugFoxDeriv ≠ 0 :=
  ⟨fun a b ↦ by
    simp only [laurentAugFoxDeriv_apply, Bialgebra.counit_mul, map_mul, sub_mul, Algebra.smul_def]
    ring, isLeftFoxDeriv_laurentAugFoxDeriv.2⟩

/-- Negative witness: `LinearMap.id` is neither a left nor a right Fox derivative. -/
theorem not_isFoxDeriv_id_laurent :
    ¬ IsLeftFoxDeriv ℤ (LinearMap.id : LaurentZ →ₗ[ℤ] _) ∧
      ¬ IsRightFoxDeriv ℤ (LinearMap.id : LaurentZ →ₗ[ℤ] _) :=
  ⟨fun h ↦ by have h1 := h.map_one; simp at h1, fun h ↦ by have h1 := h.map_one; simp at h1⟩

/-- Nonzero skew-symmetric inner Fox pairing attached to `t - t⁻¹` on
`MonoidAlgebra ℤ (Multiplicative ℤ)`. -/
noncomputable def laurentSkewInnerFoxPairing : LaurentZ →ₗ[ℤ] LaurentZ →ₗ[ℤ] LaurentZ :=
  innerFoxPairing ℤ
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 -
      MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1)

@[simp, grind =] theorem laurentSkewInnerFoxPairing_apply (a b : LaurentZ) :
    laurentSkewInnerFoxPairing a b =
      (a - algebraMap ℤ LaurentZ (Coalgebra.counit a)) *
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 -
          MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1) *
        (b - algebraMap ℤ LaurentZ (Coalgebra.counit b)) := (rfl)

/-- Positive witness: `laurentSkewInnerFoxPairing` is a nonzero skew-symmetric Fox pairing. -/
theorem isSkewFoxPairing_laurentSkewInnerFoxPairing :
    IsSkewFoxPairing ℤ laurentSkewInnerFoxPairing ∧ laurentSkewInnerFoxPairing ≠ 0 := by
  have hS : Function.Involutive (HopfAlgebra.antipode ℤ (A := LaurentZ)) :=
    TauCeti.HopfAlgebra.antipode_antipode
  refine ⟨isSkewFoxPairing_innerFoxPairing ℤ hS ?_, fun h ↦ ?_⟩
  · simp [MonoidAlgebra.antipode_single, ← ofAdd_neg]
  · have hc := congrArg (fun f : LaurentZ ↦ f.coeff (Multiplicative.ofAdd (3 : ℤ)))
      (DFunLike.congr_fun (DFunLike.congr_fun h laurentGen) laurentGen)
    rw [laurentSkewInnerFoxPairing_apply, counit_laurentGen, map_one] at hc
    simp only [laurentGen, LinearMap.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      sub_mul, mul_sub, mul_one, one_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ← ofAdd_add, Equiv.apply_eq_iff_eq] at hc
    norm_num at hc

/-- Positive witness: the Massuyeau–Turaev double bracket of `laurentSkewInnerFoxPairing` is a
nonzero Van den Bergh double bracket. -/
theorem isDoubleBracket_foxDoubleBracket_laurentSkewInnerFoxPairing :
    IsDoubleBracket (foxDoubleBracket ℤ laurentSkewInnerFoxPairing) ∧
      foxDoubleBracket ℤ laurentSkewInnerFoxPairing ≠ 0 := by
  have hS : Function.Involutive (HopfAlgebra.antipode ℤ (A := LaurentZ)) :=
    TauCeti.HopfAlgebra.antipode_antipode
  refine ⟨isDoubleBracket_foxDoubleBracket ℤ hS isSkewFoxPairing_laurentSkewInnerFoxPairing.1,
    fun h ↦ isSkewFoxPairing_laurentSkewInnerFoxPairing.2 ?_⟩
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  rw [← counit_lTensor_foxDoubleBracket ℤ laurentSkewInnerFoxPairing a b, h]
  simp

/-- Separation witness: `innerFoxPairing ℤ 1` is a Fox pairing that is not skew-symmetric. -/
theorem isFoxPairing_not_skew_laurent :
    IsFoxPairing ℤ (innerFoxPairing ℤ (1 : LaurentZ)) ∧
      ¬ IsSkewFoxPairing ℤ (innerFoxPairing ℤ (1 : LaurentZ)) := by
  have hS : Function.Involutive (HopfAlgebra.antipode ℤ (A := LaurentZ)) :=
    TauCeti.HopfAlgebra.antipode_antipode
  refine ⟨isFoxPairing_innerFoxPairing ℤ 1, fun h ↦ ?_⟩
  have heq := h.2
  rw [foxPairingTranspose_innerFoxPairing ℤ hS 1, HopfAlgebra.antipode_one] at heq
  have hc := congrArg (fun f : LaurentZ ↦ f.coeff (Multiplicative.ofAdd (2 : ℤ)))
    (DFunLike.congr_fun (DFunLike.congr_fun heq laurentGen) laurentGen)
  rw [innerFoxPairing_apply, LinearMap.neg_apply, LinearMap.neg_apply, innerFoxPairing_apply,
    counit_laurentGen, map_one] at hc
  simp only [laurentGen, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, sub_mul, mul_sub, mul_one,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def, MonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, ← ofAdd_zero,
    ← ofAdd_add, Equiv.apply_eq_iff_eq] at hc
  norm_num at hc

/-- Negative witness: `LinearMap.mul ℤ` is not a Fox pairing. -/
theorem not_isFoxPairing_mul_laurent : ¬ IsFoxPairing ℤ (LinearMap.mul ℤ LaurentZ) := fun h ↦ by
  have h1 := h.map_one_left 1; simp at h1

end Witnesses

end TauCeti
