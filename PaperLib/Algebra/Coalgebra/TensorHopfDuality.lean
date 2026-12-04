/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.TensorCoalgebra.PrimitiveHopf.Bialgebra
public import PaperLib.LinearAlgebra.TensorCoalgebra.PrimitiveHopf.DualPairing
public import PaperLib.LinearAlgebra.TensorCoalgebra.ShuffleHopf

import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.LinearAlgebra.TensorProduct.Dual

/-!
# Graded Hopf Duality Between Primitive `TensorAlgebra` and Shuffle `ShuffleTensorWords`

Given a commutative semiring `R` and an `R`-module `M`, this module completes the graded bialgebra
and Hopf duality between the cocommutative primitive bialgebra `TensorAlgebra R (Module.Dual R M)`
($T_R(M^*)$) and the commutative shuffle bialgebra `TauCeti.ShuffleTensorWords R M`
($T^{\mathrm{sh}}_R(M)$).

It transports `dualPairingLinearMap` and `dualPairingAlgHom` to `TauCeti.ShuffleTensorWords R M`
along the coalgebra equivalence `PaperLib.ShuffleTensorWords.toShuffleCoalgEquiv`, proves
primitive-coproduct vs. shuffle-product duality via `TensorProduct.dualDistrib` using
convolution-algebra homomorphisms on the commutative bialgebra `TauCeti.ShuffleTensorWords R M`,
proves unsigned word-reversal and signed word-reversal Hopf antipode intertwining, and records
concrete integer non-vacuity witnesses on `Fin 2 → ℤ`. All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.ShuffleTensorWords.toShuffleCoalgEquiv`: canonical `R`-coalgebra equivalence
  `TensorWords R M ≃ₗc[R] ShuffleTensorWords R M`.
* `PaperLib.ShuffleTensorWords.dualPairingLinearMap`: graded dual pairing `R`-linear map on
  `ShuffleTensorWords R M`.
* `PaperLib.ShuffleTensorWords.dualPairingAlgHom`: graded dual pairing `R`-algebra homomorphism into
  the convolution dual `WithConv (Module.Dual R (ShuffleTensorWords R M))`.

## Main results

* `PaperLib.ShuffleTensorWords.dualPairingAlgHom_injective_of_projective_of_finite`,
  `PaperLib.ShuffleTensorWords.dualPairingAlgHom_injective_of_field`: injectivity for finitely
  generated projective modules and arbitrary vector spaces over a field.
* `PaperLib.ShuffleTensorWords.dualPairingLinearMap_mul'`,
  `PaperLib.ShuffleTensorWords.dualPairingLinearMap_mul`,
  `PaperLib.TensorWords.dualPairingLinearMap_lift_shuffleMul`,
  `PaperLib.TensorWords.dualPairingLinearMap_shuffleMul`: primitive-coproduct vs. shuffle-product
  duality.
* `PaperLib.TensorWords.dualPairingLinearMap_reverse`,
  `PaperLib.TensorWords.dualPairingLinearMap_antipode`,
  `PaperLib.TensorWords.dualPairingLinearMap_hopfAntipode`,
  `PaperLib.ShuffleTensorWords.dualPairingLinearMap_antipode`,
  `PaperLib.ShuffleTensorWords.dualPairingLinearMap_hopfAntipode`: unsigned word-reversal and
  signed word-reversal Hopf antipode intertwining.
* `PaperLib.ShuffleTensorWords.exists_dualPairingLinearMap_mul_ne_zero_int`,
  `PaperLib.ShuffleTensorWords.exists_dualPairingLinearMap_hopfAntipode_nontrivial_int`: concrete
  integer non-vacuity witnesses on `Fin 2 → ℤ`.

## References

* C. Reutenauer, *Free Lie Algebras*, Oxford University Press, 1993, Section 1.5,
  `doi:10.1093/oso/9780198536796.001.0001`.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph
  Series, vol. 29, American Mathematical Society, 2010, Chapter 2, `doi:10.1090/crmm/029`.
* J. W. Milnor and J. C. Moore, *On the structure of Hopf algebras*, Ann. of Math. (2) **81**
  (1965), 211–264, `doi:10.2307/1970615`.
* D. E. Radford, *Hopf Algebras*, Series on Knots and Everything, vol. 49, World Scientific, 2011,
  `doi:10.1142/8055`.

## Tags

Hopf algebra, bialgebra, tensor algebra, shuffle algebra, graded Hopf duality, antipode
-/

public section

open scoped DirectSum TensorProduct
open WithConv

namespace PaperLib.ShuffleTensorWords

open TauCeti (TensorWords ShuffleTensorWords ReducedTensorWords)
open TauCeti.ShuffleTensorWords (toShuffle comul_toShuffle)

section DualPairingSemiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Canonical `R`-coalgebra equivalence `TensorWords R M ≃ₗc[R] ShuffleTensorWords R M`
enhancing `ShuffleTensorWords.toShuffle R M`. -/
@[expose] noncomputable def toShuffleCoalgEquiv :
    TensorWords R M ≃ₗc[R] ShuffleTensorWords R M :=
  { toShuffle R M with
    counit_comp := rfl
    map_comp_comul := LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comul_toShuffle,
        TensorWords.comul_eq_deconcatenation] }

/-- Graded dual pairing `R`-linear map on `ShuffleTensorWords R M` transported from
`TensorWords.dualPairingLinearMap R M` along `(toShuffle R M).symm`. -/
@[expose] noncomputable def dualPairingLinearMap :
    TensorAlgebra R (Module.Dual R M) →ₗ[R] Module.Dual R (ShuffleTensorWords R M) :=
  (toShuffle R M).symm.toLinearMap.dualMap ∘ₗ TensorWords.dualPairingLinearMap R M

/-- Canonical graded dual pairing `R`-algebra homomorphism from
`TensorAlgebra R (Module.Dual R M)` into `WithConv (Module.Dual R (ShuffleTensorWords R M))`. -/
@[expose] noncomputable def dualPairingAlgHom :
    TensorAlgebra R (Module.Dual R M) →ₐ[R] WithConv (Module.Dual R (ShuffleTensorWords R M)) :=
  ((toShuffleCoalgEquiv R M).symm.toCoalgHom.convPrecomp).comp (TensorWords.dualPairingAlgHom R M)

variable {R M}

/-- Definitional underlying linear equivalence of `toShuffleCoalgEquiv R M`. -/
theorem toShuffleCoalgEquiv_def :
    (toShuffleCoalgEquiv R M : TensorWords R M ≃ₗ[R] ShuffleTensorWords R M) = toShuffle R M := rfl

/-- Pointwise evaluation of `toShuffleCoalgEquiv R M` coincides with `toShuffle R M`. -/
@[simp, grind =]
theorem toShuffleCoalgEquiv_apply (w : TensorWords R M) :
    toShuffleCoalgEquiv R M w = toShuffle R M w := rfl

/-- Inverse evaluation of `toShuffleCoalgEquiv R M` extracts the underlying tensor word
`x.ofShuffle`. -/
@[simp, grind =]
theorem toShuffleCoalgEquiv_symm_apply (x : ShuffleTensorWords R M) :
    (toShuffleCoalgEquiv R M).symm x = x.ofShuffle := rfl

/-- Definitional composition of `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M`. -/
theorem dualPairingLinearMap_def :
    dualPairingLinearMap R M =
      (toShuffle R M).symm.toLinearMap.dualMap ∘ₗ TensorWords.dualPairingLinearMap R M := rfl

/-- Definitional composition of `PaperLib.ShuffleTensorWords.dualPairingAlgHom R M`. -/
theorem dualPairingAlgHom_def :
    dualPairingAlgHom R M = ((toShuffleCoalgEquiv R M).symm.toCoalgHom.convPrecomp).comp
      (TensorWords.dualPairingAlgHom R M) := rfl

/-- Unwrapping `WithConv.ofConv` on `PaperLib.ShuffleTensorWords.dualPairingAlgHom R M X`
recovers `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M X`. -/
@[simp, grind =]
theorem ofConv_dualPairingAlgHom (X : TensorAlgebra R (Module.Dual R M)) :
    (dualPairingAlgHom R M X).ofConv = dualPairingLinearMap R M X := rfl

/-- Evaluating `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M X` on `toShuffle R M w`
recovers `TensorWords.dualPairingLinearMap R M X w`. -/
@[simp, grind =]
theorem dualPairingLinearMap_toShuffle (X : TensorAlgebra R (Module.Dual R M))
    (w : TensorWords R M) :
    dualPairingLinearMap R M X (toShuffle R M w) = TensorWords.dualPairingLinearMap R M X w := rfl

/-- Evaluating `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M X` on `u` unpacks
`u.ofShuffle`. -/
theorem dualPairingLinearMap_apply_ofShuffle (X : TensorAlgebra R (Module.Dual R M))
    (u : ShuffleTensorWords R M) :
    dualPairingLinearMap R M X u = TensorWords.dualPairingLinearMap R M X u.ofShuffle := rfl

/-- Evaluating `(dualPairingAlgHom R M X).ofConv` on `toShuffle R M w` recovers
`(TensorWords.dualPairingAlgHom R M X).ofConv w`. -/
@[grind =]
theorem dualPairingAlgHom_toShuffle (X : TensorAlgebra R (Module.Dual R M)) (w : TensorWords R M) :
    (dualPairingAlgHom R M X).ofConv (toShuffle R M w) =
      (TensorWords.dualPairingAlgHom R M X).ofConv w := rfl

/-- Evaluating `(dualPairingAlgHom R M X).ofConv` on `u` unpacks `u.ofShuffle`. -/
theorem dualPairingAlgHom_apply_ofShuffle (X : TensorAlgebra R (Module.Dual R M))
    (u : ShuffleTensorWords R M) :
    (dualPairingAlgHom R M X).ofConv u = (TensorWords.dualPairingAlgHom R M X).ofConv u.ofShuffle :=
  rfl

/-- Evaluating `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M 1` on `u` recovers
`Coalgebra.counit u`. -/
@[simp, grind =]
theorem dualPairingLinearMap_one_apply (u : ShuffleTensorWords R M) :
    dualPairingLinearMap R M 1 u = Coalgebra.counit (R := R) u :=
  TensorWords.dualPairingLinearMap_one_apply u.ofShuffle

/-- `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M 1` equals `Coalgebra.counit`. -/
theorem dualPairingLinearMap_one : dualPairingLinearMap R M 1 = Coalgebra.counit (R := R) :=
  LinearMap.ext dualPairingLinearMap_one_apply

/-- Evaluating `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M X` at `1` recovers
`Coalgebra.counit X`. -/
@[simp, grind =]
theorem dualPairingLinearMap_apply_one (X : TensorAlgebra R (Module.Dual R M)) :
    dualPairingLinearMap R M X 1 = Coalgebra.counit (R := R) X :=
  TensorWords.dualPairingLinearMap_apply_one X

/-- Evaluating `(PaperLib.ShuffleTensorWords.dualPairingAlgHom R M X).ofConv` at `1` recovers
`Coalgebra.counit X`. -/
theorem dualPairingAlgHom_apply_one (X : TensorAlgebra R (Module.Dual R M)) :
    (dualPairingAlgHom R M X).ofConv 1 = Coalgebra.counit (R := R) X :=
  dualPairingLinearMap_apply_one X

/-- `PaperLib.ShuffleTensorWords.dualPairingLinearMap` intertwines concatenation with
deconcatenation convolution on `WithConv (Module.Dual R (ShuffleTensorWords R M))`. -/
theorem toConv_dualPairingLinearMap_mul (X Y : TensorAlgebra R (Module.Dual R M)) :
    toConv (dualPairingLinearMap R M (X * Y)) =
      toConv (dualPairingLinearMap R M X) * toConv (dualPairingLinearMap R M Y) :=
  map_mul (dualPairingAlgHom R M) X Y

/-- When `M` is finitely generated projective over `R`,
`PaperLib.ShuffleTensorWords.dualPairingAlgHom R M` is injective. -/
theorem dualPairingAlgHom_injective_of_projective_of_finite
    [Module.Projective R M] [Module.Finite R M] :
    Function.Injective (dualPairingAlgHom R M) :=
  (CoalgHom.convPrecomp_injective (toShuffleCoalgEquiv R M).symm.surjective).comp
    TensorWords.dualPairingAlgHom_injective_of_projective_of_finite

/-- When `M` is finitely generated projective over `R`,
`PaperLib.ShuffleTensorWords.dualPairingLinearMap R M` is injective. -/
theorem dualPairingLinearMap_injective_of_projective_of_finite
    [Module.Projective R M] [Module.Finite R M] : Function.Injective (dualPairingLinearMap R M) :=
  fun _ _ h ↦ dualPairingAlgHom_injective_of_projective_of_finite (WithConv.ext h)

end DualPairingSemiring

section DualPairingField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over any field `K` and any `K`-vector space `V` (of arbitrary, possibly infinite dimension),
`PaperLib.ShuffleTensorWords.dualPairingAlgHom K V` is injective. -/
theorem dualPairingAlgHom_injective_of_field :
    Function.Injective (dualPairingAlgHom K V) :=
  (CoalgHom.convPrecomp_injective (toShuffleCoalgEquiv K V).symm.surjective).comp
    TensorWords.dualPairingAlgHom_injective_of_field

/-- Over any field `K` and any `K`-vector space `V`,
`PaperLib.ShuffleTensorWords.dualPairingLinearMap K V` is injective. -/
theorem dualPairingLinearMap_injective_of_field : Function.Injective (dualPairingLinearMap K V) :=
  fun _ _ h ↦ dualPairingAlgHom_injective_of_field (WithConv.ext h)

end DualPairingField

section ShufflePrimitiveDuality

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private theorem mulTensor_one_one (C D : Type*)
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D] :
    WithConv.mulTensor (1 : WithConv (Module.Dual R C)) (1 : WithConv (Module.Dual R D)) = 1 :=
  WithConv.ext <| TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]

private noncomputable def exteriorConvAlgHom (C D : Type*)
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D] :
    WithConv (Module.Dual R C) ⊗[R] WithConv (Module.Dual R D) →ₐ[R]
      WithConv (Module.Dual R (C ⊗[R] D)) :=
  Algebra.TensorProduct.lift
    { toFun := fun s ↦ WithConv.mulTensor s 1, map_one' := mulTensor_one_one C D,
      map_mul' := fun _ _ ↦ by rw [WithConv.mulTensor_convMul, one_mul],
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp,
      commutes' := fun _ ↦ by rw [Algebra.algebraMap_eq_smul_one, WithConv.mulTensor_smul_left,
        mulTensor_one_one, Algebra.algebraMap_eq_smul_one] }
    { toFun := fun t ↦ WithConv.mulTensor 1 t, map_one' := mulTensor_one_one C D,
      map_mul' := fun _ _ ↦ by rw [WithConv.mulTensor_convMul, one_mul],
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp,
      commutes' := fun _ ↦ by rw [Algebra.algebraMap_eq_smul_one, WithConv.mulTensor_smul_right,
        mulTensor_one_one, Algebra.algebraMap_eq_smul_one] }
    fun s t ↦ by
      change Commute (WithConv.mulTensor s 1) (WithConv.mulTensor 1 t)
      rw [Commute, SemiconjBy, WithConv.mulTensor_convMul, WithConv.mulTensor_convMul,
        mul_one, one_mul, mul_one, one_mul]

private theorem ofConv_exteriorConvAlgHom_eq {C D : Type*}
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (w : WithConv (Module.Dual R C) ⊗[R] WithConv (Module.Dual R D)) :
    (exteriorConvAlgHom C D w).ofConv = TensorProduct.dualDistrib R C D
      (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R C)).toLinearMap
        (WithConv.linearEquiv R (Module.Dual R D)).toLinearMap w) := by
  suffices h : (WithConv.linearEquiv R (Module.Dual R (C ⊗[R] D))).toLinearMap ∘ₗ
        (exteriorConvAlgHom C D).toLinearMap =
      TensorProduct.dualDistrib R C D ∘ₗ
        TensorProduct.map (WithConv.linearEquiv R (Module.Dual R C)).toLinearMap
          (WithConv.linearEquiv R (Module.Dual R D)).toLinearMap from LinearMap.congr_fun h w
  refine TensorProduct.ext' fun s t ↦ TensorProduct.ext' fun c d ↦ ?_
  change ((WithConv.mulTensor s 1 * WithConv.mulTensor 1 t).ofConv) (c ⊗ₜ[R] d) =
    s.ofConv c * t.ofConv d
  rw [WithConv.mulTensor_convMul, mul_one, one_mul, WithConv.mulTensor_apply_tmul]

private theorem dualPairingLinearMap_ι_shuffleMul_pure (f : Module.Dual R M)
    (p q : ℕ) (x : Fin p → M) (y : Fin q → M) :
    TensorWords.dualPairingLinearMap R M (TensorAlgebra.ι R f)
        (TensorWords.shuffleMul R M (TensorWords.of R M p (PiTensorProduct.tprod R x))
          (TensorWords.of R M q (PiTensorProduct.tprod R y))) =
      TensorWords.dualPairingLinearMap R M (TensorAlgebra.ι R f)
          (TensorWords.of R M p (PiTensorProduct.tprod R x)) *
        TensorWords.counit R M (TensorWords.of R M q (PiTensorProduct.tprod R y)) +
      TensorWords.counit R M (TensorWords.of R M p (PiTensorProduct.tprod R x)) *
        TensorWords.dualPairingLinearMap R M (TensorAlgebra.ι R f)
          (TensorWords.of R M q (PiTensorProduct.tprod R y)) := by
  have hzero (g : Fin 0 → M) : TensorWords.of R M 0 (PiTensorProduct.tprod R g) = 1 :=
    TensorWords.one_eq_of_zero R M ▸ TensorWords.of_tprod_congr R M fun i ↦ i.elim0
  rcases p with _ | p
  · rw [hzero x, TensorWords.one_shuffleMul, TensorWords.counit_one, one_mul,
      TensorWords.dualPairingLinearMap_apply_one, TensorAlgebra.counit_ι, zero_mul, zero_add]
  · rcases q with _ | q
    · rw [hzero y, TensorWords.shuffleMul_one, TensorWords.counit_one, mul_one,
        TensorWords.dualPairingLinearMap_apply_one, TensorAlgebra.counit_ι, mul_zero, add_zero]
    · rw [TensorWords.counit_of_of_ne_zero R M (Nat.succ_ne_zero p),
        TensorWords.counit_of_of_ne_zero R M (Nat.succ_ne_zero q), mul_zero, zero_mul, add_zero]
      obtain ⟨z, hz⟩ := ReducedTensorWords.totalMul_freeZinbielAlgebra_of_mem_range_of
        ⟨p + 1, Nat.succ_pos p⟩ ⟨q + 1, Nat.succ_pos q⟩
        (PiTensorProduct.tprod R x) (PiTensorProduct.tprod R y)
      have htot : TensorWords.shuffleMul R M
            (TensorWords.of R M (p + 1) (PiTensorProduct.tprod R x))
            (TensorWords.of R M (q + 1) (PiTensorProduct.tprod R y)) =
          TensorWords.of R M ((p + 1) + (q + 1)) z := by
        rw [← TensorWords.reducedInclusion_of R M ⟨p + 1, Nat.succ_pos p⟩,
          ← TensorWords.reducedInclusion_of R M ⟨q + 1, Nat.succ_pos q⟩,
          TensorWords.shuffleMul_reducedInclusion, ← ReducedTensorWords.freeZinbielAlgebra_prec,
          ← ZinbielAlgebra.totalMul_apply, ← hz, TensorWords.reducedInclusion_of]
      have hι : TensorAlgebra.ι R f = TensorAlgebra.tprod R (Module.Dual R M) 1 (fun _ ↦ f) := by
        simp [TensorAlgebra.tprod_apply]
      rw [htot, TensorWords.dualPairingLinearMap_apply_of, hι,
        TensorAlgebra.tensorPowerProjection_tprod, dite_eq_right (by omega), map_zero,
        LinearMap.zero_apply]

/-- Tensor-square form of primitive-coproduct vs. shuffle-product duality on
`ShuffleTensorWords R M`: for any `X : TensorAlgebra R (Module.Dual R M)` and any tensor
`z : ShuffleTensorWords R M ⊗[R] ShuffleTensorWords R M`, evaluating `dualPairingLinearMap R M X`
on `LinearMap.mul' R (ShuffleTensorWords R M) z` equals the `TensorProduct.dualDistrib` contraction
of `(Φ ⊗ Φ)(Δ_prim(X))` against `z`. -/
theorem dualPairingLinearMap_mul' (X : TensorAlgebra R (Module.Dual R M))
    (z : ShuffleTensorWords R M ⊗[R] ShuffleTensorWords R M) :
    dualPairingLinearMap R M X (LinearMap.mul' R (ShuffleTensorWords R M) z) =
      TensorProduct.dualDistrib R (ShuffleTensorWords R M) (ShuffleTensorWords R M)
        (TensorProduct.map (dualPairingLinearMap R M) (dualPairingLinearMap R M)
          (Coalgebra.comul (R := R) X)) z := by
  let Θ := ((Bialgebra.mulCoalgHom R (ShuffleTensorWords R M)).convPrecomp).comp
    (dualPairingAlgHom R M)
  let Ξ := (exteriorConvAlgHom (ShuffleTensorWords R M) (ShuffleTensorWords R M)).comp
    ((Algebra.TensorProduct.map (dualPairingAlgHom R M) (dualPairingAlgHom R M)).comp
      (Bialgebra.comulAlgHom R (TensorAlgebra R (Module.Dual R M))))
  have hΞ_eq (Y : TensorAlgebra R (Module.Dual R M)) :
      (Ξ Y).ofConv = TensorProduct.dualDistrib R (ShuffleTensorWords R M) (ShuffleTensorWords R M)
        (TensorProduct.map (dualPairingLinearMap R M) (dualPairingLinearMap R M)
          (Coalgebra.comul (R := R) Y)) := by
    dsimp only [Ξ, AlgHom.comp_apply]; rw [ofConv_exteriorConvAlgHom_eq]; congr 1
    have hmap : TensorProduct.map
          (WithConv.linearEquiv R (Module.Dual R (ShuffleTensorWords R M))).toLinearMap
          (WithConv.linearEquiv R (Module.Dual R (ShuffleTensorWords R M))).toLinearMap ∘ₗ
        (Algebra.TensorProduct.map (dualPairingAlgHom R M) (dualPairingAlgHom R M)).toLinearMap =
      TensorProduct.map (dualPairingLinearMap R M) (dualPairingLinearMap R M) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    exact LinearMap.congr_fun hmap (Coalgebra.comul (R := R) Y)
  have hΘΞ : Θ = Ξ := by
    apply TensorAlgebra.hom_ext; apply LinearMap.ext; intro f; apply WithConv.ext
    refine TensorProduct.ext' fun u v ↦ ?_
    change dualPairingLinearMap R M (TensorAlgebra.ι R f) (u * v) =
      (Ξ (TensorAlgebra.ι R f)).ofConv (u ⊗ₜ[R] v)
    rw [hΞ_eq, TensorAlgebra.comul_ι, map_add, map_add, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply,
      TensorProduct.dualDistrib_apply, dualPairingLinearMap_one_apply,
      dualPairingLinearMap_one_apply]
    let φ := TensorWords.dualPairingLinearMap R M (TensorAlgebra.ι R f)
    let ε := TensorWords.counit R M
    have hF : (TensorWords.shuffleMul R M).compr₂ φ =
        (LinearMap.mul R R ∘ₗ φ).compl₂ ε + (LinearMap.mul R R ∘ₗ ε).compl₂ φ :=
      TensorWords.linearMap_ext R M fun p x ↦
        TensorWords.linearMap_ext R M fun q y ↦ dualPairingLinearMap_ι_shuffleMul_pure f p q x y
    exact LinearMap.congr_fun (LinearMap.congr_fun hF u.ofShuffle) v.ofShuffle
  have hX := DFunLike.congr_fun (congrArg WithConv.ofConv (AlgHom.congr_fun hΘΞ X)) z
  rwa [hΞ_eq] at hX

/-- Primitive comultiplication vs. shuffle multiplication on `ShuffleTensorWords R M`: for all
`X : TensorAlgebra R (Module.Dual R M)` and `u, v : ShuffleTensorWords R M`,
`Φ(X)(u * v) = ((Φ ⊗ Φ)(Δ_prim(X)))(u ⊗ v)`. -/
theorem dualPairingLinearMap_mul (X : TensorAlgebra R (Module.Dual R M))
    (u v : ShuffleTensorWords R M) :
    dualPairingLinearMap R M X (u * v) =
      TensorProduct.dualDistrib R (ShuffleTensorWords R M) (ShuffleTensorWords R M)
        (TensorProduct.map (dualPairingLinearMap R M) (dualPairingLinearMap R M)
          (Coalgebra.comul (R := R) X)) (u ⊗ₜ[R] v) :=
  dualPairingLinearMap_mul' X (u ⊗ₜ[R] v)

end ShufflePrimitiveDuality

end PaperLib.ShuffleTensorWords

namespace PaperLib.TensorWords

open TauCeti (TensorWords)
open TauCeti.TensorWords (dualPairingLinearMap shuffleMul reverse antipode linearMap_ext
  reverse_of dualPairingLinearMap_apply_of antipode_of of_tprod_congr reverse_reverse)

section ShufflePrimitiveDuality

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Tensor-square form of primitive-coproduct vs. shuffle-product duality on `TensorWords R M`:
for any `X : TensorAlgebra R (Module.Dual R M)` and `z : TensorWords R M ⊗[R] TensorWords R M`,
evaluating `dualPairingLinearMap R M X` on `TensorProduct.lift (shuffleMul R M) z` equals the
`TensorProduct.dualDistrib` contraction of `(Φ ⊗ Φ)(Δ_prim(X))` against `z`. -/
theorem dualPairingLinearMap_lift_shuffleMul (X : TensorAlgebra R (Module.Dual R M))
    (z : TensorWords R M ⊗[R] TensorWords R M) :
    dualPairingLinearMap R M X (TensorProduct.lift (shuffleMul R M) z) =
      TensorProduct.dualDistrib R (TensorWords R M) (TensorWords R M)
        (TensorProduct.map (dualPairingLinearMap R M) (dualPairingLinearMap R M)
          (Coalgebra.comul (R := R) X)) z := by
  let sMap := (TauCeti.ShuffleTensorWords.toShuffle R M).toLinearMap
  have heq : sMap ∘ₗ TensorProduct.lift (shuffleMul R M) =
      LinearMap.mul' R (TauCeti.ShuffleTensorWords R M) ∘ₗ TensorProduct.map sMap sMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hmul : TauCeti.ShuffleTensorWords.toShuffle R M (TensorProduct.lift (shuffleMul R M) z) =
      LinearMap.mul' R (TauCeti.ShuffleTensorWords R M) (TensorProduct.map sMap sMap z) :=
    LinearMap.congr_fun heq z
  have hshuf :=
    PaperLib.ShuffleTensorWords.dualPairingLinearMap_mul' X (TensorProduct.map sMap sMap z)
  rw [← hmul, PaperLib.ShuffleTensorWords.dualPairingLinearMap_toShuffle] at hshuf
  have hnat := DFunLike.congr_fun
    (LinearMap.congr_fun (LinearMap.dualDistrib_comp_map_dualMap sMap sMap)
      (TensorProduct.map (PaperLib.ShuffleTensorWords.dualPairingLinearMap R M)
        (PaperLib.ShuffleTensorWords.dualPairingLinearMap R M) (Coalgebra.comul (R := R) X))) z
  have hmap : TensorProduct.map sMap.dualMap sMap.dualMap
      (TensorProduct.map (PaperLib.ShuffleTensorWords.dualPairingLinearMap R M)
        (PaperLib.ShuffleTensorWords.dualPairingLinearMap R M) (Coalgebra.comul (R := R) X)) =
    TensorProduct.map (dualPairingLinearMap R M) (dualPairingLinearMap R M)
      (Coalgebra.comul (R := R) X) := by rw [TensorProduct.map_map]; rfl
  simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, hmap] at hnat
  exact hshuf.trans hnat.symm

/-- Primitive comultiplication vs. shuffle multiplication on `TensorWords R M`: for all
`X : TensorAlgebra R (Module.Dual R M)` and `u, v : TensorWords R M`,
`Φ(X)(u ⊔ v) = ((Φ ⊗ Φ)(Δ_prim(X)))(u ⊗ v)`. -/
theorem dualPairingLinearMap_shuffleMul (X : TensorAlgebra R (Module.Dual R M))
    (u v : TensorWords R M) :
    dualPairingLinearMap R M X (shuffleMul R M u v) =
      TensorProduct.dualDistrib R (TensorWords R M) (TensorWords R M)
        (TensorProduct.map (dualPairingLinearMap R M) (dualPairingLinearMap R M)
          (Coalgebra.comul (R := R) X)) (u ⊗ₜ[R] v) :=
  dualPairingLinearMap_lift_shuffleMul X (u ⊗ₜ[R] v)

end ShufflePrimitiveDuality

section ReversalDuality

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Over any commutative semiring `R`, `TensorWords.dualPairingLinearMap R M` intertwines unsigned
word reversal `TensorAlgebra.reverse` on `TensorAlgebra R (Module.Dual R M)` with unsigned word
reversal `TensorWords.reverse R M` on `TensorWords R M`. -/
theorem dualPairingLinearMap_reverse (X : TensorAlgebra R (Module.Dual R M))
    (w : TensorWords R M) :
    dualPairingLinearMap R M (TensorAlgebra.reverse X) w =
      dualPairingLinearMap R M X (reverse R M w) := by
  suffices h : dualPairingLinearMap R M (TensorAlgebra.reverse X) =
      (reverse R M).toLinearMap.dualMap (dualPairingLinearMap R M X) from DFunLike.congr_fun h w
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.dualMap_apply, LinearEquiv.coe_coe, reverse_of,
    dualPairingLinearMap_apply_of, dualPairingLinearMap_apply_of,
    TensorAlgebra.tensorPowerProjection_reverse]
  suffices hp : TensorPower.pairingDual R M n ∘ₗ
        (PiTensorProduct.reindex R (fun _ : Fin n ↦ Module.Dual R M) Fin.revPerm).toLinearMap =
      (PiTensorProduct.reindex R (fun _ : Fin n ↦ M) Fin.revPerm).toLinearMap.dualMap ∘ₗ
        TensorPower.pairingDual R M n from
    DFunLike.congr_fun (LinearMap.congr_fun hp (TensorAlgebra.tensorPowerProjection n X))
      (PiTensorProduct.tprod R x)
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro g
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro y
  change TensorPower.pairingDual R M n
      (PiTensorProduct.reindex R (fun _ : Fin n ↦ Module.Dual R M) Fin.revPerm
        (PiTensorProduct.tprod R g)) (PiTensorProduct.tprod R y) =
    TensorPower.pairingDual R M n (PiTensorProduct.tprod R g)
      (PiTensorProduct.reindex R (fun _ : Fin n ↦ M) Fin.revPerm (PiTensorProduct.tprod R y))
  simp only [PiTensorProduct.reindex_tprod, TensorPower.pairingDual_tprod_tprod, Fin.revPerm_symm]
  exact (Finset.prod_congr rfl fun i _ ↦
    congrArg (g (Fin.revPerm i)) (congrArg y (Fin.rev_rev i).symm)).trans
      (Equiv.prod_comp Fin.revPerm fun i : Fin n ↦ g i (y (Fin.revPerm i)))

end ReversalDuality

section AntipodeDuality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over any commutative ring `R`, `TensorWords.dualPairingLinearMap R M` intertwines the signed
word-reversal antipode `TensorAlgebra.antipode` on `TensorAlgebra R (Module.Dual R M)` with the
signed word-reversal antipode `TensorWords.antipode R M` on `TensorWords R M`. -/
theorem dualPairingLinearMap_antipode (X : TensorAlgebra R (Module.Dual R M))
    (w : TensorWords R M) :
    dualPairingLinearMap R M (TensorAlgebra.antipode X) w =
      dualPairingLinearMap R M X (antipode R M w) := by
  rw [TensorAlgebra.antipode_apply_eq_reverse_involute, dualPairingLinearMap_reverse]
  have hext : dualPairingLinearMap R M (TensorAlgebra.involute X) =
      (antipode R M ∘ₗ (reverse R M).toLinearMap).dualMap (dualPairingLinearMap R M X) := by
    refine linearMap_ext R M fun n x ↦ ?_
    rw [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, reverse_of,
      antipode_of, PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod,
      dualPairingLinearMap_apply_of, TensorAlgebra.tensorPowerProjection_involute,
      map_smul, LinearMap.smul_apply, map_smul, ← dualPairingLinearMap_apply_of]
    refine congrArg ((-1 : R) ^ n • dualPairingLinearMap R M X ·) (of_tprod_congr R M fun i ↦ ?_)
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev]
  simpa only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    reverse_reverse] using DFunLike.congr_fun hext (reverse R M w)

/-- Over any commutative ring `R`, `TensorWords.dualPairingLinearMap R M` intertwines
`HopfAlgebra.antipode R` on `TensorAlgebra R (Module.Dual R M)` with `TensorWords.antipode R M`. -/
theorem dualPairingLinearMap_hopfAntipode (X : TensorAlgebra R (Module.Dual R M))
    (w : TensorWords R M) :
    dualPairingLinearMap R M (HopfAlgebra.antipode R X) w =
      dualPairingLinearMap R M X (antipode R M w) :=
  dualPairingLinearMap_antipode X w

end AntipodeDuality

end PaperLib.TensorWords

namespace PaperLib.ShuffleTensorWords

open TauCeti (ShuffleTensorWords)
open TauCeti.ShuffleTensorWords (toShuffle antipode hopfAlgebra_antipode_eq)

section AntipodeDuality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over any commutative ring `R`, `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M`
intertwines `TensorAlgebra.antipode` with `ShuffleTensorWords.antipode R M`. -/
theorem dualPairingLinearMap_antipode (X : TensorAlgebra R (Module.Dual R M))
    (w : ShuffleTensorWords R M) :
    dualPairingLinearMap R M (TensorAlgebra.antipode X) w =
      dualPairingLinearMap R M X (antipode R M w) :=
  PaperLib.TensorWords.dualPairingLinearMap_antipode X w.ofShuffle

/-- Over any commutative ring `R`, `PaperLib.ShuffleTensorWords.dualPairingLinearMap R M`
intertwines the canonical `HopfAlgebra.antipode R` on `TensorAlgebra R (Module.Dual R M)` with the
canonical `HopfAlgebra.antipode R` on `ShuffleTensorWords R M`. -/
theorem dualPairingLinearMap_hopfAntipode (X : TensorAlgebra R (Module.Dual R M))
    (w : ShuffleTensorWords R M) :
    dualPairingLinearMap R M (HopfAlgebra.antipode R X) w =
      dualPairingLinearMap R M X (HopfAlgebra.antipode R w) := by
  rw [TensorAlgebra.hopfAlgebraAntipode_eq, hopfAlgebra_antipode_eq]
  exact dualPairingLinearMap_antipode X w

end AntipodeDuality

section Witnesses

/-- Concrete integer non-vacuity witness on `M = Fin 2 → ℤ` for primitive-shuffle duality:
there exist `X` and `u, v` such that `dualPairingLinearMap ℤ (Fin 2 → ℤ) X (u * v)` and the
`TensorProduct.dualDistrib` contraction of `(Φ ⊗ Φ)(Δ_prim(X))` on `u ⊗ₜ v` both equal `1 ≠ 0`. -/
theorem exists_dualPairingLinearMap_mul_ne_zero_int :
    ∃ (X : TensorAlgebra ℤ (Module.Dual ℤ (Fin 2 → ℤ)))
      (u v : ShuffleTensorWords ℤ (Fin 2 → ℤ)),
      dualPairingLinearMap ℤ (Fin 2 → ℤ) X (u * v) =
        TensorProduct.dualDistrib ℤ
          (ShuffleTensorWords ℤ (Fin 2 → ℤ)) (ShuffleTensorWords ℤ (Fin 2 → ℤ))
          (TensorProduct.map (dualPairingLinearMap ℤ (Fin 2 → ℤ))
            (dualPairingLinearMap ℤ (Fin 2 → ℤ)) (Coalgebra.comul (R := ℤ) X)) (u ⊗ₜ[ℤ] v) ∧
      dualPairingLinearMap ℤ (Fin 2 → ℤ) X (u * v) ≠ 0 := by
  let M := Fin 2 → ℤ
  let φ₀ : Module.Dual ℤ M := LinearMap.proj 0
  let φ₁ : Module.Dual ℤ M := LinearMap.proj 1
  let X : TensorAlgebra ℤ (Module.Dual ℤ M) := TensorAlgebra.ι ℤ φ₀ * TensorAlgebra.ι ℤ φ₁
  let e₀ : M := fun i ↦ if i = 0 then 1 else 0
  let e₁ : M := fun i ↦ if i = 1 then 1 else 0
  let u := toShuffle ℤ M (TauCeti.TensorWords.of ℤ M 1 (PiTensorProduct.tprod ℤ fun _ ↦ e₀))
  let v := toShuffle ℤ M (TauCeti.TensorWords.of ℤ M 1 (PiTensorProduct.tprod ℤ fun _ ↦ e₁))
  refine ⟨X, u, v, dualPairingLinearMap_mul X u v, ?_⟩
  have hΔ : Coalgebra.comul (R := ℤ) X =
      X ⊗ₜ[ℤ] 1 + TensorAlgebra.ι ℤ φ₀ ⊗ₜ[ℤ] TensorAlgebra.ι ℤ φ₁ +
        TensorAlgebra.ι ℤ φ₁ ⊗ₜ[ℤ] TensorAlgebra.ι ℤ φ₀ + 1 ⊗ₜ[ℤ] X := by
    dsimp only [X]; rw [Bialgebra.comul_mul, TensorAlgebra.comul_ι, TensorAlgebra.comul_ι]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]; abel
  have hεu : Coalgebra.counit (R := ℤ) u = 0 :=
    TauCeti.TensorWords.counit_of_of_ne_zero ℤ M Nat.one_ne_zero _
  have hεv : Coalgebra.counit (R := ℤ) v = 0 :=
    TauCeti.TensorWords.counit_of_of_ne_zero ℤ M Nat.one_ne_zero _
  rw [dualPairingLinearMap_mul, hΔ]
  simp only [map_add, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply,
    dualPairingLinearMap_one_apply, hεu, hεv, mul_zero, zero_mul, add_zero, zero_add]
  dsimp only [u, v, M]
  simp only [dualPairingLinearMap_toShuffle,
    TauCeti.TensorWords.dualPairingLinearMap_ι_apply_of_one_tprod,
    φ₀, φ₁, e₀, e₁, LinearMap.proj_apply]
  decide

/-- Concrete integer non-vacuity witness on `M = Fin 2 → ℤ` for antipode intertwining:
there exist `X` and `w` such that `HopfAlgebra.antipode ℤ X ≠ X`, `HopfAlgebra.antipode ℤ w ≠ w`,
both sides of `dualPairingLinearMap_hopfAntipode` evaluate to `1 ≠ 0`, and
`dualPairingLinearMap ℤ (Fin 2 → ℤ) X w = 0`. -/
theorem exists_dualPairingLinearMap_hopfAntipode_nontrivial_int :
    ∃ (X : TensorAlgebra ℤ (Module.Dual ℤ (Fin 2 → ℤ)))
      (w : ShuffleTensorWords ℤ (Fin 2 → ℤ)),
      HopfAlgebra.antipode ℤ X ≠ X ∧ HopfAlgebra.antipode ℤ w ≠ w ∧
      dualPairingLinearMap ℤ (Fin 2 → ℤ) (HopfAlgebra.antipode ℤ X) w =
        dualPairingLinearMap ℤ (Fin 2 → ℤ) X (HopfAlgebra.antipode ℤ w) ∧
      dualPairingLinearMap ℤ (Fin 2 → ℤ) (HopfAlgebra.antipode ℤ X) w ≠ 0 ∧
      dualPairingLinearMap ℤ (Fin 2 → ℤ) X w = 0 := by
  let M := Fin 2 → ℤ
  let φ₀ : Module.Dual ℤ M := LinearMap.proj 0
  let φ₁ : Module.Dual ℤ M := LinearMap.proj 1
  let X : TensorAlgebra ℤ (Module.Dual ℤ M) := TensorAlgebra.ι ℤ φ₀ * TensorAlgebra.ι ℤ φ₁
  let e₀ : M := fun i ↦ if i = 0 then 1 else 0
  let e₁ : M := fun i ↦ if i = 1 then 1 else 0
  let w := toShuffle ℤ M (TauCeti.TensorWords.of ℤ M 2 (PiTensorProduct.tprod ℤ ![e₁, e₀]))
  have hX : X = TensorAlgebra.tprod ℤ (Module.Dual ℤ M) 2 ![φ₀, φ₁] :=
    by simp [X, TensorAlgebra.tprod_apply]
  have hSX : HopfAlgebra.antipode ℤ X =
      TensorAlgebra.tprod ℤ (Module.Dual ℤ M) 2 ![φ₁, φ₀] := by
    rw [TensorAlgebra.hopfAlgebraAntipode_eq]; dsimp only [X]
    rw [TensorAlgebra.antipode_mul, TensorAlgebra.antipode_ι, TensorAlgebra.antipode_ι, neg_mul_neg]
    simp [TensorAlgebra.tprod_apply]
  have heval_zero : dualPairingLinearMap ℤ M X w = 0 := by
    rw [hX]; dsimp only [w]
    rw [dualPairingLinearMap_toShuffle,
      TauCeti.TensorWords.dualPairingLinearMap_tprod_apply_of_tprod_self, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, φ₀, φ₁, e₀, e₁]; decide
  have heval_one : dualPairingLinearMap ℤ M (HopfAlgebra.antipode ℤ X) w = 1 := by
    rw [hSX]; dsimp only [w]
    rw [dualPairingLinearMap_toShuffle,
      TauCeti.TensorWords.dualPairingLinearMap_tprod_apply_of_tprod_self, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, φ₀, φ₁, e₀, e₁]; decide
  refine ⟨X, w, ?_, ?_, dualPairingLinearMap_hopfAntipode X w, heval_one ▸ one_ne_zero, heval_zero⟩
  · intro hEq; have h := congrArg (dualPairingLinearMap ℤ M · w) hEq
    rw [heval_one, heval_zero] at h; exact one_ne_zero h
  · intro hEq; have h := congrArg (dualPairingLinearMap ℤ M X) hEq
    rw [← dualPairingLinearMap_hopfAntipode, heval_one, heval_zero] at h; exact one_ne_zero h

end Witnesses

end PaperLib.ShuffleTensorWords
