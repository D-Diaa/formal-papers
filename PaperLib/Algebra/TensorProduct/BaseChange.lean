/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.TensorProduct.CommonOverfield

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Symmetric Monoidal Coherence, Opposite Algebras, and Common Overfields in Base Change

This module extends `TauCeti.Algebra.TensorProduct.BaseChange` and
`TauCeti.Algebra.TensorProduct.CommonOverfield` to establish the strong symmetric monoidal
coherence of noncommutative scalar extension `A ↦ L ⊗[K] A`, an explicit `L`-linear section and
surjectivity (contrasted with non-injectivity over higher-rank bases) for the scalar multiplication
homomorphism `TauCeti.Algebra.mulBaseChange`, simultaneous compatibility of scalar extension with
opposite algebras across binary tensor products and scalar towers, three-stage scalar-tower
associativity, and symmetric embeddings together with descent of nontriviality, reducedness, and
absence of zero divisors from a common overfield of two field extensions.

Throughout, the associative unital algebras being base-changed need not be commutative. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.mulBaseChangeSection`: the canonical `L`-linear section
  `L ⊗[K] (A ⊗[K] B) →ₗ[L] (L ⊗[K] A) ⊗[K] (L ⊗[K] B)` of `TauCeti.Algebra.mulBaseChange`.
* `PaperLib.Algebra.TensorProduct.CommonOverfield.left`: the canonical `k`-algebra embedding of the
  first field extension `K` into the common overfield `d.Ω`.
* `PaperLib.Algebra.TensorProduct.CommonOverfield.leftMap`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.leftScalarMap`, and
  `PaperLib.Algebra.TensorProduct.CommonOverfield.rightScalarMap`: left- and right-factor scalar
  extensions along the embeddings of `K` and `L` into `d.Ω`.

## Main results

* `PaperLib.Algebra.TensorProduct.map_comp_baseChangeTensorAlgEquiv` and
  `PaperLib.Algebra.TensorProduct.baseChangeTensorAlgEquiv_trans_congr`: naturality of
  `baseChangeTensorAlgEquiv` along pairs of `K`-algebra homomorphisms and equivalences.
* `PaperLib.Algebra.TensorProduct.comm_comp_baseChangeTensorAlgEquiv` and
  `PaperLib.Algebra.TensorProduct.baseChangeTensorAlgEquiv_trans_comm`: braiding coherence of
  `baseChangeTensorAlgEquiv`.
* `PaperLib.Algebra.TensorProduct.lid_comp_map_rid_comp_baseChangeTensorAlgEquiv`,
  `PaperLib.Algebra.TensorProduct.baseChangeTensorAlgEquiv_trans_congr_rid_trans_lid`,
  `PaperLib.Algebra.TensorProduct.rid_comp_map_rid_comp_baseChangeTensorAlgEquiv`, and
  `PaperLib.Algebra.TensorProduct.baseChangeTensorAlgEquiv_trans_congr_refl_rid_trans_rid`: left
  and right unitor coherences of `baseChangeTensorAlgEquiv`.
* `PaperLib.Algebra.TensorProduct.assoc_comp_baseChangeTensorAlgEquiv` and
  `PaperLib.Algebra.TensorProduct.baseChangeTensorAlgEquiv_trans_assoc`: monoidal associator
  coherence of `baseChangeTensorAlgEquiv`.
* `PaperLib.Algebra.baseChangeTensorAlgEquiv_comp_mulBaseChange`,
  `PaperLib.Algebra.mulBaseChange_mulBaseChangeSection`,
  `PaperLib.Algebra.mulBaseChange_surjective`, `PaperLib.Algebra.map_comm_comp_mulBaseChange`,
  `PaperLib.Algebra.mulBaseChange_comm_apply`, `PaperLib.Algebra.mulBaseChange_self_bijective`,
  `PaperLib.Algebra.mulBaseChange_rat_matrix_bijective`,
  `PaperLib.Algebra.mulBaseChange_ratProd_matrix_surjective`, and
  `PaperLib.Algebra.not_injective_mulBaseChange_ratProd_matrix`: section, surjectivity, braiding,
  self-bijectivity, and `2 × 2` rational matrix non-injectivity results for `mulBaseChange`.
* `PaperLib.Algebra.TensorProduct.op_map_comp_baseChangeOpAlgEquiv`,
  `PaperLib.Algebra.TensorProduct.baseChangeOpAlgEquiv_trans_op_congr`,
  `PaperLib.Algebra.TensorProduct.congr_opAlgEquiv_trans_baseChangeOpAlgEquiv`,
  `PaperLib.Algebra.TensorProduct.baseChangeOpAlgEquiv_tensor`,
  `PaperLib.Algebra.TensorProduct.baseChangeOpAlgEquiv_tensor_toAlgHom`,
  `PaperLib.Algebra.TensorProduct.baseChangeTowerAlgEquiv_op`, and
  `PaperLib.Algebra.TensorProduct.baseChangeTowerAlgEquiv_op_toAlgHom`: opposite-algebra
  functoriality, tensor-opposite coherence, and tower-opposite coherence.
* `PaperLib.Algebra.TensorProduct.map_comp_baseChangeTowerAlgEquiv`,
  `PaperLib.Algebra.TensorProduct.baseChangeTowerAlgEquiv_trans_congr`,
  `PaperLib.Algebra.TensorProduct.map_comp_baseChangeTowerRightAlgEquiv_toRingHom`,
  `PaperLib.Algebra.TensorProduct.baseChangeTowerAlgEquiv_comp_map_baseChangeTowerAlgEquiv`, and
  `PaperLib.Algebra.TensorProduct.congr_baseChangeTowerAlgEquiv_trans_baseChangeTowerAlgEquiv`:
  tower naturality and three-stage scalar-tower associativity.
* `PaperLib.Algebra.TensorProduct.CommonOverfield.leftMap_injective`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.leftScalarMap_injective`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.rightScalarMap_injective`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.nontrivial_left_iff`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.nontrivial_right_iff`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.nontrivial_left_iff_right`,
  `PaperLib.Algebra.TensorProduct.nontrivial_iff_nontrivial_of_field`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.isReduced_left`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.isReduced_right`,
  `PaperLib.Algebra.TensorProduct.CommonOverfield.noZeroDivisors_left`, and
  `PaperLib.Algebra.TensorProduct.CommonOverfield.noZeroDivisors_right`: injectivity of scalar
  extensions and descent of nontriviality, reducedness, and absence of zero divisors.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co, Ch. 1–2, MR242802.
* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Springer-Verlag, Berlin, Ch. V,
  ISBN 3-540-19375-8, MR1080964.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  Sections 1 and 4, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XVI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

tensor product, base change, scalar extension, symmetric monoidal, opposite algebra, scalar tower,
common overfield
-/

public section

namespace PaperLib

open scoped TensorProduct

open TauCeti.Algebra.TensorProduct
  (baseChangeTensorAlgEquiv baseChangeTensorAlgEquiv_tmul baseChangeTensorAlgEquiv_symm_tmul
    baseChangeOpAlgEquiv baseChangeTowerAlgEquiv baseChangeTowerRightAlgEquiv CommonOverfield)
open TauCeti.Algebra (mulBaseChange mulBaseChange_tmul)

namespace Algebra.TensorProduct

/-! ### Symmetric monoidal coherence of `baseChangeTensorAlgEquiv` -/

section MonoidalNaturality

variable {K : Type*} (L : Type*) {A A' B B' : Type*}
  [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring A'] [Algebra K A']
  [Semiring B] [Algebra K B] [Semiring B'] [Algebra K B']

/-- Distributing scalar extension over a tensor product is natural with respect to pairs of
`K`-algebra homomorphisms. -/
theorem map_comp_baseChangeTensorAlgEquiv (f : A →ₐ[K] A') (g : B →ₐ[K] B') :
    (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id L L) f)
        (Algebra.TensorProduct.map (AlgHom.id L L) g)).comp
      (baseChangeTensorAlgEquiv K L A B).toAlgHom =
    (baseChangeTensorAlgEquiv K L A' B').toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id L L) (Algebra.TensorProduct.map f g)) := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Distributing scalar extension over a tensor product commutes with tensor-product congruences
attached to pairs of `K`-algebra equivalences. -/
theorem baseChangeTensorAlgEquiv_trans_congr (eA : A ≃ₐ[K] A') (eB : B ≃ₐ[K] B') :
    (baseChangeTensorAlgEquiv K L A B).trans
      (Algebra.TensorProduct.congr
        (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) eA)
        (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) eB)) =
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
        (Algebra.TensorProduct.congr eA eB)).trans
      (baseChangeTensorAlgEquiv K L A' B') :=
  AlgEquiv.coe_toAlgHom_injective (map_comp_baseChangeTensorAlgEquiv L eA.toAlgHom eB.toAlgHom)

end MonoidalNaturality

section MonoidalCoherence

variable (K L A B C : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B] [Semiring C] [Algebra K C]

/-- Braiding symmetry coherence for `baseChangeTensorAlgEquiv`, as an equality of `L`-algebra
homomorphisms. -/
theorem comm_comp_baseChangeTensorAlgEquiv :
    (Algebra.TensorProduct.comm L (L ⊗[K] A) (L ⊗[K] B)).toAlgHom.comp
      (baseChangeTensorAlgEquiv K L A B).toAlgHom =
    (baseChangeTensorAlgEquiv K L B A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id L L)
        (Algebra.TensorProduct.comm K A B).toAlgHom) := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Braiding symmetry coherence for `baseChangeTensorAlgEquiv`, as an equality of `L`-algebra
equivalences. -/
theorem baseChangeTensorAlgEquiv_trans_comm :
    (baseChangeTensorAlgEquiv K L A B).trans
      (Algebra.TensorProduct.comm L (L ⊗[K] A) (L ⊗[K] B)) =
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
        (Algebra.TensorProduct.comm K A B)).trans
      (baseChangeTensorAlgEquiv K L B A) :=
  AlgEquiv.coe_toAlgHom_injective (comm_comp_baseChangeTensorAlgEquiv K L A B)

/-- Left unitor coherence for `baseChangeTensorAlgEquiv`, as an equality of `L`-algebra
homomorphisms on `L ⊗[K] (K ⊗[K] B)`. -/
theorem lid_comp_map_rid_comp_baseChangeTensorAlgEquiv :
    (Algebra.TensorProduct.lid L (L ⊗[K] B)).toAlgHom.comp
      ((Algebra.TensorProduct.map (Algebra.TensorProduct.rid K L L).toAlgHom
          (AlgHom.id L (L ⊗[K] B))).comp
        (baseChangeTensorAlgEquiv K L K B).toAlgHom) =
    Algebra.TensorProduct.map (AlgHom.id L L) (Algebra.TensorProduct.lid K B).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Left unitor coherence for `baseChangeTensorAlgEquiv`, as an equality of `L`-algebra
equivalences on `L ⊗[K] (K ⊗[K] B)`. -/
theorem baseChangeTensorAlgEquiv_trans_congr_rid_trans_lid :
    ((baseChangeTensorAlgEquiv K L K B).trans
        (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid K L L)
          (AlgEquiv.refl : L ⊗[K] B ≃ₐ[L] L ⊗[K] B))).trans
      (Algebra.TensorProduct.lid L (L ⊗[K] B)) =
    Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (Algebra.TensorProduct.lid K B) :=
  AlgEquiv.coe_toAlgHom_injective (lid_comp_map_rid_comp_baseChangeTensorAlgEquiv K L B)

/-- Right unitor coherence for `baseChangeTensorAlgEquiv`, as an equality of `L`-algebra
homomorphisms on `L ⊗[K] (A ⊗[K] K)`. -/
theorem rid_comp_map_rid_comp_baseChangeTensorAlgEquiv :
    (Algebra.TensorProduct.rid L L (L ⊗[K] A)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id L (L ⊗[K] A))
          (Algebra.TensorProduct.rid K L L).toAlgHom).comp
        (baseChangeTensorAlgEquiv K L A K).toAlgHom) =
    Algebra.TensorProduct.map (AlgHom.id L L) (Algebra.TensorProduct.rid K K A).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Right unitor coherence for `baseChangeTensorAlgEquiv`, as an equality of `L`-algebra
equivalences on `L ⊗[K] (A ⊗[K] K)`. -/
theorem baseChangeTensorAlgEquiv_trans_congr_refl_rid_trans_rid :
    ((baseChangeTensorAlgEquiv K L A K).trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : L ⊗[K] A ≃ₐ[L] L ⊗[K] A)
          (Algebra.TensorProduct.rid K L L))).trans
      (Algebra.TensorProduct.rid L L (L ⊗[K] A)) =
    Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (Algebra.TensorProduct.rid K K A) :=
  AlgEquiv.coe_toAlgHom_injective (rid_comp_map_rid_comp_baseChangeTensorAlgEquiv K L A)

/-- Monoidal associator coherence for `baseChangeTensorAlgEquiv`, as an equality of `L`-algebra
homomorphisms on `L ⊗[K] ((A ⊗[K] B) ⊗[K] C)`. -/
theorem assoc_comp_baseChangeTensorAlgEquiv :
    (Algebra.TensorProduct.assoc L L L (L ⊗[K] A) (L ⊗[K] B) (L ⊗[K] C)).toAlgHom.comp
      ((Algebra.TensorProduct.map (baseChangeTensorAlgEquiv K L A B).toAlgHom
          (AlgHom.id L (L ⊗[K] C))).comp
        (baseChangeTensorAlgEquiv K L (A ⊗[K] B) C).toAlgHom) =
    (Algebra.TensorProduct.map (AlgHom.id L (L ⊗[K] A))
        (baseChangeTensorAlgEquiv K L B C).toAlgHom).comp
      ((baseChangeTensorAlgEquiv K L A (B ⊗[K] C)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L)
          (Algebra.TensorProduct.assoc K K K A B C).toAlgHom)) := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Monoidal associator coherence for `baseChangeTensorAlgEquiv`, as an equality of `L`-algebra
equivalences on `L ⊗[K] ((A ⊗[K] B) ⊗[K] C)`. -/
theorem baseChangeTensorAlgEquiv_trans_assoc :
    ((baseChangeTensorAlgEquiv K L (A ⊗[K] B) C).trans
        (Algebra.TensorProduct.congr (baseChangeTensorAlgEquiv K L A B)
          (AlgEquiv.refl : L ⊗[K] C ≃ₐ[L] L ⊗[K] C))).trans
      (Algebra.TensorProduct.assoc L L L (L ⊗[K] A) (L ⊗[K] B) (L ⊗[K] C)) =
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
          (Algebra.TensorProduct.assoc K K K A B C)).trans
        (baseChangeTensorAlgEquiv K L A (B ⊗[K] C))).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : L ⊗[K] A ≃ₐ[L] L ⊗[K] A)
        (baseChangeTensorAlgEquiv K L B C)) :=
  AlgEquiv.coe_toAlgHom_injective (assoc_comp_baseChangeTensorAlgEquiv K L A B C)

end MonoidalCoherence

end Algebra.TensorProduct

/-! ### Explicit `L`-linear section, surjectivity, and witnesses for `mulBaseChange` -/

namespace Algebra

section MulBaseChange

variable (K L A B : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-- Following `mulBaseChange` by `baseChangeTensorAlgEquiv` recovers the canonical base-change
projection `(L ⊗[K] A) ⊗[K] (L ⊗[K] B) →ₐ[L] (L ⊗[K] A) ⊗[L] (L ⊗[K] B)`. -/
theorem baseChangeTensorAlgEquiv_comp_mulBaseChange :
    (baseChangeTensorAlgEquiv K L A B).toAlgHom.comp (mulBaseChange K L A B) =
      Algebra.TensorProduct.mapOfCompatibleSMul L K L (L ⊗[K] A) (L ⊗[K] B) := by
  apply AlgHom.toLinearMap_injective
  ext
  apply (baseChangeTensorAlgEquiv K L A B).symm.injective
  simp

/-- The canonical `L`-linear section of `TauCeti.Algebra.mulBaseChange`, sending a pure tensor
`l ⊗ₜ[K] (a ⊗ₜ[K] b)` to `(l ⊗ₜ[K] a) ⊗ₜ[K] (1 ⊗ₜ[K] b)`. -/
def mulBaseChangeSection :
    L ⊗[K] (A ⊗[K] B) →ₗ[L] (L ⊗[K] A) ⊗[K] (L ⊗[K] B) :=
  (_root_.TensorProduct.AlgebraTensorModule.map LinearMap.id
      (_root_.TensorProduct.mk K L B 1)).comp
    (_root_.TensorProduct.AlgebraTensorModule.assoc K K L L A B).symm.toLinearMap

/-- Definitional formula for `mulBaseChangeSection` in terms of the module associator and right
scalar unit inclusion. -/
theorem mulBaseChangeSection_def :
    mulBaseChangeSection K L A B =
      (_root_.TensorProduct.AlgebraTensorModule.map LinearMap.id
          (_root_.TensorProduct.mk K L B 1)).comp
        (_root_.TensorProduct.AlgebraTensorModule.assoc K K L L A B).symm.toLinearMap := by
  rfl

/-- Evaluating `mulBaseChangeSection` on `l ⊗ₜ (a ⊗ₜ b)` yields `(l ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)`. -/
@[simp, grind =]
theorem mulBaseChangeSection_tmul (l : L) (a : A) (b : B) :
    mulBaseChangeSection K L A B (l ⊗ₜ[K] (a ⊗ₜ[K] b)) =
      (l ⊗ₜ[K] a) ⊗ₜ[K] ((1 : L) ⊗ₜ[K] b) := by
  rfl

variable {K L A B} in
/-- `mulBaseChangeSection` is the unique `L`-linear map sending each generating pure tensor
`l ⊗ₜ[K] (a ⊗ₜ[K] b)` to `(l ⊗ₜ[K] a) ⊗ₜ[K] (1 ⊗ₜ[K] b)`. -/
theorem eq_mulBaseChangeSection_of_tmul
    {s : L ⊗[K] (A ⊗[K] B) →ₗ[L] (L ⊗[K] A) ⊗[K] (L ⊗[K] B)}
    (hs : ∀ (l : L) (a : A) (b : B),
      s (l ⊗ₜ[K] (a ⊗ₜ[K] b)) = (l ⊗ₜ[K] a) ⊗ₜ[K] ((1 : L) ⊗ₜ[K] b)) :
    s = mulBaseChangeSection K L A B := by
  ext a b
  simpa using hs 1 a b

/-- Applying `mulBaseChange` after `mulBaseChangeSection` acts as the identity on every element
`z : L ⊗[K] (A ⊗[K] B)`. -/
@[simp, grind =]
theorem mulBaseChange_mulBaseChangeSection_apply (z : L ⊗[K] (A ⊗[K] B)) :
    mulBaseChange K L A B (mulBaseChangeSection K L A B z) = z := by
  have hcomp :
      (mulBaseChange K L A B).toLinearMap.comp (mulBaseChangeSection K L A B) = LinearMap.id := by
    ext
    simp
  exact DFunLike.congr_fun hcomp z

/-- `mulBaseChange` is a left inverse to `mulBaseChangeSection`. -/
theorem mulBaseChange_mulBaseChangeSection :
    Function.LeftInverse (mulBaseChange K L A B) (mulBaseChangeSection K L A B) :=
  mulBaseChange_mulBaseChangeSection_apply K L A B

/-- Scalar multiplication on tensor products of base changes is surjective for every commutative
`K`-algebra `L` and all (not necessarily commutative) `K`-algebras `A` and `B`. -/
theorem mulBaseChange_surjective :
    Function.Surjective (mulBaseChange K L A B) :=
  (mulBaseChange_mulBaseChangeSection K L A B).surjective

/-- Braiding symmetry of `mulBaseChange`: swapping the two scalar-extended factors over `K` and
multiplying scalar factors agrees with multiplying scalar factors and swapping `A` and `B`. -/
theorem map_comm_comp_mulBaseChange :
    (Algebra.TensorProduct.map (AlgHom.id K L)
        (Algebra.TensorProduct.comm K A B).toAlgHom).comp
      ((mulBaseChange K L A B).restrictScalars K) =
    ((mulBaseChange K L B A).restrictScalars K).comp
      (Algebra.TensorProduct.comm K (L ⊗[K] A) (L ⊗[K] B)).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext
  simp [mul_comm]

/-- Pointwise braiding symmetry of `mulBaseChange` under `Algebra.TensorProduct.comm`. -/
theorem mulBaseChange_comm_apply (z : (L ⊗[K] A) ⊗[K] (L ⊗[K] B)) :
    mulBaseChange K L B A (Algebra.TensorProduct.comm K (L ⊗[K] A) (L ⊗[K] B) z) =
      Algebra.TensorProduct.map (AlgHom.id L L) (Algebra.TensorProduct.comm K A B).toAlgHom
        (mulBaseChange K L A B z) :=
  (DFunLike.congr_fun (map_comm_comp_mulBaseChange K L A B) z).symm

end MulBaseChange

section MulBaseChangeNaturality

variable {K : Type*} (L : Type*) {A A' B B' : Type*}
  [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring A'] [Algebra K A']
  [Semiring B] [Algebra K B] [Semiring B'] [Algebra K B']

/-- Multiplying scalar factors is natural in the `K`-algebra factors `A` and `B` as an equality
of `L`-algebra homomorphisms. -/
theorem map_comp_mulBaseChange_factors (f : A →ₐ[K] A') (g : B →ₐ[K] B') :
    (Algebra.TensorProduct.map (AlgHom.id L L) (Algebra.TensorProduct.map f g)).comp
      (mulBaseChange K L A B) =
    (mulBaseChange K L A' B').comp
      (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id L L) f)
        (Algebra.TensorProduct.map (AlgHom.id K L) g)) := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

end MulBaseChangeNaturality

section MulBaseChangeWitnesses

/-- Over the ground commutative semiring `L = K`, `mulBaseChange K K A B` coincides with the
inverse of `baseChangeTensorAlgEquiv K K A B`. -/
theorem mulBaseChange_self_eq (K A B : Type*) [CommSemiring K]
    [Semiring A] [Algebra K A] [Semiring B] [Algebra K B] :
    mulBaseChange K K A B = (baseChangeTensorAlgEquiv K K A B).symm.toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Over the ground commutative semiring `L = K`, `mulBaseChange K K A B` is bijective for all
`K`-algebras `A` and `B`. -/
theorem mulBaseChange_self_bijective (K A B : Type*) [CommSemiring K]
    [Semiring A] [Algebra K A] [Semiring B] [Algebra K B] :
    Function.Bijective (mulBaseChange K K A B) := by
  rw [mulBaseChange_self_eq]
  exact (baseChangeTensorAlgEquiv K K A B).symm.bijective

/-- Positive bijectivity witness on the genuinely noncommutative `2 × 2` rational matrix algebra:
when `L = ℚ`, `mulBaseChange ℚ ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)` is
bijective. -/
theorem mulBaseChange_rat_matrix_bijective :
    Function.Bijective
      (mulBaseChange ℚ ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) :=
  mulBaseChange_self_bijective ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)

/-- Surjectivity witness on `2 × 2` rational matrices over the rank-two commutative `ℚ`-algebra
`ℚ × ℚ`. -/
theorem mulBaseChange_ratProd_matrix_surjective :
    Function.Surjective
      (mulBaseChange ℚ (ℚ × ℚ) (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) :=
  mulBaseChange_surjective ℚ (ℚ × ℚ) (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)

/-- Non-injectivity witness on the genuinely noncommutative `2 × 2` rational matrix algebra:
over `L = ℚ × ℚ`, orthogonal idempotents `(1, 0)` and `(0, 1)` produce a nonzero tensor in
`((ℚ × ℚ) ⊗[ℚ] M₂(ℚ)) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] M₂(ℚ))` killed by `mulBaseChange`. -/
theorem not_injective_mulBaseChange_ratProd_matrix :
    ¬ Function.Injective
      (mulBaseChange ℚ (ℚ × ℚ) (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro hinj
  let M := Matrix (Fin 2) (Fin 2) ℚ
  let e₁ : ℚ × ℚ := (1, 0)
  let e₂ : ℚ × ℚ := (0, 1)
  let z : ((ℚ × ℚ) ⊗[ℚ] M) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] M) :=
    (e₁ ⊗ₜ[ℚ] (1 : M)) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] (1 : M))
  have hmul : mulBaseChange ℚ (ℚ × ℚ) M M z = mulBaseChange ℚ (ℚ × ℚ) M M 0 := by
    have he : e₁ * e₂ = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
    simp [z, he]
  have hz0 : z = 0 := hinj hmul
  let entry00 : M →ₗ[ℚ] ℚ :=
    { toFun := fun X ↦ X 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hentry : entry00 1 = 1 := rfl
  let φ₁ : (ℚ × ℚ) ⊗[ℚ] M →ₗ[ℚ] ℚ :=
    (_root_.TensorProduct.lid ℚ ℚ).toLinearMap.comp
      (_root_.TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) entry00)
  let φ₂ : (ℚ × ℚ) ⊗[ℚ] M →ₗ[ℚ] ℚ :=
    (_root_.TensorProduct.lid ℚ ℚ).toLinearMap.comp
      (_root_.TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) entry00)
  let Φ : ((ℚ × ℚ) ⊗[ℚ] M) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] M) →ₗ[ℚ] ℚ :=
    (_root_.TensorProduct.lid ℚ ℚ).toLinearMap.comp (_root_.TensorProduct.map φ₁ φ₂)
  have hΦz : Φ z = 1 := by
    simp [Φ, φ₁, φ₂, z, e₁, e₂, hentry]
  have hΦ0 : Φ z = 0 := by
    rw [hz0, map_zero]
  exact one_ne_zero (hΦz.symm.trans hΦ0)

end MulBaseChangeWitnesses

end Algebra

/-! ### Opposite-algebra functoriality, tensor-opposite coherence, and scalar towers -/

namespace Algebra.TensorProduct

section Opposite

variable {K : Type*} (L : Type*) {A B : Type*}
  [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-- Opposite-algebra base change is natural with respect to `K`-algebra homomorphisms
`f : A →ₐ[K] B`. -/
theorem op_map_comp_baseChangeOpAlgEquiv (f : A →ₐ[K] B) :
    (Algebra.TensorProduct.map (AlgHom.id L L) f).op.comp
      (baseChangeOpAlgEquiv K L A).toAlgHom =
    (baseChangeOpAlgEquiv K L B).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id L L) f.op) := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Opposite-algebra base change commutes with `K`-algebra equivalences `e : A ≃ₐ[K] B`. -/
theorem baseChangeOpAlgEquiv_trans_op_congr (e : A ≃ₐ[K] B) :
    (baseChangeOpAlgEquiv K L A).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e).op =
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e.op).trans
      (baseChangeOpAlgEquiv K L B) :=
  AlgEquiv.coe_toAlgHom_injective (op_map_comp_baseChangeOpAlgEquiv L e.toAlgHom)

end Opposite

section OppositeTensor

variable (K L A B : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-- Coherence between `baseChangeTensorAlgEquiv`, `baseChangeOpAlgEquiv`, and
`Algebra.TensorProduct.opAlgEquiv`, viewed as `L`-algebra equivalences
`L ⊗[K] (Aᵐᵒᵖ ⊗[K] Bᵐᵒᵖ) ≃ₐ[L] (L ⊗[K] A)ᵐᵒᵖ ⊗[L] (L ⊗[K] B)ᵐᵒᵖ`. -/
theorem congr_opAlgEquiv_trans_baseChangeOpAlgEquiv :
    (((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
            (Algebra.TensorProduct.opAlgEquiv K K A B)).trans
          (baseChangeOpAlgEquiv K L (A ⊗[K] B))).trans
        (baseChangeTensorAlgEquiv K L A B).op).trans
      (Algebra.TensorProduct.opAlgEquiv L L (L ⊗[K] A) (L ⊗[K] B)).symm =
    (baseChangeTensorAlgEquiv K L Aᵐᵒᵖ Bᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr (baseChangeOpAlgEquiv K L A)
        (baseChangeOpAlgEquiv K L B)) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Tensor-opposite coherence for noncommutative scalar extension: the two canonical `L`-algebra
equivalences `L ⊗[K] (A ⊗[K] B)ᵐᵒᵖ ≃ₐ[L] (L ⊗[K] A)ᵐᵒᵖ ⊗[L] (L ⊗[K] B)ᵐᵒᵖ` coincide. -/
theorem baseChangeOpAlgEquiv_tensor :
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
          (Algebra.TensorProduct.opAlgEquiv K K A B).symm).trans
        (baseChangeTensorAlgEquiv K L Aᵐᵒᵖ Bᵐᵒᵖ)).trans
      (Algebra.TensorProduct.congr (baseChangeOpAlgEquiv K L A)
        (baseChangeOpAlgEquiv K L B)) =
    ((baseChangeOpAlgEquiv K L (A ⊗[K] B)).trans
        (baseChangeTensorAlgEquiv K L A B).op).trans
      (Algebra.TensorProduct.opAlgEquiv L L (L ⊗[K] A) (L ⊗[K] B)).symm := by
  ext z
  have h :=
    congrArg
      (fun e ↦ e (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
        (Algebra.TensorProduct.opAlgEquiv K K A B).symm z))
      (congr_opAlgEquiv_trans_baseChangeOpAlgEquiv K L A B).symm
  have hz :
      Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
          (Algebra.TensorProduct.opAlgEquiv K K A B)
          (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
            (Algebra.TensorProduct.opAlgEquiv K K A B).symm z) = z :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
      (Algebra.TensorProduct.opAlgEquiv K K A B)).apply_symm_apply z
  simpa only [AlgEquiv.trans_apply, hz] using h

/-- Tensor-opposite coherence for noncommutative scalar extension, expressed as an equality of
`L`-algebra homomorphisms out of `L ⊗[K] (A ⊗[K] B)ᵐᵒᵖ`. -/
theorem baseChangeOpAlgEquiv_tensor_toAlgHom :
    (Algebra.TensorProduct.map (baseChangeOpAlgEquiv K L A).toAlgHom
        (baseChangeOpAlgEquiv K L B).toAlgHom).comp
      ((baseChangeTensorAlgEquiv K L Aᵐᵒᵖ Bᵐᵒᵖ).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L)
          (Algebra.TensorProduct.opAlgEquiv K K A B).symm.toAlgHom)) =
    (Algebra.TensorProduct.opAlgEquiv L L (L ⊗[K] A) (L ⊗[K] B)).symm.toAlgHom.comp
      ((baseChangeTensorAlgEquiv K L A B).op.toAlgHom.comp
        (baseChangeOpAlgEquiv K L (A ⊗[K] B)).toAlgHom) :=
  congrArg AlgEquiv.toAlgHom (baseChangeOpAlgEquiv_tensor K L A B)

end OppositeTensor

section TowerCoherence

variable {K : Type*} (L : Type*) {A B : Type*} (M : Type*)
  [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]
  [CommSemiring M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- Left-factor scalar-tower base change `baseChangeTowerAlgEquiv` is natural in `K`-algebra
homomorphisms `f : A →ₐ[K] B`. -/
theorem map_comp_baseChangeTowerAlgEquiv (f : A →ₐ[K] B) :
    (Algebra.TensorProduct.map (AlgHom.id M M) f).comp
      (baseChangeTowerAlgEquiv K L A M).toAlgHom =
    (baseChangeTowerAlgEquiv K L B M).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id M M)
        (Algebra.TensorProduct.map (AlgHom.id L L) f)) := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Left-factor scalar-tower base change `baseChangeTowerAlgEquiv` commutes with `K`-algebra
equivalences `e : A ≃ₐ[K] B`. -/
theorem baseChangeTowerAlgEquiv_trans_congr (e : A ≃ₐ[K] B) :
    (baseChangeTowerAlgEquiv K L A M).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[M] M) e) =
    (Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[M] M)
        (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e)).trans
      (baseChangeTowerAlgEquiv K L B M) :=
  AlgEquiv.coe_toAlgHom_injective (map_comp_baseChangeTowerAlgEquiv L M e.toAlgHom)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Pointwise naturality of the coordinate-ring-order tower equivalence
`baseChangeTowerRightAlgEquiv` along a `K`-algebra homomorphism `f : A →ₐ[K] B`. -/
theorem map_baseChangeTowerRightAlgEquiv_apply (f : A →ₐ[K] B) (z : (L ⊗[K] A) ⊗[L] M) :
    Algebra.TensorProduct.map f (AlgHom.id K M)
      (baseChangeTowerRightAlgEquiv K L A M z) =
    baseChangeTowerRightAlgEquiv K L B M
      (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id L L) f) (AlgHom.id L M) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u m =>
    induction u using TensorProduct.inductionOn with
    | tmul l a => simp
    | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
  | add x y hx hy => simp [hx, hy]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Naturality of `baseChangeTowerRightAlgEquiv` along a `K`-algebra homomorphism `f : A →ₐ[K] B`,
as an equality of ring homomorphisms. -/
theorem map_comp_baseChangeTowerRightAlgEquiv_toRingHom (f : A →ₐ[K] B) :
    (Algebra.TensorProduct.map f (AlgHom.id K M)).toRingHom.comp
      (baseChangeTowerRightAlgEquiv K L A M).toRingHom =
    (baseChangeTowerRightAlgEquiv K L B M).toRingHom.comp
      (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id L L) f) (AlgHom.id L M)).toRingHom :=
  RingHom.ext (map_baseChangeTowerRightAlgEquiv_apply L M f)

end TowerCoherence

section TowerOpAndThreeStage

variable (K L A M : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [CommSemiring M] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- Opposite-algebra base change is coherent across a scalar tower `K → L → M`, as an equality of
`M`-algebra equivalences `M ⊗[L] (L ⊗[K] Aᵐᵒᵖ) ≃ₐ[M] (M ⊗[K] A)ᵐᵒᵖ`. -/
theorem baseChangeTowerAlgEquiv_op :
    (baseChangeTowerAlgEquiv K L Aᵐᵒᵖ M).trans (baseChangeOpAlgEquiv K M A) =
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[M] M)
          (baseChangeOpAlgEquiv K L A)).trans
        (baseChangeOpAlgEquiv L M (L ⊗[K] A))).trans
      (baseChangeTowerAlgEquiv K L A M).op := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Opposite-algebra base change is coherent across a scalar tower `K → L → M`, as an equality of
`M`-algebra homomorphisms. -/
theorem baseChangeTowerAlgEquiv_op_toAlgHom :
    (baseChangeOpAlgEquiv K M A).toAlgHom.comp
      (baseChangeTowerAlgEquiv K L Aᵐᵒᵖ M).toAlgHom =
    (baseChangeTowerAlgEquiv K L A M).op.toAlgHom.comp
      ((baseChangeOpAlgEquiv L M (L ⊗[K] A)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id M M)
          (baseChangeOpAlgEquiv K L A).toAlgHom)) :=
  congrArg AlgEquiv.toAlgHom (baseChangeTowerAlgEquiv_op K L A M)

variable (N : Type*) [CommSemiring N] [Algebra K N] [Algebra L N] [Algebra M N]
  [IsScalarTower L M N] [IsScalarTower K M N] [IsScalarTower K L N]

/-- Three-stage scalar-tower associativity for noncommutative base change: for a compatible tower
`K → L → M → N`, the two ways of collapsing `N ⊗[M] (M ⊗[L] (L ⊗[K] A))` to `N ⊗[K] A` coincide as
`N`-algebra homomorphisms. -/
theorem baseChangeTowerAlgEquiv_comp_map_baseChangeTowerAlgEquiv :
    (baseChangeTowerAlgEquiv K M A N).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id N N)
        (baseChangeTowerAlgEquiv K L A M).toAlgHom) =
    (baseChangeTowerAlgEquiv K L A N).toAlgHom.comp
      (baseChangeTowerAlgEquiv L M (L ⊗[K] A) N).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Three-stage scalar-tower associativity for noncommutative base change, as an equality of
`N`-algebra equivalences. -/
theorem congr_baseChangeTowerAlgEquiv_trans_baseChangeTowerAlgEquiv :
    (Algebra.TensorProduct.congr (AlgEquiv.refl : N ≃ₐ[N] N)
        (baseChangeTowerAlgEquiv K L A M)).trans
      (baseChangeTowerAlgEquiv K M A N) =
    (baseChangeTowerAlgEquiv L M (L ⊗[K] A) N).trans
      (baseChangeTowerAlgEquiv K L A N) :=
  AlgEquiv.coe_toAlgHom_injective
    (baseChangeTowerAlgEquiv_comp_map_baseChangeTowerAlgEquiv K L A M N)

end TowerOpAndThreeStage

/-! ### Common-overfield symmetry, dual embeddings, and descent of ring properties -/

namespace CommonOverfield

universe u v w x

variable {k : Type u} {K : Type v} {L : Type w} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L]

/-- The canonical `k`-algebra embedding of the first field extension `K` into the common overfield
`d.Ω`. -/
def left (d : CommonOverfield k K L) : K →ₐ[k] d.Ω :=
  IsScalarTower.toAlgHom k K d.Ω

/-- Definitional formula for `CommonOverfield.left`. -/
theorem left_def (d : CommonOverfield k K L) :
    left d = IsScalarTower.toAlgHom k K d.Ω := by
  rfl

/-- Applying `left d` to `x : K` yields `algebraMap K d.Ω x`. -/
@[simp, grind =]
theorem left_apply (d : CommonOverfield k K L) (x : K) :
    left d x = algebraMap K d.Ω x := by
  rfl

/-- The `k`-algebra embedding `left d : K →ₐ[k] d.Ω` is injective. -/
theorem left_injective (d : CommonOverfield k K L) :
    Function.Injective (left d) :=
  RingHom.injective (left d).toRingHom

/-- The `k`-algebra embedding `d.right : L →ₐ[k] d.Ω` is injective. -/
theorem right_injective (d : CommonOverfield k K L) :
    Function.Injective d.right :=
  RingHom.injective d.right.toRingHom

section Semiring

variable (d : CommonOverfield k K L) (A : Type x) [Semiring A] [Algebra k A]

/-- Right-factor scalar extension along the embedding `left d : K →ₐ[k] d.Ω`. -/
def leftMap : A ⊗[k] K →ₐ[k] A ⊗[k] d.Ω :=
  Algebra.TensorProduct.map (AlgHom.id k A) (left d)

/-- Definitional formula for `CommonOverfield.leftMap`. -/
theorem leftMap_def :
    leftMap d A = Algebra.TensorProduct.map (AlgHom.id k A) (left d) := by
  rfl

/-- Evaluating `leftMap d A` on a pure tensor `a ⊗ₜ x` applies `algebraMap K d.Ω` on the right
factor. -/
@[simp, grind =]
theorem leftMap_tmul (a : A) (x : K) :
    leftMap d A (a ⊗ₜ[k] x) = a ⊗ₜ[k] algebraMap K d.Ω x := by
  rfl

/-- Left-factor scalar extension along the embedding `left d : K →ₐ[k] d.Ω`. -/
def leftScalarMap : K ⊗[k] A →ₐ[k] d.Ω ⊗[k] A :=
  Algebra.TensorProduct.map (left d) (AlgHom.id k A)

/-- Definitional formula for `CommonOverfield.leftScalarMap`. -/
theorem leftScalarMap_def :
    leftScalarMap d A = Algebra.TensorProduct.map (left d) (AlgHom.id k A) := by
  rfl

/-- Evaluating `leftScalarMap d A` on a pure tensor `x ⊗ₜ a` applies `algebraMap K d.Ω` on the
left factor. -/
@[simp, grind =]
theorem leftScalarMap_tmul (x : K) (a : A) :
    leftScalarMap d A (x ⊗ₜ[k] a) = algebraMap K d.Ω x ⊗ₜ[k] a := by
  rfl

/-- Left-factor scalar extension along the embedding `d.right : L →ₐ[k] d.Ω`. -/
def rightScalarMap : L ⊗[k] A →ₐ[k] d.Ω ⊗[k] A :=
  Algebra.TensorProduct.map d.right (AlgHom.id k A)

/-- Definitional formula for `CommonOverfield.rightScalarMap`. -/
theorem rightScalarMap_def :
    rightScalarMap d A = Algebra.TensorProduct.map d.right (AlgHom.id k A) := by
  rfl

/-- Evaluating `rightScalarMap d A` on a pure tensor `y ⊗ₜ a` applies `d.right` on the left
factor. -/
@[simp, grind =]
theorem rightScalarMap_tmul (y : L) (a : A) :
    rightScalarMap d A (y ⊗ₜ[k] a) = d.right y ⊗ₜ[k] a := by
  rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Under the coordinate-ring-order tower isomorphism `d.comparison A`, embedding `z : K ⊗[k] A`
via `z ↦ z ⊗ₜ[K] 1` and flipping factors agrees with `leftScalarMap d A z`. -/
theorem comm_comparison_tmul_one (z : K ⊗[k] A) :
    Algebra.TensorProduct.comm k A d.Ω (d.comparison A (z ⊗ₜ[K] (1 : d.Ω))) =
      leftScalarMap d A z := by
  induction z using TensorProduct.inductionOn with
  | tmul x a => simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Compatibility of `d.comparison A` with `leftScalarMap d A` as ring homomorphisms out of
`K ⊗[k] A`. -/
theorem comm_comp_comparison_comp_includeLeftRingHom :
    (Algebra.TensorProduct.comm k A d.Ω).toRingEquiv.toRingHom.comp
        ((d.comparison A).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom) =
      (leftScalarMap d A).toRingHom :=
  RingHom.ext (comm_comparison_tmul_one d A)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Compatibility of `d.comparison A` with `leftMap d A` as ring homomorphisms out of
`A ⊗[k] K`. -/
theorem comparison_comp_includeLeftRingHom_comp_comm :
    (d.comparison A).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom.comp
          (Algebra.TensorProduct.comm k A K).toRingEquiv.toRingHom) =
      (leftMap d A).toRingHom := by
  refine RingHom.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

end Semiring

section Ring

variable (d : CommonOverfield k K L) (A : Type x) [Ring A] [Algebra k A]

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free in
/-- Right-factor scalar extension `A ⊗[k] K →ₐ[k] A ⊗[k] d.Ω` is injective for every associative
unital ring `k`-algebra `A`. -/
theorem leftMap_injective : Function.Injective (leftMap d A) :=
  Module.Flat.lTensor_preserves_injective_linearMap (left d).toLinearMap (left_injective d)

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free in
/-- Left-factor scalar extension `K ⊗[k] A →ₐ[k] d.Ω ⊗[k] A` is injective for every associative
unital ring `k`-algebra `A`. -/
theorem leftScalarMap_injective : Function.Injective (leftScalarMap d A) :=
  Module.Flat.rTensor_preserves_injective_linearMap (left d).toLinearMap (left_injective d)

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free in
/-- Left-factor scalar extension `L ⊗[k] A →ₐ[k] d.Ω ⊗[k] A` is injective for every associative
unital ring `k`-algebra `A`. -/
theorem rightScalarMap_injective : Function.Injective (rightScalarMap d A) :=
  Module.Flat.rTensor_preserves_injective_linearMap d.right.toLinearMap (right_injective d)

/-- Scalar extension to `K` is nontrivial if and only if scalar extension to `d.Ω` is nontrivial. -/
theorem nontrivial_left_iff :
    Nontrivial (A ⊗[k] K) ↔ Nontrivial (A ⊗[k] d.Ω) :=
  ⟨fun _ ↦ (leftMap_injective d A).nontrivial, fun _ ↦ (leftMap d A).toRingHom.domain_nontrivial⟩

/-- Scalar extension to `L` is nontrivial if and only if scalar extension to `d.Ω` is nontrivial. -/
theorem nontrivial_right_iff :
    Nontrivial (A ⊗[k] L) ↔ Nontrivial (A ⊗[k] d.Ω) :=
  ⟨fun _ ↦ (d.map_injective A).nontrivial, fun _ ↦ (d.map A).toRingHom.domain_nontrivial⟩

/-- Reducedness descends from `A ⊗[k] d.Ω` to `A ⊗[k] K`. -/
theorem isReduced_left [IsReduced (A ⊗[k] d.Ω)] : IsReduced (A ⊗[k] K) :=
  isReduced_of_injective (leftMap d A) (leftMap_injective d A)

/-- Reducedness descends from `A ⊗[k] d.Ω` to `A ⊗[k] L`. -/
theorem isReduced_right [IsReduced (A ⊗[k] d.Ω)] : IsReduced (A ⊗[k] L) :=
  isReduced_of_injective (d.map A) (d.map_injective A)

/-- Absence of zero divisors descends from `A ⊗[k] d.Ω` to `A ⊗[k] K`. -/
theorem noZeroDivisors_left [NoZeroDivisors (A ⊗[k] d.Ω)] : NoZeroDivisors (A ⊗[k] K) :=
  (leftMap_injective d A).noZeroDivisors (leftMap d A) (map_zero _) (map_mul _)

/-- Absence of zero divisors descends from `A ⊗[k] d.Ω` to `A ⊗[k] L`. -/
theorem noZeroDivisors_right [NoZeroDivisors (A ⊗[k] d.Ω)] : NoZeroDivisors (A ⊗[k] L) :=
  (d.map_injective A).noZeroDivisors (d.map A) (map_zero _) (map_mul _)

end Ring

/-- Across any common overfield of `K / k` and `L / k`, `A ⊗[k] K` is nontrivial if and only if
`A ⊗[k] L` is nontrivial. -/
theorem nontrivial_left_iff_right (d : CommonOverfield k K L) (A : Type x) [Ring A] [Algebra k A] :
    Nontrivial (A ⊗[k] K) ↔ Nontrivial (A ⊗[k] L) :=
  (nontrivial_left_iff d A).trans (nontrivial_right_iff d A).symm

end CommonOverfield

/-- For any two field extensions `K / k` and `L / k` and any associative unital ring `k`-algebra
`A`, `A ⊗[k] K` is nontrivial if and only if `A ⊗[k] L` is nontrivial. -/
theorem nontrivial_iff_nontrivial_of_field (k K L A : Type*) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Ring A] [Algebra k A] :
    Nontrivial (A ⊗[k] K) ↔ Nontrivial (A ⊗[k] L) :=
  CommonOverfield.nontrivial_left_iff_right (TauCeti.Algebra.TensorProduct.commonOverfield k K L) A

end Algebra.TensorProduct

end PaperLib
