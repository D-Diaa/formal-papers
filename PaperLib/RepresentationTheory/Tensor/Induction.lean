module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Tensor.Induction.ChangeTransversal.Basic

import PaperLib.LinearAlgebra.PiTensorProduct.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.Transfer.Basic

/-!
# Multiplicative Tensor Induction: Functoriality, Contragredient Duality, and Group Transfer

This module develops structural equivalences, contragredient duality commutation, and the
Evens–Schur linear-character transfer theorem for multiplicative tensor induction of group
representations:

1. Equivalence functoriality (`Representation.Equiv.wreathTensor` and
   `Representation.Equiv.tensorInduced`), trivial-coefficient Collapse
   (`Representation.wreathTensorTrivialEquiv` and `Subgroup.tensorInducedTrivialEquiv`),
   improper-subgroup identity (`Subgroup.tensorInducedTopEquiv`), finite free rank formula
   (`Subgroup.finrank_tensorInducedRepresentation`), and universe-shrunk finite-dimensional
   packaging in `FDRep k G` (`Subgroup.tensorIndFDRep`,
   `Subgroup.tensorIndFDRepChangeTransversalIso`,
   and `Subgroup.tensorIndFDRepIsoOfIso`).
2. Contragredient duality commutation (`Representation.wreathTensorDualEquiv`,
   `Subgroup.tensorInducedDualEquiv`, and `Subgroup.tensorIndFDRepDualIso`), compatibility with
   change of left transversal, and preservation of self-duality under tensor induction.
3. The Evens–Schur identification of tensor induction of a multiplicative linear character `χ`
   with the representation attached to Schur's group-theoretic transfer `MonoidHom.transfer χ`
   (`Subgroup.tensorInducedOfLinearCharacterEquiv` and
   `Subgroup.tensorIndFDRepOfLinearCharacterIso`),
   the power identity `MonoidHom.transfer_comp_subtype` (`V_{G → U}(ψ|_U) = ψ^[G : U]`), and
   explicit nontriviality and kernel-separation witnesses on `Multiplicative (ZMod 4)` over `ℚ`.

Cycle-product trace character formulas for wreath-product and tensor-induced representations are
developed in `PaperLib.RepresentationTheory.Tensor.InductionCharacter`.

## Main declarations

* `Representation.Equiv.wreathTensor`, `Representation.Equiv.tensorInduced`: factorwise
  equivalences of wreath-product and subgroup tensor-induced representations.
* `Representation.wreathTensorTrivialEquiv`, `Subgroup.tensorInducedTrivialEquiv`: factorwise
  multiplication equivalences on trivial representations over arbitrary commutative semirings.
* `Subgroup.tensorInducedTopEquiv`: canonical equivalence `Ind_⊤^{⊗ G, s}(ρ|_⊤) ≃ ρ`.
* `Subgroup.finrank_tensorInducedRepresentation`, `Subgroup.tensorIndFDRep`,
  `Subgroup.tensorIndFDRepEquiv`, `Subgroup.finrank_tensorIndFDRep`,
  `Subgroup.tensorIndFDRepChangeTransversalIso`, `Subgroup.tensorIndFDRepIsoOfIso`: rank formula
  and bundled `FDRep` API for tensor induction.
* `Representation.wreathTensorDualEquiv`, `Subgroup.tensorInducedDualEquiv`,
  `Subgroup.tensorIndFDRepDualIso`: contragredient duality commutation for wreath and subgroup
  tensor induction, transversal-change compatibility, and self-duality preservation.
* `Subgroup.tensorInducedOfLinearCharacterEquiv`, `Subgroup.tensorIndFDRepOfLinearCharacterIso`,
  `MonoidHom.transfer_comp_subtype`, `Subgroup.tensorInducedCompOfLinearCharacterEquiv`:
  Evens–Schur linear-character tensor induction via group transfer and global restriction power law.
* `Subgroup.zmodFourIndexTwoSubgroup`, `Subgroup.zmodFourSubgroupMinusChar`,
  `Subgroup.transfer_zmodFourSubgroupMinusChar_ofAdd_one`,
  `Subgroup.exists_tensorInduced_zmodFourSubgroupMinusChar_apply_ne`,
  `Subgroup.zmodFourGlobalSignChar`, `Subgroup.zmodFourGlobalSignChar_ne_one`,
  `Subgroup.tensorInducedZmodFourGlobalSignCharEquivTrivial`: separation witnesses on `C_4` over
  `ℚ`.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w x y z

/-! ### Equivalence functoriality of wreath and subgroup tensor induction -/

namespace Representation.Equiv

section WreathTensor

variable {R : Type u} {D : Type v} {M : Type w} {N : Type y} {P : Type z}
  [CommSemiring R] [Group D]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {ρ : Representation R D M} {τ : Representation R D N} {υ : Representation R D P}

/-- Factorwise wreath-product tensor equivalence induced by an equivalence of
`D`-representations. -/
noncomputable def wreathTensor (e : ρ.Equiv τ) (ι : Type x) :
    (ρ.wreathTensor ι).Equiv (τ.wreathTensor ι) :=
  Representation.Equiv.mk (PiTensorProduct.congr fun _ : ι ↦ e.toLinearEquiv) fun a ↦ by
    apply PiTensorProduct.ext
    ext m
    simp [Representation.wreathTensor_apply_tprod, e.toIntertwiningMap.isIntertwining]

/-- Definitional characterization of `Representation.Equiv.wreathTensor`. -/
@[simp, grind =]
theorem wreathTensor_toLinearEquiv (e : ρ.Equiv τ) (ι : Type x) :
    (e.wreathTensor ι).toLinearEquiv = PiTensorProduct.congr fun _ : ι ↦ e.toLinearEquiv := by
  simp only [wreathTensor, toLinearEquiv_mk']

/-- Evaluation of `Representation.Equiv.wreathTensor` on a pure tensor. -/
@[simp, grind =]
theorem wreathTensor_apply_tprod (e : ρ.Equiv τ) (ι : Type x) (m : ι → M) :
    e.wreathTensor ι (PiTensorProduct.tprod R m) = PiTensorProduct.tprod R fun i ↦ e (m i) := by
  simp [wreathTensor]

/-- Evaluation of the inverse of `Representation.Equiv.wreathTensor` on a pure tensor. -/
theorem wreathTensor_symm_apply_tprod (e : ρ.Equiv τ) (ι : Type x) (n : ι → N) :
    (e.wreathTensor ι).symm (PiTensorProduct.tprod R n) =
      PiTensorProduct.tprod R fun i ↦ e.symm (n i) := by
  rw [← coe_symm, wreathTensor_toLinearEquiv, PiTensorProduct.congr_symm_tprod]
  rfl

/-- Underlying intertwining map of `Representation.Equiv.wreathTensor`. -/
@[simp]
theorem wreathTensor_toIntertwiningMap (e : ρ.Equiv τ) (ι : Type x) :
    (e.wreathTensor ι).toIntertwiningMap = e.toIntertwiningMap.wreathTensor ι := by
  apply IntertwiningMap.ext
  apply PiTensorProduct.ext
  ext m
  simp

/-- `Representation.Equiv.wreathTensor` preserves the identity equivalence. -/
@[simp]
theorem wreathTensor_refl (ρ : Representation R D M) (ι : Type x) :
    (Representation.Equiv.refl ρ).wreathTensor ι =
      Representation.Equiv.refl (ρ.wreathTensor ι) := by
  apply toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  ext m
  simp

/-- `Representation.Equiv.wreathTensor` commutes with inverses. -/
@[simp]
theorem wreathTensor_symm (e : ρ.Equiv τ) (ι : Type x) :
    (e.wreathTensor ι).symm = e.symm.wreathTensor ι := by
  apply toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  ext n
  simp [wreathTensor_symm_apply_tprod]

/-- `Representation.Equiv.wreathTensor` preserves composition of representation equivalences. -/
@[simp]
theorem wreathTensor_trans (e₁ : ρ.Equiv τ) (e₂ : τ.Equiv υ) (ι : Type x) :
    (e₁.trans e₂).wreathTensor ι = (e₁.wreathTensor ι).trans (e₂.wreathTensor ι) := by
  apply toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  ext m
  simp

end WreathTensor

section TensorInduced

variable {R : Type u} {G : Type v} [CommSemiring R] [Group G] {U : Subgroup G}
  {M : Type w} {N : Type y} {P : Type z}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {ρ : Representation R U M} {τ : Representation R U N} {υ : Representation R U P}

/-- Factorwise equivalence of tensor-induced representations induced by a `U`-equivariant
equivalence `e : ρ.Equiv τ`. -/
noncomputable def tensorInduced (e : ρ.Equiv τ) (s : U.LeftTransversal) :
    (U.tensorInducedRepresentation s ρ).Equiv (U.tensorInducedRepresentation s τ) :=
  Representation.Equiv.mk (PiTensorProduct.congr fun _ : G ⧸ U ↦ e.toLinearEquiv) fun g ↦ by
    apply PiTensorProduct.ext
    ext m
    simp [Subgroup.tensorInducedRepresentation_apply_tprod, e.toIntertwiningMap.isIntertwining]

/-- Definitional characterization of `Representation.Equiv.tensorInduced`. -/
@[simp, grind =]
theorem tensorInduced_toLinearEquiv (e : ρ.Equiv τ) (s : U.LeftTransversal) :
    (e.tensorInduced s).toLinearEquiv = PiTensorProduct.congr fun _ : G ⧸ U ↦ e.toLinearEquiv := by
  simp only [tensorInduced, toLinearEquiv_mk']

/-- Evaluation of `Representation.Equiv.tensorInduced` on a pure tensor. -/
@[simp, grind =]
theorem tensorInduced_apply_tprod (e : ρ.Equiv τ) (s : U.LeftTransversal) (m : G ⧸ U → M) :
    e.tensorInduced s (PiTensorProduct.tprod R m) = PiTensorProduct.tprod R fun x ↦ e (m x) := by
  simp [tensorInduced]

/-- Evaluation of the inverse of `Representation.Equiv.tensorInduced` on a pure tensor. -/
theorem tensorInduced_symm_apply_tprod (e : ρ.Equiv τ) (s : U.LeftTransversal) (n : G ⧸ U → N) :
    (e.tensorInduced s).symm (PiTensorProduct.tprod R n) =
      PiTensorProduct.tprod R fun x ↦ e.symm (n x) := by
  rw [← coe_symm, tensorInduced_toLinearEquiv, PiTensorProduct.congr_symm_tprod]
  rfl

/-- Underlying intertwining map of `Representation.Equiv.tensorInduced`. -/
@[simp]
theorem tensorInduced_toIntertwiningMap (e : ρ.Equiv τ) (s : U.LeftTransversal) :
    (e.tensorInduced s).toIntertwiningMap = e.toIntertwiningMap.tensorInduced s := by
  apply IntertwiningMap.ext
  apply PiTensorProduct.ext
  ext m
  simp

/-- `Representation.Equiv.tensorInduced` preserves the identity equivalence. -/
@[simp]
theorem tensorInduced_refl (ρ : Representation R U M) (s : U.LeftTransversal) :
    (Representation.Equiv.refl ρ).tensorInduced s =
      Representation.Equiv.refl (U.tensorInducedRepresentation s ρ) := by
  apply toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  ext m
  simp

/-- `Representation.Equiv.tensorInduced` commutes with inverses. -/
@[simp]
theorem tensorInduced_symm (e : ρ.Equiv τ) (s : U.LeftTransversal) :
    (e.tensorInduced s).symm = e.symm.tensorInduced s := by
  apply toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  ext n
  simp [tensorInduced_symm_apply_tprod]

/-- `Representation.Equiv.tensorInduced` preserves composition of representation equivalences. -/
@[simp]
theorem tensorInduced_trans (e₁ : ρ.Equiv τ) (e₂ : τ.Equiv υ) (s : U.LeftTransversal) :
    (e₁.trans e₂).tensorInduced s = (e₁.tensorInduced s).trans (e₂.tensorInduced s) := by
  apply toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  ext m
  simp

/-- Tensor induction of a representation equivalence commutes with change of left transversal. -/
theorem tensorInduced_trans_tensorInducedChangeTransversal (e : ρ.Equiv τ)
    (s t : U.LeftTransversal) :
    (e.tensorInduced t).trans (U.tensorInducedChangeTransversal s t τ) =
      (U.tensorInducedChangeTransversal s t ρ).trans (e.tensorInduced s) := by
  apply toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  ext m
  simp [e.toIntertwiningMap.isIntertwining]

end TensorInduced

end Representation.Equiv

/-! ### Trivial coefficients, full-group identity, and rank of tensor induction -/

namespace Representation

section WreathTrivial

variable {R : Type u} {D : Type v} [CommSemiring R] [Group D] (ι : Type x) [Fintype ι]

/-- Factorwise multiplication `⨂ₜ i, c i ↦ ∏ i, c i` identifies the wreath-product tensor power
of the trivial representation on `R` with the trivial representation on `R`. -/
noncomputable def wreathTensorTrivialEquiv :
    ((Representation.trivial R D R).wreathTensor ι).Equiv
      (Representation.trivial R (TauCeti.WreathProduct D ι) R) :=
  Representation.Equiv.mk (PiTensorProduct.constantBaseRingEquiv ι R).toLinearEquiv fun a ↦ by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro c
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      wreathTensor_apply_tprod, trivial_apply, LinearEquiv.coe_coe, AlgEquiv.coe_toLinearEquiv,
      PiTensorProduct.constantBaseRingEquiv_tprod]
    exact Equiv.prod_comp a.right.symm c

/-- Underlying `R`-linear equivalence of `Representation.wreathTensorTrivialEquiv`. -/
@[simp, grind =]
theorem wreathTensorTrivialEquiv_toLinearEquiv :
    (wreathTensorTrivialEquiv (R := R) (D := D) ι).toLinearEquiv =
      (PiTensorProduct.constantBaseRingEquiv ι R).toLinearEquiv := by
  simp only [wreathTensorTrivialEquiv, Equiv.toLinearEquiv_mk']

/-- Evaluation of `Representation.wreathTensorTrivialEquiv` on a pure tensor. -/
@[simp, grind =]
theorem wreathTensorTrivialEquiv_apply_tprod (c : ι → R) :
    wreathTensorTrivialEquiv (D := D) ι (PiTensorProduct.tprod R c) = ∏ i, c i := by
  simp [wreathTensorTrivialEquiv]

/-- Evaluation of the inverse of `Representation.wreathTensorTrivialEquiv` on a scalar. -/
@[simp, grind =]
theorem wreathTensorTrivialEquiv_symm_apply (r : R) :
    (wreathTensorTrivialEquiv (D := D) ι).symm r = algebraMap R (⨂[R] _ : ι, R) r := by
  rw [← Equiv.coe_symm, wreathTensorTrivialEquiv_toLinearEquiv]
  rfl

end WreathTrivial

/-! ### Contragredient duality commutation for wreath tensor representations -/

section WreathDual

variable {R : Type u} {D : Type v} {M : Type w}
  [CommRing R] [Group D] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Factorwise dual distribution `(⨂ₜ i, φ i) ↦ ((⨂ₜ i, m i) ↦ ∏ i, φ i (m i))` defines an
equivalence `(ρ.dual.wreathTensor ι).Equiv (ρ.wreathTensor ι).dual` of wreath-product
representations for any finite index type `ι` and finite free `R`-module `M`. -/
noncomputable def wreathTensorDualEquiv (ρ : Representation R D M) (ι : Type x) [Fintype ι] :
    (ρ.dual.wreathTensor ι).Equiv (ρ.wreathTensor ι).dual :=
  Representation.Equiv.mk (PiTensorProduct.dualDistribEquiv (R := R) (ι := ι) (M := fun _ ↦ M))
    fun a ↦ by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro φ
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro m
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        wreathTensor_apply_tprod, LinearEquiv.coe_coe, dual_apply, Module.Dual.transpose_apply,
        TauCeti.PermutationWreathProduct.inv_left, SemidirectProduct.inv_right,
        Equiv.Perm.inv_def, Equiv.symm_symm]
      change PiTensorProduct.dualDistrib _ _ = PiTensorProduct.dualDistrib _ _
      rw [PiTensorProduct.dualDistrib_apply, PiTensorProduct.dualDistrib_apply]
      refine (Equiv.prod_comp a.right fun i ↦ φ (a.right.symm i) (ρ (a.left i)⁻¹ (m i))).symm.trans
        ?_
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [_root_.Equiv.symm_apply_apply, Equiv.Perm.smul_def]

/-- Underlying `R`-linear equivalence of `Representation.wreathTensorDualEquiv`. -/
@[simp, grind =]
theorem wreathTensorDualEquiv_toLinearEquiv (ρ : Representation R D M) (ι : Type x) [Fintype ι] :
    (wreathTensorDualEquiv ρ ι).toLinearEquiv =
      PiTensorProduct.dualDistribEquiv (R := R) (ι := ι) (M := fun _ ↦ M) := by
  simp only [wreathTensorDualEquiv, Equiv.toLinearEquiv_mk']

/-- Evaluation of `Representation.wreathTensorDualEquiv` on pure tensors. -/
@[simp, grind =]
theorem wreathTensorDualEquiv_tprod_apply_tprod (ρ : Representation R D M) (ι : Type x) [Fintype ι]
    (φ : ι → Module.Dual R M) (m : ι → M) :
    wreathTensorDualEquiv ρ ι (⨂ₜ[R] i, φ i) (⨂ₜ[R] i, m i) = ∏ i, φ i (m i) :=
  PiTensorProduct.dualDistrib_apply φ m

end WreathDual

end Representation

namespace Subgroup

open TauCeti

section TrivialAndTop

variable {R : Type u} {G : Type v} [CommSemiring R] [Group G]

/-- Factorwise multiplication `⨂ₜ x, c x ↦ ∏ x, c x` identifies the tensor induction of the
trivial representation on `R` from a finite-index subgroup `U ≤ G` with the trivial representation
of `G` on `R`. -/
noncomputable def tensorInducedTrivialEquiv (U : Subgroup G) [U.FiniteIndex]
    (s : U.LeftTransversal) :
    (U.tensorInducedRepresentation s (Representation.trivial R U R)).Equiv
      (Representation.trivial R G R) :=
  let _ := U.fintypeQuotientOfFiniteIndex
  Representation.Equiv.mk (PiTensorProduct.constantBaseRingEquiv (G ⧸ U) R).toLinearEquiv fun g ↦ by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro c
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      tensorInducedRepresentation_apply_tprod, Representation.trivial_apply,
      LinearEquiv.coe_coe, AlgEquiv.coe_toLinearEquiv,
      PiTensorProduct.constantBaseRingEquiv_tprod]
    exact Equiv.prod_comp (MulAction.toPerm g⁻¹) c

/-- Evaluation of `Subgroup.tensorInducedTrivialEquiv` on a pure tensor over `G ⧸ U`. -/
@[simp, grind =]
theorem tensorInducedTrivialEquiv_apply_tprod (U : Subgroup G) [U.FiniteIndex]
    [Fintype (G ⧸ U)] (s : U.LeftTransversal) (c : G ⧸ U → R) :
    tensorInducedTrivialEquiv U s (PiTensorProduct.tprod R c) = ∏ x : G ⧸ U, c x := by
  simp only [tensorInducedTrivialEquiv, Representation.Equiv.mk_apply,
    AlgEquiv.coe_toLinearEquiv, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact congrArg
    (fun inst : Fintype (G ⧸ U) ↦ @Finset.prod (G ⧸ U) R _ (@Finset.univ (G ⧸ U) inst) c)
    (Subsingleton.elim _ _)

/-- Evaluation of the inverse of `Subgroup.tensorInducedTrivialEquiv` on a scalar. -/
@[simp, grind =]
theorem tensorInducedTrivialEquiv_symm_apply (U : Subgroup G) [U.FiniteIndex]
    (s : U.LeftTransversal) (r : R) :
    (tensorInducedTrivialEquiv U s).symm r = algebraMap R (⨂[R] _ : G ⧸ U, R) r := by
  let _ := U.fintypeQuotientOfFiniteIndex
  rw [← Representation.Equiv.coe_symm]
  simp only [tensorInducedTrivialEquiv, Representation.Equiv.toLinearEquiv_mk']
  rfl

/-- Tensor induction from the improper subgroup `⊤ : Subgroup G` along any left transversal `s`
is canonically equivalent to the original representation `ρ`, sending `⨂ₜ x, m x` to
`ρ (leftTransversalRep ⊤ s 1) (m 1)`. -/
noncomputable def tensorInducedTopEquiv (s : (⊤ : Subgroup G).LeftTransversal)
    {M : Type w} [AddCommMonoid M] [Module R M] (ρ : Representation R G M) :
    ((⊤ : Subgroup G).tensorInducedRepresentation s (ρ.comp (⊤ : Subgroup G).subtype)).Equiv ρ :=
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  let t₀ := leftTransversalRep (⊤ : Subgroup G) s (1 : G ⧸ (⊤ : Subgroup G))
  let eM : M ≃ₗ[R] M :=
    LinearEquiv.ofLinearMap (ρ t₀) (ρ t₀⁻¹)
      (by ext x; simp [← mul_apply_eq_comp, ← map_mul])
      (by ext x; simp [← mul_apply_eq_comp, ← map_mul])
  Representation.Equiv.mk
    ((PiTensorProduct.subsingletonEquiv (1 : G ⧸ (⊤ : Subgroup G))).trans eM) fun g ↦ by
      apply PiTensorProduct.ext
      ext m
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        tensorInducedRepresentation_apply_tprod, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply, PiTensorProduct.subsingletonEquiv_apply_tprod,
        eM, LinearEquiv.coe_ofLinearMap, MonoidHom.comp_apply, Subgroup.coe_subtype,
        monomialHom_left]
      have h1 : g⁻¹ • (1 : G ⧸ (⊤ : Subgroup G)) = 1 := Subsingleton.elim _ _
      rw [h1, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      congr 2
      simp [t₀, lWord_def, h1, mul_assoc]

/-- Evaluation of `Subgroup.tensorInducedTopEquiv` on a pure tensor. -/
@[simp, grind =]
theorem tensorInducedTopEquiv_apply_tprod (s : (⊤ : Subgroup G).LeftTransversal)
    {M : Type w} [AddCommMonoid M] [Module R M] (ρ : Representation R G M)
    (m : G ⧸ (⊤ : Subgroup G) → M) :
    tensorInducedTopEquiv s ρ (PiTensorProduct.tprod R m) =
      ρ (leftTransversalRep (⊤ : Subgroup G) s (1 : G ⧸ (⊤ : Subgroup G)))
        (m (1 : G ⧸ (⊤ : Subgroup G))) := by
  simp [tensorInducedTopEquiv]

/-- Evaluation of the inverse of `Subgroup.tensorInducedTopEquiv`. -/
@[simp, grind =]
theorem tensorInducedTopEquiv_symm_apply (s : (⊤ : Subgroup G).LeftTransversal)
    {M : Type w} [AddCommMonoid M] [Module R M] (ρ : Representation R G M) (x : M) :
    (tensorInducedTopEquiv s ρ).symm x =
      PiTensorProduct.tprod R fun _ ↦
        ρ (leftTransversalRep (⊤ : Subgroup G) s (1 : G ⧸ (⊤ : Subgroup G)))⁻¹ x := by
  apply (tensorInducedTopEquiv s ρ).injective
  simp [← mul_apply_eq_comp, ← map_mul]

end TrivialAndTop

section RankAndFDRep

/-- Over a commutative ring `R` satisfying `StrongRankCondition`, the `R`-rank of the carrier of
`U.tensorInducedRepresentation s ρ` for a finite-index subgroup `U ≤ G` and a finitely generated
free `R`-module `M` is `(Module.finrank R M) ^ U.index`. -/
@[simp]
theorem finrank_tensorInducedRepresentation {R : Type u} [CommRing R] [StrongRankCondition R]
    {G : Type v} [Group G] (U : Subgroup G) [U.FiniteIndex]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] :
    Module.finrank R (⨂[R] _ : G ⧸ U, M) = (Module.finrank R M) ^ U.index := by
  let _ := U.fintypeQuotientOfFiniteIndex
  rw [PiTensorProduct.finrank_piTensorProduct]
  simp [U.index_eq_card]

variable {k : Type u} {G : Type v} [CommRing k] [Group G] (U : Subgroup G) [U.FiniteIndex]

/-- Bundled finite-dimensional tensor-induced representation in `FDRep k G`, obtained by shrinking
the carrier `⨂[k] _ : G ⧸ U, V` into the universe of `k` via `FDRep.ofShrink`. -/
noncomputable def tensorIndFDRep (s : U.LeftTransversal) (V : FDRep k U) : FDRep k G :=
  let _ := U.fintypeQuotientOfFiniteIndex
  FDRep.ofShrink (U.tensorInducedRepresentation s V.ρ)

/-- Definitional equation for `Subgroup.tensorIndFDRep`. -/
theorem tensorIndFDRep_def (s : U.LeftTransversal) (V : FDRep k U) :
    U.tensorIndFDRep s V =
      (let _ := U.fintypeQuotientOfFiniteIndex
      FDRep.ofShrink (U.tensorInducedRepresentation s V.ρ)) := by
  rfl

/-- Canonical representation equivalence between `(U.tensorIndFDRep s V).ρ` and the unbundled
tensor-induced representation `U.tensorInducedRepresentation s V.ρ`. -/
noncomputable def tensorIndFDRepEquiv (s : U.LeftTransversal) (V : FDRep k U) :
    Representation.Equiv (U.tensorIndFDRep s V).ρ (U.tensorInducedRepresentation s V.ρ) :=
  let _ := U.fintypeQuotientOfFiniteIndex
  FDRep.ofShrinkEquiv (U.tensorInducedRepresentation s V.ρ)

/-- Over a commutative ring `k` satisfying `StrongRankCondition`, the rank of
`U.tensorIndFDRep s V` for a finite free `k`-module `V` is `(Module.finrank k V) ^ U.index`. -/
@[simp]
theorem finrank_tensorIndFDRep [StrongRankCondition k] (s : U.LeftTransversal)
    (V : FDRep k U) [Module.Free k V] :
    Module.finrank k (U.tensorIndFDRep s V) = (Module.finrank k V) ^ U.index := by
  let _ := U.fintypeQuotientOfFiniteIndex
  change Module.finrank k (FDRep.ofShrink (U.tensorInducedRepresentation s V.ρ)) = _
  rw [FDRep.finrank_ofShrink, finrank_tensorInducedRepresentation]

/-- Change of left transversal induces a canonical isomorphism of bundled tensor-induced
representations in `FDRep k G`. -/
noncomputable def tensorIndFDRepChangeTransversalIso (s t : U.LeftTransversal) (V : FDRep k U) :
    U.tensorIndFDRep t V ≅ U.tensorIndFDRep s V := by
  let e := (U.tensorIndFDRepEquiv t V).trans
    ((U.tensorInducedChangeTransversal s t V.ρ).trans (U.tensorIndFDRepEquiv s V).symm)
  exact e.toLinearEquiv.toFDRepIso fun g x ↦
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

/-- An isomorphism `V ≅ W` in `FDRep k U` induces a canonical isomorphism
`U.tensorIndFDRep s V ≅ U.tensorIndFDRep s W` in `FDRep k G`. -/
noncomputable def tensorIndFDRepIsoOfIso (s : U.LeftTransversal) {V W : FDRep k U} (i : V ≅ W) :
    U.tensorIndFDRep s V ≅ U.tensorIndFDRep s W := by
  let e := (U.tensorIndFDRepEquiv s V).trans
    (((FDRep.isoToEquiv i).tensorInduced s).trans (U.tensorIndFDRepEquiv s W).symm)
  exact e.toLinearEquiv.toFDRepIso fun g x ↦
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

end RankAndFDRep

/-! ### Contragredient duality commutation for subgroup tensor induction -/

section Duality

variable {R : Type u} {G : Type v} {M : Type w}
  [CommRing R] [Group G] (U : Subgroup G) [U.FiniteIndex]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Contragredient duality commutes with subgroup tensor induction: pulling
`Representation.wreathTensorDualEquiv ρ (G ⧸ U)` back along `U.monomialHom s` defines a canonical
`G`-equivariant equivalence
`(U.tensorInducedRepresentation s ρ.dual).Equiv (U.tensorInducedRepresentation s ρ).dual`. -/
noncomputable def tensorInducedDualEquiv (s : U.LeftTransversal) (ρ : Representation R U M) :
    (U.tensorInducedRepresentation s ρ.dual).Equiv (U.tensorInducedRepresentation s ρ).dual :=
  let _ := U.fintypeQuotientOfFiniteIndex
  Representation.Equiv.mk
    (PiTensorProduct.dualDistribEquiv (R := R) (ι := G ⧸ U) (M := fun _ ↦ M))
    fun g ↦ by
      apply LinearMap.ext
      intro z
      apply LinearMap.ext
      intro w
      have h := LinearMap.congr_fun
        (LinearMap.congr_fun
          ((ρ.wreathTensorDualEquiv (G ⧸ U)).toIntertwiningMap.isIntertwining'
            (U.monomialHom s g)) z) w
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.dual_apply,
        Module.Dual.transpose_apply]
      rw [tensorInducedRepresentation_apply, tensorInducedRepresentation_apply, map_inv]
      dsimp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
        Representation.Equiv.coe_toIntertwiningMap, Representation.wreathTensorDualEquiv,
        Representation.Equiv.mk_apply, Representation.dual_apply,
        Module.Dual.transpose_apply] at h
      exact h

/-- Evaluation of `Subgroup.tensorInducedDualEquiv` on pure tensors over `G ⧸ U`. -/
@[simp, grind =]
theorem tensorInducedDualEquiv_tprod_apply_tprod [Fintype (G ⧸ U)] (s : U.LeftTransversal)
    (ρ : Representation R U M) (φ : G ⧸ U → Module.Dual R M) (m : G ⧸ U → M) :
    tensorInducedDualEquiv U s ρ (⨂ₜ[R] x, φ x) (⨂ₜ[R] x, m x) = ∏ x : G ⧸ U, φ x (m x) := by
  have h : tensorInducedDualEquiv U s ρ (⨂ₜ[R] x, φ x) (⨂ₜ[R] x, m x) =
      @PiTensorProduct.dualDistrib (G ⧸ U) R _ _ _ _ U.finite_quotient_of_finiteIndex
        (⨂ₜ[R] x, φ x) (⨂ₜ[R] x, m x) := rfl
  rw [h, PiTensorProduct.dualDistrib_apply]

/-- Compatibility of `Subgroup.tensorInducedDualEquiv` with change of left transversal `s, t`. -/
theorem tensorInducedDualEquiv_trans_dual_tensorInducedChangeTransversal
    (s t : U.LeftTransversal) (ρ : Representation R U M) :
    (tensorInducedDualEquiv U t ρ).trans (U.tensorInducedChangeTransversal s t ρ).dual =
      (U.tensorInducedChangeTransversal s t ρ.dual).trans (tensorInducedDualEquiv U s ρ) := by
  let _ := U.fintypeQuotientOfFiniteIndex
  apply Representation.Equiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro φ
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro m
  change ((tensorInducedDualEquiv U t ρ).trans (U.tensorInducedChangeTransversal s t ρ).dual)
      (⨂ₜ[R] x, φ x) (⨂ₜ[R] x, m x) =
    ((U.tensorInducedChangeTransversal s t ρ.dual).trans (tensorInducedDualEquiv U s ρ))
      (⨂ₜ[R] x, φ x) (⨂ₜ[R] x, m x)
  simp only [Representation.Equiv.trans_apply, Representation.Equiv.dual_apply_apply,
    tensorInducedChangeTransversal_symm, tensorInducedChangeTransversal_apply_tprod,
    tensorInducedDualEquiv_tprod_apply_tprod, Representation.dual_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hinv : ((U.monomialChangeTransversal s t).left x)⁻¹ =
      (U.monomialChangeTransversal t s).left x := by ext; simp [transversalDiff_def]
  rw [hinv]

/-- Tensor induction from a finite-index subgroup preserves contragredient self-duality on finite
free `R`-modules. -/
theorem nonempty_dual_equiv_tensorInducedRepresentation (s : U.LeftTransversal)
    {ρ : Representation R U M} (hρ : Nonempty (ρ.dual.Equiv ρ)) :
    Nonempty ((U.tensorInducedRepresentation s ρ).dual.Equiv
      (U.tensorInducedRepresentation s ρ)) := by
  obtain ⟨e⟩ := hρ
  exact ⟨(tensorInducedDualEquiv U s ρ).symm.trans (e.tensorInduced s)⟩

end Duality

section DualityFDRep

variable {k : Type u} {G : Type v} [Field k] [Group G] (U : Subgroup G) [U.FiniteIndex]

/-- Bundled contragredient duality isomorphism for `Subgroup.tensorIndFDRep` in `FDRep k G`:
`U.tensorIndFDRep s (FDRep.of (Representation.dual V.ρ)) ≅
FDRep.of (Representation.dual (U.tensorIndFDRep s V).ρ)`. -/
noncomputable def tensorIndFDRepDualIso (s : U.LeftTransversal) (V : FDRep k U) :
    U.tensorIndFDRep s (FDRep.of (Representation.dual V.ρ)) ≅
      FDRep.of (Representation.dual (U.tensorIndFDRep s V).ρ) := by
  let e1 := U.tensorIndFDRepEquiv s (FDRep.of (Representation.dual V.ρ))
  let e2 : Representation.Equiv
      (U.tensorInducedRepresentation s (FDRep.of (Representation.dual V.ρ)).ρ)
      (Representation.dual (U.tensorInducedRepresentation s V.ρ)) :=
    FDRep.of_ρ' (Representation.dual V.ρ) ▸ U.tensorInducedDualEquiv s V.ρ
  let e3 : Representation.Equiv
      (Representation.dual (U.tensorInducedRepresentation s V.ρ))
      (FDRep.of (Representation.dual (U.tensorIndFDRep s V).ρ)).ρ :=
    FDRep.of_ρ' (Representation.dual (U.tensorIndFDRep s V).ρ) ▸
      (U.tensorIndFDRepEquiv s V).symm.dual
  let e := e1.trans (e2.trans e3)
  exact e.toLinearEquiv.toFDRepIso fun g x ↦
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

/-- Bundled contragredient self-duality preservation under `Subgroup.tensorIndFDRep` over a
field `k`. -/
theorem nonempty_dual_iso_tensorIndFDRep (s : U.LeftTransversal) {V : FDRep k U}
    (hV : Nonempty (FDRep.of (Representation.dual V.ρ) ≅ V)) :
    Nonempty (FDRep.of (Representation.dual (U.tensorIndFDRep s V).ρ) ≅ U.tensorIndFDRep s V) := by
  obtain ⟨i⟩ := hV
  exact ⟨(U.tensorIndFDRepDualIso s V).symm ≪≫ U.tensorIndFDRepIsoOfIso s i⟩

end DualityFDRep

end Subgroup

/-! ### Evens–Schur linear-character tensor induction and group transfer -/

namespace MonoidHom

open TauCeti

/-- For any finite-index subgroup `U ≤ G` and any global homomorphism `ψ : G →* A` into a
commutative group `A`, the transfer of the restriction `ψ.comp U.subtype` equals `ψ ^ U.index`. -/
@[simp]
theorem transfer_comp_subtype {G A : Type*} [Group G] [CommGroup A] (U : Subgroup G)
    [U.FiniteIndex] (ψ : G →* A) :
    MonoidHom.transfer (ψ.comp U.subtype) = ψ ^ U.index := by
  let _ := U.fintypeQuotientOfFiniteIndex
  let t : G ⧸ U → G := Quotient.out
  have ht : ∀ q : G ⧸ U, (QuotientGroup.mk (t q) : G ⧸ U) = q := QuotientGroup.out_eq'
  ext g
  rw [TauCeti.transfer_eq_prod_lWord t ht, MonoidHom.pow_apply]
  have hterm (x : G ⧸ U) :
      (ψ.comp U.subtype) ⟨lWord U t x g, lWord_mem U t ht x g⟩ =
        (ψ (t x))⁻¹ * ψ g * ψ (t (g⁻¹ • x)) := by
    simp [lWord_def]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← U.index_eq_card]
  have hperm : ∏ x : G ⧸ U, ψ (t (g⁻¹ • x)) = ∏ x : G ⧸ U, ψ (t x) :=
    Equiv.prod_comp (MulAction.toPerm g⁻¹) fun x ↦ ψ (t x)
  rw [hperm, Finset.prod_inv_distrib, mul_right_comm, inv_mul_cancel, one_mul]

end MonoidHom

namespace Subgroup

open TauCeti

section LinearCharacterTransfer

variable {R : Type u} {G : Type v} [CommSemiring R] [Group G]
  (U : Subgroup G) [U.FiniteIndex] (s : U.LeftTransversal)

/-- **Evens–Schur linear-character tensor induction.** Factorwise multiplication
`⨂ₜ x, c x ↦ ∏ x, c x` defines a canonical `G`-equivariant equivalence between the tensor
induction of `Representation.ofLinearCharacter χ` and the one-dimensional representation attached
to Schur's group-theoretic transfer `MonoidHom.transfer χ`. -/
noncomputable def tensorInducedOfLinearCharacterEquiv (χ : U →* Rˣ) :
    (U.tensorInducedRepresentation s (Representation.ofLinearCharacter χ)).Equiv
      (Representation.ofLinearCharacter (MonoidHom.transfer χ)) :=
  let _ := U.fintypeQuotientOfFiniteIndex
  Representation.Equiv.mk (PiTensorProduct.constantBaseRingEquiv (G ⧸ U) R).toLinearEquiv fun g ↦ by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro c
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      tensorInducedRepresentation_apply_tprod, Representation.ofLinearCharacter_apply,
      LinearEquiv.coe_coe, AlgEquiv.coe_toLinearEquiv,
      PiTensorProduct.constantBaseRingEquiv_tprod, monomialHom_left, Finset.prod_mul_distrib,
      TauCeti.transfer_eq_prod_lWord (leftTransversalRep U s) (leftTransversalRep_mk U s),
      Units.coe_prod]
    exact congrArg (fun p ↦ (∏ q : G ⧸ U, (χ ⟨lWord U (leftTransversalRep U s) q g,
      lWord_mem U _ (leftTransversalRep_mk U s) q g⟩ : R)) * p)
      (Equiv.prod_comp (MulAction.toPerm g⁻¹) c)

/-- Evaluation of `Subgroup.tensorInducedOfLinearCharacterEquiv` on a pure tensor over `G ⧸ U`. -/
@[simp, grind =]
theorem tensorInducedOfLinearCharacterEquiv_apply_tprod [Fintype (G ⧸ U)] (χ : U →* Rˣ)
    (c : G ⧸ U → R) :
    tensorInducedOfLinearCharacterEquiv U s χ (PiTensorProduct.tprod R c) = ∏ x : G ⧸ U, c x := by
  simp only [tensorInducedOfLinearCharacterEquiv, Representation.Equiv.mk_apply,
    AlgEquiv.coe_toLinearEquiv, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact congrArg
    (fun inst : Fintype (G ⧸ U) ↦ @Finset.prod (G ⧸ U) R _ (@Finset.univ (G ⧸ U) inst) c)
    (Subsingleton.elim _ _)

/-- Evaluation of the inverse of `Subgroup.tensorInducedOfLinearCharacterEquiv` on a scalar. -/
@[simp, grind =]
theorem tensorInducedOfLinearCharacterEquiv_symm_apply (χ : U →* Rˣ) (r : R) :
    (tensorInducedOfLinearCharacterEquiv U s χ).symm r =
      algebraMap R (⨂[R] _ : G ⧸ U, R) r := by
  let _ := U.fintypeQuotientOfFiniteIndex
  rw [← Representation.Equiv.coe_symm]
  simp only [tensorInducedOfLinearCharacterEquiv, Representation.Equiv.toLinearEquiv_mk']
  rfl

/-- Tensor induction of the restriction `(Representation.ofLinearCharacter ψ).comp U.subtype` of a
global multiplicative character `ψ : G →* Rˣ` is canonically equivalent to
`Representation.ofLinearCharacter (ψ ^ U.index)`. -/
noncomputable def tensorInducedCompOfLinearCharacterEquiv (ψ : G →* Rˣ) :
    (U.tensorInducedRepresentation s ((Representation.ofLinearCharacter ψ).comp U.subtype)).Equiv
      (Representation.ofLinearCharacter (ψ ^ U.index)) :=
  (Representation.ofLinearCharacter_comp ψ U.subtype ▸
    U.tensorInducedOfLinearCharacterEquiv s (ψ.comp U.subtype)).trans
    (MonoidHom.transfer_comp_subtype U ψ ▸ Representation.Equiv.refl _)

end LinearCharacterTransfer

section LinearCharacterFDRep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]
  (U : Subgroup G) [U.FiniteIndex] (s : U.LeftTransversal)

/-- Bundled isomorphism `U.tensorIndFDRep s (FDRep.ofLinearCharacter χ) ≅
FDRep.ofLinearCharacter (MonoidHom.transfer χ)` in `FDRep k G`. -/
noncomputable def tensorIndFDRepOfLinearCharacterIso (χ : U →* kˣ) :
    U.tensorIndFDRep s (FDRep.ofLinearCharacter χ) ≅
      FDRep.ofLinearCharacter (MonoidHom.transfer χ) := by
  rw [FDRep.ofLinearCharacter_def, FDRep.ofLinearCharacter_def]
  let e1 := U.tensorIndFDRepEquiv s (FDRep.of (Representation.ofLinearCharacter χ))
  let e2 : Representation.Equiv
      (U.tensorInducedRepresentation s (FDRep.of (Representation.ofLinearCharacter χ)).ρ)
      (FDRep.of (Representation.ofLinearCharacter (MonoidHom.transfer χ))).ρ :=
    FDRep.of_ρ' (Representation.ofLinearCharacter χ) ▸
      FDRep.of_ρ' (Representation.ofLinearCharacter (MonoidHom.transfer χ)) ▸
      U.tensorInducedOfLinearCharacterEquiv s χ
  let e := e1.trans e2
  exact e.toLinearEquiv.toFDRepIso fun g x ↦
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

/-- Bundled isomorphism identifying tensor induction of a restricted global linear character with
its `U.index`-th power in `FDRep k G`. -/
noncomputable def tensorIndFDRepCompOfLinearCharacterIso (ψ : G →* kˣ) :
    U.tensorIndFDRep s ((Action.res (FGModuleCat k) U.subtype).obj (FDRep.ofLinearCharacter ψ)) ≅
      FDRep.ofLinearCharacter (ψ ^ U.index) :=
  (FDRep.actionRes_obj_ofLinearCharacter U.subtype ψ ▸
    U.tensorIndFDRepOfLinearCharacterIso s (ψ.comp U.subtype)) ≪≫
    eqToIso (by rw [MonoidHom.transfer_comp_subtype])

end LinearCharacterFDRep

section LinearCharacterTrace

variable {k : Type u} {G : Type v} [Field k] [Group G]
  (U : Subgroup G) [U.FiniteIndex] (s : U.LeftTransversal)

/-- Over a field `k`, the trace character of `U.tensorInducedRepresentation s
(Representation.ofLinearCharacter χ)` at `g : G` equals `(MonoidHom.transfer χ g : k)`. -/
@[simp]
theorem char_tensorInducedRepresentation_ofLinearCharacter
    (χ : U →* kˣ) (g : G) :
    (U.tensorInducedRepresentation s (Representation.ofLinearCharacter χ)).character g =
      (MonoidHom.transfer χ g : k) := by
  rw [Representation.char_iso (U.tensorInducedOfLinearCharacterEquiv s χ),
    Representation.char_ofLinearCharacter]

/-- Over a field `k`, the trace character of `U.tensorIndFDRep s (FDRep.ofLinearCharacter χ)` at
`g : G` equals `(MonoidHom.transfer χ g : k)`. -/
@[simp]
theorem char_tensorIndFDRep_ofLinearCharacter (χ : U →* kˣ) (g : G) :
    (U.tensorIndFDRep s (FDRep.ofLinearCharacter χ)).character g =
      (MonoidHom.transfer χ g : k) := by
  rw [FDRep.char_iso (U.tensorIndFDRepOfLinearCharacterIso s χ), FDRep.char_ofLinearCharacter]

end LinearCharacterTrace

/-! ### Nontriviality and kernel separation on `C_4` over `ℚ` -/

section ZModFourSeparation

/-- The unique index-`2` subgroup `⟨γ²⟩` of `Multiplicative (ZMod 4)`. -/
abbrev zmodFourIndexTwoSubgroup : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

/-- Membership in `Subgroup.zmodFourIndexTwoSubgroup`: its elements are `1` and
`Multiplicative.ofAdd 2`. -/
theorem mem_zmodFourIndexTwoSubgroup_iff (x : Multiplicative (ZMod 4)) :
    x ∈ zmodFourIndexTwoSubgroup ↔ x = 1 ∨ x = Multiplicative.ofAdd (2 : ZMod 4) := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rw [← ofAdd_zsmul, zsmul_eq_mul]
    have hn : (n : ZMod 4) * 2 = 0 ∨ (n : ZMod 4) * 2 = 2 := by
      generalize (n : ZMod 4) = z
      revert z
      decide
    rcases hn with h | h
    · left; rw [h, ofAdd_zero]
    · right; rw [h]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private local instance instDecidableMemZmodFourIndexTwoSubgroup :
    DecidablePred (· ∈ zmodFourIndexTwoSubgroup) :=
  fun x ↦ decidable_of_iff' _ (mem_zmodFourIndexTwoSubgroup_iff x)

/-- The subgroup `Subgroup.zmodFourIndexTwoSubgroup` has index `2` in `Multiplicative (ZMod 4)`. -/
@[simp]
theorem zmodFourIndexTwoSubgroup_index : zmodFourIndexTwoSubgroup.index = 2 :=
  Subgroup.index_eq_two_of_mul_mem (by decide) (a := Multiplicative.ofAdd (1 : ZMod 4)) (by decide)

/-- The nontrivial multiplicative character `χ_- : U →* ℚˣ` on `zmodFourIndexTwoSubgroup` sending
`1 ↦ 1` and `Multiplicative.ofAdd 2 ↦ -1`. -/
def zmodFourSubgroupMinusChar : zmodFourIndexTwoSubgroup →* ℚˣ where
  toFun u := if (u : Multiplicative (ZMod 4)) = 1 then 1 else -1
  map_one' := rfl
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change (if a * b = 1 then (1 : ℚˣ) else -1) =
      (if a = 1 then 1 else -1) * (if b = 1 then 1 else -1)
    rcases (mem_zmodFourIndexTwoSubgroup_iff a).mp ha with rfl | rfl <;>
      rcases (mem_zmodFourIndexTwoSubgroup_iff b).mp hb with rfl | rfl
    · simp
    · simp [show Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 by decide]
    · simp [show Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 by decide]
    · simp [show Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd 2 = 1 by decide,
        show Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 by decide]

/-- Value of `Subgroup.zmodFourSubgroupMinusChar` at `Multiplicative.ofAdd 2`. -/
@[simp]
theorem zmodFourSubgroupMinusChar_ofAdd_two :
    zmodFourSubgroupMinusChar ⟨Multiplicative.ofAdd (2 : ZMod 4), Subgroup.mem_zpowers _⟩ = -1 := by
  change (if Multiplicative.ofAdd (2 : ZMod 4) = 1 then (1 : ℚˣ) else -1) = -1
  simp [show Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 by decide]

/-- On `C_4 = Multiplicative (ZMod 4)`, the transfer of `zmodFourSubgroupMinusChar` sends the
generator `Multiplicative.ofAdd 1` to `-1` (and is therefore nontrivial). -/
@[simp]
theorem transfer_zmodFourSubgroupMinusChar_ofAdd_one :
    MonoidHom.transfer zmodFourSubgroupMinusChar (Multiplicative.ofAdd (1 : ZMod 4)) = -1 := by
  have hU := zmodFourIndexTwoSubgroup_index
  have hs : Multiplicative.ofAdd (1 : ZMod 4) ∉ zmodFourIndexTwoSubgroup := by decide
  let t := zmodFourIndexTwoSubgroup.indexTwoTransversal (Multiplicative.ofAdd (1 : ZMod 4))
  have ht := Subgroup.indexTwoTransversal_mk hU hs
  let _ := zmodFourIndexTwoSubgroup.fintypeQuotientOfFiniteIndex
  rw [TauCeti.transfer_eq_prod_lWord t ht]
  have hq : (Finset.univ : Finset (Multiplicative (ZMod 4) ⧸ zmodFourIndexTwoSubgroup)) =
      {QuotientGroup.mk 1, QuotientGroup.mk (Multiplicative.ofAdd 1)} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact TauCeti.eq_mk_one_or_eq_mk_of_index_two hU hs q
  have hne : (QuotientGroup.mk 1 : Multiplicative (ZMod 4) ⧸ zmodFourIndexTwoSubgroup) ≠
      QuotientGroup.mk (Multiplicative.ofAdd 1) :=
    (TauCeti.mk_ne_mk_one_of_notMem hs).symm
  rw [hq, Finset.prod_pair hne]
  have hw1 : zmodFourSubgroupMinusChar
      ⟨lWord zmodFourIndexTwoSubgroup t (QuotientGroup.mk 1) (Multiplicative.ofAdd 1),
        lWord_mem zmodFourIndexTwoSubgroup t ht (QuotientGroup.mk 1) (Multiplicative.ofAdd 1)⟩ =
      -1 := by
    change (if lWord zmodFourIndexTwoSubgroup t (QuotientGroup.mk 1) (Multiplicative.ofAdd 1) = 1
      then (1 : ℚˣ) else -1) = -1
    rw [lWord_indexTwoTransversal_mk_one_of_notMem _ hs]
    decide
  have hw2 : zmodFourSubgroupMinusChar
      ⟨lWord zmodFourIndexTwoSubgroup t (QuotientGroup.mk (Multiplicative.ofAdd 1))
          (Multiplicative.ofAdd 1),
        lWord_mem zmodFourIndexTwoSubgroup t ht (QuotientGroup.mk (Multiplicative.ofAdd 1))
          (Multiplicative.ofAdd 1)⟩ = 1 := by
    change (if lWord zmodFourIndexTwoSubgroup t (QuotientGroup.mk (Multiplicative.ofAdd 1))
        (Multiplicative.ofAdd 1) = 1
      then (1 : ℚˣ) else -1) = 1
    rw [lWord_indexTwoTransversal_mk_of_notMem hU hs hs, inv_mul_cancel]
    rfl
  rw [hw1, hw2, mul_one]

/-- The transfer `MonoidHom.transfer zmodFourSubgroupMinusChar` is nontrivial. -/
theorem transfer_zmodFourSubgroupMinusChar_ne_one :
    MonoidHom.transfer zmodFourSubgroupMinusChar ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : Multiplicative (ZMod 4) →* ℚˣ ↦ φ (.ofAdd 1)) h
  rw [transfer_zmodFourSubgroupMinusChar_ofAdd_one, MonoidHom.one_apply] at h1
  exact absurd (congrArg Units.val h1) (by norm_num)

/-- For every left transversal `s` of `zmodFourIndexTwoSubgroup`, the tensor-induced representation
of `zmodFourSubgroupMinusChar` over `ℚ` acts nontrivially on `⨂[ℚ] _ : C_4 ⧸ U, ℚ`. -/
theorem exists_tensorInduced_zmodFourSubgroupMinusChar_apply_ne
    (s : zmodFourIndexTwoSubgroup.LeftTransversal) :
    ∃ (g : Multiplicative (ZMod 4)) (v : ⨂[ℚ] _ : Multiplicative (ZMod 4) ⧸
        zmodFourIndexTwoSubgroup, ℚ),
      zmodFourIndexTwoSubgroup.tensorInducedRepresentation s
        (Representation.ofLinearCharacter zmodFourSubgroupMinusChar) g v ≠ v := by
  let e := zmodFourIndexTwoSubgroup.tensorInducedOfLinearCharacterEquiv s zmodFourSubgroupMinusChar
  refine ⟨Multiplicative.ofAdd 1, e.symm 1, fun hv ↦ ?_⟩
  have heq := congrArg e hv
  have hint := LinearMap.congr_fun
    (e.toIntertwiningMap.isIntertwining' (Multiplicative.ofAdd 1)) (e.symm 1)
  dsimp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
    Representation.Equiv.coe_toIntertwiningMap] at hint
  rw [hint, Representation.Equiv.apply_symm_apply, Representation.ofLinearCharacter_apply,
    transfer_zmodFourSubgroupMinusChar_ofAdd_one] at heq
  norm_num at heq

/-- The global sign character `ψ : Multiplicative (ZMod 4) →* ℚˣ` sending the generator
`Multiplicative.ofAdd 1` to `-1`. -/
noncomputable def zmodFourGlobalSignChar : Multiplicative (ZMod 4) →* ℚˣ :=
  (TauCeti.zmodMonoidHomEquiv 4 ℚˣ).symm ⟨-1, by ext; norm_num⟩

/-- Value of `Subgroup.zmodFourGlobalSignChar` at the generator `Multiplicative.ofAdd 1`. -/
@[simp]
theorem zmodFourGlobalSignChar_ofAdd_one :
    zmodFourGlobalSignChar (Multiplicative.ofAdd (1 : ZMod 4)) = -1 :=
  TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one ⟨-1, by ext; norm_num⟩

/-- The global sign character `zmodFourGlobalSignChar` on `C_4` is nontrivial. -/
theorem zmodFourGlobalSignChar_ne_one : zmodFourGlobalSignChar ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : Multiplicative (ZMod 4) →* ℚˣ ↦ φ (.ofAdd 1)) h
  rw [zmodFourGlobalSignChar_ofAdd_one, MonoidHom.one_apply] at h1
  exact absurd (congrArg Units.val h1) (by norm_num)

/-- Restricting `zmodFourGlobalSignChar` to the index-`2` subgroup `zmodFourIndexTwoSubgroup`
yields the trivial character `1`. -/
@[simp]
theorem zmodFourGlobalSignChar_comp_subtype :
    zmodFourGlobalSignChar.comp zmodFourIndexTwoSubgroup.subtype = 1 := by
  ext ⟨x, hx⟩
  rcases (mem_zmodFourIndexTwoSubgroup_iff x).mp hx with rfl | rfl
  · simp
  · simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, zmodFourGlobalSignChar,
      TauCeti.zmodMonoidHomEquiv_symm_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    norm_num [show (2 : ZMod 4).val = 2 from rfl]

/-- The transfer of `zmodFourGlobalSignChar|_U` from `U = ⟨γ²⟩` to `C_4` is trivial. -/
theorem transfer_zmodFourGlobalSignChar_comp_subtype :
    MonoidHom.transfer (zmodFourGlobalSignChar.comp zmodFourIndexTwoSubgroup.subtype) = 1 := by
  have h1 : (1 : zmodFourIndexTwoSubgroup →* ℚˣ) =
      (1 : Multiplicative (ZMod 4) →* ℚˣ).comp zmodFourIndexTwoSubgroup.subtype := rfl
  rw [zmodFourGlobalSignChar_comp_subtype, h1, MonoidHom.transfer_comp_subtype, one_pow]

/-- Even though `zmodFourGlobalSignChar` is nontrivial on `C_4`, tensor-inducing its restriction
from the index-`2` subgroup `zmodFourIndexTwoSubgroup` yields the trivial `C_4`-representation over
`ℚ`. -/
noncomputable def tensorInducedZmodFourGlobalSignCharEquivTrivial
    (s : zmodFourIndexTwoSubgroup.LeftTransversal) :
    (zmodFourIndexTwoSubgroup.tensorInducedRepresentation s
      ((Representation.ofLinearCharacter zmodFourGlobalSignChar).comp
        zmodFourIndexTwoSubgroup.subtype)).Equiv
      (Representation.trivial ℚ (Multiplicative (ZMod 4)) ℚ) :=
  have hsq : Representation.ofLinearCharacter
      (zmodFourGlobalSignChar ^ zmodFourIndexTwoSubgroup.index) =
      Representation.trivial ℚ (Multiplicative (ZMod 4)) ℚ := by
    rw [← MonoidHom.transfer_comp_subtype, transfer_zmodFourGlobalSignChar_comp_subtype,
      Representation.ofLinearCharacter_one]
  (zmodFourIndexTwoSubgroup.tensorInducedCompOfLinearCharacterEquiv s zmodFourGlobalSignChar).trans
    (hsq ▸ Representation.Equiv.refl _)

end ZModFourSeparation

end Subgroup

end
