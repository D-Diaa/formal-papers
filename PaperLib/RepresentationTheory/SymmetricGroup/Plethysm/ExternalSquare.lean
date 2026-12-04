module

public import PaperLib.LinearAlgebra.SymmetricPower.Pairing
public import PaperLib.RepresentationTheory.Tensor.BinarySquare
public import TauCeti.RepresentationTheory.Tensor.External

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import PaperLib.LinearAlgebra.SymmetricPower.Basic
import PaperLib.RepresentationTheory.Tensor.ExternalKunneth
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.Invariants

/-!
# Symmetric and Exterior Squares of External Tensor Products

For representations $\rho_1 : G \to \mathrm{End}_R(V)$ and $\rho_2 : H \to \mathrm{End}_R(W)$
over a commutative ring $R$, the middle-four interchange
$(V \otimes_R W) \otimes_R (V \otimes_R W) \simeq (V \otimes_R V) \otimes_R (W \otimes_R W)$
is $(G \times H)$-equivariant in every characteristic and intertwines the tensor flip on
$(V \otimes_R W)^{\otimes 2}$ with $\mathrm{comm}_V \otimes \mathrm{comm}_W$. When
$2 \in R^\times$, decomposing the $+1$- and $-1$-eigenspaces yields $(G \times H)$-equivariant
splittings
$$
  \mathrm{Sym}^2(\rho_1 \boxtimes \rho_2)
  \simeq (\mathrm{Sym}^2 \rho_1 \boxtimes \mathrm{Sym}^2 \rho_2)
    \oplus (\bigwedge\nolimits^2 \rho_1 \boxtimes \bigwedge\nolimits^2 \rho_2),
$$
$$
  \bigwedge\nolimits^2(\rho_1 \boxtimes \rho_2)
  \simeq (\mathrm{Sym}^2 \rho_1 \boxtimes \bigwedge\nolimits^2 \rho_2)
    \oplus (\bigwedge\nolimits^2 \rho_1 \boxtimes \mathrm{Sym}^2 \rho_2).
$$

## Main declarations

- **Middle-four interchange and flip comparison**:
  `PaperLib.ExteriorPlethysm.externalTensorTprodEquiv`,
  `PaperLib.ExteriorPlethysm.externalTensorTprodEquiv_comp_comm`,
  `PaperLib.ExteriorPlethysm.externalTensorTprodEquiv_comm_apply`, and eigenspace placement inside
  `(ρ₁.externalTensor ρ₂).symmetricTensorsSubrep` and `antisymmetricTensorsSubrep`.
- **External-square splittings (`Invertible (2 : R)`)**:
  `PaperLib.ExteriorPlethysm.externalTensorTprodSelfEquiv`,
  `PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv` (`_def`, `_symm_apply`,
  `_apply_tprod`, `_apply_tprod_add`, `_apply_tprod_sub`, `_symm_inl_tmul`, `_symm_inr_tmul`),
  `PaperLib.ExteriorPlethysm.nonempty_equiv_symmetricPowerTwo_externalTensor`,
  `PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorEquiv` (`_def`, `_symm_apply`,
  `_apply_ιMulti`, `_apply_ιMulti_sub`, `_apply_ιMulti_add`, `_symm_inl_tmul`, `_symm_inr_tmul`),
  `PaperLib.ExteriorPlethysm.nonempty_equiv_exteriorPowerTwo_externalTensor`.
- **Diagonal `tprod` and contragredient duals**:
  `PaperLib.ExteriorPlethysm.symmetricPowerTwoTprodEquiv`,
  `PaperLib.ExteriorPlethysm.exteriorPowerTwoTprodEquiv`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_symmetricPowerTwo_tprod`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_exteriorPowerTwo_tprod`,
  `PaperLib.ExteriorPlethysm.prodDualEquivDualProd`,
  `PaperLib.ExteriorPlethysm.symmetricPowerDualEquiv`,
  `PaperLib.ExteriorPlethysm.exteriorPowerDualEquiv`,
  `PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorDualEquiv`,
  `PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorDualEquiv`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_symmetricPowerTwo_externalTensor_dual`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_exteriorPowerTwo_externalTensor_dual`,
  `PaperLib.ExteriorPlethysm.symmetricPowerTwoTprodDualEquiv`,
  `PaperLib.ExteriorPlethysm.exteriorPowerTwoTprodDualEquiv`,
  `PaperLib.ExteriorPlethysm.symmetricPowerTwoDualExternalTensorEquiv`,
  `PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorDualFactorsEquiv`,
  `PaperLib.ExteriorPlethysm.exteriorPowerTwoDualExternalTensorEquiv`,
  `PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorDualFactorsEquiv`,
  `PaperLib.ExteriorPlethysm.symmetricPowerTwoDualTprodEquiv`,
  `PaperLib.ExteriorPlethysm.exteriorPowerTwoDualTprodEquiv`.
- **Concrete `[Nontrivial]` witnesses over `ℚ` and `ZMod 2`**:
  `PaperLib.ExteriorPlethysm.finrank_symmetricPower_two_tensorProduct_fin_two_rat`,
  `PaperLib.ExteriorPlethysm.finrank_symmetricPower_two_externalTensor_prod_fin_two_rat`,
  `PaperLib.ExteriorPlethysm.finrank_exteriorPower_two_tensorProduct_fin_two_rat`,
  `PaperLib.ExteriorPlethysm.swapRepRat`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_swapRepRat_externalTensor`,
  `PaperLib.ExteriorPlethysm.finrank_invariants_swapRepF2_exteriorPower`,
  `PaperLib.ExteriorPlethysm.finrank_invariants_swapRepF2_symmetricPower`,
  `PaperLib.ExteriorPlethysm.finrank_invariants_swapRepF2_externalTensor_symmetricPower`,
  `PaperLib.ExteriorPlethysm.finrank_invariants_swapRepF2_externalTensor_symmetricExterior_prod`,
  `PaperLib.ExteriorPlethysm.finrank_invariants_swapRepF2_externalTensor_symmetricPower_ne`,
  `PaperLib.ExteriorPlethysm.isEmpty_equiv_swapRepF2_externalTensor_symmetricPower`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics, vol. 129, Springer, 2004, `doi:10.1007/978-1-4612-0979-9`.
* W. Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry*, London
  Mathematical Society Student Texts, vol. 35, Cambridge University Press, 1997,
  `ISBN:978-0-521-56724-4`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics, vol. 203, Springer-Verlag, New York,
  2001, `doi:10.1007/978-1-4757-6804-6`.
-/

public section

open scoped TensorProduct

namespace PaperLib.ExteriorPlethysm

open Representation

/-! ### Characteristic-free middle-four interchange and flip comparison -/

section ExternalTensorTprod

universe u v v' w₁ w₂ w₃ w₄

variable {R : Type u} {G : Type v} {H : Type v'}
  {A : Type w₁} {B : Type w₂} {C : Type w₃} {D : Type w₄}
  [CommSemiring R] [Monoid G] [Monoid H] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]

/-- Characteristic-free `(G × H)`-equivariant middle-four tensor interchange identifying
`(ρA ⊠ σC) ⊗ (ρB ⊠ σD)` with `(ρA ⊗ ρB) ⊠ (σC ⊗ σD)`. -/
noncomputable def externalTensorTprodEquiv
    (ρA : Representation R G A) (ρB : Representation R G B)
    (σC : Representation R H C) (σD : Representation R H D) :
    ((ρA.externalTensor σC).tprod (ρB.externalTensor σD)).Equiv
      ((ρA.tprod ρB).externalTensor (σC.tprod σD)) :=
  .mk (_root_.TensorProduct.tensorTensorTensorComm R A C B D) fun p ↦ by
    simpa only [tprod_apply, externalTensor_apply] using
      _root_.TensorProduct.tensorTensorTensorComm_comp_map
        (f := ρA p.1) (g := σC p.2) (h := ρB p.1) (j := σD p.2)

/-- Underlying `R`-linear equivalence of `PaperLib.ExteriorPlethysm.externalTensorTprodEquiv`. -/
@[simp] theorem externalTensorTprodEquiv_toLinearEquiv
    (ρA : Representation R G A) (ρB : Representation R G B)
    (σC : Representation R H C) (σD : Representation R H D) :
    (externalTensorTprodEquiv ρA ρB σC σD).toLinearEquiv =
      _root_.TensorProduct.tensorTensorTensorComm R A C B D := by rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.externalTensorTprodEquiv` on fourfold pure tensors. -/
@[simp, grind =] theorem externalTensorTprodEquiv_tmul
    (ρA : Representation R G A) (ρB : Representation R G B)
    (σC : Representation R H C) (σD : Representation R H D) (a : A) (c : C) (b : B) (d : D) :
    externalTensorTprodEquiv ρA ρB σC σD ((a ⊗ₜ[R] c) ⊗ₜ[R] (b ⊗ₜ[R] d)) =
      (a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d) := by rfl

/-- Inverse evaluation of `PaperLib.ExteriorPlethysm.externalTensorTprodEquiv` on fourfold pure
tensors. -/
@[simp, grind =] theorem externalTensorTprodEquiv_symm_tmul
    (ρA : Representation R G A) (ρB : Representation R G B)
    (σC : Representation R H C) (σD : Representation R H D) (a : A) (b : B) (c : C) (d : D) :
    (externalTensorTprodEquiv ρA ρB σC σD).symm ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) =
      (a ⊗ₜ[R] c) ⊗ₜ[R] (b ⊗ₜ[R] d) := by rfl

/-- Under `externalTensorTprodEquiv`, the tensor flip on `(V ⊗[R] W) ⊗[R] (V ⊗[R] W)`
corresponds to `TensorProduct.comm R V V ⊗ TensorProduct.comm R W W`. -/
theorem externalTensorTprodEquiv_comp_comm
    (ρ₁ : Representation R G A) (ρ₂ : Representation R H C) :
    (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).toIntertwiningMap.comp
        (Representation.TensorProduct.comm
          (ρ₁.externalTensor ρ₂) (ρ₁.externalTensor ρ₂)).toIntertwiningMap =
      ((Representation.TensorProduct.comm ρ₁ ρ₁).toIntertwiningMap.externalTensor
        (Representation.TensorProduct.comm ρ₂ ρ₂).toIntertwiningMap).comp
          (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).toIntertwiningMap := by
  apply IntertwiningMap.ext; apply _root_.TensorProduct.ext_fourfold'; intro v₁ w₁ v₂ w₂
  simp only [IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
    IntertwiningMap.toLinearMap_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.TensorProduct.comm_apply,
    externalTensorTprodEquiv_tmul, IntertwiningMap.externalTensor_tmul]

/-- Pointwise flip compatibility of `externalTensorTprodEquiv`. -/
@[simp, grind =] theorem externalTensorTprodEquiv_comm_apply
    (ρ₁ : Representation R G A) (ρ₂ : Representation R H C) (z : (A ⊗[R] C) ⊗[R] (A ⊗[R] C)) :
    externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂
        (_root_.TensorProduct.comm R (A ⊗[R] C) (A ⊗[R] C) z) =
      _root_.TensorProduct.map (_root_.TensorProduct.comm R A A).toLinearMap
        (_root_.TensorProduct.comm R C C).toLinearMap
        (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂ z) := by
  suffices h : (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).toLinearMap ∘ₗ
      (_root_.TensorProduct.comm R (A ⊗[R] C) (A ⊗[R] C)).toLinearMap =
      _root_.TensorProduct.map (_root_.TensorProduct.comm R A A).toLinearMap
        (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
        (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).toLinearMap from LinearMap.congr_fun h z
  apply _root_.TensorProduct.ext_fourfold'; intro _ _ _ _; rfl

end ExternalTensorTprod

section ExternalTensorSubrep

universe u v v' w₁ w₂

variable {R : Type u} {G : Type v} {H : Type v'} {V : Type w₁} {W : Type w₂}
  [CommRing R] [Monoid G] [Monoid H]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private lemma comm_externalTensorTprodEquiv_symm_tmul
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (x : V ⊗[R] V) (y : W ⊗[R] W) :
    _root_.TensorProduct.comm R (V ⊗[R] W) (V ⊗[R] W)
        ((externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).symm (x ⊗ₜ[R] y)) =
      (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).symm
        (_root_.TensorProduct.comm R V V x ⊗ₜ[R] _root_.TensorProduct.comm R W W y) := by
  apply (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).injective
  change externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂ _ = externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂ _
  rw [externalTensorTprodEquiv_comm_apply, Representation.Equiv.apply_symm_apply,
    Representation.Equiv.apply_symm_apply,
    _root_.TensorProduct.map_tmul]
  rfl

/-- Characteristic-free invariance: `Sym²_sub ⊗ Sym²_sub` maps into
`(ρ₁.externalTensor ρ₂).symmetricTensorsSubrep`. -/
theorem externalTensorTprodEquiv_symm_tmul_mem_symmetricTensorsSubrep_of_symm
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) {x : V ⊗[R] V} {y : W ⊗[R] W}
    (hx : x ∈ ρ₁.symmetricTensorsSubrep) (hy : y ∈ ρ₂.symmetricTensorsSubrep) :
    (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).symm (x ⊗ₜ[R] y) ∈
      (ρ₁.externalTensor ρ₂).symmetricTensorsSubrep := by
  rw [mem_symmetricTensorsSubrep_iff] at hx hy ⊢
  rw [comm_externalTensorTprodEquiv_symm_tmul, hx, hy]

/-- Characteristic-free invariance: `⋀²_sub ⊗ ⋀²_sub` maps into
`(ρ₁.externalTensor ρ₂).symmetricTensorsSubrep`. -/
theorem externalTensorTprodEquiv_symm_tmul_mem_symmetricTensorsSubrep_of_antisymm
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) {x : V ⊗[R] V} {y : W ⊗[R] W}
    (hx : x ∈ ρ₁.antisymmetricTensorsSubrep) (hy : y ∈ ρ₂.antisymmetricTensorsSubrep) :
    (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).symm (x ⊗ₜ[R] y) ∈
      (ρ₁.externalTensor ρ₂).symmetricTensorsSubrep := by
  rw [mem_antisymmetricTensorsSubrep_iff] at hx hy
  rw [mem_symmetricTensorsSubrep_iff, comm_externalTensorTprodEquiv_symm_tmul, hx, hy,
    _root_.TensorProduct.neg_tmul, _root_.TensorProduct.tmul_neg, neg_neg]

/-- Characteristic-free invariance: `Sym²_sub ⊗ ⋀²_sub` maps into
`(ρ₁.externalTensor ρ₂).antisymmetricTensorsSubrep`. -/
theorem externalTensorTprodEquiv_symm_tmul_mem_antisymmetricTensorsSubrep_of_symm_antisymm
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) {x : V ⊗[R] V} {y : W ⊗[R] W}
    (hx : x ∈ ρ₁.symmetricTensorsSubrep) (hy : y ∈ ρ₂.antisymmetricTensorsSubrep) :
    (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).symm (x ⊗ₜ[R] y) ∈
      (ρ₁.externalTensor ρ₂).antisymmetricTensorsSubrep := by
  rw [mem_symmetricTensorsSubrep_iff] at hx; rw [mem_antisymmetricTensorsSubrep_iff] at hy ⊢
  rw [comm_externalTensorTprodEquiv_symm_tmul, hx, hy, _root_.TensorProduct.tmul_neg, map_neg]

/-- Characteristic-free invariance: `⋀²_sub ⊗ Sym²_sub` maps into
`(ρ₁.externalTensor ρ₂).antisymmetricTensorsSubrep`. -/
theorem externalTensorTprodEquiv_symm_tmul_mem_antisymmetricTensorsSubrep_of_antisymm_symm
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) {x : V ⊗[R] V} {y : W ⊗[R] W}
    (hx : x ∈ ρ₁.antisymmetricTensorsSubrep) (hy : y ∈ ρ₂.symmetricTensorsSubrep) :
    (externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).symm (x ⊗ₜ[R] y) ∈
      (ρ₁.externalTensor ρ₂).antisymmetricTensorsSubrep := by
  rw [mem_antisymmetricTensorsSubrep_iff] at hx ⊢; rw [mem_symmetricTensorsSubrep_iff] at hy
  rw [comm_externalTensorTprodEquiv_symm_tmul, hx, hy, _root_.TensorProduct.neg_tmul, map_neg]

end ExternalTensorSubrep

/-! ### Splitting of `Sym²(ρ₁ ⊠ ρ₂)` and `⋀²(ρ₁ ⊠ ρ₂)` away from characteristic `2` -/

section ExternalSquareSplitting

universe v v' w₁ w₂

variable {R : Type} {G : Type v} {H : Type v'} {V : Type w₁} {W : Type w₂}
  [CommRing R] [Invertible (2 : R)] [Monoid G] [Monoid H]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Four-summand `(G × H)`-equivariant splitting of
`(ρ₁.externalTensor ρ₂).tprod (ρ₁.externalTensor ρ₂)`. -/
noncomputable def externalTensorTprodSelfEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).tprod (ρ₁.externalTensor ρ₂)).Equiv
      ((((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
          ((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2))).prod
        (((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2)).prod
          ((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2)))) :=
  let e1 := externalTensorProdRight (ρ₁.symmetricPower 2)
    (ρ₂.symmetricPower 2) (ρ₂.exteriorPower 2)
  let e2 := externalTensorProdRight (ρ₁.exteriorPower 2)
    (ρ₂.symmetricPower 2) (ρ₂.exteriorPower 2)
  let eProd : Representation.Equiv
      (((ρ₁.symmetricPower 2).externalTensor
          ((ρ₂.symmetricPower 2).prod (ρ₂.exteriorPower 2))).prod
        ((ρ₁.exteriorPower 2).externalTensor
          ((ρ₂.symmetricPower 2).prod (ρ₂.exteriorPower 2))))
      ((((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
          ((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2))).prod
        (((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
          ((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2)))) :=
    .mk (e1.toLinearEquiv.prodCongr e2.toLinearEquiv) fun p ↦ LinearMap.ext fun x ↦
      Prod.ext (LinearMap.congr_fun (e1.isIntertwining' p) x.1)
        (LinearMap.congr_fun (e2.isIntertwining' p) x.2)
  let eSwap : Representation.Equiv
      ((((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
          ((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2))).prod
        (((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
          ((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2))))
      ((((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
          ((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2))).prod
        (((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2)).prod
          ((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2)))) :=
    .mk { toFun := fun p ↦ ((p.1.1, p.2.2), (p.1.2, p.2.1))
          invFun := fun q ↦ ((q.1.1, q.2.1), (q.2.2, q.1.2))
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      fun _ ↦ LinearMap.ext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  ((externalTensorTprodEquiv ρ₁ ρ₁ ρ₂ ρ₂).trans
    (Representation.Equiv.externalTensor ρ₁.tprodSelfEquivSymmetricExterior
      ρ₂.tprodSelfEquivSymmetricExterior)).trans
    ((externalTensorProdLeft (ρ₁.symmetricPower 2) (ρ₁.exteriorPower 2)
        ((ρ₂.symmetricPower 2).prod (ρ₂.exteriorPower 2))).trans (eProd.trans eSwap))

/-- Evaluation of `PaperLib.ExteriorPlethysm.externalTensorTprodSelfEquiv` on a fourfold pure
tensor. -/
@[simp, grind =] theorem externalTensorTprodSelfEquiv_apply_tmul
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    externalTensorTprodSelfEquiv ρ₁ ρ₂ ((v₁ ⊗ₜ[R] w₁) ⊗ₜ[R] (v₂ ⊗ₜ[R] w₂)) =
      (((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R] (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i),
          exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R] exteriorPower.ιMulti R 2 ![w₁, w₂]),
        ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R] exteriorPower.ιMulti R 2 ![w₁, w₂],
          exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R] (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i))) := by
  dsimp [externalTensorTprodSelfEquiv]
  simp only [externalTensorTprodEquiv_tmul, Representation.Equiv.externalTensor_tmul,
    tprodSelfEquivSymmetricExterior_apply_tmul, externalTensorProdLeft_tmul,
    externalTensorProdRight_tmul]

omit [Invertible (2 : R)] in
private lemma swap_sym_fin_two {M : Type*} [AddCommMonoid M] [Module R M] (x y : M) :
    (⨂ₛ[R] i, (![y, x] : Fin 2 → M) i) = ⨂ₛ[R] i, (![x, y] : Fin 2 → M) i := by
  have hfn : (fun i : Fin 2 ↦ (![y, x] : Fin 2 → M) i) =
      fun i : Fin 2 ↦ (![x, y] : Fin 2 → M) (_root_.Equiv.swap 0 1 i) := by
    funext i; fin_cases i <;> rfl
  rw [hfn, SymmetricPower.tprod_equiv (_root_.Equiv.swap (0 : Fin 2) 1)]

omit [Invertible (2 : R)] in
private lemma swap_ext_fin_two {M : Type*} [AddCommGroup M] [Module R M] (x y : M) :
    exteriorPower.ιMulti R 2 ![y, x] = -exteriorPower.ιMulti R 2 ![x, y] := by
  have hfn : (![y, x] : Fin 2 → M) = ![x, y] ∘ _root_.Equiv.swap (0 : Fin 2) 1 := by
    funext i; fin_cases i <;> rfl
  rw [hfn, (exteriorPower.ιMulti R 2).map_swap _ (by decide)]

private lemma tprodSelfEquivSymmetricExterior_comm_apply
    {M : Type*} [AddCommGroup M] [Module R M] (ρ : Representation R G M) (z : M ⊗[R] M) :
    ρ.tprodSelfEquivSymmetricExterior (_root_.TensorProduct.comm R M M z) =
      ((ρ.tprodSelfEquivSymmetricExterior z).1, -(ρ.tprodSelfEquivSymmetricExterior z).2) := by
  suffices h : ρ.tprodSelfEquivSymmetricExterior.toLinearMap ∘ₗ
      (_root_.TensorProduct.comm R M M).toLinearMap =
      (LinearMap.prodMap LinearMap.id (-LinearMap.id)).comp
        ρ.tprodSelfEquivSymmetricExterior.toLinearMap from LinearMap.congr_fun h z
  apply _root_.TensorProduct.ext'; intro x y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul,
    LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.neg_apply]
  change ρ.tprodSelfEquivSymmetricExterior (y ⊗ₜ[R] x) =
    ((ρ.tprodSelfEquivSymmetricExterior (x ⊗ₜ[R] y)).1,
      -(ρ.tprodSelfEquivSymmetricExterior (x ⊗ₜ[R] y)).2)
  rw [tprodSelfEquivSymmetricExterior_apply_tmul, tprodSelfEquivSymmetricExterior_apply_tmul,
    swap_sym_fin_two, swap_ext_fin_two]

private lemma externalTensorTprodSelfEquiv_comm_apply
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (z : (V ⊗[R] W) ⊗[R] (V ⊗[R] W)) :
    externalTensorTprodSelfEquiv ρ₁ ρ₂ (_root_.TensorProduct.comm R _ _ z) =
      ((externalTensorTprodSelfEquiv ρ₁ ρ₂ z).1, -(externalTensorTprodSelfEquiv ρ₁ ρ₂ z).2) := by
  suffices h : (externalTensorTprodSelfEquiv ρ₁ ρ₂).toLinearMap ∘ₗ
      (_root_.TensorProduct.comm R (V ⊗[R] W) (V ⊗[R] W)).toLinearMap =
      (LinearMap.prodMap LinearMap.id (-LinearMap.id)).comp
        (externalTensorTprodSelfEquiv ρ₁ ρ₂).toLinearMap from LinearMap.congr_fun h z
  apply _root_.TensorProduct.ext_fourfold'; intro v₁ w₁ v₂ w₂
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul,
    LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.neg_apply]
  change externalTensorTprodSelfEquiv ρ₁ ρ₂ ((v₂ ⊗ₜ[R] w₂) ⊗ₜ[R] (v₁ ⊗ₜ[R] w₁)) =
    ((externalTensorTprodSelfEquiv ρ₁ ρ₂ ((v₁ ⊗ₜ[R] w₁) ⊗ₜ[R] (v₂ ⊗ₜ[R] w₂))).1,
      -(externalTensorTprodSelfEquiv ρ₁ ρ₂ ((v₁ ⊗ₜ[R] w₁) ⊗ₜ[R] (v₂ ⊗ₜ[R] w₂))).2)
  rw [externalTensorTprodSelfEquiv_apply_tmul, externalTensorTprodSelfEquiv_apply_tmul,
    swap_sym_fin_two v₂ v₁, swap_sym_fin_two w₂ w₁, swap_ext_fin_two v₂ v₁,
    swap_ext_fin_two w₂ w₁]
  ext <;> simp [_root_.TensorProduct.neg_tmul, _root_.TensorProduct.tmul_neg]

private lemma eq_zero_of_neg_eq_self {M : Type*} [AddCommGroup M] [Module R M]
    {x : M} (hx : -x = x) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by rw [two_smul]; nth_rewrite 1 [← hx]; rw [neg_add_cancel]
  calc x = (⅟(2 : R) * 2) • x := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • (2 : R) • x := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

private lemma roundtrip_fst_of_comm {M A B C D : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (comm : M →ₗ[R] M) (e₁ : M ≃ₗ[R] A × B) (e₂ : M ≃ₗ[R] C × D)
    (h₁ : ∀ z, e₁ (comm z) = ((e₁ z).1, -(e₁ z).2))
    (h₂ : ∀ z, e₂ (comm z) = ((e₂ z).1, -(e₂ z).2)) (a : A) :
    (e₁ (e₂.symm ((e₂ (e₁.symm (a, 0))).1, 0))).1 = a := by
  have hz : comm (e₁.symm (a, 0)) = e₁.symm (a, 0) :=
    e₁.injective (by rw [h₁, e₁.apply_symm_apply, neg_zero])
  have h2z := congrArg (Prod.snd ∘ e₂) hz; simp only [Function.comp_apply, h₂] at h2z
  have hpair : ((e₂ (e₁.symm (a, 0))).1, (0 : D)) = e₂ (e₁.symm (a, 0)) :=
    Prod.ext rfl (eq_zero_of_neg_eq_self (R := R) h2z).symm
  rw [hpair, e₂.symm_apply_apply, e₁.apply_symm_apply]

private lemma roundtrip_snd_of_comm {M A B C D : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (comm : M →ₗ[R] M) (e₁ : M ≃ₗ[R] A × B) (e₂ : M ≃ₗ[R] C × D)
    (h₁ : ∀ z, e₁ (comm z) = ((e₁ z).1, -(e₁ z).2))
    (h₂ : ∀ z, e₂ (comm z) = ((e₂ z).1, -(e₂ z).2)) (b : B) :
    (e₁ (e₂.symm ((0 : C), (e₂ (e₁.symm (0, b))).2))).2 = b := by
  have hz : comm (e₁.symm (0, b)) = -e₁.symm (0, b) :=
    e₁.injective (by rw [h₁, map_neg, e₁.apply_symm_apply]; ext <;> simp)
  have h1z := congrArg (Prod.fst ∘ e₂) hz
  simp only [Function.comp_apply, h₂, map_neg, Prod.fst_neg] at h1z
  have hpair : ((0 : C), (e₂ (e₁.symm (0, b))).2) = e₂ (e₁.symm (0, b)) :=
    Prod.ext (eq_zero_of_neg_eq_self (R := R) h1z.symm).symm rfl
  rw [hpair, e₂.symm_apply_apply, e₁.apply_symm_apply]

/-- When `2` is invertible in `R`, `Sym²(ρ₁ ⊠ ρ₂)` decomposes `(G × H)`-equivariantly as
`(Sym² ρ₁ ⊠ Sym² ρ₂) ⊕ (⋀² ρ₁ ⊠ ⋀² ρ₂)`. -/
noncomputable def symmetricPowerTwoExternalTensorEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).symmetricPower 2).Equiv
      (((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
        ((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2))) :=
  let fwd := (IntertwiningMap.fst R _ _).comp
    ((externalTensorTprodSelfEquiv ρ₁ ρ₂).toIntertwiningMap.comp
      (((ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.symm.toIntertwiningMap).comp
        (IntertwiningMap.inl R _ _)))
  let inv := (IntertwiningMap.fst R _ _).comp
    (((ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.toIntertwiningMap).comp
      (((externalTensorTprodSelfEquiv ρ₁ ρ₂).symm.toIntertwiningMap).comp
        (IntertwiningMap.inl R _ _)))
  .mk
    (LinearEquiv.ofLinearMap fwd.toLinearMap inv.toLinearMap
      (LinearMap.ext fun p ↦ by
        exact roundtrip_fst_of_comm
          (_root_.TensorProduct.comm R (V ⊗[R] W) (V ⊗[R] W)).toLinearMap
          (externalTensorTprodSelfEquiv ρ₁ ρ₂).toLinearEquiv
          (ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.toLinearEquiv
          (externalTensorTprodSelfEquiv_comm_apply ρ₁ ρ₂)
          (tprodSelfEquivSymmetricExterior_comm_apply (ρ₁.externalTensor ρ₂)) p)
      (LinearMap.ext fun x ↦ by
        exact roundtrip_fst_of_comm
          (_root_.TensorProduct.comm R (V ⊗[R] W) (V ⊗[R] W)).toLinearMap
          (ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.toLinearEquiv
          (externalTensorTprodSelfEquiv ρ₁ ρ₂).toLinearEquiv
          (tprodSelfEquivSymmetricExterior_comm_apply (ρ₁.externalTensor ρ₂))
          (externalTensorTprodSelfEquiv_comm_apply ρ₁ ρ₂) x))
    fwd.isIntertwining'

/-- Definitional formula for `PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv`. -/
theorem symmetricPowerTwoExternalTensorEquiv_def
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (x : Sym[R]^2(V ⊗[R] W)) :
    symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂ x =
      (externalTensorTprodSelfEquiv ρ₁ ρ₂
        ((ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.symm (x, 0))).1 := by rfl

/-- Inverse formula for `PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv`. -/
theorem symmetricPowerTwoExternalTensorEquiv_symm_apply
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W)
    (p : (Sym[R]^2V ⊗[R] Sym[R]^2W) × (⋀[R]^2 V ⊗[R] ⋀[R]^2 W)) :
    (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).symm p =
      ((ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior
        ((externalTensorTprodSelfEquiv ρ₁ ρ₂).symm (p, 0))).1 := by rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv` on `(v₁⊗w₁) ⊗ₛ
(v₂⊗w₂)`.
-/
@[simp, grind =] theorem symmetricPowerTwoExternalTensorEquiv_apply_tprod
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂
        (⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] : Fin 2 → V ⊗[R] W) i) =
      ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R] (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i),
        exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R] exteriorPower.ιMulti R 2 ![w₁, w₂]) := by
  rw [symmetricPowerTwoExternalTensorEquiv_def, tprodSelfEquivSymmetricExterior_symm_apply,
    map_zero, add_zero, SymmetricPower.toTensorSquare_tprod, map_smul, map_add,
    TauCeti.tensorProductEquivTensorSquare_symm_tprod,
    TauCeti.tensorProductEquivTensorSquare_symm_tprod]
  simp only [_root_.Equiv.swap_apply_left, _root_.Equiv.swap_apply_right, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_smul, map_add, externalTensorTprodSelfEquiv_apply_tmul]
  rw [swap_sym_fin_two v₂ v₁, swap_sym_fin_two w₂ w₁, swap_ext_fin_two v₂ v₁,
    swap_ext_fin_two w₂ w₁, _root_.TensorProduct.neg_tmul, _root_.TensorProduct.tmul_neg, neg_neg]
  simp only [Prod.smul_fst, Prod.fst_add, ← two_smul R, invOf_smul_smul]

/-- Symmetrized pure-tensor identity for
`PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv`:
`(v₁ ⊗ w₁) ⊗ₛ (v₂ ⊗ w₂) + (v₁ ⊗ w₂) ⊗ₛ (v₂ ⊗ w₁)` maps to
`((2 : R) • ((v₁ ⊗ₛ v₂) ⊗ (w₁ ⊗ₛ w₂)), 0)`. -/
theorem symmetricPowerTwoExternalTensorEquiv_apply_tprod_add
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂
        ((⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] : Fin 2 → V ⊗[R] W) i) +
          (⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁] : Fin 2 → V ⊗[R] W) i)) =
      ((2 : R) • ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R]
        (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i)), 0) := by
  rw [map_add, symmetricPowerTwoExternalTensorEquiv_apply_tprod,
    symmetricPowerTwoExternalTensorEquiv_apply_tprod, swap_sym_fin_two w₂ w₁,
    swap_ext_fin_two w₂ w₁, _root_.TensorProduct.tmul_neg]
  ext <;> simp [two_smul]

/-- Antisymmetrized pure-tensor identity for
`PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv`.
-/
theorem symmetricPowerTwoExternalTensorEquiv_apply_tprod_sub
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂
        ((⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] : Fin 2 → V ⊗[R] W) i) -
          (⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁] : Fin 2 → V ⊗[R] W) i)) =
      (0, (2 : R) • (exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R]
        exteriorPower.ιMulti R 2 ![w₁, w₂])) := by
  rw [map_sub, symmetricPowerTwoExternalTensorEquiv_apply_tprod,
    symmetricPowerTwoExternalTensorEquiv_apply_tprod, swap_sym_fin_two w₂ w₁,
    swap_ext_fin_two w₂ w₁, _root_.TensorProduct.tmul_neg]
  ext <;> simp [two_smul, sub_eq_add_neg]

/-- Inverse evaluation of `PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv` on
`Sym² V ⊗ Sym² W`. -/
@[simp, grind =] theorem symmetricPowerTwoExternalTensorEquiv_symm_inl_tmul
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).symm
        ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R]
          (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i), 0) =
      ⅟(2 : R) • ((⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] : Fin 2 → V ⊗[R] W) i) +
        (⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁] : Fin 2 → V ⊗[R] W) i)) := by
  apply (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).injective
  change (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂) _ =
    (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂) _
  rw [Representation.Equiv.apply_symm_apply, map_smul,
    symmetricPowerTwoExternalTensorEquiv_apply_tprod_add,
    Prod.smul_mk, smul_zero, smul_smul, invOf_mul_self, one_smul]

/-- Inverse evaluation of `PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv` on
`⋀² V ⊗ ⋀² W`. -/
@[simp, grind =] theorem symmetricPowerTwoExternalTensorEquiv_symm_inr_tmul
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).symm
        (0, exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R] exteriorPower.ιMulti R 2 ![w₁, w₂]) =
      ⅟(2 : R) • ((⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] : Fin 2 → V ⊗[R] W) i) -
        (⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁] : Fin 2 → V ⊗[R] W) i)) := by
  apply (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).injective
  change (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂) _ =
    (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂) _
  rw [Representation.Equiv.apply_symm_apply, map_smul,
    symmetricPowerTwoExternalTensorEquiv_apply_tprod_sub,
    Prod.smul_mk, smul_zero, smul_smul, invOf_mul_self, one_smul]

/-- Nonemptiness of the `(G × H)`-equivariant splitting of `Sym²(ρ₁ ⊠ ρ₂)`. -/
theorem nonempty_equiv_symmetricPowerTwo_externalTensor
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    Nonempty (((ρ₁.externalTensor ρ₂).symmetricPower 2).Equiv
      (((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
        ((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2)))) :=
  ⟨symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂⟩

/-- When `2` is invertible in `R`, `⋀²(ρ₁ ⊠ ρ₂)` decomposes `(G × H)`-equivariantly as
`(Sym² ρ₁ ⊠ ⋀² ρ₂) ⊕ (⋀² ρ₁ ⊠ Sym² ρ₂)`. -/
noncomputable def exteriorPowerTwoExternalTensorEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).exteriorPower 2).Equiv
      (((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2)).prod
        ((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2))) :=
  let fwd := (IntertwiningMap.snd R _ _).comp
    ((externalTensorTprodSelfEquiv ρ₁ ρ₂).toIntertwiningMap.comp
      (((ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.symm.toIntertwiningMap).comp
        (IntertwiningMap.inr R _ _)))
  let inv := (IntertwiningMap.snd R _ _).comp
    (((ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.toIntertwiningMap).comp
      (((externalTensorTprodSelfEquiv ρ₁ ρ₂).symm.toIntertwiningMap).comp
        (IntertwiningMap.inr R _ _)))
  .mk
    (LinearEquiv.ofLinearMap fwd.toLinearMap inv.toLinearMap
      (LinearMap.ext fun q ↦ by
        exact roundtrip_snd_of_comm
          (_root_.TensorProduct.comm R (V ⊗[R] W) (V ⊗[R] W)).toLinearMap
          (externalTensorTprodSelfEquiv ρ₁ ρ₂).toLinearEquiv
          (ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.toLinearEquiv
          (externalTensorTprodSelfEquiv_comm_apply ρ₁ ρ₂)
          (tprodSelfEquivSymmetricExterior_comm_apply (ρ₁.externalTensor ρ₂)) q)
      (LinearMap.ext fun y ↦ by
        exact roundtrip_snd_of_comm
          (_root_.TensorProduct.comm R (V ⊗[R] W) (V ⊗[R] W)).toLinearMap
          (ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.toLinearEquiv
          (externalTensorTprodSelfEquiv ρ₁ ρ₂).toLinearEquiv
          (tprodSelfEquivSymmetricExterior_comm_apply (ρ₁.externalTensor ρ₂))
          (externalTensorTprodSelfEquiv_comm_apply ρ₁ ρ₂) y))
    fwd.isIntertwining'

/-- Definitional formula for `PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorEquiv`. -/
theorem exteriorPowerTwoExternalTensorEquiv_def
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (y : ⋀[R]^2 (V ⊗[R] W)) :
    exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂ y =
      (externalTensorTprodSelfEquiv ρ₁ ρ₂
        ((ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior.symm (0, y))).2 := by rfl

/-- Inverse formula for `PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorEquiv`. -/
theorem exteriorPowerTwoExternalTensorEquiv_symm_apply
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W)
    (q : (Sym[R]^2V ⊗[R] ⋀[R]^2 W) × (⋀[R]^2 V ⊗[R] Sym[R]^2W)) :
    (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).symm q =
      ((ρ₁.externalTensor ρ₂).tprodSelfEquivSymmetricExterior
        ((externalTensorTprodSelfEquiv ρ₁ ρ₂).symm (0, q))).2 := by rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorEquiv` on `(v₁⊗w₁) ∧
(v₂⊗w₂)`.
-/
@[simp, grind =] theorem exteriorPowerTwoExternalTensorEquiv_apply_ιMulti
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂
        (exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂]) =
      ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R] exteriorPower.ιMulti R 2 ![w₁, w₂],
        exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R] (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i)) := by
  rw [exteriorPowerTwoExternalTensorEquiv_def, tprodSelfEquivSymmetricExterior_symm_apply,
    map_zero, zero_add, exteriorPower.toTensorSquare_ιMulti, map_smul, map_sub,
    TauCeti.tensorProductEquivTensorSquare_symm_tprod,
    TauCeti.tensorProductEquivTensorSquare_symm_tprod]
  simp only [_root_.Equiv.swap_apply_left, _root_.Equiv.swap_apply_right, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_smul, map_sub, externalTensorTprodSelfEquiv_apply_tmul]
  rw [swap_sym_fin_two v₂ v₁, swap_sym_fin_two w₂ w₁, swap_ext_fin_two v₂ v₁,
    swap_ext_fin_two w₂ w₁, _root_.TensorProduct.neg_tmul, _root_.TensorProduct.tmul_neg]
  simp only [Prod.smul_snd, Prod.snd_sub]
  rw [Prod.mk_sub_mk, sub_eq_add_neg, sub_eq_add_neg, ← _root_.TensorProduct.tmul_neg,
    ← _root_.TensorProduct.neg_tmul, ← two_smul R, ← two_smul R, ← Prod.smul_mk,
    invOf_smul_smul]

/-- Antisymmetrized pure-wedge identity for
`PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorEquiv`.
-/
theorem exteriorPowerTwoExternalTensorEquiv_apply_ιMulti_sub
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂
        (exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] -
          exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁]) =
      ((2 : R) • ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R]
        exteriorPower.ιMulti R 2 ![w₁, w₂]), 0) := by
  rw [map_sub, exteriorPowerTwoExternalTensorEquiv_apply_ιMulti,
    exteriorPowerTwoExternalTensorEquiv_apply_ιMulti, swap_sym_fin_two w₂ w₁,
    swap_ext_fin_two w₂ w₁, _root_.TensorProduct.tmul_neg]
  ext <;> simp [two_smul, sub_eq_add_neg]

/-- Symmetrized pure-wedge identity for
`PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorEquiv`. -/
theorem exteriorPowerTwoExternalTensorEquiv_apply_ιMulti_add
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂
        (exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] +
          exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁]) =
      (0, (2 : R) • (exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R]
        (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i))) := by
  rw [map_add, exteriorPowerTwoExternalTensorEquiv_apply_ιMulti,
    exteriorPowerTwoExternalTensorEquiv_apply_ιMulti, swap_sym_fin_two w₂ w₁,
    swap_ext_fin_two w₂ w₁, _root_.TensorProduct.tmul_neg]
  ext <;> simp [two_smul]

/-- Inverse evaluation of `PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorEquiv` on
`Sym² V ⊗ ⋀² W`. -/
@[simp, grind =] theorem exteriorPowerTwoExternalTensorEquiv_symm_inl_tmul
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).symm
        ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R] exteriorPower.ιMulti R 2 ![w₁, w₂], 0) =
      ⅟(2 : R) • (exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] -
        exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁]) := by
  apply (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).injective
  change (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂) _ =
    (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂) _
  rw [Representation.Equiv.apply_symm_apply, map_smul,
    exteriorPowerTwoExternalTensorEquiv_apply_ιMulti_sub,
    Prod.smul_mk, smul_zero, smul_smul, invOf_mul_self, one_smul]

/-- Inverse evaluation of `PaperLib.ExteriorPlethysm.exteriorPowerTwoExternalTensorEquiv` on
`⋀² V ⊗ Sym² W`. -/
@[simp, grind =] theorem exteriorPowerTwoExternalTensorEquiv_symm_inr_tmul
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) (v₁ v₂ : V) (w₁ w₂ : W) :
    (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).symm
        (0, exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R] (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i)) =
      ⅟(2 : R) • (exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] +
        exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁]) := by
  apply (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).injective
  change (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂) _ =
    (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂) _
  rw [Representation.Equiv.apply_symm_apply, map_smul,
    exteriorPowerTwoExternalTensorEquiv_apply_ιMulti_add,
    Prod.smul_mk, smul_zero, smul_smul, invOf_mul_self, one_smul]

/-- Nonemptiness of the `(G × H)`-equivariant splitting of `⋀²(ρ₁ ⊠ ρ₂)`. -/
theorem nonempty_equiv_exteriorPowerTwo_externalTensor
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    Nonempty (((ρ₁.externalTensor ρ₂).exteriorPower 2).Equiv
      (((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2)).prod
        ((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2)))) :=
  ⟨exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂⟩

end ExternalSquareSplitting

/-! ### Diagonal `tprod` specializations and contragredient duals -/

section DiagonalTprod

universe v w₁ w₂

variable {R : Type} {G : Type v} {V : Type w₁} {W : Type w₂}
  [CommRing R] [Invertible (2 : R)] [Monoid G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Diagonal restriction (`G = H`) decomposing `Sym²(ρ₁ ⊗ ρ₂)`. -/
noncomputable def symmetricPowerTwoTprodEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    ((ρ₁.tprod ρ₂).symmetricPower 2).Equiv
      (((ρ₁.symmetricPower 2).tprod (ρ₂.symmetricPower 2)).prod
        ((ρ₁.exteriorPower 2).tprod (ρ₂.exteriorPower 2))) :=
  .mk (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).toLinearEquiv fun g ↦ by
    have h := (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).isIntertwining' (g, g)
    have h1 : (ρ₁.tprod ρ₂).symmetricPower 2 g = (ρ₁.externalTensor ρ₂).symmetricPower 2 (g, g) :=
      by simp [symmetricPower_apply, tprod_apply, externalTensor_apply]
    have h2 : (((ρ₁.symmetricPower 2).tprod (ρ₂.symmetricPower 2)).prod
          ((ρ₁.exteriorPower 2).tprod (ρ₂.exteriorPower 2))) g =
        (((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).prod
          ((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2))) (g, g) :=
      congrArg₂ LinearMap.prodMap (by simp [tprod_apply, externalTensor_apply])
        (by simp [tprod_apply, externalTensor_apply])
    simpa only [Representation.Equiv.toLinearEquiv_toLinearMap, h1, h2] using h

/-- Underlying `R`-linear equivalence of `PaperLib.ExteriorPlethysm.symmetricPowerTwoTprodEquiv`. -/
@[simp] theorem symmetricPowerTwoTprodEquiv_toLinearEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    (symmetricPowerTwoTprodEquiv ρ₁ ρ₂).toLinearEquiv =
      (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).toLinearEquiv := by rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.symmetricPowerTwoTprodEquiv` on a pure symmetric
tensor. -/
@[simp, grind =] theorem symmetricPowerTwoTprodEquiv_apply_tprod
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) (v₁ v₂ : V) (w₁ w₂ : W) :
    symmetricPowerTwoTprodEquiv ρ₁ ρ₂
        (⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] : Fin 2 → V ⊗[R] W) i) =
      ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R] (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i),
        exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R] exteriorPower.ιMulti R 2 ![w₁, w₂]) :=
  symmetricPowerTwoExternalTensorEquiv_apply_tprod ρ₁ ρ₂ v₁ v₂ w₁ w₂

/-- Symmetrized pure-tensor evaluation of
`PaperLib.ExteriorPlethysm.symmetricPowerTwoTprodEquiv`. -/
theorem symmetricPowerTwoTprodEquiv_apply_tprod_add
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) (v₁ v₂ : V) (w₁ w₂ : W) :
    symmetricPowerTwoTprodEquiv ρ₁ ρ₂
        ((⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂] : Fin 2 → V ⊗[R] W) i) +
          (⨂ₛ[R] i, (![v₁ ⊗ₜ[R] w₂, v₂ ⊗ₜ[R] w₁] : Fin 2 → V ⊗[R] W) i)) =
      ((2 : R) • ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R]
        (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i)), 0) :=
  symmetricPowerTwoExternalTensorEquiv_apply_tprod_add ρ₁ ρ₂ v₁ v₂ w₁ w₂

/-- Nonemptiness of the diagonal `tprod` symmetric-square splitting. -/
theorem nonempty_equiv_symmetricPowerTwo_tprod
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    Nonempty (((ρ₁.tprod ρ₂).symmetricPower 2).Equiv
      (((ρ₁.symmetricPower 2).tprod (ρ₂.symmetricPower 2)).prod
        ((ρ₁.exteriorPower 2).tprod (ρ₂.exteriorPower 2)))) :=
  ⟨symmetricPowerTwoTprodEquiv ρ₁ ρ₂⟩

/-- Diagonal restriction (`G = H`) decomposing `⋀²(ρ₁ ⊗ ρ₂)`. -/
noncomputable def exteriorPowerTwoTprodEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    ((ρ₁.tprod ρ₂).exteriorPower 2).Equiv
      (((ρ₁.symmetricPower 2).tprod (ρ₂.exteriorPower 2)).prod
        ((ρ₁.exteriorPower 2).tprod (ρ₂.symmetricPower 2))) :=
  .mk (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).toLinearEquiv fun g ↦ by
    have h := (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).isIntertwining' (g, g)
    have h1 : (ρ₁.tprod ρ₂).exteriorPower 2 g = (ρ₁.externalTensor ρ₂).exteriorPower 2 (g, g) :=
      by simp [exteriorPower_apply, tprod_apply, externalTensor_apply]
    have h2 : (((ρ₁.symmetricPower 2).tprod (ρ₂.exteriorPower 2)).prod
          ((ρ₁.exteriorPower 2).tprod (ρ₂.symmetricPower 2))) g =
        (((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2)).prod
          ((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2))) (g, g) :=
      congrArg₂ LinearMap.prodMap (by simp [tprod_apply, externalTensor_apply])
        (by simp [tprod_apply, externalTensor_apply])
    simpa only [Representation.Equiv.toLinearEquiv_toLinearMap, h1, h2] using h

/-- Underlying `R`-linear equivalence of `PaperLib.ExteriorPlethysm.exteriorPowerTwoTprodEquiv`. -/
@[simp] theorem exteriorPowerTwoTprodEquiv_toLinearEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    (exteriorPowerTwoTprodEquiv ρ₁ ρ₂).toLinearEquiv =
      (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).toLinearEquiv := by rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.exteriorPowerTwoTprodEquiv` on a pure exterior
square. -/
@[simp, grind =] theorem exteriorPowerTwoTprodEquiv_apply_ιMulti
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) (v₁ v₂ : V) (w₁ w₂ : W) :
    exteriorPowerTwoTprodEquiv ρ₁ ρ₂
        (exteriorPower.ιMulti R 2 ![v₁ ⊗ₜ[R] w₁, v₂ ⊗ₜ[R] w₂]) =
      ((⨂ₛ[R] i, (![v₁, v₂] : Fin 2 → V) i) ⊗ₜ[R] exteriorPower.ιMulti R 2 ![w₁, w₂],
        exteriorPower.ιMulti R 2 ![v₁, v₂] ⊗ₜ[R] (⨂ₛ[R] i, (![w₁, w₂] : Fin 2 → W) i)) :=
  exteriorPowerTwoExternalTensorEquiv_apply_ιMulti ρ₁ ρ₂ v₁ v₂ w₁ w₂

/-- Nonemptiness of the diagonal `tprod` exterior-square splitting. -/
theorem nonempty_equiv_exteriorPowerTwo_tprod
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    Nonempty (((ρ₁.tprod ρ₂).exteriorPower 2).Equiv
      (((ρ₁.symmetricPower 2).tprod (ρ₂.exteriorPower 2)).prod
        ((ρ₁.exteriorPower 2).tprod (ρ₂.symmetricPower 2)))) :=
  ⟨exteriorPowerTwoTprodEquiv ρ₁ ρ₂⟩

end DiagonalTprod

section DualHelpers

universe u v w₁ w₂

/-- Characteristic-free equivariant equivalence `σ₁^∨ × σ₂^∨ ≃ (σ₁ × σ₂)^∨`. -/
noncomputable def prodDualEquivDualProd {R : Type u} {G : Type v} {M₁ : Type w₁} {M₂ : Type w₂}
    [CommSemiring R] [Group G] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    (σ₁ : Representation R G M₁) (σ₂ : Representation R G M₂) :
    (σ₁.dual.prod σ₂.dual).Equiv (σ₁.prod σ₂).dual :=
  .mk (Module.dualProdDualEquivDual R M₁ M₂) fun g ↦ by
    ext p x <;> simp [dual_apply, Module.Dual.transpose_apply]

/-- Underlying `R`-linear equivalence of `PaperLib.ExteriorPlethysm.prodDualEquivDualProd`. -/
@[simp] theorem prodDualEquivDualProd_toLinearEquiv
    {R : Type u} {G : Type v} {M₁ : Type w₁} {M₂ : Type w₂}
    [CommSemiring R] [Group G] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    (σ₁ : Representation R G M₁) (σ₂ : Representation R G M₂) :
    (prodDualEquivDualProd σ₁ σ₂).toLinearEquiv = Module.dualProdDualEquivDual R M₁ M₂ := by rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.prodDualEquivDualProd` on a pair of linear forms. -/
@[simp, grind =] theorem prodDualEquivDualProd_apply
    {R : Type u} {G : Type v} {M₁ : Type w₁} {M₂ : Type w₂}
    [CommSemiring R] [Group G] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    (σ₁ : Representation R G M₁) (σ₂ : Representation R G M₂)
    (φ : Module.Dual R M₁) (ψ : Module.Dual R M₂) (x : M₁) (y : M₂) :
    prodDualEquivDualProd σ₁ σ₂ (φ, ψ) (x, y) = φ x + ψ y := by rfl

/-- When `d!` is a unit in `R` and `M` is finite free, `(ρ^∨).symmetricPower d` is equivariantly
equivalent to `(ρ.symmetricPower d)^∨`. -/
noncomputable def symmetricPowerDualEquiv
    {R : Type} {G : Type v} {M : Type w₁} [CommSemiring R] [Group G]
    [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (ρ : Representation R G M) (d : ℕ) (hd : IsUnit (d.factorial : R)) :
    (ρ.dual.symmetricPower d).Equiv (ρ.symmetricPower d).dual :=
  .mk (SymmetricPower.dualEquiv (R := R) (M := M) (n := d) hd) fun g ↦ by
    apply LinearMap.ext; intro Φ; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, symmetricPower_apply,
      SymmetricPower.dualEquiv_apply, dual_apply, Module.Dual.transpose_apply]
    exact (SymmetricPower.pairingDual_map_right (ρ g⁻¹) Φ x).symm

/-- Underlying `R`-linear equivalence of `PaperLib.ExteriorPlethysm.symmetricPowerDualEquiv`. -/
@[simp] theorem symmetricPowerDualEquiv_toLinearEquiv
    {R : Type} {G : Type v} {M : Type w₁} [CommSemiring R] [Group G]
    [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (ρ : Representation R G M) (d : ℕ) (hd : IsUnit (d.factorial : R)) :
    (symmetricPowerDualEquiv ρ d hd).toLinearEquiv = SymmetricPower.dualEquiv hd := by rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.symmetricPowerDualEquiv` on pure symmetric tensors. -/
@[simp, grind =] theorem symmetricPowerDualEquiv_apply_tprod
    {R : Type} {G : Type v} {M : Type w₁} [CommSemiring R] [Group G]
    [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (ρ : Representation R G M) (d : ℕ) (hd : IsUnit (d.factorial : R))
    (φ : Fin d → Module.Dual R M) (v : Fin d → M) :
    symmetricPowerDualEquiv ρ d hd (⨂ₛ[R] i, φ i) (⨂ₛ[R] j, v j) =
      (Matrix.of fun i j ↦ φ i (v j)).permanent := by
  classical
  change SymmetricPower.dualEquiv (n := d) hd (⨂ₛ[R] i, φ i) (⨂ₛ[R] j, v j) = _
  rw [SymmetricPower.dualEquiv_apply, SymmetricPower.pairingDual_tprod_tprod]

private lemma exteriorPower_pairingDual_map_dualMap
    {R : Type u} {M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (d : ℕ)
    (Ψ : ⋀[R]^d (Module.Dual R N)) (x : ⋀[R]^d M) :
    exteriorPower.pairingDual R M d (exteriorPower.map d f.dualMap Ψ) x =
      exteriorPower.pairingDual R N d Ψ (exteriorPower.map d f x) := by
  have hmap : (exteriorPower.pairingDual R M d).comp (exteriorPower.map d f.dualMap) =
      (exteriorPower.map d f).dualMap.comp (exteriorPower.pairingDual R N d) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro φ
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply]
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp [exteriorPower.pairingDual_ιMulti_ιMulti]
  exact LinearMap.congr_fun₂ hmap Ψ x

/-- When `M` is finite free, `(ρ^∨).exteriorPower d` is equivariantly equivalent to
`(ρ.exteriorPower d)^∨` in every characteristic. -/
noncomputable def exteriorPowerDualEquiv
    {R : Type u} {G : Type v} {M : Type w₁} [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (ρ : Representation R G M) (d : ℕ) :
    (ρ.dual.exteriorPower d).Equiv (ρ.exteriorPower d).dual :=
  .mk (LinearEquiv.ofBijective (exteriorPower.pairingDual R M d)
      (exteriorPower.bijective_pairingDual R M d)) fun g ↦ by
    apply LinearMap.ext; intro Φ; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, exteriorPower_apply,
      LinearEquiv.ofBijective_apply, dual_apply, Module.Dual.transpose_apply]
    exact exteriorPower_pairingDual_map_dualMap (ρ g⁻¹) d Φ x

/-- Underlying `R`-linear map of `PaperLib.ExteriorPlethysm.exteriorPowerDualEquiv`. -/
@[simp] theorem exteriorPowerDualEquiv_toLinearMap
    {R : Type u} {G : Type v} {M : Type w₁} [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (ρ : Representation R G M) (d : ℕ) :
    (exteriorPowerDualEquiv ρ d).toLinearMap = exteriorPower.pairingDual R M d := by rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.exteriorPowerDualEquiv` on pure wedges via
determinants. -/
@[simp, grind =] theorem exteriorPowerDualEquiv_apply_ιMulti
    {R : Type u} {G : Type v} {M : Type w₁} [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (ρ : Representation R G M) (d : ℕ) (φ : Fin d → Module.Dual R M) (v : Fin d → M) :
    exteriorPowerDualEquiv ρ d (exteriorPower.ιMulti R d φ) (exteriorPower.ιMulti R d v) =
      Matrix.det (n := Fin d) (.of (fun i j ↦ φ j (v i))) :=
  exteriorPower.pairingDual_ιMulti_ιMulti φ v

end DualHelpers

section DualExternalSquare

universe v v' w₁ w₂

variable {R : Type} {G : Type v} {H : Type v'} {V : Type w₁} {W : Type w₂}
  [CommRing R] [Invertible (2 : R)] [Group G] [Group H]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Dualized external symmetric-square splitting for arbitrary modules. -/
noncomputable def symmetricPowerTwoExternalTensorDualEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).symmetricPower 2).dual.Equiv
      ((((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).dual).prod
        (((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2)).dual)) :=
  (symmetricPowerTwoExternalTensorEquiv ρ₁ ρ₂).dual.trans (prodDualEquivDualProd _ _).symm

/-- Nonemptiness of the dualized external symmetric-square splitting. -/
theorem nonempty_equiv_symmetricPowerTwo_externalTensor_dual
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    Nonempty (((ρ₁.externalTensor ρ₂).symmetricPower 2).dual.Equiv
      ((((ρ₁.symmetricPower 2).externalTensor (ρ₂.symmetricPower 2)).dual).prod
        (((ρ₁.exteriorPower 2).externalTensor (ρ₂.exteriorPower 2)).dual))) :=
  ⟨symmetricPowerTwoExternalTensorDualEquiv ρ₁ ρ₂⟩

/-- Dualized external exterior-square splitting for arbitrary modules. -/
noncomputable def exteriorPowerTwoExternalTensorDualEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).exteriorPower 2).dual.Equiv
      ((((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2)).dual).prod
        (((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2)).dual)) :=
  (exteriorPowerTwoExternalTensorEquiv ρ₁ ρ₂).dual.trans (prodDualEquivDualProd _ _).symm

/-- Nonemptiness of the dualized external exterior-square splitting. -/
theorem nonempty_equiv_exteriorPowerTwo_externalTensor_dual
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    Nonempty (((ρ₁.externalTensor ρ₂).exteriorPower 2).dual.Equiv
      ((((ρ₁.symmetricPower 2).externalTensor (ρ₂.exteriorPower 2)).dual).prod
        (((ρ₁.exteriorPower 2).externalTensor (ρ₂.symmetricPower 2)).dual))) :=
  ⟨exteriorPowerTwoExternalTensorDualEquiv ρ₁ ρ₂⟩

/-- Diagonal (`G = H`) dualized symmetric-square splitting for arbitrary modules. -/
noncomputable def symmetricPowerTwoTprodDualEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    ((ρ₁.tprod ρ₂).symmetricPower 2).dual.Equiv
      ((((ρ₁.symmetricPower 2).tprod (ρ₂.symmetricPower 2)).dual).prod
        (((ρ₁.exteriorPower 2).tprod (ρ₂.exteriorPower 2)).dual)) :=
  (symmetricPowerTwoTprodEquiv ρ₁ ρ₂).dual.trans (prodDualEquivDualProd _ _).symm

/-- Diagonal (`G = H`) dualized exterior-square splitting for arbitrary modules. -/
noncomputable def exteriorPowerTwoTprodDualEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    ((ρ₁.tprod ρ₂).exteriorPower 2).dual.Equiv
      ((((ρ₁.symmetricPower 2).tprod (ρ₂.exteriorPower 2)).dual).prod
        (((ρ₁.exteriorPower 2).tprod (ρ₂.symmetricPower 2)).dual)) :=
  (exteriorPowerTwoTprodEquiv ρ₁ ρ₂).dual.trans (prodDualEquivDualProd _ _).symm

section FiniteFreeDual

variable [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]

/-- Finite-free dual symmetric-square splitting:
`(Sym²(ρ₁ ⊠ ρ₂))^∨ ≃ (Sym²(ρ₁^∨) ⊠ Sym²(ρ₂^∨)) ⊕ (⋀²(ρ₁^∨) ⊠ ⋀²(ρ₂^∨))`. -/
noncomputable def symmetricPowerTwoDualExternalTensorEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).symmetricPower 2).dual.Equiv
      (((ρ₁.dual.symmetricPower 2).externalTensor (ρ₂.dual.symmetricPower 2)).prod
        ((ρ₁.dual.exteriorPower 2).externalTensor (ρ₂.dual.exteriorPower 2))) :=
  let h2 : IsUnit ((2 : ℕ).factorial : R) := by
    simpa [Nat.factorial_two] using isUnit_of_invertible (2 : R)
  let e1 := (externalTensorDual (ρ₁.symmetricPower 2) (ρ₂.symmetricPower 2)).symm.trans
    (Representation.Equiv.externalTensor (symmetricPowerDualEquiv ρ₁ 2 h2).symm
      (symmetricPowerDualEquiv ρ₂ 2 h2).symm)
  let e2 := (externalTensorDual (ρ₁.exteriorPower 2) (ρ₂.exteriorPower 2)).symm.trans
    (Representation.Equiv.externalTensor
      (exteriorPowerDualEquiv ρ₁ 2).symm (exteriorPowerDualEquiv ρ₂ 2).symm)
  (symmetricPowerTwoExternalTensorDualEquiv ρ₁ ρ₂).trans
    (.mk (e1.toLinearEquiv.prodCongr e2.toLinearEquiv) fun p ↦ LinearMap.ext fun x ↦
      Prod.ext (LinearMap.congr_fun (e1.isIntertwining' p) x.1)
        (LinearMap.congr_fun (e2.isIntertwining' p) x.2))

/-- Finite-free dual-factor symmetric-square splitting `Sym²((ρ₁ ⊠ ρ₂)^∨)`. -/
noncomputable def symmetricPowerTwoExternalTensorDualFactorsEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).dual.symmetricPower 2).Equiv
      (((ρ₁.dual.symmetricPower 2).externalTensor (ρ₂.dual.symmetricPower 2)).prod
        ((ρ₁.dual.exteriorPower 2).externalTensor (ρ₂.dual.exteriorPower 2))) :=
  (Representation.Equiv.symmetricPower (externalTensorDual ρ₁ ρ₂).symm 2).trans
    (symmetricPowerTwoExternalTensorEquiv ρ₁.dual ρ₂.dual)

/-- Finite-free dual exterior-square splitting:
`(⋀²(ρ₁ ⊠ ρ₂))^∨ ≃ (Sym²(ρ₁^∨) ⊠ ⋀²(ρ₂^∨)) ⊕ (⋀²(ρ₁^∨) ⊠ Sym²(ρ₂^∨))`. -/
noncomputable def exteriorPowerTwoDualExternalTensorEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).exteriorPower 2).dual.Equiv
      (((ρ₁.dual.symmetricPower 2).externalTensor (ρ₂.dual.exteriorPower 2)).prod
        ((ρ₁.dual.exteriorPower 2).externalTensor (ρ₂.dual.symmetricPower 2))) :=
  let h2 : IsUnit ((2 : ℕ).factorial : R) := by
    simpa [Nat.factorial_two] using isUnit_of_invertible (2 : R)
  let e1 := (externalTensorDual (ρ₁.symmetricPower 2) (ρ₂.exteriorPower 2)).symm.trans
    (Representation.Equiv.externalTensor
      (symmetricPowerDualEquiv ρ₁ 2 h2).symm (exteriorPowerDualEquiv ρ₂ 2).symm)
  let e2 := (externalTensorDual (ρ₁.exteriorPower 2) (ρ₂.symmetricPower 2)).symm.trans
    (Representation.Equiv.externalTensor
      (exteriorPowerDualEquiv ρ₁ 2).symm (symmetricPowerDualEquiv ρ₂ 2 h2).symm)
  (exteriorPowerTwoExternalTensorDualEquiv ρ₁ ρ₂).trans
    (.mk (e1.toLinearEquiv.prodCongr e2.toLinearEquiv) fun p ↦ LinearMap.ext fun x ↦
      Prod.ext (LinearMap.congr_fun (e1.isIntertwining' p) x.1)
        (LinearMap.congr_fun (e2.isIntertwining' p) x.2))

/-- Finite-free dual-factor exterior-square splitting `⋀²((ρ₁ ⊠ ρ₂)^∨)`. -/
noncomputable def exteriorPowerTwoExternalTensorDualFactorsEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R H W) :
    ((ρ₁.externalTensor ρ₂).dual.exteriorPower 2).Equiv
      (((ρ₁.dual.symmetricPower 2).externalTensor (ρ₂.dual.exteriorPower 2)).prod
        ((ρ₁.dual.exteriorPower 2).externalTensor (ρ₂.dual.symmetricPower 2))) :=
  (Representation.Equiv.exteriorPower (externalTensorDual ρ₁ ρ₂).symm 2).trans
    (exteriorPowerTwoExternalTensorEquiv ρ₁.dual ρ₂.dual)

/-- Diagonal (`G = H`) finite-free dual symmetric-square splitting. -/
noncomputable def symmetricPowerTwoDualTprodEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    ((ρ₁.tprod ρ₂).symmetricPower 2).dual.Equiv
      (((ρ₁.dual.symmetricPower 2).tprod (ρ₂.dual.symmetricPower 2)).prod
        ((ρ₁.dual.exteriorPower 2).tprod (ρ₂.dual.exteriorPower 2))) :=
  .mk (symmetricPowerTwoDualExternalTensorEquiv ρ₁ ρ₂).toLinearEquiv fun g ↦ by
    have h := (symmetricPowerTwoDualExternalTensorEquiv ρ₁ ρ₂).isIntertwining' (g, g)
    have h1 : ((ρ₁.tprod ρ₂).symmetricPower 2).dual g =
        ((ρ₁.externalTensor ρ₂).symmetricPower 2).dual (g, g) := by
      simp only [dual_apply, symmetricPower_apply, tprod_apply, externalTensor_apply]; rfl
    have h2 : (((ρ₁.dual.symmetricPower 2).tprod (ρ₂.dual.symmetricPower 2)).prod
          ((ρ₁.dual.exteriorPower 2).tprod (ρ₂.dual.exteriorPower 2))) g =
        (((ρ₁.dual.symmetricPower 2).externalTensor (ρ₂.dual.symmetricPower 2)).prod
          ((ρ₁.dual.exteriorPower 2).externalTensor (ρ₂.dual.exteriorPower 2))) (g, g) :=
      congrArg₂ LinearMap.prodMap (by simp [tprod_apply, externalTensor_apply])
        (by simp [tprod_apply, externalTensor_apply])
    simpa only [Representation.Equiv.toLinearEquiv_toLinearMap, h1, h2] using h

/-- Diagonal (`G = H`) finite-free dual exterior-square splitting. -/
noncomputable def exteriorPowerTwoDualTprodEquiv
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) :
    ((ρ₁.tprod ρ₂).exteriorPower 2).dual.Equiv
      (((ρ₁.dual.symmetricPower 2).tprod (ρ₂.dual.exteriorPower 2)).prod
        ((ρ₁.dual.exteriorPower 2).tprod (ρ₂.dual.symmetricPower 2))) :=
  .mk (exteriorPowerTwoDualExternalTensorEquiv ρ₁ ρ₂).toLinearEquiv fun g ↦ by
    have h := (exteriorPowerTwoDualExternalTensorEquiv ρ₁ ρ₂).isIntertwining' (g, g)
    have h1 : ((ρ₁.tprod ρ₂).exteriorPower 2).dual g =
        ((ρ₁.externalTensor ρ₂).exteriorPower 2).dual (g, g) := by
      simp only [dual_apply, exteriorPower_apply, tprod_apply, externalTensor_apply]; rfl
    have h2 : (((ρ₁.dual.symmetricPower 2).tprod (ρ₂.dual.exteriorPower 2)).prod
          ((ρ₁.dual.exteriorPower 2).tprod (ρ₂.dual.symmetricPower 2))) g =
        (((ρ₁.dual.symmetricPower 2).externalTensor (ρ₂.dual.exteriorPower 2)).prod
          ((ρ₁.dual.exteriorPower 2).externalTensor (ρ₂.dual.symmetricPower 2))) (g, g) :=
      congrArg₂ LinearMap.prodMap (by simp [tprod_apply, externalTensor_apply])
        (by simp [tprod_apply, externalTensor_apply])
    simpa only [Representation.Equiv.toLinearEquiv_toLinearMap, h1, h2] using h

end FiniteFreeDual

end DualExternalSquare

/-! ### Concrete `[Nontrivial]` witnesses over `ℚ` and `ZMod 2` -/

section RationalWitness

/-- Over `ℚ`, `Sym²(ℚ² ⊗ ℚ²)` has dimension `10` (matching `3 * 3 + 1 * 1 = 10`). -/
theorem finrank_symmetricPower_two_tensorProduct_fin_two_rat :
    Module.finrank ℚ (Sym[ℚ]^2((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) = 10 := by
  rw [SymmetricPower.finrank_eq, Module.finrank_tensorProduct, Module.finrank_fin_fun]
  norm_num [Nat.multichoose]

/-- Over `ℚ`, `(Sym²(ℚ²) ⊗ Sym²(ℚ²)) × (⋀²(ℚ²) ⊗ ⋀²(ℚ²))` has dimension `3 * 3 + 1 * 1 = 10`. -/
theorem finrank_symmetricPower_two_externalTensor_prod_fin_two_rat :
    Module.finrank ℚ
      ((Sym[ℚ]^2(Fin 2 → ℚ) ⊗[ℚ] Sym[ℚ]^2(Fin 2 → ℚ)) ×
        (⋀[ℚ]^2 (Fin 2 → ℚ) ⊗[ℚ] ⋀[ℚ]^2 (Fin 2 → ℚ))) = 10 := by
  rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
    SymmetricPower.finrank_eq, exteriorPower.finrank_eq, Module.finrank_fin_fun]
  norm_num [Nat.multichoose]

/-- Over `ℚ`, `⋀²(ℚ² ⊗ ℚ²)` has dimension `6` (matching `3 * 1 + 1 * 3 = 6`). -/
theorem finrank_exteriorPower_two_tensorProduct_fin_two_rat :
    Module.finrank ℚ (⋀[ℚ]^2 ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) = 6 := by
  rw [exteriorPower.finrank_eq, Module.finrank_tensorProduct, Module.finrank_fin_fun]
  decide

/-- The `2`-dimensional coordinate-swap representation of `Multiplicative (ZMod 2)` on
`Fin 2 → ℚ` over `ℚ`. -/
def swapRepRat : Representation ℚ (Multiplicative (ZMod 2)) (Fin 2 → ℚ) where
  toFun g :=
    if Multiplicative.toAdd g = 0 then LinearMap.id
    else LinearMap.funLeft ℚ ℚ (_root_.Equiv.swap (0 : Fin 2) 1)
  map_one' := by rfl
  map_mul' g h := by
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl <;> try rfl
    ext x i; fin_cases i <;> rfl

/-- Concrete nontrivial `ℚ`-representation witness for
`PaperLib.ExteriorPlethysm.symmetricPowerTwoExternalTensorEquiv`. -/
theorem nonempty_equiv_swapRepRat_externalTensor :
    Nonempty (((swapRepRat.externalTensor swapRepRat).symmetricPower 2).Equiv
      (((swapRepRat.symmetricPower 2).externalTensor (swapRepRat.symmetricPower 2)).prod
        ((swapRepRat.exteriorPower 2).externalTensor (swapRepRat.exteriorPower 2)))) :=
  nonempty_equiv_symmetricPowerTwo_externalTensor swapRepRat swapRepRat

end RationalWitness

section ModularWitness

private lemma mem_invariants_prod_multiplicative_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    (τ : Representation (ZMod 2) (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) V) {v : V} :
    v ∈ τ.invariants ↔
      τ (Multiplicative.ofAdd 1, 1) v = v ∧ τ (1, Multiplicative.ofAdd 1) v = v := by
  rw [mem_invariants]; refine ⟨fun h ↦ ⟨h _, h _⟩, fun ⟨h₁, h₂⟩ ⟨g, k⟩ ↦ ?_⟩
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
    rcases k.eq_one_or_eq_ofAdd_one with rfl | rfl
  · exact LinearMap.congr_fun τ.map_one v
  · exact h₂
  · exact h₁
  · have hmul : (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) =
        (Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1) := by ext <;> simp
    rw [hmul, map_mul]; exact (congrArg (τ (Multiplicative.ofAdd 1, 1)) h₂).trans h₁

private def prodInvariantsLinearEquiv {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W) :
    (ρ.prod σ).invariants ≃ₗ[R] ρ.invariants × σ.invariants where
  toFun z := (⟨z.1.1, fun g ↦ congrArg Prod.fst (z.2 g)⟩,
    ⟨z.1.2, fun g ↦ congrArg Prod.snd (z.2 g)⟩)
  invFun p := ⟨(p.1.1, p.2.1), fun g ↦ Prod.ext (p.1.2 g) (p.2.2 g)⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := by rfl

private lemma mem_invariants_multiplicative_zmod_two_swap {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (τ : Representation (ZMod 2) (Multiplicative (ZMod 2)) V) {v : V} :
    v ∈ τ.invariants ↔ τ (Multiplicative.ofAdd 1) v = v := by
  rw [mem_invariants]; refine ⟨fun h ↦ h _, fun h g ↦ ?_⟩
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · exact LinearMap.congr_fun τ.map_one v
  · exact h

/-- Over `ZMod 2`, `(swapRepF2.exteriorPower 2).invariants` has dimension `1`. -/
theorem finrank_invariants_swapRepF2_exteriorPower :
    Module.finrank (ZMod 2) (swapRepF2.exteriorPower 2).invariants = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let w₀ : ⋀[ZMod 2]^2 (ZMod 2 × ZMod 2) := exteriorPower.ιMulti (ZMod 2) 2 ![(1, 0), (0, 1)]
  have hw₀_ne : w₀ ≠ 0 := by
    have hli : LinearIndependent (ZMod 2) (![(1, 0), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_two] at hg
      have h0 : g 0 = 0 := by simpa using congrArg Prod.fst hg
      have h1 : g 1 = 0 := by simpa using congrArg Prod.snd hg
      fin_cases i <;> assumption
    exact (exteriorPower.ιMulti_ne_zero_iff ![(1, 0), (0, 1)]).mpr hli
  have hw₀_mem : w₀ ∈ (swapRepF2.exteriorPower 2).invariants := by
    rw [mem_invariants_multiplicative_zmod_two_swap, exteriorPower_apply_ιMulti]
    have hfn : swapRepF2 (Multiplicative.ofAdd 1) ∘ ![(1, 0), (0, 1)] =
        ![(1, 0), (0, 1)] ∘ _root_.Equiv.swap (0 : Fin 2) 1 := by
      funext i; fin_cases i <;> rfl
    rw [hfn, (exteriorPower.ιMulti (ZMod 2) 2).map_swap _ (by decide)]
    change -w₀ = w₀; rw [neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2) w₀]
    have h20 : (2 : ZMod 2) = 0 := rfl; rw [h20, zero_smul]
  have hle : Module.finrank (ZMod 2) (swapRepF2.exteriorPower 2).invariants ≤ 1 := by
    calc Module.finrank (ZMod 2) (swapRepF2.exteriorPower 2).invariants
        ≤ Module.finrank (ZMod 2) (⋀[ZMod 2]^2 (ZMod 2 × ZMod 2)) := Submodule.finrank_le _
      _ = 1 := by rw [exteriorPower.finrank_eq, Module.finrank_prod, Module.finrank_self]; rfl
  have hpos : 0 < Module.finrank (ZMod 2) (swapRepF2.exteriorPower 2).invariants := by
    rw [Module.finrank_pos_iff]
    exact ⟨⟨⟨w₀, hw₀_mem⟩, 0, fun h ↦ hw₀_ne (congrArg Subtype.val h)⟩⟩
  omega

/-- Over `ZMod 2`, `(swapRepF2.symmetricPower 2).invariants` has dimension `2`. -/
theorem finrank_invariants_swapRepF2_symmetricPower :
    Module.finrank (ZMod 2) (swapRepF2.symmetricPower 2).invariants = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprod := finrank_invariants_swapRepF2_symmetricExterior
  rw [(prodInvariantsLinearEquiv _ _).finrank_eq, Module.finrank_prod,
    finrank_invariants_swapRepF2_exteriorPower] at hprod
  omega

private noncomputable def basisSwapRepF2 : Module.Basis (Fin 2) (ZMod 2) (ZMod 2 × ZMod 2) :=
  Module.Basis.ofEquivFun
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun f ↦ (f 0, f 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl, right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }

private lemma swapRepF2_basis_ofAdd_one (i : Fin 2) :
    swapRepF2 (Multiplicative.ofAdd (1 : ZMod 2)) (basisSwapRepF2 i) =
      basisSwapRepF2 (_root_.Equiv.swap 0 1 i) := by
  have h0 : basisSwapRepF2 0 = (1, 0) := by
    apply basisSwapRepF2.repr.injective; ext j; rw [Module.Basis.repr_self, Finsupp.single_apply]
    change (if (0 : Fin 2) = j then (1 : ZMod 2) else 0) = ![1, 0] j; fin_cases j <;> rfl
  have h1 : basisSwapRepF2 1 = (0, 1) := by
    apply basisSwapRepF2.repr.injective; ext j; rw [Module.Basis.repr_self, Finsupp.single_apply]
    change (if (1 : Fin 2) = j then (1 : ZMod 2) else 0) = ![0, 1] j; fin_cases j <;> rfl
  fin_cases i <;> simp [h0, h1, swapRepF2_ofAdd_one_apply]

private lemma sym_fin_two_pair_swap_eq {α : Type*} (x y : α) :
    Sym.ofFn ![y, x] = Sym.ofFn ![x, y] := by
  rw [Sym.ofFn_eq_ofFn_iff]; refine ⟨_root_.Equiv.swap 0 1, ?_⟩; funext i; fin_cases i <;> rfl

private def orbitDiff (p q : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (p.1 + q.1, p.2 + q.2)

private noncomputable def orbitSumSym : Fin 2 × Fin 2 →
    Sym[ZMod 2]^2((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2))
  | (0, 0) =>
    let B := (basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2
    B (Sym.ofFn ![(0, 0), (0, 0)]) + B (Sym.ofFn ![(0, 1), (0, 1)]) +
      B (Sym.ofFn ![(1, 0), (1, 0)]) + B (Sym.ofFn ![(1, 1), (1, 1)])
  | (0, 1) =>
    let B := (basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2
    B (Sym.ofFn ![(0, 0), (0, 1)]) + B (Sym.ofFn ![(1, 0), (1, 1)])
  | (1, 0) =>
    let B := (basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2
    B (Sym.ofFn ![(0, 0), (1, 0)]) + B (Sym.ofFn ![(0, 1), (1, 1)])
  | (1, 1) =>
    let B := (basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2
    B (Sym.ofFn ![(0, 0), (1, 1)]) + B (Sym.ofFn ![(0, 1), (1, 0)])

private lemma action_basisSym_perm
    (g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (π : _root_.Equiv.Perm (Fin 2 × Fin 2))
    (hg : ∀ i, (swapRepF2.externalTensor swapRepF2) g
      ((basisSwapRepF2.tensorProduct basisSwapRepF2) i) =
        (basisSwapRepF2.tensorProduct basisSwapRepF2) (π i))
    (p q : Fin 2 × Fin 2) :
    (swapRepF2.externalTensor swapRepF2).symmetricPower 2 g
        ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2 (Sym.ofFn ![p, q])) =
      (basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2 (Sym.ofFn ![π p, π q]) := by
  rw [Module.Basis.symmetricPower_apply, Module.Basis.symmetricPower_apply,
    SymmetricPower.tprodOfSym_ofFn, SymmetricPower.tprodOfSym_ofFn, symmetricPower_apply_tprod]
  congr 1; funext i; fin_cases i <;> [exact hg p; exact hg q]

private lemma extAction_basis_left (p : Fin 2 × Fin 2) :
    (swapRepF2.externalTensor swapRepF2) (Multiplicative.ofAdd 1, 1)
        ((basisSwapRepF2.tensorProduct basisSwapRepF2) p) =
      (basisSwapRepF2.tensorProduct basisSwapRepF2)
        (((_root_.Equiv.swap (0 : Fin 2) 1).prodCongr (_root_.Equiv.refl (Fin 2))) p) := by
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    externalTensor_apply_tmul, swapRepF2_basis_ofAdd_one,
    show swapRepF2 (1 : Multiplicative (ZMod 2)) = LinearMap.id from swapRepF2.map_one,
    LinearMap.id_apply]; rfl

private lemma extAction_basis_right (p : Fin 2 × Fin 2) :
    (swapRepF2.externalTensor swapRepF2) (1, Multiplicative.ofAdd 1)
        ((basisSwapRepF2.tensorProduct basisSwapRepF2) p) =
      (basisSwapRepF2.tensorProduct basisSwapRepF2)
        (((_root_.Equiv.refl (Fin 2)).prodCongr (_root_.Equiv.swap (0 : Fin 2) 1)) p) := by
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    externalTensor_apply_tmul,
    show swapRepF2 (1 : Multiplicative (ZMod 2)) = LinearMap.id from swapRepF2.map_one,
    LinearMap.id_apply, swapRepF2_basis_ofAdd_one]; rfl

private lemma orbitSumSym_mem_invariants (d : Fin 2 × Fin 2) :
    orbitSumSym d ∈ ((swapRepF2.externalTensor swapRepF2).symmetricPower 2).invariants := by
  rw [mem_invariants_prod_multiplicative_zmod_two]
  have hL := action_basisSym_perm (Multiplicative.ofAdd 1, 1)
    ((_root_.Equiv.swap (0 : Fin 2) 1).prodCongr (_root_.Equiv.refl (Fin 2))) extAction_basis_left
  have hR := action_basisSym_perm (1, Multiplicative.ofAdd 1)
    ((_root_.Equiv.refl (Fin 2)).prodCongr (_root_.Equiv.swap (0 : Fin 2) 1)) extAction_basis_right
  rcases d with ⟨d₁, d₂⟩; fin_cases d₁ <;> fin_cases d₂ <;>
  · dsimp only [orbitSumSym]; simp only [map_add, hL, hR]
    refine ⟨?_, ?_⟩ <;>
    · simp only [_root_.Equiv.prodCongr_apply, _root_.Equiv.refl_apply, Prod.map_apply,
        _root_.Equiv.swap_apply_left, _root_.Equiv.swap_apply_right, sym_fin_two_pair_swap_eq]
      first | done | abel

private lemma repr_action_sym_involution
    (g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (π : _root_.Equiv.Perm (Fin 2 × Fin 2))
    (hπ : ∀ i, π (π i) = i)
    (hg : ∀ i, (swapRepF2.externalTensor swapRepF2) g
      ((basisSwapRepF2.tensorProduct basisSwapRepF2) i) =
        (basisSwapRepF2.tensorProduct basisSwapRepF2) (π i))
    (x : Sym[ZMod 2]^2((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2))) (p q : Fin 2 × Fin 2) :
    ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr
        ((swapRepF2.externalTensor swapRepF2).symmetricPower 2 g x) (Sym.ofFn ![p, q]) =
      ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr x
        (Sym.ofFn ![π p, π q]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := (basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2
  suffices h : (B.coord (Sym.ofFn ![p, q])).comp
      ((swapRepF2.externalTensor swapRepF2).symmetricPower 2 g) = B.coord (Sym.ofFn ![π p, π q])
    from LinearMap.congr_fun h x
  refine B.ext fun s ↦ ?_; obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
  rw [hf]; simp only [LinearMap.comp_apply, Module.Basis.coord_apply]
  change B.repr (((swapRepF2.externalTensor swapRepF2).symmetricPower 2 g)
      (B (Sym.ofFn ![f 0, f 1]))) (Sym.ofFn ![p, q]) =
    B.repr (B (Sym.ofFn ![f 0, f 1])) (Sym.ofFn ![π p, π q])
  rw [action_basisSym_perm g π hg, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.single_apply, Finsupp.single_apply]
  have heq : Sym.ofFn ![π (f 0), π (f 1)] = Sym.ofFn ![p, q] ↔
      Sym.ofFn ![f 0, f 1] = Sym.ofFn ![π p, π q] := by
    have hcomp1 : ![π (f 0), π (f 1)] = π ∘ ![f 0, f 1] := by funext i; fin_cases i <;> rfl
    have hcomp2 : ![π p, π q] = π ∘ ![p, q] := by funext i; fin_cases i <;> rfl
    rw [hcomp1, hcomp2, Sym.ofFn_eq_ofFn_iff, Sym.ofFn_eq_ofFn_iff]
    constructor <;> rintro ⟨σ, hσ⟩ <;> refine ⟨σ, funext fun i ↦ ?_⟩ <;>
      simpa [Function.comp_apply, hπ] using congrArg π (congrFun hσ i)
  simp only [heq]

private lemma repr_invariants_sym_eq_orbitDiff
    {z : ((swapRepF2.externalTensor swapRepF2).symmetricPower 2).invariants} (p q : Fin 2 × Fin 2) :
    ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr z.1 (Sym.ofFn ![p, q]) =
      ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr z.1
        (Sym.ofFn ![(0, 0), orbitDiff p q]) := by
  have hz := (mem_invariants_prod_multiplicative_zmod_two _).mp z.2
  let π₁ : _root_.Equiv.Perm (Fin 2 × Fin 2) :=
    (_root_.Equiv.swap 0 1).prodCongr (_root_.Equiv.refl (Fin 2))
  let π₂ : _root_.Equiv.Perm (Fin 2 × Fin 2) :=
    (_root_.Equiv.refl (Fin 2)).prodCongr (_root_.Equiv.swap 0 1)
  have hL (a b : Fin 2 × Fin 2) :
      ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr z.1
          (Sym.ofFn ![π₁ a, π₁ b]) =
        ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr z.1
          (Sym.ofFn ![a, b]) := by
    rw [← repr_action_sym_involution (Multiplicative.ofAdd 1, 1) π₁ (fun ⟨_, _⟩ ↦ by simp [π₁])
      extAction_basis_left, hz.1]
  have hR (a b : Fin 2 × Fin 2) :
      ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr z.1
          (Sym.ofFn ![π₂ a, π₂ b]) =
        ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr z.1
          (Sym.ofFn ![a, b]) := by
    rw [← repr_action_sym_involution (1, Multiplicative.ofAdd 1) π₂ (fun ⟨_, _⟩ ↦ by simp [π₂])
      extAction_basis_right, hz.2]
  have hsw : ∀ i : Fin 2, _root_.Equiv.swap (0 : Fin 2) 1 i = 1 + i := fun i ↦ by
    fin_cases i <;> rfl
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  rcases (Fin.exists_fin_two (p := (· = p₁))).mp ⟨p₁, rfl⟩ with rfl | rfl <;>
    rcases (Fin.exists_fin_two (p := (· = p₂))).mp ⟨p₂, rfl⟩ with rfl | rfl
  · simp [orbitDiff]
  · rw [← hR (0, 1) (q₁, q₂)]; simp [π₂, orbitDiff, hsw]
  · rw [← hL (1, 0) (q₁, q₂)]; simp [π₁, orbitDiff, hsw]
  · rw [← hL (1, 1) (q₁, q₂), show π₁ (1, 1) = (0, 1) from rfl, ← hR (0, 1) (π₁ (q₁, q₂))]
    simp [π₁, π₂, orbitDiff, hsw]

private lemma perm_fin_two_eq (σ : _root_.Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = _root_.Equiv.swap 0 1 := by revert σ; decide

private lemma repr_basisSym_zero_pair (a b o : Fin 2 × Fin 2) :
    ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr
        ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2 (Sym.ofFn ![a, b]))
        (Sym.ofFn ![(0, 0), o]) =
      if (a = (0, 0) ∧ b = o) ∨ (a = o ∧ b = (0, 0)) then (1 : ZMod 2) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  have heq : Sym.ofFn ![a, b] = Sym.ofFn ![(0, 0), o] ↔
      (a = (0, 0) ∧ b = o) ∨ (a = o ∧ b = (0, 0)) := by
    simp only [Sym.ofFn_eq_ofFn_iff]
    constructor
    · rintro ⟨σ, hσ⟩; rcases perm_fin_two_eq σ with rfl | rfl
      · exact Or.inl ⟨congrFun hσ 0, congrFun hσ 1⟩
      · exact Or.inr ⟨congrFun hσ 1, congrFun hσ 0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨1, rfl⟩
      · exact ⟨_root_.Equiv.swap 0 1, by funext i; fin_cases i <;> rfl⟩
  simp only [heq]

private lemma repr_orbitSumSym_of_pair (d p q : Fin 2 × Fin 2) :
    ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr
        (orbitSumSym d) (Sym.ofFn ![p, q]) =
      if d = orbitDiff p q then (1 : ZMod 2) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let z : ((swapRepF2.externalTensor swapRepF2).symmetricPower 2).invariants :=
    ⟨orbitSumSym d, orbitSumSym_mem_invariants d⟩
  change ((basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2).repr z.1
    (Sym.ofFn ![p, q]) = _
  rw [repr_invariants_sym_eq_orbitDiff (z := z) p q]
  rcases d with ⟨d₁, d₂⟩; rcases orbitDiff p q with ⟨o₁, o₂⟩
  fin_cases d₁ <;> fin_cases d₂ <;>
  · dsimp only [z, orbitSumSym]; simp only [map_add, Finsupp.add_apply, repr_basisSym_zero_pair]
    fin_cases o₁ <;> fin_cases o₂ <;> simp

/-- Over `ZMod 2`, `((swapRepF2.externalTensor swapRepF2).symmetricPower 2).invariants` has
dimension `4`. -/
theorem finrank_invariants_swapRepF2_externalTensor_symmetricPower :
    Module.finrank (ZMod 2)
      ((swapRepF2.externalTensor swapRepF2).symmetricPower 2).invariants = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := (basisSwapRepF2.tensorProduct basisSwapRepF2).symmetricPower 2
  let eInv : ((swapRepF2.externalTensor swapRepF2).symmetricPower 2).invariants ≃ₗ[ZMod 2]
      (Fin 2 × Fin 2 → ZMod 2) :=
    LinearEquiv.ofLinearMap
      { toFun := fun z d ↦ B.repr z.1 (Sym.ofFn ![(0, 0), d])
        map_add' := fun _ _ ↦ by ext _; simp
        map_smul' := fun _ _ ↦ by ext _; simp }
      { toFun := fun c ↦ ⟨∑ d : Fin 2 × Fin 2, c d • orbitSumSym d,
          Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (orbitSumSym_mem_invariants d)⟩
        map_add' := fun _ _ ↦ Subtype.ext <| by simp [Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Pi.smul_apply, smul_eq_mul, ← smul_smul,
          Finset.smul_sum] }
      (LinearMap.ext fun c ↦ by
        ext d'; simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
          map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, LinearMap.id_apply]
        change ∑ d : Fin 2 × Fin 2, c d * B.repr (orbitSumSym d) (Sym.ofFn ![(0, 0), d']) = c d'
        have hd' : orbitDiff (0, 0) d' = d' := by simp [orbitDiff]
        dsimp only [B]; simp only [repr_orbitSumSym_of_pair, hd', mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
      (LinearMap.ext fun z ↦ Subtype.ext <| by
        apply B.repr.injective; ext s; obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
        have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
        rw [hf]; simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
          map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, LinearMap.id_apply]
        change ∑ d : Fin 2 × Fin 2,
            B.repr z.1 (Sym.ofFn ![(0, 0), d]) * B.repr (orbitSumSym d) (Sym.ofFn ![f 0, f 1]) =
          B.repr z.1 (Sym.ofFn ![f 0, f 1])
        dsimp only [B]; simp only [repr_orbitSumSym_of_pair, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (repr_invariants_sym_eq_orbitDiff (z := z) (f 0) (f 1)).symm)
  rw [eInv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]

/-- Over `ZMod 2`, the product representation
`((swapRepF2.symmetricPower 2).externalTensor (swapRepF2.symmetricPower 2)).prod
  ((swapRepF2.exteriorPower 2).externalTensor (swapRepF2.exteriorPower 2))`
has invariant subspace of dimension `5`. -/
theorem finrank_invariants_swapRepF2_externalTensor_symmetricExterior_prod :
    Module.finrank (ZMod 2)
      (((swapRepF2.symmetricPower 2).externalTensor (swapRepF2.symmetricPower 2)).prod
        ((swapRepF2.exteriorPower 2).externalTensor (swapRepF2.exteriorPower 2))).invariants =
      5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : Module.Finite (ZMod 2) (swapRepF2.symmetricPower 2).invariants := inferInstance
  have h2 : Module.Finite (ZMod 2) (swapRepF2.exteriorPower 2).invariants := inferInstance
  have hs : Module.Finite (ZMod 2)
      ((swapRepF2.symmetricPower 2).externalTensor (swapRepF2.symmetricPower 2)).invariants :=
    inferInstance
  have he : Module.Finite (ZMod 2)
      ((swapRepF2.exteriorPower 2).externalTensor (swapRepF2.exteriorPower 2)).invariants :=
    inferInstance
  rw [(prodInvariantsLinearEquiv _ _).finrank_eq, Module.finrank_prod,
    finrank_invariants_externalTensor, finrank_invariants_externalTensor,
    finrank_invariants_swapRepF2_symmetricPower, finrank_invariants_swapRepF2_exteriorPower]

/-- Over `ZMod 2`, the invariant dimensions of `(swapRepF2 ⊠ swapRepF2).symmetricPower 2` (`4`)
and `(Sym² swapRepF2 ⊠ Sym² swapRepF2) × (⋀² swapRepF2 ⊠ ⋀² swapRepF2)` (`5`) differ. -/
theorem finrank_invariants_swapRepF2_externalTensor_symmetricPower_ne :
    Module.finrank (ZMod 2)
        ((swapRepF2.externalTensor swapRepF2).symmetricPower 2).invariants ≠
      Module.finrank (ZMod 2)
        (((swapRepF2.symmetricPower 2).externalTensor (swapRepF2.symmetricPower 2)).prod
          ((swapRepF2.exteriorPower 2).externalTensor
            (swapRepF2.exteriorPower 2))).invariants := by
  rw [finrank_invariants_swapRepF2_externalTensor_symmetricPower,
    finrank_invariants_swapRepF2_externalTensor_symmetricExterior_prod]
  decide

/-- Characteristic-`2` separation witness for `symmetricPower 2` over `ZMod 2`. -/
theorem isEmpty_equiv_swapRepF2_externalTensor_symmetricPower :
    IsEmpty (((swapRepF2.externalTensor swapRepF2).symmetricPower 2).Equiv
      (((swapRepF2.symmetricPower 2).externalTensor (swapRepF2.symmetricPower 2)).prod
        ((swapRepF2.exteriorPower 2).externalTensor (swapRepF2.exteriorPower 2)))) :=
  ⟨fun e ↦ finrank_invariants_swapRepF2_externalTensor_symmetricPower_ne
    e.invariantsLinearEquiv.finrank_eq⟩

end ModularWitness

end PaperLib.ExteriorPlethysm
