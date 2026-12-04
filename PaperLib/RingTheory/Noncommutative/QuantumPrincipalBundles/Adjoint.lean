module

public import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

import Mathlib.RingTheory.HopfAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.OfInjective

/-!
# Right Adjoint Coactions, Split Augmentation Kernels, and Contragredient Left Coactions

This module develops three domain-general bialgebra and Hopf algebra constructions underlying
quantum principal bundles, universal differential calculi, and strong connections:

1. **Split augmentation submodule and tensor kernels**: For any $R$-bialgebra $H$, the augmentation
   submodule $H^+ = \ker(\varepsilon : H \to R)$ (`TauCeti.Comodule.augmentationSubmodule`) admits,
   whenever $R$ is a commutative ring and $H$ is a ring, the canonical $R$-linear retraction
   $h \mapsto h - \varepsilon(h) 1_H$ (`TauCeti.Comodule.augmentationProj`) splitting the inclusion
   $H^+ \hookrightarrow H$. Consequently, without any flatness hypothesis on $A$, $H$, or $M$, the
   tensor inclusions $A \otimes_R H^+ \to A \otimes_R H$
   (`TauCeti.Comodule.includeAugmentationRight`) and $H^+ \otimes_R M \to H \otimes_R M$ admit
   explicit retractions and direct-sum decompositions identifying their images with the kernels of
   $\mathrm{id}_A \otimes \varepsilon$ and $\varepsilon \otimes \mathrm{id}_M$.
2. **Right adjoint coaction**: For any Hopf algebra $H$ over a commutative semiring $R$, the right
   adjoint coaction $\mathrm{ad}_R : H \to H \otimes_R H$,
   $h \mapsto \sum h_{(2)} \otimes S(h_{(1)}) h_{(3)}$ (`TauCeti.Comodule.rightAdjointCoact`), makes
   $H$ into a right $H$-comodule (`TauCeti.Comodule.rightAdjoint`), acts trivially on cocommutative
   Hopf algebras and on group-like elements, satisfies $(\varepsilon \otimes \mathrm{id}) \circ
   \mathrm{ad}_R = \eta \circ \varepsilon$, and restricts over commutative rings to a right
   $H$-comodule structure on $H^+$ (`TauCeti.Comodule.augmentationRightAdjoint`).
3. **Contragredient left coaction from a bijective antipode**: When the antipode $S : H \to H$ is
   bijective, $S^{-1}$ is a coalgebra anti-endomorphism
   (`TauCeti.HopfAlgebra.comul_inverseAntipode`, `TauCeti.HopfAlgebra.counit_inverseAntipode`), and
   every right $H$-comodule $(M, \rho)$ carries a canonical contragredient left $H$-coaction
   $m \mapsto (S^{-1} \otimes \mathrm{id}_M)(\mathrm{swap}(\rho(m)))$
   (`TauCeti.Comodule.contragredientLeftCoact`) satisfying left counitality, left coassociativity,
   antipode recovery, and sending $S(h)$ on the regular comodule $(H, \Delta)$ to
   $(\mathrm{id}_H \otimes S)(\Delta(h))$.

## Main declarations

- `TauCeti.Comodule.augmentationSubmodule`, `TauCeti.Comodule.augmentationSubmodule_ne_top`,
  `TauCeti.Comodule.augmentationProj`: the augmentation kernel $H^+ = \ker(\varepsilon)$ of a
  bialgebra, its properness over nontrivial base semirings, and its canonical $R$-linear retraction
  $h \mapsto h - \varepsilon(h) 1_H$.
- `TauCeti.Comodule.includeAugmentationRight`, `TauCeti.Comodule.projAugmentationRight`,
  `TauCeti.Comodule.eq_counit_tmul_one_add_includeAugmentationRight`,
  `TauCeti.Comodule.mem_range_includeAugmentationRight_iff`: flatness-free right tensor split kernel
  $A \otimes_R H^+ \hookrightarrow A \otimes_R H$ and exact range characterization.
- `TauCeti.Comodule.injective_rTensor_augmentationSubmodule_subtype`,
  `TauCeti.Comodule.eq_one_tmul_counit_add_rTensor_subtype`,
  `TauCeti.Comodule.mem_range_rTensor_augmentationSubmodule_subtype_iff`: flatness-free left tensor
  split kernel $H^+ \otimes_R M \hookrightarrow H \otimes_R M$ and exact range characterization.
- `TauCeti.Comodule.rightAdjointCoact`, `TauCeti.Comodule.rightAdjoint`: the right adjoint coaction
  $h \mapsto \sum h_{(2)} \otimes S(h_{(1)}) h_{(3)}$ and right $H$-comodule structure on $H$.
- `TauCeti.Comodule.augmentationRightAdjointCoact`, `TauCeti.Comodule.augmentationRightAdjoint`:
  restriction of the right adjoint coaction and comodule structure to $H^+$.
- `TauCeti.HopfAlgebra.counit_inverseAntipode`, `TauCeti.HopfAlgebra.comul_inverseAntipode`:
  coalgebra anti-homomorphism laws for the inverse of a bijective antipode.
- `TauCeti.Comodule.contragredientLeftCoact`,
  `TauCeti.Comodule.assoc_symm_lTensor_contragredientLeftCoact`,
  `TauCeti.Comodule.contragredientLeftCoact_antipode`: contragredient left $H$-coaction induced by
  $S^{-1}$ on any right $H$-comodule and its formula on $S(h)$.
-/

public section

open scoped TensorProduct Coalgebra

namespace TauCeti.Comodule

/-! ## Split Augmentation Submodule and Tensor Kernels -/

section AugmentationSemiring

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

variable (R H) in
/-- The augmentation submodule $H^+ = \ker(\varepsilon : H \to R)$ of an $R$-bialgebra $H$. -/
def augmentationSubmodule : Submodule R H :=
  LinearMap.ker (Coalgebra.counit (R := R) (A := H))

/-- `augmentationSubmodule R H` is the kernel of the counit linear map on `H`. -/
theorem augmentationSubmodule_def :
    augmentationSubmodule R H = LinearMap.ker (Coalgebra.counit (R := R) (A := H)) := by rfl

/-- An element of `H` lies in `augmentationSubmodule R H` if and only if its counit vanishes. -/
@[simp, grind =]
theorem mem_augmentationSubmodule {h : H} :
    h ∈ augmentationSubmodule R H ↔ Coalgebra.counit (R := R) h = 0 := by
  rw [augmentationSubmodule_def, LinearMap.mem_ker]

/-- Over a nontrivial base semiring, the multiplicative identity of `H` does not lie in the
augmentation submodule. -/
theorem one_notMem_augmentationSubmodule [Nontrivial R] : (1 : H) ∉ augmentationSubmodule R H := by
  simp

/-- Over a nontrivial base semiring, the augmentation submodule of `H` is a proper submodule. -/
theorem augmentationSubmodule_ne_top [Nontrivial R] : augmentationSubmodule R H ≠ ⊤ := fun h ↦
  one_notMem_augmentationSubmodule (R := R) (H := H) (h.symm ▸ Submodule.mem_top)

end AugmentationSemiring

section AugmentationHopfIdeal

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

/-- Over a Hopf algebra over a commutative ring, membership in `augmentationSubmodule R H` agrees
with membership in the augmentation Hopf ideal `TauCeti.HopfIdeal.augmentation R H`. -/
theorem mem_augmentationSubmodule_iff_mem_augmentation {h : H} :
    h ∈ augmentationSubmodule R H ↔ h ∈ TauCeti.HopfIdeal.augmentation R H := by
  rw [mem_augmentationSubmodule, TauCeti.HopfIdeal.mem_augmentation]

end AugmentationHopfIdeal

section AugmentationRing

variable {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]

/-- Subtracting `algebraMap R H (counit h)` from any `h : H` produces an element of
`augmentationSubmodule R H`. -/
theorem sub_algebraMap_counit_mem_augmentationSubmodule (h : H) :
    h - algebraMap R H (Coalgebra.counit (R := R) h) ∈ augmentationSubmodule R H := by
  simp

variable (R H) in
/-- The canonical $R$-linear retraction `H →ₗ[R] augmentationSubmodule R H` sending
`h ↦ h - algebraMap R H (counit h)`. -/
def augmentationProj : H →ₗ[R] augmentationSubmodule R H :=
  (LinearMap.id - Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R) (A := H)).codRestrict
    (augmentationSubmodule R H) sub_algebraMap_counit_mem_augmentationSubmodule

/-- Definitional formula for `augmentationProj R H` via `LinearMap.codRestrict`. -/
theorem augmentationProj_def :
    augmentationProj R H =
      (LinearMap.id - Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R) (A := H)).codRestrict
        (augmentationSubmodule R H) sub_algebraMap_counit_mem_augmentationSubmodule := by rfl

/-- Coercing `augmentationProj R H h` to `H` gives `h - algebraMap R H (counit h)`. -/
@[simp, grind =]
theorem coe_augmentationProj_apply (h : H) :
    (augmentationProj R H h : H) = h - algebraMap R H (Coalgebra.counit (R := R) h) := by
  change ((LinearMap.id : H →ₗ[R] H) -
      Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R) (A := H)) h = _
  simp

/-- `augmentationProj R H` vanishes on `1 : H`. -/
@[simp, grind =]
theorem augmentationProj_one : augmentationProj R H 1 = 0 := by ext; simp

/-- `augmentationProj R H` vanishes on scalars `algebraMap R H r`. -/
@[simp, grind =]
theorem augmentationProj_algebraMap (r : R) : augmentationProj R H (algebraMap R H r) = 0 := by
  ext; simp

/-- `augmentationProj R H` is a left inverse to `(augmentationSubmodule R H).subtype` pointwise. -/
@[simp, grind =]
theorem augmentationProj_subtype_apply (x : augmentationSubmodule R H) :
    augmentationProj R H x.1 = x := by
  ext; simp [mem_augmentationSubmodule.mp x.2]

/-- On an element already in `augmentationSubmodule R H`, `augmentationProj R H` acts as the
identity after coercion to `H`. -/
theorem coe_augmentationProj_of_mem {h : H} (hh : h ∈ augmentationSubmodule R H) :
    (augmentationProj R H h : H) = h := by
  simp [mem_augmentationSubmodule.mp hh]

/-- `augmentationProj R H` splits the submodule inclusion `(augmentationSubmodule R H).subtype`. -/
@[simp]
theorem augmentationProj_comp_subtype :
    augmentationProj R H ∘ₗ (augmentationSubmodule R H).subtype = LinearMap.id := by
  ext x; simp

end AugmentationRing

section RightTensorSplitKernel

variable {R H A : Type*} [CommRing R] [Ring H] [Bialgebra R H] [Semiring A] [Algebra R A]

variable (R H A) in
/-- Left $A$-linear inclusion `A ⊗[R] augmentationSubmodule R H →ₗ[A] A ⊗[R] H` induced on the right
factor by `(augmentationSubmodule R H).subtype`, requiring no flatness on `A` or `H`. -/
def includeAugmentationRight : A ⊗[R] augmentationSubmodule R H →ₗ[A] A ⊗[R] H :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (augmentationSubmodule R H).subtype

/-- Definitional formula for `includeAugmentationRight R H A`. -/
theorem includeAugmentationRight_def :
    includeAugmentationRight R H A =
      TensorProduct.AlgebraTensorModule.map LinearMap.id (augmentationSubmodule R H).subtype := by
  rfl

/-- `includeAugmentationRight R H A` acts on pure tensors by coercing the right factor into `H`. -/
@[simp, grind =]
theorem includeAugmentationRight_tmul (a : A) (x : augmentationSubmodule R H) :
    includeAugmentationRight R H A (a ⊗ₜ[R] x) = a ⊗ₜ[R] (x : H) := by
  simp [includeAugmentationRight_def]

/-- Restricting scalars of `includeAugmentationRight R H A` to `R` recovers `lTensor A` of the
submodule inclusion. -/
theorem restrictScalars_includeAugmentationRight :
    (includeAugmentationRight R H A).restrictScalars R =
      (augmentationSubmodule R H).subtype.lTensor A := by
  ext a x; simp

variable (R H A) in
/-- Left $A$-linear retraction `A ⊗[R] H →ₗ[A] A ⊗[R] augmentationSubmodule R H` induced on the
right tensor factor by `augmentationProj R H`. -/
def projAugmentationRight : A ⊗[R] H →ₗ[A] A ⊗[R] augmentationSubmodule R H :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (augmentationProj R H)

/-- Definitional formula for `projAugmentationRight R H A`. -/
theorem projAugmentationRight_def :
    projAugmentationRight R H A =
      TensorProduct.AlgebraTensorModule.map LinearMap.id (augmentationProj R H) := by rfl

/-- `projAugmentationRight R H A` acts on pure tensors by applying `augmentationProj R H` to the
right factor. -/
@[simp, grind =]
theorem projAugmentationRight_tmul (a : A) (h : H) :
    projAugmentationRight R H A (a ⊗ₜ[R] h) = a ⊗ₜ[R] augmentationProj R H h := by
  simp [projAugmentationRight_def]

/-- Restricting scalars of `projAugmentationRight R H A` to `R` recovers `lTensor A` of
`augmentationProj R H`. -/
theorem restrictScalars_projAugmentationRight :
    (projAugmentationRight R H A).restrictScalars R = (augmentationProj R H).lTensor A := by
  ext a h; simp

/-- `projAugmentationRight R H A` is a left inverse to `includeAugmentationRight R H A` as an
$A$-linear map. -/
@[simp]
theorem projAugmentationRight_comp_includeAugmentationRight :
    projAugmentationRight R H A ∘ₗ includeAugmentationRight R H A = LinearMap.id :=
  TensorProduct.AlgebraTensorModule.ext fun a x ↦ by simp

/-- Applying `projAugmentationRight R H A` after `includeAugmentationRight R H A` recovers the
original tensor. -/
@[simp, grind =]
theorem projAugmentationRight_includeAugmentationRight (z : A ⊗[R] augmentationSubmodule R H) :
    projAugmentationRight R H A (includeAugmentationRight R H A z) = z :=
  LinearMap.congr_fun projAugmentationRight_comp_includeAugmentationRight z

/-- `includeAugmentationRight R H A` is injective without any flatness hypothesis on `A` or `H`. -/
theorem injective_includeAugmentationRight : Function.Injective (includeAugmentationRight R H A) :=
  Function.LeftInverse.injective projAugmentationRight_includeAugmentationRight

/-- Direct-sum decomposition of any `w : A ⊗[R] H` into its scalar counit part in `A ⊗ 1` and its
projected augmentation part in the image of `includeAugmentationRight R H A`. -/
theorem eq_counit_tmul_one_add_includeAugmentationRight (w : A ⊗[R] H) :
    w = (TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := H)).lTensor A w)) ⊗ₜ[R] (1 : H) +
      includeAugmentationRight R H A (projAugmentationRight R H A w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a h =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, projAugmentationRight_tmul, includeAugmentationRight_tmul,
      coe_augmentationProj_apply, ← TensorProduct.tmul_add, add_sub_cancel]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul]; rw [add_add_add_comm, ← hx, ← hy]

/-- Contracting the right tensor factor with the counit kills the image of
`includeAugmentationRight R H A`. -/
@[simp]
theorem rid_lTensor_counit_includeAugmentationRight (z : A ⊗[R] augmentationSubmodule R H) :
    TensorProduct.rid R A
      ((Coalgebra.counit (R := R) (A := H)).lTensor A (includeAugmentationRight R H A z)) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp [mem_augmentationSubmodule.mp x.2]
  | add x y hx hy => simp [hx, hy]

/-- If `w : A ⊗[R] H` vanishes under right counit contraction, then `projAugmentationRight R H A w`
lifts `w` along `includeAugmentationRight R H A`. -/
theorem includeAugmentationRight_projAugmentationRight_of_rid_eq_zero {w : A ⊗[R] H}
    (hw : TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := H)).lTensor A w) = 0) :
    includeAugmentationRight R H A (projAugmentationRight R H A w) = w := by
  conv_rhs => rw [eq_counit_tmul_one_add_includeAugmentationRight w]
  rw [hw, TensorProduct.zero_tmul, zero_add]

/-- An element `w : A ⊗[R] H` lies in the range of `includeAugmentationRight R H A` if and only if
contracting the right factor with the counit yields zero in `A`. -/
theorem mem_range_includeAugmentationRight_iff {w : A ⊗[R] H} :
    w ∈ LinearMap.range (includeAugmentationRight R H A) ↔
      TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := H)).lTensor A w) = 0 := by
  refine ⟨?_, fun hw ↦ ⟨projAugmentationRight R H A w,
    includeAugmentationRight_projAugmentationRight_of_rid_eq_zero hw⟩⟩
  rintro ⟨z, rfl⟩
  exact rid_lTensor_counit_includeAugmentationRight z

end RightTensorSplitKernel

section LeftTensorSplitKernel

variable {R H M : Type*} [CommRing R] [Ring H] [Bialgebra R H] [AddCommMonoid M] [Module R M]

/-- `(augmentationProj R H).rTensor M` splits `(augmentationSubmodule R H).subtype.rTensor M`. -/
@[simp]
theorem rTensor_augmentationProj_comp_rTensor_subtype :
    (augmentationProj R H).rTensor M ∘ₗ (augmentationSubmodule R H).subtype.rTensor M =
      LinearMap.id := by
  rw [← LinearMap.rTensor_comp, augmentationProj_comp_subtype, LinearMap.rTensor_id]

/-- Pointwise left-inverse identity for `(augmentationProj R H).rTensor M` on
`augmentationSubmodule R H ⊗[R] M`. -/
@[simp]
theorem rTensor_augmentationProj_rTensor_subtype (z : augmentationSubmodule R H ⊗[R] M) :
    (augmentationProj R H).rTensor M ((augmentationSubmodule R H).subtype.rTensor M z) = z :=
  LinearMap.congr_fun rTensor_augmentationProj_comp_rTensor_subtype z

/-- `(augmentationSubmodule R H).subtype.rTensor M` is injective for every $R$-module `M` without
any flatness assumption. -/
theorem injective_rTensor_augmentationSubmodule_subtype :
    Function.Injective ((augmentationSubmodule R H).subtype.rTensor M) :=
  Function.LeftInverse.injective rTensor_augmentationProj_rTensor_subtype

/-- Direct-sum decomposition of any `w : H ⊗[R] M` into its unit-tensor counit part in `1 ⊗ M` and
its projected augmentation part in the image of `(augmentationSubmodule R H).subtype.rTensor M`. -/
theorem eq_one_tmul_counit_add_rTensor_subtype (w : H ⊗[R] M) :
    w = (1 : H) ⊗ₜ[R] (TensorProduct.lid R M ((Coalgebra.counit (R := R) (A := H)).rTensor M w)) +
      (augmentationSubmodule R H).subtype.rTensor M ((augmentationProj R H).rTensor M w) := by
  induction w using TensorProduct.inductionOn with
  | tmul h m =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, Submodule.subtype_apply, coe_augmentationProj_apply,
      ← TensorProduct.add_tmul, add_sub_cancel]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add]; rw [add_add_add_comm, ← hx, ← hy]

/-- Contracting the left tensor factor with the counit kills the image of
`(augmentationSubmodule R H).subtype.rTensor M`. -/
@[simp]
theorem lid_rTensor_counit_rTensor_subtype (z : augmentationSubmodule R H ⊗[R] M) :
    TensorProduct.lid R M ((Coalgebra.counit (R := R) (A := H)).rTensor M
      ((augmentationSubmodule R H).subtype.rTensor M z)) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x m => simp [mem_augmentationSubmodule.mp x.2]
  | add x y hx hy => simp [hx, hy]

/-- If `w : H ⊗[R] M` vanishes under left counit contraction, `(augmentationProj R H).rTensor M w`
lifts `w` along `(augmentationSubmodule R H).subtype.rTensor M`. -/
theorem rTensor_subtype_rTensor_augmentationProj_of_lid_eq_zero {w : H ⊗[R] M}
    (hw : TensorProduct.lid R M ((Coalgebra.counit (R := R) (A := H)).rTensor M w) = 0) :
    (augmentationSubmodule R H).subtype.rTensor M ((augmentationProj R H).rTensor M w) = w := by
  conv_rhs => rw [eq_one_tmul_counit_add_rTensor_subtype w]
  rw [hw, TensorProduct.tmul_zero, zero_add]

/-- An element `w : H ⊗[R] M` lies in the range of `(augmentationSubmodule R H).subtype.rTensor M`
if and only if contracting its left factor with the counit yields zero in `M`. -/
theorem mem_range_rTensor_augmentationSubmodule_subtype_iff {w : H ⊗[R] M} :
    w ∈ LinearMap.range ((augmentationSubmodule R H).subtype.rTensor M) ↔
      TensorProduct.lid R M ((Coalgebra.counit (R := R) (A := H)).rTensor M w) = 0 := by
  refine ⟨?_, fun hw ↦ ⟨(augmentationProj R H).rTensor M w,
    rTensor_subtype_rTensor_augmentationProj_of_lid_eq_zero hw⟩⟩
  rintro ⟨z, rfl⟩
  exact lid_rTensor_counit_rTensor_subtype z

end LeftTensorSplitKernel

/-! ## Right Adjoint Coaction on a Hopf Algebra -/

section RightAdjointSemiring

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

variable (R H) in
/-- The right adjoint coaction $\mathrm{ad}_R : H \to H \otimes_R H$ of a Hopf algebra on itself,
sending $h \mapsto \sum h_{(2)} \otimes S(h_{(1)}) h_{(3)}$. -/
noncomputable def rightAdjointCoact : H →ₗ[R] H ⊗[R] H :=
  (LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap).lTensor H ∘ₗ
    (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
    (Coalgebra.comul (R := R)).rTensor H ∘ₗ leftRegularCoact R H

/-- Definitional factorization of `rightAdjointCoact R H` through `leftRegularCoact R H`. -/
theorem rightAdjointCoact_def :
    rightAdjointCoact R H =
      (LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap).lTensor H ∘ₗ
        (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R)).rTensor H ∘ₗ leftRegularCoact R H := by rfl

/-- Pointwise form of `rightAdjointCoact R H` via `leftRegularCoact R H`. -/
theorem rightAdjointCoact_apply (h : H) :
    rightAdjointCoact R H h =
      (LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap).lTensor H
        (TensorProduct.assoc R H H H
          ((Coalgebra.comul (R := R)).rTensor H (leftRegularCoact R H h))) := by rfl

/-- Sweedler sum expansion of `rightAdjointCoact R H h` via `Coalgebra.Repr.arbitrary` (`ℛ R`). -/
theorem rightAdjointCoact_eq_sum (h : H) :
    rightAdjointCoact R H h =
      ∑ i ∈ (ℛ R h).index, ∑ j ∈ (ℛ R ((ℛ R h).right i)).index,
        (ℛ R ((ℛ R h).right i)).left j ⊗ₜ[R]
          (HopfAlgebra.antipode R ((ℛ R h).left i) * (ℛ R ((ℛ R h).right i)).right j) := by
  rw [rightAdjointCoact_apply, leftRegularCoact_apply]
  simp only [← (ℛ R h).eq, map_sum, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [← (ℛ R ((ℛ R h).right i)).eq, map_sum, TensorProduct.sum_tmul]

/-- The right adjoint coaction sends `1 : H` to `1 ⊗ₜ 1`. -/
@[simp, grind =]
theorem rightAdjointCoact_one : rightAdjointCoact R H 1 = 1 ⊗ₜ[R] 1 := by
  simp [rightAdjointCoact_apply, leftRegularCoact_apply, Algebra.TensorProduct.one_def]

/-- The right adjoint coaction acts trivially on scalars `algebraMap R H r`. -/
@[simp]
theorem rightAdjointCoact_algebraMap (r : R) :
    rightAdjointCoact R H (algebraMap R H r) = algebraMap R H r ⊗ₜ[R] 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, rightAdjointCoact_one, TensorProduct.smul_tmul']

/-- Right counitality of `rightAdjointCoact R H`, evaluated on `h : H`. -/
@[simp]
theorem lTensor_counit_rightAdjointCoact (h : H) :
    (Coalgebra.counit (R := R)).lTensor H (rightAdjointCoact R H h) = h ⊗ₜ[R] 1 := by
  rw [rightAdjointCoact_eq_sum]
  simp only [map_sum, LinearMap.lTensor_tmul, Bialgebra.counit_mul, HopfAlgebra.counit_antipode]
  have hinner (i : H × H) :
      ∑ j ∈ (ℛ R ((ℛ R h).right i)).index,
          (ℛ R ((ℛ R h).right i)).left j ⊗ₜ[R]
            (Coalgebra.counit (R := R) ((ℛ R h).left i) *
              Coalgebra.counit (R := R) ((ℛ R ((ℛ R h).right i)).right j)) =
        (Coalgebra.counit (R := R) ((ℛ R h).left i) • ((ℛ R h).right i)) ⊗ₜ[R] (1 : R) := by
    have hc := congrArg (fun z : H ⊗[R] R ↦ Coalgebra.counit (R := R) ((ℛ R h).left i) • z)
      (Coalgebra.sum_tmul_counit_eq (ℛ R ((ℛ R h).right i)))
    simpa only [Finset.smul_sum, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
      smul_eq_mul] using hc
  simp_rw [hinner, ← TensorProduct.sum_tmul, Coalgebra.sum_counit_smul (ℛ R h)]

/-- Right counitality of `rightAdjointCoact R H` as an equality of linear maps. -/
theorem lTensor_counit_comp_rightAdjointCoact :
    (Coalgebra.counit (R := R) (A := H)).lTensor H ∘ₗ rightAdjointCoact R H =
      (TensorProduct.mk R H R).flip 1 :=
  LinearMap.ext lTensor_counit_rightAdjointCoact

private noncomputable def adjointTwist : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
    ((HopfAlgebra.antipode R).lTensor H ∘ₗ (TensorProduct.comm R H H).toLinearMap).rTensor H ∘ₗ
    (TensorProduct.assoc R H H H).symm.toLinearMap

private lemma adjointTwist_tmul (a b c : H) :
    adjointTwist (R := R) (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = b ⊗ₜ[R] (HopfAlgebra.antipode R a ⊗ₜ[R] c) := by
  simp [adjointTwist]

private lemma comm_assoc_comul_leftRegularCoact :
    (TensorProduct.comm R H H).toLinearMap.lTensor H ∘ₗ
        (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R)).rTensor H ∘ₗ leftRegularCoact R H =
      (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        (leftRegularCoact R H).rTensor H ∘ₗ Coalgebra.comul (R := R) := by
  have hL : (TensorProduct.comm R H H).toLinearMap.lTensor H ∘ₗ
      (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R)).rTensor H ∘ₗ leftRegularCoact R H =
        adjointTwist ∘ₗ (Coalgebra.comul (R := R)).lTensor H ∘ₗ Coalgebra.comul (R := R) := by
    ext h
    simp only [LinearMap.comp_apply, leftRegularCoact_apply, ← (ℛ R h).eq, map_sum,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [← (ℛ R ((ℛ R h).right i)).eq, map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      adjointTwist_tmul]
  have hR : (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
      (leftRegularCoact R H).rTensor H ∘ₗ Coalgebra.comul (R := R) =
        adjointTwist ∘ₗ (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R)).rTensor H ∘ₗ Coalgebra.comul (R := R) := by
    ext h
    simp only [LinearMap.comp_apply, ← (ℛ R h).eq, map_sum, LinearMap.rTensor_tmul,
      leftRegularCoact_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [← (ℛ R ((ℛ R h).left i)).eq, map_sum, TensorProduct.sum_tmul, adjointTwist_tmul]
  rw [hL, hR, Coalgebra.coassoc]

private lemma rightAdjointCoact_eq_mul_assoc_leftRegularCoact_comul :
    rightAdjointCoact R H =
      (LinearMap.mul' R H).lTensor H ∘ₗ (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        (leftRegularCoact R H).rTensor H ∘ₗ Coalgebra.comul (R := R) := by
  rw [rightAdjointCoact_def, LinearMap.lTensor_comp]
  simp only [LinearMap.comp_assoc, comm_assoc_comul_leftRegularCoact]

private noncomputable def mulTensorMul :
    (H ⊗[R] (H ⊗[R] H)) ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap).lTensor H ∘ₗ
    (TensorProduct.assoc R H (H ⊗[R] H) (H ⊗[R] H)).toLinearMap

private lemma mulTensorMul_tmul (x a₁ a₂ c₁ c₂ : H) :
    mulTensorMul (R := R) ((x ⊗ₜ[R] (a₁ ⊗ₜ[R] a₂)) ⊗ₜ[R] (c₁ ⊗ₜ[R] c₂)) =
      x ⊗ₜ[R] ((a₁ * c₁) ⊗ₜ[R] (a₂ * c₂)) := by
  simp [mulTensorMul]

private lemma mulTensorMul_comul (x a c : H) :
    mulTensorMul (R := R) ((x ⊗ₜ[R] Coalgebra.comul a) ⊗ₜ[R] Coalgebra.comul c) =
      x ⊗ₜ[R] Coalgebra.comul (a * c) := by
  rw [Bialgebra.comul_mul]
  simp [← (ℛ R a).eq, ← (ℛ R c).eq, map_sum, TensorProduct.tmul_sum, TensorProduct.sum_tmul,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mulTensorMul_tmul]

/-- Helper linear map sending `y ⊗ (u ⊗ b) ↦ ∑ y₀ ⊗ ((y₁ * b) ⊗ (u * c))` where
`∑ y₀ ⊗ y₁ = leftRegularCoact R H y`. -/
private noncomputable def finishAdjoint (c : H) : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mulRight R c) ∘ₗ
      (TensorProduct.comm R H (H ⊗[R] H)).toLinearMap).lTensor H ∘ₗ
    (TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap ∘ₗ
    (leftRegularCoact R H).rTensor (H ⊗[R] H)

private lemma finishAdjoint_tmul (c y u b : H) :
    finishAdjoint (R := R) c (y ⊗ₜ[R] (u ⊗ₜ[R] b)) =
      TensorProduct.assoc R H H H (((LinearMap.mul' R H).lTensor H
        (TensorProduct.assoc R H H H (leftRegularCoact R H y ⊗ₜ[R] b))) ⊗ₜ[R] (u * c)) := by
  simp only [finishAdjoint, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  induction leftRegularCoact R H y using TensorProduct.inductionOn with
  | tmul x v => simp
  | add p q hp hq => simp_all only [TensorProduct.add_tmul, map_add, LinearEquiv.coe_coe]

/-- The right adjoint coaction `rightAdjointCoact R H` is coassociative. -/
theorem rightAdjointCoact_coassoc :
    TensorProduct.assoc R H H H ∘ₗ (rightAdjointCoact R H).rTensor H ∘ₗ rightAdjointCoact R H =
      (Coalgebra.comul (R := R) (A := H)).lTensor H ∘ₗ rightAdjointCoact R H := by
  have hRHS : (Coalgebra.comul (R := R) (A := H)).lTensor H ∘ₗ rightAdjointCoact R H =
      mulTensorMul ∘ₗ ((TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          (leftRegularCoact R H).rTensor H ∘ₗ leftRegularCoact R H).rTensor (H ⊗[R] H) ∘ₗ
        (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R)).rTensor H ∘ₗ Coalgebra.comul (R := R) := by
    calc (Coalgebra.comul (R := R) (A := H)).lTensor H ∘ₗ rightAdjointCoact R H
        = mulTensorMul ∘ₗ TensorProduct.map
            ((Coalgebra.comul (R := R)).lTensor H ∘ₗ leftRegularCoact R H)
            (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
          rw [rightAdjointCoact_eq_mul_assoc_leftRegularCoact_comul]
          simp only [← LinearMap.comp_assoc]
          congr 1
          refine TensorProduct.ext' fun m₀ c ↦ ?_
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
            TensorProduct.map_tmul]
          induction leftRegularCoact R H m₀ using TensorProduct.inductionOn with
          | tmul x a => simp [mulTensorMul_comul]
          | add u v hu hv => simp_all only [TensorProduct.add_tmul, map_add]
      _ = _ := by
          rw [← leftRegularCoact_coassoc]
          have hmap : TensorProduct.map
              ((TensorProduct.assoc R H H H).toLinearMap ∘ₗ
                (leftRegularCoact R H).rTensor H ∘ₗ leftRegularCoact R H)
              (Coalgebra.comul (R := R)) =
              ((TensorProduct.assoc R H H H).toLinearMap ∘ₗ
                (leftRegularCoact R H).rTensor H ∘ₗ leftRegularCoact R H).rTensor (H ⊗[R] H) ∘ₗ
                (Coalgebra.comul (R := R)).lTensor H := by ext x y; simp
          rw [hmap]
          simp only [LinearMap.comp_assoc, ← Coalgebra.coassoc]
  rw [hRHS]
  nth_rw 2 [rightAdjointCoact_eq_mul_assoc_leftRegularCoact_comul]
  simp only [← LinearMap.comp_assoc]
  congr 1
  refine TensorProduct.ext' fun m₀ c ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
  have hL : (TensorProduct.assoc R H H H) ((rightAdjointCoact R H).rTensor H
      ((LinearMap.mul' R H).lTensor H
        ((TensorProduct.assoc R H H H) (leftRegularCoact R H m₀ ⊗ₜ[R] c)))) =
      finishAdjoint c ((TensorProduct.comm R H H).toLinearMap.lTensor H
        ((TensorProduct.assoc R H H H)
          ((Coalgebra.comul (R := R)).rTensor H (leftRegularCoact R H m₀)))) := by
    induction leftRegularCoact R H m₀ using TensorProduct.inductionOn with
    | tmul x a =>
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        LinearMap.rTensor_tmul]
      rw [rightAdjointCoact_eq_mul_assoc_leftRegularCoact_comul]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction Coalgebra.comul (R := R) x using TensorProduct.inductionOn with
      | tmul y b => simp [finishAdjoint_tmul]
      | add p q hp hq => simp_all only [map_add, TensorProduct.add_tmul]
    | add p q hp hq => simp_all only [map_add, TensorProduct.add_tmul]
  have hcomm := congrArg (finishAdjoint c)
    (LinearMap.congr_fun (comm_assoc_comul_leftRegularCoact (R := R) (H := H)) m₀)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcomm
  rw [hL, hcomm]
  induction Coalgebra.comul (R := R) m₀ using TensorProduct.inductionOn with
  | tmul a' b' =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    induction leftRegularCoact R H a' using TensorProduct.inductionOn with
    | tmul y u =>
      simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, finishAdjoint_tmul]
      induction leftRegularCoact R H y using TensorProduct.inductionOn with
      | tmul x v => simp [mulTensorMul_tmul]
      | add p q hp hq => simp_all only [TensorProduct.add_tmul, map_add]
    | add p q hp hq => simp_all only [TensorProduct.add_tmul, map_add]
  | add p q hp hq => simp_all only [TensorProduct.add_tmul, map_add]

variable (R H) in
/-- The right adjoint `Comodule R H H` structure on a Hopf algebra `H`, with coaction
`rightAdjointCoact R H` ($h \mapsto \sum h_{(2)} \otimes S(h_{(1)}) h_{(3)}$).

Like `TauCeti.Comodule.leftRegular`, this is a `def` with `@[instance_reducible]` rather than a
global instance because `H` already carries the regular comodule `TauCeti.Comodule.instSelf`. -/
@[instance_reducible]
noncomputable def rightAdjoint : Comodule R H H where
  coact := rightAdjointCoact R H
  coassoc := rightAdjointCoact_coassoc
  lTensor_counit_comp_coact := lTensor_counit_comp_rightAdjointCoact

/-- The coaction of `rightAdjoint R H` is `rightAdjointCoact R H`. -/
@[simp]
theorem rightAdjoint_coact : (rightAdjoint R H).coact = rightAdjointCoact R H := by rfl

/-- On a cocommutative Hopf algebra, the right adjoint coaction is the trivial coaction
`h ↦ h ⊗ₜ 1`. -/
theorem rightAdjointCoact_of_isCocomm [Coalgebra.IsCocomm R H] (h : H) :
    rightAdjointCoact R H h = h ⊗ₜ[R] 1 := by
  have hlreg (a : H) : leftRegularCoact R H a =
      (HopfAlgebra.antipode R).lTensor H (Coalgebra.comul (R := R) a) := by
    rw [leftRegularCoact_apply, Coalgebra.comm_comul]
  have hstep : rightAdjointCoact R H h =
      (LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).rTensor H ∘ₗ
        Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) h) := by
    have hmap : rightAdjointCoact R H =
        (LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).rTensor H).lTensor H ∘ₗ
          ((TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R)).rTensor H ∘ₗ Coalgebra.comul (R := R)) := by
      rw [rightAdjointCoact_eq_mul_assoc_leftRegularCoact_comul]
      simp only [← LinearMap.comp_assoc]
      congr 1
      refine TensorProduct.ext' fun a b ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hlreg, LinearEquiv.coe_coe]
      induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
      | tmul x y => simp
      | add p q hp hq => simp_all only [map_add, TensorProduct.add_tmul]
    rw [hmap, Coalgebra.coassoc]
    simp only [LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc]
  have hcancel : LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).rTensor H ∘ₗ
      Coalgebra.comul (R := R) = Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R) :=
    LinearMap.ext HopfAlgebra.mul_antipode_rTensor_comul_apply
  rw [hstep, hcancel, LinearMap.lTensor_comp_apply, Coalgebra.lTensor_counit_comul,
    LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]

/-- On any group-like element `g : H`, the right adjoint coaction satisfies
`rightAdjointCoact R H g = g ⊗ₜ 1`. -/
theorem rightAdjointCoact_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem R g) :
    rightAdjointCoact R H g = g ⊗ₜ[R] 1 := by
  simp [rightAdjointCoact_apply, leftRegularCoact_apply, hg.comul_eq_tmul_self,
    hg.antipode_mul_cancel]

/-- Contracting the left factor of `rightAdjointCoact R H h` with the counit yields the scalar
`algebraMap R H (counit h)` via the antipode cancellation law $\sum S(h_{(1)}) h_{(2)} =
\varepsilon(h) 1_H$. -/
theorem lid_rTensor_counit_rightAdjointCoact (h : H) :
    TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H (rightAdjointCoact R H h)) =
      algebraMap R H (Coalgebra.counit (R := R) h) := by
  have hfactor (z : H ⊗[R] H) :
      TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H
        ((LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap).lTensor H
          (TensorProduct.assoc R H H H ((Coalgebra.comul (R := R)).rTensor H z)))) =
        LinearMap.mul' R H (TensorProduct.comm R H H z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [← (ℛ R x).eq, map_sum, TensorProduct.sum_tmul, LinearMap.rTensor_tmul,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.mul'_apply,
        TensorProduct.lid_tmul, ← mul_smul_comm, ← Finset.mul_sum,
        Coalgebra.sum_counit_smul (ℛ R x)]
    | add p q hp hq => simp_all only [map_add]
  rw [rightAdjointCoact_apply, hfactor, leftRegularCoact_apply]
  have hswap (z : H ⊗[R] H) :
      TensorProduct.comm R H H ((HopfAlgebra.antipode R).lTensor H (TensorProduct.comm R H H z)) =
        (HopfAlgebra.antipode R).rTensor H z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add p q hp hq => simp [hp, hq]
  rw [hswap, HopfAlgebra.mul_antipode_rTensor_comul_apply]

end RightAdjointSemiring

section RightAdjointAugmentation

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

/-- If `h` lies in `augmentationSubmodule R H`, then `rightAdjointCoact R H h` lies in the image of
`(augmentationSubmodule R H).subtype.rTensor H`. -/
theorem rightAdjointCoact_mem_range_augmentation {h : H} (hh : h ∈ augmentationSubmodule R H) :
    rightAdjointCoact R H h ∈ LinearMap.range ((augmentationSubmodule R H).subtype.rTensor H) := by
  rw [mem_range_rTensor_augmentationSubmodule_subtype_iff, lid_rTensor_counit_rightAdjointCoact,
    mem_augmentationSubmodule.mp hh, map_zero]

variable (R H) in
/-- Restriction of the right adjoint coaction to `augmentationSubmodule R H`, defined via the split
projection `augmentationProj R H` without any flatness assumption on `H`. -/
noncomputable def augmentationRightAdjointCoact :
    augmentationSubmodule R H →ₗ[R] augmentationSubmodule R H ⊗[R] H :=
  (augmentationProj R H).rTensor H ∘ₗ rightAdjointCoact R H ∘ₗ (augmentationSubmodule R H).subtype

/-- Definitional formula for `augmentationRightAdjointCoact R H`. -/
theorem augmentationRightAdjointCoact_def :
    augmentationRightAdjointCoact R H =
      (augmentationProj R H).rTensor H ∘ₗ rightAdjointCoact R H ∘ₗ
        (augmentationSubmodule R H).subtype := by rfl

/-- Pointwise evaluation of `augmentationRightAdjointCoact R H`. -/
theorem augmentationRightAdjointCoact_apply (x : augmentationSubmodule R H) :
    augmentationRightAdjointCoact R H x =
      (augmentationProj R H).rTensor H (rightAdjointCoact R H x.1) := by rfl

/-- Applying `(augmentationSubmodule R H).subtype.rTensor H` to
`augmentationRightAdjointCoact R H x` recovers `rightAdjointCoact R H x.1`, expressing equivariance
of the inclusion $H^+ \hookrightarrow H$. -/
@[simp]
theorem rTensor_subtype_augmentationRightAdjointCoact (x : augmentationSubmodule R H) :
    (augmentationSubmodule R H).subtype.rTensor H (augmentationRightAdjointCoact R H x) =
      rightAdjointCoact R H x.1 := by
  rw [augmentationRightAdjointCoact_apply]
  apply rTensor_subtype_rTensor_augmentationProj_of_lid_eq_zero
  rw [lid_rTensor_counit_rightAdjointCoact, mem_augmentationSubmodule.mp x.2, map_zero]

variable (R H) in
/-- The restricted right adjoint `Comodule R H (augmentationSubmodule R H)` structure on $H^+$. -/
@[instance_reducible]
noncomputable def augmentationRightAdjoint : Comodule R H (augmentationSubmodule R H) where
  coact := augmentationRightAdjointCoact R H
  coassoc := by
    let _ : Comodule R H H := rightAdjoint R H
    let inst := ofInjective (augmentationRightAdjointCoact R H) (augmentationSubmodule R H).subtype
      (augmentationSubmodule R H).injective_subtype injective_rTensor_augmentationSubmodule_subtype
      (LinearMap.ext rTensor_subtype_augmentationRightAdjointCoact)
    simpa only [ofInjective_coact] using inst.coassoc
  lTensor_counit_comp_coact := by
    let _ : Comodule R H H := rightAdjoint R H
    let inst := ofInjective (augmentationRightAdjointCoact R H) (augmentationSubmodule R H).subtype
      (augmentationSubmodule R H).injective_subtype injective_rTensor_augmentationSubmodule_subtype
      (LinearMap.ext rTensor_subtype_augmentationRightAdjointCoact)
    simpa only [ofInjective_coact] using inst.lTensor_counit_comp_coact

/-- The coaction of `augmentationRightAdjoint R H` is `augmentationRightAdjointCoact R H`. -/
@[simp]
theorem augmentationRightAdjoint_coact :
    (augmentationRightAdjoint R H).coact = augmentationRightAdjointCoact R H := by rfl

end RightAdjointAugmentation

end TauCeti.Comodule

/-! ## Contragredient Left Coaction from a Bijective Antipode -/

namespace TauCeti.HopfAlgebra

open _root_.HopfAlgebra

section InverseAntipodeCoalgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H]

/-- The inverse of a bijective antipode preserves the counit. -/
@[simp]
theorem counit_inverseAntipode (hS : Function.Bijective (antipode R : H →ₗ[R] H)) (x : H) :
    Coalgebra.counit (R := R) (inverseAntipode hS x) = Coalgebra.counit (R := R) x := by
  rw [← counit_antipode (inverseAntipode hS x), antipode_inverseAntipode]

/-- The inverse of a bijective antipode reverses comultiplication:
$\Delta(S^{-1}(x)) = (S^{-1} \otimes S^{-1})(\mathrm{swap}(\Delta(x)))$. -/
theorem comul_inverseAntipode (hS : Function.Bijective (antipode R : H →ₗ[R] H)) (x : H) :
    Coalgebra.comul (R := R) (inverseAntipode hS x) =
      TensorProduct.map (inverseAntipode hS) (inverseAntipode hS)
        (TensorProduct.comm R H H (Coalgebra.comul (R := R) x)) := by
  have hant := antipode_comul_antidistrib_apply (R := R) (inverseAntipode hS x)
  rw [antipode_inverseAntipode] at hant
  have hact := congrArg (fun z ↦ TensorProduct.map (inverseAntipode hS) (inverseAntipode hS)
    (TensorProduct.comm R H H z)) hant
  have hcancel (z : H ⊗[R] H) :
      TensorProduct.map (inverseAntipode hS) (inverseAntipode hS) (TensorProduct.comm R H H
        (TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H z))) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add p q hp hq => simp [hp, hq]
  exact (hcancel _).symm.trans hact.symm

end InverseAntipodeCoalgebra

end TauCeti.HopfAlgebra

namespace TauCeti.Comodule

section ContragredientHelper

variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid M]
  [Module R M]

private noncomputable def reverseInverseAntipode
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    M ⊗[R] (H ⊗[R] H) →ₗ[R] (H ⊗[R] H) ⊗[R] M :=
  (TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS)
      (TauCeti.HopfAlgebra.inverseAntipode hS) ∘ₗ
    (TensorProduct.comm R H H).toLinearMap).rTensor M ∘ₗ
    (TensorProduct.comm R M (H ⊗[R] H)).toLinearMap

private lemma reverseInverseAntipode_tmul
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (m : M) (a b : H) :
    reverseInverseAntipode hS (m ⊗ₜ[R] (a ⊗ₜ[R] b)) =
      (TauCeti.HopfAlgebra.inverseAntipode hS b ⊗ₜ[R]
        TauCeti.HopfAlgebra.inverseAntipode hS a) ⊗ₜ[R] m := by
  simp [reverseInverseAntipode]

end ContragredientHelper

section ContragredientLeftCoact

variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid M]
  [Module R M] [Comodule R H M]

/-- The contragredient left $H$-coaction `M →ₗ[R] H ⊗[R] M` induced on a right $H$-comodule `M` by
a bijective antipode, sending $m \mapsto (S^{-1} \otimes \mathrm{id}_M)(\mathrm{swap}(\rho(m)))$. -/
noncomputable def contragredientLeftCoact
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) : M →ₗ[R] H ⊗[R] M :=
  (TauCeti.HopfAlgebra.inverseAntipode hS).rTensor M ∘ₗ (TensorProduct.comm R M H).toLinearMap ∘ₗ
    Comodule.coact (R := R) (C := H) (M := M)

/-- Definitional formula for `contragredientLeftCoact hS`. -/
theorem contragredientLeftCoact_def
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    contragredientLeftCoact (M := M) hS =
      (TauCeti.HopfAlgebra.inverseAntipode hS).rTensor M ∘ₗ
        (TensorProduct.comm R M H).toLinearMap ∘ₗ Comodule.coact (R := R) (C := H) (M := M) := by
  rfl

/-- Pointwise evaluation of `contragredientLeftCoact hS`. -/
theorem contragredientLeftCoact_apply
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (m : M) :
    contragredientLeftCoact hS m =
      (TauCeti.HopfAlgebra.inverseAntipode hS).rTensor M
        (TensorProduct.comm R M H (Comodule.coact (R := R) (C := H) m)) := by rfl

/-- Left counitality of `contragredientLeftCoact hS`:
$(\varepsilon \otimes \mathrm{id}_M)(\rho_L(m)) = 1 \otimes m$. -/
@[simp]
theorem rTensor_counit_contragredientLeftCoact
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (m : M) :
    (Coalgebra.counit (R := R)).rTensor M (contragredientLeftCoact hS m) = 1 ⊗ₜ[R] m := by
  rw [contragredientLeftCoact_apply, ← LinearMap.rTensor_comp_apply]
  have hcounit : Coalgebra.counit (R := R) ∘ₗ TauCeti.HopfAlgebra.inverseAntipode hS =
      Coalgebra.counit (R := R) :=
    LinearMap.ext (TauCeti.HopfAlgebra.counit_inverseAntipode hS)
  have hcomm (z : M ⊗[R] H) :
      (Coalgebra.counit (R := R)).rTensor M (TensorProduct.comm R M H z) =
        TensorProduct.comm R M R ((Coalgebra.counit (R := R)).lTensor M z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x c => simp
    | add p q hp hq => simp [hp, hq]
  rw [hcounit, hcomm, lTensor_counit_coact, TensorProduct.comm_tmul]

/-- Left coassociativity of `contragredientLeftCoact hS`:
$\mathrm{assoc}^{-1}((\mathrm{id}_H \otimes \rho_L)(\rho_L(m))) =
(\Delta \otimes \mathrm{id}_M)(\rho_L(m))$. -/
theorem assoc_symm_lTensor_contragredientLeftCoact
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (m : M) :
    (TensorProduct.assoc R H H M).symm
        ((contragredientLeftCoact hS).lTensor H (contragredientLeftCoact hS m)) =
      (Coalgebra.comul (R := R)).rTensor M (contragredientLeftCoact hS m) := by
  have hL : (TensorProduct.assoc R H H M).symm
        ((contragredientLeftCoact hS).lTensor H (contragredientLeftCoact hS m)) =
      reverseInverseAntipode hS
        (TensorProduct.assoc R M H H ((coact (R := R) (C := H)).rTensor H (coact m))) := by
    rw [contragredientLeftCoact_apply]
    induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
    | tmul x c₂ =>
      simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        contragredientLeftCoact_apply]
      induction coact (R := R) (C := H) x using TensorProduct.inductionOn with
      | tmul m₀ c₁ => simp [reverseInverseAntipode_tmul]
      | add p q hp hq => simp_all only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
    | add p q hp hq => simp_all only [map_add]
  have hR : (Coalgebra.comul (R := R)).rTensor M (contragredientLeftCoact hS m) =
      reverseInverseAntipode hS ((Coalgebra.comul (R := R)).lTensor M (coact m)) := by
    rw [contragredientLeftCoact_apply]
    induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
    | tmul m₀ c =>
      simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TauCeti.HopfAlgebra.comul_inverseAntipode]
      induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
      | tmul c₁ c₂ => simp [reverseInverseAntipode_tmul]
      | add p q hp hq => simp_all only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
    | add p q hp hq => simp_all only [map_add]
  rw [hL, hR, coassoc_apply]

/-- Applying the antipode on the left factor of `contragredientLeftCoact hS m` recovers the swapped
right coaction $\mathrm{swap}(\rho(m))$. -/
@[simp]
theorem rTensor_antipode_contragredientLeftCoact
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (m : M) :
    (HopfAlgebra.antipode R).rTensor M (contragredientLeftCoact hS m) =
      TensorProduct.comm R M H (Comodule.coact (R := R) (C := H) m) := by
  rw [contragredientLeftCoact_apply, ← LinearMap.rTensor_comp_apply]
  have hcomp : HopfAlgebra.antipode R ∘ₗ TauCeti.HopfAlgebra.inverseAntipode hS = LinearMap.id :=
    LinearMap.ext (TauCeti.HopfAlgebra.antipode_inverseAntipode hS)
  rw [hcomp, LinearMap.rTensor_id, LinearMap.id_apply]

end ContragredientLeftCoact

section ContragredientRegular

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- On the regular right comodule $(H, \Delta)$, the contragredient left coaction sends $S(h)$ to
$(\mathrm{id}_H \otimes S)(\Delta(h))$. -/
@[simp]
theorem contragredientLeftCoact_antipode
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (h : H) :
    contragredientLeftCoact (M := H) hS (HopfAlgebra.antipode R h) =
      (HopfAlgebra.antipode R).lTensor H (Coalgebra.comul (R := R) h) := by
  rw [contragredientLeftCoact_apply, instSelf_coact,
    TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | tmul a b => simp
  | add p q hp hq => simp [hp, hq]

end ContragredientRegular

end TauCeti.Comodule
