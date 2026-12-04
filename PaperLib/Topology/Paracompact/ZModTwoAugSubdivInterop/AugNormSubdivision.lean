module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution
public import PaperLib.AlgebraicTopology.Equivariant.AugComplex.Basic
public import PaperLib.Topology.TopologicalSpace.Basic.BarySubdivPrismHomotInterop.SubdivisionPrismBridge
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
import TauCeti.AlgebraicTopology.Singular.Subdivision.Homotopy
import TauCeti.AlgebraicTopology.Singular.Subdivision.AffineChain

/-!
# Equivariant `ℤ/2ℤ` Augmented Norm Complexes and Barycentric Subdivision Bridge

This module bridges the involutive singular chain representation complex
(`TauCeti.singularChainsRepresentation`, `TauCeti.singularChainsRep`) with the algebraic theory of
augmented `ZMod 2`-chain complexes with involution (`AlgebraicTopology.ZModTwoAugComplex`,
`AlgebraicTopology.ZModTwoAugComplex.normOp`) and iterated barycentric subdivision
(`TauCeti.singularSubdivisionX`, `iteratedSingularSubdivisionX`, `iteratedSingularPrismX`).

All theorems are proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main Definitions

- `AlgebraicTopology.SubdivAugGroupHomInterop.zmodTwoAugComplex_normTransfer_subcomplex`: the
  Smith norm-transfer subcomplex `range (K.normOp ·)` of a `ZModTwoAugComplex` (with zero
  augmentation and trivial involution).
- `AlgebraicTopology.SubdivAugGroupHomInterop.zmodTwoAugComplexNormKernelSubcomplex`: the
  invariant subcomplex `ker (K.normOp ·)` of a `ZModTwoAugComplex`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.zmodTwoAugComplexNormQuotientComplex`: the
  residual coinvariant quotient complex `C · ⧸ range (K.normOp ·)` with induced augmentation.
- `AlgebraicTopology.SubdivAugGroupHomInterop.repNormOp` and
  `AlgebraicTopology.SubdivAugGroupHomInterop.repResidualOp`: the Smith norm (`1 + τ`) and
  residual (`1 - τ`) operators on `TauCeti.singularChainsRep k E G` over any commutative ring `k`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.singularChainsRep_zmodTwoInvolution_toAugComplex`:
  realizes the `ZMod 2`-singular chains of a topological `G`-space equipped with an involutive
  element `τ : G` (`τ * τ = 1`) as an `AlgebraicTopology.ZModTwoAugComplex`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.singularChainsRepSubdivision`,
  `AlgebraicTopology.SubdivAugGroupHomInterop.singularChainsRepIteratedSubdivision`, and
  `AlgebraicTopology.SubdivAugGroupHomInterop.singularChainsRepIteratedSubdivisionHomotopy`:
  equivariant barycentric subdivision chain maps and telescopic equivariant chain homotopies in
  `ChainComplex (Rep k G) ℕ`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.singularChainsRepSubdivisionAugHom` and
  `AlgebraicTopology.SubdivAugGroupHomInterop.singularChainsRepIteratedSubdivisionAugHom`:
  barycentric subdivision as an equivariant augmentation-preserving `ZModTwoAugComplexHom`.

## Main Theorems

- `AlgebraicTopology.SubdivAugGroupHomInterop.singularChainsRep_subdiv_equivariant`: singular
  barycentric subdivision commutes with the `G`-action on singular chains.
- `AlgebraicTopology.SubdivAugGroupHomInterop.singularChainsRep_iteratedSubdiv_equivariant`:
  `m`-fold iterated singular barycentric subdivision commutes with the `G`-action.
- `AlgebraicTopology.SubdivAugGroupHomInterop.sphereCellular_normTransfer_witness`: concrete
  non-vacuity witness on `AlgebraicTopology.sphereCellularComplex`.

## References

- P. A. Smith, *Transformations of finite period*, Ann. of Math. (1938–1941).
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Chapter III (Smith theory).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial
open TauCeti

universe u v

namespace AlgebraicTopology.SubdivAugGroupHomInterop

open PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop

/-! ### 1. Smith Norm-Transfer, Kernel, and Residual Subcomplexes on `ZModTwoAugComplex` -/

section ZModTwoNormSubcomplex

variable {C : ℕ → Type u} [∀ i, AddCommGroup (C i)] [∀ i, Module (ZMod 2) (C i)]
variable {D : ℕ → Type v} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]

/-- In any `ZMod 2`-module, every element satisfies `x + x = 0`. -/
private theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2 : ((1 : ZMod 2) + (1 : ZMod 2)) • x = 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zero_smul]
  simpa only [add_smul, one_smul] using h2

/-- In any `ZMod 2`-module, negation is the identity. -/
private theorem neg_eq_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (add_self_zmod2 x)

/-- Over `ZMod 2`, `1 + τ` coincides with `1 - τ` as linear endomorphisms:
`K.normOp i = LinearMap.id - K.inv i`. -/
theorem normOp_eq_id_sub_inv (K : ZModTwoAugComplex C) (i : ℕ) :
    K.normOp i = LinearMap.id - K.inv i := by
  ext x
  rw [ZModTwoAugComplex.normOp_apply, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_add_neg,
    neg_eq_self_zmod2]

/-- Elementwise equality `K.normOp i x = x - K.inv i x` over `ZMod 2`. -/
theorem normOp_apply_eq_sub (K : ZModTwoAugComplex C) (i : ℕ) (x : C i) :
    K.normOp i x = x - K.inv i x := by
  rw [ZModTwoAugComplex.normOp_apply, sub_eq_add_neg, neg_eq_self_zmod2]

/-- An element lies in the kernel of `K.normOp i` iff it is fixed by `K.inv i`. -/
theorem mem_ker_normOp_iff_inv_eq (K : ZModTwoAugComplex C) (i : ℕ) (x : C i) :
    x ∈ LinearMap.ker (K.normOp i) ↔ K.inv i x = x := by
  rw [LinearMap.mem_ker, normOp_apply_eq_sub, sub_eq_zero, eq_comm]

/-- Elementwise characterization of `K.normOp i x = 0`. -/
theorem normOp_eq_zero_iff_inv_eq (K : ZModTwoAugComplex C) (i : ℕ) (x : C i) :
    K.normOp i x = 0 ↔ K.inv i x = x := by
  simpa only [LinearMap.mem_ker] using mem_ker_normOp_iff_inv_eq K i x

/-- The differential of `K` maps `range (K.normOp (i + 1))` into `range (K.normOp i)`. -/
theorem map_range_normOp_le (K : ZModTwoAugComplex C) (i : ℕ) :
    Submodule.map (K.d i) (LinearMap.range (K.normOp (i + 1))) ≤
      LinearMap.range (K.normOp i) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨K.d i x, (K.d_normOp_apply i x).symm⟩

/-- The differential of `K` maps `ker (K.normOp (i + 1))` into `ker (K.normOp i)`. -/
theorem map_ker_normOp_le (K : ZModTwoAugComplex C) (i : ℕ) :
    Submodule.map (K.d i) (LinearMap.ker (K.normOp (i + 1))) ≤
      LinearMap.ker (K.normOp i) := by
  rintro _ ⟨x, hx, rfl⟩
  change K.normOp (i + 1) x = 0 at hx
  rw [LinearMap.mem_ker, ← K.d_normOp_apply i x, hx, map_zero]

/-- **The Smith norm-transfer subcomplex `(1 + τ)K`** associated to a `ZModTwoAugComplex`: its
degree-`i` chain group is `LinearMap.range (K.normOp i)`, its differential is the restriction of
`K.d i`, its involution is the identity (since `τ ∘ (1 + τ) = 1 + τ`), and its augmentation is
zero (since `ε ∘ (1 + τ) = 0` over `ZMod 2`). -/
@[nolint defsWithUnderscore]
def zmodTwoAugComplex_normTransfer_subcomplex (K : ZModTwoAugComplex C) :
    ZModTwoAugComplex (fun i ↦ ↥(LinearMap.range (K.normOp i))) where
  d i := (K.d i).restrict fun _ hx ↦ by
    rcases hx with ⟨y, rfl⟩
    exact ⟨K.d i y, (K.d_normOp_apply i y).symm⟩
  aug := 0
  inv _ := LinearMap.id
  d_comp_d i := by
    ext x
    simp
  aug_comp_d := by
    ext x
    simp
  d_comp_inv i := by
    ext x
    simp
  inv_comp_inv i := by
    ext x
    simp
  aug_comp_inv := by
    ext x
    simp

/-- Underlying elementwise differential of `zmodTwoAugComplex_normTransfer_subcomplex`. -/
@[simp]
theorem zmodTwoAugComplex_normTransfer_subcomplex_d_val (K : ZModTwoAugComplex C) (i : ℕ)
    (x : LinearMap.range (K.normOp (i + 1))) :
    ((zmodTwoAugComplex_normTransfer_subcomplex K).d i x).1 = K.d i x.1 := by
  rfl

/-- The augmentation of `zmodTwoAugComplex_normTransfer_subcomplex` is zero. -/
@[simp]
theorem zmodTwoAugComplex_normTransfer_subcomplex_aug (K : ZModTwoAugComplex C) :
    (zmodTwoAugComplex_normTransfer_subcomplex K).aug = 0 := by
  rfl

/-- The involution on `zmodTwoAugComplex_normTransfer_subcomplex` is the identity. -/
@[simp]
theorem zmodTwoAugComplex_normTransfer_subcomplex_inv (K : ZModTwoAugComplex C) (i : ℕ) :
    (zmodTwoAugComplex_normTransfer_subcomplex K).inv i = LinearMap.id := by
  rfl

/-- The norm operator on `zmodTwoAugComplex_normTransfer_subcomplex` vanishes identically. -/
@[simp]
theorem zmodTwoAugComplex_normTransfer_subcomplex_normOp (K : ZModTwoAugComplex C) (i : ℕ) :
    (zmodTwoAugComplex_normTransfer_subcomplex K).normOp i = 0 := by
  ext x
  change x.1 + x.1 = 0
  exact add_self_zmod2 x.1

/-- **The invariant / Smith kernel subcomplex `ker (1 + τ) = K^τ`** of a `ZModTwoAugComplex`: its
degree-`i` chain group is `LinearMap.ker (K.normOp i)`, with restricted differential, restricted
augmentation, and trivial involution. -/
def zmodTwoAugComplexNormKernelSubcomplex (K : ZModTwoAugComplex C) :
    ZModTwoAugComplex (fun i ↦ ↥(LinearMap.ker (K.normOp i))) where
  d i := (K.d i).restrict fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← K.d_normOp_apply i x, hx, map_zero]
  aug := K.aug.comp (LinearMap.ker (K.normOp 0)).subtype
  inv _ := LinearMap.id
  d_comp_d i := by
    ext x
    simp
  aug_comp_d := by
    ext x
    simp
  d_comp_inv i := by
    ext x
    simp
  inv_comp_inv i := by
    ext x
    simp
  aug_comp_inv := by
    ext x
    simp

/-- Underlying elementwise differential of `zmodTwoAugComplexNormKernelSubcomplex`. -/
@[simp]
theorem zmodTwoAugComplexNormKernelSubcomplex_d_val (K : ZModTwoAugComplex C) (i : ℕ)
    (x : LinearMap.ker (K.normOp (i + 1))) :
    ((zmodTwoAugComplexNormKernelSubcomplex K).d i x).1 = K.d i x.1 := by
  rfl

/-- Augmentation evaluation on `zmodTwoAugComplexNormKernelSubcomplex`. -/
@[simp]
theorem zmodTwoAugComplexNormKernelSubcomplex_aug_apply (K : ZModTwoAugComplex C)
    (x : LinearMap.ker (K.normOp 0)) :
    (zmodTwoAugComplexNormKernelSubcomplex K).aug x = K.aug x.1 := by
  rfl

/-- Canonical inclusion of `zmodTwoAugComplexNormKernelSubcomplex K` into `K` as an equivariant,
augmentation-preserving chain map. -/
def normKernelInclHom (K : ZModTwoAugComplex C) :
    ZModTwoAugComplexHom (zmodTwoAugComplexNormKernelSubcomplex K) K where
  f i := (LinearMap.ker (K.normOp i)).subtype
  comm_d i := by
    ext x
    rfl
  comm_aug := by
    ext x
    rfl
  comm_inv i := by
    ext x
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      zmodTwoAugComplexNormKernelSubcomplex, LinearMap.id_apply]
    exact (mem_ker_normOp_iff_inv_eq K i x.1).mp x.2

/-- Elementwise evaluation of `normKernelInclHom`. -/
@[simp]
theorem normKernelInclHom_f_apply (K : ZModTwoAugComplex C) (i : ℕ)
    (x : LinearMap.ker (K.normOp i)) :
    (normKernelInclHom K).f i x = x.1 := by
  rfl

/-- **The residual / coinvariant quotient complex `K / (1 + τ)K`** associated to a
`ZModTwoAugComplex`, carrying the induced differential, induced augmentation (well-defined because
`K.aug ∘ K.normOp 0 = 0`), and trivial involution. -/
def zmodTwoAugComplexNormQuotientComplex (K : ZModTwoAugComplex C) :
    ZModTwoAugComplex (fun i ↦ C i ⧸ LinearMap.range (K.normOp i)) where
  d i := Submodule.mapQ (LinearMap.range (K.normOp (i + 1))) (LinearMap.range (K.normOp i))
    (K.d i) (by
      rintro x ⟨y, rfl⟩
      exact ⟨K.d i y, (K.d_normOp_apply i y).symm⟩)
  aug := Submodule.liftQ (LinearMap.range (K.normOp 0)) K.aug (by
    rintro _ ⟨y, rfl⟩
    exact K.aug_normOp_apply y)
  inv _ := LinearMap.id
  d_comp_d i := by
    refine Submodule.linearMap_qext (LinearMap.range (K.normOp (i + 2))) ?_
    ext x
    simp
  aug_comp_d := by
    refine Submodule.linearMap_qext (LinearMap.range (K.normOp 1)) ?_
    ext x
    simp
  d_comp_inv i := by
    ext x
    simp
  inv_comp_inv i := by
    ext x
    simp
  aug_comp_inv := by
    ext x
    simp

/-- Differential evaluation on cosets in `zmodTwoAugComplexNormQuotientComplex`. -/
@[simp]
theorem zmodTwoAugComplexNormQuotientComplex_d_mk (K : ZModTwoAugComplex C) (i : ℕ)
    (x : C (i + 1)) :
    (zmodTwoAugComplexNormQuotientComplex K).d i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (K.d i x) := by
  rfl

/-- Augmentation evaluation on cosets in `zmodTwoAugComplexNormQuotientComplex`. -/
@[simp]
theorem zmodTwoAugComplexNormQuotientComplex_aug_mk (K : ZModTwoAugComplex C) (x : C 0) :
    (zmodTwoAugComplexNormQuotientComplex K).aug (Submodule.Quotient.mk x) = K.aug x := by
  rfl

/-- Involution on `zmodTwoAugComplexNormQuotientComplex` is the identity. -/
@[simp]
theorem zmodTwoAugComplexNormQuotientComplex_inv (K : ZModTwoAugComplex C) (i : ℕ) :
    (zmodTwoAugComplexNormQuotientComplex K).inv i = LinearMap.id := by
  rfl

/-- Canonical quotient projection from `K` onto `zmodTwoAugComplexNormQuotientComplex K`. -/
def normQuotientProjHom (K : ZModTwoAugComplex C) :
    ZModTwoAugComplexHom K (zmodTwoAugComplexNormQuotientComplex K) where
  f i := (LinearMap.range (K.normOp i)).mkQ
  comm_d i := by
    ext x
    rfl
  comm_aug := by
    ext x
    rfl
  comm_inv i := by
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
      zmodTwoAugComplexNormQuotientComplex, LinearMap.id_apply]
    symm
    rw [Submodule.Quotient.eq]
    refine ⟨x, ?_⟩
    rw [ZModTwoAugComplex.normOp_apply, sub_eq_add_neg, neg_eq_self_zmod2, add_comm]

/-- Elementwise evaluation of `normQuotientProjHom`. -/
@[simp]
theorem normQuotientProjHom_f_apply (K : ZModTwoAugComplex C) (i : ℕ) (x : C i) :
    (normQuotientProjHom K).f i x = Submodule.Quotient.mk x := by
  rfl

/-- The canonical surjection `K.normOp i` onto its range
`zmodTwoAugComplex_normTransfer_subcomplex`, intertwining differentials. -/
def normTransferSurj (K : ZModTwoAugComplex C) (i : ℕ) :
    C i →ₗ[ZMod 2] ↥(LinearMap.range (K.normOp i)) :=
  (K.normOp i).rangeRestrict

/-- Evaluation of `normTransferSurj` in the ambient module. -/
@[simp]
theorem normTransferSurj_val (K : ZModTwoAugComplex C) (i : ℕ) (x : C i) :
    (normTransferSurj K i x).1 = K.normOp i x := by
  rfl

/-- `normTransferSurj` is surjective in every degree. -/
theorem normTransferSurj_surjective (K : ZModTwoAugComplex C) (i : ℕ) :
    Function.Surjective (normTransferSurj K i) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- `normTransferSurj` commutes with the chain differentials. -/
theorem normTransferSurj_comm_d (K : ZModTwoAugComplex C) (i : ℕ) :
    ((zmodTwoAugComplex_normTransfer_subcomplex K).d i).comp (normTransferSurj K (i + 1)) =
      (normTransferSurj K i).comp (K.d i) := by
  ext x
  exact K.d_normOp_apply i x

/-- `normTransferSurj` is invariant under the involution `K.inv i`. -/
@[simp]
theorem normTransferSurj_comp_inv (K : ZModTwoAugComplex C) (i : ℕ) :
    (normTransferSurj K i).comp (K.inv i) = normTransferSurj K i := by
  ext x
  exact DFunLike.congr_fun (K.normOp_comp_inv i) x

/-- Functoriality of the Smith norm-transfer subcomplex under equivariant chain maps. -/
def normTransferSubcomplexMap {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) :
    ZModTwoAugComplexHom (zmodTwoAugComplex_normTransfer_subcomplex K)
      (zmodTwoAugComplex_normTransfer_subcomplex L) where
  f i := (φ.f i).restrict fun _ ⟨y, hy⟩ ↦ by
    subst hy
    exact ⟨φ.f i y, φ.comm_normOp_apply i y⟩
  comm_d i := by
    ext x
    exact φ.comm_d_apply i x.1
  comm_aug := by
    ext x
    simp
  comm_inv i := by
    ext x
    rfl

/-- Elementwise evaluation of `normTransferSubcomplexMap`. -/
@[simp]
theorem normTransferSubcomplexMap_f_val {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) (i : ℕ) (x : LinearMap.range (K.normOp i)) :
    ((normTransferSubcomplexMap φ).f i x).1 = φ.f i x.1 := by
  rfl

/-- Functoriality of the Smith kernel subcomplex under equivariant chain maps. -/
def normKernelSubcomplexMap {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) :
    ZModTwoAugComplexHom (zmodTwoAugComplexNormKernelSubcomplex K)
      (zmodTwoAugComplexNormKernelSubcomplex L) where
  f i := (φ.f i).restrict fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [φ.comm_normOp_apply i x, hx, map_zero]
  comm_d i := by
    ext x
    exact φ.comm_d_apply i x.1
  comm_aug := by
    ext x
    exact φ.comm_aug_apply x.1
  comm_inv i := by
    ext x
    rfl

/-- Functoriality of the residual quotient complex under equivariant chain maps. -/
def normQuotientMap {K : ZModTwoAugComplex C} {L : ZModTwoAugComplex D}
    (φ : ZModTwoAugComplexHom K L) :
    ZModTwoAugComplexHom (zmodTwoAugComplexNormQuotientComplex K)
      (zmodTwoAugComplexNormQuotientComplex L) where
  f i := Submodule.mapQ (LinearMap.range (K.normOp i)) (LinearMap.range (L.normOp i))
    (φ.f i) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨φ.f i y, φ.comm_normOp_apply i y⟩)
  comm_d i := by
    refine Submodule.linearMap_qext (LinearMap.range (K.normOp (i + 1))) ?_
    ext x
    exact congrArg Submodule.Quotient.mk (φ.comm_d_apply i x)
  comm_aug := by
    refine Submodule.linearMap_qext (LinearMap.range (K.normOp 0)) ?_
    ext x
    exact φ.comm_aug_apply x
  comm_inv i := by
    ext x
    rfl

end ZModTwoNormSubcomplex

/-! ### 2. Smith `1 ± τ` Operators on Singular Representation Chains over Any Ring -/

section GeneralRingSmithOperators

variable (k : Type u) [CommRing k] (E : TopCat.{u}) (G : Type u) [Monoid G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- The degree-`n` Smith norm operator `1 + τ` on the singular representation chains of `E`
with respect to an element `τ : G`. -/
def repNormOp (τ : G) (n : ℕ) :
    ((TauCeti.singularChains k).obj E).X n →ₗ[k] ((TauCeti.singularChains k).obj E).X n :=
  LinearMap.id + TauCeti.singularChainsRepresentation k E G n τ

/-- The degree-`n` Smith residual operator `1 - τ` on the singular representation chains of `E`
with respect to an element `τ : G`. -/
def repResidualOp (τ : G) (n : ℕ) :
    ((TauCeti.singularChains k).obj E).X n →ₗ[k] ((TauCeti.singularChains k).obj E).X n :=
  LinearMap.id - TauCeti.singularChainsRepresentation k E G n τ

/-- Elementwise evaluation of `repNormOp`. -/
@[simp]
theorem repNormOp_apply (τ : G) (n : ℕ) (c : ((TauCeti.singularChains k).obj E).X n) :
    repNormOp k E G τ n c = c + TauCeti.singularChainsRepresentation k E G n τ c := by
  rfl

/-- Elementwise evaluation of `repResidualOp`. -/
@[simp]
theorem repResidualOp_apply (τ : G) (n : ℕ) (c : ((TauCeti.singularChains k).obj E).X n) :
    repResidualOp k E G τ n c = c - TauCeti.singularChainsRepresentation k E G n τ c := by
  rfl

/-- When `τ * τ = 1`, `(1 + τ) ∘ (1 - τ) = 0` on singular `n`-chains over any ring `k`. -/
@[simp]
theorem repNormOp_comp_repResidualOp (τ : G) (hτ : τ * τ = 1) (n : ℕ) :
    (repNormOp k E G τ n).comp (repResidualOp k E G τ n) = 0 := by
  ext c
  simp only [LinearMap.comp_apply, repNormOp_apply, repResidualOp_apply, map_sub,
    LinearMap.zero_apply]
  have hsq : TauCeti.singularChainsRepresentation k E G n τ
      (TauCeti.singularChainsRepresentation k E G n τ c) = c := by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, hτ, map_one]
    rfl
  rw [hsq]
  abel

/-- When `τ * τ = 1`, `(1 - τ) ∘ (1 + τ) = 0` on singular `n`-chains over any ring `k`. -/
@[simp]
theorem repResidualOp_comp_repNormOp (τ : G) (hτ : τ * τ = 1) (n : ℕ) :
    (repResidualOp k E G τ n).comp (repNormOp k E G τ n) = 0 := by
  ext c
  simp only [LinearMap.comp_apply, repNormOp_apply, repResidualOp_apply, map_add,
    LinearMap.zero_apply]
  have hsq : TauCeti.singularChainsRepresentation k E G n τ
      (TauCeti.singularChainsRepresentation k E G n τ c) = c := by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, hτ, map_one]
    rfl
  rw [hsq]
  abel

/-- The singular boundary commutes with `repNormOp` (`1 + τ`). -/
theorem d_comp_repNormOp (τ : G) (n : ℕ) (c : ((TauCeti.singularChains k).obj E).X (n + 1)) :
    ((TauCeti.singularChains k).obj E).d (n + 1) n (repNormOp k E G τ (n + 1) c) =
      repNormOp k E G τ n (((TauCeti.singularChains k).obj E).d (n + 1) n c) := by
  simp only [repNormOp_apply, map_add]
  congr 1
  have hcomm := congrArg (fun φ ↦ φ.hom c)
    (((TauCeti.singularChains k).map
      (TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩)).comm (n + 1) n)
  simpa only [TauCeti.singularChainsRepresentation_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply] using hcomm

/-- The singular boundary commutes with `repResidualOp` (`1 - τ`). -/
theorem d_comp_repResidualOp (τ : G) (n : ℕ) (c : ((TauCeti.singularChains k).obj E).X (n + 1)) :
    ((TauCeti.singularChains k).obj E).d (n + 1) n (repResidualOp k E G τ (n + 1) c) =
      repResidualOp k E G τ n (((TauCeti.singularChains k).obj E).d (n + 1) n c) := by
  simp only [repResidualOp_apply, map_sub]
  congr 1
  have hcomm := congrArg (fun φ ↦ φ.hom c)
    (((TauCeti.singularChains k).map
      (TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩)).comm (n + 1) n)
  simpa only [TauCeti.singularChainsRepresentation_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply] using hcomm

/-- The singular augmentation vanishes on `repResidualOp` (`1 - τ`) over any ring `k`. -/
theorem singularAugment_repResidualOp (τ : G) (c : ((TauCeti.singularChains k).obj E).X 0) :
    TauCeti.singularAugment k E (repResidualOp k E G τ 0 c) = 0 := by
  rw [repResidualOp_apply, map_sub, TauCeti.singularChainsRepresentation_apply]
  change TauCeti.singularAugment k E c -
      TauCeti.singularAugment k E (((TauCeti.singularChains k).map
        (TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩)).f 0 c) = 0
  rw [TauCeti.singularAugment_map, sub_self]

/-- The Smith norm operator `1 + τ` as a chain map on `(singularChains k).obj E`. -/
def repNormChainMap (τ : G) :
    (TauCeti.singularChains k).obj E ⟶ (TauCeti.singularChains k).obj E where
  f n := ModuleCat.ofHom (repNormOp k E G τ n)
  comm' i j h := by
    have hij : j + 1 = i := h
    subst hij
    ext c
    exact d_comp_repNormOp k E G τ j c

/-- The Smith residual operator `1 - τ` as a chain map on `(singularChains k).obj E`. -/
def repResidualChainMap (τ : G) :
    (TauCeti.singularChains k).obj E ⟶ (TauCeti.singularChains k).obj E where
  f n := ModuleCat.ofHom (repResidualOp k E G τ n)
  comm' i j h := by
    have hij : j + 1 = i := h
    subst hij
    ext c
    exact d_comp_repResidualOp k E G τ j c

/-- Component evaluation of `repNormChainMap`. -/
@[simp]
theorem repNormChainMap_f_apply (τ : G) (n : ℕ) (c : ((TauCeti.singularChains k).obj E).X n) :
    (repNormChainMap k E G τ).f n c = repNormOp k E G τ n c := by
  rfl

/-- Component evaluation of `repResidualChainMap`. -/
@[simp]
theorem repResidualChainMap_f_apply (τ : G) (n : ℕ) (c : ((TauCeti.singularChains k).obj E).X n) :
    (repResidualChainMap k E G τ).f n c = repResidualOp k E G τ n c := by
  rfl

end GeneralRingSmithOperators

/-! ### 3. Bridging Involutive Singular Representation Chains to `ZModTwoAugComplex` -/

section SingularToZModTwoAug

/-- **Canonical bridge from involutive singular representation chains to `ZModTwoAugComplex`.**
Given a topological space `E` acted on continuously by a monoid `G` and an involution `τ : G`
(`τ * τ = 1`), the singular chains `C_*(E; 𝔽₂)` with singular boundary, singular augmentation,
and the action of `τ` via `TauCeti.singularChainsRepresentation` form a `ZModTwoAugComplex`. -/
@[nolint defsWithUnderscore]
def singularChainsRep_zmodTwoInvolution_toAugComplex
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) :
    ZModTwoAugComplex (fun n ↦ (((TauCeti.singularChains (ZMod 2)).obj E).X n)) where
  d i := (((TauCeti.singularChains (ZMod 2)).obj E).d (i + 1) i).hom
  aug := TauCeti.singularAugment (ZMod 2) E
  inv i := TauCeti.singularChainsRepresentation (ZMod 2) E G i τ
  d_comp_d i := by
    ext c
    have h := congrArg (fun φ ↦ φ.hom c)
      (((TauCeti.singularChains (ZMod 2)).obj E).d_comp_d (i + 2) (i + 1) i)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using h
  aug_comp_d := by
    ext c
    exact TauCeti.singularAugment_d E c
  d_comp_inv i := by
    ext c
    have hcomm := congrArg (fun φ ↦ φ.hom c)
      (((TauCeti.singularChains (ZMod 2)).map
        (TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩)).comm (i + 1) i)
    simpa only [LinearMap.comp_apply, TauCeti.singularChainsRepresentation_apply,
      ModuleCat.hom_comp] using hcomm
  inv_comp_inv i := by
    ext c
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← map_mul, hτ, map_one]
    rfl
  aug_comp_inv := by
    ext c
    rw [LinearMap.comp_apply, TauCeti.singularChainsRepresentation_apply]
    exact TauCeti.singularAugment_map
      (TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩) c

/-- Differential of `singularChainsRep_zmodTwoInvolution_toAugComplex` is the singular boundary. -/
@[simp]
theorem singularChainsRep_zmodTwoInvolution_toAugComplex_d
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) (i : ℕ) (c : ((TauCeti.singularChains (ZMod 2)).obj E).X (i + 1)) :
    (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ).d i c =
      ((TauCeti.singularChains (ZMod 2)).obj E).d (i + 1) i c := by
  rfl

/-- Augmentation of `singularChainsRep_zmodTwoInvolution_toAugComplex` is `singularAugment`. -/
@[simp]
theorem singularChainsRep_zmodTwoInvolution_toAugComplex_aug
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) (c : ((TauCeti.singularChains (ZMod 2)).obj E).X 0) :
    (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ).aug c =
      TauCeti.singularAugment (ZMod 2) E c := by
  rfl

/-- Involution of `singularChainsRep_zmodTwoInvolution_toAugComplex` is the `τ`-action. -/
@[simp]
theorem singularChainsRep_zmodTwoInvolution_toAugComplex_inv
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) (i : ℕ) (c : ((TauCeti.singularChains (ZMod 2)).obj E).X i) :
    (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ).inv i c =
      TauCeti.singularChainsRepresentation (ZMod 2) E G i τ c := by
  rfl

/-- The norm operator of `singularChainsRep_zmodTwoInvolution_toAugComplex` agrees with
`repNormOp (ZMod 2)` and with `repResidualOp (ZMod 2)`. -/
theorem singularChainsRep_zmodTwoInvolution_toAugComplex_normOp
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) (i : ℕ) :
    (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ).normOp i =
      repNormOp (ZMod 2) E G τ i ∧
    (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ).normOp i =
      repResidualOp (ZMod 2) E G τ i := by
  refine ⟨rfl, ?_⟩
  exact normOp_eq_id_sub_inv (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ) i

/-- Evaluation of the norm operator of `singularChainsRep_zmodTwoInvolution_toAugComplex` on a
singular simplex chain. -/
theorem singularChainsRep_zmodTwoInvolution_toAugComplex_normOp_simplexChain
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) {n : ℕ} (σ : (TopCat.toSSet.obj E) _⦋n⦌) (a : ZMod 2) :
    (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ).normOp n
        (TauCeti.simplexChain σ a) =
      TauCeti.simplexChain σ a + TauCeti.simplexChain (τ • σ) a := by
  rw [ZModTwoAugComplex.normOp_apply, singularChainsRep_zmodTwoInvolution_toAugComplex_inv,
    TauCeti.singularChainsRepresentation_simplexChain]

/-- Functoriality: an equivariant continuous map `f : E ⟶ F` intertwining involutions `τ` and `σ`
induces a `ZModTwoAugComplexHom`. -/
def singularChainsRepZModTwoInvolutionMapHom
    {E F : TopCat.{0}} {G H : Type 0} [Monoid G] [Monoid H]
    [MulAction G E] [MulAction H F] [ContinuousConstSMul G E] [ContinuousConstSMul H F]
    {τ : G} (hτ : τ * τ = 1) {σ : H} (hσ : σ * σ = 1)
    (f : E ⟶ F) (hf : ∀ x : E, f (τ • x) = σ • f x) :
    ZModTwoAugComplexHom
      (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ)
      (singularChainsRep_zmodTwoInvolution_toAugComplex F H σ hσ) where
  f i := (((TauCeti.singularChains (ZMod 2)).map f).f i).hom
  comm_d i := by
    ext c
    have hcomm := congrArg (fun φ ↦ φ.hom c)
      (((TauCeti.singularChains (ZMod 2)).map f).comm (i + 1) i)
    simpa only [LinearMap.comp_apply, singularChainsRep_zmodTwoInvolution_toAugComplex_d,
      ModuleCat.hom_comp] using hcomm
  comm_aug := by
    ext c
    exact TauCeti.singularAugment_map f c
  comm_inv i := by
    ext c
    have htop :
        f ≫ TopCat.ofHom ⟨(σ • · : F → F), continuous_const_smul σ⟩ =
          TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩ ≫ f :=
      ConcreteCategory.hom_ext _ _ fun x ↦ (hf x).symm
    have hmap := congrArg (fun φ ↦ (((TauCeti.singularChains (ZMod 2)).map φ).f i).hom c) htop
    simpa only [LinearMap.comp_apply, singularChainsRep_zmodTwoInvolution_toAugComplex_inv,
      TauCeti.singularChainsRepresentation_apply, Functor.map_comp, HomologicalComplex.comp_f,
      ModuleCat.hom_comp] using hmap

end SingularToZModTwoAug

/-! ### 4. Equivariant Barycentric Subdivision and Telescopic Prism Homotopy -/

section EquivariantSubdivision

variable (k : Type u) [CommRing k] (E : TopCat.{u}) (G : Type u) [Monoid G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- **Barycentric subdivision on singular chains is `G`-equivariant.**
For every continuous action of `G` on `E`, degree `n`, element `g : G`, and singular `n`-chain
`c`, `S_n (g • c) = g • S_n c`. -/
theorem singularChainsRep_subdiv_equivariant (n : ℕ) (g : G)
    (c : ((TauCeti.singularChains k).obj E).X n) :
    (TauCeti.singularSubdivisionX (ModuleCat.of k k) E n).hom
        (TauCeti.singularChainsRepresentation k E G n g c) =
      TauCeti.singularChainsRepresentation k E G n g
        ((TauCeti.singularSubdivisionX (ModuleCat.of k k) E n).hom c) := by
  have hnat :
      (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom ⟨(g • · : E → E), continuous_const_smul g⟩))
          (ModuleCat.of k k)).f n ≫
          TauCeti.singularSubdivisionX (ModuleCat.of k k) E n =
        TauCeti.singularSubdivisionX (ModuleCat.of k k) E n ≫
          (SSet.chainComplexMap
            (TopCat.toSSet.map (TopCat.ofHom ⟨(g • · : E → E), continuous_const_smul g⟩))
            (ModuleCat.of k k)).f n := by
    simpa only [iteratedSingularSubdivisionX_one] using
      iteratedSingularSubdivisionX_naturality (ModuleCat.of k k) E
        (TopCat.ofHom ⟨(g • · : E → E), continuous_const_smul g⟩) n 1
  have hc := congrArg (fun φ ↦ φ.hom c) hnat
  simp only [TauCeti.singularChainsRepresentation_apply,
    TauCeti.singularChainComplexFunctor_obj_map]
  exact hc

/-- **`m`-fold iterated singular barycentric subdivision is `G`-equivariant.** -/
theorem singularChainsRep_iteratedSubdiv_equivariant (n m : ℕ) (g : G)
    (c : ((TauCeti.singularChains k).obj E).X n) :
    (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom
        (TauCeti.singularChainsRepresentation k E G n g c) =
      TauCeti.singularChainsRepresentation k E G n g
        ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c) := by
  have hnat := iteratedSingularSubdivisionX_naturality (ModuleCat.of k k) E
    (TopCat.ofHom ⟨(g • · : E → E), continuous_const_smul g⟩) n m
  have hc := congrArg (fun φ ↦ φ.hom c) hnat
  simp only [TauCeti.singularChainsRepresentation_apply,
    TauCeti.singularChainComplexFunctor_obj_map]
  exact hc

/-- The telescopic `m`-fold singular prism operator is `G`-equivariant. -/
theorem singularChainsRep_prism_equivariant (n m : ℕ) (g : G)
    (c : ((TauCeti.singularChains k).obj E).X n) :
    (iteratedSingularPrismX (ModuleCat.of k k) E n m).hom
        (TauCeti.singularChainsRepresentation k E G n g c) =
      TauCeti.singularChainsRepresentation k E G (n + 1) g
        ((iteratedSingularPrismX (ModuleCat.of k k) E n m).hom c) := by
  have hnat := iteratedSingularPrismX_naturality (ModuleCat.of k k) E
    (TopCat.ofHom ⟨(g • · : E → E), continuous_const_smul g⟩) n m
  have hc := congrArg (fun φ ↦ φ.hom c) hnat
  simp only [TauCeti.singularChainsRepresentation_apply,
    TauCeti.singularChainComplexFunctor_obj_map]
  exact hc

/-- Retype a morphism of `chainComplex (ModuleCat.of k k)` as a linear map on
`((TauCeti.singularChains k).obj E).X`. -/
private def chainHomLinear {n m : ℕ}
    (φ : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X n ⟶
      ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X m) :
    ((TauCeti.singularChains k).obj E).X n →ₗ[k] ((TauCeti.singularChains k).obj E).X m :=
  φ.hom

/-- Bridge differential evaluation between `TauCeti.singularChains` and `chainComplex`. -/
private theorem singularChains_d_hom_apply (n : ℕ)
    (c : ((TauCeti.singularChains k).obj E).X (n + 1)) :
    (((TauCeti.singularChains k).obj E).d (n + 1) n).hom c =
      (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (n + 1) n).hom c :=
  rfl

/-- Single barycentric subdivision as an equivariant chain endomorphism of
`TauCeti.singularChainsRep k E G`. -/
def singularChainsRepSubdivision :
    TauCeti.singularChainsRep k E G ⟶ TauCeti.singularChainsRep k E G where
  f n := Rep.ofHom
    { toLinearMap := chainHomLinear k E
        (TauCeti.singularSubdivisionX (ModuleCat.of k k) E n)
      isIntertwining' g := LinearMap.ext fun c ↦
        singularChainsRep_subdiv_equivariant k E G n g c }
  comm' i j h := by
    have hij : j + 1 = i := h
    subst hij
    ext c
    rw [TauCeti.singularChainsRep_d]
    let c' : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X (j + 1) := c
    have h1 :
        ((TauCeti.singularSubdivisionX (ModuleCat.of k k) E (j + 1) |> chainHomLinear k E |>
            fun L ↦ (TauCeti.singularChainsRepDifferential k E G j).hom (L c))) =
          (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (j + 1) j).hom
            ((TauCeti.singularSubdivisionX (ModuleCat.of k k) E (j + 1)).hom c') :=
      (TauCeti.singularChainsRepDifferential_hom_apply k E G j _).trans
        (singularChains_d_hom_apply k E j _)
    have h2 :
        (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (j + 1) j).hom
            ((TauCeti.singularSubdivisionX (ModuleCat.of k k) E (j + 1)).hom c') =
          (TauCeti.singularSubdivisionX (ModuleCat.of k k) E j).hom
            ((((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (j + 1) j).hom c') := by
      have hc := congrArg (fun φ ↦ φ.hom c')
        ((TauCeti.singularSubdivisionChainMap (ModuleCat.of k k) E).comm (j + 1) j)
      simpa only [TauCeti.singularSubdivisionChainMap_f, ModuleCat.hom_comp,
        LinearMap.comp_apply] using hc
    have h3 :
        (TauCeti.singularSubdivisionX (ModuleCat.of k k) E j).hom
            ((TauCeti.singularChainsRepDifferential k E G j).hom c) =
          (TauCeti.singularSubdivisionX (ModuleCat.of k k) E j).hom
            ((((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (j + 1) j).hom c') :=
      congrArg (TauCeti.singularSubdivisionX (ModuleCat.of k k) E j).hom
        ((TauCeti.singularChainsRepDifferential_hom_apply k E G j c).trans
          (singularChains_d_hom_apply k E j c))
    exact h1.trans (h2.trans h3.symm)

/-- `m`-fold iterated barycentric subdivision as an equivariant chain endomorphism of
`TauCeti.singularChainsRep k E G`. -/
def singularChainsRepIteratedSubdivision (m : ℕ) :
    TauCeti.singularChainsRep k E G ⟶ TauCeti.singularChainsRep k E G where
  f n := Rep.ofHom
    { toLinearMap := chainHomLinear k E
        (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m)
      isIntertwining' g := LinearMap.ext fun c ↦
        singularChainsRep_iteratedSubdiv_equivariant k E G n m g c }
  comm' i j h := by
    have hij : j + 1 = i := h
    subst hij
    ext c
    rw [TauCeti.singularChainsRep_d]
    let c' : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X (j + 1) := c
    have h1 :
        ((iteratedSingularSubdivisionX (ModuleCat.of k k) E (j + 1) m |> chainHomLinear k E |>
            fun L ↦ (TauCeti.singularChainsRepDifferential k E G j).hom (L c))) =
          (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (j + 1) j).hom
            ((iteratedSingularSubdivisionX (ModuleCat.of k k) E (j + 1) m).hom c') :=
      (TauCeti.singularChainsRepDifferential_hom_apply k E G j _).trans
        (singularChains_d_hom_apply k E j _)
    have h2 :
        (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (j + 1) j).hom
            ((iteratedSingularSubdivisionX (ModuleCat.of k k) E (j + 1) m).hom c') =
          (iteratedSingularSubdivisionX (ModuleCat.of k k) E j m).hom
            ((((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (j + 1) j).hom c') := by
      have hc := congrArg (fun φ ↦ φ.hom c')
        ((iteratedSingularSubdivisionChainMap (ModuleCat.of k k) E m).comm (j + 1) j)
      simpa only [iteratedSingularSubdivisionChainMap_f, ModuleCat.hom_comp,
        LinearMap.comp_apply] using hc
    have h3 :
        (iteratedSingularSubdivisionX (ModuleCat.of k k) E j m).hom
            ((TauCeti.singularChainsRepDifferential k E G j).hom c) =
          (iteratedSingularSubdivisionX (ModuleCat.of k k) E j m).hom
            ((((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (j + 1) j).hom c') :=
      congrArg (iteratedSingularSubdivisionX (ModuleCat.of k k) E j m).hom
        ((TauCeti.singularChainsRepDifferential_hom_apply k E G j c).trans
          (singularChains_d_hom_apply k E j c))
    exact h1.trans (h2.trans h3.symm)

/-- Underlying elementwise action of `singularChainsRepSubdivision`. -/
@[simp]
theorem singularChainsRepSubdivision_f_hom_apply (n : ℕ)
    (c : ((TauCeti.singularChains k).obj E).X n) :
    ((singularChainsRepSubdivision k E G).f n).hom c =
      (TauCeti.singularSubdivisionX (ModuleCat.of k k) E n).hom c := by
  rfl

/-- Underlying elementwise action of `singularChainsRepIteratedSubdivision`. -/
@[simp]
theorem singularChainsRepIteratedSubdivision_f_hom_apply (m n : ℕ)
    (c : ((TauCeti.singularChains k).obj E).X n) :
    ((singularChainsRepIteratedSubdivision k E G m).f n).hom c =
      (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c := by
  rfl

/-- Zero-fold equivariant iterated subdivision is the identity chain map. -/
@[simp]
theorem singularChainsRepIteratedSubdivision_zero :
    singularChainsRepIteratedSubdivision k E G 0 = 𝟙 _ := by
  ext n c
  change (iteratedSingularSubdivisionX (ModuleCat.of k k) E n 0).hom c = c
  rw [iteratedSingularSubdivisionX_zero, ModuleCat.hom_id]
  rfl

/-- One-fold equivariant iterated subdivision is `singularChainsRepSubdivision`. -/
@[simp]
theorem singularChainsRepIteratedSubdivision_one :
    singularChainsRepIteratedSubdivision k E G 1 = singularChainsRepSubdivision k E G := by
  ext n c
  change (iteratedSingularSubdivisionX (ModuleCat.of k k) E n 1).hom c =
    (TauCeti.singularSubdivisionX (ModuleCat.of k k) E n).hom c
  rw [iteratedSingularSubdivisionX_one]

/-- Additivity of iteration counts for `singularChainsRepIteratedSubdivision`. -/
theorem singularChainsRepIteratedSubdivision_add (m r : ℕ) :
    singularChainsRepIteratedSubdivision k E G (m + r) =
      singularChainsRepIteratedSubdivision k E G m ≫
        singularChainsRepIteratedSubdivision k E G r := by
  ext n c
  have h := congrArg (fun φ ↦ φ.hom c)
    (iteratedSingularSubdivisionX_add (ModuleCat.of k k) E n m r)
  rw [ModuleCat.hom_comp] at h
  exact h

/-- The degree-`n` telescopic `m`-fold equivariant prism morphism on `singularChainsRep k E G`. -/
def singularChainsRepIteratedPrismX (n m : ℕ) :
    (TauCeti.singularChainsRep k E G).X n ⟶ (TauCeti.singularChainsRep k E G).X (n + 1) :=
  Rep.ofHom
    { toLinearMap := chainHomLinear k E (iteratedSingularPrismX (ModuleCat.of k k) E n m)
      isIntertwining' g := LinearMap.ext fun c ↦
        singularChainsRep_prism_equivariant k E G n m g c }

/-- Elementwise prism homotopy identity phrased on `((TopCat.toSSet.obj E).chainComplex _)`. -/
private theorem chainComplex_iteratedPrism_apply (n m : ℕ)
    (c : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X (n + 1)) :
    c - (iteratedSingularSubdivisionX (ModuleCat.of k k) E (n + 1) m).hom c =
      (iteratedSingularPrismX (ModuleCat.of k k) E n m).hom
          ((((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (n + 1) n).hom c) +
        ((((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (n + 2) (n + 1)).hom
          ((iteratedSingularPrismX (ModuleCat.of k k) E (n + 1) m).hom c)) := by
  have h := congrArg (fun φ ↦ φ.hom c)
    (iteratedSingularPrismX_boundary_add_boundary_iteratedSingularPrismX (ModuleCat.of k k) E n m)
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply] using h.symm

/-- **Equivariant chain homotopy from the identity to `m`-fold iterated barycentric subdivision**
in `ChainComplex (Rep k G) ℕ`. -/
def singularChainsRepIteratedSubdivisionHomotopy (m : ℕ) :
    Homotopy (𝟙 (TauCeti.singularChainsRep k E G))
      (singularChainsRepIteratedSubdivision k E G m) :=
  Homotopy.equivSubZero.symm <|
    Homotopy.mkChainComplex _ (fun n ↦ singularChainsRepIteratedPrismX k E G n m)
      (by
        ext c
        let c₀ : ((TauCeti.singularChains k).obj E).X 0 := c
        let c₀' : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X 0 := c
        have h0 :
            ((singularChainsRepIteratedSubdivision k E G m).f 0).hom c = c :=
          (singularChainsRepIteratedSubdivision_f_hom_apply k E G m 0 c₀).trans
            (congrArg (fun φ ↦ φ.hom c₀')
              (iteratedSingularSubdivisionX_degree_zero (ModuleCat.of k k) E m))
        have hP : (singularChainsRepIteratedPrismX k E G 0 m).hom c = 0 :=
          congrArg (fun φ ↦ φ.hom c₀')
            (iteratedSingularPrismX_degree_zero (ModuleCat.of k k) E m)
        calc
          ((𝟙 (TauCeti.singularChainsRep k E G) -
              singularChainsRepIteratedSubdivision k E G m).f 0).hom c
              = c - ((singularChainsRepIteratedSubdivision k E G m).f 0).hom c := rfl
          _ = c - c := by rw [h0]
          _ = 0 := sub_self c
          _ = ((TauCeti.singularChainsRep k E G).d 1 0).hom 0 := (map_zero _).symm
          _ = ((TauCeti.singularChainsRep k E G).d 1 0).hom
                ((singularChainsRepIteratedPrismX k E G 0 m).hom c) := by rw [hP]
          _ = (singularChainsRepIteratedPrismX k E G 0 m ≫
                (TauCeti.singularChainsRep k E G).d 1 0).hom c := rfl)
      (fun n ↦ by
        ext c
        let c₁ : ((TauCeti.singularChains k).obj E).X (n + 1) := c
        let c₁' : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X (n + 1) := c
        have hd :
            ((TauCeti.singularChainsRep k E G).d (n + 1) n).hom c =
              (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (n + 1) n).hom c₁' := by
          rw [TauCeti.singularChainsRep_d]
          exact (TauCeti.singularChainsRepDifferential_hom_apply k E G n c₁).trans
            (singularChains_d_hom_apply k E n c₁)
        have hl :
            ((TauCeti.singularChainsRep k E G).d (n + 1) n ≫
                singularChainsRepIteratedPrismX k E G n m).hom c =
              (iteratedSingularPrismX (ModuleCat.of k k) E n m).hom
                ((((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (n + 1) n).hom c₁') :=
          congrArg (iteratedSingularPrismX (ModuleCat.of k k) E n m).hom hd
        let p₁ : ((TauCeti.singularChains k).obj E).X (n + 2) :=
          (iteratedSingularPrismX (ModuleCat.of k k) E (n + 1) m).hom c₁'
        have hr :
            (singularChainsRepIteratedPrismX k E G (n + 1) m ≫
                (TauCeti.singularChainsRep k E G).d (n + 2) (n + 1)).hom c =
              (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (n + 2) (n + 1)).hom
                ((iteratedSingularPrismX (ModuleCat.of k k) E (n + 1) m).hom c₁') := by
          rw [TauCeti.singularChainsRep_d]
          exact (TauCeti.singularChainsRepDifferential_hom_apply k E G (n + 1) p₁).trans
            (singularChains_d_hom_apply k E (n + 1) p₁)
        have hsum :
            ((TauCeti.singularChainsRep k E G).d (n + 1) n ≫
                  singularChainsRepIteratedPrismX k E G n m +
                singularChainsRepIteratedPrismX k E G (n + 1) m ≫
                  (TauCeti.singularChainsRep k E G).d (n + 2) (n + 1)).hom c =
              ((TauCeti.singularChainsRep k E G).d (n + 1) n ≫
                  singularChainsRepIteratedPrismX k E G n m).hom c +
                (singularChainsRepIteratedPrismX k E G (n + 1) m ≫
                  (TauCeti.singularChainsRep k E G).d (n + 2) (n + 1)).hom c :=
          rfl
        have hstep := chainComplex_iteratedPrism_apply k E n m c₁'
        have hsub :
            ((𝟙 (TauCeti.singularChainsRep k E G) -
                singularChainsRepIteratedSubdivision k E G m).f (n + 1)).hom c =
              c₁' - (iteratedSingularSubdivisionX (ModuleCat.of k k) E (n + 1) m).hom c₁' :=
          rfl
        have hrhs_eq :
            ((TauCeti.singularChainsRep k E G).d (n + 1) n ≫
                  singularChainsRepIteratedPrismX k E G n m).hom c +
                (singularChainsRepIteratedPrismX k E G (n + 1) m ≫
                  (TauCeti.singularChainsRep k E G).d (n + 2) (n + 1)).hom c =
              (iteratedSingularPrismX (ModuleCat.of k k) E n m).hom
                  ((((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (n + 1) n).hom c₁') +
                (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).d (n + 2) (n + 1)).hom
                  ((iteratedSingularPrismX (ModuleCat.of k k) E (n + 1) m).hom c₁') := by
          rw [hl, hr]
          rfl
        exact hsub.trans (hstep.trans (hrhs_eq.symm.trans hsum.symm)))

/-- **Equivariant chain homotopy from the identity to single barycentric subdivision**
in `ChainComplex (Rep k G) ℕ`. -/
def singularChainsRepSubdivisionHomotopy :
    Homotopy (𝟙 (TauCeti.singularChainsRep k E G)) (singularChainsRepSubdivision k E G) :=
  (singularChainsRepIteratedSubdivisionHomotopy k E G 1).trans
    (Homotopy.ofEq (singularChainsRepIteratedSubdivision_one k E G))

/-- Iterated barycentric subdivision commutes with the Smith norm operator `repNormOp` (`1 + τ`)
over any commutative ring `k`. -/
theorem repNormOp_comm_iteratedSubdiv (τ : G) (n m : ℕ)
    (c : ((TauCeti.singularChains k).obj E).X n) :
    (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom (repNormOp k E G τ n c) =
      repNormOp k E G τ n ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c) := by
  have h1 :
      (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom
          (c + TauCeti.singularChainsRepresentation k E G n τ c) =
        (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c +
          (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom
            (TauCeti.singularChainsRepresentation k E G n τ c) :=
    (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom.map_add c _
  change (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom
      (c + TauCeti.singularChainsRepresentation k E G n τ c) = _
  rw [h1, singularChainsRep_iteratedSubdiv_equivariant]
  rfl

/-- Iterated barycentric subdivision commutes with the Smith residual operator `repResidualOp`
(`1 - τ`) over any commutative ring `k`. -/
theorem repResidualOp_comm_iteratedSubdiv (τ : G) (n m : ℕ)
    (c : ((TauCeti.singularChains k).obj E).X n) :
    (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom (repResidualOp k E G τ n c) =
      repResidualOp k E G τ n ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c) := by
  have h1 :
      (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom
          (c - TauCeti.singularChainsRepresentation k E G n τ c) =
        (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c -
          (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom
            (TauCeti.singularChainsRepresentation k E G n τ c) :=
    (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom.map_sub c _
  change (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom
      (c - TauCeti.singularChainsRepresentation k E G n τ c) = _
  rw [h1, singularChainsRep_iteratedSubdiv_equivariant]
  rfl

end EquivariantSubdivision

/-! ### 5. Barycentric Subdivision as a `ZModTwoAugComplexHom` -/

section ZModTwoSubdivisionHom

/-- `m`-fold iterated singular barycentric subdivision as an equivariant, augmentation-preserving
chain endomorphism of `singularChainsRep_zmodTwoInvolution_toAugComplex`. -/
def singularChainsRepIteratedSubdivisionAugHom
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) (m : ℕ) :
    ZModTwoAugComplexHom
      (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ)
      (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ) where
  f n := (iteratedSingularSubdivisionX (ModuleCat.of (ZMod 2) (ZMod 2)) E n m).hom
  comm_d i := by
    ext c
    have hcomm := congrArg (fun φ ↦ φ.hom c)
      (iteratedSingularSubdivisionX_comm_d (ModuleCat.of (ZMod 2) (ZMod 2)) E i m)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hcomm
    exact hcomm
  comm_aug := by
    ext c
    change TauCeti.singularAugment (ZMod 2) E
        ((iteratedSingularSubdivisionX (ModuleCat.of (ZMod 2) (ZMod 2)) E 0 m).hom c) =
      TauCeti.singularAugment (ZMod 2) E c
    rw [iteratedSingularSubdivisionX_degree_zero, ModuleCat.hom_id]
    rfl
  comm_inv i := by
    ext c
    exact (singularChainsRep_iteratedSubdiv_equivariant (ZMod 2) E G i m τ c).symm

/-- Single singular barycentric subdivision as an equivariant, augmentation-preserving chain
endomorphism of `singularChainsRep_zmodTwoInvolution_toAugComplex`. -/
def singularChainsRepSubdivisionAugHom
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) :
    ZModTwoAugComplexHom
      (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ)
      (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ) :=
  singularChainsRepIteratedSubdivisionAugHom E G τ hτ 1

/-- Component evaluation of `singularChainsRepIteratedSubdivisionAugHom`. -/
@[simp]
theorem singularChainsRepIteratedSubdivisionAugHom_f
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) (m n : ℕ) :
    (singularChainsRepIteratedSubdivisionAugHom E G τ hτ m).f n =
      (iteratedSingularSubdivisionX (ModuleCat.of (ZMod 2) (ZMod 2)) E n m).hom := by
  rfl

/-- Zero-fold `singularChainsRepIteratedSubdivisionAugHom` is `ZModTwoAugComplexHom.id`. -/
@[simp]
theorem singularChainsRepIteratedSubdivisionAugHom_zero
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) :
    singularChainsRepIteratedSubdivisionAugHom E G τ hτ 0 =
      ZModTwoAugComplexHom.id (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ) := by
  ext n c
  simp only [singularChainsRepIteratedSubdivisionAugHom_f, iteratedSingularSubdivisionX_zero,
    ModuleCat.hom_id, ZModTwoAugComplexHom.id_f]
  rfl

/-- Composition law for `singularChainsRepIteratedSubdivisionAugHom`. -/
theorem singularChainsRepIteratedSubdivisionAugHom_add
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) (m r : ℕ) :
    singularChainsRepIteratedSubdivisionAugHom E G τ hτ (m + r) =
      (singularChainsRepIteratedSubdivisionAugHom E G τ hτ r).comp
        (singularChainsRepIteratedSubdivisionAugHom E G τ hτ m) := by
  ext n c
  simp only [singularChainsRepIteratedSubdivisionAugHom_f, ZModTwoAugComplexHom.comp_f,
    iteratedSingularSubdivisionX_add, ModuleCat.hom_comp]
  rfl

/-- Iterated singular subdivision commutes with `ZModTwoAugComplex.normOp` on
`singularChainsRep_zmodTwoInvolution_toAugComplex`. -/
theorem singularChainsRep_iteratedSubdiv_comm_normOp
    (E : TopCat.{0}) (G : Type 0) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]
    (τ : G) (hτ : τ * τ = 1) (m n : ℕ)
    (c : ((TauCeti.singularChains (ZMod 2)).obj E).X n) :
    (singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ).normOp n
        ((iteratedSingularSubdivisionX (ModuleCat.of (ZMod 2) (ZMod 2)) E n m).hom c) =
      (iteratedSingularSubdivisionX (ModuleCat.of (ZMod 2) (ZMod 2)) E n m).hom
        ((singularChainsRep_zmodTwoInvolution_toAugComplex E G τ hτ).normOp n c) :=
  (singularChainsRepIteratedSubdivisionAugHom E G τ hτ m).comm_normOp_apply n c

end ZModTwoSubdivisionHom

/-! ### 6. Concrete Non-Vacuity Witness on the Cellular Sphere Complex -/

section Witnesses

/-- Concrete non-vacuity witness on `AlgebraicTopology.sphereCellularComplex 1`: the Smith
norm-transfer subcomplex has a nonzero degree-`0` element `(1, 1)` (the norm of `(1, 0)`), its
kernel subcomplex agrees with the norm-transfer subcomplex in degree `0`, and the residual
quotient map preserves augmentation `1` on `(1, 0)`. -/
theorem sphereCellular_normTransfer_witness :
    let K := AlgebraicTopology.sphereCellularComplex 1
    ∃ x : AlgebraicTopology.sphereSubmodule 1 0,
      K.normOp 0 x ≠ 0 ∧
        K.normOp 0 x ∈ LinearMap.range (K.normOp 0) ∧
        (zmodTwoAugComplexNormQuotientComplex K).aug ((normQuotientProjHom K).f 0 x) = 1 ∧
        LinearMap.ker (K.normOp 0) = LinearMap.range (K.normOp 0) := by
  let K := AlgebraicTopology.sphereCellularComplex 1
  refine ⟨⟨(1, 0), by simp [AlgebraicTopology.sphereSubmodule_of_le]⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun y : AlgebraicTopology.sphereSubmodule 1 0 ↦ y.1.1) h
    simp at h1
  · exact ⟨⟨(1, 0), by simp [AlgebraicTopology.sphereSubmodule_of_le]⟩, rfl⟩
  · simp [AlgebraicTopology.sphereCellularComplex_aug_apply]
  · exact AlgebraicTopology.ker_normOp_sphereCellularComplex_of_le (n := 1) (i := 0) (Nat.zero_le 1)

end Witnesses

end AlgebraicTopology.SubdivAugGroupHomInterop
