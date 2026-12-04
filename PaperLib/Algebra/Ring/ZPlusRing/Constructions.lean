module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import PaperLib.Algebra.Ring.ZPlusRing.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.NoncommRing

/-!
# Functorial Constructions, Group Rings, and Benchmark Witnesses for $\mathbb{Z}_+$-Modules

This module develops functorial constructions on finite-rank unital $\mathbb{Z}_+$-rings and
$\mathbb{Z}_+$-modules under standard Lean axioms, together with canonical instances and
noncommutative separation witnesses:

1. **Restriction of scalars along $\mathbb{Z}_+$-ring maps**: restricting a $\mathbb{Z}_+$-module
   along a ring homomorphism `f : R₁ →+* R₂` compatible with a map `ι : I₁ → I₂` of distinguished
   basis indices (`PaperLib.ZPlusModule.compHom`).
2. **Direct sums and block-diagonal recognition**: binary direct sums (`PaperLib.ZPlusModule.prod`),
   finite indexed product and direct-sum $\mathbb{Z}_+$-modules (`PaperLib.ZPlusModule.pi`,
   `PaperLib.ZPlusModule.directSum`), block-diagonal isomorphism with $\prod_k M_k$ and
   $\bigoplus_k M_k$ (`PaperLib.ZPlusModule.isIsomorphic_pi_of_blockDiag`,
   `PaperLib.ZPlusModule.isIsomorphic_directSum_of_blockDiag`), and reducibility of block-diagonal
   $\mathbb{Z}_+$-modules with at least two blocks
   (`PaperLib.ZPlusModule.not_isIrreducible_of_blockDiag`).
3. **Tensor products over $\mathbb{Z}$**: binary tensor products of unital $\mathbb{Z}_+$-rings and
   $\mathbb{Z}_+$-modules (`PaperLib.ZPlusRing.tensorProduct`, `PaperLib.ZPlusModule.tensorProduct`)
   and finite indexed multilinear tensor products (`PaperLib.ZPlusRing.piTensorProduct`,
   `PaperLib.ZPlusModule.piTensorProduct`).
4. **Canonical instances and noncommutative $S_3$ benchmark**: the rank-1 $\mathbb{Z}_+$-ring
   `PaperLib.ZPlusRing.int` and classification of its irreducible $\mathbb{Z}_+$-modules, the
   integral group ring `PaperLib.ZPlusRing.monoidAlgebra G` of a finite group `G`, its irreducible
   regular and trivial $\mathbb{Z}_+$-modules
   (`PaperLib.ZPlusRing.isIrreducible_monoidAlgebra_selfModule`,
   `PaperLib.ZPlusModule.trivialMonoidAlgebra`), and the noncommutative non-domain witness on
   `Equiv.Perm (Fin 3)`.

## Main declarations

* `PaperLib.ZPlusModule.compHom`, `PaperLib.ZPlusModule.compHom_actionMatrix`: restriction of
  scalars of a $\mathbb{Z}_+$-module along a basis-preserving ring homomorphism.
* `PaperLib.ZPlusModule.prod`, `PaperLib.ZPlusModule.pi`, `PaperLib.ZPlusModule.directSum`,
  `PaperLib.ZPlusModule.isIsomorphic_directSum_pi`: binary and finite indexed direct sums of
  $\mathbb{Z}_+$-modules.
* `PaperLib.ZPlusModule.isIsomorphic_pi_of_blockDiag`,
  `PaperLib.ZPlusModule.isIsomorphic_directSum_of_blockDiag`,
  `PaperLib.ZPlusModule.not_isIrreducible_of_blockDiag`: block-diagonal recognition and
  reducibility criteria.
* `PaperLib.ZPlusRing.tensorProduct`, `PaperLib.ZPlusModule.tensorProductModule`,
  `PaperLib.ZPlusModule.tensorProduct`: binary tensor products of $\mathbb{Z}_+$-rings and
  $\mathbb{Z}_+$-modules over $\mathbb{Z}$.
* `PaperLib.ZPlusRing.piTensorProduct`, `PaperLib.ZPlusModule.piTensorProductModule`,
  `PaperLib.ZPlusModule.piTensorProduct`: finite family tensor products over $\mathbb{Z}$ on
  `⨂[ℤ] a, R a` and `⨂[ℤ] a, M a`.
* `PaperLib.ZPlusRing.int`, `PaperLib.ZPlusRing.isIrreducible_int_selfModule`,
  `PaperLib.ZPlusModule.rank_eq_one_of_isIrreducible_int`,
  `PaperLib.ZPlusModule.isIsomorphic_int_selfModule_of_isIrreducible`: rank-1 $\mathbb{Z}_+$-ring
  on `ℤ` and complete classification of its irreducible $\mathbb{Z}_+$-modules.
* `PaperLib.ZPlusRing.monoidAlgebra`, `PaperLib.ZPlusRing.isIrreducible_monoidAlgebra_selfModule`,
  `PaperLib.ZPlusModule.trivialMonoidAlgebraModule`, `PaperLib.ZPlusModule.trivialMonoidAlgebra`:
  integral group ring of a finite group `G` and its regular and trivial $\mathbb{Z}_+$-modules.
* `PaperLib.ZPlusRing.not_comm_monoidAlgebra_perm_fin3`,
  `PaperLib.ZPlusRing.not_isDomain_monoidAlgebra_perm_fin3`,
  `PaperLib.ZPlusModule.isIrreducible_trivialMonoidAlgebra_perm_fin3`,
  `PaperLib.ZPlusRing.isIrreducible_monoidAlgebra_perm_fin3_selfModule`,
  `PaperLib.ZPlusModule.not_isIsomorphic_trivial_selfModule_perm_fin3`: noncommutative non-domain
  $S_3$ benchmark and separation of irreducible $\mathbb{Z}_+$-modules.

## References

* G. Lusztig, *Leading coefficients of character values of Hecke algebras*, Proc. Sympos. Pure Math.
  **47** (1987), 235–262, doi:10.1090/pspum/047.2/933415.
* V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transform. Groups
  **8** (2003), 177–206, doi:10.1007/s00031-003-0515-6.
* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Math. Surveys Monogr.
  **205**, American Mathematical Society, Providence, RI, 2015, doi:10.1090/surv/205,
  ISBN 978-1-4704-3441-0.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  New York, 1999, doi:10.1007/978-1-4612-0525-8.
-/

public section

namespace PaperLib

open scoped TensorProduct DirectSum
open PiTensorProduct

/-! ### Restriction of scalars along basis-preserving ring homomorphisms -/

namespace ZPlusModule

section CompHom

variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
variable {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
variable {ZR₁ : ZPlusRing I₁ R₁} {ZR₂ : ZPlusRing I₂ R₂}
variable {J : Type*} [Fintype J] {M : Type*} [AddCommGroup M] [Module R₂ M]

/-- Restrict a `ℤ₊`-module `ZM` over `ZR₂` along a ring homomorphism `f : R₁ →+* R₂` that sends
distinguished basis elements of `ZR₁` into distinguished basis elements of `ZR₂` via `ι : I₁ → I₂`.
-/
@[expose]
def compHom (ZM : ZPlusModule ZR₂ J M) (f : R₁ →+* R₂) (ι : I₁ → I₂)
    (hf : ∀ i₁ : I₁, f (ZR₁.basis i₁) = ZR₂.basis (ι i₁)) :
    let _ : Module R₁ M := Module.compHom M f
    ZPlusModule ZR₁ J M :=
  let _ : Module R₁ M := Module.compHom M f
  { basis := ZM.basis
    repr_smul_nonneg := fun i₁ j k ↦ by
      change 0 ≤ ZM.basis.repr (f (ZR₁.basis i₁) • ZM.basis j) k
      rw [hf i₁]
      exact ZM.repr_smul_nonneg (ι i₁) j k }

@[simp, grind =]
theorem compHom_basis (ZM : ZPlusModule ZR₂ J M) (f : R₁ →+* R₂) (ι : I₁ → I₂)
    (hf : ∀ i₁ : I₁, f (ZR₁.basis i₁) = ZR₂.basis (ι i₁)) :
    (let _ : Module R₁ M := Module.compHom M f
     (ZM.compHom f ι hf).basis) = ZM.basis :=
  rfl

theorem compHom_rank (ZM : ZPlusModule ZR₂ J M) (f : R₁ →+* R₂) (ι : I₁ → I₂)
    (hf : ∀ i₁ : I₁, f (ZR₁.basis i₁) = ZR₂.basis (ι i₁)) :
    (let _ : Module R₁ M := Module.compHom M f
     (ZM.compHom f ι hf).rank) = ZM.rank :=
  rfl

/-- Action matrices of `ZM.compHom f ι hf` pull back those of `ZM` along `ι`. -/
@[simp, grind =]
theorem compHom_actionMatrix (ZM : ZPlusModule ZR₂ J M) (f : R₁ →+* R₂) (ι : I₁ → I₂)
    (hf : ∀ i₁ : I₁, f (ZR₁.basis i₁) = ZR₂.basis (ι i₁)) (i₁ : I₁) :
    (let _ : Module R₁ M := Module.compHom M f
     (ZM.compHom f ι hf).actionMatrix i₁) = ZM.actionMatrix (ι i₁) := by
  let _ : Module R₁ M := Module.compHom M f
  ext k j
  rw [actionMatrix_apply, actionMatrix_apply]
  change (ZM.basis.repr (f (ZR₁.basis i₁) • ZM.basis j) k).toNat = _
  rw [hf i₁]

end CompHom

/-! ### Binary and finite indexed direct sums, and block-diagonal recognition -/

section DirectSum

variable {I : Type*} [Fintype I] {R : Type*} [Ring R] {ZR : ZPlusRing I R}

/-- Binary direct sum `ZM₁.prod ZM₂` of two `ℤ₊`-modules over `ZR`, indexed by `J₁ ⊕ J₂` on
`M₁ × M₂`. -/
@[expose]
noncomputable def prod {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (ZM₁ : ZPlusModule ZR J₁ M₁) (ZM₂ : ZPlusModule ZR J₂ M₂) :
    ZPlusModule ZR (J₁ ⊕ J₂) (M₁ × M₂) where
  basis := ZM₁.basis.prod ZM₂.basis
  repr_smul_nonneg i j k := by
    cases j with
    | inl j₁ =>
      cases k with
      | inl k₁ => simpa using ZM₁.repr_smul_nonneg i j₁ k₁
      | inr k₂ => simp
    | inr j₂ =>
      cases k with
      | inl k₁ => simp
      | inr k₂ => simpa using ZM₂.repr_smul_nonneg i j₂ k₂

@[simp, grind =]
theorem prod_basis {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (ZM₁ : ZPlusModule ZR J₁ M₁) (ZM₂ : ZPlusModule ZR J₂ M₂) :
    (ZM₁.prod ZM₂).basis = ZM₁.basis.prod ZM₂.basis :=
  rfl

theorem prod_rank {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (ZM₁ : ZPlusModule ZR J₁ M₁) (ZM₂ : ZPlusModule ZR J₂ M₂) :
    (ZM₁.prod ZM₂).rank = ZM₁.rank + ZM₂.rank :=
  Fintype.card_sum

@[simp, grind =]
theorem prod_actionMatrix_inl_inl {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (ZM₁ : ZPlusModule ZR J₁ M₁) (ZM₂ : ZPlusModule ZR J₂ M₂) (i : I) (k₁ j₁ : J₁) :
    (ZM₁.prod ZM₂).actionMatrix i (Sum.inl k₁) (Sum.inl j₁) = ZM₁.actionMatrix i k₁ j₁ := by
  simp [actionMatrix_apply]

@[simp, grind =]
theorem prod_actionMatrix_inr_inr {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (ZM₁ : ZPlusModule ZR J₁ M₁) (ZM₂ : ZPlusModule ZR J₂ M₂) (i : I) (k₂ j₂ : J₂) :
    (ZM₁.prod ZM₂).actionMatrix i (Sum.inr k₂) (Sum.inr j₂) = ZM₂.actionMatrix i k₂ j₂ := by
  simp [actionMatrix_apply]

@[simp, grind =]
theorem prod_actionMatrix_inl_inr {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (ZM₁ : ZPlusModule ZR J₁ M₁) (ZM₂ : ZPlusModule ZR J₂ M₂) (i : I) (k₁ : J₁) (j₂ : J₂) :
    (ZM₁.prod ZM₂).actionMatrix i (Sum.inl k₁) (Sum.inr j₂) = 0 := by
  simp [actionMatrix_apply]

@[simp, grind =]
theorem prod_actionMatrix_inr_inl {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (ZM₁ : ZPlusModule ZR J₁ M₁) (ZM₂ : ZPlusModule ZR J₂ M₂) (i : I) (k₂ : J₂) (j₁ : J₁) :
    (ZM₁.prod ZM₂).actionMatrix i (Sum.inr k₂) (Sum.inl j₁) = 0 := by
  simp [actionMatrix_apply]

/-- Finite indexed product `ℤ₊`-module on `∀ k : K, M k`, indexed by `Σ k : K, J k`. -/
@[expose]
noncomputable def pi {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) :
    ZPlusModule ZR (Σ k : K, J k) (∀ k : K, M k) where
  basis := Pi.basis fun k ↦ (ZM k).basis
  repr_smul_nonneg i kj k'j' := by
    classical
    rcases kj with ⟨k, j⟩
    rcases k'j' with ⟨k', j'⟩
    by_cases hkk : k = k'
    · subst hkk
      simpa [Pi.basis_apply, Pi.basis_repr, Pi.single_eq_same] using
        (ZM k).repr_smul_nonneg i j j'
    · simp [Pi.basis_apply, Pi.basis_repr, Pi.single_eq_of_ne (Ne.symm hkk)]

@[simp, grind =]
theorem pi_basis {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) :
    (ZPlusModule.pi ZM).basis = Pi.basis fun k ↦ (ZM k).basis :=
  rfl

theorem pi_rank {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) :
    (ZPlusModule.pi ZM).rank = ∑ k : K, (ZM k).rank :=
  Fintype.card_sigma

@[simp, grind =]
theorem pi_actionMatrix_same {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) (i : I) (k : K) (j' j : J k) :
    (ZPlusModule.pi ZM).actionMatrix i ⟨k, j'⟩ ⟨k, j⟩ = (ZM k).actionMatrix i j' j := by
  classical
  simp [actionMatrix_apply, Pi.basis_apply, Pi.basis_repr, Pi.single_eq_same]

@[simp, grind =]
theorem pi_actionMatrix_of_ne {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) (i : I) {k' k : K} (hne : k' ≠ k)
    (j' : J k') (j : J k) :
    (ZPlusModule.pi ZM).actionMatrix i ⟨k', j'⟩ ⟨k, j⟩ = 0 := by
  classical
  simp [actionMatrix_apply, Pi.basis_apply, Pi.basis_repr, Pi.single_eq_of_ne hne]

/-- Finite indexed direct-sum `ℤ₊`-module on `⨁ k : K, M k`, indexed by `Σ k : K, J k`. -/
@[expose]
noncomputable def directSum {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) :
    ZPlusModule ZR (Σ k : K, J k) (⨁ k : K, M k) where
  basis :=
    (ZPlusModule.pi ZM).basis.map
      ((DirectSum.linearEquivFunOnFintype R K M).symm.restrictScalars ℤ)
  repr_smul_nonneg i kj k'j' := by
    let eR : (⨁ k : K, M k) ≃ₗ[R] (∀ k : K, M k) := DirectSum.linearEquivFunOnFintype R K M
    let eZ : (⨁ k : K, M k) ≃ₗ[ℤ] (∀ k : K, M k) := eR.restrictScalars ℤ
    change 0 ≤ ((ZPlusModule.pi ZM).basis.map eZ.symm).repr
      (ZR.basis i • (ZPlusModule.pi ZM).basis.map eZ.symm kj) k'j'
    rw [Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply]
    have hsmul : eZ (ZR.basis i • eZ.symm ((ZPlusModule.pi ZM).basis kj)) =
        ZR.basis i • (ZPlusModule.pi ZM).basis kj := by
      change eR (ZR.basis i • eR.symm ((ZPlusModule.pi ZM).basis kj)) = _
      rw [eR.map_smul, eR.apply_symm_apply]
    rw [hsmul]
    exact (ZPlusModule.pi ZM).repr_smul_nonneg i kj k'j'

/-- Canonical `ℤ₊`-module isomorphism between `ZPlusModule.directSum ZM` and `ZPlusModule.pi ZM`. -/
@[expose]
noncomputable def directSumIsoPi {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) :
    ZPlusIso (ZPlusModule.directSum ZM) (ZPlusModule.pi ZM) where
  equiv := DirectSum.linearEquivFunOnFintype R K M
  perm := Equiv.refl (Σ k : K, J k)
  equiv_basis kj := by
    change (DirectSum.linearEquivFunOnFintype R K M)
      ((DirectSum.linearEquivFunOnFintype R K M).symm ((ZPlusModule.pi ZM).basis kj)) =
        (ZPlusModule.pi ZM).basis kj
    exact (DirectSum.linearEquivFunOnFintype R K M).apply_symm_apply _

theorem isIsomorphic_directSum_pi {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) :
    (ZPlusModule.directSum ZM).IsIsomorphic (ZPlusModule.pi ZM) :=
  ⟨directSumIsoPi ZM⟩

@[simp, grind =]
theorem directSum_actionMatrix {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (ZM : ∀ k : K, ZPlusModule ZR (J k) (M k)) (i : I) (kj' kj : Σ k : K, J k) :
    (ZPlusModule.directSum ZM).actionMatrix i kj' kj =
      (ZPlusModule.pi ZM).actionMatrix i kj' kj :=
  (directSumIsoPi ZM).actionMatrix_eq i kj kj'

/-- **Block-Diagonal Recognition Criterion** (`Pi` form): if `ZM : ZPlusModule ZR (K × L) M` has
vanishing off-diagonal blocks (`k' ≠ k → ZM.actionMatrix i (k', l') (k, l) = 0`) and diagonal
blocks matching `(ZM_block k).actionMatrix i l' l`, then `ZM` is isomorphic to
`ZPlusModule.pi ZM_block`. -/
theorem isIsomorphic_pi_of_blockDiag {K L : Type*} [Fintype K] [Fintype L]
    {M : Type*} [AddCommGroup M] [Module R M]
    {M_block : K → Type*} [∀ k, AddCommGroup (M_block k)] [∀ k, Module R (M_block k)]
    (ZM : ZPlusModule ZR (K × L) M)
    (ZM_block : ∀ k : K, ZPlusModule ZR L (M_block k))
    (hoff : ∀ (i : I) {k' k : K} (l' l : L),
      k' ≠ k → ZM.actionMatrix i (k', l') (k, l) = 0)
    (hdiag : ∀ (i : I) (k : K) (l' l : L),
      ZM.actionMatrix i (k, l') (k, l) = (ZM_block k).actionMatrix i l' l) :
    ZM.IsIsomorphic (ZPlusModule.pi ZM_block) := by
  rw [ZM.isIsomorphic_iff_exists_equiv_actionMatrix]
  refine ⟨(Equiv.sigmaEquivProd K L).symm, fun i ⟨k, l⟩ ⟨k', l'⟩ ↦ ?_⟩
  change ZM.actionMatrix i (k', l') (k, l) =
    (ZPlusModule.pi ZM_block).actionMatrix i ⟨k', l'⟩ ⟨k, l⟩
  by_cases hkk : k' = k
  · subst hkk
    rw [hdiag i k' l' l, pi_actionMatrix_same]
  · rw [hoff i l' l hkk, pi_actionMatrix_of_ne ZM_block i hkk l' l]

/-- **Block-Diagonal Recognition Criterion** (`DirectSum` form): under the same hypotheses as
`isIsomorphic_pi_of_blockDiag`, `ZM` is isomorphic to `ZPlusModule.directSum ZM_block`. -/
theorem isIsomorphic_directSum_of_blockDiag {K L : Type*} [Fintype K] [Fintype L]
    {M : Type*} [AddCommGroup M] [Module R M]
    {M_block : K → Type*} [∀ k, AddCommGroup (M_block k)] [∀ k, Module R (M_block k)]
    (ZM : ZPlusModule ZR (K × L) M)
    (ZM_block : ∀ k : K, ZPlusModule ZR L (M_block k))
    (hoff : ∀ (i : I) {k' k : K} (l' l : L),
      k' ≠ k → ZM.actionMatrix i (k', l') (k, l) = 0)
    (hdiag : ∀ (i : I) (k : K) (l' l : L),
      ZM.actionMatrix i (k, l') (k, l) = (ZM_block k).actionMatrix i l' l) :
    ZM.IsIsomorphic (ZPlusModule.directSum ZM_block) :=
  (ZM.isIsomorphic_pi_of_blockDiag ZM_block hoff hdiag).trans
    (isIsomorphic_directSum_pi ZM_block).symm

/-- **Block-Diagonal Reducibility Criterion**: if `ZM : ZPlusModule ZR (K × L) M` has vanishing
off-diagonal blocks, `2 ≤ Fintype.card K`, and `Nonempty L`, then `ZM` is not irreducible. -/
theorem not_isIrreducible_of_blockDiag {K L : Type*} [Fintype K] [Fintype L]
    {M : Type*} [AddCommGroup M] [Module R M]
    (ZM : ZPlusModule ZR (K × L) M)
    (hoff : ∀ (i : I) {k' k : K} (l' l : L),
      k' ≠ k → ZM.actionMatrix i (k', l') (k, l) = 0)
    (hK : 2 ≤ Fintype.card K) (hL : Nonempty L) :
    ¬ ZM.IsIrreducible := by
  classical
  have h1lt : 1 < Fintype.card K := Nat.lt_of_lt_of_le Nat.one_lt_two hK
  have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp h1lt
  obtain ⟨k₀, k₁, hk⟩ := exists_pair_ne K
  obtain ⟨l₀⟩ := hL
  intro hIrr
  let S : Finset (K × L) := ({k₀} : Finset K) ×ˢ (Finset.univ : Finset L)
  have hS : ZM.IsSubmoduleSet S := by
    rw [ZM.isSubmoduleSet_iff_actionMatrix]
    rintro i ⟨k, l⟩ hj ⟨k', l'⟩ hk'
    have hk_eq : k = k₀ := by simpa [S, eq_comm] using hj
    have hk'_ne : k' ≠ k₀ := by simpa [S, eq_comm] using hk'
    exact hoff i l' l (hk_eq ▸ hk'_ne)
  rcases hIrr.2 S hS with hemp | huniv
  · have hmem : (k₀, l₀) ∈ S := by simp [S]
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  · have hmem : (k₁, l₀) ∈ S := by rw [huniv]; exact Finset.mem_univ _
    have hkeq : k₁ = k₀ := by simpa [S, eq_comm] using hmem
    exact hk hkeq.symm

end DirectSum

end ZPlusModule

/-! ### Binary and finite family tensor products over `ℤ` -/

namespace ZPlusRing

section TensorProduct

/-- Helper: `ℤ`-basis on `M₁ ⊗[ℤ] M₂` with respect to `AddCommGroup.toIntModule`. -/
noncomputable def intTensorBasis {J₁ J₂ M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (b₁ : Module.Basis J₁ ℤ M₁) (b₂ : Module.Basis J₂ ℤ M₂) :
    Module.Basis (J₁ × J₂) ℤ (M₁ ⊗[ℤ] M₂) := by
  let raw : @Module.Basis (J₁ × J₂) ℤ (M₁ ⊗[ℤ] M₂) _
      TensorProduct.addCommGroup.toAddCommMonoid TensorProduct.leftModule :=
    b₁.tensorProduct b₂
  exact Module.Basis.ofRepr
    { toFun := raw.repr.toFun
      invFun := raw.repr.invFun
      left_inv := raw.repr.left_inv
      right_inv := raw.repr.right_inv
      map_add' := raw.repr.map_add'
      map_smul' := fun c x ↦ by
        dsimp only [RingHom.id_apply]
        have hc :
            @HSMul.hSMul ℤ (M₁ ⊗[ℤ] M₂) (M₁ ⊗[ℤ] M₂)
                (@instHSMul ℤ (M₁ ⊗[ℤ] M₂) TensorProduct.leftModule.toSMul) c x = c • x := by
          have heq :
              (TensorProduct.leftModule : Module ℤ (M₁ ⊗[ℤ] M₂)) =
                AddCommGroup.toIntModule (M₁ ⊗[ℤ] M₂) :=
            Subsingleton.elim _ _
          exact congr_fun (congr_fun (congr_arg (fun inst : Module ℤ (M₁ ⊗[ℤ] M₂) ↦ inst.smul)
            heq) c) x
        rw [← hc]
        exact raw.repr.map_smul' c x }

@[simp, grind =]
theorem intTensorBasis_apply {J₁ J₂ M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (b₁ : Module.Basis J₁ ℤ M₁) (b₂ : Module.Basis J₂ ℤ M₂) (j₁ : J₁) (j₂ : J₂) :
    intTensorBasis b₁ b₂ (j₁, j₂) = b₁ j₁ ⊗ₜ[ℤ] b₂ j₂ := by
  change (b₁.tensorProduct b₂) (j₁, j₂) = _
  exact Module.Basis.tensorProduct_apply b₁ b₂ j₁ j₂

@[simp, grind =]
theorem intTensorBasis_repr_tmul_apply {J₁ J₂ M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (b₁ : Module.Basis J₁ ℤ M₁) (b₂ : Module.Basis J₂ ℤ M₂)
    (m₁ : M₁) (m₂ : M₂) (k₁ : J₁) (k₂ : J₂) :
    (intTensorBasis b₁ b₂).repr (m₁ ⊗ₜ[ℤ] m₂) (k₁, k₂) =
      b₁.repr m₁ k₁ * b₂.repr m₂ k₂ := by
  change (b₁.tensorProduct b₂).repr (m₁ ⊗ₜ[ℤ] m₂) (k₁, k₂) = _
  rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

/-- Helper: `ℤ`-basis on `⨂[ℤ] a, M a` with respect to `AddCommGroup.toIntModule`. -/
noncomputable def intPiTensorBasis {κ : Type*} [Fintype κ]
    {J : κ → Type*} {M : κ → Type*} [∀ a, AddCommGroup (M a)]
    (b : ∀ a : κ, Module.Basis (J a) ℤ (M a)) :
    Module.Basis (∀ a : κ, J a) ℤ (⨂[ℤ] a, M a) := by
  let raw : @Module.Basis (∀ a : κ, J a) ℤ (⨂[ℤ] a, M a) _
      (PiTensorProduct.instAddCommGroup (R := ℤ) (s := M)).toAddCommMonoid
      PiTensorProduct.instModule :=
    Basis.piTensorProduct b
  exact Module.Basis.ofRepr
    { toFun := raw.repr.toFun
      invFun := raw.repr.invFun
      left_inv := raw.repr.left_inv
      right_inv := raw.repr.right_inv
      map_add' := raw.repr.map_add'
      map_smul' := fun c x ↦ by
        dsimp only [RingHom.id_apply]
        have hc :
            @HSMul.hSMul ℤ (⨂[ℤ] a, M a) (⨂[ℤ] a, M a)
                (@instHSMul ℤ (⨂[ℤ] a, M a) PiTensorProduct.instModule.toSMul) c x = c • x := by
          have heq :
              (PiTensorProduct.instModule : Module ℤ (⨂[ℤ] a, M a)) =
                AddCommGroup.toIntModule (⨂[ℤ] a, M a) :=
            Subsingleton.elim _ _
          exact congr_fun (congr_fun (congr_arg (fun inst : Module ℤ (⨂[ℤ] a, M a) ↦ inst.smul)
            heq) c) x
        rw [← hc]
        exact raw.repr.map_smul' c x }

@[simp, grind =]
theorem intPiTensorBasis_apply {κ : Type*} [Fintype κ]
    {J : κ → Type*} {M : κ → Type*} [∀ a, AddCommGroup (M a)]
    (b : ∀ a : κ, Module.Basis (J a) ℤ (M a)) (p : ∀ a : κ, J a) :
    intPiTensorBasis b p = ⨂ₜ[ℤ] a, b a (p a) := by
  change Basis.piTensorProduct b p = _
  exact Basis.piTensorProduct_apply b p

@[simp, grind =]
theorem intPiTensorBasis_repr_tprod_apply {κ : Type*} [Fintype κ]
    {J : κ → Type*} {M : κ → Type*} [∀ a, AddCommGroup (M a)]
    (b : ∀ a : κ, Module.Basis (J a) ℤ (M a)) (x : ∀ a : κ, M a) (p : ∀ a : κ, J a) :
    (intPiTensorBasis b).repr (tprod ℤ x) p = ∏ a : κ, (b a).repr (x a) (p a) := by
  change (Basis.piTensorProduct b).repr (tprod ℤ x) p = _
  exact Basis.piTensorProduct_repr_tprod_apply b x p

/-- Binary tensor product `ZR₁.tensorProduct ZR₂` of two unital `ℤ₊`-rings over `ℤ`, indexed by
`I₁ × I₂` on `R₁ ⊗[ℤ] R₂`. -/
@[expose]
noncomputable def tensorProduct {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (ZR₁ : ZPlusRing I₁ R₁) (ZR₂ : ZPlusRing I₂ R₂) :
    ZPlusRing (I₁ × I₂) (R₁ ⊗[ℤ] R₂) where
  basis := intTensorBasis ZR₁.basis ZR₂.basis
  oneIdx := (ZR₁.oneIdx, ZR₂.oneIdx)
  basis_oneIdx := by
    rw [intTensorBasis_apply, ZR₁.basis_oneIdx, ZR₂.basis_oneIdx, Algebra.TensorProduct.one_def]
  repr_mul_nonneg i j k := by
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    rcases k with ⟨k₁, k₂⟩
    rw [intTensorBasis_apply, intTensorBasis_apply, Algebra.TensorProduct.tmul_mul_tmul,
      intTensorBasis_repr_tmul_apply]
    exact mul_nonneg (ZR₁.repr_mul_nonneg i₁ j₁ k₁) (ZR₂.repr_mul_nonneg i₂ j₂ k₂)

@[simp, grind =]
theorem tensorProduct_basis {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (ZR₁ : ZPlusRing I₁ R₁) (ZR₂ : ZPlusRing I₂ R₂) :
    (ZR₁.tensorProduct ZR₂).basis = intTensorBasis ZR₁.basis ZR₂.basis :=
  rfl

@[simp, grind =]
theorem tensorProduct_oneIdx {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (ZR₁ : ZPlusRing I₁ R₁) (ZR₂ : ZPlusRing I₂ R₂) :
    (ZR₁.tensorProduct ZR₂).oneIdx = (ZR₁.oneIdx, ZR₂.oneIdx) :=
  rfl

theorem tensorProduct_rank {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (ZR₁ : ZPlusRing I₁ R₁) (ZR₂ : ZPlusRing I₂ R₂) :
    (ZR₁.tensorProduct ZR₂).rank = ZR₁.rank * ZR₂.rank :=
  Fintype.card_prod I₁ I₂

@[simp, grind =]
theorem tensorProduct_structConst {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (ZR₁ : ZPlusRing I₁ R₁) (ZR₂ : ZPlusRing I₂ R₂)
    (i j k : I₁ × I₂) :
    (ZR₁.tensorProduct ZR₂).structConst i j k =
      ZR₁.structConst i.1 j.1 k.1 * ZR₂.structConst i.2 j.2 k.2 := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  rcases k with ⟨k₁, k₂⟩
  apply Int.ofNat_inj.mp
  rw [cast_structConst, Nat.cast_mul, cast_structConst, cast_structConst, tensorProduct_basis,
    intTensorBasis_apply, intTensorBasis_apply, Algebra.TensorProduct.tmul_mul_tmul,
    intTensorBasis_repr_tmul_apply]

/-- Finite family tensor product `ZPlusRing.piTensorProduct ZR` of unital `ℤ₊`-rings over `ℤ`,
indexed by `∀ a : κ, I a` on `⨂[ℤ] a, R a`. -/
@[expose]
noncomputable def piTensorProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {I : κ → Type*} [∀ a, Fintype (I a)]
    {R : κ → Type*} [∀ a, Ring (R a)]
    (ZR : ∀ a : κ, ZPlusRing (I a) (R a)) :
    ZPlusRing (∀ a : κ, I a) (⨂[ℤ] a, R a) where
  basis := intPiTensorBasis fun a ↦ (ZR a).basis
  oneIdx a := (ZR a).oneIdx
  basis_oneIdx := by
    rw [intPiTensorBasis_apply, PiTensorProduct.one_def]
    congr
    ext a
    exact (ZR a).basis_oneIdx
  repr_mul_nonneg p q r := by
    rw [intPiTensorBasis_apply, intPiTensorBasis_apply,
      PiTensorProduct.tprod_mul_tprod, intPiTensorBasis_repr_tprod_apply]
    exact Finset.prod_nonneg fun a _ ↦ (ZR a).repr_mul_nonneg (p a) (q a) (r a)

@[simp, grind =]
theorem piTensorProduct_basis {κ : Type*} [Fintype κ] [DecidableEq κ]
    {I : κ → Type*} [∀ a, Fintype (I a)]
    {R : κ → Type*} [∀ a, Ring (R a)]
    (ZR : ∀ a : κ, ZPlusRing (I a) (R a)) :
    (ZPlusRing.piTensorProduct ZR).basis = intPiTensorBasis fun a ↦ (ZR a).basis :=
  rfl

@[simp, grind =]
theorem piTensorProduct_oneIdx {κ : Type*} [Fintype κ] [DecidableEq κ]
    {I : κ → Type*} [∀ a, Fintype (I a)]
    {R : κ → Type*} [∀ a, Ring (R a)]
    (ZR : ∀ a : κ, ZPlusRing (I a) (R a)) (a : κ) :
    (ZPlusRing.piTensorProduct ZR).oneIdx a = (ZR a).oneIdx :=
  rfl

theorem piTensorProduct_rank {κ : Type*} [Fintype κ] [DecidableEq κ]
    {I : κ → Type*} [∀ a, Fintype (I a)]
    {R : κ → Type*} [∀ a, Ring (R a)]
    (ZR : ∀ a : κ, ZPlusRing (I a) (R a)) :
    (ZPlusRing.piTensorProduct ZR).rank = ∏ a : κ, (ZR a).rank :=
  Fintype.card_pi

@[simp, grind =]
theorem piTensorProduct_structConst {κ : Type*} [Fintype κ] [DecidableEq κ]
    {I : κ → Type*} [∀ a, Fintype (I a)]
    {R : κ → Type*} [∀ a, Ring (R a)]
    (ZR : ∀ a : κ, ZPlusRing (I a) (R a)) (p q r : ∀ a : κ, I a) :
    (ZPlusRing.piTensorProduct ZR).structConst p q r =
      ∏ a : κ, (ZR a).structConst (p a) (q a) (r a) := by
  apply Int.ofNat_inj.mp
  rw [cast_structConst, Nat.cast_prod]
  simp_rw [cast_structConst]
  rw [piTensorProduct_basis, intPiTensorBasis_apply, intPiTensorBasis_apply,
    PiTensorProduct.tprod_mul_tprod, intPiTensorBasis_repr_tprod_apply]
  rfl

end TensorProduct

end ZPlusRing

namespace ZPlusModule

section TensorProduct

/-- External `(R₁ ⊗[ℤ] R₂)`-module structure on `M₁ ⊗[ℤ] M₂` satisfying
`(r₁ ⊗ₜ r₂) • (m₁ ⊗ₜ m₂) = (r₁ • m₁) ⊗ₜ (r₂ • m₂)`. -/
@[expose, instance_reducible]
noncomputable def tensorProductModule (R₁ R₂ M₁ M₂ : Type*) [Ring R₁] [Ring R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] :
    Module (R₁ ⊗[ℤ] R₂) (M₁ ⊗[ℤ] M₂) :=
  Module.compHom (M₁ ⊗[ℤ] M₂)
    (((Module.endTensorEndAlgHom (R := ℤ) (S := ℤ) (A := ℤ) (M := M₁) (N := M₂)).comp
      (Algebra.TensorProduct.map (Algebra.lsmul ℤ ℤ M₁) (Algebra.lsmul ℤ ℤ M₂))).toRingHom)

@[simp, grind =]
theorem tensorProductModule_smul_tmul {R₁ R₂ M₁ M₂ : Type*} [Ring R₁] [Ring R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (r₁ : R₁) (r₂ : R₂) (m₁ : M₁) (m₂ : M₂) :
    (let _ : Module (R₁ ⊗[ℤ] R₂) (M₁ ⊗[ℤ] M₂) := tensorProductModule R₁ R₂ M₁ M₂
     (r₁ ⊗ₜ[ℤ] r₂) • (m₁ ⊗ₜ[ℤ] m₂)) = (r₁ • m₁) ⊗ₜ[ℤ] (r₂ • m₂) := by
  change ((Module.endTensorEndAlgHom (R := ℤ) (S := ℤ) (A := ℤ) (M := M₁) (N := M₂))
    (Algebra.TensorProduct.map (Algebra.lsmul ℤ ℤ M₁) (Algebra.lsmul ℤ ℤ M₂) (r₁ ⊗ₜ[ℤ] r₂)))
      (m₁ ⊗ₜ[ℤ] m₂) = _
  rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  rfl

/-- Binary tensor product `ZM₁.tensorProduct ZM₂` of `ℤ₊`-modules over `ZR₁.tensorProduct ZR₂`,
indexed by `J₁ × J₂` on `M₁ ⊗[ℤ] M₂`. -/
@[expose]
noncomputable def tensorProduct {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {ZR₁ : ZPlusRing I₁ R₁} {ZR₂ : ZPlusRing I₂ R₂}
    {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (ZM₁ : ZPlusModule ZR₁ J₁ M₁) (ZM₂ : ZPlusModule ZR₂ J₂ M₂) :
    let _ : Module (R₁ ⊗[ℤ] R₂) (M₁ ⊗[ℤ] M₂) := tensorProductModule R₁ R₂ M₁ M₂
    ZPlusModule (ZR₁.tensorProduct ZR₂) (J₁ × J₂) (M₁ ⊗[ℤ] M₂) :=
  let _ : Module (R₁ ⊗[ℤ] R₂) (M₁ ⊗[ℤ] M₂) := tensorProductModule R₁ R₂ M₁ M₂
  { basis := ZPlusRing.intTensorBasis ZM₁.basis ZM₂.basis
    repr_smul_nonneg := fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ ↦ by
      rw [ZPlusRing.tensorProduct_basis, ZPlusRing.intTensorBasis_apply,
        ZPlusRing.intTensorBasis_apply, tensorProductModule_smul_tmul,
        ZPlusRing.intTensorBasis_repr_tmul_apply]
      exact mul_nonneg (ZM₁.repr_smul_nonneg i₁ j₁ k₁) (ZM₂.repr_smul_nonneg i₂ j₂ k₂) }

@[simp, grind =]
theorem tensorProduct_actionMatrix {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {ZR₁ : ZPlusRing I₁ R₁} {ZR₂ : ZPlusRing I₂ R₂}
    {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (ZM₁ : ZPlusModule ZR₁ J₁ M₁) (ZM₂ : ZPlusModule ZR₂ J₂ M₂)
    (i : I₁ × I₂) (k j : J₁ × J₂) :
    (let _ : Module (R₁ ⊗[ℤ] R₂) (M₁ ⊗[ℤ] M₂) := tensorProductModule R₁ R₂ M₁ M₂
     (ZM₁.tensorProduct ZM₂).actionMatrix i k j) =
      ZM₁.actionMatrix i.1 k.1 j.1 * ZM₂.actionMatrix i.2 k.2 j.2 := by
  let _ : Module (R₁ ⊗[ℤ] R₂) (M₁ ⊗[ℤ] M₂) := tensorProductModule R₁ R₂ M₁ M₂
  rcases i with ⟨i₁, i₂⟩
  rcases k with ⟨k₁, k₂⟩
  rcases j with ⟨j₁, j₂⟩
  apply Int.ofNat_inj.mp
  rw [cast_actionMatrix_apply, Nat.cast_mul, cast_actionMatrix_apply, cast_actionMatrix_apply]
  change (ZPlusRing.intTensorBasis ZM₁.basis ZM₂.basis).repr
    (((ZPlusRing.intTensorBasis ZR₁.basis ZR₂.basis) (i₁, i₂)) •
      ((ZPlusRing.intTensorBasis ZM₁.basis ZM₂.basis) (j₁, j₂))) (k₁, k₂) = _
  rw [ZPlusRing.intTensorBasis_apply, ZPlusRing.intTensorBasis_apply,
    tensorProductModule_smul_tmul, ZPlusRing.intTensorBasis_repr_tmul_apply]

/-- `ℤ`-bilinear action map `(⨂[ℤ] a, R a) →ₗ[ℤ] (⨂[ℤ] a, M a) →ₗ[ℤ] (⨂[ℤ] a, M a)` sending
`(⨂ₜ a, r a)` and `(⨂ₜ a, m a)` to `⨂ₜ a, (r a • m a)`. -/
@[expose]
noncomputable def piTensorSmulLinear {κ : Type*} (R M : κ → Type*)
    [∀ a, Ring (R a)] [∀ a, AddCommGroup (M a)] [∀ a, Module (R a) (M a)] :
    (⨂[ℤ] a, R a) →ₗ[ℤ] (⨂[ℤ] a, M a) →ₗ[ℤ] (⨂[ℤ] a, M a) :=
  PiTensorProduct.piTensorHomMap₂ <|
    tprod ℤ fun a ↦ (Algebra.lsmul ℤ ℤ (M a) : R a →ₐ[ℤ] Module.End ℤ (M a)).toLinearMap

@[simp, grind =]
theorem piTensorSmulLinear_tprod_tprod {κ : Type*} {R M : κ → Type*}
    [∀ a, Ring (R a)] [∀ a, AddCommGroup (M a)] [∀ a, Module (R a) (M a)]
    (r : ∀ a, R a) (m : ∀ a, M a) :
    piTensorSmulLinear R M (tprod ℤ r) (tprod ℤ m) = tprod ℤ (fun a ↦ r a • m a) := by
  simp [piTensorSmulLinear]

/-- External `(⨂[ℤ] a, R a)`-module structure on `⨂[ℤ] a, M a` satisfying
`(⨂ₜ[ℤ] a, r a) • (⨂ₜ[ℤ] a, m a) = ⨂ₜ[ℤ] a, (r a • m a)`. -/
@[expose, instance_reducible]
noncomputable def piTensorProductModule {κ : Type*} (R M : κ → Type*)
    [∀ a, Ring (R a)] [∀ a, AddCommGroup (M a)] [∀ a, Module (R a) (M a)] :
    Module (⨂[ℤ] a, R a) (⨂[ℤ] a, M a) where
  smul w z := piTensorSmulLinear R M w z
  zero_smul z := by
    change piTensorSmulLinear R M 0 z = 0
    simp
  smul_zero w := by
    change piTensorSmulLinear R M w 0 = 0
    simp
  smul_add w z₁ z₂ := map_add (piTensorSmulLinear R M w) z₁ z₂
  add_smul w₁ w₂ z := by
    change piTensorSmulLinear R M (w₁ + w₂) z =
      piTensorSmulLinear R M w₁ z + piTensorSmulLinear R M w₂ z
    simp
  one_smul z := by
    change piTensorSmulLinear R M (tprod ℤ 1) z = z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c m =>
      rw [map_smul, piTensorSmulLinear_tprod_tprod]
      simp
    | add x y hx hy =>
      rw [map_add, hx, hy]
  mul_smul w₁ w₂ z := by
    change piTensorSmulLinear R M (w₁ * w₂) z =
      piTensorSmulLinear R M w₁ (piTensorSmulLinear R M w₂ z)
    induction w₁ using PiTensorProduct.induction_on with
    | smul_tprod c₁ r₁ =>
      induction w₂ using PiTensorProduct.induction_on with
      | smul_tprod c₂ r₂ =>
        induction z using PiTensorProduct.induction_on with
        | smul_tprod c₃ m =>
          rw [PiTensorProduct.smul_tprod_mul_smul_tprod]
          simp only [map_smul, LinearMap.smul_apply, piTensorSmulLinear_tprod_tprod,
            Pi.mul_apply, mul_smul]
          rw [smul_comm c₁ c₂]
        | add x y hx hy =>
          simp only [map_add, hx, hy]
      | add u v hu hv =>
        simp only [mul_add, map_add, LinearMap.add_apply, hu, hv]
    | add u v hu hv =>
      simp only [add_mul, map_add, LinearMap.add_apply, hu, hv]

@[simp, grind =]
theorem piTensorProductModule_smul_tprod {κ : Type*} {R M : κ → Type*}
    [∀ a, Ring (R a)] [∀ a, AddCommGroup (M a)] [∀ a, Module (R a) (M a)]
    (r : ∀ a, R a) (m : ∀ a, M a) :
    (let _ : Module (⨂[ℤ] a, R a) (⨂[ℤ] a, M a) := piTensorProductModule R M
     tprod ℤ r • tprod ℤ m) = tprod ℤ (fun a ↦ r a • m a) := by
  change piTensorSmulLinear R M (tprod ℤ r) (tprod ℤ m) = _
  exact piTensorSmulLinear_tprod_tprod r m

/-- Finite family tensor product `ZPlusModule.piTensorProduct ZM` over
`ZPlusRing.piTensorProduct ZR`, indexed by `∀ a : κ, J a` on `⨂[ℤ] a, M a`. -/
@[expose]
noncomputable def piTensorProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {I : κ → Type*} [∀ a, Fintype (I a)] {R : κ → Type*} [∀ a, Ring (R a)]
    {ZR : ∀ a : κ, ZPlusRing (I a) (R a)}
    {J : κ → Type*} [∀ a, Fintype (J a)]
    {M : κ → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (R a) (M a)]
    (ZM : ∀ a : κ, ZPlusModule (ZR a) (J a) (M a)) :
    let _ : Module (⨂[ℤ] a, R a) (⨂[ℤ] a, M a) := piTensorProductModule R M
    ZPlusModule (ZPlusRing.piTensorProduct ZR) (∀ a : κ, J a) (⨂[ℤ] a, M a) :=
  let _ : Module (⨂[ℤ] a, R a) (⨂[ℤ] a, M a) := piTensorProductModule R M
  { basis := ZPlusRing.intPiTensorBasis fun a ↦ (ZM a).basis
    repr_smul_nonneg := fun p u v ↦ by
      rw [ZPlusRing.piTensorProduct_basis, ZPlusRing.intPiTensorBasis_apply,
        ZPlusRing.intPiTensorBasis_apply, piTensorProductModule_smul_tprod,
        ZPlusRing.intPiTensorBasis_repr_tprod_apply]
      exact Finset.prod_nonneg fun a _ ↦ (ZM a).repr_smul_nonneg (p a) (u a) (v a) }

@[simp, grind =]
theorem piTensorProduct_actionMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {I : κ → Type*} [∀ a, Fintype (I a)] {R : κ → Type*} [∀ a, Ring (R a)]
    {ZR : ∀ a : κ, ZPlusRing (I a) (R a)}
    {J : κ → Type*} [∀ a, Fintype (J a)]
    {M : κ → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (R a) (M a)]
    (ZM : ∀ a : κ, ZPlusModule (ZR a) (J a) (M a))
    (p : ∀ a : κ, I a) (v u : ∀ a : κ, J a) :
    (let _ : Module (⨂[ℤ] a, R a) (⨂[ℤ] a, M a) := piTensorProductModule R M
     (ZPlusModule.piTensorProduct ZM).actionMatrix p v u) =
      ∏ a : κ, (ZM a).actionMatrix (p a) (v a) (u a) := by
  let _ : Module (⨂[ℤ] a, R a) (⨂[ℤ] a, M a) := piTensorProductModule R M
  apply Int.ofNat_inj.mp
  rw [cast_actionMatrix_apply, Nat.cast_prod]
  simp_rw [cast_actionMatrix_apply]
  change (ZPlusRing.intPiTensorBasis fun a ↦ (ZM a).basis).repr
    (((ZPlusRing.intPiTensorBasis fun a ↦ (ZR a).basis) p) •
      ((ZPlusRing.intPiTensorBasis fun a ↦ (ZM a).basis) u)) v = _
  rw [ZPlusRing.intPiTensorBasis_apply, ZPlusRing.intPiTensorBasis_apply,
    piTensorProductModule_smul_tprod, ZPlusRing.intPiTensorBasis_repr_tprod_apply]

end TensorProduct

end ZPlusModule

/-! ### Canonical instances: `ℤ`, finite group rings `ℤ[G]`, and the `S₃` benchmark -/

namespace ZPlusRing

/-- The canonical rank-1 unital `ℤ₊`-ring structure on `ℤ` indexed by `Unit` with basis `() ↦ 1`.
-/
@[expose]
noncomputable def int : ZPlusRing Unit ℤ :=
  ZPlusRing.ofNatStructConst
    (Module.Basis.singleton Unit ℤ)
    ()
    (Module.Basis.singleton_apply Unit ℤ ())
    (fun _ _ _ ↦ 1)
    (fun _ _ ↦ by simp [Module.Basis.singleton_apply])

theorem int_rank : ZPlusRing.int.rank = 1 :=
  rfl

@[simp, grind =]
theorem int_oneIdx : ZPlusRing.int.oneIdx = () :=
  rfl

@[simp, grind =]
theorem int_basis_apply (u : Unit) : ZPlusRing.int.basis u = 1 :=
  Module.Basis.singleton_apply Unit ℤ u

@[simp, grind =]
theorem int_structConst (u v w : Unit) : ZPlusRing.int.structConst u v w = 1 := by
  simp [ZPlusRing.int]

/-- The regular `ℤ₊`-module of `ZPlusRing.int` is irreducible. -/
theorem isIrreducible_int_selfModule : ZPlusRing.int.selfModule.IsIrreducible :=
  ZPlusRing.int.selfModule.isIrreducible_of_rank_eq_one rfl

end ZPlusRing

namespace ZPlusModule

/-- Every irreducible `ℤ₊`-module over `ZPlusRing.int` has rank `1`. -/
theorem rank_eq_one_of_isIrreducible_int {J : Type*} [Fintype J]
    {M : Type*} [AddCommGroup M] (ZM : ZPlusModule ZPlusRing.int J M) (hIrr : ZM.IsIrreducible) :
    ZM.rank = 1 := by
  classical
  have hle : ZM.rank ≤ ZPlusRing.int.rank := by
    refine ZM.rank_le_of_isIrreducible hIrr fun u j k₁ k₂ hk₁ hk₂ ↦ ?_
    have hu : u = ZPlusRing.int.oneIdx := Subsingleton.elim u _
    rw [hu, ZM.actionMatrix_oneIdx, Matrix.one_apply] at hk₁ hk₂
    have h₁ : k₁ = j := by by_contra h; exact hk₁ (by simp [h])
    have h₂ : k₂ = j := by by_contra h; exact hk₂ (by simp [h])
    exact h₁.trans h₂.symm
  obtain ⟨j₀⟩ := hIrr.1
  have hpos : 1 ≤ ZM.rank := @Fintype.card_pos J _ ⟨j₀⟩
  exact le_antisymm hle hpos

/-- Every irreducible `ℤ₊`-module over `ZPlusRing.int` is isomorphic to `ZPlusRing.int.selfModule`.
-/
theorem isIsomorphic_int_selfModule_of_isIrreducible {J : Type*} [Fintype J]
    {M : Type*} [AddCommGroup M] (ZM : ZPlusModule ZPlusRing.int J M) (hIrr : ZM.IsIrreducible) :
    ZM.IsIsomorphic ZPlusRing.int.selfModule := by
  classical
  have hcard1 : Fintype.card J = 1 := ZM.rank_eq_one_of_isIrreducible_int hIrr
  have hcard : Fintype.card J = Fintype.card Unit := by simpa using hcard1
  obtain ⟨σ⟩ := Fintype.card_eq.mp hcard
  rw [ZM.isIsomorphic_iff_exists_equiv_actionMatrix]
  refine ⟨σ, fun u j k ↦ ?_⟩
  have hsub : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
  have hkj : k = j := hsub.elim k j
  have hu : u = ZPlusRing.int.oneIdx := Subsingleton.elim u _
  subst hkj
  rw [hu, ZM.actionMatrix_oneIdx, Matrix.one_apply_eq,
    ZPlusRing.selfModule_actionMatrix_apply, ZPlusRing.int_structConst]

end ZPlusModule

namespace ZPlusRing

/-- Unital `ℤ₊`-ring structure on the integral group ring `MonoidAlgebra ℤ G` of a finite group `G`,
with distinguished basis `g ↦ MonoidAlgebra.single g 1` and unit index `1 : G`. -/
@[expose]
noncomputable def monoidAlgebra (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    ZPlusRing G (MonoidAlgebra ℤ G) where
  basis := MonoidAlgebra.basis G ℤ
  oneIdx := 1
  basis_oneIdx := by
    rw [MonoidAlgebra.basis_apply]
    rfl
  repr_mul_nonneg g h k := by
    change 0 ≤ (MonoidAlgebra.single g (1 : ℤ) * MonoidAlgebra.single h (1 : ℤ)).coeff k
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> decide

@[simp, grind =]
theorem monoidAlgebra_basis_apply (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g : G) :
    (ZPlusRing.monoidAlgebra G).basis g = MonoidAlgebra.single g 1 :=
  rfl

@[simp, grind =]
theorem monoidAlgebra_oneIdx (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (ZPlusRing.monoidAlgebra G).oneIdx = 1 :=
  rfl

theorem monoidAlgebra_rank (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (ZPlusRing.monoidAlgebra G).rank = Fintype.card G :=
  rfl

@[simp, grind =]
theorem monoidAlgebra_structConst (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (g h k : G) :
    (ZPlusRing.monoidAlgebra G).structConst g h k = if g * h = k then 1 else 0 := by
  apply Int.ofNat_inj.mp
  rw [cast_structConst]
  change (MonoidAlgebra.single g (1 : ℤ) * MonoidAlgebra.single h (1 : ℤ)).coeff k = _
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> rfl

/-- The regular `ℤ₊`-module `(ZPlusRing.monoidAlgebra G).selfModule` of a finite group `G` is
irreducible. -/
theorem isIrreducible_monoidAlgebra_selfModule (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (ZPlusRing.monoidAlgebra G).selfModule.IsIrreducible := by
  refine ⟨⟨1⟩, fun S hS ↦ ?_⟩
  by_cases hemp : S = ∅
  · exact Or.inl hemp
  · right
    obtain ⟨h, hh⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    rw [(ZPlusRing.monoidAlgebra G).selfModule.isSubmoduleSet_iff_actionMatrix] at hS
    ext k
    simp only [Finset.mem_univ, iff_true]
    by_contra hk
    have hzero := hS (k * h⁻¹) h hh k hk
    simp only [selfModule_actionMatrix_apply, monoidAlgebra_structConst, inv_mul_cancel_right,
      ↓reduceIte] at hzero
    exact one_ne_zero hzero

end ZPlusRing

namespace ZPlusModule

/-- Augmentation ring homomorphism `MonoidAlgebra ℤ G →+* ℤ` sending every group element `g : G`
to `1 : ℤ`. -/
@[expose]
noncomputable def augmentationRingHom (G : Type*) [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift (R := ℤ) (A := ℤ) (M := G) (1 : G →* ℤ)).toRingHom

@[simp, grind =]
theorem augmentationRingHom_single (G : Type*) [Group G] (g : G) (n : ℤ) :
    augmentationRingHom G (MonoidAlgebra.single g n) = n := by
  simp [augmentationRingHom]

/-- Trivial `MonoidAlgebra ℤ G`-module structure on `ℤ` via `augmentationRingHom G`. -/
@[expose, instance_reducible]
noncomputable def trivialMonoidAlgebraModule (G : Type*) [Group G] :
    Module (MonoidAlgebra ℤ G) ℤ :=
  Module.compHom ℤ (augmentationRingHom G)

/-- Trivial rank-1 `ℤ₊`-module over `ZPlusRing.monoidAlgebra G` on `ℤ`, where every `g : G` acts as
`1`. -/
@[expose]
noncomputable def trivialMonoidAlgebra (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    let _ : Module (MonoidAlgebra ℤ G) ℤ := trivialMonoidAlgebraModule G
    ZPlusModule (ZPlusRing.monoidAlgebra G) Unit ℤ :=
  ZPlusRing.int.selfModule.compHom (augmentationRingHom G) (fun _ ↦ ()) fun g ↦ by
    simp [ZPlusRing.monoidAlgebra_basis_apply]

theorem trivialMonoidAlgebra_rank (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (let _ : Module (MonoidAlgebra ℤ G) ℤ := trivialMonoidAlgebraModule G
     (trivialMonoidAlgebra G).rank) = 1 :=
  rfl

@[simp, grind =]
theorem trivialMonoidAlgebra_actionMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (g : G) (u v : Unit) :
    (let _ : Module (MonoidAlgebra ℤ G) ℤ := trivialMonoidAlgebraModule G
     (trivialMonoidAlgebra G).actionMatrix g u v) = 1 := by
  unfold trivialMonoidAlgebra trivialMonoidAlgebraModule
  have hmat :=
    compHom_actionMatrix (ZR₁ := ZPlusRing.monoidAlgebra G) (ZR₂ := ZPlusRing.int)
      ZPlusRing.int.selfModule (augmentationRingHom G) (fun _ : G ↦ ())
      (fun g₀ ↦ by simp [ZPlusRing.monoidAlgebra_basis_apply]) g
  have hentry := congr_fun (congr_fun hmat u) v
  rw [ZPlusRing.selfModule_actionMatrix_apply, ZPlusRing.int_structConst] at hentry
  exact hentry

/-- The trivial `ℤ₊`-module over `ZPlusRing.monoidAlgebra G` is irreducible. -/
theorem isIrreducible_trivialMonoidAlgebra (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    let _ : Module (MonoidAlgebra ℤ G) ℤ := trivialMonoidAlgebraModule G
    (trivialMonoidAlgebra G).IsIrreducible :=
  let _ : Module (MonoidAlgebra ℤ G) ℤ := trivialMonoidAlgebraModule G
  (trivialMonoidAlgebra G).isIrreducible_of_rank_eq_one rfl

/-- Whenever `Nontrivial G`, the trivial `ℤ₊`-module and regular `ℤ₊`-module over
`ZPlusRing.monoidAlgebra G` are not isomorphic. -/
theorem not_isIsomorphic_trivial_selfModule (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    [Nontrivial G] :
    let _ : Module (MonoidAlgebra ℤ G) ℤ := trivialMonoidAlgebraModule G
    ¬ (trivialMonoidAlgebra G).IsIsomorphic (ZPlusRing.monoidAlgebra G).selfModule := by
  let _ : Module (MonoidAlgebra ℤ G) ℤ := trivialMonoidAlgebraModule G
  change ¬ (trivialMonoidAlgebra G).IsIsomorphic (ZPlusRing.monoidAlgebra G).selfModule
  intro hIso
  have hrank := hIso.rank_eq
  rw [trivialMonoidAlgebra_rank, ZPlusRing.selfModule_rank, ZPlusRing.monoidAlgebra_rank] at hrank
  have hgt : 1 < Fintype.card G := Fintype.one_lt_card
  omega

end ZPlusModule

/-! ### Noncommutative, non-domain benchmark witness on `G = Equiv.Perm (Fin 3)` -/

namespace ZPlusRing

/-- `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` is noncommutative. -/
theorem not_comm_monoidAlgebra_perm_fin3 :
    ∃ x y : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)), x * y ≠ y * x := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨MonoidAlgebra.single τ 1, MonoidAlgebra.single σ 1, ?_⟩
  intro hcomm
  have hcoeff := congr_arg (fun f : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) ↦ f.coeff (τ * σ)) hcomm
  have hne : σ * τ ≠ τ * σ := by decide
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, hne] at hcoeff

/-- `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` has non-trivial zero divisors and is not an integral
domain. -/
theorem not_isDomain_monoidAlgebra_perm_fin3 :
    ¬ IsDomain (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) := by
  intro hDom
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hτ_ne : (1 : Equiv.Perm (Fin 3)) ≠ τ := by decide
  have hτ_sq : τ * τ = 1 := Equiv.swap_mul_self 0 1
  let a : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) := 1 - MonoidAlgebra.single τ 1
  let b : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) := 1 + MonoidAlgebra.single τ 1
  have ha : a ≠ 0 := by
    intro h0
    have hcoeff : a.coeff τ = 0 := by rw [h0]; rfl
    have haτ : a.coeff τ = -1 := by
      change (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℤ)).coeff τ -
        (MonoidAlgebra.single τ (1 : ℤ)).coeff τ = -1
      simp [MonoidAlgebra.coeff_single, hτ_ne]
    omega
  have hb : b ≠ 0 := by
    intro h0
    have hcoeff : b.coeff τ = 0 := by rw [h0]; rfl
    have hbτ : b.coeff τ = 1 := by
      change (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℤ)).coeff τ +
        (MonoidAlgebra.single τ (1 : ℤ)).coeff τ = 1
      simp [MonoidAlgebra.coeff_single, hτ_ne]
    omega
  have hab : a * b = 0 := by
    calc
      a * b = (1 - MonoidAlgebra.single τ 1) * (1 + MonoidAlgebra.single τ 1) := rfl
      _ = 1 - MonoidAlgebra.single τ 1 * MonoidAlgebra.single τ 1 := by noncomm_ring
      _ = 1 - MonoidAlgebra.single (τ * τ) (1 * 1) := by rw [MonoidAlgebra.single_mul_single]
      _ = 1 - 1 := by rw [hτ_sq, mul_one]; rfl
      _ = 0 := sub_self 1
  exact (mul_eq_zero.mp hab).elim ha hb

/-- The regular `ℤ₊`-module of `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` is irreducible (of rank 6). -/
theorem isIrreducible_monoidAlgebra_perm_fin3_selfModule :
    (ZPlusRing.monoidAlgebra (Equiv.Perm (Fin 3))).selfModule.IsIrreducible :=
  ZPlusRing.isIrreducible_monoidAlgebra_selfModule (Equiv.Perm (Fin 3))

end ZPlusRing

namespace ZPlusModule

/-- The trivial `ℤ₊`-module over `ZPlusRing.monoidAlgebra (Equiv.Perm (Fin 3))` is irreducible
(of rank 1). -/
theorem isIrreducible_trivialMonoidAlgebra_perm_fin3 :
    let _ : Module (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) ℤ :=
      trivialMonoidAlgebraModule (Equiv.Perm (Fin 3))
    (trivialMonoidAlgebra (Equiv.Perm (Fin 3))).IsIrreducible :=
  isIrreducible_trivialMonoidAlgebra (Equiv.Perm (Fin 3))

/-- Over `ZPlusRing.monoidAlgebra (Equiv.Perm (Fin 3))`, the irreducible trivial and regular
`ℤ₊`-modules are not isomorphic. -/
theorem not_isIsomorphic_trivial_selfModule_perm_fin3 :
    let _ : Module (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) ℤ :=
      trivialMonoidAlgebraModule (Equiv.Perm (Fin 3))
    ¬ (trivialMonoidAlgebra (Equiv.Perm (Fin 3))).IsIsomorphic
        (ZPlusRing.monoidAlgebra (Equiv.Perm (Fin 3))).selfModule := by
  have : Nontrivial (Equiv.Perm (Fin 3)) := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  exact not_isIsomorphic_trivial_selfModule (Equiv.Perm (Fin 3))

end ZPlusModule

end PaperLib
