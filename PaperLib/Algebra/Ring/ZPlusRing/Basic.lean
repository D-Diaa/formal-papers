module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset

/-!
# Unital $\mathbb{Z}_+$-Rings, $\mathbb{Z}_+$-Modules, Submodules, and Isomorphisms

This module develops the foundational algebra and matrix representation theory of finite-rank
unital $\mathbb{Z}_+$-rings and their $\mathbb{Z}_+$-modules under standard Lean axioms,
following Lusztig (1987), Ostrik (2003), and Etingof–Gelaki–Nikshych–Ostrik (*Tensor Categories*,
2015, §§3.1 and 3.4).

## Main declarations

* `PaperLib.ZPlusRing`: finite-rank unital $\mathbb{Z}_+$-ring structure on an associative unital
  ring `R` indexed by `I`, bundling a distinguished $\mathbb{Z}$-basis `basis : Module.Basis I ℤ R`,
  unit index `oneIdx : I` with `basis oneIdx = 1`, and non-negativity of multiplication coordinates.
* `PaperLib.ZPlusRing.rank`, `PaperLib.ZPlusRing.structConst`,
  `PaperLib.ZPlusRing.basis_mul_eq_sum`, `PaperLib.ZPlusRing.structConst_oneIdx_left`,
  `PaperLib.ZPlusRing.structConst_oneIdx_right`, `PaperLib.ZPlusRing.structConst_assoc`,
  `PaperLib.ZPlusRing.ofNatStructConst`, `PaperLib.ZPlusRing.reindex`: rank,
  $\mathbb{N}$-valued multiplication constants, unit and associativity laws, constructor from
  explicit $\mathbb{N}$-valued constants, and basis reindexing.
* `PaperLib.ZPlusModule`: finite-rank $\mathbb{Z}_+$-module structure on a left `R`-module `M`
  indexed by `J` over `ZR : PaperLib.ZPlusRing I R`, bundling a distinguished $\mathbb{Z}$-basis
  `basis : Module.Basis J ℤ M` with non-negative action coordinates.
* `PaperLib.ZPlusModule.rank`, `PaperLib.ZPlusModule.actionMatrix`,
  `PaperLib.ZPlusModule.cast_actionMatrix_eq_toMatrix`, `PaperLib.ZPlusModule.smul_basis_eq_sum`,
  `PaperLib.ZPlusModule.actionMatrix_oneIdx`, `PaperLib.ZPlusModule.actionMatrix_mul`,
  `PaperLib.ZPlusModule.actionMatrix_pow`, `PaperLib.ZPlusModule.ofNatAction`,
  `PaperLib.ZPlusRing.selfModule`, `PaperLib.ZPlusModule.reindex`: rank, $\mathbb{N}$-valued action
  matrices (with row `k`, column `j` matching `LinearMap.toMatrix`), semiring representation
  identities, scalar power law, explicit constructor, regular $\mathbb{Z}_+$-module, and basis
  reindexing.
* `PaperLib.ZPlusModule.IsSubmoduleSet`, `PaperLib.ZPlusModule.isSubmoduleSet_iff_exists_submodule`,
  `PaperLib.ZPlusModule.isSubmoduleSet_iff_actionMatrix`, `PaperLib.ZPlusModule.genSubmoduleSet`,
  `PaperLib.ZPlusModule.card_genSubmoduleSet_singleton_le`, `PaperLib.ZPlusModule.IsIrreducible`,
  `PaperLib.ZPlusModule.genSubmoduleSet_singleton_eq_univ`: $\mathbb{Z}_+$-submodule index sets,
  the exact off-support matrix vanishing criterion, generated $\mathbb{Z}_+$-submodules,
  column-sparsity rank bounds, and irreducibility.
* `PaperLib.ZPlusIso`, `PaperLib.ZPlusIso.ofLinearMap`, `PaperLib.ZPlusIso.refl`,
  `PaperLib.ZPlusIso.symm`, `PaperLib.ZPlusIso.trans`, `PaperLib.ZPlusModule.IsIsomorphic`,
  `PaperLib.ZPlusModule.isIsomorphic_iff_exists_equiv_actionMatrix`,
  `PaperLib.ZPlusModule.isIsomorphic_iff_exists_permMatrix`,
  `PaperLib.ZPlusModule.permMatrixHom_mul_inv`: $\mathbb{Z}_+$-module isomorphisms, automatic
  invertibility of basis-permuting `R`-linear maps, invariance of rank and irreducibility, and the
  equivalence of $\mathbb{Z}_+$-module isomorphism with simultaneous permutation conjugation of
  action matrices.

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

/-! ### Unital `ℤ₊`-rings and structure constants -/

/-- A finite-rank unital `ℤ₊`-ring structure on an associative unital ring `R` indexed by a finite
type `I`: a distinguished `ℤ`-basis of `R` containing `1` as a basis element, such that all
products of basis elements expand with non-negative integer coordinates. -/
@[ext]
structure ZPlusRing (I : Type*) [Fintype I] (R : Type*) [Ring R] where
  /-- Distinguished `ℤ`-basis of `R`. -/
  basis : Module.Basis I ℤ R
  /-- Distinguished index of the multiplicative identity `1 : R`. -/
  oneIdx : I
  /-- The distinguished unit index maps to `1 : R`. -/
  basis_oneIdx : basis oneIdx = 1
  /-- Coordinates of products of basis elements are non-negative integers. -/
  repr_mul_nonneg : ∀ i j k : I, 0 ≤ basis.repr (basis i * basis j) k

namespace ZPlusRing

section Basic

variable {I I' : Type*} [Fintype I] [Fintype I'] {R : Type*} [Ring R]

attribute [simp, grind =] basis_oneIdx

/-- Every unital `ℤ₊`-ring has a nonempty basis index type, witnessed by `oneIdx`. -/
lemma nonempty_index (ZR : ZPlusRing I R) : Nonempty I :=
  ⟨ZR.oneIdx⟩

/-- The rank of a finite-rank unital `ℤ₊`-ring, defined as the cardinality of its basis index set.
-/
@[expose]
def rank (_ZR : ZPlusRing I R) : ℕ :=
  Fintype.card I

/-- Unfolding lemma for `ZPlusRing.rank`. -/
theorem rank_def (ZR : ZPlusRing I R) : ZR.rank = Fintype.card I :=
  rfl

/-- `ZPlusRing.rank` evaluates to `Fintype.card I`. -/
@[simp, grind =]
theorem rank_eq_card (ZR : ZPlusRing I R) : ZR.rank = Fintype.card I :=
  rfl

/-- Every unital `ℤ₊`-ring has positive rank. -/
theorem rank_pos (ZR : ZPlusRing I R) : 0 < ZR.rank :=
  @Fintype.card_pos I _ ZR.nonempty_index

/-- Non-negative integer structure constants `c_{i,j}^k ∈ ℕ` of a `ℤ₊`-ring, satisfying
`ZR.basis i * ZR.basis j = ∑ k, (ZR.structConst i j k : ℤ) • ZR.basis k`. -/
@[expose]
noncomputable def structConst (ZR : ZPlusRing I R) (i j k : I) : ℕ :=
  (ZR.basis.repr (ZR.basis i * ZR.basis j) k).toNat

/-- Unfolding lemma for `ZPlusRing.structConst`. -/
theorem structConst_def (ZR : ZPlusRing I R) (i j k : I) :
    ZR.structConst i j k = (ZR.basis.repr (ZR.basis i * ZR.basis j) k).toNat :=
  rfl

/-- Casting `ZR.structConst i j k` back to `ℤ` recovers the `k`-th basis coordinate of
`ZR.basis i * ZR.basis j`. -/
@[simp, grind =]
theorem cast_structConst (ZR : ZPlusRing I R) (i j k : I) :
    (ZR.structConst i j k : ℤ) = ZR.basis.repr (ZR.basis i * ZR.basis j) k :=
  Int.toNat_of_nonneg (ZR.repr_mul_nonneg i j k)

/-- Multiplication of distinguished basis elements expands in `ZR.basis` with coefficients
`ZR.structConst i j k`. -/
theorem basis_mul_eq_sum (ZR : ZPlusRing I R) (i j : I) :
    ZR.basis i * ZR.basis j = ∑ k : I, (ZR.structConst i j k : ℤ) • ZR.basis k := by
  simpa only [cast_structConst] using (ZR.basis.sum_repr (ZR.basis i * ZR.basis j)).symm

/-- Natural-number scalar form of the basis multiplication expansion. -/
theorem basis_mul_eq_sum_nsmul (ZR : ZPlusRing I R) (i j : I) :
    ZR.basis i * ZR.basis j = ∑ k : I, ZR.structConst i j k • ZR.basis k := by
  simpa only [natCast_zsmul] using ZR.basis_mul_eq_sum i j

/-- Left unit law for structure constants: `c_{oneIdx, j}^k = δ_{j, k}`. -/
@[simp, grind =]
theorem structConst_oneIdx_left [DecidableEq I] (ZR : ZPlusRing I R) (j k : I) :
    ZR.structConst ZR.oneIdx j k = if j = k then 1 else 0 := by
  apply Int.ofNat_inj.mp
  rw [cast_structConst, ZR.basis_oneIdx, one_mul, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> rfl

/-- Right unit law for structure constants: `c_{j, oneIdx}^k = δ_{j, k}`. -/
@[simp, grind =]
theorem structConst_oneIdx_right [DecidableEq I] (ZR : ZPlusRing I R) (j k : I) :
    ZR.structConst j ZR.oneIdx k = if j = k then 1 else 0 := by
  apply Int.ofNat_inj.mp
  rw [cast_structConst, ZR.basis_oneIdx, mul_one, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> rfl

/-- Associativity identity in `ℕ` for the structure constants of a `ℤ₊`-ring. -/
theorem structConst_assoc (ZR : ZPlusRing I R) (i j l m : I) :
    ∑ k : I, ZR.structConst i j k * ZR.structConst k l m =
      ∑ k : I, ZR.structConst i k m * ZR.structConst j l k := by
  apply Int.ofNat_inj.mp
  push_cast
  have h1 :
      ZR.basis.repr ((ZR.basis i * ZR.basis j) * ZR.basis l) m =
        ∑ k : I, (ZR.structConst i j k : ℤ) * (ZR.structConst k l m : ℤ) := by
    rw [ZR.basis_mul_eq_sum i j, Finset.sum_mul, map_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_assoc, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← ZR.cast_structConst k l m]
  have h2 :
      ZR.basis.repr (ZR.basis i * (ZR.basis j * ZR.basis l)) m =
        ∑ k : I, (ZR.structConst i k m : ℤ) * (ZR.structConst j l k : ℤ) := by
    rw [ZR.basis_mul_eq_sum j l, Finset.mul_sum, map_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← ZR.cast_structConst i k m, mul_comm]
  rw [← h1, ← h2, mul_assoc]

/-- Construct a `ZPlusRing` from a `ℤ`-basis `b`, a unit index `oneIdx`, and explicit `ℕ`-valued
structure constants `c` satisfying `b i * b j = ∑ k, (c i j k : ℤ) • b k`. -/
@[expose]
def ofNatStructConst (b : Module.Basis I ℤ R) (oneIdx : I) (hone : b oneIdx = 1)
    (c : I → I → I → ℕ)
    (hmul : ∀ i j : I, b i * b j = ∑ k : I, (c i j k : ℤ) • b k) : ZPlusRing I R where
  basis := b
  oneIdx := oneIdx
  basis_oneIdx := hone
  repr_mul_nonneg i j k := by
    classical
    rw [hmul i j, map_sum, Finset.sum_apply']
    simp only [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Int.natCast_nonneg (c i j k)

@[simp, grind =]
theorem ofNatStructConst_basis (b : Module.Basis I ℤ R) (oneIdx : I) (hone : b oneIdx = 1)
    (c : I → I → I → ℕ) (hmul : ∀ i j : I, b i * b j = ∑ k : I, (c i j k : ℤ) • b k) :
    (ofNatStructConst b oneIdx hone c hmul).basis = b :=
  rfl

@[simp, grind =]
theorem ofNatStructConst_oneIdx (b : Module.Basis I ℤ R) (oneIdx : I) (hone : b oneIdx = 1)
    (c : I → I → I → ℕ) (hmul : ∀ i j : I, b i * b j = ∑ k : I, (c i j k : ℤ) • b k) :
    (ofNatStructConst b oneIdx hone c hmul).oneIdx = oneIdx :=
  rfl

/-- Structure constants of `ZPlusRing.ofNatStructConst` recover `c`. -/
@[simp, grind =]
theorem structConst_ofNatStructConst (b : Module.Basis I ℤ R) (oneIdx : I) (hone : b oneIdx = 1)
    (c : I → I → I → ℕ) (hmul : ∀ i j : I, b i * b j = ∑ k : I, (c i j k : ℤ) • b k)
    (i j k : I) :
    (ofNatStructConst b oneIdx hone c hmul).structConst i j k = c i j k := by
  classical
  apply Int.ofNat_inj.mp
  rw [cast_structConst, ofNatStructConst_basis, hmul i j, map_sum, Finset.sum_apply']
  simp only [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Reindex the basis of a `ZPlusRing` along an equivalence `e : I ≃ I'`. -/
@[expose]
noncomputable def reindex (ZR : ZPlusRing I R) (e : I ≃ I') : ZPlusRing I' R where
  basis := ZR.basis.reindex e
  oneIdx := e ZR.oneIdx
  basis_oneIdx := by simp
  repr_mul_nonneg i' j' k' := by
    simpa [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply] using
      ZR.repr_mul_nonneg (e.symm i') (e.symm j') (e.symm k')

@[simp, grind =]
theorem reindex_basis (ZR : ZPlusRing I R) (e : I ≃ I') :
    (ZR.reindex e).basis = ZR.basis.reindex e :=
  rfl

@[simp, grind =]
theorem reindex_oneIdx (ZR : ZPlusRing I R) (e : I ≃ I') :
    (ZR.reindex e).oneIdx = e ZR.oneIdx :=
  rfl

theorem rank_reindex (ZR : ZPlusRing I R) (e : I ≃ I') :
    (ZR.reindex e).rank = ZR.rank :=
  Fintype.card_congr e.symm

@[simp, grind =]
theorem structConst_reindex (ZR : ZPlusRing I R) (e : I ≃ I') (i' j' k' : I') :
    (ZR.reindex e).structConst i' j' k' =
      ZR.structConst (e.symm i') (e.symm j') (e.symm k') := by
  simp [structConst, Module.Basis.reindex_apply]

end Basic

end ZPlusRing

/-! ### `ℤ₊`-modules and action matrices -/

/-- A finite-rank `ℤ₊`-module structure on a left `R`-module `M` indexed by `J` over a unital
`ℤ₊`-ring `ZR : ZPlusRing I R`: a distinguished `ℤ`-basis of `M` on which every basis element of
`ZR` acts with non-negative integer coordinates. -/
@[ext]
structure ZPlusModule {I : Type*} [Fintype I] {R : Type*} [Ring R] (ZR : ZPlusRing I R)
    (J : Type*) [Fintype J] (M : Type*) [AddCommGroup M] [Module R M] where
  /-- Distinguished `ℤ`-basis of `M`. -/
  basis : Module.Basis J ℤ M
  /-- Coordinates of `R`-basis actions on `M`-basis elements are non-negative integers. -/
  repr_smul_nonneg : ∀ (i : I) (j k : J), 0 ≤ basis.repr (ZR.basis i • basis j) k

namespace ZPlusModule

section ActionMatrix

variable {I : Type*} [Fintype I] {R : Type*} [Ring R] {ZR : ZPlusRing I R}
variable {J J' : Type*} [Fintype J] [Fintype J']
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The rank of a `ℤ₊`-module, defined as the cardinality of its basis index set. -/
@[expose]
def rank (_ZM : ZPlusModule ZR J M) : ℕ :=
  Fintype.card J

/-- Unfolding lemma for `ZPlusModule.rank`. -/
theorem rank_def (ZM : ZPlusModule ZR J M) : ZM.rank = Fintype.card J :=
  rfl

/-- `ZPlusModule.rank` evaluates to `Fintype.card J`. -/
@[simp, grind =]
theorem rank_eq_card (ZM : ZPlusModule ZR J M) : ZM.rank = Fintype.card J :=
  rfl

/-- The `ℕ`-valued action matrix `A_i ∈ Matrix J J ℕ` of `ZR.basis i` on `ZM`, with row `k` and
column `j` recording the `k`-th coordinate of `ZR.basis i • ZM.basis j` (matching
`LinearMap.toMatrix`). -/
@[expose]
noncomputable def actionMatrix (ZM : ZPlusModule ZR J M) (i : I) : Matrix J J ℕ :=
  fun k j ↦ (ZM.basis.repr (ZR.basis i • ZM.basis j) k).toNat

/-- Unfolding lemma for `ZPlusModule.actionMatrix`. -/
theorem actionMatrix_def (ZM : ZPlusModule ZR J M) (i : I) :
    ZM.actionMatrix i = fun k j ↦ (ZM.basis.repr (ZR.basis i • ZM.basis j) k).toNat :=
  rfl

/-- Entrywise formula for `ZPlusModule.actionMatrix`. -/
@[grind =]
theorem actionMatrix_apply (ZM : ZPlusModule ZR J M) (i : I) (k j : J) :
    ZM.actionMatrix i k j = (ZM.basis.repr (ZR.basis i • ZM.basis j) k).toNat :=
  rfl

/-- Casting `(ZM.actionMatrix i k j)` to `ℤ` recovers the `k`-th coordinate of
`ZR.basis i • ZM.basis j`. -/
@[simp, grind =]
theorem cast_actionMatrix_apply (ZM : ZPlusModule ZR J M) (i : I) (k j : J) :
    (ZM.actionMatrix i k j : ℤ) = ZM.basis.repr (ZR.basis i • ZM.basis j) k :=
  Int.toNat_of_nonneg (ZM.repr_smul_nonneg i j k)

/-- Over `ℤ`, `ZM.actionMatrix i` coincides with `LinearMap.toMatrix` of the `ℤ`-linear action of
`ZR.basis i` on `M` with respect to `ZM.basis`. -/
theorem cast_actionMatrix_eq_toMatrix [DecidableEq J] (ZM : ZPlusModule ZR J M) (i : I) :
    (ZM.actionMatrix i).map (Nat.cast : ℕ → ℤ) =
      LinearMap.toMatrix ZM.basis ZM.basis (DistribSMul.toLinearMap ℤ M (ZR.basis i)) := by
  ext k j
  rw [Matrix.map_apply, cast_actionMatrix_apply, LinearMap.toMatrix_apply,
    DistribSMul.toLinearMap_apply]

/-- Expansion of `ZR.basis i • ZM.basis j` in `ZM.basis` with `ℤ`-cast action matrix entries. -/
theorem smul_basis_eq_sum (ZM : ZPlusModule ZR J M) (i : I) (j : J) :
    ZR.basis i • ZM.basis j = ∑ k : J, (ZM.actionMatrix i k j : ℤ) • ZM.basis k := by
  simpa only [cast_actionMatrix_apply] using (ZM.basis.sum_repr (ZR.basis i • ZM.basis j)).symm

/-- Natural-number scalar form of the `R`-basis action on `ZM.basis`. -/
theorem smul_basis_eq_sum_nsmul (ZM : ZPlusModule ZR J M) (i : I) (j : J) :
    ZR.basis i • ZM.basis j = ∑ k : J, ZM.actionMatrix i k j • ZM.basis k := by
  simpa only [natCast_zsmul] using ZM.smul_basis_eq_sum i j

/-- Helper: injectivity of casting matrices from `Matrix J J ℕ` to `Matrix J J ℤ`. -/
private lemma map_natCast_injective {K : Type*} :
    Function.Injective (fun A : Matrix K K ℕ ↦ A.map (Nat.cast : ℕ → ℤ)) := by
  intro A B h
  ext k j
  exact Int.ofNat_inj.mp (by simpa [Matrix.map_apply] using congr_fun (congr_fun h k) j)

/-- Ring homomorphism sending `r : R` to the `ℤ`-matrix of `r • ·` in `ZM.basis`. -/
private noncomputable def toIntMatrixRingHom [DecidableEq J] (ZM : ZPlusModule ZR J M) :
    R →+* Matrix J J ℤ :=
  (LinearMap.toMatrixAlgEquiv ZM.basis).toRingHom.comp (Module.toModuleEnd ℤ M)

private lemma toIntMatrixRingHom_basis [DecidableEq J] (ZM : ZPlusModule ZR J M) (i : I) :
    ZM.toIntMatrixRingHom (ZR.basis i) = (ZM.actionMatrix i).map (Nat.cast : ℕ → ℤ) := by
  ext k j
  change LinearMap.toMatrixAlgEquiv ZM.basis (Module.toModuleEnd ℤ M (ZR.basis i)) k j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply,
    Matrix.map_apply, cast_actionMatrix_apply]

/-- The distinguished unit basis element `ZR.basis ZR.oneIdx = 1` acts as the identity matrix `1`.
-/
@[simp, grind =]
theorem actionMatrix_oneIdx [DecidableEq J] (ZM : ZPlusModule ZR J M) :
    ZM.actionMatrix ZR.oneIdx = 1 := by
  apply map_natCast_injective
  change (ZM.actionMatrix ZR.oneIdx).map (Nat.cast : ℕ → ℤ) = (1 : Matrix J J ℕ).map Nat.cast
  rw [← ZM.toIntMatrixRingHom_basis, ZR.basis_oneIdx, map_one]
  ext k j
  simp [Matrix.one_apply]

/-- Multiplicativity of action matrices in `Matrix J J ℕ`:
`ZM.actionMatrix i * ZM.actionMatrix i' = ∑ k, ZR.structConst i i' k • ZM.actionMatrix k`. -/
theorem actionMatrix_mul (ZM : ZPlusModule ZR J M) (i i' : I) :
    ZM.actionMatrix i * ZM.actionMatrix i' =
      ∑ k : I, ZR.structConst i i' k • ZM.actionMatrix k := by
  classical
  apply map_natCast_injective
  let castHom : Matrix J J ℕ →+* Matrix J J ℤ := RingHom.mapMatrix (Nat.castRingHom ℤ)
  have hcoe : ∀ A : Matrix J J ℕ, A.map (Nat.cast : ℕ → ℤ) = castHom A := fun _ ↦ rfl
  change (ZM.actionMatrix i * ZM.actionMatrix i').map (Nat.cast : ℕ → ℤ) =
    (∑ k : I, ZR.structConst i i' k • ZM.actionMatrix k).map (Nat.cast : ℕ → ℤ)
  rw [hcoe, hcoe, map_mul, map_sum]
  have hcast : ∀ i₀ : I, castHom (ZM.actionMatrix i₀) = ZM.toIntMatrixRingHom (ZR.basis i₀) := by
    intro i₀
    rw [← hcoe, ZM.toIntMatrixRingHom_basis]
  rw [hcast i, hcast i', ← map_mul, ZR.basis_mul_eq_sum_nsmul, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_nsmul, map_nsmul, hcast k]

/-- If `(ZR.basis i) ^ N = d • 1` in `R` for `N, d : ℕ`, then `(ZM.actionMatrix i) ^ N = d • 1` in
`Matrix J J ℕ`. -/
theorem actionMatrix_pow [DecidableEq J] (ZM : ZPlusModule ZR J M) (i : I) (N d : ℕ)
    (hpow : ZR.basis i ^ N = d • (1 : R)) :
    ZM.actionMatrix i ^ N = d • (1 : Matrix J J ℕ) := by
  apply map_natCast_injective
  let castHom : Matrix J J ℕ →+* Matrix J J ℤ := RingHom.mapMatrix (Nat.castRingHom ℤ)
  have hcoe : ∀ A : Matrix J J ℕ, A.map (Nat.cast : ℕ → ℤ) = castHom A := fun _ ↦ rfl
  change (ZM.actionMatrix i ^ N).map (Nat.cast : ℕ → ℤ) =
    (d • (1 : Matrix J J ℕ)).map (Nat.cast : ℕ → ℤ)
  rw [hcoe, hcoe, map_pow, map_nsmul, map_one]
  have hi : castHom (ZM.actionMatrix i) = ZM.toIntMatrixRingHom (ZR.basis i) := by
    rw [← hcoe, ZM.toIntMatrixRingHom_basis]
  rw [hi, ← map_pow, hpow, map_nsmul, map_one]

/-- Construct a `ZPlusModule` from a `ℤ`-basis `mb` of `M` and explicit `ℕ`-valued action matrices
`a : I → J → J → ℕ` satisfying `ZR.basis i • mb j = ∑ k, (a i k j : ℤ) • mb k`. -/
@[expose]
def ofNatAction (mb : Module.Basis J ℤ M) (a : I → J → J → ℕ)
    (hsmul : ∀ (i : I) (j : J), ZR.basis i • mb j = ∑ k : J, (a i k j : ℤ) • mb k) :
    ZPlusModule ZR J M where
  basis := mb
  repr_smul_nonneg i j k := by
    classical
    rw [hsmul i j, map_sum, Finset.sum_apply']
    simp only [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Int.natCast_nonneg (a i k j)

@[simp, grind =]
theorem ofNatAction_basis (mb : Module.Basis J ℤ M) (a : I → J → J → ℕ)
    (hsmul : ∀ (i : I) (j : J), ZR.basis i • mb j = ∑ k : J, (a i k j : ℤ) • mb k) :
    (ofNatAction mb a hsmul).basis = mb :=
  rfl

/-- Action matrices of `ZPlusModule.ofNatAction` recover `a`. -/
@[simp, grind =]
theorem actionMatrix_ofNatAction (mb : Module.Basis J ℤ M) (a : I → J → J → ℕ)
    (hsmul : ∀ (i : I) (j : J), ZR.basis i • mb j = ∑ k : J, (a i k j : ℤ) • mb k)
    (i : I) (k j : J) :
    (ofNatAction mb a hsmul).actionMatrix i k j = a i k j := by
  classical
  apply Int.ofNat_inj.mp
  rw [cast_actionMatrix_apply, ofNatAction_basis, hsmul i j, map_sum, Finset.sum_apply']
  simp only [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Reindex the basis of a `ZPlusModule` along an equivalence `e : J ≃ J'`. -/
@[expose]
noncomputable def reindex (ZM : ZPlusModule ZR J M) (e : J ≃ J') : ZPlusModule ZR J' M where
  basis := ZM.basis.reindex e
  repr_smul_nonneg i j' k' := by
    simpa [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply] using
      ZM.repr_smul_nonneg i (e.symm j') (e.symm k')

@[simp, grind =]
theorem reindex_basis (ZM : ZPlusModule ZR J M) (e : J ≃ J') :
    (ZM.reindex e).basis = ZM.basis.reindex e :=
  rfl

theorem rank_reindex (ZM : ZPlusModule ZR J M) (e : J ≃ J') :
    (ZM.reindex e).rank = ZM.rank :=
  Fintype.card_congr e.symm

@[simp, grind =]
theorem actionMatrix_reindex (ZM : ZPlusModule ZR J M) (e : J ≃ J') (i : I) (k' j' : J') :
    (ZM.reindex e).actionMatrix i k' j' = ZM.actionMatrix i (e.symm k') (e.symm j') := by
  simp [actionMatrix, Module.Basis.reindex_apply]

end ActionMatrix

end ZPlusModule

namespace ZPlusRing

/-- The regular `ℤ₊`-module of a unital `ℤ₊`-ring `R` over itself, with distinguished basis
`ZR.basis`. -/
@[expose]
def selfModule {I : Type*} [Fintype I] {R : Type*} [Ring R] (ZR : ZPlusRing I R) :
    ZPlusModule ZR I R where
  basis := ZR.basis
  repr_smul_nonneg i j k := ZR.repr_mul_nonneg i j k

@[simp, grind =]
theorem selfModule_basis {I : Type*} [Fintype I] {R : Type*} [Ring R] (ZR : ZPlusRing I R) :
    ZR.selfModule.basis = ZR.basis :=
  rfl

@[simp, grind =]
theorem selfModule_rank {I : Type*} [Fintype I] {R : Type*} [Ring R] (ZR : ZPlusRing I R) :
    ZR.selfModule.rank = ZR.rank :=
  rfl

/-- Action matrix entries of `ZR.selfModule` coincide with `ZR.structConst`. -/
@[simp, grind =]
theorem selfModule_actionMatrix_apply {I : Type*} [Fintype I] {R : Type*} [Ring R]
    (ZR : ZPlusRing I R) (i k j : I) :
    ZR.selfModule.actionMatrix i k j = ZR.structConst i j k :=
  rfl

end ZPlusRing

/-! ### `ℤ₊`-submodules, generated submodules, and irreducibility -/

namespace ZPlusModule

section Submodules

variable {I : Type*} [Fintype I] {R : Type*} [Ring R] {ZR : ZPlusRing I R}
variable {J : Type*} [Fintype J] {M : Type*} [AddCommGroup M] [Module R M]

/-- The `ℤ`-submodule of `M` spanned by `{ZM.basis j | j ∈ S}`. -/
noncomputable def spanSubmodule (ZM : ZPlusModule ZR J M) (S : Finset J) : Submodule ℤ M :=
  Submodule.span ℤ (ZM.basis '' (S : Set J))

/-- Unfolding lemma for `ZPlusModule.spanSubmodule`. -/
theorem spanSubmodule_def (ZM : ZPlusModule ZR J M) (S : Finset J) :
    ZM.spanSubmodule S = Submodule.span ℤ (ZM.basis '' (S : Set J)) := by
  rfl

/-- Membership in `ZM.spanSubmodule S` is equivalent to vanishing of `ZM.basis` coordinates outside
`S`. -/
theorem mem_spanSubmodule_iff (ZM : ZPlusModule ZR J M) (S : Finset J) (x : M) :
    x ∈ ZM.spanSubmodule S ↔ ∀ k ∉ S, ZM.basis.repr x k = 0 := by
  classical
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩ k hk
      rw [Finset.mem_coe] at hj
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hjk)]
    · intro k _
      simp
    · intro y z _ _ hy hz k hk
      simp [hy k hk, hz k hk]
    · intro c y _ hy k hk
      simp [hy k hk]
  · intro hx
    rw [← ZM.basis.sum_repr x]
    have hsplit :
        ∑ j : J, ZM.basis.repr x j • ZM.basis j =
          ∑ j ∈ S, ZM.basis.repr x j • ZM.basis j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
      rw [hx j hj, zero_smul]
    rw [hsplit]
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, hj, rfl⟩

/-- A subset `S : Finset J` of basis indices defines a `ℤ₊`-submodule of `ZM` if the `ℤ`-span of
`{ZM.basis j | j ∈ S}` is closed under left scalar multiplication by all elements of `R`. -/
@[expose]
def IsSubmoduleSet (ZM : ZPlusModule ZR J M) (S : Finset J) : Prop :=
  ∀ (r : R), ∀ x ∈ Submodule.span ℤ (ZM.basis '' (S : Set J)),
    r • x ∈ Submodule.span ℤ (ZM.basis '' (S : Set J))

/-- Unfolding lemma for `ZPlusModule.IsSubmoduleSet`. -/
theorem isSubmoduleSet_def (ZM : ZPlusModule ZR J M) (S : Finset J) :
    ZM.IsSubmoduleSet S =
      ∀ (r : R), ∀ x ∈ Submodule.span ℤ (ZM.basis '' (S : Set J)),
        r • x ∈ Submodule.span ℤ (ZM.basis '' (S : Set J)) :=
  rfl

/-- Characterization of `IsSubmoduleSet` via `spanSubmodule`. -/
@[grind =]
theorem isSubmoduleSet_iff (ZM : ZPlusModule ZR J M) (S : Finset J) :
    ZM.IsSubmoduleSet S ↔ ∀ (r : R), ∀ x ∈ ZM.spanSubmodule S, r • x ∈ ZM.spanSubmodule S :=
  Iff.rfl

/-- `S` is a `ℤ₊`-submodule index set if and only if `Submodule.span ℤ (ZM.basis '' S)` is the
restriction to `ℤ` of an `R`-submodule of `M`. -/
theorem isSubmoduleSet_iff_exists_submodule (ZM : ZPlusModule ZR J M) (S : Finset J) :
    ZM.IsSubmoduleSet S ↔
      ∃ N : Submodule R M, N.restrictScalars ℤ = Submodule.span ℤ (ZM.basis '' (S : Set J)) := by
  constructor
  · intro hS
    refine ⟨{
      carrier := Submodule.span ℤ (ZM.basis '' (S : Set J))
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun r x hx ↦ hS r x hx }, rfl⟩
  · rintro ⟨N, hN⟩ r x hx
    rw [← hN] at hx ⊢
    exact N.smul_mem r hx

/-- Upgrade a `ℤ₊`-submodule index set `S` to its bundled `R`-submodule of `M`. -/
noncomputable def toSubmodule (ZM : ZPlusModule ZR J M) (S : Finset J)
    (hS : ZM.IsSubmoduleSet S) : Submodule R M where
  carrier := ZM.spanSubmodule S
  add_mem' := (ZM.spanSubmodule S).add_mem
  zero_mem' := (ZM.spanSubmodule S).zero_mem
  smul_mem' r _ hx := hS r _ hx

@[simp, grind =]
theorem mem_toSubmodule_iff (ZM : ZPlusModule ZR J M) (S : Finset J)
    (hS : ZM.IsSubmoduleSet S) (x : M) :
    x ∈ ZM.toSubmodule S hS ↔ x ∈ ZM.spanSubmodule S :=
  Iff.rfl

/-- Exact matrix criterion for `ℤ₊`-submodules: `S : Finset J` is a `ℤ₊`-submodule index set if
and only if all off-support action matrix entries `ZM.actionMatrix i k j` (`j ∈ S`, `k ∉ S`)
vanish. -/
theorem isSubmoduleSet_iff_actionMatrix (ZM : ZPlusModule ZR J M) (S : Finset J) :
    ZM.IsSubmoduleSet S ↔ ∀ (i : I), ∀ j ∈ S, ∀ k ∉ S, ZM.actionMatrix i k j = 0 := by
  constructor
  · intro hS i j hj k hk
    have hmem : ZM.basis j ∈ ZM.spanSubmodule S :=
      Submodule.subset_span ⟨j, hj, rfl⟩
    have hsmul : ZR.basis i • ZM.basis j ∈ ZM.spanSubmodule S := hS (ZR.basis i) _ hmem
    have hzero : ZM.basis.repr (ZR.basis i • ZM.basis j) k = 0 :=
      (ZM.mem_spanSubmodule_iff S _).mp hsmul k hk
    apply Int.ofNat_inj.mp
    rw [cast_actionMatrix_apply, hzero, Nat.cast_zero]
  · intro hmat r x hx
    have hbasis : ∀ (i : I) (j : J), j ∈ S → ZR.basis i • ZM.basis j ∈ ZM.spanSubmodule S := by
      intro i j hj
      rw [ZM.mem_spanSubmodule_iff]
      intro k hk
      rw [← cast_actionMatrix_apply, hmat i j hj k hk, Nat.cast_zero]
    have hbi : ∀ i : I, ZR.basis i • x ∈ ZM.spanSubmodule S := by
      intro i
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, hj, rfl⟩
        exact hbasis i j hj
      · simp
      · intro y z _ _ hy hz
        rw [smul_add]
        exact Submodule.add_mem _ hy hz
      · intro c y _ hy
        rw [smul_comm]
        exact Submodule.smul_mem _ c hy
    rw [← ZR.basis.sum_repr r]
    have hr :
        (∑ i : I, ZR.basis.repr r i • ZR.basis i) • x =
          ∑ i : I, ZR.basis.repr r i • (ZR.basis i • x) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_assoc]
    rw [hr]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hbi i)

/-- The empty index set is always a `ℤ₊`-submodule index set. -/
@[simp]
theorem isSubmoduleSet_empty (ZM : ZPlusModule ZR J M) : ZM.IsSubmoduleSet ∅ := by
  rw [isSubmoduleSet_iff_actionMatrix]
  simp

/-- The full index set `Finset.univ` is always a `ℤ₊`-submodule index set. -/
@[simp]
theorem isSubmoduleSet_univ (ZM : ZPlusModule ZR J M) : ZM.IsSubmoduleSet Finset.univ := by
  rw [isSubmoduleSet_iff_actionMatrix]
  simp

/-- Binary intersection of `ℤ₊`-submodule index sets is a `ℤ₊`-submodule index set. -/
theorem IsSubmoduleSet.inter [DecidableEq J] {ZM : ZPlusModule ZR J M} {S₁ S₂ : Finset J}
    (h₁ : ZM.IsSubmoduleSet S₁) (h₂ : ZM.IsSubmoduleSet S₂) :
    ZM.IsSubmoduleSet (S₁ ∩ S₂) := by
  rw [isSubmoduleSet_iff_actionMatrix] at h₁ h₂ ⊢
  intro i j hj k hk
  rw [Finset.mem_inter] at hj hk
  by_cases hk₁ : k ∈ S₁
  · exact h₂ i j hj.2 k fun hk₂ ↦ hk ⟨hk₁, hk₂⟩
  · exact h₁ i j hj.1 k hk₁

section GenSubmodule

variable [DecidableEq J]

/-- The smallest `ℤ₊`-submodule index set of `ZM` containing `T : Finset J`. -/
noncomputable def genSubmoduleSet (ZM : ZPlusModule ZR J M) (T : Finset J) : Finset J :=
  have := Classical.decPred (fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S)
  (Finset.univ.filter fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S).inf id

/-- Unfolding lemma for `ZPlusModule.genSubmoduleSet`. -/
theorem genSubmoduleSet_def (ZM : ZPlusModule ZR J M) (T : Finset J) :
    ZM.genSubmoduleSet T =
      (let _ := Classical.decPred (fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S)
       (Finset.univ.filter fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S).inf id) := by
  rfl

/-- Every generating set `T` is contained in `ZM.genSubmoduleSet T`. -/
theorem subset_genSubmoduleSet (ZM : ZPlusModule ZR J M) (T : Finset J) :
    T ⊆ ZM.genSubmoduleSet T := by
  let _ := Classical.decPred (fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S)
  change T ≤ (Finset.univ.filter fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S).inf id
  rw [Finset.le_inf_iff]
  intro S hS
  exact (Finset.mem_filter.mp hS).2.1

/-- Minimality of `ZM.genSubmoduleSet T`: it is contained in every `ℤ₊`-submodule index set
containing `T`. -/
theorem genSubmoduleSet_minimal {ZM : ZPlusModule ZR J M} {T S : Finset J}
    (hTS : T ⊆ S) (hS : ZM.IsSubmoduleSet S) :
    ZM.genSubmoduleSet T ⊆ S := by
  let _ := Classical.decPred (fun S' : Finset J ↦ T ⊆ S' ∧ ZM.IsSubmoduleSet S')
  exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hTS, hS⟩)

/-- `ZM.genSubmoduleSet T` is itself a `ℤ₊`-submodule index set. -/
theorem isSubmoduleSet_genSubmoduleSet (ZM : ZPlusModule ZR J M) (T : Finset J) :
    ZM.IsSubmoduleSet (ZM.genSubmoduleSet T) := by
  let _ := Classical.decPred (fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S)
  rw [isSubmoduleSet_iff_actionMatrix]
  intro i j hj k hk
  have hk_not_inf :
      k ∉ (Finset.univ.filter fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S).inf id := hk
  have hj_inf :
      j ∈ (Finset.univ.filter fun S : Finset J ↦ T ⊆ S ∧ ZM.IsSubmoduleSet S).inf id := hj
  rw [Finset.mem_inf] at hk_not_inf hj_inf
  push Not at hk_not_inf
  obtain ⟨S, hS_mem, hkS⟩ := hk_not_inf
  have hS := (Finset.mem_filter.mp hS_mem).2.2
  exact (ZM.isSubmoduleSet_iff_actionMatrix S).mp hS i j (hj_inf S hS_mem) k hkS

@[simp]
theorem genSubmoduleSet_eq_self_iff (ZM : ZPlusModule ZR J M) {S : Finset J} :
    ZM.genSubmoduleSet S = S ↔ ZM.IsSubmoduleSet S :=
  ⟨fun h ↦ h ▸ ZM.isSubmoduleSet_genSubmoduleSet S,
   fun h ↦ Finset.Subset.antisymm (ZM.genSubmoduleSet_minimal Finset.Subset.rfl h)
     (ZM.subset_genSubmoduleSet S)⟩

/-- Column-sparsity bound: if every action matrix `ZM.actionMatrix i` has at most one non-zero
entry in each column, then for every `j₀ : J` the generated `ℤ₊`-submodule index set
`ZM.genSubmoduleSet {j₀}` has cardinality at most `Fintype.card I`. -/
theorem card_genSubmoduleSet_singleton_le (ZM : ZPlusModule ZR J M) (j₀ : J)
    (hcol : ∀ (i : I) (j k₁ k₂ : J),
      ZM.actionMatrix i k₁ j ≠ 0 → ZM.actionMatrix i k₂ j ≠ 0 → k₁ = k₂) :
    (ZM.genSubmoduleSet {j₀}).card ≤ Fintype.card I := by
  let colSet : I → Finset J := fun i ↦ Finset.univ.filter fun k ↦ ZM.actionMatrix i k j₀ ≠ 0
  let S₀ : Finset J := Finset.univ.biUnion colSet
  have hj₀ : {j₀} ⊆ S₀ := by
    rw [Finset.singleton_subset_iff, Finset.mem_biUnion]
    refine ⟨ZR.oneIdx, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [ZM.actionMatrix_oneIdx]
    simp
  have hS₀ : ZM.IsSubmoduleSet S₀ := by
    rw [isSubmoduleSet_iff_actionMatrix]
    intro i j hj k hk
    by_contra hne
    apply hk
    rw [Finset.mem_biUnion] at hj ⊢
    obtain ⟨i', _, hi'⟩ := hj
    have hij₀ : ZM.actionMatrix i' j j₀ ≠ 0 := (Finset.mem_filter.mp hi').2
    have hprod_pos : 0 < (ZM.actionMatrix i * ZM.actionMatrix i') k j₀ := by
      rw [Matrix.mul_apply]
      exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.pos_of_ne_zero hij₀))
        (Finset.single_le_sum
          (f := fun l ↦ ZM.actionMatrix i k l * ZM.actionMatrix i' l j₀)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    rw [ZM.actionMatrix_mul i i', Matrix.sum_apply] at hprod_pos
    obtain ⟨k', _, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hprod_pos)
    rw [Matrix.smul_apply, smul_eq_mul] at hk'
    exact ⟨k', Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hk'⟩⟩
  have hcard_col : ∀ i : I, (colSet i).card ≤ 1 := by
    intro i
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    exact hcol i j₀ k₁ k₂ (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
  calc
    (ZM.genSubmoduleSet {j₀}).card
        ≤ S₀.card := Finset.card_le_card (ZM.genSubmoduleSet_minimal hj₀ hS₀)
    _ ≤ ∑ i : I, (colSet i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : I, 1 := Finset.sum_le_sum fun i _ ↦ hcard_col i
    _ = Fintype.card I := by simp

end GenSubmodule

/-- A `ℤ₊`-module `ZM` is irreducible if its basis index set `J` is nonempty and its only
`ℤ₊`-submodule index sets are `∅` and `Finset.univ`. -/
@[expose]
def IsIrreducible (ZM : ZPlusModule ZR J M) : Prop :=
  Nonempty J ∧ ∀ S : Finset J, ZM.IsSubmoduleSet S → S = ∅ ∨ S = Finset.univ

/-- Unfolding lemma for `ZPlusModule.IsIrreducible`. -/
theorem isIrreducible_def (ZM : ZPlusModule ZR J M) :
    ZM.IsIrreducible =
      (Nonempty J ∧ ∀ S : Finset J, ZM.IsSubmoduleSet S → S = ∅ ∨ S = Finset.univ) :=
  rfl

/-- Characterization of `ZPlusModule.IsIrreducible`. -/
@[grind =]
theorem isIrreducible_iff (ZM : ZPlusModule ZR J M) :
    ZM.IsIrreducible ↔
      Nonempty J ∧ ∀ S : Finset J, ZM.IsSubmoduleSet S → S = ∅ ∨ S = Finset.univ :=
  Iff.rfl

/-- Every rank-1 `ℤ₊`-module is irreducible. -/
theorem isIrreducible_of_rank_eq_one (ZM : ZPlusModule ZR J M) (h : ZM.rank = 1) :
    ZM.IsIrreducible := by
  have hcard : Fintype.card J = 1 := h
  obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hcard
  refine ⟨⟨j₀⟩, fun S _ ↦ ?_⟩
  by_cases hmem : j₀ ∈ S
  · right
    ext j
    simp [hj₀ j, hmem]
  · left
    ext j
    simp [hj₀ j, hmem]

/-- In an irreducible `ℤ₊`-module, every singleton `{j₀}` generates the entire index set
`Finset.univ`. -/
theorem genSubmoduleSet_singleton_eq_univ [DecidableEq J] (ZM : ZPlusModule ZR J M)
    (hIrr : ZM.IsIrreducible) (j₀ : J) :
    ZM.genSubmoduleSet {j₀} = Finset.univ := by
  rcases hIrr.2 (ZM.genSubmoduleSet {j₀}) (ZM.isSubmoduleSet_genSubmoduleSet {j₀}) with
    hemp | huniv
  · exfalso
    have hj₀ : j₀ ∈ ZM.genSubmoduleSet {j₀} :=
      ZM.subset_genSubmoduleSet {j₀} (Finset.mem_singleton_self j₀)
    rw [hemp] at hj₀
    exact Finset.notMem_empty j₀ hj₀
  · exact huniv

/-- Rank bound for irreducible `ℤ₊`-modules whose action matrices have at most one non-zero entry
per column: `ZM.rank ≤ ZR.rank`. -/
theorem rank_le_of_isIrreducible (ZM : ZPlusModule ZR J M) (hIrr : ZM.IsIrreducible)
    (hcol : ∀ (i : I) (j k₁ k₂ : J),
      ZM.actionMatrix i k₁ j ≠ 0 → ZM.actionMatrix i k₂ j ≠ 0 → k₁ = k₂) :
    ZM.rank ≤ ZR.rank := by
  classical
  obtain ⟨j₀⟩ := hIrr.1
  calc
    ZM.rank = (Finset.univ : Finset J).card := by simp
    _ = (ZM.genSubmoduleSet {j₀}).card := by rw [ZM.genSubmoduleSet_singleton_eq_univ hIrr j₀]
    _ ≤ Fintype.card I := ZM.card_genSubmoduleSet_singleton_le j₀ hcol
    _ = ZR.rank := rfl

end Submodules

end ZPlusModule

/-! ### `ℤ₊`-module isomorphisms and permutation-matrix conjugation -/

/-- A `ℤ₊`-module isomorphism between `ZM : ZPlusModule ZR J M` and `ZM' : ZPlusModule ZR J' M'`
consists of an `R`-linear equivalence `M ≃ₗ[R] M'` and a bijection `J ≃ J'` intertwining the
distinguished `ℤ₊`-bases. -/
@[ext]
structure ZPlusIso {I : Type*} [Fintype I] {R : Type*} [Ring R] {ZR : ZPlusRing I R}
    {J J' : Type*} [Fintype J] [Fintype J']
    {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (ZM : ZPlusModule ZR J M) (ZM' : ZPlusModule ZR J' M') where
  /-- Underlying `R`-linear equivalence. -/
  equiv : M ≃ₗ[R] M'
  /-- Underlying bijection between `ℤ₊`-basis indices. -/
  perm : J ≃ J'
  /-- Compatibility of `equiv` with the distinguished `ℤ₊`-bases. -/
  equiv_basis : ∀ j : J, equiv (ZM.basis j) = ZM'.basis (perm j)

namespace ZPlusIso

section Basic

variable {I : Type*} [Fintype I] {R : Type*} [Ring R] {ZR : ZPlusRing I R}
variable {J J' J'' : Type*} [Fintype J] [Fintype J'] [Fintype J'']
variable {M M' M'' : Type*} [AddCommGroup M] [Module R M]
variable [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
variable {ZM : ZPlusModule ZR J M} {ZM' : ZPlusModule ZR J' M'} {ZM'' : ZPlusModule ZR J'' M''}

attribute [simp, grind =] equiv_basis

/-- Any `R`-linear map `ψ : M →ₗ[R] M'` that maps `ZM.basis` bijectively onto `ZM'.basis` along a
bijection `σ : J ≃ J'` is automatically an `R`-linear equivalence and defines a `ZPlusIso`. -/
@[expose]
noncomputable def ofLinearMap (ψ : M →ₗ[R] M') (σ : J ≃ J')
    (hψ : ∀ j : J, ψ (ZM.basis j) = ZM'.basis (σ j)) : ZPlusIso ZM ZM' where
  equiv :=
    LinearEquiv.ofBijective ψ <| by
      have heq : ψ.restrictScalars ℤ = (ZM.basis.equiv ZM'.basis σ).toLinearMap :=
        ZM.basis.ext fun j ↦ by simp [hψ j]
      have hfun : (ψ : M → M') = (ZM.basis.equiv ZM'.basis σ : M → M') := by
        ext x
        exact LinearMap.congr_fun heq x
      rw [hfun]
      exact (ZM.basis.equiv ZM'.basis σ).bijective
  perm := σ
  equiv_basis := hψ

@[simp, grind =]
theorem ofLinearMap_equiv_apply (ψ : M →ₗ[R] M') (σ : J ≃ J')
    (hψ : ∀ j : J, ψ (ZM.basis j) = ZM'.basis (σ j)) (x : M) :
    (ofLinearMap ψ σ hψ).equiv x = ψ x :=
  rfl

@[simp, grind =]
theorem ofLinearMap_perm (ψ : M →ₗ[R] M') (σ : J ≃ J')
    (hψ : ∀ j : J, ψ (ZM.basis j) = ZM'.basis (σ j)) :
    (ofLinearMap ψ σ hψ).perm = σ :=
  rfl

/-- Identity `ℤ₊`-module isomorphism. -/
@[expose]
def refl (ZM : ZPlusModule ZR J M) : ZPlusIso ZM ZM where
  equiv := LinearEquiv.refl R M
  perm := Equiv.refl J
  equiv_basis _ := rfl

@[simp, grind =]
theorem refl_equiv (ZM : ZPlusModule ZR J M) : (refl ZM).equiv = LinearEquiv.refl R M :=
  rfl

@[simp, grind =]
theorem refl_perm (ZM : ZPlusModule ZR J M) : (refl ZM).perm = Equiv.refl J :=
  rfl

/-- Inverse of a `ℤ₊`-module isomorphism. -/
@[expose]
def symm (φ : ZPlusIso ZM ZM') : ZPlusIso ZM' ZM where
  equiv := φ.equiv.symm
  perm := φ.perm.symm
  equiv_basis j' := by
    apply φ.equiv.injective
    simp

@[simp, grind =]
theorem symm_equiv (φ : ZPlusIso ZM ZM') : φ.symm.equiv = φ.equiv.symm :=
  rfl

@[simp, grind =]
theorem symm_perm (φ : ZPlusIso ZM ZM') : φ.symm.perm = φ.perm.symm :=
  rfl

/-- Composition of `ℤ₊`-module isomorphisms. -/
@[expose]
def trans (φ : ZPlusIso ZM ZM') (ψ : ZPlusIso ZM' ZM'') : ZPlusIso ZM ZM'' where
  equiv := φ.equiv.trans ψ.equiv
  perm := φ.perm.trans ψ.perm
  equiv_basis j := by simp

@[simp, grind =]
theorem trans_equiv (φ : ZPlusIso ZM ZM') (ψ : ZPlusIso ZM' ZM'') :
    (φ.trans ψ).equiv = φ.equiv.trans ψ.equiv :=
  rfl

@[simp, grind =]
theorem trans_perm (φ : ZPlusIso ZM ZM') (ψ : ZPlusIso ZM' ZM'') :
    (φ.trans ψ).perm = φ.perm.trans ψ.perm :=
  rfl

/-- A `ℤ₊`-module isomorphism intertwines the action matrices along `φ.perm`. -/
theorem actionMatrix_eq (φ : ZPlusIso ZM ZM') (i : I) (j k : J) :
    ZM.actionMatrix i k j = ZM'.actionMatrix i (φ.perm k) (φ.perm j) := by
  classical
  apply Int.ofNat_inj.mp
  calc
    (ZM.actionMatrix i k j : ℤ)
        = ∑ l : J, if l = k then (ZM.actionMatrix i l j : ℤ) else 0 := by simp
    _ = ∑ l : J,
          ZM'.basis.repr (φ.equiv ((ZM.actionMatrix i l j : ℤ) • ZM.basis l)) (φ.perm k) := by
      symm
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_zsmul, φ.equiv_basis, LinearEquiv.map_smul, Module.Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, φ.perm.apply_eq_iff_eq]
    _ = ZM'.basis.repr
          (∑ l : J, φ.equiv ((ZM.actionMatrix i l j : ℤ) • ZM.basis l)) (φ.perm k) := by
      rw [map_sum, Finset.sum_apply']
    _ = ZM'.basis.repr (φ.equiv (ZR.basis i • ZM.basis j)) (φ.perm k) := by
      rw [← map_sum, ← ZM.smul_basis_eq_sum i j]
    _ = ZM'.basis.repr (ZR.basis i • ZM'.basis (φ.perm j)) (φ.perm k) := by
      rw [φ.equiv.map_smul, φ.equiv_basis]
    _ = (ZM'.actionMatrix i (φ.perm k) (φ.perm j) : ℤ) :=
      (ZM'.cast_actionMatrix_apply i (φ.perm k) (φ.perm j)).symm

/-- `ℤ₊`-module isomorphisms preserve rank. -/
theorem rank_eq (φ : ZPlusIso ZM ZM') : ZM.rank = ZM'.rank :=
  Fintype.card_congr φ.perm

/-- Mapping a subset `S : Finset J` along `φ.perm` preserves `IsSubmoduleSet`. -/
theorem isSubmoduleSet_map_iff (φ : ZPlusIso ZM ZM') (S : Finset J) :
    ZM'.IsSubmoduleSet (S.map φ.perm.toEmbedding) ↔ ZM.IsSubmoduleSet S := by
  rw [ZM.isSubmoduleSet_iff_actionMatrix, ZM'.isSubmoduleSet_iff_actionMatrix]
  constructor
  · intro h i j hj k hk
    rw [φ.actionMatrix_eq i j k]
    exact h i (φ.perm j) (Finset.mem_map_of_mem _ hj) (φ.perm k)
      (by simpa [Finset.mem_map_equiv] using hk)
  · intro h i j' hj' k' hk'
    have hj : φ.perm.symm j' ∈ S := by simpa [Finset.mem_map_equiv] using hj'
    have hk : φ.perm.symm k' ∉ S := by simpa [Finset.mem_map_equiv] using hk'
    have hact := φ.actionMatrix_eq i (φ.perm.symm j') (φ.perm.symm k')
    simp only [Equiv.apply_symm_apply] at hact
    rw [← hact]
    exact h i _ hj _ hk

/-- Forward transfer of irreducibility along a `ZPlusIso`. -/
theorem isIrreducible_imp (φ : ZPlusIso ZM ZM') (h : ZM.IsIrreducible) : ZM'.IsIrreducible := by
  rcases h with ⟨hne, hsub⟩
  refine ⟨hne.map φ.perm, fun S' hS' ↦ ?_⟩
  let S : Finset J := S'.map φ.perm.symm.toEmbedding
  have hmap : S.map φ.perm.toEmbedding = S' := by
    ext j'
    simp [S, Finset.mem_map_equiv]
  have hS : ZM.IsSubmoduleSet S := (φ.isSubmoduleSet_map_iff S).mp (hmap ▸ hS')
  rcases hsub S hS with hemp | huniv
  · left
    rw [← hmap, hemp, Finset.map_empty]
  · right
    rw [← hmap, huniv]
    ext j'
    simp

/-- `ℤ₊`-module isomorphisms preserve irreducibility. -/
theorem isIrreducible_iff (φ : ZPlusIso ZM ZM') : ZM.IsIrreducible ↔ ZM'.IsIrreducible :=
  ⟨φ.isIrreducible_imp, φ.symm.isIrreducible_imp⟩

end Basic

/-- Construct a `ZPlusIso ZM ZM'` from a bijection `σ : J ≃ J'` intertwining all action matrices. -/
noncomputable def ofEquivActionMatrix {I : Type*} [Fintype I] {R : Type*} [Ring R]
    {ZR : ZPlusRing I R} {J J' : Type*} [Fintype J] [Fintype J']
    {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {ZM : ZPlusModule ZR J M} {ZM' : ZPlusModule ZR J' M'} (σ : J ≃ J')
    (hmat : ∀ (i : I) (j k : J), ZM.actionMatrix i k j = ZM'.actionMatrix i (σ k) (σ j)) :
    ZPlusIso ZM ZM' where
  equiv :=
    { toFun := ZM.basis.equiv ZM'.basis σ
      invFun := (ZM.basis.equiv ZM'.basis σ).symm
      left_inv := (ZM.basis.equiv ZM'.basis σ).left_inv
      right_inv := (ZM.basis.equiv ZM'.basis σ).right_inv
      map_add' := (ZM.basis.equiv ZM'.basis σ).map_add
      map_smul' := by
        intro r x
        dsimp only [RingHom.id_apply]
        let eZ : M ≃ₗ[ℤ] M' := ZM.basis.equiv ZM'.basis σ
        change eZ (r • x) = r • eZ x
        have hbasis_smul :
            ∀ (i : I) (j : J),
              eZ (ZR.basis i • ZM.basis j) = ZR.basis i • eZ (ZM.basis j) := by
          intro i j
          rw [ZM.smul_basis_eq_sum i j, map_sum]
          have hej : eZ (ZM.basis j) = ZM'.basis (σ j) := by simp [eZ]
          rw [hej, ZM'.smul_basis_eq_sum i (σ j)]
          have hsum :
              ∑ k : J, eZ ((ZM.actionMatrix i k j : ℤ) • ZM.basis k) =
                ∑ k : J, (ZM'.actionMatrix i (σ k) (σ j) : ℤ) • ZM'.basis (σ k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hek : eZ (ZM.basis k) = ZM'.basis (σ k) := by simp [eZ]
            rw [LinearEquiv.map_smul, hek, hmat i j k]
          rw [hsum]
          exact Equiv.sum_comp σ fun k' ↦ (ZM'.actionMatrix i k' (σ j) : ℤ) • ZM'.basis k'
        have hbasis_x :
            ∀ i : I, eZ (ZR.basis i • x) = ZR.basis i • eZ x := by
          intro i
          conv_lhs => rw [← ZM.basis.sum_repr x]
          conv_rhs => rw [← ZM.basis.sum_repr x]
          rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_comm, LinearEquiv.map_smul, LinearEquiv.map_smul, hbasis_smul i j, smul_comm]
        rw [← ZR.basis.sum_repr r, Finset.sum_smul (f := fun i ↦ ZR.basis.repr r i • ZR.basis i),
          map_sum, Finset.sum_smul (f := fun i ↦ ZR.basis.repr r i • ZR.basis i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_assoc, LinearEquiv.map_smul, hbasis_x i, smul_assoc] }
  perm := σ
  equiv_basis j := by simp

@[simp, grind =]
theorem ofEquivActionMatrix_equiv_apply {I : Type*} [Fintype I] {R : Type*} [Ring R]
    {ZR : ZPlusRing I R} {J J' : Type*} [Fintype J] [Fintype J']
    {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {ZM : ZPlusModule ZR J M} {ZM' : ZPlusModule ZR J' M'} (σ : J ≃ J')
    (hmat : ∀ (i : I) (j k : J), ZM.actionMatrix i k j = ZM'.actionMatrix i (σ k) (σ j))
    (x : M) :
    (ofEquivActionMatrix (ZM := ZM) (ZM' := ZM') σ hmat).equiv x =
      ZM.basis.equiv ZM'.basis σ x := by
  rfl

@[simp, grind =]
theorem ofEquivActionMatrix_perm {I : Type*} [Fintype I] {R : Type*} [Ring R]
    {ZR : ZPlusRing I R} {J J' : Type*} [Fintype J] [Fintype J']
    {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {ZM : ZPlusModule ZR J M} {ZM' : ZPlusModule ZR J' M'} (σ : J ≃ J')
    (hmat : ∀ (i : I) (j k : J), ZM.actionMatrix i k j = ZM'.actionMatrix i (σ k) (σ j)) :
    (ofEquivActionMatrix (ZM := ZM) (ZM' := ZM') σ hmat).perm = σ := by
  rfl

end ZPlusIso

namespace ZPlusModule

section IsIsomorphic

variable {I : Type*} [Fintype I] {R : Type*} [Ring R] {ZR : ZPlusRing I R}
variable {J J' J'' : Type*} [Fintype J] [Fintype J'] [Fintype J'']
variable {M M' M'' : Type*} [AddCommGroup M] [Module R M]
variable [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

/-- Two `ℤ₊`-modules over `ZR` are isomorphic if there exists a `ZPlusIso` between them. -/
@[expose]
def IsIsomorphic (ZM : ZPlusModule ZR J M) (ZM' : ZPlusModule ZR J' M') : Prop :=
  Nonempty (ZPlusIso ZM ZM')

/-- Unfolding lemma for `ZPlusModule.IsIsomorphic`. -/
theorem isIsomorphic_def (ZM : ZPlusModule ZR J M) (ZM' : ZPlusModule ZR J' M') :
    ZM.IsIsomorphic ZM' = Nonempty (ZPlusIso ZM ZM') :=
  rfl

/-- Characterization of `ZPlusModule.IsIsomorphic`. -/
@[simp, grind =]
theorem isIsomorphic_iff (ZM : ZPlusModule ZR J M) (ZM' : ZPlusModule ZR J' M') :
    ZM.IsIsomorphic ZM' ↔ Nonempty (ZPlusIso ZM ZM') :=
  Iff.rfl

/-- Reflexivity of `ZPlusModule.IsIsomorphic`. -/
@[refl]
theorem IsIsomorphic.refl (ZM : ZPlusModule ZR J M) : ZM.IsIsomorphic ZM :=
  ⟨ZPlusIso.refl ZM⟩

/-- Symmetry of `ZPlusModule.IsIsomorphic`. -/
@[symm]
theorem IsIsomorphic.symm {ZM : ZPlusModule ZR J M} {ZM' : ZPlusModule ZR J' M'}
    (h : ZM.IsIsomorphic ZM') : ZM'.IsIsomorphic ZM :=
  let ⟨φ⟩ := h
  ⟨φ.symm⟩

/-- Transitivity of `ZPlusModule.IsIsomorphic`. -/
@[trans]
theorem IsIsomorphic.trans {ZM : ZPlusModule ZR J M} {ZM' : ZPlusModule ZR J' M'}
    {ZM'' : ZPlusModule ZR J'' M''} (h₁ : ZM.IsIsomorphic ZM') (h₂ : ZM'.IsIsomorphic ZM'') :
    ZM.IsIsomorphic ZM'' :=
  let ⟨φ⟩ := h₁
  let ⟨ψ⟩ := h₂
  ⟨φ.trans ψ⟩

/-- Every `ℤ₊`-module is isomorphic to any reindexing of its basis. -/
theorem isIsomorphic_reindex (ZM : ZPlusModule ZR J M) (e : J ≃ J') :
    ZM.IsIsomorphic (ZM.reindex e) :=
  ⟨{ equiv := LinearEquiv.refl R M
     perm := e
     equiv_basis := fun j ↦ by simp }⟩

/-- Isomorphic `ℤ₊`-modules have equal ranks. -/
theorem IsIsomorphic.rank_eq {ZM : ZPlusModule ZR J M} {ZM' : ZPlusModule ZR J' M'}
    (h : ZM.IsIsomorphic ZM') : ZM.rank = ZM'.rank :=
  let ⟨φ⟩ := h
  φ.rank_eq

/-- Isomorphic `ℤ₊`-modules have equivalent irreducibility. -/
theorem IsIsomorphic.isIrreducible_iff {ZM : ZPlusModule ZR J M} {ZM' : ZPlusModule ZR J' M'}
    (h : ZM.IsIsomorphic ZM') : ZM.IsIrreducible ↔ ZM'.IsIrreducible :=
  let ⟨φ⟩ := h
  φ.isIrreducible_iff

/-- **Action-Matrix Equivalence Theorem**: two `ℤ₊`-modules `ZM` and `ZM'` over `ZR` are isomorphic
if and only if there exists a bijection `σ : J ≃ J'` simultaneously intertwining all action
matrices `ZM.actionMatrix i` and `ZM'.actionMatrix i`. -/
theorem isIsomorphic_iff_exists_equiv_actionMatrix
    (ZM : ZPlusModule ZR J M) (ZM' : ZPlusModule ZR J' M') :
    ZM.IsIsomorphic ZM' ↔
      ∃ σ : J ≃ J', ∀ (i : I) (j k : J),
        ZM.actionMatrix i k j = ZM'.actionMatrix i (σ k) (σ j) := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ.perm, φ.actionMatrix_eq⟩
  · rintro ⟨σ, hmat⟩
    exact ⟨ZPlusIso.ofEquivActionMatrix σ hmat⟩

/-- Helper: entrywise formula for `Matrix.permMatrixHom σ`. -/
private lemma permMatrixHom_entry [DecidableEq J] (σ : Equiv.Perm J) (u k : J) :
    (Matrix.permMatrixHom σ : Matrix J J ℤ) u k = if σ.symm u = k then 1 else 0 := by
  change ((σ⁻¹).toPEquiv.toMatrix : Matrix J J ℤ) u k = _
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Helper: entrywise formula for conjugation of a `ℤ`-matrix by `Matrix.permMatrixHom σ`. -/
private lemma permMatrixHom_conj_apply [DecidableEq J] (σ : Equiv.Perm J) (A : Matrix J J ℤ)
    (u v : J) :
    ((Matrix.permMatrixHom σ : Matrix J J ℤ) * A *
        (Matrix.permMatrixHom σ⁻¹ : Matrix J J ℤ)) u v =
      A (σ.symm u) (σ.symm v) := by
  rw [Matrix.mul_apply]
  have h1 :
      ∀ l : J,
        ((Matrix.permMatrixHom σ : Matrix J J ℤ) * A) u l = A (σ.symm u) l := by
    intro l
    rw [Matrix.mul_apply]
    simp [permMatrixHom_entry]
  simp_rw [h1, permMatrixHom_entry]
  have hinv : σ⁻¹.symm = σ := rfl
  simp_rw [hinv]
  have hsum :
      (∑ x : J, A (σ.symm u) x * if σ x = v then (1 : ℤ) else 0) =
        ∑ x : J, if x = σ.symm v then A (σ.symm u) x else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = σ.symm v
    · subst hx
      simp
    · have hσx : σ x ≠ v := fun h ↦ hx (by simpa using congr_arg σ.symm h)
      simp [hx, hσx]
  rw [hsum]
  simp

/-- Note that `Matrix.permMatrixHom σ * Matrix.permMatrixHom σ⁻¹ = 1` for every `σ : Equiv.Perm J`.
-/
theorem permMatrixHom_mul_inv [DecidableEq J] (σ : Equiv.Perm J) :
    (Matrix.permMatrixHom σ : Matrix J J ℤ) *
      (Matrix.permMatrixHom σ⁻¹ : Matrix J J ℤ) = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- **Permutation-Matrix Conjugation Equivalence**: two `ℤ₊`-modules `ZM, ZM'` over `ZR` indexed by
the same finite set `J` are isomorphic if and only if their `ℤ`-cast action matrices are
simultaneously conjugate by a permutation matrix `Matrix.permMatrixHom σ`. -/
theorem isIsomorphic_iff_exists_permMatrix [DecidableEq J]
    (ZM : ZPlusModule ZR J M) (ZM' : ZPlusModule ZR J M') :
    ZM.IsIsomorphic ZM' ↔
      ∃ σ : Equiv.Perm J, ∀ i : I,
        (ZM'.actionMatrix i).map (Nat.cast : ℕ → ℤ) =
          (Matrix.permMatrixHom σ : Matrix J J ℤ) *
            (ZM.actionMatrix i).map (Nat.cast : ℕ → ℤ) *
            (Matrix.permMatrixHom σ⁻¹ : Matrix J J ℤ) := by
  rw [ZM.isIsomorphic_iff_exists_equiv_actionMatrix ZM']
  refine exists_congr fun σ ↦ ?_
  constructor
  · intro h i
    ext u v
    rw [permMatrixHom_conj_apply, Matrix.map_apply, Matrix.map_apply]
    have huv := h i (σ.symm v) (σ.symm u)
    simp only [Equiv.apply_symm_apply] at huv
    exact congr_arg (Nat.cast : ℕ → ℤ) huv.symm
  · intro h i j k
    have hi := congr_fun (congr_fun (h i) (σ k)) (σ j)
    rw [permMatrixHom_conj_apply, Matrix.map_apply, Matrix.map_apply] at hi
    simp only [Equiv.symm_apply_apply] at hi
    exact Int.ofNat_inj.mp hi.symm

end IsIsomorphic

end ZPlusModule

end PaperLib
