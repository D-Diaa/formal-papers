/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RepresentationTheory.Character
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.GroupTheory.Index.Indicator
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.SU2.SymmetricPower
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic
public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.Topology.Algebra.SymplecticGroup
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Index.Two

/-!
# Compact symplectic group `USp(2n)`, Sato–Tate subgroups of `USp(4)`, and index-2 Clifford theory

This module defines the compact symplectic group `USp(2n)` inside `GL (l ⊕ l) ℂ`, constructs the
concrete closed subgroups of `USp(4)` arising in potentially `GL₂`-type Sato–Tate groups of abelian
surfaces (Types **B**, **C**, and **E**), proves their exact group-theoretic structure, and
establishes (under standard Lean axioms) the index-2 Clifford character formulas used to classify
their irreducible representations.

## Main definitions

* `PaperLib.SatoTate.USp`, `PaperLib.SatoTate.ofMatrixUSp`: the compact symplectic group
  `USp(2n) = Sp(2n, ℂ) ∩ U(2n)`.
* `PaperLib.SatoTate.embedSU2Prod`, `PaperLib.SatoTate.subgroupSU2Prod`,
  `PaperLib.SatoTate.swapJ`, `PaperLib.SatoTate.subgroupNSU2Prod`: Type **B** subgroups
  `SU(2) × SU(2)` and `N(SU(2) × SU(2))`.
* `PaperLib.SatoTate.u1Subgroup`, `PaperLib.SatoTate.nu1Subgroup`,
  `PaperLib.SatoTate.subgroupU1SU2`, `PaperLib.SatoTate.subgroupNU1SU2`,
  `PaperLib.SatoTate.phiChar`: Type **C** subgroups `U(1) × SU(2)` and `N(U(1)) × SU(2)` and
  characters of `U(1)`.
* `PaperLib.SatoTate.embedSU2Conj`, `PaperLib.SatoTate.deltaCircleHom`,
  `PaperLib.SatoTate.deltaMat`, `PaperLib.SatoTate.typeEJ`, `PaperLib.SatoTate.subgroupSU2`,
  `PaperLib.SatoTate.subgroupEn`, `PaperLib.SatoTate.subgroupSU2C2`,
  `PaperLib.SatoTate.subgroupJEn`: Type **E** subgroups `SU(2)`, `E_n`, `⟨SU(2), J⟩`, and `J(E_n)`.
* `PaperLib.SatoTate.subgroupSU2C2MulEquiv`, `PaperLib.SatoTate.enQuotientHom`,
  `PaperLib.SatoTate.jenQuotientHom`: quotient and isomorphism homomorphisms for Type **E** groups.
* `PaperLib.Representation.conjByIndexTwo`, `PaperLib.SatoTate.indexTwoQuadChar`,
  `PaperLib.SatoTate.indexTwoIndChar`, `PaperLib.SatoTate.swapConjSU2Prod`,
  `PaperLib.SatoTate.symPowerProd`: index-2 Clifford constructions and swap-conjugation on
  `Sym^m ⊠ Sym^n`.

## Main results

* `PaperLib.SatoTate.isClosed_USp`, `PaperLib.SatoTate.isCompact_USp`,
  `PaperLib.SatoTate.instCompactSpaceUSp`, `PaperLib.SatoTate.neg_one_mem_USp`: closedness and
  compactness of `USp(2n)`.
* `PaperLib.SatoTate.index_subgroupSU2Prod_subgroupNSU2Prod`,
  `PaperLib.SatoTate.index_subgroupU1SU2_subgroupNU1SU2`, `PaperLib.SatoTate.ker_enQuotientHom`,
  `PaperLib.SatoTate.ker_jenQuotientHom`: exact structure of Type **B**, **C**, and **E** groups.
* `PaperLib.Representation.character_conjByIndexTwo`,
  `PaperLib.SatoTate.isEmpty_equiv_charTwist_indexTwoQuadChar`,
  `PaperLib.SatoTate.indexTwoIndChar_conj`,
  `PaperLib.SatoTate.character_add_charTwist_indexTwoQuadChar`,
  `PaperLib.SatoTate.character_symPowerProd_comp_swapConjSU2Prod`: index-2 Clifford character
  formulas and swap-conjugation on `Sym^m ⊠ Sym^n`.

## References

* F. Fité, K. S. Kedlaya, V. Rotger, and A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), 1390–1442.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer, 1977.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer, 1985.
* N. M. Katz and P. Sarnak, *Random Matrices, Frobenius Eigenvalues, and Monodromy*, AMS, 1998.
-/

public section

open Matrix
open scoped TensorProduct

namespace PaperLib.SatoTate

open TauCeti

noncomputable section

/-! ### Private algebraic helpers -/

private theorem coe_torusHom_neg_one :
    (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [TauCeti.SU2.coe_torusHom]; ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem torusHom_neg_one_sq : TauCeti.SU2.torusHom (-1) ^ 2 = 1 := by
  rw [← map_pow]; simp

private theorem torusHom_neg_one_ne_one : TauCeti.SU2.torusHom (-1) ≠ 1 := fun h ↦ by
  have h00 := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [coe_torusHom_neg_one] at h00; norm_num at h00

private theorem torusHom_neg_one_comm (A : SU2) :
    TauCeti.SU2.torusHom (-1) * A = A * TauCeti.SU2.torusHom (-1) := Subtype.ext <| by
  simp only [Submonoid.coe_mul, coe_torusHom_neg_one, neg_mul, one_mul, mul_neg, mul_one]

private theorem zpow_eq_one_or_self_of_sq_eq_one {G : Type*} [Group G] {g : G}
    (hg : g ^ 2 = 1) (m : ℤ) : g ^ m = 1 ∨ g ^ m = g := by
  have hdiv : m = 2 * (m / 2) + m % 2 := by omega
  rw [hdiv, _root_.zpow_add, _root_.zpow_mul, show g ^ (2 : ℤ) = 1 from by exact_mod_cast hg,
    _root_.one_zpow, one_mul]
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private theorem mul_zmod_two_eq (ε : Multiplicative (ZMod 2)) :
    ε = 1 ∨ ε = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h ε.toAdd with h | h
  · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h))
  · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h))

private theorem two_mul_n_eq_zero_zmod (n : ℕ) : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  have : ((n + n : ℕ) : ZMod (2 * n)) = 0 := by rw [← two_mul]; exact ZMod.natCast_self (2 * n)
  simpa [Nat.cast_add] using this

private def prodCommMulHom {G H K : Type*} [Group G] [Group H] [Group K]
    (f : G →* K) (g : H →* K) (hcomm : ∀ a b, g b * f a = f a * g b) : G × H →* K where
  toFun p := f p.1 * g p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc f p.1 * f q.1 * (g p.2 * g q.2) = f p.1 * (f q.1 * g p.2) * g q.2 := by group
      _ = f p.1 * (g p.2 * f q.1) * g q.2 := by rw [hcomm q.1 p.2]
      _ = f p.1 * g p.2 * (f q.1 * g q.2) := by group

/-! ### Compact symplectic group `USp(2n)` -/

/-- The **compact symplectic group** `USp(2n)` as the intersection of the complex symplectic group
`Sp(2n, ℂ)` and the unitary subgroup `U(2n)` inside `GL (l ⊕ l) ℂ`. -/
abbrev USp (l : Type*) [Fintype l] [DecidableEq l] : Subgroup (GL (l ⊕ l) ℂ) :=
  TauCeti.GLSymplectic l ℂ ⊓ unitarySubgroup (GL (l ⊕ l) ℂ)

section USpGeneral

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- An invertible matrix over `ℂ` lies in `USp l` iff `Mᵀ * J * M = J` and `Mᴴ * M = 1`. -/
theorem mem_USp_iff {M : GL (l ⊕ l) ℂ} :
    M ∈ USp l ↔
      (M : Matrix (l ⊕ l) (l ⊕ l) ℂ)ᵀ * Matrix.J l ℂ * (M : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
          Matrix.J l ℂ ∧
        (M : Matrix (l ⊕ l) (l ⊕ l) ℂ)ᴴ * (M : Matrix (l ⊕ l) (l ⊕ l) ℂ) = 1 := by
  rw [Subgroup.mem_inf, TauCeti.GLSymplectic.mem_iff',
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose]

/-- The negative identity matrix `-1` belongs to `USp l`. -/
theorem neg_one_mem_USp : (-1 : GL (l ⊕ l) ℂ) ∈ USp l := by rw [mem_USp_iff]; simp

/-- The compact symplectic group `USp l` is a closed subgroup of `GL (l ⊕ l) ℂ`. -/
theorem isClosed_USp : IsClosed ((USp l : Subgroup (GL (l ⊕ l) ℂ)) : Set (GL (l ⊕ l) ℂ)) :=
  (TauCeti.isClosed_GLSymplectic l ℂ).inter
    (TauCeti.isClosed_unitarySubgroup_units (Matrix (l ⊕ l) (l ⊕ l) ℂ))

/-- The compact symplectic group `USp l` is a compact subset of `GL (l ⊕ l) ℂ`. -/
theorem isCompact_USp : IsCompact ((USp l : Subgroup (GL (l ⊕ l) ℂ)) : Set (GL (l ⊕ l) ℂ)) :=
  Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.of_isClosed_subset isClosed_USp
    Set.inter_subset_right

/-- `USp l` is a compact topological space. -/
instance instCompactSpaceUSp : CompactSpace (USp l) :=
  isCompact_iff_compactSpace.mp isCompact_USp

/-- Construct an element of `USp l` from a matrix satisfying `Mᵀ * J * M = J` and `Mᴴ * M = 1`. -/
def ofMatrixUSp (M : Matrix (l ⊕ l) (l ⊕ l) ℂ)
    (hsymp : Mᵀ * Matrix.J l ℂ * M = Matrix.J l ℂ) (hunit : Mᴴ * M = 1) : USp l :=
  ⟨⟨M, Mᴴ, by
      have hm : M ∈ Matrix.unitaryGroup (l ⊕ l) ℂ :=
        Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hunit)
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hm, hunit⟩,
    mem_USp_iff.mpr ⟨hsymp, hunit⟩⟩

@[simp]
theorem coe_ofMatrixUSp (M : Matrix (l ⊕ l) (l ⊕ l) ℂ)
    (hsymp : Mᵀ * Matrix.J l ℂ * M = Matrix.J l ℂ) (hunit : Mᴴ * M = 1) :
    (((ofMatrixUSp M hsymp hunit : USp l) : GL (l ⊕ l) ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ) = M := (rfl)

/-- Extensionality for elements of `USp l` via their underlying complex matrices. -/
theorem USp_ext {x y : USp l}
    (h : ((x : GL (l ⊕ l) ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
      ((y : GL (l ⊕ l) ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ)) : x = y :=
  Subtype.ext (Units.ext h)

private theorem fromBlocks_mem_USp_conditions {A B C D : Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : Cᵀ * A + -(Aᵀ * C) = 0) (h2 : Cᵀ * B + -(Aᵀ * D) = -1)
    (h3 : Dᵀ * A + -(Bᵀ * C) = 1) (h4 : Dᵀ * B + -(Bᵀ * D) = 0)
    (hu1 : Aᴴ * A + Cᴴ * C = 1) (hu2 : Aᴴ * B + Cᴴ * D = 0)
    (hu3 : Bᴴ * A + Dᴴ * C = 0) (hu4 : Bᴴ * B + Dᴴ * D = 1) :
    (fromBlocks A B C D)ᵀ * Matrix.J (Fin 2) ℂ * fromBlocks A B C D = Matrix.J (Fin 2) ℂ ∧
      (fromBlocks A B C D)ᴴ * fromBlocks A B C D = 1 :=
  ⟨by simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, mul_zero, add_zero, zero_add,
      mul_one, mul_neg, neg_mul, h1, h2, h3, h4],
   by simp only [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_one, hu1, hu2, hu3, hu4]⟩

end USpGeneral

/-- `-1 ≠ 1` in `USp (Fin 2)` (nontriviality witness). -/
theorem neg_one_ne_one_USp :
    (⟨(-1 : GL (Fin 2 ⊕ Fin 2) ℂ), neg_one_mem_USp⟩ : USp (Fin 2)) ≠ 1 := fun h ↦ by
  have h00 := congrArg (fun x : USp (Fin 2) ↦
    ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (Sum.inl 0) (Sum.inl 0))
    h
  simp only [Subgroup.coe_one, Units.val_one, Units.val_neg, Matrix.neg_apply,
    Matrix.one_apply_eq] at h00
  norm_num at h00

/-! ### Type B: `SU(2) × SU(2)` and `N(SU(2) × SU(2))` inside `USp(4)` -/

section TypeB

private def embedSU2ProdMat (p : SU2 × SU2) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks
    (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0])
    (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 1])
    (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 1 0])
    (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 1 1])

private theorem embedSU2ProdMat_mem (p : SU2 × SU2) :
    (embedSU2ProdMat p)ᵀ * Matrix.J (Fin 2) ℂ * embedSU2ProdMat p = Matrix.J (Fin 2) ℂ ∧
      (embedSU2ProdMat p)ᴴ * embedSU2ProdMat p = 1 := by
  have hdetA : (p.1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp p.1.2).2
  have hdetB : (p.2 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp p.2.2).2
  have huA : (p.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (p.1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup p.1.2)
  have huB : (p.2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (p.2 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup p.2.2)
  have hblk : ∀ a b : Fin 2,
      (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 a, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 a])ᴴ *
        diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 b, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 b] +
      (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 a, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 1 a])ᴴ *
        diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 b, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 1 b] =
      if a = b then 1 else 0 := fun a b ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, diagonal_apply_eq]
    · split_ifs with hab <;> simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hab]
        using congrFun (congrFun huA a) b
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs with hab <;> simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hab]
        using congrFun (congrFun huB a) b
  rw [Matrix.det_fin_two] at hdetA hdetB
  apply fromBlocks_mem_USp_conditions
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  · ext i j; fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, diagonal_transpose, diagonal_mul_diagonal, diagonal_neg, Fin.zero_eta,
        Matrix.add_apply, diagonal_apply_eq, cons_val_zero, Matrix.neg_apply, one_apply_eq]
      linear_combination -hdetA
    · simp
    · simp
    · simp only [Fin.isValue, diagonal_transpose, diagonal_mul_diagonal, diagonal_neg, Fin.mk_one,
        Matrix.add_apply, diagonal_apply_eq, cons_val_one, cons_val_fin_one, Matrix.neg_apply,
        one_apply_eq]
      linear_combination -hdetB
  · ext i j; fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, diagonal_transpose, diagonal_mul_diagonal, diagonal_neg, Fin.zero_eta,
        Matrix.add_apply, diagonal_apply_eq, cons_val_zero, one_apply_eq]
      linear_combination hdetA
    · simp
    · simp
    · simp only [Fin.isValue, diagonal_transpose, diagonal_mul_diagonal, diagonal_neg, Fin.mk_one,
        Matrix.add_apply, diagonal_apply_eq, cons_val_one, cons_val_fin_one, one_apply_eq]
      linear_combination hdetB
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  · simpa using hblk 0 0
  · simpa using hblk 0 1
  · simpa using hblk 1 0
  · simpa using hblk 1 1

/-- The canonical embedding `SU(2) × SU(2) →* USp(4)` acting independently on the two symplectic
planes `(inl 0, inr 0)` and `(inl 1, inr 1)`. -/
def embedSU2Prod : SU2 × SU2 →* USp (Fin 2) where
  toFun p := ofMatrixUSp (embedSU2ProdMat p) (embedSU2ProdMat_mem p).1 (embedSU2ProdMat_mem p).2
  map_one' := USp_ext (by
    rw [coe_ofMatrixUSp, Subgroup.coe_one, Units.val_one, embedSU2ProdMat, ← fromBlocks_one]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp)
  map_mul' p q := USp_ext (by
    simp only [coe_ofMatrixUSp, Subgroup.coe_mul, Units.val_mul, embedSU2ProdMat,
      fromBlocks_multiply, diagonal_mul_diagonal, Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])

@[simp]
theorem coe_embedSU2Prod (p : SU2 × SU2) :
    ((embedSU2Prod p : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fromBlocks
        (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0])
        (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 1])
        (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 1 0])
        (diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) 1 1]) :=
  by simp [embedSU2Prod, embedSU2ProdMat]

/-- `embedSU2Prod` is injective. -/
theorem embedSU2Prod_injective : Function.Injective embedSU2Prod := fun p q hpq ↦ by
  have hm := congrArg (fun x : USp (Fin 2) ↦
    ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) hpq
  rw [coe_embedSU2Prod, coe_embedSU2Prod] at hm
  ext i j
  · fin_cases i <;> fin_cases j
    · simpa using congrFun (congrFun hm (Sum.inl 0)) (Sum.inl 0)
    · simpa using congrFun (congrFun hm (Sum.inl 0)) (Sum.inr 0)
    · simpa using congrFun (congrFun hm (Sum.inr 0)) (Sum.inl 0)
    · simpa using congrFun (congrFun hm (Sum.inr 0)) (Sum.inr 0)
  · fin_cases i <;> fin_cases j
    · simpa using congrFun (congrFun hm (Sum.inl 1)) (Sum.inl 1)
    · simpa using congrFun (congrFun hm (Sum.inl 1)) (Sum.inr 1)
    · simpa using congrFun (congrFun hm (Sum.inr 1)) (Sum.inl 1)
    · simpa using congrFun (congrFun hm (Sum.inr 1)) (Sum.inr 1)

/-- `embedSU2Prod` is continuous. -/
theorem continuous_embedSU2Prod : Continuous embedSU2Prod := by
  have hA : Continuous fun p : SU2 × SU2 ↦ (p.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hB : Continuous fun p : SU2 × SU2 ↦ (p.2 : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hdiag : ∀ a b : Fin 2, Continuous fun p : SU2 × SU2 ↦
      diagonal ![(p.1 : Matrix (Fin 2) (Fin 2) ℂ) a b, (p.2 : Matrix (Fin 2) (Fin 2) ℂ) a b] :=
    fun a b ↦ Continuous.matrix_diagonal (continuous_pi fun k ↦ by
      fin_cases k
      · exact (continuous_apply b).comp ((continuous_apply a).comp hA)
      · exact (continuous_apply b).comp ((continuous_apply a).comp hB))
  have hmat : Continuous embedSU2ProdMat :=
    (hdiag 0 0).matrix_fromBlocks (hdiag 0 1) (hdiag 1 0) (hdiag 1 1)
  refine continuous_induced_rng.mpr (Units.continuous_iff.mpr ⟨hmat, ?_⟩)
  exact (hmat.comp continuous_inv).congr fun p ↦ by
    change ((embedSU2Prod p⁻¹ : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      (((embedSU2Prod p : GL (Fin 2 ⊕ Fin 2) ℂ)⁻¹ : GL (Fin 2 ⊕ Fin 2) ℂ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    rw [map_inv, Subgroup.coe_inv]

/-- The identity component `SU(2) × SU(2)` inside `USp(4)` (Sato–Tate group **B**`[C₁]`). -/
def subgroupSU2Prod : Subgroup (USp (Fin 2)) := embedSU2Prod.range

theorem subgroupSU2Prod_def : subgroupSU2Prod = embedSU2Prod.range := (rfl)

theorem mem_subgroupSU2Prod_iff {g : USp (Fin 2)} :
    g ∈ subgroupSU2Prod ↔ ∃ p : SU2 × SU2, embedSU2Prod p = g := Iff.rfl

private theorem swapJMat_mem :
    (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 1, 0] !![0, -1; -1, 0] 0)ᵀ *
        Matrix.J (Fin 2) ℂ *
        fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 1, 0] !![0, -1; -1, 0] 0 =
      Matrix.J (Fin 2) ℂ ∧
    (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 1, 0] !![0, -1; -1, 0] 0)ᴴ *
        fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 1, 0] !![0, -1; -1, 0] 0 = 1 := by
  apply fromBlocks_mem_USp_conditions
  all_goals ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The symplectic plane-swapping element `swapJ ∈ USp(4)` normalizing `SU(2) × SU(2)` by
exchanging the two factors and conjugating each by `J₀ = !![0, 1; -1, 0]`. -/
def swapJ : USp (Fin 2) :=
  ofMatrixUSp (fromBlocks 0 !![0, 1; 1, 0] !![0, -1; -1, 0] 0) swapJMat_mem.1 swapJMat_mem.2

@[simp]
theorem coe_swapJ :
    ((swapJ : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fromBlocks 0 !![0, 1; 1, 0] !![0, -1; -1, 0] 0 := (rfl)

/-- `swapJ` squares to `-1 = embedSU2Prod (-I₂, -I₂)` in `USp(4)`. -/
theorem swapJ_sq :
    swapJ ^ 2 = embedSU2Prod (TauCeti.SU2.torusHom (-1), TauCeti.SU2.torusHom (-1)) := by
  apply USp_ext
  rw [sq, Subgroup.coe_mul, Units.val_mul, coe_swapJ, coe_embedSU2Prod, coe_torusHom_neg_one,
    fromBlocks_multiply]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- `swapJ` does not belong to `SU(2) × SU(2)` (nontriviality witness). -/
theorem swapJ_notMem_subgroupSU2Prod : swapJ ∉ subgroupSU2Prod := by
  rintro ⟨p, hp⟩
  have h := congrArg (fun x : USp (Fin 2) ↦
    ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (Sum.inl 0) (Sum.inr 1)) hp
  simp at h

/-- Conjugation by `swapJ` swaps the two `SU(2)` factors and conjugates each by
`J₀ = TauCeti.SU2.weylElement⁻¹ = !![0, 1; -1, 0]`. -/
theorem swapJ_conj_embedSU2Prod (A B : SU2) :
    swapJ * embedSU2Prod (A, B) * swapJ⁻¹ =
      embedSU2Prod
        (TauCeti.SU2.weylElement⁻¹ * B * TauCeti.SU2.weylElement,
          TauCeti.SU2.weylElement⁻¹ * A * TauCeti.SU2.weylElement) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply USp_ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_swapJ, coe_embedSU2Prod,
    fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, TauCeti.SU2.weylMatrix_def]

private theorem swapJ_inv_conj_embedSU2Prod (A B : SU2) :
    swapJ⁻¹ * embedSU2Prod (A, B) * swapJ =
      embedSU2Prod
        (TauCeti.SU2.weylElement⁻¹ * B * TauCeti.SU2.weylElement,
          TauCeti.SU2.weylElement⁻¹ * A * TauCeti.SU2.weylElement) := by
  have hcomm : swapJ * (swapJ * embedSU2Prod (A, B)) = embedSU2Prod (A, B) * (swapJ * swapJ) := by
    have h : swapJ ^ 2 * embedSU2Prod (A, B) = embedSU2Prod (A, B) * swapJ ^ 2 := by
      rw [swapJ_sq, ← map_mul, ← map_mul]
      exact congrArg embedSU2Prod (Prod.ext (torusHom_neg_one_comm A) (torusHom_neg_one_comm B))
    simpa [sq, mul_assoc] using h
  have hinv : swapJ⁻¹ * embedSU2Prod (A, B) * swapJ = swapJ * embedSU2Prod (A, B) * swapJ⁻¹ :=
    calc swapJ⁻¹ * embedSU2Prod (A, B) * swapJ
        = swapJ⁻¹ * (embedSU2Prod (A, B) * (swapJ * swapJ)) * swapJ⁻¹ := by group
      _ = swapJ⁻¹ * (swapJ * (swapJ * embedSU2Prod (A, B))) * swapJ⁻¹ := by rw [← hcomm]
      _ = swapJ * embedSU2Prod (A, B) * swapJ⁻¹ := by group
  rw [hinv, swapJ_conj_embedSU2Prod]

/-- The normalizer `N(SU(2) × SU(2))` inside `USp(4)` (Sato–Tate group **B**`[C₂]`). -/
def subgroupNSU2Prod : Subgroup (USp (Fin 2)) :=
  Subgroup.closure ((subgroupSU2Prod : Set (USp (Fin 2))) ∪ {swapJ})

theorem subgroupNSU2Prod_def :
    subgroupNSU2Prod = Subgroup.closure ((subgroupSU2Prod : Set (USp (Fin 2))) ∪ {swapJ}) := (rfl)

theorem subgroupSU2Prod_le_subgroupNSU2Prod : subgroupSU2Prod ≤ subgroupNSU2Prod :=
  fun _ hx ↦ Subgroup.subset_closure (Set.mem_union_left _ hx)

theorem swapJ_mem_subgroupNSU2Prod : swapJ ∈ subgroupNSU2Prod :=
  Subgroup.subset_closure (Set.mem_union_right _ rfl)

/-- Every element of `N(SU(2) × SU(2))` lies either in `SU(2) × SU(2)` or in its `swapJ`-coset. -/
theorem mem_subgroupNSU2Prod_iff {g : USp (Fin 2)} :
    g ∈ subgroupNSU2Prod ↔ g ∈ subgroupSU2Prod ∨ swapJ⁻¹ * g ∈ subgroupSU2Prod := by
  have hconj : ∀ x ∈ subgroupSU2Prod, swapJ * x * swapJ⁻¹ ∈ subgroupSU2Prod := by
    rintro _ ⟨⟨A, B⟩, rfl⟩; rw [swapJ_conj_embedSU2Prod]; exact ⟨_, rfl⟩
  have hconj_inv : ∀ x ∈ subgroupSU2Prod, swapJ⁻¹ * x * swapJ ∈ subgroupSU2Prod := by
    rintro _ ⟨⟨A, B⟩, rfl⟩; rw [swapJ_inv_conj_embedSU2Prod]; exact ⟨_, rfl⟩
  have hsq_mem : swapJ ^ 2 ∈ subgroupSU2Prod := swapJ_sq ▸ ⟨_, rfl⟩
  constructor
  · intro hg
    refine Subgroup.closure_induction (p := fun x _ ↦
        x ∈ subgroupSU2Prod ∨ swapJ⁻¹ * x ∈ subgroupSU2Prod) ?_ ?_ ?_ ?_ hg
    · rintro x (hx | rfl); exacts [Or.inl hx, Or.inr (by simp)]
    · exact Or.inl subgroupSU2Prod.one_mem
    · rintro x y _ _ (hx | hx) (hy | hy)
      · exact Or.inl (subgroupSU2Prod.mul_mem hx hy)
      · refine Or.inr ?_
        rw [show swapJ⁻¹ * (x * y) = (swapJ⁻¹ * x * swapJ) * (swapJ⁻¹ * y) by group]
        exact subgroupSU2Prod.mul_mem (hconj_inv x hx) hy
      · exact Or.inr (by rw [← mul_assoc]; exact subgroupSU2Prod.mul_mem hx hy)
      · refine Or.inl ?_
        rw [show x * y = swapJ ^ 2 * (swapJ⁻¹ * (swapJ⁻¹ * x) * swapJ) * (swapJ⁻¹ * y) by group]
        exact subgroupSU2Prod.mul_mem (subgroupSU2Prod.mul_mem hsq_mem (hconj_inv _ hx)) hy
    · rintro x _ (hx | hx)
      · exact Or.inl (subgroupSU2Prod.inv_mem hx)
      · refine Or.inr ?_
        rw [show swapJ⁻¹ * x⁻¹ = (swapJ ^ 2)⁻¹ * (swapJ * (swapJ⁻¹ * x)⁻¹ * swapJ⁻¹) by group]
        exact subgroupSU2Prod.mul_mem (subgroupSU2Prod.inv_mem hsq_mem)
          (hconj _ (subgroupSU2Prod.inv_mem hx))
  · rintro (hg | hg)
    · exact subgroupSU2Prod_le_subgroupNSU2Prod hg
    · rw [show g = swapJ * (swapJ⁻¹ * g) by group]
      exact subgroupNSU2Prod.mul_mem swapJ_mem_subgroupNSU2Prod
        (subgroupSU2Prod_le_subgroupNSU2Prod hg)

/-- `SU(2) × SU(2)` has index `2` in `N(SU(2) × SU(2))`. -/
theorem index_subgroupSU2Prod_subgroupNSU2Prod :
    (subgroupSU2Prod.subgroupOf subgroupNSU2Prod).index = 2 := by
  refine Subgroup.index_eq_two_of_mul_mem ?_
    (a := ⟨swapJ, swapJ_mem_subgroupNSU2Prod⟩) swapJ_notMem_subgroupSU2Prod
  intro a b ha hb
  obtain ⟨⟨A₁, B₁⟩, hA₁⟩ := (mem_subgroupNSU2Prod_iff.mp a.2).resolve_left ha
  obtain ⟨⟨A₂, B₂⟩, hA₂⟩ := (mem_subgroupNSU2Prod_iff.mp b.2).resolve_left hb
  change a.1 * b.1 ∈ subgroupSU2Prod
  have hprod : a.1 * b.1 =
      swapJ ^ 2 * (swapJ⁻¹ * embedSU2Prod (A₁, B₁) * swapJ) * embedSU2Prod (A₂, B₂) := by
    rw [eq_mul_of_inv_mul_eq hA₁.symm, eq_mul_of_inv_mul_eq hA₂.symm]; group
  rw [hprod, swapJ_sq, swapJ_inv_conj_embedSU2Prod]
  exact subgroupSU2Prod.mul_mem (subgroupSU2Prod.mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩) ⟨_, rfl⟩

/-- `SU(2) × SU(2)` is normal in `N(SU(2) × SU(2))`. -/
theorem normal_subgroupSU2Prod_subgroupNSU2Prod :
    (subgroupSU2Prod.subgroupOf subgroupNSU2Prod).Normal :=
  Subgroup.normal_of_index_eq_two index_subgroupSU2Prod_subgroupNSU2Prod

end TypeB

/-! ### Type C: `U(1) × SU(2)`, `N(U(1)) × SU(2)`, and characters of `U(1)` -/

section TypeC

/-- The maximal torus `U(1)` embedded diagonally in `SU(2)`. -/
def u1Subgroup : Subgroup SU2 := TauCeti.SU2.torusHom.range

theorem u1Subgroup_def : u1Subgroup = TauCeti.SU2.torusHom.range := (rfl)

theorem u1Subgroup_eq_torus : u1Subgroup = TauCeti.SU2.torus :=
  Subgroup.ext fun _ ↦ TauCeti.SU2.mem_torus_iff_exists_torusHom.symm

/-- The normalizer `N(U(1)) = ⟨U(1), J₀⟩` inside `SU(2)`. -/
def nu1Subgroup : Subgroup SU2 :=
  Subgroup.closure ((u1Subgroup : Set SU2) ∪ {TauCeti.SU2.weylElement⁻¹})

theorem nu1Subgroup_def :
    nu1Subgroup = Subgroup.closure ((u1Subgroup : Set SU2) ∪ {TauCeti.SU2.weylElement⁻¹}) := (rfl)

/-- Conjugation by `J₀ = TauCeti.SU2.weylElement⁻¹` inverts the maximal torus `U(1) ⊂ SU(2)`. -/
theorem weylElement_inv_conj_torusHom (z : Circle) :
    TauCeti.SU2.weylElement⁻¹ * TauCeti.SU2.torusHom z * (TauCeti.SU2.weylElement⁻¹)⁻¹ =
      TauCeti.SU2.torusHom z⁻¹ := by
  have h := TauCeti.SU2.weylElement_conj_torusHom z⁻¹
  rw [inv_inv] at h ⊢
  calc TauCeti.SU2.weylElement⁻¹ * TauCeti.SU2.torusHom z * TauCeti.SU2.weylElement
      = TauCeti.SU2.weylElement⁻¹ *
          (TauCeti.SU2.weylElement * TauCeti.SU2.torusHom z⁻¹ * TauCeti.SU2.weylElement⁻¹) *
          TauCeti.SU2.weylElement := by rw [h]
    _ = TauCeti.SU2.torusHom z⁻¹ := by group

/-- `nu1Subgroup` coincides with the normalizer of the maximal torus in `SU(2)`. -/
theorem nu1Subgroup_eq_normalizer_torus :
    nu1Subgroup = Subgroup.normalizer (TauCeti.SU2.torus : Set SU2) := by
  rw [TauCeti.SU2.normalizer_torus, nu1Subgroup_def, Subgroup.closure_union,
    Subgroup.closure_eq, u1Subgroup_eq_torus, ← Subgroup.zpowers_eq_closure,
    Subgroup.zpowers_inv]

/-- `U(1)` has index `2` in `N(U(1))`. -/
theorem index_u1Subgroup_nu1Subgroup : (u1Subgroup.subgroupOf nu1Subgroup).index = 2 := by
  have hnot : (⟨TauCeti.SU2.weylElement⁻¹,
      Subgroup.subset_closure (Set.mem_union_right _ rfl)⟩ : nu1Subgroup) ∉
      u1Subgroup.subgroupOf nu1Subgroup := fun h ↦ by
    have h' : TauCeti.SU2.weylElement⁻¹ ∈ TauCeti.SU2.torus := by
      rw [← u1Subgroup_eq_torus]; exact h
    exact TauCeti.SU2.weylElement_notMem_torus (by simpa using TauCeti.SU2.torus.inv_mem h')
  refine Subgroup.index_eq_two_of_mul_mem ?_ hnot
  intro a b ha hb
  have ha_mem : a.1 ∈ Subgroup.normalizer (TauCeti.SU2.torus : Set SU2) := by
    rw [← nu1Subgroup_eq_normalizer_torus]; exact a.2
  have hb_mem : b.1 ∈ Subgroup.normalizer (TauCeti.SU2.torus : Set SU2) := by
    rw [← nu1Subgroup_eq_normalizer_torus]; exact b.2
  obtain ⟨z₁, hz₁⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp
    ((TauCeti.SU2.mem_normalizer_torus_iff.mp ha_mem).resolve_left
      (by simpa [Subgroup.mem_subgroupOf, u1Subgroup_eq_torus] using ha))
  obtain ⟨z₂, hz₂⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp
    ((TauCeti.SU2.mem_normalizer_torus_iff.mp hb_mem).resolve_left
      (by simpa [Subgroup.mem_subgroupOf, u1Subgroup_eq_torus] using hb))
  have hsq : TauCeti.SU2.weylElement ^ 2 = TauCeti.SU2.torusHom (-1) := by
    have h1 := TauCeti.SU2.weylElement_inv_sq_eq_torusHom_neg_one
    rw [inv_pow] at h1; simpa [← map_inv] using congrArg Inv.inv h1
  rw [Subgroup.mem_subgroupOf, u1Subgroup_eq_torus, Subgroup.coe_mul]
  have hprod : a.1 * b.1 = TauCeti.SU2.torusHom (z₁⁻¹ * (-1) * z₂) := by
    rw [eq_mul_of_inv_mul_eq hz₁.symm, eq_mul_of_inv_mul_eq hz₂.symm, map_mul, map_mul, ← hsq]
    calc TauCeti.SU2.weylElement * TauCeti.SU2.torusHom z₁ *
          (TauCeti.SU2.weylElement * TauCeti.SU2.torusHom z₂)
        = (TauCeti.SU2.weylElement * TauCeti.SU2.torusHom z₁) *
            TauCeti.SU2.weylElement * TauCeti.SU2.torusHom z₂ := by group
      _ = (TauCeti.SU2.torusHom z₁⁻¹ * TauCeti.SU2.weylElement) *
            TauCeti.SU2.weylElement * TauCeti.SU2.torusHom z₂ := by
          rw [TauCeti.SU2.weylElement_mul_torusHom z₁]
      _ = TauCeti.SU2.torusHom z₁⁻¹ * TauCeti.SU2.weylElement ^ 2 *
            TauCeti.SU2.torusHom z₂ := by rw [sq]; group
  rw [hprod]; exact TauCeti.SU2.torusHom_mem_torus _

/-- `U(1)` is normal in `N(U(1))`. -/
theorem normal_u1Subgroup_nu1Subgroup : (u1Subgroup.subgroupOf nu1Subgroup).Normal :=
  Subgroup.normal_of_index_eq_two index_u1Subgroup_nu1Subgroup

/-- The Type **C** identity component `U(1) × SU(2)` inside `USp(4)`. -/
def subgroupU1SU2 : Subgroup (USp (Fin 2)) := (u1Subgroup.prod ⊤).map embedSU2Prod

theorem subgroupU1SU2_def : subgroupU1SU2 = (u1Subgroup.prod ⊤).map embedSU2Prod := (rfl)

/-- The Type **C** subgroup `N(U(1)) × SU(2)` inside `USp(4)` (Sato–Tate group **C**`[C₂]`). -/
def subgroupNU1SU2 : Subgroup (USp (Fin 2)) := (nu1Subgroup.prod ⊤).map embedSU2Prod

theorem subgroupNU1SU2_def : subgroupNU1SU2 = (nu1Subgroup.prod ⊤).map embedSU2Prod := (rfl)

theorem subgroupU1SU2_le_subgroupNU1SU2 : subgroupU1SU2 ≤ subgroupNU1SU2 :=
  Subgroup.map_mono (Subgroup.prod_mono
    (fun _ hx ↦ Subgroup.subset_closure (Set.mem_union_left _ hx)) le_rfl)

/-- `U(1) × SU(2)` has index `2` in `N(U(1)) × SU(2)`. -/
theorem index_subgroupU1SU2_subgroupNU1SU2 :
    (subgroupU1SU2.subgroupOf subgroupNU1SU2).index = 2 := by
  have hJmem : embedSU2Prod (TauCeti.SU2.weylElement⁻¹, 1) ∈ subgroupNU1SU2 :=
    ⟨(TauCeti.SU2.weylElement⁻¹, 1),
      ⟨Subgroup.subset_closure (Set.mem_union_right _ rfl), trivial⟩, rfl⟩
  have hnot : (⟨embedSU2Prod (TauCeti.SU2.weylElement⁻¹, 1), hJmem⟩ : subgroupNU1SU2) ∉
      subgroupU1SU2.subgroupOf subgroupNU1SU2 := by
    rintro ⟨⟨A, B⟩, ⟨hA, -⟩, heq⟩
    have hAeq : A = TauCeti.SU2.weylElement⁻¹ := congrArg Prod.fst (embedSU2Prod_injective heq)
    have hA' : TauCeti.SU2.weylElement⁻¹ ∈ TauCeti.SU2.torus := by
      rw [← u1Subgroup_eq_torus, ← hAeq]; exact hA
    exact TauCeti.SU2.weylElement_notMem_torus (by simpa using TauCeti.SU2.torus.inv_mem hA')
  refine Subgroup.index_eq_two_of_mul_mem ?_ hnot
  intro a b ha hb
  obtain ⟨⟨A₁, B₁⟩, ⟨hA₁, -⟩, h1⟩ := a.2
  obtain ⟨⟨A₂, B₂⟩, ⟨hA₂, -⟩, h2⟩ := b.2
  have hmul : (⟨A₁, hA₁⟩ : nu1Subgroup) * ⟨A₂, hA₂⟩ ∈ u1Subgroup.subgroupOf nu1Subgroup := by
    rw [Subgroup.mul_mem_iff_of_index_two index_u1Subgroup_nu1Subgroup]
    exact iff_of_false (fun h ↦ ha ⟨(A₁, B₁), ⟨h, trivial⟩, h1⟩)
      (fun h ↦ hb ⟨(A₂, B₂), ⟨h, trivial⟩, h2⟩)
  refine ⟨(A₁ * A₂, B₁ * B₂), ⟨hmul, trivial⟩, ?_⟩
  change embedSU2Prod (A₁ * A₂, B₁ * B₂) = a.1 * b.1
  rw [← h1, ← h2, ← map_mul]; rfl

/-- `U(1) × SU(2)` is normal in `N(U(1)) × SU(2)`. -/
theorem normal_subgroupU1SU2_subgroupNU1SU2 :
    (subgroupU1SU2.subgroupOf subgroupNU1SU2).Normal :=
  Subgroup.normal_of_index_eq_two index_subgroupU1SU2_subgroupNU1SU2

/-- The character `φ_m : U(1) →* ℂˣ`, `z ↦ z^m`, indexed by `m : ℤ`. -/
def phiChar (m : ℤ) : Circle →* ℂˣ where
  toFun z := (Circle.toUnits z) ^ m
  map_one' := by simp
  map_mul' z w := by simp [mul_zpow]

theorem phiChar_def (m : ℤ) (z : Circle) : phiChar m z = (Circle.toUnits z) ^ m := (rfl)

@[simp]
theorem phiChar_apply (m : ℤ) (z : Circle) : (phiChar m z : ℂ) = (z : ℂ) ^ m := by simp [phiChar]

/-- Inversion on `U(1)` negates the weight of `φ_m`: `φ_m(z⁻¹) = φ_{-m}(z)`. -/
@[simp]
theorem phiChar_inv (m : ℤ) (z : Circle) : phiChar m z⁻¹ = phiChar (-m) z := by
  rw [phiChar_def, phiChar_def, map_inv, _root_.inv_zpow, _root_.zpow_neg]

end TypeC

/-! ### Type E: `SU(2)`, `E_n`, `⟨SU(2), J⟩`, and `J(E_n)` inside `USp(4)` -/

section TypeE

private def embedSU2ConjMat (A : SU2) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ((A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))

private theorem embedSU2ConjMat_mem (A : SU2) :
    (embedSU2ConjMat A)ᵀ * Matrix.J (Fin 2) ℂ * embedSU2ConjMat A = Matrix.J (Fin 2) ℂ ∧
      (embedSU2ConjMat A)ᴴ * embedSU2ConjMat A = 1 := by
  have hu : (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup A.2)
  have ht : (A : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
      (A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = 1 := by
    simpa [Matrix.transpose_mul, Matrix.conjTranspose, Matrix.transpose_map] using
      congrArg Matrix.transpose hu
  have hconjH : ((A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))ᴴ =
      (A : Matrix (Fin 2) (Fin 2) ℂ)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  have hconjT : ((A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))ᵀ =
      (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  apply fromBlocks_mem_USp_conditions <;> simp [ht, hu, hconjH, hconjT]

/-- The diagonal-conjugate embedding `SU(2) →* USp(4)` sending `A` to `diag(A, Ā)`. -/
def embedSU2Conj : SU2 →* USp (Fin 2) where
  toFun A := ofMatrixUSp (embedSU2ConjMat A) (embedSU2ConjMat_mem A).1 (embedSU2ConjMat_mem A).2
  map_one' := USp_ext (by
    rw [coe_ofMatrixUSp, Subgroup.coe_one, Units.val_one, embedSU2ConjMat,
      OneMemClass.coe_one, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _),
      fromBlocks_one])
  map_mul' A B := USp_ext (by
    simp only [coe_ofMatrixUSp, embedSU2ConjMat, Subgroup.coe_mul, Units.val_mul,
      Submonoid.coe_mul, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add]
    congr 1
    ext i j
    exact RingHom.map_matrix_mul (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
      i j (starRingEnd ℂ))

@[simp]
theorem coe_embedSU2Conj (A : SU2) :
    ((embedSU2Conj A : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fromBlocks (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        ((A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)) := (rfl)

/-- `embedSU2Conj` is injective. -/
theorem embedSU2Conj_injective : Function.Injective embedSU2Conj := fun A B hAB ↦ by
  have hm := congrArg (fun x : USp (Fin 2) ↦
    ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) hAB
  ext i j; simpa using congrFun (congrFun hm (Sum.inl i)) (Sum.inl j)

/-- `embedSU2Conj` is continuous. -/
theorem continuous_embedSU2Conj : Continuous embedSU2Conj := by
  have hmat : Continuous embedSU2ConjMat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_conj.comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  refine continuous_induced_rng.mpr (Units.continuous_iff.mpr ⟨hmat, ?_⟩)
  exact (hmat.comp continuous_inv).congr fun A ↦ by
    change ((embedSU2Conj A⁻¹ : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      (((embedSU2Conj A : GL (Fin 2 ⊕ Fin 2) ℂ)⁻¹ : GL (Fin 2 ⊕ Fin 2) ℂ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    rw [map_inv, Subgroup.coe_inv]

/-- `embedSU2Conj (-I₂)` has underlying matrix `-1` in `USp(4)`. -/
theorem embedSU2Conj_neg_one :
    ((embedSU2Conj (TauCeti.SU2.torusHom (-1)) : GL (Fin 2 ⊕ Fin 2) ℂ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = -1 := by
  rw [coe_embedSU2Conj, coe_torusHom_neg_one]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp

private def scalarUSpMat (z : Circle) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks ((z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
    (((z : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

private theorem scalarUSpMat_mem (z : Circle) :
    (scalarUSpMat z)ᵀ * Matrix.J (Fin 2) ℂ * scalarUSpMat z = Matrix.J (Fin 2) ℂ ∧
      (scalarUSpMat z)ᴴ * scalarUSpMat z = 1 := by
  have hstar : star (z : ℂ) = (z : ℂ)⁻¹ := by simpa using (Circle.coe_inv_eq_conj z).symm
  apply fromBlocks_mem_USp_conditions <;> simp [hstar]

private def scalarUSpHom : Circle →* USp (Fin 2) where
  toFun z := ofMatrixUSp (scalarUSpMat z) (scalarUSpMat_mem z).1 (scalarUSpMat_mem z).2
  map_one' := USp_ext (by simp [scalarUSpMat, fromBlocks_one])
  map_mul' z w := USp_ext (by
    simp only [coe_ofMatrixUSp, scalarUSpMat, Subgroup.coe_mul, Units.val_mul,
      fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, Circle.coe_mul,
      Matrix.mul_smul, mul_one, smul_smul, mul_inv]
    ring_nf)

/-- The homomorphism `Multiplicative (ZMod (2 * n)) →* USp(4)` sending `k` to
`diag(e^{iπk/n} • I₂, e^{-iπk/n} • I₂)`. -/
def deltaCircleHom (n : ℕ) [NeZero n] : Multiplicative (ZMod (2 * n)) →* USp (Fin 2) where
  toFun k := scalarUSpHom (ZMod.toCircle k.toAdd)
  map_one' := by simp [AddChar.map_zero_eq_one]
  map_mul' a b := by simp [AddChar.map_add_eq_mul]

/-- The rotation generator `Δ_n = diag(e^{iπ/n} • I₂, e^{-iπ/n} • I₂)` of `E_n` inside `USp(4)`. -/
def deltaMat (n : ℕ) [NeZero n] : USp (Fin 2) :=
  deltaCircleHom n (Multiplicative.ofAdd (1 : ZMod (2 * n)))

@[simp]
theorem coe_deltaMat (n : ℕ) [NeZero n] :
    ((deltaMat n : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fromBlocks ((ZMod.toCircle (1 : ZMod (2 * n)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
        (((ZMod.toCircle (1 : ZMod (2 * n)) : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := (rfl)

private theorem scalarUSpHom_comm_embedSU2Conj (z : Circle) (A : SU2) :
    scalarUSpHom z * embedSU2Conj A = embedSU2Conj A * scalarUSpHom z := USp_ext <| by
  simp [scalarUSpHom, scalarUSpMat, fromBlocks_multiply]

/-- `Δ_n` commutes with `embedSU2Conj A` for every `A ∈ SU(2)`. -/
theorem deltaMat_comm_embedSU2Conj (n : ℕ) [NeZero n] (A : SU2) :
    deltaMat n * embedSU2Conj A = embedSU2Conj A * deltaMat n :=
  scalarUSpHom_comm_embedSU2Conj _ A

private theorem deltaMat_pow (n : ℕ) [NeZero n] (k : ℕ) :
    (deltaMat n) ^ k = deltaCircleHom n (Multiplicative.ofAdd (k : ZMod (2 * n))) := by
  rw [deltaMat, ← map_pow]; congr 1; rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- `(Δ_n)^n = embedSU2Conj (-I₂) = -1` in `USp(4)`. -/
theorem deltaMat_pow_self (n : ℕ) [NeZero n] :
    (deltaMat n) ^ n = embedSU2Conj (TauCeti.SU2.torusHom (-1)) := by
  rw [deltaMat_pow]; apply USp_ext; rw [embedSU2Conj_neg_one]
  change scalarUSpMat (ZMod.toCircle ((n : ℕ) : ZMod (2 * n))) = -1
  rw [scalarUSpMat, ZMod.coe_toCircle_natCast_self]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp

/-- `(Δ_n)^(2n) = 1` in `USp(4)`. -/
theorem deltaMat_pow_two_mul (n : ℕ) [NeZero n] : (deltaMat n) ^ (2 * n) = 1 := by
  rw [deltaMat_pow, ZMod.natCast_self (2 * n)]; exact map_one (deltaCircleHom n)

/-- The order of `Δ_n` in `USp(4)` is `2n`. -/
theorem orderOf_deltaMat (n : ℕ) [NeZero n] : orderOf (deltaMat n) = 2 * n := by
  have hn : 0 < 2 * n := by have := NeZero.ne n; omega
  refine orderOf_eq_of_pow_and_pow_div_prime (deltaMat_pow_two_mul n) fun p hp hdvd hpow ↦ ?_
  rw [deltaMat_pow] at hpow
  have h00 := congrArg (fun x : USp (Fin 2) ↦
    ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (Sum.inl 0) (Sum.inl 0)) hpow
  have hc : ZMod.toCircle (((2 * n / p : ℕ) : ZMod (2 * n))) = 1 :=
    Subtype.ext (by simpa [deltaCircleHom, scalarUSpHom, scalarUSpMat] using h00)
  rw [← AddChar.map_zero_eq_one (ZMod.toCircle (N := 2 * n))] at hc
  have h2n : 2 * n ∣ 2 * n / p := (ZMod.natCast_eq_zero_iff _ _).mp (ZMod.injective_toCircle hc)
  have hle : 2 * n ≤ 2 * n / p :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos) h2n
  have hlt : 2 * n / p < 2 * n := Nat.div_lt_self hn hp.one_lt
  omega

/-- Concrete nontriviality witness: `Δ_2` has order `4` in `USp(4)`. -/
theorem orderOf_deltaMat_two : orderOf (deltaMat 2) = 4 := by simpa using orderOf_deltaMat 2

private theorem typeEJMat_mem :
    (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; -1, 0] !![0, -1; 1, 0] 0)ᵀ *
        Matrix.J (Fin 2) ℂ *
        fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; -1, 0] !![0, -1; 1, 0] 0 =
      Matrix.J (Fin 2) ℂ ∧
    (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; -1, 0] !![0, -1; 1, 0] 0)ᴴ *
        fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; -1, 0] !![0, -1; 1, 0] 0 = 1 := by
  apply fromBlocks_mem_USp_conditions
  all_goals ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Type **E** involution `J ∈ USp(4)` commuting with `embedSU2Conj(SU(2))` and inverting
`Δ_n`. -/
def typeEJ : USp (Fin 2) :=
  ofMatrixUSp (fromBlocks 0 !![0, 1; -1, 0] !![0, -1; 1, 0] 0) typeEJMat_mem.1 typeEJMat_mem.2

@[simp]
theorem coe_typeEJ :
    ((typeEJ : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fromBlocks 0 !![0, 1; -1, 0] !![0, -1; 1, 0] 0 := (rfl)

/-- `typeEJ` is an involution: `typeEJ ^ 2 = 1`. -/
@[simp]
theorem typeEJ_sq : typeEJ ^ 2 = 1 := by
  apply USp_ext
  rw [sq, Subgroup.coe_mul, Units.val_mul, coe_typeEJ, fromBlocks_multiply,
    Subgroup.coe_one, Units.val_one, ← fromBlocks_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem typeEJ_inv : typeEJ⁻¹ = typeEJ :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, typeEJ_sq])

/-- `typeEJ ≠ 1` in `USp(4)`. -/
theorem typeEJ_ne_one : typeEJ ≠ 1 := fun h ↦ by
  have h01 := congrArg (fun x : USp (Fin 2) ↦
    ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (Sum.inl 0) (Sum.inr 1)) h
  simp at h01

/-- `typeEJ` commutes with `embedSU2Conj A` for every `A ∈ SU(2)`. -/
theorem typeEJ_comm_embedSU2Conj (A : SU2) :
    typeEJ * embedSU2Conj A = embedSU2Conj A * typeEJ := by
  have hconj : (A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) =
      (Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) ℂ))ᵀ := by
    ext i j
    simpa [Matrix.star_apply] using
      congrFun (congrFun (Matrix.specialUnitaryGroup.star_eq_adjugate A) j) i
  apply USp_ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_typeEJ, coe_embedSU2Conj, hconj,
    fromBlocks_multiply, mul_zero, zero_mul, zero_add, add_zero]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]

private theorem typeEJ_conj_scalarUSpHom (z : Circle) :
    typeEJ * scalarUSpHom z * typeEJ⁻¹ = (scalarUSpHom z)⁻¹ := by
  rw [typeEJ_inv, ← map_inv]; apply USp_ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_typeEJ, scalarUSpHom, coe_ofMatrixUSp,
    scalarUSpMat, fromBlocks_multiply, mul_zero, zero_mul, zero_add, add_zero, Circle.coe_inv,
    inv_inv, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by `typeEJ` inverts `Δ_n`. -/
theorem typeEJ_conj_deltaMat (n : ℕ) [NeZero n] :
    typeEJ * deltaMat n * typeEJ⁻¹ = (deltaMat n)⁻¹ :=
  typeEJ_conj_scalarUSpHom _

/-- The Type **E** identity component `SU(2)` embedded diagonally as `diag(A, Ā)` in `USp(4)`. -/
def subgroupSU2 : Subgroup (USp (Fin 2)) := embedSU2Conj.range

theorem subgroupSU2_def : subgroupSU2 = embedSU2Conj.range := (rfl)

/-- The Type **E** subgroup `E_n = ⟨SU(2), Δ_n⟩` inside `USp(4)`. -/
def subgroupEn (n : ℕ) [NeZero n] : Subgroup (USp (Fin 2)) :=
  Subgroup.closure ((subgroupSU2 : Set (USp (Fin 2))) ∪ {deltaMat n})

theorem subgroupEn_def (n : ℕ) [NeZero n] :
    subgroupEn n = Subgroup.closure ((subgroupSU2 : Set (USp (Fin 2))) ∪ {deltaMat n}) := (rfl)

/-- The Type **E** subgroup `⟨SU(2), J⟩ ≅ SU(2) × C₂` inside `USp(4)`. -/
def subgroupSU2C2 : Subgroup (USp (Fin 2)) :=
  Subgroup.closure ((subgroupSU2 : Set (USp (Fin 2))) ∪ {typeEJ})

theorem subgroupSU2C2_def :
    subgroupSU2C2 = Subgroup.closure ((subgroupSU2 : Set (USp (Fin 2))) ∪ {typeEJ}) := (rfl)

/-- The Type **E** subgroup `J(E_n) = ⟨SU(2), Δ_n, J⟩` inside `USp(4)`. -/
def subgroupJEn (n : ℕ) [NeZero n] : Subgroup (USp (Fin 2)) :=
  Subgroup.closure ((subgroupSU2 : Set (USp (Fin 2))) ∪ {deltaMat n, typeEJ})

theorem subgroupJEn_def (n : ℕ) [NeZero n] :
    subgroupJEn n =
      Subgroup.closure ((subgroupSU2 : Set (USp (Fin 2))) ∪ {deltaMat n, typeEJ}) := (rfl)

private def typeEJHom : Multiplicative (ZMod 2) →* USp (Fin 2) where
  toFun ε := if ε = 1 then 1 else typeEJ
  map_one' := by simp
  map_mul' a b := by
    rcases mul_zmod_two_eq a with rfl | rfl <;> rcases mul_zmod_two_eq b with rfl | rfl
    · simp
    · simp
    · simp
    · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        decide
      simp [hne, hsq, ← sq]

private def su2C2ToUSp : SU2 × Multiplicative (ZMod 2) →* USp (Fin 2) :=
  prodCommMulHom embedSU2Conj typeEJHom fun A ε ↦ by
    rcases mul_zmod_two_eq ε with rfl | rfl
    · simp [typeEJHom]
    · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simpa [typeEJHom, hne] using typeEJ_comm_embedSU2Conj A

private theorem su2C2ToUSp_injective : Function.Injective su2C2ToUSp := by
  refine (injective_iff_map_eq_one _).mpr fun ⟨A, ε⟩ h ↦ ?_
  rcases mul_zmod_two_eq ε with rfl | rfl
  · have hA : embedSU2Conj A = 1 := by simpa [su2C2ToUSp, prodCommMulHom, typeEJHom] using h
    exact Prod.ext (embedSU2Conj_injective (by simpa using hA)) rfl
  · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hmul : embedSU2Conj A * typeEJ = 1 := by
      simpa [su2C2ToUSp, prodCommMulHom, typeEJHom, hne] using h
    have h00 := congrArg (fun u : USp (Fin 2) ↦
      ((u : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
        (Sum.inl 0) (Sum.inl 0)) hmul
    simp [fromBlocks_multiply] at h00

private theorem range_su2C2ToUSp : su2C2ToUSp.range = subgroupSU2C2 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨A, ε⟩, rfl⟩
    refine subgroupSU2C2.mul_mem (Subgroup.subset_closure (Set.mem_union_left _ ⟨A, rfl⟩)) ?_
    rcases mul_zmod_two_eq ε with rfl | rfl
    · simp [typeEJHom]
    · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simp only [typeEJHom, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte]
      exact Subgroup.subset_closure (Set.mem_union_right _ rfl)
  · rw [subgroupSU2C2_def, Subgroup.closure_le]
    rintro x (⟨A, rfl⟩ | rfl)
    · exact ⟨(A, 1), by simp [su2C2ToUSp, prodCommMulHom]⟩
    · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      exact ⟨(1, Multiplicative.ofAdd (1 : ZMod 2)),
        by simp [su2C2ToUSp, prodCommMulHom, typeEJHom, hne]⟩

/-- **Structure theorem for `⟨SU(2), J⟩`**: `subgroupSU2C2 ≃* SU(2) × C₂`. -/
def subgroupSU2C2MulEquiv : subgroupSU2C2 ≃* SU2 × Multiplicative (ZMod 2) :=
  (MulEquiv.ofBijective (su2C2ToUSp.codRestrict subgroupSU2C2 fun p ↦ range_su2C2ToUSp ▸ ⟨p, rfl⟩)
    ⟨fun _ _ h ↦ su2C2ToUSp_injective (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ by
      obtain ⟨p, hp⟩ := range_su2C2ToUSp.symm ▸ hx; exact ⟨p, Subtype.ext hp⟩⟩).symm

@[simp]
theorem coe_subgroupSU2C2MulEquiv_symm (A : SU2) (ε : Multiplicative (ZMod 2)) :
    (subgroupSU2C2MulEquiv.symm (A, ε) : USp (Fin 2)) =
      embedSU2Conj A * (if ε = 1 then 1 else typeEJ) := by
  simp [subgroupSU2C2MulEquiv, su2C2ToUSp, prodCommMulHom, typeEJHom]

private def enToUSp (n : ℕ) [NeZero n] :
    SU2 × Multiplicative (ZMod (2 * n)) →* USp (Fin 2) :=
  prodCommMulHom embedSU2Conj (deltaCircleHom n) fun A k ↦
    scalarUSpHom_comm_embedSU2Conj (ZMod.toCircle k.toAdd) A

private theorem deltaCircleHom_mem_subgroupEn (n : ℕ) [NeZero n]
    (k : Multiplicative (ZMod (2 * n))) : deltaCircleHom n k ∈ subgroupEn n := by
  have hk : k = Multiplicative.ofAdd ((k.toAdd.val : ℕ) : ZMod (2 * n)) := by
    rw [ZMod.natCast_zmod_val]; rfl
  rw [hk, ← deltaMat_pow]
  exact (subgroupEn n).pow_mem (Subgroup.subset_closure (Set.mem_union_right _ rfl)) _

private theorem range_enToUSp (n : ℕ) [NeZero n] : (enToUSp n).range = subgroupEn n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨A, k⟩, rfl⟩
    exact (subgroupEn n).mul_mem (Subgroup.subset_closure (Set.mem_union_left _ ⟨A, rfl⟩))
      (deltaCircleHom_mem_subgroupEn n k)
  · rw [subgroupEn_def, Subgroup.closure_le]
    rintro x (⟨A, rfl⟩ | rfl)
    · exact ⟨(A, 1), by simp [enToUSp, prodCommMulHom]⟩
    · exact ⟨(1, Multiplicative.ofAdd (1 : ZMod (2 * n))),
        by simp [enToUSp, prodCommMulHom, deltaMat]⟩

/-- `typeEJ` does not belong to `E_n` for any `n ≥ 1` (nontriviality witness). -/
theorem typeEJ_notMem_subgroupEn (n : ℕ) [NeZero n] : typeEJ ∉ subgroupEn n := by
  rw [← range_enToUSp n]
  rintro ⟨⟨A, k⟩, hk⟩
  have h01 := congrArg (fun x : USp (Fin 2) ↦
    ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (Sum.inl 0) (Sum.inr 1)) hk
  simp [enToUSp, prodCommMulHom, deltaCircleHom, scalarUSpHom, scalarUSpMat,
    fromBlocks_multiply] at h01

/-- The canonical surjection `SU(2) × μ_{2n} →* E_n` exhibiting
`E_n ≅ (SU(2) × μ_{2n})/⟨(-I, -I)⟩`. -/
def enQuotientHom (n : ℕ) [NeZero n] : SU2 × Multiplicative (ZMod (2 * n)) →* subgroupEn n :=
  (enToUSp n).codRestrict (subgroupEn n) fun p ↦ (range_enToUSp n) ▸ ⟨p, rfl⟩

@[simp]
theorem coe_enQuotientHom (n : ℕ) [NeZero n] (p : SU2 × Multiplicative (ZMod (2 * n))) :
    (enQuotientHom n p : USp (Fin 2)) = embedSU2Conj p.1 * deltaCircleHom n p.2 := by
  simp [enQuotientHom, enToUSp, prodCommMulHom]

/-- `enQuotientHom n` is surjective onto `E_n`. -/
theorem enQuotientHom_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (enQuotientHom n) := fun ⟨_, hx⟩ ↦ by
  obtain ⟨p, hp⟩ := (range_enToUSp n).symm ▸ hx; exact ⟨p, Subtype.ext hp⟩

private theorem ker_enToUSp_iff (n : ℕ) [NeZero n] (A : SU2) (k : ZMod (2 * n)) :
    embedSU2Conj A * deltaCircleHom n (Multiplicative.ofAdd k) = 1 ↔
      (A = 1 ∧ k = 0) ∨ (A = TauCeti.SU2.torusHom (-1) ∧ k = (n : ZMod (2 * n))) := by
  constructor
  · intro h
    have hm := congrArg (fun x : USp (Fin 2) ↦
      ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) h
    have htl : (A : Matrix (Fin 2) (Fin 2) ℂ) *
        ((ZMod.toCircle k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      ext i j
      simpa [deltaCircleHom, scalarUSpHom, scalarUSpMat, fromBlocks_multiply,
        Matrix.one_apply] using congrFun (congrFun hm (Sum.inl i)) (Sum.inl j)
    have hdetA : (A : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp A.2).2
    have hdet : ((ZMod.toCircle k : ℂ)) ^ 2 = 1 := by
      simpa [Matrix.det_mul, hdetA, Matrix.det_smul] using congrArg Matrix.det htl
    rcases sq_eq_one_iff.mp hdet with hz1 | hzm1
    · left
      have hc : ZMod.toCircle k = ZMod.toCircle (0 : ZMod (2 * n)) :=
        Subtype.ext (by simpa [AddChar.map_zero_eq_one] using hz1)
      exact ⟨Subtype.ext (by simpa [hz1] using htl), ZMod.injective_toCircle hc⟩
    · right
      have hc : ZMod.toCircle k = ZMod.toCircle ((n : ℕ) : ZMod (2 * n)) :=
        Subtype.ext (by rw [hzm1, ZMod.coe_toCircle_natCast_self])
      have hAm1 : A = TauCeti.SU2.torusHom (-1) := Subtype.ext (by
        rw [coe_torusHom_neg_one]
        have h' : -(A : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simpa [hzm1] using htl
        simpa using congrArg Neg.neg h')
      exact ⟨hAm1, ZMod.injective_toCircle hc⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [deltaCircleHom]
    · rw [← deltaMat_pow, deltaMat_pow_self, ← map_mul, ← sq, torusHom_neg_one_sq, map_one]

/-- The kernel of `enQuotientHom n` is the order-2 subgroup `⟨(-I₂, n)⟩`. -/
theorem ker_enQuotientHom (n : ℕ) [NeZero n] :
    (enQuotientHom n).ker =
      Subgroup.zpowers (TauCeti.SU2.torusHom (-1), Multiplicative.ofAdd (n : ZMod (2 * n))) := by
  set gen : SU2 × Multiplicative (ZMod (2 * n)) :=
    (TauCeti.SU2.torusHom (-1), Multiplicative.ofAdd (n : ZMod (2 * n)))
  have hgen_sq : gen ^ 2 = 1 := by
    rw [sq, Prod.mk_mul_mk]
    exact Prod.ext (by rw [← sq]; exact torusHom_neg_one_sq)
      (by rw [← ofAdd_add, two_mul_n_eq_zero_zmod]; rfl)
  ext ⟨A, k⟩
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_enQuotientHom, Subgroup.coe_one,
    show k = Multiplicative.ofAdd k.toAdd from rfl, ker_enToUSp_iff]
  constructor
  · rintro (⟨rfl, hk0⟩ | ⟨rfl, hkn⟩)
    · rw [show Multiplicative.ofAdd k.toAdd = 1 by rw [hk0]; rfl]; exact Subgroup.one_mem _
    · rw [hkn]; exact Subgroup.mem_zpowers gen
  · rintro ⟨m, hm⟩; dsimp only at hm
    rcases zpow_eq_one_or_self_of_sq_eq_one hgen_sq m with h1 | h2
    · rw [h1] at hm
      exact Or.inl ⟨(congrArg Prod.fst hm).symm,
        by simpa using (congrArg (fun p ↦ p.2.toAdd) hm).symm⟩
    · rw [h2] at hm
      exact Or.inr ⟨(congrArg Prod.fst hm).symm,
        by simpa [gen] using (congrArg (fun p ↦ p.2.toAdd) hm).symm⟩

/-- The kernel of `enQuotientHom n` has cardinality `2`. -/
theorem card_ker_enQuotientHom (n : ℕ) [NeZero n] : Nat.card (enQuotientHom n).ker = 2 := by
  rw [ker_enQuotientHom, Nat.card_zpowers]
  have hsq : (TauCeti.SU2.torusHom (-1), Multiplicative.ofAdd (n : ZMod (2 * n))) ^ 2 = 1 := by
    rw [sq, Prod.mk_mul_mk]
    exact Prod.ext (by rw [← sq]; exact torusHom_neg_one_sq)
      (by rw [← ofAdd_add, two_mul_n_eq_zero_zmod]; rfl)
  exact orderOf_eq_prime hsq (fun h ↦ torusHom_neg_one_ne_one (congrArg Prod.fst h))

private def dihedralToUSp (n : ℕ) [NeZero n] : DihedralGroup (2 * n) →* USp (Fin 2) where
  toFun
    | .r i => deltaCircleHom n (Multiplicative.ofAdd i)
    | .sr i => typeEJ * deltaCircleHom n (Multiplicative.ofAdd i)
  map_one' := by rw [DihedralGroup.one_def]; exact map_one (deltaCircleHom n)
  map_mul' a b := by
    have hconj : ∀ i : ZMod (2 * n),
        deltaCircleHom n (Multiplicative.ofAdd i) * typeEJ =
          typeEJ * deltaCircleHom n (Multiplicative.ofAdd (-i)) := fun i ↦ by
      have h := typeEJ_conj_scalarUSpHom (ZMod.toCircle i); rw [typeEJ_inv] at h
      have h1 : scalarUSpHom (ZMod.toCircle i) * typeEJ =
          typeEJ * (scalarUSpHom (ZMod.toCircle i))⁻¹ := by
        rw [← h, ← mul_assoc, ← mul_assoc, ← sq, typeEJ_sq, one_mul]
      change scalarUSpHom (ZMod.toCircle i) * typeEJ = typeEJ * scalarUSpHom (ZMod.toCircle (-i))
      rw [h1, ← map_inv, AddChar.map_neg_eq_inv]
    cases a with
    | r i => cases b with
      | r j => exact map_mul (deltaCircleHom n) (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)
      | sr j =>
        simp only [DihedralGroup.r_mul_sr]; rw [← mul_assoc, hconj i, mul_assoc, ← map_mul]
        congr 2; exact (neg_add_eq_sub i j).symm
    | sr i => cases b with
      | r j => simp only [DihedralGroup.sr_mul_r]; rw [mul_assoc, ← map_mul]; rfl
      | sr j =>
        simp only [DihedralGroup.sr_mul_sr]
        rw [← mul_assoc, mul_assoc typeEJ, hconj i, ← mul_assoc typeEJ, ← sq, typeEJ_sq, one_mul,
          ← map_mul]
        congr 1; exact (neg_add_eq_sub i j).symm

private def jenToUSp (n : ℕ) [NeZero n] : SU2 × DihedralGroup (2 * n) →* USp (Fin 2) :=
  prodCommMulHom embedSU2Conj (dihedralToUSp n) fun A d ↦ by
    cases d with
    | r i => exact scalarUSpHom_comm_embedSU2Conj (ZMod.toCircle i) A
    | sr i =>
      change typeEJ * scalarUSpHom (ZMod.toCircle i) * embedSU2Conj A =
        embedSU2Conj A * (typeEJ * scalarUSpHom (ZMod.toCircle i))
      rw [mul_assoc, scalarUSpHom_comm_embedSU2Conj, ← mul_assoc, typeEJ_comm_embedSU2Conj,
        mul_assoc]

private theorem range_jenToUSp (n : ℕ) [NeZero n] : (jenToUSp n).range = subgroupJEn n := by
  have hEn_le : subgroupEn n ≤ subgroupJEn n :=
    Subgroup.closure_mono (Set.union_subset_union_right _ (by simp))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨A, d⟩, rfl⟩
    refine (subgroupJEn n).mul_mem (Subgroup.subset_closure (Set.mem_union_left _ ⟨A, rfl⟩)) ?_
    cases d with
    | r i => exact hEn_le (deltaCircleHom_mem_subgroupEn n (Multiplicative.ofAdd i))
    | sr i =>
      exact (subgroupJEn n).mul_mem (Subgroup.subset_closure (Set.mem_union_right _ (by simp)))
        (hEn_le (deltaCircleHom_mem_subgroupEn n (Multiplicative.ofAdd i)))
  · rw [subgroupJEn_def, Subgroup.closure_le]
    rintro x (⟨A, rfl⟩ | rfl | rfl)
    · exact ⟨(A, 1), by simp [jenToUSp, prodCommMulHom]⟩
    · exact ⟨(1, DihedralGroup.r 1), by simp [jenToUSp, prodCommMulHom, dihedralToUSp, deltaMat]⟩
    · exact ⟨(1, DihedralGroup.sr 0), by simp [jenToUSp, prodCommMulHom, dihedralToUSp]⟩

/-- The canonical surjection `SU(2) × D_{2n} →* J(E_n)` exhibiting
`J(E_n) ≅ (SU(2) × D_{2n})/⟨(-I, -I)⟩`. -/
def jenQuotientHom (n : ℕ) [NeZero n] : SU2 × DihedralGroup (2 * n) →* subgroupJEn n :=
  (jenToUSp n).codRestrict (subgroupJEn n) fun p ↦ (range_jenToUSp n) ▸ ⟨p, rfl⟩

@[simp]
theorem coe_jenQuotientHom_r (n : ℕ) [NeZero n] (A : SU2) (i : ZMod (2 * n)) :
    (jenQuotientHom n (A, DihedralGroup.r i) : USp (Fin 2)) =
      embedSU2Conj A * deltaCircleHom n (Multiplicative.ofAdd i) := by
  simp [jenQuotientHom, jenToUSp, prodCommMulHom, dihedralToUSp]

@[simp]
theorem coe_jenQuotientHom_sr (n : ℕ) [NeZero n] (A : SU2) (i : ZMod (2 * n)) :
    (jenQuotientHom n (A, DihedralGroup.sr i) : USp (Fin 2)) =
      embedSU2Conj A * (typeEJ * deltaCircleHom n (Multiplicative.ofAdd i)) := by
  simp [jenQuotientHom, jenToUSp, prodCommMulHom, dihedralToUSp]

/-- `jenQuotientHom n` is surjective onto `J(E_n)`. -/
theorem jenQuotientHom_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (jenQuotientHom n) := fun ⟨_, hx⟩ ↦ by
  obtain ⟨p, hp⟩ := (range_jenToUSp n).symm ▸ hx; exact ⟨p, Subtype.ext hp⟩

/-- The kernel of `jenQuotientHom n` is the order-2 subgroup `⟨(-I₂, r n)⟩`. -/
theorem ker_jenQuotientHom (n : ℕ) [NeZero n] :
    (jenQuotientHom n).ker =
      Subgroup.zpowers (TauCeti.SU2.torusHom (-1), DihedralGroup.r (n : ZMod (2 * n))) := by
  set gen : SU2 × DihedralGroup (2 * n) :=
    (TauCeti.SU2.torusHom (-1), DihedralGroup.r (n : ZMod (2 * n)))
  have hgen_sq : gen ^ 2 = 1 := by
    rw [sq, Prod.mk_mul_mk]
    exact Prod.ext (by rw [← sq]; exact torusHom_neg_one_sq)
      (by simp [DihedralGroup.r_mul_r, two_mul_n_eq_zero_zmod])
  ext ⟨A, d⟩
  rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]
  cases d with
  | sr i =>
    constructor
    · intro h
      have h00 := congrArg (fun x : USp (Fin 2) ↦
        ((x : GL (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
          (Sum.inl 0) (Sum.inl 0)) h
      simp [coe_jenQuotientHom_sr, deltaCircleHom, scalarUSpHom, scalarUSpMat,
        fromBlocks_multiply] at h00
    · rintro ⟨m, hm⟩; dsimp only at hm
      rcases zpow_eq_one_or_self_of_sq_eq_one hgen_sq m with h1 | h2
      · rw [h1] at hm
        have hsnd : (DihedralGroup.r (0 : ZMod (2 * n))) = DihedralGroup.sr i :=
          congrArg Prod.snd hm
        cases hsnd
      · rw [h2] at hm; exact absurd (congrArg Prod.snd hm) (by simp [gen])
  | r i =>
    rw [coe_jenQuotientHom_r, ker_enToUSp_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [Subgroup.one_mem _, Subgroup.mem_zpowers gen]
    · rintro ⟨m, hm⟩; dsimp only at hm
      rcases zpow_eq_one_or_self_of_sq_eq_one hgen_sq m with h1 | h2
      · rw [h1] at hm
        have hsnd : (DihedralGroup.r (0 : ZMod (2 * n))) = DihedralGroup.r i := congrArg Prod.snd hm
        exact Or.inl ⟨(congrArg Prod.fst hm).symm, (DihedralGroup.r.inj hsnd).symm⟩
      · rw [h2] at hm
        exact Or.inr ⟨(congrArg Prod.fst hm).symm,
          by simpa [gen] using (congrArg Prod.snd hm).symm⟩

/-- The kernel of `jenQuotientHom n` has cardinality `2`. -/
theorem card_ker_jenQuotientHom (n : ℕ) [NeZero n] : Nat.card (jenQuotientHom n).ker = 2 := by
  rw [ker_jenQuotientHom, Nat.card_zpowers]
  have hsq : (TauCeti.SU2.torusHom (-1), DihedralGroup.r (n : ZMod (2 * n))) ^ 2 = 1 := by
    rw [sq, Prod.mk_mul_mk]
    exact Prod.ext (by rw [← sq]; exact torusHom_neg_one_sq)
      (by simp [DihedralGroup.r_mul_r, two_mul_n_eq_zero_zmod])
  exact orderOf_eq_prime hsq (fun h ↦ torusHom_neg_one_ne_one (congrArg Prod.fst h))

end TypeE

end

end PaperLib.SatoTate

/-! ### Index-2 Clifford representation theory -/

namespace PaperLib.Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- Conjugation of a representation `ρ : Representation k H V` of an index-2 subgroup `H ≤ G` by
an element `s : G`, acting as `h ↦ ρ (s⁻¹ * h * s)`. -/
def conjByIndexTwo {H : Subgroup G} (hH : H.index = 2) (s : G)
    (ρ : Representation k H V) : Representation k H V :=
  ρ.comp
    { toFun := fun h ↦ ⟨s⁻¹ * h.1 * s, (Subgroup.normal_of_index_eq_two hH).conj_mem' h.1 h.2 s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }

@[simp]
theorem conjByIndexTwo_apply {H : Subgroup G} (hH : H.index = 2) (s : G)
    (ρ : Representation k H V) (h : H) :
    conjByIndexTwo hH s ρ h =
      ρ ⟨s⁻¹ * h.1 * s, (Subgroup.normal_of_index_eq_two hH).conj_mem' h.1 h.2 s⟩ := (rfl)

/-- The character of `PaperLib.Representation.conjByIndexTwo hH s ρ` at `h ∈ H` is
`ρ.character (s⁻¹ * h * s)`. -/
@[simp]
theorem character_conjByIndexTwo {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {H : Subgroup G} (hH : H.index = 2) (s : G) (ρ : Representation K H W) (h : H) :
    (conjByIndexTwo hH s ρ).character h =
      ρ.character ⟨s⁻¹ * h.1 * s, (Subgroup.normal_of_index_eq_two hH).conj_mem' h.1 h.2 s⟩ :=
  (rfl)

end PaperLib.Representation

namespace PaperLib.SatoTate

open TauCeti

noncomputable section

section IndexTwoClifford

variable {G : Type*} [Group G]

/-- The unique nontrivial quadratic character `δ : G →* ℂˣ` attached to an index-2 subgroup
`H ≤ G`, equal to `1` on `H` and `-1` on `G \ H`. -/
def indexTwoQuadChar (H : Subgroup G) (hH : H.index = 2) : G →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (H.signIndicatorHom (hH ▸ dvd_rfl))

theorem indexTwoQuadChar_def (H : Subgroup G) (hH : H.index = 2) :
    indexTwoQuadChar H hH =
      (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (H.signIndicatorHom (hH ▸ dvd_rfl)) := (rfl)

@[simp]
theorem indexTwoQuadChar_apply_of_mem {H : Subgroup G} (hH : H.index = 2) {g : G} (hg : g ∈ H) :
    indexTwoQuadChar H hH g = 1 := by simp [indexTwoQuadChar, hg]

@[simp]
theorem indexTwoQuadChar_apply_of_notMem {H : Subgroup G} (hH : H.index = 2) {g : G}
    (hg : g ∉ H) : indexTwoQuadChar H hH g = -1 := by simp [indexTwoQuadChar, hg]

/-- The kernel of `indexTwoQuadChar H hH` is `H`. -/
@[simp]
theorem ker_indexTwoQuadChar (H : Subgroup G) (hH : H.index = 2) :
    (indexTwoQuadChar H hH).ker = H := by
  ext g
  by_cases hg : g ∈ H
  · simp [hg]
  · simp [hg, Units.ext_iff]; norm_num

/-- Every value of `indexTwoQuadChar H hH` squares to `1`. -/
@[simp]
theorem indexTwoQuadChar_sq (H : Subgroup G) (hH : H.index = 2) (g : G) :
    (indexTwoQuadChar H hH g) ^ 2 = 1 := by by_cases hg : g ∈ H <;> simp [hg]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Twisting an extension `ρExt` of `ρ` from an index-2 subgroup `H` by `indexTwoQuadChar H hH`
yields another extension of `ρ`. -/
theorem charTwist_indexTwoQuadChar_comp_subtype {H : Subgroup G} (hH : H.index = 2)
    {ρ : Representation ℂ H V} {ρExt : Representation ℂ G V} (hext : ρExt.comp H.subtype = ρ) :
    (Representation.charTwist (indexTwoQuadChar H hH) ρExt).comp H.subtype = ρ := by
  ext h v
  simpa [Representation.charTwist_apply_apply, indexTwoQuadChar_apply_of_mem hH h.2] using
    DFunLike.congr_fun (DFunLike.congr_fun hext h) v

/-- On `H`, twisting by `indexTwoQuadChar H hH` leaves the character unchanged. -/
theorem character_charTwist_indexTwoQuadChar_of_mem {H : Subgroup G} (hH : H.index = 2)
    (ρExt : Representation ℂ G V) {g : G} (hg : g ∈ H) :
    (Representation.charTwist (indexTwoQuadChar H hH) ρExt).character g = ρExt.character g := by
  simp [Representation.char_charTwist, indexTwoQuadChar_apply_of_mem hH hg]

/-- Off `H`, twisting by `indexTwoQuadChar H hH` negates the character. -/
theorem character_charTwist_indexTwoQuadChar_of_notMem {H : Subgroup G} (hH : H.index = 2)
    (ρExt : Representation ℂ G V) {g : G} (hg : g ∉ H) :
    (Representation.charTwist (indexTwoQuadChar H hH) ρExt).character g = -ρExt.character g := by
  simp [Representation.char_charTwist, indexTwoQuadChar_apply_of_notMem hH hg]

/-- **Index-2 extension and quadratic-twist non-isomorphism**: if `ρExt` is a complex
representation of `G` whose character does not vanish identically off the index-2 subgroup `H`,
then `ρExt` and its quadratic twist `ρExt ⊗ δ_H` are non-isomorphic. -/
theorem isEmpty_equiv_charTwist_indexTwoQuadChar
    {H : Subgroup G} (hH : H.index = 2) (ρExt : Representation ℂ G V)
    (hnonzero : ∃ g ∉ H, ρExt.character g ≠ 0) :
    IsEmpty (ρExt.Equiv (Representation.charTwist (indexTwoQuadChar H hH) ρExt)) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨g, hgH, hg0⟩ := hnonzero
  have hchar := congrFun (Representation.char_iso e) g
  rw [character_charTwist_indexTwoQuadChar_of_notMem hH ρExt hgH] at hchar
  have h2 : (2 : ℂ) * ρExt.character g = 0 := by linear_combination hchar
  exact hg0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- The index-2 induced character function `g ↦ if g ∈ H then χ_ρ(g) + χ_ρ(s⁻¹ g s) else 0`
associated to a representation `ρ` of an index-2 subgroup `H ≤ G`. -/
def indexTwoIndChar {H : Subgroup G} (hH : H.index = 2) (s : G)
    (ρ : Representation ℂ H V) (g : G) : ℂ := by
  classical
  exact if hg : g ∈ H then
    ρ.character ⟨g, hg⟩ + (PaperLib.Representation.conjByIndexTwo hH s ρ).character ⟨g, hg⟩
  else 0

theorem indexTwoIndChar_of_mem {H : Subgroup G} (hH : H.index = 2) (s : G)
    (ρ : Representation ℂ H V) {g : G} (hg : g ∈ H) :
    indexTwoIndChar hH s ρ g =
      ρ.character ⟨g, hg⟩ + (PaperLib.Representation.conjByIndexTwo hH s ρ).character ⟨g, hg⟩ := by
  classical
  simp [indexTwoIndChar, hg]

theorem indexTwoIndChar_of_notMem {H : Subgroup G} (hH : H.index = 2) (s : G)
    (ρ : Representation ℂ H V) {g : G} (hg : g ∉ H) :
    indexTwoIndChar hH s ρ g = 0 := by
  classical
  simp [indexTwoIndChar, hg]

/-- **Class-function property of the index-2 induced character**: for any `s ∉ H`,
`indexTwoIndChar hH s ρ` is invariant under conjugation by all of `G`. -/
theorem indexTwoIndChar_conj {H : Subgroup G} (hH : H.index = 2) {s : G} (hs : s ∉ H)
    (ρ : Representation ℂ H V) (x g : G) :
    indexTwoIndChar hH s ρ (x * g * x⁻¹) = indexTwoIndChar hH s ρ g := by
  have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hH
  by_cases hg : g ∈ H
  · have hxg : x * g * x⁻¹ ∈ H := hnorm.conj_mem g hg x
    rw [indexTwoIndChar_of_mem hH s ρ hxg, indexTwoIndChar_of_mem hH s ρ hg]
    simp only [PaperLib.Representation.character_conjByIndexTwo]
    by_cases hx : x ∈ H
    · have hsx : s⁻¹ * x * s ∈ H := hnorm.conj_mem' x hx s
      have h1 : (⟨x * g * x⁻¹, hxg⟩ : H) = ⟨x, hx⟩ * ⟨g, hg⟩ * (⟨x, hx⟩ : H)⁻¹ := Subtype.ext rfl
      have h2 : (⟨s⁻¹ * (x * g * x⁻¹) * s, hnorm.conj_mem' _ hxg s⟩ : H) =
          ⟨s⁻¹ * x * s, hsx⟩ * ⟨s⁻¹ * g * s, hnorm.conj_mem' g hg s⟩ *
            (⟨s⁻¹ * x * s, hsx⟩ : H)⁻¹ := Subtype.ext (by simp; group)
      exact congrArg₂ (· + ·) (by rw [h1, Representation.char_conj])
        (by rw [h2, Representation.char_conj])
    · have hxs : x * s ∈ H := (Subgroup.mul_mem_iff_of_index_two hH).mpr (iff_of_false hx hs)
      have hsinv : s⁻¹ ∉ H := fun h ↦ hs (by simpa using H.inv_mem h)
      have hsx : s⁻¹ * x ∈ H := (Subgroup.mul_mem_iff_of_index_two hH).mpr (iff_of_false hsinv hx)
      have h1 : (⟨x * g * x⁻¹, hxg⟩ : H) =
          ⟨x * s, hxs⟩ * ⟨s⁻¹ * g * s, hnorm.conj_mem' g hg s⟩ * (⟨x * s, hxs⟩ : H)⁻¹ :=
        Subtype.ext (by simp; group)
      have h2 : (⟨s⁻¹ * (x * g * x⁻¹) * s, hnorm.conj_mem' _ hxg s⟩ : H) =
          ⟨s⁻¹ * x, hsx⟩ * ⟨g, hg⟩ * (⟨s⁻¹ * x, hsx⟩ : H)⁻¹ := Subtype.ext (by simp; group)
      rw [add_comm]
      exact congrArg₂ (· + ·) (by rw [h2, Representation.char_conj])
        (by rw [h1, Representation.char_conj])
  · have hxg : x * g * x⁻¹ ∉ H := fun h ↦ hg (by
      simpa [mul_assoc] using hnorm.conj_mem' (x * g * x⁻¹) h x)
    rw [indexTwoIndChar_of_notMem hH s ρ hxg, indexTwoIndChar_of_notMem hH s ρ hg]

/-- **Index-2 extension splitting formula**: when `ρExt` extends `ρ` from an index-2 subgroup `H`
to `G`, the character sum `χ_{ρExt} + χ_{ρExt ⊗ δ_H}` equals `indexTwoIndChar hH s ρ`. -/
theorem character_add_charTwist_indexTwoQuadChar {H : Subgroup G} (hH : H.index = 2) (s : G)
    {ρ : Representation ℂ H V} {ρExt : Representation ℂ G V} (hext : ρExt.comp H.subtype = ρ)
    (g : G) :
    ρExt.character g + (Representation.charTwist (indexTwoQuadChar H hH) ρExt).character g =
      indexTwoIndChar hH s ρ g := by
  by_cases hg : g ∈ H
  · rw [character_charTwist_indexTwoQuadChar_of_mem hH ρExt hg, indexTwoIndChar_of_mem hH s ρ hg,
      PaperLib.Representation.character_conjByIndexTwo]
    have hρg : ρ.character ⟨g, hg⟩ = ρExt.character g := by rw [← hext]; rfl
    have hρconj : ρ.character
        ⟨s⁻¹ * g * s, (Subgroup.normal_of_index_eq_two hH).conj_mem' g hg s⟩ =
        ρExt.character g := by
      rw [← hext]
      change ρExt.character (s⁻¹ * g * s) = ρExt.character g
      simpa using Representation.char_conj ρExt g s⁻¹
    rw [hρg, hρconj]
  · rw [character_charTwist_indexTwoQuadChar_of_notMem hH ρExt hg,
      indexTwoIndChar_of_notMem hH s ρ hg, add_neg_cancel]

/-- Pointwise evaluation of `χ_{ρExt} + χ_{ρExt ⊗ δ_H}` on `H`: it equals `2 * χ_ρ`. -/
theorem character_add_charTwist_indexTwoQuadChar_of_mem {H : Subgroup G} (hH : H.index = 2)
    {ρ : Representation ℂ H V} {ρExt : Representation ℂ G V} (hext : ρExt.comp H.subtype = ρ)
    {g : G} (hg : g ∈ H) :
    ρExt.character g + (Representation.charTwist (indexTwoQuadChar H hH) ρExt).character g =
      2 * ρ.character ⟨g, hg⟩ := by
  rw [character_charTwist_indexTwoQuadChar_of_mem hH ρExt hg]
  have hρg : ρ.character ⟨g, hg⟩ = ρExt.character g := by rw [← hext]; rfl
  rw [hρg, two_mul]

end IndexTwoClifford

/-! ### Swap-conjugation on `Sym^m ⊠ Sym^n` over `SU(2) × SU(2)` -/

section SwapConjugation

/-- The automorphism of `SU(2) × SU(2)` induced by conjugation by `swapJ` inside `N(SU(2) × SU(2))`:
`(A, B) ↦ (J₀ B J₀⁻¹, J₀ A J₀⁻¹)` where `J₀ = TauCeti.SU2.weylElement⁻¹`. -/
def swapConjSU2Prod : MulAut (SU2 × SU2) where
  toFun p :=
    (TauCeti.SU2.weylElement⁻¹ * p.2 * TauCeti.SU2.weylElement,
      TauCeti.SU2.weylElement⁻¹ * p.1 * TauCeti.SU2.weylElement)
  invFun p :=
    (TauCeti.SU2.weylElement * p.2 * TauCeti.SU2.weylElement⁻¹,
      TauCeti.SU2.weylElement * p.1 * TauCeti.SU2.weylElement⁻¹)
  left_inv p := Prod.ext (by group) (by group)
  right_inv p := Prod.ext (by group) (by group)
  map_mul' p q := Prod.ext
    (by simp only [Prod.snd_mul]; change _ = _ * _; group)
    (by simp only [Prod.fst_mul]; change _ = _ * _; group)

@[simp]
theorem swapConjSU2Prod_apply (A B : SU2) :
    swapConjSU2Prod (A, B) =
      (TauCeti.SU2.weylElement⁻¹ * B * TauCeti.SU2.weylElement,
        TauCeti.SU2.weylElement⁻¹ * A * TauCeti.SU2.weylElement) := (rfl)

/-- `embedSU2Prod` intertwines `swapConjSU2Prod` with conjugation by `swapJ`. -/
theorem swapJ_conj_embedSU2Prod_eq (p : SU2 × SU2) :
    swapJ * embedSU2Prod p * swapJ⁻¹ = embedSU2Prod (swapConjSU2Prod p) :=
  swapJ_conj_embedSU2Prod p.1 p.2

/-- The outer tensor product representation `Sym^m ⊠ Sym^n` of `SU(2) × SU(2)`. -/
def symPowerProd (m n : ℕ) :
    Representation ℂ (SU2 × SU2) (Sym[ℂ]^m (Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^n (Fin 2 → ℂ)) :=
  Representation.externalTensor (TauCeti.SU2.symPower m) (TauCeti.SU2.symPower n)

theorem symPowerProd_def (m n : ℕ) :
    symPowerProd m n =
      Representation.externalTensor (TauCeti.SU2.symPower m) (TauCeti.SU2.symPower n) := (rfl)

@[simp]
theorem symPowerProd_apply_tmul (m n : ℕ) (p : SU2 × SU2)
    (v : Sym[ℂ]^m(Fin 2 → ℂ)) (w : Sym[ℂ]^n(Fin 2 → ℂ)) :
    symPowerProd m n p (v ⊗ₜ[ℂ] w) =
      TauCeti.SU2.symPower m p.1 v ⊗ₜ[ℂ] TauCeti.SU2.symPower n p.2 w := by
  rw [symPowerProd_def, Representation.externalTensor_apply_tmul]

/-- The character of `Sym^m ⊠ Sym^n` at `(A, B)` is `χ_{Sym^m}(A) * χ_{Sym^n}(B)`. -/
@[simp]
theorem character_symPowerProd (m n : ℕ) (p : SU2 × SU2) :
    Representation.character (V := Sym[ℂ]^m (Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^n (Fin 2 → ℂ))
        (symPowerProd m n) p =
      (TauCeti.SU2.symPower m).character p.1 * (TauCeti.SU2.symPower n).character p.2 := by
  rw [symPowerProd_def, Representation.char_externalTensor]

/-- **Swap-conjugation character identity**: conjugating `Sym^m ⊠ Sym^n` by `swapConjSU2Prod` yields
the same character as `Sym^n ⊠ Sym^m`, since inner conjugation by `J₀ ∈ SU(2)` preserves characters
of `SU(2)`. -/
theorem character_symPowerProd_comp_swapConjSU2Prod (m n : ℕ) (p : SU2 × SU2) :
    Representation.character (V := Sym[ℂ]^m (Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^n (Fin 2 → ℂ))
        ((symPowerProd m n).comp swapConjSU2Prod.toMonoidHom) p =
      Representation.character (V := Sym[ℂ]^n (Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^m (Fin 2 → ℂ))
        (symPowerProd n m) p := by
  change Representation.character (V := Sym[ℂ]^m (Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^n (Fin 2 → ℂ))
      (symPowerProd m n) (swapConjSU2Prod p) =
    Representation.character (V := Sym[ℂ]^n (Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^m (Fin 2 → ℂ))
      (symPowerProd n m) p
  rw [character_symPowerProd, character_symPowerProd, swapConjSU2Prod_apply]
  have h1 : (TauCeti.SU2.symPower m).character
      (TauCeti.SU2.weylElement⁻¹ * p.2 * TauCeti.SU2.weylElement) =
      (TauCeti.SU2.symPower m).character p.2 := by
    simpa using Representation.char_conj (TauCeti.SU2.symPower m) p.2 TauCeti.SU2.weylElement⁻¹
  have h2 : (TauCeti.SU2.symPower n).character
      (TauCeti.SU2.weylElement⁻¹ * p.1 * TauCeti.SU2.weylElement) =
      (TauCeti.SU2.symPower n).character p.1 := by
    simpa using Representation.char_conj (TauCeti.SU2.symPower n) p.1 TauCeti.SU2.weylElement⁻¹
  rw [h1, h2, mul_comm]

end SwapConjugation

end

end PaperLib.SatoTate
