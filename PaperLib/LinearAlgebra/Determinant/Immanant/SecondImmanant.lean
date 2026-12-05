module

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
public import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The Second Immanant, Immanantal Polynomials, and Singular Euler Reconstruction

This module develops Littlewood's second immanant $d_2(M)$ over arbitrary finite index types and
commutative rings, connects it canonically to the hook Specht immanant of
$((n + 1, 1))^{\mathsf{t}} = (2^1, 1^n)$, establishes Merris's principal-minor expansion and
Jacobi-type derivative identities for characteristic and second immanantal polynomials, and builds
the non-resonant inversion theory of the shifted Euler differential operator
$\mathcal{E}_c(p) = c \cdot p + X p'$ on `Polynomial R`.

## Main declarations

* `PaperLib.Equiv.Perm.fixedPointCount_swap_add_two`, `PaperLib.Equiv.Perm.fixedPointCount_swap`,
  `PaperLib.Equiv.Perm.fixedPointCount_ofSubtype`, `PaperLib.Equiv.Perm.subtypeStabilizerEquiv`:
  fixed-point counts of transpositions and point-stabilizer subtype extensions.
* `PaperLib.spechtChar_singletonSecondRow_eq_fixedPointCount_sub_one`,
  `PaperLib.conjugate_singletonSecondRow_parts`,
  `PaperLib.spechtChar_conjugate_singletonSecondRow`: hook partition $(2^1, 1^n)$ parts and
  Specht character formulas.
* `PaperLib.Matrix.deleteRowCol`, `PaperLib.Matrix.deletePairRowCol`,
  `PaperLib.Matrix.deleteRowColDeleteRowColEquiv`, `PaperLib.Matrix.deletePairRowColCommEquiv`:
  single- and pair-deleted principal submatrices.
* `PaperLib.Matrix.secondImmanantChar`, `PaperLib.Matrix.secondImmanant`,
  `PaperLib.Matrix.secondImmanant_eq_spechtImmanant`,
  `PaperLib.Matrix.secondImmanant_eq_sum_mul_det_sub_det`: Littlewood's second immanant $d_2(M)$,
  canonical Specht bridge on `Fin (n + 2)`, and Merris's principal-minor expansion.
* `PaperLib.Matrix.immanantPoly`, `PaperLib.Matrix.secondImmanantPoly`,
  `PaperLib.Matrix.natDegree_secondImmanantPoly_le`,
  `PaperLib.Matrix.coeff_secondImmanantPoly_card`,
  `PaperLib.Matrix.natDegree_secondImmanantPoly_eq_card`,
  `PaperLib.Matrix.degree_secondImmanantPoly_eq_card`,
  `PaperLib.Matrix.derivative_immanantPoly_eq_sum`,
  `PaperLib.Matrix.derivative_charpoly_eq_sum`,
  `PaperLib.Matrix.derivative_secondImmanantPoly_eq_sum`: immanantal polynomials, degree and
  leading-term laws, and Jacobi-type formal derivative identities.
* `PaperLib.Polynomial.eulerShiftOp`, `PaperLib.Polynomial.invEulerShiftOp`,
  `PaperLib.Polynomial.coeff_eulerShiftOp`,
  `PaperLib.Polynomial.eulerShiftOp_X_pow_neg_natCast`,
  `PaperLib.Polynomial.invEulerShiftOp_eulerShiftOp`,
  `PaperLib.Polynomial.eq_of_eulerShiftOp_eq`, `PaperLib.Matrix.secondImmanantBenchmark3`:
  shifted Euler differential operator, non-resonant inverse, and explicit $3 \times 3$ separation
  benchmark.

## References

* Dudley E. Littlewood, *The Theory of Group Characters and Matrix Representations of Groups*,
  2nd ed., American Mathematical Society, 2006. DOI: `10.1090/chel/357`
* Russell Merris, "Single-hook characters and Hamiltonian circuits",
  *Linear and Multilinear Algebra* **14** (1983), 21–35. DOI: `10.1080/03081088308817540`
* Russell Merris, *Multilinear Algebra*, CRC Press, 1997. DOI: `10.1201/9781498714907`
-/

public section

/-! ### 1. Transposition fixed-point counts and hook Specht characters -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section StabilizerEquiv
variable {ι : Type*} [DecidableEq ι]
/-- Canonical equivalence between the point stabilizer $\{\sigma \in \mathrm{Perm}(\iota) \mid
\sigma(u) = u\}$ and $\mathrm{Perm}(\{x : \iota \mid x \neq u\})$ via `Equiv.Perm.ofSubtype`. -/
@[expose] def subtypeStabilizerEquiv (u : ι) :
    {σ : _root_.Equiv.Perm ι // σ u = u} ≃ _root_.Equiv.Perm {x : ι // x ≠ u} where
  toFun σ := σ.1.subtypePerm fun x ↦
    ⟨fun hσx hxu ↦ hσx (hxu ▸ σ.2), fun hxu hσx ↦ hxu (σ.1.injective (hσx.trans σ.2.symm))⟩
  invFun τ :=
    ⟨_root_.Equiv.Perm.ofSubtype τ,
      ofSubtype_apply_of_not_mem (p := (· ≠ u)) τ (not_not.mpr rfl)⟩
  left_inv σ := Subtype.ext <| _root_.Equiv.ext fun x ↦ by
    by_cases hxu : x = u
    · subst hxu
      exact (ofSubtype_apply_of_not_mem (p := (· ≠ x)) _ (not_not.mpr rfl)).trans σ.2.symm
    · exact ofSubtype_apply_of_mem (p := (· ≠ u)) _ hxu
  right_inv τ :=
    _root_.Equiv.ext fun x ↦ Subtype.ext (ofSubtype_apply_of_mem (p := (· ≠ u)) τ x.2)

/-- Unfolding of `(subtypeStabilizerEquiv u).symm τ` as `Equiv.Perm.ofSubtype τ`. -/
@[simp] theorem subtypeStabilizerEquiv_symm_apply_coe (u : ι)
    (τ : _root_.Equiv.Perm {x : ι // x ≠ u}) :
    ((subtypeStabilizerEquiv u).symm τ : _root_.Equiv.Perm ι) =
      _root_.Equiv.Perm.ofSubtype τ := (rfl)
end StabilizerEquiv

section FixedPoints
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma card_subtype_ne_add_one (u : ι) :
    Fintype.card {x : ι // x ≠ u} + 1 = Fintype.card ι := by
  have herase : Fintype.card {x : ι // x ≠ u} = (Finset.univ.erase u).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (_root_.Equiv.subtypeEquivRight fun x ↦ by simp)
  rw [herase, Finset.card_erase_add_one (Finset.mem_univ u), Finset.card_univ]

/-- For distinct $u \neq v$ in a finite type $\iota$, $\mathrm{fix}((u\,v)) + 2 = |\iota|$. -/
theorem fixedPointCount_swap_add_two {u v : ι} (huv : u ≠ v) :
    (_root_.Equiv.swap u v).fixedPointCount + 2 = Fintype.card ι := by
  rw [← card_support_swap huv, fixedPointCount_add_card_support]

/-- For distinct $u \neq v$ in a finite type $\iota$, $\mathrm{fix}((u\,v)) = |\iota| - 2$. -/
theorem fixedPointCount_swap {u v : ι} (huv : u ≠ v) :
    (_root_.Equiv.swap u v).fixedPointCount = Fintype.card ι - 2 := by
  rw [fixedPointCount_eq_card_sub_card_support, card_support_swap huv]

/-- Reindexing a permutation along $e : \kappa \simeq \iota$ preserves its fixed-point count. -/
@[simp] theorem fixedPointCount_permCongr {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (σ : _root_.Equiv.Perm κ) : (e.permCongr σ).fixedPointCount = σ.fixedPointCount := by
  rw [fixedPointCount_eq_card_filter, fixedPointCount_eq_card_filter]
  refine (Finset.card_bij (fun k _ ↦ e k) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_).symm
  · intro k hk; rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by simp [permCongr_apply, hk.2]⟩
  · intro i hi; rw [Finset.mem_filter] at hi
    refine ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply i⟩
    exact e.injective (by simpa [permCongr_apply] using hi.2)

/-- Extending $\tau \in \mathrm{Perm}(\{x : \iota \mid x \neq u\})$ by the identity at $u$ adds
precisely the single fixed point $u$:
$\mathrm{fix}(\mathrm{ofSubtype}(\tau)) = \mathrm{fix}(\tau) + 1$. -/
@[simp] theorem fixedPointCount_ofSubtype (u : ι) (τ : _root_.Equiv.Perm {x : ι // x ≠ u}) :
    (_root_.Equiv.Perm.ofSubtype τ).fixedPointCount = τ.fixedPointCount + 1 := by
  have hsupp : (_root_.Equiv.Perm.ofSubtype τ).support.card = τ.support.card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, ?_⟩) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ⟨y.1, ?_, Subtype.ext rfl⟩)
    · intro hxu; subst hxu
      exact mem_support.mp hx (ofSubtype_apply_of_not_mem (p := (· ≠ x)) τ (not_not.mpr rfl))
    · have hxu : x ≠ u := fun h ↦ by
        subst h
        exact mem_support.mp hx (ofSubtype_apply_of_not_mem (p := (· ≠ x)) τ (not_not.mpr rfl))
      rw [mem_support] at hx ⊢
      exact fun hty ↦ hx ((ofSubtype_apply_of_mem (p := (· ≠ u)) τ hxu).trans
        (congrArg Subtype.val hty))
    · rw [mem_support] at hy ⊢
      exact fun hox ↦ hy (Subtype.ext
        ((ofSubtype_apply_of_mem (p := (· ≠ u)) τ y.2).symm.trans hox))
  have hcard := card_subtype_ne_add_one u
  have h1 := fixedPointCount_add_card_support (_root_.Equiv.Perm.ofSubtype τ)
  have h2 := fixedPointCount_add_card_support τ
  omega

private def filterStabilizerEquiv (u : ι) :
    {σ : _root_.Equiv.Perm ι //
        σ ∈ Finset.univ.filter fun σ : _root_.Equiv.Perm ι ↦ σ u = u} ≃
      _root_.Equiv.Perm {x : ι // x ≠ u} :=
  (_root_.Equiv.subtypeEquivRight fun σ ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ σ))).trans (subtypeStabilizerEquiv u)

private lemma prod_erase_ofSubtype {β : Type*} [CommMonoid β] (u : ι)
    (τ : _root_.Equiv.Perm {x : ι // x ≠ u}) (f : ι → ι → β) :
    (∏ v ∈ Finset.univ.erase u, f (_root_.Equiv.Perm.ofSubtype τ v) v) =
      ∏ v : {x : ι // x ≠ u}, f (τ v).1 v.1 :=
  Finset.prod_bij (fun v hv ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    fun _ hv ↦ by
      rw [_root_.Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ u)) τ (Finset.mem_erase.mp hv).1]
end FixedPoints

end PaperLib.Equiv.Perm

namespace PaperLib
/-- For every $n \in \mathbb{N}$ and $\sigma \in \mathfrak{S}_{n+2}$, the integer Specht character
of $\lambda_n = (n + 1, 1)$ satisfies $\chi^{(n+1, 1)}(\sigma) = \mathrm{fix}(\sigma) - 1$. -/
theorem spechtChar_singletonSecondRow_eq_fixedPointCount_sub_one (n : ℕ)
    (σ : _root_.Equiv.Perm (Fin (n + 2))) :
    TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow n) σ =
      (σ.fixedPointCount : ℤ) - 1 := by
  have heq := TauCeti.standardRepresentationEquivSpechtModuleSingletonSecondRow n
  have hrat :
      ((TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow n) σ : ℤ) : ℚ) =
        ((σ.fixedPointCount : ℤ) - 1 : ℚ) := by
    rw [TauCeti.spechtChar_cast, ← FDRep.character_ρ, ← Representation.char_iso heq,
      TauCeti.char_standardRepresentation, TauCeti.char_ofMulAction, Nat.card_eq_fintype_card,
      Fintype.card_subtype, _root_.Equiv.Perm.fixedPointCount_eq_card_filter]
    simp [_root_.Equiv.Perm.smul_def]
  exact_mod_cast hrat

/-- The conjugate of `TauCeti.Nat.Partition.singletonSecondRow n` ($(n + 1, 1) \vdash n + 2$) is the
hook partition $(2^1, 1^n)$ whose multiset of parts is `2 ::ₘ Multiset.replicate n 1`. -/
theorem conjugate_singletonSecondRow_parts (n : ℕ) :
    (TauCeti.Nat.Partition.singletonSecondRow n).conjugate.parts =
      2 ::ₘ Multiset.replicate n 1 := by
  set μ := TauCeti.Nat.Partition.singletonSecondRow n
  have hcol0 : (YoungDiagram.ofPartition μ).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  have hrow0 : (YoungDiagram.ofPartition μ).rowLen 0 = n + 1 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have hcol_succ : ∀ j < n, (YoungDiagram.ofPartition μ).colLen (j + 1) = 1 := fun j hj ↦ by
    rw [YoungDiagram.colLen_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp [Nat.succ_lt_succ hj]
  have hlist : (YoungDiagram.ofPartition μ).transpose.rowLens = 2 :: List.replicate n 1 := by
    apply List.ext_getElem
    · rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, hrow0]; simp
    · intro k hk1 hk2
      rw [YoungDiagram.get_rowLens, YoungDiagram.rowLen_transpose]
      cases k with
      | zero => exact hcol0
      | succ j =>
        rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, hrow0] at hk1
        simpa only [List.getElem_cons_succ, List.getElem_replicate] using
          hcol_succ j (Nat.lt_of_succ_lt_succ hk1)
  rw [Nat.Partition.conjugate_parts, hlist]; rfl

/-- For every $n \in \mathbb{N}$ and $\sigma \in \mathfrak{S}_{n+2}$, the Specht character of the
conjugate hook partition $((n + 1, 1))^{\mathsf{t}} = (2^1, 1^n)$ satisfies
$\chi^{((n+1, 1))^{\mathsf{t}}}(\sigma) = \mathrm{sgn}(\sigma)(\mathrm{fix}(\sigma) - 1)$. -/
theorem spechtChar_conjugate_singletonSecondRow (n : ℕ) (σ : _root_.Equiv.Perm (Fin (n + 2))) :
    TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow n).conjugate σ =
      (_root_.Equiv.Perm.sign σ : ℤ) * ((σ.fixedPointCount : ℤ) - 1) := by
  rw [TauCeti.spechtChar_conjugate, spechtChar_singletonSecondRow_eq_fixedPointCount_sub_one]
end PaperLib

/-! ### 2. Single- and pair-deleted principal submatrices -/

namespace PaperLib.Matrix

open _root_.Matrix

section PrincipalDeletionsIndex
variable {ι : Type*}
/-- Canonical index equivalence identifying iterated deletion $(\iota \setminus \{i\}) \setminus
\{j\}$ (for $j \neq i$) with the simultaneous pair deletion $\iota \setminus \{i, j\}$. -/
@[expose] def deleteRowColDeleteRowColEquiv {i j : ι} (hji : j ≠ i) :
    {y : {x : ι // x ≠ i} // y ≠ ⟨j, hji⟩} ≃ {x : ι // x ≠ i ∧ x ≠ j} where
  toFun y := ⟨y.1.1, y.1.2, fun hxj ↦ y.2 (Subtype.ext hxj)⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, fun hy ↦ x.2.2 (congrArg Subtype.val hy)⟩
  left_inv y := by ext; rfl
  right_inv x := by ext; rfl

/-- Underlying index value of `PaperLib.Matrix.deleteRowColDeleteRowColEquiv hji y`. -/
@[simp] theorem coe_deleteRowColDeleteRowColEquiv {i j : ι} (hji : j ≠ i)
    (y : {y : {x : ι // x ≠ i} // y ≠ ⟨j, hji⟩}) :
    (deleteRowColDeleteRowColEquiv hji y).1 = y.1.1 := (rfl)

/-- Underlying index value of `(PaperLib.Matrix.deleteRowColDeleteRowColEquiv hji).symm x`. -/
@[simp] theorem coe_deleteRowColDeleteRowColEquiv_symm {i j : ι} (hji : j ≠ i)
    (x : {x : ι // x ≠ i ∧ x ≠ j}) :
    ((deleteRowColDeleteRowColEquiv hji).symm x).1.1 = x.1 := (rfl)

/-- Canonical symmetry equivalence swapping $i$ and $j$ in $\iota \setminus \{i, j\}$. -/
@[expose] def deletePairRowColCommEquiv (i j : ι) :
    {x : ι // x ≠ i ∧ x ≠ j} ≃ {x : ι // x ≠ j ∧ x ≠ i} where
  toFun x := ⟨x.1, x.2.symm⟩
  invFun x := ⟨x.1, x.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying index value of `PaperLib.Matrix.deletePairRowColCommEquiv i j x`. -/
@[simp] theorem coe_deletePairRowColCommEquiv (i j : ι) (x : {x : ι // x ≠ i ∧ x ≠ j}) :
    (deletePairRowColCommEquiv i j x).1 = x.1 := (rfl)

/-- Inversion law: `(deletePairRowColCommEquiv i j).symm = deletePairRowColCommEquiv j i`. -/
@[simp] theorem symm_deletePairRowColCommEquiv (i j : ι) :
    (deletePairRowColCommEquiv i j).symm = deletePairRowColCommEquiv j i := (rfl)
end PrincipalDeletionsIndex

section PrincipalDeletionsBasic
variable {ι α : Type*}
/-- The principal submatrix $M^{(i)}$ obtained from $M \in M_\iota(\alpha)$ by deleting row $i$ and
column $i$, indexed by $\{x : \iota \mid x \neq i\}$. -/
def deleteRowCol (M : _root_.Matrix ι ι α) (i : ι) :
    _root_.Matrix {x : ι // x ≠ i} {x : ι // x ≠ i} α :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `PaperLib.Matrix.deleteRowCol`. -/
theorem deleteRowCol_def (M : _root_.Matrix ι ι α) (i : ι) :
    deleteRowCol M i = M.submatrix Subtype.val Subtype.val := (rfl)

/-- Entrywise evaluation of `PaperLib.Matrix.deleteRowCol`. -/
@[simp, grind =] theorem deleteRowCol_apply (M : _root_.Matrix ι ι α) (i : ι)
    (a b : {x : ι // x ≠ i}) : deleteRowCol M i a b = M a.1 b.1 := (rfl)

/-- `PaperLib.Matrix.deleteRowCol` commutes with matrix transposition. -/
@[simp] theorem deleteRowCol_transpose (M : _root_.Matrix ι ι α) (i : ι) :
    (deleteRowCol M i)ᵀ = deleteRowCol Mᵀ i := (rfl)

/-- `PaperLib.Matrix.deleteRowCol` commutes with entrywise maps `Matrix.map`. -/
theorem deleteRowCol_map {β : Type*} (M : _root_.Matrix ι ι α) (f : α → β) (i : ι) :
    deleteRowCol (M.map f) i = (deleteRowCol M i).map f := (rfl)

/-- Any principal deletion `PaperLib.Matrix.deleteRowCol M i` of a symmetric matrix `M` is
symmetric. -/
theorem IsSymm.deleteRowCol {M : _root_.Matrix ι ι α} (hM : M.IsSymm) (i : ι) :
    (deleteRowCol M i).IsSymm := by rw [_root_.Matrix.IsSymm, deleteRowCol_transpose, hM.eq]

/-- The principal submatrix $M^{(i, j)}$ obtained from $M \in M_\iota(\alpha)$ by deleting rows and
columns $i$ and $j$, indexed by $\{x : \iota \mid x \neq i \wedge x \neq j\}$. -/
def deletePairRowCol (M : _root_.Matrix ι ι α) (i j : ι) :
    _root_.Matrix {x : ι // x ≠ i ∧ x ≠ j} {x : ι // x ≠ i ∧ x ≠ j} α :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `PaperLib.Matrix.deletePairRowCol`. -/
theorem deletePairRowCol_def (M : _root_.Matrix ι ι α) (i j : ι) :
    deletePairRowCol M i j = M.submatrix Subtype.val Subtype.val := (rfl)

/-- Entrywise evaluation of `PaperLib.Matrix.deletePairRowCol`. -/
@[simp, grind =] theorem deletePairRowCol_apply (M : _root_.Matrix ι ι α) (i j : ι)
    (a b : {x : ι // x ≠ i ∧ x ≠ j}) : deletePairRowCol M i j a b = M a.1 b.1 := (rfl)

/-- `PaperLib.Matrix.deletePairRowCol` commutes with matrix transposition. -/
@[simp] theorem deletePairRowCol_transpose (M : _root_.Matrix ι ι α) (i j : ι) :
    (deletePairRowCol M i j)ᵀ = deletePairRowCol Mᵀ i j := (rfl)

/-- `PaperLib.Matrix.deletePairRowCol` commutes with entrywise maps `Matrix.map`. -/
theorem deletePairRowCol_map {β : Type*} (M : _root_.Matrix ι ι α) (f : α → β) (i j : ι) :
    deletePairRowCol (M.map f) i j = (deletePairRowCol M i j).map f := (rfl)

/-- Any pair-deleted principal submatrix `PaperLib.Matrix.deletePairRowCol M i j` of a symmetric
matrix is symmetric. -/
theorem IsSymm.deletePairRowCol {M : _root_.Matrix ι ι α} (hM : M.IsSymm) (i j : ι) :
    (deletePairRowCol M i j).IsSymm := by
  rw [_root_.Matrix.IsSymm, deletePairRowCol_transpose, hM.eq]

/-- Iterated row/column deletion `deleteRowCol (deleteRowCol M i) ⟨j, hji⟩` is obtained from
`deletePairRowCol M i j` by simultaneous reindexing along `deleteRowColDeleteRowColEquiv hji`. -/
theorem deleteRowCol_deleteRowCol_eq_submatrix (M : _root_.Matrix ι ι α) {i j : ι} (hji : j ≠ i) :
    deleteRowCol (deleteRowCol M i) ⟨j, hji⟩ =
      (deletePairRowCol M i j).submatrix
        (deleteRowColDeleteRowColEquiv hji) (deleteRowColDeleteRowColEquiv hji) := by ext; rfl

/-- `deletePairRowCol M i j` is obtained from `deletePairRowCol M j i` by reindexing along
`deletePairRowColCommEquiv i j`. -/
theorem deletePairRowCol_eq_submatrix_comm (M : _root_.Matrix ι ι α) (i j : ι) :
    deletePairRowCol M i j =
      (deletePairRowCol M j i).submatrix
        (deletePairRowColCommEquiv i j) (deletePairRowColCommEquiv i j) := by ext; rfl

private lemma submatrix_eq_reindex_symm {κ : Type*} (e : κ ≃ ι) (A : _root_.Matrix ι ι α) :
    A.submatrix e e = reindex e.symm e.symm A := rfl
end PrincipalDeletionsBasic

section PrincipalDeletionsRing
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
/-- Deleting row and column $i$ commutes with forming the characteristic matrix $X I - M$. -/
theorem charmatrix_deleteRowCol (M : _root_.Matrix ι ι R) (i : ι) :
    (deleteRowCol M i).charmatrix = deleteRowCol M.charmatrix i := by
  ext a b : 1
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, show a.1 ≠ b.1 from fun h ↦ hab (Subtype.ext h)]

/-- Deleting rows and columns $i, j$ commutes with forming `Matrix.charmatrix`. -/
theorem charmatrix_deletePairRowCol (M : _root_.Matrix ι ι R) (i j : ι) :
    (deletePairRowCol M i j).charmatrix = deletePairRowCol M.charmatrix i j := by
  ext a b : 1
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, show a.1 ≠ b.1 from fun h ↦ hab (Subtype.ext h)]

/-- Iterated row/column deletion has the same determinant as `deletePairRowCol M i j`. -/
theorem det_deleteRowCol_deleteRowCol (M : _root_.Matrix ι ι R) {i j : ι} (hji : j ≠ i) :
    (deleteRowCol (deleteRowCol M i) ⟨j, hji⟩).det = (deletePairRowCol M i j).det := by
  rw [deleteRowCol_deleteRowCol_eq_submatrix, submatrix_eq_reindex_symm, det_reindex_self]

/-- Pair row/column deletion is symmetric in $(i, j)$ at the level of determinants. -/
theorem det_deletePairRowCol_comm (M : _root_.Matrix ι ι R) (i j : ι) :
    (deletePairRowCol M i j).det = (deletePairRowCol M j i).det := by
  rw [deletePairRowCol_eq_submatrix_comm, submatrix_eq_reindex_symm, det_reindex_self]

/-- Iterated row/column deletion has the same characteristic polynomial as
`deletePairRowCol M i j`. -/
theorem charpoly_deleteRowCol_deleteRowCol (M : _root_.Matrix ι ι R) {i j : ι} (hji : j ≠ i) :
    (deleteRowCol (deleteRowCol M i) ⟨j, hji⟩).charpoly = (deletePairRowCol M i j).charpoly := by
  rw [deleteRowCol_deleteRowCol_eq_submatrix, submatrix_eq_reindex_symm, charpoly_reindex]

/-- Pair row/column deletion is symmetric in $(i, j)$ at the level of characteristic polynomials. -/
theorem charpoly_deletePairRowCol_comm (M : _root_.Matrix ι ι R) (i j : ι) :
    (deletePairRowCol M i j).charpoly = (deletePairRowCol M j i).charpoly := by
  rw [deletePairRowCol_eq_submatrix_comm, submatrix_eq_reindex_symm, charpoly_reindex]
end PrincipalDeletionsRing

/-! ### 3. The second immanant $d_2(M)$ and Merris's principal-minor expansion -/

section SecondImmanantChar
variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
/-- The class function $\chi_2(\sigma) = \mathrm{sgn}(\sigma)(\mathrm{fix}(\sigma) - 1) \in R$ on
`Equiv.Perm ι` defining the second immanant over a commutative ring $R$. -/
noncomputable def secondImmanantChar (σ : _root_.Equiv.Perm ι) : R := by
  classical exact (_root_.Equiv.Perm.sign σ : R) * ((σ.fixedPointCount : R) - 1)

/-- Definitional unfolding of `PaperLib.Matrix.secondImmanantChar`. -/
theorem secondImmanantChar_def (σ : _root_.Equiv.Perm ι) :
    secondImmanantChar R σ =
      by classical exact (_root_.Equiv.Perm.sign σ : R) * ((σ.fixedPointCount : R) - 1) := (rfl)

/-- Pointwise formula for `PaperLib.Matrix.secondImmanantChar` with decidable equality. -/
@[simp, grind =] theorem secondImmanantChar_apply [DecidableEq ι] (σ : _root_.Equiv.Perm ι) :
    secondImmanantChar R σ = (_root_.Equiv.Perm.sign σ : R) * ((σ.fixedPointCount : R) - 1) := by
  rw [secondImmanantChar_def]; convert rfl

/-- Evaluation of `PaperLib.Matrix.secondImmanantChar` at the identity permutation. -/
@[simp] theorem secondImmanantChar_one :
    secondImmanantChar R (1 : _root_.Equiv.Perm ι) = (Fintype.card ι : R) - 1 := by
  classical simp

/-- `PaperLib.Matrix.secondImmanantChar` is invariant under permutation inversion. -/
@[simp] theorem secondImmanantChar_inv (σ : _root_.Equiv.Perm ι) :
    secondImmanantChar R σ⁻¹ = secondImmanantChar R σ := by classical simp

/-- `PaperLib.Matrix.secondImmanantChar` is invariant under conjugation in `Equiv.Perm ι`. -/
theorem secondImmanantChar_conj (τ σ : _root_.Equiv.Perm ι) :
    secondImmanantChar R (τ * σ * τ⁻¹) = secondImmanantChar R σ := by
  classical
  have hs : _root_.Equiv.Perm.sign (τ * σ * τ⁻¹) = _root_.Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  rw [secondImmanantChar_apply, secondImmanantChar_apply, hs,
    _root_.Equiv.Perm.fixedPointCount_conj]

private theorem secondImmanantChar_permCongr {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (σ : _root_.Equiv.Perm κ) :
    secondImmanantChar R (e.permCongr σ) = secondImmanantChar R σ := by
  classical simp [_root_.Equiv.Perm.sign_permCongr]
end SecondImmanantChar

private theorem map_secondImmanantChar {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {ι : Type*} [Fintype ι] (σ : _root_.Equiv.Perm ι) :
    f (secondImmanantChar R σ) = secondImmanantChar S σ := by
  classical
  simp only [secondImmanantChar_apply, map_mul, map_sub, map_natCast, map_one, map_intCast]

section SecondImmanantBasic
variable {ι R : Type*} [Fintype ι] [CommRing R]
/-- Littlewood's **second immanant**
$d_2(M) = \sum_{\sigma \in \mathrm{Perm}(\iota)} \mathrm{sgn}(\sigma)(\mathrm{fix}(\sigma) - 1)
\prod_{i \in \iota} M_{\sigma(i), i}$ of a square matrix $M \in M_\iota(R)$. -/
noncomputable def secondImmanant (M : _root_.Matrix ι ι R) : R :=
  _root_.Matrix.immanant (secondImmanantChar R) M

/-- Definitional unfolding of `PaperLib.Matrix.secondImmanant` in terms of `Matrix.immanant`. -/
theorem secondImmanant_def (M : _root_.Matrix ι ι R) :
    secondImmanant M = _root_.Matrix.immanant (secondImmanantChar R) M := (rfl)

/-- Transpose invariance: $d_2(M^{\mathsf{T}}) = d_2(M)$. -/
@[simp] theorem secondImmanant_transpose (M : _root_.Matrix ι ι R) :
    secondImmanant Mᵀ = secondImmanant M := by
  rw [secondImmanant_def, _root_.Matrix.immanant_transpose]; simp [secondImmanant_def]

/-- On an empty index type $\iota$, $d_2(M) = -1$. -/
@[simp] theorem secondImmanant_isEmpty [IsEmpty ι] (M : _root_.Matrix ι ι R) :
    secondImmanant M = -1 := by
  rw [secondImmanant_def, _root_.Matrix.immanant_isEmpty, secondImmanantChar_one,
    Fintype.card_eq_zero, Nat.cast_zero, zero_sub]

/-- On any nonempty finite index type, $d_2(0) = 0$. -/
@[simp] theorem secondImmanant_zero [Nonempty ι] :
    secondImmanant (0 : _root_.Matrix ι ι R) = 0 := by
  rw [secondImmanant_def, _root_.Matrix.immanant_zero_right]

/-- Homogeneous scaling: $d_2(c M) = c^{|\iota|} d_2(M)$. -/
@[simp] theorem secondImmanant_smul (c : R) (M : _root_.Matrix ι ι R) :
    secondImmanant (c • M) = c ^ Fintype.card ι * secondImmanant M := by
  rw [secondImmanant_def, _root_.Matrix.immanant_smul_right, ← secondImmanant_def]
end SecondImmanantBasic

section SecondImmanantDecidable
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
/-- Column-indexed `Finset.univ` sum expansion of `PaperLib.Matrix.secondImmanant`. -/
theorem secondImmanant_eq_sum (M : _root_.Matrix ι ι R) :
    secondImmanant M =
      ∑ σ : _root_.Equiv.Perm ι, secondImmanantChar R σ * ∏ i : ι, M (σ i) i := by
  rw [secondImmanant_def, _root_.Matrix.immanant_eq_sum]

/-- Row-indexed `Finset.univ` sum expansion of `PaperLib.Matrix.secondImmanant`. -/
theorem secondImmanant_eq_sum_row (M : _root_.Matrix ι ι R) :
    secondImmanant M =
      ∑ σ : _root_.Equiv.Perm ι, secondImmanantChar R σ * ∏ s : ι, M s (σ s) := by
  rw [← secondImmanant_transpose, secondImmanant_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Diagonal evaluation: $d_2(\mathrm{diag}(d)) = (|\iota| - 1) \prod_{i \in \iota} d_i$. -/
@[simp] theorem secondImmanant_diagonal (d : ι → R) :
    secondImmanant (_root_.Matrix.diagonal d) = ((Fintype.card ι : R) - 1) * ∏ i : ι, d i := by
  rw [secondImmanant_def, _root_.Matrix.immanant_diagonal, secondImmanantChar_one]

/-- Identity-matrix evaluation: $d_2(I_\iota) = |\iota| - 1$. -/
@[simp] theorem secondImmanant_one :
    secondImmanant (1 : _root_.Matrix ι ι R) = (Fintype.card ι : R) - 1 := by
  rw [secondImmanant_def, _root_.Matrix.immanant_one, secondImmanantChar_one]

private theorem sum_stabilizer_sign_prod_eq_mul_det (M : _root_.Matrix ι ι R) (i : ι) :
    (∑ σ : _root_.Equiv.Perm ι,
        if σ i = i then (_root_.Equiv.Perm.sign σ : R) * ∏ j : ι, M (σ j) j else 0) =
      M i i * (deleteRowCol M i).det := by
  rw [← Finset.sum_filter, ← Finset.sum_coe_sort,
    ← _root_.Equiv.sum_comp (PaperLib.Equiv.Perm.filterStabilizerEquiv i).symm,
    _root_.Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hcoe : ((PaperLib.Equiv.Perm.filterStabilizerEquiv i).symm τ : _root_.Equiv.Perm ι) =
      _root_.Equiv.Perm.ofSubtype τ := rfl
  rw [hcoe, _root_.Equiv.Perm.sign_ofSubtype,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    _root_.Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ i)) τ (not_not.mpr rfl),
    PaperLib.Equiv.Perm.prod_erase_ofSubtype i τ fun a b ↦ M a b]
  simp only [deleteRowCol_apply]; ring

/-- **Merris's principal-minor expansion** for the second immanant over any commutative ring $R$:
$d_2(M) = \sum_{i \in \iota} M_{i, i} \det(M^{(i)}) - \det(M)$. -/
theorem secondImmanant_eq_sum_mul_det_sub_det (M : _root_.Matrix ι ι R) :
    secondImmanant M = (∑ i : ι, M i i * (deleteRowCol M i).det) - M.det := by
  have hfix : ∀ σ : _root_.Equiv.Perm ι,
      (σ.fixedPointCount : R) = ∑ i : ι, if σ i = i then (1 : R) else 0 := fun σ ↦ by
    rw [_root_.Equiv.Perm.fixedPointCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [secondImmanant_eq_sum]
  have hsplit :
      (∑ σ : _root_.Equiv.Perm ι, secondImmanantChar R σ * ∏ j : ι, M (σ j) j) =
        (∑ σ : _root_.Equiv.Perm ι, ∑ i : ι,
          if σ i = i then (_root_.Equiv.Perm.sign σ : R) * ∏ j : ι, M (σ j) j else 0) -
        (∑ σ : _root_.Equiv.Perm ι, (_root_.Equiv.Perm.sign σ : R) * ∏ j : ι, M (σ j) j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    set P : R := ∏ j : ι, M (σ j) j
    set s : R := (_root_.Equiv.Perm.sign σ : R)
    rw [secondImmanantChar_apply, hfix σ]
    have hsum : s * (∑ i : ι, if σ i = i then (1 : R) else 0) * P =
        ∑ i : ι, if σ i = i then s * P else 0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
    linear_combination hsum
  rw [hsplit, Finset.sum_comm, _root_.Matrix.det_apply']
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ sum_stabilizer_sign_prod_eq_mul_det M i
end SecondImmanantDecidable

section SecondImmanantMore
variable {ι R : Type*} [Fintype ι] [CommRing R]
/-- On a nonempty subsingleton index type $\iota$, $d_2(M) = 0$. -/
theorem secondImmanant_of_subsingleton [Subsingleton ι] [Nonempty ι] (M : _root_.Matrix ι ι R) :
    secondImmanant M = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let _ : Unique ι := uniqueOfSubsingleton i₀
  rw [secondImmanant_eq_sum, Fintype.sum_subsingleton _ 1, secondImmanantChar_one,
    Fintype.card_unique, Nat.cast_one, sub_self, zero_mul]

/-- If $|\iota| = 1$, then $d_2(M) = 0$. -/
theorem secondImmanant_of_card_eq_one (hcard : Fintype.card ι = 1) (M : _root_.Matrix ι ι R) :
    secondImmanant M = 0 := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact secondImmanant_of_subsingleton M

/-- Simultaneous row-and-column reindexing along a bijection $e : \kappa \simeq \iota$ preserves
`PaperLib.Matrix.secondImmanant`. -/
theorem secondImmanant_submatrix_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (M : _root_.Matrix ι ι R) : secondImmanant (M.submatrix e e) = secondImmanant M := by
  classical
  rw [secondImmanant_eq_sum, secondImmanant_eq_sum]
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans
    (_root_.Equiv.sum_comp e.permCongr fun τ ↦ secondImmanantChar R τ * ∏ i : ι, M (τ i) i)
  rw [← secondImmanantChar_permCongr R e σ]; congr 1
  refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans
    (_root_.Equiv.prod_comp e fun i ↦ M (e.permCongr σ i) i)
  simp [_root_.Equiv.permCongr_apply]

/-- Iterated row/column deletion preserves `PaperLib.Matrix.secondImmanant`. -/
theorem secondImmanant_deleteRowCol_deleteRowCol [DecidableEq ι] (M : _root_.Matrix ι ι R)
    {i j : ι} (hji : j ≠ i) :
    secondImmanant (deleteRowCol (deleteRowCol M i) ⟨j, hji⟩) =
      secondImmanant (deletePairRowCol M i j) := by
  rw [deleteRowCol_deleteRowCol_eq_submatrix, secondImmanant_submatrix_equiv]

/-- Pair row/column deletion is symmetric in $(i, j)$ under `PaperLib.Matrix.secondImmanant`. -/
theorem secondImmanant_deletePairRowCol_comm [DecidableEq ι] (M : _root_.Matrix ι ι R) (i j : ι) :
    secondImmanant (deletePairRowCol M i j) = secondImmanant (deletePairRowCol M j i) := by
  rw [deletePairRowCol_eq_submatrix_comm, secondImmanant_submatrix_equiv]
end SecondImmanantMore

/-- Canonical Specht-immanant identification on `Fin (n + 2)`: the second immanant equals the
Specht immanant associated to $((n + 1, 1))^{\mathsf{t}} = (2^1, 1^n)$. -/
@[simp] theorem secondImmanant_eq_spechtImmanant {n : ℕ} {R : Type*} [CommRing R]
    (M : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    secondImmanant M =
      _root_.Matrix.spechtImmanant (TauCeti.Nat.Partition.singletonSecondRow n).conjugate M := by
  rw [secondImmanant_eq_sum, _root_.Matrix.spechtImmanant_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [secondImmanantChar_apply, PaperLib.spechtChar_conjugate_singletonSecondRow]
  push_cast; rfl

end PaperLib.Matrix

namespace PaperLib.RingHom

/-- Ring homomorphisms commute with `PaperLib.Matrix.secondImmanant`. -/
theorem map_secondImmanant {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]
    (f : _root_.RingHom R S) (M : _root_.Matrix ι ι R) :
    f (Matrix.secondImmanant M) = Matrix.secondImmanant (M.map f) := by
  classical
  rw [Matrix.secondImmanant_eq_sum, Matrix.secondImmanant_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, Matrix.map_secondImmanantChar, map_prod]; rfl

end PaperLib.RingHom

/-! ### 4. Immanantal polynomials, second immanantal polynomial, and Jacobi derivative formulas -/

namespace PaperLib.Matrix
open _root_.Matrix _root_.Polynomial

section ImmanantPolyDefs
variable {ι R : Type*} [Fintype ι] [CommRing R]
/-- The **$\chi$-immanantal polynomial** $P_\chi(M; X) = \mathrm{Imm}_{C \circ \chi}(X I_\iota - M)$
of $M \in M_\iota(R)$ associated to a weight function $\chi : \mathrm{Perm}(\iota) \to R$. -/
noncomputable def immanantPoly (χ : _root_.Equiv.Perm ι → R) (M : _root_.Matrix ι ι R) : R[X] := by
  classical exact _root_.Matrix.immanant (fun σ ↦ _root_.Polynomial.C (χ σ)) M.charmatrix

/-- The **second immanantal polynomial** $d_2(X I_\iota - M) \in R[X]$ of $M \in M_\iota(R)$. -/
noncomputable def secondImmanantPoly (M : _root_.Matrix ι ι R) : R[X] := by
  classical exact secondImmanant M.charmatrix
end ImmanantPolyDefs

section ImmanantPolyDecidable
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
/-- Definitional unfolding of `PaperLib.Matrix.immanantPoly` when `[DecidableEq ι]` is
available. -/
theorem immanantPoly_def (χ : _root_.Equiv.Perm ι → R) (M : _root_.Matrix ι ι R) :
    immanantPoly χ M =
      _root_.Matrix.immanant (fun σ ↦ _root_.Polynomial.C (χ σ)) M.charmatrix := by
  rw [immanantPoly, _root_.Matrix.immanant_eq_sum, _root_.Matrix.immanant_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases h : σ i = i <;> simp [_root_.Matrix.charmatrix, _root_.Matrix.diagonal, h]

/-- Evaluating `immanantPoly χ M` at $x \in R$ recovers $\mathrm{Imm}_\chi(x I_\iota - M)$. -/
theorem eval_immanantPoly (χ : _root_.Equiv.Perm ι → R) (M : _root_.Matrix ι ι R) (x : R) :
    (immanantPoly χ M).eval x = _root_.Matrix.immanant χ (_root_.Matrix.scalar ι x - M) := by
  rw [immanantPoly_def, _root_.Matrix.immanant_eq_sum, _root_.Matrix.immanant_eq_sum,
    _root_.Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, _root_.Polynomial.eval_prod]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases h : σ i = i <;> simp [h]

/-- At the constant-one weight $\chi = 1$, `immanantPoly` is the permanent of `M.charmatrix`. -/
@[simp] theorem immanantPoly_const_one (M : _root_.Matrix ι ι R) :
    immanantPoly (fun _ ↦ (1 : R)) M = M.charmatrix.permanent := by
  rw [immanantPoly_def]; simp only [map_one, _root_.Matrix.immanant_const_one_eq_permanent]

/-- At the sign character $\chi = \mathrm{sgn}$, `immanantPoly` equals `M.charpoly`. -/
@[simp] theorem immanantPoly_sign (M : _root_.Matrix ι ι R) :
    immanantPoly (fun σ ↦ (_root_.Equiv.Perm.sign σ : R)) M = M.charpoly := by
  rw [immanantPoly_def, _root_.Matrix.charpoly]
  have hsign : (fun σ : _root_.Equiv.Perm ι ↦ _root_.Polynomial.C (_root_.Equiv.Perm.sign σ : R)) =
      fun σ ↦ (_root_.Equiv.Perm.sign σ : R[X]) := funext fun σ ↦ by simp
  rw [hsign, _root_.Matrix.immanant_sign_eq_det]

/-- Definitional unfolding of `PaperLib.Matrix.secondImmanantPoly` when `[DecidableEq ι]` is
available. -/
theorem secondImmanantPoly_def (M : _root_.Matrix ι ι R) :
    secondImmanantPoly M = secondImmanant M.charmatrix := by
  rw [secondImmanantPoly, secondImmanant_eq_sum, secondImmanant_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases h : σ i = i <;> simp [_root_.Matrix.charmatrix, _root_.Matrix.diagonal, h]

/-- On a diagonal matrix `Matrix.diagonal d`,
`secondImmanantPoly (Matrix.diagonal d) = (|ι| - 1) * ∏ i, (X - C (d i))`. -/
theorem secondImmanantPoly_diagonal (d : ι → R) :
    secondImmanantPoly (_root_.Matrix.diagonal d) =
      ((Fintype.card ι : R[X]) - 1) * ∏ i : ι, (X - C (d i)) := by
  rw [secondImmanantPoly_def, charmatrix_diagonal, secondImmanant_diagonal]

/-- **Merris polynomial expansion** of `secondImmanantPoly M` in terms of `M.charpoly` and the
deleted characteristic polynomials `(deleteRowCol M i).charpoly`. -/
theorem secondImmanantPoly_eq_sum_mul_charpoly_sub_charpoly (M : _root_.Matrix ι ι R) :
    secondImmanantPoly M =
      (∑ i : ι, (X - C (M i i)) * (deleteRowCol M i).charpoly) - M.charpoly := by
  rw [secondImmanantPoly_def, secondImmanant_eq_sum_mul_det_sub_det, _root_.Matrix.charpoly]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [charmatrix_apply_eq, ← charmatrix_deleteRowCol, _root_.Matrix.charpoly]
end ImmanantPolyDecidable

section ImmanantPolyBasic
variable {ι R : Type*} [Fintype ι] [CommRing R]
/-- `secondImmanantPoly M` coincides with `immanantPoly (secondImmanantChar R) M`. -/
theorem secondImmanantPoly_eq_immanantPoly (M : _root_.Matrix ι ι R) :
    secondImmanantPoly M = immanantPoly (secondImmanantChar R) M := by
  classical
  rw [secondImmanantPoly_def, immanantPoly_def, secondImmanant_def]
  exact congrArg (_root_.Matrix.immanant · M.charmatrix)
    (funext fun σ ↦ (map_secondImmanantChar (_root_.Polynomial.C (R := R)) σ).symm)

/-- Evaluating `secondImmanantPoly M` at $x \in R$ gives
`secondImmanant (Matrix.scalar ι x - M)`. -/
theorem eval_secondImmanantPoly [DecidableEq ι] (M : _root_.Matrix ι ι R) (x : R) :
    (secondImmanantPoly M).eval x = secondImmanant (_root_.Matrix.scalar ι x - M) := by
  rw [secondImmanantPoly_eq_immanantPoly, eval_immanantPoly, secondImmanant_def]

/-- Transpose invariance of `PaperLib.Matrix.secondImmanantPoly`. -/
@[simp] theorem secondImmanantPoly_transpose (M : _root_.Matrix ι ι R) :
    secondImmanantPoly Mᵀ = secondImmanantPoly M := by
  classical
  rw [secondImmanantPoly_def, secondImmanantPoly_def, charmatrix_transpose,
    secondImmanant_transpose]

/-- Simultaneous bijection reindexing preserves `PaperLib.Matrix.secondImmanantPoly`. -/
theorem secondImmanantPoly_submatrix_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (M : _root_.Matrix ι ι R) : secondImmanantPoly (M.submatrix e e) = secondImmanantPoly M := by
  classical
  rw [secondImmanantPoly_def, secondImmanantPoly_def, submatrix_eq_reindex_symm,
    charmatrix_reindex, reindex_apply, _root_.Equiv.symm_symm, secondImmanant_submatrix_equiv]

/-- `PaperLib.Matrix.secondImmanantPoly` commutes with coefficient base change
`Polynomial.map f`. -/
theorem map_secondImmanantPoly {S : Type*} [CommRing S] (f : R →+* S) (M : _root_.Matrix ι ι R) :
    (secondImmanantPoly M).map f = secondImmanantPoly (M.map f) := by
  classical
  rw [secondImmanantPoly_def, secondImmanantPoly_def, charmatrix_map,
    ← _root_.Polynomial.coe_mapRingHom, PaperLib.RingHom.map_secondImmanant]

/-- On an empty index type $\iota$, `secondImmanantPoly M = -1`. -/
@[simp] theorem secondImmanantPoly_isEmpty [IsEmpty ι] (M : _root_.Matrix ι ι R) :
    secondImmanantPoly M = -1 := by
  classical rw [secondImmanantPoly_def, secondImmanant_isEmpty]

/-- On a nonempty subsingleton index type $\iota$, `secondImmanantPoly M = 0`. -/
theorem secondImmanantPoly_of_subsingleton [Subsingleton ι] [Nonempty ι]
    (M : _root_.Matrix ι ι R) : secondImmanantPoly M = 0 := by
  classical rw [secondImmanantPoly_def, secondImmanant_of_subsingleton]

/-- For the zero matrix $0 \in M_\iota(R)$,
`secondImmanantPoly (0 : Matrix ι ι R) = (|ι| - 1) * X ^ |ι|`. -/
@[simp] theorem secondImmanantPoly_zero :
    secondImmanantPoly (0 : _root_.Matrix ι ι R) =
      ((Fintype.card ι : R[X]) - 1) * X ^ Fintype.card ι := by
  classical rw [← _root_.Matrix.diagonal_zero, secondImmanantPoly_diagonal]; simp

/-- For every $M \in M_\iota(R)$, `(secondImmanantPoly M).natDegree ≤ Fintype.card ι`. -/
theorem natDegree_secondImmanantPoly_le (M : _root_.Matrix ι ι R) :
    (secondImmanantPoly M).natDegree ≤ Fintype.card ι := by
  nontriviality R; classical
  rw [secondImmanantPoly_eq_sum_mul_charpoly_sub_charpoly]
  refine (_root_.Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine _root_.Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    have hcard := PaperLib.Equiv.Perm.card_subtype_ne_add_one i
    refine (_root_.Polynomial.natDegree_mul_le (p := X - C (M i i))
      (q := (deleteRowCol M i).charpoly)).trans ?_
    rw [_root_.Polynomial.natDegree_X_sub_C, _root_.Matrix.charpoly_natDegree_eq_dim]; omega
  · rw [_root_.Matrix.charpoly_natDegree_eq_dim]

/-- The coefficient of $X^{|\iota|}$ in `secondImmanantPoly M` equals $|\iota| - 1 \in R$. -/
theorem coeff_secondImmanantPoly_card (M : _root_.Matrix ι ι R) :
    (secondImmanantPoly M).coeff (Fintype.card ι) = (Fintype.card ι : R) - 1 := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | _hne
  · rw [secondImmanantPoly_isEmpty, Fintype.card_eq_zero]; simp
  · rw [secondImmanantPoly_eq_sum_mul_charpoly_sub_charpoly, _root_.Polynomial.coeff_sub,
      _root_.Polynomial.finsetSum_coeff]
    have hterm : ∀ i : ι,
        ((X - C (M i i)) * (deleteRowCol M i).charpoly).coeff (Fintype.card ι) = 1 :=
      fun i ↦ by
        nontriviality R
        have hcard := PaperLib.Equiv.Perm.card_subtype_ne_add_one i
        have hmon1 : (X - C (M i i)).Monic := _root_.Polynomial.monic_X_sub_C (M i i)
        have hmon2 : (deleteRowCol M i).charpoly.Monic := _root_.Matrix.charpoly_monic _
        have hdeg :
            ((X - C (M i i)) * (deleteRowCol M i).charpoly).natDegree = Fintype.card ι := by
          rw [hmon1.natDegree_mul hmon2, _root_.Polynomial.natDegree_X_sub_C,
            _root_.Matrix.charpoly_natDegree_eq_dim, add_comm, hcard]
        rw [← hdeg]; exact (hmon1.mul hmon2).leadingCoeff
    have hchar : M.charpoly.coeff (Fintype.card ι) = 1 := by
      nontriviality R
      rw [← _root_.Matrix.charpoly_natDegree_eq_dim M]
      exact (_root_.Matrix.charpoly_monic M).leadingCoeff
    simp [hterm, hchar]

/-- Whenever $(|\iota| : R) - 1 \neq 0$, `secondImmanantPoly M` is nonzero. -/
theorem secondImmanantPoly_ne_zero (M : _root_.Matrix ι ι R)
    (hcard : ((Fintype.card ι : R) - 1) ≠ 0) : secondImmanantPoly M ≠ 0 := by
  intro h0; apply hcard; rw [← coeff_secondImmanantPoly_card M, h0, coeff_zero]

/-- Whenever $(|\iota| : R) - 1 \neq 0$, `secondImmanantPoly M` has `natDegree` equal to
`Fintype.card ι`. -/
theorem natDegree_secondImmanantPoly_eq_card (M : _root_.Matrix ι ι R)
    (hcard : ((Fintype.card ι : R) - 1) ≠ 0) :
    (secondImmanantPoly M).natDegree = Fintype.card ι :=
  le_antisymm (natDegree_secondImmanantPoly_le M)
    (_root_.Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_secondImmanantPoly_card]))

/-- Whenever $(|\iota| : R) - 1 \neq 0$, `secondImmanantPoly M` has `degree` equal to
`(Fintype.card ι : WithBot ℕ)`. -/
theorem degree_secondImmanantPoly_eq_card (M : _root_.Matrix ι ι R)
    (hcard : ((Fintype.card ι : R) - 1) ≠ 0) :
    (secondImmanantPoly M).degree = Fintype.card ι := by
  rw [_root_.Polynomial.degree_eq_natDegree (secondImmanantPoly_ne_zero M hcard),
    natDegree_secondImmanantPoly_eq_card M hcard]

/-- Over a characteristic-zero commutative ring, `(secondImmanantPoly M).natDegree = Fintype.card ι`
whenever $2 \le |\iota|$. -/
theorem natDegree_secondImmanantPoly_eq_card_of_two_le [CharZero R]
    (M : _root_.Matrix ι ι R) (h2 : 2 ≤ Fintype.card ι) :
    (secondImmanantPoly M).natDegree = Fintype.card ι := by
  refine natDegree_secondImmanantPoly_eq_card M ?_
  rw [sub_ne_zero, ← Nat.cast_one]; exact (Nat.cast_injective (R := R)).ne (by omega)
end ImmanantPolyBasic

section JacobiDerivative
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
/-- **Master Jacobi-type derivative identity for immanantal polynomials**: differentiating
`immanantPoly χ M` sums the restricted-weight immanantal polynomials of `deleteRowCol M u` over
all $u \in \iota$. -/
theorem derivative_immanantPoly_eq_sum (χ : _root_.Equiv.Perm ι → R) (M : _root_.Matrix ι ι R) :
    _root_.Polynomial.derivative (immanantPoly χ M) =
      ∑ u : ι, immanantPoly (fun τ ↦ χ (_root_.Equiv.Perm.ofSubtype τ)) (deleteRowCol M u) := by
  rw [immanantPoly_def, _root_.Matrix.immanant_eq_sum, _root_.Polynomial.derivative_sum]
  have hterm : ∀ σ : _root_.Equiv.Perm ι,
      _root_.Polynomial.derivative (C (χ σ) * ∏ v : ι, M.charmatrix (σ v) v) =
        ∑ u : ι, if σ u = u then
          C (χ σ) * ∏ v ∈ Finset.univ.erase u, M.charmatrix (σ v) v
        else 0 := fun σ ↦ by
    rw [_root_.Polynomial.derivative_C_mul, _root_.Polynomial.derivative_prod_finset,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    set P : R[X] := ∏ v ∈ Finset.univ.erase u, M.charmatrix (σ v) v
    by_cases hσu : σ u = u
    · have hd : _root_.Polynomial.derivative (M.charmatrix (σ u) u) = 1 := by
        rw [hσu, charmatrix_apply_eq, map_sub, _root_.Polynomial.derivative_X,
          _root_.Polynomial.derivative_C, sub_zero]
      rw [ite_eq_left hσu, hd, mul_one]
    · have hd : _root_.Polynomial.derivative (M.charmatrix (σ u) u) = 0 := by
        rw [charmatrix_apply_ne _ _ _ hσu, map_neg, _root_.Polynomial.derivative_C, neg_zero]
      rw [ite_eq_right hσu, hd, mul_zero, mul_zero]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_coe_sort,
    ← _root_.Equiv.sum_comp (PaperLib.Equiv.Perm.filterStabilizerEquiv u).symm, immanantPoly_def,
    _root_.Matrix.immanant_eq_sum, charmatrix_deleteRowCol]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hcoe : ((PaperLib.Equiv.Perm.filterStabilizerEquiv u).symm τ : _root_.Equiv.Perm ι) =
      _root_.Equiv.Perm.ofSubtype τ := rfl
  rw [hcoe, PaperLib.Equiv.Perm.prod_erase_ofSubtype u τ fun a b ↦ M.charmatrix a b]
  rfl

/-- **Jacobi's derivative identity** in `deleteRowCol` form: the formal derivative of `M.charpoly`
equals the sum of `(deleteRowCol M u).charpoly` over all $u \in \iota$. -/
theorem derivative_charpoly_eq_sum (M : _root_.Matrix ι ι R) :
    _root_.Polynomial.derivative M.charpoly = ∑ u : ι, (deleteRowCol M u).charpoly := by
  rw [← immanantPoly_sign, derivative_immanantPoly_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsign : (fun τ : _root_.Equiv.Perm {x : ι // x ≠ u} ↦
      (_root_.Equiv.Perm.sign (_root_.Equiv.Perm.ofSubtype τ) : R)) =
      fun τ ↦ (_root_.Equiv.Perm.sign τ : R) :=
    funext fun τ ↦ by rw [_root_.Equiv.Perm.sign_ofSubtype]
  rw [hsign, immanantPoly_sign]

/-- **Derivative identity for the second immanantal polynomial**:
$\frac{\mathrm{d}}{\mathrm{d}X} D_2(M; X) = \sum_{u \in \iota} \bigl(\chi_{M^{(u)}}(X) +
D_2(M^{(u)}; X)\bigr)$. -/
theorem derivative_secondImmanantPoly_eq_sum (M : _root_.Matrix ι ι R) :
    _root_.Polynomial.derivative (secondImmanantPoly M) =
      ∑ u : ι, ((deleteRowCol M u).charpoly + secondImmanantPoly (deleteRowCol M u)) := by
  rw [secondImmanantPoly_eq_immanantPoly, derivative_immanantPoly_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hchar : (fun σ : _root_.Equiv.Perm {x : ι // x ≠ u} ↦
      C (secondImmanantChar R (_root_.Equiv.Perm.ofSubtype σ))) =
      (fun σ ↦ C (_root_.Equiv.Perm.sign σ : R)) + (fun σ ↦ C (secondImmanantChar R σ)) := by
    funext σ
    rw [Pi.add_apply, ← map_add, secondImmanantChar_apply, secondImmanantChar_apply,
      _root_.Equiv.Perm.sign_ofSubtype, PaperLib.Equiv.Perm.fixedPointCount_ofSubtype]
    congr 1; push_cast; ring
  rw [immanantPoly_def, hchar, _root_.Matrix.immanant_add_left, ← immanantPoly_def,
    ← immanantPoly_def, immanantPoly_sign, ← secondImmanantPoly_eq_immanantPoly]

/-- Characteristic-matrix form of `PaperLib.Matrix.derivative_secondImmanantPoly_eq_sum`. -/
theorem derivative_secondImmanantPoly_eq_sum_charmatrix (M : _root_.Matrix ι ι R) :
    _root_.Polynomial.derivative (secondImmanantPoly M) =
      ∑ u : ι, ((deleteRowCol M.charmatrix u).det +
        secondImmanant (deleteRowCol M.charmatrix u)) := by
  rw [derivative_secondImmanantPoly_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [_root_.Matrix.charpoly, secondImmanantPoly_def, charmatrix_deleteRowCol]
end JacobiDerivative

end PaperLib.Matrix

/-! ### 5. Singular shifted Euler differential operator on `Polynomial R` -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section EulerShiftSemiring
variable {R : Type*} [Semiring R]
/-- The **shifted Euler differential operator** $\mathcal{E}_c(p) = c \cdot p + X p'$ on
`Polynomial R`. -/
noncomputable def eulerShiftOp (c : R) (p : R[X]) : R[X] :=
  c • p + _root_.Polynomial.X * _root_.Polynomial.derivative p

/-- Definitional unfolding of `PaperLib.Polynomial.eulerShiftOp`. -/
theorem eulerShiftOp_def (c : R) (p : R[X]) :
    eulerShiftOp c p = c • p + _root_.Polynomial.X * _root_.Polynomial.derivative p := (rfl)

/-- Monomial eigenvalue formula: `[X^k] (eulerShiftOp c p) = (c + k) * p.coeff k`. -/
@[simp, grind =] theorem coeff_eulerShiftOp (c : R) (p : R[X]) (k : ℕ) :
    (eulerShiftOp c p).coeff k = (c + (k : R)) * p.coeff k := by
  rw [eulerShiftOp_def, coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  cases k with
  | zero => rw [coeff_X_mul_zero, add_zero, Nat.cast_zero, add_zero]
  | succ m =>
    rw [coeff_X_mul, coeff_derivative, ← Nat.cast_add_one,
      ← (Nat.cast_commute (m + 1) (p.coeff (m + 1))).eq, add_mul]

/-- Annihilation of the zero polynomial under `PaperLib.Polynomial.eulerShiftOp`. -/
@[simp] theorem eulerShiftOp_zero (c : R) : eulerShiftOp c (0 : R[X]) = 0 := by
  simp [eulerShiftOp_def]

/-- Additivity of `PaperLib.Polynomial.eulerShiftOp` in $p \in R[X]$. -/
theorem eulerShiftOp_add (c : R) (p q : R[X]) :
    eulerShiftOp c (p + q) = eulerShiftOp c p + eulerShiftOp c q := by ext k; simp [mul_add]

/-- Evaluating `eulerShiftOp c p` at $0$ yields $c \cdot p(0)$. -/
theorem eval_zero_eulerShiftOp (c : R) (p : R[X]) :
    (eulerShiftOp c p).eval 0 = c * p.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_eulerShiftOp, Nat.cast_zero,
    add_zero]
end EulerShiftSemiring

/-- Over a commutative semiring $R$, `PaperLib.Polynomial.eulerShiftOp c` commutes with scalar
multiplication by $a \in R$. -/
theorem eulerShiftOp_smul {R : Type*} [CommSemiring R] (a c : R) (p : R[X]) :
    eulerShiftOp c (a • p) = a • eulerShiftOp c p := by
  ext k; simp only [coeff_eulerShiftOp, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; ring

section EulerShiftKernel
variable {R : Type*} [CommRing R]
/-- Singular resonant kernel witness: at shift $c = -d$, the monomial $X^d$ lies in the kernel of
`PaperLib.Polynomial.eulerShiftOp (-(d : R))`. -/
@[simp] theorem eulerShiftOp_X_pow_neg_natCast (d : ℕ) :
    eulerShiftOp (-(d : R)) (_root_.Polynomial.X ^ d : R[X]) = 0 := by
  ext k; rw [coeff_eulerShiftOp, coeff_zero, coeff_X_pow]
  split_ifs with hkd
  · subst hkd; rw [neg_add_cancel, zero_mul]
  · rw [mul_zero]

/-- Over any nontrivial commutative ring $R$ and for every $d \in \mathbb{N}$, there exists a
nonzero polynomial $p \in R[X]$ annihilated by `PaperLib.Polynomial.eulerShiftOp (-(d : R))`. -/
theorem exists_ne_zero_eulerShiftOp_neg_natCast_eq_zero [Nontrivial R] (d : ℕ) :
    ∃ p : R[X], p ≠ 0 ∧ eulerShiftOp (-(d : R)) p = 0 :=
  ⟨_root_.Polynomial.X ^ d, (monic_X_pow d).ne_zero, eulerShiftOp_X_pow_neg_natCast d⟩
end EulerShiftKernel

/-- Over a ring without zero divisors, if $\mathcal{E}_c(p) = \mathcal{E}_c(q)$ and
$c + k \neq 0$, then $p$ and $q$ have the same degree-$k$ coefficient. -/
theorem coeff_eq_of_eulerShiftOp_eq {R : Type*} [Ring R] [NoZeroDivisors R]
    {c : R} {p q : R[X]} {k : ℕ} (hc : c + (k : R) ≠ 0)
    (h : eulerShiftOp c p = eulerShiftOp c q) : p.coeff k = q.coeff k := by
  have hk := congrArg (fun r ↦ r.coeff k) h
  rw [coeff_eulerShiftOp, coeff_eulerShiftOp] at hk
  exact mul_left_cancel₀ hc hk

section EulerShiftField
variable {K : Type*} [Field K]
/-- Over a field $K$, whenever $c + k \neq 0$, the $k$-th coefficient of $p \in K[X]$ is recovered
by dividing `[X^k] (eulerShiftOp c p)` by $c + k$. -/
theorem coeff_eq_div_of_eulerShiftOp {c : K} (p : K[X]) {k : ℕ} (hc : c + (k : K) ≠ 0) :
    p.coeff k = (eulerShiftOp c p).coeff k / (c + (k : K)) := by
  rw [coeff_eulerShiftOp, mul_div_cancel_left₀ _ hc]

/-- Candidate inverse operator $\mathcal{I}_c(F) = \sum_{k \in \mathrm{supp}(F)} \frac{F_k}{c + k}
X^k$ to `PaperLib.Polynomial.eulerShiftOp c` over a field $K$. -/
noncomputable def invEulerShiftOp (c : K) (F : K[X]) : K[X] :=
  ∑ k ∈ F.support, _root_.Polynomial.monomial k (F.coeff k / (c + (k : K)))

/-- Definitional unfolding of `PaperLib.Polynomial.invEulerShiftOp`. -/
theorem invEulerShiftOp_def (c : K) (F : K[X]) :
    invEulerShiftOp c F =
      ∑ k ∈ F.support, _root_.Polynomial.monomial k (F.coeff k / (c + (k : K))) := (rfl)

/-- Coefficient formula for `PaperLib.Polynomial.invEulerShiftOp`. -/
@[simp, grind =] theorem coeff_invEulerShiftOp (c : K) (F : K[X]) (k : ℕ) :
    (invEulerShiftOp c F).coeff k = F.coeff k / (c + (k : K)) := by
  rw [invEulerShiftOp_def, finsetSum_coeff]
  by_cases hk : k ∈ F.support
  · rw [Finset.sum_eq_single k]
    · simp
    · exact fun j _ hjk ↦ by rw [coeff_monomial_apply, ite_eq_right hjk]
    · exact fun h ↦ False.elim (h hk)
  · rw [notMem_support_iff.mp hk, zero_div]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    rw [coeff_monomial_apply, ite_eq_right hjk]

/-- Left-inverse reconstruction law: if $c + k \neq 0$ for all $k \le \deg(p)$, then
`invEulerShiftOp c (eulerShiftOp c p) = p`. -/
theorem invEulerShiftOp_eulerShiftOp {c : K} {p : K[X]}
    (hc : ∀ k ≤ p.natDegree, c + (k : K) ≠ 0) : invEulerShiftOp c (eulerShiftOp c p) = p := by
  ext k; rw [coeff_invEulerShiftOp, coeff_eulerShiftOp]
  rcases le_or_gt k p.natDegree with hk | hk
  · exact mul_div_cancel_left₀ (p.coeff k) (hc k hk)
  · rw [coeff_eq_zero_of_natDegree_lt hk, mul_zero, zero_div]

/-- Right-inverse reconstruction law: if $c + k \neq 0$ for all $k \le \deg(F)$, then
`eulerShiftOp c (invEulerShiftOp c F) = F`. -/
theorem eulerShiftOp_invEulerShiftOp {c : K} {F : K[X]}
    (hc : ∀ k ≤ F.natDegree, c + (k : K) ≠ 0) : eulerShiftOp c (invEulerShiftOp c F) = F := by
  ext k; rw [coeff_eulerShiftOp, coeff_invEulerShiftOp]
  rcases le_or_gt k F.natDegree with hk | hk
  · exact mul_div_cancel₀ (F.coeff k) (hc k hk)
  · rw [coeff_eq_zero_of_natDegree_lt hk, zero_div, mul_zero]

/-- Injectivity of `PaperLib.Polynomial.eulerShiftOp c` over a field $K$ when $c + k \neq 0$ for
all $k \in \mathbb{N}$. -/
theorem eq_of_eulerShiftOp_eq {c : K} {p q : K[X]} (hc : ∀ k : ℕ, c + (k : K) ≠ 0)
    (h : eulerShiftOp c p = eulerShiftOp c q) : p = q := by
  rw [← invEulerShiftOp_eulerShiftOp (p := p) (fun k _ ↦ hc k), h,
    invEulerShiftOp_eulerShiftOp (p := q) (fun k _ ↦ hc k)]

/-- Over a characteristic-zero field $K$, when $n < m$ in $\mathbb{N}$ and $c = m - n$, the shift
$c + k$ is nonzero for every $k \in \mathbb{N}$, so `invEulerShiftOp` inverts `eulerShiftOp` on all
of `K[X]`. -/
theorem invEulerShiftOp_eulerShiftOp_sub_natCast [CharZero K] {n m : ℕ} (hnm : n < m)
    (p : K[X]) :
    invEulerShiftOp ((m : K) - (n : K)) (eulerShiftOp ((m : K) - (n : K)) p) = p := by
  refine invEulerShiftOp_eulerShiftOp fun k _ ↦ ?_
  have hne : ((m + k : ℕ) : K) ≠ (n : K) := (Nat.cast_injective (R := K)).ne (by omega)
  rw [sub_add_eq_add_sub, ← Nat.cast_add]; exact sub_ne_zero.mpr hne

/-- Over a characteristic-zero field $K$, when $n < m$ in $\mathbb{N}$,
`PaperLib.Polynomial.eulerShiftOp ((m : K) - (n : K))` is injective on `K[X]`. -/
theorem eq_of_eulerShiftOp_sub_natCast_eq [CharZero K] {n m : ℕ} (hnm : n < m) {p q : K[X]}
    (h : eulerShiftOp ((m : K) - (n : K)) p = eulerShiftOp ((m : K) - (n : K)) q) : p = q := by
  rw [← invEulerShiftOp_eulerShiftOp_sub_natCast hnm p, h,
    invEulerShiftOp_eulerShiftOp_sub_natCast hnm q]
end EulerShiftField

end PaperLib.Polynomial

/-! ### 6. Concrete $3 \times 3$ integer benchmark separating $\det$, $d_2$, and $\mathrm{perm}$ -/

namespace PaperLib.Matrix
open _root_.Matrix _root_.Polynomial

/-- The symmetric $3 \times 3$ tridiagonal integer matrix with $1$ on the main, super-, and
sub-diagonals and $0$ at the $(0, 2)$ and $(2, 0)$ corners, separating `Matrix.det`,
`PaperLib.Matrix.secondImmanant`, and `Matrix.permanent`. -/
@[expose] def secondImmanantBenchmark3 : _root_.Matrix (Fin 3) (Fin 3) ℤ :=
  _root_.Matrix.of fun i j ↦ if (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) then 0 else 1

/-- $\det(T) = -1$ for `PaperLib.Matrix.secondImmanantBenchmark3`. -/
theorem det_secondImmanantBenchmark3 : secondImmanantBenchmark3.det = -1 := by
  rw [_root_.Matrix.det_apply']; decide

/-- $d_2(T) = 2$ for `PaperLib.Matrix.secondImmanantBenchmark3`. -/
theorem secondImmanant_secondImmanantBenchmark3 :
    secondImmanant secondImmanantBenchmark3 = 2 := by
  rw [secondImmanant_eq_sum]
  simp only [secondImmanantChar_apply, _root_.Equiv.Perm.fixedPointCount_eq_card_filter]; decide

/-- $\mathrm{perm}(T) = 3$ for `PaperLib.Matrix.secondImmanantBenchmark3`. -/
theorem permanent_secondImmanantBenchmark3 :
    secondImmanantBenchmark3.permanent = 3 := by
  rw [_root_.Matrix.permanent]; decide

/-- On `PaperLib.Matrix.secondImmanantBenchmark3`, $\det(T) \neq d_2(T)$. -/
theorem det_ne_secondImmanant_secondImmanantBenchmark3 :
    secondImmanantBenchmark3.det ≠ secondImmanant secondImmanantBenchmark3 := by
  rw [det_secondImmanantBenchmark3, secondImmanant_secondImmanantBenchmark3]; decide

/-- On `PaperLib.Matrix.secondImmanantBenchmark3`, $d_2(T) \neq \mathrm{perm}(T)$. -/
theorem secondImmanant_ne_permanent_secondImmanantBenchmark3 :
    secondImmanant secondImmanantBenchmark3 ≠ secondImmanantBenchmark3.permanent := by
  rw [secondImmanant_secondImmanantBenchmark3, permanent_secondImmanantBenchmark3]; decide

/-- On `PaperLib.Matrix.secondImmanantBenchmark3`, $\det(T) \neq \mathrm{perm}(T)$. -/
theorem det_ne_permanent_secondImmanantBenchmark3 :
    secondImmanantBenchmark3.det ≠ secondImmanantBenchmark3.permanent := by
  rw [det_secondImmanantBenchmark3, permanent_secondImmanantBenchmark3]; decide

/-- Characteristic polynomial of `PaperLib.Matrix.secondImmanantBenchmark3`:
$\chi_T(X) = X^3 - 3 X^2 + X + 1$. -/
theorem charpoly_secondImmanantBenchmark3 :
    secondImmanantBenchmark3.charpoly = X ^ 3 - 3 * X ^ 2 + X + 1 := by
  rw [_root_.Matrix.charpoly, _root_.Matrix.det_fin_three]
  simp only [charmatrix, scalar_apply, _root_.RingHom.mapMatrix_apply, _root_.Matrix.sub_apply,
    diagonal_apply, map_apply, secondImmanantBenchmark3, of_apply, Fin.isValue]
  norm_num; ring

private noncomputable def finSuccAboveEquiv {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ i} :=
  _root_.Equiv.ofBijective (fun y ↦ ⟨i.succAbove y, Fin.succAbove_ne i y⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
      fun z ↦ let ⟨y, hy⟩ := Fin.exists_succAbove_eq z.2; ⟨y, Subtype.ext hy⟩⟩

private theorem coe_finSuccAboveEquiv {n : ℕ} (i : Fin (n + 1)) (y : Fin n) :
    (finSuccAboveEquiv i y).1 = i.succAbove y := rfl

/-- Second immanantal polynomial of `PaperLib.Matrix.secondImmanantBenchmark3`:
$D_2(T; X) = 2 (X - 1)^3$. -/
theorem secondImmanantPoly_secondImmanantBenchmark3 :
    secondImmanantPoly secondImmanantBenchmark3 = 2 * (X - 1) ^ 3 := by
  rw [secondImmanantPoly_eq_sum_mul_charpoly_sub_charpoly, Fin.sum_univ_three,
    charpoly_secondImmanantBenchmark3]
  have hdel : ∀ i : Fin 3, (deleteRowCol secondImmanantBenchmark3 i).charpoly =
      (X - C (secondImmanantBenchmark3 (i.succAbove 0) (i.succAbove 0))) *
        (X - C (secondImmanantBenchmark3 (i.succAbove 1) (i.succAbove 1))) -
      C (secondImmanantBenchmark3 (i.succAbove 0) (i.succAbove 1)) *
        C (secondImmanantBenchmark3 (i.succAbove 1) (i.succAbove 0)) := fun i ↦ by
    rw [← charpoly_reindex (finSuccAboveEquiv i).symm, _root_.Matrix.charpoly,
      _root_.Matrix.det_fin_two]
    simp only [reindex_apply, _root_.Equiv.symm_symm, submatrix_apply, deleteRowCol_apply,
      coe_finSuccAboveEquiv, charmatrix_apply_eq,
      charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
    ring
  rw [hdel 0, hdel 1, hdel 2]
  have hs : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
  rw [hs]; simp only [secondImmanantBenchmark3, of_apply, Fin.isValue]; norm_num; ring

/-- `secondImmanantPoly secondImmanantBenchmark3` has exact degree $3$. -/
theorem natDegree_secondImmanantPoly_secondImmanantBenchmark3 :
    (secondImmanantPoly secondImmanantBenchmark3).natDegree = 3 :=
  natDegree_secondImmanantPoly_eq_card_of_two_le secondImmanantBenchmark3 (by decide)

/-- Formal derivative of `secondImmanantPoly secondImmanantBenchmark3`. -/
theorem derivative_secondImmanantPoly_secondImmanantBenchmark3 :
    _root_.Polynomial.derivative (secondImmanantPoly secondImmanantBenchmark3) =
      6 * X ^ 2 - 12 * X + 6 := by
  rw [secondImmanantPoly_secondImmanantBenchmark3]
  have hexp : (2 * (X - 1) ^ 3 : ℤ[X]) = C 2 * X ^ 3 - C 6 * X ^ 2 + C 6 * X - C 2 := by
    simp only [map_ofNat]; ring
  rw [hexp, map_sub, map_add, map_sub, _root_.Polynomial.derivative_C_mul,
    _root_.Polynomial.derivative_C_mul, _root_.Polynomial.derivative_C_mul,
    _root_.Polynomial.derivative_X_pow, _root_.Polynomial.derivative_X_pow,
    _root_.Polynomial.derivative_X, _root_.Polynomial.derivative_C]
  simp only [map_ofNat]; norm_num; ring

end PaperLib.Matrix
