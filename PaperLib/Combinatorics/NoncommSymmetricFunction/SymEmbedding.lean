module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Duality
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Eulerian
public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.Omega
import Mathlib.Data.List.Rotate
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Symmetric Function Embedding in `QSym` and Newton–Hall Power-Sum Expansions

This module constructs the canonical $R$-linear embedding of symmetric functions into
quasisymmetric functions, `NSym.symToQSym : TauCeti.SymmetricFunction R →ₗ[R] NSym.QSym R`,
characterized by invariance of `NSym.coeffM` under permutations of strong compositions, together
with composition sorting `NSym.sortComp`, centralizer sizes `NSym.zComp`, Newton's
complete/power-sum identity via the involution `TauCeti.SymmetricFunction.omega`, cyclic-rotation
counting identities on permutation fibers of strong compositions, and the explicit
composition-refinement expansions of `TauCeti.stablePsum` and
`TauCeti.stableHallInner R n (TauCeti.stablePsumPartBases R λ) (TauCeti.stableMsymm R μ)`.

## Main declarations

- **Composition sorting and centralizer size**: `NSym.sortComp`, `NSym.sortComp_parts`,
  `NSym.sortComp_nil`, `NSym.sortComp_singleton`, `NSym.compWeight_replicate`,
  `NSym.compWeight_replicate_one`, `NSym.sortComp_replicate_one_parts`,
  `NSym.sortComp_replicate_one`, `NSym.compWeight_two_cons_replicate_one`,
  `NSym.sortComp_two_cons_replicate_one_parts`, `NSym.sortComp_two_cons_replicate_one`,
  `NSym.length_eq_card_parts_sortComp`, `NSym.sortComp_parts_eq_iff_perm`, `NSym.zComp`,
  `NSym.zComp_def`, `NSym.zComp_pos`, `NSym.zComp_dvd_factorial`, `NSym.zComp_eq_of_perm`,
  `NSym.zComp_replicate_one`, `NSym.zComp_replicate_two`.
- **Canonical embedding `Sym → QSym`**: `NSym.partitionToComp`, `NSym.partitionToComp_def`,
  `NSym.sortComp_partitionToComp_parts`, `NSym.compWeight_partitionToComp`,
  `NSym.partitionToComp_mem_compsOfWeight`, `NSym.symWeightToQSym`,
  `NSym.symWeightToQSym_stableMsymm`, `NSym.coeffM_symWeightToQSym_stableMsymm`,
  `NSym.coeffM_symWeightToQSym_eq_zero_of_weight_ne`,
  `NSym.symWeightToQSym_mem_qsymWeightSubmodule`, `NSym.coeffM_symWeightToQSym_partitionToComp`,
  `NSym.symWeightToQSym_injective`, `NSym.coeffM_symWeightToQSym_eq_of_perm`,
  `NSym.mem_range_symWeightToQSym_iff`, `NSym.symToQSym`, `NSym.symToQSym_of`,
  `NSym.symWeightToQSym_eq_symToQSym_of`, `NSym.symWeightToQSym_mem_range_symToQSym`,
  `NSym.coeffM_symToQSym_eq_degree`, `NSym.symToQSym_injective`,
  `NSym.coeffM_symToQSym_eq_of_perm`, `NSym.mem_range_symToQSym_iff`.
- **Newton identity, cyclic rotations, and power-sum Hall pairing**:
  `NSym.natCast_smul_of_stableHsymm_eq_sum`, `NSym.sum_head_filter_perm`,
  `NSym.sum_getLast_filter_perm`, `NSym.of_stablePsum_eq_sum_compsOfWeight_stableHsymm_getLast`,
  `NSym.of_stablePsum_eq_sum_compsOfWeight_stableHsymm`,
  `NSym.stableHallInner_stablePsumPart_stableMsymm_getLast`,
  `NSym.stableHallInner_stablePsumPart_stableMsymm`,
  `NSym.stableHallInner_stablePsumPart_stableMsymm_sortComp`.
- **Non-triviality witnesses**: `NSym.monomialQSym_two_one_notMem_range_symToQSym`,
  `NSym.symWeightToQSym_stableMsymm_singletonSecondRow_one`,
  `NSym.monomialQSym_two_one_add_one_two_mem_range_symToQSym`.
-/

public section

namespace NSym

open Finset
open scoped Nat

/-! ### Composition Sorting and Centralizer Size -/

section SortCompAndZ

/-- Sort the parts of a strong composition `α` into an integer partition of `compWeight α`. -/
def sortComp (α : List ℕ+) : (compWeight α).Partition where
  parts := Multiset.ofList (α.map PNat.val)
  parts_pos hi := by
    rw [Multiset.mem_coe, List.mem_map] at hi
    rcases hi with ⟨a, _, rfl⟩
    exact a.pos
  parts_sum := by
    rw [Multiset.sum_coe, compWeight_def]

/-- The multiset of parts of `NSym.sortComp α` is `Multiset.ofList (α.map PNat.val)`. -/
@[simp, grind =] theorem sortComp_parts (α : List ℕ+) :
    (sortComp α).parts = Multiset.ofList (α.map PNat.val) := by
  unfold sortComp; rfl

/-- Sorting the empty composition yields the unique partition of `0`. -/
@[simp] theorem sortComp_nil : sortComp [] = Nat.Partition.indiscrete 0 := by
  apply Nat.Partition.ext
  simp

/-- Sorting a singleton composition `[a]` yields the indiscrete partition of `a.val`. -/
@[simp] theorem sortComp_singleton (a : ℕ+) : sortComp [a] = Nat.Partition.indiscrete a.val := by
  apply Nat.Partition.ext
  rw [sortComp_parts, Nat.Partition.indiscrete_parts a.pos.ne']
  simp

/-- Weight of a replicated strong composition `List.replicate n a`. -/
theorem compWeight_replicate (n : ℕ) (a : ℕ+) : compWeight (List.replicate n a) = n * a.val := by
  rw [compWeight_def, List.map_replicate, List.sum_replicate, smul_eq_mul]

/-- Weight of the all-ones composition `List.replicate n (1 : ℕ+)` equals `n`. -/
@[simp] theorem compWeight_replicate_one (n : ℕ) :
    compWeight (List.replicate n (1 : ℕ+)) = n := by
  rw [compWeight_replicate, PNat.one_coe, mul_one]

/-- The parts of `sortComp (List.replicate n 1)` agree with `TauCeti.Nat.Partition.ones n`. -/
theorem sortComp_replicate_one_parts (n : ℕ) :
    (sortComp (List.replicate n (1 : ℕ+))).parts = (TauCeti.Nat.Partition.ones n).parts := by
  rw [sortComp_parts, TauCeti.Nat.Partition.ones_parts, List.map_replicate, PNat.one_coe]
  rfl

/-- Sorting the all-ones composition yields `TauCeti.Nat.Partition.ones n` under the canonical
weight cast. -/
theorem sortComp_replicate_one (n : ℕ) :
    Equiv.cast (congrArg Nat.Partition (compWeight_replicate_one n))
      (sortComp (List.replicate n (1 : ℕ+))) = TauCeti.Nat.Partition.ones n := by
  apply Nat.Partition.ext
  rw [TauCeti.parts_equivCast (compWeight_replicate_one n), sortComp_replicate_one_parts]

/-- Weight of the composition `(2 : ℕ+) :: List.replicate n 1` equals `n + 2`. -/
theorem compWeight_two_cons_replicate_one (n : ℕ) :
    compWeight ((2 : ℕ+) :: List.replicate n 1) = n + 2 := by
  rw [compWeight_cons, compWeight_replicate_one, PNat.val_ofNat]; omega

/-- The parts of `sortComp ((2 : ℕ+) :: List.replicate n 1)` agree with the conjugate of
`TauCeti.Nat.Partition.singletonSecondRow n`. -/
theorem sortComp_two_cons_replicate_one_parts (n : ℕ) :
    (sortComp ((2 : ℕ+) :: List.replicate n 1)).parts =
      (TauCeti.Nat.Partition.singletonSecondRow n).conjugate.parts := by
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
  rw [Nat.Partition.conjugate_parts, hlist, sortComp_parts]
  simp [List.map_replicate]

/-- Sorting `(2 : ℕ+) :: List.replicate n 1` yields the conjugate of
`TauCeti.Nat.Partition.singletonSecondRow n` under the canonical weight cast. -/
theorem sortComp_two_cons_replicate_one (n : ℕ) :
    Equiv.cast (congrArg Nat.Partition (compWeight_two_cons_replicate_one n))
      (sortComp ((2 : ℕ+) :: List.replicate n 1)) =
      (TauCeti.Nat.Partition.singletonSecondRow n).conjugate := by
  apply Nat.Partition.ext
  rw [TauCeti.parts_equivCast (compWeight_two_cons_replicate_one n),
    sortComp_two_cons_replicate_one_parts]

/-- The length of a strong composition equals the number of parts of `NSym.sortComp α`. -/
theorem length_eq_card_parts_sortComp (α : List ℕ+) : α.length = (sortComp α).parts.card := by
  rw [sortComp_parts, Multiset.coe_card, List.length_map]

/-- Two strong compositions induce the same multiset of parts if and only if they are permutations
of one another. -/
theorem sortComp_parts_eq_iff_perm {α β : List ℕ+} :
    (sortComp α).parts = (sortComp β).parts ↔ α.Perm β := by
  rw [sortComp_parts, sortComp_parts, ← Multiset.map_coe, ← Multiset.map_coe,
    (Multiset.map_injective PNat.coe_injective).eq_iff, Multiset.coe_eq_coe]

/-- Centralizer order $z_{\mathrm{sort}(\alpha)}$ attached to a strong composition $\alpha$. -/
def zComp (α : List ℕ+) : ℕ := TauCeti.zPart (sortComp α)

/-- Definitional expansion of `NSym.zComp`. -/
theorem zComp_def (α : List ℕ+) : zComp α = TauCeti.zPart (sortComp α) := by
  unfold zComp; rfl

/-- Every centralizer order `NSym.zComp α` is strictly positive. -/
theorem zComp_pos (α : List ℕ+) : 0 < zComp α := by
  rw [zComp_def]; exact TauCeti.zPart_pos _

/-- The centralizer order `NSym.zComp α` divides `(compWeight α)!`. -/
theorem zComp_dvd_factorial (α : List ℕ+) : zComp α ∣ (compWeight α)! := by
  rw [zComp_def]; exact TauCeti.zPart_dvd_factorial _

/-- Permutation-invariance of `NSym.zComp`. -/
theorem zComp_eq_of_perm {α β : List ℕ+} (h : α.Perm β) : zComp α = zComp β := by
  rw [zComp_def, zComp_def]
  exact TauCeti.zPart_congr (sortComp_parts_eq_iff_perm.mpr h)

/-- Centralizer order of the all-ones composition `List.replicate n (1 : ℕ+)` equals `n!`. -/
@[simp] theorem zComp_replicate_one (n : ℕ) : zComp (List.replicate n (1 : ℕ+)) = n ! := by
  rw [zComp_def]
  have hsub : (sortComp (List.replicate n (1 : ℕ+))).parts.toFinset ⊆ {1} := by
    intro i hi
    rw [Multiset.mem_toFinset, sortComp_parts, Multiset.mem_coe, List.mem_map] at hi
    rcases hi with ⟨a, ha, rfl⟩
    rw [List.mem_replicate] at ha
    simp [ha.2]
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub, prod_singleton, one_pow, one_mul, sortComp_parts,
    List.map_replicate, PNat.one_coe]
  simp

/-- Centralizer order of `List.replicate m (2 : ℕ+)` equals `2 ^ m * m!`. -/
@[simp] theorem zComp_replicate_two (m : ℕ) : zComp (List.replicate m (2 : ℕ+)) = 2 ^ m * m ! := by
  rw [zComp_def]
  have hsub : (sortComp (List.replicate m (2 : ℕ+))).parts.toFinset ⊆ {2} := by
    intro i hi
    rw [Multiset.mem_toFinset, sortComp_parts, Multiset.mem_coe, List.mem_map] at hi
    rcases hi with ⟨a, ha, rfl⟩
    rw [List.mem_replicate] at ha
    simp [ha.2]
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub, prod_singleton, sortComp_parts,
    List.map_replicate, PNat.val_ofNat]
  simp

end SortCompAndZ

/-! ### Canonical Embedding `Sym → QSym` -/

section SymEmbedding

/-- Canonical decreasing strong composition attached to a partition `lam : n.Partition`. -/
def partitionToComp {n : ℕ} (lam : n.Partition) : List ℕ+ :=
  (lam.parts.sort (· ≥ ·)).pmap (fun x hx ↦ (⟨x, hx⟩ : ℕ+))
    fun _ hx ↦ lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

/-- Definitional expansion of `NSym.partitionToComp`. -/
theorem partitionToComp_def {n : ℕ} (lam : n.Partition) :
    partitionToComp lam = (lam.parts.sort (· ≥ ·)).pmap (fun x hx ↦ (⟨x, hx⟩ : ℕ+))
      fun _ hx ↦ lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx) := by
  unfold partitionToComp; rfl

/-- Sorting `NSym.partitionToComp lam` recovers the parts of `lam`. -/
theorem sortComp_partitionToComp_parts {n : ℕ} (lam : n.Partition) :
    (sortComp (partitionToComp lam)).parts = lam.parts := by
  have aux : ∀ (l : List ℕ) (hl : ∀ x ∈ l, 0 < x),
      (l.pmap (fun x hx ↦ (⟨x, hx⟩ : ℕ+)) hl).map PNat.val = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      exact congrArg (a :: ·) (ih fun _ hx ↦ hl _ (List.mem_cons_of_mem a hx))
  rw [sortComp_parts, partitionToComp_def, aux _ _, Multiset.sort_eq]

/-- The weight of `NSym.partitionToComp lam` equals `n`. -/
@[simp] theorem compWeight_partitionToComp {n : ℕ} (lam : n.Partition) :
    compWeight (partitionToComp lam) = n := by
  rw [← (sortComp (partitionToComp lam)).parts_sum, sortComp_partitionToComp_parts, lam.parts_sum]

/-- `NSym.partitionToComp lam` lies in `NSym.compsOfWeight n`. -/
theorem partitionToComp_mem_compsOfWeight {n : ℕ} (lam : n.Partition) :
    partitionToComp lam ∈ compsOfWeight n :=
  mem_compsOfWeight_iff.mpr (compWeight_partitionToComp lam)

section SymWeightToQSym

variable (R : Type*) [CommSemiring R]

/-- Weight-`n` embedding `TauCeti.stableSymmetricSubmodule R n →ₗ[R] NSym.QSym R` sending each
monomial symmetric function $m_\lambda$ to $\sum_{\mathrm{sort}(\alpha)=\lambda} M_\alpha$. -/
noncomputable def symWeightToQSym (n : ℕ) : TauCeti.stableSymmetricSubmodule R n →ₗ[R] QSym R :=
  (TauCeti.stableMsymmBasis R n).constr R fun lam ↦
    ∑ α ∈ (compsOfWeight n).filter (fun α ↦ Multiset.ofList (α.map PNat.val) = lam.parts),
      monomialQSym α

variable {R}

/-- Action of `NSym.symWeightToQSym` on a monomial symmetric basis element `TauCeti.stableMsymm`. -/
theorem symWeightToQSym_stableMsymm {n : ℕ} (lam : n.Partition) :
    symWeightToQSym R n (TauCeti.stableMsymm R lam) =
      ∑ α ∈ (compsOfWeight n).filter (fun α ↦ Multiset.ofList (α.map PNat.val) = lam.parts),
        monomialQSym α := by
  rw [← TauCeti.stableMsymmBasis_apply (R := R) lam, symWeightToQSym, Module.Basis.constr_basis]

/-- Monomial coefficient extraction for `symWeightToQSym R n (TauCeti.stableMsymm R lam)`. -/
@[simp] theorem coeffM_symWeightToQSym_stableMsymm {n : ℕ} (α : List ℕ+) (lam : n.Partition) :
    coeffM α (symWeightToQSym R n (TauCeti.stableMsymm R lam)) =
      if Multiset.ofList (α.map PNat.val) = lam.parts then 1 else 0 := by
  rw [symWeightToQSym_stableMsymm, map_sum]
  simp only [coeffM_monomialQSym]
  by_cases h : Multiset.ofList (α.map PNat.val) = lam.parts
  · have hw : compWeight α = n := by
      rw [compWeight_def, ← Multiset.sum_coe, h, lam.parts_sum]
    have hmem : α ∈ (compsOfWeight n).filter
        (fun β ↦ Multiset.ofList (β.map PNat.val) = lam.parts) :=
      mem_filter.mpr ⟨mem_compsOfWeight_iff.mpr hw, h⟩
    rw [ite_eq_left h, sum_eq_single α (fun _ _ hne ↦ ite_eq_right hne) (fun h' ↦ absurd hmem h'),
      ite_eq_left rfl]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun β hβ ↦ ?_
    split_ifs with hEq
    · subst hEq; exact absurd (mem_filter.mp hβ).2 h
    · rfl

/-- Monomial coefficients of `symWeightToQSym R n f` vanish outside weight `n`. -/
theorem coeffM_symWeightToQSym_eq_zero_of_weight_ne {n : ℕ}
    (f : TauCeti.stableSymmetricSubmodule R n) {α : List ℕ+} (hne : compWeight α ≠ n) :
    coeffM α (symWeightToQSym R n f) = 0 := by
  conv_lhs => rw [← (TauCeti.stableMsymmBasis R n).sum_repr f]
  simp only [TauCeti.stableMsymmBasis_apply, map_sum, map_smul, smul_eq_mul,
    coeffM_symWeightToQSym_stableMsymm]
  refine sum_eq_zero fun μ _ ↦ ?_
  split_ifs with hEq
  · exfalso
    exact hne (by rw [compWeight_def, ← Multiset.sum_coe, hEq, μ.parts_sum])
  · rw [mul_zero]

/-- Extracting the `partitionToComp lam` coefficient of `symWeightToQSym R n f` recovers the
`lam`-coordinate of `f` in `TauCeti.stableMsymmBasis R n`. -/
@[simp] theorem coeffM_symWeightToQSym_partitionToComp {n : ℕ}
    (f : TauCeti.stableSymmetricSubmodule R n) (lam : n.Partition) :
    coeffM (partitionToComp lam) (symWeightToQSym R n f) =
      (TauCeti.stableMsymmBasis R n).repr f lam := by
  conv_lhs => rw [← (TauCeti.stableMsymmBasis R n).sum_repr f]
  simp only [TauCeti.stableMsymmBasis_apply, map_sum, map_smul, smul_eq_mul,
    coeffM_symWeightToQSym_stableMsymm, ← sortComp_parts, sortComp_partitionToComp_parts]
  rw [sum_eq_single lam]
  · simp
  · intro μ _ hne
    rw [ite_eq_right (fun h ↦ hne (Nat.Partition.ext h.symm)), mul_zero]
  · intro h; exact absurd (mem_univ lam) h

end SymWeightToQSym

/-- Over any commutative semiring `R`, `NSym.symWeightToQSym R n` is injective. -/
theorem symWeightToQSym_injective (R : Type*) [CommSemiring R] (n : ℕ) :
    Function.Injective (symWeightToQSym R n) := by
  intro f g hfg
  apply (TauCeti.stableMsymmBasis R n).repr.injective
  ext lam
  have h := congrArg (coeffM (partitionToComp lam)) hfg
  simpa only [coeffM_symWeightToQSym_partitionToComp] using h

section SymWeightCommSemiring

variable {R : Type*} [CommSemiring R]

/-- All `coeffM` coordinates of `symWeightToQSym R n f` are invariant under permutations of
strong compositions. -/
theorem coeffM_symWeightToQSym_eq_of_perm {n : ℕ} (f : TauCeti.stableSymmetricSubmodule R n)
    {α β : List ℕ+} (hperm : α.Perm β) :
    coeffM α (symWeightToQSym R n f) = coeffM β (symWeightToQSym R n f) := by
  conv_lhs => rw [← (TauCeti.stableMsymmBasis R n).sum_repr f]
  conv_rhs => rw [← (TauCeti.stableMsymmBasis R n).sum_repr f]
  simp only [TauCeti.stableMsymmBasis_apply, map_sum, map_smul, smul_eq_mul,
    coeffM_symWeightToQSym_stableMsymm]
  have hp : Multiset.ofList (α.map PNat.val) = Multiset.ofList (β.map PNat.val) := by
    rw [← sortComp_parts, ← sortComp_parts]; exact sortComp_parts_eq_iff_perm.mpr hperm
  simp_rw [hp]

private theorem mem_range_symWeightToQSym_of_forall {n : ℕ} {g : QSym R}
    (hg : ∀ α : List ℕ+, compWeight α ≠ n → coeffM α g = 0)
    (hperm : ∀ α β : List ℕ+, compWeight α = n → α.Perm β → coeffM α g = coeffM β g) :
    g ∈ LinearMap.range (symWeightToQSym R n) := by
  refine ⟨∑ lam : n.Partition, coeffM (partitionToComp lam) g • TauCeti.stableMsymm R lam,
    ext_coeffM fun α ↦ ?_⟩
  rw [map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, coeffM_symWeightToQSym_stableMsymm]
  by_cases hw : compWeight α = n
  · let lam₀ : n.Partition := Equiv.cast (congrArg Nat.Partition hw) (sortComp α)
    have hlam₀ : Multiset.ofList (α.map PNat.val) = lam₀.parts := by
      rw [← sortComp_parts, TauCeti.parts_equivCast hw]
    rw [sum_eq_single lam₀]
    · rw [ite_eq_left hlam₀, mul_one]
      have hperm' : α.Perm (partitionToComp lam₀) := sortComp_parts_eq_iff_perm.mp <| by
        rw [sortComp_parts, hlam₀, sortComp_partitionToComp_parts]
      exact (hperm α (partitionToComp lam₀) hw hperm').symm
    · intro μ _ hne
      rw [ite_eq_right (fun h ↦ hne (Nat.Partition.ext (hlam₀.symm.trans h)).symm), mul_zero]
    · intro h; exact absurd (mem_univ lam₀) h
  · rw [hg α hw]
    refine sum_eq_zero fun μ _ ↦ ?_
    split_ifs with hEq
    · exfalso
      have hw' : compWeight α = n := by rw [compWeight_def, ← Multiset.sum_coe, hEq, μ.parts_sum]
      exact hw hw'
    · rw [mul_zero]

end SymWeightCommSemiring

section SymWeightCommRing

variable {R : Type*} [CommRing R]

/-- The image of `NSym.symWeightToQSym R n` lies inside `NSym.qsymWeightSubmodule R n`. -/
theorem symWeightToQSym_mem_qsymWeightSubmodule {n : ℕ}
    (f : TauCeti.stableSymmetricSubmodule R n) :
    symWeightToQSym R n f ∈ qsymWeightSubmodule R n :=
  fun _ hne ↦ coeffM_symWeightToQSym_eq_zero_of_weight_ne f hne

/-- Characterization of the image of `NSym.symWeightToQSym R n` as weight-`n` quasisymmetric
functions whose monomial coefficients are permutation-invariant. -/
theorem mem_range_symWeightToQSym_iff {n : ℕ} {g : QSym R} :
    g ∈ LinearMap.range (symWeightToQSym R n) ↔
      g ∈ qsymWeightSubmodule R n ∧
        ∀ α β : List ℕ+, compWeight α = n → α.Perm β → coeffM α g = coeffM β g := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨symWeightToQSym_mem_qsymWeightSubmodule f,
      fun α β _ hperm ↦ coeffM_symWeightToQSym_eq_of_perm f hperm⟩
  · rintro ⟨hg, hperm⟩
    exact mem_range_symWeightToQSym_of_forall (fun α hw ↦ hg α hw) hperm

end SymWeightCommRing

section SymToQSym

variable (R : Type*) [CommSemiring R]

/-- Canonical graded $R$-linear embedding `TauCeti.SymmetricFunction R →ₗ[R] NSym.QSym R`. -/
noncomputable def symToQSym : TauCeti.SymmetricFunction R →ₗ[R] QSym R :=
  DirectSum.toModule R ℕ (QSym R) (symWeightToQSym R)

variable {R}

/-- Action of `NSym.symToQSym` on a degree-`n` homogeneous summand `DirectSum.of _ n f`. -/
@[simp] theorem symToQSym_of (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) :
    symToQSym R (DirectSum.of _ n f) = symWeightToQSym R n f := by
  change symToQSym R (DirectSum.lof R ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule R m) n f) = _
  rw [symToQSym, DirectSum.toModule_lof]

/-- Expressing `NSym.symWeightToQSym` via `NSym.symToQSym` on a homogeneous summand. -/
theorem symWeightToQSym_eq_symToQSym_of (n : ℕ) (f : TauCeti.stableSymmetricSubmodule R n) :
    symWeightToQSym R n f = symToQSym R (DirectSum.of _ n f) :=
  (symToQSym_of n f).symm

/-- Every `symWeightToQSym R n f` belongs to the range of `NSym.symToQSym R`. -/
theorem symWeightToQSym_mem_range_symToQSym (n : ℕ)
    (f : TauCeti.stableSymmetricSubmodule R n) :
    symWeightToQSym R n f ∈ LinearMap.range (symToQSym R) :=
  ⟨DirectSum.of _ n f, symToQSym_of n f⟩

/-- Extracting `coeffM α (symToQSym R x)` depends only on the homogeneous component of `x` in
degree `compWeight α`. -/
theorem coeffM_symToQSym_eq_degree (α : List ℕ+) (x : TauCeti.SymmetricFunction R) :
    coeffM α (symToQSym R x) =
      coeffM α (symWeightToQSym R (compWeight α) (x (compWeight α))) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [symToQSym_of]
    by_cases hm : m = compWeight α
    · subst hm; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm), map_zero, map_zero]
      exact coeffM_symWeightToQSym_eq_zero_of_weight_ne f (Ne.symm hm)
  | add x y hx hy =>
    simp only [map_add, DirectSum.add_apply, hx, hy]

end SymToQSym

/-- Over any commutative semiring `R`, `NSym.symToQSym R` is injective. -/
theorem symToQSym_injective (R : Type*) [CommSemiring R] : Function.Injective (symToQSym R) := by
  intro x y hxy
  apply DirectSum.ext; intro n
  apply symWeightToQSym_injective R n
  apply ext_coeffM; intro α
  by_cases hw : compWeight α = n
  · subst hw
    rw [← coeffM_symToQSym_eq_degree, ← coeffM_symToQSym_eq_degree, hxy]
  · rw [coeffM_symWeightToQSym_eq_zero_of_weight_ne (x n) hw,
      coeffM_symWeightToQSym_eq_zero_of_weight_ne (y n) hw]

section SymToQSymRange

variable {R : Type*} [CommSemiring R]

/-- Monomial coefficients of `NSym.symToQSym R x` are invariant under permutations of strong
compositions. -/
theorem coeffM_symToQSym_eq_of_perm (x : TauCeti.SymmetricFunction R) {α β : List ℕ+}
    (hperm : α.Perm β) :
    coeffM α (symToQSym R x) = coeffM β (symToQSym R x) := by
  have hw : compWeight α = compWeight β := by
    rw [← (sortComp α).parts_sum, ← (sortComp β).parts_sum, sortComp_parts_eq_iff_perm.mpr hperm]
  rw [coeffM_symToQSym_eq_degree, coeffM_symToQSym_eq_degree, hw]
  exact coeffM_symWeightToQSym_eq_of_perm _ hperm

/-- Characterization of the image of `NSym.symToQSym R` inside `NSym.QSym R` as quasisymmetric
functions with permutation-invariant `coeffM` coordinates. -/
theorem mem_range_symToQSym_iff {g : QSym R} :
    g ∈ LinearMap.range (symToQSym R) ↔
      ∀ α β : List ℕ+, α.Perm β → coeffM α g = coeffM β g := by
  constructor
  · rintro ⟨x, rfl⟩ α β hperm
    exact coeffM_symToQSym_eq_of_perm x hperm
  · intro hperm
    let piece : ℕ → QSym R := fun n ↦
      ∑ α ∈ g.support.filter (fun α ↦ compWeight α = n), coeffM α g • monomialQSym α
    have hcoeff_piece (n : ℕ) (γ : List ℕ+) (hγw : compWeight γ = n) :
        coeffM γ (piece n) = coeffM γ g := by
      dsimp only [piece]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, coeffM_monomialQSym, mul_ite, mul_one, mul_zero]
      by_cases hsup : γ ∈ g.support
      · rw [sum_eq_single γ (fun _ _ hne ↦ ite_eq_right hne)
          (fun h ↦ absurd (mem_filter.mpr ⟨hsup, hγw⟩) h), ite_eq_left rfl]
      · have hg0 : coeffM γ g = 0 := by rw [coeffM_def]; exact Finsupp.notMem_support_iff.mp hsup
        rw [hg0]
        refine sum_eq_zero fun δ hδ ↦ ?_
        split_ifs with hEq
        · subst hEq; exact absurd (mem_filter.mp hδ).1 hsup
        · rfl
    have hpiece_mem : ∀ n : ℕ, piece n ∈ LinearMap.range (symWeightToQSym R n) := fun n ↦ by
      refine mem_range_symWeightToQSym_of_forall (fun α hne ↦ ?_) (fun α β hw hab ↦ ?_)
      · dsimp only [piece]
        rw [map_sum]
        refine sum_eq_zero fun δ hδ ↦ ?_
        have hne' : δ ≠ α := by rintro rfl; exact hne (mem_filter.mp hδ).2
        rw [map_smul, coeffM_monomialQSym, ite_eq_right hne', smul_zero]
      · have hwβ : compWeight β = n := by
          rw [← (sortComp β).parts_sum, ← sortComp_parts_eq_iff_perm.mpr hab,
            (sortComp α).parts_sum, hw]
        rw [hcoeff_piece n α hw, hcoeff_piece n β hwβ]
        exact hperm α β hab
    choose f hf using hpiece_mem
    refine ⟨∑ n ∈ g.support.image compWeight, DirectSum.of _ n (f n), ?_⟩
    rw [map_sum]
    simp_rw [symToQSym_of, hf]
    dsimp only [piece]
    rw [Finset.sum_fiberwise_of_maps_to (fun α hα ↦ mem_image_of_mem compWeight hα)
      (fun α ↦ coeffM α g • (monomialQSym α : QSym R))]
    exact (eq_sum_coeffM_smul_monomialQSym g).symm

end SymToQSymRange

end SymEmbedding

/-! ### Newton Identity, Cyclic Rotations, and Power-Sum Hall Pairings -/

section NewtonAndRotation

/-- **Newton's identity for complete homogeneous symmetric functions**: over any commutative ring
`R`, `k • h_k = ∑ j ∈ Icc 1 k, h_{k - j} * p_j` in `TauCeti.SymmetricFunction R`. -/
theorem natCast_smul_of_stableHsymm_eq_sum {R : Type*} [CommRing R] (k : ℕ) :
    (k : R) • (DirectSum.of _ k (TauCeti.stableHsymm R k) : TauCeti.SymmetricFunction R) =
      ∑ j ∈ (Finset.Icc 1 k).attach,
        (DirectSum.of _ (k - j.1) (TauCeti.stableHsymm R (k - j.1)) :
          TauCeti.SymmetricFunction R) *
          DirectSum.of _ j.1
            (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp j.2).1)) := by
  have hesymm :
      (k : R) • (DirectSum.of _ k (TauCeti.stableEsymm R k) : TauCeti.SymmetricFunction R) =
        ∑ j ∈ (Finset.Icc 1 k).attach, (-1 : R) ^ (j.1 - 1) •
          ((DirectSum.of _ (k - j.1) (TauCeti.stableEsymm R (k - j.1)) :
              TauCeti.SymmetricFunction R) *
            DirectSum.of _ j.1
              (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp j.2).1))) := by
    apply TauCeti.SymmetricFunction.ext_specialization
    intro d
    rw [map_smul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableEsymm, Algebra.smul_def, map_natCast]
    have hnewt := MvPolynomial.mul_esymm_eq_sum (σ := Fin d) (R := R) k
    rw [hnewt, map_sum]
    have heqv :
        (∑ a ∈ (Finset.antidiagonal k).filter (fun a ↦ a.1 < k),
            (-1 : MvPolynomial (Fin d) R) ^ a.1 * MvPolynomial.esymm (Fin d) R a.1 *
              MvPolynomial.psum (Fin d) R a.2) =
          ∑ j ∈ (Finset.Icc 1 k).attach,
            (-1 : MvPolynomial (Fin d) R) ^ (k - j.1) *
              MvPolynomial.esymm (Fin d) R (k - j.1) * MvPolynomial.psum (Fin d) R j.1 := by
      refine Finset.sum_bij (fun a ha ↦ ⟨a.2, ?_⟩) ?_ ?_ ?_ ?_
      · have ha' := mem_filter.mp ha
        have hsum := mem_antidiagonal.mp ha'.1
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro _ _; exact mem_univ _
      · intro a ha b hb hab
        have h1 := mem_antidiagonal.mp (mem_filter.mp ha).1
        have h2 := mem_antidiagonal.mp (mem_filter.mp hb).1
        have hsnd : a.2 = b.2 := congrArg Subtype.val hab
        exact Prod.ext (by omega) hsnd
      · intro j _
        have hj := mem_Icc.mp j.2
        refine ⟨(k - j.1, j.1), mem_filter.mpr ⟨mem_antidiagonal.mpr (by omega), by omega⟩, ?_⟩
        ext; rfl
      · intro a ha
        have h1 := mem_antidiagonal.mp (mem_filter.mp ha).1
        have ha1 : a.1 = k - a.2 := by omega
        simp only [ha1]
    rw [heqv, Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj := mem_Icc.mp j.2
    rw [map_smul, map_mul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableEsymm,
      TauCeti.coe_stableSymmetricProj_stablePsum, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
    have hpow : (-1 : MvPolynomial (Fin d) R) ^ (k + 1) * (-1) ^ (k - j.1) =
        MvPolynomial.C ((-1 : R) ^ (j.1 - 1)) := by
      rw [← pow_add, show k + 1 + (k - j.1) = (j.1 - 1) + 2 * (k - j.1 + 1) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one, map_pow, map_neg, map_one]
    calc
      (-1 : MvPolynomial (Fin d) R) ^ (k + 1) *
          ((-1) ^ (k - j.1) * MvPolynomial.esymm (Fin d) R (k - j.1) *
            MvPolynomial.psum (Fin d) R j.1)
          = ((-1) ^ (k + 1) * (-1) ^ (k - j.1)) *
              (MvPolynomial.esymm (Fin d) R (k - j.1) * MvPolynomial.psum (Fin d) R j.1) := by ring
      _ = MvPolynomial.C ((-1 : R) ^ (j.1 - 1)) *
            (MvPolynomial.esymm (Fin d) R (k - j.1) * MvPolynomial.psum (Fin d) R j.1) := by
          rw [hpow]
  have hω := congrArg (TauCeti.SymmetricFunction.omega R) hesymm
  rw [map_smul, TauCeti.SymmetricFunction.omega_of_stableEsymm, map_sum] at hω
  refine hω.trans (sum_congr rfl fun j _ ↦ ?_)
  rw [map_smul, map_mul, TauCeti.SymmetricFunction.omega_of_stableEsymm,
    TauCeti.SymmetricFunction.omega_of_stablePsum, mul_smul_comm, smul_smul, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private theorem list_rotate_mem_filter {k : ℕ} {μ : k.Partition} {γ : List ℕ+} (r : ℕ)
    (hγ : γ ∈ (compsOfWeight k).filter (fun δ ↦ Multiset.ofList (δ.map PNat.val) = μ.parts)) :
    γ.rotate r ∈ (compsOfWeight k).filter (fun δ ↦ Multiset.ofList (δ.map PNat.val) = μ.parts) := by
  rw [mem_filter, mem_compsOfWeight_iff] at hγ ⊢
  have hperm : (γ.rotate r).Perm γ := List.rotate_perm γ r
  have hp : Multiset.ofList ((γ.rotate r).map PNat.val) = Multiset.ofList (γ.map PNat.val) := by
    rw [← sortComp_parts, ← sortComp_parts]; exact sortComp_parts_eq_iff_perm.mpr hperm
  refine ⟨?_, hp.trans hγ.2⟩
  rw [compWeight_def, ← Multiset.sum_coe, hp, Multiset.sum_coe, ← compWeight_def, hγ.1]

private theorem list_reverse_mem_filter {k : ℕ} {μ : k.Partition} {γ : List ℕ+}
    (hγ : γ ∈ (compsOfWeight k).filter (fun δ ↦ Multiset.ofList (δ.map PNat.val) = μ.parts)) :
    γ.reverse ∈ (compsOfWeight k).filter (fun δ ↦ Multiset.ofList (δ.map PNat.val) = μ.parts) := by
  rw [mem_filter, mem_compsOfWeight_iff] at hγ ⊢
  rw [compWeight_reverse]
  have hp : Multiset.ofList (γ.reverse.map PNat.val) = Multiset.ofList (γ.map PNat.val) := by
    rw [← sortComp_parts, ← sortComp_parts]
    exact sortComp_parts_eq_iff_perm.mpr (List.reverse_perm γ)
  exact ⟨hγ.1, hp.trans hγ.2⟩

/-- **Cyclic-rotation head-part identity**: summing the first part over all strong compositions of
weight `k > 0` with sorted partition `μ` equals `k / μ.parts.card` times the fiber cardinality. -/
theorem sum_head_filter_perm (k : ℕ) (μ : k.Partition) (hpos : 0 < k) :
    (∑ γ ∈ (compsOfWeight k).filter (fun γ ↦ Multiset.ofList (γ.map PNat.val) = μ.parts),
        if h : γ = [] then 0 else (γ.head h).val) * μ.parts.card =
      k * ((compsOfWeight k).filter
        (fun γ ↦ Multiset.ofList (γ.map PNat.val) = μ.parts)).card := by
  set C := (compsOfWeight k).filter (fun γ ↦ Multiset.ofList (γ.map PNat.val) = μ.parts)
  have hlen : ∀ γ ∈ C, γ.length = μ.parts.card := fun γ hγ ↦ by
    rw [← List.length_map PNat.val, ← Multiset.coe_card, (mem_filter.mp hγ).2]
  have hne : ∀ γ ∈ C, γ ≠ [] := fun γ hγ h0 ↦ by
    have hw := mem_compsOfWeight_iff.mp (mem_filter.mp hγ).1
    subst h0; simp at hw; omega
  have hs_pos : 0 < μ.parts.card := by
    by_contra h0
    have h0' : μ.parts.card = 0 := by omega
    rw [Multiset.card_eq_zero] at h0'
    have hs := μ.parts_sum
    rw [h0', Multiset.sum_zero] at hs
    omega
  have hrot (r : Fin μ.parts.card) :
      (∑ γ ∈ C, if h : γ = [] then 0 else (γ.head h).val) =
        ∑ γ ∈ C, if h : r.1 < γ.length then (γ[r.1]'h).val else 0 := by
    symm
    refine Finset.sum_bij (fun γ _ ↦ γ.rotate r.1) (fun γ hγ ↦ list_rotate_mem_filter r.1 hγ)
      (fun _ _ _ _ h ↦ List.rotate_injective r.1 h) (fun δ hδ ↦ ?_) (fun γ hγ ↦ ?_)
    · have hdl : δ.length = μ.parts.card := hlen δ hδ
      have hrlt : r.1 % δ.length < δ.length := Nat.mod_lt _ (hdl ▸ hs_pos)
      have hex : ∃ γ : List ℕ+, γ.rotate r.1 = δ := by
        refine ⟨δ.rotate (δ.length - r.1 % δ.length), ?_⟩
        have hmod : (δ.length - r.1 % δ.length + r.1) % δ.length = 0 := by
          rw [Nat.add_mod]
          rcases Nat.eq_zero_or_pos (r.1 % δ.length) with h0 | hp
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : δ.length - r.1 % δ.length < δ.length),
              Nat.sub_add_cancel hrlt.le, Nat.mod_self]
        rw [List.rotate_rotate, ← List.rotate_mod δ, hmod, List.rotate_zero]
      rcases hex with ⟨γ, rfl⟩
      refine ⟨γ, ?_, rfl⟩
      rw [mem_filter, mem_compsOfWeight_iff] at hδ ⊢
      have hperm : (γ.rotate r.1).Perm γ := List.rotate_perm γ r.1
      have hp :
          Multiset.ofList ((γ.rotate r.1).map PNat.val) = Multiset.ofList (γ.map PNat.val) := by
        rw [← sortComp_parts, ← sortComp_parts]; exact sortComp_parts_eq_iff_perm.mpr hperm
      have hcw : compWeight γ = compWeight (γ.rotate r.1) := by
        rw [compWeight_def, ← Multiset.sum_coe, ← hp, Multiset.sum_coe, ← compWeight_def]
      exact ⟨hcw.trans hδ.1, hp.symm.trans hδ.2⟩
    · have hgl : γ.length = μ.parts.card := hlen γ hγ
      have hr : r.1 < γ.length := by omega
      have hrl : γ.rotate r.1 ≠ [] := by
        intro h0; exact absurd (List.rotate_eq_nil_iff.mp h0) (hne γ hγ)
      have h0 : 0 < (γ.rotate r.1).length := List.length_pos_iff.mpr hrl
      simp only [hr, hrl, ↓reduceDIte, List.head_eq_getElem, List.getElem_rotate, Nat.zero_add,
        Nat.mod_eq_of_lt hr]
  have hsum_rot :
      (∑ γ ∈ C, if h : γ = [] then 0 else (γ.head h).val) * μ.parts.card =
        ∑ r : Fin μ.parts.card, ∑ γ ∈ C, if h : r.1 < γ.length then (γ[r.1]'h).val else 0 := by
    rw [← Finset.sum_congr rfl fun r _ ↦ hrot r, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_comm]
  rw [hsum_rot, Finset.sum_comm]
  have hrow : ∀ γ ∈ C,
      (∑ r : Fin μ.parts.card, if h : r.1 < γ.length then (γ[r.1]'h).val else 0) = k := by
    intro γ hγ
    have hgl : γ.length = μ.parts.card := hlen γ hγ
    calc
      (∑ r : Fin μ.parts.card, if h : r.1 < γ.length then (γ[r.1]'h).val else 0)
          = ∑ r : Fin γ.length, (γ[r.1]).val := by
            refine Finset.sum_bij (fun r _ ↦ ⟨r.1, by omega⟩) (fun _ _ ↦ mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun r _ ↦ ⟨⟨r.1, by omega⟩, mem_univ _, rfl⟩)
              (fun r _ ↦ by
                have hr : r.1 < γ.length := by omega
                simp only [hr, ↓reduceDIte])
      _ = compWeight γ := by
            rw [compWeight_def, ← List.sum_ofFn]
            congr 1
            exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
      _ = k := mem_compsOfWeight_iff.mp (mem_filter.mp hγ).1
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Cyclic-rotation last-part identity**: summing the last part over all strong compositions of
weight `k > 0` with sorted partition `μ` equals `k / μ.parts.card` times the fiber cardinality. -/
theorem sum_getLast_filter_perm (k : ℕ) (μ : k.Partition) (hpos : 0 < k) :
    (∑ γ ∈ (compsOfWeight k).filter (fun γ ↦ Multiset.ofList (γ.map PNat.val) = μ.parts),
        if h : γ = [] then 0 else (γ.getLast h).val) * μ.parts.card =
      k * ((compsOfWeight k).filter
        (fun γ ↦ Multiset.ofList (γ.map PNat.val) = μ.parts)).card := by
  set C := (compsOfWeight k).filter (fun γ ↦ Multiset.ofList (γ.map PNat.val) = μ.parts)
  have hrev :
      (∑ γ ∈ C, if h : γ = [] then 0 else (γ.getLast h).val) =
        ∑ γ ∈ C, if h : γ = [] then 0 else (γ.head h).val := by
    refine Finset.sum_bij (fun γ _ ↦ γ.reverse) (fun _ hγ ↦ list_reverse_mem_filter hγ)
      (fun _ _ _ _ h ↦ List.reverse_injective h)
      (fun δ hδ ↦ ⟨δ.reverse, list_reverse_mem_filter hδ, List.reverse_reverse δ⟩)
      (fun γ hγ ↦ ?_)
    have hne : γ ≠ [] := fun h0 ↦ by
      have hw := mem_compsOfWeight_iff.mp (mem_filter.mp hγ).1
      subst h0; simp at hw; omega
    have hrne : γ.reverse ≠ [] := mt List.reverse_eq_nil_iff.mp hne
    simp only [hne, hrne, ↓reduceDIte]
    exact congrArg PNat.val (List.head_reverse hrne).symm
  rw [hrev]
  exact sum_head_filter_perm k μ hpos

/-- **Signed last-part expansion of $p_k$**: over any commutative ring `R`, for `k ≠ 0`,
$p_k = \sum_{|\gamma| = k} (-1)^{\ell(\gamma)-1} \gamma_{\ell(\gamma)}
h_{\gamma_1}\cdots h_{\gamma_r}$. -/
theorem of_stablePsum_eq_sum_compsOfWeight_stableHsymm_getLast {R : Type*} [CommRing R]
    (k : ℕ) (hk : k ≠ 0) :
    (DirectSum.of _ k (TauCeti.stablePsum R hk) : TauCeti.SymmetricFunction R) =
      ∑ γ ∈ compsOfWeight k,
        ((-1 : R) ^ (γ.length - 1) *
          ((if h : γ = [] then 0 else (γ.getLast h).val : ℕ) : R)) •
          (γ.map fun a ↦
            (DirectSum.of _ a.val (TauCeti.stableHsymm R a.val) :
              TauCeti.SymmetricFunction R)).prod := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hnewt := natCast_smul_of_stableHsymm_eq_sum (R := R) (m + 1)
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  let g : ℕ → TauCeti.SymmetricFunction R := fun j ↦
    if hj : j = 0 then 0
    else (DirectSum.of _ (m + 1 - j) (TauCeti.stableHsymm R (m + 1 - j)) :
      TauCeti.SymmetricFunction R) * DirectSum.of _ j (TauCeti.stablePsum R hj)
  have hg_eq (s : Finset ℕ) (hs : ∀ j ∈ s, j ≠ 0) :
      (∑ j ∈ s, g j) = ∑ j ∈ s.attach,
        (DirectSum.of _ (m + 1 - j.1) (TauCeti.stableHsymm R (m + 1 - j.1)) :
          TauCeti.SymmetricFunction R) *
          DirectSum.of _ j.1 (TauCeti.stablePsum R (hs j.1 j.2)) := by
    rw [← Finset.sum_attach s g]
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    split_ifs with h0
    · exact absurd h0 (hs j.1 j.2)
    · rfl
  have hs1 : ∀ j ∈ Finset.Icc 1 (m + 1), j ≠ 0 := fun _ hj ↦
    Nat.pos_iff_ne_zero.mp (mem_Icc.mp hj).1
  have hs2 : ∀ j ∈ Finset.Icc 1 m, j ≠ 0 := fun _ hj ↦
    Nat.pos_iff_ne_zero.mp (mem_Icc.mp hj).1
  have hattach :
      (∑ j ∈ (Finset.Icc 1 (m + 1)).attach,
          (DirectSum.of _ (m + 1 - j.1) (TauCeti.stableHsymm R (m + 1 - j.1)) :
            TauCeti.SymmetricFunction R) *
            DirectSum.of _ j.1
              (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp (mem_Icc.mp j.2).1))) =
        (DirectSum.of _ (m + 1) (TauCeti.stablePsum R hk) : TauCeti.SymmetricFunction R) +
          ∑ j ∈ (Finset.Icc 1 m).attach,
            (DirectSum.of _ (m + 1 - j.1) (TauCeti.stableHsymm R (m + 1 - j.1)) :
              TauCeti.SymmetricFunction R) *
              DirectSum.of _ j.1
                (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp (mem_Icc.mp j.2).1)) := by
    rw [← hg_eq (Finset.Icc 1 (m + 1)) hs1, ← hg_eq (Finset.Icc 1 m) hs2, hIcc,
      Finset.sum_insert (by simp)]
    congr 1
    dsimp only [g]
    simp only [hk, ↓reduceDIte]
    have hzero : (DirectSum.of _ (m + 1 - (m + 1)) (TauCeti.stableHsymm R (m + 1 - (m + 1))) :
        TauCeti.SymmetricFunction R) = 1 := by
      have hz : ∀ (k : ℕ), k = 0 →
          (DirectSum.of _ k (TauCeti.stableHsymm R k) : TauCeti.SymmetricFunction R) = 1 := by
        rintro _ rfl
        rw [TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]
      exact hz (m + 1 - (m + 1)) (Nat.sub_self (m + 1))
    rw [hzero, one_mul]
  have hp_eq :
      (DirectSum.of _ (m + 1) (TauCeti.stablePsum R hk) : TauCeti.SymmetricFunction R) =
        ((m + 1 : ℕ) : R) • (DirectSum.of _ (m + 1) (TauCeti.stableHsymm R (m + 1)) :
            TauCeti.SymmetricFunction R) -
          ∑ j ∈ (Finset.Icc 1 m).attach,
            (DirectSum.of _ (m + 1 - j.1) (TauCeti.stableHsymm R (m + 1 - j.1)) :
              TauCeti.SymmetricFunction R) *
              DirectSum.of _ j.1
                (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp (mem_Icc.mp j.2).1)) :=
    eq_sub_of_add_eq (hattach.symm.trans hnewt.symm)
  rw [hp_eq]
  have hsub :
      (∑ j ∈ (Finset.Icc 1 m).attach,
          (DirectSum.of _ (m + 1 - j.1) (TauCeti.stableHsymm R (m + 1 - j.1)) :
            TauCeti.SymmetricFunction R) *
            DirectSum.of _ j.1
              (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp (mem_Icc.mp j.2).1))) =
        ∑ j ∈ (Finset.Icc 1 m).attach,
          ∑ δ ∈ compsOfWeight j.1,
            ((-1 : R) ^ (δ.length - 1) *
              ((if h : δ = [] then 0 else (δ.getLast h).val : ℕ) : R)) •
              ((Nat.toPNat (m + 1 - j.1) (by have := mem_Icc.mp j.2; omega) :: δ).map fun a ↦
                (DirectSum.of _ a.val (TauCeti.stableHsymm R a.val) :
                  TauCeti.SymmetricFunction R)).prod := by
    refine sum_congr rfl fun j _ ↦ ?_
    have hj := mem_Icc.mp j.2
    rw [ih j.1 (by omega) (Nat.pos_iff_ne_zero.mp hj.1), Finset.mul_sum]
    refine sum_congr rfl fun δ _ ↦ ?_
    rw [mul_smul_comm, List.map_cons, List.prod_cons, Nat.toPNat, PNat.mk_coe]
  rw [hsub]
  have hcomps :
      compsOfWeight (m + 1) =
        insert [Nat.toPNat (m + 1) (Nat.succ_pos m)]
          ((Finset.Icc 1 m).attach.biUnion fun j ↦
            (compsOfWeight j.1).image
              (fun δ ↦ Nat.toPNat (m + 1 - j.1) (by have := mem_Icc.mp j.2; omega) :: δ)) := by
    ext γ
    rw [mem_compsOfWeight_iff, mem_insert, mem_biUnion]
    constructor
    · intro hw
      rcases γ with _ | ⟨a, δ⟩
      · simp at hw
      · rcases δ with _ | ⟨b, δ'⟩
        · left
          rw [compWeight_singleton] at hw
          congr 1; apply PNat.eq; exact hw
        · right
          have hδpos : 1 ≤ compWeight (b :: δ') := by
            rw [compWeight_cons]; have := b.pos; omega
          have hδw : compWeight (b :: δ') ∈ Finset.Icc 1 m := by
            rw [compWeight_cons] at hw
            have ha := a.pos
            rw [mem_Icc]; omega
          refine ⟨⟨compWeight (b :: δ'), hδw⟩, mem_univ _, mem_image.mpr ⟨b :: δ',
            mem_compsOfWeight_iff.mpr rfl, ?_⟩⟩
          congr 1; apply PNat.eq
          rw [compWeight_cons] at hw
          change m + 1 - compWeight (b :: δ') = a.val; omega
    · rintro (rfl | ⟨j, -, hmem⟩)
      · rw [compWeight_singleton, Nat.toPNat, PNat.mk_coe]
      · rcases mem_image.mp hmem with ⟨δ, hδ, rfl⟩
        rw [compWeight_cons, mem_compsOfWeight_iff.mp hδ, Nat.toPNat, PNat.mk_coe]
        have := mem_Icc.mp j.2; omega
  have hnotmem :
      [Nat.toPNat (m + 1) (Nat.succ_pos m)] ∉
        (Finset.Icc 1 m).attach.biUnion fun j ↦
          (compsOfWeight j.1).image
            (fun δ ↦ Nat.toPNat (m + 1 - j.1) (by have := mem_Icc.mp j.2; omega) :: δ) := by
    rw [mem_biUnion]
    rintro ⟨j, -, hmem⟩
    rcases mem_image.mp hmem with ⟨δ, hδ, hEq⟩
    have hnil : δ = [] := (List.cons.inj hEq).2
    subst hnil
    have h0 := mem_compsOfWeight_iff.mp hδ
    have hj := mem_Icc.mp j.2
    simp at h0; omega
  symm
  rw [hcomps, Finset.sum_insert hnotmem, Finset.sum_biUnion, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  · congr 1
    · have hne1 : ([Nat.toPNat (m + 1) (Nat.succ_pos m)] : List ℕ+) ≠ [] := List.cons_ne_nil _ _
      have hlast0 :
          (if h : ([Nat.toPNat (m + 1) (Nat.succ_pos m)] : List ℕ+) = [] then 0
            else (([Nat.toPNat (m + 1) (Nat.succ_pos m)] : List ℕ+).getLast h).val) =
            m + 1 := by
        simp only [hne1, ↓reduceDIte, List.getLast_singleton]; rfl
      rw [hlast0]
      simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul, List.map_singleton,
        List.prod_singleton]
      rfl
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2), ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun δ hδ ↦ ?_
      have hj := mem_Icc.mp j.2
      have hδne : δ ≠ [] := by
        intro h0; subst h0; have h0 := mem_compsOfWeight_iff.mp hδ; simp at h0; omega
      have hlen : δ.length ≥ 1 := List.length_pos_iff.mpr hδne
      have hne1 : Nat.toPNat (m + 1 - j.1) (by omega) :: δ ≠ [] := List.cons_ne_nil _ _
      have hlast : (Nat.toPNat (m + 1 - j.1) (by omega) :: δ).getLast hne1 =
          δ.getLast hδne := List.getLast_cons hδne
      have hd1 :
          (if h : Nat.toPNat (m + 1 - j.1) (by omega) :: δ = [] then 0
            else ((Nat.toPNat (m + 1 - j.1) (by omega) :: δ).getLast h).val) =
            (δ.getLast hδne).val := by
        simp [hne1, hlast]
      have hd2 : (if h : δ = [] then 0 else (δ.getLast h).val) = (δ.getLast hδne).val := by
        simp [hδne]
      rw [hd1, hd2, List.length_cons, Nat.add_sub_cancel, ← neg_smul]
      congr 1
      rw [← Nat.sub_add_cancel hlen, pow_succ, Nat.sub_add_cancel hlen]
      ring
  · intro j₁ _ j₂ _ hj
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro γ h1 h2
    rcases mem_image.mp h1 with ⟨δ₁, _, rfl⟩
    rcases mem_image.mp h2 with ⟨δ₂, _, hEq⟩
    have hval := congrArg PNat.val (List.cons.inj hEq).1
    have hj₁ := mem_Icc.mp j₁.2
    have hj₂ := mem_Icc.mp j₂.2
    exact hj (Subtype.ext (by simp only [Nat.toPNat, PNat.mk_coe] at hval; omega))

private theorem prod_map_of_stableHsymm_eq_of_stableHsymmPart {R : Type*} [CommRing R] {n : ℕ}
    (γ : List ℕ+) (ν : n.Partition) (hγ : Multiset.ofList (γ.map PNat.val) = ν.parts) :
    (γ.map fun a ↦
        (DirectSum.of _ a.val (TauCeti.stableHsymm R a.val) :
          TauCeti.SymmetricFunction R)).prod =
      DirectSum.of _ n (TauCeti.stableHsymmPart R ν) := by
  rw [TauCeti.SymmetricFunction.of_stableHsymmPart, ← hγ, Multiset.map_coe, Multiset.prod_coe,
    List.map_map]
  rfl

/-- **Rational composition-refinement expansion of $p_k$**: over any commutative
$\mathbb{Q}$-algebra `R`, for `k ≠ 0`,
$p_k = \sum_{|\gamma|=k} (-1)^{\ell(\gamma)-1} (k / \ell(\gamma))
h_{\gamma_1}\cdots h_{\gamma_r}$. -/
theorem of_stablePsum_eq_sum_compsOfWeight_stableHsymm
    {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (hk : k ≠ 0) :
    (DirectSum.of _ k (TauCeti.stablePsum R hk) : TauCeti.SymmetricFunction R) =
      ∑ γ ∈ compsOfWeight k,
        algebraMap ℚ R ((-1 : ℚ) ^ (γ.length - 1) * (k : ℚ) / (γ.length : ℚ)) •
          (γ.map fun a ↦
            (DirectSum.of _ a.val (TauCeti.stableHsymm R a.val) :
              TauCeti.SymmetricFunction R)).prod := by
  rw [of_stablePsum_eq_sum_compsOfWeight_stableHsymm_getLast k hk]
  let f : List ℕ+ → k.Partition := fun γ ↦
    if hw : compWeight γ = k then Equiv.cast (congrArg Nat.Partition hw) (sortComp γ)
    else Nat.Partition.indiscrete k
  have hf_mem : ∀ γ ∈ compsOfWeight k, f γ ∈ (Finset.univ : Finset k.Partition) :=
    fun _ _ ↦ mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hf_mem]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to hf_mem]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hfib : (compsOfWeight k).filter (fun γ ↦ f γ = μ) =
      (compsOfWeight k).filter (fun γ ↦ Multiset.ofList (γ.map PNat.val) = μ.parts) := by
    ext γ
    simp only [mem_filter, mem_compsOfWeight_iff, and_congr_right_iff]
    intro hw
    have hfγ : f γ = Equiv.cast (congrArg Nat.Partition hw) (sortComp γ) := by
      simp only [f, hw, ↓reduceDIte]
    rw [hfγ]
    exact ⟨fun h ↦ by rw [← h, TauCeti.parts_equivCast hw, sortComp_parts],
      fun h ↦ Nat.Partition.ext (by rw [TauCeti.parts_equivCast hw, sortComp_parts, h])⟩
  rw [hfib]
  set C := (compsOfWeight k).filter (fun γ ↦ Multiset.ofList (γ.map PNat.val) = μ.parts)
  have hterm : ∀ γ ∈ C,
      (γ.map fun a ↦
          (DirectSum.of _ a.val (TauCeti.stableHsymm R a.val) :
            TauCeti.SymmetricFunction R)).prod =
        DirectSum.of _ k (TauCeti.stableHsymmPart R μ) := fun γ hγ ↦
    prod_map_of_stableHsymm_eq_of_stableHsymmPart γ μ (mem_filter.mp hγ).2
  have hlen : ∀ γ ∈ C, γ.length = μ.parts.card := fun γ hγ ↦ by
    rw [← List.length_map (f := PNat.val), ← Multiset.coe_card]
    exact congrArg Multiset.card (mem_filter.mp hγ).2
  have hpos : 0 < k := Nat.pos_iff_ne_zero.mpr hk
  have hs_pos : 0 < μ.parts.card := by
    by_contra h0
    have h0' : μ.parts.card = 0 := by omega
    rw [Multiset.card_eq_zero] at h0'
    have hs := μ.parts_sum
    rw [h0', Multiset.sum_zero] at hs
    omega
  have hlhs :
      (∑ γ ∈ C,
          algebraMap ℚ R ((-1 : ℚ) ^ (γ.length - 1) * (k : ℚ) / (γ.length : ℚ)) •
            (γ.map fun a ↦
              (DirectSum.of _ a.val (TauCeti.stableHsymm R a.val) :
                TauCeti.SymmetricFunction R)).prod) =
        (algebraMap ℚ R ((-1 : ℚ) ^ (μ.parts.card - 1) * (k : ℚ) / (μ.parts.card : ℚ)) *
          (C.card : R)) • DirectSum.of _ k (TauCeti.stableHsymmPart R μ) := by
    rw [sum_congr rfl fun γ hγ ↦ by rw [hterm γ hγ], ← Finset.sum_smul]
    congr 1
    rw [sum_congr rfl fun γ hγ ↦ by rw [hlen γ hγ], Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hrot := sum_getLast_filter_perm k μ hpos
  have hlast_sum :
      (∑ γ ∈ C,
          ((-1 : R) ^ (γ.length - 1) *
            ((if h : γ = [] then 0 else (γ.getLast h).val : ℕ) : R))) =
        algebraMap ℚ R ((-1 : ℚ) ^ (μ.parts.card - 1) * (k : ℚ) / (μ.parts.card : ℚ)) *
          (C.card : R) := by
    have hq :
        (∑ γ ∈ C, (if h : γ = [] then 0 else (γ.getLast h).val : ℚ)) =
          (k : ℚ) / (μ.parts.card : ℚ) * (C.card : ℚ) := by
      have hs0 : (μ.parts.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
      have hrot' :
          (∑ γ ∈ C, if h : γ = [] then 0 else (γ.getLast h).val) * μ.parts.card = k * C.card :=
        hrot
      have hq0 :
          ((∑ γ ∈ C, if h : γ = [] then 0 else (γ.getLast h).val : ℕ) : ℚ) * (μ.parts.card : ℚ) =
            (k : ℚ) * (C.card : ℚ) := by
        exact_mod_cast hrot'
      rw [Nat.cast_sum] at hq0
      have hq0' :
          (∑ γ ∈ C, (if h : γ = [] then 0 else (γ.getLast h).val : ℚ)) * (μ.parts.card : ℚ) =
            (k : ℚ) * (C.card : ℚ) := by
        convert hq0 using 2
        refine sum_congr rfl fun γ _ ↦ ?_
        split_ifs <;> simp
      field_simp [hs0]
      linarith
    have hcast :
        (∑ γ ∈ C, ((if h : γ = [] then 0 else (γ.getLast h).val : ℕ) : R)) =
          algebraMap ℚ R ((k : ℚ) / (μ.parts.card : ℚ) * (C.card : ℚ)) := by
      rw [← hq, map_sum]
      refine sum_congr rfl fun γ _ ↦ ?_
      split_ifs <;> simp
    rw [sum_congr rfl fun γ hγ ↦ by rw [hlen γ hγ], ← Finset.mul_sum, hcast,
      show (-1 : R) ^ (μ.parts.card - 1) = algebraMap ℚ R ((-1 : ℚ) ^ (μ.parts.card - 1)) by simp,
      show (C.card : R) = algebraMap ℚ R (C.card : ℚ) by simp, ← map_mul, ← map_mul]
    congr 1
    ring
  have hrhs :
      (∑ γ ∈ C,
          ((-1 : R) ^ (γ.length - 1) *
            ((if h : γ = [] then 0 else (γ.getLast h).val : ℕ) : R)) •
            (γ.map fun a ↦
              (DirectSum.of _ a.val (TauCeti.stableHsymm R a.val) :
                TauCeti.SymmetricFunction R)).prod) =
        (algebraMap ℚ R ((-1 : ℚ) ^ (μ.parts.card - 1) * (k : ℚ) / (μ.parts.card : ℚ)) *
          (C.card : R)) • DirectSum.of _ k (TauCeti.stableHsymmPart R μ) := by
    rw [sum_congr rfl fun γ hγ ↦ by rw [hterm γ hγ], ← Finset.sum_smul, hlast_sum]
  rw [hlhs, hrhs]

private theorem of_stablePsumPart_eq_prod {R : Type*} [CommRing R] {n : ℕ}
    {lam : n.Partition} {α : List ℕ+} (hα : (sortComp α).parts = lam.parts) :
    (DirectSum.of _ n (TauCeti.stablePsumPartBases R lam) : TauCeti.SymmetricFunction R) =
      ∏ i : Fin α.length,
        (DirectSum.of _ (α[i]).val (TauCeti.stablePsum R (α[i]).pos.ne') :
          TauCeti.SymmetricFunction R) := by
  rw [TauCeti.SymmetricFunction.of_stablePsumPart_bases]
  have hp : lam.parts = Multiset.ofList (α.map PNat.val) := by
    rw [← hα, sortComp_parts]
  have hpi :
      (Multiset.pmap (fun k hk ↦
          (DirectSum.of _ k (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp hk)) :
            TauCeti.SymmetricFunction R))
          lam.parts (fun _ hk ↦ lam.parts_pos hk)) =
        ↑(α.map fun a ↦
          (DirectSum.of _ a.val (TauCeti.stablePsum R a.pos.ne') :
            TauCeti.SymmetricFunction R)) := by
    have hmap : ∀ (l : List ℕ+) (hl : ∀ k ∈ (↑(l.map PNat.val) : Multiset ℕ), 0 < k),
        Multiset.pmap (fun k hk ↦
            (DirectSum.of _ k (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp hk)) :
              TauCeti.SymmetricFunction R))
            (↑(l.map PNat.val) : Multiset ℕ) hl =
          ↑(l.map fun a ↦
            (DirectSum.of _ a.val (TauCeti.stablePsum R a.pos.ne') :
              TauCeti.SymmetricFunction R)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hl
        let hl' : ∀ k ∈ List.map PNat.val t, 0 < k := fun k hk ↦ hl k (by
          rw [Multiset.mem_coe, List.map_cons]; exact List.mem_cons_of_mem _ hk)
        have hcons :
            (Multiset.pmap (fun k hk ↦
                (DirectSum.of _ k (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp hk)) :
                  TauCeti.SymmetricFunction R))
                (↑(List.map PNat.val (a :: t))) hl) =
              DirectSum.of _ a.val (TauCeti.stablePsum R a.pos.ne') ::ₘ
                Multiset.pmap (fun k hk ↦
                  (DirectSum.of _ k (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp hk)) :
                    TauCeti.SymmetricFunction R))
                  (↑(List.map PNat.val t)) hl' :=
          rfl
        rw [hcons, ih hl']
        rfl
    have h1 : ∀ (s : Multiset ℕ), s = ↑(α.map PNat.val) → ∀ (hs : ∀ k ∈ s, 0 < k),
        Multiset.pmap (fun k hk ↦ (DirectSum.of _ k (TauCeti.stablePsum R
            (Nat.pos_iff_ne_zero.mp hk)) : TauCeti.SymmetricFunction R)) s hs =
          ↑(α.map fun a ↦
            (DirectSum.of _ a.val (TauCeti.stablePsum R a.pos.ne') :
              TauCeti.SymmetricFunction R)) := by
      rintro _ rfl hs
      exact hmap α hs
    exact h1 lam.parts hp _
  rw [hpi, Multiset.prod_coe]
  have hfin : ∀ (m : ℕ) (f : Fin m → TauCeti.SymmetricFunction R),
      (List.ofFn f).prod = ∏ i : Fin m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]
  rw [← hfin α.length (fun i ↦
    (DirectSum.of _ (α[i]).val (TauCeti.stablePsum R (α[i]).pos.ne') :
      TauCeti.SymmetricFunction R))]
  congr 1
  exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private theorem hallInner_stablePsumPart_stableMsymm_of_expansion {R : Type*} [CommRing R]
    {n : ℕ} {lam μ : n.Partition} {α : List ℕ+} (hα : (sortComp α).parts = lam.parts)
    (c : ℕ+ → List ℕ+ → R)
    (hc : ∀ a : ℕ+,
      (DirectSum.of _ a.val (TauCeti.stablePsum R a.pos.ne') : TauCeti.SymmetricFunction R) =
        ∑ γ ∈ compsOfWeight a.val, c a γ •
          (γ.map fun b ↦
            (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) b.val
              (TauCeti.stableHsymm R b.val))).prod) :
    TauCeti.stableHallInner R n (TauCeti.stablePsumPartBases R lam) (TauCeti.stableMsymm R μ) =
      ∑ Γ ∈ (Fintype.piFinset fun i : Fin α.length ↦ compsOfWeight (α[i]).val).filter
          (fun Γ ↦ Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) = μ.parts),
        ∏ i : Fin α.length, c (α[i]) (Γ i) := by
  let hProd : List ℕ+ → TauCeti.SymmetricFunction R := fun γ ↦
    (γ.map fun b ↦
      (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) b.val
        (TauCeti.stableHsymm R b.val))).prod
  rw [← TauCeti.SymmetricFunction.hallInner_of_same, of_stablePsumPart_eq_prod hα]
  simp_rw [hc]
  rw [Finset.prod_univ_sum, map_sum, LinearMap.sum_apply, Finset.sum_filter]
  refine sum_congr rfl fun Γ hΓ ↦ ?_
  have hΓmem : ∀ i : Fin α.length, compWeight (Γ i) = (α[i]).val := fun i ↦
    mem_compsOfWeight_iff.mp ((Fintype.mem_piFinset.mp hΓ) i)
  have hprod_smul :
      (∏ i : Fin α.length, c (α[i]) (Γ i) • hProd (Γ i)) =
        (∏ i : Fin α.length, c (α[i]) (Γ i)) • ∏ i : Fin α.length, hProd (Γ i) := by
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
  have hprod_flat : (∏ i : Fin α.length, hProd (Γ i)) = hProd (List.ofFn Γ).flatten := by
    have hfin : ∀ (m : ℕ) (f : Fin m → TauCeti.SymmetricFunction R),
        (List.ofFn f).prod = ∏ i : Fin m, f i := by
      intro m f; induction m with
      | zero => simp
      | succ m ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]
    rw [← hfin α.length (fun i ↦ hProd (Γ i))]
    simp only [hProd, List.map_flatten, List.prod_flatten, List.map_ofFn]
    rfl
  have hw_flat : compWeight (List.ofFn Γ).flatten = n := by
    have hcw_eq : compWeight α = n := by
      rw [← (sortComp α).parts_sum, hα, lam.parts_sum]
    have hflat_w : compWeight (List.ofFn Γ).flatten =
        ((List.ofFn Γ).map compWeight).sum := by
      simp only [compWeight_def, List.map_flatten, List.sum_flatten, List.map_map]
      rfl
    rw [hflat_w, List.map_ofFn, List.sum_ofFn]
    calc
      ∑ i : Fin α.length, compWeight (Γ i) = ∑ i : Fin α.length, (α[i]).val :=
        sum_congr rfl fun i _ ↦ hΓmem i
      _ = compWeight α := by
        rw [compWeight_def, ← List.sum_ofFn]
        congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
      _ = n := hcw_eq
  let ν : n.Partition :=
    Equiv.cast (congrArg Nat.Partition hw_flat) (sortComp (List.ofFn Γ).flatten)
  have hν_parts : ν.parts = Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) := by
    rw [TauCeti.parts_equivCast hw_flat, sortComp_parts]
  have hh : hProd (List.ofFn Γ).flatten = DirectSum.of _ n (TauCeti.stableHsymmPart R ν) :=
    prod_map_of_stableHsymm_eq_of_stableHsymmPart _ ν hν_parts.symm
  rw [hprod_smul, hprod_flat, hh, map_smul, LinearMap.smul_apply, smul_eq_mul,
    TauCeti.SymmetricFunction.hallInner_of_same,
    TauCeti.stableHallInner_stableHsymmPart_stableMsymm]
  have heqv : ν = μ ↔ Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) = μ.parts :=
    ⟨fun h ↦ h ▸ hν_parts.symm, fun h ↦ Nat.Partition.ext (hν_parts.trans h)⟩
  simp only [List.map_flatten, List.map_ofFn] at heqv ⊢
  by_cases h1 : ν = μ
  · simp [h1, heqv.mp h1]
  · simp [h1, mt heqv.mpr h1]

/-- **Signed last-part refinement formula for $\langle p_\lambda, m_\mu \rangle_n$**: valid over
any commutative ring `R` and any composition `α` sorting to `λ`. -/
theorem stableHallInner_stablePsumPart_stableMsymm_getLast {R : Type*} [CommRing R]
    {n : ℕ} {lam μ : n.Partition} {α : List ℕ+} (hα : (sortComp α).parts = lam.parts) :
    TauCeti.stableHallInner R n (TauCeti.stablePsumPartBases R lam) (TauCeti.stableMsymm R μ) =
      ∑ Γ ∈ (Fintype.piFinset fun i : Fin α.length ↦ compsOfWeight (α[i]).val).filter
          (fun Γ ↦ Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) = μ.parts),
        ∏ i : Fin α.length,
          (-1 : R) ^ ((Γ i).length - 1) *
            ((if h : Γ i = [] then 0 else ((Γ i).getLast h).val : ℕ) : R) :=
  hallInner_stablePsumPart_stableMsymm_of_expansion hα
    (fun _ γ ↦ (-1 : R) ^ (γ.length - 1) *
      ((if h : γ = [] then 0 else (γ.getLast h).val : ℕ) : R))
    (fun a ↦ of_stablePsum_eq_sum_compsOfWeight_stableHsymm_getLast a.val a.pos.ne')

/-- **Rational composition-refinement formula for $\langle p_\lambda, m_\mu \rangle_n$**: over
any commutative $\mathbb{Q}$-algebra `R` and any composition `α` sorting to `λ`,
$$\langle p_\lambda, m_\mu \rangle_n = \sum_{\substack{\Gamma_i \models \alpha_i \\
\mathrm{sort}(\Gamma_1 \cdot \dots \cdot \Gamma_r) = \mu}} \prod_{i=0}^{r-1}
(-1)^{\ell(\Gamma_i)-1} \frac{\alpha_i}{\ell(\Gamma_i)}.$$ -/
theorem stableHallInner_stablePsumPart_stableMsymm {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} {lam μ : n.Partition} {α : List ℕ+} (hα : (sortComp α).parts = lam.parts) :
    TauCeti.stableHallInner R n (TauCeti.stablePsumPartBases R lam) (TauCeti.stableMsymm R μ) =
      ∑ Γ ∈ (Fintype.piFinset fun i : Fin α.length ↦ compsOfWeight (α[i]).val).filter
          (fun Γ ↦ Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) = μ.parts),
        ∏ i : Fin α.length,
          algebraMap ℚ R ((-1 : ℚ) ^ ((Γ i).length - 1) * ((α[i]).val : ℚ) / ((Γ i).length : ℚ)) :=
  hallInner_stablePsumPart_stableMsymm_of_expansion hα
    (fun a γ ↦ algebraMap ℚ R ((-1 : ℚ) ^ (γ.length - 1) * (a.val : ℚ) / (γ.length : ℚ)))
    (fun a ↦ of_stablePsum_eq_sum_compsOfWeight_stableHsymm a.val a.pos.ne')

/-- Specialization of `NSym.stableHallInner_stablePsumPart_stableMsymm` to `lam = sortComp α`. -/
theorem stableHallInner_stablePsumPart_stableMsymm_sortComp {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : List ℕ+) (μ : (compWeight α).Partition) :
    TauCeti.stableHallInner R (compWeight α)
        (TauCeti.stablePsumPartBases R (sortComp α)) (TauCeti.stableMsymm R μ) =
      ∑ Γ ∈ (Fintype.piFinset fun i : Fin α.length ↦ compsOfWeight (α[i]).val).filter
          (fun Γ ↦ Multiset.ofList (((List.ofFn Γ).flatten).map PNat.val) = μ.parts),
        ∏ i : Fin α.length,
          algebraMap ℚ R ((-1 : ℚ) ^ ((Γ i).length - 1) * ((α[i]).val : ℚ) / ((Γ i).length : ℚ)) :=
  stableHallInner_stablePsumPart_stableMsymm rfl

end NewtonAndRotation

/-! ### Non-Triviality Witnesses -/

section Witnesses

/-- Over any nontrivial commutative semiring `R`, the single monomial `M_{[2, 1]}` is not
symmetric, i.e., does not lie in the range of `NSym.symToQSym R`. -/
theorem monomialQSym_two_one_notMem_range_symToQSym (R : Type*) [CommSemiring R] [Nontrivial R] :
    (monomialQSym [(2 : ℕ+), 1] : QSym R) ∉ LinearMap.range (symToQSym R) := by
  intro hmem
  rw [mem_range_symToQSym_iff] at hmem
  have hperm : ([(2 : ℕ+), 1] : List ℕ+).Perm [(1 : ℕ+), 2] := List.Perm.swap 1 2 []
  have hcoeff := hmem [(2 : ℕ+), 1] [(1 : ℕ+), 2] hperm
  rw [coeffM_monomialQSym, coeffM_monomialQSym] at hcoeff
  have hne : ([(2 : ℕ+), 1] : List ℕ+) ≠ [(1 : ℕ+), 2] := by decide
  simp [hne] at hcoeff

/-- Explicit weight-`3` embedding evaluation:
`symWeightToQSym R 3 m_{(2, 1)} = M_{[2, 1]} + M_{[1, 2]}`. -/
theorem symWeightToQSym_stableMsymm_singletonSecondRow_one (R : Type*) [CommSemiring R] :
    symWeightToQSym R 3 (TauCeti.stableMsymm R (TauCeti.Nat.Partition.singletonSecondRow 1)) =
      monomialQSym [(2 : ℕ+), 1] + monomialQSym [(1 : ℕ+), 2] := by
  apply ext_coeffM; intro α
  rw [coeffM_symWeightToQSym_stableMsymm, map_add, coeffM_monomialQSym, coeffM_monomialQSym,
    TauCeti.Nat.Partition.singletonSecondRow_parts]
  have hne : ([(2 : ℕ+), 1] : List ℕ+) ≠ [(1 : ℕ+), 2] := by decide
  have h21 : (2 ::ₘ {1} : Multiset ℕ) = Multiset.ofList [2, 1] := by decide
  have h12p : ([1, 2] : List ℕ).Perm [2, 1] := List.Perm.swap 2 1 []
  by_cases h1 : α = [(2 : ℕ+), 1]
  · subst h1; simp [hne.symm, h21]
  · by_cases h2 : α = [(1 : ℕ+), 2]
    · subst h2; simp [hne, h21, h12p]
    · have hnot : Multiset.ofList (α.map PNat.val) ≠ 2 ::ₘ {1} := by
        intro hp
        have hperm : (α.map PNat.val).Perm [2, 1] :=
          Multiset.coe_eq_coe.mp (hp.trans h21)
        rcases α with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
        · exact absurd (List.Perm.length_eq hperm) (by decide)
        · have hlen := List.Perm.length_eq hperm
          simp only [List.length_map, List.length_cons, List.length_nil] at hlen
          omega
        · rcases List.perm_pair.mp hperm with h | h
          · rcases List.cons.inj h with ⟨ha, hb⟩
            have ha' : a = (2 : ℕ+) := PNat.eq ha
            have hb' : b = (1 : ℕ+) := PNat.eq (List.cons.inj hb).1
            exact h1 (by subst ha'; subst hb'; rfl)
          · rcases List.cons.inj h with ⟨ha, hb⟩
            have ha' : a = (1 : ℕ+) := PNat.eq ha
            have hb' : b = (2 : ℕ+) := PNat.eq (List.cons.inj hb).1
            exact h2 (by subst ha'; subst hb'; rfl)
        · have hlen := List.Perm.length_eq hperm
          simp only [List.length_map, List.length_cons, List.length_nil] at hlen
          omega
      simp [h1, h2, hnot, eq_comm]

/-- Over any commutative semiring `R`, the symmetrized sum `M_{[2, 1]} + M_{[1, 2]}` lies in the
range of `NSym.symToQSym R`. -/
theorem monomialQSym_two_one_add_one_two_mem_range_symToQSym (R : Type*) [CommSemiring R] :
    (monomialQSym [(2 : ℕ+), 1] + monomialQSym [(1 : ℕ+), 2] : QSym R) ∈
      LinearMap.range (symToQSym R) := by
  rw [← symWeightToQSym_stableMsymm_singletonSecondRow_one]
  exact symWeightToQSym_mem_range_symToQSym 3 _

end Witnesses

end NSym
