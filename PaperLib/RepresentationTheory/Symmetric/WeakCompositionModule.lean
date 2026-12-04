module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.RepresentationTheory.Rep.DirectSum
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.RepresentationTheory.Rep.OfMulAction
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# Weak-Composition Permutation Modules, Contingency Tables, and Frobenius Characteristics

This module develops the combinatorial and representation-theoretic correspondence between weak
compositions $\alpha = (\alpha_0, \dots, \alpha_{r-1}) \in \mathbb{N}^r$ summing to $n$,
ordered set partitions of $[n]$ of type $\alpha$, Young permutation modules $M^{\lambda(\alpha)}$,
contingency tables with prescribed row and column marginals, and products of complete homogeneous
symmetric functions $h_\alpha = \prod_{i=0}^{r-1} h_{\alpha_i}$.

## Main declarations

- `Combinatorics.OrderedSetPartitionOfType`: maps $B : \mathrm{Fin}\,n \to \mathrm{Fin}\,r$
  whose fibers have cardinalities $\alpha_0, \dots, \alpha_{r-1}$, equipped with `Fintype`,
  `DecidableEq`, and the left `Equiv.Perm (Fin n)` action $(g \cdot B)(j) = B(g^{-1} j)$.
- `Combinatorics.nonempty_orderedSetPartitionOfType_iff`: nonemptiness criterion
  $\sum_i \alpha_i = n$.
- `Combinatorics.ContingencyTable`, `Combinatorics.contingencyCount`: $\mathbb{N}$-valued
  $r \times s$ matrices with row sums $\alpha$ and column sums $\beta$, and their finite count.
- `Combinatorics.partitionOfWeakComp`, `Combinatorics.hsymmWeakComp`,
  `Combinatorics.of_hsymmWeakComp`: the partition $\lambda(\alpha) \vdash n$ formed by the nonzero
  parts of $\alpha$, the homogeneous symmetric function $h_{\lambda(\alpha)} \in \Lambda_R^n$,
  and its graded product formula $\prod_{i=0}^{r-1} h_{\alpha_i}$ in $\Lambda_R$.
- `Combinatorics.orderedSetPartitionOfTypeEquivQuotient`: the $S_n$-equivariant bijection between
  ordered set partitions of type $\alpha$ and left cosets $S_n / S_{\lambda(\alpha)}$.
- `Representation.weakPermutationModule`,
  `Representation.weakPermutationModuleEquivPermutationModule`: the permutation representation
  $R[\mathrm{OSP}(\alpha)]$ of $S_n$ and its equivalence with `TauCeti.permutationModule` for
  $\lambda(\alpha)$.
- `Representation.finrank_intertwiningMap_weakPermutationModule`,
  `Representation.finrank_intertwiningMap_directSum_weakPermutationModule`: over every field $K$,
  $\dim_K \mathrm{Hom}_{K[S_n]}(M^\alpha, M^\beta)$ equals the contingency-table count, and
  likewise for finite direct sums of weak-composition modules.
- `Combinatorics.hallInner_hsymmWeakComp`: over any commutative ring $R$, the stable Hall inner
  product $\langle h_\alpha, h_\beta \rangle_n$ equals the contingency-table count.
- `Representation.stableFrobeniusCharacteristic_weakPermutationModule`: the stable Frobenius
  characteristic of $M^\alpha_{\mathbb{C}}$ equals $h_\alpha \in \Lambda_{\mathbb{C}}^n$.
-/

public section

open scoped BigOperators

namespace Combinatorics

section OrderedSetPartition

/-- Ordered set partitions of `Fin n` into `r` labeled blocks of sizes prescribed by
`α : Fin r → ℕ`, represented as colorings `B : Fin n → Fin r` whose fiber over `i` has
cardinality `α i`. -/
structure OrderedSetPartitionOfType {n r : ℕ} (α : Fin r → ℕ) : Type where
  /-- Underlying block-assignment coloring `Fin n → Fin r`. -/
  val : Fin n → Fin r
  /-- Each labeled block `i : Fin r` has cardinality `α i`. -/
  property : ∀ i : Fin r, (Finset.univ.filter fun j ↦ val j = i).card = α i

/-- Equivalence between `OrderedSetPartitionOfType α` and the subtype of fiber-size-preserving
colorings `Fin n → Fin r`. -/
def OrderedSetPartitionOfType.equivSubtype {n r : ℕ} (α : Fin r → ℕ) :
    OrderedSetPartitionOfType (n := n) α ≃
      {B : Fin n → Fin r // ∀ i : Fin r, (Finset.univ.filter fun j ↦ B j = i).card = α i} where
  toFun B := ⟨B.val, B.property⟩
  invFun B := ⟨B.1, B.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two ordered set partitions of type `α` coincide if and only if their underlying maps
`Fin n → Fin r` agree pointwise. -/
@[ext]
theorem OrderedSetPartitionOfType.ext {n r : ℕ} {α : Fin r → ℕ}
    {B₁ B₂ : OrderedSetPartitionOfType (n := n) α} (h : ∀ j, B₁.1 j = B₂.1 j) : B₁ = B₂ := by
  cases B₁
  cases B₂
  simp only [OrderedSetPartitionOfType.mk.injEq]
  exact funext h

/-- Equality of ordered set partitions of type `α` is decidable. -/
instance instDecidableEqOrderedSetPartitionOfType {n r : ℕ} (α : Fin r → ℕ) :
    DecidableEq (OrderedSetPartitionOfType (n := n) α) :=
  (OrderedSetPartitionOfType.equivSubtype (n := n) α).decidableEq

/-- The type of ordered set partitions of a fixed weak-composition type `α` is finite. -/
instance instFintypeOrderedSetPartitionOfType {n r : ℕ} (α : Fin r → ℕ) :
    Fintype (OrderedSetPartitionOfType (n := n) α) :=
  Fintype.ofEquiv _ (OrderedSetPartitionOfType.equivSubtype (n := n) α).symm

/-- Each labeled block `i : Fin r` of `B : OrderedSetPartitionOfType α` has cardinality `α i`. -/
theorem OrderedSetPartitionOfType.card_filter_eq {n r : ℕ} {α : Fin r → ℕ}
    (B : OrderedSetPartitionOfType (n := n) α) (i : Fin r) :
    (Finset.univ.filter fun j ↦ B.1 j = i).card = α i :=
  B.property i

/-- Left action of `Equiv.Perm (Fin n)` on `OrderedSetPartitionOfType α` given by
`(g • B)(j) = B(g⁻¹ j)`. -/
instance instMulActionPermOrderedSetPartitionOfType {n r : ℕ} (α : Fin r → ℕ) :
    MulAction (Equiv.Perm (Fin n)) (OrderedSetPartitionOfType (n := n) α) where
  smul g B :=
    ⟨fun j ↦ B.1 (g⁻¹ j), fun i ↦ by
      refine (Finset.card_equiv g⁻¹ ?_).trans (B.property i)
      intro j
      simp⟩
  one_smul B := OrderedSetPartitionOfType.ext fun j ↦ by
    change B.1 ((1 : Equiv.Perm (Fin n))⁻¹ j) = B.1 j
    simp
  mul_smul g h B := OrderedSetPartitionOfType.ext fun j ↦ by
    change B.1 ((g * h)⁻¹ j) = B.1 (h⁻¹ (g⁻¹ j))
    simp [mul_inv_rev]

/-- Pointwise action formula for `Equiv.Perm (Fin n)` on `OrderedSetPartitionOfType α`. -/
@[simp, grind =]
theorem OrderedSetPartitionOfType.smul_apply {n r : ℕ} {α : Fin r → ℕ}
    (g : Equiv.Perm (Fin n)) (B : OrderedSetPartitionOfType (n := n) α) (j : Fin n) :
    (g • B).1 j = B.1 (g⁻¹ j) :=
  (rfl)

/-- An ordered set partition of `Fin n` of type `α : Fin r → ℕ` exists if and only if
`∑ i, α i = n`. -/
theorem nonempty_orderedSetPartitionOfType_iff {n r : ℕ} (α : Fin r → ℕ) :
    Nonempty (OrderedSetPartitionOfType (n := n) α) ↔ ∑ i, α i = n := by
  constructor
  · rintro ⟨B⟩
    have hsum : (∑ i : Fin r, (Finset.univ.filter fun j ↦ B.1 j = i).card) =
        Fintype.card (Fin n) := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := B.1) (s := Finset.univ) (t := Finset.univ) fun j _ ↦ Finset.mem_univ _).symm
    calc
      ∑ i : Fin r, α i = ∑ i : Fin r, (Finset.univ.filter fun j ↦ B.1 j = i).card :=
        Finset.sum_congr rfl fun i _ ↦ (B.property i).symm
      _ = n := by simpa [Fintype.card_fin] using hsum
  · intro hα
    obtain ⟨B, hB⟩ := TauCeti.exists_forall_card_filter_eq (α := Fin n) (d := α)
      (by simpa [Fintype.card_fin] using hα)
    exact ⟨⟨B, hB⟩⟩

end OrderedSetPartition

section ContingencyTables

/-- Nonnegative integer `r × s` matrices with row sums `α : Fin r → ℕ` and column sums
`β : Fin s → ℕ`. -/
structure ContingencyTable {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) : Type where
  /-- Matrix entries `val i j : ℕ`. -/
  val : Fin r → Fin s → ℕ
  /-- Row-sum marginal constraints `α` and column-sum marginal constraints `β`. -/
  property : (∀ i, ∑ j, val i j = α i) ∧ (∀ j, ∑ i, val i j = β j)

/-- Equivalence between `ContingencyTable α β` and the subtype of nonnegative `r × s` matrices
satisfying the marginal constraints `α` and `β`. -/
def ContingencyTable.equivSubtype {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    ContingencyTable α β ≃
      {M : Fin r → Fin s → ℕ // (∀ i, ∑ j, M i j = α i) ∧ (∀ j, ∑ i, M i j = β j)} where
  toFun M := ⟨M.val, M.property⟩
  invFun M := ⟨M.1, M.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two contingency tables with marginals `α` and `β` coincide iff all entries agree. -/
@[ext]
theorem ContingencyTable.ext {r s : ℕ} {α : Fin r → ℕ} {β : Fin s → ℕ}
    {M₁ M₂ : ContingencyTable α β} (h : ∀ i j, M₁.1 i j = M₂.1 i j) : M₁ = M₂ := by
  cases M₁
  cases M₂
  simp only [ContingencyTable.mk.injEq]
  exact funext fun i ↦ funext (h i)

/-- Equality of contingency tables is decidable. -/
instance instDecidableEqContingencyTable {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    DecidableEq (ContingencyTable α β) :=
  (ContingencyTable.equivSubtype α β).decidableEq

/-- Row-sum identity for a contingency table. -/
theorem ContingencyTable.row_sum_eq {r s : ℕ} {α : Fin r → ℕ} {β : Fin s → ℕ}
    (M : ContingencyTable α β) (i : Fin r) : ∑ j : Fin s, M.1 i j = α i :=
  M.property.1 i

/-- Column-sum identity for a contingency table. -/
theorem ContingencyTable.col_sum_eq {r s : ℕ} {α : Fin r → ℕ} {β : Fin s → ℕ}
    (M : ContingencyTable α β) (j : Fin s) : ∑ i : Fin r, M.1 i j = β j :=
  M.property.2 j

/-- Every entry of a contingency table is bounded above by its row sum `α i`. -/
theorem ContingencyTable.entry_le_rowSum {r s : ℕ} {α : Fin r → ℕ} {β : Fin s → ℕ}
    (M : ContingencyTable α β) (i : Fin r) (j : Fin s) : M.1 i j ≤ α i := by
  calc
    M.1 i j ≤ ∑ k : Fin s, M.1 i k :=
      Finset.single_le_sum (f := fun k ↦ M.1 i k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    _ = α i := M.row_sum_eq i

/-- Every entry of a contingency table is bounded above by its column sum `β j`. -/
theorem ContingencyTable.entry_le_colSum {r s : ℕ} {α : Fin r → ℕ} {β : Fin s → ℕ}
    (M : ContingencyTable α β) (i : Fin r) (j : Fin s) : M.1 i j ≤ β j := by
  calc
    M.1 i j ≤ ∑ k : Fin r, M.1 k j :=
      Finset.single_le_sum (f := fun k ↦ M.1 k j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = β j := M.col_sum_eq j

/-- The type of nonnegative integer contingency tables with prescribed marginals `α` and `β` is
finite. -/
instance instFintypeContingencyTable {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    Fintype (ContingencyTable α β) :=
  Fintype.ofEquiv
    {M : ∀ i : Fin r, Fin s → Fin (α i + 1) //
      (∀ i, ∑ j, (M i j : ℕ) = α i) ∧ (∀ j, ∑ i, (M i j : ℕ) = β j)}
    { toFun := fun M ↦ ⟨fun i j ↦ (M.1 i j : ℕ), M.2⟩
      invFun := fun M ↦
        ⟨fun i j ↦ ⟨M.1 i j, Nat.lt_succ_of_le (M.entry_le_rowSum i j)⟩, M.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ ContingencyTable.ext fun _ _ ↦ rfl }

/-- Transposing a contingency table exchanges row and column marginals. -/
def ContingencyTable.transposeEquiv {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    ContingencyTable α β ≃ ContingencyTable β α where
  toFun M := ⟨fun j i ↦ M.1 i j, M.property.2, M.property.1⟩
  invFun M := ⟨fun i j ↦ M.1 j i, M.property.2, M.property.1⟩
  left_inv _ := ContingencyTable.ext fun _ _ ↦ rfl
  right_inv _ := ContingencyTable.ext fun _ _ ↦ rfl

/-- The number of `r × s` nonnegative integer contingency tables with row sums `α` and column
sums `β`. -/
def contingencyCount {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) : ℕ :=
  Fintype.card (ContingencyTable α β)

/-- Definitional expansion of `Combinatorics.contingencyCount`. -/
theorem contingencyCount_def {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    contingencyCount α β = Fintype.card (ContingencyTable α β) :=
  (rfl)

/-- Transposing contingency tables shows `contingencyCount α β = contingencyCount β α`. -/
theorem contingencyCount_comm {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    contingencyCount α β = contingencyCount β α :=
  Fintype.card_congr (ContingencyTable.transposeEquiv α β)

/-- If the total row sum differs from the total column sum, there are no contingency tables with
marginals `α` and `β`. -/
theorem contingencyCount_eq_zero_of_sum_ne {r s : ℕ} {α : Fin r → ℕ} {β : Fin s → ℕ}
    (h : ∑ i, α i ≠ ∑ j, β j) : contingencyCount α β = 0 := by
  rw [contingencyCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun M ↦ h ?_⟩
  calc
    ∑ i : Fin r, α i = ∑ i : Fin r, ∑ j : Fin s, M.1 i j :=
      Finset.sum_congr rfl fun i _ ↦ (M.row_sum_eq i).symm
    _ = ∑ j : Fin s, ∑ i : Fin r, M.1 i j := Finset.sum_comm
    _ = ∑ j : Fin s, β j := Finset.sum_congr rfl fun j _ ↦ M.col_sum_eq j

end ContingencyTables

section WeakCompositionPartitionAndHsymm

/-- The partition of `n` obtained from the positive entries of a weak composition
`α : Fin r → ℕ` summing to `n`. -/
def partitionOfWeakComp {n r : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = n) : n.Partition :=
  Nat.Partition.ofSums n (Multiset.map α Finset.univ.val)
    (by simpa [Finset.sum_eq_multiset_sum] using hα)

/-- Definitional expansion of `Combinatorics.partitionOfWeakComp` via `Nat.Partition.ofSums`. -/
theorem partitionOfWeakComp_def {n r : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = n) :
    partitionOfWeakComp hα = Nat.Partition.ofSums n (Multiset.map α Finset.univ.val)
      (by simpa [Finset.sum_eq_multiset_sum] using hα) :=
  (rfl)

/-- The parts of `partitionOfWeakComp hα` are the positive entries of `α` with multiplicity. -/
@[simp, grind =]
theorem parts_partitionOfWeakComp {n r : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = n) :
    (partitionOfWeakComp hα).parts = (Multiset.map α Finset.univ.val).filter (0 < ·) := by
  rw [partitionOfWeakComp_def, Nat.Partition.ofSums_parts]
  exact Multiset.filter_congr fun k _ ↦ Nat.pos_iff_ne_zero.symm

private theorem prod_filter_pos_map {M : Type*} [CommMonoid M] (m : Multiset ℕ)
    (f : ℕ → M) (hf0 : f 0 = 1) :
    ((m.filter (0 < ·)).map f).prod = (m.map f).prod := by
  have hzero : ((m.filter (fun k ↦ ¬ 0 < k)).map f).prod = 1 := by
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    have hk0 : k = 0 := by
      have := (Multiset.mem_filter.mp hk).2
      omega
    rw [hk0, hf0]
  conv_rhs => rw [← Multiset.filter_add_not (0 < ·) m, Multiset.map_add, Multiset.prod_add,
    hzero, mul_one]

/-- The homogeneous symmetric function $h_{\lambda(\alpha)} \in \Lambda_R^n$ attached to a weak
composition `α : Fin r → ℕ` summing to `n`. -/
noncomputable def hsymmWeakComp (R : Type*) [CommSemiring R] {n r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i, α i = n) : TauCeti.stableSymmetricSubmodule R n :=
  TauCeti.stableHsymmPart R (partitionOfWeakComp hα)

/-- Definitional expansion of `Combinatorics.hsymmWeakComp`. -/
theorem hsymmWeakComp_def (R : Type*) [CommSemiring R] {n r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i, α i = n) :
    hsymmWeakComp R hα = TauCeti.stableHsymmPart R (partitionOfWeakComp hα) :=
  (rfl)

/-- In the graded ring of symmetric functions `TauCeti.SymmetricFunction R`, `hsymmWeakComp R hα`
equals the product `∏ i : Fin r, DirectSum.of _ (α i) (TauCeti.stableHsymm R (α i))`. -/
theorem of_hsymmWeakComp (R : Type*) [CommSemiring R] {n r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i, α i = n) :
    (DirectSum.of _ n (hsymmWeakComp R hα) : TauCeti.SymmetricFunction R) =
      ∏ i : Fin r, DirectSum.of _ (α i) (TauCeti.stableHsymm R (α i)) := by
  rw [hsymmWeakComp_def, TauCeti.SymmetricFunction.of_stableHsymmPart, parts_partitionOfWeakComp]
  have hf0 : DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) 0
      (TauCeti.stableHsymm R 0) = (1 : TauCeti.SymmetricFunction R) := by
    rw [TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]
  rw [prod_filter_pos_map (Multiset.map α Finset.univ.val)
    (fun k ↦ (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) k
      (TauCeti.stableHsymm R k) : TauCeti.SymmetricFunction R)) hf0,
    Multiset.map_map]
  rfl

end WeakCompositionPartitionAndHsymm

section EquivariantCosetBijection

private theorem exists_supportEquivSortedFin {n r : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = n) :
    ∃ e : {i : Fin r // 0 < α i} ≃ Fin ((partitionOfWeakComp hα).parts.sort (· ≥ ·)).length,
      ∀ i, ((partitionOfWeakComp hα).parts.sort (· ≥ ·)).get (e i) = α i.1 := by
  classical
  let μ := partitionOfWeakComp hα
  let L := μ.parts.sort (· ≥ ·)
  let f : {i : Fin r // 0 < α i} → ℕ := fun i ↦ α i.1
  let g : Fin L.length → ℕ := fun k ↦ L.get k
  have hcard (b : ℕ) :
      Fintype.card {i : {i : Fin r // 0 < α i} // f i = b} =
        Fintype.card {k : Fin L.length // g k = b} := by
    have hL_count : Multiset.count b (Multiset.map g Finset.univ.val) = μ.parts.count b := by
      have hlist : List.ofFn g = L := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp [g]
      have hcoe : Multiset.map g Finset.univ.val = (L : Multiset ℕ) := by
        calc
          Multiset.map g Finset.univ.val =
              Multiset.map g ((List.finRange L.length : List (Fin L.length)) : Multiset _) := by
            congr 1
          _ = ((List.ofFn g : List ℕ) : Multiset ℕ) := by
            rw [Multiset.map_coe, ← List.ofFn_eq_map]
          _ = (L : Multiset ℕ) := congrArg ((↑) : List ℕ → Multiset ℕ) hlist
      rw [hcoe, Multiset.sort_eq]
    have hf_count : Multiset.count b (Multiset.map f Finset.univ.val) = μ.parts.count b := by
      rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
      have hparts : μ.parts.count b =
          (Finset.univ.filter fun i : Fin r ↦ 0 < α i ∧ α i = b).card := by
        rw [parts_partitionOfWeakComp, Multiset.count_filter]
        split_ifs with hb
        · rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨h ▸ hb, h.symm⟩, fun h ↦ h.2.symm⟩
        · symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          exact hb (hi.2 ▸ hi.1)
      rw [hparts]
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, i.2, hi.2.symm⟩
      · rw [Finset.mem_filter] at hi
        exact ⟨⟨i, hi.2.1⟩, by simp [f, hi.2.2], rfl⟩
    have hcc : Multiset.count b (Multiset.map f Finset.univ.val) =
        Multiset.count b (Multiset.map g Finset.univ.val) := hf_count.trans hL_count.symm
    rw [Multiset.count_map, Multiset.count_map] at hcc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter_val, eq_comm (a := b)] using hcc
  let e : {i : Fin r // 0 < α i} ≃ Fin L.length :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun b ↦ Fintype.equivOfCardEq (hcard b)).trans
        (Equiv.sigmaFiberEquiv g))
  refine ⟨e, fun i ↦ ?_⟩
  change g (Equiv.sigmaFiberEquiv g
    ⟨f i, Fintype.equivOfCardEq (hcard (f i)) ⟨i, rfl⟩⟩) = f i
  exact (Fintype.equivOfCardEq (hcard (f i)) ⟨i, rfl⟩).2

private noncomputable def baseOrderedMap {n r : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = n) :
    Fin n → Fin r :=
  let e := Classical.choose (exists_supportEquivSortedFin hα)
  fun j ↦ (e.symm (TauCeti.youngBlock (partitionOfWeakComp hα) j)).1

private theorem baseOrderedMap_card {n r : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = n)
    (i : Fin r) :
    (Finset.univ.filter fun j ↦ baseOrderedMap hα j = i).card = α i := by
  classical
  let μ := partitionOfWeakComp hα
  let e := Classical.choose (exists_supportEquivSortedFin hα)
  have he : ∀ x, (μ.parts.sort (· ≥ ·)).get (e x) = α x.1 :=
    Classical.choose_spec (exists_supportEquivSortedFin hα)
  by_cases hi : 0 < α i
  · have hfilter : (Finset.univ.filter fun j ↦ baseOrderedMap hα j = i) =
        Finset.univ.filter fun j ↦ TauCeti.youngBlock μ j = e ⟨i, hi⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (e.symm (TauCeti.youngBlock μ j)).1 = i ↔ TauCeti.youngBlock μ j = e ⟨i, hi⟩
      constructor
      · intro h
        exact e.symm_apply_eq.mp (Subtype.ext h)
      · intro h
        rw [h, Equiv.symm_apply_apply]
    rw [hfilter, ← Fintype.card_subtype,
      ← Fintype.card_congr (TauCeti.youngBlockEquiv μ (e ⟨i, hi⟩)), Fintype.card_fin]
    simpa [List.get_eq_getElem] using he ⟨i, hi⟩
  · have hi0 : α i = 0 := Nat.eq_zero_of_not_pos hi
    rw [hi0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    have hpos := (e.symm (TauCeti.youngBlock μ j)).2
    change 0 < α (baseOrderedMap hα j) at hpos
    rw [hj] at hpos
    exact hi hpos

private theorem fiberSubgroup_baseOrderedMap {n r : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = n) :
    TauCeti.fiberSubgroup (baseOrderedMap hα) =
      TauCeti.youngSubgroup (partitionOfWeakComp hα) := by
  let e := Classical.choose (exists_supportEquivSortedFin hα)
  have hinj : Function.Injective (fun k ↦ (e.symm k).1) :=
    Subtype.val_injective.comp e.symm.injective
  have hcomp : baseOrderedMap hα = (fun k ↦ (e.symm k).1) ∘
      TauCeti.youngBlock (partitionOfWeakComp hα) := rfl
  rw [hcomp, TauCeti.fiberSubgroup_comp_of_injective hinj,
    TauCeti.youngSubgroup_eq_fiberSubgroup]

private noncomputable def toBaseOrderedRearrangement {n r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i, α i = n) :
    OrderedSetPartitionOfType (n := n) α ≃
      {c : Fin n → Fin r //
        ∀ i, (let _ := Classical.decEq (Fin r); (Finset.univ.filter fun a ↦ c a = i).card) =
          (let _ := Classical.decEq (Fin r);
            (Finset.univ.filter fun a ↦ baseOrderedMap hα a = i).card)} :=
  (OrderedSetPartitionOfType.equivSubtype (n := n) α).trans
    (Equiv.subtypeEquivRight fun c ↦ forall_congr' fun i ↦ by
      rw [← baseOrderedMap_card hα i]
      convert Iff.rfl)

/-- The canonical $S_n$-equivariant bijection between ordered set partitions of type `α` and left
cosets of the Young subgroup `TauCeti.youngSubgroup (partitionOfWeakComp hα)`. -/
noncomputable def orderedSetPartitionOfTypeEquivQuotient {n r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i, α i = n) :
    OrderedSetPartitionOfType (n := n) α ≃
      Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (partitionOfWeakComp hα) :=
  (toBaseOrderedRearrangement hα).trans
    ((TauCeti.quotientFiberSubgroupEquiv (baseOrderedMap hα)).symm.trans
      (Subgroup.quotientEquivOfEq (fiberSubgroup_baseOrderedMap hα)))

/-- The bijection `orderedSetPartitionOfTypeEquivQuotient` is `Equiv.Perm (Fin n)`-equivariant. -/
@[simp]
theorem orderedSetPartitionOfTypeEquivQuotient_smul {n r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i, α i = n) (g : Equiv.Perm (Fin n)) (B : OrderedSetPartitionOfType (n := n) α) :
    orderedSetPartitionOfTypeEquivQuotient hα (g • B) =
      g • orderedSetPartitionOfTypeEquivQuotient hα B := by
  let e₀ := toBaseOrderedRearrangement hα
  let e_fib := TauCeti.quotientFiberSubgroupEquiv (baseOrderedMap hα)
  let e_quot := Subgroup.quotientEquivOfEq (fiberSubgroup_baseOrderedMap hα)
  have hfib : e_fib (g • e_fib.symm (e₀ B)) = e₀ (g • B) := by
    apply Subtype.ext
    rw [TauCeti.quotientFiberSubgroupEquiv_smul, e_fib.apply_symm_apply]
    rfl
  have hfib' : e_fib.symm (e₀ (g • B)) = g • e_fib.symm (e₀ B) :=
    e_fib.injective (by rw [e_fib.apply_symm_apply, hfib])
  change e_quot (e_fib.symm (e₀ (g • B))) = g • e_quot (e_fib.symm (e₀ B))
  rw [hfib']
  set q := e_fib.symm (e₀ B)
  induction q using QuotientGroup.induction_on with
  | H x => rfl

end EquivariantCosetBijection

end Combinatorics

namespace Representation

section WeakPermutationModule

/-- The weak-composition permutation module $M^\alpha = R[\mathrm{OSP}(\alpha)]$ of
`Equiv.Perm (Fin n)` over a semiring `R`. -/
noncomputable def weakPermutationModule (R : Type*) [Semiring R] {n r : ℕ} (α : Fin r → ℕ) :
    Representation R (Equiv.Perm (Fin n))
      (MonoidAlgebra R (Combinatorics.OrderedSetPartitionOfType (n := n) α)) :=
  Representation.ofMulAction R (Equiv.Perm (Fin n))
    (Combinatorics.OrderedSetPartitionOfType (n := n) α)

/-- Definitional expansion of `Representation.weakPermutationModule`. -/
theorem weakPermutationModule_def (R : Type*) [Semiring R] {n r : ℕ} (α : Fin r → ℕ) :
    weakPermutationModule R (n := n) α =
      Representation.ofMulAction R (Equiv.Perm (Fin n))
        (Combinatorics.OrderedSetPartitionOfType (n := n) α) :=
  (rfl)

/-- Over any commutative ring `R`, the weak-composition permutation module
`weakPermutationModule R α` is equivalent to the Young permutation module
`TauCeti.permutationModule (partitionOfWeakComp hα)`. -/
noncomputable def weakPermutationModuleEquivPermutationModule (R : Type*) [CommRing R]
    {n r : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = n) :
    (weakPermutationModule R α).Equiv
      (TauCeti.permutationModule (R := R) (Combinatorics.partitionOfWeakComp hα)).ρ :=
  TauCeti.ofMulActionEquivCongr R
    (Combinatorics.orderedSetPartitionOfTypeEquivQuotient hα)
    (Combinatorics.orderedSetPartitionOfTypeEquivQuotient_smul hα)

/-- Over any field `K`, the character of `weakPermutationModule K α` at `σ` is the number of
ordered set partitions of type `α` fixed by `σ`, cast into `K`. -/
theorem character_weakPermutationModule (K : Type*) [Field K] {n r : ℕ} (α : Fin r → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (weakPermutationModule K α).character σ =
      (Nat.card {B : Combinatorics.OrderedSetPartitionOfType (n := n) α // σ • B = B} : K) := by
  rw [weakPermutationModule_def, TauCeti.char_ofMulAction]

end WeakPermutationModule

section IntertwiningOfMulAction

private noncomputable def intertwiningToOrbitFun (R : Type*) [Semiring R] {G X Y : Type*}
    [Group G] [MulAction G X] [MulAction G Y]
    (φ : IntertwiningMap (ofMulAction R G X) (ofMulAction R G Y)) :
    MulAction.orbitRel.Quotient G (X × Y) → R :=
  Quotient.lift (fun p : X × Y ↦ (φ (MonoidAlgebra.single p.1 (1 : R))).coeff p.2)
    fun p₁ p₂ h ↦ by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      change (φ (MonoidAlgebra.single (g • p₂.1) (1 : R))).coeff (g • p₂.2) =
        (φ (MonoidAlgebra.single p₂.1 (1 : R))).coeff p₂.2
      rw [← ofMulAction_single, φ.isIntertwining, coeff_ofMulAction, inv_smul_smul]

private noncomputable def orbitFunToIntertwining (R : Type*) [Semiring R] {G X Y : Type*}
    [Group G] [Fintype Y] [MulAction G X] [MulAction G Y]
    (c : MulAction.orbitRel.Quotient G (X × Y) → R) :
    IntertwiningMap (ofMulAction R G X) (ofMulAction R G Y) where
  toLinearMap :=
    (Finsupp.linearCombination R fun x : X ↦
      ∑ y : Y, c (Quotient.mk (MulAction.orbitRel G (X × Y)) (x, y)) •
        MonoidAlgebra.single y (1 : R)).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  isIntertwining' g := by
    refine MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.lsingle_apply,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single, one_smul, ofMulAction_single]
    rw [map_sum]
    simp only [map_smul, ofMulAction_single]
    refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun y ↦ ?_).symm
    have hq : Quotient.mk (MulAction.orbitRel G (X × Y)) (g • x, g • y) =
        Quotient.mk (MulAction.orbitRel G (X × Y)) (x, y) :=
      Quotient.sound ⟨g, rfl⟩
    simp only [MulAction.toPerm_apply]
    rw [hq]

/-- For a group `G` acting on a set `X` and a finite set `Y` over any commutative semiring `R`, the
`R`-module of `G`-intertwining maps `R[X] → R[Y]` is canonically isomorphic to `R`-valued
functions on the `G`-orbits of `X × Y`. -/
noncomputable def intertwiningMapOfMulActionEquiv (R : Type*) [CommSemiring R] {G X Y : Type*}
    [Group G] [Fintype Y] [MulAction G X] [MulAction G Y] :
    IntertwiningMap (ofMulAction R G X) (ofMulAction R G Y) ≃ₗ[R]
      (MulAction.orbitRel.Quotient G (X × Y) → R) where
  toFun := intertwiningToOrbitFun R
  invFun := orbitFunToIntertwining R
  map_add' φ ψ := by
    funext q
    induction q using Quotient.inductionOn with
    | _ p => simp [intertwiningToOrbitFun]
  map_smul' r φ := by
    funext q
    induction q using Quotient.inductionOn with
    | _ p => simp [intertwiningToOrbitFun]
  left_inv φ := by
    classical
    refine IntertwiningMap.ext (MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring ?_)
    simp only [orbitFunToIntertwining, intertwiningToOrbitFun, IntertwiningMap.coe_toLinearMap,
      LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.lsingle_apply,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single, one_smul, Quotient.lift_mk]
    ext y
    simp [MonoidAlgebra.coeff_single]
  right_inv c := by
    classical
    funext q
    induction q using Quotient.inductionOn with
    | _ p =>
      obtain ⟨x, y⟩ := p
      simp [intertwiningToOrbitFun, orbitFunToIntertwining, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]

/-- Over any field `K` (of arbitrary characteristic), the dimension of `IntertwiningMap` between
two finite permutation representations `K[X]` and `K[Y]` equals the number of `G`-orbits on
`X × Y`. -/
theorem finrank_intertwiningMap_ofMulAction (K : Type*) [Field K] {G X Y : Type*}
    [Group G] [Finite X] [Finite Y] [MulAction G X] [MulAction G Y] :
    Module.finrank K (IntertwiningMap (ofMulAction K G X) (ofMulAction K G Y)) =
      Nat.card (MulAction.orbitRel.Quotient G (X × Y)) := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  have : Fintype (MulAction.orbitRel.Quotient G (X × Y)) := Fintype.ofFinite _
  rw [(intertwiningMapOfMulActionEquiv K (G := G) (X := X) (Y := Y)).finrank_eq,
    Module.finrank_pi, Nat.card_eq_fintype_card]

private lemma intertwiningMapToDirectSum_inv_intertwining {R G ι : Type*} [Semiring R] [Monoid G]
    [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommMonoid V] [Module R V]
    {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (ρ : Representation R G V) (σ : ∀ i, Representation R G (W i))
    (f : ∀ i, ρ.IntertwiningMap (σ i)) (g : G) :
    (∑ i : ι, (DirectSum.lof R ι W i).comp (f i).toLinearMap) ∘ₗ ρ g =
      directSum σ g ∘ₗ (∑ i : ι, (DirectSum.lof R ι W i).comp (f i).toLinearMap) := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, DirectSum.lof_eq_of, directSum_apply,
    map_sum, DirectSum.lmap_of, IntertwiningMap.toLinearMap_apply,
    IntertwiningMap.isIntertwining]

/-- Universal isomorphism over a commutative semiring `R` identifying `G`-intertwining maps into a
finite external direct sum `⨁ i, W i` with tuples of intertwining maps into the individual
summands. -/
noncomputable def intertwiningMapToDirectSumEquiv {R G ι : Type*} [CommSemiring R] [Monoid G]
    [Fintype ι] {V : Type*} [AddCommMonoid V] [Module R V]
    {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (ρ : Representation R G V) (σ : ∀ i, Representation R G (W i)) :
    (ρ.IntertwiningMap (directSum σ)) ≃ₗ[R] (∀ i, ρ.IntertwiningMap (σ i)) := by
  classical
  exact
    { toFun := fun f i ↦ (componentIntertwiningMap σ i).comp f
      invFun := fun f ↦
        ⟨∑ i : ι, (DirectSum.lof R ι W i).comp (f i).toLinearMap,
          intertwiningMapToDirectSum_inv_intertwining ρ σ f⟩
      left_inv := fun f ↦ by
        refine IntertwiningMap.ext (LinearMap.ext fun v ↦ DirectSum.ext fun j ↦ ?_)
        simp only [IntertwiningMap.comp_toLinearMap, componentIntertwiningMap_toLinearMap,
          LinearMap.coe_sum, LinearMap.coe_comp, IntertwiningMap.coe_toLinearMap, Finset.sum_apply,
          Function.comp_apply, DirectSum.lof_eq_of, DirectSum.sum_apply, DirectSum.of_apply,
          Finset.sum_dite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      right_inv := fun f ↦ by
        funext i
        refine IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)
        simp only [IntertwiningMap.comp_toLinearMap, componentIntertwiningMap_toLinearMap,
          LinearMap.coe_comp, LinearMap.coe_sum, IntertwiningMap.coe_toLinearMap,
          Function.comp_apply, Finset.sum_apply, map_sum, DirectSum.component.of,
          Finset.sum_dite_eq', Finset.mem_univ, ↓reduceIte]
      map_add' := fun _ _ ↦ by funext i; ext v; simp
      map_smul' := fun _ _ ↦ by funext i; ext v; simp }

end IntertwiningOfMulAction

end Representation

namespace Combinatorics

section OrbitContingencyBijection

private noncomputable def jointTable {n r s : ℕ} {α : Fin r → ℕ} {β : Fin s → ℕ}
    (A : OrderedSetPartitionOfType (n := n) α) (B : OrderedSetPartitionOfType (n := n) β) :
    ContingencyTable α β where
  val i j := (Finset.univ.filter fun k : Fin n ↦ A.1 k = i ∧ B.1 k = j).card
  property := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hpart := Finset.card_eq_sum_card_fiberwise
        (f := B.1) (s := Finset.univ.filter fun k : Fin n ↦ A.1 k = i)
        (t := (Finset.univ : Finset (Fin s))) (fun _ _ ↦ Finset.mem_univ _)
      rw [A.2 i] at hpart
      rw [hpart]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
      ext k
      simp
    · have hpart := Finset.card_eq_sum_card_fiberwise
        (f := A.1) (s := Finset.univ.filter fun k : Fin n ↦ B.1 k = j)
        (t := (Finset.univ : Finset (Fin r))) (fun _ _ ↦ Finset.mem_univ _)
      rw [B.2 j] at hpart
      rw [hpart]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
      ext k
      simp [and_comm]

private theorem jointTable_smul {n r s : ℕ} {α : Fin r → ℕ} {β : Fin s → ℕ}
    (g : Equiv.Perm (Fin n)) (p : OrderedSetPartitionOfType (n := n) α ×
      OrderedSetPartitionOfType (n := n) β) :
    jointTable (g • p).1 (g • p).2 = jointTable p.1 p.2 := by
  ext i j
  dsimp only [jointTable]
  refine Finset.card_equiv g⁻¹ ?_
  intro k
  simp

/-- Bijection between `Equiv.Perm (Fin n)`-orbits on pairs of ordered set partitions of types `α`
and `β` (with `∑ i, α i = n`) and contingency tables with marginals `α` and `β`. -/
noncomputable def orbitRelQuotientOrderedSetPartitionEquivContingencyTable {n r s : ℕ}
    {α : Fin r → ℕ} {β : Fin s → ℕ} (hα : ∑ i, α i = n) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        (OrderedSetPartitionOfType (n := n) α × OrderedSetPartitionOfType (n := n) β) ≃
      ContingencyTable α β := by
  classical
  refine Equiv.ofBijective
    (Quotient.lift (fun p ↦ jointTable p.1 p.2) fun p₁ p₂ h ↦ by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact jointTable_smul g p₂)
    ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | _ p₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ p₂ =>
        change jointTable p₁.1 p₁.2 = jointTable p₂.1 p₂.2 at hq
        let f₁ : Fin n → Fin r × Fin s := fun k ↦ (p₁.1.1 k, p₁.2.1 k)
        let f₂ : Fin n → Fin r × Fin s := fun k ↦ (p₂.1.1 k, p₂.2.1 k)
        have hcard (ij : Fin r × Fin s) :
            Fintype.card {k : Fin n // f₁ k = ij} =
              Fintype.card {k : Fin n // f₂ k = ij} := by
          have hij := congrArg (fun M : ContingencyTable α β ↦ M.1 ij.1 ij.2) hq
          rw [Fintype.card_subtype, Fintype.card_subtype]
          simpa [jointTable, f₁, f₂, Prod.ext_iff] using hij
        let g : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun ij ↦ Fintype.equivOfCardEq (hcard ij)
        refine Quotient.sound ⟨g⁻¹, Prod.ext (OrderedSetPartitionOfType.ext fun k ↦ ?_)
          (OrderedSetPartitionOfType.ext fun k ↦ ?_)⟩
        · have hg : f₂ (g k) = f₁ k :=
            Equiv.ofFiberEquiv_map (fun ij ↦ Fintype.equivOfCardEq (hcard ij)) k
          simpa only [Prod.smul_fst, OrderedSetPartitionOfType.smul_apply, inv_inv] using
            congrArg Prod.fst hg
        · have hg : f₂ (g k) = f₁ k :=
            Equiv.ofFiberEquiv_map (fun ij ↦ Fintype.equivOfCardEq (hcard ij)) k
          simpa only [Prod.smul_snd, OrderedSetPartitionOfType.smul_apply, inv_inv] using
            congrArg Prod.snd hg
  · intro M
    have hsum : ∑ p : Fin r × Fin s, M.1 p.1 p.2 = Fintype.card (Fin n) := by
      rw [Fintype.sum_prod_type]
      calc
        ∑ i : Fin r, ∑ j : Fin s, M.1 i j = ∑ i : Fin r, α i :=
          Finset.sum_congr rfl fun i _ ↦ M.row_sum_eq i
        _ = n := hα
        _ = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    obtain ⟨f, hf⟩ := TauCeti.exists_forall_card_filter_eq (α := Fin n)
      (d := fun p : Fin r × Fin s ↦ M.1 p.1 p.2) hsum
    let A : OrderedSetPartitionOfType (n := n) α :=
      ⟨fun k ↦ (f k).1, fun i ↦ by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := fun k ↦ (f k).2) (s := Finset.univ.filter fun k : Fin n ↦ (f k).1 = i)
          (t := (Finset.univ : Finset (Fin s))) (fun _ _ ↦ Finset.mem_univ _)
        rw [hpart]
        calc
          ∑ j : Fin s, ((Finset.univ.filter fun k : Fin n ↦ (f k).1 = i).filter
              fun k : Fin n ↦ (f k).2 = j).card =
              ∑ j : Fin s, (Finset.univ.filter fun k : Fin n ↦ f k = (i, j)).card := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
            ext k
            simp [Prod.ext_iff]
          _ = ∑ j : Fin s, M.1 i j := Finset.sum_congr rfl fun j _ ↦ hf (i, j)
          _ = α i := M.row_sum_eq i⟩
    let B : OrderedSetPartitionOfType (n := n) β :=
      ⟨fun k ↦ (f k).2, fun j ↦ by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := fun k ↦ (f k).1) (s := Finset.univ.filter fun k : Fin n ↦ (f k).2 = j)
          (t := (Finset.univ : Finset (Fin r))) (fun _ _ ↦ Finset.mem_univ _)
        rw [hpart]
        calc
          ∑ i : Fin r, ((Finset.univ.filter fun k : Fin n ↦ (f k).2 = j).filter
              fun k : Fin n ↦ (f k).1 = i).card =
              ∑ i : Fin r, (Finset.univ.filter fun k : Fin n ↦ f k = (i, j)).card := by
            refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
            ext k
            simp [Prod.ext_iff, and_comm]
          _ = ∑ i : Fin r, M.1 i j := Finset.sum_congr rfl fun i _ ↦ hf (i, j)
          _ = β j := M.col_sum_eq j⟩
    refine ⟨Quotient.mk _ (A, B), ContingencyTable.ext fun i j ↦ ?_⟩
    simpa [jointTable, A, B, Prod.ext_iff] using hf (i, j)

end OrbitContingencyBijection

end Combinatorics

namespace Representation

section WeakPermutationIntertwining

/-- Over any field `K` (with no characteristic restriction), when `∑ i, α i = n`, the dimension of
the space of `Equiv.Perm (Fin n)`-intertwining maps from `weakPermutationModule K α` to
`weakPermutationModule K β` equals `Combinatorics.contingencyCount α β`. -/
theorem finrank_intertwiningMap_weakPermutationModule (K : Type*) [Field K] {n r s : ℕ}
    {α : Fin r → ℕ} {β : Fin s → ℕ} (hα : ∑ i, α i = n) :
    Module.finrank K
        (IntertwiningMap (weakPermutationModule K (n := n) α)
          (weakPermutationModule K (n := n) β)) =
      Combinatorics.contingencyCount α β := by
  rw [weakPermutationModule_def, weakPermutationModule_def,
    finrank_intertwiningMap_ofMulAction K,
    Nat.card_congr
      (Combinatorics.orbitRelQuotientOrderedSetPartitionEquivContingencyTable hα),
    Nat.card_eq_fintype_card, Combinatorics.contingencyCount_def]

/-- Over any field `K`, the dimension of `IntertwiningMap` between finite direct sums of
weak-composition permutation modules (with left summands summing to `n`) is the double sum of
contingency counts. -/
theorem finrank_intertwiningMap_directSum_weakPermutationModule (K : Type*) [Field K] {n : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ι → ℕ} {s : κ → ℕ}
    {α : ∀ i, Fin (r i) → ℕ} {β : ∀ j, Fin (s j) → ℕ}
    (hα : ∀ i, ∑ a, α i a = n) :
    Module.finrank K
        (IntertwiningMap
          (directSum fun i ↦ weakPermutationModule K (n := n) (α i))
          (directSum fun j ↦ weakPermutationModule K (n := n) (β j))) =
      ∑ i : ι, ∑ j : κ, Combinatorics.contingencyCount (α i) (β j) := by
  let e₁ := intertwiningMapFromDirectSumEquiv
    (fun i ↦ weakPermutationModule K (n := n) (α i))
    (directSum fun j ↦ weakPermutationModule K (n := n) (β j))
  let e₂ :
      (∀ i : ι, (weakPermutationModule K (n := n) (α i)).IntertwiningMap
        (directSum fun j ↦ weakPermutationModule K (n := n) (β j))) ≃ₗ[K]
      (∀ i : ι, ∀ j : κ, (weakPermutationModule K (n := n) (α i)).IntertwiningMap
        (weakPermutationModule K (n := n) (β j))) :=
    LinearEquiv.piCongrRight fun i ↦
      intertwiningMapToDirectSumEquiv (weakPermutationModule K (n := n) (α i))
        (fun j ↦ weakPermutationModule K (n := n) (β j))
  rw [(e₁.trans e₂).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact finrank_intertwiningMap_weakPermutationModule K (hα i)

/-- Finset-indexed direct-sum form of
`Representation.finrank_intertwiningMap_directSum_weakPermutationModule`. -/
theorem finrank_intertwiningMap_directSum_weakPermutationModule_finset (K : Type*) [Field K]
    {n : ℕ} {ι κ : Type*} (S : Finset ι) (T : Finset κ) {r : ι → ℕ} {s : κ → ℕ}
    {α : ∀ i, Fin (r i) → ℕ} {β : ∀ j, Fin (s j) → ℕ}
    (hα : ∀ i ∈ S, ∑ a, α i a = n) :
    Module.finrank K
        (IntertwiningMap
          (directSum fun i : S ↦ weakPermutationModule K (n := n) (α i.1))
          (directSum fun j : T ↦ weakPermutationModule K (n := n) (β j.1))) =
      ∑ i ∈ S, ∑ j ∈ T, Combinatorics.contingencyCount (α i) (β j) := by
  rw [finrank_intertwiningMap_directSum_weakPermutationModule K (fun i : S ↦ hα i.1 i.2),
    Finset.sum_coe_sort S (fun i ↦ ∑ j : T, Combinatorics.contingencyCount (α i) (β j.1))]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_coe_sort T (fun j ↦ Combinatorics.contingencyCount (α i) (β j))

end WeakPermutationIntertwining

end Representation

namespace Combinatorics

section HallInnerHsymmWeakComp

private theorem hsymmPart_weakComp_eq_prod (d : ℕ) (R : Type*) [CommSemiring R] {n s : ℕ}
    {β : Fin s → ℕ} (hβ : ∑ j, β j = n) :
    MvPolynomial.hsymmPart (Fin d) R (partitionOfWeakComp hβ) =
      ∏ j : Fin s, MvPolynomial.hsymm (Fin d) R (β j) := by
  rw [MvPolynomial.hsymmPart, parts_partitionOfWeakComp,
    prod_filter_pos_map _ _ (MvPolynomial.hsymm_zero (Fin d) R), Multiset.map_map]
  rfl

private theorem monomial_equivFunOnFinite_symm {d : ℕ} (R : Type*) [CommSemiring R]
    (γ : Fin d → ℕ) :
    (∏ k : Fin d, (MvPolynomial.X k : MvPolynomial (Fin d) R) ^ γ k) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) (1 : R) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  symm
  exact Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm γ)
    (fun k e ↦ (MvPolynomial.X k : MvPolynomial (Fin d) R) ^ e)
    (fun _ ↦ pow_zero _)

private theorem prod_monomial_one {σ ι : Type*} (R : Type*) [CommSemiring R] (t : Finset ι)
    (v : ι → σ →₀ ℕ) :
    (∏ i ∈ t, MvPolynomial.monomial (v i) (1 : R)) =
      MvPolynomial.monomial (∑ i ∈ t, v i) (1 : R) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
      mul_one]

/-- Over any commutative ring `R`, the stable Hall inner product of `hsymmWeakComp R hα` and
`hsymmWeakComp R hβ` equals `contingencyCount α β` cast into `R`. -/
theorem hallInner_hsymmWeakComp (R : Type*) [CommRing R] {n r s : ℕ}
    {α : Fin r → ℕ} {β : Fin s → ℕ} (hα : ∑ i, α i = n) (hβ : ∑ j, β j = n) :
    TauCeti.stableHallInner R n (hsymmWeakComp R hα) (hsymmWeakComp R hβ) =
      (contingencyCount α β : R) := by
  classical
  let d := max n r
  have hnd : n ≤ d := le_max_left n r
  have hrd : r ≤ d := le_max_right n r
  let μ := partitionOfWeakComp hα
  let ν := partitionOfWeakComp hβ
  have hμd : μ.parts.card ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    exact μ.card_parts_le.trans hnd
  rw [hsymmWeakComp_def, hsymmWeakComp_def, TauCeti.stableHallInner_eq_hallInner hnd,
    show TauCeti.stableSymmetricProj R n d (TauCeti.stableHsymmPart R μ) =
      ⟨MvPolynomial.hsymmPart (Fin d) R μ,
        TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩ from
      Subtype.ext (TauCeti.coe_stableSymmetricProj_stableHsymmPart d μ),
    show TauCeti.stableSymmetricProj R n d (TauCeti.stableHsymmPart R ν) =
      ⟨MvPolynomial.hsymmPart (Fin d) R ν,
        TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule ν⟩ from
      Subtype.ext (TauCeti.coe_stableSymmetricProj_stableHsymmPart d ν),
    TauCeti.hallInner_hsymmPart_left μ hμd]
  let αext : Fin d → ℕ := fun k ↦ if hk : k.1 < r then α ⟨k.1, hk⟩ else 0
  let u : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm αext
  have hαext_sum : ∑ k : Fin d, αext k = n := by
    have hsplit : ∑ k : Fin d, αext k =
        ∑ k ∈ (Finset.univ : Finset (Fin d)).filter (fun k : Fin d ↦ k.1 < r), αext k := by
      refine (Finset.sum_filter_of_ne fun k _ hk ↦ ?_).symm
      by_contra hlt
      exact hk (by simp [αext, hlt])
    rw [hsplit]
    have hbij : ∑ k ∈ (Finset.univ : Finset (Fin d)).filter (fun k : Fin d ↦ k.1 < r), αext k =
        ∑ i : Fin r, α i := by
      refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨Fin.castLE hrd i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun k hk ↦ by simp [αext, (Finset.mem_filter.mp hk).2])
    exact hbij.trans hα
  have hu_deg : u.degree = n := by
    rw [Finsupp.degree_eq_sum]
    simpa [u] using hαext_sum
  have hwp : TauCeti.weightPartition u hu_deg = μ := by
    refine Nat.Partition.ext ?_
    rw [TauCeti.weightPartition_parts, parts_partitionOfWeakComp]
    refine Multiset.ext.mpr fun a ↦ ?_
    by_cases ha : 0 < a
    · rw [Multiset.count_filter_of_pos ha, Multiset.count_map, Multiset.count_map,
        ← Finset.filter_val, ← Finset.card_def, ← Finset.filter_val, ← Finset.card_def]
      refine Finset.card_bij
        (fun k hk ↦ (⟨k.1, by
          have hk' := (Finset.mem_filter.mp hk).2
          by_contra hnot
          simp [u, αext, hnot] at hk'
          omega⟩ : Fin r))
        (fun k hk ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hk' := (Finset.mem_filter.mp hk).2
          have hlt : k.1 < r := by
            by_contra hnot
            simp [u, αext, hnot] at hk'
            omega
          simpa [u, αext, hlt] using hk')
        (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ?_)
      rw [Finset.mem_filter] at hi
      refine ⟨Fin.castLE hrd i, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [Finsupp.mem_support_iff]
        simpa [u, αext, i.2, ← hi.2] using ha.ne'
      · simpa [u, αext, i.2] using hi.2
    · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
      subst ha0
      have h0l : (0 : ℕ) ∉ Multiset.map (⇑u) u.support.val := by
        intro hmem
        obtain ⟨k, hk, hku⟩ := Multiset.mem_map.mp hmem
        exact (Finsupp.mem_support_iff.mp hk) hku
      rw [Multiset.count_eq_zero.mpr h0l, Multiset.count_filter_of_neg (lt_irrefl 0)]
  obtain ⟨e, he⟩ := TauCeti.exists_perm_mapDomain_eq_partWeight u hu_deg
  rw [hwp] at he
  have hsymm : (MvPolynomial.hsymmPart (Fin d) R ν).IsSymmetric :=
    (TauCeti.mem_symmetricHomogeneousSubmodule.mp
      (TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule ν)).1
  have hcoeff_symm :
      (MvPolynomial.hsymmPart (Fin d) R ν).coeff (TauCeti.partWeight (Fin d) μ) =
        (MvPolynomial.hsymmPart (Fin d) R ν).coeff u := by
    rw [← he]
    conv_lhs => rw [← hsymm e]
    exact MvPolynomial.coeff_rename_mapDomain _ e.injective _ _
  rw [hcoeff_symm, hsymmPart_weakComp_eq_prod d R hβ]
  simp_rw [TauCeti.hsymm_eq_sum_piAntidiag, monomial_equivFunOnFinite_symm]
  rw [Finset.prod_sum]
  simp_rw [prod_monomial_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  let P := (Finset.univ : Finset (Fin s)).pi fun j ↦
    Finset.piAntidiag (Finset.univ : Finset (Fin d)) (β j)
  let Q := P.filter fun M ↦
    (∑ x ∈ (Finset.univ : Finset (Fin s)).attach,
      Finsupp.equivFunOnFinite.symm (M x.1 x.2)) = u
  have hsum_ite :
      (∑ M ∈ P, if (∑ x ∈ (Finset.univ : Finset (Fin s)).attach,
          Finsupp.equivFunOnFinite.symm (M x.1 x.2)) = u then (1 : R) else 0) =
        (Q.card : R) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_ite]
  congr 1
  have hcard_Q : Q.card = Fintype.card (ContingencyTable α β) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun M ↦
          ⟨fun i j ↦ M.1 j (Finset.mem_univ j) (Fin.castLE hrd i), ?_, ?_⟩
        invFun := fun M ↦
          ⟨fun j _ k ↦ if hk : k.1 < r then M.1 ⟨k.1, hk⟩ j else 0, ?_⟩
        left_inv := fun M ↦ ?_
        right_inv := fun M ↦ ?_ }
    · intro i
      have hM_u := (Finset.mem_filter.mp M.2).2
      have hval := DFunLike.congr_fun hM_u (Fin.castLE hrd i)
      simp only [Finsupp.coe_finsetSum, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_apply,
        u, αext, Fin.val_castLE, i.2, ↓reduceDIte, Fin.eta] at hval
      rw [← hval]
      exact (Finset.sum_attach (Finset.univ : Finset (Fin s))
        (fun j ↦ M.1 j (Finset.mem_univ j) (Fin.castLE hrd i))).symm
    · intro j
      have hM_pi := (Finset.mem_pi.mp (Finset.mem_filter.mp M.2).1) j (Finset.mem_univ j)
      rw [Finset.mem_piAntidiag] at hM_pi
      have hsum_d : ∑ k : Fin d, M.1 j (Finset.mem_univ j) k = β j := hM_pi.1
      have hzero : ∀ k : Fin d, ¬ k.1 < r → M.1 j (Finset.mem_univ j) k = 0 := by
        intro k hk
        have hM_u := (Finset.mem_filter.mp M.2).2
        have hval := DFunLike.congr_fun hM_u k
        simp only [Finsupp.coe_finsetSum, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_apply,
          u, αext, hk, ↓reduceDIte] at hval
        have hle : M.1 j (Finset.mem_univ j) k ≤
            ∑ x ∈ (Finset.univ : Finset (Fin s)).attach, M.1 x.1 x.2 k :=
          Finset.single_le_sum (f := fun x : {x // x ∈ (Finset.univ : Finset (Fin s))} ↦
            M.1 x.1 x.2 k) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_attach _ ⟨j, Finset.mem_univ j⟩)
        omega
      have hsplit : ∑ k : Fin d, M.1 j (Finset.mem_univ j) k =
          ∑ k ∈ (Finset.univ : Finset (Fin d)).filter (fun k : Fin d ↦ k.1 < r),
            M.1 j (Finset.mem_univ j) k :=
        (Finset.sum_filter_of_ne fun k _ hk ↦ by
          by_contra hlt
          exact hk (hzero k hlt)).symm
      rw [← hsum_d, hsplit]
      exact (Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨Fin.castLE hrd i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_pi.mpr fun j _ ↦ ?_, DFunLike.ext _ _ fun k ↦ ?_⟩
      · rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
        have hsplit : (∑ l : Fin d, if hl : l.1 < r then M.1 ⟨l.1, hl⟩ j else 0) =
            ∑ l ∈ (Finset.univ : Finset (Fin d)).filter (fun l : Fin d ↦ l.1 < r),
              if hl : l.1 < r then M.1 ⟨l.1, hl⟩ j else 0 :=
          (Finset.sum_filter_of_ne fun l _ hl ↦ by
            by_contra hlt
            exact hl (by simp [hlt])).symm
        rw [hsplit]
        calc
          (∑ l ∈ (Finset.univ : Finset (Fin d)).filter (fun l : Fin d ↦ l.1 < r),
              if hl : l.1 < r then M.1 ⟨l.1, hl⟩ j else 0) =
              ∑ i : Fin r, M.1 i j := by
            refine Finset.sum_bij (fun l hl ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun l₁ _ l₂ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun i _ ↦ ⟨Fin.castLE hrd i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
              (fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2])
          _ = β j := M.col_sum_eq j
      · simp only [Finsupp.coe_finsetSum, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_apply,
          u, αext]
        by_cases hk : k.1 < r
        · simp only [hk, ↓reduceDIte]
          rw [Finset.sum_attach (Finset.univ : Finset (Fin s)) (fun j ↦ M.1 ⟨k.1, hk⟩ j)]
          exact M.row_sum_eq ⟨k.1, hk⟩
        · simp [hk]
    · refine Subtype.ext (funext fun j ↦ funext fun hj ↦ funext fun k ↦ ?_)
      by_cases hk : k.1 < r
      · simp [hk]
      · have hM_u := (Finset.mem_filter.mp M.2).2
        have hval := DFunLike.congr_fun hM_u k
        simp only [Finsupp.coe_finsetSum, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_apply,
          u, αext, hk, ↓reduceDIte] at hval
        have hle : M.1 j hj k ≤
            ∑ x ∈ (Finset.univ : Finset (Fin s)).attach, M.1 x.1 x.2 k :=
          Finset.single_le_sum (f := fun x : {x // x ∈ (Finset.univ : Finset (Fin s))} ↦
            M.1 x.1 x.2 k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨j, hj⟩)
        have hzero : M.1 j hj k = 0 := by omega
        simp [hk, hzero]
    · refine ContingencyTable.ext fun i j ↦ ?_
      simp [i.2]
  exact hcard_Q.trans (contingencyCount_def α β).symm

/-- Bilinearity corollary for the stable Hall inner product of finite sums of `hsymmWeakComp`. -/
theorem hallInner_sum_hsymmWeakComp (R : Type*) [CommRing R] {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {r : ι → ℕ} {s : κ → ℕ}
    {α : ∀ i, Fin (r i) → ℕ} {β : ∀ j, Fin (s j) → ℕ}
    (hα : ∀ i, ∑ a, α i a = n) (hβ : ∀ j, ∑ b, β j b = n) :
    TauCeti.stableHallInner R n
        (∑ i : ι, hsymmWeakComp R (hα i)) (∑ j : κ, hsymmWeakComp R (hβ j)) =
      ((∑ i : ι, ∑ j : κ, contingencyCount (α i) (β j)) : R) := by
  simp only [map_sum, LinearMap.sum_apply, hallInner_hsymmWeakComp]
  exact Finset.sum_comm

end HallInnerHsymmWeakComp

end Combinatorics

namespace Representation

section FrobeniusCharacteristicWeakComp

/-- The degree-$n$ stable Frobenius characteristic of the complex weak-composition permutation
module `weakPermutationModule ℂ α` equals `Combinatorics.hsymmWeakComp ℂ hα`. -/
theorem stableFrobeniusCharacteristic_weakPermutationModule {n r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i, α i = n) :
    TauCeti.stableFrobeniusCharacteristicHomogeneous n
        (TauCeti.ClassFunction.ofCharacter (weakPermutationModule ℂ α)) =
      Combinatorics.hsymmWeakComp ℂ hα := by
  let μ := Combinatorics.partitionOfWeakComp hα
  have hchar : (weakPermutationModule ℂ α).character =
      (TauCeti.permutationModule (R := ℂ) μ).ρ.character :=
    Representation.char_iso (weakPermutationModuleEquivPermutationModule ℂ hα)
  have hcf : TauCeti.ClassFunction.ofCharacter (weakPermutationModule ℂ α) =
      ∑ lam : n.Partition, (TauCeti.kostkaNumber lam μ : ℂ) •
        TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ lam).ρ := by
    ext σ
    rw [TauCeti.ClassFunction.ofCharacter_apply, hchar, TauCeti.char_permutationModule]
    have hq : (Nat.card {q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ // σ • q = q} : ℚ) =
        ∑ lam : n.Partition,
          (TauCeti.kostkaNumber lam μ : ℚ) * TauCeti.spechtChar lam σ := by
      rw [← TauCeti.char_permutationModule (R := ℚ) μ σ]
      exact TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar μ σ
    have hc := congrArg (Rat.cast : ℚ → ℂ) hq
    push_cast at hc
    rw [hc]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ,
      TauCeti.character_spechtModuleℂ_intCast]
  rw [hcf, map_sum]
  simp only [map_smul, TauCeti.stableFrobeniusCharacteristicHomogeneous_spechtCharacter]
  exact (TauCeti.stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur μ).symm

/-- Graded symmetric-function form: the stable Frobenius characteristic sends
`weakPermutationModule ℂ α` to `∏ i : Fin r, DirectSum.of _ (α i) (TauCeti.stableHsymm ℂ (α i))`.
-/
theorem stableFrobeniusCharacteristic_weakPermutationModule_eq_prod {n r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i, α i = n) :
    TauCeti.stableFrobeniusCharacteristic n
        (TauCeti.ClassFunction.ofCharacter (weakPermutationModule ℂ α)) =
      ∏ i : Fin r, DirectSum.of _ (α i) (TauCeti.stableHsymm ℂ (α i)) := by
  rw [TauCeti.stableFrobeniusCharacteristic_apply,
    stableFrobeniusCharacteristic_weakPermutationModule hα,
    Combinatorics.of_hsymmWeakComp ℂ hα]

end FrobeniusCharacteristicWeakComp

end Representation

namespace Combinatorics

section Witnesses

/-- Concrete contingency count for `n = 4`, `α = ![2, 2]`, and `β = ![1, 3]`: there are
precisely two $2 \times 2$ nonnegative integer matrices with row sums $(2, 2)$ and column sums
$(1, 3)$. -/
theorem contingencyCount_two_two_one_three :
    contingencyCount ![2, 2] ![1, 3] = 2 := by
  rw [contingencyCount_def]
  have e : ContingencyTable ![2, 2] ![1, 3] ≃ Fin 2 :=
    { toFun := fun M ↦ ⟨M.1 0 0, by have h := M.entry_le_colSum 0 0; simp at h; omega⟩
      invFun := fun a ↦
        ⟨fun i j ↦ match i, j with
          | 0, 0 => a.1
          | 0, 1 => 2 - a.1
          | 1, 0 => 1 - a.1
          | 1, 1 => 1 + a.1,
          fun i ↦ by rw [Fin.sum_univ_two]; fin_cases i <;> dsimp <;> omega,
          fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> dsimp <;> omega⟩
      left_inv := fun M ↦ ContingencyTable.ext fun i j ↦ by
        have r0 := M.row_sum_eq 0
        have r1 := M.row_sum_eq 1
        have c0 := M.col_sum_eq 0
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at r0 r1 c0
        fin_cases i <;> fin_cases j <;> dsimp <;> omega
      right_inv := fun a ↦ Fin.ext rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 2)

end Witnesses

end Combinatorics

namespace Representation

section Witnesses

/-- Concrete witness at `n = 4`, `α = ![2, 2]`, and `β = ![1, 3]`: over any field `K`,
the intertwining dimension of `weakPermutationModule` equals `2`, matching the stable Hall inner
product of `hsymmWeakComp`. -/
theorem witness_weakPermutationModule_two_two_one_three (K : Type*) [Field K] :
    Module.finrank K
        (IntertwiningMap (weakPermutationModule K (n := 4) ![2, 2])
          (weakPermutationModule K (n := 4) ![1, 3])) = 2 ∧
      TauCeti.stableHallInner K 4
          (Combinatorics.hsymmWeakComp K (n := 4) (α := ![2, 2]) (by decide))
          (Combinatorics.hsymmWeakComp K (n := 4) (α := ![1, 3]) (by decide)) =
        (Module.finrank K
          (IntertwiningMap (weakPermutationModule K (n := 4) ![2, 2])
            (weakPermutationModule K (n := 4) ![1, 3])) : K) := by
  have hfin : Module.finrank K
      (IntertwiningMap (weakPermutationModule K (n := 4) ![2, 2])
        (weakPermutationModule K (n := 4) ![1, 3])) = 2 := by
    rw [finrank_intertwiningMap_weakPermutationModule K (n := 4) (α := ![2, 2]) (β := ![1, 3])
      (by decide), Combinatorics.contingencyCount_two_two_one_three]
  refine ⟨hfin, ?_⟩
  rw [hfin, Combinatorics.hallInner_hsymmWeakComp K (n := 4) (α := ![2, 2]) (β := ![1, 3])
    (by decide) (by decide), Combinatorics.contingencyCount_two_two_one_three]

end Witnesses

end Representation
