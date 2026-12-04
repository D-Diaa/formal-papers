module

public import PaperLib.SetTheory.Cardinal.IdealSaturation
public import PaperLib.Order.Filter.Stationary
public import Mathlib.Data.Nat.Nth
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Suitable Filters, Saturated Filters, Partitions, and Binary Trees

This module develops saturated filters (`Filter.IsSaturated`), increasing-minimum partitions of
$\mathbb{N}$ modulo a filter (`Filter.NatPartition`), canonical binary trees of filter-large sets
with vanishing intersection (`Filter.BinaryTree`), and suitable filters (`Filter.IsSuitable`).

## Main declarations

- `Filter.IsSaturated`, `Filter.isSaturated_def`, `Filter.isSaturated_iff`,
  `Filter.isSaturated_iff_forall`, `Filter.IsSaturated.mono`, `Filter.IsSaturated.mk_lt`,
  `Ultrafilter.isSaturated_two`, `Ultrafilter.isSaturated_of_two_le`,
  `Ultrafilter.isSaturated_lift_two_pow_aleph0`, `Ultrafilter.isSaturated_two_pow_aleph0`,
  `Ultrafilter.isSaturated_aleph_one`, `Filter.not_isSaturated_aleph0_cofinite`: saturation of
  filters via their negligible ideals, together with $2$-saturation of ultrafilters and failure
  of $\aleph_0$-saturation for `Filter.cofinite`.
- `Filter.NatPartition`, `Filter.NatPartition.dom`, `Filter.NatPartition.minBlock`,
  `Filter.instPartialOrderNatPartition`, `Filter.NatPartition.dropPrefix`,
  `Filter.NatPartition.dropIndexSet`, `Filter.NatPartition.singletons`: refinement poset
  $\mathcal{P}_{\mathcal{F}}$ of partitions of $\mathbb{N}$ into $\mathcal{F}$-negligible
  nonempty blocks with strictly increasing minima.
- `Filter.NonemptyBitWord`, `Filter.binVal`, `Filter.wordIndex`, `Filter.wordEquivNat`,
  `Filter.bitPrefix`: nonempty binary words $2^{<\omega}_*$ and their canonical
  length-lexicographic equivalence with $\mathbb{N}$.
- `Filter.BinaryTree`, `Filter.BinaryTree.branchZero`, `Filter.BinaryTree.branchOne`,
  `Filter.IsSuitable`, `Filter.IsSaturated.isSuitable`, `Ultrafilter.isSuitable`,
  `Filter.cofiniteBinaryTree`, `Filter.exists_binaryTree_cofinite`,
  `Filter.not_isSuitable_cofinite`: binary trees of filter-large sets with empty intersection,
  suitability of $2^{\aleph_0}$-saturated filters and ultrafilters, and a negative witness at
  `Filter.cofinite`.
-/

public section

open Filter Set Cardinal
open scoped Cardinal

universe u

namespace Filter

/-! ### Saturated filters -/

section Saturated

variable {α : Type u}

/-- A filter $F$ on $\alpha$ is *$\kappa$-saturated* if its dual negligible ideal
`F.negligibleIdeal` is $\kappa$-saturated, i.e., every antichain modulo `F.negligibleIdeal` has
cardinality strictly less than $\kappa$. -/
def IsSaturated (F : Filter α) (κ : Cardinal.{u}) : Prop :=
  F.negligibleIdeal.IsSaturated κ

/-- Definitional equality unfolding `Filter.IsSaturated`. -/
theorem isSaturated_def (F : Filter α) (κ : Cardinal.{u}) :
    F.IsSaturated κ = F.negligibleIdeal.IsSaturated κ := by
  rfl

/-- Logical equivalence unfolding `Filter.IsSaturated`. -/
@[simp, grind =]
theorem isSaturated_iff {F : Filter α} {κ : Cardinal.{u}} :
    F.IsSaturated κ ↔ F.negligibleIdeal.IsSaturated κ := by
  exact Iff.rfl

/-- Quantification unfolding `Filter.IsSaturated` directly in terms of modulo-negligible
antichains. -/
theorem isSaturated_iff_forall {F : Filter α} {κ : Cardinal.{u}} :
    F.IsSaturated κ ↔ ∀ A : Set (Set α), F.negligibleIdeal.IsModAntichain A → #A < κ := by
  exact Iff.rfl

/-- Saturation of a filter is monotone in the cardinal bound $\kappa$. -/
theorem IsSaturated.mono {F : Filter α} {κ μ : Cardinal.{u}}
    (hle : κ ≤ μ) (h : F.IsSaturated κ) : F.IsSaturated μ :=
  Order.Ideal.IsSaturated.mono hle h

/-- Every antichain modulo `F.negligibleIdeal` has cardinality strictly below $\kappa$ when `F` is
$\kappa$-saturated. -/
theorem IsSaturated.mk_lt {F : Filter α} {κ : Cardinal.{u}} (h : F.IsSaturated κ)
    {A : Set (Set α)} (hA : F.negligibleIdeal.IsModAntichain A) : #A < κ :=
  h A hA

/-- Negative witness: on any infinite type $\alpha$, `Filter.cofinite` is not
$\aleph_0$-saturated. -/
theorem not_isSaturated_aleph0_cofinite [Infinite α] :
    ¬ (Filter.cofinite : Filter α).IsSaturated (Cardinal.lift.{u} ℵ₀) := by
  intro hsat
  apply Order.Ideal.not_isSaturated_aleph0_finiteIdeal (α := α)
  intro A hA
  have hA' : (Filter.cofinite : Filter α).negligibleIdeal.IsModAntichain A := by
    refine ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · simpa [Filter.negligibleIdeal_cofinite] using hA.1 a ha
    · simpa [Filter.negligibleIdeal_cofinite] using hA.2 ha hb hab
  simpa only [Cardinal.lift_aleph0] using hsat A hA'

end Saturated

end Filter

namespace Ultrafilter

/-- Every ultrafilter $U$ on $\alpha$ is $2$-saturated: any antichain modulo `U.negligibleIdeal`
contains at most one set, so its cardinality is strictly less than $2$. -/
theorem isSaturated_two {α : Type u} (U : Ultrafilter α) :
    (U : Filter α).IsSaturated 2 := by
  intro A hA
  have hsub : A.Subsingleton := by
    intro a ha b hb
    by_contra hne
    have haU : a ∈ (U : Filter α) := by
      have hnot := hA.1 a ha
      rw [Filter.mem_negligibleIdeal_iff] at hnot
      exact U.compl_notMem_iff.mp hnot
    have hbU : b ∈ (U : Filter α) := by
      have hnot := hA.1 b hb
      rw [Filter.mem_negligibleIdeal_iff] at hnot
      exact U.compl_notMem_iff.mp hnot
    have hinterU : a ∩ b ∈ (U : Filter α) := Filter.inter_mem haU hbU
    have hinterI : (a ∩ b)ᶜ ∈ (U : Filter α) := by
      simpa [Filter.mem_negligibleIdeal_iff] using hA.2 ha hb hne
    exact U.neBot.ne (Filter.empty_mem_iff_bot.mp
      (Set.inter_compl_self (a ∩ b) ▸ Filter.inter_mem hinterU hinterI))
  have hle1 : #A ≤ 1 :=
    Cardinal.le_one_iff_subsingleton.mpr ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
  exact lt_of_le_of_lt hle1 one_lt_two

/-- Every ultrafilter $U$ on $\alpha$ is $\kappa$-saturated for any cardinal $\kappa \ge 2$. -/
theorem isSaturated_of_two_le {α : Type u} (U : Ultrafilter α) {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    (U : Filter α).IsSaturated κ :=
  U.isSaturated_two.mono hκ

/-- Every ultrafilter $U$ on $\alpha$ is $\mathrm{lift}(2^{\aleph_0})$-saturated. -/
theorem isSaturated_lift_two_pow_aleph0 {α : Type u} (U : Ultrafilter α) :
    (U : Filter α).IsSaturated (Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ ℵ₀)) := by
  refine U.isSaturated_of_two_le ?_
  have h2 : (2 : Cardinal.{0}) ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
    calc (2 : Cardinal.{0}) = 2 ^ (1 : Cardinal.{0}) := (pow_one _).symm
      _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero one_le_aleph0
  simpa using Cardinal.lift_le.mpr h2

/-- Every ultrafilter on $\mathbb{N}$ is $2^{\aleph_0}$-saturated. -/
theorem isSaturated_two_pow_aleph0 (U : Ultrafilter ℕ) :
    (U : Filter ℕ).IsSaturated ((2 : Cardinal.{0}) ^ ℵ₀) := by
  simpa using U.isSaturated_lift_two_pow_aleph0

/-- Every ultrafilter on $\mathbb{N}$ is $\aleph_1$-saturated. -/
theorem isSaturated_aleph_one (U : Ultrafilter ℕ) :
    (U : Filter ℕ).IsSaturated (Cardinal.aleph 1) := by
  refine U.isSaturated_of_two_le ?_
  have h2 : (2 : Cardinal.{0}) ≤ ℵ₀ := le_of_lt Cardinal.natCast_lt_aleph0
  exact h2.trans (by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_le_aleph.mpr (show (0 : Ordinal.{0}) ≤ 1 by simp))

end Ultrafilter

namespace Filter

/-! ### Partitions of $\mathbb{N}$ modulo a filter -/

section NatPartition

/-- A partition $P \in \mathcal{P}_{\mathcal{F}}$ modulo a filter $F$ on $\mathbb{N}$ is a
sequence of nonempty, pairwise disjoint, $F$-negligible subsets `sets n ⊆ ℕ` whose union lies in
`F` and whose minimum elements $\min(P_n)$ are strictly increasing. -/
@[ext]
structure NatPartition (F : Filter ℕ) where
  /-- The sequence of pairwise disjoint blocks of the partition. -/
  sets : ℕ → Set ℕ
  /-- Each block belongs to the negligible ideal of `F`. -/
  mem_negligible : ∀ n, sets n ∈ F.negligibleIdeal
  /-- Distinct blocks are disjoint. -/
  disjoint : Pairwise (fun m n ↦ Disjoint (sets m) (sets n))
  /-- The union of all blocks belongs to `F`. -/
  dom_mem : (⋃ n, sets n) ∈ F
  /-- Each block is nonempty. -/
  nonempty : ∀ n, (sets n).Nonempty
  /-- The minimum elements of the blocks are strictly increasing. -/
  strictMono_min : StrictMono (fun n ↦ @Nat.find _ (Classical.decPred _) (nonempty n))

/-- The domain $\bigcup_{n \in \mathbb{N}} P_n$ covered by a partition `P : NatPartition F`. -/
def NatPartition.dom {F : Filter ℕ} (P : NatPartition F) : Set ℕ :=
  ⋃ n, P.sets n

/-- Definitional unfolding of `Filter.NatPartition.dom`. -/
theorem NatPartition.dom_def {F : Filter ℕ} (P : NatPartition F) :
    P.dom = ⋃ n, P.sets n := by
  rfl

/-- Characterization of membership in `Filter.NatPartition.dom`. -/
@[simp, grind =]
theorem NatPartition.mem_dom_iff {F : Filter ℕ} {P : NatPartition F} {k : ℕ} :
    k ∈ P.dom ↔ ∃ n, k ∈ P.sets n := by
  simp [NatPartition.dom_def]

/-- The domain of any `NatPartition F` belongs to `F`. -/
theorem NatPartition.dom_mem_filter {F : Filter ℕ} (P : NatPartition F) : P.dom ∈ F :=
  P.dom_mem

/-- The minimum element $\min(P_n)$ of the $n$-th block of `P : NatPartition F`. -/
noncomputable def NatPartition.minBlock {F : Filter ℕ} (P : NatPartition F) (n : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (P.nonempty n)

/-- Definitional unfolding of `Filter.NatPartition.minBlock`. -/
theorem NatPartition.minBlock_def {F : Filter ℕ} (P : NatPartition F) (n : ℕ) :
    P.minBlock n = @Nat.find _ (Classical.decPred _) (P.nonempty n) := by
  rfl

/-- The minimum element `P.minBlock n` belongs to the $n$-th block `P.sets n`. -/
theorem NatPartition.minBlock_mem {F : Filter ℕ} (P : NatPartition F) (n : ℕ) :
    P.minBlock n ∈ P.sets n := by
  rw [NatPartition.minBlock_def]
  exact @Nat.find_spec _ (Classical.decPred _) (P.nonempty n)

/-- Every element of `P.sets n` is at least `P.minBlock n`. -/
theorem NatPartition.le_of_mem_sets {F : Filter ℕ} (P : NatPartition F) {n k : ℕ}
    (hk : k ∈ P.sets n) : P.minBlock n ≤ k := by
  rw [NatPartition.minBlock_def]
  exact @Nat.find_min' _ (Classical.decPred _) (P.nonempty n) k hk

/-- The map `n ↦ P.minBlock n` is strictly increasing. -/
theorem NatPartition.strictMono_minBlock {F : Filter ℕ} (P : NatPartition F) :
    StrictMono P.minBlock := by
  intro m n hmn
  simpa [NatPartition.minBlock_def] using P.strictMono_min hmn

/-- Lower bound `n ≤ P.minBlock n` from strict monotonicity on $\mathbb{N}$. -/
theorem NatPartition.le_minBlock {F : Filter ℕ} (P : NatPartition F) (n : ℕ) :
    n ≤ P.minBlock n :=
  P.strictMono_minBlock.id_le n

/-- Every element of `P.dom` is at least `P.minBlock 0`. -/
theorem NatPartition.minBlock_zero_le_of_mem_dom {F : Filter ℕ} (P : NatPartition F) {k : ℕ}
    (hk : k ∈ P.dom) : P.minBlock 0 ≤ k := by
  obtain ⟨n, hn⟩ := NatPartition.mem_dom_iff.mp hk
  exact (P.strictMono_minBlock.monotone (Nat.zero_le n)).trans (P.le_of_mem_sets hn)

/-- Distinct blocks of `P` are disjoint, so membership determines the block index uniquely. -/
theorem NatPartition.eq_of_mem_sets {F : Filter ℕ} (P : NatPartition F) {m n k : ℕ}
    (hm : k ∈ P.sets m) (hn : k ∈ P.sets n) : m = n := by
  by_contra hne
  exact (P.disjoint hne).notMem_of_mem_left hm hn

private lemma natPartition_le_refl {F : Filter ℕ} (P : NatPartition F) :
    P.dom ⊆ P.dom ∧ ∀ n, ∃ S : Set ℕ, P.sets n = ⋃ k ∈ S, P.sets k :=
  ⟨Subset.rfl, fun n ↦ ⟨{n}, by simp⟩⟩

private lemma natPartition_le_trans {F : Filter ℕ} {R Q P : NatPartition F}
    (hRQ : R.dom ⊆ Q.dom ∧ ∀ n, ∃ S : Set ℕ, R.sets n = ⋃ k ∈ S, Q.sets k)
    (hQP : Q.dom ⊆ P.dom ∧ ∀ n, ∃ S : Set ℕ, Q.sets n = ⋃ k ∈ S, P.sets k) :
    R.dom ⊆ P.dom ∧ ∀ n, ∃ S : Set ℕ, R.sets n = ⋃ k ∈ S, P.sets k := by
  refine ⟨hRQ.1.trans hQP.1, fun n ↦ ?_⟩
  obtain ⟨S, hRS⟩ := hRQ.2 n
  choose T hQT using hQP.2
  refine ⟨⋃ k ∈ S, T k, ?_⟩
  ext x
  simp only [hRS, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hkS, hxQ⟩
    rw [hQT k] at hxQ
    simp only [mem_iUnion, exists_prop] at hxQ
    rcases hxQ with ⟨j, hjT, hxP⟩
    exact ⟨j, ⟨k, hkS, hjT⟩, hxP⟩
  · rintro ⟨j, ⟨k, hkS, hjT⟩, hxP⟩
    refine ⟨k, hkS, ?_⟩
    rw [hQT k]
    exact mem_biUnion hjT hxP

private lemma natPartition_le_antisymm {F : Filter ℕ} {Q P : NatPartition F}
    (hQP : Q.dom ⊆ P.dom ∧ ∀ n, ∃ S : Set ℕ, Q.sets n = ⋃ k ∈ S, P.sets k)
    (hPQ : P.dom ⊆ Q.dom ∧ ∀ n, ∃ S : Set ℕ, P.sets n = ⋃ k ∈ S, Q.sets k) :
    Q = P := by
  have hQ_eq : ∀ n, ∃ k, Q.sets n = P.sets k := by
    intro n
    obtain ⟨x, hxQ⟩ := Q.nonempty n
    obtain ⟨S, hS⟩ := hQP.2 n
    have hxS : x ∈ ⋃ k ∈ S, P.sets k := hS ▸ hxQ
    rw [mem_iUnion₂] at hxS
    obtain ⟨k, hkS, hxP⟩ := hxS
    obtain ⟨T, hT⟩ := hPQ.2 k
    have hxT : x ∈ ⋃ m ∈ T, Q.sets m := hT ▸ hxP
    rw [mem_iUnion₂] at hxT
    obtain ⟨m, hmT, hxQm⟩ := hxT
    have hmn : m = n := Q.eq_of_mem_sets hxQm hxQ
    subst m
    refine ⟨k, subset_antisymm ?_ ?_⟩
    · intro y hyQ
      have hyS : y ∈ ⋃ k' ∈ S, P.sets k' := hS ▸ hyQ
      rw [mem_iUnion₂] at hyS
      obtain ⟨k', hk'S, hyP⟩ := hyS
      obtain ⟨T', hT'⟩ := hPQ.2 k'
      have hyT' : y ∈ ⋃ m' ∈ T', Q.sets m' := hT' ▸ hyP
      rw [mem_iUnion₂] at hyT'
      obtain ⟨m', hm'T', hyQm'⟩ := hyT'
      have hm'n : m' = n := Q.eq_of_mem_sets hyQm' hyQ
      subst m'
      have hxP_k' : x ∈ P.sets k' := by
        rw [hT']
        exact mem_biUnion hm'T' hxQ
      have hkk' : k' = k := P.eq_of_mem_sets hxP_k' hxP
      exact hkk' ▸ hyP
    · intro y hyP
      rw [hS]
      exact mem_biUnion hkS hyP
  have hP_eq : ∀ k, ∃ m, P.sets k = Q.sets m := by
    intro k
    obtain ⟨x, hxP⟩ := P.nonempty k
    obtain ⟨T, hT⟩ := hPQ.2 k
    have hxT : x ∈ ⋃ m ∈ T, Q.sets m := hT ▸ hxP
    rw [mem_iUnion₂] at hxT
    obtain ⟨m, hmT, hxQ⟩ := hxT
    obtain ⟨S, hS⟩ := hQP.2 m
    have hxS : x ∈ ⋃ k' ∈ S, P.sets k' := hS ▸ hxQ
    rw [mem_iUnion₂] at hxS
    obtain ⟨k', hk'S, hxPk'⟩ := hxS
    have hkk' : k' = k := P.eq_of_mem_sets hxPk' hxP
    subst k'
    refine ⟨m, subset_antisymm ?_ ?_⟩
    · intro y hyP
      have hyT : y ∈ ⋃ m' ∈ T, Q.sets m' := hT ▸ hyP
      rw [mem_iUnion₂] at hyT
      obtain ⟨m', hm'T, hyQm'⟩ := hyT
      obtain ⟨S', hS'⟩ := hQP.2 m'
      have hyS' : y ∈ ⋃ k'' ∈ S', P.sets k'' := hS' ▸ hyQm'
      rw [mem_iUnion₂] at hyS'
      obtain ⟨k'', hk''S', hyPk''⟩ := hyS'
      have hk''k : k'' = k := P.eq_of_mem_sets hyPk'' hyP
      subst k''
      have hxQ_m' : x ∈ Q.sets m' := by
        rw [hS']
        exact mem_biUnion hk''S' hxP
      have hmm' : m' = m := Q.eq_of_mem_sets hxQ_m' hxQ
      exact hmm' ▸ hyQm'
    · intro y hyQ
      rw [hT]
      exact mem_biUnion hmT hyQ
  choose f hf using hQ_eq
  choose g hg using hP_eq
  have hgf : ∀ n, g (f n) = n := by
    intro n
    obtain ⟨x, hx⟩ := Q.nonempty n
    have hx' : x ∈ Q.sets (g (f n)) := by
      rw [← hg (f n), ← hf n]
      exact hx
    exact Q.eq_of_mem_sets hx' hx
  have hf_mono : StrictMono f := by
    intro a b hab
    have hmin : Q.minBlock a < Q.minBlock b := Q.strictMono_minBlock hab
    have hmin_eq : ∀ n, Q.minBlock n = P.minBlock (f n) := by
      intro n
      have hset : Q.sets n = P.sets (f n) := hf n
      exact le_antisymm
        (Q.le_of_mem_sets (hset ▸ P.minBlock_mem (f n)))
        (P.le_of_mem_sets (hset ▸ Q.minBlock_mem n))
    rw [hmin_eq a, hmin_eq b] at hmin
    exact P.strictMono_minBlock.lt_iff_lt.mp hmin
  have hg_mono : StrictMono g := by
    intro a b hab
    have hmin : P.minBlock a < P.minBlock b := P.strictMono_minBlock hab
    have hmin_eq : ∀ k, P.minBlock k = Q.minBlock (g k) := by
      intro k
      have hset : P.sets k = Q.sets (g k) := hg k
      exact le_antisymm
        (P.le_of_mem_sets (hset ▸ Q.minBlock_mem (g k)))
        (Q.le_of_mem_sets (hset ▸ P.minBlock_mem k))
    rw [hmin_eq a, hmin_eq b] at hmin
    exact Q.strictMono_minBlock.lt_iff_lt.mp hmin
  ext n x
  have hfn : f n = n := le_antisymm ((hg_mono.id_le (f n)).trans_eq (hgf n)) (hf_mono.id_le n)
  rw [hf n, hfn]

/-- Refinement partial order on `Filter.NatPartition F`: `Q ≤ P` if `Q.dom ⊆ P.dom` and every block
of `Q` is a union of blocks of `P`. -/
instance instPartialOrderNatPartition {F : Filter ℕ} : PartialOrder (NatPartition F) where
  le Q P := Q.dom ⊆ P.dom ∧ ∀ n, ∃ S : Set ℕ, Q.sets n = ⋃ k ∈ S, P.sets k
  le_refl P := by exact natPartition_le_refl P
  le_trans _ _ _ h1 h2 := by exact natPartition_le_trans h1 h2
  le_antisymm _ _ h1 h2 := by exact natPartition_le_antisymm h1 h2

/-- Definitional unfolding of the refinement order `Q ≤ P` on `Filter.NatPartition F`. -/
theorem NatPartition.le_def {F : Filter ℕ} (Q P : NatPartition F) :
    (Q ≤ P) = (Q.dom ⊆ P.dom ∧ ∀ n, ∃ S : Set ℕ, Q.sets n = ⋃ k ∈ S, P.sets k) := by
  rfl

/-- Characterization of the refinement order `Q ≤ P` on `Filter.NatPartition F`. -/
@[simp, grind =]
theorem NatPartition.le_iff {F : Filter ℕ} {Q P : NatPartition F} :
    Q ≤ P ↔ Q.dom ⊆ P.dom ∧ ∀ n, ∃ S : Set ℕ, Q.sets n = ⋃ k ∈ S, P.sets k := by
  exact Iff.rfl

/-- If `Q ≤ P` in `Filter.NatPartition F`, then `Q.dom ⊆ P.dom`. -/
theorem NatPartition.dom_subset_of_le {F : Filter ℕ} {Q P : NatPartition F} (h : Q ≤ P) :
    Q.dom ⊆ P.dom :=
  (NatPartition.le_iff.mp h).1

/-- If `Q ≤ P` in `Filter.NatPartition F`, then each block `Q.sets n` is a union of blocks of
`P`. -/
theorem NatPartition.exists_eq_biUnion_of_le {F : Filter ℕ} {Q P : NatPartition F} (h : Q ≤ P)
    (n : ℕ) : ∃ S : Set ℕ, Q.sets n = ⋃ k ∈ S, P.sets k :=
  (NatPartition.le_iff.mp h).2 n

/-- If `Q ≤ P` and `k ∈ P.sets i ∩ Q.sets j`, then the entire block `P.sets i` is contained in
`Q.sets j`. -/
theorem NatPartition.mem_block_subset_of_le {F : Filter ℕ} {Q P : NatPartition F} (h : Q ≤ P)
    {i j k : ℕ} (hi : k ∈ P.sets i) (hj : k ∈ Q.sets j) : P.sets i ⊆ Q.sets j := by
  obtain ⟨S, hS⟩ := Q.exists_eq_biUnion_of_le h j
  have hkS : k ∈ ⋃ m ∈ S, P.sets m := hS ▸ hj
  rw [mem_iUnion₂] at hkS
  obtain ⟨m, hmS, hkm⟩ := hkS
  have him : i = m := P.eq_of_mem_sets hi hkm
  subst him
  intro x hx
  rw [hS]
  exact mem_biUnion hmS hx

/-- If `Q ≤ P` in `Filter.NatPartition F`, then `P.minBlock 0 ≤ Q.minBlock 0`. -/
theorem NatPartition.minBlock_zero_le_of_le {F : Filter ℕ} {Q P : NatPartition F} (h : Q ≤ P) :
    P.minBlock 0 ≤ Q.minBlock 0 :=
  P.minBlock_zero_le_of_mem_dom (Q.dom_subset_of_le h (NatPartition.mem_dom_iff.mpr
    ⟨0, Q.minBlock_mem 0⟩))

/-- Dropping the first `n` blocks of a partition `P : NatPartition F`, yielding
`k ↦ P.sets (k + n)`. -/
def NatPartition.dropPrefix {F : Filter ℕ} (P : NatPartition F) (n : ℕ) : NatPartition F where
  sets k := P.sets (k + n)
  mem_negligible k := P.mem_negligible (k + n)
  disjoint _ _ hne := P.disjoint (by omega)
  dom_mem := by
    have hfin : (⋂ k ∈ Finset.range n, (P.sets k)ᶜ) ∈ F :=
      (Filter.biInter_finset_mem (Finset.range n)).mpr fun k _ ↦
        (Filter.mem_negligibleIdeal_iff.mp (P.mem_negligible k))
    refine Filter.mem_of_superset (Filter.inter_mem P.dom_mem hfin) ?_
    intro x ⟨hx_dom, hx_compl⟩
    rw [mem_iUnion] at hx_dom
    obtain ⟨m, hm⟩ := hx_dom
    have hm_ge : n ≤ m := by
      by_contra hlt
      have hlt' : m < n := Nat.lt_of_not_le hlt
      have hmem : x ∈ (P.sets m)ᶜ := mem_iInter₂.mp hx_compl m (Finset.mem_range.mpr hlt')
      exact hmem hm
    refine mem_iUnion.mpr ⟨m - n, ?_⟩
    simpa only [Nat.sub_add_cancel hm_ge] using hm
  nonempty k := P.nonempty (k + n)
  strictMono_min a b hab := P.strictMono_min (Nat.add_lt_add_right hab n)

/-- The $k$-th block of `P.dropPrefix n` is `P.sets (k + n)`. -/
@[simp, grind =]
theorem NatPartition.dropPrefix_sets {F : Filter ℕ} (P : NatPartition F) (n k : ℕ) :
    (P.dropPrefix n).sets k = P.sets (k + n) := by
  rfl

/-- `P.dropPrefix n` refines `P`. -/
theorem NatPartition.dropPrefix_le {F : Filter ℕ} (P : NatPartition F) (n : ℕ) :
    P.dropPrefix n ≤ P := by
  rw [NatPartition.le_iff]
  refine ⟨?_, fun k ↦ ⟨{k + n}, by simp⟩⟩
  intro x hx
  rw [NatPartition.mem_dom_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k + n, hk⟩

/-- The domain of `P.dropPrefix n` is `⋃ k, P.sets (k + n)`. -/
theorem NatPartition.dropPrefix_dom {F : Filter ℕ} (P : NatPartition F) (n : ℕ) :
    (P.dropPrefix n).dom = ⋃ k, P.sets (k + n) := by
  rfl

/-- The minimum element of the $k$-th block of `P.dropPrefix n` is `P.minBlock (k + n)`. -/
theorem NatPartition.dropPrefix_minBlock {F : Filter ℕ} (P : NatPartition F) (n k : ℕ) :
    (P.dropPrefix n).minBlock k = P.minBlock (k + n) := by
  rfl

/-- If the union of blocks of `P : NatPartition F` outside `A` belongs to a proper filter `F`, then
`Aᶜ` is infinite. -/
theorem NatPartition.infinite_compl_of_iUnion_mem {F : Filter ℕ} [F.NeBot] (P : NatPartition F)
    {A : Set ℕ} (hdom : (⋃ k ∈ Aᶜ, P.sets k) ∈ F) : (Aᶜ).Infinite := by
  intro hfin
  have hmem_ideal : (⋃ k ∈ Aᶜ, P.sets k) ∈ F.negligibleIdeal :=
    (F.negligibleIdeal.biSup_mem_iff hfin).mpr fun k _ ↦ P.mem_negligible k
  rw [Filter.mem_negligibleIdeal_iff] at hmem_ideal
  exact Filter.empty_notMem F (Set.inter_compl_self _ ▸ Filter.inter_mem hdom hmem_ideal)

/-- Dropping all blocks indexed by `A` from `P : NatPartition F` whenever the complement `Aᶜ`
retains a domain in `F` (requires `[F.NeBot]` to guarantee `Aᶜ` is infinite). -/
noncomputable def NatPartition.dropIndexSet {F : Filter ℕ} [F.NeBot] (P : NatPartition F)
    (A : Set ℕ) (hdom : (⋃ k ∈ Aᶜ, P.sets k) ∈ F) : NatPartition F where
  sets k := P.sets (Nat.nth (· ∈ Aᶜ) k)
  mem_negligible k := P.mem_negligible _
  disjoint m n hne := by
    have hinf : (Aᶜ).Infinite := P.infinite_compl_of_iUnion_mem hdom
    have hinj : Function.Injective (Nat.nth (· ∈ Aᶜ)) := (Nat.nth_strictMono hinf).injective
    exact P.disjoint (fun heq ↦ hne (hinj heq))
  dom_mem := by
    have hinf : (Aᶜ).Infinite := P.infinite_compl_of_iUnion_mem hdom
    have hrange : Set.range (Nat.nth (· ∈ Aᶜ)) = Aᶜ := Nat.range_nth_of_infinite hinf
    convert hdom using 1
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨Nat.nth (· ∈ Aᶜ) k, ?_, hk⟩
      have hmem : Nat.nth (· ∈ Aᶜ) k ∈ Set.range (Nat.nth (· ∈ Aᶜ)) := ⟨k, rfl⟩
      rwa [hrange] at hmem
    · rintro ⟨m, hm, hxm⟩
      have hmem : m ∈ Set.range (Nat.nth (· ∈ Aᶜ)) := by rwa [hrange]
      obtain ⟨k, rfl⟩ := hmem
      exact ⟨k, hxm⟩
  nonempty k := P.nonempty _
  strictMono_min a b hab := by
    have hinf : (Aᶜ).Infinite := P.infinite_compl_of_iUnion_mem hdom
    exact P.strictMono_min ((Nat.nth_strictMono hinf) hab)

/-- The $k$-th block of `P.dropIndexSet A hdom` is `P.sets (Nat.nth (· ∈ Aᶜ) k)`. -/
@[simp, grind =]
theorem NatPartition.dropIndexSet_sets {F : Filter ℕ} [F.NeBot] (P : NatPartition F)
    (A : Set ℕ) (hdom : (⋃ k ∈ Aᶜ, P.sets k) ∈ F) (k : ℕ) :
    (P.dropIndexSet A hdom).sets k = P.sets (Nat.nth (· ∈ Aᶜ) k) := by
  rfl

/-- `P.dropIndexSet A hdom` refines `P`. -/
theorem NatPartition.dropIndexSet_le {F : Filter ℕ} [F.NeBot] (P : NatPartition F)
    (A : Set ℕ) (hdom : (⋃ k ∈ Aᶜ, P.sets k) ∈ F) : P.dropIndexSet A hdom ≤ P := by
  rw [NatPartition.le_iff]
  refine ⟨?_, fun k ↦ ⟨{Nat.nth (· ∈ Aᶜ) k}, by simp⟩⟩
  intro x hx
  rw [NatPartition.mem_dom_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨Nat.nth (· ∈ Aᶜ) k, hk⟩

/-- The domain of `P.dropIndexSet A hdom` equals `⋃ k ∈ Aᶜ, P.sets k`. -/
theorem NatPartition.dropIndexSet_dom {F : Filter ℕ} [F.NeBot] (P : NatPartition F)
    (A : Set ℕ) (hdom : (⋃ k ∈ Aᶜ, P.sets k) ∈ F) :
    (P.dropIndexSet A hdom).dom = ⋃ k ∈ Aᶜ, P.sets k := by
  have hinf : (Aᶜ).Infinite := P.infinite_compl_of_iUnion_mem hdom
  have hrange : Set.range (Nat.nth (· ∈ Aᶜ)) = Aᶜ := Nat.range_nth_of_infinite hinf
  ext x
  simp only [NatPartition.mem_dom_iff, NatPartition.dropIndexSet_sets, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨Nat.nth (· ∈ Aᶜ) k, ?_, hk⟩
    have hmem : Nat.nth (· ∈ Aᶜ) k ∈ Set.range (Nat.nth (· ∈ Aᶜ)) := ⟨k, rfl⟩
    rwa [hrange] at hmem
  · rintro ⟨m, hm, hxm⟩
    have hmem : m ∈ Set.range (Nat.nth (· ∈ Aᶜ)) := by rwa [hrange]
    obtain ⟨k, rfl⟩ := hmem
    exact ⟨k, hxm⟩

/-- Positive non-vacuity witness: every free filter `F` on $\mathbb{N}$ admits the singleton
partition `n ↦ {n}`. -/
def NatPartition.singletons {F : Filter ℕ} (hF : F.IsFree) : NatPartition F where
  sets n := {n}
  mem_negligible n :=
    Filter.mem_negligibleIdeal_iff.mpr (hF.compl_mem_of_finite (finite_singleton n))
  disjoint _ _ hne := by simp [hne]
  dom_mem := by
    have huniv : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext n; simp
    rw [huniv]
    exact Filter.univ_mem
  nonempty n := ⟨n, rfl⟩
  strictMono_min m n hmn := by
    have hfind : ∀ (k : ℕ) (dec : DecidablePred (· ∈ ({k} : Set ℕ)))
        (hex : ∃ x, x ∈ ({k} : Set ℕ)), @Nat.find _ dec hex = k := by
      intro k dec hex
      have hspec : @Nat.find _ dec hex ∈ ({k} : Set ℕ) := @Nat.find_spec _ dec hex
      exact Set.mem_singleton_iff.mp hspec
    dsimp only
    rw [hfind m, hfind n]
    exact hmn

/-- Unfolding lemma for the blocks of `Filter.NatPartition.singletons`. -/
@[simp, grind =]
theorem NatPartition.singletons_sets {F : Filter ℕ} (hF : F.IsFree) (n : ℕ) :
    (NatPartition.singletons hF).sets n = {n} := by
  rfl

/-- Domain characterization for `Filter.NatPartition.singletons`. -/
theorem NatPartition.singletons_dom {F : Filter ℕ} (hF : F.IsFree) :
    (NatPartition.singletons hF).dom = Set.univ := by
  ext n
  simp [NatPartition.mem_dom_iff]

end NatPartition

/-! ### Nonempty binary strings and canonical enumeration -/

section NonemptyBitWord

/-- The type $2^{<\omega}_*$ of nonempty finite binary words. -/
abbrev NonemptyBitWord : Type := {s : List Bool // s ≠ []}

/-- Binary integer value of a `List Bool` interpreted in big-endian bit order. -/
def binVal : List Bool → ℕ
  | [] => 0
  | b :: t => cond b 1 0 * 2 ^ t.length + binVal t

@[simp, grind =]
theorem binVal_nil : binVal [] = 0 := by
  rfl

@[simp, grind =]
theorem binVal_cons (b : Bool) (t : List Bool) :
    binVal (b :: t) = cond b 1 0 * 2 ^ t.length + binVal t := by
  rfl

private lemma binVal_lt_two_pow : ∀ l : List Bool, binVal l < 2 ^ l.length
  | [] => by simp
  | b :: t => by
    have ih := binVal_lt_two_pow t
    cases b <;> simp <;> omega

private lemma binVal_inj_of_length_eq : ∀ {l₁ l₂ : List Bool},
    l₁.length = l₂.length → binVal l₁ = binVal l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | b₁ :: t₁, b₂ :: t₂, hlen, hval => by
    have hlen' : t₁.length = t₂.length := Nat.succ.inj hlen
    have h1 : binVal t₁ < 2 ^ t₂.length := hlen' ▸ binVal_lt_two_pow t₁
    have h2 : binVal t₂ < 2 ^ t₂.length := binVal_lt_two_pow t₂
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp only [binVal_cons, Bool.cond_true, Bool.cond_false, one_mul,
        zero_mul, zero_add, hlen'] at hval
      · rfl
      · exfalso
        exact Nat.not_lt_of_ge (Nat.le_add_right (2 ^ t₂.length) (binVal t₂)) (hval ▸ h1)
      · exfalso
        exact Nat.not_lt_of_ge (Nat.le_add_right (2 ^ t₂.length) (binVal t₁)) (hval.symm ▸ h2)
      · rfl
    subst hb
    have ht : binVal t₁ = binVal t₂ := by
      cases b₁ <;> simp [hlen'] at hval <;> omega
    exact congrArg (b₁ :: ·) (binVal_inj_of_length_eq hlen' ht)

private lemma exists_list_binVal :
    ∀ (L n : ℕ), n < 2 ^ L → ∃ l : List Bool, l.length = L ∧ binVal l = n
  | 0, n, hn => ⟨[], rfl, by simp at hn; simp [hn]⟩
  | L + 1, n, hn => by
    by_cases hlt : n < 2 ^ L
    · obtain ⟨t, ht_len, ht_val⟩ := exists_list_binVal L n hlt
      exact ⟨false :: t, by simp [ht_len], by simp [ht_val]⟩
    · have hsub : n - 2 ^ L < 2 ^ L := by rw [Nat.pow_succ] at hn; omega
      obtain ⟨t, ht_len, ht_val⟩ := exists_list_binVal L (n - 2 ^ L) hsub
      refine ⟨true :: t, by simp [ht_len], ?_⟩
      simp [ht_len, ht_val]
      omega

/-- Canonical length-lexicographic enumeration `NonemptyBitWord → ℕ`, placing words of length
$L \ge 1$ bijectively on $[2^L - 2, 2^{L+1} - 2)$. -/
def wordIndex (s : NonemptyBitWord) : ℕ :=
  (2 ^ s.1.length - 2) + binVal s.1

/-- Definitional unfolding of `Filter.wordIndex`. -/
theorem wordIndex_def (s : NonemptyBitWord) :
    wordIndex s = (2 ^ s.1.length - 2) + binVal s.1 := by
  rfl

private lemma wordIndex_lower_bound (s : NonemptyBitWord) :
    2 ^ s.1.length - 2 ≤ wordIndex s := by
  rw [wordIndex_def]
  exact Nat.le_add_right _ _

private lemma wordIndex_upper_bound (s : NonemptyBitWord) :
    wordIndex s < 2 ^ (s.1.length + 1) - 2 := by
  have hpos : 1 ≤ s.1.length := List.length_pos_iff.mpr s.2
  have hpow : 2 ≤ 2 ^ s.1.length := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ s.1.length := Nat.pow_le_pow_right (by omega) hpos
  have hlt : binVal s.1 < 2 ^ s.1.length := binVal_lt_two_pow s.1
  rw [wordIndex_def, Nat.pow_succ]
  omega

/-- Shorter words have strictly smaller `Filter.wordIndex`. -/
theorem wordIndex_lt_of_length_lt {s t : NonemptyBitWord} (h : s.1.length < t.1.length) :
    wordIndex s < wordIndex t := by
  have h1 : wordIndex s < 2 ^ (s.1.length + 1) - 2 := wordIndex_upper_bound s
  have h2 : 2 ^ (s.1.length + 1) ≤ 2 ^ t.1.length := Nat.pow_le_pow_right (by omega) h
  have h3 : 2 ^ t.1.length - 2 ≤ wordIndex t := wordIndex_lower_bound t
  omega

/-- Proper prefixes have strictly smaller `Filter.wordIndex`. -/
theorem wordIndex_prefix_lt {s t : NonemptyBitWord} (hp : s.1 <+: t.1) (hne : s ≠ t) :
    wordIndex s < wordIndex t := by
  apply wordIndex_lt_of_length_lt
  refine lt_of_le_of_ne hp.length_le fun hlen ↦ ?_
  exact hne (Subtype.ext (hp.eq_of_length hlen))

private lemma binVal_lt_iff_lex : ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length →
    (binVal l₁ < binVal l₂ ↔
      ∃ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
        l₁[i]'h₁ = false ∧ l₂[i]'h₂ = true ∧
          ∀ (j : ℕ) (hj : j < i),
            l₁[j]'(lt_trans hj h₁) = l₂[j]'(lt_trans hj h₂))
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b₁ :: t₁, b₂ :: t₂, hlen => by
    have hlen' : t₁.length = t₂.length := Nat.succ.inj hlen
    have h1 : binVal t₁ < 2 ^ t₂.length := hlen' ▸ binVal_lt_two_pow t₁
    have h2 := binVal_lt_two_pow t₂
    cases b₁ <;> cases b₂
    · simp only [binVal_cons, Bool.cond_false, zero_mul, zero_add, hlen']
      rw [binVal_lt_iff_lex hlen']
      constructor
      · rintro ⟨i, hi1, hi2, hfi, hti, heq⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2, hfi, hti,
          fun j hj ↦ match j, hj with
            | 0, _ => rfl
            | k + 1, hk => heq k (Nat.lt_of_succ_lt_succ hk)⟩
      · rintro ⟨i, hi1, hi2, hfi, hti, heq⟩
        cases i with
        | zero => simp at hti
        | succ k =>
          exact ⟨k, Nat.lt_of_succ_lt_succ hi1, Nat.lt_of_succ_lt_succ hi2, hfi, hti,
            fun j hj ↦ heq (j + 1) (Nat.succ_lt_succ hj)⟩
    · simp only [binVal_cons, Bool.cond_false, Bool.cond_true, zero_mul, one_mul, zero_add, hlen']
      constructor
      · intro _
        exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl,
          fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
      · intro _
        omega
    · simp only [binVal_cons, Bool.cond_false, Bool.cond_true, zero_mul, one_mul, zero_add, hlen']
      constructor
      · intro hlt
        omega
      · rintro ⟨i, hi1, _, hfi, _, heq⟩
        cases i with
        | zero => simp at hfi
        | succ k =>
          have h0 := heq 0 (Nat.zero_lt_succ k)
          simp at h0
    · simp only [binVal_cons, Bool.cond_true, one_mul, hlen', Nat.add_lt_add_iff_left]
      rw [binVal_lt_iff_lex hlen']
      constructor
      · rintro ⟨i, hi1, hi2, hfi, hti, heq⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2, hfi, hti,
          fun j hj ↦ match j, hj with
            | 0, _ => rfl
            | k + 1, hk => heq k (Nat.lt_of_succ_lt_succ hk)⟩
      · rintro ⟨i, hi1, hi2, hfi, hti, heq⟩
        cases i with
        | zero => simp at hfi
        | succ k =>
          exact ⟨k, Nat.lt_of_succ_lt_succ hi1, Nat.lt_of_succ_lt_succ hi2, hfi, hti,
            fun j hj ↦ heq (j + 1) (Nat.succ_lt_succ hj)⟩

/-- Length-lexicographic characterization of `Filter.wordIndex s < Filter.wordIndex t`. -/
theorem wordIndex_lt_iff {s t : NonemptyBitWord} :
    wordIndex s < wordIndex t ↔
      s.1.length < t.1.length ∨
        (s.1.length = t.1.length ∧
          ∃ (i : ℕ) (hs : i < s.1.length) (ht : i < t.1.length),
            s.1[i]'hs = false ∧ t.1[i]'ht = true ∧
              ∀ (j : ℕ) (hj : j < i),
                s.1[j]'(lt_trans hj hs) = t.1[j]'(lt_trans hj ht)) := by
  constructor
  · intro hlt
    by_cases hlen : s.1.length < t.1.length
    · exact .inl hlen
    · by_cases hgt : t.1.length < s.1.length
      · exact (Nat.lt_asymm hlt (wordIndex_lt_of_length_lt hgt)).elim
      · have heq : s.1.length = t.1.length := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlen)
        refine .inr ⟨heq, (binVal_lt_iff_lex heq).mp ?_⟩
        rw [wordIndex_def, wordIndex_def, heq] at hlt
        omega
  · rintro (hlen | ⟨heq, hlex⟩)
    · exact wordIndex_lt_of_length_lt hlen
    · rw [wordIndex_def, wordIndex_def, heq]
      exact Nat.add_lt_add_left ((binVal_lt_iff_lex heq).mpr hlex) _

/-- `Filter.wordIndex` is injective on `Filter.NonemptyBitWord`. -/
theorem wordIndex_injective : Function.Injective wordIndex := by
  intro s t hst
  by_cases hlt : s.1.length < t.1.length
  · exact (Nat.ne_of_lt (wordIndex_lt_of_length_lt hlt) hst).elim
  · by_cases hgt : t.1.length < s.1.length
    · exact (Nat.ne_of_gt (wordIndex_lt_of_length_lt hgt) hst).elim
    · have hlen : s.1.length = t.1.length := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      have hval : binVal s.1 = binVal t.1 := by
        rw [wordIndex_def, wordIndex_def, hlen] at hst
        omega
      exact Subtype.ext (binVal_inj_of_length_eq hlen hval)

/-- `Filter.wordIndex` is surjective onto $\mathbb{N}$. -/
theorem wordIndex_surjective : Function.Surjective wordIndex := by
  intro n
  have hex : ∃ L : ℕ, 1 ≤ L ∧ n < 2 ^ (L + 1) - 2 := by
    refine ⟨n + 1, by omega, ?_⟩
    have hpow : n + 3 < 2 ^ (n + 1 + 1) := by
      induction n with
      | zero => decide
      | succ k ih =>
        calc k + 1 + 3 ≤ (k + 3) + (k + 3) := by omega
          _ < 2 ^ (k + 1 + 1) + 2 ^ (k + 1 + 1) := Nat.add_lt_add ih ih
          _ = 2 ^ (k + 1 + 1 + 1) := by rw [Nat.pow_succ]; omega
    omega
  let L := Nat.find hex
  have hL_spec : 1 ≤ L ∧ n < 2 ^ (L + 1) - 2 := Nat.find_spec hex
  have hL_ge2 : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL_spec.1
  have hlow : 2 ^ L - 2 ≤ n := by
    rcases eq_or_lt_of_le hL_spec.1 with h1 | hgt
    · rw [← h1]
      simp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
      have hk1 : 1 ≤ k := by omega
      have hmin := Nat.find_min hex (m := k) (by omega)
      push Not at hmin
      have hle : 2 ^ (k + 1) - 2 ≤ n := hmin hk1
      rw [hk, Nat.succ_eq_add_one]
      exact hle
  have hrem : n - (2 ^ L - 2) < 2 ^ L := by
    have hlt := hL_spec.2
    rw [Nat.pow_succ] at hlt
    omega
  obtain ⟨l, hl_len, hl_val⟩ := exists_list_binVal L (n - (2 ^ L - 2)) hrem
  have hne : l ≠ [] := List.length_pos_iff.mp (by omega)
  refine ⟨⟨l, hne⟩, ?_⟩
  rw [wordIndex_def, hl_len, hl_val]
  omega

/-- `Filter.wordIndex` is bijective. -/
theorem wordIndex_bijective : Function.Bijective wordIndex :=
  ⟨wordIndex_injective, wordIndex_surjective⟩

/-- Canonical bijection between nonempty binary words `Filter.NonemptyBitWord` and $\mathbb{N}$. -/
noncomputable def wordEquivNat : NonemptyBitWord ≃ ℕ :=
  Equiv.ofBijective wordIndex wordIndex_bijective

/-- Evaluation of `Filter.wordEquivNat` is `Filter.wordIndex`. -/
@[simp, grind =]
theorem wordEquivNat_apply (s : NonemptyBitWord) : wordEquivNat s = wordIndex s := by
  rfl

/-- Applying `Filter.wordEquivNat` to `Filter.wordEquivNat.symm n` yields `n`. -/
@[simp, grind =]
theorem wordIndex_wordEquivNat_symm (n : ℕ) : wordIndex (wordEquivNat.symm n) = n := by
  simpa only [← wordEquivNat_apply] using wordEquivNat.apply_symm_apply n

/-- The nonempty binary word formed by the first `n + 1` bits of `f : ℕ → Bool`. -/
def bitPrefix (f : ℕ → Bool) (n : ℕ) : NonemptyBitWord :=
  ⟨List.ofFn (fun i : Fin (n + 1) ↦ f i), by simp⟩

/-- Definitional unfolding of `Filter.bitPrefix`. -/
theorem bitPrefix_def (f : ℕ → Bool) (n : ℕ) :
    bitPrefix f n = ⟨List.ofFn (fun i : Fin (n + 1) ↦ f i), by simp⟩ := by
  rfl

/-- Length of `Filter.bitPrefix f n`. -/
@[simp, grind =]
theorem length_bitPrefix (f : ℕ → Bool) (n : ℕ) : (bitPrefix f n).1.length = n + 1 := by
  simp [bitPrefix_def]

/-- `bitPrefix f m` has strictly smaller `wordIndex` than `bitPrefix f n` when `m < n`. -/
theorem wordIndex_bitPrefix_lt (f : ℕ → Bool) {m n : ℕ} (hmn : m < n) :
    wordIndex (bitPrefix f m) < wordIndex (bitPrefix f n) :=
  wordIndex_lt_of_length_lt (by simp [bitPrefix_def]; omega)

/-- The map `n ↦ wordIndex (bitPrefix f n)` is strictly increasing. -/
theorem strictMono_wordIndex_bitPrefix (f : ℕ → Bool) :
    StrictMono (fun n ↦ wordIndex (bitPrefix f n)) :=
  fun _ _ h ↦ wordIndex_bitPrefix_lt f h

private lemma bitPrefix_ne_of_ne_at {f g : ℕ → Bool} {n₀ m n : ℕ}
    (hfg : f n₀ ≠ g n₀) (hm : n₀ ≤ m) (hn : n₀ ≤ n) :
    bitPrefix f m ≠ bitPrefix g n := by
  intro heq
  have hlen : (bitPrefix f m).1.length = (bitPrefix g n).1.length :=
    congrArg (fun x ↦ x.1.length) heq
  simp only [length_bitPrefix, Nat.add_right_cancel_iff] at hlen
  subst hlen
  have hget : (bitPrefix f m).1[n₀]? = (bitPrefix g m).1[n₀]? :=
    congrArg (fun x ↦ x.1[n₀]?) heq
  simp only [bitPrefix_def, List.getElem?_ofFn, Nat.lt_succ_of_le hm, ↓reduceDIte] at hget
  exact hfg (Option.some.inj hget)

end NonemptyBitWord

/-! ### Binary trees of filter-large sets and suitable filters -/

section BinaryTreeSuitable

/-- A canonical binary tree $T$ over a filter $F$ on $\alpha$, assigning to each nonempty binary
word $\sigma \in 2^{<\omega}_*$ a nested pair `snd σ ⊆ fst σ` of sets in `F` shrinking along
`wordIndex` and having empty global intersection `⋂ σ, fst σ = ∅`. -/
@[ext]
structure BinaryTree {α : Type u} (F : Filter α) where
  /-- Outer filter-large set assigned to node $\sigma$. -/
  fst : NonemptyBitWord → Set α
  /-- Inner filter-large set assigned to node $\sigma$. -/
  snd : NonemptyBitWord → Set α
  /-- Each outer set belongs to `F`. -/
  fst_mem : ∀ σ, fst σ ∈ F
  /-- Each inner set belongs to `F`. -/
  snd_mem : ∀ σ, snd σ ∈ F
  /-- The inner set is contained in the outer set at every node. -/
  snd_subset_fst : ∀ σ, snd σ ⊆ fst σ
  /-- Outer sets at later indices lie inside inner sets at earlier indices. -/
  fst_subset_snd_of_lt : ∀ {σ τ : NonemptyBitWord}, wordIndex σ < wordIndex τ → fst τ ⊆ snd σ
  /-- The global intersection of all outer sets is empty. -/
  inter_empty : (⋂ σ : NonemptyBitWord, fst σ) = ∅

/-- The alternating branch-zero union along a branch `f : ℕ → Bool` in `T : BinaryTree F`:
$\bigcup_{n \in \mathbb{N}} (T.\mathrm{snd}(f|_{n+1}) \setminus T.\mathrm{fst}(f|_{n+2}))$. -/
def BinaryTree.branchZero {α : Type u} {F : Filter α} (T : BinaryTree F) (f : ℕ → Bool) :
    Set α :=
  ⋃ n : ℕ, T.snd ⟨List.ofFn (fun i : Fin (n + 1) ↦ f i), by simp⟩ \
    T.fst ⟨List.ofFn (fun i : Fin (n + 2) ↦ f i), by simp⟩

/-- Definitional unfolding of `Filter.BinaryTree.branchZero`. -/
theorem BinaryTree.branchZero_def {α : Type u} {F : Filter α} (T : BinaryTree F)
    (f : ℕ → Bool) :
    T.branchZero f = ⋃ n : ℕ, T.snd ⟨List.ofFn (fun i : Fin (n + 1) ↦ f i), by simp⟩ \
      T.fst ⟨List.ofFn (fun i : Fin (n + 2) ↦ f i), by simp⟩ := by
  rfl

/-- Membership characterization for `Filter.BinaryTree.branchZero`. -/
@[simp, grind =]
theorem BinaryTree.mem_branchZero_iff {α : Type u} {F : Filter α} {T : BinaryTree F}
    {f : ℕ → Bool} {x : α} :
    x ∈ T.branchZero f ↔ ∃ n : ℕ,
      x ∈ T.snd (bitPrefix f n) ∧ x ∉ T.fst (bitPrefix f (n + 1)) := by
  simp [BinaryTree.branchZero_def, bitPrefix_def]

/-- The alternating branch-one union along a branch `f : ℕ → Bool` in `T : BinaryTree F`:
$\bigcup_{n \in \mathbb{N}} (T.\mathrm{fst}(f|_{n+1}) \setminus T.\mathrm{snd}(f|_{n+1}))$. -/
def BinaryTree.branchOne {α : Type u} {F : Filter α} (T : BinaryTree F) (f : ℕ → Bool) :
    Set α :=
  ⋃ n : ℕ, T.fst ⟨List.ofFn (fun i : Fin (n + 1) ↦ f i), by simp⟩ \
    T.snd ⟨List.ofFn (fun i : Fin (n + 1) ↦ f i), by simp⟩

/-- Definitional unfolding of `Filter.BinaryTree.branchOne`. -/
theorem BinaryTree.branchOne_def {α : Type u} {F : Filter α} (T : BinaryTree F)
    (f : ℕ → Bool) :
    T.branchOne f = ⋃ n : ℕ, T.fst ⟨List.ofFn (fun i : Fin (n + 1) ↦ f i), by simp⟩ \
      T.snd ⟨List.ofFn (fun i : Fin (n + 1) ↦ f i), by simp⟩ := by
  rfl

/-- Membership characterization for `Filter.BinaryTree.branchOne`. -/
@[simp, grind =]
theorem BinaryTree.mem_branchOne_iff {α : Type u} {F : Filter α} {T : BinaryTree F}
    {f : ℕ → Bool} {x : α} :
    x ∈ T.branchOne f ↔ ∃ n : ℕ,
      x ∈ T.fst (bitPrefix f n) ∧ x ∉ T.snd (bitPrefix f n) := by
  simp [BinaryTree.branchOne_def, bitPrefix_def]

/-- Along every branch `f : ℕ → Bool`, `T.branchZero f` and `T.branchOne f` are disjoint. -/
theorem BinaryTree.disjoint_branchZero_branchOne {α : Type u} {F : Filter α} (T : BinaryTree F)
    (f : ℕ → Bool) : Disjoint (T.branchZero f) (T.branchOne f) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  rw [BinaryTree.mem_branchZero_iff] at hx0
  rw [BinaryTree.mem_branchOne_iff] at hx1
  obtain ⟨m, hxm_snd, hxm_not_fst⟩ := hx0
  obtain ⟨n, hxn_fst, hxn_not_snd⟩ := hx1
  rcases le_or_gt n m with hnm | hmn
  · rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact hxn_not_snd hxm_snd
    · have hsub : T.fst (bitPrefix f m) ⊆ T.snd (bitPrefix f n) :=
        T.fst_subset_snd_of_lt (wordIndex_bitPrefix_lt f hlt)
      exact hxn_not_snd (hsub (T.snd_subset_fst _ hxm_snd))
  · have hle : m + 1 ≤ n := hmn
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hxm_not_fst hxn_fst
    · have hsub : T.fst (bitPrefix f n) ⊆ T.snd (bitPrefix f (m + 1)) :=
        T.fst_subset_snd_of_lt (wordIndex_bitPrefix_lt f hlt)
      exact hxm_not_fst (T.snd_subset_fst _ (hsub hxn_fst))

/-- Along every branch `f : ℕ → Bool`, the intersection of outer sets `⋂ n, T.fst (bitPrefix f n)`
is empty. -/
theorem BinaryTree.iInter_bitPrefix_fst_eq_empty {α : Type u} {F : Filter α} (T : BinaryTree F)
    (f : ℕ → Bool) : (⋂ n : ℕ, T.fst (bitPrefix f n)) = ∅ := by
  ext x
  simp only [mem_iInter, mem_empty_iff_false, iff_false]
  intro hx
  have hglob : x ∈ ⋂ σ : NonemptyBitWord, T.fst σ := by
    rw [mem_iInter]
    intro σ
    have hlt : wordIndex σ < wordIndex (bitPrefix f (wordIndex σ + 1)) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        ((strictMono_wordIndex_bitPrefix f).id_le (wordIndex σ + 1))
    exact T.snd_subset_fst _ (T.fst_subset_snd_of_lt hlt (hx (wordIndex σ + 1)))
  rw [T.inter_empty] at hglob
  exact hglob

/-- The initial outer set `T.fst (bitPrefix f 0)` is covered by `T.branchZero f ∪ T.branchOne f`.
-/
theorem BinaryTree.fst_zero_subset_branchZero_union_branchOne {α : Type u} {F : Filter α}
    (T : BinaryTree F) (f : ℕ → Bool) :
    T.fst (bitPrefix f 0) ⊆ T.branchZero f ∪ T.branchOne f := by
  classical
  intro x hx0
  have hnot : ∃ n : ℕ, x ∉ T.fst (bitPrefix f n) := by
    by_contra hall
    push Not at hall
    have hmem : x ∈ ⋂ n : ℕ, T.fst (bitPrefix f n) := mem_iInter.mpr hall
    rw [T.iInter_bitPrefix_fst_eq_empty f] at hmem
    exact hmem
  let k := Nat.find hnot
  have hk_not : x ∉ T.fst (bitPrefix f k) := Nat.find_spec hnot
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    exact hk_not (hk0 ▸ hx0)
  obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
  rw [hn_eq] at hk_not
  have hn_fst : x ∈ T.fst (bitPrefix f n) := by
    by_contra hxn
    exact Nat.find_min hnot (by omega) hxn
  by_cases hnsnd : x ∈ T.snd (bitPrefix f n)
  · left
    exact BinaryTree.mem_branchZero_iff.mpr ⟨n, hnsnd, hk_not⟩
  · right
    exact BinaryTree.mem_branchOne_iff.mpr ⟨n, hn_fst, hnsnd⟩

/-- Consequently, `T.branchZero f ∪ T.branchOne f ∈ F` for every branch `f : ℕ → Bool`. -/
theorem BinaryTree.branchZero_union_branchOne_mem {α : Type u} {F : Filter α} (T : BinaryTree F)
    (f : ℕ → Bool) : T.branchZero f ∪ T.branchOne f ∈ F :=
  Filter.mem_of_superset (T.fst_mem (bitPrefix f 0))
    (T.fst_zero_subset_branchZero_union_branchOne f)

/-- A filter `F : Filter α` is *suitable* if every `BinaryTree F` admits a branch `f : ℕ → Bool`
whose `branchZero f` belongs to `F`. -/
def IsSuitable {α : Type u} (F : Filter α) : Prop :=
  ∀ T : BinaryTree F, ∃ f : ℕ → Bool, T.branchZero f ∈ F

/-- Definitional unfolding of `Filter.IsSuitable`. -/
theorem isSuitable_def {α : Type u} (F : Filter α) :
    F.IsSuitable = ∀ T : BinaryTree F, ∃ f : ℕ → Bool, T.branchZero f ∈ F := by
  rfl

/-- Logical equivalence unfolding `Filter.IsSuitable`. -/
@[simp, grind =]
theorem isSuitable_iff {α : Type u} {F : Filter α} :
    F.IsSuitable ↔ ∀ T : BinaryTree F, ∃ f : ℕ → Bool, T.branchZero f ∈ F := by
  exact Iff.rfl

/-- Every $\mathrm{lift}(2^{\aleph_0})$-saturated filter on $\alpha$ is suitable. -/
theorem IsSaturated.isSuitable {α : Type u} {F : Filter α}
    (hSat : F.IsSaturated (Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ ℵ₀))) : F.IsSuitable := by
  intro T
  by_contra hno
  push Not at hno
  have hpos : ∀ f : ℕ → Bool, T.branchOne f ∉ F.negligibleIdeal := by
    intro f hf
    rw [Filter.mem_negligibleIdeal_iff] at hf
    have hsub : (T.branchZero f ∪ T.branchOne f) ∩ (T.branchOne f)ᶜ ⊆ T.branchZero f := by
      intro x ⟨hx_u, hx_c⟩
      rcases hx_u with hx0 | hx1
      · exact hx0
      · exact (hx_c hx1).elim
    exact hno f (Filter.mem_of_superset
      (Filter.inter_mem (T.branchZero_union_branchOne_mem f) hf) hsub)
  have hinter : ∀ {f₀ f₁ : ℕ → Bool}, f₀ ≠ f₁ →
      T.branchOne f₀ ∩ T.branchOne f₁ ∈ F.negligibleIdeal := by
    intro f₀ f₁ hne
    have hne_pt : ∃ n₀ : ℕ, f₀ n₀ ≠ f₁ n₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨n₀, hn₀⟩ := hne_pt
    let B : Set α := (⋃ i ∈ Finset.range n₀, (T.snd (bitPrefix f₀ i))ᶜ) ∪
      (⋃ j ∈ Finset.range n₀, (T.snd (bitPrefix f₁ j))ᶜ)
    have hB_mem : B ∈ F.negligibleIdeal := by
      refine F.negligibleIdeal.sup_mem ?_ ?_
      · exact (F.negligibleIdeal.biSup_mem_iff (Finset.finite_toSet _)).mpr fun i _ ↦
          Filter.mem_negligibleIdeal_iff.mpr (by simpa using T.snd_mem (bitPrefix f₀ i))
      · exact (F.negligibleIdeal.biSup_mem_iff (Finset.finite_toSet _)).mpr fun j _ ↦
          Filter.mem_negligibleIdeal_iff.mpr (by simpa using T.snd_mem (bitPrefix f₁ j))
    refine F.negligibleIdeal.lower ?_ hB_mem
    intro x ⟨hx0, hx1⟩
    rw [BinaryTree.mem_branchOne_iff] at hx0 hx1
    obtain ⟨i, hi_fst, hi_not_snd⟩ := hx0
    obtain ⟨j, hj_fst, hj_not_snd⟩ := hx1
    by_cases hi : i < n₀
    · left
      exact mem_biUnion (Finset.mem_range.mpr hi) hi_not_snd
    · by_cases hj : j < n₀
      · right
        exact mem_biUnion (Finset.mem_range.mpr hj) hj_not_snd
      · have hi_ge : n₀ ≤ i := le_of_not_gt hi
        have hj_ge : n₀ ≤ j := le_of_not_gt hj
        have hword_ne : bitPrefix f₀ i ≠ bitPrefix f₁ j :=
          bitPrefix_ne_of_ne_at hn₀ hi_ge hj_ge
        have hidx_ne : wordIndex (bitPrefix f₀ i) ≠ wordIndex (bitPrefix f₁ j) :=
          fun heq ↦ hword_ne (wordIndex_injective heq)
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · exact (hi_not_snd (T.fst_subset_snd_of_lt hlt hj_fst)).elim
        · exact (hj_not_snd (T.fst_subset_snd_of_lt hgt hi_fst)).elim
  have hinj : Function.Injective T.branchOne := by
    intro f₀ f₁ heq
    by_contra hne
    have hmem : T.branchOne f₀ ∈ F.negligibleIdeal := by
      simpa only [heq, inter_self] using hinter hne
    exact hpos f₀ hmem
  have hanti : F.negligibleIdeal.IsModAntichain (Set.range T.branchOne) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, rfl⟩
      exact hpos f
    · rintro _ ⟨f₀, rfl⟩ _ ⟨f₁, rfl⟩ hne
      have hne_f : f₀ ≠ f₁ := fun heq ↦ hne (congrArg T.branchOne heq)
      exact hinter hne_f
  have hlt : #(Set.range T.branchOne) < Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ ℵ₀) :=
    hSat (Set.range T.branchOne) hanti
  have hcard : #(Set.range T.branchOne) = Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ ℵ₀) := by
    have hrg : #(Set.range T.branchOne) = Cardinal.lift.{u} #(ℕ → Bool) := by
      simpa using Cardinal.mk_range_eq_of_injective hinj
    rw [hrg]
    have hfun : #(ℕ → Bool) = (2 : Cardinal.{0}) ^ ℵ₀ := by
      rw [Cardinal.mk_pi]
      simp
    rw [hfun]
  exact (ne_of_lt hlt) hcard

/-- Positive witness: every ultrafilter `U : Ultrafilter α` is suitable. -/
theorem _root_.Ultrafilter.isSuitable {α : Type u} (U : Ultrafilter α) :
    (U : Filter α).IsSuitable :=
  (U.isSaturated_lift_two_pow_aleph0).isSuitable

/-- Explicit binary tree over `Filter.cofinite : Filter ℕ` with outer sets `[2·wordIndex σ, ∞)`
and inner sets `[2·wordIndex σ + 1, ∞)`. -/
def cofiniteBinaryTree : BinaryTree (Filter.cofinite : Filter ℕ) where
  fst σ := Set.Ici (2 * wordIndex σ)
  snd σ := Set.Ici (2 * wordIndex σ + 1)
  fst_mem σ := Filter.mem_cofinite.mpr ((Set.finite_Iio (2 * wordIndex σ)).subset (by
    intro x hx
    simpa [Set.mem_Iio] using hx))
  snd_mem σ := Filter.mem_cofinite.mpr ((Set.finite_Iio (2 * wordIndex σ + 1)).subset (by
    intro x hx
    simpa [Set.mem_Iio] using hx))
  snd_subset_fst σ x hx := le_trans (Nat.le_succ _) hx
  fst_subset_snd_of_lt {σ τ} hlt x hx := by
    simp only [Set.mem_Ici] at hx ⊢
    omega
  inter_empty := by
    ext x
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    refine ⟨wordEquivNat.symm (x + 1), ?_⟩
    rw [wordIndex_wordEquivNat_symm]
    omega

/-- Unfolding lemma for the outer sets of `Filter.cofiniteBinaryTree`. -/
@[simp, grind =]
theorem cofiniteBinaryTree_fst (σ : NonemptyBitWord) :
    cofiniteBinaryTree.fst σ = Set.Ici (2 * wordIndex σ) := by
  rfl

/-- Unfolding lemma for the inner sets of `Filter.cofiniteBinaryTree`. -/
@[simp, grind =]
theorem cofiniteBinaryTree_snd (σ : NonemptyBitWord) :
    cofiniteBinaryTree.snd σ = Set.Ici (2 * wordIndex σ + 1) := by
  rfl

/-- Non-vacuity witness: `Filter.BinaryTree (Filter.cofinite : Filter ℕ)` is inhabited. -/
theorem exists_binaryTree_cofinite : Nonempty (BinaryTree (Filter.cofinite : Filter ℕ)) :=
  ⟨cofiniteBinaryTree⟩

/-- Negative witness: `Filter.cofinite` on $\mathbb{N}$ is not suitable, witnessed by
`Filter.cofiniteBinaryTree`. -/
theorem not_isSuitable_cofinite : ¬ (Filter.cofinite : Filter ℕ).IsSuitable := by
  intro hsuit
  obtain ⟨f, hf⟩ := hsuit cofiniteBinaryTree
  have hcomp_mem : (cofiniteBinaryTree.branchZero f)ᶜ.Finite := Filter.mem_cofinite.mp hf
  have hsub : cofiniteBinaryTree.branchOne f ⊆ (cofiniteBinaryTree.branchZero f)ᶜ :=
    (cofiniteBinaryTree.disjoint_branchZero_branchOne f).subset_compl_left
  have h1_fin : (cofiniteBinaryTree.branchOne f).Finite := hcomp_mem.subset hsub
  have hrange : Set.range (fun n : ℕ ↦ 2 * wordIndex (bitPrefix f n)) ⊆
      cofiniteBinaryTree.branchOne f := by
    rintro _ ⟨n, rfl⟩
    rw [BinaryTree.mem_branchOne_iff]
    refine ⟨n, ?_, ?_⟩
    · simp [cofiniteBinaryTree]
    · simp [cofiniteBinaryTree]
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * wordIndex (bitPrefix f n)) := by
    intro m n hmn
    dsimp only at hmn
    have hidx : wordIndex (bitPrefix f m) = wordIndex (bitPrefix f n) := by omega
    exact (strictMono_wordIndex_bitPrefix f).injective hidx
  exact (Set.infinite_range_of_injective hinj) (h1_fin.subset hrange)

end BinaryTreeSuitable

end Filter



