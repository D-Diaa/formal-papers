module

public import PaperLib.Order.UpperLower.Dilworth
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Card

import PaperLib.Combinatorics.SetFamily.SetPair
import PaperLib.Combinatorics.SetFamily.SkewBollobas.Basic
import PaperLib.Combinatorics.SetFamily.SkewBollobas.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Greene–Kleitman `k`-Saturation Duality and Bollobás Set-Pairs

This module develops two central pillars of extremal poset and set-family theory under standard
Lean axioms:

1. **Greene–Kleitman `k`-Saturation Duality**: For a finite partially ordered set `P` and `k : ℕ`,
   a subset `S : Finset P` is a union of `k` antichains (`IsKAntichainUnion`) if and only if it
   contains no chain of size `k + 1` (`IsKFamily`). Its maximum cardinality
   `MaxKAntichainUnionSize P k` equals the minimum of the chain-partition `k`-norm
   `chainPartitionKNorm 𝒞 k = ∑ C ∈ 𝒞, min C.card k` over all chain partitions `𝒞` of `P`.
   Moreover, for every `k ≥ 1`, there exists a single chain partition simultaneously `k`-saturated
   and `(k + 1)`-saturated, proved via Frank's minimum-cost network flow and Bellman–Ford potential
   construction. Setting `k = 1` recovers Dilworth's theorem.
2. **Bollobás Set-Pairs, LYM, Sperner, and Lovász Skew Set-Pairs**: The cross-disjoint set-pairs
   inequality (`bollobas_setPairs_inequality`), its LYM (`lym_inequality`) and Sperner
   (`sperner_theorem`) corollaries on the Boolean lattice, and Lovász's exterior-algebra bound for
   ordered skew set-pair systems (`bollobas_twoFamilies_skewSetPair_bound`), accompanied by
   concrete sharpness and non-vacuity witnesses.
-/

public section

namespace Order.GreeneBollobasFishburn

/-! ### `k`-Antichain Unions, `k`-Families, and Mirsky's Equivalence -/

/-- A finite subset `S` of a poset `P` is a `k`-antichain union if it is covered by `k`
antichains. -/
def IsKAntichainUnion {P : Type*} [LE P] (k : ℕ) (S : Finset P) : Prop :=
  ∃ A : Fin k → Finset P,
    (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) ∧ ∀ x : P, x ∈ S ↔ ∃ i, x ∈ A i

/-- Unfolding identity for `IsKAntichainUnion`. -/
theorem isKAntichainUnion_def {P : Type*} [LE P] (k : ℕ) (S : Finset P) :
    IsKAntichainUnion k S =
      (∃ A : Fin k → Finset P,
        (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) ∧ ∀ x : P, x ∈ S ↔ ∃ i, x ∈ A i) :=
  propext Iff.rfl

/-- Characterization of `IsKAntichainUnion`. -/
@[simp]
lemma isKAntichainUnion_iff {P : Type*} [LE P] {k : ℕ} {S : Finset P} :
    IsKAntichainUnion k S ↔
      ∃ A : Fin k → Finset P,
        (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) ∧ ∀ x : P, x ∈ S ↔ ∃ i, x ∈ A i :=
  Iff.rfl

/-- A finite subset `S` of a poset `P` is a `k`-family if every chain contained in `S` has
cardinality at most `k`. -/
def IsKFamily {P : Type*} [LE P] (k : ℕ) (S : Finset P) : Prop :=
  ∀ C : Finset P, C ⊆ S → IsChain (· ≤ ·) (C : Set P) → C.card ≤ k

/-- Unfolding identity for `IsKFamily`. -/
theorem isKFamily_def {P : Type*} [LE P] (k : ℕ) (S : Finset P) :
    IsKFamily k S = (∀ C : Finset P, C ⊆ S → IsChain (· ≤ ·) (C : Set P) → C.card ≤ k) :=
  propext Iff.rfl

/-- Characterization of `IsKFamily`. -/
@[simp]
lemma isKFamily_iff {P : Type*} [LE P] {k : ℕ} {S : Finset P} :
    IsKFamily k S ↔ ∀ C : Finset P, C ⊆ S → IsChain (· ≤ ·) (C : Set P) → C.card ≤ k :=
  Iff.rfl

/-- A subset is a `k`-family if and only if it contains no chain of cardinality `k + 1`. -/
theorem isKFamily_iff_no_chain_card_add_one {P : Type*} [LE P] {k : ℕ} {S : Finset P} :
    IsKFamily k S ↔
      ¬ ∃ C : Finset P, C ⊆ S ∧ IsChain (· ≤ ·) (C : Set P) ∧ C.card = k + 1 :=
  ⟨fun hS ⟨C, hCS, hC, hcard⟩ ↦ by have := hS C hCS hC; omega, fun hno C hCS hC ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨D, hDC, hDcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    exact hno ⟨D, hDC.trans hCS, hC.mono (by exact_mod_cast hDC), hDcard⟩⟩

/-- The empty subset is a `k`-antichain union for every `k`. -/
theorem isKAntichainUnion_empty {P : Type*} [LE P] (k : ℕ) : IsKAntichainUnion k (∅ : Finset P) :=
  ⟨fun _ ↦ ∅, fun _ ↦ by simp [IsAntichain], fun _ ↦ by simp⟩

/-- Only the empty set is a `0`-antichain union. -/
theorem isKAntichainUnion_zero_iff {P : Type*} [LE P] {S : Finset P} :
    IsKAntichainUnion 0 S ↔ S = ∅ :=
  ⟨fun ⟨_, _, hS⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x ↦ by simp [hS],
    fun h ↦ h ▸ isKAntichainUnion_empty 0⟩

/-- A `1`-antichain union is precisely an antichain. -/
theorem isKAntichainUnion_one_iff {P : Type*} [LE P] {S : Finset P} :
    IsKAntichainUnion 1 S ↔ IsAntichain (· ≤ ·) (S : Set P) :=
  ⟨fun ⟨A, hA, hS⟩ ↦ by
    have hEq : S = A 0 := by ext x; rw [hS]; exact
      ⟨fun ⟨i, hi⟩ ↦ by simpa [Subsingleton.elim i 0] using hi, fun hx ↦ ⟨0, hx⟩⟩
    simpa [hEq] using hA 0,
    fun hS ↦ ⟨fun _ ↦ S, fun _ ↦ hS, fun _ ↦ ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩⟩⟩

/-- Monotonicity of `IsKAntichainUnion` in the number of antichains. -/
theorem IsKAntichainUnion.mono {P : Type*} [LE P] {k₁ k₂ : ℕ} {S : Finset P}
    (hS : IsKAntichainUnion k₁ S) (h : k₁ ≤ k₂) : IsKAntichainUnion k₂ S := by
  rcases hS with ⟨A, hA, hcov⟩
  refine ⟨fun i ↦ if hi : i.val < k₁ then A ⟨i.val, hi⟩ else ∅, fun i ↦ ?_, fun x ↦ ?_⟩
  · dsimp only; split_ifs with hi; exacts [hA ⟨i.val, hi⟩, by simp [IsAntichain]]
  · rw [hcov]; refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, by simp [i.isLt, hi]⟩,
      fun ⟨i, hi⟩ ↦ ?_⟩
    dsimp only at hi; split_ifs at hi with hlt; exacts [⟨⟨i.val, hlt⟩, hi⟩, by simp at hi]

/-- A subset of a `k`-antichain union is again a `k`-antichain union. -/
theorem IsKAntichainUnion.subset {P : Type*} [LE P] {k : ℕ} {S T : Finset P}
    (hT : IsKAntichainUnion k T) (hST : S ⊆ T) : IsKAntichainUnion k S := by
  classical
  rcases hT with ⟨A, hA, hcov⟩
  exact ⟨fun i ↦ A i ∩ S, fun i ↦ (hA i).subset (by simp), fun x ↦
    ⟨fun hx ↦ let ⟨i, hi⟩ := (hcov x).mp (hST hx); ⟨i, Finset.mem_inter.mpr ⟨hi, hx⟩⟩,
      fun ⟨_, hi⟩ ↦ (Finset.mem_inter.mp hi).2⟩⟩

/-- **Mirsky's `k`-Family Equivalence**: A finite subset `S` of a partial order `P` is a union of
`k` antichains if and only if it contains no chain of cardinality `k + 1`. -/
theorem isKAntichainUnion_iff_isKFamily {P : Type*} [PartialOrder P] {k : ℕ} {S : Finset P} :
    IsKAntichainUnion k S ↔ IsKFamily k S := by
  classical
  refine ⟨fun ⟨A, hA, hcov⟩ C hCS hC ↦ ?_, fun hS ↦ ?_⟩
  · choose f hf using fun x : C ↦ (hcov x.1).mp (hCS x.2)
    have hinj : Function.Injective f := fun x y hxy ↦ by
      by_contra hne; have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      exact (hC x.2 y.2 hne').elim (hA (f x) (hf x) (hxy ▸ hf y) hne')
        (hA (f x) (hxy ▸ hf y) (hf x) hne'.symm)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  · let E (x : P) : Set ℕ := {m | ∃ C : Finset P, C ⊆ S ∧ IsChain (· ≤ ·) (C : Set P) ∧
      x ∈ C ∧ (∀ y ∈ C, y ≤ x) ∧ C.card = m}
    have hbdd : ∀ x, BddAbove (E x) := fun _ ↦
      ⟨S.card, fun _ ⟨_, hCS, _, _, _, h⟩ ↦ h ▸ Finset.card_le_card hCS⟩
    have h1 : ∀ {x}, x ∈ S → 1 ∈ E x := fun {x} hx ↦
      ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp [Set.subsingleton_singleton.isChain],
        Finset.mem_singleton_self x, fun y hy ↦ by rw [Finset.mem_singleton.mp hy],
        Finset.card_singleton x⟩
    refine ⟨fun i ↦ S.filter (fun x ↦ sSup (E x) = i.val + 1), fun i a ha b hb hab hle ↦ ?_,
      fun x ↦ ⟨fun hx ↦ ?_, fun ⟨_, hi⟩ ↦ (Finset.mem_filter.mp hi).1⟩⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      have hlt : a < b := lt_of_le_of_ne hle hab
      obtain ⟨C, hCS, hC, _, hmax, hcard⟩ := Nat.sSup_mem ⟨1, h1 ha.1⟩ (hbdd a)
      have hbC : b ∉ C := fun hbC ↦ not_le_of_gt hlt (hmax b hbC)
      have hle' : (insert b C).card ≤ sSup (E b) := le_csSup (hbdd b)
        ⟨insert b C, Finset.insert_subset_iff.mpr ⟨hb.1, hCS⟩, fun u hu v hv huv ↦ by
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          exacts [absurd rfl huv, Or.inr ((hmax v hv).trans hlt.le),
            Or.inl ((hmax u hu).trans hlt.le), hC hu hv huv],
          Finset.mem_insert_self b C, fun z hz ↦ (Finset.mem_insert.mp hz).elim
            (fun h ↦ h ▸ le_rfl) fun hz ↦ (hmax z hz).trans hlt.le, rfl⟩
      rw [Finset.card_insert_of_notMem hbC, hcard] at hle'; omega
    · have hpos : 1 ≤ sSup (E x) := le_csSup (hbdd x) (h1 hx)
      have hle : sSup (E x) ≤ k := csSup_le ⟨1, h1 hx⟩ fun _ ⟨C, hCS, hC, _, _, h⟩ ↦ h ▸ hS C hCS hC
      exact ⟨⟨sSup (E x) - 1, by omega⟩, Finset.mem_filter.mpr ⟨hx, by dsimp; omega⟩⟩

/-! ### Maximum `k`-Antichain Union Size -/

/-- The maximum cardinality of a `k`-antichain union (equivalently, a `k`-family) in a finite
poset `P`. -/
noncomputable def MaxKAntichainUnionSize (P : Type*) [PartialOrder P] [Finite P] (k : ℕ) : ℕ :=
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidablePred (IsKAntichainUnion (P := P) k) := Classical.decPred _
  ((Finset.univ : Finset P).powerset.filter (IsKAntichainUnion (P := P) k)).sup Finset.card

/-- Every `k`-antichain union in `P` has cardinality at most `MaxKAntichainUnionSize P k`. -/
theorem card_le_maxKAntichainUnionSize {P : Type*} [PartialOrder P] [Finite P] {k : ℕ}
    {S : Finset P} (hS : IsKAntichainUnion k S) : S.card ≤ MaxKAntichainUnionSize P k := by
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidablePred (IsKAntichainUnion (P := P) k) := Classical.decPred _
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)

/-- There exists a `k`-antichain union attaining `MaxKAntichainUnionSize P k`. -/
theorem exists_isKAntichainUnion_card_eq (P : Type*) [PartialOrder P] [Finite P] (k : ℕ) :
    ∃ S : Finset P, IsKAntichainUnion k S ∧ S.card = MaxKAntichainUnionSize P k := by
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidablePred (IsKAntichainUnion (P := P) k) := Classical.decPred _
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup
    ((Finset.univ : Finset P).powerset.filter (IsKAntichainUnion (P := P) k))
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isKAntichainUnion_empty k⟩⟩ Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard.symm⟩

/-- Unfolding identity for `MaxKAntichainUnionSize`. -/
theorem maxKAntichainUnionSize_def (P : Type*) [PartialOrder P] [Finite P] (k : ℕ) :
    MaxKAntichainUnionSize P k =
      sSup {m : ℕ | ∃ S : Finset P, IsKAntichainUnion k S ∧ S.card = m} :=
  let ⟨S₀, hS₀, hcard₀⟩ := exists_isKAntichainUnion_card_eq P k
  have hbdd : BddAbove {m : ℕ | ∃ S : Finset P, IsKAntichainUnion k S ∧ S.card = m} :=
    ⟨MaxKAntichainUnionSize P k, fun _ ⟨_, hS, h⟩ ↦ h ▸ card_le_maxKAntichainUnionSize hS⟩
  le_antisymm (hcard₀ ▸ le_csSup hbdd ⟨S₀, hS₀, rfl⟩) (csSup_le
    ⟨0, show ∃ S : Finset P, IsKAntichainUnion k S ∧ S.card = 0 from
      ⟨∅, isKAntichainUnion_empty k, Finset.card_empty⟩⟩
    fun _ ⟨_, hS, h⟩ ↦ h ▸ card_le_maxKAntichainUnionSize hS)

/-- For `k = 0`, the maximum `0`-antichain union size is `0`. -/
@[simp]
theorem maxKAntichainUnionSize_zero (P : Type*) [PartialOrder P] [Finite P] :
    MaxKAntichainUnionSize P 0 = 0 := by
  obtain ⟨S, hS, hcard⟩ := exists_isKAntichainUnion_card_eq P 0
  rw [← hcard, isKAntichainUnion_zero_iff.mp hS, Finset.card_empty]

/-- `MaxKAntichainUnionSize P` is monotone in `k`. -/
theorem maxKAntichainUnionSize_mono (P : Type*) [PartialOrder P] [Finite P] {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : MaxKAntichainUnionSize P k₁ ≤ MaxKAntichainUnionSize P k₂ :=
  let ⟨_, hS, hcard⟩ := exists_isKAntichainUnion_card_eq P k₁
  hcard ▸ card_le_maxKAntichainUnionSize (hS.mono h)

/-- `MaxKAntichainUnionSize` is bounded by the cardinality of `P`. -/
theorem maxKAntichainUnionSize_le_card (P : Type*) [PartialOrder P] [Fintype P] (k : ℕ) :
    MaxKAntichainUnionSize P k ≤ Fintype.card P :=
  let ⟨S, _, hcard⟩ := exists_isKAntichainUnion_card_eq P k
  hcard ▸ Finset.card_le_univ S

private lemma maxKAntichainUnionSize_le_of_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    [Finite X] [Finite Y] (f : X ≃o Y) (k : ℕ) :
    MaxKAntichainUnionSize X k ≤ MaxKAntichainUnionSize Y k := by
  obtain ⟨S, ⟨A, hA, hcov⟩, hcard⟩ := exists_isKAntichainUnion_card_eq X k
  have hmapS : IsKAntichainUnion k (S.map f.toEquiv.toEmbedding) :=
    ⟨fun i ↦ (A i).map f.toEquiv.toEmbedding, fun i _ ha _ hb hab hle ↦ by
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨x₁, hx₁, rfl⟩; rcases hb with ⟨x₂, hx₂, rfl⟩
      exact hA i hx₁ hx₂ (fun h ↦ hab (congrArg f h)) (f.map_rel_iff.mp hle), fun y ↦ by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨x, hx, hfx⟩ ↦ let ⟨i, hi⟩ := (hcov x).mp hx; ⟨i, x, hi, hfx⟩,
        fun ⟨i, x, hx, hfx⟩ ↦ ⟨x, (hcov x).mpr ⟨i, hx⟩, hfx⟩⟩⟩
  simpa [hcard] using card_le_maxKAntichainUnionSize hmapS

/-- Order-isomorphic finite posets have the same maximum `k`-antichain union size. -/
theorem maxKAntichainUnionSize_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃o Q) (k : ℕ) :
    MaxKAntichainUnionSize P k = MaxKAntichainUnionSize Q k :=
  le_antisymm (maxKAntichainUnionSize_le_of_orderIso e k)
    (maxKAntichainUnionSize_le_of_orderIso e.symm k)

/-- For `k = 1`, `MaxKAntichainUnionSize P 1` equals `Order.antichainWidth P`. -/
theorem maxKAntichainUnionSize_one_eq_antichainWidth (P : Type*) [PartialOrder P] [Fintype P] :
    MaxKAntichainUnionSize P 1 = Order.antichainWidth P :=
  le_antisymm
    (let ⟨_, hS, hcard⟩ := exists_isKAntichainUnion_card_eq P 1
     hcard ▸ Order.card_le_antichainWidth (isKAntichainUnion_one_iff.mp hS))
    (let ⟨_, hA, hcard⟩ := Order.exists_isAntichain_card_eq_antichainWidth (P := P)
     hcard ▸ card_le_maxKAntichainUnionSize (isKAntichainUnion_one_iff.mpr hA))

/-! ### Chain-Partition `k`-Norm, `k`-Saturation, and Weak Duality -/

/-- The `k`-norm `β_k(𝒞) = ∑ C ∈ 𝒞, min C.card k` of a family of subsets `𝒞`. -/
def chainPartitionKNorm {P : Type*} (𝒞 : Finset (Finset P)) (k : ℕ) : ℕ :=
  ∑ C ∈ 𝒞, min C.card k

/-- Unfolding identity for `chainPartitionKNorm`. -/
theorem chainPartitionKNorm_def {P : Type*} (𝒞 : Finset (Finset P)) (k : ℕ) :
    chainPartitionKNorm 𝒞 k = ∑ C ∈ 𝒞, min C.card k := by unfold chainPartitionKNorm; rfl

/-- The `0`-norm of any family is `0`. -/
@[simp]
theorem chainPartitionKNorm_zero {P : Type*} (𝒞 : Finset (Finset P)) :
    chainPartitionKNorm 𝒞 0 = 0 := by simp [chainPartitionKNorm]

/-- For a chain partition `𝒞`, the `1`-norm equals the number of chains `𝒞.card`. -/
theorem chainPartitionKNorm_one_of_isChainPartition {P : Type*} [LE P] {𝒞 : Finset (Finset P)}
    (h𝒞 : Order.IsChainPartition P 𝒞) : chainPartitionKNorm 𝒞 1 = 𝒞.card := by
  rw [chainPartitionKNorm_def, Finset.sum_congr rfl fun C hC ↦
    Nat.min_eq_right (Finset.Nonempty.card_pos (h𝒞.1 C hC).1)]; simp

/-- A chain partition `𝒞` of `P` is `k`-saturated if its `k`-norm equals the maximum size of a
`k`-antichain union in `P`. -/
def IsKSaturated (P : Type*) [PartialOrder P] [Finite P]
    (𝒞 : Finset (Finset P)) (k : ℕ) : Prop :=
  Order.IsChainPartition P 𝒞 ∧ chainPartitionKNorm 𝒞 k = MaxKAntichainUnionSize P k

/-- Unfolding identity for `IsKSaturated`. -/
theorem isKSaturated_def (P : Type*) [PartialOrder P] [Finite P]
    (𝒞 : Finset (Finset P)) (k : ℕ) :
    IsKSaturated P 𝒞 k =
      (Order.IsChainPartition P 𝒞 ∧ chainPartitionKNorm 𝒞 k = MaxKAntichainUnionSize P k) :=
  propext Iff.rfl

/-- Characterization of `IsKSaturated`. -/
@[simp]
lemma isKSaturated_iff {P : Type*} [PartialOrder P] [Finite P]
    {𝒞 : Finset (Finset P)} {k : ℕ} :
    IsKSaturated P 𝒞 k ↔
      Order.IsChainPartition P 𝒞 ∧ chainPartitionKNorm 𝒞 k = MaxKAntichainUnionSize P k :=
  Iff.rfl

private lemma card_eq_sum_inter_of_isChainPartition {P : Type*} [LE P] [DecidableEq P]
    {𝒞 : Finset (Finset P)} (h𝒞 : Order.IsChainPartition P 𝒞) (S : Finset P) :
    S.card = ∑ C ∈ 𝒞, (S ∩ C).card := by
  have hS_eq : S = 𝒞.biUnion (fun C ↦ S ∩ C) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hx ↦ let ⟨C, hC, hxC⟩ := h𝒞.2.2 x; ⟨C, hC, hx, hxC⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hS_eq]
  exact Finset.card_biUnion fun _ h₁ _ h₂ hne ↦
    (h𝒞.2.1 h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Every `k`-antichain union has size at most the `k`-norm of any chain partition. -/
theorem card_le_chainPartitionKNorm {P : Type*} [PartialOrder P] {𝒞 : Finset (Finset P)}
    {S : Finset P} {k : ℕ} (h𝒞 : Order.IsChainPartition P 𝒞)
    (hS : IsKAntichainUnion k S) : S.card ≤ chainPartitionKNorm 𝒞 k := by
  classical
  rw [card_eq_sum_inter_of_isChainPartition h𝒞 S, chainPartitionKNorm_def]
  exact Finset.sum_le_sum fun C hC ↦ le_min (Finset.card_le_card Finset.inter_subset_right)
    (isKAntichainUnion_iff_isKFamily.mp hS (S ∩ C) Finset.inter_subset_left
      ((h𝒞.1 C hC).2.mono (by exact_mod_cast Finset.inter_subset_right)))

/-- **Weak Greene–Kleitman Duality**: For every chain partition `𝒞` of a finite poset `P`,
`MaxKAntichainUnionSize P k ≤ chainPartitionKNorm 𝒞 k`. -/
theorem maxKAntichainUnionSize_le_chainPartitionKNorm {P : Type*} [PartialOrder P] [Finite P]
    {𝒞 : Finset (Finset P)} {k : ℕ} (h𝒞 : Order.IsChainPartition P 𝒞) :
    MaxKAntichainUnionSize P k ≤ chainPartitionKNorm 𝒞 k :=
  let ⟨_, hS, hcard⟩ := exists_isKAntichainUnion_card_eq P k
  hcard ▸ card_le_chainPartitionKNorm h𝒞 hS

/-! ### Frank's Min-Cost Flow Proof of Simultaneous `(k, k + 1)`-Saturation -/

section MinCostFlow

private inductive Node (P : Type*)
  | src | snk | inV (x : P) | outV (x : P)

private def nodeEquiv (P : Type*) : Node P ≃ (Unit ⊕ Unit) ⊕ (P ⊕ P) :=
  ⟨fun | .src => .inl (.inl ()) | .snk => .inl (.inr ())
       | .inV x => .inr (.inl x) | .outV x => .inr (.inr x),
   fun | .inl (.inl ()) => .src | .inl (.inr ()) => .snk
       | .inr (.inl x) => .inV x | .inr (.inr x) => .outV x,
   fun u ↦ by cases u <;> rfl, fun u ↦ by rcases u with ⟨⟨⟩ | ⟨⟩⟩ | ⟨_ | _⟩ <;> rfl⟩

@[instance_reducible]
private def instFintypeNode (P : Type*) [Fintype P] : Fintype (Node P) :=
  Fintype.ofEquiv _ (nodeEquiv P).symm

private lemma getLast?_append_concat {α : Type*} (p r : List α) (v b : α) :
    (p ++ v :: (r ++ [b])).getLast? = some b := by
  rw [List.getLast?_append_of_ne_nil _ (by simp), ← List.cons_append, List.getLast?_concat]

private lemma getLast?_split_cycle {α : Type*} (p q r : List α) (x : α) :
    (p ++ x :: r).getLast? = (p ++ x :: (q ++ x :: r)).getLast? := by
  rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
  cases r with
  | nil => rw [← List.cons_append, List.getLast?_concat]; rfl
  | cons _ _ =>
    rw [List.getLast?_cons_cons, ← List.cons_append (a := x) (as := q),
      List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_cons]

private lemma list_split_two_indices {α : Type*} (l : List α) {i j : Fin l.length}
    (hlt : i.val < j.val) (heq : l[i.val] = l[j.val]) :
    ∃ p q r : List α, l = p ++ l[i.val] :: (q ++ l[i.val] :: r) ∧ p.length = i.val := by
  refine ⟨l.take i.val, (l.drop (i.val + 1)).take (j.val - i.val - 1), l.drop (j.val + 1),
    ?_, by simp⟩
  have hdrop : (l.drop (i.val + 1)).drop (j.val - i.val - 1) = l.drop j.val := by
    rw [List.drop_drop]; congr 1; omega
  conv_lhs =>
    rw [← List.take_append_drop i.val l, List.drop_eq_getElem_cons i.isLt,
      ← List.take_append_drop (j.val - i.val - 1) (l.drop (i.val + 1)), hdrop,
      List.drop_eq_getElem_cons j.isLt]
  rw [heq]

private noncomputable def resWeight {P : Type*} (k : ℕ) : Node P → Node P → ℤ
  | .src, .inV _ => 2 * k + 1 | .inV _, .src => -(2 * k + 1)
  | .inV x, .outV y => let _ := Classical.decEq P; if x = y then -2 else 0
  | .outV x, .inV y => let _ := Classical.decEq P; if x = y then 2 else 0
  | _, _ => 0

private noncomputable def walkWeight {P : Type*} (k : ℕ) : List (Node P) → ℤ
  | [] | [_] => 0 | u :: v :: t => resWeight k u v + walkWeight k (v :: t)

private lemma walkWeight_append_cons {P : Type*} (k : ℕ) {p q : List (Node P)} {v : Node P} :
    walkWeight k (p ++ v :: q) = walkWeight k (p ++ [v]) + walkWeight k (v :: q) := by
  induction p with
  | nil => simp [walkWeight]
  | cons _ p ih => cases p with
    | nil => simp [walkWeight]
    | cons _ _ =>
      simp only [List.cons_append, walkWeight]; rw [← List.cons_append, ih,
        ← List.cons_append]; ring

private lemma walkWeight_append_singleton {P : Type*} (k : ℕ) {w : List (Node P)} (hne : w ≠ [])
    (v : Node P) : walkWeight k (w ++ [v]) = walkWeight k w + resWeight k (w.getLast hne) v := by
  have h : w ++ [v] = w.dropLast ++ w.getLast hne :: [v] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne, List.append_assoc, List.singleton_append]
  rw [h, walkWeight_append_cons, List.dropLast_append_getLast hne]; simp [walkWeight]

private lemma walkWeight_split_cycle {P : Type*} (k : ℕ) (p q r : List (Node P)) (x : Node P) :
    walkWeight k (p ++ x :: (q ++ x :: r)) =
      walkWeight k (x :: (q ++ [x])) + walkWeight k (p ++ x :: r) := by
  have h1 := walkWeight_append_cons k (p := p) (v := x) (q := q ++ x :: r)
  have h2 := walkWeight_append_cons k (p := x :: q) (v := x) (q := r)
  have h3 := walkWeight_append_cons k (p := p) (v := x) (q := r)
  simp only [List.cons_append] at h2; linarith

private lemma walkWeight_eq_sum_fin {P : Type*} (k : ℕ) (w : List (Node P)) :
    walkWeight k w = ∑ i : Fin (w.length - 1),
        resWeight k (w[i.val]'(by omega)) (w[i.val + 1]'(by omega)) := by
  induction w with
  | nil => simp [walkWeight]
  | cons u t ih => cases t with
    | nil => simp [walkWeight]
    | cons v t =>
      simp only [walkWeight, ih]
      change _ = ∑ i : Fin (t.length + 1),
        resWeight k ((u :: v :: t)[i.val]'(by simp)) ((u :: v :: t)[i.val + 1]'(by simp; omega))
      rw [Fin.sum_univ_succ]; simp

private lemma sum_node_eq {P : Type*} [Fintype P] (g : Node P → ℤ) :
    let _ : Fintype (Node P) := instFintypeNode P
    (∑ u : Node P, g u) = g .src + g .snk + (∑ y : P, g (.inV y)) + ∑ y : P, g (.outV y) := by
  dsimp only; let _ : Fintype (Node P) := instFintypeNode P
  rw [Fintype.sum_equiv (nodeEquiv P) g (fun z ↦ g ((nodeEquiv P).symm z)) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, nodeEquiv, Equiv.coe_fn_symm_mk]; ring

private def flipBool (p q : Prop) [Decidable p] [Decidable q] (b : Bool) : Bool :=
  if p then true else if q then false else b

private lemma flipBool_diff {p q : Prop} [Decidable p] [Decidable q] {b : Bool}
    (hpq : ¬ (p ∧ q)) (hp : p → b = false) (hq : q → b = true) :
    ((flipBool p q b).toNat : ℤ) - (b.toNat : ℤ) =
      (if p then (1 : ℤ) else 0) - (if q then (1 : ℤ) else 0) := by
  by_cases h1 : p
  · simp [flipBool, h1, show ¬ q from fun h ↦ hpq ⟨h1, h⟩, hp h1]
  · by_cases h2 : q <;> simp [flipBool, h1, h2, hq]

private lemma sum_eq_sum_sub_of_zero_at {P : Type*} [Fintype P] (x : P) (φ ψ : P → ℤ)
    (hx : φ x = 0) (hne : ∀ y, y ≠ x → φ y = ψ y) : (∑ y : P, φ y) = (∑ y : P, ψ y) - ψ x := by
  classical
  rw [← Finset.add_sum_erase _ φ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ ψ (Finset.mem_univ x),
    Finset.sum_congr rfl fun y hy ↦ hne y (Finset.ne_of_mem_erase hy), hx]; ring

private lemma nat_eq_add_sum_of_int_diff {P : Type*} [Fintype P] {m m' a a' : Bool}
    {g g' : P → Bool} (hold : m.toNat = a.toNat + ∑ y : P, (g y).toNat)
    (hdiff : ((m'.toNat : ℤ) - (m.toNat : ℤ)) - ((a'.toNat : ℤ) - (a.toNat : ℤ)) -
      ∑ y : P, (((g' y).toNat : ℤ) - ((g y).toNat : ℤ)) = 0) :
    m'.toNat = a'.toNat + ∑ y : P, (g' y).toNat := by
  have holdZ : (m.toNat : ℤ) = (a.toNat : ℤ) + ∑ y : P, ((g y).toNat : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_sum] using congrArg (Nat.cast (R := ℤ)) hold
  simp only [Finset.sum_sub_distrib] at hdiff
  exact_mod_cast (by linarith : (m'.toNat : ℤ) = (a'.toNat : ℤ) + ∑ y : P, ((g' y).toNat : ℤ))

private lemma sum_pairIndicator_mul {α : Type*} [Fintype α] {L : ℕ}
    (e : Fin L → α × α) [∀ u v, Decidable (∃ i, e i = (u, v))]
    (he : Function.Injective e) (w : α → α → ℤ) :
    (∑ u : α, ∑ v : α, (if ∃ i, e i = (u, v) then (1 : ℤ) else 0) * w u v) =
      ∑ i : Fin L, w (e i).1 (e i).2 := by
  classical
  calc _ = ∑ p : α × α, if p ∈ Finset.univ.image e then w p.1 p.2 else 0 := by
        rw [← Fintype.sum_prod_type (f := fun p : α × α ↦
          (if ∃ i, e i = p then (1 : ℤ) else 0) * w p.1 p.2)]
        exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : ∃ i, e i = p <;> simp [h]
    _ = ∑ p ∈ Finset.univ.image e, w p.1 p.2 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i : Fin L, w (e i).1 (e i).2 := Finset.sum_image fun _ _ _ _ h ↦ he h

private lemma bool_flow_eq {P : Type*} [Fintype P] {m a : Bool} {g : P → Bool}
    (heq : m.toNat = a.toNat + ∑ z : P, (g z).toNat) :
    (a = true → m = true) ∧ (∀ y, g y = true → m = true ∧ a = false) ∧
    (∀ y₁ y₂, g y₁ = true → g y₂ = true → y₁ = y₂) ∧
    (m = true → (¬ ∃ y, g y = true) → a = true) := by
  classical
  refine ⟨fun ha ↦ by cases m <;> simp only [Bool.toNat_false, Bool.toNat_true, ha] at heq <;>
      first | rfl | omega, fun y hy ↦ ?_, fun y₁ y₂ h₁ h₂ ↦ ?_, fun hm hno ↦ ?_⟩
  · have hle := Finset.single_le_sum (f := fun z ↦ (g z).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)
    cases m <;> cases a <;> simp only [Bool.toNat_false, Bool.toNat_true, hy] at heq hle <;>
      first | exact ⟨rfl, rfl⟩ | omega
  · by_contra hne
    have h2 : (g y₁).toNat + (g y₂).toNat ≤ ∑ z : P, (g z).toNat := by
      simpa [Finset.sum_pair hne] using
        Finset.sum_le_sum_of_subset (f := fun z ↦ (g z).toNat) (Finset.subset_univ {y₁, y₂})
    cases m <;> simp only [Bool.toNat_false, Bool.toNat_true, h₁, h₂] at heq h2 <;> omega
  · have hsum : ∑ z : P, (g z).toNat = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by simp [Bool.eq_false_iff.mpr fun hy ↦ hno ⟨y, hy⟩]
    cases a <;> simp [hm, hsum] at heq ⊢

private lemma card_filter_lt_of_ssubset {P : Type*} [Fintype P] {p q : P → Prop}
    [DecidablePred p] [DecidablePred q] (hsub : ∀ z, p z → q z) {w : P} (hwq : q w) (hwp : ¬ p w) :
    (Finset.univ.filter p).card < (Finset.univ.filter q).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub _ (Finset.mem_filter.mp hz).2⟩,
      fun h ↦ hwp (Finset.mem_filter.mp (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwq⟩)).2⟩)

/-- A valid 0–1 chain flow on the split DAG of a finite poset `P`. -/
private structure ChainFlow (P : Type*) [PartialOrder P] [Fintype P] where
  srcIn : P → Bool
  mid : P → Bool
  outSnk : P → Bool
  arc : P → P → Bool
  arc_lt : ∀ x y, arc x y = true → x < y
  in_eq : ∀ x, (mid x).toNat = (srcIn x).toNat + ∑ y : P, (arc y x).toNat
  out_eq : ∀ x, (mid x).toNat = (outSnk x).toNat + ∑ y : P, (arc x y).toNat

private def ChainFlow.zero (P : Type*) [PartialOrder P] [Fintype P] : ChainFlow P :=
  ⟨fun _ ↦ false, fun _ ↦ false, fun _ ↦ false, fun _ _ ↦ false,
    fun _ _ h ↦ by simp at h, fun _ ↦ by simp, fun _ ↦ by simp⟩

private lemma chainFlow_finite (P : Type*) [PartialOrder P] [Fintype P] : Finite (ChainFlow P) :=
  Finite.of_injective (fun f : ChainFlow P ↦ (f.srcIn, f.mid, f.outSnk, f.arc)) fun f g h ↦ by
    cases f; cases g; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

section FixedPoset

variable {P : Type*} [PartialOrder P] [Fintype P]

private def ChainFlow.cost (k : ℕ) (f : ChainFlow P) : ℤ :=
  (2 * k + 1 : ℤ) * (∑ x : P, ((f.srcIn x).toNat : ℤ)) - 2 * (∑ x : P, ((f.mid x).toNat : ℤ))

private lemma ChainFlow.arc_eq_false_of_srcIn (f : ChainFlow P) {x : P}
    (h : f.srcIn x = true) (y : P) : f.arc y x = false :=
  Bool.eq_false_iff.mpr fun ha ↦
    Bool.noConfusion (h.symm.trans ((bool_flow_eq (f.in_eq x)).2.1 y ha).2)

private lemma ChainFlow.arc_eq_false_of_outSnk (f : ChainFlow P) {x : P}
    (h : f.outSnk x = true) (y : P) : f.arc x y = false :=
  Bool.eq_false_iff.mpr fun ha ↦
    Bool.noConfusion (h.symm.trans ((bool_flow_eq (f.out_eq x)).2.1 y ha).2)

private def resEdge (f : ChainFlow P) : Node P → Node P → Prop
  | .src, .inV _ | .outV _, .snk | .snk, .src | .src, .snk => True
  | .inV x, .src => f.srcIn x = true
  | .snk, .outV x => f.outSnk x = true
  | .outV x, .inV y => x < y ∨ (x = y ∧ f.mid x = true)
  | .inV y, .outV x => (x = y ∧ f.mid x = false) ∨ f.arc x y = true
  | _, _ => False

private lemma resEdge_irrefl (f : ChainFlow P) (u : Node P) : ¬ resEdge f u u := by
  cases u <;> simp [resEdge]

private lemma resWeight_add_symm (k : ℕ) (f : ChainFlow P) {u v : Node P}
    (huv : resEdge f u v) (hvu : resEdge f v u) : resWeight k u v + resWeight k v u = 0 := by
  match u, v with
  | .src, .inV _ | .inV _, .src | .outV _, .snk | .snk, .outV _
  | .snk, .src | .src, .snk => simp [resWeight]
  | .inV x, .outV y =>
    rcases huv with ⟨rfl, hm⟩ | ha
    · rcases hvu with hlt | ⟨-, hm'⟩
      exacts [absurd hlt (lt_irrefl _), by simp [hm] at hm']
    · have hne : y ≠ x := ne_of_lt (f.arc_lt y x ha); simp [resWeight, hne, hne.symm]
  | .outV x, .inV y =>
    rcases huv with hlt | ⟨rfl, hm⟩
    · have hne : x ≠ y := ne_of_lt hlt; simp [resWeight, hne, hne.symm]
    · rcases hvu with ⟨-, hm'⟩ | ha
      exacts [by simp [hm] at hm', absurd (f.arc_lt _ _ ha) (lt_irrefl _)]
  | .src, .src | .snk, .snk | .src, .outV _ | .outV _, .src
  | .snk, .inV _ | .inV _, .snk | .inV _, .inV _ | .outV _, .outV _ => simp [resEdge] at huv

private def IsWalk (f : ChainFlow P) : List (Node P) → Prop
  | [] => False | [_] => True | u :: v :: t => resEdge f u v ∧ IsWalk f (v :: t)

private lemma isWalk_append_cons {f : ChainFlow P} {p q : List (Node P)} {v : Node P} :
    IsWalk f (p ++ v :: q) ↔ IsWalk f (p ++ [v]) ∧ IsWalk f (v :: q) := by
  induction p with
  | nil => simp [IsWalk]
  | cons _ p ih => cases p with
    | nil => simp [IsWalk]
    | cons _ _ =>
      simp only [List.cons_append, IsWalk]; rw [← List.cons_append, ih, ← List.cons_append]; tauto

private lemma isWalk_append_singleton {f : ChainFlow P} {w : List (Node P)} (hne : w ≠ [])
    (v : Node P) : IsWalk f (w ++ [v]) ↔ IsWalk f w ∧ resEdge f (w.getLast hne) v := by
  have h : w ++ [v] = w.dropLast ++ w.getLast hne :: [v] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne, List.append_assoc, List.singleton_append]
  rw [h, isWalk_append_cons, List.dropLast_append_getLast hne]; simp [IsWalk]

private lemma isWalk_getElem {f : ChainFlow P} {w : List (Node P)} (hw : IsWalk f w)
    {i : ℕ} (hi : i + 1 < w.length) : resEdge f w[i] w[i + 1] := by
  induction w generalizing i with
  | nil => simp [IsWalk] at hw
  | cons _ t ih => cases t with
    | nil => simp at hi
    | cons _ _ => cases i with | zero => exact hw.1 | succ j => exact ih hw.2 (by simpa using hi)

private lemma exists_neg_simpleCycle_of_neg_closedWalk {k : ℕ} {f : ChainFlow P}
    (hex : ∃ w : List (Node P), 2 ≤ w.length ∧ IsWalk f w ∧
      w.head? = w.getLast? ∧ walkWeight k w < 0) :
    ∃ c : List (Node P), 3 ≤ c.length ∧ c.Nodup ∧
      (∀ i : Fin c.length,
        resEdge f c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos))) ∧
      (∑ i : Fin c.length,
        resWeight k c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos))) < 0 := by
  classical
  have hexL : ∃ L : ℕ, ∃ w : List (Node P), w.length = L ∧ 2 ≤ w.length ∧
      IsWalk f w ∧ w.head? = w.getLast? ∧ walkWeight k w < 0 :=
    let ⟨w, h1, h2, h3, h4⟩ := hex; ⟨w.length, w, rfl, h1, h2, h3, h4⟩
  rcases Nat.find_spec hexL with ⟨w, hwlen, hw2, hwalk, hclosed, hneg⟩
  let c := w.dropLast; have hne : w ≠ [] := fun h ↦ by simp [h] at hw2
  have hclen : c.length = w.length - 1 := List.length_dropLast
  have hc0 : c[0]'(by omega) = w.getLast hne := by
    rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne] at hclosed
    rw [← Option.some.inj hclosed, List.head_eq_getElem_zero hne]
    exact List.getElem_dropLast (xs := w) (i := 0) (by simp; omega)
  have hnodup : c.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    simp only [Function.Injective, not_forall] at hdup; rcases hdup with ⟨i, j, hij, hneij⟩
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm (Ne.symm hneij) (lt_of_le_of_ne (not_lt.mp hlt) (by omega))
    obtain ⟨p, q, r, hc_split, hplen⟩ := list_split_two_indices c hlt hij; let v := c[i.val]
    have hw_split : w = p ++ v :: (q ++ v :: (r ++ [w.getLast hne])) := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]; change c ++ _
      rw [hc_split]; simp [v, List.append_assoc]
    have hwalk1 := isWalk_append_cons.mp (hw_split ▸ hwalk)
    have hwalk2 := isWalk_append_cons (p := v :: q) (v := v) (q := r ++ [w.getLast hne]).mp hwalk1.2
    have hwt : walkWeight k w =
        walkWeight k (v :: (q ++ [v])) + walkWeight k (p ++ v :: (r ++ [w.getLast hne])) := by
      conv_lhs => rw [hw_split]; exact walkWeight_split_cycle k p q (r ++ [w.getLast hne]) v
    have hlen_w : w.length = p.length + q.length + r.length + 3 := by rw [hw_split]; simp; omega
    have hcl2 : (p ++ v :: (r ++ [w.getLast hne])).head? =
        (p ++ v :: (r ++ [w.getLast hne])).getLast? := by
      rw [getLast?_append_concat]; cases hp : p with
      | nil => simpa [v, show i.val = 0 by rw [← hplen, hp]; rfl] using congrArg some hc0
      | cons a p' =>
        have hcne : c ≠ [] := fun h ↦ by simp [h] at hclen; omega
        have hhd := congrArg List.head? hc_split
        rw [hp, List.head?_eq_some_head hcne, List.head_eq_getElem_zero hcne] at hhd
        simpa [← hc0] using hhd.symm
    exact (show walkWeight k (v :: (q ++ [v])) < 0 ∨
        walkWeight k (p ++ v :: (r ++ [w.getLast hne])) < 0 by omega).elim
      (fun h1 ↦ Nat.find_min hexL (by simp [← hwlen, hlen_w]; omega)
        ⟨_, rfl, by simp, hwalk2.1, (getLast?_append_concat [] q v v).symm, h1⟩)
      (fun h2 ↦ Nat.find_min hexL (by simp [← hwlen, hlen_w]; omega)
        ⟨_, rfl, by simp; omega, isWalk_append_cons.mpr ⟨hwalk1.1, hwalk2.2⟩, hcl2, h2⟩)
  have hget_edge : ∀ i : Fin c.length, w[i.val]'(by omega) = c[i.val] ∧
      w[i.val + 1]'(by omega) = c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos) := fun i ↦ by
    refine ⟨(List.getElem_dropLast (xs := w) (i := i.val) (by simpa [c] using i.isLt)).symm, ?_⟩
    by_cases hlasti : i.val + 1 < c.length
    · simp only [Nat.mod_eq_of_lt hlasti]
      exact (List.getElem_dropLast (xs := w) (i := i.val + 1) (by simpa [c] using hlasti)).symm
    · have hiend : i.val + 1 = c.length := by omega
      simp only [hiend, Nat.mod_self, hc0, List.getLast_eq_getElem]; congr 1
  have hedges : ∀ i : Fin c.length,
      resEdge f c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos)) := fun i ↦ by
    have ⟨h1, h2⟩ := hget_edge i
    have := isWalk_getElem hwalk (i := i.val) (by omega); rwa [h1, h2] at this
  have hsum_eq : (∑ i : Fin c.length,
      resWeight k c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos))) = walkWeight k w := by
    rw [walkWeight_eq_sum_fin]
    exact Finset.sum_equiv (finCongr hclen) (fun _ ↦ by simp) fun i _ ↦ by
      have ⟨h1, h2⟩ := hget_edge i; simp only [finCongr_apply, Fin.val_cast, h1, h2]
  have hc3 : 3 ≤ c.length := by
    by_contra hlt3; rcases show c.length = 1 ∨ c.length = 2 by omega with h1 | h2
    · exact resEdge_irrefl f _ (by simpa [h1] using hedges ⟨0, by omega⟩)
    · have he0 := hedges ⟨0, by omega⟩; have he1 := hedges ⟨1, by omega⟩
      have hsc := Fintype.sum_equiv (finCongr h2) (fun i : Fin c.length ↦
          resWeight k c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos)))
        (fun i : Fin 2 ↦ resWeight k (c[i.val]'(by omega))
          (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (by omega)))) fun _ ↦ rfl
      rw [hsc, Fin.sum_univ_two] at hsum_eq
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, h2, Nat.mod_self,
        show 1 % 2 = 1 by decide] at he0 he1 hsum_eq
      have := resWeight_add_symm k f he0 he1; omega
  exact ⟨c, hc3, hnodup, hedges, by omega⟩

/-- Augmenting `f` along a negative simple cycle produces a valid chain flow of strictly lower
cost. -/
private lemma exists_lt_cost_of_neg_simpleCycle {k : ℕ} (f : ChainFlow P) {c : List (Node P)}
    (hc3 : 3 ≤ c.length) (hnodup : c.Nodup)
    (hedges : ∀ i : Fin c.length,
      resEdge f c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos)))
    (hneg : (∑ i : Fin c.length,
      resWeight k c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos))) < 0) :
    ∃ f' : ChainFlow P, f'.cost k < f.cost k := by
  classical
  let _ : Fintype (Node P) := instFintypeNode P; let L := c.length; have : NeZero L := ⟨by omega⟩
  have h1_val : (1 : Fin L).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hnext_val : ∀ i : Fin L, (i + 1 : Fin L).val = (i.val + 1) % L := fun _ ↦ by
    rw [Fin.val_add, h1_val]
  let e : Fin L → Node P × Node P := fun i ↦ (c[i.val], c[(i + 1 : Fin L).val])
  have hget_inj := List.nodup_iff_injective_getElem.mp hnodup
  have he_inj : Function.Injective e := fun _ _ h ↦ hget_inj (congrArg Prod.fst h)
  have hno_rev : ∀ i j : Fin L, e i ≠ ((e j).2, (e j).1) := fun i j h ↦ by
    have h1 : i = j + 1 := hget_inj (congrArg Prod.fst h)
    have h2 : i + 1 = j := hget_inj (congrArg Prod.snd h)
    have h0 : (1 + 1 : Fin L) = 0 := add_left_cancel (by rw [← add_assoc, ← h1, h2, add_zero])
    have hv : (1 + 1 : Fin L).val = 2 := by
      rw [Fin.val_add, h1_val]; exact Nat.mod_eq_of_lt (by omega)
    rw [h0, Fin.val_zero] at hv; omega
  let hasE (u v : Node P) := ∃ i : Fin L, e i = (u, v)
  let inc (u v : Node P) : ℤ := if hasE u v then 1 else 0
  have hnb : ∀ u v, ¬ (hasE u v ∧ hasE v u) := fun _ _ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦
    hno_rev i j (by rw [hi, hj])
  have hres_of_hasE : ∀ u v, hasE u v → resEdge f u v := fun u v ⟨i, hi⟩ ↦ by
    have h1 : c[i.val] = u := congrArg Prod.fst hi
    have h2 : c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos) = v := by
      convert congrArg Prod.snd hi using 2; exact (hnext_val i).symm
    have := hedges i; rwa [h1, h2] at this
  have hbal : ∀ w : Node P, (∑ u : Node P, inc u w) = ∑ u : Node P, inc w u := fun w ↦ by
    have hL : (∑ u : Node P, inc u w) = ∑ i : Fin L, if (e i).2 = w then (1 : ℤ) else 0 := by
      simpa [inc, hasE] using
        sum_pairIndicator_mul e he_inj (fun _ v ↦ if v = w then (1 : ℤ) else 0)
    have hR : (∑ u : Node P, inc w u) = ∑ i : Fin L, if (e i).1 = w then (1 : ℤ) else 0 := by
      rw [← sum_pairIndicator_mul e he_inj (fun u _ ↦ if u = w then (1 : ℤ) else 0),
        Finset.sum_eq_single w (fun _ _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hu])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [inc, hasE]
    rw [hL, hR]; exact Fintype.sum_equiv (Equiv.addRight (1 : Fin L)) _ _ fun _ ↦ rfl
  have hnext : ∀ i : Fin L, ∃ w, resEdge f (e i).2 w ∧ w ≠ (e i).1 := fun i ↦
    ⟨(e (i + 1)).2, by simpa [e, L, (hnext_val (i + 1)).symm] using hedges (i + 1),
      fun heq ↦ hno_rev i (i + 1) (Prod.ext heq.symm rfl)⟩
  have hprev : ∀ i : Fin L, ∃ u, resEdge f u (e i).1 ∧ u ≠ (e i).2 := fun i ↦
    ⟨(e (i - 1)).1, by
      have hv : ((i - 1).val + 1) % L = i.val := by rw [← hnext_val (i - 1), sub_add_cancel]
      simpa [e, L, hv] using hedges (i - 1),
      fun heq ↦ hno_rev (i - 1) i (Prod.ext heq (by simp [e, sub_add_cancel]))⟩
  have hinV_out : ∀ {i y}, (e i).2 = .inV y → f.mid y = true →
      (∃ x, (e i).1 = .outV x ∧ f.arc x y = true) ∨ ((e i).1 = .src ∧ f.srcIn y = true) →
      False := by
    intro i y hi2 hm hor; obtain ⟨w, hw, hne⟩ := hnext i; rw [hi2] at hw
    cases w with
    | src =>
      rcases hor with ⟨x, _, ha⟩ | ⟨h1, _⟩
      · simp [resEdge, ((bool_flow_eq (f.in_eq y)).2.1 x ha).2] at hw
      · exact hne h1.symm
    | snk | inV _ => simp [resEdge] at hw
    | outV z =>
      rcases hw with ⟨rfl, hm'⟩ | ha'
      · simp [hm] at hm'
      · rcases hor with ⟨x, h1, ha⟩ | ⟨_, hs⟩
        · exact hne (by rw [h1, (bool_flow_eq (f.in_eq y)).2.2.1 z x ha' ha])
        · exact absurd ha' (by simp [f.arc_eq_false_of_srcIn hs z])
  have hsrcIn_false : ∀ x, hasE .src (.inV x) → f.srcIn x = false := fun x ⟨i, hi⟩ ↦
    Bool.eq_false_iff.mpr fun hs ↦ hinV_out (congrArg Prod.snd hi)
      ((bool_flow_eq (f.in_eq x)).1 hs) (Or.inr ⟨congrArg Prod.fst hi, hs⟩)
  have houtSnk_false : ∀ x, hasE (.outV x) .snk → f.outSnk x = false := fun x ⟨i, hi⟩ ↦ by
    refine Bool.eq_false_iff.mpr fun ho ↦ ?_
    obtain ⟨u, hu, hne⟩ := hprev i; rw [hi] at hu hne
    cases u with
    | snk => exact absurd rfl hne | src | outV _ => simp [resEdge] at hu
    | inV z =>
      rcases hu with ⟨rfl, hm'⟩ | ha
      · exact absurd ((bool_flow_eq (f.out_eq x)).1 ho) (by simp [hm'])
      · exact absurd ha (by simp [f.arc_eq_false_of_outSnk ho z])
  have harc_false : ∀ x y, x < y → hasE (.outV x) (.inV y) → f.arc x y = false :=
    fun x y _ ⟨i, hi⟩ ↦ Bool.eq_false_iff.mpr fun ha ↦ hinV_out (congrArg Prod.snd hi)
      ((bool_flow_eq (f.in_eq y)).2.1 x ha).1 (Or.inl ⟨x, congrArg Prod.fst hi, ha⟩)
  let srcIn' x := flipBool (hasE .src (.inV x)) (hasE (.inV x) .src) (f.srcIn x)
  let outSnk' x := flipBool (hasE (.outV x) .snk) (hasE .snk (.outV x)) (f.outSnk x)
  let mid' x := flipBool (hasE (.inV x) (.outV x)) (hasE (.outV x) (.inV x)) (f.mid x)
  let arc' x y := if x < y then
    flipBool (hasE (.outV x) (.inV y)) (hasE (.inV y) (.outV x)) (f.arc x y) else false
  have hsrcIn_diff x : ((srcIn' x).toNat : ℤ) - ((f.srcIn x).toNat : ℤ) =
      inc .src (.inV x) - inc (.inV x) .src :=
    flipBool_diff (hnb _ _) (hsrcIn_false x) (hres_of_hasE _ _)
  have houtSnk_diff x : ((outSnk' x).toNat : ℤ) - ((f.outSnk x).toNat : ℤ) =
      inc (.outV x) .snk - inc .snk (.outV x) :=
    flipBool_diff (hnb _ _) (houtSnk_false x) (hres_of_hasE _ _)
  have hmid_diff x : ((mid' x).toNat : ℤ) - ((f.mid x).toNat : ℤ) =
      inc (.inV x) (.outV x) - inc (.outV x) (.inV x) :=
    flipBool_diff (hnb _ _) (fun h1 ↦ (hres_of_hasE _ _ h1).elim And.right fun ha ↦
      absurd (f.arc_lt x x ha) (lt_irrefl x))
        (fun h2 ↦ by simpa [resEdge] using hres_of_hasE _ _ h2)
  have harc_diff x y (hne : x ≠ y) : ((arc' x y).toNat : ℤ) - ((f.arc x y).toNat : ℤ) =
      inc (.outV x) (.inV y) - inc (.inV y) (.outV x) := by
    by_cases hlt : x < y
    · simpa only [arc', hlt, ↓reduceIte] using flipBool_diff (hnb _ _) (harc_false x y hlt)
        (fun h2 ↦ by simpa [resEdge, hne] using hres_of_hasE _ _ h2)
    · have h1 : ¬ hasE (.outV x) (.inV y) := fun h ↦ by
        have := hres_of_hasE _ _ h; simp [resEdge, hlt, hne] at this
      have h2 : ¬ hasE (.inV y) (.outV x) := fun h ↦
        hlt (f.arc_lt x y (by simpa [resEdge, hne] using hres_of_hasE _ _ h))
      simp [arc', inc, hlt, h1, h2, Bool.eq_false_iff.mpr fun ha ↦ hlt (f.arc_lt x y ha)]
  have harc_self x : arc' x x = false ∧ f.arc x x = false :=
    ⟨by simp [arc'], Bool.eq_false_iff.mpr fun ha ↦ lt_irrefl x (f.arc_lt x x ha)⟩
  have hinc0 u v (h : ¬ resEdge f u v) : inc u v = 0 :=
    ite_eq_right_iff.mpr fun hE ↦ absurd (hres_of_hasE u v hE) h
  have hin_eq' x : (mid' x).toNat = (srcIn' x).toNat + ∑ y : P, (arc' y x).toNat := by
    refine nat_eq_add_sum_of_int_diff (f.in_eq x) ?_
    have hsum := sum_eq_sum_sub_of_zero_at x
      (fun y ↦ ((arc' y x).toNat : ℤ) - ((f.arc y x).toNat : ℤ))
      (fun y ↦ inc (.outV y) (.inV x) - inc (.inV x) (.outV y))
      (by simp [(harc_self x).1, (harc_self x).2]) (fun y hy ↦ harc_diff y x hy)
    have hb := hbal (.inV x); rw [sum_node_eq, sum_node_eq] at hb
    simp only [hinc0 (.inV x) .snk (by simp [resEdge]), hinc0 .snk (.inV x) (by simp [resEdge]),
      fun y ↦ hinc0 (.inV x) (.inV y) (by simp [resEdge]),
      fun y ↦ hinc0 (.inV y) (.inV x) (by simp [resEdge]), Finset.sum_const_zero] at hb
    rw [hmid_diff, hsrcIn_diff, hsum, Finset.sum_sub_distrib]; linarith
  have hout_eq' x : (mid' x).toNat = (outSnk' x).toNat + ∑ y : P, (arc' x y).toNat := by
    refine nat_eq_add_sum_of_int_diff (f.out_eq x) ?_
    have hsum := sum_eq_sum_sub_of_zero_at x
      (fun y ↦ ((arc' x y).toNat : ℤ) - ((f.arc x y).toNat : ℤ))
      (fun y ↦ inc (.outV x) (.inV y) - inc (.inV y) (.outV x))
      (by simp [(harc_self x).1, (harc_self x).2]) (fun y hy ↦ harc_diff x y hy.symm)
    have hb := hbal (.outV x); rw [sum_node_eq, sum_node_eq] at hb
    simp only [hinc0 .src (.outV x) (by simp [resEdge]), hinc0 (.outV x) .src (by simp [resEdge]),
      fun y ↦ hinc0 (.outV y) (.outV x) (by simp [resEdge]),
      fun y ↦ hinc0 (.outV x) (.outV y) (by simp [resEdge]), Finset.sum_const_zero] at hb
    rw [hmid_diff, houtSnk_diff, hsum, Finset.sum_sub_distrib]; linarith
  let f' : ChainFlow P := ⟨srcIn', mid', outSnk', arc',
    fun x y h ↦ by by_contra hlt; simp [arc', hlt] at h, hin_eq', hout_eq'⟩
  refine ⟨f', ?_⟩
  have hcost_diff : f'.cost k - f.cost k = ∑ i : Fin L, resWeight k (e i).1 (e i).2 := by
    have h1 : f'.cost k - f.cost k =
        (2 * k + 1 : ℤ) * (∑ x : P, (inc .src (.inV x) - inc (.inV x) .src)) -
          2 * (∑ x : P, (inc (.inV x) (.outV x) - inc (.outV x) (.inV x))) := by
      simp only [ChainFlow.cost, f', ← Finset.sum_congr rfl fun x _ ↦ hsrcIn_diff x,
        ← Finset.sum_congr rfl fun x _ ↦ hmid_diff x, Finset.sum_sub_distrib]; ring
    have hdiag (g : P → P → ℤ) (c₀ : ℤ) :
        (∑ x : P, ∑ y : P, g x y * (if x = y then c₀ else 0)) = ∑ x : P, g x x * c₀ :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.sum_eq_single x (fun _ _ hy ↦ by simp [hy.symm])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    rw [h1, ← sum_pairIndicator_mul e he_inj (resWeight k), sum_node_eq]; simp_rw [sum_node_eq]
    simp only [resWeight, mul_zero, zero_add, add_zero, Finset.sum_const_zero,
      Finset.sum_add_distrib]
    dsimp only [inc, hasE]
    rw [hdiag (fun x y ↦ if ∃ i, e i = (.inV x, .outV y) then (1 : ℤ) else 0) (-2),
      hdiag (fun x y ↦ if ∃ i, e i = (.outV x, .inV y) then (1 : ℤ) else 0) 2]
    simp only [add_mul, mul_add, mul_sub, mul_neg, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  have hsum_e : (∑ i : Fin L, resWeight k (e i).1 (e i).2) =
      ∑ i : Fin c.length, resWeight k c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [e, hnext_val i]; rfl
  linarith

private noncomputable def bfStep (k : ℕ) (f : ChainFlow P) (d : Node P → ℤ) (v : Node P) : ℤ :=
  let _ : Fintype (Node P) := instFintypeNode P
  let _ := Classical.propDecidable
  Finset.univ.inf' ⟨.src, Finset.mem_univ _⟩
    (fun u : Node P ↦ if resEdge f u v then min (d v) (d u + resWeight k u v) else d v)

private noncomputable def bfDist (k : ℕ) (f : ChainFlow P) : ℕ → Node P → ℤ
  | 0 => fun _ ↦ 0
  | t + 1 => bfStep k f (bfDist k f t)

/-- Bellman–Ford potential on `Node P`: if the residual digraph has no negative closed walk,
there exists `π : Node P → ℤ` satisfying `π v ≤ π u + resWeight k u v` on all residual edges. -/
private lemma exists_potential_of_no_neg_closedWalk {k : ℕ} (f : ChainFlow P)
    (hno : ¬ ∃ w : List (Node P), 2 ≤ w.length ∧ IsWalk f w ∧
      w.head? = w.getLast? ∧ walkWeight k w < 0) :
    ∃ π : Node P → ℤ, ∀ u v : Node P, resEdge f u v → π v ≤ π u + resWeight k u v := by
  classical
  let _ : Fintype (Node P) := instFintypeNode P; have _ : Nonempty (Node P) := ⟨.src⟩
  have hinf : ∀ d u v, bfStep k f d v ≤
      if resEdge f u v then min (d v) (d u + resWeight k u v) else d v :=
    fun d u v ↦ Finset.inf'_le _ (Finset.mem_univ u)
  have hstep_edge : ∀ d u v, resEdge f u v → bfStep k f d v ≤ d u + resWeight k u v :=
    fun d u v huv ↦ by simpa [huv] using (hinf d u v).trans (by simp [huv])
  have hwalk_ge : ∀ t w, IsWalk f w → w.length ≤ t + 1 → ∀ hne : w ≠ [],
      bfDist k f t (w.getLast hne) ≤ walkWeight k w := by
    intro t; induction t with
    | zero => intro w _ hlen hne; match w, hlen, hne with
      | [_], _, _ => simp [bfDist, walkWeight] | _ :: _ :: _, hlen, _ => simp at hlen
    | succ t ih =>
      intro w hw hlen hne; match w, hw, hlen, hne with
      | [a], _, _, _ =>
        exact (by simpa [resEdge_irrefl] using hinf (bfDist k f t) a a : bfStep k f _ a ≤ _).trans
          (by simpa [walkWeight] using ih [a] (by simp [IsWalk]) (by simp) (by simp))
      | a :: b :: l', hw, hlen, hne =>
        let wI := (a :: b :: l').dropLast; have hneI : wI ≠ [] := by simp [wI]
        let v := (a :: b :: l').getLast hne
        have hweq : a :: b :: l' = wI ++ [v] := (List.dropLast_append_getLast hne).symm
        have hsub := (isWalk_append_singleton hneI v).mp (hweq ▸ hw)
        have hwt : walkWeight k (a :: b :: l') = walkWeight k wI +
            resWeight k (wI.getLast hneI) v := by
          conv_lhs => rw [hweq]; exact walkWeight_append_singleton k hneI v
        have := ih wI hsub.1 (by simp [wI] at hlen ⊢; omega) hneI
        have := hstep_edge (bfDist k f t) (wI.getLast hneI) v hsub.2
        change bfStep k f (bfDist k f t) v ≤ walkWeight k (a :: b :: l'); linarith
  have hex_walk : ∀ t v, ∃ w : List (Node P), ∃ hne : w ≠ [],
      IsWalk f w ∧ w.length ≤ t + 1 ∧ w.getLast hne = v ∧ walkWeight k w = bfDist k f t v := by
    intro t; induction t with
    | zero => intro v; exact ⟨[v], by simp, by simp [IsWalk], by simp, by simp,
        by simp [bfDist, walkWeight]⟩
    | succ t ih =>
      intro v
      obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Node P))
        (fun u : Node P ↦ if resEdge f u v then min (bfDist k f t v)
          (bfDist k f t u + resWeight k u v) else bfDist k f t v)
      have h' : bfDist k f (t + 1) v = if resEdge f u v then
          min (bfDist k f t v) (bfDist k f t u + resWeight k u v) else bfDist k f t v := by
        simpa [bfDist, bfStep] using hu
      have hdv : bfDist k f (t + 1) v = bfDist k f t v ∨
          (resEdge f u v ∧ bfDist k f (t + 1) v = bfDist k f t u + resWeight k u v) := by
        by_cases huv : resEdge f u v
        · simp only [huv, ↓reduceIte] at h'
          exact (min_cases (bfDist k f t v) (bfDist k f t u + resWeight k u v)).elim
            (fun h ↦ Or.inl (h'.trans h.1)) (fun h ↦ Or.inr ⟨huv, h'.trans h.1⟩)
        · exact Or.inl (by simpa [huv] using h')
      rcases hdv with hsame | ⟨huv, hstep⟩
      · obtain ⟨w, hne, hw, hlen, hlast, hwt⟩ := ih v
        exact ⟨w, hne, hw, by omega, hlast, by omega⟩
      · obtain ⟨w, hne, hw, hlen, hlast, hwt⟩ := ih u
        exact ⟨w ++ [v], by simp, (isWalk_append_singleton hne v).mpr ⟨hw, hlast ▸ huv⟩,
          by simp; omega, by simp, by rw [walkWeight_append_singleton k hne v, hlast, hwt]; omega⟩
  let N := Fintype.card (Node P)
  have hshorten : ∀ m w, w.length = m → IsWalk f w → ∀ hne : w ≠ [],
      ∃ w' : List (Node P), ∃ hne' : w' ≠ [], IsWalk f w' ∧ w'.length ≤ N ∧
        w'.getLast hne' = w.getLast hne ∧ walkWeight k w' ≤ walkWeight k w := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hmlen hw hne; by_cases hleN : w.length ≤ N
      · exact ⟨w, hne, hw, hleN, rfl, le_rfl⟩
      · have hnot_inj : ¬ Function.Injective (fun i : Fin w.length ↦ w[i.val]) := fun hinj ↦ by
          have := Fintype.card_le_of_injective _ hinj; simp only [Fintype.card_fin] at this; omega
        simp only [Function.Injective, not_forall] at hnot_inj
        rcases hnot_inj with ⟨i, j, hij, hneij⟩
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij.symm (Ne.symm hneij) (lt_of_le_of_ne (not_lt.mp hlt) (by omega))
        obtain ⟨p, q, r, hw_split, -⟩ := list_split_two_indices w hlt hij; let x := w[i.val]
        have hw1 := isWalk_append_cons.mp (hw_split ▸ hw)
        have hw2 := isWalk_append_cons (p := x :: q) (v := x) (q := r).mp hw1.2
        have hcyc : 0 ≤ walkWeight k (x :: (q ++ [x])) := by
          by_contra hlt0; exact hno ⟨x :: (q ++ [x]), by simp, hw2.1,
            by simpa using (getLast?_append_concat [] q x x).symm, not_le.mp hlt0⟩
        let wS := p ++ x :: r; have hneS : wS ≠ [] := by simp [wS]
        have hwt : walkWeight k w = walkWeight k (x :: (q ++ [x])) + walkWeight k wS := by
          conv_lhs => rw [hw_split]; exact walkWeight_split_cycle k p q r x
        have hlastS : wS.getLast hneS = w.getLast hne := Option.some.inj (by
          rw [← List.getLast?_eq_some_getLast hneS, ← List.getLast?_eq_some_getLast hne, hw_split]
          exact getLast?_split_cycle p q r x)
        obtain ⟨w', hne', hw', hlen', hlast', hwt'⟩ :=
          ih wS.length (by rw [← hmlen, hw_split]; simp [wS])
            wS rfl (isWalk_append_cons.mpr ⟨hw1.1, hw2.2⟩) hneS
        exact ⟨w', hne', hw', hlen', hlast'.trans hlastS, by linarith⟩
  refine ⟨bfDist k f N, fun u v huv ↦ ?_⟩
  have h1 : bfDist k f (N + 1) v ≤ bfDist k f N u + resWeight k u v :=
    hstep_edge (bfDist k f N) u v huv
  obtain ⟨w, hne, hw, -, hlast, hwt⟩ := hex_walk (N + 1) v
  obtain ⟨w', hne', hw', hlen', hlast', hwt'⟩ := hshorten w.length w rfl hw hne
  have hge := hwalk_ge N w' hw' (by omega) hne'; rw [hlast', hlast] at hge; linarith

private lemma card_gt_lt_of_lt [DecidableRel ((· < ·) : P → P → Prop)] {x y : P} (h : x < y) :
    (Finset.univ.filter (fun z : P ↦ y < z)).card <
      (Finset.univ.filter (fun z : P ↦ x < z)).card :=
  card_filter_lt_of_ssubset (fun _ hz ↦ h.trans hz) h (lt_irrefl y)

private lemma card_lt_lt_of_lt [DecidableRel ((· < ·) : P → P → Prop)] {x y : P} (h : x < y) :
    (Finset.univ.filter (fun z : P ↦ z < x)).card <
      (Finset.univ.filter (fun z : P ↦ z < y)).card :=
  card_filter_lt_of_ssubset (fun _ hz ↦ hz.trans h) h (lt_irrefl x)

private noncomputable def walkFrom (f : ChainFlow P) (x : P) : List P :=
  if h : ∃ y : P, f.arc x y = true then x :: walkFrom f (Classical.choose h) else [x]
termination_by
  let _ := Classical.decRel ((· < ·) : P → P → Prop)
  (Finset.univ.filter (fun z : P ↦ x < z)).card
decreasing_by
  let _ := Classical.decRel ((· < ·) : P → P → Prop)
  exact card_gt_lt_of_lt (f.arc_lt x _ (Classical.choose_spec h))

private noncomputable def rootOf (f : ChainFlow P) (x : P) : P :=
  if h : ∃ y : P, f.arc y x = true then rootOf f (Classical.choose h) else x
termination_by
  let _ := Classical.decRel ((· < ·) : P → P → Prop)
  (Finset.univ.filter (fun z : P ↦ z < x)).card
decreasing_by
  let _ := Classical.decRel ((· < ·) : P → P → Prop)
  exact card_lt_lt_of_lt (f.arc_lt _ x (Classical.choose_spec h))

private lemma walkFrom_eq_cons_of_arc (f : ChainFlow P) {x y : P} (h : f.arc x y = true) :
    walkFrom f x = x :: walkFrom f y := by
  rw [walkFrom]; have hex : ∃ z : P, f.arc x z = true := ⟨y, h⟩; simp only [hex, ↓reduceDIte]
  rw [(bool_flow_eq (f.out_eq x)).2.2.1 _ _ (Classical.choose_spec hex) h]

private lemma rootOf_eq_of_arc (f : ChainFlow P) {x y : P} (h : f.arc x y = true) :
    rootOf f y = rootOf f x := by
  rw [rootOf]; have hex : ∃ z : P, f.arc z y = true := ⟨x, h⟩; simp only [hex, ↓reduceDIte]
  rw [(bool_flow_eq (f.in_eq y)).2.2.1 _ _ (Classical.choose_spec hex) h]

private lemma rootOf_eq_self_of_srcIn (f : ChainFlow P) {r : P} (h : f.srcIn r = true) :
    rootOf f r = r := by
  rw [rootOf]; simp [show ¬ ∃ y : P, f.arc y r = true from
    fun ⟨y, hy⟩ ↦ by have := f.arc_eq_false_of_srcIn h y; simp [hy] at this]

private lemma walkFrom_subset_of_mem (f : ChainFlow P) {x y z : P}
    (hy : y ∈ walkFrom f x) (hz : z ∈ walkFrom f y) : z ∈ walkFrom f x := by
  classical
  induction n : (Finset.univ.filter (fun w : P ↦ x < w)).card using Nat.strong_induction_on
    generalizing x with
  | ind n ih =>
    by_cases hex : ∃ x', f.arc x x' = true
    · rcases hex with ⟨x', hx'⟩; rw [walkFrom_eq_cons_of_arc f hx'] at hy ⊢
      exact (List.mem_cons.mp hy).elim (fun h ↦ by rwa [h, walkFrom_eq_cons_of_arc f hx'] at hz)
        fun hy' ↦ List.mem_cons_of_mem x (ih _ (n ▸ card_gt_lt_of_lt (f.arc_lt x x' hx')) hy' rfl)
    · rw [walkFrom] at hy ⊢; simp only [hex, ↓reduceDIte] at hy ⊢
      rcases List.mem_singleton.mp hy with rfl; rw [walkFrom] at hz; simpa [hex] using hz

private lemma walkFrom_props [DecidableEq P] (f : ChainFlow P) {x : P} (hm : f.mid x = true) :
    IsChain (· ≤ ·) ((walkFrom f x).toFinset : Set P) ∧
    (∀ z ∈ walkFrom f x, f.mid z = true ∧ x ≤ z ∧ rootOf f z = rootOf f x) := by
  classical
  induction n : (Finset.univ.filter (fun w : P ↦ x < w)).card using Nat.strong_induction_on
    generalizing x with
  | ind n ih =>
    by_cases hex : ∃ y, f.arc x y = true
    · rcases hex with ⟨y, hxy⟩; have hlt := f.arc_lt x y hxy
      obtain ⟨hch, hall⟩ :=
        ih _ (n ▸ card_gt_lt_of_lt hlt) ((bool_flow_eq (f.in_eq y)).2.1 x hxy).1 rfl
      rw [walkFrom_eq_cons_of_arc f hxy]
      refine ⟨fun a ha b hb hab ↦ ?_, fun z hz ↦ (List.mem_cons.mp hz).elim
        (fun h ↦ h.symm ▸ ⟨hm, le_rfl, rfl⟩) fun hz' ↦ let ⟨hmz, hyz, hrz⟩ := hall z hz'
          ⟨hmz, hlt.le.trans hyz, hrz.trans (rootOf_eq_of_arc f hxy)⟩⟩
      simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
        List.mem_toFinset] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      exacts [absurd rfl hab, Or.inl (hlt.le.trans (hall b hb).2.1),
        Or.inr (hlt.le.trans (hall a ha).2.1), hch (by simpa using ha) (by simpa using hb) hab]
    · rw [walkFrom]; simp only [hex, ↓reduceDIte]
      exact ⟨by simp [Set.subsingleton_singleton.isChain],
        fun z hz ↦ by rcases List.mem_singleton.mp hz with rfl; exact ⟨hm, le_rfl, rfl⟩⟩

private lemma rootOf_srcIn_and_mem (f : ChainFlow P) {x : P} (hm : f.mid x = true) :
    f.srcIn (rootOf f x) = true ∧ x ∈ walkFrom f (rootOf f x) := by
  classical
  have hself : ∀ u, u ∈ walkFrom f u := fun u ↦ by rw [walkFrom]; split_ifs <;> simp
  induction n : (Finset.univ.filter (fun w : P ↦ w < x)).card using Nat.strong_induction_on
    generalizing x with
  | ind n ih =>
    by_cases hex : ∃ y, f.arc y x = true
    · rcases hex with ⟨y, hyx⟩
      obtain ⟨hsrc_y, hy_mem⟩ :=
        ih _ (n ▸ card_lt_lt_of_lt (f.arc_lt y x hyx)) ((bool_flow_eq (f.out_eq y)).2.1 x hyx).1 rfl
      rw [rootOf_eq_of_arc f hyx]
      exact ⟨hsrc_y, walkFrom_subset_of_mem f hy_mem (by
        rw [walkFrom_eq_cons_of_arc f hyx]; exact List.mem_cons_of_mem y (hself x))⟩
    · have hsrc : f.srcIn x = true := (bool_flow_eq (f.in_eq x)).2.2.2 hm hex
      rw [rootOf_eq_self_of_srcIn f hsrc]; exact ⟨hsrc, hself x⟩

private lemma walkFrom_covers_interval (f : ChainFlow P) {a b : P → ℤ}
    (hb_out : ∀ x, f.outSnk x = true → b x = 0)
    (hab_arc : ∀ x y, f.arc x y = true → a y = b x)
    {x : P} (hm : f.mid x = true) {j : ℤ} (hj0 : 0 < j) (hja : j ≤ a x) :
    ∃ z ∈ walkFrom f x, b z < j ∧ j ≤ a z := by
  classical
  induction n : (Finset.univ.filter (fun w : P ↦ x < w)).card using Nat.strong_induction_on
    generalizing x with
  | ind n ih =>
    by_cases hex : ∃ y, f.arc x y = true
    · rcases hex with ⟨y, hxy⟩; rw [walkFrom_eq_cons_of_arc f hxy]
      by_cases hbx : b x < j
      · exact ⟨x, List.mem_cons_self, hbx, hja⟩
      · obtain ⟨z, hz, hbz, haz⟩ :=
          ih _ (n ▸ card_gt_lt_of_lt (f.arc_lt x y hxy)) ((bool_flow_eq (f.in_eq y)).2.1 x hxy).1
            (by rw [hab_arc x y hxy]; exact not_lt.mp hbx) rfl
        exact ⟨z, List.mem_cons_of_mem x hz, hbz, haz⟩
    · rw [walkFrom]; simp only [hex, ↓reduceDIte]
      exact ⟨x, List.mem_singleton_self x,
        by rw [hb_out x ((bool_flow_eq (f.out_eq x)).2.2.2 hm hex)]; exact hj0, hja⟩

private lemma chainPartition_of_chainFlow [DecidableEq P] (f : ChainFlow P) :
    let srcRoots := Finset.univ.filter (fun r : P ↦ f.srcIn r = true)
    let unused := Finset.univ.filter (fun x : P ↦ f.mid x = false)
    let chainSet : P → Finset P := fun r ↦ (walkFrom f r).toFinset
    let 𝒞 := srcRoots.image chainSet ∪ unused.image (fun x ↦ {x})
    Order.IsChainPartition P 𝒞 ∧
    (∀ r ∈ srcRoots, ∀ z ∈ chainSet r, f.mid z = true ∧ rootOf f z = r) := by
  intro srcRoots unused chainSet 𝒞
  have hchainSet : ∀ r ∈ srcRoots, IsChain (· ≤ ·) (chainSet r : Set P) ∧
      ∀ z ∈ chainSet r, f.mid z = true ∧ rootOf f z = r := fun r hr ↦ by
    have hsr : f.srcIn r = true := (Finset.mem_filter.mp hr).2
    obtain ⟨hch, hall⟩ := walkFrom_props f ((bool_flow_eq (f.in_eq r)).1 hsr)
    exact ⟨hch, fun z hz ↦ let ⟨hmz, _, hrz⟩ := hall z (List.mem_toFinset.mp hz)
      ⟨hmz, hrz.trans (rootOf_eq_self_of_srcIn f hsr)⟩⟩
  have hmix : ∀ {r y x}, r ∈ srcRoots → y ∈ unused → x ∈ chainSet r → x ∈ ({y} : Finset P) →
      False := fun {r _ _} hr hy hx₁ hx₂ ↦ by
    have hm := ((hchainSet r hr).2 _ hx₁).1
    rw [Finset.mem_singleton.mp hx₂, (Finset.mem_filter.mp hy).2] at hm; simp at hm
  refine ⟨⟨fun C hC ↦ (Finset.mem_union.mp hC).elim
      (fun h ↦ let ⟨r, hr, hEq⟩ := Finset.mem_image.mp h
        hEq ▸ ⟨⟨r, List.mem_toFinset.mpr (by rw [walkFrom]; split_ifs <;> simp)⟩,
          (hchainSet r hr).1⟩)
      (fun h ↦ let ⟨x, _, hEq⟩ := Finset.mem_image.mp h
        hEq ▸ ⟨Finset.singleton_nonempty x, by simp [Set.subsingleton_singleton.isChain]⟩),
    fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun x ↦ ?_⟩, fun r hr ↦ (hchainSet r hr).2⟩
  · rw [Function.onFun, id, id, Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_union.mp hC₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hC₂ with h₂ | h₂
    · rcases Finset.mem_image.mp h₁ with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨r₂, hr₂, rfl⟩
      exact hne (by rw [← ((hchainSet r₁ hr₁).2 x hx₁).2, ((hchainSet r₂ hr₂).2 x hx₂).2])
    · rcases Finset.mem_image.mp h₁ with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨y, hy, rfl⟩; exact hmix hr₁ hy hx₁ hx₂
    · rcases Finset.mem_image.mp h₁ with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨r₂, hr₂, rfl⟩; exact hmix hr₂ hy hx₂ hx₁
    · rcases Finset.mem_image.mp h₁ with ⟨_, -, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, -, rfl⟩
      exact hne (by rw [← Finset.mem_singleton.mp hx₁, Finset.mem_singleton.mp hx₂])
  · cases hm : f.mid x with
    | false => exact ⟨{x}, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩, rfl⟩), Finset.mem_singleton_self x⟩
    | true =>
      obtain ⟨hsrc, hmem⟩ := rootOf_srcIn_and_mem f hm
      exact ⟨chainSet (rootOf f x), Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨rootOf f x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩, rfl⟩),
        List.mem_toFinset.mpr hmem⟩

end FixedPoset

/-- Core Frank (1980) theorem on a finite poset: for every `k ≥ 1`, there exists a chain
partition simultaneously `k`-saturated and `(k + 1)`-saturated. -/
private theorem exists_simultaneous_kSaturated_aux (P : Type*) [PartialOrder P] [Finite P]
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ 𝒞 : Finset (Finset P), IsKSaturated P 𝒞 k ∧ IsKSaturated P 𝒞 (k + 1) := by
  classical
  have : Fintype P := Fintype.ofFinite P; have : Finite (ChainFlow P) := chainFlow_finite P
  have : Fintype (ChainFlow P) := Fintype.ofFinite (ChainFlow P)
  obtain ⟨f, -, hf_min⟩ := Finset.exists_min_image Finset.univ (fun g : ChainFlow P ↦ g.cost k)
    ⟨ChainFlow.zero P, Finset.mem_univ _⟩
  obtain ⟨π₀, hπ₀⟩ := exists_potential_of_no_neg_closedWalk f fun hex ↦ by
    obtain ⟨c, hc3, hnodup, hedges, hneg⟩ := exists_neg_simpleCycle_of_neg_closedWalk hex
    obtain ⟨f', hlt⟩ := exists_lt_cost_of_neg_simpleCycle f hc3 hnodup hedges hneg
    linarith [hf_min f' (Finset.mem_univ f')]
  let π : Node P → ℤ := fun u ↦ π₀ u - π₀ .src
  have hπ : ∀ u v, resEdge f u v → π v ≤ π u + resWeight k u v := fun u v huv ↦ by
    have := hπ₀ u v huv; dsimp only [π]; linarith
  have hπ_src : π .src = 0 := sub_self _
  have hπ_snk : π .snk = 0 := by
    have h1 := hπ .src .snk trivial; have h2 := hπ .snk .src trivial
    simp only [resWeight, hπ_src] at h1 h2; linarith
  let a x := π (.inV x); let b x := π (.outV x)
  have ha_le : ∀ x, a x ≤ 2 * k + 1 := fun x ↦ by
    simpa [a, resWeight, hπ_src] using hπ .src (.inV x) trivial
  have ha_eq : ∀ x, f.srcIn x = true → a x = 2 * k + 1 := fun x hx ↦ by
    have := ha_le x; have := hπ (.inV x) .src hx; simp only [resWeight, hπ_src] at this; linarith
  have hb_nonneg : ∀ x, 0 ≤ b x := fun x ↦ by
    have := hπ (.outV x) .snk trivial; simp only [resWeight, hπ_snk] at this; linarith
  have hb_eq : ∀ x, f.outSnk x = true → b x = 0 := fun x hx ↦ by
    have := hb_nonneg x; have := hπ .snk (.outV x) hx
    simp only [resWeight, hπ_snk] at this; linarith
  have hab_lt : ∀ x y, x < y → a y ≤ b x := fun x y hlt ↦ by
    simpa [a, b, resWeight, ne_of_lt hlt] using hπ (.outV x) (.inV y) (Or.inl hlt)
  have hab_eq : ∀ x y, f.arc x y = true → a y = b x := fun x y hxy ↦
    le_antisymm (hab_lt x y (f.arc_lt x y hxy)) (by
      simpa [a, b, resWeight, ne_of_gt (f.arc_lt x y hxy)] using hπ (.inV y) (.outV x) (Or.inr hxy))
  have hgap_unused : ∀ x, f.mid x = false → b x + 2 ≤ a x := fun x hx ↦ by
    have := hπ (.inV x) (.outV x) (Or.inl ⟨rfl, hx⟩); simp only [resWeight, ↓reduceIte] at this
    linarith
  have hgap_used : ∀ x, f.mid x = true → a x ≤ b x + 2 := fun x hx ↦ by
    simpa [a, b, resWeight] using hπ (.outV x) (.inV x) (Or.inr ⟨rfl, hx⟩)
  let A (j : ℤ) := Finset.univ.filter (fun x : P ↦ b x < j ∧ j ≤ a x)
  have hA_anti : ∀ j, IsAntichain (· ≤ ·) (A j : Set P) := fun j x hx y hy hne hle ↦ by
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    linarith [hab_lt x y (lt_of_le_of_ne hle hne)]
  let srcRoots := Finset.univ.filter (fun r : P ↦ f.srcIn r = true)
  let unused := Finset.univ.filter (fun x : P ↦ f.mid x = false)
  let chainSet r := (walkFrom f r).toFinset
  let 𝒞 := srcRoots.image chainSet ∪ unused.image (fun x ↦ {x})
  obtain ⟨h𝒞, hchainSet_props⟩ := chainPartition_of_chainFlow f
  have hsat_levels : ∀ {m : ℕ} (val : Fin m → ℤ),
      (∀ i, 0 < val i ∧ val i ≤ 2 * k + 1) → (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → 2 ≤ |val i₁ - val i₂|) →
      (∀ x, f.mid x = false → ∃ i, b x < val i ∧ val i ≤ a x) → IsKSaturated P 𝒞 m := by
    intro m val hbd hsep hun
    let S := Finset.univ.biUnion (fun i : Fin m ↦ A (val i))
    have hS : IsKAntichainUnion m S := ⟨fun i ↦ A (val i), fun _ ↦ hA_anti _, fun _ ↦ by simp [S]⟩
    have hmeet : ∀ r ∈ srcRoots, m ≤ (S ∩ chainSet r).card := fun r hr ↦ by
      have hsr : f.srcIn r = true := (Finset.mem_filter.mp hr).2
      have har : a r = 2 * k + 1 := ha_eq r hsr
      choose g hg using fun i : Fin m ↦ (by
        obtain ⟨z, hz, hbz, haz⟩ := walkFrom_covers_interval f hb_eq hab_eq
          ((bool_flow_eq (f.in_eq r)).1 hsr) (hbd i).1 (by linarith [(hbd i).2])
        exact ⟨⟨z, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          by simp [A, hbz, haz]⟩, List.mem_toFinset.mpr hz⟩⟩, hbz, haz⟩ :
          ∃ z : ↥(S ∩ chainSet r), b z.1 < val i ∧ val i ≤ a z.1)
      have hle := Fintype.card_le_of_injective g fun i₁ i₂ heq ↦ by
        by_contra hne
        have hgap := hgap_used (g i₁).1
          (hchainSet_props r hr (g i₁).1 (Finset.mem_inter.mp (g i₁).2).2).1
        have h1 := hg i₁; have h2 := heq ▸ hg i₂; have hs := hsep i₁ i₂ hne
        rcases abs_cases (val i₁ - val i₂) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rwa [Fintype.card_fin, Fintype.card_coe] at hle
    refine ⟨h𝒞, le_antisymm ?_ (maxKAntichainUnionSize_le_chainPartitionKNorm h𝒞)⟩
    calc chainPartitionKNorm 𝒞 m = ∑ C ∈ 𝒞, min C.card m := rfl
      _ ≤ ∑ C ∈ 𝒞, (S ∩ C).card := Finset.sum_le_sum fun C hC ↦ (Finset.mem_union.mp hC).elim
          (fun h ↦ let ⟨r, hr, hEq⟩ := Finset.mem_image.mp h
            hEq ▸ (min_le_right _ _).trans (hmeet r hr))
          (fun h ↦ let ⟨x, hx, hEq⟩ := Finset.mem_image.mp h
            let ⟨i, hbi, hai⟩ := hun x (Finset.mem_filter.mp hx).2
            hEq ▸ by
              rw [Finset.inter_singleton_of_mem (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, by simp [A, hbi, hai]⟩), Finset.card_singleton]
              exact min_le_left 1 m)
      _ = S.card := (card_eq_sum_inter_of_isChainPartition h𝒞 S).symm
      _ ≤ MaxKAntichainUnionSize P m := card_le_maxKAntichainUnionSize hS
  have hsep2 : ∀ {m : ℕ} (c₀ : ℤ) (i₁ i₂ : Fin m), i₁ ≠ i₂ →
      2 ≤ |(2 * (i₁.val : ℤ) + c₀) - (2 * (i₂.val : ℤ) + c₀)| := fun c₀ i₁ i₂ hne ↦ by
    have : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
    rcases abs_cases ((2 * (i₁.val : ℤ) + c₀) - (2 * (i₂.val : ℤ) + c₀)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      omega
  refine ⟨𝒞,
    hsat_levels (fun i : Fin k ↦ 2 * (i.val : ℤ) + 2) (fun i ↦ by omega) (hsep2 2) fun x hx ↦ by
      have := hb_nonneg x; have := ha_le x; have := hgap_unused x hx
      rcases Int.even_or_odd (b x + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨⟨(m - 1).toNat, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> omega
      · refine ⟨⟨m.toNat, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> omega,
    hsat_levels (fun i : Fin (k + 1) ↦ 2 * (i.val : ℤ) + 1) (fun i ↦ by omega) (hsep2 1)
      fun x hx ↦ by
        have := hb_nonneg x; have := ha_le x; have := hgap_unused x hx
        rcases Int.even_or_odd (b x + 1) with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
          (refine ⟨⟨m.toNat, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> omega)⟩

end MinCostFlow

/-! ### Greene–Kleitman `k`-Saturation Duality Theorem and Dilworth Corollary -/

/-- **Greene–Kleitman `k`-Saturation Duality Theorem**: For every finite poset `P` and `k : ℕ`:
1. `MaxKAntichainUnionSize P k` equals the minimum of `chainPartitionKNorm 𝒞 k` over all chain
   partitions `𝒞` of `P`.
2. Whenever `1 ≤ k`, there exists a single chain partition `𝒞` of `P` that is simultaneously
   `k`-saturated and `(k + 1)`-saturated. -/
theorem greeneKleitman_kSaturated_chainPartition (P : Type*) [PartialOrder P] [Finite P]
    (k : ℕ) :
    MaxKAntichainUnionSize P k =
      sInf {n : ℕ | ∃ 𝒞 : Finset (Finset P),
        Order.IsChainPartition P 𝒞 ∧ chainPartitionKNorm 𝒞 k = n} ∧
    (1 ≤ k → ∃ 𝒞 : Finset (Finset P),
      IsKSaturated P 𝒞 k ∧ IsKSaturated P 𝒞 (k + 1)) := by
  have : Fintype P := Fintype.ofFinite P
  refine ⟨?_, fun hk ↦ exists_simultaneous_kSaturated_aux P hk⟩
  obtain ⟨𝒞₀, h𝒞₀, hnorm₀⟩ : ∃ 𝒞 : Finset (Finset P),
      Order.IsChainPartition P 𝒞 ∧ chainPartitionKNorm 𝒞 k = MaxKAntichainUnionSize P k :=
    (Nat.eq_zero_or_pos k).elim
      (fun h ↦ let ⟨𝒞, _, h𝒞⟩ := Order.hasChainPartition_card (P := P); ⟨𝒞, h𝒞, by simp [h]⟩)
      (fun hk ↦ let ⟨𝒞, hsat, _⟩ := exists_simultaneous_kSaturated_aux P hk; ⟨𝒞, hsat.1, hsat.2⟩)
  exact le_antisymm (le_csInf ⟨_, 𝒞₀, h𝒞₀, hnorm₀⟩ fun _ ⟨_, h𝒞, h⟩ ↦
      h ▸ maxKAntichainUnionSize_le_chainPartitionKNorm h𝒞)
    (Nat.sInf_le ⟨𝒞₀, h𝒞₀, hnorm₀⟩)

/-- **Greene–Kleitman Duality**: `MaxKAntichainUnionSize P k` equals the infimum of
`chainPartitionKNorm 𝒞 k` over all chain partitions `𝒞` of `P`. -/
theorem greeneKleitman_duality (P : Type*) [PartialOrder P] [Finite P] (k : ℕ) :
    MaxKAntichainUnionSize P k =
      sInf {n : ℕ | ∃ 𝒞 : Finset (Finset P),
        Order.IsChainPartition P 𝒞 ∧ chainPartitionKNorm 𝒞 k = n} :=
  (greeneKleitman_kSaturated_chainPartition P k).1

/-- **Dilworth's Theorem as the `k = 1` Case of Greene–Kleitman Duality**: There exists a chain
partition `𝒞` of `P` whose size equals `MaxKAntichainUnionSize P 1 = Order.antichainWidth P =
Order.minChainCover P`. -/
theorem greeneKleitman_dilworth_corollary (P : Type*) [PartialOrder P] [Fintype P] :
    ∃ 𝒞 : Finset (Finset P),
      Order.IsChainPartition P 𝒞 ∧
      𝒞.card = MaxKAntichainUnionSize P 1 ∧
      MaxKAntichainUnionSize P 1 = Order.antichainWidth P ∧
      MaxKAntichainUnionSize P 1 = Order.minChainCover P := by
  obtain ⟨𝒞, hsat, -⟩ := (greeneKleitman_kSaturated_chainPartition P 1).2 le_rfl
  have hwid := maxKAntichainUnionSize_one_eq_antichainWidth P
  exact ⟨𝒞, hsat.1, by rw [← chainPartitionKNorm_one_of_isChainPartition hsat.1, hsat.2],
    hwid, hwid.trans (Order.minChainCover_eq_antichainWidth P).symm⟩

/-! ### Bollobás Set-Pairs Inequality, LYM, Sperner, and Lovász Skew Set-Pairs -/

/-- **Bollobás's Set-Pairs Inequality**: If `(A i, B i)` is a finite family of cross-disjoint set
pairs (`Disjoint (A i) (B i)` and `¬ Disjoint (A i) (B j)` for `i ≠ j`), then
`∑ i, ((A i).card + (B i).card).choose (A i).card⁻¹ ≤ 1`. -/
theorem bollobas_setPairs_inequality {α ι 𝕜 : Type*} [Fintype ι] [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {A B : ι → Finset α}
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ ⦃i j : ι⦄, i ≠ j → ¬ Disjoint (A i) (B j)) :
    ∑ i : ι, ((((A i).card + (B i).card).choose (A i).card : 𝕜)⁻¹) ≤ 1 :=
  PaperLib.Finset.sum_inv_choose_add_le_one_of_isCrossDisjointPairs ⟨hdisj, hcross⟩

/-- **LYM Inequality**: For any antichain `𝒜` of subsets of a finite ground set `X`,
`∑ A ∈ 𝒜, ((Fintype.card X).choose A.card)⁻¹ ≤ 1`. -/
theorem lym_inequality {X 𝕜 : Type*} [Fintype X] [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {𝒜 : Finset (Finset X)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset X))) :
    ∑ A ∈ 𝒜, (((Fintype.card X).choose A.card : 𝕜)⁻¹) ≤ 1 :=
  PaperLib.Finset.sum_inv_choose_le_one_of_isAntichain h𝒜

/-- **Sperner's Theorem**: Any antichain of subsets of a finite set `X` has cardinality at most
the middle binomial coefficient `(Fintype.card X).choose (Fintype.card X / 2)`. -/
theorem sperner_theorem {X : Type*} [Fintype X] {𝒜 : Finset (Finset X)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset X))) :
    𝒜.card ≤ (Fintype.card X).choose (Fintype.card X / 2) := by
  let n := Fintype.card X; let c := n.choose (n / 2)
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hsum : (𝒜.card : ℚ) * (c : ℚ)⁻¹ ≤ 1 :=
    calc (𝒜.card : ℚ) * (c : ℚ)⁻¹ = ∑ _ ∈ 𝒜, ((c : ℚ)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ 𝒜, ((n.choose A.card : ℚ)⁻¹) := Finset.sum_le_sum fun A _ ↦
        (inv_le_inv₀ hc_pos (by exact_mod_cast Nat.choose_pos (Finset.card_le_univ A))).mpr
          (by exact_mod_cast Nat.choose_le_middle A.card n)
      _ ≤ 1 := lym_inequality h𝒜
  exact_mod_cast (show (𝒜.card : ℚ) ≤ (c : ℚ) by
    have : (𝒜.card : ℚ) = (𝒜.card : ℚ) * (c : ℚ)⁻¹ * (c : ℚ) := by field_simp [ne_of_gt hc_pos]
    nlinarith)

/-- **Lovász's Skew Set-Pair Theorem**: If `(A i, B i)` (`i : Fin m`) satisfies
`Disjoint (A i) (B i)` and `¬ Disjoint (A i) (B j)` for all `i < j`, with `(A i).card ≤ a` and
`(B i).card ≤ b`, then `m ≤ (a + b).choose a`. -/
theorem bollobas_twoFamilies_skewSetPair_bound {α : Type*} {m a b : ℕ}
    {A B : Fin m → Finset α}
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hskew : ∀ ⦃i j : Fin m⦄, i < j → ¬ Disjoint (A i) (B j))
    (hA : ∀ i, (A i).card ≤ a) (hB : ∀ i, (B i).card ≤ b) :
    m ≤ (a + b).choose a :=
  Finset.card_le_choose_add_of_isOrderedSkewBollobas
    (Finset.isOrderedSkewBollobas_iff.mpr ⟨hdisj, hskew⟩) hA hB

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- On the `2 × 3` product poset `Fin 2 × Fin 3`, the maximum `k`-antichain union sizes are
`2`, `4`, `5` for `k = 1, 2, 3`, and the two vertical chains form a chain partition
simultaneously `1`- and `2`-saturated. -/
theorem exists_simultaneous_1_2_saturated_fin2_prod_fin3 :
    Nontrivial (Fin 2 × Fin 3) ∧
    MaxKAntichainUnionSize (Fin 2 × Fin 3) 1 = 2 ∧
    MaxKAntichainUnionSize (Fin 2 × Fin 3) 2 = 4 ∧
    MaxKAntichainUnionSize (Fin 2 × Fin 3) 3 = 5 ∧
    ∃ 𝒞 : Finset (Finset (Fin 2 × Fin 3)),
      IsKSaturated (Fin 2 × Fin 3) 𝒞 1 ∧ IsKSaturated (Fin 2 × Fin 3) 𝒞 2 := by
  let C₀ : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (0, 2)}
  let C₁ : Finset (Fin 2 × Fin 3) := {(1, 0), (1, 1), (1, 2)}
  let 𝒞 : Finset (Finset (Fin 2 × Fin 3)) := {C₀, C₁}
  have h𝒞 : Order.IsChainPartition (Fin 2 × Fin 3) 𝒞 :=
    ⟨fun C hC ↦ (Finset.mem_insert.mp hC).elim
        (fun h ↦ h ▸ ⟨by decide, fun _ ha _ hb hab ↦
          (by decide : ∀ x ∈ C₀, ∀ y ∈ C₀, x ≠ y → x ≤ y ∨ y ≤ x) _ ha _ hb hab⟩)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ ⟨by decide, fun _ ha _ hb hab ↦
          (by decide : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → x ≤ y ∨ y ≤ x) _ ha _ hb hab⟩),
      fun _ hA _ hB hne ↦ by
        simp only [𝒞, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
          first | exact absurd rfl hne | decide,
      fun x ↦ ((by decide : ∀ y : Fin 2 × Fin 3, y ∈ C₀ ∨ y ∈ C₁) x).elim
        (fun hx ↦ ⟨C₀, by simp [𝒞], hx⟩) (fun hx ↦ ⟨C₁, by simp [𝒞], hx⟩)⟩
  have hnorm1 : chainPartitionKNorm 𝒞 1 = 2 := by rw [chainPartitionKNorm_def]; decide
  have hnorm2 : chainPartitionKNorm 𝒞 2 = 4 := by rw [chainPartitionKNorm_def]; decide
  let A₁ : Finset (Fin 2 × Fin 3) := {(0, 1), (1, 0)}
  let A₂ : Finset (Fin 2 × Fin 3) := {(0, 2), (1, 1)}
  let A₃ : Finset (Fin 2 × Fin 3) := {(0, 0)}
  let D : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 2)}
  have hA₁ : IsAntichain (· ≤ ·) (A₁ : Set _) :=
    fun _ ha _ hb hab ↦ (by decide : ∀ x ∈ A₁, ∀ y ∈ A₁, x ≠ y → ¬ x ≤ y) _ ha _ hb hab
  have hA₂ : IsAntichain (· ≤ ·) (A₂ : Set _) :=
    fun _ ha _ hb hab ↦ (by decide : ∀ x ∈ A₂, ∀ y ∈ A₂, x ≠ y → ¬ x ≤ y) _ ha _ hb hab
  have hA₃ : IsAntichain (· ≤ ·) (A₃ : Set (Fin 2 × Fin 3)) := by
    simp [A₃, Set.subsingleton_singleton.isAntichain]
  have hd1 : MaxKAntichainUnionSize (Fin 2 × Fin 3) 1 = 2 :=
    le_antisymm ((maxKAntichainUnionSize_le_chainPartitionKNorm h𝒞).trans hnorm1.le)
      (by simpa [show A₁.card = 2 by decide] using
        card_le_maxKAntichainUnionSize (isKAntichainUnion_one_iff.mpr hA₁))
  have hd2 : MaxKAntichainUnionSize (Fin 2 × Fin 3) 2 = 4 := by
    refine le_antisymm ((maxKAntichainUnionSize_le_chainPartitionKNorm h𝒞).trans hnorm2.le) ?_
    have h2 : IsKAntichainUnion 2 (A₁ ∪ A₂) :=
      ⟨fun i ↦ if i.val = 0 then A₁ else A₂, fun i ↦ by fin_cases i <;> simp [hA₁, hA₂],
        fun _ ↦ by simp⟩
    simpa [show (A₁ ∪ A₂).card = 4 by decide] using card_le_maxKAntichainUnionSize h2
  have hd3 : MaxKAntichainUnionSize (Fin 2 × Fin 3) 3 = 5 := by
    have h3 : IsKAntichainUnion 3 (A₁ ∪ A₂ ∪ A₃) :=
      ⟨fun i ↦ if i.val = 0 then A₁ else if i.val = 1 then A₂ else A₃,
        fun i ↦ by fin_cases i <;> simp [hA₁, hA₂, hA₃], fun _ ↦ by
        simp only [Finset.mem_union, Fin.exists_fin_succ, Fin.exists_fin_zero, Fin.val_zero,
          Fin.val_succ, ↓reduceIte, Nat.succ_ne_zero, Nat.reduceEqDiff, or_false]; tauto⟩
    refine le_antisymm (by
      obtain ⟨S, hS, hcard⟩ := exists_isKAntichainUnion_card_eq (Fin 2 × Fin 3) 3; by_contra hlt
      have h6 : S.card = Fintype.card (Fin 2 × Fin 3) := by
        have := Finset.card_le_univ S; simp only [Fintype.card_prod, Fintype.card_fin] at this ⊢
        omega
      have hD4 := isKAntichainUnion_iff_isKFamily.mp hS D
        ((Finset.eq_univ_of_card S h6) ▸ Finset.subset_univ D) (fun _ ha _ hb hab ↦
          (by decide : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x ≤ y ∨ y ≤ x) _ ha _ hb hab)
      have : D.card = 4 := by decide
      omega)
      (by rw [← show (A₁ ∪ A₂ ∪ A₃).card = 5 by decide]; exact card_le_maxKAntichainUnionSize h3)
  exact ⟨⟨⟨(0, 0), (1, 0), by decide⟩⟩, hd1, hd2, hd3, 𝒞, ⟨h𝒞, by omega⟩, ⟨h𝒞, by omega⟩⟩

/-- Sharpness witness for Bollobás's and Lovász's theorems: on `Fin 4`, there exist `6 = C(4, 2)`
cross-disjoint (hence ordered skew) pairs `(A i, B i)` with `(A i).card = 2` and
`(B i).card = 2`. -/
theorem exists_sharp_bollobas_lovasz_fin_four :
    Nontrivial (Fin 4) ∧ ∃ A B : Fin 6 → Finset (Fin 4),
      (∀ i, Disjoint (A i) (B i)) ∧ (∀ ⦃i j : Fin 6⦄, i ≠ j → ¬ Disjoint (A i) (B j)) ∧
      (∀ i, (A i).card = 2 ∧ (B i).card = 2) ∧ 6 = (2 + 2).choose 2 := by
  obtain ⟨hnt, A, B, hcross, -, hcard, h6⟩ :=
    Finset.exists_isOrderedSkewBollobas_card_eq_choose_fin_four
  exact ⟨hnt, A, B, hcross.1, hcross.2, hcard, h6⟩

/-- Sharpness separation between symmetric and skew set-pairs: there exists an ordered skew
set-pair family on `Fin 2` whose Bollobás weighted sum strictly exceeds `1`. -/
theorem exists_skew_setPairs_sum_inv_choose_gt_one :
    Nontrivial (Fin 2) ∧ ∃ A B : Fin 3 → Finset (Fin 2),
      (∀ i, Disjoint (A i) (B i)) ∧ (∀ ⦃i j : Fin 3⦄, i < j → ¬ Disjoint (A i) (B j)) ∧
      (1 : ℚ) < ∑ i : Fin 3, ((((A i).card + (B i).card).choose (A i).card : ℚ)⁻¹) := by
  obtain ⟨hnt, A, B, hskew, hgt⟩ := Finset.exists_isOrderedSkewBollobas_sum_inv_choose_gt_one
  exact ⟨hnt, A, B, (Finset.isOrderedSkewBollobas_iff.mp hskew).1,
    (Finset.isOrderedSkewBollobas_iff.mp hskew).2, hgt⟩

end Order.GreeneBollobasFishburn

end
