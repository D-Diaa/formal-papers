module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Multiset Subset Sums and Sequence Subset-Sum Density

This module develops combinatorial and measure-theoretic API for finite subset sums of
multisets (finite or infinite) and for the normalized distinct subset-sum density of sequences
in commutative additive monoids.

1. **Multiset subset sums**: Given a multiplicity function `m : α → ℕ` on an `AddCommMonoid α`,
   `Combinatorics.multisetSubsetSums m` is the set `Σ(m)` of all finite sums `∑ a ∈ s, c a • a`
   with `0 ≤ c a ≤ m a`. This set depends only on `m`, agrees with `{T.sum | T ≤ S}` when
   `m a = S.count a` for a finite `S : Multiset α`, satisfies truncation at `k` for `m : ℕ → ℕ`,
   and defines a measurable event `{m : ℕ → ℕ | k ∈ multisetSubsetSums m}` for the product
   σ-algebra on `ℕ → ℕ`.
2. **Sequence prefix subset sums and density**: Given `x : ℕ → α` and `ℓ : ℕ`,
   `Combinatorics.seqSubsetSums x ℓ` is the finset of all subset sums of `{x 1, ..., x ℓ}`,
   and `Combinatorics.seqSubsetSumDensity x ℓ := 2 ^ (-(ℓ : ℤ)) * #(seqSubsetSums x ℓ)` is the
   normalized distinct subset-sum density. We prove its recurrence, Boolean-cube description,
   bounds in `(0, 1]`, antitonicity in `ℓ`, exact evaluation `= 1` on `i ↦ 2 ^ i`, and
   measurability on `ℕ → ℕ`.

## Main declarations

* `Combinatorics.multisetSubsetSums`: set of finite subset sums of a multiplicity function `m`.
* `Combinatorics.mem_multisetSubsetSums_count_iff`: agreement with finite `Multiset` sub-multisets.
* `Combinatorics.mem_multisetSubsetSums_of_nat`: truncation at `k` for `m : ℕ → ℕ`.
* `Combinatorics.measurableSet_mem_multisetSubsetSums_nat`: measurability of `{m | k ∈ Σ(m)}`.
* `Combinatorics.seqSubsetSums`: finset of prefix subset sums of `x 1, ..., x ℓ`.
* `Combinatorics.coe_seqSubsetSums_eq_multisetSubsetSums`: identification with
  `multisetSubsetSums` of the prefix multiplicity function.
* `Combinatorics.seqSubsetSumDensity`: normalized distinct subset-sum density `τ_x(ℓ)`.
* `Combinatorics.seqSubsetSumDensity_antitone`: antitonicity of `ℓ ↦ τ_x(ℓ)`.
* `Combinatorics.card_seqSubsetSums_pow_two`, `Combinatorics.seqSubsetSumDensity_pow_two`:
  exact evaluation on `i ↦ 2 ^ i`.
* `Combinatorics.measurable_seqSubsetSumDensity_nat`: measurability of `x ↦ τ_x(ℓ)` on `ℕ → ℕ`.
-/

public section

open scoped BigOperators

namespace Combinatorics

/-! ### Multiset subset sums -/

section MultisetSubsetSums

variable {α : Type*} [AddCommMonoid α]

/-- The set of all finite subset sums of the (possibly infinite) multiset on `α` given by the
multiplicity function `m : α → ℕ`. An element `y : α` belongs to `multisetSubsetSums m` iff there
exist a finite set `s : Finset α` and coefficients `c : α → ℕ` with `c a ≤ m a` for all `a ∈ s`
such that `∑ a ∈ s, c a • a = y`. -/
def multisetSubsetSums (m : α → ℕ) : Set α :=
  {y | ∃ (s : Finset α) (c : α → ℕ), (∀ a ∈ s, c a ≤ m a) ∧ ∑ a ∈ s, c a • a = y}

/-- Definitional unfolding of `multisetSubsetSums`. -/
theorem multisetSubsetSums_def (m : α → ℕ) :
    multisetSubsetSums m =
      {y | ∃ (s : Finset α) (c : α → ℕ), (∀ a ∈ s, c a ≤ m a) ∧ ∑ a ∈ s, c a • a = y} := by
  rfl

/-- Membership characterization for `multisetSubsetSums`. -/
@[simp]
theorem mem_multisetSubsetSums_iff {m : α → ℕ} {y : α} :
    y ∈ multisetSubsetSums m ↔
      ∃ (s : Finset α) (c : α → ℕ), (∀ a ∈ s, c a ≤ m a) ∧ ∑ a ∈ s, c a • a = y := by
  rfl

/-- The empty subset sum `0` always belongs to `multisetSubsetSums m`. -/
theorem zero_mem_multisetSubsetSums (m : α → ℕ) : 0 ∈ multisetSubsetSums m :=
  ⟨∅, fun _ ↦ 0, by simp, by simp⟩

/-- Any element with positive multiplicity belongs to `multisetSubsetSums m`. -/
theorem mem_multisetSubsetSums_of_pos {m : α → ℕ} {a : α} (ha : 0 < m a) :
    a ∈ multisetSubsetSums m :=
  ⟨{a}, fun _ ↦ 1, fun b hb ↦ by rwa [Finset.mem_singleton.mp hb], by simp⟩

/-- `multisetSubsetSums` is monotone in the multiplicity function. -/
theorem multisetSubsetSums_mono {m₁ m₂ : α → ℕ} (h : ∀ a, m₁ a ≤ m₂ a) :
    multisetSubsetSums m₁ ⊆ multisetSubsetSums m₂ := by
  rintro y ⟨s, c, hc, rfl⟩
  exact ⟨s, c, fun a ha ↦ (hc a ha).trans (h a), rfl⟩

/-- The zero multiplicity function has only `0` as a finite subset sum. -/
@[simp]
theorem multisetSubsetSums_zero : multisetSubsetSums (0 : α → ℕ) = {0} := by
  ext y
  constructor
  · rintro ⟨s, c, hc, rfl⟩
    simp only [Set.mem_singleton_iff]
    exact Finset.sum_eq_zero fun a ha ↦ by simp [Nat.eq_zero_of_le_zero (hc a ha)]
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact zero_mem_multisetSubsetSums 0

/-- Sumset closure under pointwise addition of multiplicity functions. -/
theorem add_mem_multisetSubsetSums_add {m₁ m₂ : α → ℕ} {x y : α}
    (hx : x ∈ multisetSubsetSums m₁) (hy : y ∈ multisetSubsetSums m₂) :
    x + y ∈ multisetSubsetSums (m₁ + m₂) := by
  classical
  rcases hx with ⟨s₁, c₁, hc₁, rfl⟩
  rcases hy with ⟨s₂, c₂, hc₂, rfl⟩
  refine ⟨s₁ ∪ s₂,
    fun a ↦ (if a ∈ s₁ then c₁ a else 0) + (if a ∈ s₂ then c₂ a else 0), ?_, ?_⟩
  · intro a _
    refine Nat.add_le_add ?_ ?_
    · split_ifs with h; exacts [hc₁ a h, Nat.zero_le _]
    · split_ifs with h; exacts [hc₂ a h, Nat.zero_le _]
  · calc
      ∑ a ∈ s₁ ∪ s₂, ((if a ∈ s₁ then c₁ a else 0) + (if a ∈ s₂ then c₂ a else 0)) • a
          = (∑ a ∈ s₁ ∪ s₂, (if a ∈ s₁ then c₁ a else 0) • a) +
              ∑ a ∈ s₁ ∪ s₂, (if a ∈ s₂ then c₂ a else 0) • a := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ add_nsmul _ _ _
      _ = (∑ a ∈ s₁, c₁ a • a) + ∑ a ∈ s₂, c₂ a • a := by
            congr 1
            · rw [← Finset.sum_subset Finset.subset_union_left]
              · exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]
              · intro a _ ha; simp [ha]
            · rw [← Finset.sum_subset Finset.subset_union_right]
              · exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]
              · intro a _ ha; simp [ha]

private lemma sum_toFinset_count_nsmul [DecidableEq α] (T : Multiset α) :
    ∑ a ∈ T.toFinset, T.count a • a = T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons b T ih =>
    by_cases hb : b ∈ T
    · have hto : (b ::ₘ T).toFinset = T.toFinset := by
        ext a
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ hb) id, Or.inr⟩
      rw [hto, Multiset.sum_cons, ← ih,
        ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr hb),
        ← Finset.add_sum_erase _ (fun a ↦ T.count a • a) (Multiset.mem_toFinset.mpr hb),
        Multiset.count_cons_self, add_nsmul, one_nsmul, add_comm (T.count b • b), add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun a ha ↦ by
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha)]
    · have hto : (b ::ₘ T).toFinset = insert b T.toFinset := by ext a; simp
      have hnb : b ∉ T.toFinset := by simpa using hb
      rw [hto, Finset.sum_insert hnb, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hb,
        zero_add, one_nsmul, Multiset.sum_cons, ← ih]
      congr 1
      exact Finset.sum_congr rfl fun a ha ↦ by
        rw [Multiset.count_cons_of_ne (fun h : a = b ↦ hnb (h ▸ ha))]

/-- For a finite multiset `S`, the subset sums of its multiplicity function `a ↦ S.count a` are
precisely the sums of sub-multisets `T ≤ S`. -/
theorem mem_multisetSubsetSums_count_iff [DecidableEq α] (S : Multiset α) (y : α) :
    y ∈ multisetSubsetSums (fun a ↦ S.count a) ↔ ∃ T : Multiset α, T ≤ S ∧ T.sum = y := by
  constructor
  · rintro ⟨s, c, hc, rfl⟩
    refine ⟨∑ a ∈ s, Multiset.replicate (c a) a, ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      intro b
      have hcnt : (∑ a ∈ s, Multiset.replicate (c a) a).count b =
          ∑ a ∈ s, (Multiset.replicate (c a) a).count b := by
        clear hc
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]
      rw [hcnt]
      by_cases hb : b ∈ s
      · rw [Finset.sum_eq_single b]
        · simpa using hc b hb
        · intro a _ hab; simp [Multiset.count_replicate, hab]
        · intro h; exact absurd hb h
      · rw [Finset.sum_eq_zero]
        · exact Nat.zero_le _
        · intro a ha
          have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
          simp [Multiset.count_replicate, hne]
    · clear hc
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih,
          Multiset.sum_replicate]
  · rintro ⟨T, hTS, rfl⟩
    exact ⟨T.toFinset, fun a ↦ T.count a, fun a _ ↦ Multiset.count_le_of_le a hTS,
      sum_toFinset_count_nsmul T⟩

private lemma coeff_eq_zero_of_lt {s : Finset ℕ} {c : ℕ → ℕ} {k a : ℕ}
    (ha : a ∈ s) (hsum : ∑ b ∈ s, c b • b = k) (hlt : k < a) : c a = 0 := by
  have hterm : c a * a ≤ k := by
    have hle := Finset.single_le_sum (f := fun b ↦ c b * b) (fun _ _ ↦ Nat.zero_le _) ha
    simpa [smul_eq_mul] using hle.trans_eq (by simpa [smul_eq_mul] using hsum)
  by_contra hne
  have hpos : 1 ≤ c a := Nat.one_le_iff_ne_zero.mpr hne
  have : a ≤ c a * a := by simpa using Nat.mul_le_mul_right a hpos
  omega

/-- For `ℕ`-valued multiplicities `m : ℕ → ℕ`, membership of `k : ℕ` in `multisetSubsetSums m`
depends only on the values of `m` at indices `i ≤ k`. -/
theorem mem_multisetSubsetSums_of_nat {m : ℕ → ℕ} {k : ℕ} :
    k ∈ multisetSubsetSums m ↔ k ∈ multisetSubsetSums (fun i ↦ if i ≤ k then m i else 0) := by
  constructor
  · rintro ⟨s, c, hc, hsum⟩
    refine ⟨s, c, fun a ha ↦ ?_, hsum⟩
    dsimp only
    split_ifs with hle
    · exact hc a ha
    · rw [coeff_eq_zero_of_lt ha hsum (Nat.lt_of_not_ge hle)]
  · exact fun hk ↦ multisetSubsetSums_mono (fun i ↦ by split_ifs <;> simp) hk

private lemma sum_fin_eq_sum_Icc {k : ℕ} (f : ℕ → ℕ) :
    ∑ i : Fin k, f (i.1 + 1) = ∑ a ∈ Finset.Icc 1 k, f a := by
  refine Finset.sum_nbij (fun i : Fin k ↦ i.1 + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, i.2⟩
  · intro i _ j _ hij; dsimp at hij; exact Fin.ext (by omega)
  · intro a ha
    have h := Finset.mem_Icc.mp ha
    exact ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private lemma mem_multisetSubsetSums_nat_iff_fin (m : ℕ → ℕ) (k : ℕ) :
    k ∈ multisetSubsetSums m ↔
      ∃ c : Fin k → Fin (k + 1),
        (∀ i : Fin k, (c i : ℕ) ≤ m (i.1 + 1)) ∧
          ∑ i : Fin k, (c i : ℕ) * (i.1 + 1) = k := by
  constructor
  · rintro ⟨s, c, hc, hsum⟩
    have hbound : ∀ i : Fin k, (if i.1 + 1 ∈ s then c (i.1 + 1) else 0) < k + 1 := by
      intro i
      split_ifs with hi
      · have hterm : c (i.1 + 1) * (i.1 + 1) ≤ k := by
          have hle := Finset.single_le_sum (f := fun b ↦ c b * b) (fun _ _ ↦ Nat.zero_le _) hi
          simpa [smul_eq_mul] using hle.trans_eq (by simpa [smul_eq_mul] using hsum)
        have hle : c (i.1 + 1) ≤ c (i.1 + 1) * (i.1 + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      · omega
    refine ⟨fun i ↦ ⟨if i.1 + 1 ∈ s then c (i.1 + 1) else 0, hbound i⟩, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with hi; exacts [hc (i.1 + 1) hi, Nat.zero_le _]
    · change ∑ i : Fin k, (if i.1 + 1 ∈ s then c (i.1 + 1) else 0) * (i.1 + 1) = k
      rw [sum_fin_eq_sum_Icc (fun a ↦ (if a ∈ s then c a else 0) * a)]
      have h1 : ∑ a ∈ Finset.Icc 1 k, (if a ∈ s then c a else 0) * a =
          ∑ a ∈ s ∩ Finset.Icc 1 k, c a * a := by
        rw [← Finset.sum_subset Finset.inter_subset_right]
        · exact Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_inter.mp ha).1]
        · intro a ha hna
          have hns : a ∉ s := fun hs ↦ hna (Finset.mem_inter.mpr ⟨hs, ha⟩)
          simp [hns]
      rw [h1, Finset.sum_subset Finset.inter_subset_left]
      · simpa [smul_eq_mul] using hsum
      · intro a ha hna
        have hna' : a ∉ Finset.Icc 1 k := fun h ↦ hna (Finset.mem_inter.mpr ⟨ha, h⟩)
        simp only [Finset.mem_Icc, not_and_or, not_le] at hna'
        rcases hna' with hlt | hgt
        · simp [show a = 0 by omega]
        · simp [coeff_eq_zero_of_lt ha hsum hgt]
  · rintro ⟨c, hc, hsum⟩
    refine ⟨Finset.Icc 1 k,
      fun a ↦ if h : 1 ≤ a ∧ a ≤ k then (c ⟨a - 1, by omega⟩ : ℕ) else 0, ?_, ?_⟩
    · intro a ha
      have h1k : 1 ≤ a ∧ a ≤ k := Finset.mem_Icc.mp ha
      simp only [h1k, and_self, ↓reduceDIte]
      have hidx : (⟨a - 1, by omega⟩ : Fin k).1 + 1 = a := by dsimp; omega
      simpa [hidx] using hc ⟨a - 1, by omega⟩
    · refine Eq.trans ?_ hsum
      rw [← sum_fin_eq_sum_Icc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1k : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k := ⟨by omega, i.2⟩
      simp [h1k]

/-- For every `k : ℕ`, the event `{m : ℕ → ℕ | k ∈ multisetSubsetSums m}` is measurable with
respect to the product σ-algebra on `ℕ → ℕ`. -/
theorem measurableSet_mem_multisetSubsetSums_nat (k : ℕ) :
    MeasurableSet {m : ℕ → ℕ | k ∈ multisetSubsetSums m} := by
  have heq :
      {m : ℕ → ℕ | k ∈ multisetSubsetSums m} =
        ⋃ c : Fin k → Fin (k + 1),
          ⋃ (_ : ∑ i : Fin k, (c i : ℕ) * (i.1 + 1) = k),
            ⋂ i : Fin k, (fun m : ℕ → ℕ ↦ m (i.1 + 1)) ⁻¹' Set.Ici (c i : ℕ) := by
    ext m
    simp only [Set.mem_ofPred_eq, mem_multisetSubsetSums_nat_iff_fin, Set.mem_iUnion,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, exists_prop]
    exact ⟨fun ⟨c, hc, hsum⟩ ↦ ⟨c, hsum, hc⟩, fun ⟨c, hsum, hc⟩ ↦ ⟨c, hc, hsum⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun i ↦
    (measurable_pi_apply (i.1 + 1)) MeasurableSet.of_discrete

end MultisetSubsetSums

/-! ### Sequence prefix subset sums and density -/

section SeqSubsetSums

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

/-- The finset of all subset sums of the first `ℓ` terms `x 1, ..., x ℓ` of a sequence `x`. -/
def seqSubsetSums (x : ℕ → α) (ℓ : ℕ) : Finset α :=
  (Finset.Icc 1 ℓ).powerset.image (fun I ↦ ∑ i ∈ I, x i)

/-- Definitional unfolding of `seqSubsetSums`. -/
theorem seqSubsetSums_def (x : ℕ → α) (ℓ : ℕ) :
    seqSubsetSums x ℓ = (Finset.Icc 1 ℓ).powerset.image (fun I ↦ ∑ i ∈ I, x i) := by
  rfl

/-- Membership characterization for `seqSubsetSums`. -/
@[simp]
theorem mem_seqSubsetSums_iff {x : ℕ → α} {ℓ : ℕ} {y : α} :
    y ∈ seqSubsetSums x ℓ ↔ ∃ I ⊆ Finset.Icc 1 ℓ, ∑ i ∈ I, x i = y := by
  simp [seqSubsetSums]

/-- The prefix of length `0` has `{0}` as its set of subset sums. -/
@[simp]
theorem seqSubsetSums_zero (x : ℕ → α) : seqSubsetSums x 0 = {0} := by
  ext y
  simp [eq_comm]

/-- The empty subset sum `0` always belongs to `seqSubsetSums x ℓ`. -/
theorem zero_mem_seqSubsetSums (x : ℕ → α) (ℓ : ℕ) : 0 ∈ seqSubsetSums x ℓ :=
  mem_seqSubsetSums_iff.mpr ⟨∅, Finset.empty_subset _, by simp⟩

/-- Step recurrence for `seqSubsetSums`: adjoining `x (ℓ + 1)` forms the union of
`seqSubsetSums x ℓ` with its translate by `x (ℓ + 1)`. -/
theorem seqSubsetSums_succ (x : ℕ → α) (ℓ : ℕ) :
    seqSubsetSums x (ℓ + 1) =
      seqSubsetSums x ℓ ∪ (seqSubsetSums x ℓ).image (· + x (ℓ + 1)) := by
  ext y
  simp only [mem_seqSubsetSums_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨I, hI, rfl⟩
    by_cases hmem : ℓ + 1 ∈ I
    · right
      refine ⟨∑ i ∈ I.erase (ℓ + 1), x i, ⟨I.erase (ℓ + 1), fun i hi ↦ ?_, rfl⟩,
        by rw [add_comm, Finset.add_sum_erase _ _ hmem]⟩
      have h1 := Finset.mem_Icc.mp (hI (Finset.mem_of_mem_erase hi))
      have hne := Finset.ne_of_mem_erase hi
      exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
    · left
      refine ⟨I, fun i hi ↦ ?_, rfl⟩
      have h1 := Finset.mem_Icc.mp (hI hi)
      have hne : i ≠ ℓ + 1 := fun h ↦ hmem (h ▸ hi)
      exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
  · rintro (⟨I, hI, rfl⟩ | ⟨z, ⟨I, hI, rfl⟩, rfl⟩)
    · refine ⟨I, fun i hi ↦ ?_, rfl⟩
      have h1 := Finset.mem_Icc.mp (hI hi)
      exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
    · have hnot : ℓ + 1 ∉ I := fun h ↦ by have := (Finset.mem_Icc.mp (hI h)).2; omega
      refine ⟨insert (ℓ + 1) I, fun i hi ↦ ?_, by rw [Finset.sum_insert hnot, add_comm]⟩
      rcases Finset.mem_insert.mp hi with rfl | hiI
      · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      · have h1 := Finset.mem_Icc.mp (hI hiI)
        exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩

/-- `seqSubsetSums x` is monotone in the prefix length `ℓ`. -/
theorem seqSubsetSums_mono (x : ℕ → α) : Monotone (seqSubsetSums x) :=
  monotone_nat_of_le_succ fun ℓ ↦ by rw [seqSubsetSums_succ]; exact Finset.subset_union_left

/-- Every `seqSubsetSums x ℓ` has positive cardinality. -/
theorem card_seqSubsetSums_pos (x : ℕ → α) (ℓ : ℕ) : 0 < (seqSubsetSums x ℓ).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_seqSubsetSums x ℓ⟩

/-- Extending the prefix by one term at most doubles the number of distinct subset sums. -/
theorem card_seqSubsetSums_succ_le (x : ℕ → α) (ℓ : ℕ) :
    (seqSubsetSums x (ℓ + 1)).card ≤ 2 * (seqSubsetSums x ℓ).card := by
  rw [seqSubsetSums_succ]
  calc
    (seqSubsetSums x ℓ ∪ (seqSubsetSums x ℓ).image (· + x (ℓ + 1))).card
        ≤ (seqSubsetSums x ℓ).card + ((seqSubsetSums x ℓ).image (· + x (ℓ + 1))).card :=
          Finset.card_union_le _ _
    _ ≤ (seqSubsetSums x ℓ).card + (seqSubsetSums x ℓ).card :=
          Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (seqSubsetSums x ℓ).card := by omega

/-- There are at most `2 ^ ℓ` distinct subset sums of the first `ℓ` terms. -/
theorem card_seqSubsetSums_le (x : ℕ → α) (ℓ : ℕ) : (seqSubsetSums x ℓ).card ≤ 2 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    calc
      (seqSubsetSums x (ℓ + 1)).card ≤ 2 * (seqSubsetSums x ℓ).card :=
        card_seqSubsetSums_succ_le x ℓ
      _ ≤ 2 * 2 ^ ℓ := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (ℓ + 1) := by ring

/-- Identification of `seqSubsetSums x ℓ` with the image of the Boolean cube `Fin ℓ → Bool`
under `ε ↦ ∑ i : Fin ℓ, if ε i then x (i.1 + 1) else 0`. -/
theorem seqSubsetSums_eq_image_bool (x : ℕ → α) (ℓ : ℕ) :
    seqSubsetSums x ℓ =
      Finset.univ.image (fun ε : Fin ℓ → Bool ↦ ∑ i : Fin ℓ, if ε i then x (i.1 + 1) else 0) := by
  ext y
  simp only [mem_seqSubsetSums_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨I, hI, rfl⟩
    refine ⟨fun i ↦ decide (i.1 + 1 ∈ I), ?_⟩
    have hsum : ∑ i : Fin ℓ, (if decide (i.1 + 1 ∈ I) then x (i.1 + 1) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.1 + 1 ∈ I), x (i.1 + 1) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 + 1 ∈ I <;> simp [hi]
    rw [hsum]
    refine Finset.sum_nbij (fun i : Fin ℓ ↦ i.1 + 1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i _ j _ hij ↦ by dsimp at hij; exact Fin.ext (by omega)) ?_ (fun _ _ ↦ rfl)
    intro a ha
    have h1 := Finset.mem_Icc.mp (hI ha)
    refine ⟨⟨a - 1, by omega⟩, ?_, by dsimp; omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Nat.sub_add_cancel h1.1] using ha⟩
  · rintro ⟨ε, rfl⟩
    refine ⟨(Finset.univ.filter (fun i : Fin ℓ ↦ ε i = true)).image (fun i : Fin ℓ ↦ i.1 + 1),
      fun a ha ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by omega, i.2⟩
    · rw [Finset.sum_image (fun i _ j _ hij ↦ Fin.ext (by omega)), Finset.sum_filter]

private lemma exists_le_map_eq {β : Type*} (f : ℕ → β) :
    ∀ (S : Multiset ℕ) {T : Multiset β}, T ≤ S.map f → ∃ u ≤ S, u.map f = T := by
  classical
  intro S
  induction S using Multiset.induction_on with
  | empty =>
    intro T hT
    simp only [Multiset.map_zero, Multiset.le_zero] at hT
    exact ⟨0, le_rfl, by simp [hT]⟩
  | cons a S ih =>
    intro T hT
    rw [Multiset.map_cons] at hT
    by_cases hmem : f a ∈ T
    · have hsub : T.erase (f a) ≤ S.map f := by
        rw [← Multiset.cons_erase hmem] at hT
        exact (Multiset.cons_le_cons_iff (f a)).mp hT
      rcases ih hsub with ⟨u, hu, hmap⟩
      exact ⟨a ::ₘ u, Multiset.cons_le_cons a hu, by rw [Multiset.map_cons, hmap,
        Multiset.cons_erase hmem]⟩
    · have hsub : T ≤ S.map f := by
        rw [Multiset.le_iff_count] at hT ⊢
        intro b
        by_cases hb : b = f a
        · subst hb; rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
        · have := hT b; rwa [Multiset.count_cons_of_ne hb] at this
      rcases ih hsub with ⟨u, hu, hmap⟩
      exact ⟨u, hu.trans (Multiset.le_cons_self S a), hmap⟩

/-- As a set, `seqSubsetSums x ℓ` equals `multisetSubsetSums` of the multiplicity function of the
finite prefix multiset `(Finset.Icc 1 ℓ).val.map x`. -/
theorem coe_seqSubsetSums_eq_multisetSubsetSums (x : ℕ → α) (ℓ : ℕ) :
    (seqSubsetSums x ℓ : Set α) =
      multisetSubsetSums (fun a ↦ ((Finset.Icc 1 ℓ).val.map x).count a) := by
  ext y
  rw [Finset.mem_coe, mem_seqSubsetSums_iff, mem_multisetSubsetSums_count_iff]
  constructor
  · rintro ⟨I, hI, rfl⟩
    exact ⟨I.val.map x, Multiset.map_le_map (Finset.val_le_iff.mpr hI), rfl⟩
  · rintro ⟨T, hT, rfl⟩
    rcases exists_le_map_eq x (Finset.Icc 1 ℓ).val hT with ⟨u, hu, rfl⟩
    exact ⟨⟨u, Multiset.nodup_of_le hu (Finset.Icc 1 ℓ).nodup⟩, Finset.val_le_iff.mp hu, rfl⟩

/-- The normalized distinct subset-sum density of the first `ℓ` terms of `x`:
`τ_x(ℓ) := 2 ^ (-ℓ) * #(seqSubsetSums x ℓ)`. -/
noncomputable def seqSubsetSumDensity (x : ℕ → α) (ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(ℓ : ℤ)) * ((seqSubsetSums x ℓ).card : ℝ)

/-- Definitional unfolding of `seqSubsetSumDensity`. -/
theorem seqSubsetSumDensity_def (x : ℕ → α) (ℓ : ℕ) :
    seqSubsetSumDensity x ℓ = (2 : ℝ) ^ (-(ℓ : ℤ)) * ((seqSubsetSums x ℓ).card : ℝ) := by
  rfl

/-- At `ℓ = 0`, the normalized subset-sum density is `1`. -/
@[simp]
theorem seqSubsetSumDensity_zero (x : ℕ → α) : seqSubsetSumDensity x 0 = 1 := by
  simp [seqSubsetSumDensity]

/-- The normalized subset-sum density is strictly positive. -/
theorem seqSubsetSumDensity_pos (x : ℕ → α) (ℓ : ℕ) : 0 < seqSubsetSumDensity x ℓ := by
  rw [seqSubsetSumDensity_def]
  exact mul_pos (zpow_pos two_pos _) (Nat.cast_pos.mpr (card_seqSubsetSums_pos x ℓ))

/-- The normalized subset-sum density is nonnegative. -/
theorem seqSubsetSumDensity_nonneg (x : ℕ → α) (ℓ : ℕ) : 0 ≤ seqSubsetSumDensity x ℓ :=
  (seqSubsetSumDensity_pos x ℓ).le

/-- The normalized subset-sum density is at most `1`. -/
theorem seqSubsetSumDensity_le_one (x : ℕ → α) (ℓ : ℕ) : seqSubsetSumDensity x ℓ ≤ 1 := by
  rw [seqSubsetSumDensity_def]
  have hcard : ((seqSubsetSums x ℓ).card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    exact_mod_cast card_seqSubsetSums_le x ℓ
  calc
    (2 : ℝ) ^ (-(ℓ : ℤ)) * ((seqSubsetSums x ℓ).card : ℝ)
        ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ ℓ :=
          mul_le_mul_of_nonneg_left hcard (zpow_pos two_pos _).le
    _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos two_pos _).ne']

/-- Step antitonicity of `seqSubsetSumDensity`: `τ_x(ℓ + 1) ≤ τ_x(ℓ)`. -/
theorem seqSubsetSumDensity_succ_le (x : ℕ → α) (ℓ : ℕ) :
    seqSubsetSumDensity x (ℓ + 1) ≤ seqSubsetSumDensity x ℓ := by
  rw [seqSubsetSumDensity_def, seqSubsetSumDensity_def]
  have hcard : ((seqSubsetSums x (ℓ + 1)).card : ℝ) ≤ 2 * ((seqSubsetSums x ℓ).card : ℝ) := by
    exact_mod_cast card_seqSubsetSums_succ_le x ℓ
  have hpow : (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ, mul_inv, mul_assoc,
      inv_mul_cancel₀ two_pos.ne', mul_one]
  calc
    (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) * ((seqSubsetSums x (ℓ + 1)).card : ℝ)
        ≤ (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) * (2 * ((seqSubsetSums x ℓ).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard (zpow_pos two_pos _).le
    _ = ((2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) * 2) * ((seqSubsetSums x ℓ).card : ℝ) := by ring
    _ = (2 : ℝ) ^ (-(ℓ : ℤ)) * ((seqSubsetSums x ℓ).card : ℝ) := by rw [hpow]

/-- The normalized distinct subset-sum density is antitone in the prefix length `ℓ`. -/
theorem seqSubsetSumDensity_antitone (x : ℕ → α) : Antitone (seqSubsetSumDensity x) :=
  antitone_nat_of_succ_le (seqSubsetSumDensity_succ_le x)

end SeqSubsetSums

/-! ### Exact evaluation on powers of two and measurability on `ℕ → ℕ` -/

section NatExamplesAndMeasurability

private lemma sum_range_pow_two_add_one (n : ℕ) :
    (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma mem_iff_pow_two_le_sum {I : Finset ℕ} {n : ℕ} (hI : ∀ i ∈ I, i < n + 1) :
    n ∈ I ↔ 2 ^ n ≤ ∑ i ∈ I, 2 ^ i := by
  constructor
  · intro hn; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn
  · intro hge
    by_contra hn
    have hsub : I ⊆ Finset.range n := fun i hi ↦ Finset.mem_range.mpr (by
      have := hI i hi; have hne : i ≠ n := fun h ↦ hn (h ▸ hi); omega)
    have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ 2 ^ i) hsub
    have heq := sum_range_pow_two_add_one n
    omega

private lemma sum_pow_two_inj_aux :
    ∀ (n : ℕ) {I J : Finset ℕ}, (∀ i ∈ I, i < n) → (∀ j ∈ J, j < n) →
      ∑ i ∈ I, 2 ^ i = ∑ j ∈ J, 2 ^ j → I = J
  | 0, I, J, hI, hJ, _ => by
    ext a
    exact ⟨fun ha ↦ absurd (hI a ha) (Nat.not_lt_zero _),
      fun ha ↦ absurd (hJ a ha) (Nat.not_lt_zero _)⟩
  | n + 1, I, J, hI, hJ, hsum => by
    have hiff : n ∈ I ↔ n ∈ J := by
      rw [mem_iff_pow_two_le_sum hI, mem_iff_pow_two_le_sum hJ, hsum]
    have herase_sum : ∑ i ∈ I.erase n, 2 ^ i = ∑ j ∈ J.erase n, 2 ^ j := by
      by_cases hnI : n ∈ I
      · have h1 := Finset.add_sum_erase I (fun i ↦ 2 ^ i) hnI
        have h2 := Finset.add_sum_erase J (fun j ↦ 2 ^ j) (hiff.mp hnI)
        omega
      · rw [Finset.erase_eq_of_notMem hnI,
          Finset.erase_eq_of_notMem (fun h ↦ hnI (hiff.mpr h))]
        exact hsum
    have herase : I.erase n = J.erase n := by
      refine sum_pow_two_inj_aux n ?_ ?_ herase_sum
      · intro i hi
        have := hI i (Finset.mem_of_mem_erase hi)
        have := Finset.ne_of_mem_erase hi
        omega
      · intro j hj
        have := hJ j (Finset.mem_of_mem_erase hj)
        have := Finset.ne_of_mem_erase hj
        omega
    ext a
    by_cases ha : a = n
    · subst ha; exact hiff
    · simpa [Finset.mem_erase, ha] using Finset.ext_iff.mp herase a

private lemma sum_pow_two_inj {I J : Finset ℕ}
    (hsum : ∑ i ∈ I, 2 ^ i = ∑ j ∈ J, 2 ^ j) : I = J := by
  refine sum_pow_two_inj_aux ((I ∪ J).sup id + 1) ?_ ?_ hsum
  · intro i hi
    have hle : i ≤ (I ∪ J).sup id := Finset.le_sup (f := id) (Finset.mem_union_left J hi)
    omega
  · intro j hj
    have hle : j ≤ (I ∪ J).sup id := Finset.le_sup (f := id) (Finset.mem_union_right I hj)
    omega

/-- All `2 ^ ℓ` subset sums of `2 ^ 1, 2 ^ 2, ..., 2 ^ ℓ` are pairwise distinct. -/
theorem card_seqSubsetSums_pow_two (ℓ : ℕ) :
    (seqSubsetSums (fun i ↦ 2 ^ i) ℓ).card = 2 ^ ℓ := by
  rw [seqSubsetSums_def, Finset.card_image_of_injOn fun I _ J _ h ↦ sum_pow_two_inj h]
  simp [Finset.card_powerset, Nat.card_Icc]

/-- The sequence of powers of two attains the maximal subset-sum density `1` at every prefix. -/
theorem seqSubsetSumDensity_pow_two (ℓ : ℕ) :
    seqSubsetSumDensity (fun i ↦ 2 ^ i) ℓ = 1 := by
  rw [seqSubsetSumDensity_def, card_seqSubsetSums_pow_two]
  push_cast
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos two_pos _).ne']

/-- For every `ℓ : ℕ`, the cardinality `x ↦ #(seqSubsetSums x ℓ)` is measurable on `ℕ → ℕ`. -/
theorem measurable_seqSubsetSums_card_nat (ℓ : ℕ) :
    Measurable (fun x : ℕ → ℕ ↦ (seqSubsetSums x ℓ).card) := by
  let π : (ℕ → ℕ) → (Fin ℓ → ℕ) := fun x i ↦ x (i.1 + 1)
  let g : (Fin ℓ → ℕ) → ℕ :=
    fun v ↦ (Finset.univ.image (fun ε : Fin ℓ → Bool ↦ ∑ i : Fin ℓ, if ε i then v i else 0)).card
  have hcomp : (fun x : ℕ → ℕ ↦ (seqSubsetSums x ℓ).card) = g ∘ π := by
    funext x
    simp [g, π, seqSubsetSums_eq_image_bool]
  rw [hcomp]
  exact (measurable_of_countable g).comp (Measurable.of_eval fun i ↦ measurable_pi_apply (i.1 + 1))

/-- For every `ℓ : ℕ`, the normalized subset-sum density `x ↦ seqSubsetSumDensity x ℓ` is
measurable on `ℕ → ℕ`. -/
theorem measurable_seqSubsetSumDensity_nat (ℓ : ℕ) :
    Measurable (fun x : ℕ → ℕ ↦ seqSubsetSumDensity x ℓ) := by
  have hdef :
      (fun x : ℕ → ℕ ↦ seqSubsetSumDensity x ℓ) =
        fun x ↦ (2 : ℝ) ^ (-(ℓ : ℤ)) * ((seqSubsetSums x ℓ).card : ℝ) := rfl
  rw [hdef]
  exact measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_seqSubsetSums_card_nat ℓ))

end NatExamplesAndMeasurability

end Combinatorics
