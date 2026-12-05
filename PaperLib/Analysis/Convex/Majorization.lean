/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Analysis.Convex.Majorization

/-!
# Unsorted Majorization, Weak Majorization, Sorted Transfer Chains, and Convex Transfer

Building directly on `TauCeti.Analysis.Convex.Majorization` (`TauCeti.robinHood`,
`TauCeti.IsWeaklyMajorizedBy`, `TauCeti.mem_of_prefixSum_le_of_sum_eq`) and
`TauCeti.Algebra.BigOperators.Finset.PartialSum` (`TauCeti.prefixSum`), this module develops
majorization and weak majorization on unsorted real tuples `Fin n → ℝ`:

1. **Increasing and decreasing rearrangements (`Fin n → α`)**: `TauCeti.incSort`, `TauCeti.decSort`,
   permutation invariance, monotonicity/antitonicity, composition, negation, nonnegative scaling,
   coordinatewise monotonicity, and extremal subset-sum bounds (`TauCeti.sum_le_prefixSum_decSort`,
   `TauCeti.prefixSum_incSort_le_sum`).
2. **Unsorted majorization orders on `Fin n → ℝ`**: `TauCeti.WeaklySubmajorizedBy` ($x \prec_w y$),
   `TauCeti.WeaklySupermajorizedBy` ($x \prec^w y$), and `TauCeti.MajorizedBy` ($x \prec y$), with
   preorder axioms, negation duality, bridge to `TauCeti.IsWeaklyMajorizedBy`, antisymmetry up to
   permutation (`TauCeti.majorizedBy_antisymm_iff`), convex-domain containment
   (`TauCeti.MajorizedBy.mem_of_convex`), and `Fin 2` characterizations.
3. **Sorted Robin Hood / $T$-transform chains (Marshall–Olkin Lemma 2.B.1)**:
   `TauCeti.IsAntitoneRobinHoodStep`, `TauCeti.IsMonotoneRobinHoodStep`, convex-swap
   representations, and sorted transfer chains of length at most $n - 1$ (for $n > 0$).
4. **Weak-to-strong bridge and convex/concave transfer (Marshall–Olkin 3.C.1 / 5.A.2 / 5.A.9)**:
   `TauCeti.WeaklySubmajorizedBy.exists_le_majorizedBy`,
   `TauCeti.WeaklySupermajorizedBy.exists_ge_majorizedBy`, convex/concave/logarithmic transfer.
5. **Non-vacuity and separation witnesses**: concrete `Fin 2` and `Fin 3` witnesses separating
   `MajorizedBy`, `WeaklySubmajorizedBy`, `WeaklySupermajorizedBy`, and `IsMonotoneRobinHoodStep`.

## Main declarations

* `TauCeti.incSort`, `TauCeti.decSort`, `TauCeti.incSort_eq_iff_exists_perm`,
  `TauCeti.decSort_eq_iff_exists_perm`, `TauCeti.sum_le_prefixSum_decSort`,
  `TauCeti.prefixSum_incSort_le_sum`
* `TauCeti.WeaklySubmajorizedBy`, `TauCeti.WeaklySupermajorizedBy`, `TauCeti.MajorizedBy`,
  `TauCeti.isWeaklyMajorizedBy_iff_weaklySubmajorizedBy`,
  `TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq`,
  `TauCeti.majorizedBy_iff_weaklySub_and_weaklySuper`, `TauCeti.majorizedBy_antisymm_iff`,
  `TauCeti.MajorizedBy.mem_of_convex`
* `TauCeti.IsAntitoneRobinHoodStep`, `TauCeti.IsMonotoneRobinHoodStep`,
  `TauCeti.exists_antitone_robinHood_chain_of_majorizedBy`,
  `TauCeti.exists_monotone_robinHood_chain_of_majorizedBy`,
  `TauCeti.exists_monotone_ascending_chain_of_majorizedBy`
* `TauCeti.WeaklySubmajorizedBy.exists_le_majorizedBy`,
  `TauCeti.WeaklySupermajorizedBy.exists_ge_majorizedBy`,
  `TauCeti.MajorizedBy.weaklySubmajorizedBy_comp_convexOn`,
  `TauCeti.MajorizedBy.weaklySupermajorizedBy_comp_concaveOn`,
  `TauCeti.WeaklySubmajorizedBy.comp_convexOn_mono`,
  `TauCeti.WeaklySupermajorizedBy.comp_concaveOn_mono`,
  `TauCeti.WeaklySupermajorizedBy.log_comp`, `TauCeti.MajorizedBy.weaklySupermajorizedBy_log_comp`
* `TauCeti.exists_weaklySubmajorizedBy_not_majorizedBy`,
  `TauCeti.exists_weaklySupermajorizedBy_not_majorizedBy`,
  `TauCeti.exists_majorizedBy_not_perm_fin2`, `TauCeti.exists_incomparable_same_sum_fin3`
-/

public section

open Finset Function

namespace TauCeti

/-! ### 1. Increasing and decreasing rearrangements -/

section Rearrangement

variable {n : ℕ} {α β : Type*} [LinearOrder α]

/-- The increasing rearrangement `x_↑` of a finite tuple `x : Fin n → α`, obtained by sorting
its coordinates into nondecreasing order via `Tuple.sort`. -/
def incSort (x : Fin n → α) : Fin n → α :=
  x ∘ Tuple.sort x

/-- The decreasing rearrangement `x_↓` of a finite tuple `x : Fin n → α`, obtained by reversing
the increasing rearrangement `incSort x`. -/
def decSort (x : Fin n → α) : Fin n → α :=
  incSort x ∘ Fin.rev

theorem incSort_def (x : Fin n → α) : incSort x = x ∘ Tuple.sort x := by rw [incSort]

theorem decSort_def (x : Fin n → α) : decSort x = incSort x ∘ Fin.rev := by rw [decSort]

theorem decSort_eq_incSort_rev (x : Fin n → α) : decSort x = incSort x ∘ Fin.rev := decSort_def x

theorem decSort_eq_comp_sortDesc (x : Fin n → α) : decSort x = x ∘ Tuple.sortDesc x := by
  rw [decSort_def, incSort_def, Function.comp_assoc]
  exact Tuple.comp_sort_comp_rev_eq_comp_sortDesc (f := x)

theorem incSort_eq_decSort_rev (x : Fin n → α) : incSort x = decSort x ∘ Fin.rev := by
  ext i; simp [decSort_def]

/-- `incSort x` is monotone (nondecreasing). -/
theorem incSort_monotone (x : Fin n → α) : Monotone (incSort x) := by
  rw [incSort_def]; exact Tuple.monotone_sort x

/-- `decSort x` is antitone (nonincreasing). -/
theorem decSort_antitone (x : Fin n → α) : Antitone (decSort x) := by
  rw [decSort_def]; exact (incSort_monotone x).comp_antitone Fin.rev_anti

theorem incSort_eq_self_of_monotone {x : Fin n → α} (hx : Monotone x) : incSort x = x := by
  rw [incSort_def]
  exact ((Tuple.comp_sort_eq_comp_iff_monotone (f := x) (σ := Equiv.refl _)).mpr hx).symm

theorem decSort_eq_self_of_antitone {x : Fin n → α} (hx : Antitone x) : decSort x = x := by
  rw [decSort_eq_comp_sortDesc]
  exact Tuple.unique_antitone (Tuple.antitone_sortDesc x) (σ := Tuple.sortDesc x) (τ := 1) hx

@[simp, grind =]
theorem incSort_comp_perm (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    incSort (x ∘ σ) = incSort x := by
  rw [incSort_def, incSort_def]; exact Tuple.comp_perm_comp_sort_eq_comp_sort

@[simp, grind =]
theorem decSort_comp_perm (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    decSort (x ∘ σ) = decSort x := by simp only [decSort_def, incSort_comp_perm]

@[simp, grind =]
theorem incSort_incSort (x : Fin n → α) : incSort (incSort x) = incSort x :=
  incSort_eq_self_of_monotone (incSort_monotone x)

@[simp, grind =]
theorem decSort_decSort (x : Fin n → α) : decSort (decSort x) = decSort x :=
  decSort_eq_self_of_antitone (decSort_antitone x)

@[simp, grind =]
theorem incSort_decSort (x : Fin n → α) : incSort (decSort x) = incSort x := by
  rw [decSort_eq_comp_sortDesc, incSort_comp_perm]

@[simp, grind =]
theorem decSort_incSort (x : Fin n → α) : decSort (incSort x) = decSort x := by
  rw [incSort_def, decSort_comp_perm]

theorem exists_perm_incSort (x : Fin n → α) : ∃ σ : Equiv.Perm (Fin n), incSort x = x ∘ σ :=
  ⟨Tuple.sort x, incSort_def x⟩

theorem exists_perm_decSort (x : Fin n → α) : ∃ σ : Equiv.Perm (Fin n), decSort x = x ∘ σ :=
  ⟨Tuple.sortDesc x, decSort_eq_comp_sortDesc x⟩

/-- Two tuples have the same increasing rearrangement iff one is a permutation of the other. -/
theorem incSort_eq_iff_exists_perm {x y : Fin n → α} :
    incSort x = incSort y ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  refine ⟨fun h ↦ ⟨Tuple.sort y * (Tuple.sort x)⁻¹, ?_⟩,
    fun ⟨σ, hσ⟩ ↦ by rw [hσ, incSort_comp_perm]⟩
  rw [incSort_def, incSort_def] at h
  ext i
  simpa [Function.comp_apply, Equiv.Perm.coe_mul] using congr_fun h ((Tuple.sort x).symm i)

/-- Two tuples have the same decreasing rearrangement iff one is a permutation of the other. -/
theorem decSort_eq_iff_exists_perm {x y : Fin n → α} :
    decSort x = decSort y ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  rw [← incSort_eq_iff_exists_perm]
  exact ⟨fun h ↦ by rw [incSort_eq_decSort_rev, incSort_eq_decSort_rev, h],
    fun h ↦ by simp only [decSort_def, h]⟩

theorem incSort_comp_monotone [LinearOrder β] {f : α → β} (hf : Monotone f) (x : Fin n → α) :
    incSort (f ∘ x) = f ∘ incSort x := by
  simpa only [incSort_def, Function.comp_assoc] using
    Tuple.unique_monotone (f := f ∘ x) (σ := Tuple.sort (f ∘ x)) (τ := Tuple.sort x)
      (Tuple.monotone_sort (f ∘ x)) (hf.comp (incSort_monotone x))

theorem decSort_comp_monotone [LinearOrder β] {f : α → β} (hf : Monotone f) (x : Fin n → α) :
    decSort (f ∘ x) = f ∘ decSort x := by
  rw [decSort_def, incSort_comp_monotone hf x, Function.comp_assoc, ← decSort_def]

theorem incSort_comp_antitone [LinearOrder β] {f : α → β} (hf : Antitone f) (x : Fin n → α) :
    incSort (f ∘ x) = f ∘ decSort x := by
  have hmono : Monotone (f ∘ decSort x) := hf.comp (decSort_antitone x)
  rw [decSort_eq_comp_sortDesc] at hmono ⊢
  simpa only [incSort_def, Function.comp_assoc] using
    Tuple.unique_monotone (f := f ∘ x) (σ := Tuple.sort (f ∘ x)) (τ := Tuple.sortDesc x)
      (Tuple.monotone_sort (f ∘ x)) hmono

theorem decSort_comp_antitone [LinearOrder β] {f : α → β} (hf : Antitone f) (x : Fin n → α) :
    decSort (f ∘ x) = f ∘ incSort x := by
  rw [decSort_def, incSort_comp_antitone hf x, Function.comp_assoc, ← incSort_eq_decSort_rev]

/-- Pointwise monotonicity of decreasing rearrangement: `x ≤ y → decSort x ≤ decSort y`. -/
theorem decSort_mono {x y : Fin n → α} (h : x ≤ y) : decSort x ≤ decSort y := by
  intro j
  set a := decSort x j
  have h1 : (j : ℕ) < #{i : Fin n | a ≤ decSort x i} :=
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone (decSort_antitone x)).mpr le_rfl
  have h2 : #{i : Fin n | a ≤ decSort x i} = #{i : Fin n | a ≤ x i} :=
    card_equiv (Tuple.sortDesc x) fun i ↦ by simp [decSort_eq_comp_sortDesc]
  have h3 : #{i : Fin n | a ≤ x i} ≤ #{i : Fin n | a ≤ y i} :=
    card_le_card fun i hi ↦ by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.trans (h i)
  have h4 : #{i : Fin n | a ≤ y i} = #{i : Fin n | a ≤ decSort y i} :=
    (card_equiv (Tuple.sortDesc y) fun i ↦ by simp [decSort_eq_comp_sortDesc]).symm
  exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (decSort_antitone y)).mp (by omega)

/-- Pointwise monotonicity of increasing rearrangement: `x ≤ y → incSort x ≤ incSort y`. -/
theorem incSort_mono {x y : Fin n → α} (h : x ≤ y) : incSort x ≤ incSort y := fun j ↦ by
  rw [incSort_eq_decSort_rev, incSort_eq_decSort_rev]; exact decSort_mono h j.rev

theorem incSort_zero_le (x : Fin n → α) (hn : 0 < n) (i : Fin n) : incSort x ⟨0, hn⟩ ≤ x i := by
  have hi : x i = incSort x ((Tuple.sort x).symm i) := by simp [incSort_def]
  rw [hi]; exact incSort_monotone x (Fin.le_def.mpr (Nat.zero_le _))

theorem le_decSort_zero (x : Fin n → α) (hn : 0 < n) (i : Fin n) : x i ≤ decSort x ⟨0, hn⟩ := by
  have hi : x i = decSort x ((Tuple.sortDesc x).symm i) := by simp [decSort_eq_comp_sortDesc]
  rw [hi]; exact decSort_antitone x (Fin.le_def.mpr (Nat.zero_le _))

@[simp, grind =]
theorem sum_incSort [AddCommMonoid α] (x : Fin n → α) : ∑ i, incSort x i = ∑ i, x i := by
  rw [incSort_def]; exact Equiv.sum_comp (Tuple.sort x) x

@[simp, grind =]
theorem sum_decSort [AddCommMonoid α] (x : Fin n → α) : ∑ i, decSort x i = ∑ i, x i := by
  rw [decSort_eq_comp_sortDesc]; exact Equiv.sum_comp (Tuple.sortDesc x) x

@[simp, grind =]
theorem incSort_neg [AddCommGroup α] [IsOrderedAddMonoid α] (x : Fin n → α) :
    incSort (-x) = -decSort x := incSort_comp_antitone (fun _ _ h ↦ neg_le_neg h) x

@[simp, grind =]
theorem decSort_neg [AddCommGroup α] [IsOrderedAddMonoid α] (x : Fin n → α) :
    decSort (-x) = -incSort x := decSort_comp_antitone (fun _ _ h ↦ neg_le_neg h) x

theorem incSort_const_mul {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    incSort (fun i ↦ c * x i) = fun i ↦ c * incSort x i :=
  incSort_comp_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc) x

theorem decSort_const_mul {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    decSort (fun i ↦ c * x i) = fun i ↦ c * decSort x i :=
  decSort_comp_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc) x

private lemma card_filter_val_lt {m : ℕ} (hm : m ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.val < m) = m := by
  have hbij : (univ.filter fun i : Fin n ↦ i.val < m) = univ.map (Fin.castLEEmb hm) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

private lemma comp_rev_rev (u : Fin n → ℝ) : (u ∘ Fin.rev) ∘ Fin.rev = u := by ext k; simp

private lemma prefixSum_neg (k : ℕ) (x : Fin n → ℝ) : prefixSum k (-x) = -prefixSum k x := by
  rw [prefixSum_def, prefixSum_def, ← sum_neg_distrib]; rfl

private lemma prefixSum_decSort_eq_sum_card {m : ℕ} (hm : m ≤ n) (z : Fin n → ℝ) :
    ∃ S : Finset (Fin n), S.card = m ∧ prefixSum m (decSort z) = ∑ i ∈ S, z i := by
  refine ⟨(univ.filter fun i : Fin n ↦ i.val < m).map (Tuple.sortDesc z).toEmbedding,
    by rw [card_map, card_filter_val_lt hm], ?_⟩
  rw [prefixSum_def, sum_map]
  exact sum_congr rfl fun i _ ↦ by rw [decSort_eq_comp_sortDesc]; rfl

private lemma prefixSum_succ_eq_sum_Iic (k : Fin n) (x : Fin n → ℝ) :
    prefixSum (k.val + 1) x = ∑ i ∈ Iic k, x i := by
  rw [prefixSum_def]; congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]; omega

private lemma forall_prefixSum_le_iff_forall_sum_Iic {a b : Fin n → ℝ} :
    (∀ k : ℕ, prefixSum k a ≤ prefixSum k b) ↔
      ∀ k : Fin n, ∑ i ∈ Iic k, a i ≤ ∑ i ∈ Iic k, b i := by
  refine ⟨fun h k ↦ by simpa only [← prefixSum_succ_eq_sum_Iic] using h (k.val + 1), fun h k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases lt_or_ge k n with hkn | hnk
    · have hk := h ⟨k - 1, by omega⟩
      rw [← prefixSum_succ_eq_sum_Iic, ← prefixSum_succ_eq_sum_Iic] at hk
      simpa [Nat.sub_add_cancel hkpos] using hk
    · rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · rw [prefixSum_of_le hnk, prefixSum_of_le hnk]; simp
      · have hk := h ⟨n - 1, by omega⟩
        rw [← prefixSum_succ_eq_sum_Iic, ← prefixSum_succ_eq_sum_Iic] at hk
        rw [prefixSum_of_le hnk, prefixSum_of_le hnk, ← prefixSum_of_le (k := n) le_rfl,
          ← prefixSum_of_le (k := n) le_rfl]
        simpa [Nat.sub_add_cancel hnpos] using hk

/-- Prefix sums of `decSort x` and `incSort x` partition the total sum `∑ i, x i`. -/
theorem prefixSum_decSort_add_prefixSum_incSort {k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    prefixSum k (decSort x) + prefixSum (n - k) (incSort x) = ∑ i, x i := by
  have hrev : prefixSum k (decSort x) = ∑ j : Fin n with ¬ j.val < n - k, incSort x j := by
    rw [prefixSum_def]
    refine sum_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩) (fun i _ ↦ by simp [decSort_def])
    · simp only [mem_filter, mem_univ, true_and, Fin.val_rev] at hi ⊢; omega
    · simp only [mem_filter, mem_univ, true_and, Fin.val_rev] at hj ⊢; omega
  rw [hrev, prefixSum_def, add_comm,
    sum_filter_add_sum_filter_not univ (fun j : Fin n ↦ j.val < n - k) (incSort x), sum_incSort]

/-- The prefix sum of the `k` largest coordinates dominates the sum over any `k`-element subset. -/
theorem sum_le_prefixSum_decSort (x : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ i ∈ S, x i ≤ prefixSum S.card (decSort x) := by
  set T : Finset (Fin n) := S.map (Tuple.sortDesc x).symm.toEmbedding
  have hsumT : ∑ j ∈ T, decSort x j = ∑ i ∈ S, x i := by
    rw [sum_map, decSort_eq_comp_sortDesc]; exact sum_congr rfl fun i _ ↦ by simp
  rw [← hsumT, ← card_map (f := (Tuple.sortDesc x).symm.toEmbedding) (s := S)]
  set k := T.card
  set A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.val < k
  have hk_le : k ≤ n := by simpa [k] using card_le_univ T
  have hAcard : A.card = k := card_filter_val_lt hk_le
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [card_eq_zero.mp hk0, hk0]
  · set m : Fin n := ⟨k - 1, by omega⟩
    have hdiff : (T \ A).card = (A \ T).card := by
      have h1 := card_sdiff_add_card_inter T A
      have h2 := card_sdiff_add_card_inter A T
      rw [inter_comm] at h2; omega
    have hTA : ∑ j ∈ T \ A, decSort x j ≤ (T \ A).card • decSort x m :=
      sum_le_card_nsmul _ _ _ fun j hj ↦ by
        have hnotA : ¬ j.val < k := by simpa [A, mem_filter] using (mem_sdiff.mp hj).2
        exact decSort_antitone x (Fin.le_def.mpr (by simp only [m]; omega))
    have hAT : (A \ T).card • decSort x m ≤ ∑ i ∈ A \ T, decSort x i :=
      card_nsmul_le_sum _ _ _ fun i hi ↦ by
        have hinA : i.val < k := (mem_filter.mp (mem_sdiff.mp hi).1).2
        exact decSort_antitone x (Fin.le_def.mpr (by simp only [m]; omega))
    have hsplitT := sum_sdiff (s₁ := T ∩ A) (s₂ := T) (f := decSort x) inter_subset_left
    have hsplitA := sum_sdiff (s₁ := A ∩ T) (s₂ := A) (f := decSort x) inter_subset_left
    rw [sdiff_inter_self_left] at hsplitT hsplitA
    rw [prefixSum_def, ← hsplitT, ← hsplitA, inter_comm A T]
    linarith [hdiff ▸ hTA]

/-- The prefix sum of the `k` smallest coordinates is dominated by the sum over any `k`-element
subset. -/
theorem prefixSum_incSort_le_sum (x : Fin n → ℝ) (S : Finset (Fin n)) :
    prefixSum S.card (incSort x) ≤ ∑ i ∈ S, x i := by
  have h := sum_le_prefixSum_decSort (-x) S
  rw [decSort_neg, prefixSum_neg] at h
  have hsum : ∑ i ∈ S, (-x) i = -∑ i ∈ S, x i := by simp [Pi.neg_apply]
  linarith

end Rearrangement

/-! ### 2. Unsorted majorization and weak majorization on `Fin n → ℝ` -/

section MajorizationOrders

variable {n : ℕ} {x y z x₁ x₂ y₁ y₂ : Fin n → ℝ}

/-- **Weak submajorization** (`x ≺_w y`): the `k` largest coordinates of `x` sum to at most the
`k` largest coordinates of `y` for every `k`. -/
def WeaklySubmajorizedBy (x y : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, prefixSum k (decSort x) ≤ prefixSum k (decSort y)

theorem weaklySubmajorizedBy_def :
    WeaklySubmajorizedBy x y ↔ ∀ k : ℕ, prefixSum k (decSort x) ≤ prefixSum k (decSort y) := by
  rw [WeaklySubmajorizedBy]

@[simp, grind =]
theorem weaklySubmajorizedBy_iff :
    WeaklySubmajorizedBy x y ↔ ∀ k : ℕ, prefixSum k (decSort x) ≤ prefixSum k (decSort y) :=
  weaklySubmajorizedBy_def

/-- **Weak supermajorization** (`x ≺^w y`): the `k` smallest coordinates of `y` sum to at most the
`k` smallest coordinates of `x` for every `k`. -/
def WeaklySupermajorizedBy (x y : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, prefixSum k (incSort y) ≤ prefixSum k (incSort x)

theorem weaklySupermajorizedBy_def :
    WeaklySupermajorizedBy x y ↔ ∀ k : ℕ, prefixSum k (incSort y) ≤ prefixSum k (incSort x) := by
  rw [WeaklySupermajorizedBy]

@[simp, grind =]
theorem weaklySupermajorizedBy_iff :
    WeaklySupermajorizedBy x y ↔ ∀ k : ℕ, prefixSum k (incSort y) ≤ prefixSum k (incSort x) :=
  weaklySupermajorizedBy_def

/-- **Majorization** (`x ≺ y`): `x` is weakly supermajorized by `y` and has the same total sum
as `y` (equivalently, `x` is both weakly submajorized and weakly supermajorized by `y`). -/
def MajorizedBy (x y : Fin n → ℝ) : Prop :=
  WeaklySupermajorizedBy x y ∧ ∑ i, x i = ∑ i, y i

theorem majorizedBy_def :
    MajorizedBy x y ↔ WeaklySupermajorizedBy x y ∧ ∑ i, x i = ∑ i, y i := by rw [MajorizedBy]

@[simp, grind =]
theorem majorizedBy_iff :
    MajorizedBy x y ↔
      (∀ k : ℕ, prefixSum k (incSort y) ≤ prefixSum k (incSort x)) ∧ ∑ i, x i = ∑ i, y i := by
  rw [majorizedBy_def, weaklySupermajorizedBy_def]

theorem weaklySubmajorizedBy_iff_forall_fin :
    WeaklySubmajorizedBy x y ↔
      ∀ k : Fin n, ∑ i ∈ Iic k, decSort x i ≤ ∑ i ∈ Iic k, decSort y i :=
  weaklySubmajorizedBy_def.trans forall_prefixSum_le_iff_forall_sum_Iic

theorem weaklySupermajorizedBy_iff_forall_fin :
    WeaklySupermajorizedBy x y ↔
      ∀ k : Fin n, ∑ i ∈ Iic k, incSort y i ≤ ∑ i ∈ Iic k, incSort x i :=
  weaklySupermajorizedBy_def.trans forall_prefixSum_le_iff_forall_sum_Iic

/-- Duality between weak supermajorization and weak submajorization under negation. -/
theorem weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy :
    WeaklySupermajorizedBy x y ↔ WeaklySubmajorizedBy (-x) (-y) := by
  simp only [weaklySupermajorizedBy_iff, weaklySubmajorizedBy_iff, decSort_neg, prefixSum_neg,
    neg_le_neg_iff]

/-- Duality between weak submajorization and weak supermajorization under negation. -/
theorem weaklySubmajorizedBy_iff_neg_weaklySupermajorizedBy :
    WeaklySubmajorizedBy x y ↔ WeaklySupermajorizedBy (-x) (-y) := by
  rw [weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy, neg_neg, neg_neg]

/-- Bridge from `TauCeti.IsWeaklyMajorizedBy` to `WeaklySubmajorizedBy`. -/
theorem IsWeaklyMajorizedBy.weaklySubmajorizedBy (h : IsWeaklyMajorizedBy x y) :
    WeaklySubmajorizedBy x y := weaklySubmajorizedBy_def.mpr fun k ↦ by
  rw [decSort_eq_self_of_antitone h.antitone_left, decSort_eq_self_of_antitone h.antitone_right]
  exact h.prefixSum_le k

/-- `TauCeti.IsWeaklyMajorizedBy` is `WeaklySubmajorizedBy` on antitone nonnegative tuples. -/
theorem isWeaklyMajorizedBy_iff_weaklySubmajorizedBy :
    IsWeaklyMajorizedBy x y ↔
      Antitone x ∧ Antitone y ∧ 0 ≤ x ∧ 0 ≤ y ∧ WeaklySubmajorizedBy x y := by
  refine ⟨fun h ↦ ⟨h.antitone_left, h.antitone_right, h.nonneg_left, h.nonneg_right,
    h.weaklySubmajorizedBy⟩, fun ⟨hx, hy, hx0, hy0, hsub⟩ ↦ ⟨hx, hy, hx0, hy0, fun k ↦ ?_⟩⟩
  simpa [decSort_eq_self_of_antitone hx, decSort_eq_self_of_antitone hy] using
    weaklySubmajorizedBy_def.mp hsub k

namespace WeaklySubmajorizedBy

theorem refl (x : Fin n → ℝ) : WeaklySubmajorizedBy x x :=
  weaklySubmajorizedBy_def.mpr fun _ ↦ le_rfl

@[trans]
theorem trans (hxy : WeaklySubmajorizedBy x y) (hyz : WeaklySubmajorizedBy y z) :
    WeaklySubmajorizedBy x z :=
  weaklySubmajorizedBy_def.mpr fun k ↦
    (weaklySubmajorizedBy_def.mp hxy k).trans (weaklySubmajorizedBy_def.mp hyz k)

theorem comp_perm_left (h : WeaklySubmajorizedBy x y) (σ : Equiv.Perm (Fin n)) :
    WeaklySubmajorizedBy (x ∘ σ) y := by simpa using h

theorem comp_perm_right (h : WeaklySubmajorizedBy x y) (σ : Equiv.Perm (Fin n)) :
    WeaklySubmajorizedBy x (y ∘ σ) := by simpa using h

theorem of_le (h : x ≤ y) : WeaklySubmajorizedBy x y :=
  weaklySubmajorizedBy_def.mpr fun k ↦ prefixSum_mono k (decSort_mono h)

theorem sum_le (h : WeaklySubmajorizedBy x y) : ∑ i, x i ≤ ∑ i, y i := by
  simpa [prefixSum_of_le le_rfl] using weaklySubmajorizedBy_def.mp h n

theorem le_of_forall_le (h : WeaklySubmajorizedBy x y) {b : ℝ} (hb : ∀ i, y i ≤ b) (i : Fin n) :
    x i ≤ b := by
  have hn : 0 < n := Fin.pos i
  have h1 := weaklySubmajorizedBy_def.mp h 1
  simp only [prefixSum_succ hn, prefixSum_zero, zero_add] at h1
  exact (le_decSort_zero x hn i).trans (h1.trans (by rw [decSort_eq_comp_sortDesc]; exact hb _))

theorem smul (h : WeaklySubmajorizedBy x y) {c : ℝ} (hc : 0 ≤ c) :
    WeaklySubmajorizedBy (c • x) (c • y) :=
  weaklySubmajorizedBy_def.mpr fun k ↦ by
    have hmul (v : Fin n → ℝ) : decSort (c • v) = c • decSort v := decSort_const_mul hc v
    rw [hmul, hmul, prefixSum_smul, prefixSum_smul]
    exact mul_le_mul_of_nonneg_left (weaklySubmajorizedBy_def.mp h k) hc

/-- Addition preserves weak submajorization whenever the majorizing tuples are antitone. -/
theorem add_of_antitone (hy₁ : Antitone y₁) (hy₂ : Antitone y₂)
    (h₁ : WeaklySubmajorizedBy x₁ y₁) (h₂ : WeaklySubmajorizedBy x₂ y₂) :
    WeaklySubmajorizedBy (x₁ + x₂) (y₁ + y₂) := weaklySubmajorizedBy_def.mpr fun k ↦ by
  rw [← prefixSum_min k, ← prefixSum_min k (decSort (y₁ + y₂))]
  obtain ⟨S, hScard, hsum⟩ := prefixSum_decSort_eq_sum_card (min_le_right k n) (x₁ + x₂)
  have hy_add : Antitone (y₁ + y₂) := hy₁.add hy₂
  rw [hsum, decSort_eq_self_of_antitone hy_add, prefixSum_add,
    ← decSort_eq_self_of_antitone hy₁, ← decSort_eq_self_of_antitone hy₂]
  simp only [Pi.add_apply, sum_add_distrib]
  exact add_le_add ((hScard ▸ sum_le_prefixSum_decSort x₁ S).trans
      (weaklySubmajorizedBy_def.mp h₁ (min k n)))
    ((hScard ▸ sum_le_prefixSum_decSort x₂ S).trans (weaklySubmajorizedBy_def.mp h₂ (min k n)))

end WeaklySubmajorizedBy

namespace WeaklySupermajorizedBy

theorem refl (x : Fin n → ℝ) : WeaklySupermajorizedBy x x :=
  weaklySupermajorizedBy_def.mpr fun _ ↦ le_rfl

@[trans]
theorem trans (hxy : WeaklySupermajorizedBy x y) (hyz : WeaklySupermajorizedBy y z) :
    WeaklySupermajorizedBy x z :=
  weaklySupermajorizedBy_def.mpr fun k ↦
    (weaklySupermajorizedBy_def.mp hyz k).trans (weaklySupermajorizedBy_def.mp hxy k)

theorem comp_perm_left (h : WeaklySupermajorizedBy x y) (σ : Equiv.Perm (Fin n)) :
    WeaklySupermajorizedBy (x ∘ σ) y := by simpa using h

theorem comp_perm_right (h : WeaklySupermajorizedBy x y) (σ : Equiv.Perm (Fin n)) :
    WeaklySupermajorizedBy x (y ∘ σ) := by simpa using h

theorem of_le (h : y ≤ x) : WeaklySupermajorizedBy x y :=
  weaklySupermajorizedBy_def.mpr fun k ↦ prefixSum_mono k (incSort_mono h)

theorem sum_le (h : WeaklySupermajorizedBy x y) : ∑ i, y i ≤ ∑ i, x i := by
  simpa [prefixSum_of_le le_rfl] using weaklySupermajorizedBy_def.mp h n

theorem le_of_forall_le (h : WeaklySupermajorizedBy x y) {a : ℝ} (ha : ∀ i, a ≤ y i) (i : Fin n) :
    a ≤ x i := by
  have hn : 0 < n := Fin.pos i
  have h1 := weaklySupermajorizedBy_def.mp h 1
  simp only [prefixSum_succ hn, prefixSum_zero, zero_add] at h1
  exact (ha (Tuple.sort y ⟨0, hn⟩)).trans
    (by rw [incSort_def] at h1; exact h1.trans (incSort_zero_le x hn i))

theorem lt_of_forall_lt (h : WeaklySupermajorizedBy x y) {a : ℝ} (ha : ∀ i, a < y i) (i : Fin n) :
    a < x i := by
  have hn : 0 < n := Fin.pos i
  have h1 := weaklySupermajorizedBy_def.mp h 1
  simp only [prefixSum_succ hn, prefixSum_zero, zero_add] at h1
  exact (ha (Tuple.sort y ⟨0, hn⟩)).trans_le
    (by rw [incSort_def] at h1; exact h1.trans (incSort_zero_le x hn i))

theorem smul (h : WeaklySupermajorizedBy x y) {c : ℝ} (hc : 0 ≤ c) :
    WeaklySupermajorizedBy (c • x) (c • y) := by
  rw [weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy] at h ⊢
  simpa [smul_neg] using h.smul hc

/-- Addition preserves weak supermajorization whenever the majorizing tuples are monotone. -/
theorem add_of_monotone (hy₁ : Monotone y₁) (hy₂ : Monotone y₂)
    (h₁ : WeaklySupermajorizedBy x₁ y₁) (h₂ : WeaklySupermajorizedBy x₂ y₂) :
    WeaklySupermajorizedBy (x₁ + x₂) (y₁ + y₂) := by
  rw [weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy, neg_add, neg_add]
  exact WeaklySubmajorizedBy.add_of_antitone hy₁.neg hy₂.neg
    (weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy.mp h₁)
    (weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy.mp h₂)

end WeaklySupermajorizedBy

theorem majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq :
    MajorizedBy x y ↔ WeaklySupermajorizedBy x y ∧ ∑ i, x i = ∑ i, y i := majorizedBy_def

/-- Majorization is equivalently weak submajorization together with equal total sums. -/
theorem majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq :
    MajorizedBy x y ↔ WeaklySubmajorizedBy x y ∧ ∑ i, x i = ∑ i, y i := by
  rw [majorizedBy_def, weaklySupermajorizedBy_def, weaklySubmajorizedBy_def]
  constructor
  · rintro ⟨hsup, hsum⟩; refine ⟨fun k ↦ ?_, hsum⟩
    rw [← prefixSum_min k, ← prefixSum_min k (decSort y)]
    have hx := prefixSum_decSort_add_prefixSum_incSort (min_le_right k n) x
    have hy := prefixSum_decSort_add_prefixSum_incSort (min_le_right k n) y
    linarith [hsup (n - min k n)]
  · rintro ⟨hsub, hsum⟩; refine ⟨fun k ↦ ?_, hsum⟩
    rw [← prefixSum_min k, ← prefixSum_min k (incSort x)]
    have hx := prefixSum_decSort_add_prefixSum_incSort (Nat.sub_le n (min k n)) x
    have hy := prefixSum_decSort_add_prefixSum_incSort (Nat.sub_le n (min k n)) y
    rw [Nat.sub_sub_self (min_le_right k n)] at hx hy
    linarith [hsub (n - min k n)]

/-- Majorization holds iff both weak submajorization and weak supermajorization hold. -/
theorem majorizedBy_iff_weaklySub_and_weaklySuper :
    MajorizedBy x y ↔ WeaklySubmajorizedBy x y ∧ WeaklySupermajorizedBy x y :=
  ⟨fun h ↦ ⟨(majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mp h).1, (majorizedBy_def.mp h).1⟩,
    fun ⟨hsub, hsup⟩ ↦ majorizedBy_def.mpr ⟨hsup, le_antisymm hsub.sum_le hsup.sum_le⟩⟩

namespace MajorizedBy

theorem weaklySupermajorizedBy (h : MajorizedBy x y) : WeaklySupermajorizedBy x y :=
  (majorizedBy_def.mp h).1

theorem weaklySubmajorizedBy (h : MajorizedBy x y) : WeaklySubmajorizedBy x y :=
  (majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mp h).1

theorem sum_eq (h : MajorizedBy x y) : ∑ i, x i = ∑ i, y i := (majorizedBy_def.mp h).2

theorem refl (x : Fin n → ℝ) : MajorizedBy x x :=
  majorizedBy_def.mpr ⟨WeaklySupermajorizedBy.refl x, rfl⟩

@[trans]
theorem trans (hxy : MajorizedBy x y) (hyz : MajorizedBy y z) : MajorizedBy x z :=
  majorizedBy_def.mpr ⟨hxy.weaklySupermajorizedBy.trans hyz.weaklySupermajorizedBy,
    hxy.sum_eq.trans hyz.sum_eq⟩

theorem comp_perm_left (h : MajorizedBy x y) (σ : Equiv.Perm (Fin n)) :
    MajorizedBy (x ∘ σ) y :=
  majorizedBy_def.mpr ⟨h.weaklySupermajorizedBy.comp_perm_left σ,
    (Equiv.sum_comp σ x).trans h.sum_eq⟩

theorem comp_perm_right (h : MajorizedBy x y) (σ : Equiv.Perm (Fin n)) :
    MajorizedBy x (y ∘ σ) :=
  majorizedBy_def.mpr ⟨h.weaklySupermajorizedBy.comp_perm_right σ,
    h.sum_eq.trans (Equiv.sum_comp σ y).symm⟩

theorem neg (h : MajorizedBy x y) : MajorizedBy (-x) (-y) := by
  rw [majorizedBy_iff_weaklySub_and_weaklySuper] at h ⊢
  exact ⟨weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy.mp h.2,
    weaklySubmajorizedBy_iff_neg_weaklySupermajorizedBy.mp h.1⟩

theorem smul (h : MajorizedBy x y) (c : ℝ) : MajorizedBy (c • x) (c • y) := by
  rcases le_total 0 c with hc | hc
  · exact majorizedBy_def.mpr ⟨h.weaklySupermajorizedBy.smul hc,
      by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h.sum_eq]⟩
  · have h' : MajorizedBy ((-c) • (-x)) ((-c) • (-y)) :=
      majorizedBy_def.mpr ⟨h.neg.weaklySupermajorizedBy.smul (neg_nonneg.mpr hc),
        by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h.neg.sum_eq]⟩
    simpa [neg_smul, smul_neg] using h'

theorem add_of_monotone (hy₁ : Monotone y₁) (hy₂ : Monotone y₂)
    (h₁ : MajorizedBy x₁ y₁) (h₂ : MajorizedBy x₂ y₂) : MajorizedBy (x₁ + x₂) (y₁ + y₂) :=
  majorizedBy_def.mpr ⟨h₁.weaklySupermajorizedBy.add_of_monotone hy₁ hy₂ h₂.weaklySupermajorizedBy,
    by simp [sum_add_distrib, h₁.sum_eq, h₂.sum_eq]⟩

theorem add_of_antitone (hy₁ : Antitone y₁) (hy₂ : Antitone y₂)
    (h₁ : MajorizedBy x₁ y₁) (h₂ : MajorizedBy x₂ y₂) : MajorizedBy (x₁ + x₂) (y₁ + y₂) := by
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  exact ⟨h₁.weaklySubmajorizedBy.add_of_antitone hy₁ hy₂ h₂.weaklySubmajorizedBy,
    by simp [sum_add_distrib, h₁.sum_eq, h₂.sum_eq]⟩

/-- **Convex-domain containment under majorization:** if `x ≺ y` and all coordinates of `y` lie in
a convex set `I ⊆ ℝ`, then all coordinates of `x` lie in `I`. -/
theorem mem_of_convex (h : MajorizedBy x y) {I : Set ℝ} (hI : Convex ℝ I)
    (hy : ∀ i, y i ∈ I) (i : Fin n) : x i ∈ I := by
  have hn : 0 < n := Fin.pos i
  have hlo : incSort y ⟨0, hn⟩ ≤ x i := by
    have h1 := weaklySupermajorizedBy_def.mp h.weaklySupermajorizedBy 1
    simp only [prefixSum_succ hn, prefixSum_zero, zero_add] at h1
    exact h1.trans (incSort_zero_le x hn i)
  have hhi : x i ≤ decSort y ⟨0, hn⟩ := by
    have h1 := weaklySubmajorizedBy_def.mp h.weaklySubmajorizedBy 1
    simp only [prefixSum_succ hn, prefixSum_zero, zero_add] at h1
    exact (le_decSort_zero x hn i).trans h1
  exact hI.ordConnected.out (by rw [incSort_def]; exact hy _)
    (by rw [decSort_eq_comp_sortDesc]; exact hy _) ⟨hlo, hhi⟩

end MajorizedBy

/-- Antisymmetry of majorization up to permutation: `x ≺ y ∧ y ≺ x ↔ ∃ σ, x = y ∘ σ`. -/
theorem majorizedBy_antisymm_iff :
    MajorizedBy x y ∧ MajorizedBy y x ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ :=
  ⟨fun ⟨hxy, hyx⟩ ↦ incSort_eq_iff_exists_perm.mp <| eq_of_forall_prefixSum_eq fun k ↦
      le_antisymm (weaklySupermajorizedBy_def.mp hyx.weaklySupermajorizedBy k)
        (weaklySupermajorizedBy_def.mp hxy.weaklySupermajorizedBy k),
    fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨(MajorizedBy.refl y).comp_perm_left σ,
      (MajorizedBy.refl y).comp_perm_right σ⟩⟩

/-- Explicit increasing rearrangement of a 2-tuple. -/
theorem incSort_fin2 (a b : ℝ) : incSort ![a, b] = ![min a b, max a b] := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact incSort_eq_self_of_monotone fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  · rw [min_eq_right hba, max_eq_left hba, ← incSort_comp_perm ![a, b] (Equiv.swap 0 1),
      show ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] by ext i; fin_cases i <;> simp]
    exact incSort_eq_self_of_monotone fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

/-- Explicit decreasing rearrangement of a 2-tuple. -/
theorem decSort_fin2 (a b : ℝ) : decSort ![a, b] = ![max a b, min a b] := by
  rw [decSort_def, incSort_fin2]; ext i; fin_cases i <;> simp

/-- Explicit characterization of weak submajorization on `Fin 2`. -/
theorem weaklySubmajorizedBy_fin2_iff {a b c d : ℝ} :
    WeaklySubmajorizedBy ![a, b] ![c, d] ↔ max a b ≤ max c d ∧ a + b ≤ c + d := by
  rw [weaklySubmajorizedBy_iff_forall_fin, Fin.forall_fin_two, decSort_fin2, decSort_fin2,
    show (Iic (0 : Fin 2)) = {0} by decide, show (Iic (1 : Fin 2)) = univ by decide]
  simp only [sum_singleton, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one,
    max_add_min]

/-- Explicit characterization of weak supermajorization on `Fin 2`. -/
theorem weaklySupermajorizedBy_fin2_iff {a b c d : ℝ} :
    WeaklySupermajorizedBy ![a, b] ![c, d] ↔ min c d ≤ min a b ∧ c + d ≤ a + b := by
  rw [weaklySupermajorizedBy_iff_forall_fin, Fin.forall_fin_two, incSort_fin2, incSort_fin2,
    show (Iic (0 : Fin 2)) = {0} by decide, show (Iic (1 : Fin 2)) = univ by decide]
  simp only [sum_singleton, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one,
    min_add_max]

/-- Explicit characterization of majorization on `Fin 2`. -/
theorem majorizedBy_fin2_iff {a b c d : ℝ} :
    MajorizedBy ![a, b] ![c, d] ↔ min c d ≤ min a b ∧ a + b = c + d := by
  rw [majorizedBy_def, weaklySupermajorizedBy_fin2_iff, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨⟨hmin, _⟩, hsum⟩ ↦ ⟨hmin, hsum⟩, fun ⟨hmin, hsum⟩ ↦ ⟨⟨hmin, hsum.ge⟩, hsum⟩⟩

/-- Interval characterization of majorization on `Fin 2`. -/
theorem majorizedBy_fin2_iff_between {a b c d : ℝ} :
    MajorizedBy ![a, b] ![c, d] ↔ min c d ≤ a ∧ a ≤ max c d ∧ a + b = c + d := by
  rw [majorizedBy_fin2_iff]
  refine ⟨fun ⟨hmin, hsum⟩ ↦ ⟨hmin.trans (min_le_left a b), ?_, hsum⟩,
    fun ⟨hlo, hhi, hsum⟩ ↦ ⟨le_min hlo ?_, hsum⟩⟩ <;> linarith [min_add_max c d, min_le_right a b]

end MajorizationOrders

/-! ### 3. Sorted Robin Hood / $T$-transform chains -/

section SortedTransferChain

variable {n : ℕ}

/-- A single *antitone-preserving Robin Hood step* from `u` to `v`: both `u` and `v` are antitone,
and `v` transfers mass `δ ∈ [0, u i - u j]` from coordinate `i` to a later coordinate `j > i`. -/
def IsAntitoneRobinHoodStep (u v : Fin n → ℝ) : Prop :=
  Antitone u ∧ Antitone v ∧
    ∃ (i j : Fin n) (δ : ℝ), i < j ∧ 0 ≤ δ ∧ δ ≤ u i - u j ∧ v = robinHood u i j δ

@[simp, grind =]
theorem isAntitoneRobinHoodStep_iff {u v : Fin n → ℝ} :
    IsAntitoneRobinHoodStep u v ↔
      Antitone u ∧ Antitone v ∧
        ∃ (i j : Fin n) (δ : ℝ), i < j ∧ 0 ≤ δ ∧ δ ≤ u i - u j ∧ v = robinHood u i j δ := by
  rw [IsAntitoneRobinHoodStep]

/-- A single *monotone-preserving Robin Hood step* from `u` to `v`: both `u` and `v` are monotone,
and `v` transfers mass `δ ∈ [0, u j - u i]` from a larger-indexed coordinate `j` to `i < j`. -/
def IsMonotoneRobinHoodStep (u v : Fin n → ℝ) : Prop :=
  Monotone u ∧ Monotone v ∧
    ∃ (i j : Fin n) (δ : ℝ), i < j ∧ 0 ≤ δ ∧ δ ≤ u j - u i ∧ v = robinHood u j i δ

@[simp, grind =]
theorem isMonotoneRobinHoodStep_iff {u v : Fin n → ℝ} :
    IsMonotoneRobinHoodStep u v ↔
      Monotone u ∧ Monotone v ∧
        ∃ (i j : Fin n) (δ : ℝ), i < j ∧ 0 ≤ δ ∧ δ ≤ u j - u i ∧ v = robinHood u j i δ := by
  rw [IsMonotoneRobinHoodStep]

private lemma robinHood_comp_rev (u : Fin n → ℝ) (i j : Fin n) (δ : ℝ) :
    robinHood u i j δ ∘ Fin.rev = robinHood (u ∘ Fin.rev) i.rev j.rev δ := by
  ext k
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hij' : i.rev ≠ j.rev := Fin.rev_injective.ne hij
    by_cases hki : k = i.rev
    · subst hki; simp [hij, hij']
    · by_cases hkj : k = j.rev
      · subst hkj; simp [hij, hij']
      · have h1 : k.rev ≠ i := fun h ↦ hki (by rw [← h, Fin.rev_rev])
        have h2 : k.rev ≠ j := fun h ↦ hkj (by rw [← h, Fin.rev_rev])
        simp [robinHood_apply_of_ne u h1 h2, robinHood_apply_of_ne (u ∘ Fin.rev) hki hkj]

private lemma robinHood_eq_convex_swap {u : Fin n → ℝ} {i j : Fin n} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ u i - u j) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      robinHood u i j δ = t • u + (1 - t) • (u ∘ Equiv.swap i j) := by
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  rcases (sub_nonneg.mp (hδ.trans hδ')).eq_or_lt with heq | hlt
  · have hδ0 : δ = 0 := le_antisymm (by linarith) hδ
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    ext k; by_cases hki : k = i
    · subst hki; simp [hij, hδ0]
    · by_cases hkj : k = j
      · subst hkj; simp [hij, hδ0]
      · simp [robinHood_apply_of_ne u hki hkj]
  · have hpos : 0 < u i - u j := sub_pos.mpr hlt
    refine ⟨1 - δ / (u i - u j),
      ⟨sub_nonneg.mpr (div_le_one_of_le₀ hδ' hpos.le),
        sub_le_self 1 (div_nonneg hδ hpos.le)⟩, ?_⟩
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, comp_apply]
    by_cases hki : k = i
    · subst hki; rw [robinHood_apply_left u hij, Equiv.swap_apply_left]; field_simp; ring
    · by_cases hkj : k = j
      · subst hkj; rw [robinHood_apply_right u hij, Equiv.swap_apply_right]; field_simp; ring
      · rw [robinHood_apply_of_ne u hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]; ring

theorem isAntitoneRobinHoodStep_iff_monotone_rev {u v : Fin n → ℝ} :
    IsAntitoneRobinHoodStep u v ↔ IsMonotoneRobinHoodStep (u ∘ Fin.rev) (v ∘ Fin.rev) := by
  rw [isAntitoneRobinHoodStep_iff, isMonotoneRobinHoodStep_iff]
  constructor
  · rintro ⟨hu, hv, i, j, δ, hij, hδ, hδ', rfl⟩
    exact ⟨hu.comp Fin.rev_anti, hv.comp Fin.rev_anti, j.rev, i.rev, δ,
      Fin.rev_lt_rev.mpr hij, hδ, by simpa using hδ', robinHood_comp_rev u i j δ⟩
  · rintro ⟨hu, hv, i, j, δ, hij, hδ, hδ', hrev⟩
    refine ⟨by rw [← comp_rev_rev u]; exact hu.comp_antitone Fin.rev_anti,
      by rw [← comp_rev_rev v]; exact hv.comp_antitone Fin.rev_anti,
      j.rev, i.rev, δ, Fin.rev_lt_rev.mpr hij, hδ, by simpa using hδ', ?_⟩
    rw [← comp_rev_rev v, hrev, robinHood_comp_rev, comp_rev_rev]

/-- Every antitone Robin Hood step is a classical $T$-transform convex combination with a swap. -/
theorem IsAntitoneRobinHoodStep.exists_convex_swap {u v : Fin n → ℝ}
    (h : IsAntitoneRobinHoodStep u v) :
    ∃ (i j : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
      v = t • u + (1 - t) • (u ∘ Equiv.swap i j) := by
  rcases isAntitoneRobinHoodStep_iff.mp h with ⟨_, _, i, j, δ, _, hδ, hδ', rfl⟩
  obtain ⟨t, ht, hv⟩ := robinHood_eq_convex_swap hδ hδ'
  exact ⟨i, j, t, ht, hv⟩

/-- Every monotone Robin Hood step is a classical $T$-transform convex combination with a swap. -/
theorem IsMonotoneRobinHoodStep.exists_convex_swap {u v : Fin n → ℝ}
    (h : IsMonotoneRobinHoodStep u v) :
    ∃ (i j : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
      v = t • u + (1 - t) • (u ∘ Equiv.swap i j) := by
  rcases isMonotoneRobinHoodStep_iff.mp h with ⟨_, _, i, j, δ, _, hδ, hδ', rfl⟩
  obtain ⟨t, ht, hv⟩ := robinHood_eq_convex_swap hδ hδ'
  exact ⟨i, j, t, ht, by rwa [Equiv.swap_comm]⟩

theorem IsAntitoneRobinHoodStep.majorizedBy {u v : Fin n → ℝ}
    (h : IsAntitoneRobinHoodStep u v) : MajorizedBy v u := by
  rcases isAntitoneRobinHoodStep_iff.mp h with ⟨hu, hv, i, j, δ, hij, hδ, _, rfl⟩
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, sum_robinHood u i j δ⟩
  rw [decSort_eq_self_of_antitone hv, decSort_eq_self_of_antitone hu, prefixSum_robinHood]
  by_cases hik : (i : ℕ) < k <;> by_cases hjk : (j : ℕ) < k
  · simp [hik, hjk]
  · simp only [hik, hjk, ↓reduceIte, add_zero]; linarith
  · exact absurd ((Fin.lt_def.mp hij).trans hjk) hik
  · simp [hik, hjk]

theorem IsMonotoneRobinHoodStep.majorizedBy {u v : Fin n → ℝ}
    (h : IsMonotoneRobinHoodStep u v) : MajorizedBy v u := by
  have hanti : IsAntitoneRobinHoodStep (u ∘ Fin.rev) (v ∘ Fin.rev) := by
    rw [isAntitoneRobinHoodStep_iff_monotone_rev, comp_rev_rev, comp_rev_rev]; exact h
  have hmaj := (hanti.majorizedBy.comp_perm_left Fin.revPerm).comp_perm_right Fin.revPerm
  have hrev (w : Fin n → ℝ) : (w ∘ Fin.rev) ∘ Fin.revPerm = w := by ext k; simp
  rwa [hrev v, hrev u] at hmaj

private theorem antitone_robinHood_of_mid_eq {y d : Fin n → ℝ} {j k : Fin n} {δ : ℝ}
    (hd : Antitone d) (hy : Antitone y) (hjk : j < k) (hδ : 0 ≤ δ) (hδj : δ ≤ y j - d j)
    (hδk : δ ≤ d k - y k) (hmid : ∀ i : Fin n, j < i → i < k → y i = d i) :
    Antitone (robinHood y j k δ) := by
  intro a b hab
  have hne : j ≠ k := hjk.ne
  have hjk_le : y k + δ ≤ y j - δ := by linarith [hd hjk.le]
  by_cases haj : a = j
  · subst a
    by_cases hbj : b = j
    · subst b; exact le_rfl
    · by_cases hbk : b = k
      · subst b; rwa [robinHood_apply_left y hne, robinHood_apply_right y hne]
      · rw [robinHood_apply_of_ne y hbj hbk, robinHood_apply_left y hne]
        rcases lt_or_gt_of_ne hbk with hbk' | hkb
        · rw [hmid b (lt_of_le_of_ne hab (Ne.symm hbj)) hbk']; linarith [hd hab]
        · linarith [hy hkb.le]
  · by_cases hak : a = k
    · subst a
      by_cases hbj : b = j
      · subst b; exact absurd (hab.trans_lt hjk) (lt_irrefl _)
      · by_cases hbk : b = k
        · subst b; exact le_rfl
        · rw [robinHood_apply_of_ne y hbj hbk, robinHood_apply_right y hne]; linarith [hy hab]
    · rw [robinHood_apply_of_ne y haj hak]
      by_cases hbj : b = j
      · subst b; rw [robinHood_apply_left y hne]; linarith [hy hab]
      · by_cases hbk : b = k
        · subst b; rw [robinHood_apply_right y hne]
          rcases lt_or_gt_of_ne haj with haj' | hja
          · linarith [hy haj'.le]
          · rw [hmid a hja (lt_of_le_of_ne hab hak)]; linarith [hd hab]
        · rw [robinHood_apply_of_ne y hbj hbk]; exact hy hab

private theorem exists_antitone_robinHood_step_card_lt {y d : Fin n → ℝ}
    (hd : Antitone d) (hy : Antitone y) (hle : ∀ k, prefixSum k d ≤ prefixSum k y)
    (hsum : ∑ i, d i = ∑ i, y i) (hne : y ≠ d) :
    ∃ y' : Fin n → ℝ, IsAntitoneRobinHoodStep y y' ∧
      #{i : Fin n | y' i ≠ d i} < #{i : Fin n | y i ≠ d i} ∧
      (∀ l, prefixSum l d ≤ prefixSum l y') ∧ ∑ i, d i = ∑ i, y' i := by
  set P : Finset (Fin n) := univ.filter fun i : Fin n ↦ y i < d i
  have hP : P.Nonempty := by
    by_contra hPe
    have hge : ∀ i, d i ≤ y i := fun i ↦ by
      by_contra hlt; exact hPe ⟨i, by simp [P, not_le.mp hlt]⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    linarith [sum_lt_sum (fun m _ ↦ hge m) ⟨i, mem_univ _, lt_of_le_of_ne (hge i) hi.symm⟩]
  set k := P.min' hP
  have hk : y k < d k := (mem_filter.mp (P.min'_mem hP)).2
  have hbefore : ∀ i : Fin n, i < k → d i ≤ y i := fun i hik ↦ by
    by_contra hlt; exact not_le.mpr hik (P.min'_le i (by simp [P, not_le.mp hlt]))
  set Q : Finset (Fin n) := univ.filter fun i : Fin n ↦ i < k ∧ d i < y i
  have hQ : Q.Nonempty := by
    by_contra hQe
    have heq : ∀ i : Fin n, i < k → y i = d i := fun i hik ↦
      le_antisymm (by by_contra hlt; exact hQe ⟨i, by simp [Q, hik, not_le.mp hlt]⟩)
        (hbefore i hik)
    have hk1 := hle (k.val + 1)
    rw [prefixSum_succ k.isLt, prefixSum_succ k.isLt,
      prefixSum_congr fun i hi ↦ (heq i (Fin.lt_def.mpr hi)).symm] at hk1
    linarith
  set j := Q.max' hQ
  have hj_mem : j < k ∧ d j < y j := (mem_filter.mp (Q.max'_mem hQ)).2
  have hjk : j < k := hj_mem.1
  have hj : d j < y j := hj_mem.2
  have hmid : ∀ i : Fin n, j < i → i < k → y i = d i := fun i hji hik ↦
    le_antisymm
      (by by_contra hlt; exact not_le.mpr hji (Q.le_max' i (by simp [Q, hik, not_le.mp hlt])))
      (hbefore i hik)
  set δ := min (y j - d j) (d k - y k)
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hj) (sub_pos.mpr hk)
  refine ⟨robinHood y j k δ,
    isAntitoneRobinHoodStep_iff.mpr ⟨hy, antitone_robinHood_of_mid_eq hd hy hjk hδpos.le
      (min_le_left _ _) (min_le_right _ _) hmid, j, k, δ, hjk, hδpos.le,
      by linarith [hd hjk.le, min_le_left (y j - d j) (d k - y k),
        min_le_right (y j - d j) (d k - y k)], rfl⟩,
    card_lt_card ((ssubset_iff_of_subset fun i hi ↦ ?_).mpr ?_), fun l ↦ ?_, by simpa using hsum⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    by_cases hij : i = j
    · exact hij ▸ hj.ne'
    · by_cases hik : i = k
      · exact hik ▸ hk.ne
      · rwa [robinHood_apply_of_ne y hij hik] at hi
  · rcases min_choice (y j - d j) (d k - y k) with hmin | hmin
    · exact ⟨j, by simpa using hj.ne', by simp [robinHood_apply_left y hjk.ne, δ, hmin]⟩
    · refine ⟨k, by simpa using hk.ne, ?_⟩
      simp only [mem_filter, mem_univ, true_and, not_not, robinHood_apply_right y hjk.ne,
        δ, hmin]; ring
  · rw [prefixSum_robinHood]
    by_cases hkl : (k : ℕ) < l
    · simpa [hkl, (Fin.lt_def.mp hjk).trans hkl] using hle l
    · by_cases hjl : (j : ℕ) < l
      · have hgap : y j - d j ≤ prefixSum l y - prefixSum l d := by
          rw [prefixSum_def, prefixSum_def, ← sum_sub_distrib]
          refine single_le_sum (f := fun i ↦ y i - d i) (fun i hi ↦ ?_) (by simpa using hjl)
          exact sub_nonneg.mpr (hbefore i (Fin.lt_def.mpr (by
            have := (mem_filter.mp hi).2; omega)))
        simp only [hjl, hkl, ↓reduceIte, add_zero]
        linarith [min_le_left (y j - d j) (d k - y k)]
      · simpa [hjl, hkl] using hle l

private theorem card_ne_ge_two_of_sum_eq {y d : Fin n → ℝ} (hsum : ∑ i, d i = ∑ i, y i)
    (hne : y ≠ d) : 2 ≤ #{i : Fin n | y i ≠ d i} := by
  set D : Finset (Fin n) := univ.filter fun i : Fin n ↦ y i ≠ d i
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hpos : 0 < D.card := card_pos.mpr ⟨i₀, by simp [D, hi₀]⟩
  by_contra hlt
  obtain ⟨j, hj⟩ := card_eq_one.mp (by omega : D.card = 1)
  have hsum_eq : ∑ i ∈ univ.erase j, y i = ∑ i ∈ univ.erase j, d i :=
    sum_congr rfl fun i hi ↦ by
      by_contra hne'
      exact (mem_erase.mp hi).1 (mem_singleton.mp (hj ▸ show i ∈ D by simp [D, hne']))
  have hy_split := add_sum_erase univ y (mem_univ j)
  have hd_split := add_sum_erase univ d (mem_univ j)
  exact (mem_filter.mp (hj ▸ mem_singleton_self j : j ∈ D)).2 (by linarith)

private theorem exists_antitone_robinHood_chain_aux :
    ∀ c : ℕ, ∀ {y d : Fin n → ℝ},
      #{i : Fin n | y i ≠ d i} = c → Antitone d → Antitone y →
      (∀ k, prefixSum k d ≤ prefixSum k y) → ∑ i, d i = ∑ i, y i →
      ∃ (m : ℕ) (u : Fin (m + 1) → Fin n → ℝ),
        (c = 0 → m = 0) ∧ (0 < c → m ≤ c - 1) ∧
        u 0 = y ∧ u (Fin.last m) = d ∧ (∀ k, Antitone (u k)) ∧
        (∀ k : Fin m, IsAntitoneRobinHoodStep (u k.castSucc) (u k.succ)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro y d hc hd hy hle hsum
    rcases eq_or_ne y d with rfl | hne
    · exact ⟨0, fun _ ↦ y, fun _ ↦ rfl, fun h ↦ by simp [← hc] at h, rfl, rfl, fun _ ↦ hy,
        fun k ↦ Fin.elim0 k⟩
    · have hc2 : 2 ≤ c := hc ▸ card_ne_ge_two_of_sum_eq hsum hne
      obtain ⟨y', hstep, hcard', hle', hsum'⟩ :=
        exists_antitone_robinHood_step_card_lt hd hy hle hsum hne
      set c' := #{i : Fin n | y' i ≠ d i}
      obtain ⟨m', u', hm'0, hm'pos, hu'0, hu'last, hu'anti, hu'step⟩ :=
        ih c' (hc ▸ hcard') rfl hd (isAntitoneRobinHoodStep_iff.mp hstep).2.1 hle' hsum'
      refine ⟨m' + 1, Fin.cons y u', fun h0 ↦ by omega, fun _ ↦ ?_, rfl, ?_,
        Fin.cases hy hu'anti, fun k ↦ Fin.cases (by simpa [hu'0] using hstep)
          (fun k' ↦ by simpa using hu'step k') k⟩
      · rcases Nat.eq_zero_or_pos c' with hc'0 | hc'pos
        · rw [hm'0 hc'0]; omega
        · have := hm'pos hc'pos; omega
      · rw [← Fin.succ_last, Fin.cons_succ]; exact hu'last

/-- **Sorted antitone Robin Hood / $T$-transform chain (Marshall–Olkin sorted transfer theorem):**
if `x` and `y` are antitone and `x ≺ y`, there exists a chain of length `m ≤ n` (with `m < n`
whenever `0 < n`) of antitone vectors starting at `y` and ending at `x` whose consecutive steps
are antitone-preserving Robin Hood transfers. -/
theorem exists_antitone_robinHood_chain_of_majorizedBy {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) (hxy : MajorizedBy x y) :
    ∃ (m : ℕ) (u : Fin (m + 1) → Fin n → ℝ),
      m ≤ n ∧ (0 < n → m < n) ∧ u 0 = y ∧ u (Fin.last m) = x ∧
      (∀ k, Antitone (u k)) ∧
      (∀ k : Fin m, IsAntitoneRobinHoodStep (u k.castSucc) (u k.succ)) := by
  have hle : ∀ k, prefixSum k x ≤ prefixSum k y := fun k ↦ by
    simpa [decSort_eq_self_of_antitone hx, decSort_eq_self_of_antitone hy] using
      weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy k
  set c := #{i : Fin n | y i ≠ x i}
  have hc_le : c ≤ n := by simpa [c] using card_le_univ (univ.filter fun i : Fin n ↦ y i ≠ x i)
  obtain ⟨m, u, hm0, hmpos, hu0, hulast, huanti, hustep⟩ :=
    exists_antitone_robinHood_chain_aux c rfl hx hy hle hxy.sum_eq
  refine ⟨m, u, ?_, fun hn ↦ ?_, hu0, hulast, huanti, hustep⟩
  · rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · rw [hm0 hc0]; exact Nat.zero_le n
    · have := hmpos hcpos; omega
  · rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · rw [hm0 hc0]; exact hn
    · have := hmpos hcpos; omega

/-- **Sorted monotone Robin Hood / $T$-transform chain (Marshall–Olkin sorted transfer theorem):**
if `x` and `y` are monotone and `x ≺ y`, there exists a chain of length `m ≤ n` (with `m < n`
whenever `0 < n`) of monotone vectors starting at `y` and ending at `x` whose consecutive steps
are monotone-preserving Robin Hood transfers. -/
theorem exists_monotone_robinHood_chain_of_majorizedBy {x y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hxy : MajorizedBy x y) :
    ∃ (m : ℕ) (u : Fin (m + 1) → Fin n → ℝ),
      m ≤ n ∧ (0 < n → m < n) ∧ u 0 = y ∧ u (Fin.last m) = x ∧
      (∀ k, Monotone (u k)) ∧
      (∀ k : Fin m, IsMonotoneRobinHoodStep (u k.castSucc) (u k.succ)) := by
  obtain ⟨m, v, hmn, hmlt, hv0, hvlast, hvanti, hvstep⟩ :=
    exists_antitone_robinHood_chain_of_majorizedBy (hx.comp_antitone Fin.rev_anti)
      (hy.comp_antitone Fin.rev_anti) ((hxy.comp_perm_left Fin.revPerm).comp_perm_right Fin.revPerm)
  refine ⟨m, fun k ↦ v k ∘ Fin.rev, hmn, hmlt, by dsimp only; rw [hv0, comp_rev_rev],
    by dsimp only; rw [hvlast, comp_rev_rev], fun k ↦ (hvanti k).comp Fin.rev_anti,
    fun k ↦ isAntitoneRobinHoodStep_iff_monotone_rev.mp (hvstep k)⟩

/-- Ascending monotone chain from `x` to `y`: `φ 0 = x`, `φ (Fin.last m) = y`, every `φ k` is
monotone, and each `φ k.castSucc` is obtained from `φ k.succ` by a monotone-preserving Robin Hood
step (in particular `φ k.castSucc ≺ φ k.succ`). -/
theorem exists_monotone_ascending_chain_of_majorizedBy {x y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hxy : MajorizedBy x y) :
    ∃ (m : ℕ) (φ : Fin (m + 1) → Fin n → ℝ),
      m ≤ n ∧ (0 < n → m < n) ∧ φ 0 = x ∧ φ (Fin.last m) = y ∧
      (∀ k, Monotone (φ k)) ∧
      (∀ k : Fin m, MajorizedBy (φ k.castSucc) (φ k.succ) ∧
        IsMonotoneRobinHoodStep (φ k.succ) (φ k.castSucc)) := by
  obtain ⟨m, u, hmn, hmlt, hu0, hulast, humono, hustep⟩ :=
    exists_monotone_robinHood_chain_of_majorizedBy hx hy hxy
  refine ⟨m, fun k ↦ u k.rev, hmn, hmlt, by simpa using hulast, by simpa using hu0,
    fun k ↦ humono k.rev, fun k ↦ ?_⟩
  have hcast : k.castSucc.rev = k.rev.succ := by ext; simp; omega
  have hsucc : k.succ.rev = k.rev.castSucc := by ext; simp
  dsimp only; rw [hcast, hsucc]
  exact ⟨(hustep k.rev).majorizedBy, hustep k.rev⟩

end SortedTransferChain

/-! ### 4. Weak-to-strong bridge and convex/concave transfer -/

section ConvexTransfer

variable {n : ℕ}

private theorem exists_antitone_ge_majorizedBy_aux :
    ∀ r : ℕ, ∀ {x y : Fin n → ℝ},
      (n + 1) - #{k ∈ range (n + 1) | prefixSum k x = prefixSum k y} = r →
      Antitone x → Antitone y → (∀ k, prefixSum k x ≤ prefixSum k y) →
      ∃ u : Fin n → ℝ, Antitone u ∧ x ≤ u ∧ MajorizedBy u y := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro x y hr hx hy hle
    rcases (hle n).eq_or_lt with hsum | hlt
    · refine ⟨x, hx, le_rfl, ?_⟩
      rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_def]
      refine ⟨fun k ↦ ?_, by simpa [prefixSum_of_le le_rfl] using hsum⟩
      simpa [decSort_eq_self_of_antitone hx, decSort_eq_self_of_antitone hy] using hle k
    · set E : Finset ℕ := (range (n + 1)).filter fun k ↦ prefixSum k x = prefixSum k y
      set j := E.max' ⟨0, by simp [E]⟩
      have hj_mem : j ∈ range (n + 1) ∧ prefixSum j x = prefixSum j y := by
        simpa [E] using E.max'_mem ⟨0, by simp [E]⟩
      have hj_lt : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj_mem.1))
        fun h ↦ hlt.ne (by simpa only [h] using hj_mem.2)
      have hstrict : ∀ k, j < k → k ≤ n → prefixSum k x < prefixSum k y := fun k hjk hkn ↦
        lt_of_le_of_ne (hle k) fun heq ↦
          not_le.mpr hjk (E.le_max' k (by simp [E, Nat.lt_succ_of_le hkn, heq]))
      obtain ⟨k₀, hk₀I, hk₀min⟩ := (Icc (j + 1) n).exists_min_image
        (fun k ↦ prefixSum k y - prefixSum k x) ⟨n, mem_Icc.mpr ⟨hj_lt, le_rfl⟩⟩
      set ε := prefixSum k₀ y - prefixSum k₀ x
      have hk₀ := mem_Icc.mp hk₀I
      have hε_pos : 0 < ε := sub_pos.mpr (hstrict k₀ (by omega) hk₀.2)
      have hε_le : ∀ k, j < k → k ≤ n → ε ≤ prefixSum k y - prefixSum k x := fun k hjk hkn ↦
        hk₀min k (mem_Icc.mpr ⟨by omega, hkn⟩)
      have hε_le_j : ε ≤ y ⟨j, hj_lt⟩ - x ⟨j, hj_lt⟩ := by
        have h1 := hε_le (j + 1) (Nat.lt_succ_self j) hj_lt
        rw [prefixSum_succ hj_lt, prefixSum_succ hj_lt, hj_mem.2] at h1; linarith
      set jFin : Fin n := ⟨j, hj_lt⟩
      set x' : Fin n → ℝ := update x jFin (x jFin + ε)
      have hxx' : x ≤ x' := fun i ↦ by
        by_cases hij : i = jFin
        · subst hij; simp [x', hε_pos.le]
        · simp [x', update_of_ne hij]
      have hx'_anti : Antitone x' := fun a b hab ↦ by
        by_cases ha : a = jFin
        · subst ha; by_cases hb : b = jFin
          · subst hb; exact le_rfl
          · simp only [x', update_self, update_of_ne hb]; linarith [hx hab]
        · by_cases hb : b = jFin
          · subst hb
            have haj : (a : ℕ) < j := lt_of_le_of_ne hab (fun h ↦ ha (Fin.ext h))
            have hj1 : j - 1 < n := by omega
            have hprev_le : y ⟨j - 1, hj1⟩ ≤ x ⟨j - 1, hj1⟩ := by
              have h1 := hle (j - 1)
              have hpsx := prefixSum_succ hj1 x; have hpsy := prefixSum_succ hj1 y
              rw [Nat.sub_add_cancel (by omega : 0 < j)] at hpsx hpsy; linarith [hj_mem.2]
            have hy_step : y jFin ≤ y ⟨j - 1, hj1⟩ := hy (Fin.le_def.mpr (by simp [jFin]))
            simp only [x', update_self, update_of_ne ha]
            linarith [hx (Fin.le_def.mpr (show (a : ℕ) ≤ (⟨j - 1, hj1⟩ : Fin n).val by
              change (a : ℕ) ≤ j - 1; omega))]
          · simp only [x', update_of_ne ha, update_of_ne hb]; exact hx hab
      have hps_x' : ∀ k, prefixSum k x' = prefixSum k x + if j < k then ε else 0 := fun k ↦ by
        rw [prefixSum_def, prefixSum_def]
        by_cases hjk : j < k
        · have hjmem : jFin ∈ univ.filter (fun i : Fin n ↦ i.val < k) := by simp [jFin, hjk]
          rw [← add_sum_erase _ _ hjmem, ← add_sum_erase _ _ hjmem]
          have hrest : ∑ i ∈ (univ.filter fun i : Fin n ↦ i.val < k).erase jFin, x' i =
              ∑ i ∈ (univ.filter fun i : Fin n ↦ i.val < k).erase jFin, x i :=
            sum_congr rfl fun i hi ↦ update_of_ne (mem_erase.mp hi).1 _ _
          simp only [x', update_self, hrest, hjk, ↓reduceIte]; ring
        · simp only [hjk, ↓reduceIte, add_zero]
          refine sum_congr rfl fun i hi ↦ update_of_ne (fun h ↦ ?_) _ _
          have hik : i.val < k := (mem_filter.mp hi).2; subst h; exact hjk hik
      have hle' : ∀ k, prefixSum k x' ≤ prefixSum k y := fun k ↦ by
        rw [← prefixSum_min k, ← prefixSum_min k y, hps_x']
        by_cases hjm : j < min k n
        · simp only [hjm, ↓reduceIte]; linarith [hε_le (min k n) hjm (min_le_right k n)]
        · simp only [hjm, ↓reduceIte, add_zero]; exact hle (min k n)
      set E' : Finset ℕ := (range (n + 1)).filter fun k ↦ prefixSum k x' = prefixSum k y
      have hcard_lt : E.card < E'.card := by
        refine card_lt_card ((ssubset_iff_of_subset fun k hk ↦ ?_).mpr ⟨k₀, ?_, fun hk₀E ↦
          absurd (E.le_max' k₀ hk₀E) (by omega)⟩)
        · have hk_le : k ≤ j := E.le_max' k hk
          simp only [E', mem_filter, hps_x', not_lt.mpr hk_le, ↓reduceIte, add_zero]
          exact mem_filter.mp hk
        · simp only [E', mem_filter, mem_range, hps_x', ε, show j < k₀ by omega, ↓reduceIte]
          exact ⟨by omega, by ring⟩
      have hE'_le : E'.card ≤ n + 1 := by
        simpa [card_range] using card_le_card (filter_subset _ (range (n + 1)))
      obtain ⟨u, hu_anti, hx'u, huy⟩ := ih ((n + 1) - E'.card) (by omega) rfl hx'_anti hy hle'
      exact ⟨u, hu_anti, hxx'.trans hx'u, huy⟩

/-- **Weak-to-strong submajorization bridge:**
`x ≺_w y` implies there exists `u` with `x ≤ u` coordinatewise and `u ≺ y`. -/
theorem WeaklySubmajorizedBy.exists_le_majorizedBy {x y : Fin n → ℝ}
    (h : WeaklySubmajorizedBy x y) : ∃ u : Fin n → ℝ, x ≤ u ∧ MajorizedBy u y := by
  obtain ⟨v, _, hxv, hvy⟩ := exists_antitone_ge_majorizedBy_aux _ rfl (decSort_antitone x)
    (decSort_antitone y) (weaklySubmajorizedBy_def.mp h)
  set σ := Tuple.sortDesc x
  refine ⟨v ∘ σ.symm, fun i ↦ by simpa [decSort_eq_comp_sortDesc, σ] using hxv (σ.symm i), ?_⟩
  have h2 := (hvy.comp_perm_left σ.symm).comp_perm_right (Tuple.sortDesc y).symm
  have hy : decSort y ∘ (Tuple.sortDesc y).symm = y := by ext i; simp [decSort_eq_comp_sortDesc]
  rwa [hy] at h2

/-- **Weak-to-strong supermajorization bridge:**
`x ≺^w y` implies there exists `u` with `u ≤ x` coordinatewise and `u ≺ y`. -/
theorem WeaklySupermajorizedBy.exists_ge_majorizedBy {x y : Fin n → ℝ}
    (h : WeaklySupermajorizedBy x y) : ∃ u : Fin n → ℝ, u ≤ x ∧ MajorizedBy u y := by
  obtain ⟨v, hxv, hvy⟩ :=
    (weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy.mp h).exists_le_majorizedBy
  exact ⟨-v, fun i ↦ neg_le.mp (hxv i), by simpa using hvy.neg⟩

/-- **Convex transfer for majorization:** if `x ≺ y` and `f` is convex on a set `I` containing all
coordinates of `y`, then `f ∘ x ≺_w f ∘ y`. -/
theorem MajorizedBy.weaklySubmajorizedBy_comp_convexOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : MajorizedBy x y) (hf : ConvexOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    WeaklySubmajorizedBy (f ∘ x) (f ∘ y) := weaklySubmajorizedBy_def.mpr fun k ↦ by
  rw [← prefixSum_min k, ← prefixSum_min k (decSort (f ∘ y))]
  set m := min k n
  set K : Set (Fin n → ℝ) := {u | (∀ i, u i ∈ I) ∧ ∀ S : Finset (Fin n), S.card = m →
    ∑ i ∈ S, f (u i) ≤ prefixSum m (decSort (f ∘ y))}
  have hKconv : Convex ℝ K := fun u hu v hv a b ha hb hab ↦
    ⟨fun i ↦ hf.1 (hu.1 i) (hv.1 i) ha hb hab, fun S hS ↦ calc
      ∑ i ∈ S, f ((a • u + b • v) i)
          ≤ ∑ i ∈ S, (a * f (u i) + b * f (v i)) :=
            sum_le_sum fun i _ ↦ hf.2 (hu.1 i) (hv.1 i) ha hb hab
      _ = a * (∑ i ∈ S, f (u i)) + b * (∑ i ∈ S, f (v i)) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ a * prefixSum m (decSort (f ∘ y)) + b * prefixSum m (decSort (f ∘ y)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hu.2 S hS) ha)
              (mul_le_mul_of_nonneg_left (hv.2 S hS) hb)
      _ = prefixSum m (decSort (f ∘ y)) := by rw [← add_mul, hab, one_mul]⟩
  have hKperm (u : Fin n → ℝ) (hu : u ∈ K) (σ : Equiv.Perm (Fin n)) : u ∘ σ ∈ K :=
    ⟨fun i ↦ hu.1 (σ i), fun S hS ↦ by
      rw [show ∑ i ∈ S, f ((u ∘ σ) i) = ∑ j ∈ S.map σ.toEmbedding, f (u j) from
        (sum_map S σ.toEmbedding (f ∘ u)).symm]
      exact hu.2 _ (by rw [card_map, hS])⟩
  have hyK : decSort y ∈ K := ⟨fun i ↦ by rw [decSort_eq_comp_sortDesc]; exact hy _, fun S hS ↦ by
    have hperm : decSort (f ∘ decSort y) = decSort (f ∘ y) := by
      rw [decSort_eq_comp_sortDesc y, ← Function.comp_assoc, decSort_comp_perm]
    simpa only [comp_apply, hS, hperm] using sum_le_prefixSum_decSort (f ∘ decSort y) S⟩
  have hxK : decSort x ∈ K := mem_of_prefixSum_le_of_sum_eq
    (fun u hu i j δ hδ hδ' ↦ hKconv.robinHood_mem hu (hKperm u hu (Equiv.swap i j)) hδ hδ')
    hyK (decSort_antitone x) (weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy)
    (by simp [hxy.sum_eq])
  obtain ⟨S, hScard, hps⟩ := prefixSum_decSort_eq_sum_card (min_le_right k n) (f ∘ decSort x)
  have hperm : decSort (f ∘ decSort x) = decSort (f ∘ x) := by
    rw [decSort_eq_comp_sortDesc x, ← Function.comp_assoc, decSort_comp_perm]
  rw [← hperm, hps]
  exact hxK.2 S hScard

/-- **Concave transfer for majorization:** if `x ≺ y` and `f` is concave on a set `I` containing
all coordinates of `y`, then `f ∘ x ≺^w f ∘ y`. -/
theorem MajorizedBy.weaklySupermajorizedBy_comp_concaveOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : MajorizedBy x y) (hf : ConcaveOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    WeaklySupermajorizedBy (f ∘ x) (f ∘ y) := by
  rw [weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy]
  exact hxy.weaklySubmajorizedBy_comp_convexOn hf.neg hy

/-- **Karamata's inequality for convex functions on arbitrary convex intervals.** -/
theorem MajorizedBy.sum_comp_le_of_convexOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : MajorizedBy x y) (hf : ConvexOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    ∑ i, f (x i) ≤ ∑ i, f (y i) :=
  (hxy.weaklySubmajorizedBy_comp_convexOn hf hy).sum_le

/-- **Karamata's inequality for concave functions on arbitrary convex intervals.** -/
theorem MajorizedBy.sum_comp_ge_of_concaveOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : MajorizedBy x y) (hf : ConcaveOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    ∑ i, f (y i) ≤ ∑ i, f (x i) :=
  (hxy.weaklySupermajorizedBy_comp_concaveOn hf hy).sum_le

/-- **Monotone convex transfer for weak submajorization:** if `x ≺_w y` and `f` is convex and
nondecreasing on a set `I` containing all coordinates of `x` and `y`, then `f ∘ x ≺_w f ∘ y`. -/
theorem WeaklySubmajorizedBy.comp_convexOn_mono {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : WeaklySubmajorizedBy x y) (hf : ConvexOn ℝ I f) (hf_mono : MonotoneOn f I)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) :
    WeaklySubmajorizedBy (f ∘ x) (f ∘ y) := by
  obtain ⟨u, hxu, huy⟩ := hxy.exists_le_majorizedBy
  have hu : ∀ i, u i ∈ I := huy.mem_of_convex hf.1 hy
  exact (WeaklySubmajorizedBy.of_le fun i ↦ hf_mono (hx i) (hu i) (hxu i)).trans
    (huy.weaklySubmajorizedBy_comp_convexOn hf hy)

/-- **Monotone concave transfer for weak supermajorization:** if `x ≺^w y` and `f` is concave and
nondecreasing on a set `I` containing all coordinates of `x` and `y`, then `f ∘ x ≺^w f ∘ y`. -/
theorem WeaklySupermajorizedBy.comp_concaveOn_mono {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : WeaklySupermajorizedBy x y) (hf : ConcaveOn ℝ I f) (hf_mono : MonotoneOn f I)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) :
    WeaklySupermajorizedBy (f ∘ x) (f ∘ y) := by
  obtain ⟨u, hux, huy⟩ := hxy.exists_ge_majorizedBy
  have hu : ∀ i, u i ∈ I := huy.mem_of_convex hf.1 hy
  exact (WeaklySupermajorizedBy.of_le fun i ↦ hf_mono (hu i) (hx i) (hux i)).trans
    (huy.weaklySupermajorizedBy_comp_concaveOn hf hy)

/-- **Logarithmic transfer for weak supermajorization:** if `x ≺^w y` and every coordinate of `y`
is positive, then every coordinate of `x` is positive and `log ∘ x ≺^w log ∘ y`. -/
theorem WeaklySupermajorizedBy.log_comp {x y : Fin n → ℝ}
    (hxy : WeaklySupermajorizedBy x y) (hy : ∀ i, 0 < y i) :
    WeaklySupermajorizedBy (Real.log ∘ x) (Real.log ∘ y) :=
  hxy.comp_concaveOn_mono strictConcaveOn_log_Ioi.concaveOn Real.strictMonoOn_log.monotoneOn
    (fun i ↦ hxy.lt_of_forall_lt hy i) hy

/-- **Logarithmic transfer for majorization:** if `x ≺ y` and every coordinate of `y` is positive,
then `log ∘ x ≺^w log ∘ y`. -/
theorem MajorizedBy.weaklySupermajorizedBy_log_comp {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hy : ∀ i, 0 < y i) :
    WeaklySupermajorizedBy (Real.log ∘ x) (Real.log ∘ y) :=
  hxy.weaklySupermajorizedBy.log_comp hy

end ConvexTransfer

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- `WeaklySubmajorizedBy` is strictly weaker than `MajorizedBy` and does not imply
`WeaklySupermajorizedBy`: `![0, 0] ≺_w ![1, 1]` holds while both `≺^w` and `≺` fail. -/
theorem exists_weaklySubmajorizedBy_not_majorizedBy :
    ∃ x y : Fin 2 → ℝ,
      WeaklySubmajorizedBy x y ∧ ¬ WeaklySupermajorizedBy x y ∧ ¬ MajorizedBy x y :=
  ⟨![0, 0], ![1, 1], by rw [weaklySubmajorizedBy_fin2_iff]; norm_num,
    by rw [weaklySupermajorizedBy_fin2_iff]; norm_num,
    by rw [majorizedBy_fin2_iff]; norm_num⟩

/-- `WeaklySupermajorizedBy` is strictly weaker than `MajorizedBy` and does not imply
`WeaklySubmajorizedBy`: `![1, 1] ≺^w ![0, 0]` holds while both `≺_w` and `≺` fail. -/
theorem exists_weaklySupermajorizedBy_not_majorizedBy :
    ∃ x y : Fin 2 → ℝ,
      WeaklySupermajorizedBy x y ∧ ¬ WeaklySubmajorizedBy x y ∧ ¬ MajorizedBy x y :=
  ⟨![1, 1], ![0, 0], by rw [weaklySupermajorizedBy_fin2_iff]; norm_num,
    by rw [weaklySubmajorizedBy_fin2_iff]; norm_num,
    by rw [majorizedBy_fin2_iff]; norm_num⟩

/-- Active non-trivial majorization witness on `Fin 2`: `![1, 1] ≺ ![0, 2]` with no permutation
relating them. -/
theorem exists_majorizedBy_not_perm_fin2 :
    ∃ x y : Fin 2 → ℝ, MajorizedBy x y ∧ ¬ ∃ σ : Equiv.Perm (Fin 2), x = y ∘ σ := by
  refine ⟨![1, 1], ![0, 2], by rw [majorizedBy_fin2_iff]; norm_num, fun ⟨σ, hσ⟩ ↦ ?_⟩
  have h0 := congr_fun hσ 0
  have hcases : σ 0 = 0 ∨ σ 0 = 1 := by omega
  rcases hcases with h | h <;> simp [h] at h0

/-- Equal-sum incomparability witness on `Fin 3`: `![4, 1, 1]` and `![3, 3, 0]` have the same sum
yet neither majorizes the other. -/
theorem exists_incomparable_same_sum_fin3 :
    ∃ x y : Fin 3 → ℝ, ∑ i, x i = ∑ i, y i ∧ ¬ MajorizedBy x y ∧ ¬ MajorizedBy y x := by
  set x : Fin 3 → ℝ := ![4, 1, 1]
  set y : Fin 3 → ℝ := ![3, 3, 0]
  have hx_anti : Antitone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
  have hy_anti : Antitone y := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [y]
  refine ⟨x, y, by simp [x, y, Fin.sum_univ_three]; norm_num, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := weaklySubmajorizedBy_def.mp h.weaklySubmajorizedBy 1
    rw [decSort_eq_self_of_antitone hx_anti, decSort_eq_self_of_antitone hy_anti,
      prefixSum_succ (by decide), prefixSum_succ (by decide), prefixSum_zero, prefixSum_zero] at h1
    simp [x, y] at h1; linarith
  · have h2 := weaklySubmajorizedBy_def.mp h.weaklySubmajorizedBy 2
    rw [decSort_eq_self_of_antitone hx_anti, decSort_eq_self_of_antitone hy_anti,
      prefixSum_succ (by decide), prefixSum_succ (by decide),
      prefixSum_succ (by decide), prefixSum_succ (by decide), prefixSum_zero, prefixSum_zero] at h2
    simp [x, y] at h2; linarith

/-- Positive witness for `IsMonotoneRobinHoodStep` on `Fin 2`. -/
theorem exists_isMonotoneRobinHoodStep_fin2 :
    ∃ u v : Fin 2 → ℝ, IsMonotoneRobinHoodStep u v ∧ u ≠ v :=
  ⟨![0, 2], ![1, 1], isMonotoneRobinHoodStep_iff.mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
     0, 1, 1, by decide, by norm_num, by norm_num,
     by ext i; fin_cases i <;> simp [robinHood_apply_left, robinHood_apply_right]; norm_num⟩,
   fun h ↦ by have := congr_fun h 0; simp at this⟩

/-- Negative witness for `IsMonotoneRobinHoodStep` on `Fin 2`. -/
theorem exists_not_isMonotoneRobinHoodStep_fin2 :
    ∃ u v : Fin 2 → ℝ, Monotone u ∧ Monotone v ∧ ¬ IsMonotoneRobinHoodStep u v :=
  ⟨![0, 2], ![0, 3], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun h ↦ by
    have hsum := h.majorizedBy.sum_eq; simp [Fin.sum_univ_two] at hsum⟩

end Witnesses

end TauCeti
