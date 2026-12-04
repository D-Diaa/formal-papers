module

public import PaperLib.Combinatorics.Enumerative.RestrictedStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating

import PaperLib.Combinatorics.Enumerative.FinpartitionBlockEquiv
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Upper-Bounded Restricted Stirling Numbers and Restricted Generating Functions

This module develops the combinatorics and generating-function theory of upper-bounded restricted
Stirling numbers of the second kind `Nat.stirlingSecondLe l n k`, counting finite set partitions of
an `n`-element set into `k` nonempty blocks each of size at most `l`, together with truncated
exponential polynomials and formal/real exponential generating functions for both upper-bounded
(`Nat.stirlingSecondLe`) and lower-bounded $r$-associated (`Nat.stirlingSecondAssoc`) Stirling
numbers:

1. Recursive definition `Nat.stirlingSecondLe l n k`, boundary/diagonal/column evaluations, and
   vanishing for `n < k` or `k * l < n`.
2. Exact bijection-based enumeration `Finpartition.card_filter_card_parts_eq_all_le`, monotonicity
   in `l`, comparison with `Nat.stirlingSecond`, and stabilization for `n ≤ l + k - 1`.
3. Truncated exponential polynomials `PowerSeries.incompleteExpTrunc R l`, formal exponential
   generating series `PowerSeries.stirlingSecondLePow R l k` and
   `PowerSeries.stirlingSecondAssocPow R r k`, exact power identities, and convergent real
   generating functions.

## Main declarations

- `Nat.stirlingSecondLe`, `Nat.stirlingSecondLe_def`, `Nat.stirlingSecondLe_succ_succ_of_pos`,
  `Nat.stirlingSecondLe_eq_zero_of_lt`, `Nat.stirlingSecondLe_eq_zero_of_mul_lt`,
  `Nat.stirlingSecondLe_self`, `Nat.stirlingSecondLe_one_left`, `Nat.stirlingSecondLe_one_right`.
- `Finpartition.card_filter_card_parts_eq_all_le`, `Nat.stirlingSecondLe_mono_left`,
  `Nat.stirlingSecondLe_le_stirlingSecond`, `Nat.stirlingSecondLe_eq_stirlingSecond_of_le`.
- `PowerSeries.incompleteExpTrunc`, `PowerSeries.derivative_incompleteExpTrunc_succ`,
  `PowerSeries.stirlingSecondLePow`, `PowerSeries.incompleteExpTrunc_sub_one_pow`,
  `PowerSeries.stirlingSecondLePow_eq_inv_factorial_smul`.
- `PowerSeries.stirlingSecondAssocPow`, `PowerSeries.exp_sub_incompleteExpTrunc_pow`,
  `PowerSeries.stirlingSecondAssocPow_eq_inv_factorial_smul`.
- `Real.hasSum_stirlingSecondLe_div_factorial`, `Real.tsum_stirlingSecondLe_div_factorial`,
  `Real.hasSum_stirlingSecondAssoc_div_factorial`, `Real.tsum_stirlingSecondAssoc_div_factorial`,
  `Nat.exists_restrictedStirlingLe_witness`.
-/

public section

open Finset
open scoped PowerSeries

/-! ### Upper-bounded restricted Stirling numbers -/

namespace Nat

/-- The upper-bounded restricted Stirling number of the second kind `stirlingSecondLe l n k`,
counting set partitions of an `n`-element set into `k` nonempty blocks each of size at most `l`. -/
def stirlingSecondLe : ℕ → ℕ → ℕ → ℕ
  | _, 0, 0 => 1
  | _, 0, _ + 1 => 0
  | _, _ + 1, 0 => 0
  | 0, _ + 1, _ + 1 => 0
  | l' + 1, n + 1, k + 1 =>
    ∑ i ∈ Finset.range (min l' n + 1), n.choose i * stirlingSecondLe (l' + 1) (n - i) k
termination_by _ n _ => n

/-- Pattern-matching unfolding identity for `Nat.stirlingSecondLe`. -/
theorem stirlingSecondLe_def (l n k : ℕ) :
    stirlingSecondLe l n k =
      match l, n, k with
      | _, 0, 0 => 1
      | _, 0, _ + 1 => 0
      | _, _ + 1, 0 => 0
      | 0, _ + 1, _ + 1 => 0
      | l' + 1, n + 1, k + 1 =>
        ∑ i ∈ Finset.range (min l' n + 1),
          n.choose i * stirlingSecondLe (l' + 1) (n - i) k := by
  cases l <;> cases n <;> cases k <;> rw [stirlingSecondLe]

@[simp, grind =] theorem stirlingSecondLe_zero_zero (l : ℕ) : stirlingSecondLe l 0 0 = 1 := by
  rw [stirlingSecondLe_def]

@[simp, grind =] theorem stirlingSecondLe_zero_succ (l k : ℕ) :
    stirlingSecondLe l 0 (k + 1) = 0 := by rw [stirlingSecondLe_def]

@[simp, grind =] theorem stirlingSecondLe_succ_zero (l n : ℕ) :
    stirlingSecondLe l (n + 1) 0 = 0 := by rw [stirlingSecondLe_def]

@[simp, grind =] theorem stirlingSecondLe_zero_left (n k : ℕ) :
    stirlingSecondLe 0 n k = if n = 0 ∧ k = 0 then 1 else 0 := by
  cases n <;> cases k <;> simp [stirlingSecondLe_def]

private lemma stirlingSecondLe_succ_succ (l' n k : ℕ) :
    stirlingSecondLe (l' + 1) (n + 1) (k + 1) =
      ∑ i ∈ Finset.range (min l' n + 1), n.choose i * stirlingSecondLe (l' + 1) (n - i) k := by
  rw [stirlingSecondLe_def]

/-- Shifted triangular recurrence for `Nat.stirlingSecondLe` whenever `1 ≤ l`. -/
theorem stirlingSecondLe_succ_succ_of_pos {l : ℕ} (hl : 1 ≤ l) (n k : ℕ) :
    stirlingSecondLe l (n + 1) (k + 1) =
      ∑ i ∈ Finset.range (min (l - 1) n + 1),
        n.choose i * stirlingSecondLe l (n - i) k := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [stirlingSecondLe_succ_succ, Nat.add_sub_cancel]

/-- Vanishing above the main diagonal: `stirlingSecondLe l n k = 0` whenever `n < k`. -/
theorem stirlingSecondLe_eq_zero_of_lt {l n k : ℕ} (h : n < k) : stirlingSecondLe l n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    cases l with
    | zero => rw [stirlingSecondLe_zero_left]; split_ifs <;> omega
    | succ l' =>
      cases n with
      | zero => obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h; simp
      | succ n =>
        cases k with
        | zero => omega
        | succ k =>
          rw [stirlingSecondLe_succ_succ]
          exact Finset.sum_eq_zero fun i _ ↦ by rw [ih (n - i) (by omega) (by omega), mul_zero]

/-- Capacity vanishing: `stirlingSecondLe l n k = 0` whenever `k * l < n`. -/
theorem stirlingSecondLe_eq_zero_of_mul_lt {l n k : ℕ} (h : k * l < n) :
    stirlingSecondLe l n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    cases l with
    | zero => rw [stirlingSecondLe_zero_left]; split_ifs <;> omega
    | succ l' =>
      cases n with
      | zero => omega
      | succ n =>
        cases k with
        | zero => simp
        | succ k =>
          rw [stirlingSecondLe_succ_succ]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have him : i ≤ min l' n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hlt : k * (l' + 1) < n - i := by
            rw [Nat.succ_mul] at h; have := le_trans him (min_le_left l' n); omega
          rw [ih (n - i) (by omega) hlt, mul_zero]

/-- Diagonal evaluation `stirlingSecondLe l n n = 1` whenever `1 ≤ l`. -/
@[simp, grind =] theorem stirlingSecondLe_self {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    stirlingSecondLe l n n = 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [stirlingSecondLe_succ_succ_of_pos hl, Finset.sum_range_succ']
    have hpos : ∑ i ∈ Finset.range (min (l - 1) n),
        n.choose (i + 1) * stirlingSecondLe l (n - (i + 1)) n = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)
        rw [stirlingSecondLe_eq_zero_of_lt (by omega : n - (i + 1) < n), mul_zero]
    rw [hpos, zero_add, Nat.choose_zero_right, Nat.sub_zero, one_mul, stirlingSecondLe_self hl n]

/-- Specialization at `l = 1`: `stirlingSecondLe 1 n k = if n = k then 1 else 0`. -/
@[simp, grind =] theorem stirlingSecondLe_one_left (n k : ℕ) :
    stirlingSecondLe 1 n k = if n = k then 1 else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirlingSecondLe_succ_succ 0 n k, Nat.zero_min, zero_add, Finset.sum_range_one,
        Nat.choose_zero_right, Nat.sub_zero, one_mul, ih k]
      simp

/-- First-column evaluation: `stirlingSecondLe l n 1 = if 1 ≤ n ∧ n ≤ l then 1 else 0`. -/
@[simp, grind =] theorem stirlingSecondLe_one_right (l n : ℕ) :
    stirlingSecondLe l n 1 = if 1 ≤ n ∧ n ≤ l then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    cases l with
    | zero => simp
    | succ l' =>
      rw [stirlingSecondLe_succ_succ]
      have hterm : ∀ i ∈ Finset.range (min l' m + 1),
          m.choose i * stirlingSecondLe (l' + 1) (m - i) 0 = if i = m then 1 else 0 := by
        intro i hi
        have him : i ≤ m :=
          le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (min_le_right _ _)
        by_cases heq : i = m
        · subst heq; simp
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m - i by omega)
          rw [hd, stirlingSecondLe_succ_zero, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [Finset.mem_range, Nat.lt_succ_iff]
      by_cases hm : m ≤ l' <;> simp [hm]

end Nat

/-! ### Enumeration of upper-bounded finite set partitions -/

namespace Finpartition

/-- For any `s : Finset α` and `l k : ℕ`, the number of finite set partitions of `s` into `k`
blocks each of cardinality at most `l` equals `Nat.stirlingSecondLe l (#s) k`. -/
theorem card_filter_card_parts_eq_all_le {α : Type*} [DecidableEq α]
    (s : Finset α) (l k : ℕ) :
    #{P : Finpartition s | #P.parts = k ∧ ∀ B ∈ P.parts, #B ≤ l} =
      Nat.stirlingSecondLe l (#s) k := by
  suffices h : ∀ (n : ℕ) (s : Finset α) (k : ℕ), #s = n →
      #{P : Finpartition s | #P.parts = k ∧ ∀ B ∈ P.parts, #B ≤ l} =
        Nat.stirlingSecondLe l n k from h (#s) s k rfl
  intro n
  refine Nat.strong_induction_on n fun n ih s k hs ↦ ?_
  cases n with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hs
    have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
    cases k with
    | zero =>
      rw [(by ext P; simp [parts_eq_empty_iff.2 (rfl : (∅ : Finset α) = ⊥)] :
          ({P : Finpartition (∅ : Finset α) | #P.parts = 0 ∧ ∀ B ∈ P.parts, #B ≤ l} :
            Finset _) = Finset.univ),
        Finset.card_univ, Fintype.card_unique, Nat.stirlingSecondLe_zero_zero]
    | succ k =>
      rw [(by ext P; simp [parts_eq_empty_iff.2 (rfl : (∅ : Finset α) = ⊥)] :
          ({P : Finpartition (∅ : Finset α) | #P.parts = k + 1 ∧ ∀ B ∈ P.parts, #B ≤ l} :
            Finset _) = ∅),
        Finset.card_empty, Nat.stirlingSecondLe_zero_succ]
  | succ m =>
    obtain ⟨a, ha_s⟩ := Finset.card_pos.1 (by omega : 0 < #s)
    set s' := s.erase a with hs'_def
    have ha : a ∉ s' := Finset.notMem_erase a s
    have hs'_card : #s' = m := by
      have hc := Finset.card_erase_add_one ha_s; rw [← hs'_def] at hc; omega
    rw [← Finset.insert_erase ha_s, ← hs'_def]
    cases k with
    | zero =>
      rw [Nat.stirlingSecondLe_succ_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun P _ hP ↦ (P.parts_nonempty (Finset.insert_ne_empty a s')).ne_empty
        (Finset.card_eq_zero.1 hP.1)
    | succ k =>
      cases l with
      | zero =>
        rw [Nat.stirlingSecondLe_zero_left, ite_eq_right_iff.mpr (by omega), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro P _ hP
        have h1 : 1 ≤ #(P.part a) :=
          Finset.card_pos.2 ⟨a, P.mem_part (Finset.mem_insert_self a s')⟩
        have hle := hP.2 _ (P.part_mem.2 (Finset.mem_insert_self a s'))
        omega
      | succ l' =>
        rw [Nat.stirlingSecondLe_succ_succ]
        let F : Finset (Finpartition (insert a s')) :=
          {P | #P.parts = k + 1 ∧ ∀ B ∈ P.parts, #B ≤ l' + 1}
        have hmaps : ∀ P ∈ F, #(P.part a \ {a}) ∈ Finset.range (min l' m + 1) := by
          intro P hP
          have hPa_mem : P.part a ∈ P.parts := P.part_mem.2 (Finset.mem_insert_self a s')
          have ha_Pa : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s')
          have hsub : P.part a \ {a} ⊆ s' := fun x hx ↦
            (Finset.mem_insert.1 (P.part_subset a (Finset.mem_sdiff.1 hx).1)).resolve_left
              (Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hx).2)
          have hcard_Pa : #(P.part a \ {a}) + 1 = #(P.part a) := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 ha_Pa),
              Finset.card_singleton]
            have h1 : 1 ≤ #(P.part a) := Finset.card_pos.2 ⟨a, ha_Pa⟩
            omega
          have hle1 : #(P.part a \ {a}) ≤ l' := by
            have := (Finset.mem_filter.1 hP).2.2 _ hPa_mem; omega
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_min hle1
            (hs'_card ▸ Finset.card_le_card hsub)))
        rw [show #{P : Finpartition (insert a s') |
            #P.parts = k + 1 ∧ ∀ B ∈ P.parts, #B ≤ l' + 1} = #F from rfl,
          Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ min l' m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hil' : i ≤ l' := le_trans him (min_le_left l' m)
        let Gi := F.filter (fun P ↦ #(P.part a \ {a}) = i)
        have hmapsT : ∀ P ∈ Gi, P.part a \ {a} ∈ s'.powersetCard i := fun P hP ↦
          Finset.mem_powersetCard.2 ⟨fun x hx ↦
            (Finset.mem_insert.1 (P.part_subset a (Finset.mem_sdiff.1 hx).1)).resolve_left
              (Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hx).2),
            (Finset.mem_filter.1 hP).2⟩
        rw [Finset.card_eq_sum_card_fiberwise hmapsT]
        have hfibT : ∀ T ∈ s'.powersetCard i,
            #{P ∈ Gi | P.part a \ {a} = T} = Nat.stirlingSecondLe (l' + 1) (m - i) k := by
          intro T hT
          obtain ⟨hTs, hTcard⟩ := Finset.mem_powersetCard.1 hT
          have haT : a ∉ T := fun h ↦ ha (hTs h)
          let D : Finset α := insert a T
          have hDs : D ⊆ insert a s' := Finset.insert_subset_insert a hTs
          have hD : D.Nonempty := Finset.insert_nonempty a T
          have hs'_diff : (insert a s') \ D = s' \ T := Finset.ext fun x ↦ by
            simp only [D, Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1.resolve_left (fun hxa ↦ hx2 (Or.inl hxa)),
              fun hxT ↦ hx2 (Or.inr hxT)⟩,
              fun ⟨hxs, hxT⟩ ↦ ⟨Or.inr hxs, fun h ↦ h.elim (fun hxa ↦ ha (hxa ▸ hxs)) hxT⟩⟩
          rw [← ih (m - i) (by omega) ((insert a s') \ D) k
            (by rw [hs'_diff, Finset.card_sdiff_of_subset hTs, hs'_card, hTcard])]
          symm
          refine Finset.card_bij (fun Q _ ↦ (extendBlockEquiv hDs hD Q).1)
            (fun Q hQ ↦ ?_)
            (fun _ _ _ _ hEq ↦ (extendBlockEquiv hDs hD).injective (Subtype.ext hEq))
            (fun P hP ↦ ?_)
          · obtain ⟨hQcard, hQle⟩ := (Finset.mem_filter.1 hQ).2
            have hDmem : D ∈ (extendBlockEquiv hDs hD Q).1.parts := by
              rw [parts_extendBlockEquiv]; exact Finset.mem_insert_self D Q.parts
            have hpart : (extendBlockEquiv hDs hD Q).1.part a = D :=
              part_eq_of_mem _ hDmem (Finset.mem_insert_self a T)
            have hDcard : #D = i + 1 := by rw [Finset.card_insert_of_notMem haT, hTcard]
            have hPle : ∀ B ∈ (extendBlockEquiv hDs hD Q).1.parts, #B ≤ l' + 1 := fun B hB ↦ by
              rw [parts_extendBlockEquiv, Finset.mem_insert] at hB
              rcases hB with rfl | hB; exacts [by omega, hQle B hB]
            have hPpart : (extendBlockEquiv hDs hD Q).1.part a \ {a} = T := by
              rw [hpart]; ext x; simp only [D, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton]
              exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne,
                fun hxT ↦ ⟨Or.inr hxT, fun h ↦ haT (h ▸ hxT)⟩⟩
            simp only [Gi, F, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨⟨(card_parts_extendBlockEquiv hDs hD Q).trans (by rw [hQcard]), hPle⟩,
              by rw [hPpart, hTcard]⟩, hPpart⟩
          · simp only [Gi, F, Finset.mem_filter, Finset.mem_univ, true_and] at hP
            obtain ⟨⟨⟨hPcard, hPle⟩, _⟩, hPT⟩ := hP
            have hPa_eq : P.part a = D := Finset.ext fun x ↦ by
              simp only [D, Finset.mem_insert, ← hPT, Finset.mem_sdiff, Finset.mem_singleton]
              exact ⟨fun hx ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨hx, hxa⟩,
                by rintro (rfl | ⟨hx, _⟩); exacts [P.mem_part (Finset.mem_insert_self x s'), hx]⟩
            have hDmem : D ∈ P.parts := hPa_eq ▸ P.part_mem.2 (Finset.mem_insert_self a s')
            set Q := (extendBlockEquiv hDs hD).symm ⟨P, hDmem⟩
            have hQP : (extendBlockEquiv hDs hD Q).1 = P :=
              congrArg Subtype.val ((extendBlockEquiv hDs hD).apply_symm_apply ⟨P, hDmem⟩)
            have hQcard : #Q.parts = k := by
              have hc := card_parts_extendBlockEquiv hDs hD Q; rw [hQP, hPcard] at hc; omega
            refine ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQcard, fun B hB ↦ hPle B ?_⟩, hQP⟩
            rw [← hQP, parts_extendBlockEquiv]; exact Finset.mem_insert_of_mem hB
        rw [Finset.sum_congr rfl hfibT, Finset.sum_const, Finset.card_powersetCard, hs'_card,
          smul_eq_mul]

end Finpartition

namespace Nat

/-- Monotonicity of `Nat.stirlingSecondLe` in the upper block-size bound `l`. -/
theorem stirlingSecondLe_mono_left (n k : ℕ) : Monotone (fun l ↦ stirlingSecondLe l n k) := by
  intro l₁ l₂ hl
  have h1 := Finpartition.card_filter_card_parts_eq_all_le (Finset.univ : Finset (Fin n)) l₁ k
  have h2 := Finpartition.card_filter_card_parts_eq_all_le (Finset.univ : Finset (Fin n)) l₂ k
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2; dsimp only; rw [← h1, ← h2]
  exact Finset.card_le_card fun P hP ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact ⟨hP.1, fun B hB ↦ (hP.2 B hB).trans hl⟩

/-- Pointwise comparison `stirlingSecondLe l n k ≤ Nat.stirlingSecond n k`. -/
theorem stirlingSecondLe_le_stirlingSecond (l n k : ℕ) :
    stirlingSecondLe l n k ≤ Nat.stirlingSecond n k := by
  have h1 := Finpartition.card_filter_card_parts_eq_all_le (Finset.univ : Finset (Fin n)) l k
  have h2 := Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin n)) k
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2; rw [← h1, ← h2]
  exact Finset.card_le_card fun P hP ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.1

/-- Stabilization threshold: whenever `n ≤ l + k - 1`, every `k`-block partition of `n` elements
has all blocks of size at most `l`, so `stirlingSecondLe l n k = Nat.stirlingSecond n k`. -/
theorem stirlingSecondLe_eq_stirlingSecond_of_le {l n k : ℕ} (h : n ≤ l + k - 1) :
    stirlingSecondLe l n k = Nat.stirlingSecond n k := by
  have h1 := Finpartition.card_filter_card_parts_eq_all_le (Finset.univ : Finset (Fin n)) l k
  have h2 := Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin n)) k
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2; rw [← h1, ← h2]
  congr 1; ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro hP B hB
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt (hP ▸ Finset.card_pos.2 ⟨B, hB⟩)
  have hrest : k - 1 ≤ ∑ C ∈ P.parts.erase B, #C := calc
    k - 1 = #(P.parts.erase B) := by rw [Finset.card_erase_of_mem hB, hP]
    _ = ∑ _C ∈ P.parts.erase B, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ C ∈ P.parts.erase B, #C := Finset.sum_le_sum fun C hC ↦
      Finset.card_pos.2 (P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hC))
  have htot := P.sum_card_parts
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.add_sum_erase P.parts (fun C ↦ #C) hB] at htot
  omega

end Nat

/-! ### Formal and real exponential generating series for restricted Stirling numbers -/

namespace PowerSeries

section TruncatedExpAndRestrictedEGF

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The degree-`l` truncated exponential polynomial
$\sum_{i=0}^{l} \frac{X^i}{i!} \in R\llbracket X \rrbracket$. -/
noncomputable def incompleteExpTrunc (l : ℕ) : R⟦X⟧ :=
  ∑ i ∈ Finset.range (l + 1), algebraMap ℚ R (1 / (i.factorial : ℚ)) • X ^ i

/-- The `k`-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S_{\le l}(n, k)}{n!} X^n \in R\llbracket X \rrbracket$
of upper-bounded Stirling numbers of the second kind. -/
noncomputable def stirlingSecondLePow (l k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.stirlingSecondLe l n k : ℚ) / (n.factorial : ℚ))

/-- The `k`-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S_r(n, k)}{n!} X^n \in R\llbracket X \rrbracket$
of lower-bounded ($r$-associated) Stirling numbers of the second kind. -/
noncomputable def stirlingSecondAssocPow (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.stirlingSecondAssoc r n k : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Unfolding identity for `PowerSeries.incompleteExpTrunc`. -/
theorem incompleteExpTrunc_def (l : ℕ) :
    incompleteExpTrunc R l =
      ∑ i ∈ Finset.range (l + 1), algebraMap ℚ R (1 / (i.factorial : ℚ)) • X ^ i := by rfl

@[simp, grind =] theorem coeff_incompleteExpTrunc (l n : ℕ) :
    coeff n (incompleteExpTrunc R l) =
      if n ≤ l then algebraMap ℚ R (1 / (n.factorial : ℚ)) else 0 := by
  rw [incompleteExpTrunc_def, map_sum]
  simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

@[simp] theorem constantCoeff_incompleteExpTrunc (l : ℕ) :
    constantCoeff (incompleteExpTrunc R l) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_incompleteExpTrunc]; simp

@[simp] theorem map_incompleteExpTrunc {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (l : ℕ) :
    map f (incompleteExpTrunc R l) = incompleteExpTrunc S l := by
  ext n; by_cases hn : n ≤ l <;> simp [hn, RingHom.map_rat_algebraMap]

@[simp] theorem incompleteExpTrunc_zero : incompleteExpTrunc R 0 = 1 := by
  ext n; cases n <;> simp

/-- Derivative identity `d⁄dX (incompleteExpTrunc R (l + 1)) = incompleteExpTrunc R l`. -/
theorem derivative_incompleteExpTrunc_succ (l : ℕ) :
    d⁄dX (incompleteExpTrunc R (l + 1)) = incompleteExpTrunc R l := by
  ext n
  rw [coeff_derivative, coeff_incompleteExpTrunc, coeff_incompleteExpTrunc]
  by_cases hn : n ≤ l
  · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    have hcast : (n : R) + 1 = algebraMap ℚ R ((n : ℚ) + 1) := by simp
    rw [hcast, ← map_mul]
    congr 1; rw [Nat.factorial_succ]; push_cast
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), zero_mul]

/-- Unfolding identity for `PowerSeries.stirlingSecondLePow`. -/
theorem stirlingSecondLePow_def (l k : ℕ) :
    stirlingSecondLePow R l k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((Nat.stirlingSecondLe l n k : ℚ) / (n.factorial : ℚ)) := by rfl

@[simp, grind =] theorem coeff_stirlingSecondLePow (l k n : ℕ) :
    coeff n (stirlingSecondLePow R l k) =
      algebraMap ℚ R ((Nat.stirlingSecondLe l n k : ℚ) / (n.factorial : ℚ)) := by
  rw [stirlingSecondLePow_def, coeff_mk]

@[simp] theorem constantCoeff_stirlingSecondLePow (l k : ℕ) :
    constantCoeff (stirlingSecondLePow R l k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingSecondLePow]; cases k <;> simp

@[simp] theorem map_stirlingSecondLePow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (l k : ℕ) :
    map f (stirlingSecondLePow R l k) = stirlingSecondLePow S l k := by
  ext n; simp [RingHom.map_rat_algebraMap]

@[simp] theorem stirlingSecondLePow_zero (l : ℕ) : stirlingSecondLePow R l 0 = 1 := by
  ext n; cases n <;> simp

@[simp] theorem stirlingSecondLePow_zero_left (k : ℕ) :
    stirlingSecondLePow R 0 k = if k = 0 then 1 else 0 := by
  ext n; cases k <;> cases n <;> simp

@[simp] theorem stirlingSecondLePow_one (l : ℕ) :
    stirlingSecondLePow R l 1 = incompleteExpTrunc R l - 1 := by
  ext n; cases n with
  | zero => simp
  | succ n => by_cases hnl : n + 1 ≤ l <;> simp [hnl]

private lemma choose_div_factorial_eq {n i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℚ) / (n.factorial : ℚ) =
      1 / (i.factorial : ℚ) * (1 / ((n - i).factorial : ℚ)) := by
  have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hi0, hni0, hn0]; linarith

/-- Differential recurrence for upper-bounded Stirling exponential generating series:
$\frac{d}{dX} S_{\le l' + 1}(k + 1) = S_{\le l' + 1}(k) \cdot E_{l'}(X)$. -/
theorem derivative_stirlingSecondLePow_succ (l' k : ℕ) :
    d⁄dX (stirlingSecondLePow R (l' + 1) (k + 1)) =
      stirlingSecondLePow R (l' + 1) k * incompleteExpTrunc R l' := by
  ext n
  rw [coeff_derivative, coeff_stirlingSecondLePow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ coeff x (stirlingSecondLePow R (l' + 1) k) * coeff y (incompleteExpTrunc R l')),
    Nat.stirlingSecondLe_succ_succ]
  have href :
      (∑ i ∈ Finset.range (n + 1),
          coeff i (stirlingSecondLePow R (l' + 1) k) * coeff (n - i) (incompleteExpTrunc R l')) =
        ∑ i ∈ Finset.range (n + 1),
          coeff (n - i) (stirlingSecondLePow R (l' + 1) k) * coeff i (incompleteExpTrunc R l') := by
    rw [← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  rw [href]
  have hcut :
      ∑ i ∈ Finset.range (n + 1),
          coeff (n - i) (stirlingSecondLePow R (l' + 1) k) * coeff i (incompleteExpTrunc R l') =
        ∑ i ∈ Finset.range (min l' n + 1),
          coeff (n - i) (stirlingSecondLePow R (l' + 1) k) *
            algebraMap ℚ R (1 / (i.factorial : ℚ)) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
      (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hi
      rw [coeff_incompleteExpTrunc, ite_eq_right_iff.mpr (by omega), mul_zero]
    · rw [Finset.mem_range] at hi
      rw [coeff_incompleteExpTrunc,
        ite_eq_left_iff.mpr (fun h ↦ absurd (le_trans (Nat.lt_succ_iff.1 hi) (min_le_left _ _)) h)]
  have hcast : (n : R) + 1 = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have hsum_q :
      ((∑ x ∈ Finset.range (min l' n + 1),
          n.choose x * Nat.stirlingSecondLe (l' + 1) (n - x) k : ℕ) : ℚ) =
        ∑ x ∈ Finset.range (min l' n + 1),
          (n.choose x : ℚ) * (Nat.stirlingSecondLe (l' + 1) (n - x) k : ℚ) := by
    push_cast; rfl
  rw [hcut, hcast, ← map_mul, hsum_q, Finset.sum_div, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (min_le_right _ _)
  rw [coeff_stirlingSecondLePow, ← map_mul]; congr 1
  rw [Nat.factorial_succ n]; push_cast
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc (((n.choose i : ℚ) * (Nat.stirlingSecondLe (l' + 1) (n - i) k : ℚ)) /
          (((n : ℚ) + 1) * (n.factorial : ℚ))) * ((n : ℚ) + 1)
      = ((n.choose i : ℚ) / (n.factorial : ℚ)) *
          (Nat.stirlingSecondLe (l' + 1) (n - i) k : ℚ) := by field_simp [hn0]
    _ = ((Nat.stirlingSecondLe (l' + 1) (n - i) k : ℚ) / ((n - i).factorial : ℚ)) *
          (1 / (i.factorial : ℚ)) := by rw [choose_div_factorial_eq hin]; ring

/-- Power identity $(E_l(X) - 1)^k = k!\, S_{\le l}(k)$ over any commutative $\mathbb{Q}$-algebra
`R`. -/
theorem incompleteExpTrunc_sub_one_pow (l k : ℕ) :
    (incompleteExpTrunc R l - 1) ^ k = (k.factorial : R) • stirlingSecondLePow R l k := by
  have : HasUniqueDiv R := .of_module_rat R
  induction k with
  | zero => simp
  | succ k ih =>
    cases l with
    | zero => simp [zero_pow (Nat.succ_ne_zero k)]
    | succ l' =>
      refine derivative.ext ?_ (by simp [map_pow, constantCoeff_incompleteExpTrunc])
      rw [derivative_pow, Nat.add_sub_cancel, map_sub, derivative_incompleteExpTrunc_succ,
        derivative_one, sub_zero, ih, Derivation.map_smul, derivative_stirlingSecondLePow_succ]
      simp only [Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, smul_eq_C_mul,
        map_mul, map_add, map_one, map_natCast]
      ring

/-- Divided form $S_{\le l}(k) = \frac{1}{k!} (E_l(X) - 1)^k$. -/
theorem stirlingSecondLePow_eq_inv_factorial_smul (l k : ℕ) :
    stirlingSecondLePow R l k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (incompleteExpTrunc R l - 1) ^ k := by
  rw [incompleteExpTrunc_sub_one_pow, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

/-- Unfolding identity for `PowerSeries.stirlingSecondAssocPow`. -/
theorem stirlingSecondAssocPow_def (r k : ℕ) :
    stirlingSecondAssocPow R r k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((Nat.stirlingSecondAssoc r n k : ℚ) / (n.factorial : ℚ)) := by rfl

@[simp, grind =] theorem coeff_stirlingSecondAssocPow (r k n : ℕ) :
    coeff n (stirlingSecondAssocPow R r k) =
      algebraMap ℚ R ((Nat.stirlingSecondAssoc r n k : ℚ) / (n.factorial : ℚ)) := by
  rw [stirlingSecondAssocPow_def, coeff_mk]

@[simp] theorem constantCoeff_stirlingSecondAssocPow (r k : ℕ) :
    constantCoeff (stirlingSecondAssocPow R r k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingSecondAssocPow]; cases k <;> simp

@[simp] theorem map_stirlingSecondAssocPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (r k : ℕ) :
    map f (stirlingSecondAssocPow R r k) = stirlingSecondAssocPow S r k := by
  ext n; simp [RingHom.map_rat_algebraMap]

@[simp] theorem stirlingSecondAssocPow_zero (r : ℕ) : stirlingSecondAssocPow R r 0 = 1 := by
  ext n; cases n <;> simp

@[simp] theorem stirlingSecondAssocPow_zero_left (k : ℕ) :
    stirlingSecondAssocPow R 0 k = stirlingSecondPow R k := by ext n; simp

@[simp] theorem stirlingSecondAssocPow_one_left (k : ℕ) :
    stirlingSecondAssocPow R 1 k = stirlingSecondPow R k := by
  ext n; simp [Nat.stirlingSecondAssoc_one_left]

/-- First-power evaluation for `r ≥ 1`:
`stirlingSecondAssocPow R r 1 = PowerSeries.exp R - incompleteExpTrunc R (r - 1)`. -/
theorem stirlingSecondAssocPow_one_of_pos {r : ℕ} (hr : 1 ≤ r) :
    stirlingSecondAssocPow R r 1 = exp R - incompleteExpTrunc R (r - 1) := by
  ext n; rw [coeff_stirlingSecondAssocPow, map_sub, coeff_exp, coeff_incompleteExpTrunc]
  by_cases hn : n < r
  · rw [ite_eq_left_iff.mpr (by omega),
      Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr (by omega : n < 1 * r)]
    simp
  · rw [ite_eq_right_iff.mpr (by omega),
      Nat.stirlingSecondAssoc_one_right_of_le hr (by omega)]
    simp

private lemma eq_zero_of_derivative_eq_mul_of_constantCoeff_zero {h : R⟦X⟧} (c : R)
    (hd : d⁄dX h = c • h) (hc : constantCoeff h = 0) : h = 0 := by
  have : HasUniqueDiv R := .of_module_rat R
  ext n; induction n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    apply nsmul_right_injective (Nat.succ_ne_zero n); dsimp only
    rw [map_zero, nsmul_zero, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_succ, mul_comm,
      ← coeff_derivative, hd, coeff_smul, smul_eq_mul, ih, map_zero, mul_zero]

private lemma derivative_stirlingSecondAssocPow_succ (r' k : ℕ) :
    d⁄dX (stirlingSecondAssocPow R (r' + 1) (k + 1)) =
      (k + 1 : R) • stirlingSecondAssocPow R (r' + 1) (k + 1) +
        algebraMap ℚ R (1 / (r'.factorial : ℚ)) •
          ((X : R⟦X⟧) ^ r' * stirlingSecondAssocPow R (r' + 1) k) := by
  ext n
  rw [coeff_derivative, coeff_stirlingSecondAssocPow, map_add, coeff_smul, coeff_smul,
    coeff_stirlingSecondAssocPow, coeff_X_pow_mul', smul_eq_mul, smul_eq_mul]
  have h1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have h2 : ((k : R) + 1) = algebraMap ℚ R ((k : ℚ) + 1) := by simp
  by_cases hlt : n + 1 < (k + 1) * (r' + 1)
  · simp only [Nat.stirlingSecondAssoc_eq_zero_of_lt_mul (Nat.succ_pos r') hlt,
      Nat.stirlingSecondAssoc_eq_zero_of_lt_mul (Nat.succ_pos r')
        (by omega : n < (k + 1) * (r' + 1)), Nat.cast_zero, zero_div, map_zero, zero_mul, mul_zero]
    split_ifs with hrn
    · have hlt' : n - r' < k * (r' + 1) := by
        rw [Nat.succ_mul] at hlt
        omega
      rw [coeff_stirlingSecondAssocPow,
        Nat.stirlingSecondAssoc_eq_zero_of_lt_mul (Nat.succ_pos r') hlt']
      simp
    · simp
  · have hrn : r' ≤ n := by nlinarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrn h), coeff_stirlingSecondAssocPow, h1, h2, ← map_mul,
      ← map_mul, ← map_mul, ← map_add,
      Nat.stirlingSecondAssoc_succ_succ_of_le (Nat.succ_pos r') (Nat.not_lt.1 hlt),
      show r' + 1 - 1 = r' by omega, show n + 1 - (r' + 1) = n - r' by omega]
    congr 1; rw [Nat.factorial_succ n]; push_cast
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hch := choose_div_factorial_eq hrn
    calc (((k : ℚ) + 1) * (Nat.stirlingSecondAssoc (r' + 1) n (k + 1) : ℚ) +
            (n.choose r' : ℚ) * (Nat.stirlingSecondAssoc (r' + 1) (n - r') k : ℚ)) /
            (((n : ℚ) + 1) * (n.factorial : ℚ)) * ((n : ℚ) + 1)
        = ((k : ℚ) + 1) * ((Nat.stirlingSecondAssoc (r' + 1) n (k + 1) : ℚ) /
            (n.factorial : ℚ)) + ((n.choose r' : ℚ) / (n.factorial : ℚ)) *
            (Nat.stirlingSecondAssoc (r' + 1) (n - r') k : ℚ) := by field_simp [hn0]
      _ = _ := by rw [hch]; ring

/-- Power identity $(\exp(X) - E_{r - 1}(X))^k = k!\, S_r(k)$ for `r ≥ 1` over any commutative
$\mathbb{Q}$-algebra `R`. -/
theorem exp_sub_incompleteExpTrunc_pow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (exp R - incompleteExpTrunc R (r - 1)) ^ k =
      (k.factorial : R) • stirlingSecondAssocPow R r k := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr; rw [Nat.add_sub_cancel]
  have hdu : d⁄dX (exp R - incompleteExpTrunc R r') = (exp R - incompleteExpTrunc R r') +
      algebraMap ℚ R (1 / (r'.factorial : ℚ)) • (X : R⟦X⟧) ^ r' := by
    ext n; rw [coeff_derivative, map_add, map_sub, map_sub, coeff_exp, coeff_exp,
      coeff_incompleteExpTrunc, coeff_incompleteExpTrunc, coeff_smul, coeff_X_pow, smul_eq_mul]
    have hstep : algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * ((n : R) + 1) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
      have hcast : (n : R) + 1 = algebraMap ℚ R ((n : ℚ) + 1) := by simp
      rw [hcast, ← map_mul]
      congr 1; rw [Nat.factorial_succ]; push_cast
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    rcases lt_trichotomy n r' with hlt | rfl | hgt
    · have h1 : n + 1 ≤ r' := hlt
      have h2 : n ≤ r' := hlt.le
      simp [h1, h2, hlt.ne]
    · have h1 : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
      simp only [h1, ↓reduceIte, le_refl, sub_zero, mul_one]
      rw [hstep]; ring
    · have h1 : ¬ (n + 1 ≤ r') := by omega
      have h2 : ¬ (n ≤ r') := by omega
      simp only [h1, h2, ↓reduceIte, sub_zero, hgt.ne', mul_zero, add_zero]
      exact hstep
  induction k with
  | zero => simp
  | succ k ih =>
    set f : R⟦X⟧ := (exp R - incompleteExpTrunc R r') ^ (k + 1)
    set g : R⟦X⟧ := ((k + 1).factorial : R) • stirlingSecondAssocPow R (r' + 1) (k + 1)
    have hf_deriv : d⁄dX f = (k + 1 : R) • f + ((k + 1 : R) * (k.factorial : R)) •
        (algebraMap ℚ R (1 / (r'.factorial : ℚ)) •
          ((X : R⟦X⟧) ^ r' * stirlingSecondAssocPow R (r' + 1) k)) := by
      rw [show f = (exp R - incompleteExpTrunc R r') ^ (k + 1) from rfl, derivative_pow,
        Nat.add_sub_cancel, hdu, mul_add, pow_succ, ih]
      simp only [Nat.cast_add, Nat.cast_one, smul_eq_C_mul, map_mul, map_add, map_one, map_natCast]
      ring
    have hg_deriv : d⁄dX g = (k + 1 : R) • g + ((k + 1 : R) * (k.factorial : R)) •
        (algebraMap ℚ R (1 / (r'.factorial : ℚ)) •
          ((X : R⟦X⟧) ^ r' * stirlingSecondAssocPow R (r' + 1) k)) := by
      dsimp only [g]
      rw [Derivation.map_smul, derivative_stirlingSecondAssocPow_succ]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_C_mul,
        map_mul, map_add, map_one, map_natCast]
      ring
    have hdiff : d⁄dX (f - g) = (k + 1 : R) • (f - g) := by
      rw [map_sub, hf_deriv, hg_deriv, smul_sub]; abel
    exact sub_eq_zero.mp
      (eq_zero_of_derivative_eq_mul_of_constantCoeff_zero (k + 1 : R) hdiff (by simp [f, g]))

/-- Divided form $S_r(k) = \frac{1}{k!} (\exp(X) - E_{r - 1}(X))^k$ for `r ≥ 1`. -/
theorem stirlingSecondAssocPow_eq_inv_factorial_smul {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    stirlingSecondAssocPow R r k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (exp R - incompleteExpTrunc R (r - 1)) ^ k := by
  rw [exp_sub_incompleteExpTrunc_pow hr, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

end TruncatedExpAndRestrictedEGF

end PowerSeries

namespace Real

/-- Convergent real exponential generating function for upper-bounded Stirling numbers:
$\sum_{n=0}^{\infty} S_{\le l}(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \bigl(\sum_{i=0}^{l} \frac{t^i}{i!} - 1\bigr)^k$ for all `l, k : ℕ` and `t : ℝ`. -/
theorem hasSum_stirlingSecondLe_div_factorial (l k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecondLe l n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((∑ i ∈ Finset.range (l + 1), t ^ i / (i.factorial : ℝ) - 1) ^ k / (k.factorial : ℝ)) := by
  have hsupp : ∀ n ∉ Finset.range (k * l + 1),
      (Nat.stirlingSecondLe l n k : ℝ) * t ^ n / (n.factorial : ℝ) = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    rw [Nat.stirlingSecondLe_eq_zero_of_mul_lt (Nat.lt_of_succ_le hn), Nat.cast_zero, zero_mul,
      zero_div]
  have hfin := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hsupp
  let p : Polynomial ℝ :=
    (∑ i ∈ Finset.range (l + 1), Polynomial.C (1 / (i.factorial : ℝ)) * Polynomial.X ^ i) - 1
  have hp_deg : p.natDegree ≤ l := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    simp only [p, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_one, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h0 h1 <;> first | omega | simp
  have hpk_deg : (p ^ k).natDegree < k * l + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hp_deg))
  have hp_coe : (p : ℝ⟦X⟧) = PowerSeries.incompleteExpTrunc ℝ l - 1 := by
    ext n
    rw [Polynomial.coeff_coe, map_sub, PowerSeries.coeff_incompleteExpTrunc,
      PowerSeries.coeff_one]
    simp only [p, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
    split_ifs <;> simp
  have heval_p : p.eval t = ∑ i ∈ Finset.range (l + 1), t ^ i / (i.factorial : ℝ) - 1 := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have heval_pk : (p ^ k).eval t = (k.factorial : ℝ) * ∑ n ∈ Finset.range (k * l + 1),
      (Nat.stirlingSecondLe l n k : ℝ) * t ^ n / (n.factorial : ℝ) := by
    rw [Polynomial.eval_eq_sum_range' hpk_deg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Polynomial.coeff_coe, Polynomial.coe_pow, hp_coe,
      PowerSeries.incompleteExpTrunc_sub_one_pow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingSecondLePow, smul_eq_mul]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]; ring
  rw [Polynomial.eval_pow, heval_p] at heval_pk
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum_eq : ∑ n ∈ Finset.range (k * l + 1),
      (Nat.stirlingSecondLe l n k : ℝ) * t ^ n / (n.factorial : ℝ) =
      (∑ i ∈ Finset.range (l + 1), t ^ i / (i.factorial : ℝ) - 1) ^ k / (k.factorial : ℝ) := by
    rw [eq_div_iff hk0, mul_comm]; exact heval_pk.symm
  simpa [hsum_eq] using hfin

/-- `tsum` form of `Real.hasSum_stirlingSecondLe_div_factorial`. -/
theorem tsum_stirlingSecondLe_div_factorial (l k : ℕ) (t : ℝ) :
    (∑ i ∈ Finset.range (l + 1), t ^ i / (i.factorial : ℝ) - 1) ^ k / (k.factorial : ℝ) =
      ∑' n : ℕ, (Nat.stirlingSecondLe l n k : ℝ) * t ^ n / (n.factorial : ℝ) :=
  (hasSum_stirlingSecondLe_div_factorial l k t).tsum_eq.symm

/-- Convergent real exponential generating function for $r$-associated Stirling numbers of the
second kind (`r ≥ 1`):
$\sum_{n=0}^{\infty} S_r(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \bigl(e^t - \sum_{i=0}^{r - 1} \frac{t^i}{i!}\bigr)^k$ for all `t : ℝ`. -/
theorem hasSum_stirlingSecondAssoc_div_factorial {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecondAssoc r n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - ∑ i ∈ Finset.range r, t ^ i / (i.factorial : ℝ)) ^ k / (k.factorial : ℝ)) := by
  let L : ℝ := Real.exp t - ∑ i ∈ Finset.range r, t ^ i / (i.factorial : ℝ)
  let u : ℕ → ℝ := fun n ↦ if n < r then 0 else t ^ n / (n.factorial : ℝ)
  let a : ℕ → ℕ → ℝ := fun m n ↦ (Nat.stirlingSecondAssoc r n m : ℝ) * t ^ n / (n.factorial : ℝ)
  have hexp : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  have htrunc : HasSum (fun n : ℕ ↦ if n < r then t ^ n / (n.factorial : ℝ) else 0)
      (∑ i ∈ Finset.range r, t ^ i / (i.factorial : ℝ)) := by
    have h0 := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ)
      (f := fun n ↦ if n < r then t ^ n / (n.factorial : ℝ) else 0) (s := Finset.range r)
      fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.2 h) hn
    rwa [Finset.sum_congr rfl fun i hi ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h] at h0
  have hu_sum : HasSum u L := (hexp.sub htrunc).congr_fun fun n ↦ by
    dsimp only [u]; split_ifs <;> ring
  have hu_norm : Summable (fun n ↦ ‖u n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (NormedSpace.expSeries_div_hasSum_exp |t|).summable
    dsimp only [u]; rw [Real.norm_eq_abs]; split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_div, abs_pow, Nat.abs_cast]
  have ha_norm : ∀ m, Summable (fun n ↦ ‖a m n‖) := fun m ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.hasSum_stirlingSecond_div_factorial m |t|).summable
    dsimp only [a]; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.stirlingSecondAssoc_le_stirlingSecond r n m)) (by positivity))
      (Nat.cast_nonneg _)
  induction k with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ) (L := .unconditional ℕ)).congr_fun fun n ↦ ?_
    cases n <;> simp
  | succ k ih =>
    have hmul := hasSum_sum_range_mul_of_summable_norm hu_norm (ha_norm k)
    rw [hu_sum.tsum_eq, ih.tsum_eq] at hmul
    have hcoeff : ∀ n : ℕ, a (k + 1) n =
        (∑ i ∈ Finset.range (n + 1), u i * a k (n - i)) / (k + 1 : ℝ) := fun n ↦ by
      have hps : (PowerSeries.exp ℝ - PowerSeries.incompleteExpTrunc ℝ (r - 1)) *
          PowerSeries.stirlingSecondAssocPow ℝ r k =
          (k + 1 : ℝ) • PowerSeries.stirlingSecondAssocPow ℝ r (k + 1) := by
        have hinj := smul_right_injective ℝ⟦X⟧
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0)
        apply hinj; dsimp only
        rw [← mul_smul_comm, ← PowerSeries.exp_sub_incompleteExpTrunc_pow hr k, ← pow_succ',
          PowerSeries.exp_sub_incompleteExpTrunc_pow hr (k + 1), smul_smul, Nat.factorial_succ]
        push_cast; ring_nf
      have hc := congrArg (fun f ↦ PowerSeries.coeff n f * t ^ n) hps
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondAssocPow, smul_eq_mul,
        Finset.sum_mul] at hc
      have hsum_eq : ∑ i ∈ Finset.range (n + 1),
          (PowerSeries.coeff i (PowerSeries.exp ℝ - PowerSeries.incompleteExpTrunc ℝ (r - 1)) *
            PowerSeries.coeff (n - i) (PowerSeries.stirlingSecondAssocPow ℝ r k)) * t ^ n =
          ∑ i ∈ Finset.range (n + 1), u i * a k (n - i) := Finset.sum_congr rfl fun i hi ↦ by
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_incompleteExpTrunc,
          PowerSeries.coeff_stirlingSecondAssocPow, show t ^ n = t ^ i * t ^ (n - i) from
            by rw [← pow_add, Nat.add_sub_of_le hin]]
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, u, a]
        split_ifs <;> try omega
        · simp
        · ring
      rw [hsum_eq] at hc
      rw [eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0), hc]
      dsimp only [a]; simp; ring
    have hlim_eq : L * (L ^ k / (k.factorial : ℝ)) / (k + 1 : ℝ) =
        (Real.exp t - ∑ i ∈ Finset.range r, t ^ i / (i.factorial : ℝ)) ^ (k + 1) /
          ((k + 1).factorial : ℝ) := by
      dsimp only [L]
      have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    exact hlim_eq ▸ (hmul.div_const (k + 1 : ℝ)).congr_fun hcoeff

/-- `tsum` form of `Real.hasSum_stirlingSecondAssoc_div_factorial`. -/
theorem tsum_stirlingSecondAssoc_div_factorial {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    (Real.exp t - ∑ i ∈ Finset.range r, t ^ i / (i.factorial : ℝ)) ^ k / (k.factorial : ℝ) =
      ∑' n : ℕ, (Nat.stirlingSecondAssoc r n k : ℝ) * t ^ n / (n.factorial : ℝ) :=
  (hasSum_stirlingSecondAssoc_div_factorial hr k t).tsum_eq.symm

end Real

/-! ### Non-vacuity and separation witness -/

namespace Nat

/-- Non-vacuity and separation witness on `Fin 4`, `ℚ⟦X⟧`, and `ℝ`: verifies the upper-bounded
`Finpartition` count (`3` vs `7` unrestricted `2`-block partitions of `Fin 4`), stabilization at
`l = 3`, and strict separation on formal power series `ℚ⟦X⟧` for both `stirlingSecondLePow` and
`stirlingSecondAssocPow`. -/
theorem exists_restrictedStirlingLe_witness :
    Nontrivial (Fin 4) ∧ Nontrivial ℚ⟦X⟧ ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
          #P.parts = 2 ∧ ∀ B ∈ P.parts, #B ≤ 2} = 3 ∧
      stirlingSecondLe 2 4 2 < (4 : ℕ).stirlingSecond 2 ∧
      stirlingSecondLe 3 4 2 = (4 : ℕ).stirlingSecond 2 ∧
      PowerSeries.stirlingSecondLePow ℚ 2 2 ≠ PowerSeries.stirlingSecondPow ℚ 2 ∧
      PowerSeries.stirlingSecondAssocPow ℚ 2 2 ≠ PowerSeries.stirlingSecondPow ℚ 2 := by
  have hS2_4_2 : stirlingSecondLe 2 4 2 = 3 := by
    rw [stirlingSecondLe_succ_succ_of_pos (by decide)]
    simp [Finset.sum_range_succ, stirlingSecondLe_one_right]
  have hP4 : #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
      #P.parts = 2 ∧ ∀ B ∈ P.parts, #B ≤ 2} = 3 := by
    convert Finpartition.card_filter_card_parts_eq_all_le (Finset.univ : Finset (Fin 4)) 2 2
    rw [Finset.card_univ, Fintype.card_fin, hS2_4_2]
  have h42 : (4 : ℕ).stirlingSecond 2 = 7 := by decide
  have hlt : stirlingSecondLe 2 4 2 < (4 : ℕ).stirlingSecond 2 := by
    rw [hS2_4_2, h42]; decide
  have hstab : stirlingSecondLe 3 4 2 = (4 : ℕ).stirlingSecond 2 :=
    stirlingSecondLe_eq_stirlingSecond_of_le (by decide)
  refine ⟨inferInstance, inferInstance, hP4, hlt, hstab, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h4 := congrArg (PowerSeries.coeff 4) heq
    rw [PowerSeries.coeff_stirlingSecondLePow, PowerSeries.coeff_stirlingSecondPow, hS2_4_2,
      h42] at h4
    simp [Nat.factorial] at h4
  · have h3 := congrArg (PowerSeries.coeff 3) heq
    rw [PowerSeries.coeff_stirlingSecondAssocPow, PowerSeries.coeff_stirlingSecondPow,
      stirlingSecondAssoc_eq_zero_of_lt_mul (by decide) (by decide : 3 < 2 * 2)] at h3
    have h32 : (3 : ℕ).stirlingSecond 2 = 3 := by decide
    rw [h32] at h3
    norm_num [Nat.factorial] at h3

end Nat
