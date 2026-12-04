module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced Binomial Sums and Cardinality-Constrained Subset Sum Extrema

This module develops two closely related finite combinatorial optimization tools on canonical
`Mathlib` carriers:

- **Balanced binomial sums (`Nat.balancedChooseTwo`)**: For `S, N : ℕ`, the minimum sum of
  `aᵢ.choose 2` over `S` natural numbers summing to `N`, given explicitly by splitting `N` as
  `N % S` copies of `N / S + 1` and `S - N % S` copies of `N / S`:
  `(N % S) * (N / S + 1).choose 2 + (S - N % S) * (N / S).choose 2`.
  We establish the arithmetic API (zero, small-`N` vanishing, successor recurrence, monotonicity),
  the discrete Jensen / convexity lower bound `Nat.balancedChooseTwo_le_sum_choose_two` over any
  nonempty `Finset ι`, the exact equality characterization
  `Nat.sum_choose_two_eq_balancedChooseTwo_iff` (all values differ by at most `1`), and
  attainment `Nat.exists_balanced_sum_choose_two`.
- **Cardinality-constrained subset sum extrema (`Finset.minCardSum`, `Finset.maxCardSum`)**: For a
  finite set `s : Finset ι`, weight function `f : ι → α` into a linearly ordered commutative
  additive monoid, and target cardinality `k : ℕ`, the minimum and maximum of `∑ i ∈ t, f i` over
  all `t ⊆ s` of cardinality `k` (defaulting to `0` when `s.card < k`). We establish boundary
  evaluations, subset extremality and attainment, monotonicity in `k` (for nonnegative weights) and
  in `f`, congruence, order-homomorphism and `Nat.cast`/`Int.cast` preservation, and exact
  equivalence with prefix sums of sorted multisets `(s.val.map f).sort`.
- **Non-vacuity and sharpness witnesses**: Concrete evaluations of `Nat.balancedChooseTwo`, strict
  separation between balanced and unbalanced tuples, and exact `Finset.minCardSum` /
  `Finset.maxCardSum` evaluations on a 4-element set.

## Main declarations

- Balanced binomial sums: `Nat.balancedChooseTwo`, `Nat.balancedChooseTwo_def`,
  `Nat.balancedChooseTwo_zero_right`, `Nat.balancedChooseTwo_eq_zero_of_le`,
  `Nat.balancedChooseTwo_succ`, `Nat.balancedChooseTwo_mono_right`,
  `Nat.balancedChooseTwo_le_sum_choose_two`, `Nat.sum_choose_two_eq_balancedChooseTwo_iff`,
  `Nat.exists_balanced_sum_choose_two`.
- Subset sum extrema: `Finset.minCardSum`, `Finset.maxCardSum`, `Finset.minCardSum_def`,
  `Finset.maxCardSum_def`, `Finset.minCardSum_zero`, `Finset.maxCardSum_zero`,
  `Finset.minCardSum_card`, `Finset.maxCardSum_card`, `Finset.minCardSum_eq_zero_of_lt`,
  `Finset.maxCardSum_eq_zero_of_lt`, `Finset.minCardSum_le_sum`, `Finset.sum_le_maxCardSum`,
  `Finset.exists_subset_sum_eq_minCardSum`, `Finset.exists_subset_sum_eq_maxCardSum`,
  `Finset.minCardSum_le_maxCardSum`, `Finset.minCardSum_mono_card`,
  `Finset.maxCardSum_mono_card`, `Finset.minCardSum_le_minCardSum`,
  `Finset.maxCardSum_le_maxCardSum`, `Finset.minCardSum_congr`, `Finset.maxCardSum_congr`,
  `Finset.map_minCardSum`, `Finset.map_maxCardSum`, `Nat.cast_minCardSum`,
  `Nat.cast_maxCardSum`, `Int.cast_minCardSum`, `Int.cast_maxCardSum`,
  `Finset.minCardSum_eq_sort_take_sum`, `Finset.maxCardSum_eq_sort_take_sum`.
- Witnesses: `Nat.balancedChooseTwo_witnesses`, `Finset.minCardSum_maxCardSum_witness`.
-/

@[expose] public section

open scoped Finset

/-! ### Part A: Balanced Binomial Sums -/

namespace Nat

/-- Minimum possible sum of `aᵢ.choose 2` over `S` natural numbers summing to `N`, achieved by
taking `N % S` copies of `N / S + 1` and `S - N % S` copies of `N / S`. -/
def balancedChooseTwo (S N : ℕ) : ℕ :=
  (N % S) * (N / S + 1).choose 2 + (S - N % S) * (N / S).choose 2

/-- Definitional unfolding of `Nat.balancedChooseTwo`. -/
theorem balancedChooseTwo_def (S N : ℕ) :
    balancedChooseTwo S N =
      (N % S) * (N / S + 1).choose 2 + (S - N % S) * (N / S).choose 2 :=
  rfl

@[simp, grind =]
theorem balancedChooseTwo_zero_right (S : ℕ) : balancedChooseTwo S 0 = 0 := by
  simp [balancedChooseTwo]

/-- When `0 < S` and `N ≤ S`, every balanced part is at most `1`, so `balancedChooseTwo S N = 0`.
(Sharpness: at `N = S + 1` with `S ≥ 1`, `balancedChooseTwo S (S + 1) = 1 > 0`.) -/
theorem balancedChooseTwo_eq_zero_of_le {S N : ℕ} (hS : 0 < S) (hN : N ≤ S) :
    balancedChooseTwo S N = 0 := by
  rw [balancedChooseTwo]
  rcases eq_or_lt_of_le hN with rfl | hlt
  · simp [Nat.div_self hS]
  · rw [Nat.div_eq_of_lt hlt]
    simp

/-- Successor recurrence: for `0 < S`, incrementing `N` adds `N / S` to `balancedChooseTwo S N`
(sharp: at `S = 0` Euclidean division degenerates, while for `S ≥ 1` the step holds for all
`N`). -/
theorem balancedChooseTwo_succ {S : ℕ} (hS : 0 < S) (N : ℕ) :
    balancedChooseTwo S (N + 1) = balancedChooseTwo S N + N / S := by
  rw [balancedChooseTwo, balancedChooseTwo]
  set q := N / S
  set r := N % S
  have hr : r < S := Nat.mod_lt N hS
  have hN : N = q * S + r := (Nat.div_add_mod' N S).symm
  have hchoose : (q + 1).choose 2 = q.choose 2 + q := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  by_cases hwrap : r + 1 < S
  · have hdiv : (N + 1) / S = q := by
      rw [hN, add_assoc]
      exact Nat.div_eq_of_lt_le (by omega) (by nlinarith)
    have hmod : (N + 1) % S = r + 1 := by
      rw [hN, add_assoc, Nat.mul_add_mod', Nat.mod_eq_of_lt hwrap]
    rw [hdiv, hmod, hchoose]
    zify [hr.le, hwrap.le]
    ring
  · have hr_eq : r + 1 = S := by omega
    have hN1 : N + 1 = (q + 1) * S := by rw [hN, add_assoc, hr_eq]; ring
    have hdiv : (N + 1) / S = q + 1 := by rw [hN1, Nat.mul_div_cancel _ hS]
    have hmod : (N + 1) % S = 0 := by rw [hN1, Nat.mul_mod_left]
    have hsub : S - r = 1 := by omega
    rw [hdiv, hmod, hsub, zero_mul, zero_add, Nat.sub_zero, one_mul, hchoose]
    have hrS : r = S - 1 := by omega
    have hsplit : S * (q.choose 2 + q) = (S - 1) * (q.choose 2 + q) + 1 * (q.choose 2 + q) := by
      rw [← add_mul, Nat.sub_add_cancel hS]
    rw [hsplit, hrS]
    ring

/-- Monotonicity of `balancedChooseTwo S` in `N` when `0 < S`. -/
theorem balancedChooseTwo_mono_right {S : ℕ} (hS : 0 < S) :
    Monotone (balancedChooseTwo S) :=
  monotone_nat_of_le_succ fun N ↦ by rw [balancedChooseTwo_succ hS]; exact Nat.le_add_right _ _

private lemma choose_two_transfer_lt {a b : ℕ} (hab : b + 2 ≤ a) :
    (a - 1).choose 2 + (b + 1).choose 2 < a.choose 2 + b.choose 2 := by
  have ha : a = (a - 1) + 1 := by omega
  have h1 : a.choose 2 = (a - 1).choose 2 + (a - 1) := by
    conv_lhs => rw [ha, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have h2 : (b + 1).choose 2 = b.choose 2 + b := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

private lemma sum_choose_two_balanced_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℕ} (hbal : ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j + 1) :
    ∑ i ∈ s, (f i).choose 2 = balancedChooseTwo s.card (∑ i ∈ s, f i) := by
  classical
  have hS : 0 < s.card := hs.card_pos
  have hex : ∃ m ∈ s, ∀ j ∈ s, f m ≤ f j := by
    obtain ⟨v, hv, hveq⟩ := (s.image f).exists_mem_eq_inf' (hs.image f) id
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨m, hm, fun j hj ↦ ?_⟩
    have hle_j : (s.image f).inf' (hs.image f) id ≤ f j :=
      Finset.inf'_le id (Finset.mem_image_of_mem f hj)
    rwa [hveq] at hle_j
  obtain ⟨m, hm, hmin⟩ := hex
  have hle : ∀ i ∈ s, f m ≤ f i ∧ f i ≤ f m + 1 :=
    fun i hi ↦ ⟨hmin i hi, hbal i hi m hm⟩
  let A := s.filter fun i ↦ f i = f m + 1
  let B := s.filter fun i ↦ f i = f m
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rw [Finset.mem_filter] at hiA hiB
    omega
  have hunion : A ∪ B = s := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases hle i hi with ⟨h1, h2⟩
      have hcases : f i = f m ∨ f i = f m + 1 := by omega
      rcases hcases with h | h
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl ⟨hi, h⟩
  have hcard : A.card + B.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum : ∑ i ∈ s, f i = s.card * f m + A.card := by
    have hA : ∑ i ∈ A, f i = A.card * (f m + 1) := by
      have hcongr : ∑ i ∈ A, f i = ∑ _i ∈ A, (f m + 1) :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      rw [hcongr, Finset.sum_const, Nat.nsmul_eq_mul]
    have hB : ∑ i ∈ B, f i = B.card * f m := by
      have hcongr : ∑ i ∈ B, f i = ∑ _i ∈ B, f m :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      rw [hcongr, Finset.sum_const, Nat.nsmul_eq_mul]
    calc ∑ i ∈ s, f i = ∑ i ∈ A ∪ B, f i := by rw [hunion]
      _ = ∑ i ∈ A, f i + ∑ i ∈ B, f i := Finset.sum_union hdisj
      _ = A.card * (f m + 1) + B.card * f m := by rw [hA, hB]
      _ = (A.card + B.card) * f m + A.card := by ring
      _ = s.card * f m + A.card := by rw [hcard]
  have hsum_choose : ∑ i ∈ s, (f i).choose 2 =
      A.card * (f m + 1).choose 2 + B.card * (f m).choose 2 := by
    rw [← hunion, Finset.sum_union hdisj]
    have hA : ∑ i ∈ A, (f i).choose 2 = A.card * (f m + 1).choose 2 := by
      have hcongr : ∑ i ∈ A, (f i).choose 2 = ∑ _i ∈ A, (f m + 1).choose 2 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, Nat.nsmul_eq_mul]
    have hB : ∑ i ∈ B, (f i).choose 2 = B.card * (f m).choose 2 := by
      have hcongr : ∑ i ∈ B, (f i).choose 2 = ∑ _i ∈ B, (f m).choose 2 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, Nat.nsmul_eq_mul]
    rw [hA, hB]
  rw [hsum_choose, hsum, balancedChooseTwo]
  by_cases hfull : A.card = s.card
  · have hB0 : B.card = 0 := by omega
    have hsum' : s.card * f m + A.card = s.card * (f m + 1) := by rw [hfull]; ring
    rw [hsum', Nat.mul_div_right _ hS, Nat.mul_mod_right, zero_mul, zero_add, Nat.sub_zero,
      hfull, hB0, zero_mul, add_zero]
  · have hAlt : A.card < s.card := by omega
    have hdiv : (s.card * f m + A.card) / s.card = f m := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hAlt,
        zero_add]
    have hmod : (s.card * f m + A.card) % s.card = A.card := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hAlt]
    rw [hdiv, hmod, show s.card - A.card = B.card by omega]

private lemma exists_balanced_eq_and_le_sum_choose_two {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (N : ℕ) :
    ∀ k : ℕ, ∀ f : ι → ℕ, ∑ i ∈ s, f i = N → ∑ i ∈ s, (f i).choose 2 = k →
      balancedChooseTwo s.card N ≤ k ∧
        (k = balancedChooseTwo s.card N → ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j + 1) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro f hsum hk
    by_cases hbal : ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j + 1
    · have heq := sum_choose_two_balanced_eq hs hbal
      rw [hsum, hk] at heq
      exact ⟨heq.symm.le, fun _ ↦ hbal⟩
    · push Not at hbal
      rcases hbal with ⟨a, ha, b, hb, hba⟩
      have hab_ne : a ≠ b := fun h ↦ by subst h; omega
      let g : ι → ℕ := fun i ↦ if i = a then f a - 1 else if i = b then f b + 1 else f i
      have hsplit_s : s = insert a (insert b ((s.erase a).erase b)) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hi
          by_cases hia : i = a
          · exact Or.inl hia
          · by_cases hib : i = b
            · exact Or.inr (Or.inl hib)
            · exact Or.inr (Or.inr ⟨hib, hia, hi⟩)
        · rintro (rfl | rfl | ⟨_, _, hi⟩) <;> assumption
      have ha_not : a ∉ insert b ((s.erase a).erase b) := by
        simp [hab_ne, Finset.mem_erase]
      have hb_not : b ∉ (s.erase a).erase b := by
        simp [Finset.mem_erase]
      have hsum_g : ∑ i ∈ s, g i = N := by
        rw [← hsum]
        have hsum_f : ∑ i ∈ s, f i =
            f a + (f b + ∑ i ∈ (s.erase a).erase b, f i) := by
          conv_lhs => rw [hsplit_s]
          rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not]
        have hsum_g' : ∑ i ∈ s, g i =
            g a + (g b + ∑ i ∈ (s.erase a).erase b, g i) := by
          conv_lhs => rw [hsplit_s]
          rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not]
        have hrest : ∑ i ∈ (s.erase a).erase b, g i =
            ∑ i ∈ (s.erase a).erase b, f i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          simp [g, hia, hib]
        have hga : g a = f a - 1 := by simp [g]
        have hgb : g b = f b + 1 := by simp [g, hab_ne.symm]
        rw [hsum_g', hsum_f, hga, hgb, hrest]
        omega
      have hk_g : ∑ i ∈ s, (g i).choose 2 < k := by
        rw [← hk]
        have hsum_f : ∑ i ∈ s, (f i).choose 2 =
            (f a).choose 2 + ((f b).choose 2 + ∑ i ∈ (s.erase a).erase b, (f i).choose 2) := by
          conv_lhs => rw [hsplit_s]
          rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not]
        have hsum_g' : ∑ i ∈ s, (g i).choose 2 =
            (g a).choose 2 + ((g b).choose 2 + ∑ i ∈ (s.erase a).erase b, (g i).choose 2) := by
          conv_lhs => rw [hsplit_s]
          rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not]
        have hrest : ∑ i ∈ (s.erase a).erase b, (g i).choose 2 =
            ∑ i ∈ (s.erase a).erase b, (f i).choose 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          simp [g, hia, hib]
        have hga : g a = f a - 1 := by simp [g]
        have hgb : g b = f b + 1 := by simp [g, hab_ne.symm]
        rw [hsum_g', hsum_f, hga, hgb, hrest]
        have hlt := choose_two_transfer_lt (by omega : f b + 2 ≤ f a)
        omega
      obtain ⟨hbal_le, _⟩ := ih (∑ i ∈ s, (g i).choose 2) hk_g g hsum_g rfl
      refine ⟨hbal_le.trans hk_g.le, fun heq ↦ ?_⟩
      omega

/-- Discrete Jensen / convexity lower bound: for any nonempty finite index set `s` and
function `f : ι → ℕ`, the sum of `(f i).choose 2` is bounded below by
`Nat.balancedChooseTwo s.card (∑ i ∈ s, f i)`. -/
theorem balancedChooseTwo_le_sum_choose_two {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℕ) :
    balancedChooseTwo s.card (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (f i).choose 2 :=
  (exists_balanced_eq_and_le_sum_choose_two hs (∑ i ∈ s, f i)
    (∑ i ∈ s, (f i).choose 2) f rfl rfl).1

/-- Exact equality characterization: for nonempty `s` and `f : ι → ℕ`,
`∑ i ∈ s, (f i).choose 2 = Nat.balancedChooseTwo s.card (∑ i ∈ s, f i)` if and only if
the values of `f` on `s` differ by at most `1`. -/
theorem sum_choose_two_eq_balancedChooseTwo_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℕ) :
    ∑ i ∈ s, (f i).choose 2 = balancedChooseTwo s.card (∑ i ∈ s, f i) ↔
      ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j + 1 := by
  refine ⟨fun heq ↦ ?_, fun hbal ↦ sum_choose_two_balanced_eq hs hbal⟩
  exact (exists_balanced_eq_and_le_sum_choose_two hs (∑ i ∈ s, f i)
    (∑ i ∈ s, (f i).choose 2) f rfl rfl).2 heq

/-- Attainment: for any nonempty finite set `s` and any `N : ℕ`, there exists `f : ι → ℕ` summing
to `N` on `s` with all values in `{N / s.card, N / s.card + 1}` and achieving
`balancedChooseTwo s.card N`. -/
theorem exists_balanced_sum_choose_two {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (N : ℕ) :
    ∃ f : ι → ℕ, ∑ i ∈ s, f i = N ∧
      (∀ i ∈ s, f i = N / s.card ∨ f i = N / s.card + 1) ∧
      ∑ i ∈ s, (f i).choose 2 = balancedChooseTwo s.card N := by
  classical
  have hr : N % s.card ≤ s.card := (Nat.mod_lt N hs.card_pos).le
  obtain ⟨A, hAs, hAcard⟩ := Finset.exists_subset_card_eq hr
  let f : ι → ℕ := fun i ↦ if i ∈ A then N / s.card + 1 else N / s.card
  have hsum_eq : ∑ i ∈ s, f i = N := by
    have hsplit : ∑ i ∈ s, f i = ∑ i ∈ A, f i + ∑ i ∈ s \ A, f i := by
      rw [← Finset.sum_sdiff hAs, add_comm]
    have hA : ∑ i ∈ A, f i = A.card * (N / s.card + 1) := by
      have hcongr : ∑ i ∈ A, f i = ∑ _i ∈ A, (N / s.card + 1) :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
      rw [hcongr, Finset.sum_const, Nat.nsmul_eq_mul]
    have hB : ∑ i ∈ s \ A, f i = (s \ A).card * (N / s.card) := by
      have hcongr : ∑ i ∈ s \ A, f i = ∑ _i ∈ s \ A, (N / s.card) :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_sdiff.mp hi).2
      rw [hcongr, Finset.sum_const, Nat.nsmul_eq_mul]
    rw [hsplit, hA, hB, Finset.card_sdiff_of_subset hAs, hAcard]
    have hmul : (N % s.card) * (N / s.card + 1) + (s.card - N % s.card) * (N / s.card) =
        s.card * (N / s.card) + N % s.card := by
      have h1 : (N % s.card) * (N / s.card + 1) + (s.card - N % s.card) * (N / s.card) =
          (N % s.card + (s.card - N % s.card)) * (N / s.card) + N % s.card := by ring
      rw [h1, Nat.add_sub_cancel' hr]
    rw [hmul, Nat.div_add_mod]
  refine ⟨f, hsum_eq, fun i _ ↦ by by_cases hi : i ∈ A <;> simp [f, hi], ?_⟩
  have hbal : ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j + 1 := fun i _ j _ ↦ by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [f, hi, hj]
    · simp [f, hi, hj]
    · simp [f, hi, hj]; omega
    · simp [f, hi, hj]
  rw [sum_choose_two_balanced_eq hs hbal, hsum_eq]

end Nat

/-! ### Part B: Cardinality-Constrained Subset Sum Extrema -/

namespace Finset

section CardSumDefs

variable {ι α : Type*} [AddCommMonoid α] [LinearOrder α]

/-- Minimum sum of `f` over all subsets `t ⊆ s` of cardinality `k` (defaulting to `0` when
`s.card < k`). -/
def minCardSum (s : Finset ι) (f : ι → α) (k : ℕ) : α :=
  if h : (s.powersetCard k).Nonempty then (s.powersetCard k).inf' h fun t ↦ ∑ i ∈ t, f i else 0

/-- Maximum sum of `f` over all subsets `t ⊆ s` of cardinality `k` (defaulting to `0` when
`s.card < k`). -/
def maxCardSum (s : Finset ι) (f : ι → α) (k : ℕ) : α :=
  if h : (s.powersetCard k).Nonempty then (s.powersetCard k).sup' h fun t ↦ ∑ i ∈ t, f i else 0

/-- Definitional unfolding of `Finset.minCardSum`. -/
theorem minCardSum_def (s : Finset ι) (f : ι → α) (k : ℕ) :
    s.minCardSum f k =
      if h : (s.powersetCard k).Nonempty then
        (s.powersetCard k).inf' h fun t ↦ ∑ i ∈ t, f i
      else 0 :=
  rfl

/-- Definitional unfolding of `Finset.maxCardSum`. -/
theorem maxCardSum_def (s : Finset ι) (f : ι → α) (k : ℕ) :
    s.maxCardSum f k =
      if h : (s.powersetCard k).Nonempty then
        (s.powersetCard k).sup' h fun t ↦ ∑ i ∈ t, f i
      else 0 :=
  rfl

@[simp, grind =]
theorem minCardSum_zero (s : Finset ι) (f : ι → α) : s.minCardSum f 0 = 0 := by
  simp [minCardSum, Finset.powersetCard_zero]

@[simp, grind =]
theorem maxCardSum_zero (s : Finset ι) (f : ι → α) : s.maxCardSum f 0 = 0 := by
  simp [maxCardSum, Finset.powersetCard_zero]

@[simp, grind =]
theorem minCardSum_card (s : Finset ι) (f : ι → α) : s.minCardSum f s.card = ∑ i ∈ s, f i := by
  have h : (s.powersetCard s.card).Nonempty := Finset.powersetCard_nonempty.mpr le_rfl
  rw [minCardSum, dite_eq_left h]
  apply le_antisymm
  · exact Finset.inf'_le (fun t ↦ ∑ i ∈ t, f i) (Finset.mem_powersetCard.mpr ⟨Subset.rfl, rfl⟩)
  · refine Finset.le_inf' _ _ fun t ht ↦ ?_
    rcases Finset.mem_powersetCard.mp ht with ⟨hts, hcard⟩
    rw [Finset.eq_of_subset_of_card_le hts hcard.ge]

@[simp, grind =]
theorem maxCardSum_card (s : Finset ι) (f : ι → α) : s.maxCardSum f s.card = ∑ i ∈ s, f i := by
  have h : (s.powersetCard s.card).Nonempty := Finset.powersetCard_nonempty.mpr le_rfl
  rw [maxCardSum, dite_eq_left h]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun t ht ↦ ?_
    rcases Finset.mem_powersetCard.mp ht with ⟨hts, hcard⟩
    rw [Finset.eq_of_subset_of_card_le hts hcard.ge]
  · exact Finset.le_sup' (fun t ↦ ∑ i ∈ t, f i) (Finset.mem_powersetCard.mpr ⟨Subset.rfl, rfl⟩)

/-- Guarded fallback: `s.minCardSum f k = 0` when `s.card < k`. -/
theorem minCardSum_eq_zero_of_lt {s : Finset ι} (f : ι → α) {k : ℕ} (hk : s.card < k) :
    s.minCardSum f k = 0 := by
  have h : ¬ (s.powersetCard k).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    omega
  simp [minCardSum, h]

/-- Guarded fallback: `s.maxCardSum f k = 0` when `s.card < k`. -/
theorem maxCardSum_eq_zero_of_lt {s : Finset ι} (f : ι → α) {k : ℕ} (hk : s.card < k) :
    s.maxCardSum f k = 0 := by
  have h : ¬ (s.powersetCard k).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    omega
  simp [maxCardSum, h]

/-- Extremality of `minCardSum`: every `k`-element subset `t ⊆ s` satisfies
`s.minCardSum f k ≤ ∑ i ∈ t, f i`. -/
theorem minCardSum_le_sum {s t : Finset ι} (f : ι → α) {k : ℕ} (ht : t ⊆ s) (hcard : t.card = k) :
    s.minCardSum f k ≤ ∑ i ∈ t, f i := by
  have hmem : t ∈ s.powersetCard k := Finset.mem_powersetCard.mpr ⟨ht, hcard⟩
  have hne : (s.powersetCard k).Nonempty := ⟨t, hmem⟩
  rw [minCardSum, dite_eq_left hne]
  exact Finset.inf'_le (fun u ↦ ∑ i ∈ u, f i) hmem

/-- Extremality of `maxCardSum`: every `k`-element subset `t ⊆ s` satisfies
`∑ i ∈ t, f i ≤ s.maxCardSum f k`. -/
theorem sum_le_maxCardSum {s t : Finset ι} (f : ι → α) {k : ℕ} (ht : t ⊆ s) (hcard : t.card = k) :
    ∑ i ∈ t, f i ≤ s.maxCardSum f k := by
  have hmem : t ∈ s.powersetCard k := Finset.mem_powersetCard.mpr ⟨ht, hcard⟩
  have hne : (s.powersetCard k).Nonempty := ⟨t, hmem⟩
  rw [maxCardSum, dite_eq_left hne]
  exact Finset.le_sup' (fun u ↦ ∑ i ∈ u, f i) hmem

/-- Attainment for `minCardSum`: for `k ≤ s.card`, some `k`-element subset `t ⊆ s` attains
`s.minCardSum f k`. -/
theorem exists_subset_sum_eq_minCardSum {s : Finset ι} (f : ι → α) {k : ℕ} (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ ∑ i ∈ t, f i = s.minCardSum f k := by
  have hne : (s.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨t, htmem, hteq⟩ := (s.powersetCard k).exists_mem_eq_inf' hne fun t ↦ ∑ i ∈ t, f i
  rcases Finset.mem_powersetCard.mp htmem with ⟨hts, hcard⟩
  exact ⟨t, hts, hcard, by rw [minCardSum, dite_eq_left hne, hteq]⟩

/-- Attainment for `maxCardSum`: for `k ≤ s.card`, some `k`-element subset `t ⊆ s` attains
`s.maxCardSum f k`. -/
theorem exists_subset_sum_eq_maxCardSum {s : Finset ι} (f : ι → α) {k : ℕ} (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ ∑ i ∈ t, f i = s.maxCardSum f k := by
  have hne : (s.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨t, htmem, hteq⟩ := (s.powersetCard k).exists_mem_eq_sup' hne fun t ↦ ∑ i ∈ t, f i
  rcases Finset.mem_powersetCard.mp htmem with ⟨hts, hcard⟩
  exact ⟨t, hts, hcard, by rw [maxCardSum, dite_eq_left hne, hteq]⟩

/-- For `k ≤ s.card`, `s.minCardSum f k ≤ s.maxCardSum f k`. -/
theorem minCardSum_le_maxCardSum {s : Finset ι} (f : ι → α) {k : ℕ} (hk : k ≤ s.card) :
    s.minCardSum f k ≤ s.maxCardSum f k := by
  obtain ⟨t, hts, hcard, hteq⟩ := exists_subset_sum_eq_minCardSum f hk
  exact hteq ▸ sum_le_maxCardSum f hts hcard

end CardSumDefs

section CardSumMono

variable {ι α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Monotonicity of `minCardSum` in `k` for nonnegative weights on `s`. -/
theorem minCardSum_mono_card {s : Finset ι} {f : ι → α} (hf : ∀ i ∈ s, 0 ≤ f i)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ s.card) :
    s.minCardSum f k₁ ≤ s.minCardSum f k₂ := by
  obtain ⟨t₂, ht₂s, hcard₂, hteq₂⟩ := exists_subset_sum_eq_minCardSum f hk₂
  obtain ⟨t₁, ht₁t₂, hcard₁⟩ := Finset.exists_subset_card_eq (hcard₂ ▸ hk)
  have ht₁s : t₁ ⊆ s := ht₁t₂.trans ht₂s
  have hsum : ∑ i ∈ t₁, f i ≤ ∑ i ∈ t₂, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg ht₁t₂ fun i hi _ ↦ hf i (ht₂s hi)
  exact (minCardSum_le_sum f ht₁s hcard₁).trans (hsum.trans hteq₂.le)

/-- Monotonicity of `maxCardSum` in `k` for nonnegative weights on `s`. -/
theorem maxCardSum_mono_card {s : Finset ι} {f : ι → α} (hf : ∀ i ∈ s, 0 ≤ f i)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ s.card) :
    s.maxCardSum f k₁ ≤ s.maxCardSum f k₂ := by
  classical
  obtain ⟨t₁, ht₁s, hcard₁, hteq₁⟩ := exists_subset_sum_eq_maxCardSum f (hk.trans hk₂)
  have hdiff : k₂ - k₁ ≤ (s \ t₁).card := by
    rw [Finset.card_sdiff_of_subset ht₁s, hcard₁]
    omega
  obtain ⟨u, hus, hucard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint t₁ u := Finset.disjoint_left.mpr fun x hx hxu ↦
    (Finset.mem_sdiff.mp (hus hxu)).2 hx
  have ht₂s : t₁ ∪ u ⊆ s := Finset.union_subset ht₁s (hus.trans Finset.sdiff_subset)
  have hcard₂ : (t₁ ∪ u).card = k₂ := by
    rw [Finset.card_union_of_disjoint hdisj, hcard₁, hucard]
    omega
  have hsum : ∑ i ∈ t₁, f i ≤ ∑ i ∈ t₁ ∪ u, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun i hi _ ↦ hf i (ht₂s hi)
  exact hteq₁.symm.le.trans (hsum.trans (sum_le_maxCardSum f ht₂s hcard₂))

/-- Monotonicity of `minCardSum` in the weight function `f`. -/
theorem minCardSum_le_minCardSum {s : Finset ι} {f g : ι → α} (hfg : ∀ i ∈ s, f i ≤ g i) (k : ℕ) :
    s.minCardSum f k ≤ s.minCardSum g k := by
  by_cases hk : k ≤ s.card
  · obtain ⟨t, hts, hcard, hteq⟩ := exists_subset_sum_eq_minCardSum g hk
    exact (minCardSum_le_sum f hts hcard).trans
      ((Finset.sum_le_sum fun i hi ↦ hfg i (hts hi)).trans hteq.le)
  · have hlt : s.card < k := by omega
    rw [minCardSum_eq_zero_of_lt f hlt, minCardSum_eq_zero_of_lt g hlt]

/-- Monotonicity of `maxCardSum` in the weight function `f`. -/
theorem maxCardSum_le_maxCardSum {s : Finset ι} {f g : ι → α} (hfg : ∀ i ∈ s, f i ≤ g i) (k : ℕ) :
    s.maxCardSum f k ≤ s.maxCardSum g k := by
  by_cases hk : k ≤ s.card
  · obtain ⟨t, hts, hcard, hteq⟩ := exists_subset_sum_eq_maxCardSum f hk
    exact hteq.symm.le.trans
      ((Finset.sum_le_sum fun i hi ↦ hfg i (hts hi)).trans (sum_le_maxCardSum g hts hcard))
  · have hlt : s.card < k := by omega
    rw [maxCardSum_eq_zero_of_lt f hlt, maxCardSum_eq_zero_of_lt g hlt]

/-- Congruence for `minCardSum`. -/
theorem minCardSum_congr {s₁ s₂ : Finset ι} {f g : ι → α} (hs : s₁ = s₂)
    (hfg : ∀ i ∈ s₂, f i = g i) (k : ℕ) :
    s₁.minCardSum f k = s₂.minCardSum g k := by
  subst hs
  exact le_antisymm
    (minCardSum_le_minCardSum (fun i hi ↦ (hfg i hi).le) k)
    (minCardSum_le_minCardSum (fun i hi ↦ (hfg i hi).symm.le) k)

/-- Congruence for `maxCardSum`. -/
theorem maxCardSum_congr {s₁ s₂ : Finset ι} {f g : ι → α} (hs : s₁ = s₂)
    (hfg : ∀ i ∈ s₂, f i = g i) (k : ℕ) :
    s₁.maxCardSum f k = s₂.maxCardSum g k := by
  subst hs
  exact le_antisymm
    (maxCardSum_le_maxCardSum (fun i hi ↦ (hfg i hi).le) k)
    (maxCardSum_le_maxCardSum (fun i hi ↦ (hfg i hi).symm.le) k)

end CardSumMono

section Hom

variable {ι α β : Type*} [AddCommMonoid α] [LinearOrder α] [AddCommMonoid β] [LinearOrder β]

/-- Order-preserving additive monoid homomorphisms preserve `Finset.minCardSum`. -/
theorem map_minCardSum (φ : α →+o β) (s : Finset ι) (f : ι → α) (k : ℕ) :
    φ (s.minCardSum f k) = s.minCardSum (fun i ↦ φ (f i)) k := by
  by_cases hne : (s.powersetCard k).Nonempty
  · rw [minCardSum, dite_eq_left hne, minCardSum, dite_eq_left hne]
    have hinf := Finset.apply_inf'_eq_inf'_comp (β := Finset ι) (α := α) (γ := β)
      hne φ (fun x y ↦ φ.monotone'.map_inf x y) (f := fun t ↦ ∑ i ∈ t, f i)
    rw [hinf]
    refine Finset.inf'_congr hne rfl fun t _ ↦ ?_
    simp [map_sum]
  · rw [minCardSum, dite_eq_right hne, minCardSum, dite_eq_right hne, map_zero]

/-- Order-preserving additive monoid homomorphisms preserve `Finset.maxCardSum`. -/
theorem map_maxCardSum (φ : α →+o β) (s : Finset ι) (f : ι → α) (k : ℕ) :
    φ (s.maxCardSum f k) = s.maxCardSum (fun i ↦ φ (f i)) k := by
  by_cases hne : (s.powersetCard k).Nonempty
  · rw [maxCardSum, dite_eq_left hne, maxCardSum, dite_eq_left hne]
    have hsup := Finset.apply_sup'_eq_sup'_comp (β := Finset ι) (α := α) (γ := β)
      hne φ (fun x y ↦ φ.monotone'.map_sup x y) (f := fun t ↦ ∑ i ∈ t, f i)
    rw [hsup]
    refine Finset.sup'_congr hne rfl fun t _ ↦ ?_
    simp [map_sum]
  · rw [maxCardSum, dite_eq_right hne, maxCardSum, dite_eq_right hne, map_zero]

end Hom

section SortPrefix

private lemma exists_subset_map_eq_of_sublist {ι α : Type*}
    {s : Finset ι} {f : ι → α} {L : List α} (hperm : (L : Multiset α) = s.val.map f)
    {M : List α} (hsub : List.Sublist M L) :
    ∃ t ⊆ s, t.card = M.length ∧ (t.val.map f) = (M : Multiset α) := by
  classical
  have hMle : (M : Multiset α) ≤ s.val.map f := by
    rw [← hperm]
    exact Multiset.coe_le.mpr hsub.subperm
  obtain ⟨u, hus, hucard, humap⟩ :
      ∃ u : Multiset ι, u ≤ s.val ∧ u.card = M.length ∧ u.map f = (M : Multiset α) := by
    clear hperm hsub
    induction M generalizing s with
    | nil => exact ⟨0, Multiset.zero_le _, rfl, rfl⟩
    | cons a M ih =>
      have ha_mem : a ∈ s.val.map f := Multiset.mem_of_le hMle (by simp)
      obtain ⟨x, hxs, rfl⟩ := Multiset.mem_map.mp ha_mem
      have hMle' : (M : Multiset α) ≤ (s.erase x).val.map f := by
        rw [Finset.erase_val, Multiset.map_erase_of_mem f s.val hxs]
        have hcons : f x ::ₘ (M : Multiset α) ≤ s.val.map f := hMle
        have hcons' : f x ::ₘ (M : Multiset α) ≤ f x ::ₘ (s.val.map f).erase (f x) := by
          rwa [Multiset.cons_erase ha_mem]
        exact (Multiset.cons_le_cons_iff _).mp hcons'
      obtain ⟨u', hu'le, hu'card, hu'map⟩ := ih (s := s.erase x) hMle'
      refine ⟨x ::ₘ u', ?_, by simp [hu'card], by simp [hu'map]⟩
      have h1 : x ::ₘ u' ≤ x ::ₘ (s.erase x).val := Multiset.cons_le_cons x hu'le
      rwa [Finset.erase_val, Multiset.cons_erase hxs] at h1
  have hunodup : u.Nodup := Multiset.nodup_of_le hus s.nodup
  exact ⟨⟨u, hunodup⟩, fun x hx ↦ Multiset.mem_of_le hus hx, hucard, humap⟩

private lemma list_sum_take_le_of_pairwise {α : Type*} [AddCommMonoid α] [Preorder α]
    [IsOrderedAddMonoid α] {r : α → α → Prop} (hr : ∀ x y, r x y → x ≤ y)
    {L : List α} (hL : L.Pairwise r) :
    ∀ {M : List α}, List.Sublist M L → (L.take M.length).sum ≤ M.sum := by
  induction L with
  | nil =>
    intro M hsub
    cases hsub
    simp
  | cons a L ih =>
    intro M hsub
    cases hsub with
    | cons _ hsub' =>
      have hL' : L.Pairwise r := hL.of_cons
      cases M with
      | nil => simp
      | cons b M' =>
        have ha : a ≤ b := hr a b ((List.pairwise_cons.mp hL).1 b (hsub'.mem (by simp)))
        have ih1 : (L.take M'.length).sum ≤ M'.sum := by
          have hsub_drop : List.Sublist M' L :=
            (List.Sublist.cons b (List.Sublist.refl M')).trans hsub'
          exact ih hL' hsub_drop
        simpa [List.take_succ_cons, List.sum_cons] using add_le_add ha ih1
    | cons_cons _ hsub' =>
      simpa [List.take_succ_cons, List.sum_cons] using
        add_le_add_right (ih hL.of_cons hsub') a

private lemma list_sum_le_take_of_pairwise {α : Type*} [AddCommMonoid α] [Preorder α]
    [IsOrderedAddMonoid α] {r : α → α → Prop} (hr : ∀ x y, r x y → y ≤ x)
    {L : List α} (hL : L.Pairwise r) :
    ∀ {M : List α}, List.Sublist M L → M.sum ≤ (L.take M.length).sum := by
  induction L with
  | nil =>
    intro M hsub
    cases hsub
    simp
  | cons a L ih =>
    intro M hsub
    cases hsub with
    | cons _ hsub' =>
      have hL' : L.Pairwise r := hL.of_cons
      cases M with
      | nil => simp
      | cons b M' =>
        have ha : b ≤ a := hr a b ((List.pairwise_cons.mp hL).1 b (hsub'.mem (by simp)))
        have ih1 : M'.sum ≤ (L.take M'.length).sum := by
          have hsub_drop : List.Sublist M' L :=
            (List.Sublist.cons b (List.Sublist.refl M')).trans hsub'
          exact ih hL' hsub_drop
        simpa [List.take_succ_cons, List.sum_cons] using add_le_add ha ih1
    | cons_cons _ hsub' =>
      simpa [List.take_succ_cons, List.sum_cons] using
        add_le_add_right (ih hL.of_cons hsub') a

variable {ι α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Sorted-prefix characterization of `Finset.minCardSum`: for `k ≤ s.card`, `s.minCardSum f k`
equals the sum of the first `k` elements of the ascendingly sorted multiset `(s.val.map f).sort`. -/
theorem minCardSum_eq_sort_take_sum (s : Finset ι) (f : ι → α) {k : ℕ} (hk : k ≤ s.card) :
    s.minCardSum f k = (((s.val.map f).sort (· ≤ ·)).take k).sum := by
  let L := (s.val.map f).sort (· ≤ ·)
  have hLsort : (L : Multiset α) = s.val.map f := Multiset.sort_eq _ _
  have hLlen : L.length = s.card := by simp [L]
  have htake_sub : List.Sublist (L.take k) L := List.take_sublist k L
  have htake_len : (L.take k).length = k := List.length_take_of_le (hLlen ▸ hk)
  obtain ⟨t₀, ht₀s, ht₀card, ht₀map⟩ := exists_subset_map_eq_of_sublist hLsort htake_sub
  have ht₀sum : ∑ i ∈ t₀, f i = (L.take k).sum := by
    rw [Finset.sum_eq_multiset_sum, ht₀map, Multiset.sum_coe]
  apply le_antisymm
  · exact (minCardSum_le_sum f ht₀s (ht₀card.trans htake_len)).trans ht₀sum.le
  · obtain ⟨t, hts, hcard, hteq⟩ := exists_subset_sum_eq_minCardSum f hk
    have hsubperm : t.val.map f ≤ s.val.map f :=
      Multiset.map_le_map (Finset.val_le_iff.mpr hts)
    rw [← hLsort] at hsubperm
    obtain ⟨l, hl⟩ := Quotient.exists_rep (t.val.map f)
    rw [← hl] at hsubperm
    obtain ⟨M, hMperm, hMsub⟩ := Multiset.coe_le.mp hsubperm
    have hMcoe : (M : Multiset α) = t.val.map f := by
      rw [← hl]
      exact Multiset.coe_eq_coe.mpr hMperm
    have hMlen : M.length = k := by
      have := congrArg Multiset.card hMcoe
      simpa [hcard] using this
    have hMsum : M.sum = ∑ i ∈ t, f i := by
      rw [← Multiset.sum_coe, hMcoe, Finset.sum_eq_multiset_sum]
    have hle := list_sum_take_le_of_pairwise (fun x y hxy ↦ hxy) (Multiset.pairwise_sort _ _) hMsub
    rw [hMlen, hMsum, hteq] at hle
    exact hle

/-- Sorted-prefix characterization of `Finset.maxCardSum`: for `k ≤ s.card`, `s.maxCardSum f k`
equals the sum of the first `k` elements of the descendingly sorted multiset
`(s.val.map f).sort (· ≥ ·)`. -/
theorem maxCardSum_eq_sort_take_sum (s : Finset ι) (f : ι → α) {k : ℕ} (hk : k ≤ s.card) :
    s.maxCardSum f k = (((s.val.map f).sort (· ≥ ·)).take k).sum := by
  let L := (s.val.map f).sort (· ≥ ·)
  have hLsort : (L : Multiset α) = s.val.map f := Multiset.sort_eq _ _
  have hLlen : L.length = s.card := by simp [L]
  have htake_sub : List.Sublist (L.take k) L := List.take_sublist k L
  have htake_len : (L.take k).length = k := List.length_take_of_le (hLlen ▸ hk)
  obtain ⟨t₀, ht₀s, ht₀card, ht₀map⟩ := exists_subset_map_eq_of_sublist hLsort htake_sub
  have ht₀sum : ∑ i ∈ t₀, f i = (L.take k).sum := by
    rw [Finset.sum_eq_multiset_sum, ht₀map, Multiset.sum_coe]
  apply le_antisymm
  · obtain ⟨t, hts, hcard, hteq⟩ := exists_subset_sum_eq_maxCardSum f hk
    have hsubperm : t.val.map f ≤ s.val.map f :=
      Multiset.map_le_map (Finset.val_le_iff.mpr hts)
    rw [← hLsort] at hsubperm
    obtain ⟨l, hl⟩ := Quotient.exists_rep (t.val.map f)
    rw [← hl] at hsubperm
    obtain ⟨M, hMperm, hMsub⟩ := Multiset.coe_le.mp hsubperm
    have hMcoe : (M : Multiset α) = t.val.map f := by
      rw [← hl]
      exact Multiset.coe_eq_coe.mpr hMperm
    have hMlen : M.length = k := by
      have := congrArg Multiset.card hMcoe
      simpa [hcard] using this
    have hMsum : M.sum = ∑ i ∈ t, f i := by
      rw [← Multiset.sum_coe, hMcoe, Finset.sum_eq_multiset_sum]
    have hle := list_sum_le_take_of_pairwise (fun x y hxy ↦ hxy) (Multiset.pairwise_sort _ _) hMsub
    rw [hMlen, hMsum, hteq] at hle
    exact hle
  · exact ht₀sum.symm.le.trans (sum_le_maxCardSum f ht₀s (ht₀card.trans htake_len))

end SortPrefix

end Finset

section Casts

namespace Nat

variable {ι α : Type*} [Semiring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Casting `Finset.minCardSum` from `ℕ` to an ordered semiring `α`. -/
theorem cast_minCardSum (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    ((s.minCardSum f k : ℕ) : α) = s.minCardSum (fun i ↦ (f i : α)) k :=
  Finset.map_minCardSum ⟨Nat.castAddMonoidHom α, Nat.mono_cast⟩ s f k

/-- Casting `Finset.maxCardSum` from `ℕ` to an ordered semiring `α`. -/
theorem cast_maxCardSum (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    ((s.maxCardSum f k : ℕ) : α) = s.maxCardSum (fun i ↦ (f i : α)) k :=
  Finset.map_maxCardSum ⟨Nat.castAddMonoidHom α, Nat.mono_cast⟩ s f k

end Nat

namespace Int

variable {ι α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Casting `Finset.minCardSum` from `ℤ` to an ordered ring `α`. -/
theorem cast_minCardSum (s : Finset ι) (f : ι → ℤ) (k : ℕ) :
    ((s.minCardSum f k : ℤ) : α) = s.minCardSum (fun i ↦ (f i : α)) k :=
  Finset.map_minCardSum ⟨Int.castAddHom α, Int.cast_mono⟩ s f k

/-- Casting `Finset.maxCardSum` from `ℤ` to an ordered ring `α`. -/
theorem cast_maxCardSum (s : Finset ι) (f : ι → ℤ) (k : ℕ) :
    ((s.maxCardSum f k : ℤ) : α) = s.maxCardSum (fun i ↦ (f i : α)) k :=
  Finset.map_maxCardSum ⟨Int.castAddHom α, Int.cast_mono⟩ s f k

end Int

end Casts

/-! ### Part C: Concrete Non-Vacuity & Sharpness Witnesses -/

namespace Nat

/-- Concrete evaluation and strict separation witnesses for `Nat.balancedChooseTwo`:
- `balancedChooseTwo 3 7 = 5` (values `3, 2, 2`) and `balancedChooseTwo 3 3 = 0` (values `1, 1, 1`).
- Balanced tuple `![3, 2, 2]` achieves the minimum `5`, whereas unbalanced `![4, 2, 1]` has sum `7`
  and strictly larger binomial sum `6 > 5`, and fails the `|f i - f j| ≤ 1` condition. -/
theorem balancedChooseTwo_witnesses :
    balancedChooseTwo 3 7 = 5 ∧
    balancedChooseTwo 3 3 = 0 ∧
    (∑ i : Fin 3, (![3, 2, 2] i : ℕ) = 7 ∧
      ∑ i : Fin 3, (![3, 2, 2] i : ℕ).choose 2 = balancedChooseTwo 3 7) ∧
    (∑ i : Fin 3, (![4, 2, 1] i : ℕ) = 7 ∧
      balancedChooseTwo 3 7 < ∑ i : Fin 3, (![4, 2, 1] i : ℕ).choose 2) ∧
    (∃ i j : Fin 3, ¬ ((![4, 2, 1] i : ℕ) ≤ (![4, 2, 1] j : ℕ) + 1)) := by
  refine ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  exact ⟨0, 2, by decide⟩

end Nat

namespace Finset

/-- Concrete evaluation witness for `Finset.minCardSum` and `Finset.maxCardSum` on a 4-element
set with integer weights `![5, -2, 3, 1]` and `k = 2`: minimum sum is `-1` (`{-2, 1}`), maximum sum
is `8` (`{5, 3}`), and `k = 5 > 4` falls back to `0`. -/
theorem minCardSum_maxCardSum_witness :
    (Finset.univ : Finset (Fin 4)).minCardSum (![5, -2, 3, 1] : Fin 4 → ℤ) 2 = -1 ∧
    (Finset.univ : Finset (Fin 4)).maxCardSum (![5, -2, 3, 1] : Fin 4 → ℤ) 2 = 8 ∧
    (Finset.univ : Finset (Fin 4)).minCardSum (![5, -2, 3, 1] : Fin 4 → ℤ) 5 = 0 ∧
    (Finset.univ : Finset (Fin 4)).maxCardSum (![5, -2, 3, 1] : Fin 4 → ℤ) 5 = 0 := by
  let f : Fin 4 → ℤ := ![5, -2, 3, 1]
  have hval : (Finset.univ : Finset (Fin 4)).val.map f = ([-2, 1, 3, 5] : List ℤ) := by
    have huniv : (Finset.univ : Finset (Fin 4)).val = ([0, 1, 2, 3] : List (Fin 4)) := by decide
    rw [huniv, Multiset.map_coe]
    exact Multiset.coe_eq_coe.mpr (by decide)
  have hval' : (Finset.univ : Finset (Fin 4)).val.map f = ([5, 3, 1, -2] : List ℤ) := by
    rw [hval]
    exact Multiset.coe_eq_coe.mpr (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.minCardSum_eq_sort_take_sum _ _ (by decide)]
    change (((Finset.univ : Finset (Fin 4)).val.map f).sort (· ≤ ·) |>.take 2).sum = -1
    rw [hval, Multiset.coe_sort,
      (List.mergeSort_perm _ _).eq_of_pairwise' (List.pairwise_mergeSort' _ _) (by decide)]
    norm_num
  · rw [Finset.maxCardSum_eq_sort_take_sum _ _ (by decide)]
    change (((Finset.univ : Finset (Fin 4)).val.map f).sort (· ≥ ·) |>.take 2).sum = 8
    rw [hval', Multiset.coe_sort,
      (List.mergeSort_perm _ _).eq_of_pairwise' (List.pairwise_mergeSort' _ _) (by decide)]
    norm_num
  · exact Finset.minCardSum_eq_zero_of_lt _ (by decide)
  · exact Finset.maxCardSum_eq_zero_of_lt _ (by decide)

end Finset
