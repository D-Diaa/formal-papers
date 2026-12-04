module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Łuczak's Counting Bounds for Bounded-Product Positive Integer Tuples and Lists

This module develops finite-set models, recursive counting identities, harmonic-sum logarithmic
bounds, and Łuczak-type upper bounds for positive integer sequences whose entrywise product is
bounded above by a natural-number cutoff $m$ or a real cutoff $x$.

1. **Fixed-length tuples (`Nat.boundedProdTuples`, `Nat.luczakCount`)**: for $m, k \in \mathbb{N}$,
   `Nat.boundedProdTuples m k` is the finite set of tuples $a : \mathrm{Fin}\; k \to \mathbb{N}$
   with $a_i \ge 1$ and $\prod_i a_i \le m$, of cardinality `Nat.luczakCount m k`. Splitting off
   the last coordinate yields the unconditional recurrence
   `luczakCount m (k + 1) = ∑ d ∈ Finset.Icc 1 m, luczakCount (m / d) k`, specializing at `k = 2`
   to the Dirichlet divisor sum $\sum_{d=1}^{m} \lfloor m / d \rfloor$, and giving the sharp bound
   $$\mathrm{luczakCount}(m, k) \le m (1 + \log m)^{k - 1} \qquad (m \ge 1,\; k \ge 1).$$
2. **Variable-length lists (`Nat.boundedProdLists`, `Nat.luczakListCount`)**: for
   $m, k \in \mathbb{N}$, `Nat.boundedProdLists m k` is the finite set of positive integer lists of
   length $1 \le n \le k$ with product at most $m$. Its cardinality `Nat.luczakListCount m k`
   equals $\sum_{n=1}^{k} \mathrm{luczakCount}(m, n)$, satisfies the recurrence
   `luczakListCount m (k + 1) = m + ∑ d ∈ Finset.Icc 1 m, luczakListCount (m / d) k`, and obeys
   Łuczak's bound
   $$\mathrm{luczakListCount}(m, k) \le m (2 + \log m)^{k - 1} \qquad (m \ge 1,\; k \ge 1).$$
   Equality holds at $(m, k) = (1, 2)$ (`Nat.luczakListCount_sharp_one_two`), demonstrating that
   the additive constant $2$ cannot be reduced to $1$ for variable-length sequences.

## Main declarations

* `Nat.boundedProdTuples`, `Nat.boundedProdTuples_def`, `Nat.mem_boundedProdTuples_iff`,
  `Nat.boundedProdTuples_zero_left`, `Nat.boundedProdTuples_zero_right`,
  `Nat.boundedProdTuples_one_left`, `Nat.boundedProdTuples_mono_left`,
  `Nat.boundedProdTuples_nonempty_iff`, `Nat.mem_boundedProdTuples_floor_iff`.
* `Nat.luczakCount`, `Nat.luczakCount_def`, `Nat.luczakCount_zero_left`,
  `Nat.luczakCount_one_left`, `Nat.luczakCount_zero_right`, `Nat.luczakCount_one_right`,
  `Nat.luczakCount_mono_left`, `Nat.luczakCount_pos_iff`, `Nat.luczakCount_succ`,
  `Nat.luczakCount_two_right`.
* `Nat.boundedProdLists`, `Nat.boundedProdLists_def`, `Nat.mem_boundedProdLists_iff`,
  `Nat.boundedProdLists_zero_left`, `Nat.boundedProdLists_zero_right`,
  `Nat.boundedProdLists_mono_left`, `Nat.boundedProdLists_mono_right`,
  `Nat.boundedProdLists_nonempty_iff`, `Nat.mem_boundedProdLists_floor_iff`.
* `Nat.luczakListCount`, `Nat.luczakListCount_def`, `Nat.luczakListCount_eq_sum`,
  `Nat.luczakListCount_zero_left`, `Nat.luczakListCount_zero_right`,
  `Nat.luczakListCount_one_left`, `Nat.luczakListCount_one_right`,
  `Nat.luczakListCount_mono_left`, `Nat.luczakListCount_mono_right`,
  `Nat.luczakCount_le_luczakListCount`, `Nat.luczakListCount_succ`.
* `Nat.sum_inv_Icc_le_one_add_log`, `Nat.sum_inv_Icc_le_two_add_log`.
* `Nat.luczakCount_succ_le`, `Nat.luczakCount_le`, `Nat.boundedProdTuples_card_le`,
  `Nat.luczakCount_le_two_add_log`, `Nat.luczakCount_le_rpow`.
* `Nat.luczakListCount_succ_le`, `Nat.luczakListCount_le`, `Nat.luczakListCount_le_rpow`.
* `Nat.boundedProdTuples_floor_card_le`, `Nat.card_le_of_forall_mem_boundedProdTuples`,
  `Nat.card_le_two_add_log_of_forall_prod_le`, `Nat.boundedProdLists_floor_card_le`,
  `Nat.card_le_of_forall_mem_boundedProdLists`.
* `Nat.luczakCount_one_three`, `Nat.luczakCount_four_two`, `Nat.luczakCount_six_two`,
  `Nat.luczakListCount_one_two`, `Nat.luczakListCount_four_two`, `Nat.luczakListCount_six_two`,
  `Nat.exists_mem_and_not_mem_boundedProdTuples`, `Nat.exists_mem_and_not_mem_boundedProdLists`,
  `Nat.luczakListCount_sharp_one_two`.
-/

public section

namespace Nat

/-! ### Fixed-length bounded-product positive integer tuples -/

section BoundedProdTuples

/-- The finite set of length-`k` positive natural-number tuples whose product is at most `m`:
$\{a : \mathrm{Fin}\; k \to \mathbb{N} \mid (\forall i,\; 1 \le a_i) \wedge \prod_i a_i \le m\}$. -/
def boundedProdTuples (m k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter (fun a ↦ ∏ i, a i ≤ m)

/-- Unfolding identity for `Nat.boundedProdTuples`. -/
theorem boundedProdTuples_def (m k : ℕ) :
    boundedProdTuples m k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter (fun a ↦ ∏ i, a i ≤ m) := by
  rfl

/-- Unconditional membership characterization of `Nat.boundedProdTuples`. -/
@[simp, grind =]
theorem mem_boundedProdTuples_iff {m k : ℕ} {a : Fin k → ℕ} :
    a ∈ boundedProdTuples m k ↔ (∀ i, 1 ≤ a i) ∧ ∏ i, a i ≤ m := by
  simp only [boundedProdTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ⟨h1 i, ?_⟩, h2⟩⟩
  have hle : a i ≤ ∏ j : Fin k, a j := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
    exact Nat.le_mul_of_pos_right (a i) (Finset.one_le_prod fun j _ ↦ h1 j)
  exact hle.trans h2

/-- No positive tuple has product `≤ 0` (even when `k = 0`, where the empty product is `1`). -/
@[simp, grind =]
theorem boundedProdTuples_zero_left (k : ℕ) : boundedProdTuples 0 k = ∅ := by
  ext a
  simp only [mem_boundedProdTuples_iff, Finset.notMem_empty, iff_false, not_and, not_le]
  exact fun ha ↦ Finset.one_le_prod fun i _ ↦ ha i

/-- When `1 ≤ m`, the unique length-`0` tuple `Fin.elim0` satisfies the empty-product bound
`1 ≤ m`, so `boundedProdTuples m 0 = {Fin.elim0}`. -/
theorem boundedProdTuples_zero_right {m : ℕ} (hm : 1 ≤ m) :
    boundedProdTuples m 0 = {Fin.elim0} := by
  ext a
  simp only [mem_boundedProdTuples_iff, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, hm⟩⟩

/-- When `m = 1`, the only positive length-`k` tuple with product at most `1` is `fun _ ↦ 1`. -/
theorem boundedProdTuples_one_left (k : ℕ) : boundedProdTuples 1 k = {fun _ ↦ 1} := by
  ext a
  simp only [mem_boundedProdTuples_iff, Finset.mem_singleton]
  refine ⟨fun ⟨h1, hprod⟩ ↦ funext fun i ↦ ?_, fun h ↦ by subst h; exact ⟨fun _ ↦ le_rfl, by simp⟩⟩
  have hle : a i ≤ ∏ j : Fin k, a j := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
    exact Nat.le_mul_of_pos_right (a i) (Finset.one_le_prod fun j _ ↦ h1 j)
  have h1i := h1 i
  omega

/-- `Nat.boundedProdTuples` is monotone in the product bound `m`. -/
theorem boundedProdTuples_mono_left {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : ℕ) :
    boundedProdTuples m₁ k ⊆ boundedProdTuples m₂ k := fun _ ha ↦ by
  rw [mem_boundedProdTuples_iff] at ha ⊢; exact ⟨ha.1, ha.2.trans h⟩

/-- `Nat.boundedProdTuples m k` is nonempty if and only if `1 ≤ m`. -/
theorem boundedProdTuples_nonempty_iff {m k : ℕ} :
    (boundedProdTuples m k).Nonempty ↔ 1 ≤ m := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hm ↦ ⟨fun _ ↦ 1, by simp [hm]⟩⟩
  rw [mem_boundedProdTuples_iff] at ha
  exact (Finset.one_le_prod fun i _ ↦ ha.1 i).trans ha.2

/-- Membership characterization for a nonnegative real cutoff `x` via `⌊x⌋₊`. -/
theorem mem_boundedProdTuples_floor_iff {x : ℝ} (hx : 0 ≤ x) {k : ℕ} {a : Fin k → ℕ} :
    a ∈ boundedProdTuples ⌊x⌋₊ k ↔ (∀ i, 1 ≤ a i) ∧ ∏ i, (a i : ℝ) ≤ x := by
  rw [mem_boundedProdTuples_iff, Nat.le_floor_iff hx, Nat.cast_prod]

end BoundedProdTuples

/-! ### Fixed-length counting function and recurrence -/

section LuczakCount

/-- Number of length-`k` positive natural-number tuples with product at most `m`. -/
def luczakCount (m k : ℕ) : ℕ := (boundedProdTuples m k).card

/-- Unfolding identity for `Nat.luczakCount`. -/
theorem luczakCount_def (m k : ℕ) : luczakCount m k = (boundedProdTuples m k).card := by rfl

/-- No positive tuple has product `≤ 0`. -/
@[simp, grind =]
theorem luczakCount_zero_left (k : ℕ) : luczakCount 0 k = 0 := by simp [luczakCount]

/-- At `m = 1`, there is a unique length-`k` positive tuple with product `≤ 1`. -/
@[simp, grind =]
theorem luczakCount_one_left (k : ℕ) : luczakCount 1 k = 1 := by
  rw [luczakCount_def, boundedProdTuples_one_left, Finset.card_singleton]

/-- When `1 ≤ m`, there is exactly one length-`0` tuple with empty product `1 ≤ m`. -/
theorem luczakCount_zero_right {m : ℕ} (hm : 1 ≤ m) : luczakCount m 0 = 1 := by
  rw [luczakCount_def, boundedProdTuples_zero_right hm, Finset.card_singleton]

/-- For every `m`, there are exactly `m` length-`1` positive tuples with entry at most `m`. -/
@[simp, grind =]
theorem luczakCount_one_right (m : ℕ) : luczakCount m 1 = m := by
  rw [luczakCount_def]
  have hbij : (boundedProdTuples m 1).card = (Finset.Icc 1 m).card := by
    refine Finset.card_bij (fun a _ ↦ a 0) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun d hd ↦ ?_)
    · rw [mem_boundedProdTuples_iff] at ha
      exact Finset.mem_Icc.mpr ⟨ha.1 0, by simpa using ha.2⟩
    · funext i; simpa [Fin.eq_zero i] using h
    · rw [Finset.mem_Icc] at hd
      exact ⟨fun _ ↦ d, mem_boundedProdTuples_iff.mpr ⟨fun _ ↦ hd.1, by simpa using hd.2⟩, rfl⟩
  rw [hbij, Nat.card_Icc]; omega

/-- `Nat.luczakCount` is monotone in the product bound `m`. -/
theorem luczakCount_mono_left {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : ℕ) :
    luczakCount m₁ k ≤ luczakCount m₂ k :=
  Finset.card_le_card (boundedProdTuples_mono_left h k)

/-- `Nat.luczakCount m k` is strictly positive if and only if `1 ≤ m`. -/
theorem luczakCount_pos_iff {m k : ℕ} : 0 < luczakCount m k ↔ 1 ≤ m := by
  rw [luczakCount_def, Finset.card_pos, boundedProdTuples_nonempty_iff]

/-- Exact fiberwise recurrence for `Nat.luczakCount`, splitting off the last coordinate
$d = a_k \in \{1, \dots, m\}$. -/
theorem luczakCount_succ (m k : ℕ) :
    luczakCount m (k + 1) = ∑ d ∈ Finset.Icc 1 m, luczakCount (m / d) k := by
  rw [luczakCount_def]
  have hmaps : ∀ a ∈ boundedProdTuples m (k + 1), a (Fin.last k) ∈ Finset.Icc 1 m := by
    intro a ha
    rw [mem_boundedProdTuples_iff] at ha
    refine Finset.mem_Icc.mpr ⟨ha.1 (Fin.last k), ?_⟩
    have hle : a (Fin.last k) ≤ ∏ i : Fin (k + 1), a i := by
      rw [Fin.prod_univ_castSucc]
      exact Nat.le_mul_of_pos_left _ (Finset.one_le_prod fun i _ ↦ ha.1 (Fin.castSucc i))
    exact hle.trans ha.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  rw [luczakCount_def]
  refine Finset.card_bij (fun a _ ↦ Fin.init a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ hinit ↦ ?_)
    (fun b hb ↦ ?_)
  · rw [Finset.mem_filter, mem_boundedProdTuples_iff] at ha
    rw [mem_boundedProdTuples_iff]
    refine ⟨fun i ↦ ha.1.1 i.castSucc, (Nat.le_div_iff_mul_le hd.1).mpr ?_⟩
    simpa [Fin.init, Fin.prod_univ_castSucc, ha.2] using ha.1.2
  · rw [Finset.mem_filter] at ha₁ ha₂
    funext i
    exact Fin.lastCases (ha₁.2.trans ha₂.2.symm) (fun j ↦ congr_fun hinit j) i
  · rw [mem_boundedProdTuples_iff] at hb
    refine ⟨Fin.snoc b d, ?_, by simp⟩
    rw [Finset.mem_filter, mem_boundedProdTuples_iff]
    refine ⟨⟨fun i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hd.1)
      (fun j ↦ by simpa [Fin.snoc_castSucc] using hb.1 j) i, ?_⟩, by simp⟩
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    exact (Nat.le_div_iff_mul_le hd.1).mp hb.2

/-- Specialization to length `2`: `luczakCount m 2` equals the Dirichlet divisor sum
$\sum_{d=1}^{m} \lfloor m / d \rfloor$. -/
theorem luczakCount_two_right (m : ℕ) :
    luczakCount m 2 = ∑ d ∈ Finset.Icc 1 m, m / d := by
  rw [luczakCount_succ m 1]; simp

end LuczakCount

/-! ### Variable-length bounded-product positive integer lists -/

section BoundedProdLists

/-- The finite set of positive natural-number lists of length `1 ≤ l.length ≤ k` whose product is
at most `m`. -/
def boundedProdLists (m k : ℕ) : Finset (List ℕ) :=
  (Finset.Icc 1 k).biUnion fun n ↦ (boundedProdTuples m n).image List.ofFn

/-- Unfolding identity for `Nat.boundedProdLists`. -/
theorem boundedProdLists_def (m k : ℕ) :
    boundedProdLists m k =
      (Finset.Icc 1 k).biUnion fun n ↦ (boundedProdTuples m n).image List.ofFn := by
  rfl

/-- Unconditional membership characterization of `Nat.boundedProdLists`. -/
@[simp, grind =]
theorem mem_boundedProdLists_iff {m k : ℕ} {l : List ℕ} :
    l ∈ boundedProdLists m k ↔
      1 ≤ l.length ∧ l.length ≤ k ∧ (∀ a ∈ l, 1 ≤ a) ∧ l.prod ≤ m := by
  simp only [boundedProdLists, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    mem_boundedProdTuples_iff]
  constructor
  · rintro ⟨n, ⟨hn1, hnk⟩, a, ⟨h1, hprod⟩, rfl⟩
    refine ⟨by simpa using hn1, by simpa using hnk, ?_, by rwa [List.prod_ofFn]⟩
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact h1 i
  · rintro ⟨hlen1, hlenk, h1, hprod⟩
    refine ⟨l.length, ⟨hlen1, hlenk⟩, fun i : Fin l.length ↦ l[i.val], ⟨?_, ?_⟩,
      List.ofFn_getElem⟩
    · exact fun i ↦ h1 _ (List.getElem_mem _)
    · rw [← List.prod_ofFn, List.ofFn_getElem]
      exact hprod

/-- No positive list has product `≤ 0`. -/
@[simp, grind =]
theorem boundedProdLists_zero_left (k : ℕ) : boundedProdLists 0 k = ∅ := by
  ext l
  simp only [mem_boundedProdLists_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, h1, hprod⟩
  have hpos := List.one_le_prod_of_one_le h1
  omega

/-- No list has length `1 ≤ l.length ≤ 0`. -/
@[simp, grind =]
theorem boundedProdLists_zero_right (m : ℕ) : boundedProdLists m 0 = ∅ := by
  simp [boundedProdLists]

/-- `Nat.boundedProdLists` is monotone in the product bound `m`. -/
theorem boundedProdLists_mono_left {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : ℕ) :
    boundedProdLists m₁ k ⊆ boundedProdLists m₂ k := fun _ hl ↦ by
  rw [mem_boundedProdLists_iff] at hl ⊢; exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.trans h⟩

/-- `Nat.boundedProdLists` is monotone in the maximum length `k`. -/
theorem boundedProdLists_mono_right (m : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    boundedProdLists m k₁ ⊆ boundedProdLists m k₂ := fun _ hl ↦ by
  rw [mem_boundedProdLists_iff] at hl ⊢; exact ⟨hl.1, hl.2.1.trans h, hl.2.2.1, hl.2.2.2⟩

/-- `Nat.boundedProdLists m k` is nonempty if and only if `1 ≤ m` and `1 ≤ k`. -/
theorem boundedProdLists_nonempty_iff {m k : ℕ} :
    (boundedProdLists m k).Nonempty ↔ 1 ≤ m ∧ 1 ≤ k := by
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun ⟨hm, hk⟩ ↦ ⟨[1], by simp [hm, hk]⟩⟩
  rw [mem_boundedProdLists_iff] at hl
  exact ⟨(List.one_le_prod_of_one_le hl.2.2.1).trans hl.2.2.2, hl.1.trans hl.2.1⟩

/-- Membership characterization for `boundedProdLists` with a nonnegative real cutoff `x` via
`⌊x⌋₊`. -/
theorem mem_boundedProdLists_floor_iff {x : ℝ} (hx : 0 ≤ x) {k : ℕ} {l : List ℕ} :
    l ∈ boundedProdLists ⌊x⌋₊ k ↔
      1 ≤ l.length ∧ l.length ≤ k ∧ (∀ a ∈ l, 1 ≤ a) ∧ (l.prod : ℝ) ≤ x := by
  rw [mem_boundedProdLists_iff, Nat.le_floor_iff hx]

/-- Number of positive natural-number lists of length `1 ≤ n ≤ k` with product at most `m`. -/
def luczakListCount (m k : ℕ) : ℕ := (boundedProdLists m k).card

/-- Unfolding identity for `Nat.luczakListCount`. -/
theorem luczakListCount_def (m k : ℕ) : luczakListCount m k = (boundedProdLists m k).card := by
  rfl

/-- Decomposition of `Nat.luczakListCount` by list length:
$\mathrm{luczakListCount}(m, k) = \sum_{n=1}^{k} \mathrm{luczakCount}(m, n)$. -/
theorem luczakListCount_eq_sum (m k : ℕ) :
    luczakListCount m k = ∑ n ∈ Finset.Icc 1 k, luczakCount m n := by
  rw [luczakListCount_def, boundedProdLists_def]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ)
      fun n ↦ (boundedProdTuples m n).image List.ofFn := by
    intro n₁ _ n₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro l ⟨a₁, _, rfl⟩ ⟨a₂, _, hEq⟩
    have hlen := congr_arg List.length hEq
    simp only [List.length_ofFn] at hlen
    exact hne hlen.symm
  rw [Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [Finset.card_image_of_injective _ List.ofFn_injective, luczakCount_def]

/-- No positive list has product `≤ 0`. -/
@[simp, grind =]
theorem luczakListCount_zero_left (k : ℕ) : luczakListCount 0 k = 0 := by simp [luczakListCount]

/-- No list has length `1 ≤ n ≤ 0`. -/
@[simp, grind =]
theorem luczakListCount_zero_right (m : ℕ) : luczakListCount m 0 = 0 := by simp [luczakListCount]

/-- At `m = 1`, there are exactly `k` all-ones lists of length `1 ≤ n ≤ k`. -/
@[simp, grind =]
theorem luczakListCount_one_left (k : ℕ) : luczakListCount 1 k = k := by
  rw [luczakListCount_eq_sum]; simp

/-- At `k = 1`, there are exactly `m` singleton positive lists with entry `≤ m`. -/
@[simp, grind =]
theorem luczakListCount_one_right (m : ℕ) : luczakListCount m 1 = m := by
  rw [luczakListCount_eq_sum]; simp

/-- `Nat.luczakListCount` is monotone in the product bound `m`. -/
theorem luczakListCount_mono_left {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : ℕ) :
    luczakListCount m₁ k ≤ luczakListCount m₂ k :=
  Finset.card_le_card (boundedProdLists_mono_left h k)

/-- `Nat.luczakListCount` is monotone in the maximum length `k`. -/
theorem luczakListCount_mono_right (m : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    luczakListCount m k₁ ≤ luczakListCount m k₂ :=
  Finset.card_le_card (boundedProdLists_mono_right m h)

/-- Every fixed-length count `luczakCount m n` with `1 ≤ n ≤ k` is at most
`luczakListCount m k`. -/
theorem luczakCount_le_luczakListCount (m : ℕ) {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    luczakCount m n ≤ luczakListCount m k := by
  rw [luczakListCount_eq_sum]
  exact Finset.single_le_sum (f := fun j ↦ luczakCount m j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨hn, hnk⟩)

/-- Exact recurrence for `Nat.luczakListCount`:
$$\mathrm{luczakListCount}(m, k + 1) = m + \sum_{d=1}^{m}
  \mathrm{luczakListCount}(\lfloor m / d \rfloor, k).$$ -/
theorem luczakListCount_succ (m k : ℕ) :
    luczakListCount m (k + 1) = m + ∑ d ∈ Finset.Icc 1 m, luczakListCount (m / d) k := by
  rw [luczakListCount_eq_sum]
  have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), luczakCount_one_right]
  congr 1
  have hshift : ∑ n ∈ Finset.Icc 2 (k + 1), luczakCount m n =
      ∑ n ∈ Finset.Icc 1 k, luczakCount m (n + 1) := by
    refine Finset.sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
      (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · rw [Finset.mem_Icc] at hn
      exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hn; congr 1; omega
  rw [hshift]
  simp_rw [luczakCount_succ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (luczakListCount_eq_sum _ _).symm

end BoundedProdLists

/-! ### Elementary harmonic-sum logarithmic bounds -/

section HarmonicBound

/-- Elementary telescoping logarithmic upper bound for the harmonic sum: for every `m ≥ 1`,
$\sum_{d=1}^{m} d^{-1} \le 1 + \log m$. -/
theorem sum_inv_Icc_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, (d : ℝ)⁻¹ ≤ 1 + Real.log (m : ℝ) := by
  induction hm with
  | refl => simp
  | @step k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_right_of_le hk)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (_root_.div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at hlog
    have hid : 1 - (k : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ := by field_simp; ring
    push_cast
    linarith

/-- Weakened harmonic-sum bound with additive constant `2`: for every `m ≥ 1`,
$\sum_{d=1}^{m} d^{-1} \le 2 + \log m$. -/
theorem sum_inv_Icc_le_two_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, (d : ℝ)⁻¹ ≤ 2 + Real.log (m : ℝ) := by
  linarith [sum_inv_Icc_le_one_add_log hm]

end HarmonicBound

/-! ### Łuczak's counting bounds -/

section LuczakBounds

private lemma sum_div_add_log_pow_le {m k : ℕ} {c : ℝ} {f : ℕ → ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c)
    (hf : ∀ d, 1 ≤ d → d ≤ m →
      (f (m / d) : ℝ) ≤ ((m / d : ℕ) : ℝ) * (c + Real.log ((m / d : ℕ) : ℝ)) ^ k) :
    ∑ d ∈ Finset.Icc 1 m, (f (m / d) : ℝ) ≤
      (m : ℝ) * (c + Real.log (m : ℝ)) ^ k * (1 + Real.log (m : ℝ)) := by
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  calc
    ∑ d ∈ Finset.Icc 1 m, (f (m / d) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 m, (m : ℝ) * (c + Real.log (m : ℝ)) ^ k * (d : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd
        have hmd1 : 1 ≤ m / d := Nat.div_pos hd.2 hd.1
        have hmd_pos : (0 : ℝ) < ((m / d : ℕ) : ℝ) := Nat.cast_pos.mpr hmd1
        have hbase_nonneg : 0 ≤ c + Real.log ((m / d : ℕ) : ℝ) := by
          have := Real.log_nonneg (by exact_mod_cast hmd1 : (1 : ℝ) ≤ ((m / d : ℕ) : ℝ))
          linarith
        have hlog_le : Real.log ((m / d : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
          Real.log_le_log hmd_pos (by exact_mod_cast Nat.div_le_self m d)
        have hmul : ((m / d : ℕ) : ℝ) * (c + Real.log ((m / d : ℕ) : ℝ)) ^ k ≤
            ((m : ℝ) / (d : ℝ)) * (c + Real.log (m : ℝ)) ^ k :=
          mul_le_mul Nat.cast_div_le (pow_le_pow_left₀ hbase_nonneg (by linarith) k)
            (pow_nonneg hbase_nonneg k) (by positivity)
        calc
          (f (m / d) : ℝ) ≤ ((m / d : ℕ) : ℝ) * (c + Real.log ((m / d : ℕ) : ℝ)) ^ k :=
            hf d hd.1 hd.2
          _ ≤ ((m : ℝ) / (d : ℝ)) * (c + Real.log (m : ℝ)) ^ k := hmul
          _ = (m : ℝ) * (c + Real.log (m : ℝ)) ^ k * (d : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ = (m : ℝ) * (c + Real.log (m : ℝ)) ^ k * ∑ d ∈ Finset.Icc 1 m, (d : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ (m : ℝ) * (c + Real.log (m : ℝ)) ^ k * (1 + Real.log (m : ℝ)) := by
        gcongr
        exact sum_inv_Icc_le_one_add_log hm

private lemma floor_mul_add_log_pow_le {x : ℝ} (hx : 1 ≤ x) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    (⌊x⌋₊ : ℝ) * (c + Real.log (⌊x⌋₊ : ℝ)) ^ n ≤ x * (c + Real.log x) ^ n := by
  have hm : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hm_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr hm
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog_nonneg : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hm_pos hfl_le
  have hbase_nonneg : 0 ≤ c + Real.log (⌊x⌋₊ : ℝ) := by linarith
  exact mul_le_mul hfl_le (pow_le_pow_left₀ hbase_nonneg (by linarith) n)
    (pow_nonneg hbase_nonneg n) (by linarith)

/-- Sharp fixed-length Łuczak bound in successor form (avoiding natural subtraction): for all
`m ≥ 1` and `k : ℕ`, `luczakCount m (k + 1) ≤ m * (1 + log m) ^ k`. -/
theorem luczakCount_succ_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (luczakCount m (k + 1) : ℝ) ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) ^ k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [luczakCount_succ]
    push_cast
    refine (sum_div_add_log_pow_le hm le_rfl (f := fun n ↦ luczakCount n (k + 1))
      fun d hd1 hdm ↦ ih (Nat.div_pos hdm hd1)).trans_eq ?_
    rw [pow_succ, mul_assoc]

/-- Sharp fixed-length Łuczak bound: for all `m ≥ 1` and `k ≥ 1`,
`luczakCount m k ≤ m * (1 + log m) ^ (k - 1)`. -/
theorem luczakCount_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (luczakCount m k : ℝ) ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using luczakCount_succ_le hm j

/-- Cardinality form of `Nat.luczakCount_le` directly on `Nat.boundedProdTuples`. -/
theorem boundedProdTuples_card_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ((boundedProdTuples m k).card : ℝ) ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) ^ (k - 1) := by
  rw [← luczakCount_def]; exact luczakCount_le hm hk

/-- Fixed-length Łuczak bound with additive constant `2`: for all `m ≥ 1` and `k ≥ 1`,
`luczakCount m k ≤ m * (2 + log m) ^ (k - 1)`. -/
theorem luczakCount_le_two_add_log {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (luczakCount m k : ℝ) ≤ (m : ℝ) * (2 + Real.log (m : ℝ)) ^ (k - 1) := by
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  refine (luczakCount_le hm hk).trans ?_
  gcongr; linarith

/-- Real-exponent (`Real.rpow`) form of the sharp fixed-length bound for `y ≥ k - 1`. -/
theorem luczakCount_le_rpow {m k : ℕ} {y : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hy : ((k - 1 : ℕ) : ℝ) ≤ y) :
    (luczakCount m k : ℝ) ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) ^ y := by
  have hbase : 1 ≤ 1 + Real.log (m : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ (m : ℝ))]
  refine (luczakCount_le hm hk).trans ?_
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hy) (Nat.cast_nonneg m)

/-- Łuczak's variable-length counting bound in successor form (avoiding natural subtraction): for
`m ≥ 1` and `k : ℕ`, `luczakListCount m (k + 1) ≤ m * (2 + log m) ^ k`. -/
theorem luczakListCount_succ_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (luczakListCount m (k + 1) : ℝ) ≤ (m : ℝ) * (2 + Real.log (m : ℝ)) ^ k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [luczakListCount_succ]
    push_cast
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hpow_ge : 1 ≤ (2 + Real.log (m : ℝ)) ^ k := one_le_pow₀ (by linarith)
    have hsum := sum_div_add_log_pow_le hm (by norm_num : (1 : ℝ) ≤ 2)
      (f := fun n ↦ luczakListCount n (k + 1)) fun d hd1 hdm ↦ ih (Nat.div_pos hdm hd1)
    calc
      (m : ℝ) + ∑ d ∈ Finset.Icc 1 m, (luczakListCount (m / d) (k + 1) : ℝ)
        ≤ (m : ℝ) * (2 + Real.log (m : ℝ)) ^ k +
            (m : ℝ) * (2 + Real.log (m : ℝ)) ^ k * (1 + Real.log (m : ℝ)) := by
          gcongr; exact le_mul_of_one_le_right (Nat.cast_nonneg m) hpow_ge
      _ = (m : ℝ) * (2 + Real.log (m : ℝ)) ^ (k + 1) := by rw [pow_succ]; ring

/-- Łuczak's theorem for variable-length positive integer sequences: for all `m ≥ 1` and `k ≥ 1`,
`luczakListCount m k ≤ m * (2 + log m) ^ (k - 1)`. -/
theorem luczakListCount_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (luczakListCount m k : ℝ) ≤ (m : ℝ) * (2 + Real.log (m : ℝ)) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using luczakListCount_succ_le hm j

/-- Real-exponent (`Real.rpow`) form of Łuczak's variable-length bound for `y ≥ k - 1`. -/
theorem luczakListCount_le_rpow {m k : ℕ} {y : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hy : ((k - 1 : ℕ) : ℝ) ≤ y) :
    (luczakListCount m k : ℝ) ≤ (m : ℝ) * (2 + Real.log (m : ℝ)) ^ y := by
  have hbase : 1 ≤ 2 + Real.log (m : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ (m : ℝ))]
  refine (luczakListCount_le hm hk).trans ?_
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hy) (Nat.cast_nonneg m)

/-- Real-cutoff cardinality bound on `Nat.boundedProdTuples ⌊x⌋₊ k` for `1 ≤ x` and `1 ≤ k`. -/
theorem boundedProdTuples_floor_card_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    ((boundedProdTuples ⌊x⌋₊ k).card : ℝ) ≤ x * (1 + Real.log x) ^ (k - 1) :=
  (boundedProdTuples_card_le (Nat.floor_pos.mpr hx) hk).trans
    (floor_mul_add_log_pow_le hx zero_le_one (k - 1))

/-- Sharp real-cutoff cardinality bound for any finite set `s` of length-`k` positive integer tuples
whose product is at most `x` (`1 ≤ x`, `1 ≤ k`). -/
theorem card_le_of_forall_mem_boundedProdTuples {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k)
    (s : Finset (Fin k → ℕ))
    (hs : ∀ a ∈ s, (∀ i, 1 ≤ a i) ∧ ∏ i, (a i : ℝ) ≤ x) :
    (s.card : ℝ) ≤ x * (1 + Real.log x) ^ (k - 1) := by
  have hsub : s ⊆ boundedProdTuples ⌊x⌋₊ k := fun a ha ↦
    (mem_boundedProdTuples_floor_iff (by linarith)).mpr (hs a ha)
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (boundedProdTuples_floor_card_le hx hk)

/-- Real-cutoff cardinality bound with additive constant `2` for any finite set `s` of length-`k`
positive integer tuples whose product is at most `x` (`1 ≤ x`, `1 ≤ k`). -/
theorem card_le_two_add_log_of_forall_prod_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k)
    (s : Finset (Fin k → ℕ))
    (hs : ∀ a ∈ s, (∀ i, 1 ≤ a i) ∧ ∏ i, (a i : ℝ) ≤ x) :
    (s.card : ℝ) ≤ x * (2 + Real.log x) ^ (k - 1) := by
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  refine (card_le_of_forall_mem_boundedProdTuples hx hk s hs).trans ?_
  gcongr; linarith

/-- Real-cutoff cardinality bound on `Nat.boundedProdLists ⌊x⌋₊ k` for `1 ≤ x` and `1 ≤ k`. -/
theorem boundedProdLists_floor_card_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    ((boundedProdLists ⌊x⌋₊ k).card : ℝ) ≤ x * (2 + Real.log x) ^ (k - 1) := by
  rw [← luczakListCount_def]
  exact (luczakListCount_le (Nat.floor_pos.mpr hx) hk).trans
    (floor_mul_add_log_pow_le hx (by norm_num) (k - 1))

/-- Real-cutoff cardinality bound for any finite set `s` of positive integer lists of length
`1 ≤ l.length ≤ k` whose product is at most `x` (`1 ≤ x`, `1 ≤ k`). -/
theorem card_le_of_forall_mem_boundedProdLists {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k)
    (s : Finset (List ℕ))
    (hs : ∀ l ∈ s, 1 ≤ l.length ∧ l.length ≤ k ∧ (∀ a ∈ l, 1 ≤ a) ∧ (l.prod : ℝ) ≤ x) :
    (s.card : ℝ) ≤ x * (2 + Real.log x) ^ (k - 1) := by
  have hsub : s ⊆ boundedProdLists ⌊x⌋₊ k := fun l hl ↦
    (mem_boundedProdLists_floor_iff (by linarith)).mpr (hs l hl)
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (boundedProdLists_floor_card_le hx hk)

end LuczakBounds

/-! ### Concrete evaluations, non-vacuity, and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation: `luczakCount 1 3 = 1` (the unique tuple is `(1, 1, 1)`). -/
theorem luczakCount_one_three : luczakCount 1 3 = 1 := luczakCount_one_left 3

/-- Concrete evaluation: `luczakCount 4 2 = 8` (`4/1 + 4/2 + 4/3 + 4/4 = 8`). -/
theorem luczakCount_four_two : luczakCount 4 2 = 8 := by rw [luczakCount_two_right]; decide

/-- Concrete evaluation: `luczakCount 6 2 = 14` (`6 + 3 + 2 + 1 + 1 + 1 = 14`). -/
theorem luczakCount_six_two : luczakCount 6 2 = 14 := by rw [luczakCount_two_right]; decide

/-- Concrete evaluation: `luczakListCount 1 2 = 2` (the two lists are `[1]` and `[1, 1]`). -/
theorem luczakListCount_one_two : luczakListCount 1 2 = 2 := luczakListCount_one_left 2

/-- Concrete evaluation: `luczakListCount 4 2 = 12` (`4 + 8 = 12`). -/
theorem luczakListCount_four_two : luczakListCount 4 2 = 12 := by
  rw [luczakListCount_eq_sum]
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h12, Finset.sum_pair (by omega), luczakCount_one_right, luczakCount_four_two]

/-- Concrete evaluation: `luczakListCount 6 2 = 20` (`6 + 14 = 20`). -/
theorem luczakListCount_six_two : luczakListCount 6 2 = 20 := by
  rw [luczakListCount_eq_sum]
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h12, Finset.sum_pair (by omega), luczakCount_one_right, luczakCount_six_two]

/-- Non-vacuity and non-tautology witness for `Nat.boundedProdTuples`: at `(m, k) = (4, 2)`, the
tuple `(2, 2)` belongs to `boundedProdTuples 4 2`, while `(3, 3)` does not (`3 * 3 = 9 > 4`). -/
theorem exists_mem_and_not_mem_boundedProdTuples :
    ∃ a b : Fin 2 → ℕ, a ∈ boundedProdTuples 4 2 ∧ b ∉ boundedProdTuples 4 2 := by
  refine ⟨fun _ ↦ 2, fun _ ↦ 3, ?_, ?_⟩
  · rw [mem_boundedProdTuples_iff]; exact ⟨fun _ ↦ by omega, by decide⟩
  · rw [mem_boundedProdTuples_iff]
    rintro ⟨_, hprod⟩
    have : ∏ _ : Fin 2, (3 : ℕ) = 9 := by decide
    omega

/-- Non-vacuity and non-tautology witness for `Nat.boundedProdLists`: at `(m, k) = (4, 2)`,
`[2, 2] ∈ boundedProdLists 4 2`, whereas `[2, 3]`, `[1, 1, 1]`, and `[0]` are excluded. -/
theorem exists_mem_and_not_mem_boundedProdLists :
    [2, 2] ∈ boundedProdLists 4 2 ∧
      [2, 3] ∉ boundedProdLists 4 2 ∧
      [1, 1, 1] ∉ boundedProdLists 4 2 ∧
      [0] ∉ boundedProdLists 4 2 := by
  simp only [mem_boundedProdLists_iff]
  decide

/-- Sharpness of Łuczak's additive constant `2` for variable-length sequences: at `(m, k) = (1, 2)`,
`luczakListCount 1 2 = 2` achieves exact equality in `m * (2 + log m)^(k - 1)` and strictly exceeds
the fixed-length upper bound `m * (1 + log m)^(k - 1) = 1`. -/
theorem luczakListCount_sharp_one_two :
    (luczakListCount 1 2 : ℝ) = (1 : ℝ) * (2 + Real.log 1) ^ (2 - 1) ∧
      (1 : ℝ) * (1 + Real.log 1) ^ (2 - 1) < (luczakListCount 1 2 : ℝ) := by
  rw [luczakListCount_one_two]; norm_num

end Witnesses

end Nat
