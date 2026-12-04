module

public import PaperLib.Probability.RandomAssignment.Basic

/-!
# Deterministic Combinatorics of $\lambda$-Relaxed Partial Matchings and Cavity Games

This module develops the deterministic combinatorial framework for Wästlund's $\lambda$-relaxed
matching functional on finite bipartite graphs:

1. `IsPartialMatching`, `partialMatchings`, `partialCost`, and `minPartialCost`: finite partial
   matchings on vertex subsets $(A, B)$ with unmatched-vertex penalty $\lambda$ per unmatched
   vertex.
2. Cutoff invariance: replacing weights $W_{ij}$ by $\min(W_{ij}, 2\lambda)$ leaves
   `minPartialCost` unchanged, and no optimal matching uses an edge of weight $> 2\lambda$.
3. Exact cavity marginals `cavityL` / `cavityR`, universal bounds $[-\lambda, \lambda]$, and the
   exact min-plus cavity recursion.
4. Depth-$k$ bounding games `lowerGameL` / `upperGameL` sandwiching `cavityL` for every
   $k \in \mathbb{N}$.
5. Alternating-path reachability `CanReach` in the threshold graph $\{W_{ij} \le 2\lambda\}$ and
   deletion stability of the depth-$k$ bounding games.
6. Edge-inclusion and vertex-unmatched criteria for optimal partial matchings, row bounded
   differences ($\le 2\lambda$), and exact concavity/supergradient inequalities in $\lambda$.
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

section FinsetMinWith

/-- Minimum of a baseline value `b` and a finite family `f` over `s`. -/
def finsetMinWith {ι : Type*} (b : ℝ) (s : Finset ι) (f : ι → ℝ) : ℝ :=
  if h : s.Nonempty then min b (s.inf' h f) else b

lemma finsetMinWith_empty {ι : Type*} (b : ℝ) (f : ι → ℝ) :
    finsetMinWith b (∅ : Finset ι) f = b := by
  simp [finsetMinWith]

lemma finsetMinWith_le_base {ι : Type*} (b : ℝ) (s : Finset ι) (f : ι → ℝ) :
    finsetMinWith b s f ≤ b := by
  unfold finsetMinWith
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma finsetMinWith_le_apply {ι : Type*} (b : ℝ) {s : Finset ι} (f : ι → ℝ)
    {j : ι} (hj : j ∈ s) :
    finsetMinWith b s f ≤ f j := by
  unfold finsetMinWith
  rw [dite_eq_left ⟨j, hj⟩]
  exact (min_le_right _ _).trans (Finset.inf'_le f hj)

lemma le_finsetMinWith_iff {ι : Type*} {x b : ℝ} {s : Finset ι} {f : ι → ℝ} :
    x ≤ finsetMinWith b s f ↔ x ≤ b ∧ ∀ j ∈ s, x ≤ f j := by
  unfold finsetMinWith
  split_ifs with h
  · rw [le_min_iff, Finset.le_inf'_iff]
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true]

lemma finsetMinWith_mono {ι : Type*} {b₁ b₂ : ℝ} {s : Finset ι} {f₁ f₂ : ι → ℝ}
    (hb : b₁ ≤ b₂) (hf : ∀ j ∈ s, f₁ j ≤ f₂ j) :
    finsetMinWith b₁ s f₁ ≤ finsetMinWith b₂ s f₂ :=
  le_finsetMinWith_iff.mpr
    ⟨(finsetMinWith_le_base _ _ _).trans hb,
      fun j hj ↦ (finsetMinWith_le_apply _ _ hj).trans (hf j hj)⟩

lemma finsetMinWith_eq_of_ge_base {ι : Type*} {b : ℝ} {s₁ s₂ : Finset ι} {f₁ f₂ : ι → ℝ}
    (h1 : ∀ j ∈ s₁, f₁ j < b → j ∈ s₂ ∧ f₁ j = f₂ j)
    (h2 : ∀ j ∈ s₂, f₂ j < b → j ∈ s₁ ∧ f₁ j = f₂ j) :
    finsetMinWith b s₁ f₁ = finsetMinWith b s₂ f₂ := by
  apply le_antisymm
  · rw [le_finsetMinWith_iff]
    refine ⟨finsetMinWith_le_base _ _ _, fun j hj ↦ ?_⟩
    by_cases hlt : f₂ j < b
    · obtain ⟨hj1, heq⟩ := h2 j hj hlt
      exact heq ▸ finsetMinWith_le_apply b f₁ hj1
    · exact (finsetMinWith_le_base b s₁ f₁).trans (not_lt.mp hlt)
  · rw [le_finsetMinWith_iff]
    refine ⟨finsetMinWith_le_base _ _ _, fun j hj ↦ ?_⟩
    by_cases hlt : f₁ j < b
    · obtain ⟨hj2, heq⟩ := h1 j hj hlt
      exact heq.symm ▸ finsetMinWith_le_apply b f₂ hj2
    · exact (finsetMinWith_le_base b s₂ f₂).trans (not_lt.mp hlt)

lemma continuous_finset_inf' {ι α : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : α → ι → ℝ}
    (hf : ∀ j ∈ s, Continuous (fun a ↦ f a j)) :
    Continuous (fun a ↦ s.inf' hs (f a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa using hf j (Finset.mem_singleton_self j)
  | cons j t hjt ht ih =>
    have heq : (fun a ↦ (Finset.cons j t hjt).inf' (Finset.cons_nonempty hjt) (f a)) =
        fun a ↦ min (f a j) (t.inf' ht (f a)) := by
      ext a; exact Finset.inf'_cons ht (f a)
    rw [heq]
    exact (hf j (Finset.mem_cons_self j t)).min
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

lemma continuous_finsetMinWith {ι α : Type*} [TopologicalSpace α]
    (b : ℝ) (s : Finset ι) {f : α → ι → ℝ} (hf : ∀ j ∈ s, Continuous (fun a ↦ f a j)) :
    Continuous (fun a ↦ finsetMinWith b s (f a)) := by
  unfold finsetMinWith
  split_ifs with h
  · exact continuous_const.min (continuous_finset_inf' h hf)
  · exact continuous_const

end FinsetMinWith

section PartialMatchingDefs

variable {ι : Type*}

/-- Predicate that a finite set `M` of ordered pairs is a partial matching between `A` and `B`. -/
def IsPartialMatching (A B : Finset ι) (M : Finset (ι × ι)) : Prop :=
  (∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ B) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

instance decidableIsPartialMatching [DecidableEq ι] (A B : Finset ι) (M : Finset (ι × ι)) :
    Decidable (IsPartialMatching A B M) := by
  unfold IsPartialMatching
  infer_instance

/-- Finite set of all partial matchings between vertex subsets `A` and `B`. -/
def partialMatchings [DecidableEq ι] (A B : Finset ι) : Finset (Finset (ι × ι)) :=
  (A ×ˢ B).powerset.filter (IsPartialMatching A B)

lemma mem_partialMatchings_iff [DecidableEq ι] {A B : Finset ι} {M : Finset (ι × ι)} :
    M ∈ partialMatchings A B ↔ IsPartialMatching A B M := by
  simp only [partialMatchings, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_product]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun e he ↦ h.1 e he, h⟩⟩

lemma empty_mem_partialMatchings [DecidableEq ι] (A B : Finset ι) :
    (∅ : Finset (ι × ι)) ∈ partialMatchings A B := by
  rw [mem_partialMatchings_iff]
  simp [IsPartialMatching]

lemma partialMatchings_nonempty [DecidableEq ι] (A B : Finset ι) :
    (partialMatchings A B).Nonempty :=
  ⟨∅, empty_mem_partialMatchings A B⟩

lemma isPartialMatching_subset {A B : Finset ι} {M M' : Finset (ι × ι)}
    (hM : IsPartialMatching A B M) (hsub : M' ⊆ M) :
    IsPartialMatching A B M' :=
  ⟨fun e he ↦ hM.1 e (hsub he),
    fun e₁ h1 e₂ h2 ↦ hM.2.1 e₁ (hsub h1) e₂ (hsub h2),
    fun e₁ h1 e₂ h2 ↦ hM.2.2 e₁ (hsub h1) e₂ (hsub h2)⟩

lemma isPartialMatching_mono {A₁ A₂ B₁ B₂ : Finset ι} {M : Finset (ι × ι)}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hM : IsPartialMatching A₁ B₁ M) :
    IsPartialMatching A₂ B₂ M :=
  ⟨fun e he ↦ ⟨hA (hM.1 e he).1, hB (hM.1 e he).2⟩, hM.2.1, hM.2.2⟩

lemma isPartialMatching_insert [DecidableEq ι] {A B : Finset ι} {v j : ι} {M : Finset (ι × ι)}
    (hv : v ∈ A) (hj : j ∈ B) (hM : IsPartialMatching (A.erase v) (B.erase j) M) :
    IsPartialMatching A B (insert (v, j) M) ∧ (v, j) ∉ M := by
  have hnotmem : (v, j) ∉ M := fun h ↦ (Finset.mem_erase.mp (hM.1 _ h).1).1 rfl
  refine ⟨⟨fun e he ↦ ?_, fun e₁ h1 e₂ h2 hfst ↦ ?_, fun e₁ h1 e₂ h2 hsnd ↦ ?_⟩, hnotmem⟩
  · rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨hv, hj⟩
    · exact ⟨Finset.mem_of_mem_erase (hM.1 e he').1, Finset.mem_of_mem_erase (hM.1 e he').2⟩
  · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
    · rfl
    · exact ((Finset.mem_erase.mp (hM.1 e₂ h2').1).1 hfst.symm).elim
    · exact ((Finset.mem_erase.mp (hM.1 e₁ h1').1).1 hfst).elim
    · exact hM.2.1 e₁ h1' e₂ h2' hfst
  · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
    · rfl
    · exact ((Finset.mem_erase.mp (hM.1 e₂ h2').2).1 hsnd.symm).elim
    · exact ((Finset.mem_erase.mp (hM.1 e₁ h1').2).1 hsnd).elim
    · exact hM.2.2 e₁ h1' e₂ h2' hsnd

lemma isPartialMatching_swap [DecidableEq ι] {A B : Finset ι} {M : Finset (ι × ι)}
    (hM : IsPartialMatching A B M) :
    IsPartialMatching B A (M.image Prod.swap) := by
  refine ⟨fun e he ↦ ?_, fun e₁ h1 e₂ h2 hfst ↦ ?_, fun e₁ h1 e₂ h2 hsnd ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact ⟨(hM.1 p hp).2, (hM.1 p hp).1⟩
  · obtain ⟨p₁, hp1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p₂, hp2, rfl⟩ := Finset.mem_image.mp h2
    exact congrArg Prod.swap (hM.2.2 p₁ hp1 p₂ hp2 hfst)
  · obtain ⟨p₁, hp1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p₂, hp2, rfl⟩ := Finset.mem_image.mp h2
    exact congrArg Prod.swap (hM.2.1 p₁ hp1 p₂ hp2 hsnd)

lemma isPartialMatching_card_le_left {A B : Finset ι} {M : Finset (ι × ι)}
    (hM : IsPartialMatching A B M) : M.card ≤ A.card := by
  classical
  have hinj : Set.InjOn Prod.fst (M : Set (ι × ι)) := fun e₁ h1 e₂ h2 h ↦ hM.2.1 e₁ h1 e₂ h2 h
  calc M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ A.card := Finset.card_le_card fun a ha ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha; exact (hM.1 e he).1

/-- $\lambda$-relaxed partial matching cost
$\sum_{(i, j) \in M} W_{ij} + \lambda (|A| + |B| - 2 |M|)$. -/
def partialCost (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (M : Finset (ι × ι)) : ℝ :=
  (∑ e ∈ M, W e.1 e.2) + lam * ((A.card : ℝ) + (B.card : ℝ) - 2 * (M.card : ℝ))

lemma partialCost_apply (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (M : Finset (ι × ι)) :
    partialCost lam A B W M =
      (∑ e ∈ M, W e.1 e.2) + lam * ((A.card : ℝ) + (B.card : ℝ) - 2 * (M.card : ℝ)) := rfl

/-- Minimum $\lambda$-relaxed partial matching cost on vertex subsets $(A, B)$. -/
def minPartialCost [DecidableEq ι] (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) : ℝ :=
  (partialMatchings A B).inf' (partialMatchings_nonempty A B) (partialCost lam A B W)

lemma minPartialCost_le_partialCost [DecidableEq ι] (lam : ℝ) {A B : Finset ι} (W : ι → ι → ℝ)
    {M : Finset (ι × ι)} (hM : IsPartialMatching A B M) :
    minPartialCost lam A B W ≤ partialCost lam A B W M :=
  Finset.inf'_le (partialCost lam A B W) (mem_partialMatchings_iff.mpr hM)

lemma exists_partialCost_eq_minPartialCost [DecidableEq ι] (lam : ℝ) (A B : Finset ι)
    (W : ι → ι → ℝ) :
    ∃ M, IsPartialMatching A B M ∧ partialCost lam A B W M = minPartialCost lam A B W := by
  obtain ⟨M, hM, heq⟩ :=
    Finset.exists_mem_eq_inf' (partialMatchings_nonempty A B) (partialCost lam A B W)
  exact ⟨M, mem_partialMatchings_iff.mp hM, heq.symm⟩

lemma minPartialCost_mono [DecidableEq ι] (lam : ℝ) (A B : Finset ι) {W₁ W₂ : ι → ι → ℝ}
    (h : ∀ i ∈ A, ∀ j ∈ B, W₁ i j ≤ W₂ i j) :
    minPartialCost lam A B W₁ ≤ minPartialCost lam A B W₂ := by
  obtain ⟨M, hM, heq⟩ := exists_partialCost_eq_minPartialCost lam A B W₂
  rw [← heq]
  refine (minPartialCost_le_partialCost lam W₁ hM).trans ?_
  unfold partialCost
  gcongr with e he
  exact h e.1 (hM.1 e he).1 e.2 (hM.1 e he).2

lemma minPartialCost_congr [DecidableEq ι] (lam : ℝ) (A B : Finset ι) {W₁ W₂ : ι → ι → ℝ}
    (h : ∀ i ∈ A, ∀ j ∈ B, W₁ i j = W₂ i j) :
    minPartialCost lam A B W₁ = minPartialCost lam A B W₂ :=
  le_antisymm
    (minPartialCost_mono lam A B fun i hi j hj ↦ (h i hi j hj).le)
    (minPartialCost_mono lam A B fun i hi j hj ↦ (h i hi j hj).ge)

lemma minPartialCost_transpose [DecidableEq ι] (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) :
    minPartialCost lam B A (fun j i ↦ W i j) = minPartialCost lam A B W := by
  have hle : ∀ (X Y : Finset ι) (U : ι → ι → ℝ),
      minPartialCost lam Y X (fun j i ↦ U i j) ≤ minPartialCost lam X Y U := by
    intro X Y U
    obtain ⟨M, hM, heq⟩ := exists_partialCost_eq_minPartialCost lam X Y U
    rw [← heq]
    refine (minPartialCost_le_partialCost lam (fun j i ↦ U i j)
      (isPartialMatching_swap hM)).trans_eq ?_
    unfold partialCost
    have hinj : Function.Injective (Prod.swap : ι × ι → ι × ι) := Prod.swap_injective
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.card_image_of_injective M hinj]
    simp only [Prod.snd_swap, Prod.fst_swap, add_comm (Y.card : ℝ)]
  exact le_antisymm (hle A B W) (hle B A (fun j i ↦ W i j))

lemma partialCost_insert_eq [DecidableEq ι] (lam : ℝ) {A B : Finset ι} (W : ι → ι → ℝ)
    {v j : ι} (hv : v ∈ A) (hj : j ∈ B) {M : Finset (ι × ι)}
    (hM : IsPartialMatching (A.erase v) (B.erase j) M) :
    partialCost lam A B W (insert (v, j) M) =
      W v j + partialCost lam (A.erase v) (B.erase j) W M := by
  have hnotmem : (v, j) ∉ M := (isPartialMatching_insert hv hj hM).2
  unfold partialCost
  rw [Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
    Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hj]
  have hA1 : 1 ≤ A.card := Finset.one_le_card.mpr ⟨v, hv⟩
  have hB1 : 1 ≤ B.card := Finset.one_le_card.mpr ⟨j, hj⟩
  rw [Nat.cast_sub hA1, Nat.cast_sub hB1, Nat.cast_add, Nat.cast_one]
  ring

lemma partialCost_erase_left_eq [DecidableEq ι] (lam : ℝ) {A B : Finset ι} (W : ι → ι → ℝ)
    {v : ι} (hv : v ∈ A) {M : Finset (ι × ι)} :
    partialCost lam A B W M = lam + partialCost lam (A.erase v) B W M := by
  unfold partialCost
  rw [Finset.card_erase_of_mem hv]
  have hA1 : 1 ≤ A.card := Finset.one_le_card.mpr ⟨v, hv⟩
  rw [Nat.cast_sub hA1, Nat.cast_one]
  ring

/-- Every optimal partial matching of `(A, B, W)` uses only edges of weight `≤ 2 * lam`. -/
theorem weight_le_two_mul_of_mem_optimal [DecidableEq ι] {lam : ℝ} {A B : Finset ι}
    {W : ι → ι → ℝ} {M : Finset (ι × ι)} (hM : IsPartialMatching A B M)
    (hopt : partialCost lam A B W M = minPartialCost lam A B W)
    {e : ι × ι} (he : e ∈ M) :
    W e.1 e.2 ≤ 2 * lam := by
  have hsub : IsPartialMatching A B (M.erase e) :=
    isPartialMatching_subset hM (Finset.erase_subset e M)
  have hle : partialCost lam A B W M ≤ partialCost lam A B W (M.erase e) :=
    hopt.symm ▸ minPartialCost_le_partialCost lam W hsub
  unfold partialCost at hle
  have hsum : ∑ p ∈ M, W p.1 p.2 = W e.1 e.2 + ∑ p ∈ M.erase e, W p.1 p.2 :=
    (Finset.add_sum_erase M (fun p ↦ W p.1 p.2) he).symm
  have hcard : 1 ≤ M.card := Finset.one_le_card.mpr ⟨e, he⟩
  rw [hsum, Finset.card_erase_of_mem he, Nat.cast_sub hcard, Nat.cast_one] at hle
  linarith

/-- **Cutoff invariance**: truncating edge weights at `2 * lam` does not change `minPartialCost`. -/
theorem minPartialCost_min_two_mul [DecidableEq ι] {lam : ℝ} (A B : Finset ι) (W : ι → ι → ℝ) :
    minPartialCost lam A B (fun i j ↦ min (W i j) (2 * lam)) = minPartialCost lam A B W := by
  apply le_antisymm
  · exact minPartialCost_mono lam A B fun _ _ _ _ ↦ min_le_left _ _
  · obtain ⟨M, hM, heq⟩ :=
      exists_partialCost_eq_minPartialCost lam A B (fun i j ↦ min (W i j) (2 * lam))
    rw [← heq]
    let M' := M.filter (fun e ↦ W e.1 e.2 ≤ 2 * lam)
    have hM' : IsPartialMatching A B M' :=
      isPartialMatching_subset hM (Finset.filter_subset _ M)
    refine (minPartialCost_le_partialCost lam W hM').trans_eq ?_
    unfold partialCost
    have hsplit_sum : ∑ e ∈ M, min (W e.1 e.2) (2 * lam) =
        (∑ e ∈ M', W e.1 e.2) +
          ∑ e ∈ M.filter (fun e ↦ ¬ W e.1 e.2 ≤ 2 * lam), (2 * lam) := by
      rw [← Finset.sum_filter_add_sum_filter_not M (fun e ↦ W e.1 e.2 ≤ 2 * lam)]
      congr 1
      · refine Finset.sum_congr rfl fun e he ↦ min_eq_left (Finset.mem_filter.mp he).2
      · refine Finset.sum_congr rfl fun e he ↦
          min_eq_right (le_of_lt (not_le.mp (Finset.mem_filter.mp he).2))
    have hcard_split : M.card = M'.card + (M.filter (fun e ↦ ¬ W e.1 e.2 ≤ 2 * lam)).card :=
      (Finset.card_filter_add_card_filter_not (s := M) (p := fun e ↦ W e.1 e.2 ≤ 2 * lam)).symm
    rw [hsplit_sum, Finset.sum_const, nsmul_eq_mul, hcard_split, Nat.cast_add]
    ring

/-- The $\lambda$-relaxed partial matching cost on `univ × univ` is always at most the
perfect-matching cost `minAssignmentCost`. -/
theorem minPartialCost_le_minAssignmentCost [Fintype ι] [DecidableEq ι] (lam : ℝ) (W : ι → ι → ℝ) :
    minPartialCost lam Finset.univ Finset.univ W ≤ minAssignmentCost W := by
  obtain ⟨σ, hσ⟩ := exists_matchingCost_eq_minAssignmentCost W
  rw [← hσ]
  let M : Finset (ι × ι) := Finset.univ.image (fun i ↦ (i, σ i))
  have hM : IsPartialMatching Finset.univ Finset.univ M := by
    refine ⟨fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun e₁ h1 e₂ h2 hfst ↦ ?_,
      fun e₁ h1 e₂ h2 hsnd ↦ ?_⟩
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2
      dsimp only at hfst; subst hfst; rfl
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2
      dsimp only at hsnd; have hi := σ.injective hsnd; subst hi; rfl
  refine (minPartialCost_le_partialCost lam W hM).trans_eq ?_
  unfold partialCost
  rw [matchingCost_apply]
  have hinj : Function.Injective (fun i : ι ↦ (i, σ i)) := fun a b h ↦ congrArg Prod.fst h
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.card_image_of_injective _ hinj]
  ring

/-- Continuity of `minPartialCost` as a function of the weight matrix `W`. -/
theorem continuous_minPartialCost [DecidableEq ι] (lam : ℝ) (A B : Finset ι) :
    Continuous (fun W : ι → ι → ℝ ↦ minPartialCost lam A B W) := by
  unfold minPartialCost
  refine continuous_finset_inf' (partialMatchings_nonempty A B) fun M hM ↦ ?_
  clear hM
  unfold partialCost
  refine Continuous.add ?_ continuous_const
  induction M using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert e s hes ih =>
    have heq : (fun W : ι → ι → ℝ ↦ ∑ p ∈ insert e s, W p.1 p.2) =
        fun W ↦ W e.1 e.2 + ∑ p ∈ s, W p.1 p.2 := by
      ext W; exact Finset.sum_insert hes
    rw [heq]
    have hcoord : Continuous (fun W : ι → ι → ℝ ↦ W e.1 e.2) :=
      (continuous_apply (A := fun _ : ι ↦ ℝ) e.2).comp (continuous_apply e.1)
    exact hcoord.add ih

end PartialMatchingDefs

section CavityMarginals

variable {ι : Type*} [DecidableEq ι]

/-- Left cavity marginal $\Delta_L(v; A, B) = M_\lambda(A, B) - M_\lambda(A \setminus \{v\}, B)$. -/
def cavityL (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) : ℝ :=
  minPartialCost lam A B W - minPartialCost lam (A.erase v) B W

lemma cavityL_apply (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) :
    cavityL lam A B W v = minPartialCost lam A B W - minPartialCost lam (A.erase v) B W := rfl

/-- Right cavity marginal $\Delta_R(j; A, B) = M_\lambda(A, B) - M_\lambda(A, B \setminus \{j\})$.
-/
def cavityR (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (j : ι) : ℝ :=
  minPartialCost lam A B W - minPartialCost lam A (B.erase j) W

lemma cavityR_apply (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (j : ι) :
    cavityR lam A B W j = minPartialCost lam A B W - minPartialCost lam A (B.erase j) W := rfl

lemma cavityR_eq_cavityL_transpose (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (j : ι) :
    cavityR lam A B W j = cavityL lam B A (fun b a ↦ W a b) j := by
  unfold cavityR cavityL
  rw [minPartialCost_transpose lam A B W, minPartialCost_transpose lam A (B.erase j) W]

/-- **Exact cavity recursion**: for `v ∈ A`,
$\Delta_L(v; A, B) = \min(\lambda, \min_{j \in B} (W_{vj} - \Delta_R(j; A \setminus \{v\}, B)))$. -/
theorem cavityL_eq_finsetMinWith (lam : ℝ) {A B : Finset ι} (W : ι → ι → ℝ)
    {v : ι} (hv : v ∈ A) :
    cavityL lam A B W v =
      finsetMinWith lam B (fun j ↦ W v j - cavityR lam (A.erase v) B W j) := by
  apply le_antisymm
  · rw [le_finsetMinWith_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · obtain ⟨M, hM, heq⟩ := exists_partialCost_eq_minPartialCost lam (A.erase v) B W
      have hM_A : IsPartialMatching A B M :=
        isPartialMatching_mono (Finset.erase_subset v A) Finset.Subset.rfl hM
      have hle := minPartialCost_le_partialCost lam W hM_A
      rw [partialCost_erase_left_eq lam W hv, heq] at hle
      unfold cavityL; linarith
    · obtain ⟨M, hM, heq⟩ := exists_partialCost_eq_minPartialCost lam (A.erase v) (B.erase j) W
      have hM_A : IsPartialMatching A B (insert (v, j) M) := (isPartialMatching_insert hv hj hM).1
      have hle := minPartialCost_le_partialCost lam W hM_A
      rw [partialCost_insert_eq lam W hv hj hM, heq] at hle
      unfold cavityL cavityR; linarith
  · obtain ⟨M, hM, heq⟩ := exists_partialCost_eq_minPartialCost lam A B W
    by_cases hex : ∃ j ∈ B, (v, j) ∈ M
    · obtain ⟨j, hj, hvj⟩ := hex
      have hM' : IsPartialMatching (A.erase v) (B.erase j) (M.erase (v, j)) := by
        refine ⟨fun e he ↦ ?_,
          fun e₁ h1 e₂ h2 ↦ hM.2.1 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2),
          fun e₁ h1 e₂ h2 ↦ hM.2.2 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)⟩
        obtain ⟨hne, heM⟩ := Finset.mem_erase.mp he
        refine ⟨Finset.mem_erase.mpr ⟨fun h1 ↦ hne (hM.2.1 e heM (v, j) hvj h1), (hM.1 e heM).1⟩,
          Finset.mem_erase.mpr ⟨fun h2 ↦ hne (hM.2.2 e heM (v, j) hvj h2), (hM.1 e heM).2⟩⟩
      have hM_eq : insert (v, j) (M.erase (v, j)) = M := Finset.insert_erase hvj
      have hcost : partialCost lam A B W M =
          W v j + partialCost lam (A.erase v) (B.erase j) W (M.erase (v, j)) := by
        conv_lhs => rw [← hM_eq]
        exact partialCost_insert_eq lam W hv hj hM'
      have hle' := minPartialCost_le_partialCost lam W hM'
      have hstep : W v j - cavityR lam (A.erase v) B W j ≤ cavityL lam A B W v := by
        unfold cavityL cavityR; linarith
      exact (finsetMinWith_le_apply lam _ hj).trans hstep
    · push Not at hex
      have hM' : IsPartialMatching (A.erase v) B M :=
        ⟨fun e he ↦ ⟨Finset.mem_erase.mpr ⟨fun h1 ↦ by
            have heq_e : e = (v, e.2) := Prod.ext h1 rfl
            exact hex e.2 (hM.1 e he).2 (heq_e ▸ he),
          (hM.1 e he).1⟩, (hM.1 e he).2⟩, hM.2.1, hM.2.2⟩
      have hle' := minPartialCost_le_partialCost lam W hM'
      have hcost := partialCost_erase_left_eq lam W hv (B := B) (M := M)
      have hstep : lam ≤ cavityL lam A B W v := by unfold cavityL; linarith
      exact (finsetMinWith_le_base lam _ _).trans hstep

/-- Universal cavity bounds: for `0 ≤ lam` and nonnegative `W`, `cavityL ∈ [-lam, lam]`. -/
theorem cavityL_mem_Icc {lam : ℝ} (hlam : 0 ≤ lam) {A B : Finset ι} {W : ι → ι → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {v : ι} (hv : v ∈ A) :
    cavityL lam A B W v ∈ Set.Icc (-lam) lam := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, heq⟩ := exists_partialCost_eq_minPartialCost lam A B W
    by_cases hex : ∃ j ∈ B, (v, j) ∈ M
    · obtain ⟨j, _, hvj⟩ := hex
      have hM' : IsPartialMatching (A.erase v) B (M.erase (v, j)) := by
        refine ⟨fun e he ↦ ?_,
          fun e₁ h1 e₂ h2 ↦ hM.2.1 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2),
          fun e₁ h1 e₂ h2 ↦ hM.2.2 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)⟩
        obtain ⟨hne, heM⟩ := Finset.mem_erase.mp he
        exact ⟨Finset.mem_erase.mpr ⟨fun h1 ↦ hne (hM.2.1 e heM (v, j) hvj h1), (hM.1 e heM).1⟩,
          (hM.1 e heM).2⟩
      have hle' := minPartialCost_le_partialCost lam W hM'
      unfold partialCost at hle' heq
      have hsum : ∑ e ∈ M, W e.1 e.2 = W v j + ∑ e ∈ M.erase (v, j), W e.1 e.2 :=
        (Finset.add_sum_erase M (fun e ↦ W e.1 e.2) hvj).symm
      have hA1 : 1 ≤ A.card := Finset.one_le_card.mpr ⟨v, hv⟩
      have hM1 : 1 ≤ M.card := Finset.one_le_card.mpr ⟨(v, j), hvj⟩
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hvj,
        Nat.cast_sub hA1, Nat.cast_sub hM1, Nat.cast_one] at hle'
      have hW_nn := hW v j
      unfold cavityL; linarith
    · push Not at hex
      have hM' : IsPartialMatching (A.erase v) B M :=
        ⟨fun e he ↦ ⟨Finset.mem_erase.mpr ⟨fun h1 ↦
            hex e.2 (hM.1 e he).2 ((Prod.ext h1 rfl : e = (v, e.2)) ▸ he),
          (hM.1 e he).1⟩, (hM.1 e he).2⟩, hM.2.1, hM.2.2⟩
      have hle' := minPartialCost_le_partialCost lam W hM'
      have hcost := partialCost_erase_left_eq lam W hv (B := B) (M := M)
      unfold cavityL; linarith
  · rw [cavityL_eq_finsetMinWith lam W hv]
    exact finsetMinWith_le_base lam _ _

theorem cavityR_mem_Icc {lam : ℝ} (hlam : 0 ≤ lam) {A B : Finset ι} {W : ι → ι → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {j : ι} (hj : j ∈ B) :
    cavityR lam A B W j ∈ Set.Icc (-lam) lam := by
  rw [cavityR_eq_cavityL_transpose]
  exact cavityL_mem_Icc hlam (fun b a ↦ hW a b) hj

end CavityMarginals

section BoundingGames

variable {ι : Type*} [DecidableEq ι]

/-- Simultaneous depth-$k$ lower and upper bounding games for the left cavity marginal. -/
def cavityGamePair (lam : ℝ) :
    ℕ → Finset ι → Finset ι → (ι → ι → ℝ) → ι → ℝ × ℝ
  | 0, _, _, _, _ => (-lam, lam)
  | k + 1, A, B, W, v =>
      (finsetMinWith lam B
        (fun j ↦ W v j - (cavityGamePair lam k B (A.erase v) (fun b a ↦ W a b) j).2),
       finsetMinWith lam B
        (fun j ↦ W v j - (cavityGamePair lam k B (A.erase v) (fun b a ↦ W a b) j).1))

/-- Depth-$k$ lower bounding game $L_k(v; A, B)$ for the left cavity marginal. -/
def lowerGameL (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) : ℝ :=
  (cavityGamePair lam k A B W v).1

/-- Depth-$k$ upper bounding game $U_k(v; A, B)$ for the left cavity marginal. -/
def upperGameL (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) : ℝ :=
  (cavityGamePair lam k A B W v).2

/-- Depth-$k$ lower bounding game for the right cavity marginal. -/
def lowerGameR (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (j : ι) : ℝ :=
  lowerGameL lam k B A (fun b a ↦ W a b) j

/-- Depth-$k$ upper bounding game for the right cavity marginal. -/
def upperGameR (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (j : ι) : ℝ :=
  upperGameL lam k B A (fun b a ↦ W a b) j

@[simp] lemma lowerGameR_eq (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (j : ι) :
    lowerGameR lam k A B W j = lowerGameL lam k B A (fun b a ↦ W a b) j := rfl

@[simp] lemma upperGameR_eq (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (j : ι) :
    upperGameR lam k A B W j = upperGameL lam k B A (fun b a ↦ W a b) j := rfl

@[simp] lemma lowerGameL_zero (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) :
    lowerGameL lam 0 A B W v = -lam := rfl

@[simp] lemma upperGameL_zero (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) :
    upperGameL lam 0 A B W v = lam := rfl

lemma lowerGameL_succ (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) :
    lowerGameL lam (k + 1) A B W v =
      finsetMinWith lam B (fun j ↦ W v j - upperGameR lam k (A.erase v) B W j) := rfl

lemma upperGameL_succ (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) :
    upperGameL lam (k + 1) A B W v =
      finsetMinWith lam B (fun j ↦ W v j - lowerGameR lam k (A.erase v) B W j) := rfl

/-- Bounds and monotonicity of `lowerGameL` and `upperGameL` in `[-lam, lam]`. -/
theorem gameL_mem_Icc {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    ∀ (A B : Finset ι) {W : ι → ι → ℝ} (_ : ∀ i j, 0 ≤ W i j) (v : ι),
      lowerGameL lam k A B W v ∈ Set.Icc (-lam) lam ∧
      upperGameL lam k A B W v ∈ Set.Icc (-lam) lam := by
  induction k with
  | zero =>
    intro _ _ _ _ _
    simp only [lowerGameL_zero, upperGameL_zero, Set.mem_Icc]
    exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
  | succ k ih =>
    intro A B W hW v
    refine ⟨⟨?_, finsetMinWith_le_base _ _ _⟩, ⟨?_, finsetMinWith_le_base _ _ _⟩⟩
    · rw [lowerGameL_succ, le_finsetMinWith_iff]
      refine ⟨by linarith, fun j _ ↦ ?_⟩
      have hU := (ih B (A.erase v) (fun b a ↦ hW a b) j).2.2
      dsimp only [upperGameR]; linarith [hW v j]
    · rw [upperGameL_succ, le_finsetMinWith_iff]
      refine ⟨by linarith, fun j _ ↦ ?_⟩
      have hL := (ih B (A.erase v) (fun b a ↦ hW a b) j).1.2
      dsimp only [lowerGameR]; linarith [hW v j]

/-- **Deterministic sandwich theorem**: for all $k \in \mathbb{N}$,
`lowerGameL lam k A B W v ≤ cavityL lam A B W v ≤ upperGameL lam k A B W v`. -/
theorem gameL_sandwich_cavityL {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    ∀ (A B : Finset ι) {W : ι → ι → ℝ} (_ : ∀ i j, 0 ≤ W i j) {v : ι} (_ : v ∈ A),
      lowerGameL lam k A B W v ≤ cavityL lam A B W v ∧
      cavityL lam A B W v ≤ upperGameL lam k A B W v := by
  induction k with
  | zero =>
    intro A B W hW v hv
    exact cavityL_mem_Icc hlam hW hv
  | succ k ih =>
    intro A B W hW v hv
    rw [lowerGameL_succ, upperGameL_succ, cavityL_eq_finsetMinWith lam W hv]
    refine ⟨finsetMinWith_mono le_rfl fun j hj ↦ ?_, finsetMinWith_mono le_rfl fun j hj ↦ ?_⟩
    · have hih := (ih B (A.erase v) (fun b a ↦ hW a b) hj).2
      rw [cavityR_eq_cavityL_transpose]
      exact sub_le_sub_left hih _
    · have hih := (ih B (A.erase v) (fun b a ↦ hW a b) hj).1
      rw [cavityR_eq_cavityL_transpose]
      exact sub_le_sub_left hih _

theorem gameR_sandwich_cavityR {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    (A B : Finset ι) {W : ι → ι → ℝ} (hW : ∀ i j, 0 ≤ W i j) {j : ι} (hj : j ∈ B) :
    lowerGameR lam k A B W j ≤ cavityR lam A B W j ∧
    cavityR lam A B W j ≤ upperGameR lam k A B W j := by
  rw [cavityR_eq_cavityL_transpose]
  exact gameL_sandwich_cavityL hlam k B A (fun b a ↦ hW a b) hj

/-- The depth-$k$ bounding games depend only on edge weights in `A × B` (and row `v` on `B`). -/
theorem gameL_congr_weights (lam : ℝ) (k : ℕ) :
    ∀ (A B : Finset ι) {W₁ W₂ : ι → ι → ℝ} (v : ι)
      (_ : ∀ i ∈ insert v A, ∀ j ∈ B, W₁ i j = W₂ i j),
      lowerGameL lam k A B W₁ v = lowerGameL lam k A B W₂ v ∧
      upperGameL lam k A B W₁ v = upperGameL lam k A B W₂ v := by
  induction k with
  | zero => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro A B W₁ W₂ v hW
    have hrec : ∀ j ∈ B,
        lowerGameR lam k (A.erase v) B W₁ j = lowerGameR lam k (A.erase v) B W₂ j ∧
        upperGameR lam k (A.erase v) B W₁ j = upperGameR lam k (A.erase v) B W₂ j := fun j hj ↦
      ih B (A.erase v) j fun b hb a ha ↦
        (hW a (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase ha)) b
          (by rcases Finset.mem_insert.mp hb with rfl | hb'; exacts [hj, hb']))
    refine ⟨?_, ?_⟩
    · rw [lowerGameL_succ, lowerGameL_succ]
      exact finsetMinWith_eq_of_ge_base
        (fun j hj _ ↦ ⟨hj, by rw [hW v (Finset.mem_insert_self v A) j hj, (hrec j hj).2]⟩)
        (fun j hj _ ↦ ⟨hj, by rw [hW v (Finset.mem_insert_self v A) j hj, (hrec j hj).2]⟩)
    · rw [upperGameL_succ, upperGameL_succ]
      exact finsetMinWith_eq_of_ge_base
        (fun j hj _ ↦ ⟨hj, by rw [hW v (Finset.mem_insert_self v A) j hj, (hrec j hj).1]⟩)
        (fun j hj _ ↦ ⟨hj, by rw [hW v (Finset.mem_insert_self v A) j hj, (hrec j hj).1]⟩)

/-- Continuity of depth-$k$ bounding games in the weight matrix `W`. -/
theorem continuous_gameL (lam : ℝ) (k : ℕ) :
    ∀ (A B : Finset ι) (v : ι),
      Continuous (fun W : ι → ι → ℝ ↦ lowerGameL lam k A B W v) ∧
      Continuous (fun W : ι → ι → ℝ ↦ upperGameL lam k A B W v) := by
  induction k with
  | zero => intro _ _ _; exact ⟨continuous_const, continuous_const⟩
  | succ k ih =>
    intro A B v
    have htrans : Continuous (fun (W : ι → ι → ℝ) b a ↦ W a b) :=
      continuous_pi fun b ↦ continuous_pi fun a ↦
        (continuous_apply (A := fun _ : ι ↦ ℝ) b).comp (continuous_apply a)
    have hcoord (j : ι) : Continuous (fun W : ι → ι → ℝ ↦ W v j) :=
      (continuous_apply (A := fun _ : ι ↦ ℝ) j).comp (continuous_apply v)
    refine ⟨?_, ?_⟩
    · simp_rw [lowerGameL_succ, upperGameR]
      exact continuous_finsetMinWith lam B fun j _ ↦
        (hcoord j).sub ((ih B (A.erase v) j).2.comp htrans)
    · simp_rw [upperGameL_succ, lowerGameR]
      exact continuous_finsetMinWith lam B fun j _ ↦
        (hcoord j).sub ((ih B (A.erase v) j).1.comp htrans)

end BoundingGames

section AlternatingPathStability

variable {ι : Type*} [DecidableEq ι]

/-- Simple alternating-path reachability within `≤ k` edges of weight `≤ 2 * lam` in `(A, B)`:
`sameSide = true` tracks targets in `A`, and `sameSide = false` tracks targets in `B`. -/
def CanReach (sameSide : Bool) (lam : ℝ) :
    ℕ → Finset ι → Finset ι → (ι → ι → ℝ) → ι → ι → Prop
  | 0, _, _, _, v, t => if sameSide then t = v else False
  | k + 1, A, B, W, v, t =>
      (sameSide = true ∧ t = v) ∨
        ∃ j ∈ B, W v j ≤ 2 * lam ∧
          CanReach (!sameSide) lam k B (A.erase v) (fun b a ↦ W a b) j t

@[simp] lemma canReach_zero (sameSide : Bool) (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ)
    (v t : ι) :
    CanReach sameSide lam 0 A B W v t ↔ (if sameSide then t = v else False) := Iff.rfl

@[simp] lemma canReach_succ (sameSide : Bool) (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ)
    (v t : ι) :
    CanReach sameSide lam (k + 1) A B W v t ↔
      (sameSide = true ∧ t = v) ∨
        ∃ j ∈ B, W v j ≤ 2 * lam ∧
          CanReach (!sameSide) lam k B (A.erase v) (fun b a ↦ W a b) j t := Iff.rfl

lemma canReach_true_self (lam : ℝ) (k : ℕ) (A B : Finset ι) (W : ι → ι → ℝ) (v : ι) :
    CanReach true lam k A B W v v := by
  cases k with
  | zero => simp [CanReach]
  | succ k => exact Or.inl ⟨rfl, rfl⟩

lemma canReach_congr_weights (lam : ℝ) (k : ℕ) :
    ∀ (sameSide : Bool) (A B : Finset ι) {W₁ W₂ : ι → ι → ℝ} (v t : ι)
      (_ : ∀ i ∈ insert v A, ∀ j ∈ B, W₁ i j = W₂ i j),
      CanReach sameSide lam k A B W₁ v t ↔ CanReach sameSide lam k A B W₂ v t := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro sameSide A B W₁ W₂ v t hW
    simp only [CanReach]
    refine or_congr_right (exists_congr fun j ↦ and_congr_right fun hj ↦ ?_)
    rw [hW v (Finset.mem_insert_self v A) j hj]
    refine and_congr_right fun _ ↦ ih (!sameSide) B (A.erase v) j t fun b hb a ha ↦ ?_
    exact hW a (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase ha)) b
      (by rcases Finset.mem_insert.mp hb with rfl | hb'; exacts [hj, hb'])

lemma measurableSet_canReach (lam : ℝ) (k : ℕ) :
    ∀ (sameSide : Bool) (A B : Finset ι) (v t : ι),
      MeasurableSet {W : ι → ι → ℝ | CanReach sameSide lam k A B W v t} := by
  induction k with
  | zero =>
    intro sameSide _ _ v t
    cases sameSide <;> simp [CanReach]
  | succ k ih =>
    intro sameSide A B v t
    have heq : {W : ι → ι → ℝ | CanReach sameSide lam (k + 1) A B W v t} =
        {W : ι → ι → ℝ | sameSide = true ∧ t = v} ∪
          ⋃ j ∈ B, ({W : ι → ι → ℝ | W v j ≤ 2 * lam} ∩
            (fun (W : ι → ι → ℝ) b a ↦ W a b) ⁻¹'
              {W : ι → ι → ℝ | CanReach (!sameSide) lam k B (A.erase v) W j t}) := by
      ext W
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, CanReach, exists_prop]
    rw [heq]
    have hconst_meas : MeasurableSet {W : ι → ι → ℝ | sameSide = true ∧ t = v} := by
      by_cases h : sameSide = true ∧ t = v <;> simp [h]
    refine MeasurableSet.union hconst_meas (Finset.measurableSet_biUnion B fun j _ ↦ ?_)
    have htrans : Measurable (fun (W : ι → ι → ℝ) b a ↦ W a b) :=
      Measurable.of_eval fun b ↦ Measurable.of_eval fun a ↦
        (measurable_pi_apply b).comp (measurable_pi_apply a)
    have hle : MeasurableSet {W : ι → ι → ℝ | W v j ≤ 2 * lam} :=
      measurableSet_le ((measurable_pi_apply j).comp (measurable_pi_apply v)) measurable_const
    exact hle.inter (htrans (ih (!sameSide) B (A.erase v) j t))

/-- **Deletion stability theorem**: deleting a vertex unreachable within `k` steps of weight
`≤ 2 * lam` does not change `lowerGameL` or `upperGameL`. -/
theorem gameL_erase_eq_of_not_canReach {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    ∀ (A B : Finset ι) {W : ι → ι → ℝ} (_ : ∀ i j, 0 ≤ W i j) (v t : ι),
      (¬ CanReach true lam k A B W v t →
        lowerGameL lam k (A.erase t) B W v = lowerGameL lam k A B W v ∧
        upperGameL lam k (A.erase t) B W v = upperGameL lam k A B W v) ∧
      (¬ CanReach false lam k A B W v t →
        lowerGameL lam k A (B.erase t) W v = lowerGameL lam k A B W v ∧
        upperGameL lam k A (B.erase t) W v = upperGameL lam k A B W v) := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  | succ k ih =>
    intro A B W hW v t
    constructor
    · -- Delete `t` from left set `A`
      intro hnot
      have hnot_j : ∀ j ∈ B, W v j ≤ 2 * lam →
          ¬ CanReach false lam k B (A.erase v) (fun b a ↦ W a b) j t := fun j hj hle hr ↦
        hnot (Or.inr ⟨j, hj, hle, hr⟩)
      have herase_comm : (A.erase t).erase v = (A.erase v).erase t := Finset.erase_right_comm
      refine ⟨?_, ?_⟩
      · rw [lowerGameL_succ, lowerGameL_succ, herase_comm]
        refine finsetMinWith_eq_of_ge_base (fun j hj hlt ↦ ⟨hj, ?_⟩) (fun j hj hlt ↦ ⟨hj, ?_⟩)
        · have hU_le := (gameL_mem_Icc hlam k B ((A.erase v).erase t) (fun b a ↦ hW a b) j).2.2
          dsimp only [upperGameR] at hlt ⊢
          have hW_le : W v j ≤ 2 * lam := by linarith
          have heq := ((ih B (A.erase v) (fun b a ↦ hW a b) j t).2 (hnot_j j hj hW_le)).2
          rw [heq]
        · have hU_le := (gameL_mem_Icc hlam k B (A.erase v) (fun b a ↦ hW a b) j).2.2
          dsimp only [upperGameR] at hlt ⊢
          have hW_le : W v j ≤ 2 * lam := by linarith
          have heq := ((ih B (A.erase v) (fun b a ↦ hW a b) j t).2 (hnot_j j hj hW_le)).2
          rw [heq]
      · rw [upperGameL_succ, upperGameL_succ, herase_comm]
        refine finsetMinWith_eq_of_ge_base (fun j hj hlt ↦ ⟨hj, ?_⟩) (fun j hj hlt ↦ ⟨hj, ?_⟩)
        · have hL_le := (gameL_mem_Icc hlam k B ((A.erase v).erase t) (fun b a ↦ hW a b) j).1.2
          dsimp only [lowerGameR] at hlt ⊢
          have hW_le : W v j ≤ 2 * lam := by linarith
          have heq := ((ih B (A.erase v) (fun b a ↦ hW a b) j t).2 (hnot_j j hj hW_le)).1
          rw [heq]
        · have hL_le := (gameL_mem_Icc hlam k B (A.erase v) (fun b a ↦ hW a b) j).1.2
          dsimp only [lowerGameR] at hlt ⊢
          have hW_le : W v j ≤ 2 * lam := by linarith
          have heq := ((ih B (A.erase v) (fun b a ↦ hW a b) j t).2 (hnot_j j hj hW_le)).1
          rw [heq]
    · -- Delete `t` from right set `B`
      intro hnot
      have hnot_j : ∀ j ∈ B, W v j ≤ 2 * lam →
          ¬ CanReach true lam k B (A.erase v) (fun b a ↦ W a b) j t := fun j hj hle hr ↦
        hnot (Or.inr ⟨j, hj, hle, hr⟩)
      refine ⟨?_, ?_⟩
      · rw [lowerGameL_succ, lowerGameL_succ]
        refine finsetMinWith_eq_of_ge_base (fun j hj hlt ↦ ?_) (fun j hj hlt ↦ ?_)
        · have hjB : j ∈ B := Finset.mem_of_mem_erase hj
          have hU_le := (gameL_mem_Icc hlam k (B.erase t) (A.erase v) (fun b a ↦ hW a b) j).2.2
          dsimp only [upperGameR] at hlt ⊢
          have hW_le : W v j ≤ 2 * lam := by linarith
          have heq := ((ih B (A.erase v) (fun b a ↦ hW a b) j t).1 (hnot_j j hjB hW_le)).2
          exact ⟨hjB, by rw [heq]⟩
        · have hU_le := (gameL_mem_Icc hlam k B (A.erase v) (fun b a ↦ hW a b) j).2.2
          dsimp only [upperGameR] at hlt ⊢
          have hW_le : W v j ≤ 2 * lam := by linarith
          have hnr := hnot_j j hj hW_le
          have hne : j ≠ t := fun h ↦
            hnr (by rw [h]; exact canReach_true_self lam k B (A.erase v) _ t)
          have heq := ((ih B (A.erase v) (fun b a ↦ hW a b) j t).1 hnr).2
          exact ⟨Finset.mem_erase.mpr ⟨hne, hj⟩, by rw [heq]⟩
      · rw [upperGameL_succ, upperGameL_succ]
        refine finsetMinWith_eq_of_ge_base (fun j hj hlt ↦ ?_) (fun j hj hlt ↦ ?_)
        · have hjB : j ∈ B := Finset.mem_of_mem_erase hj
          have hL_le := (gameL_mem_Icc hlam k (B.erase t) (A.erase v) (fun b a ↦ hW a b) j).1.2
          dsimp only [lowerGameR] at hlt ⊢
          have hW_le : W v j ≤ 2 * lam := by linarith
          have heq := ((ih B (A.erase v) (fun b a ↦ hW a b) j t).1 (hnot_j j hjB hW_le)).1
          exact ⟨hjB, by rw [heq]⟩
        · have hL_le := (gameL_mem_Icc hlam k B (A.erase v) (fun b a ↦ hW a b) j).1.2
          dsimp only [lowerGameR] at hlt ⊢
          have hW_le : W v j ≤ 2 * lam := by linarith
          have hnr := hnot_j j hj hW_le
          have hne : j ≠ t := fun h ↦
            hnr (by rw [h]; exact canReach_true_self lam k B (A.erase v) _ t)
          have heq := ((ih B (A.erase v) (fun b a ↦ hW a b) j t).1 hnr).1
          exact ⟨Finset.mem_erase.mpr ⟨hne, hj⟩, by rw [heq]⟩

end AlternatingPathStability

section EdgeAndVertexCriteria

variable {ι : Type*} [DecidableEq ι]

/-- Weight array with edge `(i, j)` replaced by `c`. -/
def omitEdge (W : ι → ι → ℝ) (i j : ι) (c : ℝ) : ι → ι → ℝ :=
  fun a b ↦ if a = i ∧ b = j then c else W a b

@[simp] lemma omitEdge_apply (W : ι → ι → ℝ) (i j : ι) (c : ℝ) (a b : ι) :
    omitEdge W i j c a b = if a = i ∧ b = j then c else W a b := rfl

lemma omitEdge_nonneg {W : ι → ι → ℝ} (hW : ∀ a b, 0 ≤ W a b) (i j : ι) {c : ℝ} (hc : 0 ≤ c) :
    ∀ a b, 0 ≤ omitEdge W i j c a b := fun a b ↦ by
  unfold omitEdge; split_ifs; exacts [hc, hW a b]

lemma minPartialCost_omitEdge_erase_left (lam : ℝ) (A B : Finset ι) (W : ι → ι → ℝ)
    (i j : ι) (c : ℝ) :
    minPartialCost lam (A.erase i) B (omitEdge W i j c) =
      minPartialCost lam (A.erase i) B W :=
  minPartialCost_congr lam (A.erase i) B fun a ha b _ ↦ by
    unfold omitEdge; exact ite_eq_right fun h ↦ (Finset.mem_erase.mp ha).1 h.1

/-- **Edge-inclusion criterion** for optimal partial matchings: setting
$X_e = \Delta_L(i; A, B, W_e)$ with $W_e = \text{omitEdge } W\ i\ j\ (2\lambda + 1)$ and
$Y_e = \Delta_R(j; A \setminus \{i\}, B, W)$, every optimal partial matching $M^*$ of $(A, B, W)$
contains $(i, j)$ if $W_{ij} < X_e + Y_e$ and excludes $(i, j)$ if $X_e + Y_e < W_{ij}$. -/
theorem edge_inclusion_criterion {lam : ℝ} {A B : Finset ι} {W : ι → ι → ℝ}
    {i j : ι} (hi : i ∈ A) (hj : j ∈ B)
    {M : Finset (ι × ι)} (hM : IsPartialMatching A B M)
    (hopt : partialCost lam A B W M = minPartialCost lam A B W) :
    (W i j < cavityL lam A B (omitEdge W i j (2 * lam + 1)) i +
        cavityR lam (A.erase i) B W j → (i, j) ∈ M) ∧
    (cavityL lam A B (omitEdge W i j (2 * lam + 1)) i +
        cavityR lam (A.erase i) B W j < W i j → (i, j) ∉ M) := by
  set We := omitEdge W i j (2 * lam + 1)
  have hWe_erase : minPartialCost lam (A.erase i) B We = minPartialCost lam (A.erase i) B W :=
    minPartialCost_omitEdge_erase_left lam A B W i j (2 * lam + 1)
  have hsum_id : cavityL lam A B We i + cavityR lam (A.erase i) B W j =
      minPartialCost lam A B We - minPartialCost lam (A.erase i) (B.erase j) W := by
    unfold cavityL cavityR; linarith
  constructor
  · intro hlt
    by_contra hnot
    have hM_We : partialCost lam A B We M = partialCost lam A B W M := by
      unfold partialCost
      congr 1
      refine Finset.sum_congr rfl fun e he ↦ ?_
      unfold We omitEdge
      exact ite_eq_right fun (h : e.1 = i ∧ e.2 = j) ↦
        hnot ((Prod.ext h.1 h.2 : e = (i, j)) ▸ he)
    have hWe_le : minPartialCost lam A B We ≤ minPartialCost lam A B W := by
      rw [← hopt, ← hM_We]
      exact minPartialCost_le_partialCost lam We hM
    obtain ⟨M', hM', hM'eq⟩ := exists_partialCost_eq_minPartialCost lam (A.erase i) (B.erase j) W
    have hW_le : minPartialCost lam A B W ≤
        W i j + minPartialCost lam (A.erase i) (B.erase j) W := by
      rw [← hM'eq, ← partialCost_insert_eq lam W hi hj hM']
      exact minPartialCost_le_partialCost lam W (isPartialMatching_insert hi hj hM').1
    linarith
  · intro hgt hmem
    obtain ⟨M₀, hM₀, hM₀eq⟩ := exists_partialCost_eq_minPartialCost lam A B We
    have hnot_M₀ : (i, j) ∉ M₀ := fun h ↦ by
      have hle := weight_le_two_mul_of_mem_optimal hM₀ hM₀eq h
      simp [We] at hle
      linarith
    have hM₀_W : partialCost lam A B W M₀ = partialCost lam A B We M₀ := by
      unfold partialCost
      congr 1
      refine Finset.sum_congr rfl fun e he ↦ ?_
      unfold We omitEdge
      exact (ite_eq_right fun (h : e.1 = i ∧ e.2 = j) ↦
        hnot_M₀ ((Prod.ext h.1 h.2 : e = (i, j)) ▸ he)).symm
    have hW_le_We : minPartialCost lam A B W ≤ minPartialCost lam A B We := by
      rw [← hM₀eq, ← hM₀_W]
      exact minPartialCost_le_partialCost lam W hM₀
    have hM' : IsPartialMatching (A.erase i) (B.erase j) (M.erase (i, j)) := by
      refine ⟨fun e he ↦ ?_,
        fun e₁ h1 e₂ h2 ↦ hM.2.1 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2),
        fun e₁ h1 e₂ h2 ↦ hM.2.2 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)⟩
      obtain ⟨hne, heM⟩ := Finset.mem_erase.mp he
      exact ⟨Finset.mem_erase.mpr ⟨fun h1 ↦ hne (hM.2.1 e heM (i, j) hmem h1), (hM.1 e heM).1⟩,
        Finset.mem_erase.mpr ⟨fun h2 ↦ hne (hM.2.2 e heM (i, j) hmem h2), (hM.1 e heM).2⟩⟩
    have hcost : minPartialCost lam A B W =
        W i j + partialCost lam (A.erase i) (B.erase j) W (M.erase (i, j)) := by
      rw [← hopt]
      conv_lhs => rw [← Finset.insert_erase hmem]
      exact partialCost_insert_eq lam W hi hj hM'
    have hle' := minPartialCost_le_partialCost lam W hM'
    linarith

/-- If `(i, j)` is omitted from `W` by setting its weight to `2 * lam + 1`, then the depth-`k+1`
bounding games at `i` coincide with deleting `j` from `B` whenever `j` is unreachable from `i` in
`≤ k + 1` steps of weight `≤ 2 * lam` after omitting `(i, j)`. -/
theorem gameL_omitEdge_eq_erase {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    {A B : Finset ι} {W : ι → ι → ℝ} (hW : ∀ a b, 0 ≤ W a b) {i j : ι}
    (hnot : ¬ CanReach false lam (k + 1) A B (omitEdge W i j (2 * lam + 1)) i j) :
    lowerGameL lam (k + 1) A B (omitEdge W i j (2 * lam + 1)) i =
      lowerGameL lam (k + 1) A (B.erase j) W i ∧
    upperGameL lam (k + 1) A B (omitEdge W i j (2 * lam + 1)) i =
      upperGameL lam (k + 1) A (B.erase j) W i := by
  set We := omitEdge W i j (2 * lam + 1)
  have hWe_nn : ∀ a b, 0 ≤ We a b := omitEdge_nonneg hW i j (by linarith)
  have h1 := (gameL_erase_eq_of_not_canReach hlam (k + 1) A B hWe_nn i j).2 hnot
  have h2 := gameL_congr_weights lam (k + 1) A (B.erase j) (W₁ := We) (W₂ := W) i fun a _ b hb ↦ by
    unfold We omitEdge
    exact ite_eq_right fun h ↦ (Finset.mem_erase.mp hb).1 h.2
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- **Vertex-matched criterion**: for any optimal partial matching $M$ of $(A, B, W)$ and $v \in A$,
if $\Delta_L(v; A, B) < \lambda$ then $v$ is matched in $M$; conversely if $v$ is matched to $j$
in $M$ then $\Delta_L(v; A, B) = W_{vj} - \Delta_R(j; A \setminus \{v\}, B)$. -/
theorem vertex_matched_criterion {lam : ℝ} {A B : Finset ι} {W : ι → ι → ℝ}
    {v : ι} (hv : v ∈ A) {M : Finset (ι × ι)} (hM : IsPartialMatching A B M)
    (hopt : partialCost lam A B W M = minPartialCost lam A B W) :
    (cavityL lam A B W v < lam → ∃ j ∈ B, (v, j) ∈ M) ∧
    (∀ j ∈ B, (v, j) ∈ M → cavityL lam A B W v = W v j - cavityR lam (A.erase v) B W j) := by
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    have hM' : IsPartialMatching (A.erase v) B M :=
      ⟨fun e he ↦ ⟨Finset.mem_erase.mpr ⟨fun h1 ↦
          hnot e.2 (hM.1 e he).2 ((Prod.ext h1 rfl : e = (v, e.2)) ▸ he),
        (hM.1 e he).1⟩, (hM.1 e he).2⟩, hM.2.1, hM.2.2⟩
    have hle' := minPartialCost_le_partialCost lam W hM'
    have hcost := partialCost_erase_left_eq lam W hv (B := B) (M := M)
    unfold cavityL at hlt; linarith
  · intro j hj hvj
    apply le_antisymm
    · rw [cavityL_eq_finsetMinWith lam W hv]
      exact finsetMinWith_le_apply lam _ hj
    · have hM' : IsPartialMatching (A.erase v) (B.erase j) (M.erase (v, j)) := by
        refine ⟨fun e he ↦ ?_,
          fun e₁ h1 e₂ h2 ↦ hM.2.1 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2),
          fun e₁ h1 e₂ h2 ↦ hM.2.2 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)⟩
        obtain ⟨hne, heM⟩ := Finset.mem_erase.mp he
        exact ⟨Finset.mem_erase.mpr ⟨fun h1 ↦ hne (hM.2.1 e heM (v, j) hvj h1), (hM.1 e heM).1⟩,
          Finset.mem_erase.mpr ⟨fun h2 ↦ hne (hM.2.2 e heM (v, j) hvj h2), (hM.1 e heM).2⟩⟩
      have hcost : minPartialCost lam A B W =
          W v j + partialCost lam (A.erase v) (B.erase j) W (M.erase (v, j)) := by
        rw [← hopt]
        conv_lhs => rw [← Finset.insert_erase hvj]
        exact partialCost_insert_eq lam W hv hj hM'
      have hle' := minPartialCost_le_partialCost lam W hM'
      unfold cavityL cavityR; linarith

end EdgeAndVertexCriteria

section BoundedDifferencesAndConcavity

variable {ι : Type*} [DecidableEq ι]

/-- **Row bounded differences**: changing a single row `i₀` of a nonnegative weight matrix changes
`minPartialCost lam A B` by at most `2 * lam`. -/
theorem abs_minPartialCost_sub_le_of_row_eq {lam : ℝ} (hlam : 0 ≤ lam) (A B : Finset ι)
    {W₁ W₂ : ι → ι → ℝ} (hW₁ : ∀ i j, 0 ≤ W₁ i j) (hW₂ : ∀ i j, 0 ≤ W₂ i j)
    {i₀ : ι} (heq : ∀ i, i ≠ i₀ → ∀ j, W₁ i j = W₂ i j) :
    |minPartialCost lam A B W₁ - minPartialCost lam A B W₂| ≤ 2 * lam := by
  have hone : ∀ {U V : ι → ι → ℝ}, (∀ i j, 0 ≤ V i j) →
      (∀ i, i ≠ i₀ → ∀ j, U i j = V i j) →
      minPartialCost lam A B U ≤ minPartialCost lam A B V + 2 * lam := by
    intro U V hV hUV
    obtain ⟨M, hM, hopt⟩ := exists_partialCost_eq_minPartialCost lam A B V
    rw [← hopt]
    by_cases hex : ∃ j ∈ B, (i₀, j) ∈ M
    · obtain ⟨j, _, hij⟩ := hex
      let M' := M.erase (i₀, j)
      have hM' : IsPartialMatching A B M' := isPartialMatching_subset hM (Finset.erase_subset _ _)
      refine (minPartialCost_le_partialCost lam U hM').trans ?_
      unfold partialCost
      have hsum_eq : ∑ e ∈ M', U e.1 e.2 = ∑ e ∈ M', V e.1 e.2 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        obtain ⟨hne, heM⟩ := Finset.mem_erase.mp he
        exact hUV e.1 (fun h1 ↦ hne (hM.2.1 e heM (i₀, j) hij h1)) e.2
      have hsum_V : ∑ e ∈ M, V e.1 e.2 = V i₀ j + ∑ e ∈ M', V e.1 e.2 :=
        (Finset.add_sum_erase M (fun e ↦ V e.1 e.2) hij).symm
      have hM1 : 1 ≤ M.card := Finset.one_le_card.mpr ⟨(i₀, j), hij⟩
      rw [hsum_eq, Finset.card_erase_of_mem hij, Nat.cast_sub hM1, Nat.cast_one]
      linarith [hV i₀ j]
    · push Not at hex
      refine (minPartialCost_le_partialCost lam U hM).trans ?_
      unfold partialCost
      have hsum_eq : ∑ e ∈ M, U e.1 e.2 = ∑ e ∈ M, V e.1 e.2 :=
        Finset.sum_congr rfl fun e he ↦
          hUV e.1 (fun h1 ↦ hex e.2 (hM.1 e he).2 ((Prod.ext h1 rfl : e = (i₀, e.2)) ▸ he)) e.2
      rw [hsum_eq]; linarith
  exact abs_sub_le_iff.mpr
    ⟨by linarith [hone hW₂ heq],
      by linarith [hone hW₁ (fun i hi j ↦ (heq i hi j).symm)]⟩

/-- **Deterministic supergradient / concavity inequality in $\lambda$**: for any optimal partial
matching $M_1$ at $\lambda_1$ and any $\lambda_2 \in \mathbb{R}$,
$M_{\lambda_2}(A, B) \le M_{\lambda_1}(A, B) + (\lambda_2 - \lambda_1)(|A| + |B| - 2 |M_1|)$. -/
theorem minPartialCost_le_add_supergrad {lam₁ lam₂ : ℝ} {A B : Finset ι} {W : ι → ι → ℝ}
    {M₁ : Finset (ι × ι)} (hM₁ : IsPartialMatching A B M₁)
    (hopt₁ : partialCost lam₁ A B W M₁ = minPartialCost lam₁ A B W) :
    minPartialCost lam₂ A B W ≤
      minPartialCost lam₁ A B W +
        (lam₂ - lam₁) * ((A.card : ℝ) + (B.card : ℝ) - 2 * (M₁.card : ℝ)) := by
  calc minPartialCost lam₂ A B W ≤ partialCost lam₂ A B W M₁ :=
        minPartialCost_le_partialCost lam₂ W hM₁
    _ = partialCost lam₁ A B W M₁ +
          (lam₂ - lam₁) * ((A.card : ℝ) + (B.card : ℝ) - 2 * (M₁.card : ℝ)) := by
        unfold partialCost; ring
    _ = minPartialCost lam₁ A B W +
          (lam₂ - lam₁) * ((A.card : ℝ) + (B.card : ℝ) - 2 * (M₁.card : ℝ)) := by
        rw [hopt₁]

/-- Upper bound on the number of unmatched pairs at $\lambda_2$ from the discrete
derivative of `minPartialCost`. -/
theorem unmatched_le_of_minPartialCost_diff [Fintype ι] {lam₁ lam₂ : ℝ}
    {W : ι → ι → ℝ} {M₂ : Finset (ι × ι)}
    (hM₂ : IsPartialMatching Finset.univ Finset.univ M₂)
    (hopt₂ : partialCost lam₂ Finset.univ Finset.univ W M₂ =
      minPartialCost lam₂ Finset.univ Finset.univ W) :
    2 * (lam₂ - lam₁) * ((Fintype.card ι : ℝ) - (M₂.card : ℝ)) ≤
      minPartialCost lam₂ Finset.univ Finset.univ W -
        minPartialCost lam₁ Finset.univ Finset.univ W := by
  have h := minPartialCost_le_add_supergrad (lam₁ := lam₂) (lam₂ := lam₁) hM₂ hopt₂
  simp only [Finset.card_univ] at h
  linarith

end BoundedDifferencesAndConcavity

end ProbabilityTheory
