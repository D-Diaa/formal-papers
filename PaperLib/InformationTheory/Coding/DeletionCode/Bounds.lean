module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.InformationTheory.Coding.DeletionCode.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Levenshtein's Deletion Ball, Confusability Graph, and Asymptotic Code-Size Bounds

This module establishes Levenshtein's fundamental lower and upper bounds on the maximum size
`PaperLib.DeletionCode.maxDeletionCodeCard N k` (`del(N, k)`) of a binary `k`-deletion code of
block length `N`. All results are proved under standard Lean axioms.

1. **Deletion shadow and supersequence ball bounds
   (`PaperLib.DeletionCode.ncard_deletionChannel_le_choose`,
   `PaperLib.DeletionCode.ncard_supersequenceBall_le`,
   `PaperLib.DeletionCode.ncard_supersequenceBall_le_two_mul_pow`)**:
   proves `|σ_k(x)| ≤ N.choose k ≤ N ^ k` and, for every fixed `y : Fin (N - k) → Bool`,
   `|{s : Fin N → Bool | y ∈ σ_k(s)}| ≤ 2 ^ k * N.choose k ≤ 2 * N ^ k` (`1 ≤ k ≤ N`).
2. **Confusability graph coloring and Levenshtein's lower bound
   (`PaperLib.DeletionCode.confusabilityGraph`,
   `PaperLib.DeletionCode.colorable_confusabilityGraph`,
   `PaperLib.DeletionCode.levenshtein_lower_bound`)**: models `k`-deletion confusability on
   `Fin N → Bool` as a simple graph of maximum degree `≤ 2 * N ^ (2 * k)`, obtains a proper
   `(2 * N ^ (2 * k) + 1)`-coloring via `SimpleGraph.IsSubgraphDegenerate`, and deduces
   `2 ^ N ≤ (2 * N ^ (2 * k) + 1) * maxDeletionCodeCard N k`.
3. **Run-block shadow injection and Levenshtein's upper bound (`PaperLib.DeletionCode.runs`,
   `PaperLib.DeletionCode.runCount`,
   `PaperLib.DeletionCode.choose_le_ncard_deletionChannel_of_runCount`,
   `PaperLib.DeletionCode.exists_levenshtein_upper_bound`,
   `PaperLib.DeletionCode.exists_maxDeletionCodeCard_bounds`)**:
   proves that every word with at least `3 * m` monochromatic runs satisfies
   `m.choose k ≤ |σ_k(x)|` by deleting from middle runs of `k` chosen `3`-run blocks, bounds
   few-run words via `4`-th power binomial tail estimates, and proves
   `a_k * 2 ^ N / N ^ (2 * k) ≤ maxDeletionCodeCard N k ≤ A_k * 2 ^ N / N ^ k`.

## Main definitions

- `PaperLib.DeletionCode.confusabilityGraph`: `k`-deletion confusability graph on binary words.
- `PaperLib.DeletionCode.runs`, `PaperLib.DeletionCode.reconstructRuns`,
  `PaperLib.DeletionCode.runCount`: run-length decomposition, reconstruction, and run count of
  binary words.

## Main results

- `PaperLib.DeletionCode.ncard_deletionChannel_le_choose`,
  `PaperLib.DeletionCode.ncard_deletionChannel_le_pow`,
  `PaperLib.DeletionCode.ncard_supersequenceBall_le`,
  `PaperLib.DeletionCode.ncard_supersequenceBall_le_two_mul_pow`
- `PaperLib.DeletionCode.isSubgraphDegenerate_confusabilityGraph`,
  `PaperLib.DeletionCode.colorable_confusabilityGraph`,
  `PaperLib.DeletionCode.levenshtein_lower_bound`
- `PaperLib.DeletionCode.reconstructRuns_runs`,
  `PaperLib.DeletionCode.choose_le_ncard_deletionChannel_of_runCount`,
  `PaperLib.DeletionCode.ncard_runCount_le_bound`,
  `PaperLib.DeletionCode.sum_choose_quarter_pow_four_mul_le`,
  `PaperLib.DeletionCode.exists_levenshtein_upper_bound`,
  `PaperLib.DeletionCode.exists_maxDeletionCodeCard_bounds`

## References

- V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Doklady Akademii Nauk SSSR 163 (1965), 845–848 (English translation: Soviet Physics Doklady 10
  (1966), 707–710), Zbl 0149.15905.
- A. A. Kulkarni and N. Kiyavash, *Nonasymptotic Upper Bounds for Deletion Correcting Codes*,
  IEEE Transactions on Information Theory 59 (2013), 5115–5130, doi:10.1109/tit.2013.2257917.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.
-/

public section

open Finset Function

namespace PaperLib.DeletionCode

section BallAndConfusabilityBounds

private lemma two_pow_le_two_mul_factorial : ∀ {k : ℕ}, 1 ≤ k → 2 ^ k ≤ 2 * k.factorial
  | 0, hk => absurd hk (by omega)
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := two_pow_le_two_mul_factorial (Nat.succ_pos k)
    calc 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      _ ≤ (k + 2) * (2 * (k + 1).factorial) :=
        Nat.mul_le_mul (by omega) ih
      _ = 2 * (k + 2).factorial := by rw [Nat.factorial_succ (k + 1)]; ring

private lemma two_pow_mul_choose_le_two_mul_pow {k n : ℕ} (hk : 1 ≤ k) :
    2 ^ k * n.choose k ≤ 2 * n ^ k := by
  calc 2 ^ k * n.choose k ≤ (2 * k.factorial) * n.choose k :=
        Nat.mul_le_mul_right _ (two_pow_le_two_mul_factorial hk)
    _ = 2 * (k.factorial * n.choose k) := by ring
    _ = 2 * n.descFactorial k := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2 * n ^ k := Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow n k)

/-- For `k ≤ n`, a length-`n` word `x : Fin n → α` has at most `n.choose k` distinct outputs in
`PaperLib.DeletionCode.deletionChannel k x`. -/
theorem ncard_deletionChannel_le_choose {α : Type*} {k n : ℕ} (hk : k ≤ n) (x : Fin n → α) :
    (deletionChannel k x).ncard ≤ n.choose k := by
  classical
  let S : Finset (List α) := (List.sublistsLen (n - k) (List.ofFn x)).toFinset
  have himg : List.ofFn '' deletionChannel k x ⊆ (S : Set (List α)) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_sublistsLen]
    exact ⟨mem_deletionChannel_iff.mp hy, List.length_ofFn⟩
  have hfin : (S : Set (List α)).Finite := S.finite_toSet
  calc (deletionChannel k x).ncard
      = (List.ofFn '' deletionChannel k x).ncard :=
        (Set.ncard_image_of_injective _ List.ofFn_injective).symm
    _ ≤ (S : Set (List α)).ncard := Set.ncard_le_ncard himg hfin
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ (List.sublistsLen (n - k) (List.ofFn x)).length := List.toFinset_card_le _
    _ = n.choose (n - k) := by simp [List.length_sublistsLen]
    _ = n.choose k := Nat.choose_symm hk

/-- For `1 ≤ n` and arbitrary `k`, `(PaperLib.DeletionCode.deletionChannel k x).ncard ≤ n ^ k`. -/
theorem ncard_deletionChannel_le_pow {α : Type*} {k n : ℕ} (hn : 1 ≤ n) (x : Fin n → α) :
    (deletionChannel k x).ncard ≤ n ^ k := by
  by_cases hk : k ≤ n
  · exact (ncard_deletionChannel_le_choose hk x).trans (Nat.choose_le_pow n k)
  · have h0 : n - k = 0 := by omega
    let y₀ : Fin (n - k) → α := fun i ↦ Fin.elim0 (Fin.cast h0 i)
    have hsub : deletionChannel k x ⊆ {y₀} := fun y _ ↦
      Set.mem_singleton_iff.mpr (funext fun i ↦ Fin.elim0 (Fin.cast h0 i))
    calc (deletionChannel k x).ncard
        ≤ ({y₀} : Set (Fin (n - k) → α)).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_singleton y₀)
      _ = 1 := Set.ncard_singleton y₀
      _ ≤ n ^ k := Nat.one_le_pow k n hn

private lemma orderEmbOfFin_compl_congr {n k : ℕ} {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂)
    (h1 : I₁ᶜ.card = k) (h2 : I₂ᶜ.card = k) :
    I₁ᶜ.orderEmbOfFin h1 = I₂ᶜ.orderEmbOfFin h2 := by
  subst h; rfl

/-- Supersequence ball bound: for `k ≤ n` and any fixed target `y : Fin (n - k) → Bool`, at most
`2 ^ k * n.choose k` words `s : Fin n → Bool` contain `y` in `deletionChannel k s`. -/
theorem ncard_supersequenceBall_le {k n : ℕ} (hk : k ≤ n) (y : Fin (n - k) → Bool) :
    ({s : Fin n → Bool | y ∈ deletionChannel k s}).ncard ≤ 2 ^ k * n.choose k := by
  let Ball := {s : Fin n → Bool | y ∈ deletionChannel k s}
  let Cod := {I : Finset (Fin n) // I ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k)} ×
    (Fin k → Bool)
  let φ : Ball → Cod := fun s ↦
    let hs := ofFn_sublist_ofFn_iff.mp (mem_deletionChannel_iff.mp s.2)
    let g := Classical.choose hs
    let hg_mono : StrictMono g := (Classical.choose_spec hs).1
    let I : Finset (Fin n) := Finset.univ.image g
    have hI_card : I.card = n - k := by
      rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_fin]
    have hIc_card : Iᶜ.card = k := by
      rw [Finset.card_compl, Fintype.card_fin, hI_card]; omega
    (⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩⟩,
      fun j ↦ s.1 (Iᶜ.orderEmbOfFin hIc_card j))
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ hφ
    have hI_eq : (φ s₁).1.1 = (φ s₂).1.1 := congrArg (fun p ↦ p.1.1) hφ
    have hfill_eq : (φ s₁).2 = (φ s₂).2 := congrArg Prod.snd hφ
    let hs₁ := ofFn_sublist_ofFn_iff.mp (mem_deletionChannel_iff.mp s₁.2)
    let g₁ := Classical.choose hs₁
    obtain ⟨hg₁_mono, hg₁_eq⟩ := Classical.choose_spec hs₁
    let hs₂ := ofFn_sublist_ofFn_iff.mp (mem_deletionChannel_iff.mp s₂.2)
    let g₂ := Classical.choose hs₂
    obtain ⟨hg₂_mono, hg₂_eq⟩ := Classical.choose_spec hs₂
    change ∀ i, s₁.1 (g₁ i) = y i at hg₁_eq
    change ∀ i, s₂.1 (g₂ i) = y i at hg₂_eq
    have hrange : Set.range g₁ = Set.range g₂ := by
      have hr₁ : (↑((φ s₁).1.1) : Set (Fin n)) = Set.range g₁ := by simp [φ, g₁]
      have hr₂ : (↑((φ s₂).1.1) : Set (Fin n)) = Set.range g₂ := by simp [φ, g₂]
      rw [← hr₁, hI_eq, hr₂]
    have hg_eq : g₁ = g₂ := (hg₁_mono.range_inj_of_wellFoundedLT hg₂_mono).mp hrange
    ext p
    by_cases hp : p ∈ (φ s₁).1.1
    · obtain ⟨i, -, hp_eq⟩ := Finset.mem_image.mp hp
      change g₁ i = p at hp_eq
      rw [← hp_eq, hg₁_eq i, ← hg₂_eq i, hg_eq]
    · have hp_c₁ : p ∈ ((φ s₁).1.1)ᶜ := Finset.mem_compl.mpr hp
      have hIc₁ : ((φ s₁).1.1)ᶜ.card = k := by
        have hI₁ := (Finset.mem_powersetCard.mp (φ s₁).1.2).2
        rw [Finset.card_compl, Fintype.card_fin, hI₁]; omega
      have hIc₂ : ((φ s₂).1.1)ᶜ.card = k := by
        have hI₂ := (Finset.mem_powersetCard.mp (φ s₂).1.2).2
        rw [Finset.card_compl, Fintype.card_fin, hI₂]; omega
      have hp_range : p ∈ Set.range (((φ s₁).1.1)ᶜ.orderEmbOfFin hIc₁) := by
        rw [Finset.range_orderEmbOfFin]; exact hp_c₁
      obtain ⟨j, rfl⟩ := hp_range
      have hj := congrFun hfill_eq j
      change s₁.1 (((φ s₁).1.1)ᶜ.orderEmbOfFin hIc₁ j) =
        s₂.1 (((φ s₂).1.1)ᶜ.orderEmbOfFin hIc₂ j) at hj
      have hemb_eq : ((φ s₁).1.1)ᶜ.orderEmbOfFin hIc₁ j =
          ((φ s₂).1.1)ᶜ.orderEmbOfFin hIc₂ j :=
        congrFun (congrArg DFunLike.coe (orderEmbOfFin_compl_congr hI_eq hIc₁ hIc₂)) j
      rwa [← hemb_eq] at hj
  have hcard_le : Nat.card Ball ≤ Nat.card Cod := Nat.card_le_card_of_injective φ hφ_inj
  rw [← Nat.card_coe_set_eq]
  refine hcard_le.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Nat.choose_symm hk, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, mul_comm]

/-- Polynomial supersequence ball bound: for `1 ≤ k ≤ n` and `y : Fin (n - k) → Bool`, at most
`2 * n ^ k` words `s : Fin n → Bool` contain `y` in `PaperLib.DeletionCode.deletionChannel k s`. -/
theorem ncard_supersequenceBall_le_two_mul_pow {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (y : Fin (n - k) → Bool) :
    ({s : Fin n → Bool | y ∈ deletionChannel k s}).ncard ≤ 2 * n ^ k :=
  (ncard_supersequenceBall_le hk y).trans (two_pow_mul_choose_le_two_mul_pow hk1)

/-- The `k`-deletion confusability graph on `Fin n → Bool`: distinct binary words are adjacent if
and only if their `k`-deletion channels intersect. -/
def confusabilityGraph (n k : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x₁ x₂ := x₁ ≠ x₂ ∧ ¬ Disjoint (deletionChannel k x₁) (deletionChannel k x₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.DeletionCode.confusabilityGraph`. -/
lemma confusabilityGraph_adj_def (n k : ℕ) (x₁ x₂ : Fin n → Bool) :
    (confusabilityGraph n k).Adj x₁ x₂ =
      (x₁ ≠ x₂ ∧ ¬ Disjoint (deletionChannel k x₁) (deletionChannel k x₂)) := by rfl

/-- Decidability of adjacency in `PaperLib.DeletionCode.confusabilityGraph`. -/
noncomputable instance instDecidableRelConfusabilityGraphAdj (n k : ℕ) :
    DecidableRel (confusabilityGraph n k).Adj :=
  Classical.decRel _

/-- A subset `C : Set (Fin n → Bool)` is an independent set in `confusabilityGraph n k` if and only
if `C` is a `k`-deletion code. -/
theorem isIndepSet_confusabilityGraph_iff_isDeletionCode {n k : ℕ} (C : Set (Fin n → Bool)) :
    (confusabilityGraph n k).IsIndepSet C ↔ IsDeletionCode k C := by
  rw [SimpleGraph.IsIndepSet, isDeletionCode_def]
  refine ⟨fun h c₁ hc₁ c₂ hc₂ hne ↦ by_contra fun hnd ↦ h hc₁ hc₂ hne ⟨hne, hnd⟩,
    fun h c₁ hc₁ c₂ hc₂ hne hadj ↦ hadj.2 (h c₁ hc₁ c₂ hc₂ hne)⟩

private lemma two_pow_sub_one_le_two_mul_pow_two_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hlt : n < k) : 2 ^ n - 1 ≤ 2 * n ^ (2 * k) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have h1 : 2 ^ n ≤ n ^ n := Nat.pow_le_pow_left hn2 n
    have h2 : n ^ n ≤ n ^ (2 * k) := Nat.pow_le_pow_right hn (by omega)
    omega

/-- Degree bound in `confusabilityGraph n k`: for `1 ≤ n` and `1 ≤ k`, every vertex `x` has at most
`2 * n ^ (2 * k)` confusable neighbors. -/
theorem ncard_neighbor_confusabilityGraph_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (x : Fin n → Bool) :
    {w : Fin n → Bool | (confusabilityGraph n k).Adj x w}.ncard ≤ 2 * n ^ (2 * k) := by
  by_cases hkn : k ≤ n
  · let F := Finset.univ.filter fun y : Fin (n - k) → Bool ↦
      List.Sublist (List.ofFn y) (List.ofFn x)
    have hF_eq : (F : Set (Fin (n - k) → Bool)) = deletionChannel k x := by
      ext y; simp [F, mem_deletionChannel_iff]
    have hF_card : F.card ≤ n ^ k := by
      rw [← Set.ncard_coe_finset, hF_eq]
      exact ncard_deletionChannel_le_pow hn x
    let B : (Fin (n - k) → Bool) → Finset (Fin n → Bool) := fun y ↦
      Finset.univ.filter fun w : Fin n → Bool ↦ List.Sublist (List.ofFn y) (List.ofFn w)
    have hB_card : ∀ y ∈ F, (B y).card ≤ 2 * n ^ k := fun y _ ↦ by
      rw [← Set.ncard_coe_finset]
      have hset : (B y : Set (Fin n → Bool)) = {w : Fin n → Bool | y ∈ deletionChannel k w} := by
        ext w; simp [B, mem_deletionChannel_iff]
      rw [hset]
      exact ncard_supersequenceBall_le_two_mul_pow hk hkn y
    have hsub : {w : Fin n → Bool | (confusabilityGraph n k).Adj x w} ⊆
        (F.biUnion B : Set (Fin n → Bool)) := by
      intro w hw
      change (confusabilityGraph n k).Adj x w at hw
      rw [confusabilityGraph_adj_def, Set.not_disjoint_iff] at hw
      obtain ⟨_, y, hyx, hyw⟩ := hw
      rw [Finset.coe_biUnion, Set.mem_iUnion₂]
      exact ⟨y, by rwa [← hF_eq] at hyx, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, mem_deletionChannel_iff.mp hyw⟩)⟩
    calc {w : Fin n → Bool | (confusabilityGraph n k).Adj x w}.ncard
        ≤ (F.biUnion B : Set (Fin n → Bool)).ncard :=
          Set.ncard_le_ncard hsub (F.biUnion B).finite_toSet
      _ = (F.biUnion B).card := Set.ncard_coe_finset _
      _ ≤ ∑ y ∈ F, (B y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ F, (2 * n ^ k) := Finset.sum_le_sum hB_card
      _ = F.card * (2 * n ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n ^ k * (2 * n ^ k) := Nat.mul_le_mul_right _ hF_card
      _ = 2 * (n ^ k * n ^ k) := by ring
      _ = 2 * n ^ (2 * k) := by rw [← pow_add, ← two_mul]
  · have hlt : n < k := not_le.mp hkn
    have hsub : {w : Fin n → Bool | (confusabilityGraph n k).Adj x w} ⊆ {x}ᶜ :=
      fun w hw hwx ↦ hw.1 (Set.mem_singleton_iff.mp hwx).symm
    calc {w : Fin n → Bool | (confusabilityGraph n k).Adj x w}.ncard
        ≤ ({x}ᶜ : Set (Fin n → Bool)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 2 ^ n - 1 := by
          rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
      _ ≤ 2 * n ^ (2 * k) := two_pow_sub_one_le_two_mul_pow_two_mul hn hk hlt

/-- For `1 ≤ n` and `1 ≤ k`, `confusabilityGraph n k` is `(2 * n ^ (2 * k))`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_confusabilityGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (confusabilityGraph n k).IsSubgraphDegenerate (2 * n ^ (2 * k)) := by
  intro S _ ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  have hsub_S : {w ∈ S | (confusabilityGraph n k).Adj v w} ⊆
      {w : Fin n → Bool | (confusabilityGraph n k).Adj v w} := fun _ hw ↦ hw.2
  exact (Set.ncard_le_ncard hsub_S (Set.toFinite _)).trans
    (ncard_neighbor_confusabilityGraph_le hn hk v)

/-- Proper `(2 * n ^ (2 * k) + 1)`-colorability of `confusabilityGraph n k` (`1 ≤ n`, `1 ≤ k`). -/
theorem colorable_confusabilityGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (confusabilityGraph n k).Colorable (2 * n ^ (2 * k) + 1) :=
  (isSubgraphDegenerate_confusabilityGraph hn hk).colorable_of_finite

/-- Levenshtein's lower bound on `maxDeletionCodeCard N k`: for all `1 ≤ N` and `1 ≤ k`,
`2 ^ N ≤ (2 * N ^ (2 * k) + 1) * maxDeletionCodeCard N k`. -/
theorem levenshtein_lower_bound {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    2 ^ N ≤ (2 * N ^ (2 * k) + 1) * maxDeletionCodeCard N k := by
  obtain ⟨col⟩ := colorable_confusabilityGraph hN hk
  let K := 2 * N ^ (2 * k) + 1
  have hbdd : BddAbove {M : ℕ | ∃ C : Set (Fin N → Bool), IsDeletionCode k C ∧ C.ncard = M} := by
    refine ⟨2 ^ N, ?_⟩
    rintro M ⟨C, -, rfl⟩
    calc C.ncard ≤ (Set.univ : Set (Fin N → Bool)).ncard := Set.ncard_le_ncard (Set.subset_univ C)
      _ = 2 ^ N := by simp [Set.ncard_univ]
  have hfiber : ∀ c : Fin K,
      (Finset.univ.filter fun x : Fin N → Bool ↦ col x = c).card ≤ maxDeletionCodeCard N k := by
    intro c
    let Fc := Finset.univ.filter fun x : Fin N → Bool ↦ col x = c
    have hcode : IsDeletionCode k (Fc : Set (Fin N → Bool)) := by
      rw [← isIndepSet_confusabilityGraph_iff_isDeletionCode]
      intro x₁ hx₁ x₂ hx₂ _ hadj
      have hc₁ : col x₁ = c := (Finset.mem_filter.mp hx₁).2
      have hc₂ : col x₂ = c := (Finset.mem_filter.mp hx₂).2
      exact col.valid hadj (hc₁.trans hc₂.symm)
    rw [← Set.ncard_coe_finset, maxDeletionCodeCard_def]
    exact le_csSup hbdd ⟨(Fc : Set (Fin N → Bool)), hcode, rfl⟩
  calc 2 ^ N = (Finset.univ : Finset (Fin N → Bool)).card := by simp
    _ = ∑ c : Fin K, (Finset.univ.filter fun x : Fin N → Bool ↦ col x = c).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro c₁ _ c₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    _ ≤ ∑ _c : Fin K, maxDeletionCodeCard N k := Finset.sum_le_sum fun c _ ↦ hfiber c
    _ = K * maxDeletionCodeCard N k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]

end BallAndConfusabilityBounds

section RunDecomposition

/-- Run-length encoding of a Boolean list `l : List Bool` into maximal nonempty monochromatic runs
`(bit, length)`. -/
def runs : List Bool → List (Bool × ℕ)
  | [] => []
  | b :: xs =>
    match runs xs with
    | [] => [(b, 1)]
    | (b', len) :: rest =>
      if b = b' then (b, len + 1) :: rest else (b, 1) :: (b', len) :: rest

/-- Definitional unfolding of `PaperLib.DeletionCode.runs` on the empty list. -/
@[simp]
lemma runs_nil : runs [] = [] := by rfl

/-- Reconstructs a Boolean list from a list of `(bit, length)` pairs. -/
def reconstructRuns (rs : List (Bool × ℕ)) : List Bool :=
  (rs.map fun p ↦ _root_.List.replicate p.2 p.1).flatten

/-- Definitional unfolding of `PaperLib.DeletionCode.reconstructRuns`. -/
lemma reconstructRuns_def (rs : List (Bool × ℕ)) :
    reconstructRuns rs = (rs.map fun p ↦ _root_.List.replicate p.2 p.1).flatten := by rfl

private lemma reconstructRuns_nil : reconstructRuns [] = [] := rfl

private lemma reconstructRuns_cons (p : Bool × ℕ) (rs : List (Bool × ℕ)) :
    reconstructRuns (p :: rs) = _root_.List.replicate p.2 p.1 ++ reconstructRuns rs := rfl

private lemma reconstructRuns_append (r₁ r₂ : List (Bool × ℕ)) :
    reconstructRuns (r₁ ++ r₂) = reconstructRuns r₁ ++ reconstructRuns r₂ := by
  induction r₁ with
  | nil => rfl
  | cons p rs ih => simp [reconstructRuns_cons, ih, _root_.List.append_assoc]

/-- Exact reconstruction identity `PaperLib.DeletionCode.reconstructRuns (runs l) = l`. -/
theorem reconstructRuns_runs : ∀ l : List Bool, reconstructRuns (runs l) = l
  | [] => rfl
  | b :: xs => by
    have ih := reconstructRuns_runs xs
    dsimp only [runs]
    cases hrs : runs xs with
    | nil =>
      rw [hrs] at ih
      simpa [reconstructRuns] using congrArg (b :: ·) ih
    | cons p rest =>
      rcases p with ⟨b', len⟩
      rw [hrs] at ih
      by_cases hbb : b = b'
      · subst hbb
        simp only [↓reduceIte, reconstructRuns_cons, _root_.List.replicate_succ,
          _root_.List.cons_append]
        exact congrArg (b :: ·) ih
      · simp only [hbb, ↓reduceIte, reconstructRuns_cons]
        exact congrArg (b :: ·) ih

/-- Every monochromatic run in `PaperLib.DeletionCode.runs l` has positive length (`1 ≤ p.2`). -/
theorem one_le_snd_of_mem_runs : ∀ {l : List Bool} {p : Bool × ℕ}, p ∈ runs l → 1 ≤ p.2
  | [], _, hp => by cases hp
  | b :: xs, p, hp => by
    dsimp only [runs] at hp
    revert hp
    cases hrs : runs xs with
    | nil =>
      intro hp
      rcases _root_.List.mem_singleton.mp hp with rfl
      omega
    | cons q rest =>
      rcases q with ⟨b', len⟩
      by_cases hbb : b = b'
      · simp only [hbb, ↓reduceIte, _root_.List.mem_cons]
        rintro (rfl | hp_rest)
        · omega
        · exact one_le_snd_of_mem_runs (hrs ▸ _root_.List.mem_cons_of_mem _ hp_rest)
      · simp only [hbb, ↓reduceIte, _root_.List.mem_cons]
        rintro (rfl | rfl | hp_rest)
        · omega
        · exact one_le_snd_of_mem_runs (hrs ▸ _root_.List.mem_cons_self)
        · exact one_le_snd_of_mem_runs (hrs ▸ _root_.List.mem_cons_of_mem _ hp_rest)

private lemma head_fst_runs_cons (b : Bool) (xs : List Bool) :
    ∃ len rest, runs (b :: xs) = (b, len) :: rest := by
  dsimp only [runs]
  cases runs xs with
  | nil => exact ⟨1, [], rfl⟩
  | cons q rest =>
    rcases q with ⟨b', len⟩
    by_cases hbb : b = b'
    · exact ⟨len + 1, rest, by simp [hbb]⟩
    · exact ⟨1, (b', len) :: rest, by simp [hbb]⟩

private lemma runs_cons (b : Bool) (xs : List Bool) :
    runs (b :: xs) =
      match runs xs with
      | [] => [(b, 1)]
      | (b', len) :: rest =>
        if b = b' then (b, len + 1) :: rest else (b, 1) :: (b', len) :: rest := rfl

/-- Consecutive runs in `PaperLib.DeletionCode.runs l` have opposite Boolean polarities. -/
theorem getElem_fst_runs_succ :
    ∀ (l : List Bool) (j : ℕ) (hj : j + 1 < (runs l).length),
      (runs l)[j + 1].1 = !((runs l)[j].1)
  | [], _, hj => by simp at hj
  | [_], _, hj => by simp [runs] at hj
  | b :: c :: ys, j, hj => by
    obtain ⟨len, rest, hrc⟩ := head_fst_runs_cons c ys
    have hstep : runs (b :: c :: ys) =
        if b = c then (b, len + 1) :: rest else (b, 1) :: (c, len) :: rest := by
      rw [runs_cons, hrc]
    by_cases hbc : b = c
    · subst hbc
      have hj' : j + 1 < (runs (b :: ys)).length := by
        simpa [hstep, hrc] using hj
      have ih := getElem_fst_runs_succ (b :: ys) j hj'
      cases j with
      | zero =>
        simp only [hstep, ↓reduceIte, hrc, _root_.List.getElem_cons_succ,
          _root_.List.getElem_cons_zero] at ih ⊢
        exact ih
      | succ j' =>
        simp only [hstep, ↓reduceIte, hrc, _root_.List.getElem_cons_succ] at ih ⊢
        exact ih
    · cases j with
      | zero =>
        simp only [hstep, hbc, ↓reduceIte, _root_.List.getElem_cons_succ,
          _root_.List.getElem_cons_zero]
        cases b <;> cases c <;> simp_all
      | succ j' =>
        have hj' : j' + 1 < (runs (c :: ys)).length := by
          simp only [hstep, hbc, ↓reduceIte, _root_.List.length_cons] at hj
          rw [hrc, _root_.List.length_cons]; omega
        have ih := getElem_fst_runs_succ (c :: ys) j' hj'
        cases j' with
        | zero =>
          simp only [hstep, hbc, ↓reduceIte, hrc, _root_.List.getElem_cons_succ,
            _root_.List.getElem_cons_zero] at ih ⊢
          exact ih
        | succ j'' =>
          simp only [hstep, hbc, ↓reduceIte, hrc, _root_.List.getElem_cons_succ] at ih ⊢
          exact ih

private def listTransitions : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if a = b then 0 else 1) + listTransitions (b :: xs)

private lemma length_runs_cons (b : Bool) :
    ∀ xs : List Bool, (runs (b :: xs)).length = 1 + listTransitions (b :: xs)
  | [] => rfl
  | c :: ys => by
    obtain ⟨len, rest, hrc⟩ := head_fst_runs_cons c ys
    have ih := length_runs_cons c ys
    rw [hrc, _root_.List.length_cons] at ih
    rw [runs_cons, hrc]
    dsimp only [listTransitions]
    by_cases hbc : b = c
    · simp only [hbc, ↓reduceIte, _root_.List.length_cons]; omega
    · simp only [hbc, ↓reduceIte, _root_.List.length_cons]; omega

private lemma listTransitions_ofFn_succ {m : ℕ} (x : Fin (m + 1) → Bool) :
    listTransitions (List.ofFn x) =
      (Finset.univ.filter fun i : Fin m ↦ x i.castSucc ≠ x i.succ).card := by
  induction m with
  | zero => simp [listTransitions]
  | succ m ih =>
    rw [List.ofFn_succ (f := x), List.ofFn_succ (f := fun i : Fin (m + 1) ↦ x i.succ)]
    dsimp only [listTransitions]
    rw [← List.ofFn_succ (f := fun i : Fin (m + 1) ↦ x i.succ), ih (fun i ↦ x i.succ)]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    by_cases h0 : x 0 = x 1 <;> simp [h0]

end RunDecomposition

section LevenshteinUpperBound

/-- Number of maximal monochromatic runs in a binary word `x : Fin N → Bool`. -/
def runCount {N : ℕ} (x : Fin N → Bool) : ℕ :=
  (runs (List.ofFn x)).length

/-- Definitional unfolding of `PaperLib.DeletionCode.runCount`. -/
lemma runCount_def {N : ℕ} (x : Fin N → Bool) :
    runCount x = (runs (List.ofFn x)).length := by rfl

private def threeRunBlock (rs : List (Bool × ℕ)) (r : ℕ) (del : Bool) : List Bool :=
  let p₁ := rs.getD (3 * r) (false, 0)
  let p₂ := rs.getD (3 * r + 1) (false, 0)
  let p₃ := rs.getD (3 * r + 2) (false, 0)
  List.replicate p₁.2 p₁.1 ++
    List.replicate (if del then p₂.2 - 1 else p₂.2) p₂.1 ++
    List.replicate p₃.2 p₃.1

private lemma replicate_sub_one_sublist (n : ℕ) (a : Bool) :
    List.Sublist (List.replicate (n - 1) a) (List.replicate n a) := by
  cases n with
  | zero => exact List.Sublist.refl _
  | succ n => exact List.Sublist.cons a (List.Sublist.refl _)

private lemma threeRunBlock_eq_of_lt {rs : List (Bool × ℕ)} {r : ℕ}
    (hr : 3 * r + 2 < rs.length) (del : Bool) :
    threeRunBlock rs r del =
      List.replicate rs[3 * r].2 rs[3 * r].1 ++
        List.replicate (if del then rs[3 * r + 1].2 - 1 else rs[3 * r + 1].2) rs[3 * r + 1].1 ++
        List.replicate rs[3 * r + 2].2 rs[3 * r + 2].1 := by
  dsimp only [threeRunBlock]
  rw [List.getD_eq_getElem rs (false, 0) (by omega : 3 * r < rs.length),
    List.getD_eq_getElem rs (false, 0) (by omega : 3 * r + 1 < rs.length),
    List.getD_eq_getElem rs (false, 0) (by omega : 3 * r + 2 < rs.length)]

private lemma threeRunBlock_false_eq {rs : List (Bool × ℕ)} {r : ℕ}
    (hr : 3 * r + 2 < rs.length) :
    threeRunBlock rs r false =
      reconstructRuns [rs[3 * r], rs[3 * r + 1], rs[3 * r + 2]] := by
  rw [threeRunBlock_eq_of_lt hr false]
  simp [reconstructRuns, List.append_assoc]

private lemma threeRunBlock_sublist {rs : List (Bool × ℕ)} (r : ℕ) (del : Bool) :
    List.Sublist (threeRunBlock rs r del) (threeRunBlock rs r false) := by
  dsimp only [threeRunBlock]
  cases del
  · exact List.Sublist.refl _
  · simp only [↓reduceIte, Bool.false_eq_true]
    refine List.Sublist.append (List.Sublist.append (List.Sublist.refl _) ?_) (List.Sublist.refl _)
    exact replicate_sub_one_sublist _ _

private lemma length_threeRunBlock {rs : List (Bool × ℕ)} {r : ℕ}
    (hr : 3 * r + 2 < rs.length) (hp₂ : 1 ≤ rs[3 * r + 1].2) (del : Bool) :
    (threeRunBlock rs r del).length =
      (threeRunBlock rs r false).length - if del then 1 else 0 := by
  rw [threeRunBlock_eq_of_lt hr del, threeRunBlock_eq_of_lt hr false]
  cases del
  · simp
  · simp; omega

private lemma threeRunBlock_discriminate {rs : List (Bool × ℕ)} {r : ℕ}
    (hr : 3 * r + 2 < rs.length)
    (h23 : rs[3 * r + 2].1 = !(rs[3 * r + 1].1))
    (hp₂ : 1 ≤ rs[3 * r + 1].2) (hp₃ : 1 ≤ rs[3 * r + 2].2)
    (B₁ B₂ : List Bool) :
    threeRunBlock rs r true ++ B₁ ≠ threeRunBlock rs r false ++ B₂ := by
  intro heq
  rw [threeRunBlock_eq_of_lt hr true, threeRunBlock_eq_of_lt hr false] at heq
  simp only [↓reduceIte, Bool.false_eq_true] at heq
  let idx := rs[3 * r].2 + (rs[3 * r + 1].2 - 1)
  have hlt_t : idx < (List.replicate rs[3 * r].2 rs[3 * r].1 ++
      List.replicate (rs[3 * r + 1].2 - 1) rs[3 * r + 1].1 ++
      List.replicate rs[3 * r + 2].2 rs[3 * r + 2].1).length := by
    simp [idx]; omega
  have hlt_f : idx < (List.replicate rs[3 * r].2 rs[3 * r].1 ++
      List.replicate rs[3 * r + 1].2 rs[3 * r + 1].1 ++
      List.replicate rs[3 * r + 2].2 rs[3 * r + 2].1).length := by
    simp [idx]; omega
  have hval_t : (List.replicate rs[3 * r].2 rs[3 * r].1 ++
      List.replicate (rs[3 * r + 1].2 - 1) rs[3 * r + 1].1 ++
      List.replicate rs[3 * r + 2].2 rs[3 * r + 2].1 ++ B₁)[idx]'(by
        rw [List.length_append]; omega) = rs[3 * r + 2].1 := by
    rw [List.getElem_append_left hlt_t, List.getElem_append_right (by simp [idx])]
    simp [idx]
  have hval_f : (List.replicate rs[3 * r].2 rs[3 * r].1 ++
      List.replicate rs[3 * r + 1].2 rs[3 * r + 1].1 ++
      List.replicate rs[3 * r + 2].2 rs[3 * r + 2].1 ++ B₂)[idx]'(by
        rw [List.length_append]; omega) = rs[3 * r + 1].1 := by
    rw [List.getElem_append_left hlt_f,
      List.getElem_append_left (by simp [idx]; omega),
      List.getElem_append_right (by simp [idx])]
    simp [idx]
  have hcongr := congrArg (fun l ↦ l.getD idx false) heq
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    hval_t, hval_f] at hcongr
  rw [h23] at hcongr
  cases hb : rs[3 * r + 1].1
  · rw [hb] at hcongr; cases hcongr
  · rw [hb] at hcongr; cases hcongr

private def assembleFrom (rs : List (Bool × ℕ)) (m : ℕ) (S : Finset (Fin m)) : ℕ → List Bool
  | 0 => reconstructRuns (rs.drop (3 * m))
  | c + 1 =>
    threeRunBlock rs (m - (c + 1))
      (if hr : m - (c + 1) < m then decide (⟨m - (c + 1), hr⟩ ∈ S) else false) ++
      assembleFrom rs m S c

private lemma assembleFrom_succ (rs : List (Bool × ℕ)) (m : ℕ) (S : Finset (Fin m)) (c : ℕ) :
    assembleFrom rs m S (c + 1) =
      threeRunBlock rs (m - (c + 1))
        (if hr : m - (c + 1) < m then decide (⟨m - (c + 1), hr⟩ ∈ S) else false) ++
        assembleFrom rs m S c := rfl

private lemma assembleFrom_empty {rs : List (Bool × ℕ)} {m : ℕ} (hm : 3 * m ≤ rs.length) :
    ∀ c ≤ m, assembleFrom rs m ∅ c = reconstructRuns (rs.drop (3 * (m - c)))
  | 0, _ => by simp [assembleFrom]
  | c + 1, hc => by
    have hr : m - (c + 1) < m := by omega
    have h3 : 3 * (m - (c + 1)) + 2 < rs.length := by omega
    rw [assembleFrom_succ]
    simp only [hr, ↓reduceDIte, Finset.notMem_empty, decide_false]
    rw [assembleFrom_empty hm c (by omega), threeRunBlock_false_eq h3]
    have hdrop : rs.drop (3 * (m - (c + 1))) =
        [rs[3 * (m - (c + 1))], rs[3 * (m - (c + 1)) + 1], rs[3 * (m - (c + 1)) + 2]] ++
          rs.drop (3 * (m - c)) := by
      have heq_idx : 3 * (m - c) = 3 * (m - (c + 1)) + 3 := by omega
      rw [heq_idx]
      let base := 3 * (m - (c + 1))
      have h1 := List.drop_eq_getElem_cons (by omega : base < rs.length)
      have h2 := List.drop_eq_getElem_cons (by omega : base + 1 < rs.length)
      have h3' := List.drop_eq_getElem_cons (by omega : base + 2 < rs.length)
      simp only [base] at h1 h2 h3'
      rw [h1, h2, h3']; rfl
    rw [hdrop, reconstructRuns_append]

private lemma assembleFrom_sublist {rs : List (Bool × ℕ)} {m : ℕ} (S : Finset (Fin m)) :
    ∀ c : ℕ, List.Sublist (assembleFrom rs m S c) (assembleFrom rs m ∅ c)
  | 0 => List.Sublist.refl _
  | c + 1 => by
    rw [assembleFrom_succ, assembleFrom_succ]
    have hfalse : (if hr : m - (c + 1) < m then decide (⟨m - (c + 1), hr⟩ ∈ (∅ : Finset (Fin m)))
        else false) = false := by simp
    rw [hfalse]
    exact List.Sublist.append (threeRunBlock_sublist _ _) (assembleFrom_sublist S c)

private lemma length_assembleFrom {rs : List (Bool × ℕ)} {m : ℕ} (hm : 3 * m ≤ rs.length)
    (hpos : ∀ p ∈ rs, 1 ≤ p.2) (S : Finset (Fin m)) :
    ∀ c ≤ m, (assembleFrom rs m S c).length +
        (S.filter fun j : Fin m ↦ m - c ≤ j.1).card =
      (assembleFrom rs m ∅ c).length
  | 0, _ => by
    have hemp : (S.filter fun j : Fin m ↦ m - 0 ≤ j.1) = ∅ := by
      ext j; simp
    rw [hemp]; simp [assembleFrom]
  | c + 1, hc => by
    have hr : m - (c + 1) < m := by omega
    have h3 : 3 * (m - (c + 1)) + 2 < rs.length := by omega
    have hp₂ : 1 ≤ rs[3 * (m - (c + 1)) + 1].2 := hpos _ (List.getElem_mem _)
    have ih := length_assembleFrom hm hpos S c (by omega)
    rw [assembleFrom_succ, assembleFrom_succ]
    simp only [hr, ↓reduceDIte, Finset.notMem_empty, decide_false, List.length_append]
    rw [length_threeRunBlock h3 hp₂]
    have hpos_blk : 1 ≤ (threeRunBlock rs (m - (c + 1)) false).length := by
      rw [threeRunBlock_eq_of_lt h3 false]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_replicate]
      omega
    have hfilt : (S.filter fun j : Fin m ↦ m - (c + 1) ≤ j.1).card =
        (if ⟨m - (c + 1), hr⟩ ∈ S then 1 else 0) +
          (S.filter fun j : Fin m ↦ m - c ≤ j.1).card := by
      by_cases hmem : (⟨m - (c + 1), hr⟩ : Fin m) ∈ S
      · have hins : (S.filter fun j : Fin m ↦ m - (c + 1) ≤ j.1) =
            insert ⟨m - (c + 1), hr⟩ (S.filter fun j : Fin m ↦ m - c ≤ j.1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hjS, hle⟩
            by_cases hjr : j.1 = m - (c + 1)
            · exact Or.inl hjr
            · exact Or.inr ⟨hjS, by omega⟩
          · rintro (hjr | ⟨hjS, hle⟩)
            · have hjeq : j = ⟨m - (c + 1), hr⟩ := Fin.ext hjr
              exact ⟨hjeq.symm ▸ hmem, by omega⟩
            · exact ⟨hjS, by omega⟩
        have hnot : (⟨m - (c + 1), hr⟩ : Fin m) ∉ S.filter (fun j : Fin m ↦ m - c ≤ j.1) := by
          rw [Finset.mem_filter]; rintro ⟨_, hle⟩; dsimp at hle; omega
        simp only [hmem, ↓reduceIte, hins, Finset.card_insert_of_notMem hnot]
        omega
      · have heq_f : (S.filter fun j : Fin m ↦ m - (c + 1) ≤ j.1) =
            (S.filter fun j : Fin m ↦ m - c ≤ j.1) := by
          ext j; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hjS, _hle⟩ ↦ ⟨hjS, ?_⟩, fun ⟨hjS, _hle⟩ ↦ ⟨hjS, by omega⟩⟩
          by_contra hlt
          have hjeq : j = ⟨m - (c + 1), hr⟩ := Fin.ext (by dsimp; omega)
          exact hmem (hjeq ▸ hjS)
        rw [heq_f]; simp [hmem]
    rw [hfilt]
    by_cases hmem : (⟨m - (c + 1), hr⟩ : Fin m) ∈ S
    · have hd : decide (⟨m - (c + 1), hr⟩ ∈ S) = true := decide_eq_true hmem
      rw [hd]; simp only [hmem, ↓reduceIte]; omega
    · have hd : decide (⟨m - (c + 1), hr⟩ ∈ S) = false := decide_eq_false hmem
      rw [hd]; simp only [hmem, Bool.false_eq_true, ↓reduceIte]; omega

private lemma assembleFrom_eq_iff {rs : List (Bool × ℕ)} {m : ℕ} (hm : 3 * m ≤ rs.length)
    (hpos : ∀ p ∈ rs, 1 ≤ p.2)
    (halt : ∀ j : ℕ, (hj : j + 1 < rs.length) → rs[j + 1].1 = !(rs[j].1))
    {S₁ S₂ : Finset (Fin m)} :
    ∀ c ≤ m, assembleFrom rs m S₁ c = assembleFrom rs m S₂ c →
      ∀ j : Fin m, m - c ≤ j.1 → (j ∈ S₁ ↔ j ∈ S₂)
  | 0, _, _ => fun j hj ↦ absurd hj (by omega)
  | c + 1, hc, heq => by
    have hr : m - (c + 1) < m := by omega
    have h3 : 3 * (m - (c + 1)) + 2 < rs.length := by omega
    have h23 : rs[3 * (m - (c + 1)) + 2].1 = !(rs[3 * (m - (c + 1)) + 1].1) :=
      halt (3 * (m - (c + 1)) + 1) (by omega)
    have hp₂ : 1 ≤ rs[3 * (m - (c + 1)) + 1].2 := hpos _ (List.getElem_mem _)
    have hp₃ : 1 ≤ rs[3 * (m - (c + 1)) + 2].2 := hpos _ (List.getElem_mem _)
    rw [assembleFrom_succ, assembleFrom_succ] at heq
    simp only [hr, ↓reduceDIte] at heq
    have hdel_eq : decide (⟨m - (c + 1), hr⟩ ∈ S₁) = decide (⟨m - (c + 1), hr⟩ ∈ S₂) := by
      cases hd₁ : decide (⟨m - (c + 1), hr⟩ ∈ S₁) <;>
        cases hd₂ : decide (⟨m - (c + 1), hr⟩ ∈ S₂)
      · rfl
      · rw [hd₁, hd₂] at heq
        exact (threeRunBlock_discriminate h3 h23 hp₂ hp₃ _ _ heq.symm).elim
      · rw [hd₁, hd₂] at heq
        exact (threeRunBlock_discriminate h3 h23 hp₂ hp₃ _ _ heq).elim
      · rfl
    have hr_iff : (⟨m - (c + 1), hr⟩ : Fin m) ∈ S₁ ↔ (⟨m - (c + 1), hr⟩ : Fin m) ∈ S₂ := by
      simpa [decide_eq_decide] using hdel_eq
    rw [hdel_eq] at heq
    have htail : assembleFrom rs m S₁ c = assembleFrom rs m S₂ c :=
      List.append_cancel_left heq
    have ih := assembleFrom_eq_iff hm hpos halt c (by omega) htail
    intro j hj
    by_cases hjr : j.1 = m - (c + 1)
    · have hjeq : j = ⟨m - (c + 1), hr⟩ := Fin.ext hjr
      rwa [hjeq]
    · exact ih j (by omega)

/-- 3-run block shadow lower bound: if `x : Fin N → Bool` has at least `3 * m` maximal
monochromatic runs, then `m.choose k ≤ (PaperLib.DeletionCode.deletionChannel k x).ncard`. -/
theorem choose_le_ncard_deletionChannel_of_runCount {N m k : ℕ} {x : Fin N → Bool}
    (hm : 3 * m ≤ runCount x) :
    m.choose k ≤ (deletionChannel k x).ncard := by
  let rs := runs (List.ofFn x)
  have hm_rs : 3 * m ≤ rs.length := hm
  have hpos : ∀ p ∈ rs, 1 ≤ p.2 := fun _ hp ↦ one_le_snd_of_mem_runs hp
  have halt : ∀ j : ℕ, (hj : j + 1 < rs.length) → rs[j + 1].1 = !(rs[j].1) :=
    getElem_fst_runs_succ (List.ofFn x)
  have hemp : assembleFrom rs m ∅ m = List.ofFn x := by
    rw [assembleFrom_empty hm_rs m le_rfl, Nat.sub_self, Nat.mul_zero, List.drop_zero]
    exact reconstructRuns_runs (List.ofFn x)
  let Dom := {S : Finset (Fin m) // S ∈ (Finset.univ : Finset (Fin m)).powersetCard k}
  have hlen_S : ∀ S : Dom, (assembleFrom rs m S.1 m).length = N - k := fun S ↦ by
    have hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
    have hl := length_assembleFrom hm_rs hpos S.1 m le_rfl
    have hf : (S.1.filter fun j : Fin m ↦ m - m ≤ j.1) = S.1 := by
      ext j; simp
    rw [hf, hcard, hemp, List.length_ofFn] at hl
    omega
  let ψ : Dom → deletionChannel k x := fun S ↦
    let l := assembleFrom rs m S.1 m
    let y : Fin (N - k) → Bool := fun i ↦ l[i.1]'(by rw [hlen_S S]; exact i.isLt)
    have hy_eq : List.ofFn y = l :=
      List.ext_getElem (by rw [List.length_ofFn, hlen_S S]) (fun i _ _ ↦ by simp [y])
    ⟨y, mem_deletionChannel_iff.mpr (by
      rw [hy_eq, ← hemp]
      exact assembleFrom_sublist S.1 m)⟩
  have hψ_inj : Function.Injective ψ := by
    intro S₁ S₂ hψ
    have hy_eq : (ψ S₁).1 = (ψ S₂).1 := congrArg Subtype.val hψ
    have hl_eq : assembleFrom rs m S₁.1 m = assembleFrom rs m S₂.1 m := by
      have h1 : List.ofFn (ψ S₁).1 = assembleFrom rs m S₁.1 m :=
        List.ext_getElem (by rw [List.length_ofFn, hlen_S S₁]) (fun i _ _ ↦ by simp [ψ])
      have h2 : List.ofFn (ψ S₂).1 = assembleFrom rs m S₂.1 m :=
        List.ext_getElem (by rw [List.length_ofFn, hlen_S S₂]) (fun i _ _ ↦ by simp [ψ])
      rw [← h1, hy_eq, h2]
    have hall := assembleFrom_eq_iff hm_rs hpos halt m le_rfl hl_eq
    ext j
    exact hall j (by omega)
  have hcard_le : Nat.card Dom ≤ Nat.card (deletionChannel k x) :=
    Nat.card_le_card_of_injective ψ hψ_inj
  rw [← Nat.card_coe_set_eq]
  refine le_trans ?_ hcard_le
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma word_eq_of_head_and_transitions {m : ℕ} {x₁ x₂ : Fin (m + 1) → Bool}
    (h0 : x₁ 0 = x₂ 0)
    (htr : (Finset.univ.filter fun i : Fin m ↦ x₁ i.castSucc ≠ x₁ i.succ) =
      (Finset.univ.filter fun i : Fin m ↦ x₂ i.castSucc ≠ x₂ i.succ)) :
    x₁ = x₂ := by
  suffices ∀ (k : ℕ) (hk : k < m + 1), x₁ ⟨k, hk⟩ = x₂ ⟨k, hk⟩ by
    ext ⟨k, hk⟩; exact this k hk
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    let i : Fin m := ⟨k, by omega⟩
    have hprev : x₁ i.castSucc = x₂ i.castSucc := ih (by omega)
    have hmem : (i ∈ Finset.univ.filter fun j : Fin m ↦ x₁ j.castSucc ≠ x₁ j.succ) ↔
        (i ∈ Finset.univ.filter fun j : Fin m ↦ x₂ j.castSucc ≠ x₂ j.succ) := by
      rw [htr]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hsucc₁ : x₁ ⟨k + 1, hk⟩ = x₁ i.succ := rfl
    have hsucc₂ : x₂ ⟨k + 1, hk⟩ = x₂ i.succ := rfl
    rw [hsucc₁, hsucc₂]
    cases hx1c : x₁ i.castSucc <;> cases hx1s : x₁ i.succ <;>
      cases hx2c : x₂ i.castSucc <;> cases hx2s : x₂ i.succ <;> simp_all

/-- Few-run word count bound: for `1 ≤ N` and any threshold `t`, at most
`2 * ∑ j ∈ Finset.range (t + 1), N.choose j` binary words of length `N` satisfy
`runCount x ≤ t + 1`. -/
theorem ncard_runCount_le_bound {N : ℕ} (hN : 1 ≤ N) (t : ℕ) :
    ({x : Fin N → Bool | runCount x ≤ t + 1}).ncard ≤
      2 * ∑ j ∈ Finset.range (t + 1), N.choose j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let Low := {x : Fin (m + 1) → Bool | runCount x ≤ t + 1}
  let Subsets := (Finset.range (t + 1)).biUnion fun j ↦
    (Finset.univ : Finset (Fin m)).powersetCard j
  let φ : Low → Bool × {T : Finset (Fin m) // T ∈ Subsets} := fun x ↦
    let T := Finset.univ.filter fun i : Fin m ↦ x.1 i.castSucc ≠ x.1 i.succ
    have hT_card : T.card ≤ t := by
      have hrc : runCount x.1 ≤ t + 1 := x.2
      rw [runCount_def, List.ofFn_succ (f := x.1), length_runs_cons,
        ← List.ofFn_succ (f := x.1), listTransitions_ofFn_succ] at hrc
      dsimp only [T]; omega
    have hT_mem : T ∈ Subsets := by
      rw [Finset.mem_biUnion]
      exact ⟨T.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩⟩
    (x.1 0, ⟨T, hT_mem⟩)
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hφ
    have h0 : x₁.1 0 = x₂.1 0 := congrArg Prod.fst hφ
    have htr : (φ x₁).2.1 = (φ x₂).2.1 := congrArg (fun p ↦ p.2.1) hφ
    ext1
    exact word_eq_of_head_and_transitions h0 htr
  have hcard_le : Nat.card Low ≤ Nat.card (Bool × {T : Finset (Fin m) // T ∈ Subsets}) :=
    Nat.card_le_card_of_injective φ hφ_inj
  rw [← Nat.card_coe_set_eq]
  refine hcard_le.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  refine Nat.mul_le_mul_left 2 ?_
  calc Subsets.card
      ≤ ∑ j ∈ Finset.range (t + 1), ((Finset.univ : Finset (Fin m)).powersetCard j).card :=
        Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (t + 1), m.choose j := by
        simp [Finset.card_powersetCard]
    _ ≤ ∑ j ∈ Finset.range (t + 1), (m + 1).choose j :=
        Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j (Nat.le_succ m)

/-- Quarter-threshold binomial tail inequality: whenever `4 * t ≤ N`,
`(∑ j ∈ Finset.range (t + 1), N.choose j) ^ 4 * 27 ^ N ≤ 256 ^ N`. -/
theorem sum_choose_quarter_pow_four_mul_le {N t : ℕ} (ht : 4 * t ≤ N) :
    (∑ j ∈ Finset.range (t + 1), N.choose j) ^ 4 * 27 ^ N ≤ 256 ^ N := by
  let S := ∑ j ∈ Finset.range (t + 1), N.choose j
  have h3S : 3 ^ (N - t) * S ≤ 4 ^ N := by
    have h1 : 3 ^ (N - t) * S = ∑ j ∈ Finset.range (t + 1), N.choose j * 3 ^ (N - t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have h2 : ∑ j ∈ Finset.range (t + 1), N.choose j * 3 ^ (N - t) ≤
        ∑ j ∈ Finset.range (t + 1), N.choose j * 3 ^ (N - j) := by
      refine Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_left _ ?_
      have hj_le : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hsub : Finset.range (t + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by omega)
    have h3 : ∑ j ∈ Finset.range (t + 1), N.choose j * 3 ^ (N - j) ≤
        ∑ j ∈ Finset.range (N + 1), N.choose j * 3 ^ (N - j) :=
      Finset.sum_le_sum_of_subset hsub
    have hbinom : ∑ j ∈ Finset.range (N + 1), N.choose j * 3 ^ (N - j) = 4 ^ N := by
      have hb := add_pow 1 3 N
      rw [show 1 + 3 = 4 by rfl] at hb
      rw [hb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    exact (h1.trans_le (h2.trans h3)).trans_eq hbinom
  have hpow4 : (3 ^ (N - t) * S) ^ 4 ≤ (4 ^ N) ^ 4 := Nat.pow_le_pow_left h3S 4
  have hmul : 3 ^ (4 * t) * (3 ^ (N - t) * S) ^ 4 ≤ 3 ^ N * (4 ^ N) ^ 4 := by
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ht) hpow4
  have hlhs : 3 ^ (4 * t) * (3 ^ (N - t) * S) ^ 4 = 3 ^ N * (S ^ 4 * 27 ^ N) := by
    have hexp : 4 * t + 4 * (N - t) = N + 3 * N := by omega
    calc 3 ^ (4 * t) * (3 ^ (N - t) * S) ^ 4
        = (3 ^ (4 * t) * 3 ^ (4 * (N - t))) * S ^ 4 := by
          rw [mul_pow, ← pow_mul]; ring
      _ = 3 ^ (4 * t + 4 * (N - t)) * S ^ 4 := by rw [← pow_add]
      _ = 3 ^ (N + 3 * N) * S ^ 4 := by rw [hexp]
      _ = 3 ^ N * (S ^ 4 * 27 ^ N) := by
          rw [pow_add, pow_mul, show 3 ^ 3 = 27 by norm_num]; ring
  have hrhs : (4 ^ N) ^ 4 = 256 ^ N := by
    rw [← pow_mul, mul_comm N 4, pow_mul, show 4 ^ 4 = 256 by norm_num]
  rw [hlhs, hrhs] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero (by positivity))

private lemma poly_le_exp_ratio (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, (N : ℝ) ^ p ≤ B * (27 / 16 : ℝ) ^ N := by
  let B : ℝ := max ((2 * p + 1 : ℝ) ^ p)
    ((2 : ℝ) ^ p * (p.factorial : ℝ) * (16 / 11 : ℝ) ^ p)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨B, hB_pos, fun N ↦ ?_⟩
  by_cases hN : N < 2 * p
  · have h1 : (N : ℝ) ^ p ≤ (2 * p + 1 : ℝ) ^ p := by
      refine pow_le_pow_left₀ (Nat.cast_nonneg N) ?_ p
      have : (N : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast le_of_lt hN
      linarith
    have h2 : (2 * p + 1 : ℝ) ^ p ≤ B := le_max_left _ _
    have h3 : (1 : ℝ) ≤ (27 / 16 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    calc (N : ℝ) ^ p ≤ B * 1 := by linarith
      _ ≤ B * (27 / 16 : ℝ) ^ N := mul_le_mul_of_nonneg_left h3 hB_pos.le
  · have hNp : p ≤ N := by omega
    have hhalf : N ≤ 2 * (N + 1 - p) := by omega
    have hchoose_lb : (N : ℝ) ^ p ≤
        (2 : ℝ) ^ p * (p.factorial : ℝ) * (N.choose p : ℝ) := by
      have hnat : N ^ p ≤ 2 ^ p * (p.factorial * N.choose p) := by
        calc N ^ p ≤ (2 * (N + 1 - p)) ^ p := Nat.pow_le_pow_left hhalf p
          _ = 2 ^ p * (N + 1 - p) ^ p := Nat.mul_pow 2 (N + 1 - p) p
          _ ≤ 2 ^ p * N.descFactorial p :=
              Nat.mul_le_mul_left _ (N.pow_sub_le_descFactorial p)
          _ = 2 ^ p * (p.factorial * N.choose p) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
      rw [← mul_assoc] at hnat
      exact_mod_cast hnat
    have hbinom_term : (11 / 16 : ℝ) ^ p * (N.choose p : ℝ) ≤ (27 / 16 : ℝ) ^ N := by
      have heq : (27 / 16 : ℝ) = (11 / 16 : ℝ) + 1 := by norm_num
      rw [heq, add_pow]
      have hp_mem : p ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hterm : (11 / 16 : ℝ) ^ p * (1 : ℝ) ^ (N - p) * (N.choose p : ℝ) ≤
          ∑ m ∈ Finset.range (N + 1),
            (11 / 16 : ℝ) ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ) :=
        Finset.single_le_sum
          (f := fun m ↦ (11 / 16 : ℝ) ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ))
          (fun m _ ↦ by positivity) hp_mem
      simpa using hterm
    have hB_ge : (2 : ℝ) ^ p * (p.factorial : ℝ) * (16 / 11 : ℝ) ^ p ≤ B := le_max_right _ _
    calc (N : ℝ) ^ p
        ≤ (2 : ℝ) ^ p * (p.factorial : ℝ) * (N.choose p : ℝ) := hchoose_lb
      _ = ((2 : ℝ) ^ p * (p.factorial : ℝ) * (16 / 11 : ℝ) ^ p) *
            ((11 / 16 : ℝ) ^ p * (N.choose p : ℝ)) := by
          rw [mul_assoc ((2 : ℝ) ^ p * _), ← mul_assoc ((16 / 11 : ℝ) ^ p),
            ← mul_pow (16 / 11 : ℝ) (11 / 16 : ℝ) p]
          norm_num
      _ ≤ B * (27 / 16 : ℝ) ^ N :=
          mul_le_mul hB_ge hbinom_term (by positivity) hB_pos.le

private lemma ncard_rich_codewords_bound {N k : ℕ} {C : Set (Fin N → Bool)}
    (hC : IsDeletionCode k C) (hN_ge : 24 * k ≤ N) :
    ({x ∈ C | 3 * (N / 12) ≤ runCount x}.ncard : ℝ) * (N : ℝ) ^ k ≤
      ((48 : ℝ) ^ k * (k.factorial : ℝ)) * (2 : ℝ) ^ N := by
  classical
  let m := N / 12
  let C_rich := {x ∈ C | 3 * m ≤ runCount x}
  let F_rich := Finset.univ.filter fun x : Fin N → Bool ↦ x ∈ C_rich
  have hFr_card : F_rich.card = C_rich.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [F_rich]
  let Sh : (Fin N → Bool) → Finset (Fin (N - k) → Bool) := fun x ↦
    Finset.univ.filter fun y ↦ y ∈ deletionChannel k x
  have hSh_card : ∀ x ∈ F_rich, m.choose k ≤ (Sh x).card := fun x hx ↦ by
    rw [← Set.ncard_coe_finset]
    have hset : (Sh x : Set (Fin (N - k) → Bool)) = deletionChannel k x := by ext y; simp [Sh]
    rw [hset]
    exact choose_le_ncard_deletionChannel_of_runCount (Finset.mem_filter.mp hx).2.2
  have hSh_disj : (F_rich : Set (Fin N → Bool)).PairwiseDisjoint Sh := by
    intro x₁ hx₁ x₂ hx₂ hne
    have hd := (isDeletionCode_def k C).mp hC x₁ (Finset.mem_filter.mp hx₁).2.1
      x₂ (Finset.mem_filter.mp hx₂).2.1 hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun _ hy₁ hy₂ ↦ Set.disjoint_left.mp hd
      (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
  have hrich_nat : C_rich.ncard * m.choose k ≤ 2 ^ N := by
    calc C_rich.ncard * m.choose k
        = ∑ _x ∈ F_rich, m.choose k := by rw [Finset.sum_const, smul_eq_mul, hFr_card]
      _ ≤ ∑ x ∈ F_rich, (Sh x).card := Finset.sum_le_sum hSh_card
      _ = (F_rich.biUnion Sh).card := (Finset.card_biUnion hSh_disj).symm
      _ ≤ (Finset.univ : Finset (Fin (N - k) → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ (N - k) := by simp
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (Nat.sub_le N k)
  have h48 : N ≤ 48 * (m + 1 - k) := by dsimp [m]; omega
  have hNk_choose : N ^ k ≤ 48 ^ k * (k.factorial * m.choose k) := by
    calc N ^ k ≤ (48 * (m + 1 - k)) ^ k := Nat.pow_le_pow_left h48 k
      _ = 48 ^ k * (m + 1 - k) ^ k := Nat.mul_pow 48 (m + 1 - k) k
      _ ≤ 48 ^ k * m.descFactorial k := Nat.mul_le_mul_left _ (m.pow_sub_le_descFactorial k)
      _ = 48 ^ k * (k.factorial * m.choose k) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hmul_nat : C_rich.ncard * N ^ k ≤ 48 ^ k * k.factorial * 2 ^ N := by
    calc C_rich.ncard * N ^ k
        ≤ C_rich.ncard * (48 ^ k * (k.factorial * m.choose k)) :=
          Nat.mul_le_mul_left _ hNk_choose
      _ = 48 ^ k * k.factorial * (C_rich.ncard * m.choose k) := by ring
      _ ≤ 48 ^ k * k.factorial * 2 ^ N := Nat.mul_le_mul_left _ hrich_nat
  exact_mod_cast hmul_nat

private lemma ncard_poor_codewords_bound {N k : ℕ} {B : ℝ} (hB_pos : 0 < B)
    (hBN : (N : ℝ) ^ (4 * k) ≤ B * (27 / 16 : ℝ) ^ N)
    (C : Set (Fin N → Bool)) (hN_ge : 24 * k ≤ N) (hk : 1 ≤ k) :
    ({x ∈ C | runCount x < 3 * (N / 12)}.ncard : ℝ) * (N : ℝ) ^ k ≤
      2 * (B + 1) * (2 : ℝ) ^ N := by
  let t := 3 * (N / 12) - 2
  have ht4 : 4 * t ≤ N := by dsimp [t]; omega
  have hN1 : 1 ≤ N := by omega
  let C_poor := {x ∈ C | runCount x < 3 * (N / 12)}
  have hsub_poor : C_poor ⊆ {x : Fin N → Bool | runCount x ≤ t + 1} := by
    intro x hx; have := hx.2; change runCount x ≤ t + 1; dsimp [t]; omega
  let S := ∑ j ∈ Finset.range (t + 1), N.choose j
  have hpoor_S : C_poor.ncard ≤ 2 * S :=
    (Set.ncard_le_ncard hsub_poor (Set.toFinite _)).trans (ncard_runCount_le_bound hN1 t)
  have htail_r : (S : ℝ) ^ 4 * (27 : ℝ) ^ N ≤ (256 : ℝ) ^ N := by
    exact_mod_cast sum_choose_quarter_pow_four_mul_le ht4
  have h27_pos : (0 : ℝ) < (27 : ℝ) ^ N := by positivity
  have hratio : (256 : ℝ) ^ N / (27 : ℝ) ^ N * (27 / 16 : ℝ) ^ N = ((2 : ℝ) ^ N) ^ 4 := by
    rw [div_pow, div_mul_div_cancel₀ (ne_of_gt h27_pos), ← div_pow,
      show (256 / 16 : ℝ) = 16 by norm_num, ← pow_mul, mul_comm N 4, pow_mul]
    norm_num
  have hSN_pow4 : ((S : ℝ) * (N : ℝ) ^ k) ^ 4 ≤ ((B + 1) * (2 : ℝ) ^ N) ^ 4 := by
    calc ((S : ℝ) * (N : ℝ) ^ k) ^ 4
        = (S : ℝ) ^ 4 * (N : ℝ) ^ (4 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 4]
      _ ≤ ((256 : ℝ) ^ N / (27 : ℝ) ^ N) * (B * (27 / 16 : ℝ) ^ N) :=
          mul_le_mul ((le_div_iff₀ h27_pos).mpr htail_r) hBN (by positivity) (by positivity)
      _ = B * ((256 : ℝ) ^ N / (27 : ℝ) ^ N * (27 / 16 : ℝ) ^ N) := by ring
      _ = B * ((2 : ℝ) ^ N) ^ 4 := by rw [hratio]
      _ ≤ (B + 1) ^ 4 * ((2 : ℝ) ^ N) ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsq : B + 1 ≤ (B + 1) ^ 2 := by nlinarith [hB_pos]
          have hpow4 : (B + 1) ^ 4 = ((B + 1) ^ 2) ^ 2 := by ring
          rw [hpow4]
          nlinarith [hB_pos, hsq]
      _ = ((B + 1) * (2 : ℝ) ^ N) ^ 4 := (mul_pow _ _ 4).symm
  have hSN : (S : ℝ) * (N : ℝ) ^ k ≤ (B + 1) * (2 : ℝ) ^ N := by
    by_contra! hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by omega : 4 ≠ 0)
    linarith
  have hpoor_r : (C_poor.ncard : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast hpoor_S
  calc (C_poor.ncard : ℝ) * (N : ℝ) ^ k
      ≤ (2 * (S : ℝ)) * (N : ℝ) ^ k := mul_le_mul_of_nonneg_right hpoor_r (by positivity)
    _ = 2 * ((S : ℝ) * (N : ℝ) ^ k) := by ring
    _ ≤ 2 * (B + 1) * (2 : ℝ) ^ N := by linarith

/-- Levenshtein's upper bound: for every deletion budget `k ≥ 1`, there exists `A > 0` depending
only on `k` such that `PaperLib.DeletionCode.maxDeletionCodeCard N k ≤ A * 2 ^ N / N ^ k` for
all `N ≥ 1`. -/
theorem exists_levenshtein_upper_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N →
      (maxDeletionCodeCard N k : ℝ) ≤ A * (2 : ℝ) ^ N / (N : ℝ) ^ k := by
  obtain ⟨B, hB_pos, hB⟩ := poly_le_exp_ratio (4 * k)
  let A_small : ℝ := (24 * k : ℝ) ^ k
  let A_rich : ℝ := (48 : ℝ) ^ k * (k.factorial : ℝ)
  let A_poor : ℝ := 2 * (B + 1)
  let A : ℝ := A_small + A_rich + A_poor
  have hA_pos : 0 < A := by dsimp [A, A_small, A_rich, A_poor]; positivity
  refine ⟨A, hA_pos, fun N _ ↦ ?_⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ k)]
  have hne : {M : ℕ | ∃ C : Set (Fin N → Bool), IsDeletionCode k C ∧ C.ncard = M}.Nonempty :=
    ⟨0, ∅, (isDeletionCode_def k ∅).mpr fun _ h ↦ h.elim, Set.ncard_empty _⟩
  have hbdd : BddAbove {M : ℕ | ∃ C : Set (Fin N → Bool), IsDeletionCode k C ∧ C.ncard = M} :=
    ⟨2 ^ N, fun _ ⟨C, _, hM⟩ ↦ hM ▸
      (Set.ncard_le_ncard (Set.subset_univ C)).trans_eq (by simp [Set.ncard_univ])⟩
  obtain ⟨C, hC, hcard⟩ := Nat.sSup_mem hne hbdd
  rw [maxDeletionCodeCard_def, ← hcard]
  by_cases hN_small : N < 24 * k
  · have hC_le : (C.ncard : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ C)).trans_eq (by simp [Set.ncard_univ])
    have hNk : (N : ℝ) ^ k ≤ A_small :=
      pow_le_pow_left₀ (Nat.cast_nonneg N) (by exact_mod_cast le_of_lt hN_small) k
    have : 0 ≤ A_rich + A_poor := by dsimp [A_rich, A_poor]; positivity
    nlinarith [mul_le_mul hC_le hNk (by positivity) (by positivity),
      pow_pos (show (0 : ℝ) < 2 by norm_num) N]
  · have hN_ge : 24 * k ≤ N := not_lt.mp hN_small
    let C_rich := {x ∈ C | 3 * (N / 12) ≤ runCount x}
    let C_poor := {x ∈ C | runCount x < 3 * (N / 12)}
    have hsplit : C ⊆ C_rich ∪ C_poor := fun x hx ↦
      if h : 3 * (N / 12) ≤ runCount x then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, not_le.mp h⟩
    have hcs_r : (C.ncard : ℝ) ≤ (C_rich.ncard : ℝ) + (C_poor.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hsplit (Set.toFinite _)).trans
        (Set.ncard_union_le C_rich C_poor)
    have hr := ncard_rich_codewords_bound hC hN_ge
    have hp := ncard_poor_codewords_bound hB_pos (hB N) C hN_ge hk
    have : 0 ≤ A_small := by dsimp [A_small]; positivity
    nlinarith [mul_le_mul_of_nonneg_right hcs_r (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ k),
      pow_pos (show (0 : ℝ) < 2 by norm_num) N]

/-- Two-sided asymptotic bounds on `PaperLib.DeletionCode.maxDeletionCodeCard N k` (`del(N, k)`):
for every `k ≥ 1`, there exist constants `a > 0` and `A > 0` depending only on `k` such that for
all `N ≥ 1`,
`a * 2 ^ N / N ^ (2 * k) ≤ maxDeletionCodeCard N k ≤ A * 2 ^ N / N ^ k`. -/
theorem exists_maxDeletionCodeCard_bounds (k : ℕ) (hk : 1 ≤ k) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ N : ℕ, 1 ≤ N →
      a * (2 : ℝ) ^ N / (N : ℝ) ^ (2 * k) ≤ (maxDeletionCodeCard N k : ℝ) ∧
        (maxDeletionCodeCard N k : ℝ) ≤ A * (2 : ℝ) ^ N / (N : ℝ) ^ k := by
  obtain ⟨A, hA_pos, hA⟩ := exists_levenshtein_upper_bound k hk
  refine ⟨1 / 3, A, by norm_num, hA_pos, fun N hN ↦ ⟨?_, hA N hN⟩⟩
  have hlb := levenshtein_lower_bound hN hk
  have hlb_r : (2 : ℝ) ^ N ≤
      (2 * (N : ℝ) ^ (2 * k) + 1) * (maxDeletionCodeCard N k : ℝ) := by
    exact_mod_cast hlb
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * k) := by
    exact_mod_cast Nat.one_le_pow (2 * k) N hN
  have h3 : (2 : ℝ) ^ N ≤ 3 * (N : ℝ) ^ (2 * k) * (maxDeletionCodeCard N k : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (maxDeletionCodeCard N k : ℝ) := Nat.cast_nonneg _
    nlinarith [hnonneg]
  have hpos : (0 : ℝ) < (N : ℝ) ^ (2 * k) := by positivity
  rw [div_le_iff₀ hpos]
  linarith

end LevenshteinUpperBound

end PaperLib.DeletionCode
