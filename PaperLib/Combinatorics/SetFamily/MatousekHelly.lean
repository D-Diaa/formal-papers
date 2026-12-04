module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Shatter

import PaperLib.Combinatorics.Digraph.MajorityTournament.EpsilonNet
import Mathlib.Topology.Sion

/-!
# Matoušek's Fractional Helly and $(k, k)$-Piercing Theorems

This module proves Matoušek's Fractional Helly Theorem and Matoušek's $(k, k)$-piercing
theorem unconditionally under standard Lean axioms for finite set families of bounded primal
and dual Vapnik–Chervonenkis dimension:

1. **Matoušek's Fractional Helly Theorem**
   (`PaperLib.Finset.fractionalHelly_of_dualShatter_bound`):
   for `k ≥ 1`, `N ≥ 1`, and an indexed family `S : Fin N → Finset V` over a finite ground type `V`
   whose dual shatter function is bounded by `∑ j ∈ range k, R.card.choose j` on every
   `R : Finset (Fin N)` and whose $k$-tuples all have nonempty intersection, there exists a point
   `x : V` belonging to at least `(1 / (8 * k)) * N` sets of the family.
2. **Matoušek's $(k, k)$-Piercing Theorem**
   (`PaperLib.Finset.exists_hittingSet_of_forall_kInter`):
   combining Fractional Helly via multiset rational approximation with Sion's minimax theorem
   (`Sion.exists_isSaddlePointOn`) and the Haussler–Welzl $\varepsilon$-net theorem
   (`PaperLib.Finset.exists_isEpsilonNet_card_le`), any nonempty finite family
   `ℱ : Finset (Finset V)` with `ℱ.vcDim ≤ d`, dual shatter bound
   `∑ j ∈ range k, T.card.choose j` on subfamilies `T ⊆ ℱ`, and intersecting $k$-tuples admits a
   hitting set `H : Finset V` of cardinality at most `PaperLib.Finset.matousekPiercingBound d k`.

## Main definitions

- `PaperLib.Finset.matousekPiercingBound`, `PaperLib.Finset.matousekPiercingBound_def`,
  `PaperLib.Finset.matousekPiercingBound_pos`: explicit piercing-number upper bound in terms of the
  primal VC-dimension bound `d` and the Helly parameter `k`.

## Main results

- `PaperLib.Finset.fractionalHelly_of_dualShatter_bound`: Matoušek's Fractional Helly Theorem
  under a polynomial dual shatter bound.
- `PaperLib.Finset.exists_hittingSet_of_forall_kInter`: Matoušek's $(k, k)$-piercing theorem for
  finite set families of bounded primal VC-dimension and polynomial dual shatter function.

## References

- J. Matoušek, *Bounded VC-dimension implies a fractional Helly theorem*, Discrete Comput. Geom.
  31 (2004), 251–255, https://doi.org/10.1007/s00454-003-2859-z.
-/

open Finset

namespace PaperLib.Finset

public section

/-- Explicit upper bound `16384 * max d 1 * (max k 1) ^ 2` on the piercing number of a finite set
family with primal VC-dimension at most `d`, dual shatter function bounded by
`∑ j ∈ range k, T.card.choose j`, and intersecting $k$-tuples. -/
def matousekPiercingBound (d k : ℕ) : ℕ :=
  16384 * max d 1 * (max k 1) ^ 2

/-- Definitional expansion of `PaperLib.Finset.matousekPiercingBound`. -/
theorem matousekPiercingBound_def (d k : ℕ) :
    matousekPiercingBound d k = 16384 * max d 1 * (max k 1) ^ 2 := by
  rfl

/-- `PaperLib.Finset.matousekPiercingBound d k` is strictly positive for all `d` and `k`. -/
theorem matousekPiercingBound_pos (d k : ℕ) : 0 < matousekPiercingBound d k := by
  rw [matousekPiercingBound_def]
  have hd : 0 < max d 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hk : 0 < max k 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)
  positivity

private lemma two_mul_sum_choose_lt_choose_aux {k n : ℕ} (hn : n ≤ k) :
    2 * ∑ j ∈ range n, (4 * k).choose j < (4 * k).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (Nat.le_of_succ_le hn)
    have hstep : 3 * (4 * k).choose n ≤ (4 * k).choose (n + 1) := by
      have hmul : (4 * k).choose (n + 1) * (n + 1) = (4 * k).choose n * (4 * k - n) :=
        Nat.choose_succ_right_eq (4 * k) n
      have hle : 3 * (n + 1) ≤ 4 * k - n := by omega
      have h1 : 3 * (4 * k).choose n * (n + 1) ≤ (4 * k).choose (n + 1) * (n + 1) := by
        calc
          3 * (4 * k).choose n * (n + 1) = (4 * k).choose n * (3 * (n + 1)) := by ring
          _ ≤ (4 * k).choose n * (4 * k - n) := Nat.mul_le_mul_left _ hle
          _ = (4 * k).choose (n + 1) * (n + 1) := hmul.symm
      exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos n)
    rw [sum_range_succ]
    omega

private lemma card_powersetCard_superset {α : Type*} [DecidableEq α] [Fintype α]
    (A : Finset α) {m : ℕ} (hAm : A.card ≤ m) :
    ((powersetCard m (univ : Finset α)).filter (fun R ↦ A ⊆ R)).card =
      (Fintype.card α - A.card).choose (m - A.card) := by
  have hbij :
      (powersetCard (m - A.card) ((univ : Finset α) \ A)).card =
        ((powersetCard m (univ : Finset α)).filter (fun R ↦ A ⊆ R)).card := by
    refine card_bij (fun T _ ↦ A ∪ T) ?_ ?_ ?_
    · intro T hT
      rw [mem_powersetCard] at hT
      have hdisj : Disjoint A T := disjoint_sdiff.mono_right hT.1
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hdisj, hT.2]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [mem_powersetCard] at hT₁ hT₂
      have hd₁ : Disjoint A T₁ := disjoint_sdiff.mono_right hT₁.1
      have hd₂ : Disjoint A T₂ := disjoint_sdiff.mono_right hT₂.1
      have := congrArg (fun R ↦ R \ A) heq
      simpa [union_sdiff_cancel_left hd₁, union_sdiff_cancel_left hd₂] using this
    · intro R hR
      rw [mem_filter, mem_powersetCard] at hR
      refine ⟨R \ A, ?_, union_sdiff_of_subset hR.2⟩
      rw [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩
      rw [card_sdiff_of_subset hR.2, hR.1.2]
  rw [← hbij, card_powersetCard, card_sdiff_of_subset (subset_univ A), card_univ]

private lemma fractionalHelly_nat_of_dualShatter_bound {V : Type*} [DecidableEq V] [Fintype V]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (S : Fin N → Finset V)
    (hdual : ∀ R : Finset (Fin N),
      (univ.image (fun x : V ↦ R.filter (fun i ↦ x ∈ S i))).card ≤
        ∑ j ∈ range k, R.card.choose j)
    (hinter : ∀ g : Fin k → Fin N, ∃ x : V, ∀ i, x ∈ S (g i)) :
    ∃ x : V, N ≤ 8 * k * (univ.filter fun i ↦ x ∈ S i).card := by
  by_cases hsmall : N < 8 * k
  · obtain ⟨x, hx⟩ := hinter (fun _ ↦ ⟨0, hN⟩)
    have hmem : (⟨0, hN⟩ : Fin N) ∈ univ.filter (fun i ↦ x ∈ S i) := by
      simpa using hx ⟨0, hk⟩
    have hpos : 1 ≤ (univ.filter fun i ↦ x ∈ S i).card := card_pos.mpr ⟨_, hmem⟩
    exact ⟨x, by nlinarith⟩
  · push Not at hsmall
    by_contra hcontra
    push Not at hcontra
    set m : ℕ := 4 * k
    have hdeg : ∀ x : V, 2 * (m - k) * (univ.filter fun i ↦ x ∈ S i).card ≤ N - k := by
      intro x
      have hx := hcontra x
      have hmk : m - k = 3 * k := by omega
      rw [hmk]
      have h4 : 4 * (2 * (3 * k) * (univ.filter fun i ↦ x ∈ S i).card + k) < 4 * N := by
        nlinarith
      omega
    have hex_pt : ∀ K : Finset (Fin N), K.card = k → ∃ x : V, ∀ i ∈ K, x ∈ S i := by
      intro K hK
      let e := K.orderEmbOfFin hK
      obtain ⟨x, hx⟩ := hinter (fun j ↦ e j)
      refine ⟨x, fun i hi ↦ ?_⟩
      have hrange : i ∈ Set.range e := by
        rw [range_orderEmbOfFin]
        exact hi
      obtain ⟨j, rfl⟩ := hrange
      exact hx j
    classical
    let v : Finset (Fin N) → V := fun K ↦
      if hK : K.card = k then Classical.choose (hex_pt K hK) else
        Classical.choose (hinter (fun _ ↦ ⟨0, hN⟩))
    have hv : ∀ K : Finset (Fin N), K.card = k → ∀ i ∈ K, v K ∈ S i := by
      intro K hK
      have hv_eq : v K = Classical.choose (hex_pt K hK) := by
        simp only [v, hK, ↓reduceDIte]
      rw [hv_eq]
      exact Classical.choose_spec (hex_pt K hK)
    let P := (powersetCard m (univ : Finset (Fin N))) ×ˢ
      (powersetCard k (univ : Finset (Fin N)))
    let goodPairs := P.filter fun p ↦ p.2 ⊆ p.1 ∧ p.1.filter (fun i ↦ v p.2 ∈ S i) = p.2
    have hupper : 2 * goodPairs.card ≤ N.choose m * (2 * ∑ j ∈ range k, m.choose j) := by
      have hcard : goodPairs.card =
          ∑ R ∈ powersetCard m (univ : Finset (Fin N)),
            ((powersetCard k (univ : Finset (Fin N))).filter
              fun K ↦ K ⊆ R ∧ R.filter (fun i ↦ v K ∈ S i) = K).card := by
        simp only [goodPairs, P, card_filter, sum_product]
      have hfiber : ∀ R ∈ powersetCard m (univ : Finset (Fin N)),
          ((powersetCard k (univ : Finset (Fin N))).filter
            fun K ↦ K ⊆ R ∧ R.filter (fun i ↦ v K ∈ S i) = K).card ≤
              ∑ j ∈ range k, m.choose j := by
        intro R hR
        have hRcard : R.card = m := (mem_powersetCard.mp hR).2
        have hsub : ((powersetCard k (univ : Finset (Fin N))).filter
            fun K ↦ K ⊆ R ∧ R.filter (fun i ↦ v K ∈ S i) = K) ⊆
              univ.image (fun x : V ↦ R.filter (fun i ↦ x ∈ S i)) := by
          intro K hK
          rw [mem_filter] at hK
          exact mem_image.mpr ⟨v K, mem_univ _, hK.2.2⟩
        calc
          _ ≤ (univ.image (fun x : V ↦ R.filter (fun i ↦ x ∈ S i))).card := card_le_card hsub
          _ ≤ ∑ j ∈ range k, R.card.choose j := hdual R
          _ = ∑ j ∈ range k, m.choose j := by rw [hRcard]
      have hsum : goodPairs.card ≤
          (powersetCard m (univ : Finset (Fin N))).card * ∑ j ∈ range k, m.choose j := by
        rw [hcard]
        calc
          _ ≤ ∑ _R ∈ powersetCard m (univ : Finset (Fin N)), ∑ j ∈ range k, m.choose j :=
            sum_le_sum hfiber
          _ = _ := by rw [sum_const, smul_eq_mul]
      rw [card_powersetCard, card_univ, Fintype.card_fin] at hsum
      calc
        2 * goodPairs.card ≤ 2 * (N.choose m * ∑ j ∈ range k, m.choose j) :=
          Nat.mul_le_mul_left 2 hsum
        _ = N.choose m * (2 * ∑ j ∈ range k, m.choose j) := by ring
    have hlower : N.choose k * (N - k).choose (m - k) ≤ 2 * goodPairs.card := by
      have hcard : goodPairs.card =
          ∑ K ∈ powersetCard k (univ : Finset (Fin N)),
            ((powersetCard m (univ : Finset (Fin N))).filter
              fun R ↦ K ⊆ R ∧ R.filter (fun i ↦ v K ∈ S i) = K).card := by
        simp only [goodPairs, P, card_filter, sum_product_right]
      have hfiber : ∀ K ∈ powersetCard k (univ : Finset (Fin N)),
          (N - k).choose (m - k) ≤
            2 * ((powersetCard m (univ : Finset (Fin N))).filter
              fun R ↦ K ⊆ R ∧ R.filter (fun i ↦ v K ∈ S i) = K).card := by
        intro K hK
        have hKcard : K.card = k := (mem_powersetCard.mp hK).2
        let allR := (powersetCard m (univ : Finset (Fin N))).filter (fun R ↦ K ⊆ R)
        let goodR := (powersetCard m (univ : Finset (Fin N))).filter
          (fun R ↦ K ⊆ R ∧ R.filter (fun i ↦ v K ∈ S i) = K)
        let badJ := ((univ : Finset (Fin N)) \ K).filter (fun j ↦ v K ∈ S j)
        let badR := badJ.biUnion fun j ↦
          (powersetCard m (univ : Finset (Fin N))).filter (fun R ↦ insert j K ⊆ R)
        have hall_card : allR.card = (N - k).choose (m - k) := by
          simpa [allR, hKcard] using card_powersetCard_superset K (m := m) (by omega)
        have hall_sub : allR ⊆ goodR ∪ badR := by
          intro R hR
          rw [mem_union]
          by_cases hgood : R.filter (fun i ↦ v K ∈ S i) = K
          · left
            exact mem_filter.mpr ⟨(mem_filter.mp hR).1, (mem_filter.mp hR).2, hgood⟩
          · right
            have hKR : K ⊆ R := (mem_filter.mp hR).2
            have hKsub : K ⊆ R.filter (fun i ↦ v K ∈ S i) := fun i hi ↦
              mem_filter.mpr ⟨hKR hi, hv K hKcard i hi⟩
            have hne : (R.filter (fun i ↦ v K ∈ S i) \ K).Nonempty := by
              rw [sdiff_nonempty]
              intro hsub
              exact hgood (Subset.antisymm hsub hKsub)
            obtain ⟨j, hj⟩ := hne
            rw [mem_sdiff, mem_filter] at hj
            rw [mem_biUnion]
            refine ⟨j, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hj.2⟩, hj.1.2⟩, ?_⟩
            exact mem_filter.mpr ⟨(mem_filter.mp hR).1, insert_subset hj.1.1 hKR⟩
        have hall_le : allR.card ≤ goodR.card + badR.card :=
          (card_le_card hall_sub).trans (card_union_le _ _)
        have hbad_le : badR.card ≤
            (univ.filter fun i ↦ v K ∈ S i).card * (N - k - 1).choose (m - k - 1) := by
          have hbadJ_le : badJ.card ≤ (univ.filter fun i ↦ v K ∈ S i).card := by
            refine card_le_card fun j hj ↦ ?_
            rw [mem_filter] at hj ⊢
            exact ⟨mem_univ _, hj.2⟩
          calc
            badR.card ≤ ∑ j ∈ badJ,
                ((powersetCard m (univ : Finset (Fin N))).filter
                  (fun R ↦ insert j K ⊆ R)).card := card_biUnion_le
            _ = ∑ _j ∈ badJ, (N - k - 1).choose (m - k - 1) := by
              refine sum_congr rfl fun j hj ↦ ?_
              have hjnot : j ∉ K := (mem_sdiff.mp (mem_filter.mp hj).1).2
              have hcard_ins : (insert j K).card = k + 1 := by
                rw [card_insert_of_notMem hjnot, hKcard]
              have hsup := card_powersetCard_superset (insert j K) (m := m) (by omega)
              simpa [hcard_ins, Nat.sub_sub] using hsup
            _ = badJ.card * (N - k - 1).choose (m - k - 1) := by rw [sum_const, smul_eq_mul]
            _ ≤ (univ.filter fun i ↦ v K ∈ S i).card * (N - k - 1).choose (m - k - 1) :=
              Nat.mul_le_mul_right _ hbadJ_le
        have h2bad : 2 * badR.card ≤ allR.card := by
          have hchoose_eq : (N - k) * (N - k - 1).choose (m - k - 1) =
              (N - k).choose (m - k) * (m - k) := by
            have h1 := Nat.choose_mul (n := N - k) (k := m - k) (s := 1) (by omega)
            simpa only [Nat.choose_one_right] using h1.symm
          have hmul : (m - k) * (2 * badR.card) ≤ (m - k) * allR.card := by
            calc
              (m - k) * (2 * badR.card)
                  ≤ (m - k) * (2 * ((univ.filter fun i ↦ v K ∈ S i).card *
                      (N - k - 1).choose (m - k - 1))) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hbad_le)
              _ = (2 * (m - k) * (univ.filter fun i ↦ v K ∈ S i).card) *
                    (N - k - 1).choose (m - k - 1) := by ring
              _ ≤ (N - k) * (N - k - 1).choose (m - k - 1) :=
                Nat.mul_le_mul_right _ (hdeg (v K))
              _ = (N - k).choose (m - k) * (m - k) := hchoose_eq
              _ = (m - k) * allR.card := by rw [hall_card, mul_comm]
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        change (N - k).choose (m - k) ≤ 2 * goodR.card
        rw [← hall_card]
        omega
      rw [hcard, mul_sum]
      calc
        N.choose k * (N - k).choose (m - k)
            = ∑ _K ∈ powersetCard k (univ : Finset (Fin N)), (N - k).choose (m - k) := by
              rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
        _ ≤ _ := sum_le_sum hfiber
    have hbinom_eq : N.choose m * m.choose k = N.choose k * (N - k).choose (m - k) :=
      Nat.choose_mul (by omega)
    have hlt : N.choose m * (2 * ∑ j ∈ range k, m.choose j) < N.choose m * m.choose k :=
      Nat.mul_lt_mul_of_pos_left (two_mul_sum_choose_lt_choose_aux le_rfl)
        (Nat.choose_pos (by omega))
    omega

/-- **Matoušek's Fractional Helly Theorem** for intersecting $k$-tuples: if an $N$-element
indexed family `S : Fin N → Finset V` over a finite ground type `V` (with `N ≥ 1` and `k ≥ 1`)
has dual shatter function bounded by `∑ j ∈ range k, R.card.choose j` on every subset
`R : Finset (Fin N)` and every $k$-tuple of sets in `S` has a common point, then some point
`x : V` lies in at least `(1 / (8 * k)) * N` sets of the family. -/
theorem fractionalHelly_of_dualShatter_bound {V : Type*} [DecidableEq V] [Fintype V]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (S : Fin N → Finset V)
    (hdual : ∀ R : Finset (Fin N),
      (Finset.univ.image (fun x : V ↦ R.filter (fun i ↦ x ∈ S i))).card ≤
        ∑ j ∈ Finset.range k, R.card.choose j)
    (hinter : ∀ g : Fin k → Fin N, ∃ x : V, ∀ i, x ∈ S (g i)) :
    ∃ x : V, (1 / (8 * (k : ℝ))) * (N : ℝ) ≤
      ((Finset.univ.filter fun i ↦ x ∈ S i).card : ℝ) := by
  obtain ⟨x, hx⟩ := fractionalHelly_nat_of_dualShatter_bound hN hk S hdual hinter
  refine ⟨x, ?_⟩
  have hk_pos : (0 : ℝ) < 8 * (k : ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ hk_pos]
  exact_mod_cast hx

private def probSimplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private lemma single_mem_probSimplexSet {α : Type*} [DecidableEq α] [Fintype α] (a : α) :
    Pi.single a (1 : ℝ) ∈ probSimplexSet α := by
  refine ⟨fun i ↦ ?_, by simp⟩
  by_cases hi : i = a
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

private lemma convex_probSimplexSet (α : Type*) [Fintype α] :
    Convex ℝ (probSimplexSet α) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hw₁.2, hw₂.2, mul_one, hab]

private lemma isCompact_probSimplexSet (α : Type*) [Fintype α] :
    IsCompact (probSimplexSet α) := by
  have hclosed : IsClosed (probSimplexSet α) := by
    have h1 : IsClosed {w : α → ℝ | ∀ i, 0 ≤ w i} := by
      have : {w : α → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : α, {w : α → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : α → ℝ | ∑ i : α, w i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hsub : probSimplexSet α ⊆ Set.univ.pi (fun _ : α ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc
      w i ≤ ∑ j : α, w j := single_le_sum (fun j _ ↦ hw.1 j) (mem_univ i)
      _ = 1 := hw.2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma exists_heavy_point_of_simplex_weight {V : Type*} [DecidableEq V] [Fintype V]
    (ℱ : Finset (Finset V)) (hℱ : ℱ.Nonempty)
    {k : ℕ} (hk : 1 ≤ k)
    (hdual : ∀ T : Finset (Finset V), T ⊆ ℱ →
      (univ.image (fun x : V ↦ T.filter (fun S ↦ x ∈ S))).card ≤
        ∑ j ∈ range k, T.card.choose j)
    (hinter : ∀ g : Fin k → Finset V, (∀ i, g i ∈ ℱ) → ∃ x : V, ∀ i, x ∈ g i)
    {w : {S : Finset V // S ∈ ℱ} → ℝ} (hw : w ∈ probSimplexSet {S : Finset V // S ∈ ℱ}) :
    ∃ x : V, 1 / (16 * (k : ℝ)) ≤
      ∑ i : {S : Finset V // S ∈ ℱ}, if x ∈ i.1 then w i else 0 := by
  let I := {S : Finset V // S ∈ ℱ}
  have hI_pos : 0 < Fintype.card I := by
    rw [Fintype.card_coe]
    exact hℱ.card_pos
  set M : ℕ := 16 * k * Fintype.card I
  have hM_pos : 1 ≤ M := by
    have : 1 ≤ Fintype.card I := hI_pos
    have : 0 < M := by dsimp only [M]; positivity
    omega
  let c : I → ℕ := fun i ↦ Nat.ceil ((M : ℝ) * w i)
  set N : ℕ := ∑ i : I, c i
  have hMN : (M : ℝ) ≤ (N : ℝ) := by
    calc
      (M : ℝ) = (M : ℝ) * ∑ i : I, w i := by rw [hw.2, mul_one]
      _ = ∑ i : I, (M : ℝ) * w i := by rw [mul_sum]
      _ ≤ ∑ i : I, (c i : ℝ) := sum_le_sum fun i _ ↦ Nat.le_ceil _
      _ = (N : ℝ) := by simp [N]
  have hN_pos : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast hM_pos) hMN
    exact_mod_cast this
  have hcard_sigma : Fintype.card (Σ i : I, Fin (c i)) = N := by
    simp [N]
  let e : (Σ i : I, Fin (c i)) ≃ Fin N := (Fintype.equivFin _).trans (finCongr hcard_sigma)
  let S_fam : Fin N → Finset V := fun j ↦ (e.symm j).1.1
  have hdual' : ∀ R : Finset (Fin N),
      (univ.image (fun x : V ↦ R.filter (fun j ↦ x ∈ S_fam j))).card ≤
        ∑ j ∈ range k, R.card.choose j := by
    intro R
    let T : Finset (Finset V) := R.image S_fam
    have hTsub : T ⊆ ℱ := by
      intro A hA
      obtain ⟨j, _, rfl⟩ := mem_image.mp hA
      exact (e.symm j).1.2
    let ψ : Finset (Finset V) → Finset (Fin N) := fun U ↦ R.filter (fun j ↦ S_fam j ∈ U)
    have himg : univ.image (fun x : V ↦ R.filter (fun j ↦ x ∈ S_fam j)) =
        (univ.image (fun x : V ↦ T.filter (fun A ↦ x ∈ A))).image ψ := by
      rw [image_image]
      refine image_congr fun x _ ↦ ?_
      ext j
      simp only [Function.comp_apply, ψ, mem_filter]
      constructor
      · intro ⟨hjR, hxj⟩
        exact ⟨hjR, mem_image_of_mem S_fam hjR, hxj⟩
      · intro ⟨hjR, _, hxj⟩
        exact ⟨hjR, hxj⟩
    calc
      (univ.image (fun x : V ↦ R.filter (fun j ↦ x ∈ S_fam j))).card
          = ((univ.image (fun x : V ↦ T.filter (fun A ↦ x ∈ A))).image ψ).card := by rw [himg]
      _ ≤ (univ.image (fun x : V ↦ T.filter (fun A ↦ x ∈ A))).card := card_image_le
      _ ≤ ∑ j ∈ range k, T.card.choose j := hdual T hTsub
      _ ≤ ∑ j ∈ range k, R.card.choose j :=
        sum_le_sum fun j _ ↦ Nat.choose_le_choose j card_image_le
  have hinter' : ∀ g : Fin k → Fin N, ∃ x : V, ∀ t, x ∈ S_fam (g t) := fun g ↦
    hinter (fun t ↦ S_fam (g t)) (fun t ↦ (e.symm (g t)).1.2)
  obtain ⟨x, hx⟩ := fractionalHelly_of_dualShatter_bound hN_pos hk S_fam hdual' hinter'
  refine ⟨x, ?_⟩
  have hcount : (univ.filter fun j : Fin N ↦ x ∈ S_fam j).card =
      ∑ i : I, if x ∈ i.1 then c i else 0 := by
    have h1 : (univ.filter fun j : Fin N ↦ x ∈ S_fam j).card =
        (univ.filter fun p : (Σ i : I, Fin (c i)) ↦ x ∈ p.1.1).card := by
      refine card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
      · intro j hj
        simpa [S_fam] using hj
      · intro j₁ _ j₂ _ h
        exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simpa [S_fam] using hp
    rw [h1]
    have h2 : (univ.filter fun p : (Σ i : I, Fin (c i)) ↦ x ∈ p.1.1) =
        (univ.filter fun i : I ↦ x ∈ i.1).sigma (fun i ↦ (univ : Finset (Fin (c i)))) := by
      ext ⟨i, t⟩
      simp
    rw [h2, card_sigma, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hrhs : ((univ.filter fun j : Fin N ↦ x ∈ S_fam j).card : ℝ) ≤
      (M : ℝ) * (∑ i : I, if x ∈ i.1 then w i else 0) + (Fintype.card I : ℝ) := by
    rw [hcount, Nat.cast_sum]
    have hterm : ∀ i : I, ((if x ∈ i.1 then c i else 0 : ℕ) : ℝ) ≤
        (if x ∈ i.1 then (M : ℝ) * w i else 0) + 1 := by
      intro i
      split_ifs with hxi
      · have hnn : 0 ≤ (M : ℝ) * w i := mul_nonneg (Nat.cast_nonneg M) (hw.1 i)
        linarith [Nat.ceil_lt_add_one hnn]
      · simp
    calc
      ∑ i : I, ((if x ∈ i.1 then c i else 0 : ℕ) : ℝ)
          ≤ ∑ i : I, ((if x ∈ i.1 then (M : ℝ) * w i else 0) + 1) :=
            sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : I, if x ∈ i.1 then (M : ℝ) * w i else 0) + (Fintype.card I : ℝ) := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      _ = (M : ℝ) * (∑ i : I, if x ∈ i.1 then w i else 0) + (Fintype.card I : ℝ) := by
            congr 1
            rw [mul_sum]
            refine sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
  have hlhs : (1 / (8 * (k : ℝ))) * (M : ℝ) ≤
      ((univ.filter fun j : Fin N ↦ x ∈ S_fam j).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hMN (by positivity)) hx
  have hM_cast : (M : ℝ) = 16 * (k : ℝ) * (Fintype.card I : ℝ) := by
    simp [M]
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hbound : (1 / (16 * (k : ℝ))) * (M : ℝ) ≤
      (M : ℝ) * (∑ i : I, if x ∈ i.1 then w i else 0) := by
    have hdiff : (1 / (8 * (k : ℝ))) * (M : ℝ) - (Fintype.card I : ℝ) =
        (1 / (16 * (k : ℝ))) * (M : ℝ) := by
      rw [hM_cast]
      field_simp [hk_ne]
      ring
    linarith
  have hbound' : (M : ℝ) * (1 / (16 * (k : ℝ))) ≤
      (M : ℝ) * (∑ i : I, if x ∈ i.1 then w i else 0) := by
    linarith
  exact le_of_mul_le_mul_left hbound' hM_real_pos

private lemma exists_heavy_stdSimplex_of_forall_kInter {V : Type*} [DecidableEq V] [Fintype V]
    (ℱ : Finset (Finset V)) (hℱ : ℱ.Nonempty)
    {k : ℕ} (hk : 1 ≤ k)
    (hdual : ∀ T : Finset (Finset V), T ⊆ ℱ →
      (univ.image (fun x : V ↦ T.filter (fun S ↦ x ∈ S))).card ≤
        ∑ j ∈ range k, T.card.choose j)
    (hinter : ∀ g : Fin k → Finset V, (∀ i, g i ∈ ℱ) → ∃ x : V, ∀ i, x ∈ g i) :
    ∃ p : Convexity.StdSimplex ℝ V,
      ∀ S ∈ ℱ, 1 / (16 * (k : ℝ)) ≤ ∑ x ∈ S, p.weights x := by
  let I := {S : Finset V // S ∈ ℱ}
  obtain ⟨S₀, hS₀⟩ := hℱ
  obtain ⟨x₀, _⟩ := hinter (fun _ ↦ S₀) (fun _ ↦ hS₀)
  let X : Set (I → ℝ) := probSimplexSet I
  let Y : Set (V → ℝ) := probSimplexSet V
  let payoff : (I → ℝ) → (V → ℝ) → ℝ := fun w p ↦ ∑ i : I, w i * ∑ x ∈ i.1, p x
  have ne_X : X.Nonempty := ⟨Pi.single (⟨S₀, hS₀⟩ : I) 1, single_mem_probSimplexSet (⟨S₀, hS₀⟩ : I)⟩
  have ne_Y : Y.Nonempty := ⟨Pi.single x₀ 1, single_mem_probSimplexSet x₀⟩
  have hfy : ∀ p ∈ Y, LowerSemicontinuousOn (fun w : I → ℝ ↦ payoff w p) X := fun p _ ↦ by
    have hcont : Continuous (fun w : I → ℝ ↦ payoff w p) := by
      dsimp only [payoff]
      fun_prop
    exact hcont.continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ p ∈ Y, QuasiconvexOn ℝ X (fun w : I → ℝ ↦ payoff w p) := fun p _ ↦ by
    refine ConvexOn.quasiconvexOn ⟨convex_probSimplexSet I, fun w₁ _ w₂ _ a b _ _ _ ↦ ?_⟩
    have heq : payoff (a • w₁ + b • w₂) p = a * payoff w₁ p + b * payoff w₂ p := by
      simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
        mul_assoc, ← mul_sum]
    exact le_of_eq heq
  have hfx : ∀ w ∈ X, UpperSemicontinuousOn (fun p : V → ℝ ↦ payoff w p) Y := fun w _ ↦ by
    have hcont : Continuous (fun p : V → ℝ ↦ payoff w p) := by
      dsimp only [payoff]
      fun_prop
    exact hcont.continuousOn.upperSemicontinuousOn
  have hfx' : ∀ w ∈ X, QuasiconcaveOn ℝ Y (fun p : V → ℝ ↦ payoff w p) := fun w _ ↦ by
    refine ConcaveOn.quasiconcaveOn ⟨convex_probSimplexSet V, fun p₁ _ p₂ _ a b _ _ _ ↦ ?_⟩
    have heq : payoff w (a • p₁ + b • p₂) = a * payoff w p₁ + b * payoff w p₂ := by
      simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
        ← mul_sum, mul_add]
      rw [mul_sum, mul_sum]
      congr 1 <;> refine sum_congr rfl fun i _ ↦ by ring
    exact le_of_eq heq.symm
  obtain ⟨wstar, hwstar, pstar, hpstar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn ne_X (convex_probSimplexSet I) (isCompact_probSimplexSet I)
      hfy hfy' (convex_probSimplexSet V) ne_Y (isCompact_probSimplexSet V) hfx hfx'
  obtain ⟨xstar, hxstar⟩ :=
    exists_heavy_point_of_simplex_weight ℱ ⟨S₀, hS₀⟩ hk hdual hinter hwstar
  let p_simplex : Convexity.StdSimplex ℝ V :=
    { weights := Finsupp.equivFunOnFinite.symm pstar
      nonneg := fun x ↦ hpstar.1 x
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact hpstar.2 }
  refine ⟨p_simplex, fun S hS ↦ ?_⟩
  have hleft : payoff wstar (Pi.single xstar 1) =
      ∑ i : I, if xstar ∈ i.1 then wstar i else 0 := by
    simp only [payoff]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hx : xstar ∈ i.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), sum_eq_single xstar]
      · simp
      · intro y _ hy
        simp [Pi.single_eq_of_ne hy]
      · intro h; exact absurd hx h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), sum_eq_zero]
      · simp
      · intro y hy
        have hne : y ≠ xstar := fun h ↦ hx (h ▸ hy)
        simp [Pi.single_eq_of_ne hne]
  have hright : payoff (Pi.single (⟨S, hS⟩ : I) 1) pstar = ∑ x ∈ S, pstar x := by
    simp only [payoff]
    rw [sum_eq_single (⟨S, hS⟩ : I)]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (mem_univ _) h
  have hmid := hsaddle (Pi.single (⟨S, hS⟩ : I) 1) (single_mem_probSimplexSet (⟨S, hS⟩ : I))
    (Pi.single xstar 1) (single_mem_probSimplexSet xstar)
  have hweights : ∑ x ∈ S, p_simplex.weights x = ∑ x ∈ S, pstar x := rfl
  rw [hweights]
  linarith

/-- **Matoušek's $(k, k)$-Piercing Theorem**: if `ℱ : Finset (Finset V)` is a nonempty finite set
family with primal VC-dimension at most `d`, dual shatter function bounded by
`∑ j ∈ range k, T.card.choose j` on every subfamily `T ⊆ ℱ` (with `k ≥ 1`), and every $k$-tuple
of sets in `ℱ` has a common point, then `ℱ` has a hitting set `H : Finset V` of cardinality at
most `matousekPiercingBound d k`. -/
theorem exists_hittingSet_of_forall_kInter {V : Type*} [DecidableEq V] [Fintype V]
    (ℱ : Finset (Finset V)) (hℱ : ℱ.Nonempty)
    {d k : ℕ} (hk : 1 ≤ k)
    (hvc : ℱ.vcDim ≤ d)
    (hdual : ∀ T : Finset (Finset V), T ⊆ ℱ →
      (Finset.univ.image (fun x : V ↦ T.filter (fun S ↦ x ∈ S))).card ≤
        ∑ j ∈ Finset.range k, T.card.choose j)
    (hinter : ∀ g : Fin k → Finset V, (∀ i, g i ∈ ℱ) → ∃ x : V, ∀ i, x ∈ g i) :
    ∃ H : Finset V, H.card ≤ matousekPiercingBound d k ∧
      ∀ S ∈ ℱ, (S ∩ H).Nonempty := by
  obtain ⟨p, hp⟩ := exists_heavy_stdSimplex_of_forall_kInter ℱ hℱ hk hdual hinter
  set ε : ℝ := 1 / (16 * (k : ℝ))
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨H, hHcard, hHnet⟩ := exists_isEpsilonNet_card_le ℱ p hvc hε0 hε1
  refine ⟨H, ?_, fun S hS ↦ (isEpsilonNet_iff.mp hHnet) S hS (hp S hS)⟩
  have ht_pos : (0 : ℝ) < 16 * (k : ℝ) := by positivity
  have hlog : 1 + Real.log (1 / ε) ≤ 16 * (k : ℝ) := by
    have hinv : 1 / ε = 16 * (k : ℝ) := by simp [ε]
    rw [hinv]
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hreal_le : 64 * (max d 1 : ℝ) / ε * (1 + Real.log (1 / ε)) ≤
      (matousekPiercingBound d k : ℝ) := by
    have hmk : max k 1 = k := max_eq_left hk
    rw [matousekPiercingBound_def, hmk]
    push_cast
    have hd_nn : (0 : ℝ) ≤ max (d : ℝ) 1 := by positivity
    have h1 : 64 * (max d 1 : ℝ) / ε = 64 * (max d 1 : ℝ) * (16 * (k : ℝ)) := by
      simp [ε, div_eq_mul_inv]
    rw [h1]
    have hcast : (max d 1 : ℝ) = max (d : ℝ) 1 := by simp
    calc
      64 * (max d 1 : ℝ) * (16 * (k : ℝ)) * (1 + Real.log (1 / ε))
          ≤ 64 * (max d 1 : ℝ) * (16 * (k : ℝ)) * (16 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 16384 * max (d : ℝ) 1 * (k : ℝ) ^ 2 := by rw [hcast]; ring
  exact hHcard.trans (Nat.ceil_le.mpr hreal_le)

end

end PaperLib.Finset
