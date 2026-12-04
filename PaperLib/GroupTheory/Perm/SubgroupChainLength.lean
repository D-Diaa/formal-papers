module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import PaperLib.GroupTheory.Perm.AlternatingStabilizer
public import PaperLib.GroupTheory.Subgroup.Depth

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Length of Subgroup Chains in Symmetric and Alternating Groups

This module proves zero-axiom upper bounds on subgroup chain lengths in finite groups and
symmetric/alternating groups under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- Prime-factor multiplicity bound: in any finite group `G`, the maximum length of a strictly
  ascending subgroup chain from `⊥` to `⊤` is at most
  `Ω(|G|) = (Nat.card G).primeFactorsList.length`;
- Symmetric-group chain-length bound `depth_{S_n}(⊥) ≤ 2 n - 3` for all `2 ≤ n ≤ 26` (via
  `Ω(n!) = ∑_{k=1}^n Ω(k) ≤ 2 n - 3`), together with exact base checks at `n = 1, 2, 3`;
- Interval subgroup-depth bounds via orbit enlargement and homomorphism chain splitting:
  - `depth_{S_n}(A_{n - k}) ≤ 2 k` for `1 ≤ k ≤ 26`, `5 ≤ n - k`, `2 k < n`;
  - `depth_{A_n}((A_n)_{(Δ)}) ≤ 2 |Δ| - 2` for `2 ≤ |Δ| ≤ 26`, `5 ≤ n - |Δ|`, `2 |Δ| < n`
    (and `≤ 1` for `|Δ| = 1`);
  - `depth_{A_n}(⟨π, σ⟩) ≤ 2 k - 2` whenever `generatesAltOnLargeSubset k π σ` holds with
    `2 ≤ k ≤ 26`, `5 ≤ n - k`, `2 k < n` (and `≤ 1` for `k = 1`).

## Main results

- `PaperLib.GroupTheory.subgroupDepth_bot_le_primeFactorCount`:
  `subgroupDepth (⊥ : Subgroup G) ≤ (Nat.card G).primeFactorsList.length`.
- `PaperLib.GroupTheory.subgroupDepth_bot_perm_le_of_card_le`:
  `subgroupDepth (⊥ : Subgroup (Perm α)) ≤ 2 * Fintype.card α - 3` for `2 ≤ Fintype.card α ≤ 26`.
- `PaperLib.GroupTheory.subgroupDepth_alternatingGroupOfSubset_le`:
  `depth_{S_n}(A_s) ≤ 2 k` for `|s| = n - k` (`1 ≤ k ≤ 26`, `5 ≤ n - k`, `2 k < n`).
- `PaperLib.GroupTheory.subgroupDepth_pointwiseStabAlt_le`:
  `depth_{A_n}((A_n)_{(Δ)}) ≤ 2 |Δ| - 2` for `2 ≤ |Δ| ≤ 26` (`5 ≤ n - |Δ|`, `2 |Δ| < n`).
- `PaperLib.GroupTheory.subgroupDepth_closure_pair_le_of_generatesAltOnLargeSubset`:
  `E(n, k)` implies `depth_{A_n}(⟨π, σ⟩) ≤ 2 k - 2` (`2 ≤ k ≤ 26`, `5 ≤ n - k`, `2 k < n`).

## References

- L. Babai, "On the length of subgroup chains in the symmetric group", *Communications in Algebra*
  14(9):1729–1736, 1986, Theorem 1.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996.
-/

public section

namespace PaperLib.GroupTheory

open Equiv

private lemma swap_mul_swap_mem_alt {α : Type*} [Fintype α] [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) : swap a b * swap c d ∈ alternatingGroup α := by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hab, Perm.sign_swap hcd]; decide

/-! ### Subgroup Height, Prime-Factor Bound, and Homomorphism Chain-Splitting -/

/-- Dual of `subgroupDepth`: maximum length of a strictly ascending chain from `⊥` to `H`. -/
private noncomputable def subgroupHeight {G : Type*} [Group G] (H : Subgroup G) : ℕ :=
  sSup {n : ℕ | ∃ c : Fin (n + 1) → Subgroup G, StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = H}

private theorem height_chain_bddAbove {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    BddAbove {n : ℕ | ∃ c : Fin (n + 1) → Subgroup G,
      StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = H} := by
  cases nonempty_fintype G
  refine ⟨Fintype.card G, fun n ⟨c, hc, _, _⟩ => ?_⟩
  have hle : ∀ i : Fin (n + 1), (i : ℕ) + 1 ≤ (c i : Set G).ncard := by
    intro i
    induction i using Fin.induction with
    | zero => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨(1 : G), (c 0).one_mem⟩
    | succ j ih =>
      have hlt := Set.ncard_lt_ncard (hc (Fin.castSucc_lt_succ (i := j))) (Set.toFinite _)
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
  have hlast := hle (Fin.last n)
  have htop : (c (Fin.last n) : Set G).ncard ≤ Fintype.card G :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ])
  simp only [Fin.val_last] at hlast; omega

private theorem height_chain_nonempty {G : Type*} [Group G] (H : Subgroup G) :
    {n : ℕ | ∃ c : Fin (n + 1) → Subgroup G,
      StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = H}.Nonempty := by
  by_cases hH : H = ⊥
  · exact ⟨0, fun _ => ⊥, fun i j hij => by have := i.2; have := j.2; rw [Fin.lt_def] at hij; omega,
      rfl, hH.symm⟩
  · refine ⟨1, ![⊥, H], fun i j hij => ?_, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [bot_lt_iff_ne_bot]

private theorem exists_chain_eq_subgroupHeight {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ c : Fin (subgroupHeight H + 1) → Subgroup G,
      StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (subgroupHeight H)) = H :=
  Nat.sSup_mem (height_chain_nonempty H) (height_chain_bddAbove H)

private theorem chain_length_le_subgroupHeight {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    {n : ℕ} {c : Fin (n + 1) → Subgroup G} (hc : StrictMono c) (h0 : c 0 = ⊥)
    (hlast : c (Fin.last n) = H) : n ≤ subgroupHeight H :=
  le_csSup (height_chain_bddAbove H) ⟨c, hc, h0, hlast⟩

private theorem subgroupHeight_lt_of_lt {G : Type*} [Group G] [Finite G] {H₁ H₂ : Subgroup G}
    (h : H₁ < H₂) : subgroupHeight H₁ < subgroupHeight H₂ := by
  obtain ⟨c, hc, h0, hlast⟩ := exists_chain_eq_subgroupHeight H₁
  let c' : Fin (subgroupHeight H₁ + 1 + 1) → Subgroup G := Fin.snoc c H₂
  have hc' : StrictMono c' := by
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact absurd hij (not_lt.mpr (Fin.le_last j))
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [c', Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (hlast ▸ hc.monotone (Fin.le_last i')) h
      | cast j' =>
        simp only [c', Fin.snoc_castSucc]
        exact hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hle : subgroupHeight H₁ + 1 ≤ subgroupHeight H₂ :=
    chain_length_le_subgroupHeight hc' (by simpa [c'] using h0) (by simp [c'])
  omega

private theorem subgroupHeight_le_of_le {G : Type*} [Group G] [Finite G] {H₁ H₂ : Subgroup G}
    (h : H₁ ≤ H₂) : subgroupHeight H₁ ≤ subgroupHeight H₂ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (subgroupHeight_lt_of_lt hlt).le

private theorem subgroupHeight_top_eq_depth_bot {G : Type*} [Group G] [Finite G] :
    subgroupHeight (⊤ : Subgroup G) = subgroupDepth (⊥ : Subgroup G) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc, h0, hlast⟩ := exists_chain_eq_subgroupHeight (⊤ : Subgroup G)
    exact chain_length_le_subgroupDepth hc h0 hlast
  · obtain ⟨c, hc, h0, hlast⟩ := exists_chain_eq_subgroupDepth (⊥ : Subgroup G)
    exact chain_length_le_subgroupHeight hc h0 hlast

/-- For any finite group `G`, the length of any strictly ascending subgroup chain in `G` is at
most `Ω(|G|)`, the number of prime factors of `|G|` counted with multiplicity. -/
theorem subgroupDepth_bot_le_primeFactorCount {G : Type*} [Group G] [Finite G] :
    subgroupDepth (⊥ : Subgroup G) ≤ (Nat.card G).primeFactorsList.length := by
  obtain ⟨c, hc, -, hlast⟩ := exists_chain_eq_subgroupDepth (⊥ : Subgroup G)
  have hstep : ∀ i : Fin (subgroupDepth (⊥ : Subgroup G) + 1),
      (i : ℕ) ≤ (Nat.card (c i)).primeFactorsList.length := by
    intro i
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : c j.castSucc < c j.succ := hc Fin.castSucc_lt_succ
      have hdvd : Nat.card (c j.castSucc) ∣ Nat.card (c j.succ) :=
        Subgroup.card_dvd_of_le hlt.le
      have hne : Nat.card (c j.castSucc) ≠ Nat.card (c j.succ) := by
        intro heq
        have hsub := Set.eq_of_subset_of_ncard_le hlt.le (by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact le_of_eq heq.symm)
        exact hlt.ne (SetLike.coe_injective hsub)
      obtain ⟨m, hm⟩ := hdvd
      have hpos1 : 0 < Nat.card (c j.castSucc) := Nat.card_pos
      have hm1 : 1 < m := by
        rcases m with _ | _ | m
        · simp at hm; have hpos2 : 0 < Nat.card (c j.succ) := Nat.card_pos; omega
        · simp at hm; exact absurd hm.symm hne
        · omega
      have hlen : (Nat.card (c j.succ)).primeFactorsList.length =
          (Nat.card (c j.castSucc)).primeFactorsList.length + m.primeFactorsList.length := by
        rw [hm, (Nat.perm_primeFactorsList_mul hpos1.ne' (by omega)).length_eq, List.length_append]
      have hm_pos : 0 < m.primeFactorsList.length :=
        List.length_pos_iff_ne_nil.mpr ((Nat.primeFactorsList_ne_nil m).mpr hm1)
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
  have hfin := hstep (Fin.last (subgroupDepth (⊥ : Subgroup G)))
  rw [Fin.val_last, hlast, Subgroup.card_top] at hfin
  exact hfin

private theorem primeFactorsList_mul_length {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem primeFactorsList_factorial_succ (n : ℕ) :
    ((n + 1).factorial).primeFactorsList.length =
      (n + 1).primeFactorsList.length + (n.factorial).primeFactorsList.length :=
  primeFactorsList_mul_length (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n)

private theorem primeFactorsList_factorial_length_le (n : ℕ) (h2 : 2 ≤ n) (h26 : n ≤ 26) :
    (n.factorial).primeFactorsList.length ≤ 2 * n - 3 := by
  have hp : ∀ p : ℕ, p.Prime → p.primeFactorsList.length = 1 := fun p h => by
    rw [Nat.primeFactorsList_prime h]; rfl
  have hm : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
      (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length :=
    fun _ _ ha hb => primeFactorsList_mul_length ha hb
  have o1 : (1 : ℕ).primeFactorsList.length = 0 := by rw [Nat.primeFactorsList_one]; rfl
  have o2 : (2 : ℕ).primeFactorsList.length = 1 := hp 2 (by decide)
  have o3 : (3 : ℕ).primeFactorsList.length = 1 := hp 3 (by decide)
  have o4 : (4 : ℕ).primeFactorsList.length = 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, hm 2 2 (by decide) (by decide), o2]
  have o5 : (5 : ℕ).primeFactorsList.length = 1 := hp 5 (by decide)
  have o6 : (6 : ℕ).primeFactorsList.length = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, hm 2 3 (by decide) (by decide), o2, o3]
  have o7 : (7 : ℕ).primeFactorsList.length = 1 := hp 7 (by decide)
  have o8 : (8 : ℕ).primeFactorsList.length = 3 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, hm 2 4 (by decide) (by decide), o2, o4]
  have o9 : (9 : ℕ).primeFactorsList.length = 2 := by
    rw [show (9 : ℕ) = 3 * 3 by rfl, hm 3 3 (by decide) (by decide), o3]
  have o10 : (10 : ℕ).primeFactorsList.length = 2 := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, hm 2 5 (by decide) (by decide), o2, o5]
  have o11 : (11 : ℕ).primeFactorsList.length = 1 := hp 11 (by decide)
  have o12 : (12 : ℕ).primeFactorsList.length = 3 := by
    rw [show (12 : ℕ) = 2 * 6 by rfl, hm 2 6 (by decide) (by decide), o2, o6]
  have o13 : (13 : ℕ).primeFactorsList.length = 1 := hp 13 (by decide)
  have o14 : (14 : ℕ).primeFactorsList.length = 2 := by
    rw [show (14 : ℕ) = 2 * 7 by rfl, hm 2 7 (by decide) (by decide), o2, o7]
  have o15 : (15 : ℕ).primeFactorsList.length = 2 := by
    rw [show (15 : ℕ) = 3 * 5 by rfl, hm 3 5 (by decide) (by decide), o3, o5]
  have o16 : (16 : ℕ).primeFactorsList.length = 4 := by
    rw [show (16 : ℕ) = 2 * 8 by rfl, hm 2 8 (by decide) (by decide), o2, o8]
  have o17 : (17 : ℕ).primeFactorsList.length = 1 := hp 17 (by decide)
  have o18 : (18 : ℕ).primeFactorsList.length = 3 := by
    rw [show (18 : ℕ) = 2 * 9 by rfl, hm 2 9 (by decide) (by decide), o2, o9]
  have o19 : (19 : ℕ).primeFactorsList.length = 1 := hp 19 (by decide)
  have o20 : (20 : ℕ).primeFactorsList.length = 3 := by
    rw [show (20 : ℕ) = 2 * 10 by rfl, hm 2 10 (by decide) (by decide), o2, o10]
  have o21 : (21 : ℕ).primeFactorsList.length = 2 := by
    rw [show (21 : ℕ) = 3 * 7 by rfl, hm 3 7 (by decide) (by decide), o3, o7]
  have o22 : (22 : ℕ).primeFactorsList.length = 2 := by
    rw [show (22 : ℕ) = 2 * 11 by rfl, hm 2 11 (by decide) (by decide), o2, o11]
  have o23 : (23 : ℕ).primeFactorsList.length = 1 := hp 23 (by decide)
  have o24 : (24 : ℕ).primeFactorsList.length = 4 := by
    rw [show (24 : ℕ) = 2 * 12 by rfl, hm 2 12 (by decide) (by decide), o2, o12]
  have o25 : (25 : ℕ).primeFactorsList.length = 2 := by
    rw [show (25 : ℕ) = 5 * 5 by rfl, hm 5 5 (by decide) (by decide), o5]
  have o26 : (26 : ℕ).primeFactorsList.length = 2 := by
    rw [show (26 : ℕ) = 2 * 13 by rfl, hm 2 13 (by decide) (by decide), o2, o13]
  have f0 : (Nat.factorial 0).primeFactorsList.length = 0 := o1
  have f1 : (Nat.factorial 1).primeFactorsList.length = 0 := by
    rw [primeFactorsList_factorial_succ 0, o1, f0]
  have f2 : (Nat.factorial 2).primeFactorsList.length = 1 := by
    rw [primeFactorsList_factorial_succ 1, o2, f1]
  have f3 : (Nat.factorial 3).primeFactorsList.length = 2 := by
    rw [primeFactorsList_factorial_succ 2, o3, f2]
  have f4 : (Nat.factorial 4).primeFactorsList.length = 4 := by
    rw [primeFactorsList_factorial_succ 3, o4, f3]
  have f5 : (Nat.factorial 5).primeFactorsList.length = 5 := by
    rw [primeFactorsList_factorial_succ 4, o5, f4]
  have f6 : (Nat.factorial 6).primeFactorsList.length = 7 := by
    rw [primeFactorsList_factorial_succ 5, o6, f5]
  have f7 : (Nat.factorial 7).primeFactorsList.length = 8 := by
    rw [primeFactorsList_factorial_succ 6, o7, f6]
  have f8 : (Nat.factorial 8).primeFactorsList.length = 11 := by
    rw [primeFactorsList_factorial_succ 7, o8, f7]
  have f9 : (Nat.factorial 9).primeFactorsList.length = 13 := by
    rw [primeFactorsList_factorial_succ 8, o9, f8]
  have f10 : (Nat.factorial 10).primeFactorsList.length = 15 := by
    rw [primeFactorsList_factorial_succ 9, o10, f9]
  have f11 : (Nat.factorial 11).primeFactorsList.length = 16 := by
    rw [primeFactorsList_factorial_succ 10, o11, f10]
  have f12 : (Nat.factorial 12).primeFactorsList.length = 19 := by
    rw [primeFactorsList_factorial_succ 11, o12, f11]
  have f13 : (Nat.factorial 13).primeFactorsList.length = 20 := by
    rw [primeFactorsList_factorial_succ 12, o13, f12]
  have f14 : (Nat.factorial 14).primeFactorsList.length = 22 := by
    rw [primeFactorsList_factorial_succ 13, o14, f13]
  have f15 : (Nat.factorial 15).primeFactorsList.length = 24 := by
    rw [primeFactorsList_factorial_succ 14, o15, f14]
  have f16 : (Nat.factorial 16).primeFactorsList.length = 28 := by
    rw [primeFactorsList_factorial_succ 15, o16, f15]
  have f17 : (Nat.factorial 17).primeFactorsList.length = 29 := by
    rw [primeFactorsList_factorial_succ 16, o17, f16]
  have f18 : (Nat.factorial 18).primeFactorsList.length = 32 := by
    rw [primeFactorsList_factorial_succ 17, o18, f17]
  have f19 : (Nat.factorial 19).primeFactorsList.length = 33 := by
    rw [primeFactorsList_factorial_succ 18, o19, f18]
  have f20 : (Nat.factorial 20).primeFactorsList.length = 36 := by
    rw [primeFactorsList_factorial_succ 19, o20, f19]
  have f21 : (Nat.factorial 21).primeFactorsList.length = 38 := by
    rw [primeFactorsList_factorial_succ 20, o21, f20]
  have f22 : (Nat.factorial 22).primeFactorsList.length = 40 := by
    rw [primeFactorsList_factorial_succ 21, o22, f21]
  have f23 : (Nat.factorial 23).primeFactorsList.length = 41 := by
    rw [primeFactorsList_factorial_succ 22, o23, f22]
  have f24 : (Nat.factorial 24).primeFactorsList.length = 45 := by
    rw [primeFactorsList_factorial_succ 23, o24, f23]
  have f25 : (Nat.factorial 25).primeFactorsList.length = 47 := by
    rw [primeFactorsList_factorial_succ 24, o25, f24]
  have f26 : (Nat.factorial 26).primeFactorsList.length = 49 := by
    rw [primeFactorsList_factorial_succ 25, o26, f25]
  interval_cases n <;> omega

/-- Subgroup chain length in `S_n` for `2 ≤ n ≤ 26`:
`subgroupDepth (⊥ : Subgroup (Perm α)) ≤ 2 * Fintype.card α - 3`. -/
theorem subgroupDepth_bot_perm_le_of_card_le {α : Type*} [Fintype α]
    (h2 : 2 ≤ Fintype.card α) (h26 : Fintype.card α ≤ 26) :
    subgroupDepth (⊥ : Subgroup (Perm α)) ≤ 2 * Fintype.card α - 3 := by
  classical
  have h1 := subgroupDepth_bot_le_primeFactorCount (G := Perm α)
  rw [Nat.card_eq_fintype_card, Fintype.card_perm] at h1
  exact h1.trans (primeFactorsList_factorial_length_le _ h2 h26)

/-! ### Base Cases and Sharpness Checks -/

/-- Exact base case and sharpness (`n = 2`):
`subgroupDepth (⊥ : Subgroup (Perm (Fin 2))) = 1 = 2 * 2 - 3`. -/
theorem subgroupDepth_bot_perm_fin_two :
    subgroupDepth (⊥ : Subgroup (Perm (Fin 2))) = 1 := by
  have h1 : 1 ≤ subgroupDepth (⊥ : Subgroup (Perm (Fin 2))) := by
    refine chain_length_le_subgroupDepth (c := ![⊥, ⊤]) (fun i j hij => ?_) rfl rfl
    fin_cases i <;> fin_cases j <;> simp_all [bot_lt_top]
  have hle : subgroupDepth (⊥ : Subgroup (Perm (Fin 2))) ≤ 1 := by
    simpa using subgroupDepth_bot_perm_le_of_card_le (α := Fin 2) (by decide) (by decide)
  omega

/-- Base case (`n = 1`): `subgroupDepth (⊥ : Subgroup (Perm (Fin 1))) = 0`. -/
theorem subgroupDepth_bot_perm_fin_one :
    subgroupDepth (⊥ : Subgroup (Perm (Fin 1))) = 0 := by
  rw [subgroupDepth_eq_zero_iff]
  ext g
  simp [Subsingleton.elim g 1]

/-- Base case (`n = 3`): `subgroupDepth (⊥ : Subgroup (Perm (Fin 3))) ≤ 3 = 2 * 3 - 3`. -/
theorem subgroupDepth_bot_perm_fin_three_le :
    subgroupDepth (⊥ : Subgroup (Perm (Fin 3))) ≤ 3 := by
  simpa using subgroupDepth_bot_perm_le_of_card_le (α := Fin 3) (by decide) (by decide)

/-- Modular chain-splitting lemma: for any homomorphism `φ : G →* K` and subgroup `H ≤ G`,
`subgroupHeight H ≤ subgroupHeight (H ⊓ φ.ker) + subgroupHeight (H.map φ)`. -/
private theorem subgroupHeight_le_ker_add_map {G K : Type*} [Group G] [Finite G] [Group K]
    [Finite K] (φ : G →* K) (H : Subgroup G) :
    subgroupHeight H ≤ subgroupHeight (H ⊓ φ.ker) + subgroupHeight (H.map φ) := by
  obtain ⟨c, hc, h0, hlast⟩ := exists_chain_eq_subgroupHeight H
  suffices ∀ i : Fin (subgroupHeight H + 1),
      (i : ℕ) ≤ subgroupHeight (c i ⊓ φ.ker) + subgroupHeight ((c i).map φ) by
    have := this (Fin.last (subgroupHeight H))
    simpa only [Fin.val_last, hlast] using this
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hlt : c j.castSucc < c j.succ := hc Fin.castSucc_lt_succ
    have hstep : c j.castSucc ⊓ φ.ker < c j.succ ⊓ φ.ker ∨
        (c j.castSucc).map φ < (c j.succ).map φ := by
      by_contra hnot
      push Not at hnot
      have hker : c j.castSucc ⊓ φ.ker = c j.succ ⊓ φ.ker :=
        eq_of_le_of_not_lt (inf_le_inf_right _ hlt.le) hnot.1
      have hmap : (c j.castSucc).map φ = (c j.succ).map φ :=
        eq_of_le_of_not_lt (Subgroup.map_mono hlt.le) hnot.2
      apply hlt.ne
      refine le_antisymm hlt.le fun x hx => ?_
      have hxmap : φ x ∈ (c j.castSucc).map φ := hmap ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hxmap
      have hdiff : y⁻¹ * x ∈ c j.succ ⊓ φ.ker :=
        ⟨(c j.succ).mul_mem ((c j.succ).inv_mem (hlt.le hy)) hx,
          MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hyx, inv_mul_cancel])⟩
      rw [← hker] at hdiff
      simpa using (c j.castSucc).mul_mem hy hdiff.1
    rcases hstep with h1 | h2
    · have := subgroupHeight_lt_of_lt h1
      have := subgroupHeight_le_of_le (Subgroup.map_mono hlt.le (f := φ))
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
    · have := subgroupHeight_le_of_le (inf_le_inf_right φ.ker hlt.le)
      have := subgroupHeight_lt_of_lt h2
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega

/-- Chain length in a finite group is bounded by that of any target of an injective homomorphism. -/
private theorem subgroupHeight_le_of_injective {G K : Type*} [Group G] [Finite G] [Group K]
    [Finite K] (φ : G →* K) (hφ : Function.Injective φ) (H : Subgroup G) :
    subgroupHeight H ≤ subgroupHeight (H.map φ) := by
  have h := subgroupHeight_le_ker_add_map φ H
  have hker : H ⊓ φ.ker = ⊥ := by
    rw [(MonoidHom.ker_eq_bot_iff φ).mpr hφ, inf_bot_eq]
  have h0 : subgroupHeight (⊥ : Subgroup G) = 0 := by
    obtain ⟨c, hc, hc0, hclast⟩ := exists_chain_eq_subgroupHeight (⊥ : Subgroup G)
    by_contra hne
    have hpos : (0 : Fin (subgroupHeight (⊥ : Subgroup G) + 1)) < Fin.last _ := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega
    have hlt := hc hpos
    rw [hc0, hclast] at hlt
    exact lt_irrefl _ hlt
  rw [hker, h0, zero_add] at h
  exact h

private theorem subgroupDepth_bot_perm_le {β : Type*} [Fintype β] (h26 : Fintype.card β ≤ 26) :
    subgroupDepth (⊥ : Subgroup (Perm β)) ≤
      if Fintype.card β ≤ 1 then 0 else 2 * Fintype.card β - 3 := by
  split_ifs with h1
  · have : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp h1
    exact ((subgroupDepth_eq_zero_iff _).mpr (by ext g; simp [Subsingleton.elim g 1])).le
  · exact subgroupDepth_bot_perm_le_of_card_le (by omega) h26

private theorem subgroupHeight_perm_le {β : Type*} [Fintype β] (h26 : Fintype.card β ≤ 26)
    (H : Subgroup (Perm β)) :
    subgroupHeight H ≤ if Fintype.card β ≤ 1 then 0 else 2 * Fintype.card β - 3 := by
  calc
    subgroupHeight H ≤ subgroupHeight (⊤ : Subgroup (Perm β)) := subgroupHeight_le_of_le le_top
    _ = subgroupDepth (⊥ : Subgroup (Perm β)) := subgroupHeight_top_eq_depth_bot
    _ ≤ if Fintype.card β ≤ 1 then 0 else 2 * Fintype.card β - 3 := subgroupDepth_bot_perm_le h26

/-! ### Interval Subgroup Depth Bounds -/

/-- Restriction homomorphism `setwiseStabAlt sᶜ →* Perm (sᶜ : Finset α)` with kernel
`pointwiseStabAlt sᶜ`. -/
private def restrictAltToCompl {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    setwiseStabAlt (sᶜ : Finset α) →* Perm (sᶜ : Finset α) where
  toFun g := Perm.subtypePerm g.1.1 (mem_setwiseStabPerm_iff_compl.mp g.2)
  map_one' := by ext x; simp [Perm.subtypePerm_apply]
  map_mul' := fun a b => by ext x; rfl

private theorem ker_restrictAltToCompl {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (restrictAltToCompl s).ker = (pointwiseStabAlt (sᶜ : Finset α)).subgroupOf
      (setwiseStabAlt (sᶜ : Finset α)) := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_pointwiseStabAlt_iff]
  constructor
  · intro h x hx
    have := congrArg (fun p : Perm (sᶜ : Finset α) => (p ⟨x, hx⟩ : α)) h
    simpa [restrictAltToCompl, Perm.subtypePerm_apply] using this
  · intro h
    ext ⟨x, hx⟩
    simpa [restrictAltToCompl, Perm.subtypePerm_apply] using h x hx

/-- Helper: if `s ⊆ t`, `(t \ s).card ≤ 26`, and `H ≤ setwiseStabAlt sᶜ ⊓ setwiseStabAlt tᶜ`, then
`subgroupHeight Q_s(H) ≤ chainLength(S_{t \ s}) + subgroupHeight Q_t(H)`. -/
private theorem subgroupHeight_restrictAlt_le_add {α : Type*} [Fintype α] [DecidableEq α]
    {s t : Finset α} (hst : s ⊆ t) (hts26 : (t \ s).card ≤ 26)
    {H : Subgroup (alternatingGroup α)}
    (_hHs : H ≤ setwiseStabAlt (sᶜ : Finset α)) (hHt : H ≤ setwiseStabAlt (tᶜ : Finset α)) :
    subgroupHeight ((H.subgroupOf (setwiseStabAlt (sᶜ : Finset α))).map
      (restrictAltToCompl s)) ≤
      (if (t \ s).card ≤ 1 then 0 else 2 * (t \ s).card - 3) +
      subgroupHeight ((H.subgroupOf (setwiseStabAlt (tᶜ : Finset α))).map
        (restrictAltToCompl t)) := by
  let Qs := (H.subgroupOf (setwiseStabAlt (sᶜ : Finset α))).map (restrictAltToCompl s)
  let Qt := (H.subgroupOf (setwiseStabAlt (tᶜ : Finset α))).map (restrictAltToCompl t)
  have htc_sc : ∀ x : α, x ∈ (tᶜ : Finset α) → x ∈ (sᶜ : Finset α) := fun x hx =>
    Finset.mem_compl.mpr fun hxs => Finset.mem_compl.mp hx (hst hxs)
  have hQs_pres : ∀ p ∈ Qs, ∀ x : α, x ∈ (tᶜ : Finset α) →
      Perm.ofSubtype p x ∈ (tᶜ : Finset α) := by
    rintro _ ⟨⟨g, hgs⟩, hgH, rfl⟩ x hxt
    rw [Perm.ofSubtype_apply_of_mem _ (htc_sc x hxt)]
    exact hHt hgH x hxt
  let ψ : Qs →* Perm (tᶜ : Finset α) :=
    { toFun := fun p => Perm.subtypePerm (Perm.ofSubtype p.1) (fun x => by
        constructor
        · intro hpx
          have hinv := hQs_pres p.1⁻¹ (Qs.inv_mem p.2) (Perm.ofSubtype p.1 x) hpx
          rw [map_inv] at hinv
          exact (Perm.ofSubtype p.1).symm_apply_apply x ▸ hinv
        · exact hQs_pres p.1 p.2 x)
      map_one' := by ext ⟨x, hx⟩; simp [Perm.subtypePerm_apply]
      map_mul' := fun a b => by
        ext ⟨x, hx⟩
        simp only [Subgroup.coe_mul, map_mul, Perm.mul_apply, Perm.subtypePerm_apply] }
  have hmap_le : (⊤ : Subgroup Qs).map ψ ≤ Qt := by
    rintro _ ⟨⟨_, ⟨⟨g, hgs⟩, hgH, rfl⟩⟩, -, rfl⟩
    refine ⟨⟨g, hHt hgH⟩, hgH, ?_⟩
    ext ⟨x, hxt⟩
    change (g : Perm α) x = Perm.ofSubtype (restrictAltToCompl s ⟨g, hgs⟩) x
    rw [Perm.ofSubtype_apply_of_mem _ (htc_sc x hxt)]
    rfl
  have hts_sc : ∀ x : α, x ∈ t \ s → x ∈ (sᶜ : Finset α) := fun x hx =>
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hts_compl : ∀ x : α, x ∈ (sᶜ : Finset α) → (x ∉ (tᶜ : Finset α) ↔ x ∈ t \ s) := by
    intro x hxs
    simp only [Finset.mem_compl, Finset.mem_sdiff, not_not]
    exact ⟨fun hxt => ⟨hxt, Finset.mem_compl.mp hxs⟩, fun h => h.1⟩
  have hQs_pres_ts : ∀ p ∈ Qs, ∀ x : α, x ∈ t \ s → Perm.ofSubtype p x ∈ t \ s := by
    intro p hp x hx
    have hxs : x ∈ (sᶜ : Finset α) := hts_sc x hx
    have hpxs : Perm.ofSubtype p x ∈ (sᶜ : Finset α) := by
      rw [Perm.ofSubtype_apply_of_mem _ hxs]; exact (p ⟨x, hxs⟩).2
    refine (hts_compl _ hpxs).mp fun hmem => ?_
    have hinv := hQs_pres p⁻¹ (Qs.inv_mem hp) (Perm.ofSubtype p x) hmem
    rw [map_inv] at hinv
    exact (hts_compl x hxs).mpr hx ((Perm.ofSubtype p).symm_apply_apply x ▸ hinv)
  let φ : ψ.ker →* Perm (t \ s : Finset α) :=
    { toFun := fun p => Perm.subtypePerm (Perm.ofSubtype p.1.1) (fun x => by
        constructor
        · intro hpx
          have hinv := hQs_pres_ts p.1.1⁻¹ (Qs.inv_mem p.1.2) (Perm.ofSubtype p.1.1 x) hpx
          rw [map_inv] at hinv
          exact (Perm.ofSubtype p.1.1).symm_apply_apply x ▸ hinv
        · exact hQs_pres_ts p.1.1 p.1.2 x)
      map_one' := by ext ⟨x, hx⟩; simp [Perm.subtypePerm_apply]
      map_mul' := fun a b => by
        ext ⟨x, hx⟩
        simp only [Subgroup.coe_mul, map_mul, Perm.mul_apply, Perm.subtypePerm_apply] }
  have hφ_inj : Function.Injective φ := by
    intro a b hEq
    apply Subtype.ext; apply Subtype.ext; ext ⟨x, hxs⟩
    by_cases hxt : x ∈ (tᶜ : Finset α)
    · have ha : ψ a.1 ⟨x, hxt⟩ = ⟨x, hxt⟩ := by rw [MonoidHom.mem_ker.mp a.2]; rfl
      have hb : ψ b.1 ⟨x, hxt⟩ = ⟨x, hxt⟩ := by rw [MonoidHom.mem_ker.mp b.2]; rfl
      have ha' : (a.1.1 ⟨x, hxs⟩ : α) = x := by
        simpa [ψ, Perm.subtypePerm_apply, Perm.ofSubtype_apply_of_mem _ hxs] using
          congrArg Subtype.val ha
      have hb' : (b.1.1 ⟨x, hxs⟩ : α) = x := by
        simpa [ψ, Perm.subtypePerm_apply, Perm.ofSubtype_apply_of_mem _ hxs] using
          congrArg Subtype.val hb
      exact ha'.trans hb'.symm
    · have hts : x ∈ t \ s := (hts_compl x hxs).mp hxt
      have h1 := congrArg (fun q : Perm (t \ s : Finset α) => (q ⟨x, hts⟩ : α)) hEq
      simpa [φ, Perm.subtypePerm_apply, Perm.ofSubtype_apply_of_mem _ hxs] using h1
  have h1 := subgroupHeight_le_ker_add_map ψ (⊤ : Subgroup Qs)
  have htop_Qs : subgroupHeight Qs = subgroupHeight (⊤ : Subgroup Qs) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨c, hc, hc0, hclast⟩ := exists_chain_eq_subgroupHeight Qs
      let c' : Fin (subgroupHeight Qs + 1) → Subgroup Qs := fun i => (c i).subgroupOf Qs
      have hc' : StrictMono c' := fun i j hij => by
        have hlt := hc hij
        refine lt_of_le_of_ne (Subgroup.subgroupOf_mono Qs hlt.le) fun hEq => hlt.ne ?_
        have hsub : c j ≤ c i := fun x hx => by
          have hmem : (⟨x, (hclast ▸ hc.monotone (Fin.le_last j)) hx⟩ : Qs) ∈ c' j := hx
          rw [← hEq] at hmem; exact hmem
        exact le_antisymm hlt.le hsub
      exact chain_length_le_subgroupHeight hc' (by ext ⟨x, _⟩; simp [c', hc0])
        (by ext ⟨x, _⟩; simp [c', hclast])
    · exact (subgroupHeight_le_of_injective Qs.subtype Subtype.val_injective ⊤).trans_eq
        (by congr 1; ext x; simp)
  rw [htop_Qs]
  have hker_le : subgroupHeight ((⊤ : Subgroup Qs) ⊓ ψ.ker) ≤
      if (t \ s).card ≤ 1 then 0 else 2 * (t \ s).card - 3 := by
    rw [top_inf_eq]
    have h2 : subgroupHeight ψ.ker ≤ subgroupHeight (⊤ : Subgroup ψ.ker) := by
      obtain ⟨c, hc, hc0, hclast⟩ := exists_chain_eq_subgroupHeight ψ.ker
      let c' : Fin (subgroupHeight ψ.ker + 1) → Subgroup ψ.ker := fun i => (c i).subgroupOf ψ.ker
      have hc' : StrictMono c' := fun i j hij => by
        have hlt := hc hij
        refine lt_of_le_of_ne (Subgroup.subgroupOf_mono ψ.ker hlt.le) fun hEq => hlt.ne ?_
        have hsub : c j ≤ c i := fun x hx => by
          have hmem : (⟨x, (hclast ▸ hc.monotone (Fin.le_last j)) hx⟩ : ψ.ker) ∈ c' j := hx
          rw [← hEq] at hmem; exact hmem
        exact le_antisymm hlt.le hsub
      exact chain_length_le_subgroupHeight hc' (by ext ⟨x, _⟩; simp [c', hc0])
        (by ext ⟨x, _⟩; simp [c', hclast])
    refine h2.trans ((subgroupHeight_le_of_injective φ hφ_inj ⊤).trans ?_)
    have hcard : Fintype.card (t \ s : Finset α) = (t \ s).card := Fintype.card_coe _
    simpa only [hcard] using
      subgroupHeight_perm_le (by rw [hcard]; exact hts26) ((⊤ : Subgroup ψ.ker).map φ)
  have hmap_h : subgroupHeight ((⊤ : Subgroup Qs).map ψ) ≤ subgroupHeight Qt :=
    subgroupHeight_le_of_le hmap_le
  dsimp only [Qs, Qt] at h1 htop_Qs hker_le hmap_h ⊢
  omega

/-- Induction for `depth_{A_n}(H)` (`1 ≤ k ≤ 26`, `5 ≤ |s|`, `2 k < n`). -/
private theorem subgroupDepth_alt_interval_induction {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (s : Finset α) (H : Subgroup (alternatingGroup α)),
      s.card + k = Fintype.card α → 1 ≤ k → k ≤ 26 → 5 ≤ s.card → 2 * k < Fintype.card α →
      pointwiseStabAlt (sᶜ : Finset α) ≤ H → H ≤ setwiseStabAlt (sᶜ : Finset α) →
      subgroupDepth H +
        subgroupHeight ((H.subgroupOf (setwiseStabAlt (sᶜ : Finset α))).map
          (restrictAltToCompl s)) ≤
      if k = 1 then 1 else 2 * k - 2 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro s H hsk hk1 hk26 hs5 h2k hlow hhigh
    suffices ∀ (d : ℕ) (H' : Subgroup (alternatingGroup α)), subgroupDepth H' = d →
        pointwiseStabAlt (sᶜ : Finset α) ≤ H' → H' ≤ setwiseStabAlt (sᶜ : Finset α) →
        subgroupDepth H' +
          subgroupHeight ((H'.subgroupOf (setwiseStabAlt (sᶜ : Finset α))).map
            (restrictAltToCompl s)) ≤
        if k = 1 then 1 else 2 * k - 2 from
      this (subgroupDepth H) H rfl hlow hhigh
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro H' hd hlow' hhigh'
      obtain ⟨c, hc, hc0, hclast⟩ := exists_chain_eq_subgroupDepth H'
      rcases Nat.eq_zero_or_pos (subgroupDepth H') with hd0 | hdpos
      · have hHtop : H' = ⊤ := (subgroupDepth_eq_zero_iff H').mp hd0
        exfalso
        have hstab_top : setwiseStabAlt (sᶜ : Finset α) = ⊤ := eq_top_iff.mpr (hHtop ▸ hhigh')
        obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty (show (sᶜ : Finset α) ≠ ∅ by
          intro he; have := Finset.card_add_card_compl s; rw [he, Finset.card_empty] at this; omega)
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        have hxa : x ≠ a := fun e => (Finset.mem_compl.mp hx) (e ▸ ha)
        have hxb : x ≠ b := fun e => (Finset.mem_compl.mp hx) (e ▸ hb)
        let g : alternatingGroup α := ⟨swap x b * swap x a, swap_mul_swap_mem_alt hxb hxa⟩
        have hgx : (g : Perm α) x ∈ (sᶜ : Finset α) :=
          (hstab_top ▸ trivial : g ∈ setwiseStabAlt _) x hx
        have hval : (g : Perm α) x = a := by
          simp [g, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hxa.symm hab]
        rw [hval] at hgx
        exact (Finset.mem_compl.mp hgx) ha
      · let M : Subgroup (alternatingGroup α) := c ⟨1, by omega⟩
        have hHM : H' < M := hc0 ▸ hc (show (0 : Fin _) < ⟨1, by omega⟩ by simp [Fin.lt_def])
        have hdM_lt : subgroupDepth M < d := hd ▸ subgroupDepth_lt_of_lt hHM
        have hdM : subgroupDepth H' ≤ subgroupDepth M + 1 := by
          let c' : Fin ((subgroupDepth H' - 1) + 1) → Subgroup (alternatingGroup α) :=
            fun i => c ⟨i.1 + 1, by omega⟩
          have hc' : StrictMono c' := fun i j hij =>
            hc (Fin.lt_def.mpr (Nat.succ_lt_succ hij))
          have hle : subgroupDepth H' - 1 ≤ subgroupDepth M :=
            chain_length_le_subgroupDepth hc' rfl (by
              change c ⟨subgroupDepth H' - 1 + 1, by omega⟩ = ⊤
              exact (congrArg c (Fin.ext (by dsimp [Fin.last]; omega))).trans hclast)
          omega
        by_cases hMstab : M ≤ setwiseStabAlt (sᶜ : Finset α)
        · have hQlt :
              (H'.subgroupOf (setwiseStabAlt (sᶜ : Finset α))).map (restrictAltToCompl s) <
              (M.subgroupOf (setwiseStabAlt (sᶜ : Finset α))).map (restrictAltToCompl s) := by
            refine lt_of_le_of_ne (Subgroup.map_mono (Subgroup.subgroupOf_mono _ hHM.le)) ?_
            intro hEq
            apply hHM.ne
            refine le_antisymm hHM.le fun g hgM => ?_
            have hmem : restrictAltToCompl s ⟨g, hMstab hgM⟩ ∈
                (H'.subgroupOf (setwiseStabAlt (sᶜ : Finset α))).map (restrictAltToCompl s) := by
              rw [hEq]; exact ⟨⟨g, hMstab hgM⟩, hgM, rfl⟩
            obtain ⟨⟨h, hhstab⟩, hhH, hhEq⟩ := hmem
            have hdiff : h⁻¹ * g ∈ pointwiseStabAlt (sᶜ : Finset α) := by
              have hkmem : ⟨h, hhstab⟩⁻¹ * ⟨g, hMstab hgM⟩ ∈ (restrictAltToCompl s).ker := by
                rw [MonoidHom.mem_ker, map_mul, map_inv, hhEq, inv_mul_cancel]
              rw [ker_restrictAltToCompl] at hkmem
              exact hkmem
            simpa using H'.mul_mem hhH (hlow' hdiff)
          have hQstep := subgroupHeight_lt_of_lt hQlt
          have hIH := ihd (subgroupDepth M) hdM_lt M rfl (hlow'.trans hHM.le) hMstab
          omega
        · let Mperm : Subgroup (Perm α) := M.map (alternatingGroup α).subtype
          have hAs_M : alternatingGroupOfSubset s ≤ Mperm := by
            rintro _ ⟨σ, hσ, rfl⟩
            refine ⟨alternatingGroup.ofSubtype s ⟨σ, hσ⟩, ?_, ?_⟩
            · apply hlow'.trans hHM.le
              rw [mem_pointwiseStabAlt_iff]
              intro x hx
              simp only [alternatingGroup.coe_ofSubtype]
              exact Perm.ofSubtype_apply_of_not_mem σ (Finset.mem_compl.mp hx)
            · simp [alternatingGroup.coe_ofSubtype]
          obtain ⟨x₀, hx₀⟩ := Finset.nonempty_of_ne_empty (show s ≠ ∅ by
            intro he; rw [he, Finset.card_empty] at hs5; omega)
          let t : Finset α := Finset.univ.filter fun y => ∃ g ∈ Mperm, g x₀ = y
          have hAt_M : alternatingGroupOfSubset t ≤ Mperm :=
            alternatingGroupOfSubset_le_orbit hs5 (by omega) hAs_M hx₀
          have hst : s ⊆ t := by
            intro y hy
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases hyx : y = x₀
            · exact ⟨1, Mperm.one_mem, hyx.symm⟩
            · obtain ⟨z, hz⟩ := Finset.one_lt_card.mp (by
                have h1 := Finset.card_erase_of_mem hx₀
                have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩)
                omega : 1 < (s.erase x₀ |>.erase y).card)
              have hz_in : z ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hz.1).2).2
              have hzx : z ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz.1).2).1
              have hzy : z ≠ y := (Finset.mem_erase.mp hz.1).1
              refine ⟨swap x₀ z * swap x₀ y, hAs_M ?_, ?_⟩
              · rw [mem_alternatingGroupOfSubset_iff]
                refine ⟨swap_mul_swap_mem_alt hzx.symm (Ne.symm hyx), ?_⟩
                intro w hw; by_contra hws
                have hw0 : w ≠ x₀ := fun e => hws (e ▸ hx₀)
                have hwy : w ≠ y := fun e => hws (e ▸ hy)
                have hwz : w ≠ z := fun e => hws (e ▸ hz_in)
                exact Perm.mem_support.mp hw (by
                  simp [Perm.mul_apply, swap_apply_of_ne_of_ne hw0 hwy,
                    swap_apply_of_ne_of_ne hw0 hwz])
              · simp [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hyx hzy.symm]
          have hM_stab_t : M ≤ setwiseStabAlt (tᶜ : Finset α) := by
            intro g hg x hxt
            rw [Finset.mem_compl] at hxt ⊢
            intro hgx
            obtain ⟨m, hm, hmx⟩ := (Finset.mem_filter.mp hgx).2
            apply hxt
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.1⁻¹ * m,
              Mperm.mul_mem (Mperm.inv_mem ⟨g, hg, rfl⟩) hm, ?_⟩
            simp [Perm.mul_apply, hmx]
          have hpt_M : pointwiseStabAlt (tᶜ : Finset α) ≤ M := by
            intro g hg
            have hmem : (g : Perm α) ∈ alternatingGroupOfSubset t := by
              rw [mem_alternatingGroupOfSubset_iff]
              refine ⟨g.2, ?_⟩
              intro x hx
              by_contra hxt
              exact Perm.mem_support.mp hx
                (mem_pointwiseStabAlt_iff.mp hg x (Finset.mem_compl.mpr hxt))
            obtain ⟨g', hg', hgg'⟩ := hAt_M hmem
            exact Subtype.ext hgg' ▸ hg'
          have hst_strict : s ≠ t := by
            intro hEq
            apply hMstab
            rw [hEq]
            exact hM_stab_t
          have hs_lt_t : s.card < t.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst, hst_strict⟩)
          let j := (tᶜ : Finset α).card
          have htj : t.card + j = Fintype.card α := Finset.card_add_card_compl t
          have hjk : j < k := by omega
          rcases Nat.eq_zero_or_pos j with hj0 | hjpos
          · have ht_univ : t = Finset.univ := by
              have htc : (tᶜ : Finset α) = ∅ := Finset.card_eq_zero.mp hj0
              rw [← compl_compl t, htc, Finset.compl_empty]
            have hMtop : M = ⊤ := by
              rw [eq_top_iff]; intro g _
              apply hpt_M
              rw [mem_pointwiseStabAlt_iff]
              intro x hx; rw [ht_univ, Finset.compl_univ] at hx
              exact (Finset.notMem_empty x hx).elim
            rw [hMtop, subgroupDepth_top] at hdM
            have hQH : subgroupHeight ((H'.subgroupOf _).map (restrictAltToCompl s)) ≤
                if k ≤ 1 then 0 else 2 * k - 3 := by
              have hsc : Fintype.card (sᶜ : Finset α) = k := by
                rw [Fintype.card_coe]; have := Finset.card_add_card_compl s; omega
              simpa only [hsc] using subgroupHeight_perm_le (by rw [hsc]; exact hk26)
                ((H'.subgroupOf (setwiseStabAlt (sᶜ : Finset α))).map (restrictAltToCompl s))
            split_ifs at hQH ⊢ <;> omega
          · have hIH := ihk j hjk t M htj hjpos (by omega) (by omega) (by omega) hpt_M hM_stab_t
            have hts_card : (t \ s).card = k - j := by
              rw [Finset.card_sdiff_of_subset hst]; omega
            have hsplit := subgroupHeight_restrictAlt_le_add hst (by omega) hhigh'
              (hHM.le.trans hM_stab_t)
            have hQmono :
                subgroupHeight ((H'.subgroupOf (setwiseStabAlt (tᶜ : Finset α))).map
                  (restrictAltToCompl t)) ≤
                subgroupHeight ((M.subgroupOf (setwiseStabAlt (tᶜ : Finset α))).map
                  (restrictAltToCompl t)) :=
              subgroupHeight_le_of_le (Subgroup.map_mono (Subgroup.subgroupOf_mono _ hHM.le))
            rw [hts_card] at hsplit
            split_ifs at hIH hsplit ⊢ <;> omega

/-- Interval subgroup-depth bound in `A_n`:
for `2 ≤ k ≤ 26`, `5 ≤ n - k`, `2 k < n`, and `|Δ| = k`, `depth_{A_n}((A_n)_{(Δ)}) ≤ 2 k - 2`
(and `≤ 1` for `k = 1`). -/
theorem subgroupDepth_pointwiseStabAlt_le {α : Type*} [Fintype α] [DecidableEq α]
    {Δ : Finset α} (h5 : 5 ≤ (Δᶜ : Finset α).card)
    (h2k : 2 * Δ.card < Fintype.card α) (hk1 : 1 ≤ Δ.card) (hk26 : Δ.card ≤ 26) :
    subgroupDepth (pointwiseStabAlt Δ) ≤ if Δ.card = 1 then 1 else 2 * Δ.card - 2 := by
  have hcompl : (Δᶜ : Finset α)ᶜ = Δ := compl_compl Δ
  have h := subgroupDepth_alt_interval_induction Δ.card (Δᶜ : Finset α) (pointwiseStabAlt Δ)
    (Finset.card_compl_add_card Δ) hk1 hk26 h5 h2k (by rw [hcompl]) (by
      rw [hcompl]; exact pointwiseStabAlt_le_setwiseStabAlt Δ)
  omega

/-- Restriction homomorphism `setwiseStabPerm s →* ℤˣ × Perm (sᶜ : Finset α)` sending `g` to
`(sign (g|_s), g|_{sᶜ})`, whose kernel is `alternatingGroupOfSubset s`. -/
private def restrictPermParityAndCompl {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    setwiseStabPerm s →* ℤˣ × Perm (sᶜ : Finset α) where
  toFun g := (Perm.sign (restrictPermHom s g), restrictComplPermHom s g)
  map_one' := by simp [map_one]
  map_mul' := fun a b => by simp [map_mul]

private theorem ker_restrictPermParityAndCompl {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) :
    (restrictPermParityAndCompl s).ker =
      (alternatingGroupOfSubset s).subgroupOf (setwiseStabPerm s) := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, restrictPermParityAndCompl,
    MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk_eq_one, mem_alternatingGroupOfSubset_iff]
  constructor
  · rintro ⟨hsign, hcompl⟩
    have hsupp : g.1.support ⊆ s := by
      intro x hx
      by_contra hxs
      have h1 := congrArg (fun p : Perm (sᶜ : Finset α) => (p ⟨x, Finset.mem_compl.mpr hxs⟩ : α))
        hcompl
      exact Perm.mem_support.mp hx
        (by simpa only [restrictComplPermHom_apply, Perm.coe_one, id_eq] using h1)
    have hgs : g.1 = Perm.ofSubtype (restrictPermHom s g) := by
      ext x
      by_cases hx : x ∈ s
      · rw [Perm.ofSubtype_apply_of_mem _ hx, restrictPermHom_apply]
      · rw [Perm.ofSubtype_apply_of_not_mem _ hx]
        by_contra hne
        exact hx (hsupp (Perm.mem_support.mpr hne))
    refine ⟨?_, hsupp⟩
    rw [Perm.mem_alternatingGroup, hgs, Perm.sign_ofSubtype]
    exact hsign
  · rintro ⟨hgA, hsupp⟩
    constructor
    · have hgs : g.1 = Perm.ofSubtype (restrictPermHom s g) := by
        ext x
        by_cases hx : x ∈ s
        · rw [Perm.ofSubtype_apply_of_mem _ hx, restrictPermHom_apply]
        · rw [Perm.ofSubtype_apply_of_not_mem _ hx]
          by_contra hne; exact hx (hsupp (Perm.mem_support.mpr hne))
      rw [← Perm.sign_ofSubtype, ← hgs]
      exact Perm.mem_alternatingGroup.mp hgA
    · ext ⟨x, hx⟩
      have hxs : x ∉ s := Finset.mem_compl.mp hx
      have hfix : g.1 x = x := by
        by_contra hne; exact hxs (hsupp (Perm.mem_support.mpr hne))
      simpa only [restrictComplPermHom_apply, Perm.coe_one, id_eq] using hfix

/-- Height of any subgroup of `ℤˣ × Perm β` (`|β| ≤ 26`) is bounded by `1 + chainLength(Perm β)`.
-/
private theorem subgroupHeight_units_prod_perm_le {β : Type*} [Fintype β]
    (h26 : Fintype.card β ≤ 26) (Q : Subgroup (ℤˣ × Perm β)) :
    subgroupHeight Q ≤ 1 + (if Fintype.card β ≤ 1 then 0 else 2 * Fintype.card β - 3) := by
  have h1 := subgroupHeight_le_ker_add_map (MonoidHom.snd ℤˣ (Perm β)) Q
  have hmap_le := subgroupHeight_perm_le h26 (Q.map (MonoidHom.snd ℤˣ (Perm β)))
  have hker_le : subgroupHeight (Q ⊓ (MonoidHom.snd ℤˣ (Perm β)).ker) ≤ 1 := by
    let φ : (Q ⊓ (MonoidHom.snd ℤˣ (Perm β)).ker : Subgroup _) →* ℤˣ :=
      (MonoidHom.fst ℤˣ (Perm β)).comp (Subgroup.subtype _)
    have hφ_inj : Function.Injective φ := by
      intro a b hEq
      apply Subtype.ext; apply Prod.ext hEq
      have ha : a.1.2 = 1 := a.2.2
      have hb : b.1.2 = 1 := b.2.2
      exact ha.trans hb.symm
    let K : Subgroup (ℤˣ × Perm β) := Q ⊓ (MonoidHom.snd ℤˣ (Perm β)).ker
    have h2 : subgroupHeight K ≤ subgroupHeight (⊤ : Subgroup K) := by
      classical
      obtain ⟨c, hc, hc0, hclast⟩ := exists_chain_eq_subgroupHeight K
      let c' : Fin (subgroupHeight K + 1) → Subgroup K := fun i => (c i).subgroupOf K
      have hc' : StrictMono c' := fun i j hij => by
        have hlt := hc hij
        refine lt_of_le_of_ne (Subgroup.subgroupOf_mono K hlt.le) fun hEq => hlt.ne ?_
        have hsub : c j ≤ c i := fun x hx => by
          have hmem : (⟨x, (hclast ▸ hc.monotone (Fin.le_last j)) hx⟩ : K) ∈ c' j := hx
          rw [← hEq] at hmem; exact hmem
        exact le_antisymm hlt.le hsub
      exact chain_length_le_subgroupHeight hc' (by ext ⟨x, _⟩; simp [c', hc0])
        (by ext ⟨x, _⟩; simp [c', hclast])
    have h3 : subgroupHeight ((⊤ : Subgroup _).map φ) ≤ 1 := by
      obtain ⟨c, hc, hc0, _⟩ := exists_chain_eq_subgroupHeight ((⊤ : Subgroup _).map φ)
      by_contra hgt
      have h2' : 2 ≤ subgroupHeight ((⊤ : Subgroup _).map φ) := by omega
      have h01 : (c 0 : Set ℤˣ).ncard < (c ⟨1, by omega⟩ : Set ℤˣ).ncard :=
        Set.ncard_lt_ncard (hc (by simp [Fin.lt_def])) (Set.toFinite _)
      have h12 : (c ⟨1, by omega⟩ : Set ℤˣ).ncard < (c ⟨2, by omega⟩ : Set ℤˣ).ncard :=
        Set.ncard_lt_ncard (hc (by simp [Fin.lt_def])) (Set.toFinite _)
      have hbot : (c 0 : Set ℤˣ).ncard = 1 := by rw [hc0]; simp
      have hle2 : (c ⟨2, by omega⟩ : Set ℤˣ).ncard ≤ 2 := by
        have := Set.ncard_le_ncard (Set.subset_univ (c ⟨2, by omega⟩ : Set ℤˣ))
        simpa [Set.ncard_univ] using this
      omega
    exact h2.trans ((subgroupHeight_le_of_injective φ hφ_inj ⊤).trans h3)
  omega

/-- Induction for `depth_{S_n}(H)` (`1 ≤ k ≤ 26`, `5 ≤ |s|`, `2 k < n`). -/
private theorem subgroupDepth_perm_interval_induction {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (s : Finset α) (H : Subgroup (Perm α)),
      s.card + k = Fintype.card α → 1 ≤ k → k ≤ 26 → 5 ≤ s.card → 2 * k < Fintype.card α →
      alternatingGroupOfSubset s ≤ H → H ≤ setwiseStabPerm s →
      subgroupDepth H +
        subgroupHeight ((H.subgroupOf (setwiseStabPerm s)).map
          (restrictPermParityAndCompl s)) ≤ 2 * k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro s H hsk hk1 hk26 hs5 h2k hlow hhigh
    suffices ∀ (d : ℕ) (H' : Subgroup (Perm α)), subgroupDepth H' = d →
        alternatingGroupOfSubset s ≤ H' → H' ≤ setwiseStabPerm s →
        subgroupDepth H' +
          subgroupHeight ((H'.subgroupOf (setwiseStabPerm s)).map
            (restrictPermParityAndCompl s)) ≤ 2 * k from
      this (subgroupDepth H) H rfl hlow hhigh
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro H' hd hlow' hhigh'
      obtain ⟨c, hc, hc0, hclast⟩ := exists_chain_eq_subgroupDepth H'
      rcases Nat.eq_zero_or_pos (subgroupDepth H') with hd0 | hdpos
      · have hHtop : H' = ⊤ := (subgroupDepth_eq_zero_iff H').mp hd0
        exfalso
        have hstab_top : setwiseStabPerm s = ⊤ := eq_top_iff.mpr (hHtop ▸ hhigh')
        obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty (show (sᶜ : Finset α) ≠ ∅ by
          intro he; have := Finset.card_add_card_compl s; rw [he, Finset.card_empty] at this; omega)
        obtain ⟨a, ha⟩ := Finset.nonempty_of_ne_empty (show s ≠ ∅ by
          intro he; rw [he, Finset.card_empty] at hs5; omega)
        have hax : a ≠ x := fun e => (Finset.mem_compl.mp hx) (e ▸ ha)
        have hmem : swap a x a ∈ s := (hstab_top ▸ trivial : swap a x ∈ setwiseStabPerm s) a ha
        rw [swap_apply_left] at hmem
        exact (Finset.mem_compl.mp hx) hmem
      · let M : Subgroup (Perm α) := c ⟨1, by omega⟩
        have hHM : H' < M := hc0 ▸ hc (show (0 : Fin _) < ⟨1, by omega⟩ by simp [Fin.lt_def])
        have hdM_lt : subgroupDepth M < d := hd ▸ subgroupDepth_lt_of_lt hHM
        have hdM : subgroupDepth H' ≤ subgroupDepth M + 1 := by
          let c' : Fin ((subgroupDepth H' - 1) + 1) → Subgroup (Perm α) :=
            fun i => c ⟨i.1 + 1, by omega⟩
          have hc' : StrictMono c' := fun i j hij =>
            hc (Fin.lt_def.mpr (Nat.succ_lt_succ hij))
          have hle : subgroupDepth H' - 1 ≤ subgroupDepth M :=
            chain_length_le_subgroupDepth hc' rfl (by
              change c ⟨subgroupDepth H' - 1 + 1, by omega⟩ = ⊤
              exact (congrArg c (Fin.ext (by dsimp [Fin.last]; omega))).trans hclast)
          omega
        by_cases hMstab : M ≤ setwiseStabPerm s
        · have hQlt :
              (H'.subgroupOf (setwiseStabPerm s)).map (restrictPermParityAndCompl s) <
              (M.subgroupOf (setwiseStabPerm s)).map (restrictPermParityAndCompl s) := by
            refine lt_of_le_of_ne (Subgroup.map_mono (Subgroup.subgroupOf_mono _ hHM.le)) ?_
            intro hEq
            apply hHM.ne
            refine le_antisymm hHM.le fun g hgM => ?_
            have hmem : restrictPermParityAndCompl s ⟨g, hMstab hgM⟩ ∈
                (H'.subgroupOf (setwiseStabPerm s)).map (restrictPermParityAndCompl s) := by
              rw [hEq]; exact ⟨⟨g, hMstab hgM⟩, hgM, rfl⟩
            obtain ⟨⟨h, hhstab⟩, hhH, hhEq⟩ := hmem
            have hdiff : h⁻¹ * g ∈ alternatingGroupOfSubset s := by
              have hkmem :
                  ⟨h, hhstab⟩⁻¹ * ⟨g, hMstab hgM⟩ ∈ (restrictPermParityAndCompl s).ker := by
                rw [MonoidHom.mem_ker, map_mul, map_inv, hhEq, inv_mul_cancel]
              rw [ker_restrictPermParityAndCompl] at hkmem
              exact hkmem
            simpa using H'.mul_mem hhH (hlow' hdiff)
          have hQstep := subgroupHeight_lt_of_lt hQlt
          have hIH := ihd (subgroupDepth M) hdM_lt M rfl (hlow'.trans hHM.le) hMstab
          omega
        · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_of_ne_empty (show s ≠ ∅ by
            intro he; rw [he, Finset.card_empty] at hs5; omega)
          let t : Finset α := Finset.univ.filter fun y => ∃ g ∈ M, g x₀ = y
          have hAt_M : alternatingGroupOfSubset t ≤ M :=
            alternatingGroupOfSubset_le_orbit hs5 (by omega) (hlow'.trans hHM.le) hx₀
          have hst : s ⊆ t := by
            intro y hy
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases hyx : y = x₀
            · exact ⟨1, M.one_mem, hyx.symm⟩
            · obtain ⟨z, hz⟩ := Finset.one_lt_card.mp (by
                have h1 := Finset.card_erase_of_mem hx₀
                have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩)
                omega : 1 < (s.erase x₀ |>.erase y).card)
              have hz_in : z ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hz.1).2).2
              have hzx : z ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz.1).2).1
              have hzy : z ≠ y := (Finset.mem_erase.mp hz.1).1
              refine ⟨swap x₀ z * swap x₀ y, (hlow'.trans hHM.le) ?_, ?_⟩
              · rw [mem_alternatingGroupOfSubset_iff]
                refine ⟨swap_mul_swap_mem_alt hzx.symm (Ne.symm hyx), ?_⟩
                intro w hw; by_contra hws
                have hw0 : w ≠ x₀ := fun e => hws (e ▸ hx₀)
                have hwy : w ≠ y := fun e => hws (e ▸ hy)
                have hwz : w ≠ z := fun e => hws (e ▸ hz_in)
                exact Perm.mem_support.mp hw (by
                  simp [Perm.mul_apply, swap_apply_of_ne_of_ne hw0 hwy,
                    swap_apply_of_ne_of_ne hw0 hwz])
              · simp [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hyx hzy.symm]
          have hM_stab_t : M ≤ setwiseStabPerm t := by
            intro g hg x hxt
            obtain ⟨m, hm, hmx⟩ := (Finset.mem_filter.mp hxt).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g * m, M.mul_mem hg hm, by
              simp [Perm.mul_apply, hmx]⟩
          have hst_strict : s ≠ t := fun hEq => hMstab (hEq ▸ hM_stab_t)
          have hs_lt_t : s.card < t.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst, hst_strict⟩)
          let j := (tᶜ : Finset α).card
          have htj : t.card + j = Fintype.card α := Finset.card_add_card_compl t
          have hjk : j < k := by omega
          rcases Nat.eq_zero_or_pos j with hj0 | hjpos
          · have ht_univ : t = Finset.univ := by
              have htc : (tᶜ : Finset α) = ∅ := Finset.card_eq_zero.mp hj0
              rw [← compl_compl t, htc, Finset.compl_empty]
            have hA_le_M : alternatingGroup α ≤ M := by
              intro g hg
              apply hAt_M
              rw [mem_alternatingGroupOfSubset_iff]
              exact ⟨hg, by rw [ht_univ]; exact Finset.subset_univ _⟩
            by_cases hMtop : M = ⊤
            · rw [hMtop, subgroupDepth_top] at hdM
              have hsc : Fintype.card (sᶜ : Finset α) = k := by
                rw [Fintype.card_coe]; have := Finset.card_add_card_compl s; omega
              have hQH := subgroupHeight_units_prod_perm_le (by rw [hsc]; exact hk26)
                ((H'.subgroupOf (setwiseStabPerm s)).map (restrictPermParityAndCompl s))
              rw [hsc] at hQH
              split_ifs at hQH <;> omega
            · have hM_eq_A : M = alternatingGroup α := by
                have hidx := Subgroup.index_dvd_of_le hA_le_M
                have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
                rw [alternatingGroup.index_eq_two] at hidx
                rcases (Nat.dvd_prime Nat.prime_two).mp hidx with h1 | h2
                · exact absurd (Subgroup.index_eq_one.mp h1) hMtop
                · exact Perm.eq_alternatingGroup_of_index_eq_two h2
              have hdM1 : subgroupDepth M ≤ 1 := by
                obtain ⟨cA, hcA, hcA0, _⟩ := exists_chain_eq_subgroupDepth M
                by_contra hgt
                have h2 : 2 ≤ subgroupDepth M := by omega
                have hlt1 : M < cA ⟨1, by omega⟩ := by
                  have h01 : cA 0 < cA ⟨1, by omega⟩ := hcA (Fin.lt_def.mpr (by dsimp; omega))
                  rwa [hcA0] at h01
                have hlt2 : cA ⟨1, by omega⟩ < cA ⟨2, by omega⟩ :=
                  hcA (Fin.lt_def.mpr (by dsimp; omega))
                have htop1 : cA ⟨1, by omega⟩ = ⊤ := by
                  have hAle : alternatingGroup α ≤ cA ⟨1, by omega⟩ :=
                    hM_eq_A.symm.le.trans hlt1.le
                  have hAne : alternatingGroup α ≠ cA ⟨1, by omega⟩ :=
                    fun e => hlt1.ne (hM_eq_A.trans e)
                  have hidx := Subgroup.index_dvd_of_le hAle
                  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
                  rw [alternatingGroup.index_eq_two] at hidx
                  rcases (Nat.dvd_prime Nat.prime_two).mp hidx with h1 | h2
                  · exact Subgroup.index_eq_one.mp h1
                  · exfalso; exact hAne (Perm.eq_alternatingGroup_of_index_eq_two h2).symm
                rw [htop1] at hlt2
                exact not_lt_of_ge le_top hlt2
              have hH_le_A : H' ≤ alternatingGroup α := hHM.le.trans hM_eq_A.le
              let Qs := (H'.subgroupOf (setwiseStabPerm s)).map (restrictPermParityAndCompl s)
              have hsnd_inj :
                  Function.Injective
                    ((MonoidHom.snd ℤˣ (Perm (sᶜ : Finset α))).comp Qs.subtype) := by
                intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
                have hEq' : a.2 = b.2 := hEq
                apply Subtype.ext; apply Prod.ext _ hEq'
                obtain ⟨⟨ga, hgas⟩, hgaH, hgaEq⟩ := ha
                obtain ⟨⟨gb, hgbs⟩, hgbH, hgbEq⟩ := hb
                have hpa : a.1 = Perm.sign (restrictComplPermHom s ⟨ga, hgas⟩) := by
                  have h1 : a.1 = Perm.sign (restrictPermHom s ⟨ga, hgas⟩) :=
                    congrArg Prod.fst hgaEq.symm
                  have h2 : Perm.sign ga = Perm.sign (restrictPermHom s ⟨ga, hgas⟩) *
                      Perm.sign (restrictComplPermHom s ⟨ga, hgas⟩) := by
                    have heq := (setwiseStabPermEquivProd s).symm_apply_apply ⟨ga, hgas⟩
                    have hga_eq : ga = Perm.ofSubtype (restrictPermHom s ⟨ga, hgas⟩) *
                        Perm.ofSubtype (restrictComplPermHom s ⟨ga, hgas⟩) :=
                      (congrArg Subtype.val heq).symm
                    conv_lhs => rw [hga_eq]
                    rw [map_mul, Perm.sign_ofSubtype, Perm.sign_ofSubtype]
                  have hsign1 : Perm.sign ga = 1 := Perm.mem_alternatingGroup.mp (hH_le_A hgaH)
                  rw [hsign1] at h2
                  have hmul : Perm.sign (restrictPermHom s ⟨ga, hgas⟩) =
                      (Perm.sign (restrictComplPermHom s ⟨ga, hgas⟩))⁻¹ :=
                    eq_inv_of_mul_eq_one_left h2.symm
                  rw [h1, hmul]
                  exact Int.units_inv_eq_self _
                have hpb : b.1 = Perm.sign (restrictComplPermHom s ⟨gb, hgbs⟩) := by
                  have h1 : b.1 = Perm.sign (restrictPermHom s ⟨gb, hgbs⟩) :=
                    congrArg Prod.fst hgbEq.symm
                  have h2 : Perm.sign gb = Perm.sign (restrictPermHom s ⟨gb, hgbs⟩) *
                      Perm.sign (restrictComplPermHom s ⟨gb, hgbs⟩) := by
                    have heq := (setwiseStabPermEquivProd s).symm_apply_apply ⟨gb, hgbs⟩
                    have hgb_eq : gb = Perm.ofSubtype (restrictPermHom s ⟨gb, hgbs⟩) *
                        Perm.ofSubtype (restrictComplPermHom s ⟨gb, hgbs⟩) :=
                      (congrArg Subtype.val heq).symm
                    conv_lhs => rw [hgb_eq]
                    rw [map_mul, Perm.sign_ofSubtype, Perm.sign_ofSubtype]
                  have hsign1 : Perm.sign gb = 1 := Perm.mem_alternatingGroup.mp (hH_le_A hgbH)
                  rw [hsign1] at h2
                  have hmul : Perm.sign (restrictPermHom s ⟨gb, hgbs⟩) =
                      (Perm.sign (restrictComplPermHom s ⟨gb, hgbs⟩))⁻¹ :=
                    eq_inv_of_mul_eq_one_left h2.symm
                  rw [h1, hmul]
                  exact Int.units_inv_eq_self _
                have ha2 : a.2 = restrictComplPermHom s ⟨ga, hgas⟩ := congrArg Prod.snd hgaEq.symm
                have hb2 : b.2 = restrictComplPermHom s ⟨gb, hgbs⟩ := congrArg Prod.snd hgbEq.symm
                rw [hpa, hpb, ← ha2, ← hb2, hEq']
              have hQH : subgroupHeight Qs ≤ if k ≤ 1 then 0 else 2 * k - 3 := by
                have htop_Qs : subgroupHeight Qs ≤ subgroupHeight (⊤ : Subgroup Qs) := by
                  obtain ⟨cQ, hcQ, hcQ0, hcQlast⟩ := exists_chain_eq_subgroupHeight Qs
                  let cQ' : Fin (subgroupHeight Qs + 1) → Subgroup Qs :=
                    fun i => (cQ i).subgroupOf Qs
                  have hcQ' : StrictMono cQ' := fun i j hij => by
                    have hlt := hcQ hij
                    refine lt_of_le_of_ne (Subgroup.subgroupOf_mono Qs hlt.le) fun hEq => hlt.ne ?_
                    have hsub : cQ j ≤ cQ i := fun x hx => by
                      have hmem :
                          (⟨x, (hcQlast ▸ hcQ.monotone (Fin.le_last j)) hx⟩ : Qs) ∈ cQ' j := hx
                      rw [← hEq] at hmem; exact hmem
                    exact le_antisymm hlt.le hsub
                  exact chain_length_le_subgroupHeight hcQ' (by ext ⟨x, _⟩; simp [cQ', hcQ0])
                    (by ext ⟨x, _⟩; simp [cQ', hcQlast])
                have hsc : Fintype.card (sᶜ : Finset α) = k := by
                  rw [Fintype.card_coe]; have := Finset.card_add_card_compl s; omega
                let R := (⊤ : Subgroup Qs).map
                  ((MonoidHom.snd ℤˣ (Perm (sᶜ : Finset α))).comp Qs.subtype)
                have hR : subgroupHeight R ≤ if k ≤ 1 then 0 else 2 * k - 3 := by
                  have h1 := subgroupHeight_perm_le (by rw [hsc]; exact hk26) R
                  rwa [hsc] at h1
                exact htop_Qs.trans ((subgroupHeight_le_of_injective _ hsnd_inj ⊤).trans hR)
              dsimp only [Qs] at hQH
              split_ifs at hQH <;> omega
          · have hIH := ihk j hjk t M htj hjpos (by omega) (by omega) (by omega) hAt_M hM_stab_t
            let Qs := (H'.subgroupOf (setwiseStabPerm s)).map (restrictPermParityAndCompl s)
            let Qt := (M.subgroupOf (setwiseStabPerm t)).map (restrictPermParityAndCompl t)
            have hts_card : (t \ s).card = k - j := by
              rw [Finset.card_sdiff_of_subset hst]; omega
            have hsplit : subgroupHeight Qs ≤
                (if (t \ s).card ≤ 1 then 0 else 2 * (t \ s).card - 3) + subgroupHeight Qt := by
              have hrep : ∀ p : Qs, ∃ (g : H') (hg : g.1 ∈ setwiseStabPerm s),
                  restrictPermParityAndCompl s ⟨g.1, hg⟩ = p.1 := by
                rintro ⟨p, ⟨g, hgH, rfl⟩⟩
                exact ⟨⟨g.1, hgH⟩, g.2, rfl⟩
              have hfun_wd : ∀ (p : Qs) (g₁ g₂ : H') (h₁ : g₁.1 ∈ setwiseStabPerm s)
                  (h₂ : g₂.1 ∈ setwiseStabPerm s),
                  restrictPermParityAndCompl s ⟨g₁.1, h₁⟩ = p.1 →
                  restrictPermParityAndCompl s ⟨g₂.1, h₂⟩ = p.1 →
                  restrictPermParityAndCompl t ⟨g₁.1, hM_stab_t (hHM.le g₁.2)⟩ =
                  restrictPermParityAndCompl t ⟨g₂.1, hM_stab_t (hHM.le g₂.2)⟩ := by
                intro p g₁ g₂ h₁ h₂ he₁ he₂
                have hdiff : restrictPermParityAndCompl s (⟨g₁.1, h₁⟩⁻¹ * ⟨g₂.1, h₂⟩) = 1 := by
                  rw [map_mul, map_inv, he₁, he₂, inv_mul_cancel]
                have hk : (⟨g₁.1, h₁⟩⁻¹ * ⟨g₂.1, h₂⟩ : setwiseStabPerm s) ∈
                    (restrictPermParityAndCompl s).ker := hdiff
                rw [ker_restrictPermParityAndCompl] at hk
                have hkt : (⟨g₁.1, hM_stab_t (hHM.le g₁.2)⟩⁻¹ * ⟨g₂.1, hM_stab_t (hHM.le g₂.2)⟩ :
                    setwiseStabPerm t) ∈ (restrictPermParityAndCompl t).ker := by
                  rw [ker_restrictPermParityAndCompl]
                  exact mem_alternatingGroupOfSubset_iff.mpr
                    ⟨(mem_alternatingGroupOfSubset_iff.mp hk).1,
                      (mem_alternatingGroupOfSubset_iff.mp hk).2.trans hst⟩
                have h1' : (restrictPermParityAndCompl t ⟨g₁.1, hM_stab_t (hHM.le g₁.2)⟩)⁻¹ *
                    restrictPermParityAndCompl t ⟨g₂.1, hM_stab_t (hHM.le g₂.2)⟩ = 1 := by
                  rw [← map_inv, ← map_mul]; exact hkt
                exact inv_mul_eq_one.mp h1'
              let ψ : Qs →* ℤˣ × Perm (tᶜ : Finset α) :=
                { toFun := fun p =>
                    restrictPermParityAndCompl t
                      ⟨(hrep p).choose.1, hM_stab_t (hHM.le (hrep p).choose.2)⟩
                  map_one' := by
                    have := hfun_wd 1 (hrep 1).choose 1 (hrep 1).choose_spec.1
                      (setwiseStabPerm s).one_mem (hrep 1).choose_spec.2 (map_one _)
                    exact this.trans (map_one _)
                  map_mul' := fun p q => by
                    have hmul_eq : restrictPermParityAndCompl s
                        ⟨((hrep p).choose * (hrep q).choose : H').1,
                          (setwiseStabPerm s).mul_mem (hrep p).choose_spec.1
                            (hrep q).choose_spec.1⟩ =
                        (p * q).1 := by
                      change restrictPermParityAndCompl s
                        (⟨(hrep p).choose.1, (hrep p).choose_spec.1⟩ *
                          ⟨(hrep q).choose.1, (hrep q).choose_spec.1⟩) = p.1 * q.1
                      rw [map_mul, (hrep p).choose_spec.2, (hrep q).choose_spec.2]
                    have := hfun_wd (p * q) (hrep (p * q)).choose
                      ((hrep p).choose * (hrep q).choose)
                      (hrep (p * q)).choose_spec.1
                      ((setwiseStabPerm s).mul_mem (hrep p).choose_spec.1 (hrep q).choose_spec.1)
                      (hrep (p * q)).choose_spec.2 hmul_eq
                    exact this.trans
                      (map_mul (restrictPermParityAndCompl t)
                        ⟨(hrep p).choose.1, hM_stab_t (hHM.le (hrep p).choose.2)⟩
                        ⟨(hrep q).choose.1, hM_stab_t (hHM.le (hrep q).choose.2)⟩) }
              have hmap_le : (⊤ : Subgroup Qs).map ψ ≤ Qt := by
                rintro _ ⟨p, -, rfl⟩
                exact ⟨⟨(hrep p).choose.1, hM_stab_t (hHM.le (hrep p).choose.2)⟩,
                  hHM.le (hrep p).choose.2, rfl⟩
              have hker_pres : ∀ p : ψ.ker, ∀ x : α, x ∈ t \ s → (hrep p.1).choose.1 x ∈ t \ s := by
                intro p x hx
                have hg_s : (hrep p.1).choose.1 ∈ setwiseStabPerm s := (hrep p.1).choose_spec.1
                have hg_t : (hrep p.1).choose.1 ∈ setwiseStabPerm t :=
                  hM_stab_t (hHM.le (hrep p.1).choose.2)
                exact Finset.mem_sdiff.mpr ⟨hg_t x (Finset.mem_sdiff.mp hx).1,
                  fun hmem => (Finset.mem_sdiff.mp hx).2
                    ((mem_setwiseStabPerm_iff_compl.mp hg_s x).mp hmem)⟩
              let φ : ψ.ker →* Perm (t \ s : Finset α) :=
                { toFun := fun p => Perm.subtypePerm (hrep p.1).choose.1 (fun x => by
                    constructor
                    · intro hgx
                      have hg_s := (hrep p.1).choose_spec.1
                      have hg_t := hM_stab_t (hHM.le (hrep p.1).choose.2)
                      exact Finset.mem_sdiff.mpr
                        ⟨(mem_setwiseStabPerm_iff_compl.mp hg_t x).mp (Finset.mem_sdiff.mp hgx).1,
                          fun hmem => (Finset.mem_sdiff.mp hgx).2 (hg_s x hmem)⟩
                    · exact hker_pres p x)
                  map_one' := by
                    ext ⟨x, hx⟩
                    have h1 : (hrep 1).choose.1 ∈ alternatingGroupOfSubset s := by
                      have hk : ⟨(hrep 1).choose.1, (hrep 1).choose_spec.1⟩ ∈
                          (restrictPermParityAndCompl s).ker := (hrep 1).choose_spec.2
                      rw [ker_restrictPermParityAndCompl] at hk; exact hk
                    have hfix : (hrep 1).choose.1 x = x := by
                      by_contra hne
                      exact (Finset.mem_sdiff.mp hx).2 ((mem_alternatingGroupOfSubset_iff.mp h1).2
                        (Perm.mem_support.mpr hne))
                    simpa [Perm.subtypePerm_apply] using hfix
                  map_mul' := fun p q => by
                    ext ⟨x, hx⟩
                    have hmul_eq : restrictPermParityAndCompl s
                        ⟨((hrep p.1).choose * (hrep q.1).choose : H').1,
                          (setwiseStabPerm s).mul_mem (hrep p.1).choose_spec.1
                            (hrep q.1).choose_spec.1⟩ = (p.1 * q.1).1 := by
                      change restrictPermParityAndCompl s
                        (⟨(hrep p.1).choose.1, (hrep p.1).choose_spec.1⟩ *
                          ⟨(hrep q.1).choose.1, (hrep q.1).choose_spec.1⟩) = p.1.1 * q.1.1
                      rw [map_mul, (hrep p.1).choose_spec.2, (hrep q.1).choose_spec.2]
                    have hdiff : (hrep (p.1 * q.1)).choose.1⁻¹ *
                        ((hrep p.1).choose.1 * (hrep q.1).choose.1) ∈
                        alternatingGroupOfSubset s := by
                      have hk : (⟨(hrep (p.1 * q.1)).choose.1, (hrep (p.1 * q.1)).choose_spec.1⟩⁻¹ *
                          (⟨(hrep p.1).choose.1, (hrep p.1).choose_spec.1⟩ *
                            ⟨(hrep q.1).choose.1, (hrep q.1).choose_spec.1⟩) : setwiseStabPerm s) ∈
                          (restrictPermParityAndCompl s).ker := by
                        rw [MonoidHom.mem_ker, map_mul, map_inv, (hrep (p.1 * q.1)).choose_spec.2,
                          show restrictPermParityAndCompl s (⟨_, _⟩ * ⟨_, _⟩) = (p.1 * q.1).1
                            from hmul_eq,
                          inv_mul_cancel]
                      rw [ker_restrictPermParityAndCompl] at hk; exact hk
                    have hfix : ((hrep (p.1 * q.1)).choose.1⁻¹ *
                        ((hrep p.1).choose.1 * (hrep q.1).choose.1)) x = x := by
                      by_contra hne
                      exact (Finset.mem_sdiff.mp hx).2
                        ((mem_alternatingGroupOfSubset_iff.mp hdiff).2 (Perm.mem_support.mpr hne))
                    have heq : (hrep (p.1 * q.1)).choose.1 x =
                        (hrep p.1).choose.1 ((hrep q.1).choose.1 x) := by
                      have := congrArg (hrep (p.1 * q.1)).choose.1 hfix
                      simpa [Perm.mul_apply] using this.symm
                    change (hrep (p.1 * q.1)).choose.1 x =
                      (hrep p.1).choose.1 ((hrep q.1).choose.1 x)
                    exact heq }
              have hφ_inj : Function.Injective φ := by
                intro a b hEq
                have hdiff_ker : (a⁻¹ * b : ψ.ker) ∈ φ.ker := by
                  rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
                suffices ∀ p : ψ.ker, φ p = 1 → p = 1 by
                  exact inv_mul_eq_one.mp (this (a⁻¹ * b) hdiff_ker)
                intro p hp1
                apply Subtype.ext; apply Subtype.ext
                rw [← (hrep p.1).choose_spec.2]
                change restrictPermParityAndCompl s
                  ⟨(hrep p.1).choose.1, (hrep p.1).choose_spec.1⟩ = 1
                rw [← MonoidHom.mem_ker, ker_restrictPermParityAndCompl]
                have hpt : (hrep p.1).choose.1 ∈ alternatingGroupOfSubset t := by
                  have hk : ⟨(hrep p.1).choose.1, hM_stab_t (hHM.le (hrep p.1).choose.2)⟩ ∈
                      (restrictPermParityAndCompl t).ker := MonoidHom.mem_ker.mp p.2
                  rw [ker_restrictPermParityAndCompl] at hk; exact hk
                rw [mem_alternatingGroupOfSubset_iff] at hpt
                rw [Subgroup.mem_subgroupOf, mem_alternatingGroupOfSubset_iff]
                refine ⟨hpt.1, fun x hx => ?_⟩
                have hxt : x ∈ t := hpt.2 hx
                by_contra hxs
                have hts : x ∈ t \ s := Finset.mem_sdiff.mpr ⟨hxt, hxs⟩
                have hfix := congrArg (fun q : Perm (t \ s : Finset α) => (q ⟨x, hts⟩ : α)) hp1
                exact Perm.mem_support.mp hx (by simpa [φ, Perm.subtypePerm_apply] using hfix)
              have h1 := subgroupHeight_le_ker_add_map ψ (⊤ : Subgroup Qs)
              have htop_Qs : subgroupHeight Qs = subgroupHeight (⊤ : Subgroup Qs) := by
                refine le_antisymm ?_ ?_
                · obtain ⟨cQ, hcQ, hcQ0, hcQlast⟩ := exists_chain_eq_subgroupHeight Qs
                  let cQ' : Fin (subgroupHeight Qs + 1) → Subgroup Qs :=
                    fun i => (cQ i).subgroupOf Qs
                  have hcQ' : StrictMono cQ' := fun i j hij => by
                    have hlt := hcQ hij
                    refine lt_of_le_of_ne (Subgroup.subgroupOf_mono Qs hlt.le) fun hEq => hlt.ne ?_
                    have hsub : cQ j ≤ cQ i := fun x hx => by
                      have hmem :
                          (⟨x, (hcQlast ▸ hcQ.monotone (Fin.le_last j)) hx⟩ : Qs) ∈ cQ' j := hx
                      rw [← hEq] at hmem; exact hmem
                    exact le_antisymm hlt.le hsub
                  exact chain_length_le_subgroupHeight hcQ' (by ext ⟨x, _⟩; simp [cQ', hcQ0])
                    (by ext ⟨x, _⟩; simp [cQ', hcQlast])
                · exact (subgroupHeight_le_of_injective Qs.subtype Subtype.val_injective ⊤).trans_eq
                    (by congr 1; ext x; simp)
              rw [htop_Qs]
              have hker_le : subgroupHeight ((⊤ : Subgroup Qs) ⊓ ψ.ker) ≤
                  if (t \ s).card ≤ 1 then 0 else 2 * (t \ s).card - 3 := by
                rw [top_inf_eq]
                have h2 : subgroupHeight ψ.ker ≤ subgroupHeight (⊤ : Subgroup ψ.ker) := by
                  obtain ⟨cK, hcK, hcK0, hcKlast⟩ := exists_chain_eq_subgroupHeight ψ.ker
                  let cK' : Fin (subgroupHeight ψ.ker + 1) → Subgroup ψ.ker :=
                    fun i => (cK i).subgroupOf ψ.ker
                  have hcK' : StrictMono cK' := fun i j hij => by
                    have hlt := hcK hij
                    refine lt_of_le_of_ne
                      (Subgroup.subgroupOf_mono ψ.ker hlt.le) fun hEq => hlt.ne ?_
                    have hsub : cK j ≤ cK i := fun x hx => by
                      have hmem :
                          (⟨x, (hcKlast ▸ hcK.monotone (Fin.le_last j)) hx⟩ : ψ.ker) ∈ cK' j := hx
                      rw [← hEq] at hmem; exact hmem
                    exact le_antisymm hlt.le hsub
                  exact chain_length_le_subgroupHeight hcK' (by ext ⟨x, _⟩; simp [cK', hcK0])
                    (by ext ⟨x, _⟩; simp [cK', hcKlast])
                refine h2.trans ((subgroupHeight_le_of_injective φ hφ_inj ⊤).trans ?_)
                have hcard : Fintype.card (t \ s : Finset α) = (t \ s).card := Fintype.card_coe _
                simpa only [hcard] using
                  subgroupHeight_perm_le (by rw [hcard]; omega) ((⊤ : Subgroup ψ.ker).map φ)
              have hmap_h := subgroupHeight_le_of_le hmap_le
              omega
            have hQmono :
                subgroupHeight ((H'.subgroupOf (setwiseStabPerm t)).map
                  (restrictPermParityAndCompl t)) ≤
                subgroupHeight ((M.subgroupOf (setwiseStabPerm t)).map
                  (restrictPermParityAndCompl t)) :=
              subgroupHeight_le_of_le (Subgroup.map_mono (Subgroup.subgroupOf_mono _ hHM.le))
            rw [hts_card] at hsplit
            dsimp only [Qs, Qt] at hsplit
            split_ifs at hsplit <;> omega

/-- Interval subgroup-depth bound in `S_n`:
for `1 ≤ k ≤ 26`, `5 ≤ n - k`, `2 k < n`, and `|s| = n - k`,
`depth_{S_n}(alternatingGroupOfSubset s) ≤ 2 k`. -/
theorem subgroupDepth_alternatingGroupOfSubset_le {α : Type*} [Fintype α] [DecidableEq α]
    {s : Finset α} {k : ℕ} (hsk : s.card + k = Fintype.card α) (hk1 : 1 ≤ k) (hk26 : k ≤ 26)
    (h5 : 5 ≤ s.card) (h2k : 2 * k < Fintype.card α) :
    subgroupDepth (alternatingGroupOfSubset s) ≤ 2 * k := by
  have h := subgroupDepth_perm_interval_induction k s (alternatingGroupOfSubset s)
    hsk hk1 hk26 h5 h2k le_rfl (fun g hg => by
      have hsupp := (mem_alternatingGroupOfSubset_iff.mp hg).2
      intro x hx
      by_contra hgx
      have hne : g x ≠ x := fun e => hgx (by rwa [e])
      have hne' : g (g x) ≠ g x := fun e => hne (g.injective e)
      exact hgx (hsupp (Perm.mem_support.mpr hne')))
  omega

/-! ### Large Alternating Action Depth Bound -/

/-- Base check (`n = 2, k = 0`): `generatesAltOnLargeSubset 0 π σ` holds for every pair
`(π, σ) ∈ S_2 × S_2` because `A_2 = ⊥`. -/
theorem generatesAltOnLargeSubset_fin_two (π σ : Perm (Fin 2)) :
    generatesAltOnLargeSubset 0 π σ := by
  refine ⟨Finset.univ, by simp, fun g _ x _ => Finset.mem_univ _, ?_⟩
  intro g hg
  have h1 : g = 1 := by
    have hbot : alternatingGroup (Finset.univ : Finset (Fin 2)) = ⊥ :=
      alternatingGroup.eq_bot_of_card_le_two (by simp)
    rw [hbot, Subgroup.mem_bot] at hg
    exact hg
  rw [h1]
  exact Subgroup.one_mem _

/-- Sharpness check (`n = 3, k = 0`): `generatesAltOnLargeSubset 0 1 1` fails on `Fin 3`. -/
theorem not_generatesAltOnLargeSubset_fin_three_one :
    ¬ generatesAltOnLargeSubset 0 (1 : Perm (Fin 3)) (1 : Perm (Fin 3)) := by
  rintro ⟨s, hs, _, hAlt⟩
  have hsu : s = Finset.univ := Finset.eq_univ_of_card s (by
    have hle : s.card ≤ 3 := by simpa using Finset.card_le_univ s
    simp only [Fintype.card_fin] at hs ⊢
    omega)
  subst hsu
  have hnt : Nontrivial (alternatingGroup (Finset.univ : Finset (Fin 3))) :=
    alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨g, hg⟩ := exists_ne (1 : alternatingGroup (Finset.univ : Finset (Fin 3)))
  have hmem := hAlt g.2
  obtain ⟨k, hk⟩ := hmem
  have hk1 : k.1 = 1 := by
    have hbot : Subgroup.closure ({(1 : Perm (Fin 3)), 1} : Set (Perm (Fin 3))) = ⊥ := by
      rw [Set.pair_eq_singleton, Subgroup.closure_singleton_one]
    exact Subgroup.mem_bot.mp (hbot ▸ k.2)
  apply hg
  apply Subtype.ext
  rw [← hk]
  ext x
  rw [MonoidHom.comp_apply, restrictPermHom_apply]
  simp [hk1]

/-- If `π, σ ∈ A_n` satisfy `E(n, k)` with `2 ≤ k ≤ 26`, `5 ≤ n - k`, and `2 k < n`, then
`depth_{A_n}(⟨π, σ⟩) ≤ 2 k - 2` (and `≤ 1` for `k = 1`). -/
theorem subgroupDepth_closure_pair_le_of_generatesAltOnLargeSubset
    {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {π σ : alternatingGroup α}
    (hk1 : 1 ≤ k) (hk26 : k ≤ 26) (h5 : 5 ≤ Fintype.card α - k) (h2k : 2 * k < Fintype.card α)
    (hE : generatesAltOnLargeSubset k (π : Perm α) (σ : Perm α)) :
    subgroupDepth (Subgroup.closure ({π, σ} : Set (alternatingGroup α))) ≤
      if k = 1 then 1 else 2 * k - 2 := by
  obtain ⟨s, hs, hAs⟩ := alternatingGroupOfSubset_le_of_generatesAltOnLargeSubset h5 h2k hE
  have hpt : pointwiseStabAlt (sᶜ : Finset α) ≤
      Subgroup.closure ({π, σ} : Set (alternatingGroup α)) := by
    intro g hg
    have hg_sub : (g : Perm α) ∈ alternatingGroupOfSubset s := by
      rw [mem_alternatingGroupOfSubset_iff]
      refine ⟨g.2, ?_⟩
      intro x hx; by_contra hxs
      exact Perm.mem_support.mp hx (mem_pointwiseStabAlt_iff.mp hg x (Finset.mem_compl.mpr hxs))
    have hmem_cl : (g : Perm α) ∈ Subgroup.closure ({(π : Perm α), (σ : Perm α)} : Set (Perm α)) :=
      hAs hg_sub
    have hmap : (Subgroup.closure ({π, σ} : Set (alternatingGroup α))).map
        (alternatingGroup α).subtype =
        Subgroup.closure ({(π : Perm α), (σ : Perm α)} : Set (Perm α)) := by
      rw [MonoidHom.map_closure, Set.image_pair]
      rfl
    rw [← hmap] at hmem_cl
    obtain ⟨g', hg', hgg'⟩ := hmem_cl
    exact Subtype.ext hgg' ▸ hg'
  have hd_le : subgroupDepth (Subgroup.closure ({π, σ} : Set (alternatingGroup α))) ≤
      subgroupDepth (pointwiseStabAlt (sᶜ : Finset α)) := subgroupDepth_anti hpt
  let m := (sᶜ : Finset α).card
  have hmk : m ≤ k := by have := Finset.card_add_card_compl s; omega
  have hs_compl : ((sᶜ : Finset α)ᶜ : Finset α) = s := compl_compl s
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hsc : (sᶜ : Finset α) = ∅ := Finset.card_eq_zero.mp hm0
    have hpt_top : pointwiseStabAlt (sᶜ : Finset α) = ⊤ := by
      rw [hsc, eq_top_iff]; intro g _; simp
    rw [hpt_top, subgroupDepth_top] at hd_le
    omega
  · have hstep := subgroupDepth_pointwiseStabAlt_le (Δ := (sᶜ : Finset α))
      (by rw [hs_compl]; omega) (by omega) hmpos (by omega)
    have hfinal : (if m = 1 then 1 else 2 * m - 2) ≤ (if k = 1 then 1 else 2 * k - 2) := by
      split_ifs <;> omega
    exact hd_le.trans (hstep.trans hfinal)

end PaperLib.GroupTheory
