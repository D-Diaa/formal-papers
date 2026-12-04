module

public import PaperLib.Combinatorics.SimpleGraph.BipartiteAugmentingPath
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.Concentration
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Short-Augmenting-Path Elimination and Bounded-Degree Local Matching

This module develops a self-contained parallel randomized short-augmenting-path elimination process
on bounded-degree bipartite graphs (`PaperLib.BipartiteMatching.HasDegreeBound E d`) and proves
both its dimension-free approximation guarantee and its bounded-radius locality:

1. **One-round conflict-free Bernoulli thinning** (`thinningSurviving`, `thinningStep`):
   given a matching `M : Matching E`, an augmenting-path index `ℓ`, and a priority/coin assignment
   `ω : (Fin (ℓ + 1) → L) × (Fin (ℓ + 1) → R) → Fin (2 * C + 1)` for `C = augPathConflictBound d ℓ`,
   every `P : AugPath E M ℓ` is activated when `ω (P.lefts, P.rights) = 0` and survives iff no
   conflicting `Q ≠ P` is activated. The surviving set is pairwise vertex-disjoint and every `P`
   survives with probability at least `1 / (4 * C + 2)` (proved via Bernoulli's inequality without
   transcendental functions).
2. **Dimension-free `T`-round approximation guarantee** (`runParallelRounds`,
   `expected_card_runParallelRounds_ge`):
   running `T` rounds with uniformly random `ℓ_t : Fin k` yields
   `maxMatchingCard E - |L| / k - |L| / (1 + T * c) ≤ E[|M_T|] ≤ maxMatchingCard E` with
   `c = 1 / (k * (4 * augPathConflictBound d k + 2))`, independent of `|L|` and `|R|`.
3. **Bounded-radius locality** (`ballStep`, `bipartiteBall`, `runParallelRounds_eq_of_ball_agree`,
   `card_bipartiteBall_le`):
   two bipartite relations agreeing on all edges incident to the `4 * k * T`-step bipartite ball
   around `u` produce identical matched status `(runParallelRounds ...).IsMatchedL u` for every
   coin sequence, and in degree-bounded graphs the ball has at most `2 * (d + 1) ^ (R + 1)`
   vertices.

## Main definitions

- `PaperLib.BipartiteMatching.thinningCoinMod`: coin modulus `2 * augPathConflictBound d k + 1`.
- `PaperLib.BipartiteMatching.thinningSurviving`, `PaperLib.BipartiteMatching.thinningStep`:
  one-round parallel conflict-free augmenting-path thinning.
- `PaperLib.BipartiteMatching.runParallelRounds`: `T`-round randomized parallel elimination.
- `PaperLib.BipartiteMatching.bipartiteBall`: `R`-step bipartite neighborhood ball.

## Main results

- `PaperLib.BipartiteMatching.expected_card_runParallelRounds_ge`: dimension-free lower bound on
  expected matching cardinality after `T` parallel rounds.
- `PaperLib.BipartiteMatching.runParallelRounds_isMatchedL_eq_of_ball_agree`: exact `4 * k * T`-
  radius locality of `runParallelRounds`.
- `PaperLib.BipartiteMatching.card_bipartiteBall_le`: exponential-in-`R` upper bound on the
  size of the `R`-step bipartite ball under `HasDegreeBound E d`.

## References

- Y. Yoshida, M. Yamamoto, and H. Ito, *Improved constant-time approximation algorithms for maximum
  matchings and other packing problems*, SIAM J. Comput. 41 (2012), 1074–1093,
  doi:10.1137/090755814.
- H. N. Nguyen and K. Onak, *Constant-time approximation algorithms via local improvements*,
  Proc. 49th IEEE FOCS (2008), 327–336, doi:10.1109/FOCS.2008.81.
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.BipartiteMatching

section CoinSpace

/-- Coin modulus `2 * augPathConflictBound d k + 1` used for one-round conflict-free thinning
at all augmenting-path indices `ℓ < k` in a bipartite graph of degree bound `d`. -/
def thinningCoinMod (d k : ℕ) : ℕ := 2 * augPathConflictBound d k + 1

lemma thinningCoinMod_pos (d k : ℕ) : 0 < thinningCoinMod d k := Nat.succ_pos _

/-- Tuple key `(P.lefts, P.rights)` identifying an `AugPath E M ℓ` across matching states. -/
def AugPath.key {L R : Type*} {E : L → R → Prop} {M : Matching E} {ℓ : ℕ} (P : AugPath E M ℓ) :
    (Fin (ℓ + 1) → L) × (Fin (ℓ + 1) → R) :=
  (P.lefts, P.rights)

lemma AugPath.key_injective {L R : Type*} {E : L → R → Prop} {M : Matching E} {ℓ : ℕ} :
    Function.Injective (AugPath.key (E := E) (M := M) (ℓ := ℓ)) := by
  intro P Q h
  have hL : P.lefts = Q.lefts := congrArg Prod.fst h
  have hR : P.rights = Q.rights := congrArg Prod.snd h
  ext i
  · exact congrFun hL i
  · exact congrFun hR i

lemma augPathConflictBound_mono_right (d : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    augPathConflictBound d ℓ₁ ≤ augPathConflictBound d ℓ₂ := by
  change 2 * (ℓ₁ + 1) ^ 2 * d ^ (ℓ₁ + 1) ≤ 2 * (ℓ₂ + 1) ^ 2 * d ^ (ℓ₂ + 1)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 : (ℓ₁ + 1) ^ 2 ≤ (ℓ₂ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : d ^ (ℓ₁ + 1) ≤ d ^ (ℓ₂ + 1) := Nat.pow_le_pow_right hd (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2

end CoinSpace

section OneRoundThinning

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Coin-table type for one round at path index `ℓ` with modulus `K`. -/
abbrev PathCoinTable (L R : Type*) (ℓ K : ℕ) : Type _ :=
  (Fin (ℓ + 1) → L) × (Fin (ℓ + 1) → R) → Fin K

/-- Surviving set of pairwise vertex-disjoint index-`ℓ` augmenting paths under coin table `ω`:
`P` survives iff `ω P.key = 0` and no conflicting `Q ≠ P` has `ω Q.key = 0`. -/
noncomputable def thinningSurviving (E : L → R → Prop) (M : Matching E) (ℓ K : ℕ) (hK : 0 < K)
    (ω : PathCoinTable L R ℓ K) : Finset (AugPath E M ℓ) := by
  classical
  let _ := Fintype.ofFinite (AugPath E M ℓ)
  exact Finset.univ.filter fun P ↦
    ω P.key = ⟨0, hK⟩ ∧ ∀ Q : AugPath E M ℓ, ¬ P.Disjoint Q → Q ≠ P → ω Q.key ≠ ⟨0, hK⟩

lemma mem_thinningSurviving {E : L → R → Prop} {M : Matching E} {ℓ K : ℕ} {hK : 0 < K}
    {ω : PathCoinTable L R ℓ K} {P : AugPath E M ℓ} :
    P ∈ thinningSurviving E M ℓ K hK ω ↔
      ω P.key = ⟨0, hK⟩ ∧ ∀ Q : AugPath E M ℓ, ¬ P.Disjoint Q → Q ≠ P → ω Q.key ≠ ⟨0, hK⟩ := by
  classical
  let _ := Fintype.ofFinite (AugPath E M ℓ)
  simp [thinningSurviving]

/-- Surviving augmenting paths from `thinningSurviving` are pairwise vertex-disjoint. -/
theorem pairwise_disjoint_thinningSurviving (E : L → R → Prop) (M : Matching E) (ℓ K : ℕ)
    (hK : 0 < K) (ω : PathCoinTable L R ℓ K) :
    (thinningSurviving E M ℓ K hK ω : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint := by
  intro P hP Q hQ hPQ
  by_contra hnd
  have hPm := mem_thinningSurviving.1 hP
  have hQm := mem_thinningSurviving.1 hQ
  exact hPm.2 Q hnd hPQ.symm hQm.1

/-- One round of parallel conflict-free thinning at augmenting-path index `ℓ`. -/
noncomputable def thinningStep (E : L → R → Prop) (M : Matching E) (ℓ K : ℕ) (hK : 0 < K)
    (ω : PathCoinTable L R ℓ K) : Matching E :=
  M.augmentMany (thinningSurviving E M ℓ K hK ω)
    (pairwise_disjoint_thinningSurviving E M ℓ K hK ω)

@[simp]
theorem thinningStep_card (E : L → R → Prop) (M : Matching E) (ℓ K : ℕ) (hK : 0 < K)
    (ω : PathCoinTable L R ℓ K) :
    (thinningStep E M ℓ K hK ω).card = M.card + (thinningSurviving E M ℓ K hK ω).card :=
  M.augmentMany_card _ _

/-- Elementary survival probability lower bound: for `K = 2 * C + 1` and a conflict neighborhood
of size at most `C` (excluding `P` itself), the uniform probability that `P` survives is at least
`1 / (4 * C + 2)`. -/
theorem survival_prob_lower_bound {α : Type*} [Fintype α] [DecidableEq α]
    {C : ℕ} (p₀ : α) (S : Finset α) (hp₀ : p₀ ∉ S) (hS : S.card ≤ C) :
    let K := 2 * C + 1
    let hK : 0 < K := Nat.succ_pos _
    ((Finset.univ.filter fun f : α → Fin K ↦
        f p₀ = ⟨0, hK⟩ ∧ ∀ q ∈ S, f q ≠ ⟨0, hK⟩).card : ℝ) /
      (Fintype.card (α → Fin K) : ℝ) ≥
      1 / (4 * (C : ℝ) + 2) := by
  intro K hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hcard_fn : (Finset.univ.filter fun f : α → Fin K ↦
        f p₀ = ⟨0, hK⟩ ∧ ∀ q ∈ S, f q ≠ ⟨0, hK⟩).card =
      (K - 1) ^ S.card * K ^ (Fintype.card α - 1 - S.card) := by
    classical
    let T_rest : Finset α := (Finset.univ.erase p₀) \ S
    have hdisj1 : Disjoint (insert p₀ S) T_rest := by
      rw [Finset.disjoint_left]; intro a ha hT
      have h1 := Finset.mem_sdiff.1 hT
      rcases Finset.mem_insert.1 ha with rfl | haS
      · exact (Finset.mem_erase.1 h1.1).1 rfl
      · exact h1.2 haS
    have hunion : insert p₀ S ∪ T_rest = Finset.univ := by
      ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ, iff_true, T_rest]
      by_cases h1 : a = p₀
      · left; left; exact h1
      · by_cases h2 : a ∈ S
        · left; right; exact h2
        · right; exact ⟨⟨h1, trivial⟩, h2⟩
    have hT_card : T_rest.card = Fintype.card α - 1 - S.card := by
      have h1 : (insert p₀ S).card = S.card + 1 := by rw [Finset.card_insert_of_notMem hp₀]
      have h2 := Finset.card_union_of_disjoint hdisj1
      rw [hunion, Finset.card_univ, h1] at h2
      omega
    -- Bijection between good functions `f : α → Fin K` and
    -- `(S → {x : Fin K // x ≠ 0}) × (T_rest → Fin K)`
    let e : {f : α → Fin K // f p₀ = ⟨0, hK⟩ ∧ ∀ q ∈ S, f q ≠ ⟨0, hK⟩} ≃
        (S → {x : Fin K // x ≠ ⟨0, hK⟩}) × (T_rest → Fin K) :=
      { toFun f := (fun q ↦ ⟨f.1 q.1, f.2.2 q.1 q.2⟩, fun t ↦ f.1 t.1)
        invFun g :=
          ⟨fun a ↦
            if h0 : a = p₀ then ⟨0, hK⟩
            else if hS' : a ∈ S then (g.1 ⟨a, hS'⟩).1
            else g.2 ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨h0, Finset.mem_univ a⟩, hS'⟩⟩,
           by simp only [↓reduceDIte], fun q hq ↦ by
            have hne : q ≠ p₀ := fun h ↦ hp₀ (h ▸ hq)
            simp only [hne, ↓reduceDIte, hq]; exact (g.1 ⟨q, hq⟩).2⟩
        left_inv f := by
          ext a; dsimp only; split_ifs with h0 hS'
          · subst h0; exact congrArg Fin.val f.2.1.symm
          · rfl
          · rfl
        right_inv g := by
          apply Prod.ext
          · ext ⟨q, hq⟩; have hne : q ≠ p₀ := fun h ↦ hp₀ (h ▸ hq); simp [hne, hq]
          · ext ⟨t, ht⟩
            have h1 := Finset.mem_sdiff.1 ht
            have hne : t ≠ p₀ := (Finset.mem_erase.1 h1.1).1
            simp [hne, h1.2] }
    have hcard_lhs := Fintype.card_congr e
    rw [Fintype.card_subtype] at hcard_lhs
    rw [hcard_lhs, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, hT_card, Fintype.card_fin]
    have hcard_ne0 : Fintype.card {x : Fin K // x ≠ ⟨0, hK⟩} = K - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard_ne0]
  have hS_le_card : S.card + 1 ≤ Fintype.card α := by
    have := Finset.card_le_univ (insert p₀ S)
    rwa [Finset.card_insert_of_notMem hp₀] at this
  have hpow_tot : Fintype.card (α → Fin K) =
      K * K ^ S.card * K ^ (Fintype.card α - 1 - S.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← pow_succ', ← pow_add]
    congr 1; omega
  rw [hcard_fn, hpow_tot, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow]
  have hpow_ne : ((K : ℝ) ^ (Fintype.card α - 1 - S.card)) ≠ 0 := pow_ne_zero _ hK_pos.ne'
  rw [mul_div_mul_right _ _ hpow_ne]
  have hK_sub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hK), Nat.cast_one]
  rw [hK_sub, mul_comm (K : ℝ), ← div_div, ← div_pow]
  have h1m : ((K : ℝ) - 1) / (K : ℝ) = 1 - 1 / (K : ℝ) := by field_simp [hK_pos.ne']
  rw [h1m]
  have hbern : 1 - (S.card : ℝ) * (1 / (K : ℝ)) ≤ (1 - 1 / (K : ℝ)) ^ S.card := by
    have hbase : -2 ≤ -(1 / (K : ℝ)) := by
      have : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one hK_pos]; exact_mod_cast (by omega : 1 ≤ K)
      linarith
    have := one_add_mul_le_pow hbase S.card
    simpa [sub_eq_add_neg, mul_neg] using this
  have hSc : (S.card : ℝ) ≤ (C : ℝ) := Nat.cast_le.2 hS
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (C : ℝ) * (1 / (K : ℝ)) := by
    have hK_eq : (K : ℝ) = 2 * (C : ℝ) + 1 := by exact_mod_cast rfl
    rw [hK_eq]
    have hd : (0 : ℝ) < 2 * (C : ℝ) + 1 := by positivity
    rw [show 1 - (C : ℝ) * (1 / (2 * (C : ℝ) + 1)) = ((C : ℝ) + 1) / (2 * (C : ℝ) + 1) by
      field_simp [hd.ne']; ring]
    rw [div_le_div_iff₀ (by norm_num) hd]
    linarith
  have hstep : (1 / 2 : ℝ) ≤ (1 - 1 / (K : ℝ)) ^ S.card := by
    have h0 : 0 ≤ 1 / (K : ℝ) := by positivity
    have hmul : (S.card : ℝ) * (1 / (K : ℝ)) ≤ (C : ℝ) * (1 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right hSc h0
    linarith
  have hfin : (1 / 2 : ℝ) / (K : ℝ) ≤ (1 - 1 / (K : ℝ)) ^ S.card / (K : ℝ) :=
    div_le_div_of_nonneg_right hstep hK_pos.le
  refine hfin.trans' ?_
  have hK_eq : (K : ℝ) = 2 * (C : ℝ) + 1 := by exact_mod_cast rfl
  rw [hK_eq]
  have hd : (0 : ℝ) < 2 * (C : ℝ) + 1 := by positivity
  rw [div_div]
  have heq : (2 : ℝ) * (2 * (C : ℝ) + 1) = 4 * (C : ℝ) + 2 := by ring
  rw [heq]

/-- Expected cardinality gain of one round of `thinningStep` at index `ℓ` with modulus
`K = 2 * C + 1` (`C ≥ augPathConflictBound d ℓ`). -/
theorem expected_thinningStep_card_sub_ge [DecidableEq L] [DecidableEq R] {E : L → R → Prop}
    {d ℓ C : ℕ} (hd : HasDegreeBound E d) (hC : augPathConflictBound d ℓ ≤ C) (M : Matching E) :
    let K := 2 * C + 1
    let hK : 0 < K := Nat.succ_pos _
    (∑ ω : PathCoinTable L R ℓ K, ((thinningStep E M ℓ K hK ω).card : ℝ)) /
        (Fintype.card (PathCoinTable L R ℓ K) : ℝ) - (M.card : ℝ) ≥
      (maxDisjointAugPathsAt E M ℓ : ℝ) / (4 * (C : ℝ) + 2) := by
  classical
  intro K hK
  let _ := Fintype.ofFinite (AugPath E M ℓ)
  obtain ⟨Sstar, hSstar_disj, hSstar_card⟩ := exists_card_eq_maxDisjointAugPathsAt E M ℓ
  have htot_pos : (0 : ℝ) < Fintype.card (PathCoinTable L R ℓ K) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hstep_sum : ∀ ω : PathCoinTable L R ℓ K,
      ((thinningStep E M ℓ K hK ω).card : ℝ) - (M.card : ℝ) ≥
        ∑ P ∈ Sstar, (if P ∈ thinningSurviving E M ℓ K hK ω then (1 : ℝ) else 0) := fun ω ↦ by
    rw [thinningStep_card, Nat.cast_add, add_sub_cancel_left, Finset.sum_boole]
    exact_mod_cast Finset.card_le_card (fun P hP ↦ (Finset.mem_filter.1 hP).2)
  have havg : (∑ ω : PathCoinTable L R ℓ K, ((thinningStep E M ℓ K hK ω).card : ℝ)) /
        (Fintype.card (PathCoinTable L R ℓ K) : ℝ) - (M.card : ℝ) =
      (∑ ω : PathCoinTable L R ℓ K,
        (((thinningStep E M ℓ K hK ω).card : ℝ) - (M.card : ℝ))) /
        (Fintype.card (PathCoinTable L R ℓ K) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ htot_pos.ne']
  rw [havg]
  calc (∑ ω : PathCoinTable L R ℓ K,
          (((thinningStep E M ℓ K hK ω).card : ℝ) - (M.card : ℝ))) /
          (Fintype.card (PathCoinTable L R ℓ K) : ℝ)
      ≥ (∑ ω : PathCoinTable L R ℓ K,
          ∑ P ∈ Sstar, (if P ∈ thinningSurviving E M ℓ K hK ω then (1 : ℝ) else 0)) /
          (Fintype.card (PathCoinTable L R ℓ K) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ hstep_sum ω) htot_pos.le
    _ = ∑ P ∈ Sstar,
          ((Finset.univ.filter fun ω : PathCoinTable L R ℓ K ↦
            P ∈ thinningSurviving E M ℓ K hK ω).card : ℝ) /
          (Fintype.card (PathCoinTable L R ℓ K) : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [Finset.sum_boole]
    _ ≥ ∑ _P ∈ Sstar, (1 / (4 * (C : ℝ) + 2)) := by
        refine Finset.sum_le_sum fun P _ ↦ ?_
        let ConfKeys : Finset ((Fin (ℓ + 1) → L) × (Fin (ℓ + 1) → R)) :=
          ((Finset.univ.filter fun Q : AugPath E M ℓ ↦ ¬ P.Disjoint Q).erase P).image AugPath.key
        have hp_not : P.key ∉ ConfKeys := by
          simp only [ConfKeys, Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and, not_exists, not_and]
          intro Q hQ heq; exact hQ.1 (AugPath.key_injective heq)
        have hConf_le : ConfKeys.card ≤ C := by
          have h1 : ConfKeys.card ≤
              ((Finset.univ.filter fun Q : AugPath E M ℓ ↦ ¬ P.Disjoint Q).erase P).card :=
            Finset.card_image_le
          have h2 : ((Finset.univ.filter fun Q : AugPath E M ℓ ↦ ¬ P.Disjoint Q).erase P).card ≤
              (Finset.univ.filter fun Q : AugPath E M ℓ ↦ ¬ P.Disjoint Q).card :=
            Finset.card_erase_le
          have h3 := P.card_not_disjoint_le_augPathConflictBound hd
            (Finset.univ.filter fun Q : AugPath E M ℓ ↦ ¬ P.Disjoint Q)
            (fun Q hQ ↦ (Finset.mem_filter.1 hQ).2)
          omega
        have hfilter_eq : (Finset.univ.filter fun ω : PathCoinTable L R ℓ K ↦
              P ∈ thinningSurviving E M ℓ K hK ω) =
            (Finset.univ.filter fun ω : PathCoinTable L R ℓ K ↦
              ω P.key = ⟨0, hK⟩ ∧ ∀ q ∈ ConfKeys, ω q ≠ ⟨0, hK⟩) := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_thinningSurviving,
            ConfKeys, Finset.mem_image, Finset.mem_erase, forall_exists_index, and_imp]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨h1, fun q Q hQP hnd hq ↦ hq ▸ h2 Q hnd hQP⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun Q hnd hQP ↦ h2 Q.key Q hQP hnd rfl⟩
        rw [hfilter_eq]
        exact survival_prob_lower_bound P.key ConfKeys hp_not hConf_le
    _ = (maxDisjointAugPathsAt E M ℓ : ℝ) / (4 * (C : ℝ) + 2) := by
        rw [Finset.sum_const, hSstar_card, nsmul_eq_mul, mul_one_div]

end OneRoundThinning

section MultiRoundProcess

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Global coin space for `T` rounds with augmenting-path indices `< k` and degree bound `d`:
each round `t : Fin T` chooses a path index `ℓ_t : Fin k` and a per-path coin table for every
index `ℓ : Fin k`. -/
abbrev ParallelCoins (L R : Type*) (d k T : ℕ) : Type _ :=
  Fin T → (Fin k × ∀ ℓ : Fin k, PathCoinTable L R ℓ.1 (thinningCoinMod d k))

/-- `T`-round parallel randomized short-augmenting-path elimination starting from the empty
matching `Matching.empty E`. -/
noncomputable def runParallelRounds (E : L → R → Prop) (d k : ℕ) :
    ∀ T : ℕ, ParallelCoins L R d k T → Matching E
  | 0, _ => Matching.empty E
  | T + 1, coins =>
      let M := runParallelRounds E d k T (fun t ↦ coins t.castSucc)
      let ℓ := (coins (Fin.last T)).1
      thinningStep E M ℓ.1 (thinningCoinMod d k) (thinningCoinMod_pos d k)
        ((coins (Fin.last T)).2 ℓ)

theorem card_runParallelRounds_mono (E : L → R → Prop) (d k : ℕ) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂)
    (coins : ParallelCoins L R d k T₂) :
    (runParallelRounds E d k T₁ (fun t ↦ coins (Fin.castLE h t))).card ≤
      (runParallelRounds E d k T₂ coins).card := by
  induction T₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ T₂ h ih =>
    simp only [runParallelRounds, thinningStep_card]
    have h1 := ih (fun t ↦ coins t.castSucc)
    exact h1.trans (Nat.le_add_right _ _)

/-- Expected matching cardinality after `T` parallel rounds under uniform `coins`. -/
@[expose] noncomputable def expectedCardParallelRounds [DecidableEq L] [DecidableEq R]
    (E : L → R → Prop) (d k T : ℕ) : ℝ :=
  (∑ coins : ParallelCoins L R d k T, ((runParallelRounds E d k T coins).card : ℝ)) /
    (Fintype.card (ParallelCoins L R d k T) : ℝ)

theorem expectedCardParallelRounds_le_maxMatchingCard [DecidableEq L] [DecidableEq R]
    (E : L → R → Prop) (d k T : ℕ) :
    expectedCardParallelRounds E d k T ≤ (maxMatchingCard E : ℝ) := by
  by_cases hne : Nonempty (ParallelCoins L R d k T)
  · rw [expectedCardParallelRounds,
      div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    calc ∑ coins : ParallelCoins L R d k T, ((runParallelRounds E d k T coins).card : ℝ)
        ≤ ∑ _coins : ParallelCoins L R d k T, (maxMatchingCard E : ℝ) :=
          Finset.sum_le_sum fun coins _ ↦ Nat.cast_le.2 (card_le_maxMatchingCard _)
      _ = (maxMatchingCard E : ℝ) * (Fintype.card (ParallelCoins L R d k T) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · simp [expectedCardParallelRounds, Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hne)]

theorem expectedCardParallelRounds_mono [DecidableEq L] [DecidableEq R]
    (E : L → R → Prop) (d k T : ℕ) :
    expectedCardParallelRounds E d k T ≤ expectedCardParallelRounds E d k (T + 1) := by
  classical
  by_cases hk : 1 ≤ k
  · have : Nonempty (ParallelCoins L R d k T) :=
      ⟨fun _ ↦ (⟨0, hk⟩, fun _ _ ↦ ⟨0, thinningCoinMod_pos d k⟩)⟩
    let Step := Fin k × ∀ ℓ : Fin k, PathCoinTable L R ℓ.1 (thinningCoinMod d k)
    have : Nonempty Step := ⟨(⟨0, hk⟩, fun _ _ ↦ ⟨0, thinningCoinMod_pos d k⟩)⟩
    let e : ParallelCoins L R d k (T + 1) ≃ ParallelCoins L R d k T × Step :=
      { toFun c := (fun t ↦ c t.castSucc, c (Fin.last T))
        invFun p := Fin.snoc p.1 p.2
        left_inv c := funext fun i ↦
          Fin.lastCases (Fin.snoc_last _ _) (fun t ↦ Fin.snoc_castSucc _ _ _) i
        right_inv p := by
          refine Prod.ext (funext fun t ↦ ?_) ?_
          · dsimp only; exact Fin.snoc_castSucc _ _ _
          · dsimp only; exact Fin.snoc_last _ _ }
    have hsum : ∑ coins : ParallelCoins L R d k (T + 1),
          ((runParallelRounds E d k (T + 1) coins).card : ℝ) ≥
        (Fintype.card Step : ℝ) * ∑ prev : ParallelCoins L R d k T,
          ((runParallelRounds E d k T prev).card : ℝ) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun prev _ ↦ ?_
      calc (Fintype.card Step : ℝ) * ((runParallelRounds E d k T prev).card : ℝ)
          = ∑ _s : Step, ((runParallelRounds E d k T prev).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ s : Step, ((runParallelRounds E d k (T + 1) (e.symm (prev, s))).card : ℝ) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have h1 : (fun t : Fin T ↦ (e.symm (prev, s)) t.castSucc) = prev :=
              funext fun t ↦ Fin.snoc_castSucc (α := fun _ ↦ Step) s prev t
            simp only [runParallelRounds, thinningStep_card, h1]
            exact_mod_cast Nat.le_add_right _ _
    rw [expectedCardParallelRounds, expectedCardParallelRounds]
    have hcard : (Fintype.card (ParallelCoins L R d k (T + 1)) : ℝ) =
        (Fintype.card (ParallelCoins L R d k T) : ℝ) * (Fintype.card Step : ℝ) := by
      exact_mod_cast Fintype.card_congr e |>.trans (Fintype.card_prod _ _)
    rw [hcard]
    have h1 : (0 : ℝ) < Fintype.card (ParallelCoins L R d k T) := Nat.cast_pos.2 Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card Step := Nat.cast_pos.2 Fintype.card_pos
    rw [div_le_div_iff₀ h1 (mul_pos h1 h2)]
    nlinarith
  · have hk0 : k = 0 := by omega
    subst hk0
    have h0 : ∀ m, expectedCardParallelRounds E d 0 m = 0 := fun m ↦ by
      cases m with
      | zero => simp [expectedCardParallelRounds, runParallelRounds]
      | succ m =>
        have : IsEmpty (ParallelCoins L R d 0 (m + 1)) :=
          ⟨fun c ↦ Fin.elim0 (c 0).1⟩
        simp [expectedCardParallelRounds]
    rw [h0 T, h0 (T + 1)]

/-- **One-step expected progress** of `runParallelRounds` when `1 ≤ k`:
`E[|M_{T+1}|] - E[|M_T|] ≥ c * (ν(E) - |L| / k - E[|M_T|])`, where
`c = 1 / (k * (4 * augPathConflictBound d k + 2))`. -/
theorem expectedCardParallelRounds_step_ge [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop} {d k : ℕ} (hd : HasDegreeBound E d) (hk : 1 ≤ k) (T : ℕ) :
    let c : ℝ := 1 / ((k : ℝ) * (4 * (augPathConflictBound d k : ℝ) + 2))
    expectedCardParallelRounds E d k (T + 1) - expectedCardParallelRounds E d k T ≥
      c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) -
        expectedCardParallelRounds E d k T) := by
  classical
  intro c
  set C := augPathConflictBound d k
  set K := thinningCoinMod d k
  let Step := Fin k × ∀ ℓ : Fin k, PathCoinTable L R ℓ.1 K
  have : Nonempty (ParallelCoins L R d k T) :=
    ⟨fun _ ↦ (⟨0, hk⟩, fun _ _ ↦ ⟨0, thinningCoinMod_pos d k⟩)⟩
  have : Nonempty Step := ⟨(⟨0, hk⟩, fun _ _ ↦ ⟨0, thinningCoinMod_pos d k⟩)⟩
  let e : ParallelCoins L R d k (T + 1) ≃ ParallelCoins L R d k T × Step :=
    { toFun c := (fun t ↦ c t.castSucc, c (Fin.last T))
      invFun p := Fin.snoc p.1 p.2
      left_inv c := funext fun i ↦
        Fin.lastCases (Fin.snoc_last _ _) (fun t ↦ Fin.snoc_castSucc _ _ _) i
      right_inv p := by
        refine Prod.ext (funext fun t ↦ ?_) ?_
        · dsimp only; exact Fin.snoc_castSucc _ _ _
        · dsimp only; exact Fin.snoc_last _ _ }
  have hcard_e : (Fintype.card (ParallelCoins L R d k (T + 1)) : ℝ) =
      (Fintype.card (ParallelCoins L R d k T) : ℝ) * (Fintype.card Step : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hstep_card : (Fintype.card Step : ℝ) =
      (k : ℝ) * (Fintype.card (∀ ℓ : Fin k, PathCoinTable L R ℓ.1 K) : ℝ) := by
    have : Fintype.card Step = k * Fintype.card (∀ ℓ : Fin k, PathCoinTable L R ℓ.1 K) := by
      simp [Step, Fintype.card_prod]
    exact_mod_cast this
  have hper_prev : ∀ prev : ParallelCoins L R d k T,
      let M := runParallelRounds E d k T prev
      (∑ s : Step, ((runParallelRounds E d k (T + 1) (e.symm (prev, s))).card : ℝ)) /
          (Fintype.card Step : ℝ) - (M.card : ℝ) ≥
        c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) - (M.card : ℝ)) := by
    intro prev M
    have hprev_eq : ∀ s : Step, (fun t : Fin T ↦ (e.symm (prev, s)) t.castSucc) = prev := fun s ↦
      funext fun t ↦ Fin.snoc_castSucc (α := fun _ ↦ Step) s prev t
    have hlast_eq : ∀ s : Step, (e.symm (prev, s)) (Fin.last T) = s := fun s ↦
      Fin.snoc_last (α := fun _ ↦ Step) s prev
    have hsplit : (∑ s : Step, ((runParallelRounds E d k (T + 1) (e.symm (prev, s))).card : ℝ)) /
          (Fintype.card Step : ℝ) - (M.card : ℝ) =
        ((k : ℝ))⁻¹ * ∑ ℓ : Fin k,
          ((∑ ω : PathCoinTable L R ℓ.1 K,
            ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) ω).card : ℝ)) /
            (Fintype.card (PathCoinTable L R ℓ.1 K) : ℝ) - (M.card : ℝ)) := by
      have htot_step : (0 : ℝ) < Fintype.card Step := Nat.cast_pos.2 Fintype.card_pos
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have hsum_step : ∑ s : Step, ((runParallelRounds E d k (T + 1) (e.symm (prev, s))).card : ℝ) =
          ∑ ℓ : Fin k, ∑ tables : (∀ j : Fin k, PathCoinTable L R j.1 K),
            ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) (tables ℓ)).card : ℝ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun tables _ ↦ ?_
        dsimp only [runParallelRounds]; rw [hprev_eq, hlast_eq]
      have hproj : ∀ ℓ : Fin k,
          (∑ tables : (∀ j : Fin k, PathCoinTable L R j.1 K),
            ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) (tables ℓ)).card : ℝ)) /
            (Fintype.card (∀ j : Fin k, PathCoinTable L R j.1 K) : ℝ) =
          (∑ ω : PathCoinTable L R ℓ.1 K,
            ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) ω).card : ℝ)) /
            (Fintype.card (PathCoinTable L R ℓ.1 K) : ℝ) := fun ℓ ↦ by
        let Rest := ∀ j : {j : Fin k // j ≠ ℓ}, PathCoinTable L R j.1.1 K
        let eqv : (∀ j : Fin k, PathCoinTable L R j.1 K) ≃ PathCoinTable L R ℓ.1 K × Rest :=
          { toFun f := (f ℓ, fun j ↦ f j.1)
            invFun p j := if h : j = ℓ then h ▸ p.1 else p.2 ⟨j, h⟩
            left_inv f := funext fun j ↦ by
              by_cases h : j = ℓ
              · subst h; simp
              · simp [h]
            right_inv p := by
              apply Prod.ext
              · simp
              · ext ⟨j, hj⟩; simp [hj] }
        have : Nonempty Rest := ⟨fun _ _ ↦ ⟨0, thinningCoinMod_pos d k⟩⟩
        rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
        have h1 : ∀ ω : PathCoinTable L R ℓ.1 K,
            (∑ r : Rest, ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k)
              ((eqv.symm (ω, r)) ℓ)).card : ℝ)) =
            (Fintype.card Rest : ℝ) *
              ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) ω).card : ℝ) := fun ω ↦ by
          have : ∀ r : Rest, (eqv.symm (ω, r)) ℓ = ω := fun _ ↦ by simp [eqv]
          simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [h1, ← Finset.mul_sum]
        have hc_eq : (Fintype.card (∀ j : Fin k, PathCoinTable L R j.1 K) : ℝ) =
            (Fintype.card (PathCoinTable L R ℓ.1 K) : ℝ) * (Fintype.card Rest : ℝ) := by
          exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod _ _)
        rw [hc_eq]
        have hR_pos : (Fintype.card Rest : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
        field_simp [hR_pos]
      rw [hsum_step, hstep_card, mul_comm (k : ℝ), ← div_div, Finset.sum_div]
      simp_rw [hproj]
      have hsub_avg : (∑ ℓ : Fin k,
          ((∑ ω : PathCoinTable L R ℓ.1 K,
            ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) ω).card : ℝ)) /
            (Fintype.card (PathCoinTable L R ℓ.1 K) : ℝ) - (M.card : ℝ))) =
          (∑ ℓ : Fin k,
            (∑ ω : PathCoinTable L R ℓ.1 K,
              ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) ω).card : ℝ)) /
              (Fintype.card (PathCoinTable L R ℓ.1 K) : ℝ)) - (k : ℝ) * (M.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsub_avg, mul_sub, inv_mul_cancel_left₀ hk_pos.ne', div_eq_inv_mul]
    rw [hsplit]
    have hsum_ge : ∑ ℓ : Fin k,
          ((∑ ω : PathCoinTable L R ℓ.1 K,
            ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) ω).card : ℝ)) /
            (Fintype.card (PathCoinTable L R ℓ.1 K) : ℝ) - (M.card : ℝ)) ≥
        ∑ ℓ : Fin k, (maxDisjointAugPathsAt E M ℓ.1 : ℝ) / (4 * (C : ℝ) + 2) :=
      Finset.sum_le_sum fun ℓ _ ↦
        expected_thinningStep_card_sub_ge hd (augPathConflictBound_mono_right d (by omega)) M
    have hsum_short : (maxDisjointShortAugPaths E M k : ℝ) ≤
        ∑ ℓ : Fin k, (maxDisjointAugPathsAt E M ℓ.1 : ℝ) := by
      have h1 := maxDisjointShortAugPaths_le_sum E M k
      rw [← Fin.sum_univ_eq_sum_range] at h1
      exact_mod_cast h1
    have hberge : (maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) - (M.card : ℝ) ≤
        (maxDisjointShortAugPaths E M k : ℝ) := by
      have hb := maxMatchingCard_sub_card_le E M hk
      have hM_le_L : M.card ≤ Fintype.card L := M.card_le_card_left
      have hdiv : ((M.card / k : ℕ) : ℝ) ≤ (Fintype.card L : ℝ) / (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
        rw [le_div_iff₀ hk_pos]
        have : (M.card / k) * k ≤ M.card := Nat.div_mul_le_self M.card k
        have h2 : ((M.card / k : ℕ) : ℝ) * (k : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast this
        have h3 : (M.card : ℝ) ≤ (Fintype.card L : ℝ) := by exact_mod_cast hM_le_L
        linarith
      have hsub_le : (maxMatchingCard E : ℝ) - (M.card : ℝ) ≤
          ((maxMatchingCard E - M.card : ℕ) : ℝ) := by
        have hle := card_le_maxMatchingCard M
        rw [Nat.cast_sub hle]
      have hbR : ((maxMatchingCard E - M.card : ℕ) : ℝ) ≤
          (maxDisjointShortAugPaths E M k : ℝ) + ((M.card / k : ℕ) : ℝ) := by exact_mod_cast hb
      linarith
    have hden : (0 : ℝ) < 4 * (C : ℝ) + 2 := by positivity
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    calc ((k : ℝ))⁻¹ * ∑ ℓ : Fin k,
          ((∑ ω : PathCoinTable L R ℓ.1 K,
            ((thinningStep E M ℓ.1 K (thinningCoinMod_pos d k) ω).card : ℝ)) /
            (Fintype.card (PathCoinTable L R ℓ.1 K) : ℝ) - (M.card : ℝ))
        ≥ ((k : ℝ))⁻¹ * ∑ ℓ : Fin k, (maxDisjointAugPathsAt E M ℓ.1 : ℝ) / (4 * (C : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      _ = ((k : ℝ))⁻¹ *
            ((∑ ℓ : Fin k, (maxDisjointAugPathsAt E M ℓ.1 : ℝ)) / (4 * (C : ℝ) + 2)) := by
          rw [← Finset.sum_div]
      _ ≥ ((k : ℝ))⁻¹ * ((maxDisjointShortAugPaths E M k : ℝ) / (4 * (C : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_short hden.le) (by positivity)
      _ ≥ ((k : ℝ))⁻¹ *
            (((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) - (M.card : ℝ)) /
              (4 * (C : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hberge hden.le) (by positivity)
      _ = c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) - (M.card : ℝ)) := by
          dsimp only [c, C]; field_simp [hk_pos.ne', hden.ne']
  -- Average `hper_prev` over all `prev : ParallelCoins L R d k T`
  have hN_pos : (0 : ℝ) < Fintype.card (ParallelCoins L R d k T) := Nat.cast_pos.2 Fintype.card_pos
  have hS_pos : (0 : ℝ) < Fintype.card Step := Nat.cast_pos.2 Fintype.card_pos
  have havg_eq : expectedCardParallelRounds E d k (T + 1) - expectedCardParallelRounds E d k T =
      (∑ prev : ParallelCoins L R d k T,
        ((∑ s : Step, ((runParallelRounds E d k (T + 1) (e.symm (prev, s))).card : ℝ)) /
          (Fintype.card Step : ℝ) - ((runParallelRounds E d k T prev).card : ℝ))) /
        (Fintype.card (ParallelCoins L R d k T) : ℝ) := by
    rw [expectedCardParallelRounds, expectedCardParallelRounds, ← Equiv.sum_comp e.symm,
      Fintype.sum_prod_type, hcard_e, mul_comm (Fintype.card (ParallelCoins L R d k T) : ℝ),
      ← div_div, Finset.sum_sub_distrib, sub_div, Finset.sum_div]
  rw [havg_eq]
  calc (∑ prev : ParallelCoins L R d k T,
          ((∑ s : Step, ((runParallelRounds E d k (T + 1) (e.symm (prev, s))).card : ℝ)) /
            (Fintype.card Step : ℝ) - ((runParallelRounds E d k T prev).card : ℝ))) /
          (Fintype.card (ParallelCoins L R d k T) : ℝ)
      ≥ (∑ prev : ParallelCoins L R d k T,
          c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) -
            ((runParallelRounds E d k T prev).card : ℝ))) /
          (Fintype.card (ParallelCoins L R d k T) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun prev _ ↦ hper_prev prev) hN_pos.le
    _ = c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) -
          expectedCardParallelRounds E d k T) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_div_assoc, sub_div, mul_div_cancel_left₀ _ hN_pos.ne']
        rfl

/-- **Dimension-free `T`-round approximation guarantee**:
Under `HasDegreeBound E d` with `1 ≤ k`, the expected matching cardinality after `T` parallel
rounds satisfies
`maxMatchingCard E - |L| / k - |L| / (1 + T * c) ≤ E[|M_T|] ≤ maxMatchingCard E`,
where `c = 1 / (k * (4 * augPathConflictBound d k + 2))`. -/
theorem expected_card_runParallelRounds_ge [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop} {d k : ℕ} (hd : HasDegreeBound E d) (hk : 1 ≤ k) (T : ℕ) :
    let c : ℝ := 1 / ((k : ℝ) * (4 * (augPathConflictBound d k : ℝ) + 2))
    (maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) -
        (Fintype.card L : ℝ) / (1 + (T : ℝ) * c) ≤
      expectedCardParallelRounds E d k T := by
  intro c
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hmono_all : ∀ {a b : ℕ}, a ≤ b →
      expectedCardParallelRounds E d k a ≤ expectedCardParallelRounds E d k b := fun {a b} hab ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (expectedCardParallelRounds_mono E d k m)
  have htele : (T : ℝ) * (c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) -
        expectedCardParallelRounds E d k T)) ≤
      expectedCardParallelRounds E d k T := by
    have hsum_le : ∑ t : Fin T,
          (c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) -
            expectedCardParallelRounds E d k T)) ≤
        ∑ t : Fin T,
          (expectedCardParallelRounds E d k (t.1 + 1) - expectedCardParallelRounds E d k t.1) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hmono := hmono_all (Nat.le_of_lt t.2)
      have hstep := expectedCardParallelRounds_step_ge hd hk t.1
      have h1 : c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) -
            expectedCardParallelRounds E d k T) ≤
          c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ) -
            expectedCardParallelRounds E d k t.1) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      linarith
    have hsum_eq : ∑ t : Fin T,
        (expectedCardParallelRounds E d k (t.1 + 1) - expectedCardParallelRounds E d k t.1) =
        expectedCardParallelRounds E d k T := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ expectedCardParallelRounds E d k (i + 1) -
        expectedCardParallelRounds E d k i), Finset.sum_range_sub]
      simp [expectedCardParallelRounds, runParallelRounds]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_eq] at hsum_le
    exact hsum_le
  have h1Tc : (0 : ℝ) < 1 + (T : ℝ) * c := by positivity
  have hrearr : (T : ℝ) * c * ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ)) ≤
      (1 + (T : ℝ) * c) * expectedCardParallelRounds E d k T := by linarith
  have hdiv : ((T : ℝ) * c / (1 + (T : ℝ) * c)) *
        ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ)) ≤
      expectedCardParallelRounds E d k T := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1Tc]; linarith
  have hmax_le : (maxMatchingCard E : ℝ) ≤ (Fintype.card L : ℝ) :=
    Nat.cast_le.2 (maxMatchingCard_le_card_left E)
  have hdiff : ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ)) -
        ((T : ℝ) * c / (1 + (T : ℝ) * c)) *
          ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ)) =
      ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ)) / (1 + (T : ℝ) * c) := by
    field_simp [h1Tc.ne']; ring
  have hrem : ((maxMatchingCard E : ℝ) - (Fintype.card L : ℝ) / (k : ℝ)) / (1 + (T : ℝ) * c) ≤
      (Fintype.card L : ℝ) / (1 + (T : ℝ) * c) := by
    refine div_le_div_of_nonneg_right ?_ h1Tc.le
    have hnn : (0 : ℝ) ≤ (Fintype.card L : ℝ) / (k : ℝ) := by positivity
    linarith
  linarith

@[simp]
theorem runParallelRounds_zero (E : L → R → Prop) (d k : ℕ) (coins : ParallelCoins L R d k 0) :
    runParallelRounds E d k 0 coins = Matching.empty E := by rfl

@[simp]
theorem expectedCardParallelRounds_zero [DecidableEq L] [DecidableEq R]
    (E : L → R → Prop) (d k : ℕ) :
    expectedCardParallelRounds E d k 0 = 0 := by
  simp [expectedCardParallelRounds]

@[gcongr]
theorem expectedCardParallelRounds_le_of_le [DecidableEq L] [DecidableEq R]
    (E : L → R → Prop) (d k : ℕ) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    expectedCardParallelRounds E d k T₁ ≤ expectedCardParallelRounds E d k T₂ := by
  induction T₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (expectedCardParallelRounds_mono E d k m)

theorem sum_runParallelRounds_card [DecidableEq L] [DecidableEq R]
    (E : L → R → Prop) (d k T : ℕ) :
    (∑ coins : ParallelCoins L R d k T, ((runParallelRounds E d k T coins).card : ℝ)) =
      (Fintype.card (ParallelCoins L R d k T) : ℝ) * expectedCardParallelRounds E d k T := by
  by_cases hne : Nonempty (ParallelCoins L R d k T)
  · have hpos : (Fintype.card (ParallelCoins L R d k T) : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 Fintype.card_pos).ne'
    rw [expectedCardParallelRounds, mul_div_cancel₀ _ hpos]
  · have : IsEmpty (ParallelCoins L R d k T) := not_nonempty_iff.1 hne
    simp [expectedCardParallelRounds]

end MultiRoundProcess

section BoundedRadiusLocality

variable {L R : Type*} [Fintype L] [Fintype R]

/-- One step of bipartite neighborhood expansion on a vertex pair `(S_L, S_R)`. -/
@[expose] noncomputable def ballStep (E : L → R → Prop) (S : Finset L × Finset R) :
    Finset L × Finset R := by
  classical
  exact (S.1 ∪ Finset.univ.filter (fun x : L ↦ ∃ y ∈ S.2, E x y),
         S.2 ∪ Finset.univ.filter (fun y : R ↦ ∃ x ∈ S.1, E x y))

/-- `r`-step bipartite neighborhood ball around `(S_L, S_R)`. -/
@[expose] noncomputable def bipartiteBall (E : L → R → Prop) :
    ℕ → Finset L × Finset R → Finset L × Finset R
  | 0, S => S
  | r + 1, S => ballStep E (bipartiteBall E r S)

@[simp]
lemma bipartiteBall_zero (E : L → R → Prop) (S : Finset L × Finset R) :
    bipartiteBall E 0 S = S := rfl

@[simp]
lemma bipartiteBall_succ (E : L → R → Prop) (r : ℕ) (S : Finset L × Finset R) :
    bipartiteBall E (r + 1) S = ballStep E (bipartiteBall E r S) := rfl

lemma mem_ballStep_fst_iff {E : L → R → Prop} {S : Finset L × Finset R} {x : L} :
    x ∈ (ballStep E S).1 ↔ x ∈ S.1 ∨ ∃ y ∈ S.2, E x y := by
  classical simp [ballStep]

lemma mem_ballStep_snd_iff {E : L → R → Prop} {S : Finset L × Finset R} {y : R} :
    y ∈ (ballStep E S).2 ↔ y ∈ S.2 ∨ ∃ x ∈ S.1, E x y := by
  classical simp [ballStep]

lemma subset_ballStep_fst (E : L → R → Prop) (S : Finset L × Finset R) :
    S.1 ⊆ (ballStep E S).1 := by
  classical simp [ballStep]

lemma subset_ballStep_snd (E : L → R → Prop) (S : Finset L × Finset R) :
    S.2 ⊆ (ballStep E S).2 := by
  classical simp [ballStep]

lemma mem_ballStep_snd {E : L → R → Prop} {S : Finset L × Finset R} {x : L} {y : R}
    (hx : x ∈ S.1) (hxy : E x y) : y ∈ (ballStep E S).2 := by
  classical
  simp only [ballStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨x, hx, hxy⟩

lemma mem_ballStep_fst {E : L → R → Prop} {S : Finset L × Finset R} {x : L} {y : R}
    (hy : y ∈ S.2) (hxy : E x y) : x ∈ (ballStep E S).1 := by
  classical
  simp only [ballStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨y, hy, hxy⟩

lemma bipartiteBall_mono_fst (E : L → R → Prop) (S : Finset L × Finset R) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : (bipartiteBall E r₁ S).1 ⊆ (bipartiteBall E r₂ S).1 := by
  induction r₂, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ _ _ ih => exact ih.trans (subset_ballStep_fst E _)

lemma bipartiteBall_mono_snd (E : L → R → Prop) (S : Finset L × Finset R) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : (bipartiteBall E r₁ S).2 ⊆ (bipartiteBall E r₂ S).2 := by
  induction r₂, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ _ _ ih => exact ih.trans (subset_ballStep_snd E _)

lemma bipartiteBall_add (E : L → R → Prop) (r₁ r₂ : ℕ) (S : Finset L × Finset R) :
    bipartiteBall E (r₁ + r₂) S = bipartiteBall E r₂ (bipartiteBall E r₁ S) := by
  induction r₂ with
  | zero => rfl
  | succ r₂ ih => exact congrArg (ballStep E) ih

/-- Size bound on the `r`-step bipartite ball under `HasDegreeBound E d`:
`|B_L| + |B_R| ≤ (d + 1)^r * (|S_L| + |S_R|)`. -/
theorem card_bipartiteBall_le {E : L → R → Prop} {d : ℕ} (hd : HasDegreeBound E d)
    (r : ℕ) (S : Finset L × Finset R) :
    (bipartiteBall E r S).1.card + (bipartiteBall E r S).2.card ≤
      (d + 1) ^ r * (S.1.card + S.2.card) := by
  classical
  induction r with
  | zero => simp [bipartiteBall]
  | succ r ih =>
    set B := bipartiteBall E r S
    have hL : (ballStep E B).1.card ≤ B.1.card + d * B.2.card := by
      have hsub : (Finset.univ.filter fun x : L ↦ ∃ y ∈ B.2, E x y) ⊆
          B.2.biUnion (fun y ↦ Finset.univ.filter fun x : L ↦ E x y) := fun x hx ↦ by
        rcases (Finset.mem_filter.1 hx).2 with ⟨y, hy, hxy⟩
        exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩⟩
      calc (ballStep E B).1.card
          ≤ B.1.card + (Finset.univ.filter fun x : L ↦ ∃ y ∈ B.2, E x y).card :=
            Finset.card_union_le _ _
        _ ≤ B.1.card + (B.2.biUnion (fun y ↦ Finset.univ.filter fun x : L ↦ E x y)).card :=
            Nat.add_le_add_left (Finset.card_le_card hsub) _
        _ ≤ B.1.card + ∑ y ∈ B.2, (Finset.univ.filter fun x : L ↦ E x y).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ B.1.card + ∑ _y ∈ B.2, d :=
            Nat.add_le_add_left (Finset.sum_le_sum fun y _ ↦ by
              simpa [rightDegree_eq_card_filter] using hd.2 y) _
        _ = B.1.card + d * B.2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : (ballStep E B).2.card ≤ B.2.card + d * B.1.card := by
      have hsub : (Finset.univ.filter fun y : R ↦ ∃ x ∈ B.1, E x y) ⊆
          B.1.biUnion (fun x ↦ Finset.univ.filter fun y : R ↦ E x y) := fun y hy ↦ by
        rcases (Finset.mem_filter.1 hy).2 with ⟨x, hx, hxy⟩
        exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩⟩
      calc (ballStep E B).2.card
          ≤ B.2.card + (Finset.univ.filter fun y : R ↦ ∃ x ∈ B.1, E x y).card :=
            Finset.card_union_le _ _
        _ ≤ B.2.card + (B.1.biUnion (fun x ↦ Finset.univ.filter fun y : R ↦ E x y)).card :=
            Nat.add_le_add_left (Finset.card_le_card hsub) _
        _ ≤ B.2.card + ∑ x ∈ B.1, (Finset.univ.filter fun y : R ↦ E x y).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ B.2.card + ∑ _x ∈ B.1, d :=
            Nat.add_le_add_left (Finset.sum_le_sum fun x _ ↦ by
              simpa [leftDegree_eq_card_filter] using hd.1 x) _
        _ = B.2.card + d * B.1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc (ballStep E B).1.card + (ballStep E B).2.card
        ≤ (B.1.card + d * B.2.card) + (B.2.card + d * B.1.card) := Nat.add_le_add hL hR
      _ = (d + 1) * (B.1.card + B.2.card) := by ring
      _ ≤ (d + 1) * ((d + 1) ^ r * (S.1.card + S.2.card)) := Nat.mul_le_mul_left _ ih
      _ = (d + 1) ^ (r + 1) * (S.1.card + S.2.card) := by ring

/-- Two bipartite relations `E₁, E₂` agree locally on `(S_L, S_R)` if they have identical incident
edges at every vertex of `S_L` and every vertex of `S_R`. -/
@[expose] def AgreeOnBall (E₁ E₂ : L → R → Prop) (S : Finset L × Finset R) : Prop :=
  (∀ x ∈ S.1, ∀ y, E₁ x y ↔ E₂ x y) ∧ (∀ y ∈ S.2, ∀ x, E₁ x y ↔ E₂ x y)

/-- Two matchings `M₁, M₂` agree locally on `(S_L, S_R)`. -/
def MatchingsAgreeOn (E₁ E₂ : L → R → Prop) (M₁ : Matching E₁) (M₂ : Matching E₂)
    (S : Finset L × Finset R) : Prop :=
  (∀ x ∈ S.1, M₁.partnerL x = M₂.partnerL x) ∧ (∀ y ∈ S.2, M₁.partnerR y = M₂.partnerR y)

lemma bipartiteBall_eq_of_agreeOnBall {E₁ E₂ : L → R → Prop} {S : Finset L × Finset R}
    {r : ℕ} (h : AgreeOnBall E₁ E₂ (bipartiteBall E₁ r S)) :
    bipartiteBall E₁ (r + 1) S = bipartiteBall E₂ (r + 1) S := by
  classical
  induction r with
  | zero =>
    simp only [bipartiteBall] at h ⊢
    ext a
    · simp only [ballStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact or_congr_right (exists_congr fun y ↦ and_congr_right fun hy ↦
        h.2 y (by simpa [bipartiteBall, ballStep] using hy) a)
    · simp only [ballStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact or_congr_right (exists_congr fun x ↦ and_congr_right fun hx ↦
        h.1 x (by simpa [bipartiteBall, ballStep] using hx) a)
  | succ r ih =>
    have hprev : AgreeOnBall E₁ E₂ (bipartiteBall E₁ r S) :=
      ⟨fun x hx ↦ h.1 x (subset_ballStep_fst E₁ _ hx),
       fun y hy ↦ h.2 y (subset_ballStep_snd E₁ _ hy)⟩
    have hEq := ih hprev
    simp only [bipartiteBall] at hEq ⊢
    rw [← hEq]
    ext a
    · simp only [ballStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact or_congr_right (exists_congr fun y ↦ and_congr_right fun hy ↦
        h.2 y (by simpa [bipartiteBall, ballStep] using hy) a)
    · simp only [ballStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact or_congr_right (exists_congr fun x ↦ and_congr_right fun hx ↦
        h.1 x (by simpa [bipartiteBall, ballStep] using hx) a)

/-- Any `P : AugPath E M ℓ` that touches `S` stays inside `bipartiteBall E (2 * ℓ + 1) S`. -/
private lemma augPath_mem_ball {E : L → R → Prop} {M : Matching E} {ℓ : ℕ}
    (P : AugPath E M ℓ) {S : Finset L × Finset R}
    (htouch : (∃ i, P.lefts i ∈ S.1) ∨ (∃ i, P.rights i ∈ S.2)) :
    (∀ i, P.lefts i ∈ (bipartiteBall E (2 * ℓ + 1) S).1) ∧
    (∀ i, P.rights i ∈ (bipartiteBall E (2 * ℓ + 1) S).2) := by
  have hstepL_R : ∀ (r : ℕ) (i : Fin (ℓ + 1)), P.lefts i ∈ (bipartiteBall E r S).1 →
      P.rights i ∈ (bipartiteBall E (r + 1) S).2 := fun r i hi ↦
    mem_ballStep_snd hi (P.step_edge i)
  have hstepR_L : ∀ (r : ℕ) (i : Fin (ℓ + 1)), P.rights i ∈ (bipartiteBall E r S).2 →
      P.lefts i ∈ (bipartiteBall E (r + 1) S).1 := fun r i hi ↦
    mem_ballStep_fst hi (P.step_edge i)
  have hstepR_Lsucc : ∀ (r : ℕ) (i : Fin ℓ), P.rights i.castSucc ∈ (bipartiteBall E r S).2 →
      P.lefts i.succ ∈ (bipartiteBall E (r + 1) S).1 := fun r i hi ↦
    mem_ballStep_fst hi (M.adj_of_partnerR (P.step_matched i))
  have hstepLsucc_R : ∀ (r : ℕ) (i : Fin ℓ), P.lefts i.succ ∈ (bipartiteBall E r S).1 →
      P.rights i.castSucc ∈ (bipartiteBall E (r + 1) S).2 := fun r i hi ↦
    mem_ballStep_snd hi (M.adj_of_partnerL _ _ (P.partnerL_lefts_succ i))
  -- Reachability from index `i₀` to index `j` in `2 * |j - i₀|` steps
  have hfwd : ∀ (d : ℕ) (i₀ j : Fin (ℓ + 1)), j.1 = i₀.1 + d →
      (P.lefts i₀ ∈ S.1 → P.lefts j ∈ (bipartiteBall E (2 * d) S).1) ∧
      (P.rights i₀ ∈ S.2 → P.rights j ∈ (bipartiteBall E (2 * d) S).2) := by
    intro d; induction d with
    | zero =>
      intro i₀ j hj; have : j = i₀ := Fin.ext hj; subst this; exact ⟨id, id⟩
    | succ d ih =>
      intro i₀ j hj
      let prev : Fin (ℓ + 1) := ⟨i₀.1 + d, by omega⟩
      let idx : Fin ℓ := ⟨i₀.1 + d, by omega⟩
      have hprev : prev = idx.castSucc := Fin.ext rfl
      have hj_s : j = idx.succ := Fin.ext (by simp [idx, hj]; omega)
      obtain ⟨ihL, ihR⟩ := ih i₀ prev rfl
      refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
      · have h1 := hstepL_R (2 * d) prev (ihL hL)
        have h2 := hstepR_Lsucc (2 * d + 1) idx (hprev ▸ h1)
        simpa [hj_s, show 2 * (d + 1) = 2 * d + 1 + 1 by omega] using h2
      · have h1 := hstepR_Lsucc (2 * d) idx (hprev ▸ ihR hR)
        have h2 := hstepL_R (2 * d + 1) j (hj_s ▸ h1)
        simpa [show 2 * (d + 1) = 2 * d + 1 + 1 by omega] using h2
  have hbwd : ∀ (d : ℕ) (i₀ j : Fin (ℓ + 1)), j.1 + d = i₀.1 →
      (P.lefts i₀ ∈ S.1 → P.lefts j ∈ (bipartiteBall E (2 * d) S).1) ∧
      (P.rights i₀ ∈ S.2 → P.rights j ∈ (bipartiteBall E (2 * d) S).2) := by
    intro d; induction d with
    | zero =>
      intro i₀ j hj; have : j = i₀ := Fin.ext (by omega); subst this; exact ⟨id, id⟩
    | succ d ih =>
      intro i₀ j hj
      let nxt : Fin (ℓ + 1) := ⟨j.1 + 1, by omega⟩
      let idx : Fin ℓ := ⟨j.1, by omega⟩
      have hnxt : nxt = idx.succ := Fin.ext rfl
      have hj_c : j = idx.castSucc := Fin.ext rfl
      obtain ⟨ihL, ihR⟩ := ih i₀ nxt (by dsimp [nxt]; omega)
      refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
      · have h1 := hstepLsucc_R (2 * d) idx (hnxt ▸ ihL hL)
        have h2 := hstepR_L (2 * d + 1) j (hj_c ▸ h1)
        simpa [show 2 * (d + 1) = 2 * d + 1 + 1 by omega] using h2
      · have h1 := hstepR_L (2 * d) nxt (ihR hR)
        have h2 := hstepLsucc_R (2 * d + 1) idx (hnxt ▸ h1)
        simpa [hj_c, show 2 * (d + 1) = 2 * d + 1 + 1 by omega] using h2
  have hreach_L : ∀ i₀ j : Fin (ℓ + 1), P.lefts i₀ ∈ S.1 →
      P.lefts j ∈ (bipartiteBall E (2 * ℓ) S).1 := fun i₀ j hL ↦ by
    by_cases h : i₀.1 ≤ j.1
    · exact bipartiteBall_mono_fst E S (show 2 * (j.1 - i₀.1) ≤ 2 * ℓ by omega)
        ((hfwd (j.1 - i₀.1) i₀ j (by omega)).1 hL)
    · exact bipartiteBall_mono_fst E S (show 2 * (i₀.1 - j.1) ≤ 2 * ℓ by omega)
        ((hbwd (i₀.1 - j.1) i₀ j (by omega)).1 hL)
  have hreach_R : ∀ i₀ j : Fin (ℓ + 1), P.rights i₀ ∈ S.2 →
      P.rights j ∈ (bipartiteBall E (2 * ℓ) S).2 := fun i₀ j hR ↦ by
    by_cases h : i₀.1 ≤ j.1
    · exact bipartiteBall_mono_snd E S (show 2 * (j.1 - i₀.1) ≤ 2 * ℓ by omega)
        ((hfwd (j.1 - i₀.1) i₀ j (by omega)).2 hR)
    · exact bipartiteBall_mono_snd E S (show 2 * (i₀.1 - j.1) ≤ 2 * ℓ by omega)
        ((hbwd (i₀.1 - j.1) i₀ j (by omega)).2 hR)
  rcases htouch with ⟨i₀, hL⟩ | ⟨i₀, hR⟩
  · exact ⟨fun j ↦ bipartiteBall_mono_fst E S (Nat.le_succ _) (hreach_L i₀ j hL),
      fun j ↦ hstepL_R (2 * ℓ) j (hreach_L i₀ j hL)⟩
  · exact ⟨fun j ↦ hstepR_L (2 * ℓ) j (hreach_R i₀ j hR),
      fun j ↦ bipartiteBall_mono_snd E S (Nat.le_succ _) (hreach_R i₀ j hR)⟩

/-- Lift an `AugPath E₁ M₁ ℓ` whose vertices lie in `B` to `AugPath E₂ M₂ ℓ` when `E₁, E₂` and
`M₁, M₂` agree on `B`. -/
private def liftAugPath {E₁ E₂ : L → R → Prop} {M₁ : Matching E₁} {M₂ : Matching E₂} {ℓ : ℕ}
    {B : Finset L × Finset R}
    (hE : AgreeOnBall E₁ E₂ B) (hM : MatchingsAgreeOn E₁ E₂ M₁ M₂ B)
    (P : AugPath E₁ M₁ ℓ) (hPL : ∀ i, P.lefts i ∈ B.1) (hPR : ∀ i, P.rights i ∈ B.2) :
    AugPath E₂ M₂ ℓ where
  lefts := P.lefts
  rights := P.rights
  injective_lefts := P.injective_lefts
  injective_rights := P.injective_rights
  start_free := by rw [← hM.1 _ (hPL 0)]; exact P.start_free
  end_free := by rw [← hM.2 _ (hPR (Fin.last ℓ))]; exact P.end_free
  step_edge i := (hE.1 _ (hPL i) _).1 (P.step_edge i)
  step_matched i := by rw [← hM.2 _ (hPR i.castSucc)]; exact P.step_matched i

omit [Fintype L] [Fintype R] in
private lemma liftAugPath_roundtrip {E₁ E₂ : L → R → Prop} {M₁ : Matching E₁} {M₂ : Matching E₂}
    {ℓ : ℕ} {B : Finset L × Finset R}
    (hE : AgreeOnBall E₁ E₂ B) (hM : MatchingsAgreeOn E₁ E₂ M₁ M₂ B)
    (hE' : AgreeOnBall E₂ E₁ B) (hM' : MatchingsAgreeOn E₂ E₁ M₂ M₁ B)
    (P : AugPath E₂ M₂ ℓ) (hPL : ∀ i, P.lefts i ∈ B.1) (hPR : ∀ i, P.rights i ∈ B.2) :
    liftAugPath hE hM (liftAugPath hE' hM' P hPL hPR) hPL hPR = P := by
  ext i <;> rfl

/-- **One-round locality**: if `E₁, E₂` and `M₁, M₂` agree on `bipartiteBall E₁ (4 * ℓ + 2) S`,
then `thinningStep E₁ M₁ ℓ K hK ω` and `thinningStep E₂ M₂ ℓ K hK ω` agree on `S` for EVERY `ω`. -/
theorem thinningStep_agreeOn {E₁ E₂ : L → R → Prop} {M₁ : Matching E₁} {M₂ : Matching E₂}
    {ℓ K : ℕ} (hK : 0 < K) {S : Finset L × Finset R}
    (hE : AgreeOnBall E₁ E₂ (bipartiteBall E₁ (4 * ℓ + 2) S))
    (hM : MatchingsAgreeOn E₁ E₂ M₁ M₂ (bipartiteBall E₁ (4 * ℓ + 2) S))
    (ω : PathCoinTable L R ℓ K) :
    MatchingsAgreeOn E₁ E₂ (thinningStep E₁ M₁ ℓ K hK ω) (thinningStep E₂ M₂ ℓ K hK ω) S := by
  set B₁ := bipartiteBall E₁ (2 * ℓ + 1) S
  set B₂ := bipartiteBall E₁ (4 * ℓ + 2) S
  have hB₁_sub : B₁.1 ⊆ B₂.1 ∧ B₁.2 ⊆ B₂.2 :=
    ⟨bipartiteBall_mono_fst E₁ S (by omega), bipartiteBall_mono_snd E₁ S (by omega)⟩
  have hB₂_eq : B₂ = bipartiteBall E₁ (2 * ℓ + 1) B₁ := by
    dsimp only [B₁, B₂]; rw [← bipartiteBall_add, show 2 * ℓ + 1 + (2 * ℓ + 1) = 4 * ℓ + 2 by omega]
  have hE_B₁ : AgreeOnBall E₁ E₂ B₁ :=
    ⟨fun x hx ↦ hE.1 x (hB₁_sub.1 hx), fun y hy ↦ hE.2 y (hB₁_sub.2 hy)⟩
  have hM_B₁ : MatchingsAgreeOn E₁ E₂ M₁ M₂ B₁ :=
    ⟨fun x hx ↦ hM.1 x (hB₁_sub.1 hx), fun y hy ↦ hM.2 y (hB₁_sub.2 hy)⟩
  have hE_B₁_symm : AgreeOnBall E₂ E₁ B₁ :=
    ⟨fun x hx y ↦ (hE_B₁.1 x hx y).symm, fun y hy x ↦ (hE_B₁.2 y hy x).symm⟩
  have hM_B₁_symm : MatchingsAgreeOn E₂ E₁ M₂ M₁ B₁ :=
    ⟨fun x hx ↦ (hM_B₁.1 x hx).symm, fun y hy ↦ (hM_B₁.2 y hy).symm⟩
  have hE_symm : AgreeOnBall E₂ E₁ B₂ :=
    ⟨fun x hx y ↦ (hE.1 x hx y).symm, fun y hy x ↦ (hE.2 y hy x).symm⟩
  have hM_symm : MatchingsAgreeOn E₂ E₁ M₂ M₁ B₂ :=
    ⟨fun x hx ↦ (hM.1 x hx).symm, fun y hy ↦ (hM.2 y hy).symm⟩
  have hball_eq_1 : bipartiteBall E₂ (2 * ℓ + 1) S = B₁ := by
    have hprev : AgreeOnBall E₁ E₂ (bipartiteBall E₁ (2 * ℓ) S) :=
      ⟨fun x hx ↦ hE.1 x (bipartiteBall_mono_fst E₁ S (by omega) hx),
       fun y hy ↦ hE.2 y (bipartiteBall_mono_snd E₁ S (by omega) hy)⟩
    exact (bipartiteBall_eq_of_agreeOnBall hprev).symm
  have hball_eq_2 : bipartiteBall E₂ (2 * ℓ + 1) B₁ = B₂ := by
    have hprev : AgreeOnBall E₁ E₂ (bipartiteBall E₁ (4 * ℓ + 1) S) :=
      ⟨fun x hx ↦ hE.1 x (bipartiteBall_mono_fst E₁ S (by omega) hx),
       fun y hy ↦ hE.2 y (bipartiteBall_mono_snd E₁ S (by omega) hy)⟩
    have heq' := bipartiteBall_eq_of_agreeOnBall hprev
    rw [show 4 * ℓ + 1 + 1 = 4 * ℓ + 2 by omega] at heq'
    rw [← hball_eq_1, ← bipartiteBall_add,
      show 2 * ℓ + 1 + (2 * ℓ + 1) = 4 * ℓ + 2 by omega, ← heq']
  have hsurv_fwd : ∀ (P : AugPath E₁ M₁ ℓ) (hPL : ∀ i, P.lefts i ∈ B₁.1)
      (hPR : ∀ i, P.rights i ∈ B₁.2),
      P ∈ thinningSurviving E₁ M₁ ℓ K hK ω ↔
        liftAugPath hE_B₁ hM_B₁ P hPL hPR ∈ thinningSurviving E₂ M₂ ℓ K hK ω := by
    intro P hPL hPR
    rw [mem_thinningSurviving, mem_thinningSurviving]
    have hkey : (liftAugPath hE_B₁ hM_B₁ P hPL hPR).key = P.key := rfl
    rw [hkey]
    refine and_congr_right fun _ ↦ ⟨fun h Q₂ hnd hne ↦ ?_, fun h Q₁ hnd hne ↦ ?_⟩
    · have hQ₂_touch : (∃ i, Q₂.lefts i ∈ B₁.1) ∨ (∃ i, Q₂.rights i ∈ B₁.2) := by
        have := (AugPath.disjoint_iff _ _).not.1 hnd; push Not at this
        by_cases hL : ∃ i j, P.lefts i = Q₂.lefts j
        · rcases hL with ⟨i, j, hij⟩; exact Or.inl ⟨j, hij ▸ hPL i⟩
        · rcases this (by push Not at hL; exact hL) with ⟨i, j, hij⟩
          exact Or.inr ⟨j, hij ▸ hPR i⟩
      have hQ₂_in := augPath_mem_ball Q₂ hQ₂_touch
      rw [hball_eq_2] at hQ₂_in
      let Q₁ := liftAugPath hE_symm hM_symm Q₂ hQ₂_in.1 hQ₂_in.2
      have hnd₁ : ¬ P.Disjoint Q₁ := by simpa [AugPath.disjoint_iff, Q₁, liftAugPath] using hnd
      have hne₁ : Q₁ ≠ P := fun heq ↦ hne (AugPath.key_injective (by
        have := congrArg AugPath.key heq; simpa [Q₁, liftAugPath, AugPath.key] using this))
      exact h Q₁ hnd₁ hne₁
    · have hQ₁_touch : (∃ i, Q₁.lefts i ∈ B₁.1) ∨ (∃ i, Q₁.rights i ∈ B₁.2) := by
        have := (AugPath.disjoint_iff _ _).not.1 hnd; push Not at this
        by_cases hL : ∃ i j, P.lefts i = Q₁.lefts j
        · rcases hL with ⟨i, j, hij⟩; exact Or.inl ⟨j, hij ▸ hPL i⟩
        · rcases this (by push Not at hL; exact hL) with ⟨i, j, hij⟩
          exact Or.inr ⟨j, hij ▸ hPR i⟩
      have hQ₁_in := augPath_mem_ball Q₁ hQ₁_touch
      rw [← hB₂_eq] at hQ₁_in
      let Q₂ := liftAugPath hE hM Q₁ hQ₁_in.1 hQ₁_in.2
      have hnd₂ : ¬ (liftAugPath hE_B₁ hM_B₁ P hPL hPR).Disjoint Q₂ := by
        simpa [AugPath.disjoint_iff, Q₂, liftAugPath] using hnd
      have hne₂ : Q₂ ≠ liftAugPath hE_B₁ hM_B₁ P hPL hPR := fun heq ↦ hne (AugPath.key_injective (by
        have := congrArg AugPath.key heq; simpa [Q₂, liftAugPath, AugPath.key] using this))
      exact h Q₂ hnd₂ hne₂
  constructor
  · intro x hx
    refine Option.ext fun y ↦ ?_
    simp only [thinningStep, Matching.augmentMany_partnerL_eq_some_iff]
    constructor
    · rintro (⟨P, hP, i, hPi, rfl⟩ | ⟨hM1, hno⟩)
      · have hPin := augPath_mem_ball P (Or.inl ⟨i, hPi ▸ hx⟩)
        left; exact ⟨liftAugPath hE_B₁ hM_B₁ P hPin.1 hPin.2,
          (hsurv_fwd P hPin.1 hPin.2).1 hP, i, hPi, rfl⟩
      · right
        refine ⟨(hM.1 x (bipartiteBall_mono_fst E₁ S (r₁ := 0) (Nat.zero_le _) hx)).symm.trans hM1,
          ?_⟩
        intro P₂ hP₂ i hPi
        have hP₂in := augPath_mem_ball P₂ (Or.inl ⟨i, hPi ▸ hx⟩)
        rw [hball_eq_1] at hP₂in
        let P₁ := liftAugPath hE_B₁_symm hM_B₁_symm P₂ hP₂in.1 hP₂in.2
        have hP₁_surv : P₁ ∈ thinningSurviving E₁ M₁ ℓ K hK ω :=
          (hsurv_fwd P₁ hP₂in.1 hP₂in.2).2 (by rw [liftAugPath_roundtrip]; exact hP₂)
        exact hno P₁ hP₁_surv i hPi
    · rintro (⟨P₂, hP₂, i, hPi, rfl⟩ | ⟨hM2, hno⟩)
      · have hP₂in := augPath_mem_ball P₂ (Or.inl ⟨i, hPi ▸ hx⟩)
        rw [hball_eq_1] at hP₂in
        let P₁ := liftAugPath hE_B₁_symm hM_B₁_symm P₂ hP₂in.1 hP₂in.2
        left
        exact ⟨P₁, (hsurv_fwd P₁ hP₂in.1 hP₂in.2).2 (by rw [liftAugPath_roundtrip]; exact hP₂),
          i, hPi, rfl⟩
      · right
        refine ⟨(hM.1 x (bipartiteBall_mono_fst E₁ S (r₁ := 0) (Nat.zero_le _) hx)).trans hM2, ?_⟩
        intro P₁ hP₁ i hPi
        have hP₁in := augPath_mem_ball P₁ (Or.inl ⟨i, hPi ▸ hx⟩)
        exact hno (liftAugPath hE_B₁ hM_B₁ P₁ hP₁in.1 hP₁in.2)
          ((hsurv_fwd P₁ hP₁in.1 hP₁in.2).1 hP₁) i hPi
  · intro y hy
    refine Option.ext fun x ↦ ?_
    simp only [thinningStep, Matching.augmentMany_partnerR_eq_some_iff]
    constructor
    · rintro (⟨P, hP, j, hPj, rfl⟩ | ⟨hM1, hno⟩)
      · have hPin := augPath_mem_ball P (Or.inr ⟨j, hPj ▸ hy⟩)
        left; exact ⟨liftAugPath hE_B₁ hM_B₁ P hPin.1 hPin.2,
          (hsurv_fwd P hPin.1 hPin.2).1 hP, j, hPj, rfl⟩
      · right
        refine ⟨(hM.2 y (bipartiteBall_mono_snd E₁ S (r₁ := 0) (Nat.zero_le _) hy)).symm.trans hM1,
          ?_⟩
        intro P₂ hP₂ j hPj
        have hP₂in := augPath_mem_ball P₂ (Or.inr ⟨j, hPj ▸ hy⟩)
        rw [hball_eq_1] at hP₂in
        let P₁ := liftAugPath hE_B₁_symm hM_B₁_symm P₂ hP₂in.1 hP₂in.2
        have hP₁_surv : P₁ ∈ thinningSurviving E₁ M₁ ℓ K hK ω :=
          (hsurv_fwd P₁ hP₂in.1 hP₂in.2).2 (by rw [liftAugPath_roundtrip]; exact hP₂)
        exact hno P₁ hP₁_surv j hPj
    · rintro (⟨P₂, hP₂, j, hPj, rfl⟩ | ⟨hM2, hno⟩)
      · have hP₂in := augPath_mem_ball P₂ (Or.inr ⟨j, hPj ▸ hy⟩)
        rw [hball_eq_1] at hP₂in
        let P₁ := liftAugPath hE_B₁_symm hM_B₁_symm P₂ hP₂in.1 hP₂in.2
        left
        exact ⟨P₁, (hsurv_fwd P₁ hP₂in.1 hP₂in.2).2 (by rw [liftAugPath_roundtrip]; exact hP₂),
          j, hPj, rfl⟩
      · right
        refine ⟨(hM.2 y (bipartiteBall_mono_snd E₁ S (r₁ := 0) (Nat.zero_le _) hy)).trans hM2, ?_⟩
        intro P₁ hP₁ j hPj
        have hP₁in := augPath_mem_ball P₁ (Or.inr ⟨j, hPj ▸ hy⟩)
        exact hno (liftAugPath hE_B₁ hM_B₁ P₁ hP₁in.1 hP₁in.2)
          ((hsurv_fwd P₁ hP₁in.1 hP₁in.2).1 hP₁) j hPj

/-- **`T`-round locality of `runParallelRounds`**: if `E₁` and `E₂` agree on
`bipartiteBall E₁ (4 * k * T) S`, then `runParallelRounds E₁ d k T coins` and
`runParallelRounds E₂ d k T coins` agree on `S` for EVERY `coins`. -/
theorem runParallelRounds_agreeOn_of_ball {E₁ E₂ : L → R → Prop} {d k : ℕ}
    (T : ℕ) {S : Finset L × Finset R}
    (hE : AgreeOnBall E₁ E₂ (bipartiteBall E₁ (4 * k * T) S))
    (coins : ParallelCoins L R d k T) :
    MatchingsAgreeOn E₁ E₂ (runParallelRounds E₁ d k T coins)
      (runParallelRounds E₂ d k T coins) S := by
  induction T generalizing S with
  | zero =>
    exact ⟨fun _ _ ↦ by simp [runParallelRounds], fun _ _ ↦ by simp [runParallelRounds]⟩
  | succ T ih =>
    simp only [runParallelRounds]
    set ℓ := (coins (Fin.last T)).1
    have hℓ_le : 4 * ℓ.1 + 2 ≤ 4 * k := by omega
    have hmul : 4 * k * (T + 1) = 4 * k + 4 * k * T := by ring
    set S' := bipartiteBall E₁ (4 * ℓ.1 + 2) S
    have hS'_sub : S'.1 ⊆ (bipartiteBall E₁ (4 * k) S).1 ∧
        S'.2 ⊆ (bipartiteBall E₁ (4 * k) S).2 :=
      ⟨bipartiteBall_mono_fst E₁ S hℓ_le, bipartiteBall_mono_snd E₁ S hℓ_le⟩
    have hball_sub : ∀ r, (bipartiteBall E₁ r S').1 ⊆ (bipartiteBall E₁ (r + 4 * k) S).1 ∧
        (bipartiteBall E₁ r S').2 ⊆ (bipartiteBall E₁ (r + 4 * k) S).2 := fun r ↦ by
      rw [show r + 4 * k = 4 * k + r by omega, bipartiteBall_add]
      -- monotonicity in `S`
      induction r with
      | zero => exact hS'_sub
      | succ r ihr =>
        constructor
        · intro x hx
          simp only [bipartiteBall, ballStep, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx ⊢
          rcases hx with hx | ⟨y, hy, hxy⟩
          · exact Or.inl (ihr.1 hx)
          · exact Or.inr ⟨y, ihr.2 hy, hxy⟩
        · intro y hy
          simp only [bipartiteBall, ballStep, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and] at hy ⊢
          rcases hy with hy | ⟨x, hx, hxy⟩
          · exact Or.inl (ihr.2 hy)
          · exact Or.inr ⟨x, ihr.1 hx, hxy⟩
    have hE_prev : AgreeOnBall E₁ E₂ (bipartiteBall E₁ (4 * k * T) S') := by
      have hs := hball_sub (4 * k * T)
      rw [show 4 * k * T + 4 * k = 4 * k * (T + 1) by ring] at hs
      exact ⟨fun x hx ↦ hE.1 x (hs.1 hx), fun y hy ↦ hE.2 y (hs.2 hy)⟩
    have hM_prev := ih hE_prev (fun t ↦ coins t.castSucc)
    have hE_S' : AgreeOnBall E₁ E₂ S' :=
      ⟨fun x hx ↦ hE.1 x (bipartiteBall_mono_fst E₁ S (by nlinarith) hx),
       fun y hy ↦ hE.2 y (bipartiteBall_mono_snd E₁ S (by nlinarith) hy)⟩
    exact thinningStep_agreeOn (thinningCoinMod_pos d k) hE_S' hM_prev ((coins (Fin.last T)).2 ℓ)

/-- Corollary: exact `(4 * k * T)`-radius locality for left-vertex matchedness `IsMatchedL u`. -/
theorem runParallelRounds_isMatchedL_eq_of_ball_agree {E₁ E₂ : L → R → Prop} {d k T : ℕ}
    {u : L} (hE : AgreeOnBall E₁ E₂ (bipartiteBall E₁ (4 * k * T) ({u}, ∅)))
    (coins : ParallelCoins L R d k T) :
    (runParallelRounds E₁ d k T coins).IsMatchedL u ↔
      (runParallelRounds E₂ d k T coins).IsMatchedL u := by
  have h := (runParallelRounds_agreeOn_of_ball T hE coins).1 u (by simp)
  rw [Matching.isMatchedL_iff_isSome, Matching.isMatchedL_iff_isSome, h]

end BoundedRadiusLocality

end PaperLib.BipartiteMatching
