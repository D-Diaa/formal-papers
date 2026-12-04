module

public import PaperLib.Computability.ProbabilisticPolynomial.InnerProductSimilarity

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Metric Batch Reduction and Subquadratic Batch Hamming Nearest Neighbors

This module establishes two results on exact batch nearest-neighbor search:

1. **Adaptive black-box witness-oracle reduction** (`batchNearestNeighborFromOracle`): given any
   integer-valued dissimilarity `dist : X → X → ℕ` bounded by `maxDist` on `n` database points `D`
   and `n` query points `Q`, a Bichromatic Closest-Pair witness oracle invoked only on subset pairs
   `(R', B')` of cardinality at most `s` computes the exact minimum distance
   $\min_{i \in \mathrm{Fin}\ n} \mathrm{dist}(D_i, Q_j)$ for all $j \in \mathrm{Fin}\ n$ using at
   most $\mathrm{maxDist} \cdot (n + \lceil n / s \rceil^2)$ oracle calls (at most
   $10 \cdot \mathrm{maxDist} \cdot n$ calls on subsets of size at most $\lfloor \sqrt{n} \rfloor$).
2. **Subquadratic randomized multi-output De Morgan circuits for Batch Hamming Nearest Neighbors**
   (`exists_pure_subquadratic_batchHammingNearestNeighbor`): via $s$-stripe query repetition and
   rectangular polynomial evaluation, all $n$ exact nearest-neighbor distances in $\{0, 1\}^d$ for
   $d \le c \log n$ are computed simultaneously in $\lfloor n^{2 - 1 / (U c \log^2 c)} \rfloor_+$
   gates with joint error probability at most $1 / n$.

## Main declarations

- `Computability.IsClosestPairWitnessOracle` and `Computability.batchNearestNeighborFromOracle`:
  trace-verified black-box reduction from Batch Metric Nearest Neighbors to Bichromatic Closest
  Pair.
- `Computability.eval_batchNearestNeighborFromOracle`,
  `Computability.calls_batchNearestNeighborFromOracle_le`, and
  `Computability.calls_batchNearestNeighborFromOracle_sqrt_le`: exactness, subset-size bound, and
  $O(\mathrm{maxDist} \cdot (n + \lceil n / s \rceil^2))$ / $O(\mathrm{maxDist} \cdot n)$ call
  bounds.
- `Computability.hammingMinDist`, `Computability.batchHammingMinDistOneHot`,
  `Computability.exactMinDistFromAtMostCircuit`,
  `Computability.hasRandMultiCircuitSize_batchAtMost_of_sampler`, and
  `Computability.exists_pure_subquadratic_batchHammingNearestNeighbor`: exact Batch Hamming Nearest
  Neighbor multi-output circuit complexity.
-/

@[expose] public section

namespace Computability

/-! ### Adaptive Black-Box Reduction from Batch Nearest Neighbors to Bichromatic Closest Pair -/

/-- Specification of a Bichromatic Closest-Pair witness oracle for database `D : Fin n → X`,
queries `Q : Fin n → X`, and dissimilarity `dist : X → X → ℕ`: on finite index subsets
`R, B : Finset (Fin n)` and threshold `k`, returning `some (i, j)` certifies `i ∈ R`, `j ∈ B`, and
`dist (D i) (Q j) ≤ k`, while returning `none` certifies `k < dist (D i) (Q j)` for all `i ∈ R`,
`j ∈ B`. -/
def IsClosestPairWitnessOracle {X : Type*} {n : ℕ} (D Q : Fin n → X) (dist : X → X → ℕ)
    (oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)) : Prop :=
  (∀ R B k i j, oracle R B k = some (i, j) → i ∈ R ∧ j ∈ B ∧ dist (D i) (Q j) ≤ k) ∧
  (∀ R B k, oracle R B k = none → ∀ i ∈ R, ∀ j ∈ B, k < dist (D i) (Q j))

/-- Contiguous block `{idx : Fin n | idx.val / s = a}` of size at most `s`. -/
def groupIndexSet (n s a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun idx : Fin n ↦ idx.val / s = a

/-- Every contiguous block `groupIndexSet n s a` ($s \ge 1$) has cardinality at most `s`. -/
lemma card_groupIndexSet_le (n : ℕ) {s : ℕ} (hs : 1 ≤ s) (a : ℕ) :
    (groupIndexSet n s a).card ≤ s := by
  have hinj : Set.InjOn (fun idx : Fin n ↦ (⟨idx.val % s, Nat.mod_lt _ hs⟩ : Fin s))
      (groupIndexSet n s a) := by
    intro x hx y hy hmod
    have hdx : x.val / s = a := (Finset.mem_filter.mp hx).2
    have hdy : y.val / s = a := (Finset.mem_filter.mp hy).2
    have hmx : x.val % s = y.val % s := congrArg Fin.val hmod
    apply Fin.ext
    have hx_eq := Nat.div_add_mod x.val s
    have hy_eq := Nat.div_add_mod y.val s
    rw [hdx] at hx_eq
    rw [hdy, ← hmx] at hy_eq
    omega
  calc (groupIndexSet n s a).card
      ≤ (Finset.univ : Finset (Fin s)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = s := Fintype.card_fin s

/-- Every index `idx : Fin n` ($s \ge 1$) lies in `groupIndexSet n s (idx.val / s)` with quotient
`idx.val / s < (n + s - 1) / s`. -/
lemma mem_groupIndexSet_div {n s : ℕ} (hs : 1 ≤ s) (idx : Fin n) :
    idx.val / s < (n + s - 1) / s ∧ idx ∈ groupIndexSet n s (idx.val / s) := by
  refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, rfl⟩⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 idx)
  have hcover : n ≤ ((n + s - 1) / s) * s := by
    rw [mul_comm]
    have hdiv := Nat.div_add_mod (n + s - 1) s
    have hrem : (n + s - 1) % s < s := Nat.mod_lt _ hs
    omega
  exact (Nat.div_lt_iff_lt_mul hs).mpr (lt_of_lt_of_le idx.isLt hcover)

/-- Inner while-loop on group pair `(R', B')` at threshold `k`, recording the set of matched blue
indices removed from `B'` together with the exact trace of `(R_call, B_call, k_call)` oracle
queries executed. -/
def groupPairTraceLoop {n : ℕ}
    (oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n))
    (R' : Finset (Fin n)) (k : ℕ) :
    ℕ → Finset (Fin n) → Finset (Fin n) × List (Finset (Fin n) × Finset (Fin n) × ℕ)
  | 0, _ => (∅, [])
  | fuel + 1, B' =>
    match oracle R' B' k with
    | none => (∅, [(R', B', k)])
    | some (_, j) =>
      if j ∈ B' then
        let res := groupPairTraceLoop oracle R' k fuel (B'.erase j)
        (insert j res.1, (R', B', k) :: res.2)
      else
        (∅, [(R', B', k)])

private lemma groupPairTraceLoop_spec {X : Type*} {n : ℕ} {D Q : Fin n → X} {dist : X → X → ℕ}
    {oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)}
    (horacle : IsClosestPairWitnessOracle D Q dist oracle) (R' : Finset (Fin n)) (k : ℕ) :
    ∀ (fuel : ℕ) (B' : Finset (Fin n)), B'.card < fuel →
      let res := groupPairTraceLoop oracle R' k fuel B'
      res.1 ⊆ B' ∧
      res.2.length = res.1.card + 1 ∧
      (∀ q ∈ res.2, q.1 = R' ∧ q.2.1 ⊆ B' ∧ q.2.2 = k) ∧
      (∀ j ∈ res.1, ∃ i ∈ R', dist (D i) (Q j) ≤ k) ∧
      (∀ j ∈ B' \ res.1, ∀ i ∈ R', k < dist (D i) (Q j))
  | 0, B', hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, B', hlt => by
    dsimp only [groupPairTraceLoop]
    cases hcall : oracle R' B' k with
    | none =>
      refine ⟨Finset.empty_subset B', by simp, ?_, fun _ hj ↦ absurd hj (Finset.notMem_empty _), ?_⟩
      · intro q hq
        rcases List.mem_singleton.mp hq with rfl
        exact ⟨rfl, Finset.Subset.refl B', rfl⟩
      · intro j hj i hi
        exact horacle.2 R' B' k hcall i hi j (Finset.mem_sdiff.mp hj).1
    | some ij =>
      rcases ij with ⟨i₀, j₀⟩
      rcases horacle.1 R' B' k i₀ j₀ hcall with ⟨hi₀, hj₀, hd₀⟩
      simp only [hj₀, ↓reduceIte]
      have hcard_er : (B'.erase j₀).card < fuel := by
        have hpos : 0 < B'.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
        rw [Finset.card_erase_of_mem hj₀]
        omega
      rcases groupPairTraceLoop_spec horacle R' k fuel (B'.erase j₀) hcard_er with
        ⟨hsub, hlen, htr, hsound, hexh⟩
      have hj₀_not_res : j₀ ∉ (groupPairTraceLoop oracle R' k fuel (B'.erase j₀)).1 :=
        fun hm ↦ Finset.notMem_erase j₀ B' (hsub hm)
      have hcard_ins :
          (insert j₀ (groupPairTraceLoop oracle R' k fuel (B'.erase j₀)).1).card =
            (groupPairTraceLoop oracle R' k fuel (B'.erase j₀)).1.card + 1 :=
        Finset.card_insert_of_notMem hj₀_not_res
      refine ⟨Finset.insert_subset hj₀ (hsub.trans (Finset.erase_subset j₀ B')), ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons, hcard_ins, hlen]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact ⟨rfl, Finset.Subset.refl B', rfl⟩
        · rcases htr q hq_rest with ⟨h1, h2, h3⟩
          exact ⟨h1, h2.trans (Finset.erase_subset j₀ B'), h3⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj_rest
        · exact ⟨i₀, hi₀, hd₀⟩
        · exact hsound j hj_rest
      · intro j hj i hi
        rcases Finset.mem_sdiff.mp hj with ⟨hjB, hj_not_ins⟩
        have hj_ne : j ≠ j₀ := fun heq ↦ hj_not_ins (Finset.mem_insert.mpr (Or.inl heq))
        have hj_not_r : j ∉ (groupPairTraceLoop oracle R' k fuel (B'.erase j₀)).1 :=
          fun hm ↦ hj_not_ins (Finset.mem_insert_of_mem hm)
        exact hexh j (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hj_ne, hjB⟩, hj_not_r⟩) i hi

/-- Sweeps `groupPairTraceLoop` across a list of group pairs `(a, b)` at fixed distance level `k`,
maintaining the remaining unmatched query set `Q_rem` and concatenating oracle call traces. -/
def oracleLevelSweep {n : ℕ} (s k : ℕ)
    (oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)) :
    List (ℕ × ℕ) → Finset (Fin n) →
      Finset (Fin n) × List (Finset (Fin n) × Finset (Fin n) × ℕ)
  | [], Q_rem => (Q_rem, [])
  | (a, b) :: rest, Q_rem =>
    let B' := groupIndexSet n s b ∩ Q_rem
    let step := groupPairTraceLoop oracle (groupIndexSet n s a) k (B'.card + 1) B'
    let tail := oracleLevelSweep s k oracle rest (Q_rem \ step.1)
    (tail.1, step.2 ++ tail.2)

private lemma oracleLevelSweep_spec {X : Type*} {n s : ℕ} (hs : 1 ≤ s)
    {D Q : Fin n → X} {dist : X → X → ℕ}
    {oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)}
    (horacle : IsClosestPairWitnessOracle D Q dist oracle) (k : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (Q_rem : Finset (Fin n)),
      let out := oracleLevelSweep s k oracle L Q_rem
      out.1 ⊆ Q_rem ∧
      out.2.length + out.1.card = Q_rem.card + L.length ∧
      (∀ q ∈ out.2, q.1.card ≤ s ∧ q.2.1.card ≤ s) ∧
      (∀ j ∈ Q_rem \ out.1, ∃ i : Fin n, dist (D i) (Q j) ≤ k) ∧
      (∀ ab ∈ L, ∀ i ∈ groupIndexSet n s ab.1, ∀ j ∈ groupIndexSet n s ab.2 ∩ out.1,
        k < dist (D i) (Q j))
  | [], Q_rem => by
    simp [oracleLevelSweep]
  | (a, b) :: rest, Q_rem => by
    dsimp only [oracleLevelSweep]
    set B' := groupIndexSet n s b ∩ Q_rem
    set step := groupPairTraceLoop oracle (groupIndexSet n s a) k (B'.card + 1) B'
    rcases groupPairTraceLoop_spec horacle (groupIndexSet n s a) k (B'.card + 1) B'
      (Nat.lt_succ_self _) with ⟨hstep_sub, hstep_len, hstep_tr, hstep_snd, hstep_exh⟩
    have hstep_Q : step.1 ⊆ Q_rem := hstep_sub.trans Finset.inter_subset_right
    set tail := oracleLevelSweep s k oracle rest (Q_rem \ step.1)
    rcases oracleLevelSweep_spec hs horacle k rest (Q_rem \ step.1) with
      ⟨htail_sub, htail_len, htail_tr, htail_snd, htail_exh⟩
    refine ⟨htail_sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
    · have hcard_sd := Finset.card_sdiff_add_card_eq_card hstep_Q
      change (step.2 ++ tail.2).length + tail.1.card = Q_rem.card + (rest.length + 1)
      rw [List.length_append]
      change step.2.length = step.1.card + 1 at hstep_len
      change tail.2.length + tail.1.card = (Q_rem \ step.1).card + rest.length at htail_len
      omega
    · intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · rcases hstep_tr q hq1 with ⟨hqR, hqB, _⟩
        rw [hqR]
        exact ⟨card_groupIndexSet_le n hs a,
          (Finset.card_le_card (hqB.trans Finset.inter_subset_left)).trans
            (card_groupIndexSet_le n hs b)⟩
      · exact htail_tr q hq2
    · intro j hj
      rcases Finset.mem_sdiff.mp hj with ⟨hjQ, hj_not_tail⟩
      by_cases hj_st : j ∈ step.1
      · rcases hstep_snd j hj_st with ⟨i, _, hd⟩
        exact ⟨i, hd⟩
      · exact htail_snd j (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hjQ, hj_st⟩, hj_not_tail⟩)
    · intro ab hab i hi j hj
      rcases List.mem_cons.mp hab with rfl | hab_rest
      · rcases Finset.mem_inter.mp hj with ⟨hj_grp, hj_tail⟩
        have hj_Qrem_sd : j ∈ Q_rem \ step.1 := htail_sub hj_tail
        rcases Finset.mem_sdiff.mp hj_Qrem_sd with ⟨hjQ, hj_not_step⟩
        exact hstep_exh j (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hj_grp, hjQ⟩, hj_not_step⟩)
          i hi
      · exact htail_exh ab hab_rest i hi j hj

/-- Downward threshold sweep from `K - 1` down to `0`, updating `T[j] := k` whenever query `j` is
matched at distance threshold `k`. -/
noncomputable def sweepDownLevels {n : ℕ} (s : ℕ)
    (oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)) :
    ℕ → (Fin n → ℕ) → (Fin n → ℕ) × List (Finset (Fin n) × Finset (Fin n) × ℕ)
  | 0, T_acc => (T_acc, [])
  | k + 1, T_acc =>
    let g := (n + s - 1) / s
    let pairs := (Finset.range g ×ˢ Finset.range g).toList
    let lvl := oracleLevelSweep s k oracle pairs Finset.univ
    let T_next : Fin n → ℕ := fun j ↦ if j ∈ lvl.1 then T_acc j else k
    let rest := sweepDownLevels s oracle k T_next
    (rest.1, lvl.2 ++ rest.2)

/-- Complete black-box witness-oracle algorithm computing all `n` nearest-neighbor distances
together with the full trace of oracle queries issued across thresholds `maxDist - 1, ..., 0`. -/
noncomputable def batchNearestNeighborFromOracle {n : ℕ} (s maxDist : ℕ)
    (oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)) :
    (Fin n → ℕ) × List (Finset (Fin n) × Finset (Fin n) × ℕ) :=
  sweepDownLevels s oracle maxDist (fun _ ↦ maxDist)

private lemma oracleLevelSweep_full_iff {X : Type*} {n s : ℕ} (hs : 1 ≤ s)
    {D Q : Fin n → X} {dist : X → X → ℕ}
    {oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)}
    (horacle : IsClosestPairWitnessOracle D Q dist oracle) (k : ℕ) :
    let g := (n + s - 1) / s
    let pairs := (Finset.range g ×ˢ Finset.range g).toList
    let lvl := oracleLevelSweep s k oracle pairs Finset.univ
    lvl.2.length ≤ n + g ^ 2 ∧
    (∀ q ∈ lvl.2, q.1.card ≤ s ∧ q.2.1.card ≤ s) ∧
    (∀ j : Fin n, j ∉ lvl.1 ↔ ∃ i : Fin n, dist (D i) (Q j) ≤ k) := by
  intro g pairs lvl
  rcases oracleLevelSweep_spec hs horacle k pairs Finset.univ with
    ⟨_, hlen, htr, hsnd, hexh⟩
  change lvl.2.length + lvl.1.card = (Finset.univ : Finset (Fin n)).card + pairs.length at hlen
  have hplen : pairs.length = g ^ 2 := by
    simp only [pairs, Finset.length_toList, Finset.card_product, Finset.card_range, sq]
  have hu_card : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  refine ⟨by omega, htr, fun j ↦ ⟨fun hj_not ↦ hsnd j (Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ j, hj_not⟩), ?_⟩⟩
  rintro ⟨i, hd⟩
  intro hj_in
  rcases mem_groupIndexSet_div hs i with ⟨hia, hi_mem⟩
  rcases mem_groupIndexSet_div hs j with ⟨hjb, hj_mem⟩
  have hab : (i.val / s, j.val / s) ∈ pairs :=
    Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hia,
      Finset.mem_range.mpr hjb⟩)
  have hgt := hexh (i.val / s, j.val / s) hab i hi_mem j (Finset.mem_inter.mpr ⟨hj_mem, hj_in⟩)
  omega

private lemma sweepDownLevels_spec {X : Type*} {n s : ℕ} (hs : 1 ≤ s)
    {D Q : Fin n → X} {dist : X → X → ℕ}
    {oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)}
    (horacle : IsClosestPairWitnessOracle D Q dist oracle) :
    ∀ (K : ℕ) (T_acc : Fin n → ℕ),
      let g := (n + s - 1) / s
      let out := sweepDownLevels s oracle K T_acc
      out.2.length ≤ K * (n + g ^ 2) ∧
      (∀ q ∈ out.2, q.1.card ≤ s ∧ q.2.1.card ≤ s) ∧
      (∀ j : Fin n,
        ((∀ i : Fin n, K ≤ dist (D i) (Q j)) → out.1 j = T_acc j) ∧
        (∀ m < K, (∃ i : Fin n, dist (D i) (Q j) = m) →
          (∀ i : Fin n, m ≤ dist (D i) (Q j)) → out.1 j = m))
  | 0, T_acc => by
    simp [sweepDownLevels]
  | k + 1, T_acc => by
    intro g
    dsimp only [sweepDownLevels]
    rcases oracleLevelSweep_full_iff hs horacle k with ⟨hlen_k, htr_k, hiff_k⟩
    let lvl := oracleLevelSweep s k oracle ((Finset.range g ×ˢ Finset.range g).toList) Finset.univ
    let T_next : Fin n → ℕ := fun j ↦ if j ∈ lvl.1 then T_acc j else k
    rcases sweepDownLevels_spec hs horacle k T_next with ⟨hlen_r, htr_r, hev_r⟩
    refine ⟨?_, ?_, fun j ↦ ⟨?_, ?_⟩⟩
    · simp only [List.length_append]
      calc lvl.2.length + (sweepDownLevels s oracle k T_next).2.length
          ≤ (n + g ^ 2) + k * (n + g ^ 2) := add_le_add hlen_k hlen_r
        _ = (k + 1) * (n + g ^ 2) := by ring
    · intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · exact htr_k q hq1
      · exact htr_r q hq2
    · intro hall_ge
      have hno_k : ¬ ∃ i : Fin n, dist (D i) (Q j) ≤ k := by
        rintro ⟨i, hle⟩
        have := hall_ge i
        omega
      have hj_in : j ∈ lvl.1 := Decidable.byContradiction fun hn ↦ hno_k ((hiff_k j).mp hn)
      have hall_k : ∀ i : Fin n, k ≤ dist (D i) (Q j) := fun i ↦ (Nat.le_succ k).trans (hall_ge i)
      rw [(hev_r j).1 hall_k]
      simp [T_next, hj_in]
    · intro m hm_lt hex_m hall_m
      by_cases hmk : m < k
      · exact (hev_r j).2 m hmk hex_m hall_m
      · have hmeq : m = k := by omega
        subst hmeq
        rcases hex_m with ⟨i₀, hi₀⟩
        have hj_not : j ∉ lvl.1 := (hiff_k j).mpr ⟨i₀, hi₀.le⟩
        rw [(hev_r j).1 hall_m]
        simp [T_next, hj_not]

/-- Exactness of `batchNearestNeighborFromOracle`: for `1 ≤ n`, `1 ≤ s`, and pairwise distances
bounded by `maxDist`, entry `j` of `(batchNearestNeighborFromOracle s maxDist oracle).1` equals the
exact minimum distance $\min_{i \in \mathrm{Fin}\ n} \mathrm{dist}(D_i, Q_j)$. -/
theorem eval_batchNearestNeighborFromOracle {X : Type*} {n s maxDist : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) {D Q : Fin n → X} {dist : X → X → ℕ}
    (hmax : ∀ i j : Fin n, dist (D i) (Q j) ≤ maxDist)
    {oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)}
    (horacle : IsClosestPairWitnessOracle D Q dist oracle) (j : Fin n) :
    ∃ i₀ : Fin n,
      (batchNearestNeighborFromOracle s maxDist oracle).1 j = dist (D i₀) (Q j) ∧
      ∀ i : Fin n, (batchNearestNeighborFromOracle s maxDist oracle).1 j ≤ dist (D i) (Q j) := by
  have hne : (Finset.univ.image fun i : Fin n ↦ dist (D i) (Q j)).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let m := (Finset.univ.image fun i : Fin n ↦ dist (D i) (Q j)).min' hne
  have hm_mem := Finset.min'_mem _ hne
  rcases Finset.mem_image.mp hm_mem with ⟨i₀, _, hi₀_eq⟩
  have hall_m : ∀ i : Fin n, m ≤ dist (D i) (Q j) := fun i ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hm_le_max : m ≤ maxDist := (hall_m i₀).trans (hmax i₀ j)
  rcases (sweepDownLevels_spec hs horacle maxDist (fun _ ↦ maxDist)).2.2 j with ⟨hge, hlt⟩
  have hout_eq : (batchNearestNeighborFromOracle s maxDist oracle).1 j = m := by
    dsimp only [batchNearestNeighborFromOracle]
    by_cases hmlt : m < maxDist
    · exact hlt m hmlt ⟨i₀, hi₀_eq⟩ hall_m
    · have hmeq : m = maxDist := by omega
      rw [hmeq] at hall_m ⊢
      exact hge hall_m
  exact ⟨i₀, hout_eq.trans hi₀_eq.symm, fun i ↦ hout_eq ▸ hall_m i⟩

/-- Oracle call and subset-size bound for `batchNearestNeighborFromOracle`: every oracle invocation
queries subsets `(R', B')` of cardinality at most `s`, and the total number of calls is at most
`maxDist * (n + ((n + s - 1) / s) ^ 2)`. -/
theorem calls_batchNearestNeighborFromOracle_le {X : Type*} {n s maxDist : ℕ} (hs : 1 ≤ s)
    {D Q : Fin n → X} {dist : X → X → ℕ}
    {oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)}
    (horacle : IsClosestPairWitnessOracle D Q dist oracle) :
    let trace := (batchNearestNeighborFromOracle s maxDist oracle).2
    trace.length ≤ maxDist * (n + ((n + s - 1) / s) ^ 2) ∧
    ∀ q ∈ trace, q.1.card ≤ s ∧ q.2.1.card ≤ s := by
  rcases sweepDownLevels_spec hs horacle maxDist (fun _ ↦ maxDist) with ⟨hlen, htr, _⟩
  exact ⟨hlen, htr⟩

/-- Specialization of `batchNearestNeighborFromOracle` at $s = \lfloor \sqrt{n} \rfloor$
($n \ge 1$): at most $10 \cdot \mathrm{maxDist} \cdot n$ oracle calls are issued, all on subset
pairs of cardinality at most $\lfloor \sqrt{n} \rfloor$. -/
theorem calls_batchNearestNeighborFromOracle_sqrt_le {X : Type*} {n maxDist : ℕ} (hn : 1 ≤ n)
    {D Q : Fin n → X} {dist : X → X → ℕ}
    {oracle : Finset (Fin n) → Finset (Fin n) → ℕ → Option (Fin n × Fin n)}
    (horacle : IsClosestPairWitnessOracle D Q dist oracle) :
    let trace := (batchNearestNeighborFromOracle (Nat.sqrt n) maxDist oracle).2
    trace.length ≤ 10 * maxDist * n ∧
    ∀ q ∈ trace, q.1.card ≤ Nat.sqrt n ∧ q.2.1.card ≤ Nat.sqrt n := by
  let s := Nat.sqrt n
  have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr hn
  rcases calls_batchNearestNeighborFromOracle_le hs1 horacle with ⟨hlen, htr⟩
  refine ⟨hlen.trans ?_, htr⟩
  have hlt_sq : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hg_le_3s : (n + s - 1) / s ≤ 3 * s := by
    refine Nat.div_le_of_le_mul ?_
    by_cases hs2 : 2 ≤ s
    · have hexp1 : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
      have hexp2 : s * (3 * s) = 3 * (s * s) := by ring
      have h2s : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs2
      omega
    · have hs_eq : s = 1 := by omega
      rw [hs_eq] at hlt_sq ⊢
      omega
  have hg2_le : ((n + s - 1) / s) ^ 2 ≤ 9 * n := by
    have hs2_le : s ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
    calc ((n + s - 1) / s) ^ 2 ≤ (3 * s) ^ 2 := Nat.pow_le_pow_left hg_le_3s 2
      _ = 9 * s ^ 2 := by ring
      _ ≤ 9 * n := Nat.mul_le_mul_left 9 hs2_le
  calc maxDist * (n + ((n + s - 1) / s) ^ 2)
      ≤ maxDist * (n + 9 * n) := Nat.mul_le_mul_left maxDist (Nat.add_le_add_left hg2_le n)
    _ = 10 * maxDist * n := by ring

/-! ### Subquadratic Multi-Output Circuits for Batch Hamming Nearest Neighbors -/

/-- Exact minimum Hamming distance $\min_{i \in \mathrm{Fin}\ n} H(D_i, Q_j) \in
\mathrm{Fin}(d + 1)$ for query $j \in \mathrm{Fin}\ n$ ($n \ge 1$). -/
def hammingMinDist {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (z : BlockVar n n d → Bool) (j : Fin n) :
    Fin (d + 1) :=
  let S := Finset.univ.image fun i : Fin n ↦
    hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
  have hne : S.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  ⟨min (S.min' hne) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- `(hammingMinDist hn d z j).val` equals the exact minimum over `i : Fin n` of
`hammingCubeDist (D_i) (Q_j)`. -/
lemma val_hammingMinDist_le_iff {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (z : BlockVar n n d → Bool)
    (j : Fin n) (k : ℕ) :
    (hammingMinDist hn d z j).val ≤ k ↔
      ∃ i : Fin n,
        hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤ k := by
  dsimp only [hammingMinDist]
  let S := Finset.univ.image fun i : Fin n ↦
    hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
  have hne : S.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmin_le_d : S.min' hne ≤ d := by
    have h0_mem : hammingCubeDist (fun r ↦ z (Sum.inl (⟨0, hn⟩, r)))
        (fun r ↦ z (Sum.inr (j, r))) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (Finset.min'_le S _ h0_mem).trans
      ((hammingCubeDist_le_card _ _).trans_eq (Fintype.card_fin d))
  rw [Nat.min_eq_left hmin_le_d]
  constructor
  · intro hle
    rcases Finset.mem_image.mp (Finset.min'_mem S hne) with ⟨i₀, _, hi₀⟩
    exact ⟨i₀, hi₀.trans_le hle⟩
  · rintro ⟨i, hi⟩
    exact (Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans hi

/-- Exact one-hot multi-output Boolean map for Batch Hamming Nearest Neighbors: wire `(j, w)` is
`true` iff the minimum Hamming distance from query `j` to the database equals `w`. -/
def batchHammingMinDistOneHot {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (z : BlockVar n n d → Bool)
    (jw : Fin n × Fin (d + 1)) : Bool :=
  decide (hammingMinDist hn d z jw.1 = jw.2)

/-- Cumulative threshold Boolean map `(k, j) ↦ decide (∃ i, H(D_i, Q_j) ≤ k)` for a single `k`. -/
def batchHammingAtMostBool (d k n : ℕ) (z : BlockVar n n d → Bool) (j : Fin n) : Bool :=
  decide (∃ i : Fin n,
    hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤ k)

/-- `batchHammingAtMostBool` evaluates to `true` iff some database point lies within Hamming
distance $k$ of query $j$. -/
lemma batchHammingAtMostBool_eq_true_iff (d k n : ℕ) (z : BlockVar n n d → Bool)
    (j : Fin n) :
    batchHammingAtMostBool d k n z j = true ↔
      ∃ i : Fin n,
        hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤ k := by
  simp [batchHammingAtMostBool]

/-- Deterministic multi-circuit converting cumulative distance-threshold indicators
`(k, j) : Fin d × Fin n ↦ decide (minDist j ≤ k)` into the exact one-hot minimum-distance table
`(j, w) : Fin n × Fin (d + 1) ↦ decide (minDist j = w)` in at most $3 n (d + 1)$ gates. -/
def exactMinDistFromAtMostCircuit (n d : ℕ) :
    BooleanCircuit.MultiCircuit (Fin d × Fin n) (Fin n × Fin (d + 1)) :=
  let eqOut : Fin n × Fin (d + 1) ≃ Fin (n * (d + 1)) := finProdFinEquiv
  (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (n * (d + 1)) ↦
    let jw := eqOut.symm idx
    let j := jw.1
    let w := jw.2
    if hw_lt : w.val < d then
      if _hw0 : w.val = 0 then
        BooleanCircuit.Circuit.var (⟨w.val, hw_lt⟩, j)
      else
        have hprev : w.val - 1 < d := by omega
        (BooleanCircuit.Circuit.var (⟨w.val, hw_lt⟩, j)).inf
          (BooleanCircuit.Circuit.var (⟨w.val - 1, hprev⟩, j)).compl
    else
      if hd0 : d = 0 then
        BooleanCircuit.Circuit.const true
      else
        have hlast : d - 1 < d := by omega
        (BooleanCircuit.Circuit.var (⟨d - 1, hlast⟩, j)).compl).mapOutput eqOut

/-- Gate-count upper bound `(exactMinDistFromAtMostCircuit n d).size ≤ 3 * n * (d + 1)`. -/
lemma size_exactMinDistFromAtMostCircuit_le (n d : ℕ) :
    (exactMinDistFromAtMostCircuit n d).size ≤ 3 * n * (d + 1) := by
  simp only [exactMinDistFromAtMostCircuit, BooleanCircuit.MultiCircuit.size_mapOutput,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily]
  calc (∑ idx : Fin (n * (d + 1)), _)
      ≤ ∑ _idx : Fin (n * (d + 1)), 2 := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        split_ifs <;> simp
    _ = 2 * (n * (d + 1)) := by simp [mul_comm]
    _ ≤ 3 * n * (d + 1) := by nlinarith

/-- Exact evaluation semantics of `exactMinDistFromAtMostCircuit` on cumulative Hamming-threshold
indicators. -/
lemma eval_exactMinDistFromAtMostCircuit {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (z : BlockVar n n d → Bool) :
    (exactMinDistFromAtMostCircuit n d).eval
      (fun kj : Fin d × Fin n ↦ batchHammingAtMostBool d kj.1.val n z kj.2) =
      batchHammingMinDistOneHot hn d z := by
  ext ⟨j, w⟩
  simp only [exactMinDistFromAtMostCircuit, BooleanCircuit.MultiCircuit.eval_mapOutput,
    BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, Equiv.symm_apply_apply,
    batchHammingMinDistOneHot]
  have hle_iff : ∀ k : ℕ,
      batchHammingAtMostBool d k n z j = decide ((hammingMinDist hn d z j).val ≤ k) := by
    intro k
    rw [batchHammingAtMostBool, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      val_hammingMinDist_le_iff]
  have hm_lt : (hammingMinDist hn d z j).val < d + 1 := (hammingMinDist hn d z j).isLt
  have hw_lt1 : w.val < d + 1 := w.isLt
  have hfin_eq : (hammingMinDist hn d z j = w) ↔ (hammingMinDist hn d z j).val = w.val :=
    ⟨congrArg Fin.val, Fin.ext⟩
  split_ifs with hw_lt hw0 hd0
  · simp only [BooleanCircuit.Circuit.eval_var, hle_iff, hw0, hfin_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    omega
  · simp only [BooleanCircuit.Circuit.eval_inf, Bool.inf_eq_band,
      BooleanCircuit.Circuit.eval_var, BooleanCircuit.Circuit.eval_compl, bool_compl_eq_not,
      hle_iff, hfin_eq]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  · subst hd0
    simp only [BooleanCircuit.Circuit.eval_const, hfin_eq]
    exact (decide_eq_true (by omega : (hammingMinDist hn 0 z j).val = w.val)).symm
  · simp only [BooleanCircuit.Circuit.eval_compl, bool_compl_eq_not,
      BooleanCircuit.Circuit.eval_var, hle_iff, hfin_eq]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

/-- Zero-gate wire projection for query stripe `q`: pairs database groups `a : Fin g` against
query group `b : Fin g` of stripe `q`, repeating each query vector `s` times across `Fin s`. -/
def stripeGroupProj {n : ℕ} (hn : 1 ≤ n) (s g d' q : ℕ) :
    BooleanCircuit.MultiCircuit (BlockVar n n d')
      ((Fin g × (Fin s × Fin d')) ⊕ (Fin g × (Fin s × Fin d'))) :=
  BooleanCircuit.MultiCircuit.relabel fun w ↦
    match w with
    | Sum.inl (a, (i, r)) => Sum.inl (groupPadFin hn s a.val i.val, r)
    | Sum.inr (b, (_j, r)) => Sum.inr (groupPadFin hn g q b.val, r)

private lemma nine_tenths_stripe_amp {d n g : ℕ} (hn : 1 ≤ n) (hg_le : g ≤ n) :
    ((g * n : ℕ) : ℝ) * (9 / 10 : ℝ) ^ (21 * (Nat.log 2 ((d + 1) * n + 1) + 1) + 1) ≤
      1 / (((d + 1 : ℝ)) * (n : ℝ)) := by
  let L := Nat.log 2 ((d + 1) * n + 1) + 1
  have h2L : (d + 1) * n + 2 ≤ 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) ((d + 1) * n + 1)
  have hdn_le : ((d + 1 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ L := by
    have hnat : (d + 1) * n ≤ 2 ^ L := by omega
    exact_mod_cast hnat
  have hexp : (9 / 10 : ℝ) ^ (21 * L + 1) ≤ (1 / (2 : ℝ) ^ L) ^ 3 := by
    calc (9 / 10 : ℝ) ^ (21 * L + 1)
        ≤ (9 / 10 : ℝ) ^ (7 * (3 * L)) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ = ((9 / 10 : ℝ) ^ 7) ^ (3 * L) := pow_mul _ 7 (3 * L)
      _ ≤ (1 / 2 : ℝ) ^ (3 * L) := pow_le_pow_left₀ (by positivity) (by norm_num) (3 * L)
      _ = ((1 / 2 : ℝ) ^ L) ^ 3 := by rw [mul_comm 3 L, pow_mul]
      _ = (1 / (2 : ℝ) ^ L) ^ 3 := by rw [one_div_pow]
  have hdn_pos : (0 : ℝ) < (d + 1 : ℝ) * (n : ℝ) := by positivity
  have hinv_le : 1 / (2 : ℝ) ^ L ≤ 1 / ((d + 1 : ℝ) * (n : ℝ)) :=
    one_div_le_one_div_of_le hdn_pos hdn_le
  have hgn_le : ((g * n : ℕ) : ℝ) ≤ ((d + 1 : ℝ) * (n : ℝ)) ^ 2 := by
    have hgn_n2 : g * n ≤ ((d + 1) * n) ^ 2 := by
      have hd1 : n ≤ (d + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos d)
      have hg_dn : g ≤ (d + 1) * n := hg_le.trans hd1
      exact (Nat.mul_le_mul hg_dn hd1).trans_eq (sq _).symm
    exact_mod_cast hgn_n2
  calc ((g * n : ℕ) : ℝ) * (9 / 10 : ℝ) ^ (21 * L + 1)
      ≤ ((d + 1 : ℝ) * (n : ℝ)) ^ 2 * (1 / ((d + 1 : ℝ) * (n : ℝ))) ^ 3 :=
        mul_le_mul hgn_le (hexp.trans (pow_le_pow_left₀ (by positivity) hinv_le 3))
          (by positivity) (by positivity)
    _ = 1 / ((d + 1 : ℝ) * (n : ℝ)) := by
        rw [one_div_pow]
        field_simp [hdn_pos.ne']

private lemma hasPointwiseRandMultiCircuitSize_trueGroupQuery {n s g d' k C M : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hg_pos : 1 ≤ g) (hg_cover : n ≤ g * s)
    (hm : M ^ 10 ≤ g)
    (𝒰 : Fin M → Finset (Fin s × Fin d') × Finset (Fin s × Fin d'))
    (samp : BooleanCircuit.MultiCircuit (Fin C) (Fin M))
    (hsamp_acc : ∀ z₀ : BlockVar s s d' → Bool,
      3 * (Finset.univ.filter fun c : Fin C → Bool ↦
        zmod2ToBool (∑ u : Fin M,
          boolBit (ZMod 2) (samp.eval c u) *
            (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z₀ (Sum.inl a))) *
            (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z₀ (Sum.inr b)))) ≠
          metricBlockDisjBool hammingCubeDist k s s
            (fun i r ↦ z₀ (Sum.inl (i, r))) (fun j r ↦ z₀ (Sum.inr (j, r)))).card ≤
        Fintype.card (Fin C → Bool)) :
    HasPointwiseRandMultiCircuitSize
      (fun (z : BlockVar n n d' → Bool) (aj : Fin g × Fin n) ↦
        decide (∃ i : Fin s,
          hammingCubeDist (fun r ↦ z (Sum.inl (groupPadFin hn s aj.1.val i.val, r)))
            (fun r ↦ z (Sum.inr (aj.2, r))) ≤ k))
      (samp.size + s *
        (200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d') + 1) * g * M))
      (1 / 3) := by
  let S_rect :=
    200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d') + 1) * g * M
  let trueGroupQuery : (BlockVar n n d' → Bool) → (Fin g × Fin n → Bool) := fun z aj ↦
    decide (∃ i : Fin s,
      hammingCubeDist (fun r ↦ z (Sum.inl (groupPadFin hn s aj.1.val i.val, r)))
        (fun r ↦ z (Sum.inr (aj.2, r))) ≤ k)
  let stripeEval (q : Fin s) : BooleanCircuit.MultiCircuit (Fin M ⊕ BlockVar n n d')
      (Fin g × Fin g) :=
    ((BooleanCircuit.MultiCircuit.relabel Sum.inl).pair
      ((stripeGroupProj hn s g d' q.val).mapInput Sum.inr)).comp
      (varPolyRectEvalCircuit g M 𝒰)
  let allStripes : BooleanCircuit.MultiCircuit (Fin M ⊕ BlockVar n n d')
      (Fin s × (Fin g × Fin g)) :=
    BooleanCircuit.MultiCircuit.finTuple stripeEval
  let outMap (aj : Fin g × Fin n) : Fin s × (Fin g × Fin g) :=
    (⟨aj.2.val / g, (Nat.div_lt_iff_lt_mul hg_pos).mpr
      (lt_of_lt_of_le aj.2.isLt (by rw [mul_comm]; exact hg_cover))⟩,
     (aj.1, ⟨aj.2.val % g, Nat.mod_lt _ hg_pos⟩))
  let singleCirc : BooleanCircuit.MultiCircuit (BlockVar n n d' ⊕ Fin C) (Fin g × Fin n) :=
    ((samp.mapInput Sum.inr).pair (BooleanCircuit.MultiCircuit.relabel Sum.inl)).comp
      (allStripes.mapOutput outMap)
  refine ⟨by norm_num, C, singleCirc, ?_, fun z aj ↦ ?_⟩
  · simp only [singleCirc, allStripes, stripeEval, BooleanCircuit.MultiCircuit.size_comp,
      BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_pair,
      BooleanCircuit.MultiCircuit.size_mapInput, BooleanCircuit.MultiCircuit.size_relabel,
      BooleanCircuit.MultiCircuit.size_finTuple, stripeGroupProj, add_zero, zero_add]
    have hv := size_varPolyRectEvalCircuit_le g M 𝒰
    simp only [Fintype.card_prod, Fintype.card_fin] at hv
    have hv' : (varPolyRectEvalCircuit g M 𝒰).size ≤ S_rect :=
      hv.trans_eq (by dsimp only [S_rect]; ring)
    have hsum : (∑ _q : Fin s, (varPolyRectEvalCircuit g M 𝒰).size) ≤ s * S_rect :=
      (Finset.sum_le_sum (s := Finset.univ) fun _ _ ↦ hv').trans_eq (by simp)
    exact Nat.add_le_add_left hsum samp.size
  · classical
    rw [toReal_toOuterMeasure_uniformCoin]
    change ((Finset.univ.filter fun c : Fin C → Bool ↦
        singleCirc.eval (Sum.elim z c) aj ≠ trueGroupQuery z aj).card : ℝ) / (2 ^ C : ℝ) ≤ 1 / 3
    let z_aj : BlockVar s s d' → Bool := fun w ↦
      match w with
      | Sum.inl (i, r) => z (Sum.inl (groupPadFin hn s aj.1.val i.val, r))
      | Sum.inr (_j, r) => z (Sum.inr (aj.2, r))
    have hj_pad : groupPadFin hn g (aj.2.val / g) (aj.2.val % g) = aj.2 := by
      apply Fin.ext
      rw [val_groupPadFin]
      have hdiv := Nat.div_add_mod aj.2.val g
      have hj_lt : aj.2.val < n := aj.2.isLt
      rw [mul_comm] at hdiv
      omega
    have heval_c : ∀ c : Fin C → Bool,
        singleCirc.eval (Sum.elim z c) aj =
          zmod2ToBool (∑ u : Fin M,
            boolBit (ZMod 2) (samp.eval c u) *
              (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z_aj (Sum.inl a))) *
              (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z_aj (Sum.inr b)))) := by
      intro c
      simp only [singleCirc, allStripes, stripeEval, outMap,
        BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_mapOutput,
        BooleanCircuit.MultiCircuit.eval_finTuple]
      have hin1 : ((samp.mapInput Sum.inr).pair
          (BooleanCircuit.MultiCircuit.relabel Sum.inl)).eval (Sum.elim z c) =
          Sum.elim (samp.eval c) z := by
        ext (u | w) <;> simp [BooleanCircuit.MultiCircuit.eval_pair,
          BooleanCircuit.MultiCircuit.eval_mapInput, BooleanCircuit.MultiCircuit.eval_relabel]
      rw [hin1]
      have hin2 : ((BooleanCircuit.MultiCircuit.relabel Sum.inl).pair
          ((stripeGroupProj hn s g d' (aj.2.val / g)).mapInput Sum.inr)).eval
            (Sum.elim (samp.eval c) z) =
          Sum.elim (samp.eval c)
            (Sum.elim (fun p : Fin g × (Fin s × Fin d') ↦
                z (Sum.inl (groupPadFin hn s p.1.val p.2.1.val, p.2.2)))
              (fun p : Fin g × (Fin s × Fin d') ↦
                z (Sum.inr (groupPadFin hn g (aj.2.val / g) p.1.val, p.2.2)))) := by
        ext (u | (p | p)) <;> simp [BooleanCircuit.MultiCircuit.eval_pair,
          BooleanCircuit.MultiCircuit.eval_mapInput, BooleanCircuit.MultiCircuit.eval_relabel,
          stripeGroupProj]
      rw [hin2, eval_varPolyRectEvalCircuit g M hm]
      simp only [hj_pad, z_aj]
    have hdisj_eq : metricBlockDisjBool hammingCubeDist k s s
        (fun i r ↦ z_aj (Sum.inl (i, r))) (fun j r ↦ z_aj (Sum.inr (j, r))) =
        trueGroupQuery z aj := by
      dsimp only [trueGroupQuery]
      rw [Bool.eq_iff_iff, metricBlockDisjBool_eq_true_iff, decide_eq_true_eq]
      exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, ⟨0, hs⟩, hi⟩⟩
    have hbad := hsamp_acc z_aj
    have hfilt_eq : (Finset.univ.filter fun c : Fin C → Bool ↦
        singleCirc.eval (Sum.elim z c) aj ≠ trueGroupQuery z aj).card =
        (Finset.univ.filter fun c : Fin C → Bool ↦
          zmod2ToBool (∑ u : Fin M,
            boolBit (ZMod 2) (samp.eval c u) *
              (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z_aj (Sum.inl a))) *
              (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z_aj (Sum.inr b)))) ≠
            metricBlockDisjBool hammingCubeDist k s s
              (fun i r ↦ z_aj (Sum.inl (i, r))) (fun j r ↦ z_aj (Sum.inr (j, r)))).card := by
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_c c, hdisj_eq]
    have hcard_c : Fintype.card (Fin C → Bool) = 2 ^ C := by simp
    rw [hcard_c] at hbad
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ C : ℝ))]
    have hnat : 3 * (Finset.univ.filter fun c : Fin C → Bool ↦
        singleCirc.eval (Sum.elim z c) aj ≠ trueGroupQuery z aj).card ≤ 2 ^ C := by
      rw [hfilt_eq]; exact hbad
    have hreal : 3 * ((Finset.univ.filter fun c : Fin C → Bool ↦
        singleCirc.eval (Sum.elim z c) aj ≠ trueGroupQuery z aj).card : ℝ) ≤ (2 ^ C : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Single-threshold $s$-stripe reduction: given a fair-coin sparse polynomial sampler `samp` for
`(s, s)` Hamming block disjunction with $M^{10} \le g = \lceil n / s \rceil$, computes
`batchHammingAtMostBool d' k n` with joint error at most $1 / ((d + 1) n)$. -/
lemma hasRandMultiCircuitSize_batchAtMost_of_sampler {n s d d' k C M : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hdd' : d ≤ d')
    (hm : M ^ 10 ≤ (n + s - 1) / s)
    (𝒰 : Fin M → Finset (Fin s × Fin d') × Finset (Fin s × Fin d'))
    (samp : BooleanCircuit.MultiCircuit (Fin C) (Fin M))
    (hsamp_acc : ∀ z₀ : BlockVar s s d' → Bool,
      3 * (Finset.univ.filter fun c : Fin C → Bool ↦
        zmod2ToBool (∑ u : Fin M,
          boolBit (ZMod 2) (samp.eval c u) *
            (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z₀ (Sum.inl a))) *
            (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z₀ (Sum.inr b)))) ≠
          metricBlockDisjBool hammingCubeDist k s s
            (fun i r ↦ z₀ (Sum.inl (i, r))) (fun j r ↦ z₀ (Sum.inr (j, r)))).card ≤
        Fintype.card (Fin C → Bool)) :
    let g := (n + s - 1) / s
    let t_k := 21 * (Nat.log 2 ((d + 1) * n + 1) + 1)
    let S_rect :=
      200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d') + 1) * g * M
    let S_single := samp.size + s * S_rect
    HasRandMultiCircuitSize (batchHammingAtMostBool d k n)
      ((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g)
      (1 / ((d + 1 : ℝ) * (n : ℝ))) := by
  intro g t_k S_rect S_single
  have hg_cover : n ≤ g * s := by
    change n ≤ ((n + s - 1) / s) * s
    rw [mul_comm]
    have hdiv := Nat.div_add_mod (n + s - 1) s
    have hrem : (n + s - 1) % s < s := Nat.mod_lt _ hs
    omega
  have hg_pos : 1 ≤ g := by
    by_contra hg0
    have h0 : g = 0 := by omega
    rw [h0, zero_mul] at hg_cover; omega
  have hg_le_n : g ≤ n := by
    dsimp only [g]
    refine Nat.div_le_of_le_mul ?_
    have : n + s ≤ s * n + 1 := by nlinarith
    omega
  let trueGroupQuery : (BlockVar n n d' → Bool) → (Fin g × Fin n → Bool) := fun z aj ↦
    decide (∃ i : Fin s,
      hammingCubeDist (fun r ↦ z (Sum.inl (groupPadFin hn s aj.1.val i.val, r)))
        (fun r ↦ z (Sum.inr (aj.2, r))) ≤ k)
  have hsingle : HasPointwiseRandMultiCircuitSize trueGroupQuery S_single (1 / 3) :=
    hasPointwiseRandMultiCircuitSize_trueGroupQuery hn hs hg_pos hg_cover hm 𝒰 samp hsamp_acc
  have hamp := hsingle.amplify_majority le_rfl t_k
  simp only [Fintype.card_prod, Fintype.card_fin] at hamp
  let orGroups : BooleanCircuit.MultiCircuit (Fin g × Fin n) (Fin n) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun j : Fin n ↦
      (BooleanCircuit.bigOrCircuit (Finset.univ : Finset (Fin g))).mapInput fun a ↦ (a, j)
  have hor_sz : orGroups.size = n * g := by
    simp [orGroups, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
      BooleanCircuit.Circuit.size_mapInput, BooleanCircuit.size_bigOrCircuit]
  have hcomp_or := hamp.comp_det_right orGroups
  have hcomp_pad := hcomp_or.comp_det_left (padZeroDimCircuit n n d d')
  rw [size_padZeroDimCircuit, zero_add, hor_sz] at hcomp_pad
  have hfn_eq : (fun z ↦ orGroups.eval (trueGroupQuery ((padZeroDimCircuit n n d d').eval z))) =
      batchHammingAtMostBool d k n := by
    ext z j
    simp only [orGroups, BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
      BooleanCircuit.Circuit.eval_mapInput, batchHammingAtMostBool]
    rw [Bool.eq_iff_iff, BooleanCircuit.eval_bigOrCircuit_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨a, _, ha⟩
      simp only [Function.comp_apply, trueGroupQuery, decide_eq_true_eq] at ha
      rcases ha with ⟨i, hi⟩
      rw [hammingCubeDist_padZeroDim hdd' z (groupPadFin hn s a.val i.val) j] at hi
      exact ⟨groupPadFin hn s a.val i.val, hi⟩
    · rintro ⟨i₀, hi₀⟩
      have ha₀_lt : i₀.val / s < g := (mem_groupIndexSet_div hs i₀).1
      let a₀ : Fin g := ⟨i₀.val / s, ha₀_lt⟩
      let r₀ : Fin s := ⟨i₀.val % s, Nat.mod_lt _ hs⟩
      have hpad_i : groupPadFin hn s a₀.val r₀.val = i₀ := by
        apply Fin.ext
        rw [val_groupPadFin]
        dsimp only [a₀, r₀]
        have hdiv := Nat.div_add_mod i₀.val s
        have hlt : i₀.val < n := i₀.isLt
        rw [mul_comm] at hdiv
        omega
      refine ⟨a₀, Finset.mem_univ _, ?_⟩
      simp only [Function.comp_apply, trueGroupQuery, decide_eq_true_eq]
      refine ⟨r₀, ?_⟩
      rw [hpad_i, hammingCubeDist_padZeroDim hdd' z i₀ j]
      exact hi₀
  rw [hfn_eq] at hcomp_pad
  exact hcomp_pad.mono le_rfl (nine_tenths_stripe_amp hn hg_le_n)

private lemma batch_per_level_algebra {n g s d t_k S_single : ℕ} {c L_n T_k E_n : ℝ}
    (hc : 2 ≤ c) (hLn1 : 1 ≤ L_n) (hTk1 : 1 ≤ T_k) (hEn1 : 1 ≤ E_n)
    (hd1_le : (d + 1 : ℝ) ≤ 2 * c * L_n)
    (hn_le : (n : ℝ) ≤ E_n)
    (hsg1_sq : (s : ℝ) * ((g + 1 : ℝ)) ^ 2 ≤ 16 * E_n)
    (hgn_rpow : (g : ℝ) * (n : ℝ) ≤ 4 * E_n)
    (htk_r : 2 * (t_k : ℝ) + 2 ≤ T_k * L_n)
    (hS_single_r : (S_single : ℝ) ≤ 210000000 * (c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2))) :
    ((d * ((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g) +
      3 * n * (d + 1) : ℕ) : ℝ) ≤
      (100000000000 : ℝ) * T_k ^ 2 * c ^ 6 * L_n ^ 9 * E_n := by
  have hc5_ge1 : (1 : ℝ) ≤ c ^ 5 := one_le_pow₀ (by linarith only [hc])
  have hEn0 : 0 ≤ E_n := by linarith only [hEn1]
  obtain ⟨Z8, hZ8⟩ : ∃ Z8 : ℝ, Z8 = T_k ^ 2 * c ^ 5 * L_n ^ 8 * E_n := ⟨_, rfl⟩
  have hZ8_0 : 0 ≤ Z8 := by rw [hZ8]; positivity
  have hper_k : (((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g : ℕ) : ℝ) ≤
      (4000000000 : ℝ) * Z8 := by
    have ht1 : ((2 * t_k + 1 : ℕ) : ℝ) * (S_single : ℝ) ≤ (3360000000 : ℝ) * Z8 := by
      have htk1 : ((2 * t_k + 1 : ℕ) : ℝ) ≤ T_k * L_n := by push_cast; linarith only [htk_r]
      have hTL : T_k * L_n ^ 7 ≤ T_k ^ 2 * L_n ^ 8 :=
        mul_le_mul (le_self_pow₀ hTk1 (by omega))
          (pow_le_pow_right₀ hLn1 (by omega)) (by positivity) (by positivity)
      rw [hZ8]
      calc ((2 * t_k + 1 : ℕ) : ℝ) * (S_single : ℝ)
          ≤ (T_k * L_n) * (210000000 * (c ^ 5 * L_n ^ 6 * (16 * E_n))) :=
            mul_le_mul htk1
              (hS_single_r.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsg1_sq (by positivity)) (by norm_num)))
              (by positivity) (by positivity)
        _ = 3360000000 * c ^ 5 * E_n * (T_k * L_n ^ 7) := by ring
        _ ≤ 3360000000 * c ^ 5 * E_n * (T_k ^ 2 * L_n ^ 8) :=
            mul_le_mul_of_nonneg_left hTL (by positivity)
        _ = 3360000000 * (T_k ^ 2 * c ^ 5 * L_n ^ 8 * E_n) := by ring
    have ht2 : ((2 * (g * n) * (2 * t_k + 2) ^ 2 : ℕ) : ℝ) ≤ 8 * Z8 := by
      have htk_nn : 0 ≤ 2 * (t_k : ℝ) + 2 := by positivity
      have hsq : (2 * (t_k : ℝ) + 2) ^ 2 ≤ (T_k * L_n) ^ 2 := pow_le_pow_left₀ htk_nn htk_r 2
      have hL28 : L_n ^ 2 ≤ c ^ 5 * L_n ^ 8 :=
        (pow_le_pow_right₀ hLn1 (by omega)).trans
          (le_mul_of_one_le_left (by positivity) hc5_ge1)
      rw [hZ8]
      push_cast
      calc 2 * ((g : ℝ) * (n : ℝ)) * (2 * (t_k : ℝ) + 2) ^ 2
          ≤ 2 * (4 * E_n) * (T_k * L_n) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgn_rpow (by norm_num)) hsq
              (by positivity) (by positivity)
        _ = 8 * T_k ^ 2 * E_n * L_n ^ 2 := by ring
        _ ≤ 8 * T_k ^ 2 * E_n * (c ^ 5 * L_n ^ 8) :=
            mul_le_mul_of_nonneg_left hL28 (by positivity)
        _ = 8 * (T_k ^ 2 * c ^ 5 * L_n ^ 8 * E_n) := by ring
    have ht3 : ((n * g : ℕ) : ℝ) ≤ 4 * Z8 := by
      have h1Z : (1 : ℝ) ≤ T_k ^ 2 * c ^ 5 * L_n ^ 8 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hTk1) hc5_ge1) (one_le_pow₀ hLn1)
      rw [hZ8]; push_cast
      calc (n : ℝ) * (g : ℝ) = (g : ℝ) * (n : ℝ) := by ring
        _ ≤ 4 * E_n := hgn_rpow
        _ ≤ 4 * ((T_k ^ 2 * c ^ 5 * L_n ^ 8) * E_n) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hEn0 h1Z) (by norm_num)
        _ = 4 * (T_k ^ 2 * c ^ 5 * L_n ^ 8 * E_n) := by ring
    have hcast_lhs :
        (((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g : ℕ) : ℝ) =
        ((2 * t_k + 1 : ℕ) : ℝ) * (S_single : ℝ) +
        ((2 * (g * n) * (2 * t_k + 2) ^ 2 : ℕ) : ℝ) + ((n * g : ℕ) : ℝ) := by push_cast; ring
    linarith only [hcast_lhs, ht1, ht2, ht3, hZ8_0]
  have hmain_d : (d : ℝ) *
      (((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g : ℕ) : ℝ) ≤
      (8000000000 : ℝ) * T_k ^ 2 * c ^ 6 * L_n ^ 9 * E_n := by
    have hd_2cL : (d : ℝ) ≤ 2 * c * L_n := by linarith only [hd1_le]
    calc (d : ℝ) * (((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g : ℕ) : ℝ)
        ≤ (2 * c * L_n) * ((4000000000 : ℝ) * Z8) :=
          mul_le_mul hd_2cL hper_k (by positivity) (by positivity)
      _ = (8000000000 : ℝ) * T_k ^ 2 * c ^ 6 * L_n ^ 9 * E_n := by rw [hZ8]; ring
  have hpost_d : ((3 * n * (d + 1) : ℕ) : ℝ) ≤
      6 * T_k ^ 2 * c ^ 6 * L_n ^ 9 * E_n := by
    have h1_r : (1 : ℝ) ≤ T_k ^ 2 * c ^ 5 * L_n ^ 8 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hTk1) hc5_ge1) (one_le_pow₀ hLn1)
    push_cast
    calc 3 * (n : ℝ) * ((d : ℝ) + 1)
        ≤ 3 * E_n * (2 * c * L_n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_le (by norm_num))
            (by linarith only [hd1_le]) (by positivity) (by positivity)
      _ = 6 * (c * L_n * E_n) := by ring
      _ ≤ 6 * ((T_k ^ 2 * c ^ 5 * L_n ^ 8) * (c * L_n * E_n)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1_r) (by norm_num)
      _ = 6 * T_k ^ 2 * c ^ 6 * L_n ^ 9 * E_n := by ring
  have hpos_f : 0 ≤ T_k ^ 2 * c ^ 6 * L_n ^ 9 * E_n := by positivity
  have htot_eq :
      ((d * ((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g) +
        3 * n * (d + 1) : ℕ) : ℝ) =
      (d : ℝ) * (((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g : ℕ) : ℝ) +
      ((3 * n * (d + 1) : ℕ) : ℝ) := by push_cast; ring
  linarith only [htot_eq, hmain_d, hpost_d, hpos_f]

private lemma batch_single_gate_real_le {s g d' M S_samp : ℕ} {c L_n : ℝ}
    (hs1 : 1 ≤ s) (hc : 2 ≤ c) (hLn1 : 1 ≤ L_n)
    (hd'1_le : (d' + 1 : ℝ) ≤ 3 * c * L_n)
    (hlogg_le : (Nat.log 2 (g + 2) + 3 : ℝ) ≤ L_n)
    (hs2M_le_g : (s : ℝ) ^ 2 * (M : ℝ) ≤ (g : ℝ))
    (hm10 : M ^ 10 ≤ g)
    (hSsamp : S_samp ≤ 4 * M ^ 2 + 46 * M * (s * s + 1) * (d' + 1) ^ 5 + 156 * (d' + 1) ^ 5) :
    ((S_samp + s * (200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 +
        (2 * (s * d') + 1) * g * M) : ℕ) : ℝ) ≤
      210000000 * (c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2)) := by
  let S_rect :=
    200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d') + 1) * g * M
  let S_single := S_samp + s * S_rect
  have hc5_ge1 : (1 : ℝ) ≤ c ^ 5 := one_le_pow₀ (by linarith only [hc])
  have hd'5_le : ((d' + 1 : ℝ)) ^ 5 ≤ 243 * c ^ 5 * L_n ^ 5 := by
    calc ((d' + 1 : ℝ)) ^ 5 ≤ (3 * c * L_n) ^ 5 := pow_le_pow_left₀ (by positivity) hd'1_le 5
      _ = 243 * c ^ 5 * L_n ^ 5 := by ring
  obtain ⟨W_s, hW_s⟩ : ∃ x : ℝ, x = c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2) := ⟨_, rfl⟩
  have hWs0 : 0 ≤ W_s := by rw [hW_s]; positivity
  have hM_le_g : (M : ℝ) ≤ (g : ℝ) :=
    by exact_mod_cast (Nat.le_self_pow (by norm_num : 10 ≠ 0) M).trans hm10
  have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := by positivity
  have hgg_le : (g : ℝ) * (g : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := by
    linarith only [hg0, show ((g + 1 : ℝ)) ^ 2 = (g : ℝ) * (g : ℝ) + 2 * (g : ℝ) + 1 by ring]
  have hg_le_g1sq : (g : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := by
    have hgg0 : (0 : ℝ) ≤ (g : ℝ) * (g : ℝ) := by positivity
    linarith only [hg0, hgg0,
      show ((g + 1 : ℝ)) ^ 2 = (g : ℝ) * (g : ℝ) + 2 * (g : ℝ) + 1 by ring]
  have hMs2 : (M : ℝ) * ((s : ℝ) ^ 2 + 1) ≤ 2 * (s : ℝ) * ((g + 1 : ℝ)) ^ 2 := by
    have h1 : (M : ℝ) * (s : ℝ) ^ 2 ≤ (g : ℝ) := by linarith only [hs2M_le_g]
    have h2 : (M : ℝ) + (g : ℝ) ≤ 2 * ((g + 1 : ℝ)) ^ 2 := by
      linarith only [hM_le_g, hg_le_g1sq]
    calc (M : ℝ) * ((s : ℝ) ^ 2 + 1) = (M : ℝ) * (s : ℝ) ^ 2 + (M : ℝ) := by ring
      _ ≤ (g : ℝ) + (M : ℝ) := by linarith only [h1]
      _ ≤ 2 * ((g + 1 : ℝ)) ^ 2 := by linarith only [h2]
      _ = 1 * (2 * ((g + 1 : ℝ)) ^ 2) := by ring
      _ ≤ (s : ℝ) * (2 * ((g + 1 : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hs1_r (by positivity)
      _ = 2 * (s : ℝ) * ((g + 1 : ℝ)) ^ 2 := by ring
  have hL5_6 : L_n ^ 5 ≤ L_n ^ 6 := pow_le_pow_right₀ hLn1 (by omega)
  have h1_cL6 : (1 : ℝ) ≤ c ^ 5 * L_n ^ 6 :=
    one_le_mul_of_one_le_of_one_le hc5_ge1 (one_le_pow₀ hLn1)
  have hSs_r : (S_samp : ℝ) ≤ 250000 * W_s := by
    have h1 : (S_samp : ℝ) ≤ 4 * (M : ℝ) ^ 2 +
        46 * (M : ℝ) * ((s : ℝ) ^ 2 + 1) * ((d' + 1 : ℝ)) ^ 5 + 156 * ((d' + 1 : ℝ)) ^ 5 := by
      exact_mod_cast (by simpa [sq] using hSsamp)
    have hM2 : (M : ℝ) ^ 2 ≤ (s : ℝ) * ((g + 1 : ℝ)) ^ 2 := by
      have hMg1 : (M : ℝ) ^ 2 ≤ ((g + 1 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hM_le_g]) 2
      exact hMg1.trans (le_mul_of_one_le_left (by positivity) hs1_r)
    have ht1 : 4 * (M : ℝ) ^ 2 ≤ 4 * W_s := by
      rw [hW_s]
      calc 4 * (M : ℝ) ^ 2 ≤ 4 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hM2 (by norm_num)
        _ ≤ 4 * ((c ^ 5 * L_n ^ 6) * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1_cL6) (by norm_num)
        _ = 4 * (c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2)) := by ring
    have ht2 : 46 * (M : ℝ) * ((s : ℝ) ^ 2 + 1) * ((d' + 1 : ℝ)) ^ 5 ≤ 22356 * W_s := by
      rw [hW_s]
      calc 46 * (M : ℝ) * ((s : ℝ) ^ 2 + 1) * ((d' + 1 : ℝ)) ^ 5
          = 46 * ((M : ℝ) * ((s : ℝ) ^ 2 + 1)) * ((d' + 1 : ℝ)) ^ 5 := by ring
        _ ≤ 46 * (2 * (s : ℝ) * ((g + 1 : ℝ)) ^ 2) * (243 * c ^ 5 * L_n ^ 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMs2 (by norm_num))
              (hd'5_le.trans (mul_le_mul_of_nonneg_left hL5_6 (by positivity)))
              (by positivity) (by positivity)
        _ = 22356 * (c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2)) := by ring
    have ht3 : 156 * ((d' + 1 : ℝ)) ^ 5 ≤ 37908 * W_s := by
      rw [hW_s]
      have hsg1 : (1 : ℝ) ≤ (s : ℝ) * ((g + 1 : ℝ)) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hs1_r (one_le_pow₀ (by linarith only [hg0]))
      calc 156 * ((d' + 1 : ℝ)) ^ 5
          ≤ 156 * (243 * c ^ 5 * L_n ^ 6) :=
            mul_le_mul_of_nonneg_left
              (hd'5_le.trans (mul_le_mul_of_nonneg_left hL5_6 (by positivity))) (by norm_num)
        _ ≤ 156 * (243 * c ^ 5 * L_n ^ 6) * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2) :=
            le_mul_of_one_le_right (by positivity) hsg1
        _ = 37908 * (c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2)) := by ring
    linarith only [h1, ht1, ht2, ht3, hWs0]
  have hs_rect : (s : ℝ) * (S_rect : ℝ) ≤ 200000010 * W_s := by
    have hr1 : (s : ℝ) * ((200000000 : ℝ) * ((g + 1 : ℝ)) ^ 2 *
        (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6) ≤ 200000000 * W_s := by
      have hcl6 : (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6 ≤ c ^ 5 * L_n ^ 6 :=
        (pow_le_pow_left₀ (by positivity) hlogg_le 6).trans
          (le_mul_of_one_le_left (by positivity) hc5_ge1)
      rw [hW_s]
      calc (s : ℝ) * ((200000000 : ℝ) * ((g + 1 : ℝ)) ^ 2 * (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6)
          = (200000000 : ℝ) * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2) *
              (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6 := by ring
        _ ≤ (200000000 : ℝ) * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2) * (c ^ 5 * L_n ^ 6) :=
            mul_le_mul_of_nonneg_left hcl6 (by positivity)
        _ = 200000000 * (c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2)) := by ring
    have hr2 : (s : ℝ) * ((2 * ((s : ℝ) * (d' : ℝ)) + 1) * (g : ℝ) * (M : ℝ)) ≤ 10 * W_s := by
      have hd'_cL : (d' : ℝ) ≤ 3 * c ^ 5 * L_n ^ 6 := by
        have hc1_5 : c ≤ c ^ 5 := le_self_pow₀ (by linarith only [hc]) (by omega)
        have hL1_6 : L_n ≤ L_n ^ 6 := le_self_pow₀ hLn1 (by omega)
        have hcl : c * L_n ≤ c ^ 5 * L_n ^ 6 :=
          mul_le_mul hc1_5 hL1_6 (by positivity) (by positivity)
        have hd0 : (d' : ℝ) ≤ 3 * c * L_n := by linarith only [hd'1_le]
        linarith only [hd0, hcl]
      have hp1 : (s : ℝ) ^ 2 * (M : ℝ) * (g : ℝ) * (d' : ℝ) ≤ 3 * W_s := by
        rw [hW_s]
        have hgg : (g : ℝ) * (g : ℝ) ≤ (s : ℝ) * ((g + 1 : ℝ)) ^ 2 :=
          hgg_le.trans (le_mul_of_one_le_left (by positivity) hs1_r)
        calc (s : ℝ) ^ 2 * (M : ℝ) * (g : ℝ) * (d' : ℝ)
            ≤ (g : ℝ) * (g : ℝ) * (3 * c ^ 5 * L_n ^ 6) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hs2M_le_g (by positivity))
                hd'_cL (by positivity) (by positivity)
          _ ≤ ((s : ℝ) * ((g + 1 : ℝ)) ^ 2) * (3 * c ^ 5 * L_n ^ 6) :=
              mul_le_mul_of_nonneg_right hgg (by positivity)
          _ = 3 * (c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2)) := by ring
      have hp2 : (s : ℝ) * (g : ℝ) * (M : ℝ) ≤ W_s := by
        rw [hW_s]
        have hsM : (s : ℝ) * (M : ℝ) ≤ (s : ℝ) ^ 2 * (M : ℝ) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hs1_r (by omega)) (by positivity)
        have hsgM : (s : ℝ) * (g : ℝ) * (M : ℝ) ≤ (s : ℝ) * ((g + 1 : ℝ)) ^ 2 := by
          have h1 : (s : ℝ) * (M : ℝ) ≤ (g : ℝ) := hsM.trans hs2M_le_g
          calc (s : ℝ) * (g : ℝ) * (M : ℝ) = ((s : ℝ) * (M : ℝ)) * (g : ℝ) := by ring
            _ ≤ (g : ℝ) * (g : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ ((g + 1 : ℝ)) ^ 2 := hgg_le
            _ ≤ (s : ℝ) * ((g + 1 : ℝ)) ^ 2 :=
                le_mul_of_one_le_left (by positivity) hs1_r
        calc (s : ℝ) * (g : ℝ) * (M : ℝ) ≤ (s : ℝ) * ((g + 1 : ℝ)) ^ 2 := hsgM
          _ ≤ (c ^ 5 * L_n ^ 6) * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2) :=
              le_mul_of_one_le_left (by positivity) h1_cL6
          _ = c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2) := by ring
      linarith only [hp1, hp2, hWs0,
        show (s : ℝ) * ((2 * ((s : ℝ) * (d' : ℝ)) + 1) * (g : ℝ) * (M : ℝ)) =
          2 * ((s : ℝ) ^ 2 * (M : ℝ) * (g : ℝ) * (d' : ℝ)) +
          (s : ℝ) * (g : ℝ) * (M : ℝ) by ring]
    have hsr_eq : (S_rect : ℝ) =
        (200000000 : ℝ) * ((g + 1 : ℝ)) ^ 2 * (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6 +
        (2 * ((s : ℝ) * (d' : ℝ)) + 1) * (g : ℝ) * (M : ℝ) := by
      dsimp only [S_rect]; push_cast; ring
    linarith only [hr1, hr2,
      show (s : ℝ) * (S_rect : ℝ) =
        (s : ℝ) * ((200000000 : ℝ) * ((g + 1 : ℝ)) ^ 2 * (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6) +
        (s : ℝ) * ((2 * ((s : ℝ) * (d' : ℝ)) + 1) * (g : ℝ) * (M : ℝ)) by rw [hsr_eq]; ring]
  have hss : (S_single : ℝ) = (S_samp : ℝ) + (s : ℝ) * (S_rect : ℝ) := by
    dsimp only [S_single]; push_cast; rfl
  rw [← hW_s]
  change (S_single : ℝ) ≤ 210000000 * W_s
  linarith only [hss, hSs_r, hs_rect, hWs0]

private lemma batch_tk_nat_le {n d Mc : ℕ} (hMc1 : 1 ≤ Mc) (hd1_nat : d + 1 ≤ Mc * n) :
    2 * (21 * (Nat.log 2 ((d + 1) * n + 1) + 1)) + 2 ≤
      44 * (Mc + 2) * (Nat.log 2 (n + 2) + 3) := by
  let t_k := 21 * (Nat.log 2 ((d + 1) * n + 1) + 1)
  let ℓ := Nat.log 2 (n + 2) + 1
  have hlt_pow : (d + 1) * n + 1 < 2 ^ (Mc + 2 * ℓ) := by
    have h1 : (d + 1) * n + 1 ≤ Mc * (n + 2) ^ 2 := by
      calc (d + 1) * n + 1 ≤ (Mc * n) * n + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right n hd1_nat) 1
        _ = Mc * n ^ 2 + 1 := by ring
        _ ≤ Mc * (n + 2) ^ 2 := by
            have hn_sq : n ^ 2 + 1 ≤ (n + 2) ^ 2 := by
              have hexp : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
              omega
            calc Mc * n ^ 2 + 1 ≤ Mc * n ^ 2 + Mc := Nat.add_le_add_left hMc1 _
              _ = Mc * (n ^ 2 + 1) := by ring
              _ ≤ Mc * (n + 2) ^ 2 := Nat.mul_le_mul_left Mc hn_sq
    have hMc2 : Mc < 2 ^ Mc := Nat.lt_two_pow_self
    have hn2_ℓ : n + 2 < 2 ^ ℓ := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
    calc (d + 1) * n + 1 ≤ Mc * (n + 2) ^ 2 := h1
      _ < 2 ^ Mc * (2 ^ ℓ) ^ 2 := Nat.mul_lt_mul_of_le_of_lt hMc2.le
          (Nat.pow_lt_pow_left hn2_ℓ (by norm_num)) (by positivity)
      _ = 2 ^ (Mc + 2 * ℓ) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hlog_lt := Nat.log_lt_of_lt_pow (by omega) hlt_pow
  have hl : Nat.log 2 ((d + 1) * n + 1) + 1 ≤ Mc + 2 * (Nat.log 2 (n + 2) + 1) := by
    dsimp only [ℓ] at hlog_lt; omega
  have hprod : Mc + 2 * (Nat.log 2 (n + 2) + 1) ≤ (Mc + 2) * (Nat.log 2 (n + 2) + 3) := by
    have hexp : (Mc + 2) * (Nat.log 2 (n + 2) + 3) =
        Mc * Nat.log 2 (n + 2) + 3 * Mc + 2 * Nat.log 2 (n + 2) + 6 := by ring
    omega
  have ht_eq : 2 * t_k + 2 = 42 * (Nat.log 2 ((d + 1) * n + 1) + 1) + 2 := by
    dsimp only [t_k]; ring
  have h1_pos : 1 ≤ (Mc + 2) * (Nat.log 2 (n + 2) + 3) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  calc 2 * t_k + 2 = 42 * (Nat.log 2 ((d + 1) * n + 1) + 1) + 2 := ht_eq
    _ ≤ 42 * ((Mc + 2) * (Nat.log 2 (n + 2) + 3)) +
        2 * ((Mc + 2) * (Nat.log 2 (n + 2) + 3)) :=
      Nat.add_le_add (Nat.mul_le_mul_left 42 (hl.trans hprod)) (Nat.mul_le_mul_left 2 h1_pos)
    _ = 44 * (Mc + 2) * (Nat.log 2 (n + 2) + 3) := by ring

/-- Explicit polylogarithmic-prefactor gate bound for the $d$-threshold $s$-stripe Batch Hamming
Nearest Neighbor circuit. -/
lemma batch_stripe_gate_bound {n s d d' M S_samp : ℕ} {c α : ℝ}
    (hn16 : 16 ≤ n) (hs1 : 1 ≤ s) (hc : 2 ≤ c) (hα : 160 ≤ α)
    (hs_le_real : (s : ℝ) ≤ (n : ℝ) ^ (1 / α))
    (hreal_lt_2s : (n : ℝ) ^ (1 / α) ≤ 2 * (s : ℝ))
    (hd_le : (d : ℝ) ≤ c * Real.log (n : ℝ))
    (hd'_lt : (d' : ℝ) ≤ 2 * c * Real.log (n : ℝ))
    (hM_le_n20 : (M : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ))
    (hm10 : M ^ 10 ≤ (n + s - 1) / s)
    (hSsamp : S_samp ≤ 4 * M ^ 2 + 46 * M * (s * s + 1) * (d' + 1) ^ 5 + 156 * (d' + 1) ^ 5) :
    let g := (n + s - 1) / s
    let t_k := 21 * (Nat.log 2 ((d + 1) * n + 1) + 1)
    let S_rect :=
      200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d') + 1) * g * M
    let S_single := S_samp + s * S_rect
    let Mc : ℕ := ⌈c⌉₊ + 1
    let T_k : ℝ := 44 * ((Mc : ℝ) + 2)
    let K_b : ℝ := (100000000000 : ℝ) * T_k ^ 2 * c ^ 6
    (d * ((2 * t_k + 1) * S_single + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g) +
      3 * n * (d + 1) : ℕ) ≤
      ⌈K_b * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 9 * (n : ℝ) ^ (2 - 1 / α)⌉₊ := by
  intro g t_k S_rect S_single Mc T_k K_b
  apply Nat.cast_le (α := ℝ).mp
  refine le_trans ?_ (Nat.le_ceil _)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨s_real, hs_real⟩ : ∃ x : ℝ, x = (n : ℝ) ^ (1 / α) := ⟨_, rfl⟩
  have hs_real_pos : 0 < s_real := by rw [hs_real]; positivity
  obtain ⟨L_n, hL_n⟩ : ∃ x : ℝ, x = (Nat.log 2 (n + 2) + 3 : ℝ) := ⟨_, rfl⟩
  have hLn1 : 1 ≤ L_n := by
    rw [hL_n]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  have hlogn_le : Real.log (n : ℝ) ≤ L_n := by
    rw [hL_n]; exact log_nat_le_log2_add_three hn1
  have hclogn_gt1 : 1 < c * Real.log (n : ℝ) := by
    have hln : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ n))
    nlinarith [two_log_two_gt_one]
  have hd'1_le : (d' + 1 : ℝ) ≤ 3 * c * L_n := by
    have h0 : (d' : ℝ) + 1 ≤ 3 * c * Real.log (n : ℝ) := by linarith only [hd'_lt, hclogn_gt1]
    exact h0.trans (mul_le_mul_of_nonneg_left hlogn_le (by positivity))
  have hd1_le : (d + 1 : ℝ) ≤ 2 * c * L_n := by
    have h0 : (d : ℝ) + 1 ≤ 2 * c * Real.log (n : ℝ) := by linarith only [hd_le, hclogn_gt1]
    exact h0.trans (mul_le_mul_of_nonneg_left hlogn_le (by positivity))
  have hg_cover : n ≤ g * s := by
    change n ≤ ((n + s - 1) / s) * s
    rw [mul_comm]
    have hdiv := Nat.div_add_mod (n + s - 1) s
    have hrem : (n + s - 1) % s < s := Nat.mod_lt _ hs1
    omega
  have hs_le_sr : (s : ℝ) ≤ s_real := by rw [hs_real]; exact hs_le_real
  have hsr_le_2s : s_real ≤ 2 * (s : ℝ) := by rw [hs_real]; exact hreal_lt_2s
  have hg_ge_ns : (n : ℝ) / s_real ≤ (g : ℝ) := by
    rw [div_le_iff₀ hs_real_pos]
    calc (n : ℝ) ≤ ((g * s : ℕ) : ℝ) := by exact_mod_cast hg_cover
      _ = (g : ℝ) * (s : ℝ) := by push_cast; rfl
      _ ≤ (g : ℝ) * s_real := mul_le_mul_of_nonneg_left hs_le_sr (by positivity)
  have hns_ge_nhalf : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / s_real := by
    have h1a : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hα])
    rw [hs_real]
    calc (n : ℝ) ^ (1 / 2 : ℝ)
        ≤ (n : ℝ) ^ (1 - 1 / α) := Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith only [h1a])
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 / α) := Real.rpow_sub hn_pos 1 (1 / α)
      _ = (n : ℝ) / (n : ℝ) ^ (1 / α) := by rw [Real.rpow_one]
  have hg1_le_4ns : (g + 1 : ℝ) ≤ 4 * ((n : ℝ) / s_real) := by
    have hgn : g * s ≤ n + s := (Nat.div_mul_le_self (n + s - 1) s).trans (by omega)
    have hgs_r : (g : ℝ) * (s : ℝ) ≤ (n : ℝ) + (s : ℝ) := by exact_mod_cast hgn
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by positivity
    have hg_div : (g : ℝ) ≤ (n : ℝ) / (s : ℝ) + 1 := by
      have := (le_div_iff₀ hs_pos_r).mpr hgs_r
      simpa [add_div, div_self hs_pos_r.ne'] using this
    have hns : (n : ℝ) / (s : ℝ) ≤ 2 * ((n : ℝ) / s_real) := by
      rw [div_le_iff₀ hs_pos_r]
      calc (n : ℝ) = ((n : ℝ) / s_real) * s_real := by rw [div_mul_cancel₀ _ hs_real_pos.ne']
        _ ≤ ((n : ℝ) / s_real) * (2 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hsr_le_2s (div_nonneg hn_pos.le hs_real_pos.le)
        _ = 2 * ((n : ℝ) / s_real) * (s : ℝ) := by ring
    have hns1 : 1 ≤ (n : ℝ) / s_real := (Real.one_le_rpow hn1_r (by norm_num)).trans hns_ge_nhalf
    linarith only [hg_div, hns, hns1]
  obtain ⟨E_n, hE_n⟩ : ∃ x : ℝ, x = (n : ℝ) ^ (2 - 1 / α) := ⟨_, rfl⟩
  have hsg1_sq : (s : ℝ) * ((g + 1 : ℝ)) ^ 2 ≤ 16 * E_n := by
    calc (s : ℝ) * ((g + 1 : ℝ)) ^ 2
        ≤ s_real * (4 * ((n : ℝ) / s_real)) ^ 2 :=
          mul_le_mul hs_le_sr (pow_le_pow_left₀ (by positivity) hg1_le_4ns 2)
            (by positivity) (by positivity)
      _ = 16 * ((n : ℝ) ^ (2 : ℕ) / s_real) := by field_simp [hs_real_pos.ne']; ring
      _ = 16 * E_n := by
          rw [hs_real, hE_n, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
          norm_num
  have hgn_rpow : (g : ℝ) * (n : ℝ) ≤ 4 * E_n := by
    have hg_le_g1 : (g : ℝ) ≤ (g + 1 : ℝ) := by linarith only []
    calc (g : ℝ) * (n : ℝ) ≤ (4 * ((n : ℝ) / s_real)) * (n : ℝ) :=
          mul_le_mul (hg_le_g1.trans hg1_le_4ns) le_rfl (by positivity) (by positivity)
      _ = 4 * ((n : ℝ) ^ (2 : ℕ) / s_real) := by ring
      _ = 4 * E_n := by
          rw [hs_real, hE_n, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
          norm_num
  have hs_n160 : (s : ℝ) ≤ (n : ℝ) ^ (1 / 160 : ℝ) :=
    hs_le_real.trans (Real.rpow_le_rpow_of_exponent_le hn1_r
      (one_div_le_one_div_of_le (by norm_num) hα))
  have hs2M_le_g : (s : ℝ) ^ 2 * (M : ℝ) ≤ (g : ℝ) := by
    calc (s : ℝ) ^ 2 * (M : ℝ)
        ≤ ((n : ℝ) ^ (1 / 160 : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ (1 / 20 : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hs_n160 2) hM_le_n20
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ (1 / 80 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      _ = (n : ℝ) ^ (1 / 16 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
      _ ≤ (g : ℝ) := hns_ge_nhalf.trans hg_ge_ns
  have htk_r : 2 * (t_k : ℝ) + 2 ≤ T_k * L_n := by
    have hd1_nat : d + 1 ≤ Mc * n := by
      have hln_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos hn_pos; linarith
      have hdr : (d : ℝ) ≤ (⌈c⌉₊ : ℝ) * (n : ℝ) :=
        hd_le.trans ((mul_le_mul_of_nonneg_left hln_n (by positivity)).trans
          (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)))
      have hdn : d ≤ ⌈c⌉₊ * n := Nat.cast_le (α := ℝ).mp (by push_cast; exact hdr)
      dsimp only [Mc]
      have hexp : (⌈c⌉₊ + 1) * n = ⌈c⌉₊ * n + n := by ring
      omega
    have htk_nat := batch_tk_nat_le (by dsimp only [Mc]; omega) hd1_nat
    have hcast : ((2 * t_k + 2 : ℕ) : ℝ) ≤
        ((44 * (Mc + 2) * (Nat.log 2 (n + 2) + 3) : ℕ) : ℝ) := by exact_mod_cast htk_nat
    dsimp only [T_k]; rw [hL_n]; push_cast at hcast; linarith only [hcast]
  have hg_le_n : g ≤ n := by
    dsimp only [g]
    refine Nat.div_le_of_le_mul ?_
    cases s with
    | zero => omega
    | succ s' =>
      have hs'n : s' ≤ s' * n := Nat.le_mul_of_pos_right s' (by omega)
      have hexp : (s' + 1) * n = n + s' * n := by ring
      omega
  have hlogg_le : (Nat.log 2 (g + 2) + 3 : ℝ) ≤ L_n := by
    have h12 : (Nat.log 2 (g + 2) : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
      exact_mod_cast Nat.log_mono_right (by omega)
    rw [hL_n]; linarith only [h12]
  have hS_single_r : (S_single : ℝ) ≤
      210000000 * (c ^ 5 * L_n ^ 6 * ((s : ℝ) * ((g + 1 : ℝ)) ^ 2)) :=
    batch_single_gate_real_le hs1 hc hLn1 hd'1_le hlogg_le hs2M_le_g hm10 hSsamp
  have hTk1 : 1 ≤ T_k := by dsimp only [T_k]; linarith [Nat.cast_nonneg (α := ℝ) Mc]
  have h1a : 1 / α ≤ 1 := (div_le_one (by linarith only [hα])).mpr (by linarith only [hα])
  have hn_le_En : (n : ℝ) ≤ E_n := by
    rw [hE_n]
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith only [h1a])
  have hEn1 : 1 ≤ E_n := hn1_r.trans hn_le_En
  have halg := batch_per_level_algebra hc hLn1 hTk1 hEn1 hd1_le hn_le_En hsg1_sq hgn_rpow htk_r
    hS_single_r
  dsimp only [K_b]
  rw [← hL_n, ← hE_n]
  exact halg

/-- Monomial tenth-power bound $M^{10} \le \lceil n / s \rceil$ from $M \le n^{1/20}$ and
$s \le n^{1/\alpha}$ ($\alpha \ge 2$). -/
lemma batch_monomial_pow10_le_group {n s M : ℕ} {α : ℝ}
    (hn1 : 1 ≤ n) (hs1 : 1 ≤ s) (hα : 2 ≤ α)
    (hs_le_real : (s : ℝ) ≤ (n : ℝ) ^ (1 / α))
    (hM_le_n20 : (M : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ)) :
    M ^ 10 ≤ (n + s - 1) / s := by
  let g := (n + s - 1) / s
  let s_real := (n : ℝ) ^ (1 / α)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  apply Nat.cast_le (α := ℝ).mp
  have hg_cover : n ≤ g * s := by
    change n ≤ ((n + s - 1) / s) * s; rw [mul_comm]
    have hdiv := Nat.div_add_mod (n + s - 1) s
    have hrem : (n + s - 1) % s < s := Nat.mod_lt _ hs1
    omega
  have hg_ge : (n : ℝ) / s_real ≤ (g : ℝ) := by
    rw [div_le_iff₀ (by dsimp only [s_real]; positivity)]
    calc (n : ℝ) ≤ ((g * s : ℕ) : ℝ) := by exact_mod_cast hg_cover
      _ = (g : ℝ) * (s : ℝ) := by push_cast; rfl
      _ ≤ (g : ℝ) * s_real := mul_le_mul_of_nonneg_left hs_le_real (by positivity)
  have h1 : ((M ^ 10 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) 10]
    calc (M : ℝ) ^ (10 : ℝ) ≤ ((n : ℝ) ^ (1 / 20 : ℝ)) ^ (10 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hM_le_n20 (by norm_num)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
  have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / s_real := by
    have : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hα
    calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / α) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 / α) := Real.rpow_sub hn_pos 1 (1 / α)
      _ = (n : ℝ) / s_real := by rw [Real.rpow_one]
  exact h1.trans (h2.trans hg_ge)

/-- Pure-exponent subquadratic randomized multi-output circuit upper bound for Batch Hamming Nearest
Neighbors: there exists $U_{\mathrm{nn}} \ge 1$ such that for every $c \ge 2$, for all sufficiently
large $n \ge N_0(c)$ and all $d \le c \log n$, `batchHammingMinDistOneHot hn d` has a randomized
`MultiCircuit` of gate size at most $\lfloor n^{2 - 1 / (U_{\mathrm{nn}} c \log^2 c)} \rfloor_+$
with joint error probability at most $1 / n$ across all $n$ queries simultaneously. -/
theorem exists_pure_subquadratic_batchHammingNearestNeighbor :
    ∃ U_nn : ℝ, 1 ≤ U_nn ∧
      ∀ c : ℝ, 2 ≤ c → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ (n : ℕ) (hn : 1 ≤ n) (d : ℕ), N₀ ≤ n → (d : ℝ) ≤ c * Real.log (n : ℝ) →
          HasRandMultiCircuitSize (batchHammingMinDistOneHot hn d)
            ⌊(n : ℝ) ^ (2 - 1 / (U_nn * c * (Real.log c) ^ 2))⌋₊
            (1 / (n : ℝ)) := by
  obtain ⟨u₀, _, hu₀_spec⟩ :=
    exists_subquadratic_binom_param 120000 (1 / 40) (by norm_num) (by norm_num)
  let u₁ : ℝ := max u₀ ((120000 : ℝ) ^ 2 + 1)
  let U : ℝ := 8 * u₁
  have hu₁_ge_u₀ : u₀ ≤ u₁ := le_max_left _ _
  have hu₁_big : (120000 : ℝ) ^ 2 ≤ u₁ :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  refine ⟨2 * U, by dsimp only [U]; linarith, fun c hc ↦ ?_⟩
  let α := U * c * (Real.log c) ^ 2
  have hα_ge : 4 * (120000 : ℝ) ^ 2 < α := by
    have hlc : 1 < 2 * Real.log c :=
      lt_of_lt_of_le two_log_two_gt_one
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hc) (by norm_num))
    have h2l : 1 < 4 * (Real.log c) ^ 2 := by nlinarith
    have hu1_gt : (120000 : ℝ) ^ 2 < u₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hu1c : 2 * (120000 : ℝ) ^ 2 < u₁ * c := by nlinarith
    dsimp only [α, U]; nlinarith
  let η := 1 / (2 * α)
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let Mc : ℕ := ⌈c⌉₊ + 1
  let T_k : ℝ := 44 * ((Mc : ℝ) + 2)
  let K_b : ℝ := (100000000000 : ℝ) * T_k ^ 2 * c ^ 6
  have hKb1 : 1 ≤ K_b := by
    have hTk1 : 1 ≤ T_k := by dsimp only [T_k]; linarith [Nat.cast_nonneg (α := ℝ) Mc]
    have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ (by linarith)
    have hprod : 1 ≤ T_k ^ 2 * c ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hTk1) hc6
    dsimp only [K_b]; linarith only [hprod]
  obtain ⟨N_abs, hN16, habs⟩ := exists_nat_threshold_absorb_polylog 9 hKb1 hη0 hη1
  let N_s : ℕ := ⌈(16 : ℝ) ^ α⌉₊ + 1
  refine ⟨max N_abs N_s, by omega, fun n hn1 d hn hd ↦ ?_⟩
  have hn_abs : N_abs ≤ n := (le_max_left _ _).trans hn
  have hn16 : 16 ≤ n := hN16.trans hn_abs
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let s_real := (n : ℝ) ^ (1 / α)
  have hs_big : 16 ≤ s_real := by
    have h16_α : (16 : ℝ) ^ α ≤ (n : ℝ) := by
      have : ⌈(16 : ℝ) ^ α⌉₊ ≤ n := (Nat.le_succ _).trans ((le_max_right _ _).trans hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    calc (16 : ℝ) = ((16 : ℝ) ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith), Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 / α) := Real.rpow_le_rpow (by positivity) h16_α (by positivity)
  let s := ⌊s_real⌋₊
  have hs16 : 16 ≤ s := Nat.le_floor hs_big
  have hs1 : 1 ≤ s := by omega
  have hs2 : 2 ≤ s := by omega
  have hs_le_real : (s : ℝ) ≤ s_real := Nat.floor_le (by dsimp only [s_real]; positivity)
  have hreal_lt_2s : s_real ≤ 2 * (s : ℝ) := by
    have := Nat.lt_floor_add_one s_real
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  let d' := ⌈c * Real.log (n : ℝ)⌉₊
  have hdd' : d ≤ d' := Nat.cast_le.mp (hd.trans (Nat.le_ceil _))
  have hd'_ge : c * Real.log (n : ℝ) ≤ (d' : ℝ) := Nat.le_ceil _
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn2))
  have hclogn_gt1 : 1 < c * Real.log (n : ℝ) := by
    have hln : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn2)
    nlinarith [two_log_two_gt_one]
  have hd'_lt : (d' : ℝ) ≤ 2 * c * Real.log (n : ℝ) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ c * Real.log (n : ℝ))
    linarith
  have hd'_req : (80000 : ℝ) ^ 2 * Real.log (s : ℝ) < (d' : ℝ) := by
    have hlogs : Real.log (s : ℝ) ≤ Real.log (n : ℝ) / α := by
      have h1 := Real.log_le_log (by positivity) hs_le_real
      rw [Real.log_rpow hn_pos] at h1
      exact h1.trans_eq (by ring)
    calc (80000 : ℝ) ^ 2 * Real.log (s : ℝ)
        ≤ (80000 : ℝ) ^ 2 * (Real.log (n : ℝ) / α) :=
          mul_le_mul_of_nonneg_left hlogs (by positivity)
      _ < α * (Real.log (n : ℝ) / α) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hlogn_pos (by linarith))
      _ = Real.log (n : ℝ) := mul_div_cancel₀ _ (by linarith)
      _ ≤ (d' : ℝ) := (le_mul_of_one_le_left hlogn_pos.le (by linarith)).trans hd'_ge
  let U_mon := blockDisjMonomialUniv s s d' (blockDisjBaseDeg s s d')
  let M := U_mon.card
  let eU : Fin M ≃ U_mon :=
    ((Fintype.equivFin U_mon).trans (finCongr (Fintype.card_coe U_mon))).symm
  have hM_le_n20 : (M : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have hMr : (M : ℝ) ≤ ((s ^ 4 : ℕ) : ℝ) *
        ((2 * d').choose ⌊80000 * Real.sqrt ((d' : ℝ) * Real.log (s : ℝ))⌋₊ : ℝ) := by
      exact_mod_cast card_blockDisjMonomialUniv_symm_le s d' hs2 hd'_req
    have hbinom := binom_subquad_bound hu₀_spec hu₁_ge_u₀ hu₁_big hc hn2 hd'_lt hs1 hs_le_real
    have hs4_le : ((s ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
      calc ((s ^ 4 : ℕ) : ℝ)
          ≤ s_real ^ (4 : ℝ) := by
            rw [Nat.cast_pow, Real.rpow_ofNat]
            exact pow_le_pow_left₀ (by positivity) hs_le_real 4
        _ = (n : ℝ) ^ (4 / α) := by
            dsimp only [s_real]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
              ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    calc (M : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) :=
          hMr.trans (mul_le_mul hs4_le hbinom (by positivity) (by positivity))
      _ = (n : ℝ) ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  let g := (n + s - 1) / s
  have hm10 : M ^ 10 ≤ g :=
    batch_monomial_pow10_le_group hn1 hs1 (by linarith) hs_le_real hM_le_n20
  let t_k := 21 * (Nat.log 2 ((d + 1) * n + 1) + 1)
  let S_rect :=
    200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d') + 1) * g * M
  let S_samp_ub := 4 * M ^ 2 + 46 * M * (s * s + 1) * (d' + 1) ^ 5 + 156 * (d' + 1) ^ 5
  let G_k := (2 * t_k + 1) * (S_samp_ub + s * S_rect) + 2 * (g * n) * (2 * t_k + 2) ^ 2 + n * g
  have heach_k : ∀ k : Fin d,
      HasRandMultiCircuitSize (batchHammingAtMostBool d k.val n) G_k
        (1 / ((d + 1 : ℝ) * (n : ℝ))) := by
    intro k
    have hk := hasRandMultiCircuitSize_batchAtMost_of_sampler hn1 hs1 hdd' hm10
      (blockDisjSupportFamily s s d' eU) (hammingBlockDisjSamplerCircuit s s d' k.val eU)
      (hammingBlockDisj_sampler_acc s s d' k.val eU)
    have hsz := size_hammingBlockDisjSamplerCircuit_le s s d' k.val eU
    refine hk.mono ?_ le_rfl
    dsimp only [G_k]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2 * t_k + 1) (Nat.add_le_add_right hsz _)) _) _
  have hall_k := HasRandMultiCircuitSize.finTuple_union heach_k
  have hfinal := hall_k.comp_det_right (exactMinDistFromAtMostCircuit n d)
  have hfn : (fun z ↦ (exactMinDistFromAtMostCircuit n d).eval
      (fun kj : Fin d × Fin n ↦ batchHammingAtMostBool d kj.1.val n z kj.2)) =
      batchHammingMinDistOneHot hn1 d :=
    funext (eval_exactMinDistFromAtMostCircuit hn1 d)
  rw [hfn] at hfinal
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hfinal
  have herr_le : (d : ℝ) * (1 / ((d + 1 : ℝ) * (n : ℝ))) ≤ 1 / (n : ℝ) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith only [hn_pos]
  have hgate_tot : d * G_k + (exactMinDistFromAtMostCircuit n d).size ≤
      ⌊(n : ℝ) ^ (2 - 1 / ((2 * U) * c * (Real.log c) ^ 2))⌋₊ := by
    have h1 : d * G_k + (exactMinDistFromAtMostCircuit n d).size ≤ d * G_k + 3 * n * (d + 1) :=
      Nat.add_le_add_left (size_exactMinDistFromAtMostCircuit_le n d) _
    have h2 := batch_stripe_gate_bound hn16 hs1 hc (by linarith) hs_le_real hreal_lt_2s
      hd hd'_lt hM_le_n20 hm10 (le_refl S_samp_ub)
    have hrew1 : 2 - 1 / α = 2 - 2 * η := by dsimp only [η]; ring
    have hrew2 : 2 - η = 2 - 1 / ((2 * U) * c * (Real.log c) ^ 2) := by dsimp only [η, α]; ring
    rw [hrew1] at h2
    exact h1.trans (h2.trans (by rw [← hrew2]; exact habs hn_abs))
  exact hfinal.mono hgate_tot herr_le

end Computability
