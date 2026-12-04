module

public import PaperLib.Computability.QueryComplexity.GridRoundCompression

import PaperLib.Computability.QueryComplexity.YaoMinimax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutual Query Separation and the Relational Adversary Method for Local Search

This module formalizes the mutual query separation principle for deterministic multi-round batch
query algorithms and the Aaronson–Zhang relational adversary method (in both general weighted and
constant-row-sum forms) for multi-round and fully adaptive local search on undirected simple graphs,
building on `QueryComplexity.DetQueryAlg`, `QueryComplexity.RandQueryAlg`, and Yao's minimax
transfer `QueryComplexity.le_randComplexityWithProb_yao`.

## Main declarations

- `QueryComplexity.DetQueryAlg.exists_mem_queriedSet_inter_of_run_ne`,
  `QueryComplexity.DetQueryAlg.exists_mem_queriedSet_of_run_ne`: mutual query separation for
  deterministic multi-round algorithms producing distinct outputs.
- `QueryComplexity.pairwiseConflictWeight`, `QueryComplexity.conflictWeight`: pairwise and row-wise
  conflict weights of a test family $F : \iota \to (V \to \beta)$ under a relational weight matrix
  $W : \iota \to \iota \to \mathbb{R}$.
- `QueryComplexity.le_mul_avgQueryCost_of_weighted_relational_adversary`,
  `QueryComplexity.le_mul_avgQueryCost_of_relational_adversary`,
  `QueryComplexity.le_avgQueryCost_of_relational_adversary`: deterministic distributional query-cost
  lower bounds from weighted and constant-row-sum relational adversary matrices.
- `QueryComplexity.le_randQueryComplexityWithProb_of_weighted_relational_adversary`,
  `QueryComplexity.le_randAdaptiveWithProb_of_weighted_relational_adversary`,
  `QueryComplexity.le_randQueryComplexityWithProb_of_relational_adversary`,
  `QueryComplexity.le_randAdaptiveQueryComplexityWithProb_of_relational_adversary`: multi-round and
  fully adaptive randomized query complexity lower bounds via the relational adversary method.
-/

@[expose] public section

/- Explicit universe variables `u` and `v` parameterize the vertex type `V : Type u` and value type
`β : Type v` of `DetQueryAlg V β t` in `Type (max u v)`. -/
universe u v

section MutualQuerySeparation

namespace QueryComplexity.DetQueryAlg

variable {V : Type u} [DecidableEq V] {β : Type v} {t : ℕ}

/-- If a deterministic $t$-round algorithm $A$ produces distinct outputs on $f_1$ and $f_2$, then
there exists a vertex $v$ queried by $A$ on both $f_1$ and $f_2$ such that $f_1(v) \ne f_2(v)$. -/
theorem exists_mem_queriedSet_inter_of_run_ne (A : DetQueryAlg V β t)
    {f₁ f₂ : V → β} (hne : A.run f₁ ≠ A.run f₂) :
    ∃ v ∈ A.queriedSet f₁ ∩ A.queriedSet f₂, f₁ v ≠ f₂ v := by
  induction A with
  | halt out =>
    rw [run_halt, run_halt] at hne
    exact False.elim (hne rfl)
  | query batch next ih =>
    by_cases hbatch : ∀ v ∈ batch, f₁ v = f₂ v
    · have hresp : (fun x : batch ↦ f₁ x.1) = (fun x : batch ↦ f₂ x.1) :=
        funext fun x ↦ hbatch x.1 x.2
      have hne' : (next (fun x : batch ↦ f₁ x.1)).run f₁ ≠
          (next (fun x : batch ↦ f₁ x.1)).run f₂ := by
        intro heq
        apply hne
        simp only [run_query]
        rw [← hresp]
        exact heq
      obtain ⟨v, hv, hvf⟩ := ih (fun x : batch ↦ f₁ x.1) hne'
      rw [Finset.mem_inter] at hv
      refine ⟨v, Finset.mem_inter.mpr ⟨?_, ?_⟩, hvf⟩
      · rw [queriedSet_query]
        exact Finset.mem_union_right _ hv.1
      · rw [queriedSet_query, ← hresp]
        exact Finset.mem_union_right _ hv.2
    · push Not at hbatch
      rcases hbatch with ⟨v, hv, hvf⟩
      rw [queriedSet_query, queriedSet_query]
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hv, Finset.mem_union_left _ hv⟩, hvf⟩

/-- If a deterministic $t$-round algorithm $A$ produces distinct outputs on $f_1$ and $f_2$, then
there exists a vertex $v$ queried by $A$ on $f_1$ such that $f_1(v) \ne f_2(v)$. -/
lemma exists_mem_queriedSet_of_run_ne (A : DetQueryAlg V β t)
    {f₁ f₂ : V → β} (hne : A.run f₁ ≠ A.run f₂) : ∃ v ∈ A.queriedSet f₁, f₁ v ≠ f₂ v := by
  obtain ⟨v, hv, hvf⟩ := A.exists_mem_queriedSet_inter_of_run_ne hne
  exact ⟨v, (Finset.mem_inter.mp hv).1, hvf⟩

end QueryComplexity.DetQueryAlg

end MutualQuerySeparation

section ConflictWeight

namespace QueryComplexity

variable {V β ι : Type*}

/-- The pairwise conflict weight $w_{\mathrm{conf}}(F, W, y, z, v)$, equal to $W(y, z)$ when
$F_y(v) \ne F_z(v)$ and $0$ otherwise. -/
noncomputable def pairwiseConflictWeight (F : ι → (V → β)) (W : ι → ι → ℝ) (y z : ι)
    (v : V) : ℝ := by
  classical exact if F y v ≠ F z v then W y z else 0

/-- Definitional equality for `QueryComplexity.pairwiseConflictWeight`. -/
lemma pairwiseConflictWeight_def (F : ι → (V → β)) (W : ι → ι → ℝ) (y z : ι) (v : V) :
    pairwiseConflictWeight F W y z v =
      have := Classical.propDecidable (F y v ≠ F z v)
      if F y v ≠ F z v then W y z else 0 := by
  simp only [pairwiseConflictWeight]
  split_ifs <;> rfl

/-- Given any decidability witness for $F_y(v) \ne F_z(v)$, `QueryComplexity.pairwiseConflictWeight`
agrees with the corresponding conditional expression. -/
lemma pairwiseConflictWeight_eq_ite (F : ι → (V → β)) (W : ι → ι → ℝ) (y z : ι) (v : V)
    [Decidable (F y v ≠ F z v)] :
    pairwiseConflictWeight F W y z v = if F y v ≠ F z v then W y z else 0 := by
  rw [pairwiseConflictWeight_def]
  split_ifs <;> rfl

/-- When $F_y(v) \ne F_z(v)$, the pairwise conflict weight equals $W(y, z)$. -/
@[simp, grind =]
lemma pairwiseConflictWeight_of_ne {F : ι → (V → β)} {W : ι → ι → ℝ} {y z : ι} {v : V}
    (hne : F y v ≠ F z v) : pairwiseConflictWeight F W y z v = W y z := by
  rw [pairwiseConflictWeight_def]
  simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]

/-- When $F_y(v) = F_z(v)$, the pairwise conflict weight vanishes. -/
@[simp, grind =]
lemma pairwiseConflictWeight_of_eq {F : ι → (V → β)} {W : ι → ι → ℝ} {y z : ι} {v : V}
    (heq : F y v = F z v) : pairwiseConflictWeight F W y z v = 0 := by
  rw [pairwiseConflictWeight_def]
  simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte]

/-- On the diagonal $y = z$, the pairwise conflict weight vanishes at every vertex $v$. -/
lemma pairwiseConflictWeight_self (F : ι → (V → β)) (W : ι → ι → ℝ) (y : ι) (v : V) :
    pairwiseConflictWeight F W y y v = 0 :=
  pairwiseConflictWeight_of_eq rfl

/-- For non-negative relational weights $W$, every pairwise conflict weight is non-negative. -/
lemma pairwiseConflictWeight_nonneg {F : ι → (V → β)} {W : ι → ι → ℝ}
    (hnonneg : ∀ y z : ι, 0 ≤ W y z) (y z : ι) (v : V) :
    0 ≤ pairwiseConflictWeight F W y z v := by
  rw [pairwiseConflictWeight_def]
  split_ifs
  · exact hnonneg y z
  · exact le_rfl

/-- For non-negative relational weights $W$, the pairwise conflict weight at $(y, z, v)$ is at most
$W(y, z)$. -/
lemma pairwiseConflictWeight_le {F : ι → (V → β)} {W : ι → ι → ℝ}
    (hnonneg : ∀ y z : ι, 0 ≤ W y z) (y z : ι) (v : V) :
    pairwiseConflictWeight F W y z v ≤ W y z := by
  rw [pairwiseConflictWeight_def]
  split_ifs
  · exact le_rfl
  · exact hnonneg y z

/-- The conflict weight $\sum_{z : F_y(v) \ne F_z(v)} W(y, z)$ of index $y$ at vertex $v$. -/
noncomputable def conflictWeight [Fintype ι] (F : ι → (V → β)) (W : ι → ι → ℝ) (y : ι)
    (v : V) : ℝ :=
  ∑ z : ι, pairwiseConflictWeight F W y z v

/-- Definitional equality for `QueryComplexity.conflictWeight`. -/
lemma conflictWeight_def [Fintype ι] (F : ι → (V → β)) (W : ι → ι → ℝ) :
    conflictWeight F W = fun y v ↦ ∑ z : ι, pairwiseConflictWeight F W y z v :=
  rfl

/-- Unfolding identity expressing `QueryComplexity.conflictWeight` as the sum of pairwise conflict
weights over all indices $z$. -/
@[simp, grind =]
lemma conflictWeight_apply [Fintype ι] (F : ι → (V → β)) (W : ι → ι → ℝ) (y : ι) (v : V) :
    conflictWeight F W y v = ∑ z : ι, pairwiseConflictWeight F W y z v :=
  rfl

/-- Expression for `QueryComplexity.conflictWeight` as the sum of $W(y, z)$ over the filtered subset
of indices $z$ with $F_y(v) \ne F_z(v)$. -/
lemma conflictWeight_eq_sum_filter [Fintype ι] (F : ι → (V → β)) (W : ι → ι → ℝ) (y : ι) (v : V)
    [DecidablePred (fun z : ι ↦ F y v ≠ F z v)] :
    conflictWeight F W y v = ∑ z ∈ Finset.univ.filter (fun z : ι ↦ F y v ≠ F z v), W y z := by
  rw [conflictWeight_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ ↦ pairwiseConflictWeight_eq_ite F W y z v

/-- For non-negative relational weights $W$, every conflict weight is non-negative. -/
lemma conflictWeight_nonneg [Fintype ι] {F : ι → (V → β)} {W : ι → ι → ℝ}
    (hnonneg : ∀ y z : ι, 0 ≤ W y z) (y : ι) (v : V) :
    0 ≤ conflictWeight F W y v :=
  Finset.sum_nonneg fun z _ ↦ pairwiseConflictWeight_nonneg hnonneg y z v

end QueryComplexity

end ConflictWeight

section DeterministicRelationalAdversary

namespace QueryComplexity

variable {V : Type u} {β : Type v} [Preorder β] {ι : Type*} {t : ℕ}

/-- If a deterministic algorithm $A$ outputs local minima on both $F_y$ and $F_z$ under
local-minimum disjointness of $W \ge 0$, then $W(y, z)$ is bounded by the sum of pairwise conflict
weights over the vertices queried by $A$ on $F_y$. -/
lemma weight_le_sum_queriedSet_of_isLocalMin [DecidableEq V] (G : SimpleGraph V)
    (A : DetQueryAlg V β t) (F : ι → (V → β)) (W : ι → ι → ℝ) (hnonneg : ∀ y z : ι, 0 ≤ W y z)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    {y z : ι} (hy : IsLocalMin G (F y) (A.run (F y))) (hz : IsLocalMin G (F z) (A.run (F z))) :
    W y z ≤ ∑ v ∈ A.queriedSet (F y), pairwiseConflictWeight F W y z v := by
  by_cases hrun : A.run (F y) = A.run (F z)
  · linarith [hdisj y z (A.run (F y)) hy (hrun ▸ hz), Finset.sum_nonneg (s := A.queriedSet (F y))
      (f := fun v ↦ pairwiseConflictWeight F W y z v)
      fun v _ ↦ pairwiseConflictWeight_nonneg hnonneg y z v]
  · obtain ⟨v₀, hv₀, hne⟩ := A.exists_mem_queriedSet_of_run_ne hrun
    have hle := Finset.single_le_sum (f := fun v ↦ pairwiseConflictWeight F W y z v)
      (fun v _ ↦ pairwiseConflictWeight_nonneg hnonneg y z v) hv₀
    rwa [pairwiseConflictWeight_of_ne hne] at hle

/-- For any deterministic algorithm $A$ and non-negative local-minimum-disjoint relational weights
$W$, the product of the local-minimum indicators at $y$ and $z$ with $W(y, z)$ is bounded by the
sum of pairwise conflict weights over the vertices queried by $A$ on $F_y$. -/
lemma localMinIndicator_mul_weight_le_sum_queriedSet [DecidableEq V] (G : SimpleGraph V)
    (A : DetQueryAlg V β t) (F : ι → (V → β)) (W : ι → ι → ℝ) (hnonneg : ∀ y z : ι, 0 ≤ W y z)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (y z : ι) :
    localMinIndicator G (F y) (A.run (F y)) *
        localMinIndicator G (F z) (A.run (F z)) * W y z ≤
      ∑ v ∈ A.queriedSet (F y), pairwiseConflictWeight F W y z v := by
  by_cases hy : IsLocalMin G (F y) (A.run (F y))
  · by_cases hz : IsLocalMin G (F z) (A.run (F z))
    · rw [localMinIndicator_of_min hy, localMinIndicator_of_min hz, one_mul, one_mul]
      exact weight_le_sum_queriedSet_of_isLocalMin G A F W hnonneg hdisj hy hz
    · rw [localMinIndicator_of_not_min hz, mul_zero, zero_mul]
      exact Finset.sum_nonneg fun v _ ↦ pairwiseConflictWeight_nonneg hnonneg y z v
  · rw [localMinIndicator_of_not_min hy, zero_mul, zero_mul]
    exact Finset.sum_nonneg fun v _ ↦ pairwiseConflictWeight_nonneg hnonneg y z v

/-- If every conflict weight is bounded by $\Delta_{\max} \ge 0$, then for each index $y$ the
indicator-weighted row sum is at most $\Delta_{\max}$ times the query count of $A$ on $F_y$. -/
lemma sum_row_mul_localMinIndicator_le [Fintype ι] (G : SimpleGraph V)
    (A : DetQueryAlg V β t) (F : ι → (V → β)) (W : ι → ι → ℝ) {Δmax : ℝ}
    (hnonneg : ∀ y z : ι, 0 ≤ W y z)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (hΔnonneg : 0 ≤ Δmax) (hconflict : ∀ (y : ι) (v : V), conflictWeight F W y v ≤ Δmax)
    (y : ι) :
    localMinIndicator G (F y) (A.run (F y)) *
        (∑ z : ι, localMinIndicator G (F z) (A.run (F z)) * W y z) ≤
      Δmax * (A.queryCount (F y) : ℝ) := by
  classical
  rw [Finset.mul_sum, Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm]
  refine (Finset.sum_le_sum fun z _ ↦
    localMinIndicator_mul_weight_le_sum_queriedSet G A F W hnonneg hdisj y z).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦ Δmax) fun v _ ↦ ?_).trans ?_
  · rw [← conflictWeight_apply]
    exact hconflict y v
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (A.card_queriedSet_le_queryCount (F y))) hΔnonneg

/-- Let $W$ be a symmetric non-negative local-minimum-disjoint relational weight matrix over a
finite nonempty family $F : \iota \to (V \to \beta)$ with total weight at least $S$, row sums at
most $D$, and conflict weights at most $\Delta_{\max} \ge 0$. Then every deterministic $t$-round
algorithm $A$ satisfies
$S - 2(1 - \overline{p}_{\mathrm{succ}}(G, A, F)) |\iota| D \le
|\iota| \Delta_{\max} \overline{q}(A, F)$. -/
theorem le_mul_avgQueryCost_of_weighted_relational_adversary [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (A : DetQueryAlg V β t) (F : ι → (V → β)) (W : ι → ι → ℝ)
    {S D Δmax : ℝ} (hnonneg : ∀ y z : ι, 0 ≤ W y z) (hsymm : ∀ y z : ι, W y z = W z y)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (hsum : S ≤ ∑ y : ι, ∑ z : ι, W y z) (hrow_le : ∀ y : ι, ∑ z : ι, W y z ≤ D)
    (hΔnonneg : 0 ≤ Δmax) (hconflict : ∀ (y : ι) (v : V), conflictWeight F W y v ≤ Δmax) :
    S - 2 * (1 - A.avgSuccessProb G F) * (Fintype.card ι : ℝ) * D ≤
      (Fintype.card ι : ℝ) * Δmax * A.avgQueryCost F := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  set I : ι → ℝ := fun y ↦ localMinIndicator G (F y) (A.run (F y))
  have hupper : ∑ y : ι, I y * (∑ z : ι, I z * W y z) ≤
      (Fintype.card ι : ℝ) * Δmax * A.avgQueryCost F := by
    have hcost : (Fintype.card ι : ℝ) * Δmax * A.avgQueryCost F =
        Δmax * ∑ y : ι, (A.queryCount (F y) : ℝ) := by
      rw [DetQueryAlg.avgQueryCost_def]
      field_simp [hcard_ne]
    rw [hcost, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦
      sum_row_mul_localMinIndicator_le G A F W hnonneg hdisj hΔnonneg hconflict y
  have hpt : ∑ y : ι, ∑ z : ι, (I y + I z - 1) * W y z ≤
      ∑ y : ι, I y * (∑ z : ι, I z * W y z) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦
      mul_le_mul_of_nonneg_right ?_ (hnonneg y z)
    nlinarith [localMinIndicator_le_one G (F y) (A.run (F y)),
      localMinIndicator_le_one G (F z) (A.run (F z))]
  have hdecomp : ∑ y : ι, ∑ z : ι, (I y + I z - 1) * W y z =
      ∑ y : ι, ∑ z : ι, W y z - 2 * ∑ y : ι, (1 - I y) * (∑ z : ι, W y z) := by
    have hsymm_sum : ∑ y : ι, ∑ z : ι, (1 - I z) * W y z =
        ∑ y : ι, ∑ z : ι, (1 - I y) * W y z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hsymm y z]
    have hsub : ∑ y : ι, ∑ z : ι, (I y + I z - 1) * W y z = ∑ y : ι, ∑ z : ι, W y z -
        ∑ y : ι, ∑ z : ι, (1 - I y) * W y z - ∑ y : ι, ∑ z : ι, (1 - I z) * W y z := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub, hsymm_sum]
    simp_rw [← Finset.mul_sum]
    ring
  have hrow_bound : ∑ y : ι, (1 - I y) * (∑ z : ι, W y z) ≤
      (1 - A.avgSuccessProb G F) * (Fintype.card ι : ℝ) * D := by
    refine (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hrow_le y)
      (sub_nonneg.mpr (localMinIndicator_le_one G (F y) (A.run (F y))))).trans ?_
    rw [DetQueryAlg.avgSuccessProb_def, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact le_of_eq (by field_simp [hcard_ne])
  linarith

/-- When every row of a symmetric non-negative local-minimum-disjoint relational matrix $W$ sums to
$D$ and every conflict weight is at most $\Delta_{\max} \ge 0$, every deterministic $t$-round
algorithm $A$ satisfies $(2 \overline{p}_{\mathrm{succ}}(G, A, F) - 1) D \le
\Delta_{\max} \overline{q}(A, F)$. -/
theorem le_mul_avgQueryCost_of_relational_adversary [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (A : DetQueryAlg V β t) (F : ι → (V → β)) (W : ι → ι → ℝ)
    {D Δmax : ℝ} (hnonneg : ∀ y z : ι, 0 ≤ W y z) (hsymm : ∀ y z : ι, W y z = W z y)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (hrow : ∀ y : ι, ∑ z : ι, W y z = D) (hΔnonneg : 0 ≤ Δmax)
    (hconflict : ∀ (y : ι) (v : V), conflictWeight F W y v ≤ Δmax) :
    (2 * A.avgSuccessProb G F - 1) * D ≤ Δmax * A.avgQueryCost F := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := le_mul_avgQueryCost_of_weighted_relational_adversary G A F W hnonneg hsymm hdisj
    (by simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl] :
      (Fintype.card ι : ℝ) * D ≤ ∑ y : ι, ∑ z : ι, W y z)
    (fun y ↦ (hrow y).le) hΔnonneg hconflict
  have hrew :
      (Fintype.card ι : ℝ) * D - 2 * (1 - A.avgSuccessProb G F) * (Fintype.card ι : ℝ) * D =
        (Fintype.card ι : ℝ) * ((2 * A.avgSuccessProb G F - 1) * D) := by ring
  rw [hrew, mul_assoc] at h
  exact le_of_mul_le_mul_left h hcard_pos

/-- Under a constant-row-sum relational adversary matrix $W$ with row sum $D \ge 0$ and conflict
bound $\Delta_{\max} > 0$, any deterministic $t$-round algorithm $A$ achieving average success
probability at least $c$ over $F$ has average query cost at least $(2c - 1) D / \Delta_{\max}$. -/
theorem le_avgQueryCost_of_relational_adversary [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (A : DetQueryAlg V β t) (F : ι → (V → β)) (W : ι → ι → ℝ)
    {D Δmax c : ℝ} (hnonneg : ∀ y z : ι, 0 ≤ W y z) (hsymm : ∀ y z : ι, W y z = W z y)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (hrow : ∀ y : ι, ∑ z : ι, W y z = D) (hD_nonneg : 0 ≤ D) (hΔpos : 0 < Δmax)
    (hconflict : ∀ (y : ι) (v : V), conflictWeight F W y v ≤ Δmax)
    (hsucc : c ≤ A.avgSuccessProb G F) :
    (2 * c - 1) * D / Δmax ≤ A.avgQueryCost F := by
  rw [div_le_iff₀ hΔpos, mul_comm _ Δmax]
  exact (mul_le_mul_of_nonneg_right (by linarith) hD_nonneg).trans
    (le_mul_avgQueryCost_of_relational_adversary G A F W hnonneg hsymm hdisj hrow hΔpos.le
      hconflict)

end QueryComplexity

end DeterministicRelationalAdversary

section RandomizedRelationalAdversary

namespace QueryComplexity

variable {V : Type u} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Under a weighted relational adversary matrix $W$ with total sum at least $S$, row sums at most
$D$, and conflict bound $\Delta_{\max} > 0$, the $t$-round randomized query complexity
$R^{(t)}_c(G)$ ($t \ge 1$, $c \le 1$) is at least
$(S - 2(1 - c) |\iota| D) / (|\iota| \Delta_{\max})$. -/
theorem le_randQueryComplexityWithProb_of_weighted_relational_adversary [Finite V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1)
    (F : ι → (V → ℝ)) (W : ι → ι → ℝ) {S D Δmax : ℝ}
    (hnonneg : ∀ y z : ι, 0 ≤ W y z) (hsymm : ∀ y z : ι, W y z = W z y)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (hsum : S ≤ ∑ y : ι, ∑ z : ι, W y z) (hrow_le : ∀ y : ι, ∑ z : ι, W y z ≤ D)
    (hΔpos : 0 < Δmax) (hconflict : ∀ (y : ι) (v : V), conflictWeight F W y v ≤ Δmax) :
    (S - 2 * (1 - c) * (Fintype.card ι : ℝ) * D) / ((Fintype.card ι : ℝ) * Δmax) ≤
      (randQueryComplexityWithProb G t c : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨y₀⟩ := ‹Nonempty ι›
  have hD_nonneg : 0 ≤ D := (Finset.sum_nonneg fun z _ ↦ hnonneg y₀ z).trans (hrow_le y₀)
  refine le_randComplexityWithProb_yao G ht hc F fun A hsucc ↦ ?_
  rw [div_le_iff₀ (mul_pos hcard_pos hΔpos), mul_comm (A.avgQueryCost F) _]
  have hmono : (1 - A.avgSuccessProb G F) * (Fintype.card ι : ℝ) * D ≤
      (1 - c) * (Fintype.card ι : ℝ) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hcard_pos.le) hD_nonneg
  linarith [le_mul_avgQueryCost_of_weighted_relational_adversary G A F W hnonneg hsymm hdisj
    hsum hrow_le hΔpos.le hconflict]

/-- Under a weighted relational adversary matrix $W$ with total sum at least $S$, row sums at most
$D$, and conflict bound $\Delta_{\max} > 0$, the fully adaptive randomized query complexity
$R^{\mathrm{adap}}_c(G)$ ($c \le 1$) is at least
$(S - 2(1 - c) |\iota| D) / (|\iota| \Delta_{\max})$. -/
theorem le_randAdaptiveWithProb_of_weighted_relational_adversary
    [Fintype V] [Nonempty V] (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1)
    (F : ι → (V → ℝ)) (W : ι → ι → ℝ) {S D Δmax : ℝ}
    (hnonneg : ∀ y z : ι, 0 ≤ W y z) (hsymm : ∀ y z : ι, W y z = W z y)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (hsum : S ≤ ∑ y : ι, ∑ z : ι, W y z) (hrow_le : ∀ y : ι, ∑ z : ι, W y z ≤ D)
    (hΔpos : 0 < Δmax) (hconflict : ∀ (y : ι) (v : V), conflictWeight F W y v ≤ Δmax) :
    (S - 2 * (1 - c) * (Fintype.card ι : ℝ) * D) / ((Fintype.card ι : ℝ) * Δmax) ≤
      (randAdaptiveQueryComplexityWithProb G c : ℝ) := by
  rw [randAdaptiveQueryComplexityWithProb_def]
  exact le_randQueryComplexityWithProb_of_weighted_relational_adversary G Fintype.card_pos hc F W
    hnonneg hsymm hdisj hsum hrow_le hΔpos hconflict

/-- Under a constant-row-sum relational adversary matrix $W$ with row sum $D \ge 0$ and conflict
bound $\Delta_{\max} > 0$, the $t$-round randomized query complexity $R^{(t)}_c(G)$ ($t \ge 1$,
$c \le 1$) is at least $(2c - 1) D / \Delta_{\max}$. -/
theorem le_randQueryComplexityWithProb_of_relational_adversary [Finite V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1)
    (F : ι → (V → ℝ)) (W : ι → ι → ℝ) {D Δmax : ℝ}
    (hnonneg : ∀ y z : ι, 0 ≤ W y z) (hsymm : ∀ y z : ι, W y z = W z y)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (hrow : ∀ y : ι, ∑ z : ι, W y z = D) (hD_nonneg : 0 ≤ D) (hΔpos : 0 < Δmax)
    (hconflict : ∀ (y : ι) (v : V), conflictWeight F W y v ≤ Δmax) :
    (2 * c - 1) * D / Δmax ≤ (randQueryComplexityWithProb G t c : ℝ) :=
  le_randComplexityWithProb_yao G ht hc F fun A hA ↦
    le_avgQueryCost_of_relational_adversary G A F W hnonneg hsymm hdisj hrow hD_nonneg hΔpos
      hconflict hA

/-- Under a constant-row-sum relational adversary matrix $W$ with row sum $D \ge 0$ and conflict
bound $\Delta_{\max} > 0$, the fully adaptive randomized query complexity $R^{\mathrm{adap}}_c(G)$
($c \le 1$) is at least $(2c - 1) D / \Delta_{\max}$. -/
theorem le_randAdaptiveQueryComplexityWithProb_of_relational_adversary [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 1)
    (F : ι → (V → ℝ)) (W : ι → ι → ℝ) {D Δmax : ℝ}
    (hnonneg : ∀ y z : ι, 0 ≤ W y z) (hsymm : ∀ y z : ι, W y z = W z y)
    (hdisj : ∀ y z : ι, ∀ v : V, IsLocalMin G (F y) v → IsLocalMin G (F z) v → W y z = 0)
    (hrow : ∀ y : ι, ∑ z : ι, W y z = D) (hD_nonneg : 0 ≤ D) (hΔpos : 0 < Δmax)
    (hconflict : ∀ (y : ι) (v : V), conflictWeight F W y v ≤ Δmax) :
    (2 * c - 1) * D / Δmax ≤ (randAdaptiveQueryComplexityWithProb G c : ℝ) := by
  rw [randAdaptiveQueryComplexityWithProb_def]
  exact le_randQueryComplexityWithProb_of_relational_adversary G Fintype.card_pos hc F W hnonneg
    hsymm hdisj hrow hD_nonneg hΔpos hconflict

end QueryComplexity

end RandomizedRelationalAdversary
