module

public import PaperLib.Combinatorics.SpectralGraph.FractionalCapacity
public import PaperLib.Combinatorics.SimpleGraph.MultiStar

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Degree Lower Bounds for Fractional Graph Capacity

This module establishes degree-based lower bounds on the $\gamma$-fractional zero-error capacities
`SimpleGraph.fracCapacityCeil` and `SimpleGraph.fracCapacity`:

1. **Closed-neighborhood counting and degree bounds in $G(r, k)$**: Exact closed-neighborhood sum
   $\sum_{u \in V^r} (\deg_{G(r, k)}(u) + 1) = |V|^r \sum_{j=0}^k \binom{r}{j} \bar{d}(G)^j$
   (`SimpleGraph.sum_card_closedNeighborFinset_fracStrongPow_eq`) and the pointwise maximum-degree
   bound `SimpleGraph.degree_fracStrongPow_add_one_le`.
2. **Chernoff Hamming-ball bound and greedy independent-set extraction**: The exponential upper
   bound $\sum_{j=0}^k \binom{r}{j} x^j \le (2^{H_2(\gamma)} x^\gamma)^r$ for $k \le \gamma r$ and
   $0 < \gamma < x / (x + 1)$ (`SimpleGraph.sum_choose_mul_pow_le_rpow_qaryEntropyBase`), and
   greedy extraction of an independent set $D \subseteq A$ of cardinality $|D| \ge |A| / B$
   whenever every vertex in $A$ has closed-neighborhood size at most $B$
   (`SimpleGraph.exists_isIndepSet_subset_card_mul_ge`).
3. **Average-degree and connected-graph lower bounds**: The general lower bound
   $|V| \cdot f(\gamma, \bar{d}(G)) \le \Theta_\gamma^{\mathrm{ceil}}(G) \le \Theta_\gamma(G)$ for
   graphs with positive average degree, its strengthening to
   $|V| \cdot \max\{f(\gamma, \bar{d}(G)), f(\gamma, \Delta(G)), f(\gamma, |V| - 1)\}$ for
   connected graphs on at least $3$ vertices, and the simplified entropy-power form for
   $0 < \gamma \le 1 / 2$.

All results are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.sum_card_closedNeighborFinset_fracStrongPow_eq`,
  `SimpleGraph.degree_fracStrongPow_add_one_le`,
  `SimpleGraph.sum_choose_mul_pow_le_rpow_qaryEntropyBase`,
  `SimpleGraph.exists_isIndepSet_subset_card_mul_ge`.
* `SimpleGraph.card_mul_fracLowerBoundFn_avgDegree_le_fracCapacityCeil`,
  `SimpleGraph.card_mul_fracLowerBoundFn_avgDegree_le_fracCapacity`,
  `SimpleGraph.one_le_avgDegree_of_connected`,
  `SimpleGraph.fracCapacityCeil_lower_bound_of_connected`,
  `SimpleGraph.fracCapacity_lower_bound_of_connected`,
  `SimpleGraph.fracCapacityCeil_lower_bound_of_le_half`,
  `SimpleGraph.fracCapacity_lower_bound_of_le_half`.
-/

public section

namespace SimpleGraph

open Filter Set
open scoped Topology SimpleGraph

/-! ### Lower Bounds via Closed-Neighborhood Sums, Chernoff Bound, and Greedy Method -/

section LowerBound

private lemma sum_powerset_filter_card_le {r k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin r) → M) :
    ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun s ↦ s.card ≤ k), f s =
      ∑ j ∈ Finset.range (k + 1), ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)),
        f s := by
  have hunion :
      (Finset.univ : Finset (Fin r)).powerset.filter (fun s ↦ s.card ≤ k) =
        (Finset.range (k + 1)).biUnion
          (fun j ↦ Finset.powersetCard j (Finset.univ : Finset (Fin r))) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun hs ↦ ⟨s.card, hs, rfl⟩, fun ⟨_, hj, hcard⟩ ↦ hcard ▸ hj⟩
  have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.powersetCard j (Finset.univ : Finset (Fin r))) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun s h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [hunion, Finset.sum_biUnion hdisj]

private lemma sum_powerset_filter_card_le_pow {r k : ℕ} {α : Type*} [CommSemiring α] (x : α) :
    ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun s ↦ s.card ≤ k), x ^ s.card =
      ∑ j ∈ Finset.range (k + 1), (r.choose j : α) * x ^ j := by
  rw [sum_powerset_filter_card_le (r := r) (k := k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hin : ∀ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)), x ^ s.card = x ^ j :=
    fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma degree_fracStrongPow_add_one_eq_sum_powerset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r k : ℕ) (u : Fin r → V) :
    (G.fracStrongPow r k).degree u + 1 =
      ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun s ↦ s.card ≤ k),
        ∏ i ∈ s, G.degree (u i) := by
  let N : Finset (Fin r → V) := insert u ((G.fracStrongPow r k).neighborFinset u)
  let Ssub : Finset (Finset (Fin r)) :=
    (Finset.univ : Finset (Fin r)).powerset.filter (fun s ↦ s.card ≤ k)
  let diff : (Fin r → V) → Finset (Fin r) := fun v ↦ Finset.univ.filter fun i ↦ u i ≠ v i
  have hN_card : N.card = (G.fracStrongPow r k).degree u + 1 := by
    rw [Finset.card_insert_of_notMem ((G.fracStrongPow r k).notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree]
  have hmaps : ∀ v ∈ N, diff v ∈ Ssub := fun v hv ↦ by
    simp only [Ssub, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    rcases Finset.mem_insert.mp hv with rfl | hv_nb
    · simp [diff]
    · simpa [diff, hammingDist] using
        (fracStrongPow_adj.mp (((G.fracStrongPow r k).mem_neighborFinset u v).mp hv_nb)).2
  have hpiece : ∀ s ∈ Ssub,
      (N.filter fun v ↦ diff v = s).card = ∏ i ∈ s, G.degree (u i) := fun s hs ↦ by
    have hs_le : s.card ≤ k := (Finset.mem_filter.mp hs).2
    let P : Finset (Fin r → V) :=
      Fintype.piFinset fun i : Fin r ↦ if i ∈ s then G.neighborFinset (u i) else {u i}
    have hfilter_eq : N.filter (fun v ↦ diff v = s) = P := by
      ext v
      simp only [Finset.mem_filter, N, Finset.mem_insert, mem_neighborFinset, fracStrongPow_adj,
        strongPow_adj, P, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hmem, hdiff⟩ i
        have hcoord : ∀ j : Fin r, u j = v j ∨ G.Adj (u j) (v j) := by
          rcases hmem with rfl | ⟨⟨_, hc⟩, _⟩ <;> [exact fun _ ↦ Or.inl rfl; exact hc]
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceIte, mem_neighborFinset]
          have hi_diff : i ∈ diff v := hdiff.symm ▸ hi
          exact (hcoord i).resolve_left (Finset.mem_filter.mp hi_diff).2
        · simp only [hi, ↓reduceIte, Finset.mem_singleton]
          by_contra hne
          have hi_diff : i ∈ diff v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
          rw [hdiff] at hi_diff; exact hi hi_diff
      · intro hvP
        have hdiff : diff v = s := by
          ext i; simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and]
          have hvi := hvP i
          by_cases hi : i ∈ s
          · simp only [hi, ↓reduceIte, mem_neighborFinset] at hvi
            exact ⟨fun _ ↦ hi, fun _ ↦ G.ne_of_adj hvi⟩
          · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hvi
            exact ⟨fun hne ↦ False.elim (hne hvi.symm), fun his ↦ False.elim (hi his)⟩
        refine ⟨?_, hdiff⟩
        by_cases hvu : v = u
        · exact Or.inl hvu
        · refine Or.inr ⟨⟨Ne.symm hvu, fun i ↦ ?_⟩, ?_⟩
          · have hvi := hvP i
            by_cases hi : i ∈ s
            · simp only [hi, ↓reduceIte, mem_neighborFinset] at hvi; exact Or.inr hvi
            · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hvi; exact Or.inl hvi.symm
          · change (diff v).card ≤ k; rw [hdiff]; exact hs_le
    rw [hfilter_eq, Fintype.card_piFinset]
    have hterm : ∀ i : Fin r,
        (if i ∈ s then G.neighborFinset (u i) else {u i}).card =
          if i ∈ s then G.degree (u i) else 1 := fun i ↦ by
      by_cases hi : i ∈ s <;> simp [hi, card_neighborFinset_eq_degree]
    simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]
  rw [← hN_card, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl hpiece

/-- Exact closed-neighborhood sum identity: the sum over `u : Fin r → V` of
`(G.fracStrongPow r k).degree u + 1` equals
`(Fintype.card V) ^ r * ∑ j ∈ Finset.range (k + 1), r.choose j * G.avgDegree ^ j`. -/
theorem sum_card_closedNeighborFinset_fracStrongPow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r k : ℕ) :
    ∑ u : Fin r → V, ((G.fracStrongPow r k).degree u + 1 : ℝ) =
      (Fintype.card V : ℝ) ^ r *
        ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * G.avgDegree ^ j := by
  let Ssub : Finset (Finset (Fin r)) :=
    (Finset.univ : Finset (Fin r)).powerset.filter (fun s ↦ s.card ≤ k)
  have hcast : ∀ u : Fin r → V, ((G.fracStrongPow r k).degree u + 1 : ℝ) =
      ∑ s ∈ Ssub, ∏ i : Fin r, (if i ∈ s then (G.degree (u i) : ℝ) else 1) := fun u ↦ by
    have hreal : ((G.fracStrongPow r k).degree u + 1 : ℝ) =
        ∑ s ∈ Ssub, ∏ i ∈ s, (G.degree (u i) : ℝ) := by
      exact_mod_cast degree_fracStrongPow_add_one_eq_sum_powerset G r k u
    rw [hreal]; exact Finset.sum_congr rfl fun s _ ↦ by simp [Finset.prod_ite_mem]
  simp_rw [hcast]
  rw [Finset.sum_comm]
  have hterm : ∀ s ∈ Ssub,
      (∑ u : Fin r → V, ∏ i : Fin r, (if i ∈ s then (G.degree (u i) : ℝ) else 1)) =
        (Fintype.card V : ℝ) ^ r * G.avgDegree ^ s.card := fun s _ ↦ by
    rw [← Fintype.prod_sum (fun (i : Fin r) (x : V) ↦
      if i ∈ s then (G.degree x : ℝ) else 1)]
    have hfac : ∀ i : Fin r, (∑ x : V, (if i ∈ s then (G.degree x : ℝ) else 1)) =
        (Fintype.card V : ℝ) * (if i ∈ s then G.avgDegree else 1) := fun i ↦ by
      by_cases hi : i ∈ s <;> simp [hi, G.card_mul_avgDegree]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_mem, Finset.univ_inter]
    simp [Finset.prod_const]
  dsimp only [Ssub]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_filter_card_le_pow]

/-- Pointwise maximum-degree bound on closed-neighborhood sizes: for any `u : Fin r → V`,
`(G.fracStrongPow r k).degree u + 1` is at most
`∑ j ∈ Finset.range (k + 1), r.choose j * G.maxDegree ^ j`. -/
theorem degree_fracStrongPow_add_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r k : ℕ) (u : Fin r → V) :
    ((G.fracStrongPow r k).degree u + 1 : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * (G.maxDegree : ℝ) ^ j := by
  let Ssub : Finset (Finset (Fin r)) :=
    (Finset.univ : Finset (Fin r)).powerset.filter (fun s ↦ s.card ≤ k)
  have hnat : (G.fracStrongPow r k).degree u + 1 ≤
      ∑ j ∈ Finset.range (k + 1), r.choose j * G.maxDegree ^ j := by
    rw [degree_fracStrongPow_add_one_eq_sum_powerset]
    calc ∑ s ∈ Ssub, ∏ i ∈ s, G.degree (u i)
      _ ≤ ∑ s ∈ Ssub, G.maxDegree ^ s.card := Finset.sum_le_sum fun s _ ↦ by
        calc ∏ i ∈ s, G.degree (u i)
          _ ≤ ∏ _i ∈ s, G.maxDegree := by gcongr with i _; exact G.degree_le_maxDegree (u i)
          _ = G.maxDegree ^ s.card := by simp
      _ = ∑ j ∈ Finset.range (k + 1), r.choose j * G.maxDegree ^ j := by
        simpa only [Nat.cast_id] using
          sum_powerset_filter_card_le_pow (r := r) (k := k) G.maxDegree
  exact_mod_cast hnat

/-- Chernoff Hamming-ball bound: for `0 < x`, `0 < γ < x / (x + 1)`, and `(k : ℝ) ≤ γ * r`,
`∑ j ∈ Finset.range (k + 1), r.choose j * x ^ j ≤ (2 ^ Real.qaryEntropyBase 2 γ * x ^ γ) ^ r`. -/
theorem sum_choose_mul_pow_le_rpow_qaryEntropyBase {x γ : ℝ} (hx : 0 < x) (hγ0 : 0 < γ)
    (hγ1 : γ < x / (x + 1)) {r k : ℕ} (hk : (k : ℝ) ≤ γ * r) :
    ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * x ^ j ≤
      (2 ^ Real.qaryEntropyBase 2 γ * x ^ γ) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (by simpa using hk : (k : ℝ) ≤ 0))
    subst hk0; simp
  have hx1_pos : 0 < x + 1 := by linarith
  have hγ_lt1 : γ < 1 := hγ1.trans ((div_lt_one hx1_pos).mpr (by linarith))
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  have hkr_lt : k < r := by
    exact_mod_cast hk.trans_lt (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hr0) hγ_lt1)
  let t : ℝ := γ / ((1 - γ) * x)
  have ht0 : 0 < t := div_pos hγ0 (mul_pos h1mγ hx)
  have ht1 : t < 1 := by
    rw [div_lt_one (mul_pos h1mγ hx)]; rw [lt_div_iff₀ hx1_pos] at hγ1; linarith
  have hsum_tilt :
      t ^ (γ * r) * ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * x ^ j ≤ (1 - γ)⁻¹ ^ r := by
    calc t ^ (γ * r) * ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * x ^ j
      _ = ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * x ^ j * t ^ (γ * r) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * x ^ j * t ^ j := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_natCast t j]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le
          ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hk)
      _ ≤ ∑ j ∈ Finset.range (r + 1), (x * t) ^ j * 1 ^ (r - j) * (r.choose j : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hkr_lt.le)) fun _ _ _ ↦ by positivity).trans_eq' ?_
        exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
      _ = (x * t + 1) ^ r := (add_pow (x * t) 1 r).symm
      _ = (1 - γ)⁻¹ ^ r := by congr 1; dsimp [t]; field_simp [h1mγ.ne', hx.ne']; ring
  have hbase : (1 - γ)⁻¹ / t ^ γ = 2 ^ Real.qaryEntropyBase 2 γ * x ^ γ := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_div (by positivity) (by positivity), Real.log_inv, Real.log_rpow ht0,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow zero_lt_two, Real.log_rpow hx,
      Real.qaryEntropyBase_eq_logb]
    dsimp [t]
    rw [Real.log_div hγ0.ne' (by positivity), Real.log_mul h1mγ.ne' hx.ne']
    simp only [Real.logb]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_div, mul_zero, zero_sub]
    field_simp [hlog2]; ring
  have ht_pow_r : t ^ (γ * r) = (t ^ γ) ^ r := by
    rw [← Real.rpow_natCast (t ^ γ) r, ← Real.rpow_mul ht0.le]
  calc ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * x ^ j
    _ ≤ (1 - γ)⁻¹ ^ r / t ^ (γ * r) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)).mpr (by linarith)
    _ = ((1 - γ)⁻¹ / t ^ γ) ^ r := by rw [ht_pow_r, div_pow]
    _ = (2 ^ Real.qaryEntropyBase 2 γ * x ^ γ) ^ r := by rw [hbase]

/-- Greedy independent-set extraction on any finite graph `H` and subset `A` whose vertices have
closed-neighborhood size at most `B`: there exists an independent set `D ⊆ A` with
`A.card ≤ D.card * B`. -/
theorem exists_isIndepSet_subset_card_mul_ge {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (A : Finset U) (B : ℕ) (hB : ∀ u ∈ A, H.degree u + 1 ≤ B) :
    ∃ D : Finset U, D ⊆ A ∧ H.IsIndepSet (D : Set U) ∧ A.card ≤ D.card * B := by
  classical
  let indSubs : Finset (Finset U) := A.powerset.filter fun S ↦ H.IsIndepSet (S : Set U)
  have hne : indSubs.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A, by simp⟩⟩
  obtain ⟨D, hD_mem, hD_max⟩ := Finset.exists_max_image indSubs Finset.card hne
  have hDA : D ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hD_mem).1
  have hD_ind : H.IsIndepSet (D : Set U) := (Finset.mem_filter.mp hD_mem).2
  have hcover : A ⊆ D.biUnion fun w ↦ insert w (H.neighborFinset w) := by
    intro v hv
    by_cases hvD : v ∈ D
    · exact Finset.mem_biUnion.mpr ⟨v, hvD, Finset.mem_insert_self v _⟩
    · by_contra hno
      simp only [Finset.mem_biUnion, Finset.mem_insert, mem_neighborFinset, not_exists, not_and,
        not_or] at hno
      have hins_ind : H.IsIndepSet ((insert v D : Finset U) : Set U) := by
        intro x hx y hy hxy hadj
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hxD <;> rcases hy with rfl | hyD
        · exact hxy rfl
        · exact (hno y hyD).2 hadj.symm
        · exact (hno x hxD).2 hadj
        · exact hD_ind hxD hyD hxy hadj
      have hins_mem : insert v D ∈ indSubs :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hDA), hins_ind⟩
      exact not_lt_of_ge (hD_max (insert v D) hins_mem)
        (by rw [Finset.card_insert_of_notMem hvD]; omega)
  refine ⟨D, hDA, hD_ind, ?_⟩
  calc A.card
    _ ≤ (D.biUnion fun w ↦ insert w (H.neighborFinset w)).card := Finset.card_le_card hcover
    _ ≤ ∑ w ∈ D, (insert w (H.neighborFinset w)).card := Finset.card_biUnion_le
    _ = ∑ w ∈ D, (H.degree w + 1) := Finset.sum_congr rfl fun w _ ↦ by
      rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w),
        H.card_neighborFinset_eq_degree]
    _ ≤ ∑ _w ∈ D, B := Finset.sum_le_sum fun w hw ↦ hB w (hDA hw)
    _ = D.card * B := by simp

private lemma card_div_le_fracCapacityCeil_of_eventually_sum_le {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M)
    (hsum : ∀ᶠ r : ℕ in Filter.atTop,
      let _ := Classical.decEq V
      ∑ u : Fin r → V, ((G.fracStrongPow r ⌈γ * r⌉₊).degree u + 1 : ℝ) ≤
        (Fintype.card V : ℝ) ^ r * M ^ r) :
    (Fintype.card V : ℝ) / M ≤ G.fracCapacityCeil γ := by
  classical
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let f : ℕ → ℝ := fun r ↦
    (n / M) * Real.exp (-(1 / Real.sqrt r)) *
      (1 - Real.exp (-(Real.sqrt r))) ^ (1 / (r : ℝ))
  have hf_le : ∀ᶠ r : ℕ in Filter.atTop, f r ≤ G.fracCapacityCeil γ := by
    have hlarge : ∀ᶠ r : ℕ in Filter.atTop, 1 ≤ r ∧ 1 ≤ γ * r := by
      refine Filter.eventually_atTop.mpr ⟨max 1 ⌈1 / γ⌉₊, fun r hr ↦ ?_⟩
      refine ⟨(le_max_left 1 ⌈1 / γ⌉₊).trans hr, ?_⟩
      have hceil : 1 / γ ≤ (r : ℝ) :=
        (Nat.le_ceil (1 / γ)).trans (by exact_mod_cast (le_max_right 1 ⌈1 / γ⌉₊).trans hr)
      calc 1 = γ * (1 / γ) := (mul_one_div_cancel hγ.ne').symm
        _ ≤ γ * r := mul_le_mul_of_nonneg_left hceil hγ.le
    filter_upwards [hsum, hlarge] with r hr_sum ⟨hr1, hγr⟩
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    let ε : ℝ := 1 / Real.sqrt r
    let T : ℝ := M ^ r * Real.exp (r * ε)
    have hT_pos : 0 < T := by positivity
    let H : SimpleGraph (Fin r → V) := G.fracStrongPow r ⌈γ * r⌉₊
    let A : Finset (Fin r → V) :=
      Finset.univ.filter fun u : Fin r → V ↦ (H.degree u + 1 : ℝ) ≤ T
    have hAc_le : (Aᶜ.card : ℝ) * T ≤ ∑ u ∈ Aᶜ, (H.degree u + 1 : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
      exact hu.le
    have hAc_bound : (Aᶜ.card : ℝ) ≤ n ^ r * Real.exp (-(r * ε)) := by
      have hAc_sum : ∑ u ∈ Aᶜ, (H.degree u + 1 : ℝ) ≤ n ^ r * M ^ r :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans hr_sum
      calc (Aᶜ.card : ℝ) ≤ (n ^ r * M ^ r) / T := (le_div_iff₀ hT_pos).mpr (hAc_le.trans hAc_sum)
        _ = n ^ r * Real.exp (-(r * ε)) := by
          dsimp [T]; rw [Real.exp_neg]; field_simp [(pow_pos hM r).ne']
    have hA_card : n ^ r * (1 - Real.exp (-(r * ε))) ≤ (A.card : ℝ) := by
      have hnat := Finset.card_add_card_compl A
      rw [Fintype.card_fun, Fintype.card_fin] at hnat
      have htot : (A.card : ℝ) + (Aᶜ.card : ℝ) = n ^ r := by dsimp [n]; exact_mod_cast hnat
      linarith
    have hB : ∀ u ∈ A, H.degree u + 1 ≤ ⌊T⌋₊ := fun u hu ↦ by
      rw [Nat.le_floor_iff hT_pos.le]; push_cast; exact (Finset.mem_filter.mp hu).2
    obtain ⟨D, _, hD_ind, hD_card⟩ := exists_isIndepSet_subset_card_mul_ge H A ⌊T⌋₊ hB
    have hD_mul_T : (A.card : ℝ) ≤ (H.indepNum : ℝ) * T :=
      (by exact_mod_cast hD_card : (A.card : ℝ) ≤ (D.card : ℝ) * (⌊T⌋₊ : ℝ)).trans
        (mul_le_mul (by exact_mod_cast hD_ind.card_le_indepNum) (Nat.floor_le hT_pos.le)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hrε : (r : ℝ) * ε = Real.sqrt r := by
      dsimp [ε]; rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hr_pos.le]
    have h1m_pos : 0 < 1 - Real.exp (-(Real.sqrt r)) := by
      rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]; exact hsqrt_pos
    have hind_ge : n ^ r * (1 - Real.exp (-(Real.sqrt r))) / T ≤ (H.indepNum : ℝ) := by
      rw [div_le_iff₀ hT_pos, ← hrε]; exact hA_card.trans hD_mul_T
    have hrpow_le : (n ^ r * (1 - Real.exp (-(Real.sqrt r))) / T) ^ (1 / (r : ℝ)) ≤
        (H.indepNum : ℝ) ^ (1 / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hind_ge (by positivity)
    have hf_eq : f r = (n ^ r * (1 - Real.exp (-(Real.sqrt r))) / T) ^ (1 / (r : ℝ)) := by
      have hinner : n ^ r * (1 - Real.exp (-(Real.sqrt r))) / T =
          (n / M * Real.exp (-ε)) ^ r * (1 - Real.exp (-(Real.sqrt r))) := by
        dsimp [T]
        rw [mul_pow, div_pow, ← Real.exp_nat_mul,
          show ((r : ℕ) : ℝ) * -ε = -((r : ℝ) * ε) by ring, Real.exp_neg]
        field_simp [(pow_pos hM r).ne', (Real.exp_pos _).ne']
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [hinner, Real.mul_rpow (by positivity) h1m_pos.le,
        ← Real.rpow_natCast (n / M * Real.exp (-ε)) r, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    exact hf_eq ▸ hrpow_le.trans (indepNum_rpow_le_fracCapacityCeil G hγr)
  have hf_tendsto : Tendsto f Filter.atTop (𝓝 (n / M)) := by
    have hsqrt_atTop : Tendsto (fun r : ℕ ↦ Real.sqrt r) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hexp1 : Tendsto (fun r : ℕ ↦ Real.exp (-(1 / Real.sqrt r))) Filter.atTop (𝓝 1) := by
      have h0 : Tendsto (fun r : ℕ ↦ -(1 / Real.sqrt r)) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hsqrt_atTop).neg
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
    have htail : Tendsto (fun r : ℕ ↦ (1 - Real.exp (-(Real.sqrt r))) ^ (1 / (r : ℝ)))
        Filter.atTop (𝓝 1) := by
      let c : ℝ := 1 - Real.exp (-1)
      have hc_pos : 0 < c := by
        dsimp [c]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
      have hc_tend : Tendsto (fun r : ℕ ↦ c ^ (1 / (r : ℝ))) Filter.atTop (𝓝 1) := by
        have h1r : Tendsto (fun r : ℕ ↦ 1 / (r : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using Filter.Tendsto.rpow tendsto_const_nhds h1r (Or.inl hc_pos.ne')
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc_tend tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with r hr1
        have hr_le : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr1)
        exact Real.rpow_le_rpow hc_pos.le
          (by dsimp [c]; linarith [Real.exp_le_exp.mpr (by linarith : -(Real.sqrt r) ≤ -1)])
          (by positivity)
      · filter_upwards [Filter.eventually_ge_atTop 1] with r hr1
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
        exact Real.rpow_le_one
          (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.sqrt_pos.mpr hr_pos))])
          (by linarith [Real.exp_pos (-(Real.sqrt r))]) (by positivity)
    simpa [f] using ((tendsto_const_nhds (x := n / M)).mul hexp1).mul htail
  exact le_of_tendsto hf_tendsto hf_le

/-- Average-degree lower bound for `SimpleGraph.fracCapacityCeil`: on any nonempty finite graph
`G` with `0 < G.avgDegree` and `0 < γ`,
`(Fintype.card V : ℝ) * fracLowerBoundFn γ G.avgDegree ≤ G.fracCapacityCeil γ`. -/
theorem card_mul_fracLowerBoundFn_avgDegree_le_fracCapacityCeil {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (havg : 0 < G.avgDegree) {γ : ℝ}
    (hγ0 : 0 < γ) :
    (Fintype.card V : ℝ) * fracLowerBoundFn γ G.avgDegree ≤ G.fracCapacityCeil γ := by
  classical
  rw [fracLowerBoundFn_def]
  by_cases hlt : γ < G.avgDegree / (G.avgDegree + 1)
  · simp only [hlt, ↓reduceIte]
    have hbd_nhds : ∀ᶠ δ in 𝓝[>] γ,
        (Fintype.card V : ℝ) * (2 ^ Real.qaryEntropyBase 2 δ * G.avgDegree ^ δ)⁻¹ ≤
          G.fracCapacityCeil γ := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with δ ⟨hγδ, hδ_top⟩
      let M : ℝ := 2 ^ Real.qaryEntropyBase 2 δ * G.avgDegree ^ δ
      have hsum : ∀ᶠ r : ℕ in Filter.atTop,
          ∑ u : Fin r → V, ((G.fracStrongPow r ⌈γ * r⌉₊).degree u + 1 : ℝ) ≤
            (Fintype.card V : ℝ) ^ r * M ^ r := by
        filter_upwards [Filter.eventually_ge_atTop (max 1 ⌈1 / (δ - γ)⌉₊)] with r hr
        have hceil_le : 1 / (δ - γ) ≤ (r : ℝ) :=
          (Nat.le_ceil (1 / (δ - γ))).trans (by exact_mod_cast (le_max_right 1 _).trans hr)
        have hδmγ : 0 < δ - γ := sub_pos.mpr hγδ
        have h1_le : 1 ≤ (δ - γ) * r := by
          calc 1 = (δ - γ) * (1 / (δ - γ)) := (mul_one_div_cancel hδmγ.ne').symm
            _ ≤ (δ - γ) * r := mul_le_mul_of_nonneg_left hceil_le hδmγ.le
        have hceil_lt : (⌈γ * r⌉₊ : ℝ) ≤ δ * r := by
          linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ γ * r)]
        rw [sum_card_closedNeighborFinset_fracStrongPow_eq G r ⌈γ * r⌉₊]
        exact mul_le_mul_of_nonneg_left
          (sum_choose_mul_pow_le_rpow_qaryEntropyBase havg (hγ0.trans hγδ) hδ_top hceil_lt)
          (by positivity)
      simpa [M, div_eq_mul_inv] using
        card_div_le_fracCapacityCeil_of_eventually_sum_le G hγ0 (by positivity) hsum
    have hcont : Continuous (fun δ : ℝ ↦
        (Fintype.card V : ℝ) * (2 ^ Real.qaryEntropyBase 2 δ * G.avgDegree ^ δ)⁻¹) :=
      continuous_const.mul (Continuous.inv₀
        ((Continuous.rpow continuous_const (Real.qaryEntropyBase_continuous 2)
            (fun _ ↦ Or.inl two_ne_zero)).mul
          (Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl havg.ne')))
        fun _ ↦ by positivity)
    exact le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hbd_nhds
  · simp only [hlt, ↓reduceIte]
    have hsum : ∀ᶠ r : ℕ in Filter.atTop,
        ∑ u : Fin r → V, ((G.fracStrongPow r ⌈γ * r⌉₊).degree u + 1 : ℝ) ≤
          (Fintype.card V : ℝ) ^ r * (G.avgDegree + 1) ^ r := by
      filter_upwards with r
      rw [sum_card_closedNeighborFinset_fracStrongPow_eq G r ⌈γ * r⌉₊]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hbin : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * G.avgDegree ^ j =
          (G.avgDegree + 1) ^ r := by
        rw [add_pow G.avgDegree (1 : ℝ) r]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
      rcases le_or_gt ⌈γ * r⌉₊ r with hkr | hrk
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hkr))
          fun _ _ _ ↦ by positivity).trans_eq hbin
      · refine le_of_eq (Eq.trans ?_ hbin)
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrk.le)) fun j _ hj ↦ ?_
        rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
        simp [Nat.choose_eq_zero_of_lt hj]
    simpa [div_eq_mul_inv] using
      card_div_le_fracCapacityCeil_of_eventually_sum_le G hγ0 (by linarith) hsum

/-- Average-degree lower bound for `SimpleGraph.fracCapacity`: on any nonempty finite graph `G`
with `0 < G.avgDegree` and `0 < γ`,
`(Fintype.card V : ℝ) * fracLowerBoundFn γ G.avgDegree ≤ G.fracCapacity γ`. -/
theorem card_mul_fracLowerBoundFn_avgDegree_le_fracCapacity {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (havg : 0 < G.avgDegree) {γ : ℝ} (hγ0 : 0 < γ) :
    (Fintype.card V : ℝ) * fracLowerBoundFn γ G.avgDegree ≤ G.fracCapacity γ :=
  (card_mul_fracLowerBoundFn_avgDegree_le_fracCapacityCeil G havg hγ0).trans
    (fracCapacityCeil_le_fracCapacity G γ)

/-- Any connected finite simple graph `G` on at least `2` vertices satisfies `1 ≤ G.avgDegree`. -/
theorem one_le_avgDegree_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ G.avgDegree := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hG v w
    induction p with
    | nil => exact absurd rfl hvw
    | cons hadj _ =>
      exact (Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩).trans_eq
        (G.card_neighborFinset_eq_degree _)
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  rw [← mul_le_mul_iff_of_pos_left hcard_pos, mul_one, G.card_mul_avgDegree]
  calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v : V, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hdeg_pos v

private lemma avgDegree_pos_and_le_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    0 < G.avgDegree ∧ G.avgDegree ≤ G.maxDegree ∧
      (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have h1_le_avg : 1 ≤ G.avgDegree := one_le_avgDegree_of_connected G hG (by omega)
  have havg_le_max : G.avgDegree ≤ G.maxDegree := by
    rw [← mul_le_mul_iff_of_pos_left hcard_pos, G.card_mul_avgDegree]
    calc ∑ v : V, (G.degree v : ℝ)
      _ ≤ ∑ _v : V, (G.maxDegree : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree v)
      _ = (Fintype.card V : ℝ) * G.maxDegree := by simp
  have hmax_le : G.maxDegree ≤ Fintype.card V - 1 :=
    G.maxDegree_le_of_forall_degree_le _ fun v ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hmax_cast : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have h1 : (G.maxDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hmax_le
    rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at h1
  exact ⟨zero_lt_one.trans_le h1_le_avg, havg_le_max, hmax_cast⟩

/-- Connected-graph degree lower bound for `SimpleGraph.fracCapacityCeil`: for any connected
finite graph on `3 ≤ Fintype.card V` vertices and `0 < γ`,
`|V| * max(f(γ, d_av), f(γ, Δ), f(γ, |V| - 1)) ≤ G.fracCapacityCeil γ`. -/
theorem fracCapacityCeil_lower_bound_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {γ : ℝ} (hγ0 : 0 < γ) :
    (Fintype.card V : ℝ) *
        max (fracLowerBoundFn γ G.avgDegree)
          (max (fracLowerBoundFn γ G.maxDegree)
            (fracLowerBoundFn γ ((Fintype.card V : ℝ) - 1))) ≤
      G.fracCapacityCeil γ := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨havg_pos, havg_max, hmax_card⟩ := avgDegree_pos_and_le_of_connected G hG hn
  have hanti := fracLowerBoundFn_antitoneOn hγ0.le
  have h1 : fracLowerBoundFn γ G.maxDegree ≤ fracLowerBoundFn γ G.avgDegree :=
    hanti havg_pos (havg_pos.trans_le havg_max) havg_max
  have h2 : fracLowerBoundFn γ ((Fintype.card V : ℝ) - 1) ≤ fracLowerBoundFn γ G.avgDegree :=
    hanti havg_pos (havg_pos.trans_le (havg_max.trans hmax_card)) (havg_max.trans hmax_card)
  rw [max_eq_left (max_le h1 h2)]
  exact card_mul_fracLowerBoundFn_avgDegree_le_fracCapacityCeil G havg_pos hγ0

/-- Connected-graph degree lower bound for `SimpleGraph.fracCapacity`: for any connected finite
graph on `3 ≤ Fintype.card V` vertices and `0 < γ`,
`|V| * max(f(γ, d_av), f(γ, Δ), f(γ, |V| - 1)) ≤ G.fracCapacity γ`. -/
theorem fracCapacity_lower_bound_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {γ : ℝ} (hγ0 : 0 < γ) :
    (Fintype.card V : ℝ) *
        max (fracLowerBoundFn γ G.avgDegree)
          (max (fracLowerBoundFn γ G.maxDegree)
            (fracLowerBoundFn γ ((Fintype.card V : ℝ) - 1))) ≤
      G.fracCapacity γ :=
  (fracCapacityCeil_lower_bound_of_connected G hG hn hγ0).trans
    (fracCapacityCeil_le_fracCapacity G γ)

/-- Entropy-power lower bound for `SimpleGraph.fracCapacityCeil` when `0 < γ ≤ 1 / 2`: for any
connected finite simple graph `G` on `3 ≤ Fintype.card V` vertices,
`(Fintype.card V : ℝ) / (2 ^ Real.qaryEntropyBase 2 γ * G.avgDegree ^ γ) ≤
G.fracCapacityCeil γ`. -/
theorem fracCapacityCeil_lower_bound_of_le_half {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    (Fintype.card V : ℝ) / (2 ^ Real.qaryEntropyBase 2 γ * G.avgDegree ^ γ) ≤
      G.fracCapacityCeil γ := by
  have hne : Nonempty V := hG.nonempty
  have h1_avg : 1 ≤ G.avgDegree := one_le_avgDegree_of_connected G hG (by omega)
  have hle := card_mul_fracLowerBoundFn_avgDegree_le_fracCapacityCeil G
    (zero_lt_one.trans_le h1_avg) hγ0
  rwa [fracLowerBoundFn_eq_of_le_half hγ0 hγ1 h1_avg, ← div_eq_mul_inv] at hle

/-- Entropy-power lower bound for `SimpleGraph.fracCapacity` when `0 < γ ≤ 1 / 2`: for any
connected finite simple graph `G` on `3 ≤ Fintype.card V` vertices,
`(Fintype.card V : ℝ) / (2 ^ Real.qaryEntropyBase 2 γ * G.avgDegree ^ γ) ≤ G.fracCapacity γ`. -/
theorem fracCapacity_lower_bound_of_le_half {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    (Fintype.card V : ℝ) / (2 ^ Real.qaryEntropyBase 2 γ * G.avgDegree ^ γ) ≤
      G.fracCapacity γ :=
  (fracCapacityCeil_lower_bound_of_le_half G hG hn hγ0 hγ1).trans
    (fracCapacityCeil_le_fracCapacity G γ)

end LowerBound

end SimpleGraph
