module

public import PaperLib.Combinatorics.Ramsey.ErdosRogers

import PaperLib.Probability.Distributions.BinomialSampling
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Turán's Independence Bound and Sudakov's `t = s + 2` Erdős–Rogers Bound

This module establishes Turán's complementary independence bound and Sudakov's (2005) polynomial
lower bound on the Erdős–Rogers function for $t = s + 2$:

1. **Turán's independence bound**: every finite simple graph $H$ satisfies
   $|V|^2 \le (2 e(H) + |V|)\,\alpha(H)$
   (`SimpleGraph.sq_card_le_two_mul_edges_add_card_mul_indepNum`).
2. **Sudakov (2005) bound** (`t = r + 2`): for $r \ge 3$ and $n \ge 1$, combining Turán's
   independence bound on common neighborhoods $N_G(x) \cap N_G(y)$, $k = 2$ double counting, and
   Bernoulli vertex alteration yields $(1 / 2) n^{1 / 2 - 1 / (6 (r - 1))} \le f_{r, r + 2}(n)$
   (`SimpleGraph.sudakov_le_maxCliqueFreeSubgraphCard`, `SimpleGraph.le_erdosRogers_add_two`).

## Main declarations

- `SimpleGraph.sq_card_le_two_mul_edges_add_card_mul_indepNum`:
  Turán's complementary independence bound $|V|^2 \le (2 e(H) + |V|)\,\alpha(H)$.
- `SimpleGraph.sudakov_le_maxCliqueFreeSubgraphCard`, `SimpleGraph.le_erdosRogers_add_two`:
  Sudakov's lower bound for $K_{r+2}$-free graphs and $f_{r, r+2}(n)$.
- `SimpleGraph.sudakov_witness_one_and_sixtyfour`:
  non-vacuity and numerical witness at $r = 3$, $n \in \{1, 64\}$.
-/

public section

open Finset Fintype MeasureTheory ProbabilityTheory

namespace SimpleGraph

section SudakovAddTwo

/-- **Turán's independence bound**: every finite simple graph `H` on `V` satisfies
`|V| ^ 2 ≤ (2 * #H.edgeFinset + |V|) * H.indepNum`. -/
theorem sq_card_le_two_mul_edges_add_card_mul_indepNum {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fintype.card V ^ 2 ≤ (2 * #H.edgeFinset + Fintype.card V) * H.indepNum := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    have hsing : H.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    have hα_pos : 1 ≤ H.indepNum := by simpa using hsing.card_le_indepNum
    let Hc : SimpleGraph V := Hᶜ
    have hHc_cf : Hc.CliqueFree (H.indepNum + 1) := by
      intro C hC
      rw [isNClique_iff] at hC
      have hC_ind : H.IsIndepSet (C : Set V) := fun a ha b hb hab hadj ↦
        (hC.1 ha hb hab).2 hadj
      have hle := hC_ind.card_le_indepNum
      omega
    have hturan := mul_turanNumber_le (n := Fintype.card V) (r := H.indepNum)
    have hHc_le := hHc_cf.card_edgeFinset_le
    have hHc_mul : 2 * H.indepNum * #Hc.edgeFinset ≤ (H.indepNum - 1) * Fintype.card V ^ 2 :=
      (Nat.mul_le_mul_left _ hHc_le).trans hturan
    have hdeg_sum : ∀ v : V, H.degree v + Hc.degree v = Fintype.card V - 1 := fun v ↦ by
      rw [← H.card_neighborFinset_eq_degree, ← Hc.card_neighborFinset_eq_degree]
      have hdisj : Disjoint (H.neighborFinset v) (Hc.neighborFinset v) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [mem_neighborFinset] at hw1 hw2
        exact hw2.2 hw1
      have hunion : H.neighborFinset v ∪ Hc.neighborFinset v = Finset.univ.erase v := by
        ext w
        simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
          and_true, compl_adj, Hc]
        constructor
        · rintro (h | ⟨hne, _⟩)
          · exact h.ne'
          · exact hne.symm
        · intro hne
          by_cases hadj : H.Adj v w
          · exact Or.inl hadj
          · exact Or.inr ⟨hne.symm, hadj⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hedge_sum : 2 * #H.edgeFinset + 2 * #Hc.edgeFinset =
        Fintype.card V * (Fintype.card V - 1) := by
      rw [← H.sum_degrees_eq_twice_card_edges, ← Hc.sum_degrees_eq_twice_card_edges,
        ← Finset.sum_add_distrib]
      simp_rw [hdeg_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    zify [hpos, hα_pos] at hedge_sum hHc_mul ⊢
    nlinarith

private lemma maxCliqueFreeSubgraphCard_induce_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Finset V) (r : ℕ) :
    (G.induce (S : Set V)).maxCliqueFreeSubgraphCard r ≤ G.maxCliqueFreeSubgraphCard r := by
  classical
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  · obtain ⟨T, hT, hT_card⟩ :=
      (G.induce (S : Set V)).exists_cliqueFreeOn_card_eq_maxCliqueFreeSubgraphCard hr
    have hT' : G.CliqueFreeOn ((T.map (Function.Embedding.subtype _) : Finset V) : Set V) r :=
      fun C hC hCr ↦ by
        let C' : Finset (S : Set V) := C.subtype (· ∈ S)
        have hC'_sub : (C' : Set (S : Set V)) ⊆ T := fun x hx ↦ by
          have hxC : x.1 ∈ C := Finset.mem_subtype.mp hx
          have hxT := hC hxC
          simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
            Finset.mem_coe] at hxT
          obtain ⟨y, hyT, hyx⟩ := hxT
          exact Subtype.ext hyx ▸ hyT
        have hC'_map : C'.map (Function.Embedding.subtype _) = C := by
          ext y
          simp only [C', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
          refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
          have hyT := hC hy
          simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
            Finset.mem_coe] at hyT
          obtain ⟨x, -, rfl⟩ := hyT
          exact ⟨x, hy, rfl⟩
        have hC'_cl : (G.induce (S : Set V)).IsNClique r C' := by
          rw [isNClique_induce_iff, hC'_map]
          exact hCr
        exact hT hC'_sub hC'_cl
    have hle := le_maxCliqueFreeSubgraphCard hT'
    simpa [hT_card] using hle

private lemma sum_card_inter_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x : V, ∑ y : V, #(G.neighborFinset x ∩ G.neighborFinset y) =
      ∑ z : V, G.degree z ^ 2 := by
  have hstep : ∀ x y : V, #(G.neighborFinset x ∩ G.neighborFinset y) =
      ∑ z : V, if G.Adj x z ∧ G.Adj y z then 1 else 0 := fun x y ↦ by
    rw [← Finset.card_filter]
    congr 1; ext z; simp [mem_neighborFinset]
  simp_rw [hstep]
  calc ∑ x : V, ∑ y : V, ∑ z : V, (if G.Adj x z ∧ G.Adj y z then 1 else 0)
      = ∑ x : V, ∑ z : V, ∑ y : V, (if G.Adj x z ∧ G.Adj y z then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ z : V, ∑ x : V, ∑ y : V, (if G.Adj x z ∧ G.Adj y z then 1 else 0) := Finset.sum_comm
    _ = ∑ z : V, G.degree z ^ 2 := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hzx : ∀ x y : V, (if G.Adj x z ∧ G.Adj y z then 1 else 0) =
            (if G.Adj z x then 1 else 0) * (if G.Adj z y then 1 else 0) := fun x y ↦ by
          by_cases hx : G.Adj z x <;> by_cases hy : G.Adj z y <;>
            simp [hx, hy, adj_comm]
        simp_rw [hzx, ← Finset.mul_sum, ← Finset.sum_mul]
        have hd : ∑ x : V, (if G.Adj z x then 1 else 0) = G.degree z := by
          rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
          congr 1; ext x; simp [mem_neighborFinset]
        rw [hd, sq]

private lemma two_mul_edgeFinset_induce_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    2 * #(G.induce (A : Set V)).edgeFinset =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∈ A ∧ v ∈ A then 1 else 0 := by
  rw [← (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ u : A, (G.induce (A : Set V)).degree u =
      ∑ v : A, if G.Adj (u : V) (v : V) then 1 else 0 := fun u ↦ by
    rw [← (G.induce (A : Set V)).card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext v; simp [mem_neighborFinset]
  simp_rw [hdeg]
  have hinner : ∀ u : A, (∑ v : A, if G.Adj (u : V) (v : V) then 1 else 0) =
      ∑ v ∈ A, if G.Adj (u : V) v then 1 else 0 := fun u ↦
    Finset.sum_bij (fun v _ ↦ (v : V)) (fun v _ ↦ v.2)
      (fun v₁ _ v₂ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  simp_rw [hinner]
  trans ∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then 1 else 0
  · exact Finset.sum_bij (fun x _ ↦ (x : V)) (fun x _ ↦ x.2)
      (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have h1 : ∀ u ∈ A, (∑ v ∈ A, if G.Adj u v then 1 else 0) =
      ∑ v : V, if G.Adj u v ∧ u ∈ A ∧ v ∈ A then 1 else 0 := fun u hu ↦ by
    rw [← Finset.univ_inter A, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ A <;> simp [hu, hv]
  rw [Finset.sum_congr rfl h1, ← Finset.univ_inter A, ← Finset.filter_mem_eq_inter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ A
  · simp [hu]
  · simp [hu]

private lemma sum_two_mul_edgeFinset_inter_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.CliqueFree (r + 2)) :
    ∑ x : V, ∑ y : V,
        2 * #(G.induce ((G.neighborFinset x ∩ G.neighborFinset y : Finset V) : Set V)).edgeFinset ≤
      2 * #G.edgeFinset * G.maxCliqueFreeSubgraphCard r ^ 2 := by
  simp_rw [two_mul_edgeFinset_induce_eq_sum]
  have hswap : (∑ x : V, ∑ y : V, ∑ u : V, ∑ v : V,
        if G.Adj u v ∧ u ∈ G.neighborFinset x ∩ G.neighborFinset y ∧
            v ∈ G.neighborFinset x ∩ G.neighborFinset y then 1 else 0) =
      ∑ u : V, ∑ v : V, ∑ x : V, ∑ y : V,
        if G.Adj u v ∧ x ∈ G.neighborFinset u ∩ G.neighborFinset v ∧
            y ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0 := by
    have hpt : ∀ x y u v : V,
        (if G.Adj u v ∧ u ∈ G.neighborFinset x ∩ G.neighborFinset y ∧
            v ∈ G.neighborFinset x ∩ G.neighborFinset y then (1 : ℕ) else 0) =
          if G.Adj u v ∧ x ∈ G.neighborFinset u ∩ G.neighborFinset v ∧
              y ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0 := fun x y u v ↦ by
      congr 1; apply propext
      simp only [Finset.mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ ↦ ⟨h1, ⟨h2.symm, h4.symm⟩, ⟨h3.symm, h5.symm⟩⟩,
        fun ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ ↦ ⟨h1, ⟨h2.symm, h4.symm⟩, ⟨h3.symm, h5.symm⟩⟩⟩
    have hpt_sum : (∑ x : V, ∑ y : V, ∑ u : V, ∑ v : V,
          if G.Adj u v ∧ u ∈ G.neighborFinset x ∩ G.neighborFinset y ∧
              v ∈ G.neighborFinset x ∩ G.neighborFinset y then 1 else 0) =
        ∑ x : V, ∑ y : V, ∑ u : V, ∑ v : V,
          if G.Adj u v ∧ x ∈ G.neighborFinset u ∩ G.neighborFinset v ∧
              y ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0 :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hpt x y u v
    rw [hpt_sum]
    calc ∑ x : V, ∑ y : V, ∑ u : V, ∑ v : V, _
        = ∑ x : V, ∑ u : V, ∑ y : V, ∑ v : V, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ x : V, ∑ y : V, ∑ v : V, _ := Finset.sum_comm
      _ = ∑ u : V, ∑ x : V, ∑ v : V, ∑ y : V, _ :=
          Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, ∑ x : V, ∑ y : V, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hterm : ∀ u v : V,
      (∑ x : V, ∑ y : V,
        if G.Adj u v ∧ x ∈ G.neighborFinset u ∩ G.neighborFinset v ∧
            y ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0) ≤
        if G.Adj u v then G.maxCliqueFreeSubgraphCard r ^ 2 else 0 := fun u v ↦ by
    by_cases hadj : G.Adj u v
    · simp only [hadj, true_and, ↓reduceIte]
      let Nuv : Finset V := G.neighborFinset u ∩ G.neighborFinset v
      have hcf : G.CliqueFreeOn (Nuv : Set V) r := by
        have h1 := cliqueFreeOn_neighborFinset hG u
        have h2 := CliqueFreeOn.of_succ G h1 ((G.mem_neighborFinset u v).mpr hadj)
        have heq : ((G.neighborFinset u : Set V) ∩ G.neighborSet v) = (Nuv : Set V) := by
          ext z; simp [Nuv, Set.mem_inter_iff]
        rwa [← heq]
      have hM := le_maxCliqueFreeSubgraphCard hcf
      have heq_prod : (∑ x : V, ∑ y : V, if x ∈ Nuv ∧ y ∈ Nuv then 1 else 0) = #Nuv ^ 2 := by
        have hrow : ∀ x : V, (∑ y : V, if x ∈ Nuv ∧ y ∈ Nuv then 1 else 0) =
            if x ∈ Nuv then #Nuv else 0 := fun x ↦ by
          by_cases hx : x ∈ Nuv
          · simp only [hx, true_and, ↓reduceIte]
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · simp [hx]
        simp_rw [hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, sq]
      change (∑ x : V, ∑ y : V, if x ∈ Nuv ∧ y ∈ Nuv then 1 else 0) ≤ _
      rw [heq_prod]
      exact Nat.pow_le_pow_left hM 2
    · simp [hadj]
  refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm u v).trans ?_
  have hedges : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext v; simp [mem_neighborFinset]
  have hrhs : (∑ u : V, ∑ v : V, if G.Adj u v then G.maxCliqueFreeSubgraphCard r ^ 2 else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) * G.maxCliqueFreeSubgraphCard r ^ 2 := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : G.Adj u v <;> simp [h]
  rw [hrhs, hedges]

private lemma card_edgeFinset_le_sudakov_aux (n M E : ℕ) (S : ℝ)
    (hM_ge2 : 2 ≤ M)
    (hcs1 : (2 * (E : ℝ)) ^ 2 ≤ (n : ℝ) * S)
    (hcs2 : S ^ 2 ≤ (n : ℝ) ^ 2 * ((2 * (E : ℝ) * (M : ℝ) ^ 2 +
      2 * (E : ℝ) * (M : ℝ) * ((M : ℝ) + 1)) * (M : ℝ))) :
    (E : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ) := by
  rcases Nat.eq_zero_or_pos E with rfl | hEpos
  · simp only [CharP.cast_eq_zero]; positivity
  · have hEr : (0 : ℝ) < E := by exact_mod_cast hEpos
    have hM2_r : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
    have hSn : 0 ≤ S := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hcs1; linarith
      · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith [sq_nonneg (2 * (E : ℝ))]
    have hpow4 : 16 * (E : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 * ((2 * (E : ℝ) * (M : ℝ) ^ 2 +
        2 * (E : ℝ) * (M : ℝ) * ((M : ℝ) + 1)) * (M : ℝ)) := by
      have h1 : ((2 * (E : ℝ)) ^ 2) ^ 2 ≤ ((n : ℝ) * S) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcs1 2
      have h2 : (n : ℝ) ^ 2 * S ^ 2 ≤ (n : ℝ) ^ 4 * ((2 * (E : ℝ) * (M : ℝ) ^ 2 +
          2 * (E : ℝ) * (M : ℝ) * ((M : ℝ) + 1)) * (M : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (n : ℝ))
        linarith [show (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((2 * (E : ℝ) * (M : ℝ) ^ 2 +
          2 * (E : ℝ) * (M : ℝ) * ((M : ℝ) + 1)) * (M : ℝ))) =
          (n : ℝ) ^ 4 * ((2 * (E : ℝ) * (M : ℝ) ^ 2 +
          2 * (E : ℝ) * (M : ℝ) * ((M : ℝ) + 1)) * (M : ℝ)) by ring]
      linarith [show (2 * (E : ℝ)) ^ 4 = ((2 * (E : ℝ)) ^ 2) ^ 2 by ring,
        show ((n : ℝ) * S) ^ 2 = (n : ℝ) ^ 2 * S ^ 2 by ring]
    have hpoly : (2 * (E : ℝ) * (M : ℝ) ^ 2 +
        2 * (E : ℝ) * (M : ℝ) * ((M : ℝ) + 1)) * (M : ℝ) ≤ 16 * (E : ℝ) * (M : ℝ) ^ 3 := by
      have hm23 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith
      nlinarith [mul_nonneg hEr.le (sub_nonneg.mpr hm23), mul_nonneg hEr.le (sq_nonneg (M : ℝ))]
    have hquad : 16 * (E : ℝ) ^ 4 ≤ 16 * (E : ℝ) * (n : ℝ) ^ 4 * (M : ℝ) ^ 3 :=
      hpow4.trans (by
        have := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ (n : ℝ) ^ 4)
        linarith)
    have hcube : (E : ℝ) ^ 3 ≤ ((n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ)) ^ 3 := by
      have h1 : (E : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 * (M : ℝ) ^ 3 := by nlinarith
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have heq : ((n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ)) ^ 3 = (n : ℝ) ^ 4 * (M : ℝ) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hn_nn]
        norm_num
      rwa [heq]
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hcube

private lemma card_edgeFinset_le_sudakov {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hnr : r ≤ Fintype.card V)
    (hG : G.CliqueFree (r + 2)) :
    (#G.edgeFinset : ℝ) ≤
      (Fintype.card V : ℝ) ^ ((4 : ℝ) / 3) * (G.maxCliqueFreeSubgraphCard r : ℝ) := by
  classical
  have hM_ge2 : 2 ≤ G.maxCliqueFreeSubgraphCard r := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (show r - 1 ≤ Fintype.card V by omega)
    have hcf : G.CliqueFreeOn (S : Set V) r := cliqueFreeOn_of_card_lt G (by rw [hS]; omega)
    exact (by omega : 2 ≤ r - 1).trans (hS ▸ le_maxCliqueFreeSubgraphCard hcf)
  let A : V × V → Finset V := fun p ↦ G.neighborFinset p.1 ∩ G.neighborFinset p.2
  have hpair : ∀ p : V × V, #(A p) ^ 2 ≤
      (2 * #(G.induce (A p : Set V)).edgeFinset + #(A p)) * G.maxCliqueFreeSubgraphCard r :=
    fun p ↦ by
      have htur := sq_card_le_two_mul_edges_add_card_mul_indepNum (G.induce (A p : Set V))
      have hind : (G.induce (A p : Set V)).indepNum ≤ G.maxCliqueFreeSubgraphCard r :=
        ((G.induce (A p : Set V)).indepNum_le_maxCliqueFreeSubgraphCard (by omega)).trans
          (maxCliqueFreeSubgraphCard_induce_le G (A p) r)
      have hcard_coe : Fintype.card (A p : Set V) = #(A p) := Fintype.card_coe (A p)
      rw [hcard_coe] at htur
      exact htur.trans (Nat.mul_le_mul_left _ hind)
  have hsum_pair : ∑ p : V × V, #(A p) ^ 2 ≤
      (2 * #G.edgeFinset * G.maxCliqueFreeSubgraphCard r ^ 2 +
        2 * #G.edgeFinset * G.maxCliqueFreeSubgraphCard r * (G.maxCliqueFreeSubgraphCard r + 1)) *
        G.maxCliqueFreeSubgraphCard r := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (V × V))) fun p _ ↦ hpair p
    rw [← Finset.sum_mul, Finset.sum_add_distrib] at h1
    have hsum_e : ∑ p : V × V, 2 * #(G.induce (A p : Set V)).edgeFinset ≤
        2 * #G.edgeFinset * G.maxCliqueFreeSubgraphCard r ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact sum_two_mul_edgeFinset_inter_neighborFinset hG
    have hdeg_le : ∀ z : V, G.degree z ≤
        G.maxCliqueFreeSubgraphCard r * (G.maxCliqueFreeSubgraphCard r + 1) := fun z ↦ by
      have hN_cf : (G.induce (G.neighborFinset z : Set V)).CliqueFree (r + 1) :=
        (G.cliqueFree_induce_iff _ _).mpr (cliqueFreeOn_neighborFinset hG z)
      have hbh := card_le_maxCliqueFreeSubgraphCard_mul_succ (by omega : 2 ≤ r) hN_cf
      have hM_le := maxCliqueFreeSubgraphCard_induce_le G (G.neighborFinset z) r
      have hcard_z : Fintype.card (G.neighborFinset z : Set V) = #(G.neighborFinset z) :=
        Fintype.card_coe _
      rw [hcard_z, G.card_neighborFinset_eq_degree] at hbh
      exact hbh.trans (Nat.mul_le_mul hM_le (Nat.add_le_add_right hM_le 1))
    have hsum_A : ∑ p : V × V, #(A p) ≤
        2 * #G.edgeFinset * G.maxCliqueFreeSubgraphCard r *
          (G.maxCliqueFreeSubgraphCard r + 1) := by
      rw [Fintype.sum_prod_type, sum_card_inter_neighborFinset]
      have hle : ∑ z : V, G.degree z ^ 2 ≤
          ∑ z : V, G.degree z *
            (G.maxCliqueFreeSubgraphCard r * (G.maxCliqueFreeSubgraphCard r + 1)) :=
        Finset.sum_le_sum fun z _ ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (hdeg_le z)
      rw [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges, ← Nat.mul_assoc] at hle
      exact hle
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add hsum_e hsum_A))
  have hcs1 : (2 * (#G.edgeFinset : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ p : V × V, (#(A p) : ℝ) := by
    have hsum_deg : ∑ z : V, (G.degree z : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
      (f := fun z ↦ (G.degree z : ℝ))
    rw [Finset.card_univ, hsum_deg] at hcs
    have hsum_sq : ∑ z : V, (G.degree z : ℝ) ^ 2 = ∑ p : V × V, (#(A p) : ℝ) := by
      rw [Fintype.sum_prod_type]
      exact_mod_cast (sum_card_inter_neighborFinset G).symm
    rwa [← hsum_sq]
  have hcs2 : (∑ p : V × V, (#(A p) : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 *
        ((2 * (#G.edgeFinset : ℝ) * (G.maxCliqueFreeSubgraphCard r : ℝ) ^ 2 +
          2 * (#G.edgeFinset : ℝ) * (G.maxCliqueFreeSubgraphCard r : ℝ) *
            ((G.maxCliqueFreeSubgraphCard r : ℝ) + 1)) * (G.maxCliqueFreeSubgraphCard r : ℝ)) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (V × V)))
      (f := fun p ↦ (#(A p) : ℝ))
    have hsum_pair_r : ∑ p : V × V, (#(A p) : ℝ) ^ 2 ≤
        (2 * (#G.edgeFinset : ℝ) * (G.maxCliqueFreeSubgraphCard r : ℝ) ^ 2 +
          2 * (#G.edgeFinset : ℝ) * (G.maxCliqueFreeSubgraphCard r : ℝ) *
            ((G.maxCliqueFreeSubgraphCard r : ℝ) + 1)) *
          (G.maxCliqueFreeSubgraphCard r : ℝ) := by
      exact_mod_cast hsum_pair
    have hcard_sq : (#(Finset.univ : Finset (V × V)) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
      simp [sq]
    rw [hcard_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum_pair_r (sq_nonneg _))
  exact card_edgeFinset_le_sudakov_aux (Fintype.card V) (G.maxCliqueFreeSubgraphCard r)
    #G.edgeFinset (∑ p : V × V, (#(A p) : ℝ)) hM_ge2 hcs1 hcs2

private lemma card_cliqueFinset_le_sudakov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hG : G.CliqueFree (r + 2)) :
    #(G.cliqueFinset r) ≤ #G.edgeFinset * G.maxCliqueFreeSubgraphCard r ^ (r - 2) := by
  let P : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hP_card : #P = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp only [P, ← Finset.univ_product_univ]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext v; simp [mem_neighborFinset]
  have hdouble : r * (r - 1) * #(G.cliqueFinset r) ≤
      #P * G.maxCliqueFreeSubgraphCard r ^ (r - 2) := by
    have hlhs : ∑ C ∈ G.cliqueFinset r,
        ∑ p ∈ P, (if p.1 ∈ C ∧ p.2 ∈ C then 1 else 0) =
        r * (r - 1) * #(G.cliqueFinset r) := by
      have hterm : ∀ C ∈ G.cliqueFinset r,
          (∑ p ∈ P, if p.1 ∈ C ∧ p.2 ∈ C then 1 else 0) = r * (r - 1) := fun C hC ↦ by
        rw [mem_cliqueFinset_iff] at hC
        rw [← Finset.card_filter]
        have heq : P.filter (fun p : V × V ↦ p.1 ∈ C ∧ p.2 ∈ C) = C.offDiag := by
          ext ⟨u, v⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
          constructor
          · rintro ⟨hadj, hu, hv⟩; exact ⟨hu, hv, hadj.ne⟩
          · rintro ⟨hu, hv, hne⟩; exact ⟨hC.1 hu hv hne, hu, hv⟩
        rw [heq, Finset.offDiag_card, hC.2, Nat.mul_sub_left_distrib, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrhs : ∑ p ∈ P, ∑ C ∈ G.cliqueFinset r,
        (if p.1 ∈ C ∧ p.2 ∈ C then 1 else 0) ≤
        #P * G.maxCliqueFreeSubgraphCard r ^ (r - 2) := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
        (by rw [Finset.sum_const, smul_eq_mul])
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      let N12 : Finset V := G.neighborFinset p.1 ∩ G.neighborFinset p.2
      have hcf : G.CliqueFreeOn (N12 : Set V) r := by
        have h1 := cliqueFreeOn_neighborFinset hG p.1
        have h2 := CliqueFreeOn.of_succ G h1 ((G.mem_neighborFinset p.1 p.2).mpr hadj)
        have heq : ((G.neighborFinset p.1 : Set V) ∩ G.neighborSet p.2) = (N12 : Set V) := by
          ext z; simp [N12, Set.mem_inter_iff]
        rwa [← heq]
      have hM := le_maxCliqueFreeSubgraphCard hcf
      rw [← Finset.card_filter]
      have hinj : #((G.cliqueFinset r).filter fun C ↦ p.1 ∈ C ∧ p.2 ∈ C) ≤
          #(N12.powersetCard (r - 2)) := by
        refine Finset.card_le_card_of_injOn (fun C ↦ (C.erase p.1).erase p.2) ?_ ?_
        · intro C hC
          simp only [Finset.mem_coe, Finset.mem_filter, mem_cliqueFinset_iff] at hC
          rcases hC with ⟨hCr, hp1, hp2⟩
          have hsub : (C.erase p.1).erase p.2 ⊆ N12 := fun z hz ↦ by
            have hz1 : z ≠ p.2 := (Finset.mem_erase.mp hz).1
            have hz2 : z ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            have hzC : z ∈ C := Finset.mem_of_mem_erase (Finset.mem_erase.mp hz).2
            exact Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset p.1 z).mpr (hCr.1 hp1 hzC hz2.symm),
               (G.mem_neighborFinset p.2 z).mpr (hCr.1 hp2 hzC hz1.symm)⟩
          have hcard : #((C.erase p.1).erase p.2) = r - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hadj.ne.symm, hp2⟩),
              Finset.card_erase_of_mem hp1, hCr.2]
            omega
          exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
        · intro C₁ hC₁ C₂ hC₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hC₁ hC₂
          have h1 : C₁ = insert p.1 (insert p.2 ((C₁.erase p.1).erase p.2)) := by
            rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hadj.ne.symm, hC₁.2.2⟩),
              Finset.insert_erase hC₁.2.1]
          have h2 : C₂ = insert p.1 (insert p.2 ((C₂.erase p.1).erase p.2)) := by
            rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hadj.ne.symm, hC₂.2.2⟩),
              Finset.insert_erase hC₂.2.1]
          dsimp only at heq
          rw [h1, h2, heq]
      refine hinj.trans ?_
      rw [Finset.card_powersetCard]
      have hchoose : (#N12).choose (r - 2) ≤ (#N12) ^ (r - 2) := by
        have hdf := Nat.descFactorial_eq_factorial_mul_choose #N12 (r - 2)
        have hle := Nat.descFactorial_le_pow #N12 (r - 2)
        have hfpos : 0 < (r - 2).factorial := Nat.factorial_pos _
        nlinarith
      exact hchoose.trans (Nat.pow_le_pow_left hM (r - 2))
    rw [← hlhs, Finset.sum_comm]
    exact hrhs
  have h2rr : 2 ≤ r * (r - 1) :=
    Nat.le_trans (by decide : 2 ≤ 3 * 2) (Nat.mul_le_mul hr (by omega : 2 ≤ r - 1))
  have hmul : 2 * #(G.cliqueFinset r) ≤
      2 * (#G.edgeFinset * G.maxCliqueFreeSubgraphCard r ^ (r - 2)) := by
    calc 2 * #(G.cliqueFinset r) ≤ r * (r - 1) * #(G.cliqueFinset r) :=
          Nat.mul_le_mul_right _ h2rr
      _ ≤ #P * G.maxCliqueFreeSubgraphCard r ^ (r - 2) := hdouble
      _ = 2 * (#G.edgeFinset * G.maxCliqueFreeSubgraphCard r ^ (r - 2)) := by
          rw [hP_card, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private lemma exists_cliqueFreeOn_subset_of_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (W : Finset V) :
    ∃ U ⊆ W, G.CliqueFreeOn (U : Set V) r ∧
      W.card ≤ U.card + #((G.cliqueFinset r).filter (· ⊆ W)) := by
  classical
  suffices haux : ∀ (k : ℕ) (W : Finset V), #((G.cliqueFinset r).filter (· ⊆ W)) ≤ k →
      ∃ U ⊆ W, G.CliqueFreeOn (U : Set V) r ∧ W.card ≤ U.card + k from
    haux (#((G.cliqueFinset r).filter (· ⊆ W))) W le_rfl
  intro k
  induction k with
  | zero =>
    intro W hk
    refine ⟨W, Finset.Subset.rfl, fun C hCW hCr ↦ ?_, by omega⟩
    have hmem : C ∈ (G.cliqueFinset r).filter (· ⊆ W) :=
      Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr hCr, Finset.coe_subset.mp hCW⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)] at hmem
    exact Finset.notMem_empty C hmem
  | succ k ih =>
    intro W hk
    by_cases h0 : #((G.cliqueFinset r).filter (· ⊆ W)) = 0
    · obtain ⟨U, hUW, hcf, hcard⟩ := ih W (by omega)
      exact ⟨U, hUW, hcf, by omega⟩
    · obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [Finset.mem_filter, mem_cliqueFinset_iff] at hC
      obtain ⟨v, hvC⟩ := Finset.card_pos.mp (by rw [hC.1.card_eq]; omega)
      let W' : Finset V := W.erase v
      have hssub : (G.cliqueFinset r).filter (· ⊆ W') ⊂ (G.cliqueFinset r).filter (· ⊆ W) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun C' hC' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC').1,
            (Finset.mem_filter.mp hC').2.trans (Finset.erase_subset v W)⟩, fun heq ↦ ?_⟩
        have hC_mem : C ∈ (G.cliqueFinset r).filter (· ⊆ W) :=
          Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr hC.1, hC.2⟩
        rw [← heq, Finset.mem_filter] at hC_mem
        exact (Finset.notMem_erase v W) (hC_mem.2 hvC)
      obtain ⟨U, hUW', hcf, hcard⟩ := ih W' (by have := Finset.card_lt_card hssub; omega)
      have hw_card : #W' + 1 = #W := Finset.card_erase_add_one (hC.2 hvC)
      exact ⟨U, hUW'.trans (Finset.erase_subset v W), hcf, by omega⟩

private lemma real_sub_clique_le_maxCliqueFreeSubgraphCard {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (p : unitInterval) :
    (Fintype.card V : ℝ) * (p : ℝ) - (#(G.cliqueFinset r) : ℝ) * (p : ℝ) ^ r ≤
      (G.maxCliqueFreeSubgraphCard r : ℝ) := by
  classical
  let μ : Measure (V → Bool) := bernoulliHomMeasure V p
  let f : (V → Bool) → ℝ := fun ω ↦
    (#(sampleFinset Finset.univ ω) : ℝ) -
      (#((G.cliqueFinset r).filter (· ⊆ sampleFinset Finset.univ ω)) : ℝ)
  have hf_le : ∀ ω : V → Bool, f ω ≤ (G.maxCliqueFreeSubgraphCard r : ℝ) := fun ω ↦ by
    obtain ⟨U, _, hcf, hcard⟩ :=
      exists_cliqueFreeOn_subset_of_finset G hr (sampleFinset Finset.univ ω)
    have hU : U.card ≤ G.maxCliqueFreeSubgraphCard r := le_maxCliqueFreeSubgraphCard hcf
    have htot : #(sampleFinset Finset.univ ω) ≤
        G.maxCliqueFreeSubgraphCard r +
          #((G.cliqueFinset r).filter (· ⊆ sampleFinset Finset.univ ω)) := hcard.trans (by omega)
    have htot_r : (#(sampleFinset Finset.univ ω) : ℝ) ≤
        (G.maxCliqueFreeSubgraphCard r : ℝ) +
          (#((G.cliqueFinset r).filter (· ⊆ sampleFinset Finset.univ ω)) : ℝ) := by
      exact_mod_cast htot
    dsimp only [f]; linarith
  have hind_int : ∀ F : Finset V,
      Integrable (fun ω : V → Bool ↦ if F ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) μ ∧
      ∫ ω : V → Bool, (if F ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) ∂μ = (p : ℝ) ^ #F :=
    fun F ↦ by
      let E : Set (V → Bool) := {ω | F ⊆ sampleFinset Finset.univ ω}
      have hEm : MeasurableSet E := measurableSet_subset_sampleFinset Finset.univ F
      have hfn : (fun ω : V → Bool ↦ if F ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) =
          E.indicator (1 : (V → Bool) → ℝ) := by
        ext ω; simp [E, Set.indicator]
      refine ⟨?_, ?_⟩
      · rw [hfn]; exact (integrable_const (1 : ℝ)).indicator hEm
      · rw [hfn, integral_indicator_one hEm]
        exact bernoulliHomMeasure_real_subset_sampleFinset (Finset.subset_univ F) p
  have hf_sum : f = fun ω ↦
      (∑ v : V, if ({v} : Finset V) ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) -
        ∑ C ∈ G.cliqueFinset r, if C ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0 := by
    ext ω
    dsimp only [f]
    have h1 : (#(sampleFinset Finset.univ ω) : ℝ) =
        ∑ v : V, if ({v} : Finset V) ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0 := by
      rw [card_sampleFinset_eq_sum]; push_cast
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [Finset.singleton_subset_iff]
    have h2 : (#((G.cliqueFinset r).filter (· ⊆ sampleFinset Finset.univ ω)) : ℝ) =
        ∑ C ∈ G.cliqueFinset r, if C ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [h1, h2]
  have hf_int1 : Integrable (fun ω : V → Bool ↦
      ∑ v : V, if ({v} : Finset V) ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) μ :=
    integrable_finsetSum _ fun v _ ↦ (hind_int {v}).1
  have hf_int2 : Integrable (fun ω : V → Bool ↦
      ∑ C ∈ G.cliqueFinset r, if C ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) μ :=
    integrable_finsetSum _ fun C _ ↦ (hind_int C).1
  have hint_eq : ∫ ω, f ω ∂μ =
      (Fintype.card V : ℝ) * (p : ℝ) - (#(G.cliqueFinset r) : ℝ) * (p : ℝ) ^ r := by
    rw [hf_sum, integral_sub hf_int1 hf_int2]
    have hi1 : ∫ ω : V → Bool,
        (∑ v : V, if ({v} : Finset V) ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) ∂μ =
        (Fintype.card V : ℝ) * (p : ℝ) := by
      rw [integral_finsetSum _ fun v _ ↦ (hind_int {v}).1]
      simp_rw [(hind_int _).2, Finset.card_singleton, pow_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hi2 : ∫ ω : V → Bool,
        (∑ C ∈ G.cliqueFinset r, if C ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) ∂μ =
        (#(G.cliqueFinset r) : ℝ) * (p : ℝ) ^ r := by
      rw [integral_finsetSum _ fun C _ ↦ (hind_int C).1]
      have hC : ∀ C ∈ G.cliqueFinset r,
          ∫ ω : V → Bool, (if C ⊆ sampleFinset Finset.univ ω then (1 : ℝ) else 0) ∂μ =
            (p : ℝ) ^ r := fun C hC ↦ by
        rw [(hind_int C).2, (G.mem_cliqueFinset_iff.mp hC).card_eq]
      rw [Finset.sum_congr rfl hC, Finset.sum_const, nsmul_eq_mul]
    rw [hi1, hi2]
  have hle_int : ∫ ω, f ω ∂μ ≤ (G.maxCliqueFreeSubgraphCard r : ℝ) := by
    have hconst : ∫ _ : V → Bool, (G.maxCliqueFreeSubgraphCard r : ℝ) ∂μ =
        (G.maxCliqueFreeSubgraphCard r : ℝ) := by simp
    rw [← hconst]
    exact integral_mono (hf_sum ▸ hf_int1.sub hf_int2) (integrable_const _) hf_le
  linarith

private lemma sudakov_real_alg (n M Nr r : ℕ) (hr : 3 ≤ r) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hlt : n < 2 * Nr)
    (hNr_le : (Nr : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ) ^ (r - 1))
    (hprob : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (n : ℝ) * q - (Nr : ℝ) * q ^ r ≤ (M : ℝ)) :
    (1 / 2 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (6 * ((r : ℝ) - 1))) ≤ (M : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr_pos : (0 : ℝ) < Nr := by exact_mod_cast (by omega : 0 < Nr)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hratio_pos : 0 < (n : ℝ) / (2 * (Nr : ℝ)) := by positivity
  have hratio_lt : (n : ℝ) / (2 * (Nr : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hlt
  let q : ℝ := ((n : ℝ) / (2 * (Nr : ℝ))) ^ (1 / ((r : ℝ) - 1))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hratio_pos _
  have hq_le : q ≤ 1 := Real.rpow_le_one hratio_pos.le hratio_lt.le (by positivity)
  have hp := hprob q hq_pos.le hq_le
  have hqr : q ^ (r - 1) = (n : ℝ) / (2 * (Nr : ℝ)) := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ (r - 1), ← Real.rpow_mul hratio_pos.le]
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast, one_div_mul_cancel hr1_pos.ne', Real.rpow_one]
  have hNr_qr : (Nr : ℝ) * q ^ r = (n : ℝ) / 2 * q := by
    rw [show r = (r - 1) + 1 by omega, pow_succ, ← mul_assoc, hqr]
    field_simp
  have hM_ge_np2 : (n : ℝ) * q / 2 ≤ M := by linarith
  have htwoNr_le : 2 * (Nr : ℝ) ≤ 2 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ) ^ (r - 1)) := by linarith
  have hq_lb : ((n : ℝ) / (2 * (n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ) ^ (r - 1))) ^
      (1 / ((r : ℝ) - 1)) ≤ q := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) htwoNr_le
  have h2_bd : (2 : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ 2 := by
    have hexp : 1 / ((r : ℝ) - 1) ≤ (1 : ℝ) := by
      have : (2 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      rw [div_le_one hr1_pos]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp).trans
      (by norm_num)
  have hpow_simp : ((n : ℝ) / (2 * (n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ) ^ (r - 1))) ^
      (1 / ((r : ℝ) - 1)) =
      (n : ℝ) ^ (-(1 / (3 * ((r : ℝ) - 1)))) /
        ((2 : ℝ) ^ (1 / ((r : ℝ) - 1)) * (M : ℝ)) := by
    have hfrac : (n : ℝ) / (2 * (n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ) ^ (r - 1)) =
        (n : ℝ) ^ (-(1 / 3 : ℝ)) / (2 * (M : ℝ) ^ (r - 1)) := by
      have hn_eq : (n : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        conv_lhs => congr; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        norm_num
      rw [show (n : ℝ) / (2 * (n : ℝ) ^ ((4 : ℝ) / 3) * (M : ℝ) ^ (r - 1)) =
          ((n : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 3)) / (2 * (M : ℝ) ^ (r - 1)) by ring, hn_eq]
    rw [hfrac, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (M : ℝ) (r - 1), ← Real.rpow_mul hM_pos.le]
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast, mul_one_div_cancel hr1_pos.ne', Real.rpow_one]
    congr 2; field_simp
  have hM_sq : (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 1 / (3 * ((r : ℝ) - 1))) ≤ (M : ℝ) ^ 2 := by
    have hdiv : (n : ℝ) ^ (-(1 / (3 * ((r : ℝ) - 1)))) / (2 * (M : ℝ)) ≤ q := by
      refine le_trans ?_ (hpow_simp ▸ hq_lb)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right h2_bd hM_pos.le)
    have hstep1 : (n : ℝ) / 2 *
        ((n : ℝ) ^ (-(1 / (3 * ((r : ℝ) - 1)))) / (2 * (M : ℝ))) ≤ (M : ℝ) :=
      (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans (by linarith)
    have hmulM := mul_le_mul_of_nonneg_right hstep1 hM_pos.le
    have hnpow : (n : ℝ) * (n : ℝ) ^ (-(1 / (3 * ((r : ℝ) - 1)))) =
        (n : ℝ) ^ (1 - 1 / (3 * ((r : ℝ) - 1))) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      ring_nf
    have heqM : (n : ℝ) / 2 * ((n : ℝ) ^ (-(1 / (3 * ((r : ℝ) - 1)))) / (2 * (M : ℝ))) * M =
        (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 1 / (3 * ((r : ℝ) - 1))) := by
      rw [show (n : ℝ) / 2 * ((n : ℝ) ^ (-(1 / (3 * ((r : ℝ) - 1)))) / (2 * (M : ℝ))) * M =
          (1 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 / (3 * ((r : ℝ) - 1))))) * (M / M) by ring,
        div_self hM_pos.ne', mul_one, hnpow]
    rw [heqM] at hmulM
    linarith [show (M : ℝ) * (M : ℝ) = (M : ℝ) ^ 2 by ring]
  have hrpow_sq : ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (6 * ((r : ℝ) - 1)))) ^ 2 =
      (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 1 / (3 * ((r : ℝ) - 1))) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le]
    norm_num; congr 2; ring
  rw [← hrpow_sq] at hM_sq
  exact le_of_pow_le_pow_left₀ (by omega) hM_pos.le hM_sq

/-- **Sudakov's (2005) $t = s + 2$ graph bound**: for `3 ≤ r` and `1 ≤ Fintype.card V`, every
$K_{r+2}$-free graph `G` on `V` satisfies
`(1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 2 - 1 / (6 * (r - 1))) ≤
G.maxCliqueFreeSubgraphCard r`. -/
theorem sudakov_le_maxCliqueFreeSubgraphCard {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ Fintype.card V) (hG : G.CliqueFree (r + 2)) :
    (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) - 1 / (6 * ((r : ℝ) - 1))) ≤
      (G.maxCliqueFreeSubgraphCard r : ℝ) := by
  classical
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hexp_le : (1 / 2 : ℝ) - 1 / (6 * ((r : ℝ) - 1)) ≤ 1 := by
    have : 0 < 1 / (6 * ((r : ℝ) - 1)) := by positivity
    linarith
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hnr_pow : (Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) - 1 / (6 * ((r : ℝ) - 1))) ≤
      (Fintype.card V : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  by_cases hsmall : 2 * #(G.cliqueFinset r) ≤ Fintype.card V
  · have h1 := real_sub_clique_le_maxCliqueFreeSubgraphCard G (by omega : 1 ≤ r) (1 : unitInterval)
    simp only [Set.Icc.coe_one, mul_one, one_pow] at h1
    have h2 : (Fintype.card V : ℝ) / 2 ≤ (Fintype.card V : ℝ) - (#(G.cliqueFinset r) : ℝ) := by
      have : 2 * (#(G.cliqueFinset r) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsmall
      linarith
    have h3 : (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) - 1 / (6 * ((r : ℝ) - 1))) ≤
        (Fintype.card V : ℝ) / 2 := by
      linarith [hnr_pow]
    exact h3.trans (h2.trans h1)
  · push Not at hsmall
    have hNr_pos : 0 < #(G.cliqueFinset r) := by omega
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hNr_pos
    have hC_card : C.card = r := (G.mem_cliqueFinset_iff.mp hC).card_eq
    have hnr : r ≤ Fintype.card V := hC_card ▸ C.card_le_univ
    have hM_pos : 1 ≤ G.maxCliqueFreeSubgraphCard r := by
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hn
      have hsing : G.CliqueFreeOn (({v₀} : Finset V) : Set V) r := by
        rw [Finset.coe_singleton, cliqueFreeOn_singleton]; omega
      simpa using le_maxCliqueFreeSubgraphCard hsing
    have hNr_le : (#(G.cliqueFinset r) : ℝ) ≤
        (Fintype.card V : ℝ) ^ ((4 : ℝ) / 3) * (G.maxCliqueFreeSubgraphCard r : ℝ) ^ (r - 1) := by
      have h1 : (#(G.cliqueFinset r) : ℝ) ≤
          (#G.edgeFinset : ℝ) * (G.maxCliqueFreeSubgraphCard r : ℝ) ^ (r - 2) := by
        exact_mod_cast card_cliqueFinset_le_sudakov G hr hG
      have h2 := card_edgeFinset_le_sudakov hr hnr hG
      have hpow : (G.maxCliqueFreeSubgraphCard r : ℝ) *
          (G.maxCliqueFreeSubgraphCard r : ℝ) ^ (r - 2) =
          (G.maxCliqueFreeSubgraphCard r : ℝ) ^ (r - 1) := by
        rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
      calc (#(G.cliqueFinset r) : ℝ)
          ≤ (#G.edgeFinset : ℝ) * (G.maxCliqueFreeSubgraphCard r : ℝ) ^ (r - 2) := h1
        _ ≤ ((Fintype.card V : ℝ) ^ ((4 : ℝ) / 3) * (G.maxCliqueFreeSubgraphCard r : ℝ)) *
            (G.maxCliqueFreeSubgraphCard r : ℝ) ^ (r - 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (Fintype.card V : ℝ) ^ ((4 : ℝ) / 3) *
            (G.maxCliqueFreeSubgraphCard r : ℝ) ^ (r - 1) := by
          rw [mul_assoc, hpow]
    exact sudakov_real_alg (Fintype.card V) (G.maxCliqueFreeSubgraphCard r) #(G.cliqueFinset r) r
      hr hn hM_pos hsmall hNr_le fun q hq0 hq1 ↦
        real_sub_clique_le_maxCliqueFreeSubgraphCard G (by omega : 1 ≤ r) ⟨q, hq0, hq1⟩

/-- **Sudakov (2005) $t = s + 2$ lower bound**: for all `r ≥ 3` and `n ≥ 1`,
`(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / (6 * (r - 1))) ≤ erdosRogers r (r + 2) n`. -/
theorem le_erdosRogers_add_two {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (6 * ((r : ℝ) - 1))) ≤
      (erdosRogers r (r + 2) n : ℝ) := by
  obtain ⟨G, hcf, hcard⟩ :=
    exists_cliqueFree_maxCliqueFreeSubgraphCard_eq_erdosRogers
      (s := r) (t := r + 2) (n := n) (by omega)
  have hsud := sudakov_le_maxCliqueFreeSubgraphCard hr (by rw [Fintype.card_fin]; exact hn) hcf
  rwa [Fintype.card_fin, hcard] at hsud

/-- **Sudakov non-vacuity and numerical witness**: `1 ≤ erdosRogers 3 5 1`, and for `r = 3, n = 64`
the Sudakov lower bound evaluates explicitly to `2 * Real.sqrt 2`. -/
theorem sudakov_witness_one_and_sixtyfour :
    1 ≤ erdosRogers 3 5 1 ∧
      (1 / 2 : ℝ) * (64 : ℝ) ^ ((1 / 2 : ℝ) - 1 / (6 * ((3 : ℝ) - 1))) = 2 * Real.sqrt 2 := by
  refine ⟨erdosRogers_pos (by omega) (by omega) (by omega), ?_⟩
  have heq : (1 / 2 : ℝ) - 1 / (6 * ((3 : ℝ) - 1)) = 5 / 12 := by norm_num
  rw [heq, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, ← Real.rpow_natCast 2 6,
    ← Real.rpow_mul (by norm_num)]
  have hpow : (2 : ℝ) ^ ((6 : ℕ) * (5 / 12 : ℝ)) = 4 * Real.sqrt 2 := by
    rw [show ((6 : ℕ) : ℝ) * (5 / 12 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_two, ← Real.sqrt_eq_rpow]
    ring
  rw [hpow]; ring

end SudakovAddTwo

end SimpleGraph
