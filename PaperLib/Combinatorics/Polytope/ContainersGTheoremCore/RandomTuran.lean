/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TwoDensity
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SupersaturatedContainer
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Conlon–Gowers–Schacht Supersaturated Random Turán Theorem

Proves the **Conlon–Gowers–Schacht supersaturated random Turán theorem** for arbitrary finite
graphs `L` with nonempty edge set over Bernoulli edge-sampled random graphs
(`Finset.bernoulliWeight`, `SimpleGraph.edgeSampleGraph`), strictly under standard Lean axioms,
via the supersaturated hypergraph container transference theorem
(`PaperLib.UniformHypergraph.largeFewEdgesProb_le`).

## Main declarations

- `SimpleGraph.exists_copyCount_ge_of_edgeCard_ge`: Erdős–Simonovits supersaturation.
- `SimpleGraph.edgeSet_ncard_induce_support`, `SimpleGraph.chromaticNumber_induce_support`,
  `SimpleGraph.twoDensity_induce_support`: invariance under restricting to `L.induce L.support`.
- `SimpleGraph.copyEdgeHypergraph`, `SimpleGraph.copyEdgeHypergraph_def`,
  `SimpleGraph.mem_edges_copyEdgeHypergraph_iff`,
  `SimpleGraph.card_edges_induce_copyEdgeHypergraph_eq_copyCount`,
  `SimpleGraph.card_edges_copyEdgeHypergraph_eq_copyCount`: `L.edgeSet.ncard`-uniform copy-edge
  hypergraph of `L` in `K_n`.
- `SimpleGraph.codegree_copyEdgeHypergraph_le`,
  `SimpleGraph.eventually_isDenseBalancedSupersaturated_copyEdgeHypergraph`: `2`-density codegree
  bound and dense-balanced supersaturation.
- `SimpleGraph.tendsto_bernoulliWeight_supersaturated_random_turan`: full supersaturated random
  Turán theorem.
- `SimpleGraph.exists_nontrivial_copyEdgeHypergraph_witness`,
  `SimpleGraph.not_exists_copyCount_ge_zero_eps_triangle`: `K_3`-in-`K_4` and `ε = 0` witnesses.
-/

open Finset
open scoped BigOperators

namespace PaperLib.SimpleGraph
open PaperLib _root_.SimpleGraph

/-! ### Private Combinatorial Helpers -/

section PrivateHelpers

private lemma sq_le_four_mul_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2r : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using congrArg (Nat.cast (R := ℝ)) h2
  nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

private lemma choose_two_le_sq_real (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hnat : n.choose 2 ≤ n * n := by have := Nat.mul_le_mul_left n (Nat.sub_le n 1); omega
  simpa [sq] using (Nat.cast_le (α := ℝ).mpr hnat)

private lemma pow_le_two_pow_mul_descFactorial_sub {n a k : ℕ} (hn : 2 * (a + k) ≤ n) :
    n ^ k ≤ 2 ^ k * (n - a).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc n ^ (k + 1) = n ^ k * n := pow_succ n k
      _ ≤ (2 ^ k * (n - a).descFactorial k) * (2 * (n - a - k)) :=
        Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = 2 ^ (k + 1) * (n - a).descFactorial (k + 1) := by rw [Nat.descFactorial_succ]; ring

private lemma labelledCopyCount_eq_natCard {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) : G.labelledCopyCount H = Nat.card (Copy H G) := by
  rw [labelledCopyCount, Fintype.card_eq_nat_card]

private lemma labelledCopyCount_le_factorial_mul_copyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.labelledCopyCount H ≤ (Fintype.card W).factorial * G.copyCount H := by
  classical
  rw [labelledCopyCount_eq_natCard, Nat.card_eq_fintype_card,
    copyCount_eq_card_image_copyToSubgraph, ← Finset.card_univ]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Copy H G)).image Copy.toSubgraph,
      #((Finset.univ : Finset (Copy H G)).filter fun c ↦ c.toSubgraph = S) ≤
        (Fintype.card W).factorial := fun S hS ↦ by
    obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp hS
    rw [← Fintype.card_perm]
    let φ : {c : Copy H G // c.toSubgraph = c₀.toSubgraph} → Equiv.Perm W := fun ⟨c, hc⟩ ↦
      have hrange : Set.range c = Set.range c₀ := by
        have hv : ∀ d : Copy H G, d.toSubgraph.verts = Set.range d := fun d ↦ by
          ext x; exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, trivial, ha⟩⟩
        rw [← hv c, ← hv c₀, hc]
      let eR : Set.range c ≃ Set.range c₀ :=
        ⟨fun x ↦ ⟨x.1, hrange ▸ x.2⟩, fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      ((Equiv.ofInjective c c.injective).trans eR).trans (Equiv.ofInjective c₀ c₀.injective).symm
    have hφ_inj : Function.Injective φ := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq ↦
      Subtype.ext (Copy.ext fun x ↦ by
        have hval := congrArg (fun w ↦ c₀ w) (Equiv.congr_fun hEq x)
        simp only [φ, Equiv.trans_apply, Equiv.ofInjective_apply] at hval
        have hsymm : ∀ y : Set.range c₀, c₀ ((Equiv.ofInjective c₀ c₀.injective).symm y) = y.1 :=
          fun y ↦ congrArg Subtype.val ((Equiv.ofInjective c₀ c₀.injective).apply_symm_apply y)
        simpa [hsymm] using hval)
    simpa [Fintype.card_subtype] using Fintype.card_le_of_injective φ hφ_inj
  calc
    #(Finset.univ : Finset (Copy H G))
      = ∑ S ∈ (Finset.univ : Finset (Copy H G)).image Copy.toSubgraph,
          #((Finset.univ : Finset (Copy H G)).filter fun c ↦ c.toSubgraph = S) :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    _ ≤ (Fintype.card W).factorial * #((Finset.univ : Finset (Copy H G)).image Copy.toSubgraph) :=
      (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

private lemma card_powersetCard_filter_subset {α : Type*} [Fintype α] [DecidableEq α]
    {T : Finset α} {k : ℕ} (hTk : #T ≤ k) :
    #((Finset.univ : Finset α).powersetCard k |>.filter fun S ↦ T ⊆ S) =
      (Fintype.card α - #T).choose (k - #T) := by
  let A := (Finset.univ : Finset α).powersetCard k |>.filter fun S ↦ T ⊆ S
  let B := ((Finset.univ : Finset α) \ T).powersetCard (k - #T)
  have hbij : A ≃ B :=
    ⟨fun S ↦ ⟨S.1 \ T, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, by
          rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp S.2).2,
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2]⟩⟩,
     fun R ↦ ⟨T ∪ R.1, by
        obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp R.2
        have hdisj : Disjoint T R.1 :=
          Finset.disjoint_left.mpr fun _ hxT hxR ↦ (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_union_of_disjoint hdisj, hRcard, Nat.add_sub_of_le hTk]⟩,
          Finset.subset_union_left⟩⟩,
     fun S ↦ Subtype.ext (Finset.union_sdiff_of_subset (Finset.mem_filter.mp S.2).2),
     fun R ↦ Subtype.ext <| Finset.union_sdiff_cancel_left <| Finset.disjoint_left.mpr
        fun _ hxT hxR ↦ (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp R.2).1 hxR)).2 hxT⟩
  rw [← Fintype.card_coe A, Fintype.card_congr hbij, Fintype.card_coe B, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]

private lemma sum_powersetCard_card_edgeFinset_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ} (hM : 2 ≤ M) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard M, (G.induce (S : Set V)).edgeFinset.card =
      G.edgeFinset.card * (Fintype.card V - 2).choose (M - 2) := by
  classical
  have h2_ind : ∀ S : Finset V, 2 * (G.induce (S : Set V)).edgeFinset.card =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0 := fun S ↦ by
    rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← card_neighborFinset_eq_degree]
    have hbij : (G.induce (S : Set V)).neighborFinset u ≃ S.filter (G.Adj u.1) :=
      ⟨fun v ↦ ⟨v.1.1, Finset.mem_filter.mpr ⟨v.1.2,
          (mem_neighborFinset (G.induce (S : Set V)) u v.1).mp v.2⟩⟩,
       fun v ↦ ⟨⟨v.1, (Finset.mem_filter.mp v.2).1⟩,
          (mem_neighborFinset (G.induce (S : Set V)) u ⟨v.1, (Finset.mem_filter.mp v.2).1⟩).mpr
            (Finset.mem_filter.mp v.2).2⟩,
       fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
    rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_coe, Finset.card_filter]
  have h2_G : 2 * G.edgeFinset.card = ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]; congr 1; ext v
    simp [mem_neighborFinset]
  suffices hmul2 : 2 * (∑ S ∈ (Finset.univ : Finset V).powersetCard M,
        (G.induce (S : Set V)).edgeFinset.card) =
      2 * (G.edgeFinset.card * (Fintype.card V - 2).choose (M - 2)) from
    Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two hmul2
  rw [Finset.mul_sum]; simp_rw [h2_ind]
  have hexpand : ∀ S : Finset V, (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0) =
      ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∈ S ∧ G.Adj u v then 1 else 0 := fun S ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun _ _ hu ↦ by simp [hu])]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun _ _ hv ↦ by simp [hv])]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [hu, hv]
  simp_rw [hexpand]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  have hinner : ∀ u v : V, (∑ S ∈ (Finset.univ : Finset V).powersetCard M,
        if u ∈ S ∧ v ∈ S ∧ G.Adj u v then 1 else 0) =
      (if G.Adj u v then 1 else 0) * (Fintype.card V - 2).choose (M - 2) := fun u v ↦ by
    by_cases huv : G.Adj u v
    · let T : Finset V := {u, v}; have hTcard : #T = 2 := Finset.card_pair (G.ne_of_adj huv)
      have hfilt : (∑ S ∈ (Finset.univ : Finset V).powersetCard M,
          if u ∈ S ∧ v ∈ S ∧ G.Adj u v then 1 else 0) =
          #((Finset.univ : Finset V).powersetCard M |>.filter fun S ↦ T ⊆ S) := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun S _ ↦ by simp [T, Finset.insert_subset_iff, huv]
      rw [hfilt, card_powersetCard_filter_subset (hTcard ▸ hM), hTcard]; simp [huv]
    · simp [huv]
  simp_rw [hinner]; conv_lhs => arg 2; ext u; rw [← Finset.sum_mul]
  rw [← Finset.sum_mul, ← h2_G, mul_assoc]

private lemma subset_averaging_labelledCopyCount_ge {W : Type*} [Fintype W]
    {L : SimpleGraph W} {r M n : ℕ} {ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hM_w : Fintype.card W ≤ M) (hM_2 : 2 ≤ M) (hn : M ≤ n) (G' : SimpleGraph (Fin n))
    (hedge : (1 - 1 / (r : ℝ) + ε) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ))
    (hcont : ∀ S : Finset (Fin n), #S = M →
      (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) ≤
        ((G'.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) →
      L ⊑ G'.induce (S : Set (Fin n))) :
    (ε / 2) * (n.choose (Fintype.card W) : ℝ) ≤
      (M.choose (Fintype.card W) : ℝ) * (G'.labelledCopyCount L : ℝ) := by
  classical
  set w : ℕ := Fintype.card W
  have hedge_fin : (1 - 1 / (r : ℝ) + ε) * (n.choose 2 : ℝ) ≤ (G'.edgeFinset.card : ℝ) := by
    rwa [← Set.ncard_coe_finset, coe_edgeFinset]
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard M
  let D : Finset (Finset (Fin n)) := P.filter fun S ↦
    (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) ≤
      ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ)
  have hsum_edges : (∑ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) =
      (G'.edgeFinset.card : ℝ) * ((n - 2).choose (M - 2) : ℝ) := by
    simpa [P, Fintype.card_fin] using
      congrArg (Nat.cast (R := ℝ)) (sum_powersetCard_card_edgeFinset_induce G' hM_2)
  have hchoose_2 : (n.choose M : ℝ) * (M.choose 2 : ℝ) =
      (n.choose 2 : ℝ) * ((n - 2).choose (M - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul hM_2 (n := n)
  have hsum_lower : (1 - 1 / (r : ℝ) + ε) * (n.choose M : ℝ) * (M.choose 2 : ℝ) ≤
      ∑ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) := by
    rw [hsum_edges, mul_assoc, hchoose_2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hedge_fin (Nat.cast_nonneg _)
  have h1r_nonneg : 0 ≤ 1 - 1 / (r : ℝ) + ε / 2 := by
    linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr) (by positivity)]
  have hsum_upper : (∑ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) ≤
      (1 - 1 / (r : ℝ) + ε / 2) * (n.choose M : ℝ) * (M.choose 2 : ℝ) +
        (#D : ℝ) * (M.choose 2 : ℝ) := by
    have hterm : ∀ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤
        (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) +
          (if S ∈ D then (M.choose 2 : ℝ) else 0) := fun S hSP ↦ by
      split_ifs with hSD
      · have hle_M2 : (G'.induce (S : Set (Fin n))).edgeFinset.card ≤ M.choose 2 := by
          rw [← Set.ncard_coe_finset, coe_edgeFinset]
          have htop : (Sym2.diagSetᶜ : Set (Sym2 S)).ncard = M.choose 2 := by
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
              Fintype.card_coe, (Finset.mem_powersetCard.mp hSP).2]
          exact htop ▸ Set.ncard_le_ncard
            (G'.induce (S : Set (Fin n))).edgeSet_subset_compl_diagSet (Set.toFinite _)
        nlinarith [show ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (M.choose 2 : ℝ)
          from by exact_mod_cast hle_M2, Nat.cast_nonneg (α := ℝ) (M.choose 2)]
      · linarith [show ¬ (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) ≤
          ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) from
          fun hge ↦ hSD (Finset.mem_filter.mpr ⟨hSP, hge⟩)]
    calc
      (∑ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ))
        ≤ ∑ S ∈ P, ((1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) +
            if S ∈ D then (M.choose 2 : ℝ) else 0) := Finset.sum_le_sum hterm
      _ = (∑ _ ∈ P, (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ)) +
            ∑ S ∈ P, (if S ∈ D then (M.choose 2 : ℝ) else 0) := Finset.sum_add_distrib
      _ = (1 - 1 / (r : ℝ) + ε / 2) * (n.choose M : ℝ) * (M.choose 2 : ℝ) +
            (#D : ℝ) * (M.choose 2 : ℝ) := by
          have hDsub : P.filter (· ∈ D) = D := by
            ext S; simp only [Finset.mem_filter]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
          rw [Finset.sum_const, show #P = n.choose M by simp [P, Finset.card_powersetCard],
            nsmul_eq_mul, ← Finset.sum_filter, hDsub, Finset.sum_const, nsmul_eq_mul]; ring
  have hD_card_ge : (ε / 2) * (n.choose M : ℝ) ≤ (#D : ℝ) := le_of_mul_le_mul_right
    (by linarith : (ε / 2) * (n.choose M : ℝ) * (M.choose 2 : ℝ) ≤ (#D : ℝ) * (M.choose 2 : ℝ))
    (Nat.cast_pos.mpr (Nat.choose_pos hM_2))
  have hD_cont : ∀ S ∈ D, L ⊑ G'.induce (S : Set (Fin n)) := fun S hSD ↦ by
    obtain ⟨hSP, hSdens⟩ := Finset.mem_filter.mp hSD
    rw [← Set.ncard_coe_finset, coe_edgeFinset] at hSdens
    exact hcont S (Finset.mem_powersetCard.mp hSP).2 hSdens
  let pickCopy : ∀ S : D, Copy L G' := fun S ↦
    (Copy.induce G' (S.1 : Set (Fin n))).comp (hD_cont S.1 S.2).some
  have hD_le_copies : #D ≤ (n - w).choose (M - w) * G'.labelledCopyCount L := by
    let U : Finset D := Finset.univ
    have hfib : ∀ c ∈ U.image pickCopy,
        #(U.filter fun S : D ↦ pickCopy S = c) ≤ (n - w).choose (M - w) := fun c _ ↦ by
      let T : Finset (Fin n) := Finset.univ.map c.toEmbedding; have hTcard : #T = w := by
        simp [T, w]
      rw [← show #(P.filter fun S : Finset (Fin n) ↦ T ⊆ S) = (n - w).choose (M - w) by
        rw [card_powersetCard_filter_subset (hTcard.symm ▸ hM_w), Fintype.card_fin, hTcard]]
      refine Finset.card_le_card_of_injOn (fun S : D ↦ S.1) (fun S hS ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp S.2).1, fun x hx ↦ ?_⟩
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
      rw [← (Finset.mem_filter.mp hS).2]; exact ((hD_cont S.1 S.2).some u).2
    calc
      #D = ∑ c ∈ U.image pickCopy, #(U.filter fun S : D ↦ pickCopy S = c) :=
          (Fintype.card_coe D).symm.trans <| Finset.card_eq_sum_card_fiberwise fun _ _ ↦
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
      _ ≤ (n - w).choose (M - w) * #(U.image pickCopy) :=
          (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      _ ≤ (n - w).choose (M - w) * G'.labelledCopyCount L := Nat.mul_le_mul_left _ <| by
          rw [labelledCopyCount_eq_natCard, Nat.card_eq_fintype_card]
          exact (U.image pickCopy).card_le_univ
  have hM_choose_w_pos : (0 : ℝ) < (M.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_w)
  have hchoose_w : (n.choose M : ℝ) * (M.choose w : ℝ) =
      (n.choose w : ℝ) * ((n - w).choose (M - w) : ℝ) := by
    exact_mod_cast Nat.choose_mul hM_w (n := n)
  exact le_of_mul_le_mul_right (calc
    ((ε / 2) * (n.choose w : ℝ)) * ((n - w).choose (M - w) : ℝ)
      = ((ε / 2) * (n.choose M : ℝ)) * (M.choose w : ℝ) := by
          rw [show ((ε / 2) * (n.choose w : ℝ)) * ((n - w).choose (M - w) : ℝ) =
            (ε / 2) * ((n.choose w : ℝ) * ((n - w).choose (M - w) : ℝ)) by ring, ← hchoose_w]; ring
    _ ≤ (#D : ℝ) * (M.choose w : ℝ) := mul_le_mul_of_nonneg_right hD_card_ge hM_choose_w_pos.le
    _ ≤ (((n - w).choose (M - w) : ℝ) * (G'.labelledCopyCount L : ℝ)) * (M.choose w : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD_le_copies) hM_choose_w_pos.le
    _ = ((M.choose w : ℝ) * (G'.labelledCopyCount L : ℝ)) * ((n - w).choose (M - w) : ℝ) := by ring)
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : M - w ≤ n - w)))

private lemma edgeFinset_edgeSampleGraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset (Sym2 V)} (hA : A ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    (edgeSampleGraph A).edgeFinset = A := by
  ext e; rw [mem_edgeFinset]
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, edgeSampleGraph_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have htop := hA h; rwa [mem_edgeFinset, mem_edgeSet, top_adj] at htop

private lemma edgeSampleGraph_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : edgeSampleGraph G.edgeFinset = G := by
  ext u v; rw [edgeSampleGraph_adj, mem_edgeFinset, mem_edgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.ne_of_adj h⟩⟩

private lemma card_edgeFinset_top_fin (n : ℕ) :
    #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_top, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Sym2.card_diagSet_compl, Fintype.card_fin]

private lemma labelledCopyCount_induce_support_mul_descFactorial {W : Type*} [Fintype W]
    (L : SimpleGraph W) {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nat.card (Copy (L.induce L.support) G) *
      (n - Nat.card L.support).descFactorial (Fintype.card W - Nat.card L.support) ≤
      Nat.card (Copy L G) := by
  classical
  let L₀ : SimpleGraph L.support := L.induce L.support; let W₁ := {w : W // w ∉ L.support}
  let V₁ : Copy L₀ G → Type _ := fun c₀ ↦ {y : Fin n // y ∉ Set.range c₀}
  let Ψ : (Σ c₀ : Copy L₀ G, W₁ ↪ V₁ c₀) → Copy L G := fun ⟨c₀, ι⟩ ↦
    let f : W → Fin n := fun w ↦ if hw : w ∈ L.support then c₀ ⟨w, hw⟩ else (ι ⟨w, hw⟩).1
    have hf_hom : ∀ {u v : W}, L.Adj u v → G.Adj (f u) (f v) := fun {u v} huv ↦ by
      have hu : u ∈ L.support := ⟨v, huv⟩; have hv : v ∈ L.support := ⟨u, huv.symm⟩
      rw [show f u = c₀ ⟨u, hu⟩ by simp [f, hu], show f v = c₀ ⟨v, hv⟩ by simp [f, hv]]
      exact c₀.toHom.map_adj (show L₀.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    have hf_inj : Function.Injective f := fun u v huv ↦ by
      by_cases hu : u ∈ L.support <;> by_cases hv : v ∈ L.support
      · simp only [f, hu, hv, ↓reduceDIte] at huv; exact congrArg Subtype.val (c₀.injective huv)
      · simp only [f, hu, hv, ↓reduceDIte] at huv; exact ((ι ⟨v, hv⟩).2 ⟨⟨u, hu⟩, huv⟩).elim
      · simp only [f, hu, hv, ↓reduceDIte] at huv; exact ((ι ⟨u, hu⟩).2 ⟨⟨v, hv⟩, huv.symm⟩).elim
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        exact congrArg Subtype.val (ι.injective (Subtype.ext huv))
    ⟨⟨f, hf_hom⟩, hf_inj⟩
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨c₁, ι₁⟩ ⟨c₂, ι₂⟩ hEq
    have hc : c₁ = c₂ := Copy.ext fun (x : L.support) ↦ by
      have hx := congrArg (fun c : Copy L G ↦ c x.1) hEq
      change (if hw : x.1 ∈ L.support then c₁ ⟨x.1, hw⟩ else (ι₁ ⟨x.1, hw⟩).1) =
        (if hw : x.1 ∈ L.support then c₂ ⟨x.1, hw⟩ else (ι₂ ⟨x.1, hw⟩).1) at hx
      simpa only [x.2, ↓reduceDIte] using hx
    subst hc; refine Sigma.ext rfl (heq_of_eq <| DFunLike.ext _ _ fun x ↦ Subtype.ext ?_)
    have hx := congrArg (fun c : Copy L G ↦ c x.1) hEq
    change (if hw : x.1 ∈ L.support then c₁ ⟨x.1, hw⟩ else (ι₁ ⟨x.1, hw⟩).1) =
      (if hw : x.1 ∈ L.support then c₁ ⟨x.1, hw⟩ else (ι₂ ⟨x.1, hw⟩).1) at hx
    simpa only [x.2, ↓reduceDIte] using hx
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hW₁ : Fintype.card W₁ = Fintype.card W - Fintype.card L.support :=
    Fintype.card_subtype_compl (fun w : W ↦ w ∈ L.support)
  have hV₁ : ∀ c₀ : Copy L₀ G, Fintype.card (V₁ c₀) = n - Fintype.card L.support := fun c₀ ↦ by
    have hadd := Fintype.card_subtype_compl (fun y : Fin n ↦ y ∈ Set.range c₀)
    have hrg : Fintype.card {y : Fin n // y ∈ Set.range c₀} = Fintype.card L.support :=
      (Fintype.card_congr (Equiv.ofInjective c₀ c₀.injective)).symm
    rwa [Fintype.card_fin, hrg] at hadd
  have hsigma : Fintype.card (Σ c₀ : Copy L₀ G, W₁ ↪ V₁ c₀) = Fintype.card (Copy L₀ G) *
      (n - Fintype.card L.support).descFactorial (Fintype.card W - Fintype.card L.support) := by
    rw [Fintype.card_sigma]
    have hterm : ∀ c₀ : Copy L₀ G, Fintype.card (W₁ ↪ V₁ c₀) =
        (n - Fintype.card L.support).descFactorial (Fintype.card W - Fintype.card L.support) :=
      fun c₀ ↦ by rw [Fintype.card_embedding_eq, hW₁, hV₁ c₀]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact hsigma ▸ Fintype.card_le_of_injective Ψ hΨ_inj

private lemma card_labelledCopyCount_top_fin {W : Type*} [Fintype W] (L : SimpleGraph W) (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).labelledCopyCount L = n.descFactorial (Fintype.card W) := by
  classical
  rw [labelledCopyCount_eq_natCard, Nat.card_eq_fintype_card]
  have hbij : Copy L (⊤ : SimpleGraph (Fin n)) ≃ (W ↪ Fin n) :=
    ⟨Copy.toEmbedding, fun f ↦ ⟨⟨f, fun huv ↦ f.injective.ne (L.ne_of_adj huv)⟩, f.injective⟩,
     fun _ ↦ Copy.ext fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr hbij, Fintype.card_embedding_eq, Fintype.card_fin]

private lemma bernoulliWeight_subtype_eq {α : Type*} [DecidableEq α] (p : ℝ)
    (F : Finset α) (I : Finset ↥F) :
    Finset.bernoulliWeight p (Finset.univ : Finset ↥F) I =
      Finset.bernoulliWeight p F (I.map (Function.Embedding.subtype _)) := by
  rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, Finset.card_map]; congr 2
  have hsdiff : (Finset.univ \ I).map (Function.Embedding.subtype _) =
      F \ I.map (Function.Embedding.subtype _) := by
    ext x; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ⟨a.2, fun ⟨b, hb, hba⟩ ↦ ha (Subtype.ext hba ▸ hb)⟩,
      fun ⟨hxF, hxI⟩ ↦ ⟨⟨x, hxF⟩, fun hmem ↦ hxI ⟨⟨x, hxF⟩, hmem, rfl⟩, rfl⟩⟩
  rw [← hsdiff, Finset.card_map]

end PrivateHelpers

public section

/-! ### 1. Deterministic Erdős–Simonovits Supersaturation -/

section DeterministicSupersaturation

/-- **Erdős–Simonovits Supersaturation Theorem**: for every finite graph `L` with nonempty edge set
and every `ε > 0`, there exists `δ > 0` such that for all sufficiently large `n`, every graph
`G' : SimpleGraph (Fin n)` with at least
`(1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (n.choose 2 : ℝ)` edges contains at least
`δ * (n : ℝ) ^ Nat.card W` unlabelled copies of `L`. -/
theorem exists_copyCount_ge_of_edgeCard_ge {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL : L.edgeSet.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ G' : SimpleGraph (Fin n),
          (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (n.choose 2 : ℝ) ≤
            (G'.edgeSet.ncard : ℝ) →
          δ * (n : ℝ) ^ Nat.card W ≤ (G'.copyCount L : ℝ) := by
  cases nonempty_fintype W; classical
  set w : ℕ := Fintype.card W; obtain ⟨e₀, he₀⟩ := hL
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
  have hchr_ge : 2 ≤ L.chromaticNumber := two_le_chromaticNumber_of_adj (L.mem_edgeSet.mp he₀)
  have hchr_ne_top : L.chromaticNumber ≠ ⊤ :=
    ((chromaticNumber_le_card (G := L)).trans_lt (ENat.natCast_lt_top w)).ne
  set p_chr : ℕ := L.chromaticNumber.toNat
  have hp_chr_ge : 2 ≤ p_chr :=
    Nat.cast_le (α := ℕ∞).mp (hchr_ge.trans_eq (ENat.natCast_toNat_eq_self.mpr hchr_ne_top).symm)
  set r : ℕ := p_chr - 1; have hr : 0 < r := by omega
  have hr1 : r + 1 = p_chr := by omega
  have hL_emb : L ⊑ completeEquipartiteGraph (r + 1) w := by
    have hcol : L.Colorable (r + 1) := by rw [hr1]; exact colorable_chromaticNumber_of_fintype L
    obtain ⟨C⟩ := hcol; let eW : W ≃ Fin w := Fintype.equivFin W
    exact ⟨⟨⟨fun x ↦ (C x, eW x),
      fun hxy ↦ by simpa [completeEquipartiteGraph_adj] using C.valid hxy⟩,
      fun _ _ h ↦ eW.injective (congrArg Prod.snd h)⟩⟩
  obtain ⟨M₀, hES⟩ := erdos_stone_of_density hr w (show 0 < ε / 4 by positivity)
  let M : ℕ := max (max M₀ w) (max 2 ⌈4 * (1 + ε) / ε⌉₊)
  have hM_M₀ : M₀ ≤ M := (le_max_left M₀ w).trans (le_max_left _ _)
  have hM_w : w ≤ M := (le_max_right M₀ w).trans (le_max_left _ _)
  have hM_2 : 2 ≤ M := (le_max_left 2 _).trans (le_max_right _ _)
  have hM_ceil : 4 * (1 + ε) / ε ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans <| (by exact_mod_cast le_max_right 2 _ : _ ≤ (max 2 _ : ℝ)).trans
      (by exact_mod_cast le_max_right (max M₀ w) _)
  have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
  have hM_choose_w_pos : (0 : ℝ) < (M.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_w)
  let δ : ℝ := ε / (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ))
  refine ⟨δ, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 * M)] with n hn G' hedge
  rw [show ((L.chromaticNumber.toNat : ℝ) - 1) = (r : ℝ) by
    have : (r : ℝ) + 1 = (p_chr : ℝ) := by exact_mod_cast hr1
    linarith] at hedge
  have hcont : ∀ S : Finset (Fin n), #S = M → (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) ≤
      ((G'.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) → L ⊑ G'.induce (S : Set (Fin n)) :=
    fun S hS_card hSdens ↦ by
      have hScard : Fintype.card (S : Set (Fin n)) = M := (Fintype.card_coe S).trans hS_card
      have hM2_eq : (M.choose 2 : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
        have h2 : 2 * M.choose 2 = M * (M - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd
        have h2r : (2 : ℝ) * (M.choose 2 : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
          simpa [Nat.cast_sub (by omega : 1 ≤ M)] using congrArg (Nat.cast (R := ℝ)) h2
        linarith
      have hεM : 1 + ε ≤ (ε / 4) * (M : ℝ) := by
        have hcancel : (ε / 4) * (4 * (1 + ε) / ε) = 1 + ε := by field_simp [hε.ne']
        linarith [mul_le_mul_of_nonneg_left hM_ceil (show (0 : ℝ) ≤ ε / 4 by positivity)]
      have hdens_ES : (1 - 1 / (r : ℝ) + ε / 4) * ((Fintype.card (S : Set (Fin n)) : ℝ) ^ 2 / 2) ≤
          ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) := by
        rw [hScard]; rw [← (G'.induce (S : Set (Fin n))).coe_edgeFinset, Set.ncard_coe_finset,
          hM2_eq] at hSdens
        have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (M : ℝ) / 2 by positivity)
          (show 0 ≤ (ε / 4) * (M : ℝ) - (1 - 1 / (r : ℝ) + ε / 2) by linarith)]
      exact hL_emb.trans (hES (G'.induce (S : Set (Fin n))) (hScard ▸ hM_M₀) hdens_ES)
  have hlab_lower :=
    subset_averaging_labelledCopyCount_ge hr hε hM_w hM_2 (by omega : M ≤ n) G' hedge hcont
  have hpow_le_choose : (n : ℝ) ^ w ≤ (2 : ℝ) ^ w * (w.factorial : ℝ) * (n.choose w : ℝ) := by
    have hnat : n ^ w ≤ 2 ^ w * (w.factorial * n.choose w) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      simpa using pow_le_two_pow_mul_descFactorial_sub (a := 0) (by omega : 2 * (0 + w) ≤ n)
    simpa [mul_assoc] using (Nat.cast_le (α := ℝ).mpr hnat)
  have hcopy_real : (G'.labelledCopyCount L : ℝ) ≤ (w.factorial : ℝ) * (G'.copyCount L : ℝ) := by
    exact_mod_cast labelledCopyCount_le_factorial_mul_copyCount G' L
  rw [Nat.card_eq_fintype_card]
  have hdenom_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ) := by
    positivity
  exact le_of_mul_le_mul_left (calc
    (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ)) * (δ * (n : ℝ) ^ w)
      = ε * (n : ℝ) ^ w := by dsimp [δ]; field_simp [hdenom_pos.ne']
    _ ≤ (2 * (2 : ℝ) ^ w * (w.factorial : ℝ)) * ((ε / 2) * (n.choose w : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hpow_le_choose hε.le]
    _ ≤ (2 * (2 : ℝ) ^ w * (w.factorial : ℝ)) * ((M.choose w : ℝ) * (G'.labelledCopyCount L : ℝ)) :=
        mul_le_mul_of_nonneg_left hlab_lower (by positivity)
    _ = (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) * (M.choose w : ℝ)) * (G'.labelledCopyCount L : ℝ) :=
        by ring
    _ ≤ (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) * (M.choose w : ℝ)) *
          ((w.factorial : ℝ) * (G'.copyCount L : ℝ)) :=
        mul_le_mul_of_nonneg_left hcopy_real (by positivity)
    _ = (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ)) * (G'.copyCount L : ℝ) :=
        by ring) hdenom_pos

end DeterministicSupersaturation

/-! ### 2. Non-Isolated Core and Copy-Edge Hypergraph -/

section CopyEdgeHypergraph

/-- Passing from a finite graph `L` to its non-isolated core `L.induce L.support` preserves the
number of edges. -/
theorem edgeSet_ncard_induce_support {W : Type*} (L : SimpleGraph W) :
    (L.induce L.support).edgeSet.ncard = L.edgeSet.ncard := by
  have himg : Sym2.map (Subtype.val : L.support → W) '' (L.induce L.support).edgeSet =
      L.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    constructor
    · rintro ⟨e₀, he₀, hEq⟩; induction e₀ using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at he₀
      rwa [← show s(x.1, y.1) = s(u, v) by simpa using hEq, mem_edgeSet]
    · intro huv; rw [mem_edgeSet] at huv
      exact ⟨s(⟨u, ⟨v, huv⟩⟩, ⟨v, ⟨u, huv.symm⟩⟩), huv, by simp⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Passing from a finite graph `L` with nonempty edge set to its non-isolated core
`L.induce L.support` preserves the chromatic number. -/
theorem chromaticNumber_induce_support {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : L.edgeSet.Nonempty) :
    (L.induce L.support).chromaticNumber = L.chromaticNumber := by
  cases nonempty_fintype W; classical
  apply le_antisymm
  · obtain ⟨C⟩ := colorable_chromaticNumber_of_fintype L
    have hcol : (L.induce L.support).Colorable L.chromaticNumber.toNat :=
      ⟨C.comp (Copy.induce L L.support).toHom⟩
    have hne : L.chromaticNumber ≠ ⊤ :=
      ((chromaticNumber_le_card (G := L)).trans_lt (ENat.natCast_lt_top _)).ne
    exact hcol.chromaticNumber_le.trans_eq (ENat.natCast_toNat_eq_self.mpr hne)
  · obtain ⟨e₀, he₀⟩ := hL; induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have hadj₀ : L.Adj u₀ v₀ := L.mem_edgeSet.mp he₀
    have hchr_ge : 2 ≤ (L.induce L.support).chromaticNumber :=
      two_le_chromaticNumber_of_adj (show (L.induce L.support).Adj ⟨u₀, ⟨v₀, hadj₀⟩⟩
        ⟨v₀, ⟨u₀, hadj₀.symm⟩⟩ from hadj₀)
    have hchr_ne_top : (L.induce L.support).chromaticNumber ≠ ⊤ :=
      ((chromaticNumber_le_card (G := L.induce L.support)).trans_lt (ENat.natCast_lt_top _)).ne
    set k : ℕ := (L.induce L.support).chromaticNumber.toNat
    have hk_eq : (k : ℕ∞) = (L.induce L.support).chromaticNumber :=
      ENat.natCast_toNat_eq_self.mpr hchr_ne_top
    have hk_pos : 0 < k := by
      have : 2 ≤ k := Nat.cast_le (α := ℕ∞).mp (hchr_ge.trans_eq hk_eq.symm); omega
    obtain ⟨C⟩ := colorable_chromaticNumber_of_fintype (L.induce L.support)
    have hcol : L.Colorable k :=
      ⟨Coloring.mk (fun w ↦ if hw : w ∈ L.support then C ⟨w, hw⟩ else ⟨0, hk_pos⟩)
        fun {u v} huv ↦ by
          have hu : u ∈ L.support := ⟨v, huv⟩
          have hv : v ∈ L.support := ⟨u, huv.symm⟩
          simp only [hu, hv, ↓reduceDIte]; exact C.valid huv⟩
    exact hcol.chromaticNumber_le.trans_eq hk_eq

/-- Passing from a finite graph `L` to its non-isolated core `L.induce L.support` preserves
`SimpleGraph.twoDensity`. -/
theorem twoDensity_induce_support {W : Type*} [Finite W] (L : SimpleGraph W) :
    (L.induce L.support).twoDensity = L.twoDensity := by
  apply le_antisymm
  · exact (Copy.induce L L.support).toHom.twoDensity_le_of_injective
      (Copy.induce L L.support).injective
  · by_cases h2 : 2 ≤ L.edgeSet.ncard
    · refine twoDensity_le_of_forall h2 (twoDensity_nonneg _) fun K hK ↦ ?_
      let K₀ : (L.induce L.support).Subgraph :=
        { verts := {x : L.support | x.1 ∈ K.verts}
          Adj := fun x y ↦ K.Adj x.1 y.1
          adj_sub := fun h ↦ K.adj_sub h
          edge_vert := fun h ↦ K.edge_vert h
          symm := ⟨fun _ _ h ↦ K.symm.symm _ _ h⟩ }
      have hedge_img : Sym2.map (Subtype.val : L.support → W) '' K₀.edgeSet = K.edgeSet := by
        ext e; induction e using Sym2.ind with | _ u v =>
        constructor
        · rintro ⟨e₀, he₀, hEq⟩; induction e₀ using Sym2.ind with | _ x y =>
          rw [Subgraph.mem_edgeSet] at he₀
          rwa [← show s(x.1, y.1) = s(u, v) by simpa using hEq, Subgraph.mem_edgeSet]
        · intro huv; rw [Subgraph.mem_edgeSet] at huv
          have hLuv : L.Adj u v := K.adj_sub huv
          exact ⟨s(⟨u, ⟨v, hLuv⟩⟩, ⟨v, ⟨u, hLuv.symm⟩⟩), huv, by simp⟩
      have hK₀_e : K₀.edgeSet.ncard = K.edgeSet.ncard := by
        rw [← hedge_img, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      have hK₀_v_le : K₀.verts.ncard ≤ K.verts.ncard := by
        rw [← Set.ncard_image_of_injective K₀.verts Subtype.val_injective]
        exact Set.ncard_le_ncard (by rintro _ ⟨x, hx, rfl⟩; exact hx) (Set.toFinite _)
      have hK₀_v3 : 3 ≤ K₀.verts.ncard :=
        Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet K₀ (hK₀_e.symm ▸ hK)
      have hle_ratio : ((K.edgeSet.ncard : ℝ) - 1) / ((K.verts.ncard : ℝ) - 2) ≤
          ((K₀.edgeSet.ncard : ℝ) - 1) / ((K₀.verts.ncard : ℝ) - 2) := by
        rw [hK₀_e]
        have h1 : (2 : ℝ) ≤ K.edgeSet.ncard := by exact_mod_cast hK
        have h2' : (3 : ℝ) ≤ K₀.verts.ncard := by exact_mod_cast hK₀_v3
        have h3 : (K₀.verts.ncard : ℝ) ≤ K.verts.ncard := by exact_mod_cast hK₀_v_le
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      exact hle_ratio.trans (le_twoDensity_of_subgraph K₀ (hK₀_e.symm ▸ hK))
    · by_cases h1 : L.edgeSet.ncard = 1
      · rw [twoDensity_of_ncard_eq_one h1,
          twoDensity_of_ncard_eq_one ((edgeSet_ncard_induce_support L).trans h1)]
      · have h0 : L.edgeSet.ncard = 0 := by omega
        rw [twoDensity_of_ncard_eq_zero h0,
          twoDensity_of_ncard_eq_zero ((edgeSet_ncard_induce_support L).trans h0)]

/-- The **`L.edgeSet.ncard`-uniform copy-edge hypergraph** of a finite graph `L` inside `K_n`:
its vertex set is the edge set `↥(⊤ : SimpleGraph (Fin n)).edgeFinset` of `K_n`, and its
hyperedges are the edge sets of copies of `L` in `K_n`. -/
noncomputable def copyEdgeHypergraph {W : Type*} (L : SimpleGraph W) (n : ℕ) :
    TauCeti.UniformHypergraph L.edgeSet.ncard ↥(⊤ : SimpleGraph (Fin n)).edgeFinset :=
  ⟨(Set.toFinite {E : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeFinset |
      ∃ c : Copy L (⊤ : SimpleGraph (Fin n)),
        ∀ e : ↥(⊤ : SimpleGraph (Fin n)).edgeFinset,
          e ∈ E ↔ e.1 ∈ Sym2.map c '' L.edgeSet}).toFinset,
    fun E hE ↦ by
      obtain ⟨c, hEc⟩ := (Set.Finite.mem_toFinset _).mp hE
      have hcard_img := Set.ncard_image_of_injective L.edgeSet (Sym2.map.injective c.injective)
      change (Sym2.map c '' L.edgeSet).ncard = L.edgeSet.ncard at hcard_img
      have hset : Subtype.val '' (E : Set ↥(⊤ : SimpleGraph (Fin n)).edgeFinset) =
          Sym2.map c '' L.edgeSet := by
        ext x; constructor
        · rintro ⟨e, he, rfl⟩; exact (hEc e).mp he
        · rintro ⟨e₀, he₀, rfl⟩
          exact ⟨⟨Sym2.map c e₀, mem_edgeFinset.mpr (c.mapEdgeSet ⟨e₀, he₀⟩).2⟩,
            (hEc _).mpr ⟨e₀, he₀, rfl⟩, rfl⟩
      rw [← hcard_img, ← hset, Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_coe_finset]⟩

/-- Definitional expansion of `(copyEdgeHypergraph L n).edges`. -/
lemma copyEdgeHypergraph_def {W : Type*} (L : SimpleGraph W) (n : ℕ) :
    (copyEdgeHypergraph L n).edges =
      (Set.toFinite {E : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeFinset |
        ∃ c : Copy L (⊤ : SimpleGraph (Fin n)),
          ∀ e : ↥(⊤ : SimpleGraph (Fin n)).edgeFinset,
            e ∈ E ↔ e.1 ∈ Sym2.map c '' L.edgeSet}).toFinset := by
  rfl

/-- Membership characterization of hyperedges in `SimpleGraph.copyEdgeHypergraph`. -/
@[grind =]
lemma mem_edges_copyEdgeHypergraph_iff {W : Type*} {L : SimpleGraph W} {n : ℕ}
    {E : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeFinset} :
    E ∈ (copyEdgeHypergraph L n).edges ↔
      ∃ c : Copy L (⊤ : SimpleGraph (Fin n)),
        ∀ e : ↥(⊤ : SimpleGraph (Fin n)).edgeFinset, e ∈ E ↔ e.1 ∈ Sym2.map c '' L.edgeSet := by
  rw [copyEdgeHypergraph_def, Set.Finite.mem_toFinset]; rfl

/-- When `L` has no isolated vertices, the number of hyperedges of `copyEdgeHypergraph L n` induced
on an edge subset `I ⊆ E(K_n)` equals `(edgeSampleGraph (I.map Subtype.val)).copyCount L`. -/
theorem card_edges_induce_copyEdgeHypergraph_eq_copyCount {W : Type*} [Finite W]
    {L : SimpleGraph W} (hiso : ∀ w : W, ∃ v : W, L.Adj w v)
    {n : ℕ} (I : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeFinset) :
    #((copyEdgeHypergraph L n).induce I).edges =
      (edgeSampleGraph (I.map (Function.Embedding.subtype _))).copyCount L := by
  cases nonempty_fintype W; classical
  set A : Finset (Sym2 (Fin n)) := I.map (Function.Embedding.subtype _)
  set G' : SimpleGraph (Fin n) := edgeSampleGraph A
  have hA_sub : A ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := fun x hx ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx; exact e.2
  have hG'_edge : ∀ {x : Sym2 (Fin n)}, x ∈ G'.edgeSet ↔ x ∈ A := fun {x} ↦ by
    rw [← mem_edgeFinset, edgeFinset_edgeSampleGraph_eq hA_sub]
  rw [copyCount_eq_card_image_copyToSubgraph]
  let Φ : G'.Subgraph → Finset ↥(⊤ : SimpleGraph (Fin n)).edgeFinset := fun S ↦
    Finset.univ.filter fun e ↦ e.1 ∈ S.edgeSet
  have hcopy_edges : ∀ c : Copy L G', c.toSubgraph.edgeSet = Sym2.map c '' L.edgeSet := fun c ↦ by
    change ((⊤ : L.Subgraph).map c.toHom).edgeSet = Sym2.map c '' L.edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_top]; rfl
  symm; refine Finset.card_bij (fun S _ ↦ Φ S) ?_ ?_ ?_
  · intro S hS; obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hS
    rw [TauCeti.UniformHypergraph.mem_induce_edges_iff, mem_edges_copyEdgeHypergraph_iff]
    refine ⟨⟨⟨⟨c, fun {u v} huv ↦ G'.ne_of_adj (c.toHom.map_adj huv)⟩, c.injective⟩, fun e ↦ ?_⟩,
      fun e he ↦ ?_⟩
    · simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, hcopy_edges]; rfl
    · obtain ⟨e', he'I, he'eq⟩ := Finset.mem_map.mp
        (hG'_edge.mp (c.toSubgraph.edgeSet_subset (Finset.mem_filter.mp he).2))
      exact Subtype.ext he'eq ▸ he'I
  · intro S₁ hS₁ S₂ hS₂ hΦeq
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hS₁; obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp hS₂
    have hedge_eq : c₁.toSubgraph.edgeSet = c₂.toSubgraph.edgeSet := by
      ext x; constructor
      · intro hx
        have hmem : (⟨x, hA_sub (hG'_edge.mp (c₁.toSubgraph.edgeSet_subset hx))⟩ :
            ↥(⊤ : SimpleGraph (Fin n)).edgeFinset) ∈ Φ c₁.toSubgraph :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rw [hΦeq] at hmem; exact (Finset.mem_filter.mp hmem).2
      · intro hx
        have hmem : (⟨x, hA_sub (hG'_edge.mp (c₂.toSubgraph.edgeSet_subset hx))⟩ :
            ↥(⊤ : SimpleGraph (Fin n)).edgeFinset) ∈ Φ c₂.toSubgraph :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rw [← hΦeq] at hmem; exact (Finset.mem_filter.mp hmem).2
    have hadj_iff : ∀ u v : Fin n, c₁.toSubgraph.Adj u v ↔ c₂.toSubgraph.Adj u v := fun u v ↦ by
      rw [← Subgraph.mem_edgeSet, hedge_eq, Subgraph.mem_edgeSet]
    have hverts_eq : c₁.toSubgraph.verts = c₂.toSubgraph.verts := by
      ext v; constructor
      · rintro ⟨w, -, rfl⟩; obtain ⟨w', hww'⟩ := hiso w
        have h1 : c₁.toSubgraph.Adj (c₁ w) (c₁ w') := by
          rw [← Subgraph.mem_edgeSet, hcopy_edges]; exact ⟨s(w, w'), hww', rfl⟩
        exact ((hadj_iff _ _).mp h1).fst_mem
      · rintro ⟨w, -, rfl⟩; obtain ⟨w', hww'⟩ := hiso w
        have h2 : c₂.toSubgraph.Adj (c₂ w) (c₂ w') := by
          rw [← Subgraph.mem_edgeSet, hcopy_edges]; exact ⟨s(w, w'), hww', rfl⟩
        exact ((hadj_iff _ _).mpr h2).fst_mem
    exact Subgraph.ext hverts_eq (funext₂ fun u v ↦ propext (hadj_iff u v))
  · intro E hE
    rw [TauCeti.UniformHypergraph.mem_induce_edges_iff, mem_edges_copyEdgeHypergraph_iff] at hE
    obtain ⟨⟨c_top, hEc⟩, hEI⟩ := hE
    let c : Copy L G' :=
      ⟨⟨c_top, fun {u v} huv ↦ by
        have hmem_top : s(c_top u, c_top v) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
          rw [mem_edgeFinset, mem_edgeSet, top_adj]; exact c_top.injective.ne (L.ne_of_adj huv)
        have hmemA : s(c_top u, c_top v) ∈ A := Finset.mem_map.mpr
          ⟨⟨s(c_top u, c_top v), hmem_top⟩, hEI ((hEc _).mpr ⟨s(u, v), huv, rfl⟩), rfl⟩
        exact edgeSampleGraph_adj.mpr ⟨hmemA, c_top.injective.ne (L.ne_of_adj huv)⟩⟩,
       c_top.injective⟩
    refine ⟨c.toSubgraph, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    ext e; simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and,
      hcopy_edges]; exact (hEc e).symm

/-- When `L` has no isolated vertices, the number of hyperedges of `copyEdgeHypergraph L n` equals
`(⊤ : SimpleGraph (Fin n)).copyCount L`. -/
theorem card_edges_copyEdgeHypergraph_eq_copyCount {W : Type*} [Finite W]
    {L : SimpleGraph W} (hiso : ∀ w : W, ∃ v : W, L.Adj w v) (n : ℕ) :
    #(copyEdgeHypergraph L n).edges = (⊤ : SimpleGraph (Fin n)).copyCount L := by
  have h := card_edges_induce_copyEdgeHypergraph_eq_copyCount hiso
    (Finset.univ : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeFinset)
  rw [TauCeti.UniformHypergraph.induce_univ] at h
  have hmap : (Finset.univ : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeFinset).map
      (Function.Embedding.subtype _) = (⊤ : SimpleGraph (Fin n)).edgeFinset := by ext x; simp
  rwa [hmap, edgeSampleGraph_edgeFinset] at h

end CopyEdgeHypergraph

/-! ### 3. `2`-Density Codegree Bound and Dense-Balanced Supersaturation -/

section CodegreeAndSupersaturation

/-- **`2`-density codegree bound for `copyEdgeHypergraph`**: for a finite graph `L` with
`2 ≤ L.edgeSet.ncard`, every `n ≥ 1`, every `1 ≤ ℓ ≤ L.edgeSet.ncard`, and every `ℓ`-element
subset `T` of `E(K_n)`, the `ℓ`-codegree of `T` in `copyEdgeHypergraph L n` satisfies
`codegree(T) * (n.choose 2) ≤ |W|! * n ^ |W| * (n ^ (-(1 / L.twoDensity))) ^ (ℓ - 1)`. -/
theorem codegree_copyEdgeHypergraph_le {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL2 : 2 ≤ L.edgeSet.ncard) {n : ℕ} (hn : 1 ≤ n)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓr : ℓ ≤ L.edgeSet.ncard)
    {T : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeFinset} (hT : #T = ℓ) :
    ((copyEdgeHypergraph L n).codegree T : ℝ) * (n.choose 2 : ℝ) ≤
      ((Nat.card W).factorial : ℝ) * (n : ℝ) ^ Nat.card W *
        ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) := by
  cases nonempty_fintype W; classical
  set w : ℕ := Fintype.card W; rw [Nat.card_eq_fintype_card]
  have hm2_pos : 0 < L.twoDensity :=
    twoDensity_pos_of_edgeSet_nonempty (Set.nonempty_of_ncard_ne_zero (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hzero : (copyEdgeHypergraph L n).codegree T = 0
  · rw [hzero, Nat.cast_zero, zero_mul]; positivity
  have hpos : 0 < (copyEdgeHypergraph L n).codegree T := Nat.pos_of_ne_zero hzero
  rw [TauCeti.UniformHypergraph.codegree_def] at hpos ⊢
  obtain ⟨E₀, hE₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨hE₀_mem, hTE₀⟩ := Finset.mem_filter.mp hE₀
  obtain ⟨c₀, hE₀c⟩ := mem_edges_copyEdgeHypergraph_iff.mp hE₀_mem
  let VT : Finset (Fin n) := T.biUnion fun e ↦ e.1.toFinset; set vT : ℕ := #VT
  have hVT_range : ∀ c : Copy L (⊤ : SimpleGraph (Fin n)),
      (∀ e ∈ T, e.1 ∈ Sym2.map c '' L.edgeSet) → ∀ y ∈ VT, ∃ u : W, c u = y := fun c hc y hy ↦ by
    obtain ⟨e, heT, hye⟩ := Finset.mem_biUnion.mp hy; obtain ⟨e₀, -, heq⟩ := hc e heT
    induction e₀ using Sym2.ind with | _ u v =>
    have hmem : y ∈ s(c u, c v) := by
      have hy' : y ∈ e.1 := Sym2.mem_toFinset.mp hye; rwa [← heq] at hy'
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, rfl⟩
  have hcodeg_nat : #((copyEdgeHypergraph L n).edges.filter (T ⊆ ·)) ≤
    w.factorial * n ^ (w - vT) := by
    let S := (copyEdgeHypergraph L n).edges.filter (T ⊆ ·)
    have hpick : ∀ E : S, ∃ c : Copy L (⊤ : SimpleGraph (Fin n)),
        ∀ e : ↥(⊤ : SimpleGraph (Fin n)).edgeFinset, e ∈ E.1 ↔ e.1 ∈ Sym2.map c '' L.edgeSet :=
      fun E ↦ mem_edges_copyEdgeHypergraph_iff.mp (Finset.mem_filter.mp E.2).1
    let cOf : S → Copy L (⊤ : SimpleGraph (Fin n)) := fun E ↦ (hpick E).choose
    have hcOf_spec : ∀ E : S, ∀ e : ↥(⊤ : SimpleGraph (Fin n)).edgeFinset,
        e ∈ E.1 ↔ e.1 ∈ Sym2.map (cOf E) '' L.edgeSet := fun E ↦ (hpick E).choose_spec
    have hcOf_VT : ∀ E : S, ∀ y : VT, ∃ u : W, cOf E u = y.1 := fun E y ↦
      hVT_range (cOf E) (fun e heT ↦ (hcOf_spec E e).mp ((Finset.mem_filter.mp E.2).2 heT)) y.1 y.2
    let gOf : S → (VT ↪ W) := fun E ↦
      ⟨fun y ↦ (hcOf_VT E y).choose, fun y₁ y₂ hEq ↦ Subtype.ext <|
        (hcOf_VT E y₁).choose_spec.symm.trans
          ((congrArg (cOf E) hEq).trans (hcOf_VT E y₂).choose_spec)⟩
    let ψ : S → (Σ g : VT ↪ W, {x : W // x ∉ Set.range g} → Fin n) :=
      fun E ↦ ⟨gOf E, fun x ↦ cOf E x.1⟩
    have hψ_inj : Function.Injective ψ := fun E₁ E₂ hEq ↦ by
      rcases Sigma.mk.inj_iff.mp hEq with ⟨hg, hfun⟩
      have hheq : ∀ (g₁ g₂ : VT ↪ W) (f₁ : {x : W // x ∉ Set.range g₁} → Fin n)
          (f₂ : {x : W // x ∉ Set.range g₂} → Fin n), g₁ = g₂ → HEq f₁ f₂ →
          ∀ (x : W) (h₁ : x ∉ Set.range g₁) (h₂ : x ∉ Set.range g₂), f₁ ⟨x, h₁⟩ = f₂ ⟨x, h₂⟩ := by
        rintro g _ f₁ _ rfl h x h₁ _; cases eq_of_heq h; rfl
      have hc_eq : cOf E₁ = cOf E₂ := Copy.ext fun x ↦ by
        by_cases hx : x ∈ Set.range (gOf E₁)
        · obtain ⟨y, rfl⟩ := hx
          exact (hcOf_VT E₁ y).choose_spec.trans
            ((by rw [hg]; exact (hcOf_VT E₂ y).choose_spec) : cOf E₂ (gOf E₁ y) = y.1).symm
        · exact hheq (gOf E₁) (gOf E₂) _ _ hg hfun x hx (hg ▸ hx)
      exact Subtype.ext (by ext e; rw [hcOf_spec E₁ e, hcOf_spec E₂ e, hc_eq])
    have hle := Fintype.card_le_of_injective ψ hψ_inj
    rw [Fintype.card_coe, Fintype.card_sigma] at hle
    have hfib : ∀ g : VT ↪ W, Fintype.card ({x : W // x ∉ Set.range g} → Fin n) = n ^ (w - vT) :=
      fun g ↦ by
        rw [Fintype.card_fun, Fintype.card_fin]; congr 1
        have hcompl := Fintype.card_subtype_compl (fun x : W ↦ x ∈ Set.range g)
        have hrg : Fintype.card {x : W // x ∈ Set.range g} = vT :=
          (Fintype.card_congr (Equiv.ofInjective g g.injective)).symm.trans (Fintype.card_coe VT)
        rwa [hrg] at hcompl
    simp_rw [hfib] at hle
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_coe] at hle
    have hdesc_le : w.descFactorial vT ≤ w.factorial := by
      by_cases hvw : vT ≤ w
      · rw [Nat.descFactorial_eq_div hvw]; exact Nat.div_le_self _ _
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; exact Nat.zero_le _
    exact hle.trans (Nat.mul_le_mul_right _ hdesc_le)
  have hvT_le_w : vT ≤ w := by
    have hmem : ∀ y : VT, ∃ u : W, c₀ u = y.1 := fun y ↦
      hVT_range c₀ (fun e heT ↦ (hE₀c e).mp (hTE₀ heT)) y.1 y.2
    let f₀ : VT → W := fun y ↦ (hmem y).choose
    simpa [vT, w] using Fintype.card_le_of_injective f₀ fun y₁ y₂ hEq ↦ Subtype.ext <|
      (hmem y₁).choose_spec.symm.trans ((congrArg c₀ hEq).trans (hmem y₂).choose_spec)
  have hexp_ineq : ((ℓ : ℝ) - 1) / L.twoDensity ≤ (vT : ℝ) - 2 := by
    by_cases hℓ_eq : ℓ = 1
    · subst hℓ_eq; rw [Nat.cast_one, sub_self, zero_div]
      obtain ⟨e, heT⟩ := Finset.card_pos.mp (hT.symm ▸ Nat.zero_lt_one)
      have hcard_e : #e.1.toFinset = 2 := by
        rcases e with ⟨e_val, he_mem⟩; rw [mem_edgeFinset] at he_mem
        induction e_val using Sym2.ind with | _ u v =>
        rw [mem_edgeSet, top_adj] at he_mem
        simpa [Sym2.toFinset_mk_eq] using Finset.card_pair he_mem
      have h2_le : 2 ≤ vT := hcard_e ▸ Finset.card_le_card (Finset.subset_biUnion_of_mem
        (fun e : ↥(⊤ : SimpleGraph (Fin n)).edgeFinset ↦ e.1.toFinset) heT)
      linarith [show (2 : ℝ) ≤ (vT : ℝ) by exact_mod_cast h2_le]
    · have hℓ2 : 2 ≤ ℓ := by omega
      let K : L.Subgraph :=
        { verts := {u : W | c₀ u ∈ VT}
          Adj := fun u v ↦ L.Adj u v ∧ ∃ e ∈ T, e.1 = s(c₀ u, c₀ v)
          adj_sub := fun h ↦ h.1
          edge_vert := fun ⟨_, e, heT, heq⟩ ↦ Finset.mem_biUnion.mpr
            ⟨e, heT, Sym2.mem_toFinset.mpr (heq.symm ▸ Sym2.mem_mk_left _ _)⟩
          symm := ⟨fun _ _ ⟨huv, e, heT, heq⟩ ↦ ⟨huv.symm, e, heT, heq.trans Sym2.eq_swap⟩⟩ }
      have hK_verts : K.verts.ncard = vT := by
        have himg : c₀ '' K.verts = (VT : Set (Fin n)) := by
          ext y; constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hy; obtain ⟨u, hu⟩ := hVT_range c₀ (fun e heT ↦ (hE₀c e).mp (hTE₀ heT)) y hy
            exact ⟨u, show c₀ u ∈ VT from hu.symm ▸ hy, hu⟩
        have hnc := Set.ncard_image_of_injective K.verts c₀.injective
        change (c₀ '' K.verts).ncard = K.verts.ncard at hnc
        rw [← hnc, himg, Set.ncard_coe_finset]
      have hK_edges : K.edgeSet.ncard = ℓ := by
        have himg : Sym2.map c₀ '' K.edgeSet =
            ((T.map (Function.Embedding.subtype _) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
              := by
          ext x; constructor
          · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ u v =>
            rw [Subgraph.mem_edgeSet] at he₀; obtain ⟨_, e, heT, heq⟩ := he₀
            exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e, heT, heq⟩)
          · intro hx; obtain ⟨e, heT, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
            obtain ⟨e₀, he₀, heq⟩ :=
              (hE₀c e).mp (hTE₀ heT); induction e₀ using Sym2.ind with | _ u v =>
            rw [mem_edgeSet] at he₀; exact ⟨s(u, v), ⟨he₀, e, heT, heq.symm⟩, heq⟩
        have hnc := Set.ncard_image_of_injective K.edgeSet (Sym2.map.injective c₀.injective)
        change (Sym2.map c₀ '' K.edgeSet).ncard = K.edgeSet.ncard at hnc
        rw [← hnc, himg, Set.ncard_coe_finset, Finset.card_map, hT]
      have hK_v3 : 3 ≤ vT :=
        hK_verts ▸ Subgraph.three_le_ncard_verts_of_two_le_ncard_edgeSet K (hK_edges.symm ▸ hℓ2)
      have hv2_pos : (0 : ℝ) < (vT : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (vT : ℝ) := by exact_mod_cast hK_v3
        linarith
      have hratio : ((ℓ : ℝ) - 1) / ((vT : ℝ) - 2) ≤ L.twoDensity := by
        simpa [hK_edges, hK_verts] using le_twoDensity_of_subgraph K (hK_edges.symm ▸ hℓ2)
      rw [div_le_iff₀ hm2_pos]; linarith [(div_le_iff₀ hv2_pos).mp hratio]
  have hpow_bound : (n : ℝ) ^ (w - vT) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ w * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) := by
    have hlhs : (n : ℝ) ^ (w - vT) * (n : ℝ) ^ 2 = (n : ℝ) ^ (((w : ℝ) - (vT : ℝ)) + 2) := by
      rw [← Real.rpow_natCast (n : ℝ) (w - vT), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_add hn_pos, Nat.cast_sub hvT_le_w, Nat.cast_ofNat]
    have hrhs : (n : ℝ) ^ w * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) =
        (n : ℝ) ^ ((w : ℝ) - ((ℓ : ℝ) - 1) / L.twoDensity) := by
      rw [← Real.rpow_natCast (n : ℝ) w,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / L.twoDensity))) (ℓ - 1),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos, Nat.cast_sub hℓ1, Nat.cast_one]
      congr 1; ring
    rw [hlhs, hrhs]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  calc
    (#((copyEdgeHypergraph L n).edges.filter (T ⊆ ·)) : ℝ) * (n.choose 2 : ℝ)
      ≤ ((w.factorial : ℝ) * (n : ℝ) ^ (w - vT)) * (n : ℝ) ^ 2 :=
        mul_le_mul (by exact_mod_cast hcodeg_nat) (choose_two_le_sq_real n) (Nat.cast_nonneg _)
          (by positivity)
    _ = (w.factorial : ℝ) * ((n : ℝ) ^ (w - vT) * (n : ℝ) ^ 2) := by ring
    _ ≤ (w.factorial : ℝ) * ((n : ℝ) ^ w * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1)) :=
        mul_le_mul_of_nonneg_left hpow_bound (by positivity)
    _ = (w.factorial : ℝ) * (n : ℝ) ^ w * ((n : ℝ) ^ (-(1 / L.twoDensity))) ^ (ℓ - 1) := by ring

/-- **Dense-balanced supersaturation of `copyEdgeHypergraph`**: for every finite graph `L` with
`2 ≤ L.edgeSet.ncard` and no isolated vertices, and every `ε > 0`, there exist `c₀ > 0` and
`K ≥ 1` such that `copyEdgeHypergraph L n` is eventually
`(1 - 1 / (χ(L) - 1) + ε, c₀, K, n ^ (-(1 / L.twoDensity)))`-dense-balanced supersaturated. -/
theorem eventually_isDenseBalancedSupersaturated_copyEdgeHypergraph {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL2 : 2 ≤ L.edgeSet.ncard) (hiso : ∀ w : W, ∃ v : W, L.Adj w v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 1 ≤ K ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        PaperLib.UniformHypergraph.IsDenseBalancedSupersaturated (copyEdgeHypergraph L n)
          (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) c₀ K
          ((n : ℝ) ^ (-(1 / L.twoDensity))) := by
  cases nonempty_fintype W
  set w : ℕ := Fintype.card W
  have hL_ne : L.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨δ_ES, hδ_ES, hES_ev⟩ := exists_copyCount_ge_of_edgeCard_ge hL_ne hε
  let K : ℝ := max 1 ((w.factorial : ℝ) / δ_ES)
  refine ⟨δ_ES, K, hδ_ES, le_max_left _ _, ?_⟩
  filter_upwards [hES_ev, Filter.eventually_ge_atTop 1] with n hES hn1
  rw [PaperLib.UniformHypergraph.isDenseBalancedSupersaturated_iff]
  intro U hU
  set A : Finset (Sym2 (Fin n)) := U.map (Function.Embedding.subtype _)
  have hA_sub : A ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := fun x hx ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx; exact e.2
  have hcard_V : Fintype.card ↥(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
    rw [Fintype.card_coe, card_edgeFinset_top_fin]
  have hGU_edges : (edgeSampleGraph A).edgeSet.ncard = #U := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, edgeFinset_edgeSampleGraph_eq hA_sub,
      Finset.card_map]
  have hHU_lower : δ_ES * (n : ℝ) ^ w ≤ (#((copyEdgeHypergraph L n).induce U).edges : ℝ) := by
    rw [card_edges_induce_copyEdgeHypergraph_eq_copyCount hiso U]
    simpa [w, Nat.card_eq_fintype_card] using
      hES (edgeSampleGraph A) (by rw [hGU_edges]; rw [hcard_V] at hU; exact hU.le)
  have hH_upper : (#(copyEdgeHypergraph L n).edges : ℝ) ≤ (n : ℝ) ^ w := by
    rw [card_edges_copyEdgeHypergraph_eq_copyCount hiso n]
    exact_mod_cast (copyCount_le_labelledCopyCount (G := (⊤ : SimpleGraph (Fin n))) (H := L)).trans
      ((card_labelledCopyCount_top_fin L n).le.trans (Nat.descFactorial_le_pow n w))
  refine ⟨(copyEdgeHypergraph L n).induce U, Subset.rfl,
    (mul_le_mul_of_nonneg_left hH_upper hδ_ES.le).trans hHU_lower, ?_⟩
  rw [TauCeti.UniformHypergraph.isCodegreeBounded_iff]; intro ℓ hℓ1 hℓr T hT; rw [hcard_V]
  have hcodeg_mono : ((copyEdgeHypergraph L n).induce U).codegree T ≤
      (copyEdgeHypergraph L n).codegree T := by
    rw [TauCeti.UniformHypergraph.codegree_def, TauCeti.UniformHypergraph.codegree_def]
    exact Finset.card_le_card fun E hE ↦ Finset.mem_filter.mpr
      ⟨(TauCeti.UniformHypergraph.mem_induce_edges_iff.mp (Finset.mem_filter.mp hE).1).1,
        (Finset.mem_filter.mp hE).2⟩
  have hcodeg_le := codegree_copyEdgeHypergraph_le hL2 hn1 hℓ1 hℓr hT
  rw [Nat.card_eq_fintype_card] at hcodeg_le
  set τ : ℝ := (n : ℝ) ^ (-(1 / L.twoDensity))
  have hτ_nn : 0 ≤ τ := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hfac_eq : ((Fintype.card W).factorial : ℝ) * (n : ℝ) ^ Fintype.card W * τ ^ (ℓ - 1) =
      ((w.factorial : ℝ) / δ_ES) * τ ^ (ℓ - 1) * (δ_ES * (n : ℝ) ^ w) := by
    dsimp [w]; field_simp [hδ_ES.ne']
  calc
    ((((copyEdgeHypergraph L n).induce U).codegree T : ℝ)) * (n.choose 2 : ℝ)
      ≤ ((copyEdgeHypergraph L n).codegree T : ℝ) * (n.choose 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcodeg_mono) (Nat.cast_nonneg _)
    _ ≤ ((w.factorial : ℝ) / δ_ES) * τ ^ (ℓ - 1) * (δ_ES * (n : ℝ) ^ w) :=
        hcodeg_le.trans_eq hfac_eq
    _ ≤ K * τ ^ (ℓ - 1) * (#((copyEdgeHypergraph L n).induce U).edges : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hτ_nn _))
          hHU_lower (by positivity) (by positivity)

end CodegreeAndSupersaturation

/-! ### 4. Conlon–Gowers–Schacht Supersaturated Random Turán Theorem -/

section SupersaturatedRandomTuran

private lemma tendsto_bernoulliWeight_supersaturated_random_turan_noIsolated
    {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL2 : 2 ≤ L.edgeSet.ncard) (hiso : ∀ w : W, ∃ v : W, L.Adj w v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
        Filter.Tendsto (fun n : ℕ ↦ p n * (n : ℝ) ^ (1 / L.twoDensity))
          Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦
            ∑ A ∈ @Finset.filter _ (fun A ↦ ∃ G' : SimpleGraph (Fin n), G' ≤ edgeSampleGraph A ∧
                (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                  p n * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) ∧
                (G'.copyCount L : ℝ) <
                  δ * (n : ℝ) ^ Nat.card W * (p n) ^ L.edgeSet.ncard)
              (Classical.decPred _) (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
            Finset.bernoulliWeight (p n) (⊤ : SimpleGraph (Fin n)).edgeFinset A)
          Filter.atTop (nhds 0) := by
  cases nonempty_fintype W; classical
  set w : ℕ := Fintype.card W
  have hL_ne : L.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hm2_ge : 1 / 2 ≤ L.twoDensity := one_half_le_twoDensity_of_edgeSet_nonempty hL_ne
  have hm2_pos : 0 < L.twoDensity := twoDensity_pos_of_edgeSet_nonempty hL_ne
  have hchr_ge2 : 2 ≤ L.chromaticNumber.toNat := by
    obtain ⟨e₀, he₀⟩ := hL_ne; induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have hne : L.chromaticNumber ≠ ⊤ :=
      ((chromaticNumber_le_card (G := L)).trans_lt (ENat.natCast_lt_top _)).ne
    exact Nat.cast_le (α := ℕ∞).mp ((two_le_chromaticNumber_of_adj (L.mem_edgeSet.mp he₀)).trans_eq
      (ENat.natCast_toNat_eq_self.mpr hne).symm)
  set χm1 : ℝ := (L.chromaticNumber.toNat : ℝ) - 1
  have hχm1_ge1 : (1 : ℝ) ≤ χm1 := by
    have : (2 : ℝ) ≤ (L.chromaticNumber.toNat : ℝ) := by exact_mod_cast hchr_ge2
    dsimp [χm1]; linarith
  have hχm1_pos : 0 < χm1 := by linarith
  let ε' : ℝ := min ε (1 / (2 * χm1))
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / (2 * χm1) := min_le_right _ _
  let α₀ : ℝ := 1 - 1 / χm1 + ε' / 2
  let γ : ℝ := ε' / 2
  have hα0_pos : 0 < α₀ := by
    have : 1 / χm1 ≤ 1 := div_le_one_of_le₀ hχm1_ge1 hχm1_pos.le
    dsimp [α₀]; linarith
  have hγ_pos : 0 < γ := by positivity
  have hγα : γ < 1 - α₀ := by
    have h2 : 2 * (1 / (2 * χm1)) = 1 / χm1 := by field_simp [hχm1_pos.ne']
    have : (0 : ℝ) < 1 / (2 * χm1) := by positivity
    dsimp [α₀, γ]; linarith
  obtain ⟨c₀, K, hc₀, hK, hDBS_ev⟩ :=
    eventually_isDenseBalancedSupersaturated_copyEdgeHypergraph hL2 hiso
      (show 0 < ε' / 2 by positivity)
  obtain ⟨C, δ_H, hC, hδ_H, htrans⟩ :=
    PaperLib.UniformHypergraph.largeFewEdgesProb_le.{0} hL2 hα0_pos hc₀ hK hγ_pos hγα
  have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
  let δ : ℝ := δ_H / ((2 : ℝ) ^ w * (w.factorial : ℝ))
  refine ⟨δ, by positivity, fun p hp hp_thr ↦ ?_⟩
  have hexp_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(γ ^ 2 / 12) * p n * (n.choose 2 : ℝ)))
        Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hp_choose : Filter.Tendsto (fun n : ℕ ↦ p n * (n.choose 2 : ℝ))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hp_thr)
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
      have hexp_le2 : 1 / L.twoDensity ≤ 2 := by rw [div_le_iff₀ hm2_pos]; linarith
      have hrpow_le : (n : ℝ) ^ (1 / L.twoDensity) ≤ (n : ℝ) ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le2).trans_eq
          (by norm_cast)
      linarith [mul_le_mul_of_nonneg_left hrpow_le (hp n).1,
        mul_le_mul_of_nonneg_left (sq_le_four_mul_choose_two hn2) (hp n).1]
    exact (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_neg_of_pos (by positivity : (0 : ℝ) < γ ^ 2 / 12)) hp_choose).congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
    (Filter.Eventually.of_forall fun n ↦ Finset.sum_nonneg fun A _ ↦
      Finset.bernoulliWeight_nonneg (hp n).1 (hp n).2 _ A) ?_
  filter_upwards [hDBS_ev, Filter.tendsto_atTop.mp hp_thr (max C 1),
    Filter.eventually_ge_atTop (max (2 * w) 2)] with n hDBS hCp hn_ge
  have hn_2w : 2 * w ≤ n := (le_max_left _ _).trans hn_ge
  have hn1 : 1 ≤ n := by have := (le_max_right (2 * w) 2).trans hn_ge; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set E_n : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  set H := copyEdgeHypergraph L n; set τ : ℝ := (n : ℝ) ^ (-(1 / L.twoDensity))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hn_pos _
  have hτ_le1 : τ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (neg_nonpos.mpr (by positivity))
  have hrpow_pos : 0 < (n : ℝ) ^ (1 / L.twoDensity) := Real.rpow_pos_of_pos hn_pos _
  have hpn_pos : 0 < p n := by
    by_contra hle; push Not at hle
    linarith [(le_max_right C 1).trans hCp, mul_nonpos_of_nonpos_of_nonneg hle hrpow_pos.le]
  have hCτ_le_p : C * τ ≤ p n := by
    have hmul : τ * (n : ℝ) ^ (1 / L.twoDensity) = 1 := by
      dsimp [τ]; rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    nlinarith [mul_le_mul_of_nonneg_left ((le_max_left C 1).trans hCp) hτ_pos.le]
  have hH_edges_lower : (n : ℝ) ^ w ≤ (2 : ℝ) ^ w * (w.factorial : ℝ) * (#H.edges : ℝ) := by
    rw [card_edges_copyEdgeHypergraph_eq_copyCount hiso n]
    have hnat : n ^ w ≤ 2 ^ w * (w.factorial * (⊤ : SimpleGraph (Fin n)).copyCount L) :=
      (by simpa using pow_le_two_pow_mul_descFactorial_sub (a := 0) (by omega : 2 * (0 + w) ≤ n) :
        n ^ w ≤ 2 ^ w * n.descFactorial w).trans <|
        (by rw [card_labelledCopyCount_top_fin] : _ = _).le.trans
          (Nat.mul_le_mul_left _ (labelledCopyCount_le_factorial_mul_copyCount _ L))
    simpa [mul_assoc] using (Nat.cast_le (α := ℝ).mpr hnat)
  have hH_ne : H.edges.Nonempty := Finset.card_pos.mp <| by
    have : (0 : ℝ) < (#H.edges : ℝ) := by
      nlinarith [pow_pos hn_pos w, show (0 : ℝ) < (2 : ℝ) ^ w * (w.factorial : ℝ) by positivity]
    exact_mod_cast this
  have hcard_V : Fintype.card ↥E_n = n.choose 2 := by rw [Fintype.card_coe, card_edgeFinset_top_fin]
  set P : Finset (Sym2 (Fin n)) → Prop := fun A ↦ ∃ G' : SimpleGraph (Fin n),
    G' ≤ edgeSampleGraph A ∧
    (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * p n * (n.choose 2 : ℝ) ≤
      (G'.edgeSet.ncard : ℝ) ∧
    (G'.copyCount L : ℝ) < δ * (n : ℝ) ^ Nat.card W * (p n) ^ L.edgeSet.ncard
  have hsum_le_prob :
      (∑ A ∈ E_n.powerset.filter P, Finset.bernoulliWeight (p n) E_n A) ≤
        PaperLib.UniformHypergraph.largeFewEdgesProb H (p n) (α₀ + γ) δ_H := by
    rw [PaperLib.UniformHypergraph.largeFewEdgesProb_def]
    let badA := E_n.powerset.filter P
    let badV := (Finset.univ : Finset ↥E_n).powerset.filter fun Vp ↦ ∃ I : Finset ↥E_n,
      I ⊆ Vp ∧ (α₀ + γ) * p n * (Fintype.card ↥E_n : ℝ) ≤ (#I : ℝ) ∧
      (#(H.induce I).edges : ℝ) ≤ δ_H * (p n) ^ L.edgeSet.ncard * (#H.edges : ℝ)
    change ∑ A ∈ badA, Finset.bernoulliWeight (p n) E_n A ≤
      ∑ Vp ∈ badV, Finset.bernoulliWeight (p n) Finset.univ Vp
    let emb : Finset ↥E_n ↪ Finset (Sym2 (Fin n)) :=
      ⟨fun Vp ↦ Vp.map (Function.Embedding.subtype _), fun _ _ hEq ↦ by
        ext e; simpa using congrArg (fun S ↦ e.1 ∈ S) hEq⟩
    have hbij : ∑ A ∈ badA, Finset.bernoulliWeight (p n) E_n A =
        ∑ Vp ∈ (Finset.univ : Finset ↥E_n).powerset.filter (fun Vp ↦ emb Vp ∈ badA),
          Finset.bernoulliWeight (p n) Finset.univ Vp := by
      symm
      refine Finset.sum_bij (fun Vp _ ↦ emb Vp) (fun _ hVp ↦ (Finset.mem_filter.mp hVp).2)
        (fun _ _ _ _ h ↦ emb.injective h) (fun A hA ↦ ?_)
        (fun Vp _ ↦ bernoulliWeight_subtype_eq (p n) E_n Vp)
      have hAE : A ⊆ E_n := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      let Vp : Finset ↥E_n := A.subtype (· ∈ E_n)
      have hemp : emb Vp = A := by
        ext x; change x ∈ Vp.map (Function.Embedding.subtype _) ↔ x ∈ A
        simp only [Finset.mem_map, Vp, Finset.mem_subtype, Function.Embedding.coe_subtype]
        exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hAE hx⟩, hx, rfl⟩⟩
      exact ⟨Vp, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hemp.symm ▸ hA⟩, hemp⟩
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun Vp hVp ↦ ?_)
      fun Vp _ _ ↦ Finset.bernoulliWeight_nonneg (hp n).1 (hp n).2 _ Vp
    obtain ⟨hVp_pow, hA_bad⟩ := Finset.mem_filter.mp hVp
    obtain ⟨hA_pow, G', hG'le, hG'edges, hG'copy⟩ := Finset.mem_filter.mp hA_bad
    have hG'subA : G'.edgeFinset ⊆ emb Vp := fun e he ↦ by
      rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he; exact (edgeSampleGraph_adj.mp (hG'le he)).1
    have hG'subE : G'.edgeFinset ⊆ E_n := hG'subA.trans (Finset.mem_powerset.mp hA_pow)
    let I : Finset ↥E_n := G'.edgeFinset.subtype (· ∈ E_n)
    have hI_map : I.map (Function.Embedding.subtype _) = G'.edgeFinset := by
      ext x; simp only [I, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hG'subE hx⟩, hx, rfl⟩⟩
    have hI_sub : I ⊆ Vp := fun e he ↦ by
      obtain ⟨e', he'Vp, hEq⟩ := Finset.mem_map.mp (hG'subA (Finset.mem_subtype.mp he))
      exact Subtype.ext hEq ▸ he'Vp
    have hI_card : #I = G'.edgeSet.ncard := by
      rw [← Finset.card_map (Function.Embedding.subtype _), hI_map, ← Set.ncard_coe_finset,
        coe_edgeFinset]
    have hI_size : (α₀ + γ) * p n * (Fintype.card ↥E_n : ℝ) ≤ (#I : ℝ) := by
      rw [hcard_V, hI_card]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [α₀, γ, χm1]; linarith) (hp n).1) (Nat.cast_nonneg _)).trans hG'edges
    have hI_edges : (#(H.induce I).edges : ℝ) ≤ δ_H * (p n) ^ L.edgeSet.ncard * (#H.edges : ℝ) := by
      rw [card_edges_induce_copyEdgeHypergraph_eq_copyCount hiso I, hI_map,
        edgeSampleGraph_edgeFinset]
      rw [Nat.card_eq_fintype_card] at hG'copy
      have hδ_mul : δ * (n : ℝ) ^ w ≤ δ_H * (#H.edges : ℝ) := by
        have hden : (0 : ℝ) < (2 : ℝ) ^ w * (w.factorial : ℝ) := by positivity
        rw [show δ * (n : ℝ) ^ w = δ_H * ((n : ℝ) ^ w / ((2 : ℝ) ^ w * (w.factorial : ℝ))) by
          dsimp [δ]; ring]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hden).mpr (by linarith)) hδ_H.le
      calc
        (G'.copyCount L : ℝ) ≤ δ * (n : ℝ) ^ w * (p n) ^ L.edgeSet.ncard := hG'copy.le
        _ ≤ (δ_H * (#H.edges : ℝ)) * (p n) ^ L.edgeSet.ncard :=
            mul_le_mul_of_nonneg_right hδ_mul (pow_nonneg (hp n).1 _)
        _ = δ_H * (p n) ^ L.edgeSet.ncard * (#H.edges : ℝ) := by ring
    exact Finset.mem_filter.mpr ⟨hVp_pow, I, hI_sub, hI_size, hI_edges⟩
  have htrans_n := htrans H hH_ne hτ_pos hτ_le1 hDBS hpn_pos (hp n).2 hCτ_le_p
  rw [hcard_V] at htrans_n
  have hfilter_eq : @Finset.filter _ P (Classical.decPred P) E_n.powerset = E_n.powerset.filter P :=
    Finset.filter_congr_decidable _ _ _
  change (∑ A ∈ @Finset.filter _ P (Classical.decPred P) E_n.powerset,
    Finset.bernoulliWeight (p n) E_n A) ≤ _
  rw [hfilter_eq]; exact hsum_le_prob.trans htrans_n

private lemma edgeSet_ncard_le_labelledCopyCount_of_ncard_eq_one {W : Type*} [Finite W]
    {L : SimpleGraph W} (h1 : L.edgeSet.ncard = 1) {n : ℕ} (G' : SimpleGraph (Fin n)) :
    G'.edgeSet.ncard ≤ Nat.card (Copy (L.induce L.support) G') := by
  cases nonempty_fintype W; classical
  obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp h1
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
  have hadj₀ : L.Adj u₀ v₀ := by rw [← L.mem_edgeSet, he₀]; exact Set.mem_singleton _
  have hne₀ : u₀ ≠ v₀ := L.ne_of_adj hadj₀
  have hsup : ∀ x : W, x ∈ L.support ↔ x = u₀ ∨ x = v₀ := fun x ↦ by
    constructor
    · rintro ⟨y, hxy⟩
      have hmem : s(x, y) ∈ L.edgeSet := L.mem_edgeSet.mpr hxy
      rw [he₀, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨v₀, hadj₀⟩
      · exact ⟨u₀, hadj₀.symm⟩
  have hpair : ∀ e : G'.edgeFinset, ∃ p : Fin n × Fin n, e.1 = s(p.1, p.2) ∧ G'.Adj p.1 p.2 := by
    rintro ⟨e_val, he⟩; rw [mem_edgeFinset] at he
    induction e_val using Sym2.ind with | _ u v => exact ⟨(u, v), rfl, G'.mem_edgeSet.mp he⟩
  let fstOf (e : G'.edgeFinset) : Fin n := (hpair e).choose.1
  let sndOf (e : G'.edgeFinset) : Fin n := (hpair e).choose.2
  have hspec : ∀ e : G'.edgeFinset, e.1 = s(fstOf e, sndOf e) ∧ G'.Adj (fstOf e) (sndOf e) :=
    fun e ↦ (hpair e).choose_spec
  let pick : G'.edgeFinset → Copy (L.induce L.support) G' := fun e ↦
    let f : L.support → Fin n := fun x ↦ if x.1 = u₀ then fstOf e else sndOf e
    have hf_hom : ∀ {x y : L.support}, (L.induce L.support).Adj x y → G'.Adj (f x) (f y) := by
      intro x y hxy; have hmem : s(x.1, y.1) ∈ L.edgeSet := L.mem_edgeSet.mpr hxy
      rw [he₀, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · dsimp only [f]; rw [hx, hy]; simp only [↓reduceIte, hne₀.symm]; exact (hspec e).2
      · dsimp only [f]; rw [hx, hy]; simp only [↓reduceIte, hne₀.symm]; exact (hspec e).2.symm
    have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
      rcases (hsup x.1).mp x.2 with hx | hx <;> rcases (hsup y.1).mp y.2 with hy | hy
      · exact hx.trans hy.symm
      · simp only [f, hx, hy, hne₀.symm,
        ↓reduceIte] at hxy; exact (G'.ne_of_adj (hspec e).2 hxy).elim
      · simp only [f, hx, hy, hne₀.symm, ↓reduceIte] at hxy
        exact (G'.ne_of_adj (hspec e).2 hxy.symm).elim
      · exact hx.trans hy.symm
    ⟨⟨f, hf_hom⟩, hf_inj⟩
  have hpick_inj : Function.Injective pick := fun e₁ e₂ hEq ↦ Subtype.ext <| by
    have hu : fstOf e₁ = fstOf e₂ := by
      have h := congrArg (fun c : Copy (L.induce L.support) G' ↦ c ⟨u₀, ⟨v₀, hadj₀⟩⟩) hEq
      change (if u₀ = u₀ then fstOf e₁ else sndOf e₁) = (if u₀ =
        u₀ then fstOf e₂ else sndOf e₂) at h
      simpa using h
    have hv : sndOf e₁ = sndOf e₂ := by
      have h := congrArg (fun c : Copy (L.induce L.support) G' ↦ c ⟨v₀, ⟨u₀, hadj₀.symm⟩⟩) hEq
      change (if v₀ = u₀ then fstOf e₁ else sndOf e₁) = (if v₀ =
        u₀ then fstOf e₂ else sndOf e₂) at h
      simpa [hne₀.symm] using h
    rw [(hspec e₁).1, (hspec e₂).1, hu, hv]
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  exact (Fintype.card_coe G'.edgeFinset).symm.trans_le (Fintype.card_le_of_injective pick hpick_inj)

private lemma copyCount_induce_support_mul_descFactorial_le {W : Type*} [Fintype W]
    (L : SimpleGraph W) {n : ℕ} (G' : SimpleGraph (Fin n)) :
    G'.copyCount (L.induce L.support) *
      (n - Nat.card L.support).descFactorial (Fintype.card W - Nat.card L.support) ≤
      (Fintype.card W).factorial * G'.copyCount L := by
  classical
  have h1 := copyCount_le_labelledCopyCount (G := G') (H := L.induce L.support)
  rw [labelledCopyCount_eq_natCard] at h1
  have h2 := labelledCopyCount_induce_support_mul_descFactorial L G'
  have h3 := labelledCopyCount_le_factorial_mul_copyCount G' L
  rw [labelledCopyCount_eq_natCard] at h3
  exact (Nat.mul_le_mul_right _ h1).trans (h2.trans h3)

/-- **Conlon–Gowers–Schacht Supersaturated Random Turán Theorem**: for every finite graph `L` with
nonempty edge set and every `ε > 0`, there exists `δ > 0` such that for every sequence
`p : ℕ → ℝ` with `0 ≤ p n ≤ 1` satisfying `p n * n ^ (1 / L.twoDensity) → +∞`, the Bernoulli
probability that `edgeSampleGraph A` contains a subgraph `G'` with at least
`(1 - 1 / (χ(L) - 1) + ε) * p n * (n.choose 2)` edges yet strictly fewer than
`δ * n ^ |W| * (p n) ^ e(L)` unlabelled copies of `L` tends to `0` as `n → ∞`. -/
theorem tendsto_bernoulliWeight_supersaturated_random_turan {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL : L.edgeSet.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
        Filter.Tendsto (fun n : ℕ ↦ p n * (n : ℝ) ^ (1 / L.twoDensity))
          Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦
            ∑ A ∈ @Finset.filter _ (fun A ↦ ∃ G' : SimpleGraph (Fin n), G' ≤ edgeSampleGraph A ∧
                (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                  p n * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) ∧
                (G'.copyCount L : ℝ) <
                  δ * (n : ℝ) ^ Nat.card W * (p n) ^ L.edgeSet.ncard)
              (Classical.decPred _) (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
            Finset.bernoulliWeight (p n) (⊤ : SimpleGraph (Fin n)).edgeFinset A)
          Filter.atTop (nhds 0) := by
  cases nonempty_fintype W; classical
  set w : ℕ := Fintype.card W
  have hL_pos : 0 < L.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hL
  by_cases h1 : L.edgeSet.ncard = 1
  · obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp h1; induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have hadj₀ : L.Adj u₀ v₀ := by rw [← L.mem_edgeSet, he₀]; exact Set.mem_singleton _
    have hne₀ : u₀ ≠ v₀ := L.ne_of_adj hadj₀
    have hsup_eq : L.support = ({u₀, v₀} : Set W) := by
      ext x; constructor
      · rintro ⟨y, hxy⟩; have hmem := L.mem_edgeSet.mpr hxy
        rw [he₀, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨v₀, hadj₀⟩
        · exact ⟨u₀, hadj₀.symm⟩
    have hsup_card : Nat.card L.support = 2 := by
      rw [Nat.card_coe_set_eq, hsup_eq, Set.ncard_pair hne₀]
    have hw2 : 2 ≤ w := by
      have : Nat.card L.support ≤ w := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
      omega
    have hcol2 : L.Colorable 2 := ⟨Coloring.mk (fun x ↦ if x = u₀ then 0 else 1) fun hxy ↦ by
      have hmem := L.mem_edgeSet.mpr hxy; rw [he₀, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne₀.symm]⟩
    have hchr_toNat : (L.chromaticNumber.toNat : ℝ) = 2 := by
      rw [le_antisymm hcol2.chromaticNumber_le (two_le_chromaticNumber_of_adj hadj₀)]; norm_num
    have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
    let δ : ℝ := ε / (4 * (2 : ℝ) ^ (w - 2) * (w.factorial : ℝ))
    refine ⟨δ, by positivity, fun p hp _ ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (2 * w)] with n hn
    symm; refine Finset.sum_eq_zero fun A hA ↦ False.elim ?_
    obtain ⟨_, G', _, hedge, hcopy⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA
    rw [hchr_toNat] at hedge
    have hedge_sq : (ε / 4) * p n * (n : ℝ) ^ 2 ≤ (G'.edgeSet.ncard : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left (sq_le_four_mul_choose_two (by omega : 2 ≤ n))
        (mul_nonneg (show (0 : ℝ) ≤ ε / 4 by positivity) (hp n).1)]
    have hlab := labelledCopyCount_induce_support_mul_descFactorial L G'; rw [hsup_card] at hlab
    have hfac := labelledCopyCount_le_factorial_mul_copyCount G' L
    rw [labelledCopyCount_eq_natCard] at hfac
    have hcopy_real : (G'.edgeSet.ncard : ℝ) * ((n - 2).descFactorial (w - 2) : ℝ) ≤
        (w.factorial : ℝ) * (G'.copyCount L : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right _
        (edgeSet_ncard_le_labelledCopyCount_of_ncard_eq_one h1 G')).trans (hlab.trans hfac)
    have hdesc_real : (n : ℝ) ^ (w - 2) ≤
        (2 : ℝ) ^ (w - 2) * ((n - 2).descFactorial (w - 2) : ℝ) := by
      exact_mod_cast pow_le_two_pow_mul_descFactorial_sub (by omega : 2 * (2 + (w - 2)) ≤ n)
    have hpow_w : (n : ℝ) ^ w = (n : ℝ) ^ 2 * (n : ℝ) ^ (w - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hw2]
    rw [Nat.card_eq_fintype_card, h1, pow_one] at hcopy
    have hden : (0 : ℝ) < 4 * (2 : ℝ) ^ (w - 2) * (w.factorial : ℝ) := by positivity
    have hge : δ * (n : ℝ) ^ w * p n ≤ (G'.copyCount L : ℝ) := le_of_mul_le_mul_left (calc
      (4 * (2 : ℝ) ^ (w - 2) * (w.factorial : ℝ)) * (δ * (n : ℝ) ^ w * p n)
        = 4 * ((ε / 4) * p n * (n : ℝ) ^ 2) * (n : ℝ) ^ (w - 2) := by
            dsimp [δ]; rw [hpow_w]; field_simp [hden.ne']
      _ ≤ 4 * (G'.edgeSet.ncard : ℝ) *
            ((2 : ℝ) ^ (w - 2) * ((n - 2).descFactorial (w - 2) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hedge_sq (by norm_num)) hdesc_real
              (by positivity) (by positivity)
      _ ≤ 4 * (2 : ℝ) ^ (w - 2) * ((w.factorial : ℝ) * (G'.copyCount L : ℝ)) := by
            rw [show 4 * (G'.edgeSet.ncard : ℝ) *
              ((2 : ℝ) ^ (w - 2) * ((n - 2).descFactorial (w - 2) : ℝ)) =
              4 * (2 : ℝ) ^ (w - 2) *
                ((G'.edgeSet.ncard : ℝ) * ((n - 2).descFactorial (w - 2) : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_left hcopy_real (by positivity)
      _ = (4 * (2 : ℝ) ^ (w - 2) * (w.factorial : ℝ)) * (G'.copyCount L : ℝ) := by ring) hden
    linarith
  · have hL2 : 2 ≤ L.edgeSet.ncard := by omega
    let L₀ : SimpleGraph L.support := L.induce L.support
    have hL₀_e : L₀.edgeSet.ncard = L.edgeSet.ncard := edgeSet_ncard_induce_support L
    have hL₀_chr : L₀.chromaticNumber = L.chromaticNumber := chromaticNumber_induce_support hL
    have hL₀_m2 : L₀.twoDensity = L.twoDensity := twoDensity_induce_support L
    obtain ⟨δ₀, hδ₀, hmain₀⟩ := tendsto_bernoulliWeight_supersaturated_random_turan_noIsolated
      (hL₀_e.symm ▸ hL2) (fun ⟨u, ⟨v, huv⟩⟩ ↦ ⟨⟨v, ⟨u, huv.symm⟩⟩, huv⟩) hε
    set w₀ : ℕ := Nat.card L.support
    have hw₀_le : w₀ ≤ w := by
      change Nat.card L.support ≤ Fintype.card W
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
    have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
    let δ : ℝ := δ₀ / ((2 : ℝ) ^ (w - w₀) * (w.factorial : ℝ))
    refine ⟨δ, by positivity, fun p hp hp_thr ↦ ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hmain₀ p hp (hL₀_m2.symm ▸ hp_thr)) (Filter.Eventually.of_forall fun n ↦
        Finset.sum_nonneg fun A _ ↦ Finset.bernoulliWeight_nonneg (hp n).1 (hp n).2 _ A) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * w)] with n hn
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_)
      fun A _ _ ↦ Finset.bernoulliWeight_nonneg (hp n).1 (hp n).2 _ A
    obtain ⟨hApow, G', hG'le, hG'edges, hG'copy⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨hApow, G', hG'le, hL₀_chr.symm ▸ hG'edges, ?_⟩
    by_contra hge₀; push Not at hge₀; rw [hL₀_e] at hge₀; rw [Nat.card_eq_fintype_card] at hG'copy
    have hdesc_real : (n : ℝ) ^ (w - w₀) ≤
        (2 : ℝ) ^ (w - w₀) * ((n - w₀).descFactorial (w - w₀) : ℝ) := by
      exact_mod_cast pow_le_two_pow_mul_descFactorial_sub (by omega : 2 * (w₀ + (w - w₀)) ≤ n)
    have hcopy_real : (G'.copyCount L₀ : ℝ) * ((n - w₀).descFactorial (w - w₀) : ℝ) ≤
        (w.factorial : ℝ) * (G'.copyCount L : ℝ) := by
      exact_mod_cast copyCount_induce_support_mul_descFactorial_le L G'
    have hpow_w : (n : ℝ) ^ w = (n : ℝ) ^ w₀ * (n : ℝ) ^ (w - w₀) := by
      rw [← pow_add, Nat.add_sub_of_le hw₀_le]
    have hden : (0 : ℝ) < (2 : ℝ) ^ (w - w₀) * (w.factorial : ℝ) := by positivity
    have hle : δ * (n : ℝ) ^ w * (p n) ^ L.edgeSet.ncard ≤ (G'.copyCount L : ℝ) :=
      le_of_mul_le_mul_left (calc
        ((2 : ℝ) ^ (w - w₀) * (w.factorial : ℝ)) * (δ * (n : ℝ) ^ w * (p n) ^ L.edgeSet.ncard)
          = (δ₀ * (n : ℝ) ^ w₀ * (p n) ^ L.edgeSet.ncard) * (n : ℝ) ^ (w - w₀) := by
              dsimp [δ]; rw [hpow_w]; field_simp [hden.ne']
        _ ≤ (G'.copyCount L₀ : ℝ) * ((2 : ℝ) ^ (w - w₀) * ((n - w₀).descFactorial (w - w₀) : ℝ)) :=
              mul_le_mul hge₀ hdesc_real (by positivity) (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ (w - w₀) * ((G'.copyCount L₀ : ℝ) * ((n - w₀).descFactorial (w - w₀) : ℝ)) :=
              by ring
        _ ≤ (2 : ℝ) ^ (w - w₀) * ((w.factorial : ℝ) * (G'.copyCount L : ℝ)) :=
              mul_le_mul_of_nonneg_left hcopy_real (by positivity)
        _ = ((2 : ℝ) ^ (w - w₀) * (w.factorial : ℝ)) * (G'.copyCount L : ℝ) := by ring) hden
    linarith

end SupersaturatedRandomTuran

/-! ### 5. Non-Degenerate Witnesses and Turán Boundary Sharpness -/

section Witnesses

/-- Non-degenerate witness for `copyEdgeHypergraph` on `K_3` inside `K_4`:
`(copyEdgeHypergraph (⊤ : SimpleGraph (Fin 3)) 4).edges` has cardinality `4`, contains a
3-edge triangle, and excludes a 3-edge claw. -/
private theorem exists_nontrivial_copyEdgeHypergraph_witness :
    #((copyEdgeHypergraph (⊤ : SimpleGraph (Fin 3)) 4).edges) = 4 ∧
      ∃ (tri claw : Finset ↥(⊤ : SimpleGraph (Fin 4)).edgeFinset),
        tri ∈ (copyEdgeHypergraph (⊤ : SimpleGraph (Fin 3)) 4).edges ∧
        #claw = 3 ∧
        claw ∉ (copyEdgeHypergraph (⊤ : SimpleGraph (Fin 3)) 4).edges := by
  classical
  let K3 : SimpleGraph (Fin 3) := ⊤
  let E4 := (⊤ : SimpleGraph (Fin 4)).edgeFinset
  let e01 : ↥E4 := ⟨s(0, 1), by simp [E4]⟩
  let e02 : ↥E4 := ⟨s(0, 2), by simp [E4]⟩
  let e12 : ↥E4 := ⟨s(1, 2), by simp [E4]⟩
  let e03 : ↥E4 := ⟨s(0, 3), by simp [E4]⟩
  have hK3_iso : ∀ w : Fin 3, ∃ v : Fin 3, K3.Adj w v := fun w ↦ by
    fin_cases w <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
  have hcard4 : #(copyEdgeHypergraph K3 4).edges = 4 := by
    rw [card_edges_copyEdgeHypergraph_eq_copyCount hK3_iso 4,
      copyCount_eq_card_image_copyToSubgraph]
    let Φ : (⊤ : SimpleGraph (Fin 4)).Subgraph → Finset (Fin 4) := fun S ↦
      Finset.univ.filter (· ∈ S.verts)
    have hcard_eq : #((Finset.univ : Finset (Copy K3 (⊤ : SimpleGraph (Fin 4)))).image
        Copy.toSubgraph) = #((Finset.univ : Finset (Fin 4)).powersetCard 3) := by
      refine Finset.card_bij (fun S _ ↦ Φ S) ?_ ?_ ?_
      · intro S hS; obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hS
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have heq : Φ c.toSubgraph = Finset.univ.map c.toEmbedding := by
          ext x
          simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, trivial, ha⟩⟩
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · intro S₁ hS₁ S₂ hS₂ hΦ
        obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hS₁
        obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp hS₂
        have hv : c₁.toSubgraph.verts = c₂.toSubgraph.verts := by
          ext x; simpa [Φ] using congrArg (x ∈ ·) hΦ
        have hadj : ∀ u v : Fin 4, c₁.toSubgraph.Adj u v ↔ c₂.toSubgraph.Adj u v := fun u v ↦ by
          have hfull : ∀ c : Copy K3 (⊤ : SimpleGraph (Fin 4)),
              c.toSubgraph.Adj u v ↔ u ∈ c.toSubgraph.verts ∧ v ∈ c.toSubgraph.verts ∧ u ≠ v :=
            fun c ↦ ⟨fun h ↦ ⟨h.fst_mem, h.snd_mem, h.ne⟩,
              fun ⟨⟨a, _, ha⟩, ⟨b, _, hb⟩, hne⟩ ↦
                ⟨a, b, fun h ↦ hne (ha.symm.trans ((congrArg c h).trans hb)), ha, hb⟩⟩
          rw [hfull c₁, hfull c₂, hv]
        exact Subgraph.ext hv (funext₂ fun u v ↦ propext (hadj u v))
      · intro s hs
        let e : Fin 3 ≃ s := (Fintype.equivFinOfCardEq
          (by rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2])).symm
        let c : Copy K3 (⊤ : SimpleGraph (Fin 4)) :=
          ⟨⟨fun i ↦ (e i).1, fun {a b} hab hEq ↦ hab (e.injective (Subtype.ext hEq))⟩,
           fun _ _ hEq ↦ e.injective (Subtype.ext hEq)⟩
        refine ⟨c.toSubgraph, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        ext x; simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, trivial, by simp [c]⟩⟩
    rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  refine ⟨hcard4, {e01, e02, e12}, {e01, e02, e03}, ?_, ?_, ?_⟩
  · rw [mem_edges_copyEdgeHypergraph_iff]
    let c : Copy K3 (⊤ : SimpleGraph (Fin 4)) :=
      ⟨⟨Fin.castSucc, fun hab ↦ (Fin.castSucc_injective 3).ne hab⟩, Fin.castSucc_injective 3⟩
    have hmap : ∀ u v : Fin 3, Sym2.map c s(u, v) = s(u.castSucc, v.castSucc) := fun _ _ ↦ rfl
    refine ⟨c, fun ⟨x, hx⟩ ↦ ?_⟩; induction x using Sym2.ind with | _ a b =>
    constructor
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, e01, e02, e12] at hmem
      rcases hmem with h | h | h
      · exact ⟨s(0, 1), by decide, h.symm⟩
      · exact ⟨s(0, 2), by decide, h.symm⟩
      · exact ⟨s(1, 2), by decide, h.symm⟩
    · rintro ⟨e₀, he₀, hEq⟩; induction e₀ using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, top_adj] at he₀; rw [hmap] at hEq
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, e01, e02, e12]
      fin_cases u <;> fin_cases v
      all_goals first | exact absurd rfl he₀ | (left; exact hEq.symm) |
        (left; exact hEq.symm.trans Sym2.eq_swap) | (right; left; exact hEq.symm) |
        (right; left; exact hEq.symm.trans Sym2.eq_swap) | (right; right; exact hEq.symm) |
        (right; right; exact hEq.symm.trans Sym2.eq_swap)
  · have h1 : e01 ≠ e02 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
    have h2 : e01 ≠ e03 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
    have h3 : e02 ≠ e03 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
    simp [Finset.card_insert_of_notMem, h1, h2, h3]
  · intro hmem; obtain ⟨c, hEc⟩ := mem_edges_copyEdgeHypergraph_iff.mp hmem
    have hmem_of : ∀ {u v : Fin 4}, s(u, v) ∈ Sym2.map c '' K3.edgeSet →
        u ∈ Set.range c ∧ v ∈ Set.range c := by
      rintro u v ⟨e₀, _, hEq⟩; induction e₀ using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
    have hsurj : Function.Surjective c := fun x ↦ by
      fin_cases x
      · exact (hmem_of ((hEc e01).mp (Finset.mem_insert_self _ _))).1
      · exact (hmem_of ((hEc e01).mp (Finset.mem_insert_self _ _))).2
      · exact (hmem_of ((hEc e02).mp (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).2
      · exact (hmem_of ((hEc e03).mp (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))).2
    have hcard := Fintype.card_le_of_surjective c hsurj; simp at hcard

/-- **Turán boundary sharpness at `ε = 0` for `K_3`**: the positive surplus `ε > 0` in
`exists_copyCount_ge_of_edgeCard_ge` cannot be dropped, since for every `m ≥ 1`, the balanced
bipartite Turán graph `turanGraph (2 * m) 2` has `m ^ 2 ≥ (1 / 2) * (2 * m).choose 2` edges yet
contains zero triangles. -/
theorem not_exists_copyCount_ge_zero_eps_triangle :
    ¬ (∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          ∀ G' : SimpleGraph (Fin n),
            (1 - 1 / (((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) - 1)) *
                (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
            δ * (n : ℝ) ^ Nat.card (Fin 3) ≤ (G'.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ)) := by
  rintro ⟨δ, hδ, hev⟩; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let m : ℕ := max N 1; have hm_pos : 1 ≤ m := le_max_right N 1
  let G : SimpleGraph (Fin (2 * m)) := turanGraph (2 * m) 2
  have hchr : ((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) = 3 := by
    rw [chromaticNumber_top, Fintype.card_fin]; norm_num
  have hG_edges : G.edgeSet.ncard = m ^ 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; change turanNumber (2 * m) 2 = m ^ 2
    rw [turanNumber_eq, Nat.mul_mod_right 2 m, show (2 * m) ^ 2 = 4 * m ^ 2 by ring]; simp
  have hchoose : (2 * m).choose 2 = m * (2 * m - 1) := by
    rw [Nat.choose_two_right, show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring,
      Nat.mul_div_cancel_left _ Nat.zero_lt_two]
  have hdense : (1 - 1 / (((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) - 1)) *
      ((2 * m).choose 2 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
    rw [hchr, hG_edges, hchoose, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hfree : (⊤ : SimpleGraph (Fin 3)).Free G := fun hsub ↦ by
    have hcf : G.CliqueFree 3 := turanGraph_cliqueFree (n := 2 * m) (r := 2) (by omega)
    rw [cliqueFree_iff_isEmpty_copy_top_fin] at hcf; exact hcf.false hsub.some
  have hbound := hN (2 * m) (by have := le_max_left N 1; omega) G hdense
  rw [copyCount_eq_zero.mpr hfree, Nat.cast_zero, Nat.card_fin] at hbound
  linarith [show (0 : ℝ) < δ * ((2 * m : ℕ) : ℝ) ^ 3 by positivity]

end Witnesses

end

end PaperLib.SimpleGraph
