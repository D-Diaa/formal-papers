module

public import PaperLib.Combinatorics.BoundedExpansion.GradStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Kostochka–Thomason Complete-Minor Density Bound

This module proves the standard Lean axioms Kostochka–Thomason complete-minor extremal theorem and
the
resulting sharp quasi-linear upper bound relating `SimpleGraph.maxGrad` to the Hadwiger number
`SimpleGraph.hadwigerNumber`:

1. **Dense and robustly connected minor reductions**: any finite graph exceeding edge-to-vertex
   ratio `d` admits a minor on `m ∈ [d + 1, 2d]` vertices of minimum degree at least `d`, which in
   turn contains an induced minor `H` on `n ≤ 2d` vertices of minimum degree at least `d - ⌊d / 6⌋`
   remaining connected after deleting any vertex set of size at most `⌊d / 6⌋`.
2. **Short-diameter connected hulls and finite-counting branch-set selection**: in any connected
   induced subgraph of `H` of minimum degree at least one third of its order, shortest paths have
   length at most `11`, and double-counting over `s`-tuples (`s = Θ(√(log t))`) produces `t`
   pairwise disjoint connected branch sets with edges between all pairs, forcing a `K_t` minor.
3. **Grad and Hadwiger bounds (`SimpleGraph.maxGrad_le_mul_sqrt_log_of_not_isMinor_completeGraph`,
   `SimpleGraph.exists_maxGrad_le_mul_sqrt_log_of_not_isMinor_completeGraph`,
   `SimpleGraph.maxGrad_le_mul_sqrt_log_hadwigerNumber`,
   `SimpleGraph.exists_hadwigerNumber_maxGrad_bounds`)**: proves `∇(G) = O(t √(log t))` on
   `K_t`-minor-free finite graphs (`t ≥ 2`) and `(h(G) - 1) / 2 ≤ ∇(G) ≤ C h(G) √(log h(G))`
   uniformly across all finite graphs `G`.

## Main declarations

- `SimpleGraph.maxGrad_le_mul_sqrt_log_of_not_isMinor_completeGraph`,
  `SimpleGraph.exists_maxGrad_le_mul_sqrt_log_of_not_isMinor_completeGraph`
- `SimpleGraph.maxGrad_le_mul_sqrt_log_hadwigerNumber`,
  `SimpleGraph.exists_hadwigerNumber_maxGrad_bounds`
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section Helpers

private lemma comap_equiv_isMinor_and_ncard {α β : Type*}
    (H : SimpleGraph α) (φ : β ≃ α) :
    IsMinor (H.comap φ) H ∧ (H.comap φ).edgeSet.ncard = H.edgeSet.ncard ∧
      ∀ b : β, ((H.comap φ).neighborSet b).ncard = (H.neighborSet (φ b)).ncard := by
  have emb : H.comap φ ↪g H := ⟨φ.toEmbedding, Iff.rfl⟩
  refine ⟨emb.isMinor, ?_, fun b ↦ ?_⟩
  · have himg : Sym2.map φ '' (H.comap φ).edgeSet = H.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        constructor
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : H.Adj (φ a) (φ b) := he'
            rw [← heq]; exact hab
        · intro hxy
          exact ⟨s(φ.symm x, φ.symm y), by simpa using hxy, by simp⟩
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]
  · have himg : φ '' ((H.comap φ).neighborSet b) = H.neighborSet (φ b) := by
      ext x
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨φ.symm x, by simpa using hx, by simp⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ φ.injective]

private lemma ncard_edgeSet_deleteEdges_singleton {V : Type*} [Finite V] {H : SimpleGraph V}
    {e₀ : Sym2 V} (he₀ : e₀ ∈ H.edgeSet) :
    H.edgeSet.ncard = (H.deleteEdges {e₀}).edgeSet.ncard + 1 ∧ H.deleteEdges {e₀} ≤ H := by
  have heq : (H.deleteEdges {e₀}).edgeSet = H.edgeSet \ {e₀} := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp
  refine ⟨?_, deleteEdges_le _⟩
  have hmem : e₀ ∉ (H.deleteEdges {e₀}).edgeSet := by rw [heq]; simp
  have hins : insert e₀ (H.deleteEdges {e₀}).edgeSet = H.edgeSet := by
    rw [heq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he₀]
  rw [← hins, Set.ncard_insert_of_notMem hmem (Set.toFinite _), heq]

private lemma ncard_edgeSet_le_induce_compl_singleton_fin {n : ℕ} (H : SimpleGraph (Fin n))
    (v₀ : Fin n) :
    H.edgeSet.ncard ≤
      (H.induce ({v₀}ᶜ : Set (Fin n))).edgeSet.ncard + (H.neighborSet v₀).ncard := by
  let S : Set (Fin n) := {v₀}ᶜ
  let E₁ : Set (Sym2 (Fin n)) := Sym2.map Subtype.val '' (H.induce S).edgeSet
  let E₂ : Set (Sym2 (Fin n)) := (fun u ↦ s(v₀, u)) '' H.neighborSet v₀
  have hsub : H.edgeSet ⊆ E₁ ∪ E₂ := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := he
      by_cases hx : x = v₀
      · subst hx; exact .inr ⟨y, hxy, rfl⟩
      · by_cases hy : y = v₀
        · subst hy; exact .inr ⟨x, hxy.symm, Sym2.eq_swap⟩
        · exact .inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
  have h1 : E₁.ncard ≤ (H.induce S).edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
  have h2 : E₂.ncard ≤ (H.neighborSet v₀).ncard := Set.ncard_image_le (Set.toFinite _)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le E₁ E₂).trans
    (Nat.add_le_add h1 h2))

private lemma exists_minimal_dense_minor {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {G₀ : SimpleGraph (Fin n₀)}
    {d : ℕ} (hdens : d * n₀ < G₀.edgeSet.ncard) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), 2 * d + 2 ≤ n ∧ IsMinor H G₀ ∧
      H.edgeSet.ncard = d * n + 1 ∧
      ∀ {n' : ℕ} (H' : SimpleGraph (Fin n')), 1 ≤ n' → n' < n → IsMinor H' H →
        H'.edgeSet.ncard ≤ d * n' := by
  classical
  have hex_n : ∃ n : ℕ, 1 ≤ n ∧ ∃ H : SimpleGraph (Fin n),
      IsMinor H G₀ ∧ d * n < H.edgeSet.ncard := ⟨n₀, hn₀, G₀, IsMinor.refl G₀, hdens⟩
  set n := Nat.find hex_n
  obtain ⟨hn1, H₁, hH₁_min, hH₁_gt⟩ := Nat.find_spec hex_n
  have hex_e : ∃ e : ℕ, ∃ H : SimpleGraph (Fin n),
      IsMinor H G₀ ∧ d * n < e ∧ H.edgeSet.ncard = e :=
    ⟨H₁.edgeSet.ncard, H₁, hH₁_min, hH₁_gt, rfl⟩
  set e := Nat.find hex_e
  obtain ⟨H, hHG₀, hde, hHe⟩ := Nat.find_spec hex_e
  obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : H.edgeSet.ncard ≠ 0)
  obtain ⟨hdel_card, hdel_le⟩ := ncard_edgeSet_deleteEdges_singleton he₀
  have hdel_min : IsMinor (H.deleteEdges {e₀}) G₀ := (IsMinor.of_le hdel_le).trans hHG₀
  have hdel_le_dn : (H.deleteEdges {e₀}).edgeSet.ncard ≤ d * n := by
    by_contra! hgt
    exact Nat.find_min hex_e (by omega : (H.deleteEdges {e₀}).edgeSet.ncard < e)
      ⟨H.deleteEdges {e₀}, hdel_min, hgt, rfl⟩
  have hHe_exact : H.edgeSet.ncard = d * n + 1 := by omega
  have hn_large : 2 * d + 2 ≤ n := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hdeg_le : ∑ v : Fin n, H.degree v ≤ ∑ _v : Fin n, (n - 1) :=
      Finset.sum_le_sum fun v _ ↦ by
        have hlt := H.degree_lt_card_verts v
        simp only [Fintype.card_fin] at hlt; omega
    have hsum_ub : ∑ _v : Fin n, (n - 1) = n * (n - 1) := by simp
    have hedge_eq : H.edgeFinset.card = H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
    have hquad : 2 * (d * n + 1) ≤ n * (n - 1) := by omega
    by_contra! hlt
    have hmul : n * (n - 1) ≤ n * (2 * d) := Nat.mul_le_mul_left n (by omega)
    nlinarith
  refine ⟨n, H, hn_large, hHG₀, hHe_exact, fun {n'} H' hn'1 hn'lt hH'H ↦ ?_⟩
  by_contra! hgt'
  exact Nat.find_min hex_n hn'lt ⟨hn'1, H', hH'H.trans hHG₀, hgt'⟩

private lemma exists_dense_minor_of_gt_mul {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {G₀ : SimpleGraph (Fin n₀)}
    {d : ℕ} (hd : 1 ≤ d) (hdens : d * n₀ < G₀.edgeSet.ncard) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), IsMinor F G₀ ∧ d + 1 ≤ m ∧ m ≤ 2 * d ∧
      ∀ w : Fin m, d ≤ (F.neighborSet w).ncard := by
  classical
  obtain ⟨n, H, hn_large, hHG₀, hHe, hmin_n⟩ := exists_minimal_dense_minor hn₀ hdens
  have hex_low : ∃ v₀ : Fin n, (H.neighborSet v₀).ncard ≤ 2 * d := by
    by_contra! hall
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hlb : ∑ _v : Fin n, (2 * d + 1) ≤ ∑ v : Fin n, H.degree v :=
      Finset.sum_le_sum fun v _ ↦ by
        have hv : (H.neighborFinset v).card = (H.neighborSet v).ncard := by
          rw [← Set.ncard_coe_finset (H.neighborFinset v), coe_neighborFinset]
        have hv2 := hall v
        rw [← card_neighborFinset_eq_degree, hv]; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlb
    have hedge_eq : H.edgeFinset.card = H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
    nlinarith
  obtain ⟨v₀, hv₀_ub⟩ := hex_low
  have hS_card : Fintype.card ({v₀}ᶜ : Set (Fin n)) = n - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hu := Set.ncard_union_eq disjoint_compl_right (Set.toFinite ({v₀} : Set (Fin n)))
      (Set.toFinite ({v₀}ᶜ : Set (Fin n)))
    rw [Set.union_compl_self, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hu
    omega
  let φS : Fin (n - 1) ≃ ({v₀}ᶜ : Set (Fin n)) := (Fintype.equivFinOfCardEq hS_card).symm
  obtain ⟨hS_min1, hS_ecard, _⟩ := comap_equiv_isMinor_and_ncard (H.induce {v₀}ᶜ) φS
  have hS_le : (H.induce ({v₀}ᶜ : Set (Fin n))).edgeSet.ncard ≤ d * (n - 1) := by
    rw [← hS_ecard]
    exact hmin_n _ (by omega) (by omega) (hS_min1.trans (isMinor_induce H {v₀}ᶜ))
  have hcut := ncard_edgeSet_le_induce_compl_singleton_fin H v₀
  have hdn_split : d * n = d * (n - 1) + d := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq]
    ring
  have hv₀_lb : d + 1 ≤ (H.neighborSet v₀).ncard := by omega
  have hcommon : ∀ u : Fin n, H.Adj v₀ u →
      d ≤ (H.neighborSet v₀ ∩ H.neighborSet u).ncard := fun u huv ↦ by
    have hQ_card : Fintype.card (Quotient (edgeSetoid s(v₀, u))) = n - 1 := by
      have hc := huv.card_quotient_edgeSetoid_add_one
      simp only [Fintype.card_fin] at hc; omega
    let φQ : Fin (n - 1) ≃ Quotient (edgeSetoid s(v₀, u)) :=
      (Fintype.equivFinOfCardEq hQ_card).symm
    obtain ⟨hQ_min1, hQ_ecard, _⟩ :=
      comap_equiv_isMinor_and_ncard (H.contractEdge s(v₀, u)) φQ
    have hQ_le : (H.contractEdge s(v₀, u)).edgeSet.ncard ≤ d * (n - 1) := by
      rw [← hQ_ecard]
      exact hmin_n _ (by omega) (by omega) (hQ_min1.trans huv.isMinor_contractEdge)
    have hdrop := huv.ncard_edgeSet_eq_ncard_contractEdge_add
    omega
  set m := Fintype.card (H.neighborSet v₀)
  have hm_eq : m = (H.neighborSet v₀).ncard := by
    change Fintype.card (H.neighborSet v₀) = (H.neighborSet v₀).ncard
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let φN : Fin m ≃ H.neighborSet v₀ := (Fintype.equivFin (H.neighborSet v₀)).symm
  obtain ⟨hF_min1, _, hF_deg⟩ := comap_equiv_isMinor_and_ncard (H.induce (H.neighborSet v₀)) φN
  refine ⟨m, (H.induce (H.neighborSet v₀)).comap φN,
    (hF_min1.trans (isMinor_induce H _)).trans hHG₀, by omega, by omega, fun w ↦ ?_⟩
  rw [hF_deg w]
  have heq_set : Subtype.val '' ((H.induce (H.neighborSet v₀)).neighborSet (φN w)) =
      H.neighborSet v₀ ∩ H.neighborSet (φN w).1 := by
    ext z
    constructor
    · rintro ⟨⟨y, hy⟩, hwy, rfl⟩; exact ⟨hy, hwy⟩
    · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz1⟩, hz2, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq_set]
  exact hcommon (φN w).1 (φN w).2

private lemma induce_sub_degree_lb_aux {X : Type*} [Finite X] {G_X : SimpleGraph X}
    {δ₀ κ : ℕ} (hdeg : ∀ x : X, δ₀ ≤ (G_X.neighborSet x).ncard) {T C : Set X}
    (hT : T.ncard ≤ κ) (hclosed : ∀ x ∈ C, ∀ y : X, G_X.Adj x y → y ∈ T ∨ y ∈ C) :
    (∀ x : C, δ₀ - κ ≤ ((G_X.induce C).neighborSet x).ncard) ∧
      (C.Nonempty → δ₀ - κ + 1 ≤ C.ncard) := by
  have hdeg_C : ∀ x : C, δ₀ - κ ≤ ((G_X.induce C).neighborSet x).ncard := fun x ↦ by
    have hsub_nbr : G_X.neighborSet x.1 ⊆ Subtype.val '' ((G_X.induce C).neighborSet x) ∪ T := by
      intro y hy
      rcases hclosed x.1 x.2 y hy with hyT | hyC
      · exact .inr hyT
      · exact .inl ⟨⟨y, hyC⟩, hy, rfl⟩
    have hn2 : (Subtype.val '' ((G_X.induce C).neighborSet x)).ncard =
        ((G_X.induce C).neighborSet x).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    have hub := (Set.ncard_le_ncard hsub_nbr (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hx_lb := hdeg x.1
    omega
  refine ⟨hdeg_C, fun ⟨x₀, hx₀⟩ ↦ ?_⟩
  let u₀ : C := ⟨x₀, hx₀⟩
  have hnot : u₀ ∉ (G_X.induce C).neighborSet u₀ := (G_X.induce C).loopless.irrefl u₀
  have hins : (insert u₀ ((G_X.induce C).neighborSet u₀)).ncard ≤ C.ncard := by
    have hub := (Set.ncard_le_ncard
      (Set.subset_univ (insert u₀ ((G_X.induce C).neighborSet u₀))) (Set.toFinite _)).trans_eq
      (Set.ncard_univ C)
    rwa [Nat.card_coe_set_eq] at hub
  rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _)] at hins
  have hd0 := hdeg_C u₀
  omega

private lemma disconnected_compl_partition_aux {X : Type*} [Finite X] [Nonempty X]
    (G_X : SimpleGraph X) {δ₀ κ : ℕ} (hκ : κ ≤ δ₀)
    (hdeg : ∀ x : X, δ₀ ≤ (G_X.neighborSet x).ncard)
    {T : Set X} (hT : T.ncard ≤ κ) (hnc : ¬ (G_X.induce Tᶜ).Connected) :
    ∃ C₁ C₂ : Set X, C₁.Nonempty ∧ C₂.Nonempty ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = Tᶜ ∧
      (∀ x : C₁, δ₀ - κ ≤ ((G_X.induce C₁).neighborSet x).ncard) ∧
      (∀ y : C₂, δ₀ - κ ≤ ((G_X.induce C₂).neighborSet y).ncard) ∧
      δ₀ - κ + 1 ≤ C₁.ncard ∧ δ₀ - κ + 1 ≤ C₂.ncard := by
  let instFT : Fintype X := Fintype.ofFinite _
  obtain ⟨z₀⟩ := ‹Nonempty X›
  have hcard_X : δ₀ + 1 ≤ Fintype.card X := by
    have hnot : z₀ ∉ G_X.neighborSet z₀ := G_X.loopless.irrefl z₀
    have hub := (Set.ncard_le_ncard (Set.subset_univ (insert z₀ (G_X.neighborSet z₀)))
      (Set.toFinite _)).trans_eq (Set.ncard_univ X)
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Nat.card_eq_fintype_card] at hub
    have hd := hdeg z₀
    omega
  have hTc_pos : 0 < (Tᶜ : Set X).ncard := by
    have huniv : T.ncard + (Tᶜ : Set X).ncard = Fintype.card X := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite T) (Set.toFinite Tᶜ),
        Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  obtain ⟨u₀, hu₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Tᶜ : Set X).ncard ≠ 0)
  have hnot_all : ¬ ∀ v : (Tᶜ : Set X), (G_X.induce Tᶜ).Reachable ⟨u₀, hu₀⟩ v := fun hall ↦
    hnc ((G_X.induce Tᶜ).connected_iff_exists_forall_reachable.mpr ⟨⟨u₀, hu₀⟩, hall⟩)
  push Not at hnot_all
  obtain ⟨⟨v₀, hv₀⟩, hnot_reach⟩ := hnot_all
  let C₁ : Set X := {x : X | ∃ hx : x ∈ Tᶜ, (G_X.induce Tᶜ).Reachable ⟨u₀, hu₀⟩ ⟨x, hx⟩}
  let C₂ : Set X := Tᶜ \ C₁
  have hC₁_ne : C₁.Nonempty := ⟨u₀, hu₀, Reachable.refl _⟩
  have hC₂_ne : C₂.Nonempty := ⟨v₀, hv₀, fun ⟨_, hr⟩ ↦ hnot_reach hr⟩
  have hdisj : Disjoint C₁ C₂ := disjoint_sdiff_self_right
  have hunion : C₁ ∪ C₂ = Tᶜ := Set.union_sdiff_cancel fun _ ⟨hx, _⟩ ↦ hx
  have hclosed₁ : ∀ x ∈ C₁, ∀ y : X, G_X.Adj x y → y ∈ T ∨ y ∈ C₁ := fun x ⟨hx, hrx⟩ y hxy ↦ by
    by_cases hyT : y ∈ T
    · exact .inl hyT
    · exact .inr ⟨hyT, hrx.trans (Adj.reachable hxy)⟩
  have hclosed₂ : ∀ x ∈ C₂, ∀ y : X, G_X.Adj x y → y ∈ T ∨ y ∈ C₂ := fun x ⟨hx, hnrx⟩ y hxy ↦ by
    by_cases hyT : y ∈ T
    · exact .inl hyT
    · exact .inr ⟨hyT, fun ⟨_, hry⟩ ↦ hnrx ⟨hx, hry.trans (Adj.reachable hxy.symm)⟩⟩
  obtain ⟨hd₁, hc₁⟩ := induce_sub_degree_lb_aux hdeg hT hclosed₁
  obtain ⟨hd₂, hc₂⟩ := induce_sub_degree_lb_aux hdeg hT hclosed₂
  exact ⟨C₁, C₂, hC₁_ne, hC₂_ne, hdisj, hunion, hd₁, hd₂, hc₁ hC₁_ne, hc₂ hC₂_ne⟩

private lemma exists_robust_minor_of_dense {m d : ℕ} (hd : 6 ≤ d) (hm_lo : d + 1 ≤ m)
    (hm_hi : m ≤ 2 * d) {F : SimpleGraph (Fin m)}
    (hdeg : ∀ v : Fin m, d ≤ (F.neighborSet v).ncard) :
    let κ := d / 6
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), IsMinor H F ∧ d - κ + 1 ≤ n ∧ n ≤ 2 * d ∧
      (∀ v : Fin n, d - κ ≤ (H.neighborSet v).ncard) ∧
      ∀ W : Set (Fin n), W.ncard ≤ κ → (H.induce Wᶜ).Connected := by
  classical
  intro κ
  by_cases hrob : ∀ W : Set (Fin m), W.ncard ≤ κ → (F.induce Wᶜ).Connected
  · exact ⟨m, F, IsMinor.refl F, by omega, hm_hi, fun v ↦ (Nat.sub_le d κ).trans (hdeg v), hrob⟩
  · push Not at hrob
    obtain ⟨S, hS_card, hS_nc⟩ := hrob
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨C₁, C₂, hC₁_ne, hC₂_ne, hdisj, hunion, hd₁, hd₂, hc₁, hc₂⟩ :=
      disconnected_compl_partition_aux F (by omega) hdeg hS_card hS_nc
    have hsum_le : C₁.ncard + C₂.ncard ≤ 2 * d := by
      have hu : (C₁ ∪ C₂).ncard = C₁.ncard + C₂.ncard :=
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      rw [← hu, hunion]
      exact ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)).trans hm_hi
    have hex_X : ∃ X : Set (Fin m), X.Nonempty ∧ X.ncard ≤ d ∧ d - κ + 1 ≤ X.ncard ∧
        ∀ x : X, d - κ ≤ ((F.induce X).neighborSet x).ncard := by
      by_cases hle : C₁.ncard ≤ C₂.ncard
      · exact ⟨C₁, hC₁_ne, by omega, hc₁, hd₁⟩
      · exact ⟨C₂, hC₂_ne, by omega, hc₂, hd₂⟩
    obtain ⟨X, hX_ne, hX_ub, hX_lb, hX_deg⟩ := hex_X
    let n := Fintype.card X
    have hn_eq : n = X.ncard := by
      change Fintype.card X = X.ncard
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let φX : Fin n ≃ X := (Fintype.equivFin X).symm
    obtain ⟨hH_min, _, hH_deg⟩ := comap_equiv_isMinor_and_ncard (F.induce X) φX
    let H := (F.induce X).comap φX
    refine ⟨n, H, hH_min.trans (isMinor_induce F X), by omega, by omega,
      fun v ↦ by rw [hH_deg v]; exact hX_deg (φX v), fun W hW ↦ ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    by_contra hnc_W
    obtain ⟨A, B, _, _, hAB_disj, _, _, _, hA_lb, hB_lb⟩ :=
      disconnected_compl_partition_aux H (by omega : κ ≤ d - κ)
        (fun v ↦ by rw [hH_deg v]; exact hX_deg (φX v)) hW hnc_W
    have hAB_le : A.ncard + B.ncard ≤ n := by
      rw [← Set.ncard_union_eq hAB_disj (Set.toFinite _) (Set.toFinite _)]
      exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
    omega

private def walkVert {V : Type*} {G : SimpleGraph V} : ∀ {a b : V}, G.Walk a b → ℕ → V
  | a, _, .nil, _ => a
  | a, _, .cons _ _, 0 => a
  | _, _, .cons _ w, k + 1 => walkVert w k

private lemma edist_walkVert_left_le {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) (k : ℕ), G.edist a (walkVert w k) ≤ (k : ℕ∞)
  | _, _, .nil, _ => by simp [walkVert]
  | _, _, .cons _ _, 0 => by simp [walkVert]
  | a, _, .cons (v := c) h w, k + 1 => by
      dsimp [walkVert]
      calc G.edist a (walkVert w k)
          ≤ G.edist a c + G.edist c (walkVert w k) := G.edist_triangle
        _ ≤ 1 + (k : ℕ∞) := add_le_add (G.edist_le (Walk.cons h Walk.nil))
            (edist_walkVert_left_le w k)
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma edist_walkVert_right_le {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) (k : ℕ), k ≤ w.length →
      G.edist (walkVert w k) b ≤ ((w.length - k : ℕ) : ℕ∞)
  | _, _, .nil, 0, _ => by simp [walkVert]
  | _, _, .nil, k + 1, hk => by simp at hk
  | a, b, .cons h w, 0, _ => by
      dsimp [walkVert]
      exact (G.edist_le (.cons h w)).trans_eq (by simp)
  | _, b, .cons h w, k + 1, hk => by
      dsimp [walkVert]
      have hk' : k ≤ w.length := by simp only [Walk.length_cons] at hk; omega
      have hsub : ((Walk.cons h w).length - (k + 1) : ℕ) = w.length - k := by
        simp only [Walk.length_cons]; omega
      exact (edist_walkVert_right_le w k hk').trans_eq (congrArg Nat.cast hsub.symm)

private lemma exists_walk_length_le_eleven {U : Type*} [Fintype U] {G_U : SimpleGraph U}
    (hconn : G_U.Connected)
    (hdeg : ∀ v : U, Fintype.card U ≤ 4 * (G_U.neighborSet v).ncard) (a b : U) :
    ∃ w : G_U.Walk a b, w.length ≤ 11 := by
  classical
  obtain ⟨w, hw_ed⟩ := (hconn.preconnected a b).exists_walk_length_eq_edist
  refine ⟨w, ?_⟩
  by_contra! hgt
  let p : Fin 5 → U := fun j ↦ walkVert w (3 * j.1)
  have hp_dist : ∀ {j₁ j₂ : Fin 5}, j₁.1 < j₂.1 →
      (3 : ℕ∞) ≤ G_U.edist (p j₁) (p j₂) := fun {j₁ j₂} hlt ↦ by
    have hk₂ : 3 * j₂.1 ≤ w.length := by omega
    have h1 : G_U.edist a (p j₁) ≤ ((3 * j₁.1 : ℕ) : ℕ∞) := edist_walkVert_left_le w (3 * j₁.1)
    have h2 : G_U.edist (p j₂) b ≤ ((w.length - 3 * j₂.1 : ℕ) : ℕ∞) :=
      edist_walkVert_right_le w (3 * j₂.1) hk₂
    have htri : (w.length : ℕ∞) ≤ ((3 * j₁.1 : ℕ) : ℕ∞) + G_U.edist (p j₁) (p j₂) +
        ((w.length - 3 * j₂.1 : ℕ) : ℕ∞) := by
      calc (w.length : ℕ∞) = G_U.edist a b := hw_ed
        _ ≤ G_U.edist a (p j₁) + G_U.edist (p j₁) b := G_U.edist_triangle
        _ ≤ G_U.edist a (p j₁) + (G_U.edist (p j₁) (p j₂) + G_U.edist (p j₂) b) :=
            add_le_add le_rfl G_U.edist_triangle
        _ = G_U.edist a (p j₁) + G_U.edist (p j₁) (p j₂) + G_U.edist (p j₂) b := by ac_rfl
        _ ≤ ((3 * j₁.1 : ℕ) : ℕ∞) + G_U.edist (p j₁) (p j₂) +
              ((w.length - 3 * j₂.1 : ℕ) : ℕ∞) :=
            add_le_add (add_le_add h1 le_rfl) h2
    by_contra! hed_lt
    cases hd : G_U.edist (p j₁) (p j₂) with
    | top => simp [hd] at hed_lt
    | coe d₀ =>
      rw [hd] at hed_lt htri
      have hd₀_lt : d₀ < 3 := by exact_mod_cast hed_lt
      have hnat_le : w.length ≤ 3 * j₁.1 + d₀ + (w.length - 3 * j₂.1) := by
        exact_mod_cast htri
      omega
  let Ncl : Fin 5 → Finset U := fun j ↦ insert (p j) (G_U.neighborFinset (p j))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5))) Ncl := by
    intro j₁ _ j₂ _ hne
    change Disjoint (Ncl j₁) (Ncl j₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hed_le : ∀ j : Fin 5, z ∈ Ncl j → G_U.edist (p j) z ≤ 1 := fun j hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hnbr
      · simp
      · exact G_U.edist_le (Walk.cons ((G_U.mem_neighborFinset (p j) z).mp hnbr) Walk.nil)
    have hsum : G_U.edist (p j₁) (p j₂) ≤ 2 := by
      calc G_U.edist (p j₁) (p j₂)
          ≤ G_U.edist (p j₁) z + G_U.edist z (p j₂) := G_U.edist_triangle
        _ = G_U.edist (p j₁) z + G_U.edist (p j₂) z := congrArg _ G_U.edist_comm
        _ ≤ 1 + 1 := add_le_add (hed_le j₁ hz₁) (hed_le j₂ hz₂)
        _ = 2 := rfl
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
    · exact absurd ((hp_dist hlt).trans hsum) (by decide)
    · rw [G_U.edist_comm] at hsum
      exact absurd ((hp_dist hgt').trans hsum) (by decide)
  have hcard_ub : ∑ j : Fin 5, (Ncl j).card ≤ Fintype.card U := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hcard_lb : ∀ j : Fin 5, Fintype.card U + 4 ≤ 4 * (Ncl j).card := fun j ↦ by
    have hnot : p j ∉ G_U.neighborFinset (p j) := G_U.notMem_neighborFinset_self (p j)
    have hn : (G_U.neighborFinset (p j)).card = (G_U.neighborSet (p j)).ncard := by
      rw [← Set.ncard_coe_finset (G_U.neighborFinset (p j)), coe_neighborFinset]
    have hc : (Ncl j).card = (G_U.neighborSet (p j)).ncard + 1 := by
      dsimp [Ncl]; rw [Finset.card_insert_of_notMem hnot, hn]
    have hd := hdeg (p j)
    omega
  have hsum4 : ∑ _j : Fin 5, (Fintype.card U + 4) ≤ ∑ j : Fin 5, 4 * (Ncl j).card :=
    Finset.sum_le_sum fun j _ ↦ hcard_lb j
  rw [← Finset.mul_sum] at hsum4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum4
  omega

private lemma reachable_induce_of_support_subset {U : Type*} {G_U : SimpleGraph U}
    {S : Set U} : ∀ {a b : U} (w : G_U.Walk a b) (hsub : ∀ z ∈ w.support, z ∈ S)
      (z : U) (hz : z ∈ w.support),
      (G_U.induce S).Reachable ⟨a, hsub a w.start_mem_support⟩ ⟨z, hsub z hz⟩
  | a, _, .nil, hsub, z, hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact Reachable.refl _
  | a, _, .cons (v := c) h w, hsub, z, hz => by
      simp only [Walk.support_cons, List.mem_cons] at hz
      have hsub' : ∀ u ∈ w.support, u ∈ S := fun u hu ↦
        hsub u (by simp [Walk.support_cons, hu])
      rcases hz with rfl | hzw
      · exact Reachable.refl _
      · have hadj : (G_U.induce S).Adj ⟨a, hsub a (by simp)⟩ ⟨c, hsub' c w.start_mem_support⟩ := h
        exact (Adj.reachable hadj).trans (reachable_induce_of_support_subset w hsub' z hzw)

private lemma exists_connected_superset_card_le {U : Type*} [Fintype U]
    {G_U : SimpleGraph U} (hconn : G_U.Connected)
    (hdeg : ∀ v : U, Fintype.card U ≤ 4 * (G_U.neighborSet v).ncard)
    {s : ℕ} {B₀ : Finset U} (hB₀_ne : B₀.Nonempty) (hB₀_le : B₀.card ≤ s) :
    ∃ B : Finset U, B₀ ⊆ B ∧ B.card ≤ 12 * s ∧ (G_U.induce (B : Set U)).Connected := by
  classical
  obtain ⟨r₀, hr₀⟩ := hB₀_ne
  have hex_w : ∀ b : U, ∃ w : G_U.Walk r₀ b, w.length ≤ 11 :=
    exists_walk_length_le_eleven hconn hdeg r₀
  choose w hw using hex_w
  let B : Finset U := B₀.biUnion fun b ↦ (w b).support.toFinset
  have hsub_B₀ : B₀ ⊆ B := fun b hb ↦
    Finset.mem_biUnion.mpr ⟨b, hb, List.mem_toFinset.mpr (w b).end_mem_support⟩
  have hB_card : B.card ≤ 12 * s := by
    calc B.card
        ≤ ∑ b ∈ B₀, (w b).support.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B₀, 12 := Finset.sum_le_sum fun b _ ↦ by
          calc (w b).support.toFinset.card
              ≤ (w b).support.length := List.toFinset_card_le _
            _ = (w b).length + 1 := Walk.length_support _
            _ ≤ 12 := by have := hw b; omega
      _ = 12 * B₀.card := by simp [Nat.mul_comm]
      _ ≤ 12 * s := Nat.mul_le_mul_left 12 hB₀_le
  refine ⟨B, hsub_B₀, hB_card, ?_⟩
  refine (G_U.induce (B : Set U)).connected_iff_exists_forall_reachable.mpr
    ⟨⟨r₀, hsub_B₀ hr₀⟩, fun ⟨z, hzB⟩ ↦ ?_⟩
  rcases Finset.mem_biUnion.mp hzB with ⟨b, hbB₀, hzw⟩
  have hsupp_sub : ∀ u ∈ (w b).support, u ∈ (B : Set U) := fun u hu ↦
    Finset.mem_biUnion.mpr ⟨b, hbB₀, List.mem_toFinset.mpr hu⟩
  exact reachable_induce_of_support_subset (w b) hsupp_sub z (List.mem_toFinset.mp hzw)

private lemma two_mul_six_pow_two_pow_le_three_pow {t k : ℕ} (hk : k < t) :
    let s := 2 * Nat.sqrt (Nat.log 2 (2 * t) + 1) + 7
    2 * k * 6 ^ s * 2 ^ (s * s) ≤ 3 ^ (s * s) := by
  intro s
  let L := Nat.log 2 (2 * t) + 1
  let q := Nat.sqrt L
  have hs_eq : s = 2 * q + 7 := rfl
  have h2k_lt : 2 * k ≤ 2 ^ L := by
    have hlt : 2 * t < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (2 * t)
    omega
  have hL_ub : L ≤ q * q + 2 * q := by
    have hlt := Nat.lt_succ_sqrt L
    nlinarith
  have h5s_le : 5 * s ≤ s * s := by rw [hs_eq]; nlinarith
  let M := s * s - 5 * s
  have h2L_le_M : 2 * L ≤ M := by
    have hM_add : M + 5 * s = s * s := Nat.sub_add_cancel h5s_le
    rw [hs_eq] at hM_add
    nlinarith
  have h89 : 2 ^ L * 2 ^ (2 * L) ≤ 3 ^ (2 * L) := by
    have hlhs : 2 ^ L * 2 ^ (2 * L) = 8 ^ L := by
      rw [pow_mul]; norm_num; rw [← mul_pow]; norm_num
    have hrhs : 9 ^ L = 3 ^ (2 * L) := by rw [pow_mul]; norm_num
    rw [hlhs, ← hrhs]
    exact Nat.pow_le_pow_left (by omega) L
  have hM_bound : 2 * k * 2 ^ M ≤ 3 ^ M := by
    have hM_split : M = 2 * L + (M - 2 * L) := by omega
    calc 2 * k * 2 ^ M
        ≤ 2 ^ L * 2 ^ M := Nat.mul_le_mul_right _ h2k_lt
      _ = (2 ^ L * 2 ^ (2 * L)) * 2 ^ (M - 2 * L) := by
          conv_lhs => rw [hM_split, pow_add]
          ring
      _ ≤ 3 ^ (2 * L) * 3 ^ (M - 2 * L) :=
          Nat.mul_le_mul h89 (Nat.pow_le_pow_left (by omega) _)
      _ = 3 ^ M := by rw [← pow_add, ← hM_split]
  have h5s_bound : 6 ^ s * 2 ^ (5 * s) ≤ 3 ^ (5 * s) := by
    have hlhs : 6 ^ s * 2 ^ (5 * s) = 192 ^ s := by
      rw [pow_mul]; norm_num; rw [← mul_pow]; norm_num
    have hrhs : 243 ^ s = 3 ^ (5 * s) := by rw [pow_mul]; norm_num
    rw [hlhs, ← hrhs]
    exact Nat.pow_le_pow_left (by omega) s
  have hss_split : s * s = M + 5 * s := (Nat.sub_add_cancel h5s_le).symm
  calc 2 * k * 6 ^ s * 2 ^ (s * s)
      = (2 * k * 2 ^ M) * (6 ^ s * 2 ^ (5 * s)) := by rw [hss_split, pow_add]; ring
    _ ≤ 3 ^ M * 3 ^ (5 * s) := Nat.mul_le_mul hM_bound h5s_bound
    _ = 3 ^ (s * s) := by rw [← pow_add, ← hss_split]

private lemma card_tuples_in_finset {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U)
    (s : ℕ) :
    (Finset.univ.filter (fun x : Fin s → U ↦ ∀ i : Fin s, x i ∈ S)).card = S.card ^ s := by
  let T := Finset.univ.filter (fun x : Fin s → U ↦ ∀ i : Fin s, x i ∈ S)
  have hbij : T.card = Fintype.card (Fin s → {u : U // u ∈ S}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x hx i ↦ ⟨x i, (Finset.mem_filter.mp hx).2 i⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun x₁ _ x₂ _ h ↦ ?_) (fun g _ ↦ ?_)
    · funext i; exact congrArg Subtype.val (congrFun h i)
    · refine ⟨fun i ↦ (g i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (g i).2⟩, ?_⟩
      funext i; rfl
  rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private lemma exists_dominating_hitting_finset {U : Type*} [Fintype U]
    (hU_pos : 1 ≤ Fintype.card U) {G_U : SimpleGraph U}
    (hdeg : ∀ v : U, Fintype.card U ≤ 3 * (G_U.neighborSet v).ncard)
    {n s k : ℕ} (hs : 1 ≤ s) (hU_le_n : Fintype.card U ≤ n) (hn_le_3U : n ≤ 3 * Fintype.card U)
    (A : Fin k → Finset U) (hA : ∀ j : Fin k, 3 ^ s * (A j).card ≤ 2 * n * 2 ^ s)
    (hpow : 2 * k * 6 ^ s * 2 ^ (s * s) ≤ 3 ^ (s * s)) :
    ∃ B₀ : Finset U, B₀.Nonempty ∧ B₀.card ≤ s ∧
      3 ^ s * ({v : U | ∀ b ∈ B₀, ¬ G_U.Adj v b} : Set U).ncard ≤ 2 * n * 2 ^ s ∧
      ∀ j : Fin k, ¬ (B₀ ⊆ A j) := by
  classical
  let N := Fintype.card U
  let Ω := Fin s → U
  have hΩ_card : Fintype.card Ω = N ^ s := by simp [Ω, N]
  have hNs_pos : 1 ≤ N ^ s := Nat.one_le_pow s N hU_pos
  let R (x : Ω) : Finset U := Finset.univ.image x
  let undom (x : Ω) : Finset U :=
    Finset.univ.filter fun v : U ↦ ∀ b ∈ R x, ¬ G_U.Adj v b
  have hundom_iff : ∀ (x : Ω) (v : U),
      v ∈ undom x ↔ ∀ i : Fin s, x i ∈ Finset.univ \ G_U.neighborFinset v := fun x v ↦ by
    simp only [undom, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_sdiff, mem_neighborFinset]
    exact ⟨fun h i ↦ h (x i) ⟨i, rfl⟩, fun h b ⟨i, hi⟩ ↦ hi ▸ h i⟩
  have hsum_eq : ∑ x : Ω, (undom x).card =
      ∑ v : U, (Finset.univ.filter
        (fun x : Ω ↦ ∀ i : Fin s, x i ∈ Finset.univ \ G_U.neighborFinset v)).card := by
    have h1 : ∀ x : Ω, (undom x).card = ∑ v : U, if v ∈ undom x then 1 else 0 := fun x ↦ by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [undom]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact if_congr (hundom_iff x v) rfl rfl
  have hsum_ub : 3 ^ s * ∑ x : Ω, (undom x).card ≤ n * 2 ^ s * N ^ s := by
    rw [hsum_eq, Finset.mul_sum]
    calc ∑ v : U, 3 ^ s * (Finset.univ.filter
            (fun x : Ω ↦ ∀ i : Fin s, x i ∈ Finset.univ \ G_U.neighborFinset v)).card
        = ∑ v : U, 3 ^ s * (Finset.univ \ G_U.neighborFinset v).card ^ s := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [card_tuples_in_finset]
      _ ≤ ∑ _v : U, 2 ^ s * N ^ s := Finset.sum_le_sum fun v _ ↦ by
          have hn : (G_U.neighborFinset v).card = (G_U.neighborSet v).ncard := by
            rw [← Set.ncard_coe_finset (G_U.neighborFinset v), coe_neighborFinset]
          have hsub_c : (Finset.univ \ G_U.neighborFinset v).card =
              N - (G_U.neighborSet v).ncard := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn]
          have h3q : 3 * (N - (G_U.neighborSet v).ncard) ≤ 2 * N := by have := hdeg v; omega
          rw [hsub_c, ← mul_pow, ← mul_pow]
          exact Nat.pow_le_pow_left h3q s
      _ = N * (2 ^ s * N ^ s) := by simp [N]
      _ ≤ n * 2 ^ s * N ^ s := by
          have := Nat.mul_le_mul_right (2 ^ s * N ^ s) hU_le_n
          linarith
  let Bad₁ : Finset Ω := Finset.univ.filter fun x : Ω ↦ 2 * n * 2 ^ s < 3 ^ s * (undom x).card
  have hBad₁ : 2 * Bad₁.card < N ^ s := by
    by_contra! hge
    have hlb : Bad₁.card * (2 * n * 2 ^ s + 1) ≤ 3 ^ s * ∑ x : Ω, (undom x).card := by
      rw [Finset.mul_sum]
      calc Bad₁.card * (2 * n * 2 ^ s + 1)
          = ∑ _x ∈ Bad₁, (2 * n * 2 ^ s + 1) := by simp
        _ ≤ ∑ x ∈ Bad₁, 3 ^ s * (undom x).card := Finset.sum_le_sum fun x hx ↦
            Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x : Ω, 3 ^ s * (undom x).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have h2 : N ^ s * (2 * n * 2 ^ s + 1) ≤ 2 * (n * 2 ^ s * N ^ s) := by
      calc N ^ s * (2 * n * 2 ^ s + 1)
          ≤ (2 * Bad₁.card) * (2 * n * 2 ^ s + 1) := Nat.mul_le_mul_right _ hge
        _ = 2 * (Bad₁.card * (2 * n * 2 ^ s + 1)) := by ring
        _ ≤ 2 * (3 ^ s * ∑ x : Ω, (undom x).card) := Nat.mul_le_mul_left 2 hlb
        _ ≤ 2 * (n * 2 ^ s * N ^ s) := Nat.mul_le_mul_left 2 hsum_ub
    nlinarith
  let Bad₂ : Finset Ω := Finset.univ.biUnion fun j : Fin k ↦
    Finset.univ.filter (fun x : Ω ↦ ∀ i : Fin s, x i ∈ A j)
  have hBad₂ : 2 * Bad₂.card ≤ N ^ s := by
    have hub_sum : Bad₂.card ≤ ∑ j : Fin k, (A j).card ^ s :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ (card_tuples_in_finset (A j) s).le)
    have hterm : ∀ j : Fin k, (3 ^ (s * s)) * (A j).card ^ s ≤ 6 ^ s * 2 ^ (s * s) * N ^ s := by
      intro j
      have hAj : 3 ^ s * (A j).card ≤ 6 * 2 ^ s * N := by
        calc 3 ^ s * (A j).card ≤ 2 * n * 2 ^ s := hA j
          _ ≤ 2 * (3 * N) * 2 ^ s :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hn_le_3U)
          _ = 6 * 2 ^ s * N := by ring
      have hp := Nat.pow_le_pow_left hAj s
      have hlhs : (3 ^ s * (A j).card) ^ s = 3 ^ (s * s) * (A j).card ^ s := by
        rw [mul_pow, ← pow_mul]
      have hrhs : (6 * 2 ^ s * N) ^ s = 6 ^ s * 2 ^ (s * s) * N ^ s := by
        rw [mul_pow, mul_pow, ← pow_mul]
      rwa [hlhs, hrhs] at hp
    have h3pos : 0 < 3 ^ (s * s) := by positivity
    have hmul : 3 ^ (s * s) * (2 * Bad₂.card) ≤ 3 ^ (s * s) * N ^ s := by
      calc 3 ^ (s * s) * (2 * Bad₂.card)
          ≤ 2 * (3 ^ (s * s) * ∑ j : Fin k, (A j).card ^ s) := by
            have := Nat.mul_le_mul_left (2 * 3 ^ (s * s)) hub_sum
            linarith
        _ = 2 * ∑ j : Fin k, 3 ^ (s * s) * (A j).card ^ s := by rw [Finset.mul_sum]
        _ ≤ 2 * ∑ _j : Fin k, (6 ^ s * 2 ^ (s * s) * N ^ s) :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun j _ ↦ hterm j)
        _ = (2 * k * 6 ^ s * 2 ^ (s * s)) * N ^ s := by simp; ring
        _ ≤ 3 ^ (s * s) * N ^ s := Nat.mul_le_mul_right _ hpow
    exact Nat.le_of_mul_le_mul_left hmul h3pos
  have hlt_univ : (Bad₁ ∪ Bad₂).card < (Finset.univ : Finset Ω).card := by
    have hu := Finset.card_union_le Bad₁ Bad₂
    rw [Finset.card_univ, hΩ_card]; omega
  obtain ⟨x, -, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  rw [Finset.mem_union, not_or] at hx_not
  obtain ⟨hx1, hx2⟩ := hx_not
  refine ⟨R x, ⟨x ⟨0, hs⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩,
    Finset.card_image_le.trans (by simp), ?_, fun j hsub_j ↦ hx2 ?_⟩
  · simp only [Bad₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx1
    have hset : ({v : U | ∀ b ∈ R x, ¬ G_U.Adj v b} : Set U) = ↑(undom x) := by
      ext v; simp [undom]
    rwa [hset, Set.ncard_coe_finset]
  · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        fun i ↦ hsub_j (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩⟩

private def ktStepSize (t : ℕ) : ℕ :=
  2 * Nat.sqrt (Nat.log 2 (2 * t) + 1) + 7

private def ktThreshold (t : ℕ) : ℕ :=
  72 * t * ktStepSize t + 6

private lemma branch_sets_extend_aux {n s m : ℕ} {H : SimpleGraph (Fin n)}
    (B : Fin m → Finset (Fin n))
    (hB_props : ∀ i : Fin m, (B i).Nonempty ∧ (H.induce (B i : Set (Fin n))).Connected ∧
      (B i).card ≤ 12 * s)
    (hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hB_adj : ∀ i j : Fin m, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, H.Adj x y)
    (hB_dom : ∀ i : Fin m,
      3 ^ s * ({u : Fin n | u ∉ ⋃ j, (B j : Set (Fin n)) ∧ ∀ b ∈ B i, ¬ H.Adj u b}).ncard ≤
        2 * n * 2 ^ s)
    {Bm : Finset (Fin n)} (hBm_ne : Bm.Nonempty)
    (hBm_conn : (H.induce (Bm : Set (Fin n))).Connected) (hBm_card : Bm.card ≤ 12 * s)
    (hBm_disj : ∀ j : Fin m, Disjoint Bm (B j))
    (hBm_hit : ∀ j : Fin m, ∃ x ∈ Bm, ∃ y ∈ B j, H.Adj x y)
    (hBm_dom : 3 ^ s *
      ({u : Fin n | u ∉ (Bm : Set (Fin n)) ∪ ⋃ j, (B j : Set (Fin n)) ∧
        ∀ b ∈ Bm, ¬ H.Adj u b}).ncard ≤ 2 * n * 2 ^ s) :
    let B' : Fin (m + 1) → Finset (Fin n) := Fin.lastCases Bm B
    (∀ i : Fin (m + 1), (B' i).Nonempty ∧ (H.induce (B' i : Set (Fin n))).Connected ∧
      (B' i).card ≤ 12 * s) ∧
    (Pairwise fun i j ↦ Disjoint (B' i) (B' j)) ∧
    (∀ i j : Fin (m + 1), i ≠ j → ∃ x ∈ B' i, ∃ y ∈ B' j, H.Adj x y) ∧
    (∀ i : Fin (m + 1),
      3 ^ s * ({u : Fin n | u ∉ ⋃ j, (B' j : Set (Fin n)) ∧ ∀ b ∈ B' i, ¬ H.Adj u b}).ncard ≤
        2 * n * 2 ^ s) := by
  intro B'
  have hunion_eq : (⋃ j : Fin (m + 1), (B' j : Set (Fin n))) =
      (Bm : Set (Fin n)) ∪ ⋃ j : Fin m, (B j : Set (Fin n)) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hzi⟩
      refine Fin.lastCases (fun hz ↦ .inl ?_) (fun j hz ↦ .inr ⟨j, ?_⟩) i hzi
      · simpa [B', Fin.lastCases_last] using hz
      · simpa [B', Fin.lastCases_castSucc] using hz
    · rintro (hz | ⟨j, hzj⟩)
      · exact ⟨Fin.last m, by simpa [B', Fin.lastCases_last] using hz⟩
      · exact ⟨j.castSucc, by simpa [B', Fin.lastCases_castSucc] using hzj⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [B']; rw [Fin.lastCases_last]; exact ⟨hBm_ne, hBm_conn, hBm_card⟩
    · dsimp only [B']; rw [Fin.lastCases_castSucc]; exact hB_props j
  · intro i₁ i₂
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) i₂
      dsimp only [B']; rw [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hBm_disj j₂
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne' ↦ ?_) i₂
      · dsimp only [B']; rw [Fin.lastCases_last, Fin.lastCases_castSucc]; exact (hBm_disj j₁).symm
      · dsimp only [B']; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hB_disj fun h ↦ hne' (congrArg Fin.castSucc h)
  · intro i₁ i₂
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) i₂
      dsimp only [B']; rw [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hBm_hit j₂
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne' ↦ ?_) i₂
      · dsimp only [B']; rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        obtain ⟨x, hx, y, hy, hxy⟩ := hBm_hit j₁
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · dsimp only [B']; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hB_adj j₁ j₂ fun h ↦ hne' (congrArg Fin.castSucc h)
  · intro i
    rw [hunion_eq]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [B']; rw [Fin.lastCases_last]; exact hBm_dom
    · dsimp only [B']; rw [Fin.lastCases_castSucc]
      have hsub : {u : Fin n | u ∉ (Bm : Set (Fin n)) ∪ ⋃ j', (B j' : Set (Fin n)) ∧
          ∀ b ∈ B j, ¬ H.Adj u b} ⊆
          {u : Fin n | u ∉ ⋃ j', (B j' : Set (Fin n)) ∧ ∀ b ∈ B j, ¬ H.Adj u b} :=
        fun _ ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (.inr h), h2⟩
      exact (Nat.mul_le_mul_left (3 ^ s) (Set.ncard_le_ncard hsub (Set.toFinite _))).trans
        (hB_dom j)

private lemma exists_branch_sets_completeGraph {t n : ℕ}
    {H : SimpleGraph (Fin n)}
    (hn_lo : ktThreshold t - ktThreshold t / 6 + 1 ≤ n)
    (hn_hi : n ≤ 2 * ktThreshold t)
    (hdeg : ∀ v : Fin n, ktThreshold t - ktThreshold t / 6 ≤ (H.neighborSet v).ncard)
    (hrob : ∀ W : Set (Fin n), W.ncard ≤ ktThreshold t / 6 → (H.induce Wᶜ).Connected) :
    ∀ m : ℕ, m ≤ t →
      ∃ B : Fin m → Finset (Fin n),
        (∀ i : Fin m, (B i).Nonempty ∧ (H.induce (B i : Set (Fin n))).Connected ∧
          (B i).card ≤ 12 * ktStepSize t) ∧
        (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
        (∀ i j : Fin m, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, H.Adj x y) ∧
        (∀ i : Fin m, 3 ^ ktStepSize t *
          ({u : Fin n | u ∉ ⋃ j, (B j : Set (Fin n)) ∧ ∀ b ∈ B i, ¬ H.Adj u b}).ncard ≤
            2 * n * 2 ^ ktStepSize t) := by
  classical
  let s := ktStepSize t
  let d := ktThreshold t
  let κ := d / 6
  have hs_pos : 1 ≤ s := by dsimp [s, ktStepSize]; omega
  have hκ_eq : κ = 12 * t * s + 1 := by
    have hd_eq : d = 6 * (12 * t * s + 1) := by dsimp [d, ktThreshold, s]; ring
    change d / 6 = 12 * t * s + 1
    rw [hd_eq, Nat.mul_div_right _ (by omega)]
  intro m hm
  induction m with
  | zero =>
    exact ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨B, hB_props, hB_disj, hB_adj, hB_dom⟩ := ih (by omega)
    let W_fin : Finset (Fin n) := Finset.univ.biUnion B
    let W : Set (Fin n) := ⋃ j : Fin m, (B j : Set (Fin n))
    have hW_eq : W = (W_fin : Set (Fin n)) := by ext z; simp [W, W_fin]
    have hW_le_κ : W.ncard ≤ κ := by
      rw [hW_eq, Set.ncard_coe_finset]
      have h1 : W_fin.card ≤ m * (12 * s) :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦ (hB_props i).2.2).trans
          (by simp [s]))
      have hm_lt : m * (12 * s) ≤ t * (12 * s) := Nat.mul_le_mul_right _ (by omega)
      have : t * (12 * s) = 12 * t * s := by ring
      omega
    let U : Set (Fin n) := Wᶜ
    let G_U : SimpleGraph U := H.induce U
    have hconn_U : G_U.Connected := hrob W hW_le_κ
    have hU_card_eq : Fintype.card U + W.ncard = n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hu := Set.ncard_union_eq disjoint_compl_right (Set.toFinite W) (Set.toFinite Wᶜ)
      rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hu
      dsimp only [U]; omega
    have hdeg_U : ∀ u : U, d - 2 * κ ≤ (G_U.neighborSet u).ncard := fun u ↦ by
      have hsub : H.neighborSet u.1 ⊆ Subtype.val '' G_U.neighborSet u ∪ W := by
        intro y hy
        by_cases hyW : y ∈ W
        · exact .inr hyW
        · exact .inl ⟨⟨y, hyW⟩, hy, rfl⟩
      have hn2 : (Subtype.val '' G_U.neighborSet u).ncard = (G_U.neighborSet u).ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      have hub := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have hdu := hdeg u.1
      omega
    have h6κ : 6 * κ ≤ d := Nat.mul_div_le d 6
    have hdeg_3 : ∀ u : U, Fintype.card U ≤ 3 * (G_U.neighborSet u).ncard := fun u ↦ by
      have hdu := hdeg_U u; omega
    let A : Fin m → Finset U := fun j ↦
      Finset.univ.filter fun u : U ↦ ∀ b ∈ B j, ¬ H.Adj u.1 b
    have hA_bound : ∀ j : Fin m, 3 ^ s * (A j).card ≤ 2 * n * 2 ^ s := fun j ↦ by
      have hcard_le : (A j).card ≤
          ({u : Fin n | u ∉ W ∧ ∀ b ∈ B j, ¬ H.Adj u b}).ncard := by
        rw [← Set.ncard_coe_finset (A j), ← Set.ncard_image_of_injective _ Subtype.val_injective]
        refine Set.ncard_le_ncard (fun z hz ↦ ?_) (Set.toFinite _)
        rcases hz with ⟨u, huA, rfl⟩
        exact ⟨u.2, (Finset.mem_filter.mp huA).2⟩
      exact (Nat.mul_le_mul_left (3 ^ s) hcard_le).trans (hB_dom j)
    have hpow := two_mul_six_pow_two_pow_le_three_pow (by omega : m < t)
    obtain ⟨B₀, hB₀_ne, hB₀_le, hB₀_dom, hB₀_hit⟩ :=
      exists_dominating_hitting_finset (by omega : 1 ≤ Fintype.card U) hdeg_3 hs_pos
        (by omega : Fintype.card U ≤ n) (by omega : n ≤ 3 * Fintype.card U) A hA_bound hpow
    obtain ⟨BU, hB₀_sub, hBU_card, hBU_conn⟩ :=
      exists_connected_superset_card_le hconn_U (fun u ↦ by have := hdeg_3 u; omega) hB₀_ne hB₀_le
    let Bm : Finset (Fin n) := BU.image Subtype.val
    have hBm_conn : (H.induce (Bm : Set (Fin n))).Connected := by
      obtain ⟨q₀⟩ := hBU_conn.nonempty
      refine (H.induce (Bm : Set (Fin n))).connected_iff_exists_forall_reachable.mpr
        ⟨⟨q₀.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ q₀.2)⟩, fun ⟨z, hz⟩ ↦ ?_⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨uz, huz, rfl⟩
      obtain ⟨w⟩ := hBU_conn.preconnected q₀ ⟨uz, huz⟩
      let hom : G_U.induce (BU : Set U) →g H.induce (Bm : Set (Fin n)) :=
        ⟨fun q ↦ ⟨q.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ q.2)⟩, fun hab ↦ hab⟩
      exact ⟨w.map hom⟩
    refine ⟨Fin.lastCases Bm B, branch_sets_extend_aux B hB_props hB_disj hB_adj hB_dom
      ((hB₀_ne.mono hB₀_sub).image _) hBm_conn
      ((Finset.card_image_of_injective BU Subtype.val_injective).symm ▸ hBU_card) ?_ ?_ ?_⟩
    · intro j
      rw [Finset.disjoint_left]
      rintro x hxBm hxBj
      rcases Finset.mem_image.mp hxBm with ⟨u, _, rfl⟩
      exact u.2 (Set.mem_iUnion.mpr ⟨j, hxBj⟩)
    · intro j
      obtain ⟨u, huB₀, hu_notA⟩ := Finset.not_subset.mp (hB₀_hit j)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hu_notA
      obtain ⟨b, hbBj, hadj⟩ := hu_notA
      exact ⟨u.1, Finset.mem_image_of_mem _ (hB₀_sub huB₀), b, hbBj, hadj⟩
    · have hdom_sub : ({u : Fin n | u ∉ (Bm : Set (Fin n)) ∪ W ∧
          ∀ b ∈ Bm, ¬ H.Adj u b}).ncard ≤
          ({v : U | ∀ b ∈ B₀, ¬ G_U.Adj v b} : Set U).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        refine Set.ncard_le_ncard (fun z ⟨hz_not, hz_nadj⟩ ↦ ?_) (Set.toFinite _)
        have hzU : z ∈ U := fun hzW ↦ hz_not (.inr hzW)
        refine ⟨⟨z, hzU⟩, fun b hbB₀ hab ↦ ?_, rfl⟩
        exact hz_nadj b.1 (Finset.mem_image_of_mem _ (hB₀_sub hbB₀)) hab
      exact (Nat.mul_le_mul_left (3 ^ s) hdom_sub).trans hB₀_dom

private lemma isMinor_completeGraph_of_gt_ktThreshold {p t : ℕ} (hp : 1 ≤ p)
    {G₀ : SimpleGraph (Fin p)} (hdens : ktThreshold t * p < G₀.edgeSet.ncard) :
    IsMinor (completeGraph (Fin t)) G₀ := by
  have hd_ge6 : 6 ≤ ktThreshold t := by dsimp [ktThreshold]; omega
  obtain ⟨m, F, hFG₀, hm_lo, hm_hi, hdeg_F⟩ :=
    exists_dense_minor_of_gt_mul hp (by omega) hdens
  obtain ⟨n, H, hHF, hn_lo, hn_hi, hdeg_H, hrob_H⟩ :=
    exists_robust_minor_of_dense hd_ge6 hm_lo hm_hi hdeg_F
  obtain ⟨B, hB_props, hB_disj, hB_adj, _⟩ :=
    exists_branch_sets_completeGraph hn_lo hn_hi hdeg_H hrob_H t le_rfl
  have hKH : IsMinor (completeGraph (Fin t)) H := by
    rw [isMinor_iff]
    refine ⟨fun i ↦ (B i : Set (Fin n)), ?_⟩
    rw [isMinorModel_iff]
    refine ⟨fun i ↦ Finset.coe_nonempty.mpr (hB_props i).1,
      fun i ↦ (hB_props i).2.1,
      fun i j hij ↦ Finset.disjoint_coe.mpr (hB_disj hij),
      fun i j hij ↦ hB_adj i j hij⟩
  exact (hKH.trans hHF).trans hFG₀

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hexp_neg
    simpa using this
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_half

private lemma ktThreshold_le_real {t : ℕ} (ht : 2 ≤ t) :
    (ktThreshold t : ℝ) ≤ 1500 * (t : ℝ) * Real.sqrt (Real.log (t : ℝ)) := by
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlogt : (1 / 2 : ℝ) ≤ Real.log (t : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) ht_real)
  have hsqrt_lb : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (t : ℝ)) := by
    have hsq : (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [hsq]
    exact Real.sqrt_le_sqrt (by linarith)
  let ℓ := Nat.log 2 (2 * t)
  have hpow_le : (2 : ℝ) ^ ℓ ≤ (t : ℝ) ^ 2 := by
    have hnat : 2 ^ ℓ ≤ t * t := by
      calc 2 ^ ℓ ≤ 2 * t := Nat.pow_log_le_self 2 (by omega)
        _ ≤ t * t := Nat.mul_le_mul_right t ht
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hℓ_le : (ℓ : ℝ) ≤ 4 * Real.log (t : ℝ) := by
    have hlog_ineq := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ) hpow_le
    rw [Real.log_pow, Real.log_pow] at hlog_ineq
    push_cast at hlog_ineq
    nlinarith
  let L := ℓ + 1
  have hL_le : (L : ℝ) ≤ 6 * Real.log (t : ℝ) := by
    push_cast [L]
    linarith
  let q := Nat.sqrt L
  have hq_le : (q : ℝ) ≤ 3 * Real.sqrt (Real.log (t : ℝ)) := by
    have hq_sq : (q : ℝ) ^ 2 ≤ 9 * Real.log (t : ℝ) := by
      have hnat : q * q ≤ L := Nat.sqrt_le L
      have hcast : (q : ℝ) ^ 2 ≤ (L : ℝ) := by
        simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
      linarith
    have hrhs_eq : 3 * Real.sqrt (Real.log (t : ℝ)) = Real.sqrt (9 * Real.log (t : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hrhs_eq]
    exact (Real.sqrt_sq (Nat.cast_nonneg q)).symm.le.trans (Real.sqrt_le_sqrt hq_sq)
  have hs_le : (ktStepSize t : ℝ) ≤ 20 * Real.sqrt (Real.log (t : ℝ)) := by
    change ((2 * q + 7 : ℕ) : ℝ) ≤ 20 * Real.sqrt (Real.log (t : ℝ))
    push_cast
    linarith
  change ((72 * t * ktStepSize t + 6 : ℕ) : ℝ) ≤ 1500 * (t : ℝ) * Real.sqrt (Real.log (t : ℝ))
  push_cast
  nlinarith

end Helpers

/-- Kostochka–Thomason standard Lean axioms upper bound on `G.maxGrad`: if `2 ≤ t` and a finite
  graph `G`
excludes `completeGraph (Fin t)` as a minor, then
`G.maxGrad ≤ 1500 * (t : ℝ) * Real.sqrt (Real.log (t : ℝ))`. -/
theorem maxGrad_le_mul_sqrt_log_of_not_isMinor_completeGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t) (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    G.maxGrad ≤ 1500 * (t : ℝ) * Real.sqrt (Real.log (t : ℝ)) := by
  refine le_trans ?_ (ktThreshold_le_real ht)
  rw [G.maxGrad_eq_sSup_minor_density]
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro q (rfl | ⟨p, H, hp1, hHG, rfl⟩)
  · positivity
  · have hH_free : ¬ IsMinor (completeGraph (Fin t)) H := fun hKH ↦ hfree (hKH.trans hHG)
    have hle_nat : H.edgeSet.ncard ≤ ktThreshold t * p := by
      by_contra! hgt
      exact hH_free (isMinor_completeGraph_of_gt_ktThreshold hp1 hgt)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    rw [div_le_iff₀ hp_pos]
    exact_mod_cast hle_nat

/-- Existential Kostochka–Thomason bound on `SimpleGraph.maxGrad` for `K_t`-minor-free finite
graphs (`2 ≤ t`). -/
theorem exists_maxGrad_le_mul_sqrt_log_of_not_isMinor_completeGraph :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {V : Type*} [Finite V] (G : SimpleGraph V) {t : ℕ},
      2 ≤ t → ¬ IsMinor (completeGraph (Fin t)) G →
        G.maxGrad ≤ C₀ * (t : ℝ) * Real.sqrt (Real.log (t : ℝ)) :=
  ⟨1500, by positivity, fun {_} _ _ {_} ht hfree ↦
    maxGrad_le_mul_sqrt_log_of_not_isMinor_completeGraph ht hfree⟩

private lemma not_isMinor_completeGraph_succ_hadwigerNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ¬ IsMinor (completeGraph (Fin (G.hadwigerNumber + 1))) G := by
  intro hmin
  let instFT : Fintype V := Fintype.ofFinite _
  have hbdd : BddAbove {k : ℕ | IsMinor (completeGraph (Fin k)) G} :=
    ⟨Fintype.card V, fun k hk ↦ by simpa using hk.card_le⟩
  have hle : G.hadwigerNumber + 1 ≤ G.hadwigerNumber := by
    rw [hadwigerNumber_def]
    exact le_csSup hbdd hmin
  omega

/-- Explicit Kostochka–Thomason upper bound on `G.maxGrad` in terms of `G.hadwigerNumber`: for
every finite graph `G`, `G.maxGrad ≤ 6000 * h(G) * √(log h(G))`. -/
theorem maxGrad_le_mul_sqrt_log_hadwigerNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.maxGrad ≤ 6000 * (G.hadwigerNumber : ℝ) * Real.sqrt (Real.log (G.hadwigerNumber : ℝ)) := by
  set h := G.hadwigerNumber with hh_def
  by_cases hh : 2 ≤ h
  · have hfree : ¬ IsMinor (completeGraph (Fin (h + 1))) G :=
      hh_def ▸ G.not_isMinor_completeGraph_succ_hadwigerNumber
    have hkt := maxGrad_le_mul_sqrt_log_of_not_isMinor_completeGraph (by omega : 2 ≤ h + 1) hfree
    have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have h1_le_2h : ((h + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by push_cast; linarith
    have h1_le_sq : ((h + 1 : ℕ) : ℝ) ≤ (h : ℝ) ^ 2 := by push_cast; nlinarith
    have hlog_le : Real.log ((h + 1 : ℕ) : ℝ) ≤ 4 * Real.log (h : ℝ) := by
      have hl := Real.log_le_log (by positivity) h1_le_sq
      rw [Real.log_pow] at hl
      have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by linarith)
      push_cast at hl ⊢
      linarith
    have hsqrt_le : Real.sqrt (Real.log ((h + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (Real.log (h : ℝ)) := by
      have hrhs : 2 * Real.sqrt (Real.log (h : ℝ)) = Real.sqrt (4 * Real.log (h : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hrhs]
      exact Real.sqrt_le_sqrt hlog_le
    have hsqrt_nn : 0 ≤ Real.sqrt (Real.log ((h + 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
    have hlog_sqrt_nn : 0 ≤ Real.sqrt (Real.log (h : ℝ)) := Real.sqrt_nonneg _
    calc G.maxGrad
        ≤ 1500 * ((h + 1 : ℕ) : ℝ) * Real.sqrt (Real.log ((h + 1 : ℕ) : ℝ)) := hkt
      _ ≤ 1500 * (2 * (h : ℝ)) * (2 * Real.sqrt (Real.log (h : ℝ))) := by nlinarith
      _ = 6000 * (h : ℝ) * Real.sqrt (Real.log (h : ℝ)) := by ring
  · have hh_le1 : h ≤ 1 := by omega
    have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hK2 : IsMinor (completeGraph (Fin 2)) G := by
        rw [isMinor_iff]
        let P : Fin 2 → Set V := ![{u}, {v}]
        refine ⟨P, ?_⟩
        rw [isMinorModel_iff]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
        · fin_cases i <;> simp [P]
        · fin_cases i
          · refine (G.induce (P 0)).connected_iff_exists_forall_reachable.mpr
              ⟨⟨u, rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
            change z = u at hz; subst hz; exact Reachable.refl _
          · refine (G.induce (P 1)).connected_iff_exists_forall_reachable.mpr
              ⟨⟨v, rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
            change z = v at hz; subst hz; exact Reachable.refl _
        · fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · simp [P, huv.ne]
          · simp [P, huv.ne.symm]
          · exact (hij rfl).elim
        · fin_cases i <;> fin_cases j
          · exact (hij.ne rfl).elim
          · exact ⟨u, by simp [P], v, by simp [P], huv⟩
          · exact ⟨v, by simp [P], u, by simp [P], huv.symm⟩
          · exact (hij.ne rfl).elim
      let instFT : Fintype V := Fintype.ofFinite _
      have hbdd : BddAbove {k : ℕ | IsMinor (completeGraph (Fin k)) G} :=
        ⟨Fintype.card V, fun k hk ↦ by simpa using hk.card_le⟩
      have h2_le : 2 ≤ h := by
        rw [hh_def, hadwigerNumber_def]
        exact le_csSup hbdd hK2
      omega
    have hmg0 : G.maxGrad = 0 := by
      apply le_antisymm _ ((G.grad_nonneg 0).trans (G.grad_le_maxGrad 0))
      rw [G.maxGrad_eq_sSup_minor_density]
      refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
      rintro q (rfl | ⟨p, H, -, hHG, rfl⟩)
      · exact le_rfl
      · have hH_bot : H = ⊥ := hHG.eq_bot_of_eq_bot hbot
        subst hH_bot
        simp
    rw [hmg0]
    interval_cases h <;> simp

/-- Uniform standard Lean axioms lower and Kostochka–Thomason upper bounds relating `G.maxGrad` and
`G.hadwigerNumber` across all finite graphs `G`. -/
theorem exists_hadwigerNumber_maxGrad_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      ((G.hadwigerNumber : ℝ) - 1) / 2 ≤ G.maxGrad ∧
        G.maxGrad ≤
          C * (G.hadwigerNumber : ℝ) * Real.sqrt (Real.log (G.hadwigerNumber : ℝ)) :=
  ⟨6000, by positivity, fun G ↦
    ⟨G.hadwigerNumber_sub_one_div_two_le_maxGrad, G.maxGrad_le_mul_sqrt_log_hadwigerNumber⟩⟩

end SimpleGraph
