module

public import PaperLib.Computability.QueryComplexity.CanonicalGraphTester
public import PaperLib.Combinatorics.Hypergraph.Regularity.HomDensityCounting

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Concentration and Induced-Regularity Counting for Dense-Graph Testing

This module develops uniform induced-sample concentration inequalities and a regularity
partition-to-induced-subgraph counting bridge for dense-graph property testing strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.QueryComplexity.avg_emb_comp_eq`,
  `PaperLib.QueryComplexity.avg_emb_canonAcceptProb_eq`: two-stage uniform sampling via
  `τ : Fin m ↪ Fin s` and `σ : Fin s ↪ V`.
- `PaperLib.QueryComplexity.card_filter_sample_canon_low_le`: Markov concentration for
  `canonAcceptProb w (G.comap σ)`.
- `PaperLib.QueryComplexity.card_filter_sample_labeledEditEdges_gt_le`: Chebyshev second-moment
  concentration for the normalized labeled edit distance of a uniform `s`-vertex sample.
- `PaperLib.QueryComplexity.abs_indSubgraphProb_sub_of_partition_approx`,
  `PaperLib.QueryComplexity.abs_canonAcceptProb_sub_of_partition_approx`: partition-to-induced
  subgraph counting bridge for bounded canonical weights.

## References

- O. Goldreich and L. Trevisan, *Three theorems regarding testing graph properties*, Random
  Structures Algorithms 23 (2003), no. 1, 23–57.
- E. Fischer and I. Newman, *Testing versus estimation of graph properties*, SIAM J. Comput. 37
  (2007), no. 2, 482–501.
- L. Lovász, *Large Networks and Graph Limits*, Amer. Math. Soc. Colloq. Publ. 60, 2012.
-/

public section

open scoped Finset
open QueryComplexity

namespace PaperLib.QueryComplexity

/-! ### Part 1: Embedding Composition and Canonical Sample Concentration -/

section SampleConcentration

private noncomputable def permOfEmb {V : Type*} [Fintype V] {m : ℕ}
    (ρ₁ ρ₂ : Fin m ↪ V) : Equiv.Perm V := by
  classical
  let e₁ : Fin m ≃ Set.range ρ₁ := Equiv.ofInjective ρ₁ ρ₁.injective
  let e₂ : Fin m ≃ Set.range ρ₂ := Equiv.ofInjective ρ₂ ρ₂.injective
  have hcard : Fintype.card ↥(Set.range ρ₁)ᶜ = Fintype.card ↥(Set.range ρ₂)ᶜ := by
    have h1 := Fintype.card_congr (Equiv.Set.sumCompl (Set.range ρ₁))
    have h2 := Fintype.card_congr (Equiv.Set.sumCompl (Set.range ρ₂))
    rw [Fintype.card_sum, Fintype.card_congr e₁.symm] at h1
    rw [Fintype.card_sum, Fintype.card_congr e₂.symm] at h2; omega
  exact (Equiv.Set.sumCompl (Set.range ρ₁)).symm.trans
    ((Equiv.sumCongr (e₁.symm.trans e₂) (Fintype.equivOfCardEq hcard)).trans
      (Equiv.Set.sumCompl (Set.range ρ₂)))

private lemma permOfEmb_apply {V : Type*} [Fintype V] {m : ℕ}
    (ρ₁ ρ₂ : Fin m ↪ V) (i : Fin m) : permOfEmb ρ₁ ρ₂ (ρ₁ i) = ρ₂ i := by
  classical
  dsimp only [permOfEmb]
  have hmem : ρ₁ i = (Equiv.Set.sumCompl (Set.range ρ₁)) (Sum.inl ⟨ρ₁ i, i, rfl⟩) := rfl
  conv_lhs => arg 2; rw [hmem]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  have h1 : (Equiv.ofInjective ρ₁ ρ₁.injective).symm ⟨ρ₁ i, i, rfl⟩ = i :=
    (Equiv.ofInjective ρ₁ ρ₁.injective).symm_apply_apply i
  simp only [h1]; rfl

private lemma card_fiber_emb_comp_eq {V : Type*} [Fintype V] {m s : ℕ}
    (τ : Fin m ↪ Fin s) (ρ₁ ρ₂ : Fin m ↪ V)
    [DecidablePred fun σ : Fin s ↪ V ↦ τ.trans σ = ρ₁]
    [DecidablePred fun σ : Fin s ↪ V ↦ τ.trans σ = ρ₂] :
    #(Finset.univ.filter fun σ : Fin s ↪ V ↦ τ.trans σ = ρ₁) =
      #(Finset.univ.filter fun σ : Fin s ↪ V ↦ τ.trans σ = ρ₂) := by
  let π := permOfEmb ρ₁ ρ₂
  refine Finset.card_bij' (fun σ _ ↦ σ.trans π.toEmbedding)
    (fun σ' _ ↦ σ'.trans π.symm.toEmbedding) ?_ ?_ (fun _ _ ↦ by ext i; simp)
    (fun _ _ ↦ by ext i; simp)
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; ext i
    exact (congrArg π (DFunLike.congr_fun hσ i)).trans (permOfEmb_apply ρ₁ ρ₂ i)
  · intro σ' hσ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢; ext i
    exact (congrArg π.symm (DFunLike.congr_fun hσ' i)).trans
      (by rw [← permOfEmb_apply ρ₁ ρ₂ i, π.symm_apply_apply])

private lemma sum_emb_comp_eq_of_fixed {V : Type*} [Fintype V] {m s : ℕ} (hms : m ≤ s)
    (hsV : s ≤ Fintype.card V) (τ : Fin m ↪ Fin s) (f : (Fin m ↪ V) → ℝ) :
    (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * ∑ σ : Fin s ↪ V, f (τ.trans σ) =
      (Fintype.card (Fin m ↪ V) : ℝ)⁻¹ * ∑ ρ : Fin m ↪ V, f ρ := by
  classical
  have hne_m : Nonempty (Fin m ↪ V) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hms.trans hsV)
  have hne_s : Nonempty (Fin s ↪ V) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hsV)
  let ρ₀ : Fin m ↪ V := Classical.arbitrary _
  let c : ℕ := #(Finset.univ.filter fun σ : Fin s ↪ V ↦ τ.trans σ = ρ₀)
  have hsum_eq : ∀ g : (Fin m ↪ V) → ℝ,
      ∑ σ : Fin s ↪ V, g (τ.trans σ) = (c : ℝ) * ∑ ρ : Fin m ↪ V, g ρ := fun g ↦ by
    rw [← Finset.sum_fiberwise Finset.univ (fun σ : Fin s ↪ V ↦ τ.trans σ) (fun σ ↦ g (τ.trans σ))]
    have hfib : ∀ ρ : Fin m ↪ V,
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin s ↪ V ↦ τ.trans σ = ρ), g (τ.trans σ) =
          (c : ℝ) * g ρ := fun ρ ↦ by
      rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
        Finset.sum_const, nsmul_eq_mul, card_fiber_emb_comp_eq τ ρ ρ₀]
    simp_rw [hfib, ← Finset.mul_sum]
  have hcard_rel : (Fintype.card (Fin s ↪ V) : ℝ) = (c : ℝ) * (Fintype.card (Fin m ↪ V) : ℝ) := by
    simpa using hsum_eq (fun _ ↦ 1)
  have hcard_m_ne : (Fintype.card (Fin m ↪ V) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_s_ne : (Fintype.card (Fin s ↪ V) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_ne : (c : ℝ) ≠ 0 :=
    fun hc0 ↦ by rw [hc0, zero_mul] at hcard_rel; exact hcard_s_ne hcard_rel
  rw [hsum_eq f, hcard_rel]; field_simp

/-- Averaging `f (τ.trans σ)` over uniform `τ : Fin m ↪ Fin s` and `σ : Fin s ↪ V` equals the
uniform average of `f` over `ρ : Fin m ↪ V`. -/
theorem avg_emb_comp_eq {V : Type*} [Fintype V] {m s : ℕ} (hms : m ≤ s)
    (hsV : s ≤ Fintype.card V) (f : (Fin m ↪ V) → ℝ) :
    (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ *
        ∑ σ : Fin s ↪ V,
          (Fintype.card (Fin m ↪ Fin s) : ℝ)⁻¹ * ∑ τ : Fin m ↪ Fin s, f (τ.trans σ) =
      (Fintype.card (Fin m ↪ V) : ℝ)⁻¹ * ∑ ρ : Fin m ↪ V, f ρ := by
  have hne_ms : Nonempty (Fin m ↪ Fin s) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hms)
  have hcard_ms_ne : (Fintype.card (Fin m ↪ Fin s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * ∑ σ : Fin s ↪ V,
          (Fintype.card (Fin m ↪ Fin s) : ℝ)⁻¹ * ∑ τ : Fin m ↪ Fin s, f (τ.trans σ)
      = (Fintype.card (Fin m ↪ Fin s) : ℝ)⁻¹ * ∑ τ : Fin m ↪ Fin s,
          (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * ∑ σ : Fin s ↪ V, f (τ.trans σ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]; ring
    _ = (Fintype.card (Fin m ↪ Fin s) : ℝ)⁻¹ * ∑ _τ : Fin m ↪ Fin s,
          (Fintype.card (Fin m ↪ V) : ℝ)⁻¹ * ∑ ρ : Fin m ↪ V, f ρ := by
        congr 1; exact Finset.sum_congr rfl fun τ _ ↦ sum_emb_comp_eq_of_fixed hms hsV τ f
    _ = (Fintype.card (Fin m ↪ V) : ℝ)⁻¹ * ∑ ρ : Fin m ↪ V, f ρ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard_ms_ne, one_mul]

/-- The expected canonical acceptance probability on a uniform `s`-vertex sample `G.comap σ`
equals `canonAcceptProb w G`. -/
theorem avg_emb_canonAcceptProb_eq {V : Type*} [Fintype V] {m s : ℕ} (hms : m ≤ s)
    (hsV : s ≤ Fintype.card V) (w : SimpleGraph (Fin m) → ℝ) (G : SimpleGraph V) :
    (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * ∑ σ : Fin s ↪ V, canonAcceptProb w (G.comap σ) =
      canonAcceptProb w G := by
  simp_rw [canonAcceptProb_eq_avg_emb]
  exact avg_emb_comp_eq hms hsV (fun ρ ↦ w (G.comap ρ))

/-- Markov concentration bound: if `0 ≤ w F ≤ 1` and `1 - η ≤ canonAcceptProb w G`, then at most a
`2 * η` fraction of `s`-vertex samples `σ : Fin s ↪ V` satisfy
`canonAcceptProb w (G.comap σ) < 1 / 2`. -/
theorem card_filter_sample_canon_low_le {V : Type*} [Fintype V] {m s : ℕ} (hms : m ≤ s)
    (hsV : s ≤ Fintype.card V) {w : SimpleGraph (Fin m) → ℝ} (hw : ∀ F, 0 ≤ w F ∧ w F ≤ 1)
    {G : SimpleGraph V} {η : ℝ} (_hη : 0 ≤ η) (hacc : 1 - η ≤ canonAcceptProb w G) :
    (#(@Finset.filter _ (fun σ : Fin s ↪ V ↦ canonAcceptProb w (G.comap σ) < 1 / 2)
      (Classical.decPred _) Finset.univ) : ℝ) ≤ 2 * η * (Fintype.card (Fin s ↪ V) : ℝ) := by
  let S := @Finset.filter _ (fun σ : Fin s ↪ V ↦ canonAcceptProb w (G.comap σ) < 1 / 2)
    (Classical.decPred _) Finset.univ
  have hle_one : ∀ σ : Fin s ↪ V, canonAcceptProb w (G.comap σ) ≤ 1 := fun σ ↦
    canonAcceptProb_le_one (fun F ↦ (hw F).2) (G.comap σ)
  have hsum_ind : (∑ σ : Fin s ↪ V,
    if canonAcceptProb w (G.comap σ) < 1 / 2 then (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * (#S : ℝ) := by
    rw [← Finset.sum_filter (p := fun σ : Fin s ↪ V ↦ canonAcceptProb w (G.comap σ) < 1 / 2),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_one_sub : ∑ σ : Fin s ↪ V, (1 - canonAcceptProb w (G.comap σ)) =
      (Fintype.card (Fin s ↪ V) : ℝ) * (1 - canonAcceptProb w G) := by
    have havg := avg_emb_canonAcceptProb_eq hms hsV w G
    have hne : Nonempty (Fin s ↪ V) :=
      Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hsV)
    have hcard_ne : (Fintype.card (Fin s ↪ V) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_canon : ∑ σ : Fin s ↪ V, canonAcceptProb w (G.comap σ) =
        (Fintype.card (Fin s ↪ V) : ℝ) * canonAcceptProb w G := by
      rw [← havg, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hsum_canon]; ring
  have hmain : (1 / 2 : ℝ) * (#S : ℝ) ≤ (Fintype.card (Fin s ↪ V) : ℝ) * η := calc
    (1 / 2 : ℝ) * (#S : ℝ) = ∑ σ : Fin s ↪ V,
        if canonAcceptProb w (G.comap σ) < 1 / 2 then (1 / 2 : ℝ) else 0 := hsum_ind.symm
    _ ≤ ∑ σ : Fin s ↪ V, (1 - canonAcceptProb w (G.comap σ)) := Finset.sum_le_sum fun σ _ ↦ by
        split_ifs <;> linarith [hle_one σ]
    _ = (Fintype.card (Fin s ↪ V) : ℝ) * (1 - canonAcceptProb w G) := hsum_one_sub
    _ ≤ (Fintype.card (Fin s ↪ V) : ℝ) * η := by gcongr; linarith
  linarith

end SampleConcentration

/-! ### Part 2: Chebyshev Sample Concentration for Labeled Edit Distance -/

section SampleEditConcentration

open scoped symmDiff

private noncomputable def edgeDisagree {V : Type*} (G G' : SimpleGraph V) (u v : V) : ℝ := by
  classical exact if G.Adj u v ≠ G'.Adj u v then 1 else 0

private lemma edgeDisagree_self {V : Type*} (G G' : SimpleGraph V) (u : V) :
    edgeDisagree G G' u u = 0 := by classical simp [edgeDisagree]

private lemma edgeDisagree_mem_Icc {V : Type*} (G G' : SimpleGraph V) (u v : V) :
    0 ≤ edgeDisagree G G' u v ∧ edgeDisagree G G' u v ≤ 1 := by
  classical dsimp only [edgeDisagree]; split_ifs <;> norm_num

private lemma edgeDisagree_comap {V W : Type*} (G G' : SimpleGraph V) (σ : W ↪ V) (a b : W) :
    edgeDisagree (G.comap σ) (G'.comap σ) a b = edgeDisagree G G' (σ a) (σ b) := by
  classical simp [edgeDisagree, SimpleGraph.comap_adj]

private lemma sum_edgeDisagree_eq_two_mul_labeledEditEdges {V : Type*} [Fintype V]
    (G G' : SimpleGraph V) :
    ∑ u : V, ∑ v : V, edgeDisagree G G' u v = 2 * (G.labeledEditEdges G' : ℝ) := by
  classical
  let E : Finset (Sym2 V) := G.edgeFinset ∆ G'.edgeFinset
  let P : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ≠ G'.Adj p.1 p.2
  have hiff : ∀ u v : V, s(u, v) ∈ E ↔ G.Adj u v ≠ G'.Adj u v := fun u v ↦ by
    simp only [E, Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ne_eq]
    by_cases h1 : G.Adj u v <;> by_cases h2 : G'.Adj u v <;> simp [h1, h2]
  have hsum : ∑ u : V, ∑ v : V, edgeDisagree G G' u v = (#P : ℝ) := by
    rw [← Fintype.sum_prod_type']
    simp only [edgeDisagree, P, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ E := fun p hp ↦ (hiff p.1 p.2).mpr (Finset.mem_filter.mp hp).2
  have hfib : ∀ e ∈ E, #{p ∈ P | s(p.1, p.2) = e} = 2 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y ≠ G'.Adj x y := (hiff x y).mp he
      have hne : x ≠ y := fun h ↦ by subst h; simp at hxy
      have hset : P.filter (fun p : V × V ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, P, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, huv⟩ ↦ Sym2.eq_iff.mp huv, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hxy, rfl⟩
        · exact ⟨by simpa [G.adj_comm, G'.adj_comm] using hxy, Sym2.eq_swap⟩
      rw [hset, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1)]
  have hcard : #P = 2 * #E := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2))
      (fun p hp ↦ Finset.mem_coe.mpr (hmaps p hp)),
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum, hcard, SimpleGraph.labeledEditEdges_eq_card_symmDiff]; push_cast; ring

private noncomputable def pairEmbEquiv {V : Type*} [Fintype V] [DecidableEq V] :
    (Fin 2 ↪ V) ≃ {p : V × V // p ∈ Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2} where
  toFun ρ := ⟨(ρ 0, ρ 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ρ.injective.ne (by decide)⟩⟩
  invFun p := ⟨fun i ↦ if i = 0 then p.1.1 else p.1.2, fun a b hab ↦ by
    have hne : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp p.2).2
    fin_cases a <;> fin_cases b <;> simp_all [hne.symm]⟩
  left_inv ρ := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma sum_emb2_edgeDisagree {V : Type*} [Fintype V] (G G' : SimpleGraph V) :
    ∑ ρ : Fin 2 ↪ V, edgeDisagree G G' (ρ 0) (ρ 1) = 2 * (G.labeledEditEdges G' : ℝ) := by
  classical
  rw [← sum_edgeDisagree_eq_two_mul_labeledEditEdges G G',
    ← Equiv.sum_comp (pairEmbEquiv (V := V)).symm]
  have heq : ∑ p : {p : V × V // p ∈ Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2},
        edgeDisagree G G' ((pairEmbEquiv.symm p) 0) ((pairEmbEquiv.symm p) 1) =
      ∑ p : {p : V × V // p ∈ Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2},
        edgeDisagree G G' p.1.1 p.1.2 := Finset.sum_congr rfl fun p _ ↦ by simp [pairEmbEquiv]
  rw [heq, Finset.sum_coe_sort (Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2)
    (fun p : V × V ↦ edgeDisagree G G' p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v; · subst huv; simp [edgeDisagree_self]
  · simp [huv]

private lemma card_fin_two_emb {V : Type*} [Fintype V] :
    Fintype.card (Fin 2 ↪ V) = Fintype.card V * (Fintype.card V - 1) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos; · simp [h0]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hn, Nat.descFactorial_succ, Nat.descFactorial_one]; simp [Nat.mul_comm]

private lemma card_fin_four_emb {V : Type*} [Fintype V] :
    Fintype.card (Fin 4 ↪ V) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]; ring

private lemma two_mul_labeledEditEdges_le {V : Type*} [Fintype V]
    (hV1 : 1 ≤ Fintype.card V) (G G' : SimpleGraph V) :
    2 * (G.labeledEditEdges G' : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have hle := SimpleGraph.labeledEditEdges_le_choose_two G G'
  have hnat : 2 * G.labeledEditEdges G' ≤ Fintype.card V * (Fintype.card V - 1) := by
    have hch := Nat.choose_two_right (Fintype.card V); omega
  exact_mod_cast (by simpa [Nat.cast_sub hV1] using (Nat.cast_le (α := ℝ)).mpr hnat :
    (2 * G.labeledEditEdges G' : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

private noncomputable def sampleEditAvg {V : Type*} {s : ℕ}
    (G G' : SimpleGraph V) (σ : Fin s ↪ V) : ℝ :=
  (Fintype.card (Fin 2 ↪ Fin s) : ℝ)⁻¹ * ∑ τ : Fin 2 ↪ Fin s, edgeDisagree G G' (σ (τ 0)) (σ (τ 1))

private lemma sampleEditAvg_mem_Icc {V : Type*} {s : ℕ}
    (G G' : SimpleGraph V) (σ : Fin s ↪ V) :
    0 ≤ sampleEditAvg G G' σ ∧ sampleEditAvg G G' σ ≤ 1 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ (edgeDisagree_mem_Icc _ _ _ _).1), ?_⟩
  unfold sampleEditAvg
  by_cases h0 : Fintype.card (Fin 2 ↪ Fin s) = 0; · simp [h0]
  · rw [inv_mul_eq_div, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact (Finset.sum_le_sum fun _ _ ↦ (edgeDisagree_mem_Icc _ _ _ _).2).trans_eq (by simp)

private lemma sampleEditAvg_eq_div {V : Type*} {s : ℕ} (hs2 : 2 ≤ s)
    (G G' : SimpleGraph V) (σ : Fin s ↪ V) :
    sampleEditAvg G G' σ =
      2 * ((G.comap σ).labeledEditEdges (G'.comap σ) : ℝ) / ((s : ℝ) * ((s : ℝ) - 1)) := by
  unfold sampleEditAvg
  have hsum : ∑ τ : Fin 2 ↪ Fin s, edgeDisagree G G' (σ (τ 0)) (σ (τ 1)) =
      2 * ((G.comap σ).labeledEditEdges (G'.comap σ) : ℝ) := by
    simp_rw [← edgeDisagree_comap G G' σ]; exact sum_emb2_edgeDisagree (G.comap σ) (G'.comap σ)
  have hcard : (Fintype.card (Fin 2 ↪ Fin s) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
    rw [card_fin_two_emb, Fintype.card_fin]; simp [Nat.cast_sub (by omega : 1 ≤ s)]
  rw [hsum, hcard, inv_mul_eq_div]

private lemma avg_sampleEditAvg_eq {V : Type*} [Fintype V] {s : ℕ} (hs2 : 2 ≤ s)
    (hsV : s ≤ Fintype.card V) (G G' : SimpleGraph V) :
    (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * ∑ σ : Fin s ↪ V, sampleEditAvg G G' σ =
      2 * (G.labeledEditEdges G' : ℝ) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  have hcomp := avg_emb_comp_eq (V := V) hs2 hsV (fun ρ ↦ edgeDisagree G G' (ρ 0) (ρ 1))
  have hcard : (Fintype.card (Fin 2 ↪ V) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [card_fin_two_emb]; simp [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  have hlhs : (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * ∑ σ : Fin s ↪ V, sampleEditAvg G G' σ =
      (Fintype.card (Fin 2 ↪ V) : ℝ)⁻¹ * ∑ ρ : Fin 2 ↪ V, edgeDisagree G G' (ρ 0) (ρ 1) := by
    simpa [sampleEditAvg] using hcomp
  rw [hlhs, sum_emb2_edgeDisagree, hcard, inv_mul_eq_div]

private noncomputable def disjPairFinset (s : ℕ) :
    Finset ((Fin 2 ↪ Fin s) × (Fin 2 ↪ Fin s)) :=
  Finset.univ.filter fun p ↦ p.1 0 ≠ p.2 0 ∧ p.1 0 ≠ p.2 1 ∧ p.1 1 ≠ p.2 0 ∧ p.1 1 ≠ p.2 1

private noncomputable def fin4EmbEquivDisjPair (s : ℕ) :
    (Fin 4 ↪ Fin s) ≃ {p : (Fin 2 ↪ Fin s) × (Fin 2 ↪ Fin s) // p ∈ disjPairFinset s} where
  toFun τ :=
    ⟨(⟨fun i ↦ τ ⟨i.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj (τ.injective hab))⟩,
      ⟨fun i ↦ τ ⟨i.1 + 2, by omega⟩, fun a b hab ↦
        Fin.ext (by have := Fin.mk.inj (τ.injective hab); omega)⟩), by
      simp only [disjPairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨τ.injective.ne (by decide), τ.injective.ne (by decide),
        τ.injective.ne (by decide), τ.injective.ne (by decide)⟩⟩
  invFun p :=
    ⟨fun i ↦ if hi : i.1 < 2 then p.1.1 ⟨i.1, hi⟩ else p.1.2 ⟨i.1 - 2, by omega⟩, fun a b hab ↦ by
      have hp := (Finset.mem_filter.mp p.2).2
      fin_cases a <;> fin_cases b <;>
        simp_all [p.1.1.injective.ne, p.1.2.injective.ne, hp.1, hp.1.symm, hp.2.1,
          hp.2.1.symm, hp.2.2.1, hp.2.2.1.symm, hp.2.2.2, hp.2.2.2.symm]⟩
  left_inv τ := by ext i; fin_cases i <;> rfl
  right_inv p := by ext i <;> fin_cases i <;> rfl

private lemma card_disjPairFinset (s : ℕ) :
    #(disjPairFinset s) = Fintype.card (Fin 4 ↪ Fin s) := by
  rw [← Fintype.card_coe (disjPairFinset s)]
  exact (Fintype.card_congr (fin4EmbEquivDisjPair s)).symm

private lemma prod_emb4_edgeDisagree_le {V : Type*} [Fintype V] (G G' : SimpleGraph V) :
    ∑ ρ : Fin 4 ↪ V, edgeDisagree G G' (ρ 0) (ρ 1) * edgeDisagree G G' (ρ 2) (ρ 3) ≤
      (2 * (G.labeledEditEdges G' : ℝ)) ^ 2 := by
  classical
  let ι₄ : (Fin 4 ↪ V) → (Fin 2 ↪ V) × (Fin 2 ↪ V) := fun ρ ↦
    (⟨fun i ↦ ρ ⟨i.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj (ρ.injective hab))⟩,
     ⟨fun i ↦ ρ ⟨i.1 + 2, by omega⟩, fun a b hab ↦
       Fin.ext (by have := Fin.mk.inj (ρ.injective hab); omega)⟩)
  have hι₄_inj : Function.Injective ι₄ := fun ρ₁ ρ₂ hEq ↦ by
    ext i; fin_cases i
    · exact congrArg (fun p : (Fin 2 ↪ V) × (Fin 2 ↪ V) ↦ p.1 0) hEq
    · exact congrArg (fun p : (Fin 2 ↪ V) × (Fin 2 ↪ V) ↦ p.1 1) hEq
    · exact congrArg (fun p : (Fin 2 ↪ V) × (Fin 2 ↪ V) ↦ p.2 0) hEq
    · exact congrArg (fun p : (Fin 2 ↪ V) × (Fin 2 ↪ V) ↦ p.2 1) hEq
  calc ∑ ρ : Fin 4 ↪ V, edgeDisagree G G' (ρ 0) (ρ 1) * edgeDisagree G G' (ρ 2) (ρ 3)
      = ∑ p ∈ Finset.univ.image ι₄,
          edgeDisagree G G' (p.1 0) (p.1 1) * edgeDisagree G G' (p.2 0) (p.2 1) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hι₄_inj h)]; rfl
    _ ≤ ∑ p : (Fin 2 ↪ V) × (Fin 2 ↪ V),
          edgeDisagree G G' (p.1 0) (p.1 1) * edgeDisagree G G' (p.2 0) (p.2 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
          mul_nonneg (edgeDisagree_mem_Icc _ _ _ _).1 (edgeDisagree_mem_Icc _ _ _ _).1
    _ = (∑ ρ₁ : Fin 2 ↪ V, edgeDisagree G G' (ρ₁ 0) (ρ₁ 1)) *
          (∑ ρ₂ : Fin 2 ↪ V, edgeDisagree G G' (ρ₂ 0) (ρ₂ 1)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
    _ = (2 * (G.labeledEditEdges G' : ℝ)) ^ 2 := by rw [sum_emb2_edgeDisagree, sq]

private lemma avg_sampleEditAvg_sq_le_four_le {V : Type*} [Fintype V] {s : ℕ}
    (hs4 : 4 ≤ s) (hV8 : 8 ≤ Fintype.card V) (hsV : s ≤ Fintype.card V) (G G' : SimpleGraph V) :
    let μ : ℝ :=
      2 * (G.labeledEditEdges G' : ℝ) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ) ^ 2 ≤
      μ ^ 2 + 4 / (s : ℝ) + 8 / (Fintype.card V : ℝ) := by
  intro μ
  set v : ℝ := (Fintype.card V : ℝ)
  set sr : ℝ := (s : ℝ)
  set M : ℝ := (Fintype.card (Fin s ↪ V) : ℝ)
  let N : ℝ := Fintype.card (Fin 2 ↪ Fin s)
  let g : (Fin 2 ↪ Fin s) × (Fin 2 ↪ Fin s) → (Fin s ↪ V) → ℝ := fun p σ ↦
    edgeDisagree G G' (σ (p.1 0)) (σ (p.1 1)) * edgeDisagree G G' (σ (p.2 0)) (σ (p.2 1))
  have hNpos : 0 < N := by
    dsimp [N]; rw [card_fin_two_emb, Fintype.card_fin]
    exact_mod_cast (Nat.mul_pos (by omega) (by omega) : 0 < s * (s - 1))
  have hV8' : (8 : ℝ) ≤ v := by simpa [v] using (Nat.cast_le (α := ℝ)).mpr hV8
  have hspos' : (4 : ℝ) ≤ sr := by simpa [sr] using (Nat.cast_le (α := ℝ)).mpr hs4
  have hMne : M ≠ 0 := by
    have : Nonempty (Fin s ↪ V) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hsV)
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq_exp : M⁻¹ * ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ) ^ 2 =
      N⁻¹ ^ 2 * (M⁻¹ * ∑ p : (Fin 2 ↪ Fin s) × (Fin 2 ↪ Fin s), ∑ σ : Fin s ↪ V, g p σ) := by
    have hpt : ∀ σ : Fin s ↪ V, (sampleEditAvg G G' σ) ^ 2 =
        N⁻¹ ^ 2 * ∑ p : (Fin 2 ↪ Fin s) × (Fin 2 ↪ Fin s), g p σ := fun σ ↦ by
      rw [sampleEditAvg, sq, mul_mul_mul_comm, ← sq]
      congr 1; rw [Finset.sum_mul, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
    simp_rw [hpt, ← Finset.mul_sum]; rw [Finset.sum_comm]; ring
  rw [hsq_exp]
  have hNeq : N = sr * (sr - 1) := by
    dsimp [N, sr]; rw [card_fin_two_emb, Fintype.card_fin]; simp [Nat.cast_sub (by omega : 1 ≤ s)]
  have hcard4V : (Fintype.card (Fin 4 ↪ V) : ℝ) = v * (v - 1) * (v - 2) * (v - 3) := by
    dsimp [v]; rw [card_fin_four_emb]; simp [Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_sub (by omega : 2 ≤ Fintype.card V), Nat.cast_sub (by omega : 3 ≤ Fintype.card V)]
  have hcard4s : (#(disjPairFinset s) : ℝ) = sr * (sr - 1) * (sr - 2) * (sr - 3) := by
    dsimp [sr]; rw [card_disjPairFinset, card_fin_four_emb, Fintype.card_fin]
    simp [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 2 ≤ s),
      Nat.cast_sub (by omega : 3 ≤ s)]
  let C := (v * (v - 1)) ^ 2 / (v * (v - 1) * (v - 2) * (v - 3))
  have hden4pos : 0 < v * (v - 1) * (v - 2) * (v - 3) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hdisj_term : ∀ p ∈ disjPairFinset s, M⁻¹ * ∑ σ : Fin s ↪ V, g p σ ≤ C * μ ^ 2 :=
    fun p hp ↦ by
    let τ : Fin 4 ↪ Fin s := (fin4EmbEquivDisjPair s).symm ⟨p, hp⟩
    have hmatch : ∑ σ : Fin s ↪ V, g p σ = ∑ σ : Fin s ↪ V,
        edgeDisagree G G' ((τ.trans σ) 0) ((τ.trans σ) 1) *
          edgeDisagree G G' ((τ.trans σ) 2) ((τ.trans σ) 3) := Finset.sum_congr rfl fun _ _ ↦ rfl
    change (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * _ ≤ _
    rw [hmatch, sum_emb_comp_eq_of_fixed hs4 hsV τ
      (fun ρ : Fin 4 ↪ V ↦ edgeDisagree G G' (ρ 0) (ρ 1) * edgeDisagree G G' (ρ 2) (ρ 3)), hcard4V]
    have hV0 : v ≠ 0 := (by linarith); have hV1 : v - 1 ≠ 0 := (by linarith)
    have hV2 : v - 2 ≠ 0 := (by linarith); have hV3 : v - 3 ≠ 0 := (by linarith)
    have hV0' : (Fintype.card V : ℝ) ≠ 0 := hV0
    have hV1' : (Fintype.card V : ℝ) - 1 ≠ 0 := hV1
    have h2 : 2 * (G.labeledEditEdges G' : ℝ) = μ * (v * (v - 1)) := by
      dsimp [μ, v]; field_simp [hV0', hV1']
    rw [inv_mul_eq_div, div_le_iff₀ hden4pos]
    calc ∑ ρ : Fin 4 ↪ V, edgeDisagree G G' (ρ 0) (ρ 1) * edgeDisagree G G' (ρ 2) (ρ 3)
        ≤ (2 * (G.labeledEditEdges G' : ℝ)) ^ 2 := prod_emb4_edgeDisagree_le G G'
      _ = (μ * (v * (v - 1))) ^ 2 := by rw [h2]
      _ = C * μ ^ 2 * (v * (v - 1) * (v - 2) * (v - 3)) := by dsimp [C]; field_simp
  have hμ0 : 0 ≤ μ := div_nonneg (by positivity) (by nlinarith)
  have hμ1 : μ ≤ 1 := (div_le_one (by nlinarith)).mpr (two_mul_labeledEditEdges_le (by omega) G G')
  have hdisj_sum : N⁻¹ ^ 2 * (M⁻¹ * ∑ p ∈ disjPairFinset s, ∑ σ : Fin s ↪ V, g p σ) ≤
      μ ^ 2 + 8 / v := by
    have hsum1 : M⁻¹ * ∑ p ∈ disjPairFinset s, ∑ σ : Fin s ↪ V, g p σ ≤
        (#(disjPairFinset s) : ℝ) * (C * μ ^ 2) := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum hdisj_term).trans_eq (by simp)
    have hcoeff1 : N⁻¹ ^ 2 * (#(disjPairFinset s) : ℝ) ≤ 1 := by
      rw [hNeq, hcard4s, inv_pow, ← div_eq_inv_mul, div_le_one (by nlinarith)]; nlinarith
    have hcoeff2 : C ≤ 1 + 8 / v := by
      dsimp [C]; rw [div_le_iff₀ hden4pos]
      have hpoly : 0 ≤ 4 * v ^ 2 - 34 * v + 48 := by nlinarith
      have hdiff : (1 + 8 / v) * (v * (v - 1) * (v - 2) * (v - 3)) - (v * (v - 1)) ^ 2 =
          (v - 1) * (4 * v ^ 2 - 34 * v + 48) := by field_simp; ring
      nlinarith [mul_nonneg (show 0 ≤ v - 1 by linarith) hpoly]
    have hμsq_le : μ ^ 2 ≤ 1 := by nlinarith
    have hC0 : 0 ≤ C := div_nonneg (sq_nonneg _) hden4pos.le
    calc N⁻¹ ^ 2 * (M⁻¹ * ∑ p ∈ disjPairFinset s, ∑ σ : Fin s ↪ V, g p σ)
        ≤ (N⁻¹ ^ 2 * (#(disjPairFinset s) : ℝ)) * (C * μ ^ 2) :=
          (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (by ring)
      _ ≤ 1 * ((1 + 8 / v) * μ ^ 2) := by gcongr
      _ ≤ μ ^ 2 + (8 / v) * 1 := by
          have : (8 / v) * μ ^ 2 ≤ (8 / v) * 1 := by gcongr
          linarith
      _ = μ ^ 2 + 8 / v := by ring
  have hover_sum : N⁻¹ ^ 2 * (M⁻¹ * ∑ p ∈ Finset.univ \ disjPairFinset s, ∑ σ : Fin s ↪ V, g p σ) ≤
      4 / sr := by
    have hpt : ∀ p ∈ Finset.univ \ disjPairFinset s, M⁻¹ * ∑ σ : Fin s ↪ V, g p σ ≤ 1 :=
      fun p _ ↦ by
      rw [inv_mul_eq_div, div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) hMne.symm)]
      exact (Finset.sum_le_sum fun _ _ ↦ (mul_le_mul (edgeDisagree_mem_Icc _ _ _ _).2
        (edgeDisagree_mem_Icc _ _ _ _).2 (edgeDisagree_mem_Icc _ _ _ _).1 zero_le_one).trans_eq
        (one_mul 1)).trans_eq (by simp)
    have hsum2 : M⁻¹ * ∑ p ∈ Finset.univ \ disjPairFinset s, ∑ σ : Fin s ↪ V, g p σ ≤
        (#(Finset.univ \ disjPairFinset s) : ℝ) := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum hpt).trans_eq (by simp)
    have hcard_sdiff : (#(Finset.univ \ disjPairFinset s) : ℝ) =
        N ^ 2 - (#(disjPairFinset s) : ℝ) := by
      have hnat := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (disjPairFinset s))
      rw [Finset.card_univ, Fintype.card_prod, ← sq] at hnat
      have hreal : (#(Finset.univ \ disjPairFinset s) : ℝ) + (#(disjPairFinset s) : ℝ) =
          (Fintype.card (Fin 2 ↪ Fin s) : ℝ) ^ 2 := by exact_mod_cast hnat
      dsimp [N]; linarith
    have hsdiff_le : (#(Finset.univ \ disjPairFinset s) : ℝ) ≤ 4 / sr * N ^ 2 := by
      rw [hcard_sdiff, hNeq, hcard4s]
      have : 4 / sr * (sr * (sr - 1)) ^ 2 - sr * (sr - 1) * (4 * sr - 6) =
          sr * (sr - 1) * (4 * (sr - 1) - (4 * sr - 6)) := by field_simp
      have hpos1 : 0 ≤ sr * (sr - 1) := by nlinarith
      nlinarith [show (sr * (sr - 1)) ^ 2 - sr * (sr - 1) * (sr - 2) * (sr - 3) =
        sr * (sr - 1) * (4 * sr - 6) by ring]
    calc N⁻¹ ^ 2 * (M⁻¹ * ∑ p ∈ Finset.univ \ disjPairFinset s, ∑ σ : Fin s ↪ V, g p σ)
        ≤ N⁻¹ ^ 2 * (4 / sr * N ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum2.trans hsdiff_le) (by positivity)
      _ = 4 / sr := by
          rw [mul_left_comm, ← mul_assoc, inv_pow, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hNpos.ne'), mul_one]
  rw [← Finset.sum_sdiff (Finset.subset_univ (disjPairFinset s)), add_comm, mul_add, mul_add]
  linarith

private lemma sampleEditAvg_variance_le {V : Type*} [Fintype V] {s : ℕ}
    (hs2 : 2 ≤ s) (hV8 : 8 ≤ Fintype.card V) (hsV : s ≤ Fintype.card V) (G G' : SimpleGraph V) :
    let μ : ℝ :=
      2 * (G.labeledEditEdges G' : ℝ) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ * ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 ≤
      16 / (s : ℝ) + 8 / (Fintype.card V : ℝ) := by
  intro μ
  set v : ℝ := (Fintype.card V : ℝ)
  set M : ℝ := (Fintype.card (Fin s ↪ V) : ℝ)
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hV8' : (8 : ℝ) ≤ v := by simpa [v] using (Nat.cast_le (α := ℝ)).mpr hV8
  have hne_s : Nonempty (Fin s ↪ V) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hsV)
  have hMne : M ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hs4 : 4 ≤ s
  · have hmean : M⁻¹ * ∑ σ : Fin s ↪ V, sampleEditAvg G G' σ = μ :=
      avg_sampleEditAvg_eq hs2 hsV G G'
    have hvar_id : M⁻¹ * ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 =
        M⁻¹ * ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ) ^ 2 - μ ^ 2 := by
      have hexp : ∀ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 =
          (sampleEditAvg G G' σ) ^ 2 - 2 * μ * sampleEditAvg G G' σ + μ ^ 2 := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, mul_sub]
      have h2 : M⁻¹ * (2 * μ * ∑ σ : Fin s ↪ V, sampleEditAvg G G' σ) =
          2 * μ * (M⁻¹ * ∑ σ : Fin s ↪ V, sampleEditAvg G G' σ) := by ring
      have h3 : M⁻¹ * (M * μ ^ 2) = μ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hMne, one_mul]
      rw [h2, hmean, h3]; ring
    have hsq := avg_sampleEditAvg_sq_le_four_le hs4 hV8 hsV G G'
    have h4_16 : 4 / (s : ℝ) ≤ 16 / (s : ℝ) := by gcongr; norm_num
    linarith
  · have hs_le_3 : (s : ℝ) ≤ 3 := by exact_mod_cast (by omega : s ≤ 3)
    have hμ0 : 0 ≤ μ := div_nonneg (by positivity) (by nlinarith)
    have hμ1 : μ ≤ 1 :=
      (div_le_one (by nlinarith)).mpr (two_mul_labeledEditEdges_le (by omega) G G')
    have havg1 : M⁻¹ * ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 ≤ 1 := by
      rw [inv_mul_eq_div, div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) hMne.symm)]
      calc ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 ≤ ∑ _σ : Fin s ↪ V, (1 : ℝ) :=
          Finset.sum_le_sum fun σ _ ↦ by
            have := sampleEditAvg_mem_Icc G G' σ; nlinarith [this.1, this.2]
        _ = M := by simp [M]
    have h1_16 : (1 : ℝ) ≤ 16 / (s : ℝ) := by rw [one_le_div hspos]; linarith
    have hnonnegV : 0 ≤ 8 / v := by positivity
    linarith

/-- Chebyshev second-moment concentration for the normalized labeled edit distance of a uniform
`s`-vertex induced sample `σ : Fin s ↪ V`. -/
theorem card_filter_sample_labeledEditEdges_gt_le {V : Type*} [Fintype V] {s : ℕ}
    (hs2 : 2 ≤ s) (hV8 : 8 ≤ Fintype.card V) (hsV : s ≤ Fintype.card V) {δ : ℝ} (hδ : 0 < δ)
    (G G' : SimpleGraph V) :
    (#(@Finset.filter _ (fun σ : Fin s ↪ V ↦
        (G.labeledEditEdges G' : ℝ) / (Fintype.card V : ℝ) ^ 2 + 2 / (Fintype.card V : ℝ) + δ <
          ((G.comap σ).labeledEditEdges (G'.comap σ) : ℝ) / (s : ℝ) ^ 2)
      (Classical.decPred _) Finset.univ) : ℝ) ≤
      ((4 / (s : ℝ) + 2 / (Fintype.card V : ℝ)) / δ ^ 2) * (Fintype.card (Fin s ↪ V) : ℝ) := by
  let S := @Finset.filter _ (fun σ : Fin s ↪ V ↦
    (G.labeledEditEdges G' : ℝ) / (Fintype.card V : ℝ) ^ 2 + 2 / (Fintype.card V : ℝ) + δ <
      ((G.comap σ).labeledEditEdges (G'.comap σ) : ℝ) / (s : ℝ) ^ 2)
        (Classical.decPred _) Finset.univ
  set v : ℝ := (Fintype.card V : ℝ)
  set sr : ℝ := (s : ℝ)
  let μ : ℝ := 2 * (G.labeledEditEdges G' : ℝ) / (v * (v - 1))
  have hVpos : 0 < v := by
    simpa [v] using (Nat.cast_pos (α := ℝ)).mpr (by omega : 0 < Fintype.card V)
  have hV8' : (8 : ℝ) ≤ v := by simpa [v] using (Nat.cast_le (α := ℝ)).mpr hV8
  have hs2' : (2 : ℝ) ≤ sr := by simpa [sr] using (Nat.cast_le (α := ℝ)).mpr hs2
  have hμ_le : (1 / 2 : ℝ) * μ ≤ (G.labeledEditEdges G' : ℝ) / v ^ 2 + 2 / v := by
    have hdiff : (1 / 2 : ℝ) * μ - (G.labeledEditEdges G' : ℝ) / v ^ 2 =
        (G.labeledEditEdges G' : ℝ) / (v ^ 2 * (v - 1)) := by
      dsimp [μ]; have h1 : v ≠ 0 := hVpos.ne'; have h2 : v - 1 ≠ 0 := (by linarith)
      field_simp; ring
    have hcho := two_mul_labeledEditEdges_le (by omega) G G'
    have hbound : (G.labeledEditEdges G' : ℝ) / (v ^ 2 * (v - 1)) ≤ 2 / v := by
      rw [div_le_div_iff₀ (by nlinarith) hVpos]; nlinarith
    linarith
  have hsample_le : ∀ σ : Fin s ↪ V,
      ((G.comap σ).labeledEditEdges (G'.comap σ) : ℝ) / sr ^ 2 ≤
        (1 / 2 : ℝ) * sampleEditAvg G G' σ := fun σ ↦ by
    rw [sampleEditAvg_eq_div hs2, show (1 / 2 : ℝ) * (2 * ((G.comap σ).labeledEditEdges
      (G'.comap σ) : ℝ) / (sr * (sr - 1))) = ((G.comap σ).labeledEditEdges
      (G'.comap σ) : ℝ) / (sr * (sr - 1)) by ring]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by nlinarith) (by nlinarith)
  have hsum_bad : (4 * δ ^ 2) * (#S : ℝ) ≤ ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 := by
    calc (4 * δ ^ 2) * (#S : ℝ)
        = ∑ _σ ∈ S, (2 * δ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ σ ∈ S, (sampleEditAvg G G' σ - μ) ^ 2 := Finset.sum_le_sum fun σ hσ ↦ by
          have hgt := (Finset.mem_filter.mp hσ).2
          have hdiff : 2 * δ ≤ sampleEditAvg G G' σ - μ := by linarith [hμ_le, hsample_le σ]
          nlinarith
      _ ≤ ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
  have hvar := sampleEditAvg_variance_le hs2 hV8 hsV G G'; dsimp only at hvar
  have hne_s : Nonempty (Fin s ↪ V) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hsV)
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin s ↪ V) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_var : ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 ≤
      (16 / sr + 8 / v) * (Fintype.card (Fin s ↪ V) : ℝ) := by
    rwa [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hcard_pos] at hvar
  have h4δ : 0 < 4 * δ ^ 2 := by positivity
  calc (#S : ℝ) ≤ (4 * δ ^ 2)⁻¹ * ∑ σ : Fin s ↪ V, (sampleEditAvg G G' σ - μ) ^ 2 := by
        rw [← div_eq_inv_mul, le_div_iff₀ h4δ]; linarith
    _ ≤ (4 * δ ^ 2)⁻¹ * ((16 / sr + 8 / v) * (Fintype.card (Fin s ↪ V) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_var (by positivity)
    _ = ((4 / sr + 2 / v) / δ ^ 2) * (Fintype.card (Fin s ↪ V) : ℝ) := by field_simp; ring

end SampleEditConcentration

/-! ### Part 3: Partition-to-Induced-Subgraph Counting Bridge -/

section PartitionApprox

private lemma descFactorial_le_pow (N m : ℕ) : N.descFactorial m ≤ N ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le N m) ih

private lemma choose_two_cast_le_sq (m : ℕ) : ((m.choose 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h : m.choose 2 ≤ m ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact_mod_cast h

private lemma one_sub_descFactorial_div_pow_le (N m : ℕ) (hN : 0 < N) :
    1 - (N.descFactorial m : ℝ) / (N : ℝ) ^ m ≤ (m : ℝ) ^ 2 / (N : ℝ) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hNR m
    by_cases hmN : m < N
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hmN.le, pow_succ']
      have hle1 : (N.descFactorial m : ℝ) / (N : ℝ) ^ m ≤ 1 :=
        (div_le_one hpow).mpr (by exact_mod_cast descFactorial_le_pow N m)
      have hid : 1 - ((N : ℝ) - (m : ℝ)) * (N.descFactorial m : ℝ) / ((N : ℝ) * (N : ℝ) ^ m) =
          (1 - (N.descFactorial m : ℝ) / (N : ℝ) ^ m) +
            ((N.descFactorial m : ℝ) / (N : ℝ) ^ m) * ((m : ℝ) / (N : ℝ)) := by field_simp; ring
      have hstep : 1 - ((N : ℝ) - (m : ℝ)) * (N.descFactorial m : ℝ) / ((N : ℝ) * (N : ℝ) ^ m) ≤
          (m : ℝ) ^ 2 / (N : ℝ) + 1 * ((m : ℝ) / (N : ℝ)) := by
        rw [hid]; exact add_le_add ih (mul_le_mul_of_nonneg_right hle1 (by positivity))
      have halg : (m : ℝ) ^ 2 / (N : ℝ) + 1 * ((m : ℝ) / (N : ℝ)) ≤
          ((↑(m + 1) : ℝ) ^ 2) / (N : ℝ) := by
        push_cast; rw [one_mul, ← add_div, div_le_div_iff_of_pos_right hNR]; nlinarith
      linarith
    · rw [Nat.descFactorial_succ, Nat.sub_eq_zero_of_le (not_lt.mp hmN), zero_mul, Nat.cast_zero,
        zero_div, sub_zero, one_le_div hNR]
      have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (not_lt.mp hmN)
      push_cast; nlinarith

private noncomputable def embIndCount {V : Type*} [Fintype V] {m : ℕ}
    (H : SimpleGraph V) (R : SimpleGraph (Fin m)) : ℕ := by
  classical exact #(Finset.univ.filter fun σ : Fin m ↪ V ↦ H.comap σ = R)

private lemma abs_indSubgraphProb_sub_div_pow_le {V : Type*} [Fintype V] {m : ℕ}
    (H : SimpleGraph V) (R : SimpleGraph (Fin m)) (hm1 : 1 ≤ m)
    (hmV : 2 * m ^ 2 ≤ Fintype.card V) :
    |indSubgraphProb m H R - (embIndCount H R : ℝ) / (Fintype.card V : ℝ) ^ m| ≤
      (m : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
  classical
  have hVpos : 0 < Fintype.card V := by nlinarith
  have hne : Nonempty (Fin m ↪ V) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using (by nlinarith : m ≤ Fintype.card V))
  have hcard_emb : Fintype.card (Fin m ↪ V) = (Fintype.card V).descFactorial m := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  let D : ℝ := (Fintype.card V).descFactorial m
  let P : ℝ := (Fintype.card V : ℝ) ^ m
  have hDpos : 0 < D := by dsimp [D]; rw [← hcard_emb]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hPpos : 0 < P := pow_pos (Nat.cast_pos.mpr hVpos) m
  have hind : indSubgraphProb m H R = (embIndCount H R : ℝ) / D := by
    rw [indSubgraphProb_def, show (Fintype.card (Fin m ↪ V) : ℝ) = D by rw [hcard_emb],
      inv_mul_eq_div]
    congr 1; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2
  have hC_le : (embIndCount H R : ℝ) ≤ D := by
    dsimp [D]; rw [← hcard_emb]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
  have hDP : D ≤ P := by simpa [D, P] using (Nat.cast_le (α := ℝ)).mpr (descFactorial_le_pow _ m)
  have hdiff : (embIndCount H R : ℝ) / D - (embIndCount H R : ℝ) / P =
      ((embIndCount H R : ℝ) / D) * (1 - D / P) := by field_simp
  have h01 : 0 ≤ (embIndCount H R : ℝ) / D ∧ (embIndCount H R : ℝ) / D ≤ 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hDpos.le, (div_le_one hDpos).mpr hC_le⟩
  have h1D : 0 ≤ 1 - D / P := by rw [sub_nonneg, div_le_one hPpos]; exact hDP
  rw [hind, hdiff, abs_of_nonneg (mul_nonneg h01.1 h1D)]
  calc ((embIndCount H R : ℝ) / D) * (1 - D / P) ≤ 1 * (1 - D / P) :=
        mul_le_mul_of_nonneg_right h01.2 h1D
    _ ≤ (m : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
        rw [one_mul]; exact one_sub_descFactorial_div_pow_le (Fintype.card V) m hVpos

private def finSuccEquiv (n : ℕ) (ι : Type*) : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons (α := fun _ ↦ ι) p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma sum_abs_prod_sub_prod_le {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) (hp1 : ∑ a : ι, p a = 1) (hq1 : ∑ a : ι, q a = 1) :
    ∀ n : ℕ, ∑ f : Fin n → ι, |∏ i : Fin n, p (f i) - ∏ i : Fin n, q (f i)| ≤
      (n : ℝ) * ∑ a : ι, |p a - q a|
  | 0 => by simp
  | n + 1 => by
    rw [← Equiv.sum_comp (finSuccEquiv n ι).symm, Fintype.sum_prod_type]
    have hprod_p : ∑ g : Fin n → ι, ∏ j : Fin n, p (g j) = 1 := by
      have h := Fintype.prod_sum (fun (_ : Fin n) (a : ι) ↦ p a)
      simp only [hp1, Finset.prod_const_one] at h; exact h.symm
    have hpt : ∀ (a : ι) (g : Fin n → ι),
        |∏ i : Fin (n + 1), p (Fin.cons (α := fun _ ↦ ι) a g i) -
          ∏ i : Fin (n + 1), q (Fin.cons (α := fun _ ↦ ι) a g i)| ≤
          |p a - q a| * ∏ j : Fin n, p (g j) +
            q a * |∏ j : Fin n, p (g j) - ∏ j : Fin n, q (g j)| := fun a g ↦ by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show p a * (∏ j, p (g j)) - q a * (∏ j, q (g j)) =
          (p a - q a) * (∏ j, p (g j)) + q a * ((∏ j, p (g j)) - (∏ j, q (g j))) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hp0 (g j)),
        abs_of_nonneg (hq0 a)]
    calc ∑ a : ι, ∑ g : Fin n → ι, |∏ i : Fin (n + 1), p ((finSuccEquiv n ι).symm (a, g) i) -
            ∏ i : Fin (n + 1), q ((finSuccEquiv n ι).symm (a, g) i)|
        ≤ ∑ a : ι, ∑ g : Fin n → ι, (|p a - q a| * ∏ j : Fin n, p (g j) +
            q a * |∏ j : Fin n, p (g j) - ∏ j : Fin n, q (g j)|) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun g _ ↦ hpt a g
      _ = (∑ a : ι, |p a - q a|) * (∑ g : Fin n → ι, ∏ j : Fin n, p (g j)) +
            (∑ a : ι, q a) * ∑ g : Fin n → ι, |∏ j : Fin n, p (g j) - ∏ j : Fin n, q (g j)| := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∑ a : ι, |p a - q a|) * 1 + 1 * ((n : ℝ) * ∑ a : ι, |p a - q a|) := by
          rw [hprod_p, hq1]; gcongr; exact sum_abs_prod_sub_prod_le p q hp0 hq0 hp1 hq1 n
      _ = ((↑(n + 1) : ℝ)) * ∑ a : ι, |p a - q a| := by push_cast; ring

private lemma abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hf0' : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hf1' : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)
    have hg0' : ∀ i ∈ s, 0 ≤ g i := fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi)
    have hg1' : ∀ i ∈ s, g i ≤ 1 := fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi)
    have hga0 : 0 ≤ g a := hg0 a (Finset.mem_insert_self a s)
    have hga1 : g a ≤ 1 := hg1 a (Finset.mem_insert_self a s)
    rw [show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) by ring]
    calc |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)|
        ≤ |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          simpa only [← abs_mul] using abs_add_le _ _
      _ = |f a - g a| * (∏ i ∈ s, f i) + g a * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_of_nonneg (Finset.prod_nonneg hf0'), abs_of_nonneg hga0]
      _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ s, |f i - g i| := by
          gcongr; exacts [Finset.prod_le_one₀ hf0' hf1', ih hf0' hf1' hg0' hg1']
      _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      linarith [Finset.sum_union_inter (f := f) (s₁ := t a) (s₂ := s.biUnion t),
        Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ ↦ hf b]
    exact hu.trans (add_le_add le_rfl ih)

private noncomputable def twoCoordEquiv {m : ℕ} {u w : Fin m} (huw : u ≠ w) (κ : Type*) :
    (Fin m → κ) ≃ (κ × κ) × ({v : Fin m // v ≠ u ∧ v ≠ w} → κ) where
  toFun ψ := ((ψ u, ψ w), fun v ↦ ψ v.1)
  invFun p v := if hv1 : v = u then p.1.1 else if hv2 : v = w then p.1.2 else p.2 ⟨v, hv1, hv2⟩
  left_inv ψ := by
    ext v; by_cases hv1 : v = u; · simp [hv1]
    · by_cases hv2 : v = w <;> simp [hv1, hv2, huw.symm]
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦
    Prod.ext (Prod.ext (by simp) (by simp [huw.symm])) (funext fun v ↦ by simp [v.2.1, v.2.2])

private lemma prod_twoCoordEquiv {m : ℕ} {u w : Fin m} (huw : u ≠ w) {κ : Type*}
    (f : κ → ℝ) (p : κ × κ) (ψ' : {v : Fin m // v ≠ u ∧ v ≠ w} → κ) :
    (∏ v : Fin m, f ((twoCoordEquiv huw κ).symm (p, ψ') v)) =
      f p.1 * f p.2 * ∏ v : {v : Fin m // v ≠ u ∧ v ≠ w}, f (ψ' v) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase (Finset.univ.erase u) _
      (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩)]
  simp only [twoCoordEquiv, Equiv.coe_fn_symm_mk, dite_true, huw.symm, dite_false, ← mul_assoc]
  congr 1
  refine Finset.prod_bij (fun v hv ↦ ⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,
    (Finset.mem_erase.mp hv).1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr
      ⟨v.2.2, Finset.mem_erase.mpr ⟨v.2.1, Finset.mem_univ _⟩⟩, rfl⟩) fun v hv ↦ by
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1]

private lemma card_sub_two {m : ℕ} {u w : Fin m} (huw : u ≠ w) :
    Fintype.card {v : Fin m // v ≠ u ∧ v ≠ w} = m - 2 := by
  classical
  have h1 := Fintype.card_congr (Equiv.sumCompl (fun v : Fin m ↦ v = u ∨ v = w))
  have hnot : {v : Fin m // ¬(v = u ∨ v = w)} ≃ {v : Fin m // v ≠ u ∧ v ≠ w} :=
    Equiv.subtypeEquivRight fun _ ↦ not_or
  have h2 : Fintype.card {v : Fin m // v = u ∨ v = w} = 2 := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun v : Fin m ↦ v = u ∨ v = w) = {u, w}
      by ext v; simp, Finset.card_pair huw]
  rw [Fintype.card_sum, Fintype.card_congr hnot, h2, Fintype.card_fin] at h1; omega

private lemma sum_prod_pair_rel_le {κ : Type*} [Fintype κ] {m : ℕ}
    (rel : κ → κ → Prop) [DecidableRel rel] (w : κ → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hw0 : ∀ a, 0 ≤ w a) (hwsum : ∑ a : κ, w a = N) {B : ℝ} (hB0 : 0 ≤ B)
    (hrel : ∑ a : κ, ∑ b : κ, (if rel a b then w a * w b else 0) ≤ B * N ^ 2) :
    ∑ ψ : Fin m → κ with ∃ u v : Fin m, u ≠ v ∧ rel (ψ u) (ψ v), ∏ i : Fin m, w (ψ i) ≤
      (m : ℝ) ^ 2 * B * N ^ m := by
  let : DecidableEq κ := Classical.decEq κ
  by_cases hm2 : 2 ≤ m
  · let F : Fin m → Fin m → Finset (Fin m → κ) :=
      fun u v ↦ Finset.univ.filter fun ψ ↦ rel (ψ u) (ψ v)
    have hsub : (Finset.univ.filter fun ψ : Fin m → κ ↦ ∃ u v : Fin m, u ≠ v ∧ rel (ψ u) (ψ v)) ⊆
        Finset.univ.biUnion fun u : Fin m ↦ (Finset.univ.erase u).biUnion fun v ↦ F u v := by
      intro ψ hψ; obtain ⟨u, v, huv, hmem⟩ := (Finset.mem_filter.mp hψ).2
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩⟩
    have hpair : ∀ u : Fin m, ∀ v ∈ Finset.univ.erase u,
        ∑ ψ ∈ F u v, ∏ i : Fin m, w (ψ i) ≤ B * N ^ m := fun u v hv_mem ↦ by
      have huv : u ≠ v := (Finset.mem_erase.mp hv_mem).1.symm
      rw [Finset.sum_filter, ← Equiv.sum_comp (twoCoordEquiv huv κ).symm, Fintype.sum_prod_type]
      simp_rw [prod_twoCoordEquiv huv w]
      have hid : ∀ (p : κ × κ) (ψ' : {i : Fin m // i ≠ u ∧ i ≠ v} → κ),
          (if rel ((twoCoordEquiv huv κ).symm (p, ψ') u) ((twoCoordEquiv huv κ).symm (p, ψ') v)
            then w p.1 * w p.2 * ∏ i, w (ψ' i) else 0) =
          (if rel p.1 p.2 then w p.1 * w p.2 else 0) * ∏ i, w (ψ' i) := fun ⟨a, b⟩ ψ' ↦ by
        simp only [twoCoordEquiv, Equiv.coe_fn_symm_mk, dite_true, huv.symm, dite_false]
        split_ifs <;> simp
      simp_rw [hid, ← Finset.mul_sum, ← Finset.sum_mul]
      have hrest : ∑ ψ' : {i : Fin m // i ≠ u ∧ i ≠ v} → κ, ∏ i, w (ψ' i) = N ^ (m - 2) := by
        have h := Fintype.prod_sum (fun (_ : {i : Fin m // i ≠ u ∧ i ≠ v}) (a : κ) ↦ w a)
        simp only [hwsum, Finset.prod_const, Finset.card_univ, card_sub_two huv] at h; exact h.symm
      rw [hrest, Fintype.sum_prod_type]
      calc (∑ a : κ, ∑ b : κ, if rel a b then w a * w b else 0) * N ^ (m - 2)
          ≤ (B * N ^ 2) * N ^ (m - 2) := mul_le_mul_of_nonneg_right hrel (pow_nonneg hN _)
        _ = B * N ^ m := by
            rw [show m = 2 + (m - 2) by omega, pow_add]
            simp [show 2 + (m - 2) - 2 = m - 2 by omega]; ring
    have hnonneg : ∀ ψ : Fin m → κ, 0 ≤ ∏ i : Fin m, w (ψ i) :=
      fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hw0 _
    calc ∑ ψ : Fin m → κ with ∃ u v : Fin m, u ≠ v ∧ rel (ψ u) (ψ v), ∏ i : Fin m, w (ψ i)
        ≤ ∑ ψ ∈ Finset.univ.biUnion (fun u : Fin m ↦ (Finset.univ.erase u).biUnion fun v ↦
            F u v), ∏ i : Fin m, w (ψ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ψ _ _ ↦ hnonneg ψ
      _ ≤ ∑ u : Fin m, ∑ ψ ∈ (Finset.univ.erase u).biUnion fun v ↦ F u v, ∏ i : Fin m, w (ψ i) :=
          sum_biUnion_le Finset.univ _ hnonneg
      _ ≤ ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, ∑ ψ ∈ F u v, ∏ i : Fin m, w (ψ i) :=
          Finset.sum_le_sum fun u _ ↦ sum_biUnion_le _ _ hnonneg
      _ ≤ ∑ u : Fin m, ∑ _v ∈ Finset.univ.erase u, (B * N ^ m) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv_mem ↦ hpair u v hv_mem
      _ ≤ ∑ _u : Fin m, (m : ℝ) * (B * N ^ m) := Finset.sum_le_sum fun u _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_erase_le.trans_eq (Finset.card_fin m))) (by positivity)
      _ = (m : ℝ) ^ 2 * B * N ^ m := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  · have hempty : (Finset.univ.filter fun ψ : Fin m → κ ↦
        ∃ u v : Fin m, u ≠ v ∧ rel (ψ u) (ψ v)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ψ hψ; obtain ⟨u, v, huv, _⟩ :=
        (Finset.mem_filter.mp hψ).2; exact huv (Fin.ext (by omega))
    rw [hempty, Finset.sum_empty]; positivity

private noncomputable def goodInj {κ : Type*} [Fintype κ] [DecidableEq κ] (m : ℕ)
    (bad : Finset (κ × κ)) : Finset (Fin m → κ) :=
  Finset.univ.filter fun ψ ↦ Function.Injective ψ ∧ ∀ u w : Fin m, u ≠ w → (ψ u, ψ w) ∉ bad

private lemma abs_indSubgraphProb_sub_ideal_le {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] (H : SimpleGraph V) [DecidableRel H.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (eκ : κ ≃ P.parts) (bad : Finset (κ × κ))
    {m : ℕ} (hm1 : 1 ≤ m) (hmV : 2 * m ^ 2 ≤ Fintype.card V)
    {ε_out ε_bad : ℝ} (hε_out : 0 ≤ ε_out) (hε_bad : 0 ≤ ε_bad)
    (hmax : ∀ a : κ, (#(eκ a).1 : ℝ) / (Fintype.card V : ℝ) ≤ 2 / (#P.parts : ℝ))
    (hgood : ∀ a b : κ, a ≠ b → (a, b) ∉ bad → H.IsUniform ε_out (eκ a).1 (eκ b).1)
    (hbad : (#bad : ℝ) ≤ ε_bad * (#P.parts : ℝ) ^ 2)
    (R : SimpleGraph (Fin m)) [DecidableRel R.Adj] :
    |indSubgraphProb m H R - ∑ ψ ∈ goodInj m bad,
        (∏ u : Fin m, (#(eκ (ψ u)).1 : ℝ) / (Fintype.card V : ℝ)) *
          ∏ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
            PaperLib.SimpleGraph.pairPatternDensity H R (fun u ↦ (eκ (ψ u)).1) e| ≤
      2 * (m : ℝ) ^ 2 / (#P.parts : ℝ) + 4 * (m : ℝ) ^ 2 * ε_bad +
        (m : ℝ) ^ 2 * ε_out + (m : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
  classical
  let v : ℝ := Fintype.card V
  let k : ℝ := #P.parts
  have hVpos : 0 < Fintype.card V := by nlinarith
  have hVR : 0 < v := Nat.cast_pos.mpr hVpos
  have hneV : (Finset.univ : Finset V).Nonempty :=
    Fintype.card_pos_iff.mp hVpos |> fun ⟨x⟩ ↦ ⟨x, Finset.mem_univ _⟩
  have hkpos : 0 < #P.parts :=
    Finset.card_pos.mpr (P.parts_nonempty (by simpa [Finset.bot_eq_empty] using hneV.ne_empty))
  have hkR : 0 < k := Nat.cast_pos.mpr hkpos
  let cell : (Fin m ↪ V) → (Fin m → κ) := fun σ u ↦
    eκ.symm ⟨P.part (σ u), P.part_mem.mpr (Finset.mem_univ _)⟩
  let cnt : (Fin m → κ) → ℕ := fun ψ ↦
    #(Finset.univ.filter fun σ : Fin m ↪ V ↦ H.comap σ = R ∧ cell σ = ψ)
  have hcnt_sum : embIndCount H R = ∑ ψ : Fin m → κ, cnt ψ := by
    rw [embIndCount, Finset.card_eq_sum_card_fiberwise (f := cell) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun ψ _ ↦ by congr 1; ext σ; simp
  have hcnt_le : ∀ ψ : Fin m → κ, cnt ψ ≤ ∏ u : Fin m, #(eκ (ψ u)).1 := fun ψ ↦ by
    rw [← Fintype.card_piFinset]
    refine Finset.card_le_card_of_injOn (fun σ ↦ ⇑σ) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
    rw [Finset.mem_coe, Finset.mem_filter] at hσ; rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro u; rw [← congrArg Subtype.val ((Equiv.symm_apply_eq eκ).mp (congrFun hσ.2.2 u))]
    exact P.mem_part (Finset.mem_univ _)
  have hcnt_good : ∀ ψ ∈ goodInj m bad,
      cnt ψ = PaperLib.SimpleGraph.inducedPartiteCopyCount R H (fun u ↦ (eκ (ψ u)).1) :=
    fun ψ hψ ↦ by
    have hψ_inj : Function.Injective ψ := (Finset.mem_filter.mp hψ).2.1
    rw [PaperLib.SimpleGraph.inducedPartiteCopyCount_def]
    refine Finset.card_bij' (fun σ _ ↦ ⇑σ) (fun x hx ↦ ⟨x, fun a b hab ↦ by
        rw [PaperLib.SimpleGraph.mem_inducedPartiteCopies] at hx
        exact hψ_inj (eκ.injective (Subtype.ext (P.eq_of_mem_parts (eκ (ψ a)).2
          (eκ (ψ b)).2 (hx.1 a) (hab ▸ hx.1 b))))⟩) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ; rw [PaperLib.SimpleGraph.mem_inducedPartiteCopies]
      refine ⟨fun u ↦ ?_, fun u w _ ↦ ?_⟩
      · rw [← congrArg Subtype.val ((Equiv.symm_apply_eq eκ).mp (congrFun hσ.2.2 u))]
        exact P.mem_part (Finset.mem_univ _)
      · have hcom : H.comap σ = R := hσ.2.1; rw [← hcom]; rfl
    · intro x hx; rw [PaperLib.SimpleGraph.mem_inducedPartiteCopies] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · ext u w; by_cases huw : u = w; · subst huw; simp
        · exact (hx.2 u w huw).symm
      · ext u; exact (Equiv.symm_apply_eq eκ).mpr
          (Subtype.ext (P.part_eq_of_mem (eκ (ψ u)).2 (hx.1 u)))
  let w : κ → ℝ := fun a ↦ (#(eκ a).1 : ℝ)
  have hw0 : ∀ a : κ, 0 ≤ w a := fun _ ↦ Nat.cast_nonneg _
  have hwsum : ∑ a : κ, w a = v := by
    rw [Equiv.sum_comp eκ (fun B : P.parts ↦ (#B.1 : ℝ))]
    simpa [v, Finset.card_univ] using (P.sum_card_subtype (R := ℝ))
  have hwmax : ∀ a : κ, w a ≤ 2 * v / k := fun a ↦ by
    calc w a = (w a / v) * v := by field_simp
      _ ≤ (2 / k) * v := mul_le_mul_of_nonneg_right (hmax a) hVR.le
      _ = 2 * v / k := by ring
  let ideal : (Fin m → κ) → ℝ := fun ψ ↦ (∏ u : Fin m, w (ψ u)) *
    ∏ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
      PaperLib.SimpleGraph.pairPatternDensity H R (fun u ↦ (eκ (ψ u)).1) e
  have hideal_eq : ∀ ψ : Fin m → κ, (∏ u : Fin m, (#(eκ (ψ u)).1 : ℝ) / v) *
      ∏ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
        PaperLib.SimpleGraph.pairPatternDensity H R (fun u ↦ (eκ (ψ u)).1) e =
      ideal ψ / v ^ m := fun ψ ↦ by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]; dsimp only [ideal, w]; ring
  have hgood_err : ∑ ψ ∈ goodInj m bad, |(cnt ψ : ℝ) - ideal ψ| ≤ (m : ℝ) ^ 2 * ε_out * v ^ m := by
    have hpt : ∀ ψ ∈ goodInj m bad, |(cnt ψ : ℝ) - ideal ψ| ≤
        ((m.choose 2 : ℕ) : ℝ) * ε_out * ∏ u : Fin m, w (ψ u) := fun ψ hψ ↦ by
      rw [hcnt_good ψ hψ]; have hψp := (Finset.mem_filter.mp hψ).2
      simpa [ideal, w] using
        PaperLib.SimpleGraph.abs_inducedPartiteCopyCount_sub_le_of_isUniform R H _
          fun u' v' huv ↦ hgood (ψ u') (ψ v') (hψp.1.ne huv) (hψp.2 u' v' huv)
    have hsum_all : ∑ ψ : Fin m → κ, ∏ u : Fin m, w (ψ u) = v ^ m := by
      have h := Fintype.prod_sum (fun (_ : Fin m) (a : κ) ↦ w a)
      simp only [hwsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
    have hcho_le := choose_two_cast_le_sq m
    calc ∑ ψ ∈ goodInj m bad, |(cnt ψ : ℝ) - ideal ψ|
        ≤ ∑ ψ ∈ goodInj m bad, ((m.choose 2 : ℕ) : ℝ) * ε_out * ∏ u : Fin m, w (ψ u) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ ψ : Fin m → κ, ((m.choose 2 : ℕ) : ℝ) * ε_out * ∏ u : Fin m, w (ψ u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε_out) (Finset.prod_nonneg fun _ _ ↦ hw0 _)
      _ = ((m.choose 2 : ℕ) : ℝ) * ε_out * v ^ m := by rw [← Finset.mul_sum, hsum_all]
      _ ≤ (m : ℝ) ^ 2 * ε_out * v ^ m := by gcongr
  have hbad_err : ∑ ψ ∈ Finset.univ \ goodInj m bad, (cnt ψ : ℝ) ≤
      (2 * (m : ℝ) ^ 2 / k + 4 * (m : ℝ) ^ 2 * ε_bad) * v ^ m := by
    let S₁ := Finset.univ.filter fun ψ : Fin m → κ ↦ ∃ a b : Fin m, a ≠ b ∧ ψ a = ψ b
    let S₂ := Finset.univ.filter fun ψ : Fin m → κ ↦ ∃ a b : Fin m, a ≠ b ∧ (ψ a, ψ b) ∈ bad
    have hsdiff_sub : Finset.univ \ goodInj m bad ⊆ S₁ ∪ S₂ := fun ψ hψ ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, goodInj, Finset.mem_filter,
        not_and, not_forall, not_not, Finset.mem_union, S₁, S₂] at hψ ⊢
      by_cases hinj : Function.Injective ψ
      · obtain ⟨a, b, hne, hmem⟩ := hψ hinj; exact Or.inr ⟨a, b, hne, hmem⟩
      · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hinj; exact Or.inl ⟨a, b, hne, hab⟩
    have hnonneg : ∀ ψ : Fin m → κ, 0 ≤ ∏ u : Fin m, w (ψ u) :=
      fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hw0 _
    have hrel₁ : ∑ a : κ, ∑ b : κ, (if a = b then w a * w b else 0) ≤ (2 / k) * v ^ 2 := calc
      _ = ∑ a : κ, w a * w a := Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_eq_single a
              (fun b _ hba ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hba.symm)
              fun ha ↦ (ha (Finset.mem_univ a)).elim, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      _ ≤ ∑ a : κ, (2 * v / k) * w a :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hwmax a) (hw0 a)
      _ = (2 / k) * v ^ 2 := by rw [← Finset.mul_sum, hwsum]; ring
    have hrel₂ : ∑ a : κ, ∑ b : κ, (if (a, b) ∈ bad then w a * w b else 0) ≤
        (4 * ε_bad) * v ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter,
        show Finset.univ.filter (fun p : κ × κ ↦ p ∈ bad) = bad by ext; simp]
      calc ∑ p ∈ bad, w p.1 * w p.2 ≤ ∑ _p ∈ bad, (2 * v / k) * (2 * v / k) :=
            Finset.sum_le_sum fun p _ ↦ mul_le_mul (hwmax p.1) (hwmax p.2) (hw0 p.2) (by positivity)
        _ = (#bad : ℝ) * (4 * v ^ 2 / k ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (ε_bad * k ^ 2) * (4 * v ^ 2 / k ^ 2) := by gcongr
        _ = (4 * ε_bad) * v ^ 2 := by field_simp
    calc ∑ ψ ∈ Finset.univ \ goodInj m bad, (cnt ψ : ℝ)
        ≤ ∑ ψ ∈ Finset.univ \ goodInj m bad, ∏ u : Fin m, w (ψ u) :=
          Finset.sum_le_sum fun ψ _ ↦ by have h := hcnt_le ψ; dsimp only [w]; exact_mod_cast h
      _ ≤ ∑ ψ ∈ S₁ ∪ S₂, ∏ u : Fin m, w (ψ u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun ψ _ _ ↦ hnonneg ψ
      _ ≤ ∑ ψ ∈ S₁, ∏ u : Fin m, w (ψ u) + ∑ ψ ∈ S₂, ∏ u : Fin m, w (ψ u) := by
          linarith [Finset.sum_union_inter (f := fun ψ ↦ ∏ u : Fin m, w (ψ u)) (s₁ := S₁)
            (s₂ := S₂), Finset.sum_nonneg (s := S₁ ∩ S₂) fun ψ _ ↦ hnonneg ψ]
      _ ≤ (m : ℝ) ^ 2 * (2 / k) * v ^ m + (m : ℝ) ^ 2 * (4 * ε_bad) * v ^ m :=
          add_le_add (sum_prod_pair_rel_le (· = ·) w v hVR.le hw0 hwsum (by positivity) hrel₁)
            (sum_prod_pair_rel_le (fun a b ↦ (a, b) ∈ bad) w v hVR.le hw0 hwsum
              (by positivity) hrel₂)
      _ = _ := by ring
  have hPpos : 0 < v ^ m := pow_pos hVR m
  have hnum_abs : |(embIndCount H R : ℝ) / v ^ m -
        ∑ ψ ∈ goodInj m bad, (∏ u : Fin m, (#(eκ (ψ u)).1 : ℝ) / v) *
          ∏ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
            PaperLib.SimpleGraph.pairPatternDensity H R (fun u ↦ (eκ (ψ u)).1) e| ≤
      2 * (m : ℝ) ^ 2 / k + 4 * (m : ℝ) ^ 2 * ε_bad + (m : ℝ) ^ 2 * ε_out := by
    have hsplit : (embIndCount H R : ℝ) / v ^ m -
          ∑ ψ ∈ goodInj m bad, (∏ u : Fin m, (#(eκ (ψ u)).1 : ℝ) / v) *
            ∏ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
              PaperLib.SimpleGraph.pairPatternDensity H R (fun u ↦ (eκ (ψ u)).1) e =
        ((∑ ψ ∈ goodInj m bad, ((cnt ψ : ℝ) - ideal ψ)) +
          ∑ ψ ∈ Finset.univ \ goodInj m bad, (cnt ψ : ℝ)) / v ^ m := by
      simp_rw [hideal_eq]
      rw [← Finset.sum_div, hcnt_sum, Nat.cast_sum, ← sub_div,
        ← Finset.sum_sdiff (Finset.subset_univ (goodInj m bad)), Finset.sum_sub_distrib]
      ring
    rw [hsplit, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos]
    have htri : |∑ ψ ∈ goodInj m bad, ((cnt ψ : ℝ) - ideal ψ) +
          ∑ ψ ∈ Finset.univ \ goodInj m bad, (cnt ψ : ℝ)| ≤
        ∑ ψ ∈ goodInj m bad, |(cnt ψ : ℝ) - ideal ψ| +
          ∑ ψ ∈ Finset.univ \ goodInj m bad, (cnt ψ : ℝ) := by
      calc _ ≤ |∑ ψ ∈ goodInj m bad, ((cnt ψ : ℝ) - ideal ψ)| +
            |∑ ψ ∈ Finset.univ \ goodInj m bad, (cnt ψ : ℝ)| := abs_add_le _ _
        _ ≤ _ := by
            gcongr; exacts [Finset.abs_sum_le_sum_abs _ _,
              (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).le]
    linarith
  exact (abs_sub_le (indSubgraphProb m H R) ((embIndCount H R : ℝ) / v ^ m) _).trans
    (by linarith [abs_indSubgraphProb_sub_div_pow_le H R hm1 hmV])

/-- Partition-to-induced-subgraph counting bridge: bounds the difference in `indSubgraphProb` of
any pattern `R` on `Fin m` between two graphs `H'` and `G'` equipped with matched vertex
partitions whose non-bad off-diagonal pairs are `ε_out`-uniform with close densities and sizes. -/
theorem abs_indSubgraphProb_sub_of_partition_approx {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (H' : SimpleGraph α) [DecidableRel H'.Adj]
    (G' : SimpleGraph β) [DecidableRel G'.Adj]
    (P_α : Finpartition (Finset.univ : Finset α))
    (P_β : Finpartition (Finset.univ : Finset β))
    (φ : P_α.parts ≃ P_β.parts)
    (bad : Finset (P_α.parts × P_α.parts))
    {m : ℕ} (hm1 : 1 ≤ m) (hmα : 2 * m ^ 2 ≤ Fintype.card α) (hmβ : 2 * m ^ 2 ≤ Fintype.card β)
    {ε_out η_dens η_size ε_bad : ℝ}
    (hε_out : 0 < ε_out) (hη_dens : 0 ≤ η_dens) (_hη_size : 0 ≤ η_size) (hε_bad : 0 ≤ ε_bad)
    (hmaxA : ∀ A : P_α.parts, (#A.1 : ℝ) / (Fintype.card α : ℝ) ≤ 2 / (#P_α.parts : ℝ))
    (hmaxB : ∀ A : P_α.parts, (#(φ A).1 : ℝ) / (Fintype.card β : ℝ) ≤ 2 / (#P_α.parts : ℝ))
    (hsize : ∀ A : P_α.parts,
      |(#A.1 : ℝ) / (Fintype.card α : ℝ) - (#(φ A).1 : ℝ) / (Fintype.card β : ℝ)| ≤ η_size)
    (hgood : ∀ A B : P_α.parts, A ≠ B → (A, B) ∉ bad →
      H'.IsUniform ε_out A.1 B.1 ∧ G'.IsUniform ε_out (φ A).1 (φ B).1 ∧
      |(H'.edgeDensity A.1 B.1 : ℝ) - (G'.edgeDensity (φ A).1 (φ B).1 : ℝ)| ≤ η_dens)
    (hbad : (#bad : ℝ) ≤ ε_bad * (#P_α.parts : ℝ) ^ 2)
    (R : SimpleGraph (Fin m)) :
    |indSubgraphProb m H' R - indSubgraphProb m G' R| ≤
      16 * (m : ℝ) ^ 2 / (#P_α.parts : ℝ) + 16 * (m : ℝ) ^ 2 * ε_bad +
        4 * (m : ℝ) ^ 2 * ε_out + (m : ℝ) ^ 2 * η_dens +
        (m : ℝ) * (#P_α.parts : ℝ) * η_size +
        (m : ℝ) ^ 2 / (Fintype.card α : ℝ) + (m : ℝ) ^ 2 / (Fintype.card β : ℝ) := by
  classical
  let k : ℝ := #P_α.parts
  have hk_eq : #P_β.parts = #P_α.parts := by
    simpa [Fintype.card_coe] using (Fintype.card_congr φ).symm
  have hα := abs_indSubgraphProb_sub_ideal_le H' P_α (Equiv.refl P_α.parts) bad hm1 hmα
    hε_out.le hε_bad hmaxA (fun a b hab hnb ↦ (hgood a b hab hnb).1) hbad R
  have hβ := abs_indSubgraphProb_sub_ideal_le G' P_β φ bad hm1 hmβ
    hε_out.le hε_bad (fun a ↦ by rw [hk_eq]; exact hmaxB a)
    (fun a b hab hnb ↦ (hgood a b hab hnb).2.1) (by rw [hk_eq]; exact hbad) R
  rw [hk_eq] at hβ
  let pA : P_α.parts → ℝ := fun A ↦ (#A.1 : ℝ) / (Fintype.card α : ℝ)
  let pB : P_α.parts → ℝ := fun A ↦ (#(φ A).1 : ℝ) / (Fintype.card β : ℝ)
  let PA : (Fin m → P_α.parts) → ℝ := fun ψ ↦ ∏ u : Fin m, pA (ψ u)
  let PB : (Fin m → P_α.parts) → ℝ := fun ψ ↦ ∏ u : Fin m, pB (ψ u)
  let dA : (Fin m → P_α.parts) → ℝ := fun ψ ↦
    ∏ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
      PaperLib.SimpleGraph.pairPatternDensity H' R (fun u ↦ (ψ u).1) e
  let dB : (Fin m → P_α.parts) → ℝ := fun ψ ↦
    ∏ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
      PaperLib.SimpleGraph.pairPatternDensity G' R (fun u ↦ (φ (ψ u)).1) e
  have hpA0 : ∀ A, 0 ≤ pA A := fun _ ↦ by positivity
  have hpB0 : ∀ A, 0 ≤ pB A := fun _ ↦ by positivity
  have hαpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by nlinarith : 0 < Fintype.card α)
  have hβpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast (by nlinarith : 0 < Fintype.card β)
  have hpA1 : ∑ A : P_α.parts, pA A = 1 := by
    simp only [pA, ← Finset.sum_div]; rw [P_α.sum_card_subtype, Finset.card_univ,
      div_self hαpos.ne']
  have hpB1 : ∑ A : P_α.parts, pB A = 1 := by
    simp only [pB, ← Finset.sum_div, Equiv.sum_comp φ (fun B : P_β.parts ↦ (#B.1 : ℝ))]
    rw [P_β.sum_card_subtype, Finset.card_univ, div_self hβpos.ne']
  have hdB01 : ∀ ψ, 0 ≤ dB ψ ∧ dB ψ ≤ 1 := fun ψ ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ PaperLib.SimpleGraph.pairPatternDensity_nonneg _ _ _ _,
     Finset.prod_le_one₀
       (fun _ _ ↦ PaperLib.SimpleGraph.pairPatternDensity_nonneg _ _ _ _)
       (fun _ _ ↦ PaperLib.SimpleGraph.pairPatternDensity_le_one _ _ _ _)⟩
  have hd_close : ∀ ψ ∈ goodInj m bad, |dA ψ - dB ψ| ≤ (m : ℝ) ^ 2 * η_dens := fun ψ hψ ↦ by
    have hψp := (Finset.mem_filter.mp hψ).2
    have h1 := abs_prod_sub_prod_le_sum (⊤ : SimpleGraph (Fin m)).edgeFinset
      (fun e ↦ PaperLib.SimpleGraph.pairPatternDensity H' R (fun u ↦ (ψ u).1) e)
      (fun e ↦ PaperLib.SimpleGraph.pairPatternDensity G' R (fun u ↦ (φ (ψ u)).1) e)
      (fun _ _ ↦ PaperLib.SimpleGraph.pairPatternDensity_nonneg _ _ _ _)
      (fun _ _ ↦ PaperLib.SimpleGraph.pairPatternDensity_le_one _ _ _ _)
      (fun _ _ ↦ PaperLib.SimpleGraph.pairPatternDensity_nonneg _ _ _ _)
      (fun _ _ ↦ PaperLib.SimpleGraph.pairPatternDensity_le_one _ _ _ _)
    have hterm : ∀ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
        |PaperLib.SimpleGraph.pairPatternDensity H' R (fun u ↦ (ψ u).1) e -
          PaperLib.SimpleGraph.pairPatternDensity G' R (fun u ↦ (φ (ψ u)).1) e| ≤
          η_dens := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u w =>
        have huw : u ≠ w := by simpa using he
        have hg := (hgood (ψ u) (ψ w) (hψp.1.ne huw) (hψp.2 u w huw)).2.2
        rw [PaperLib.SimpleGraph.pairPatternDensity_mk,
          PaperLib.SimpleGraph.pairPatternDensity_mk]
        by_cases hadj : R.Adj u w
        · simpa [SimpleGraph.patternDensity_of_pos _ hadj] using hg
        · simpa [SimpleGraph.patternDensity_of_neg _ hadj, sub_sub_sub_cancel_left,
            abs_sub_comm] using hg
    have hcard_top : (#(⊤ : SimpleGraph (Fin m)).edgeFinset : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      exact choose_two_cast_le_sq m
    exact h1.trans ((Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_top hη_dens))
  have hideal_diff : |∑ ψ ∈ goodInj m bad, PA ψ * dA ψ - ∑ ψ ∈ goodInj m bad, PB ψ * dB ψ| ≤
      (m : ℝ) ^ 2 * η_dens + (m : ℝ) * k * η_size := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ ψ ∈ goodInj m bad,
        |PA ψ * dA ψ - PB ψ * dB ψ| ≤ PA ψ * |dA ψ - dB ψ| + |PA ψ - PB ψ| * dB ψ := fun ψ _ ↦ by
      rw [show PA ψ * dA ψ - PB ψ * dB ψ = PA ψ * (dA ψ - dB ψ) + (PA ψ - PB ψ) * dB ψ by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hpA0 _),
        abs_of_nonneg (hdB01 ψ).1]
    have hsum_PA : ∑ ψ : Fin m → P_α.parts, PA ψ = 1 := by
      have h := Fintype.prod_sum (fun (_ : Fin m) (A : P_α.parts) ↦ pA A)
      simp only [hpA1, Finset.prod_const_one] at h; exact h.symm
    have h1 : ∑ ψ ∈ goodInj m bad, PA ψ * |dA ψ - dB ψ| ≤ (m : ℝ) ^ 2 * η_dens := calc
      _ ≤ ∑ ψ ∈ goodInj m bad, PA ψ * ((m : ℝ) ^ 2 * η_dens) := Finset.sum_le_sum fun ψ hψ ↦
          mul_le_mul_of_nonneg_left (hd_close ψ hψ) (Finset.prod_nonneg fun _ _ ↦ hpA0 _)
      _ ≤ ∑ ψ : Fin m → P_α.parts, PA ψ * ((m : ℝ) ^ 2 * η_dens) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hpA0 _) (by positivity)
      _ = (m : ℝ) ^ 2 * η_dens := by rw [← Finset.sum_mul, hsum_PA, one_mul]
    have h2 : ∑ ψ ∈ goodInj m bad, |PA ψ - PB ψ| * dB ψ ≤ (m : ℝ) * k * η_size := calc
      _ ≤ ∑ ψ ∈ goodInj m bad, |PA ψ - PB ψ| * 1 :=
          Finset.sum_le_sum fun ψ _ ↦ mul_le_mul_of_nonneg_left (hdB01 ψ).2 (abs_nonneg _)
      _ ≤ ∑ ψ : Fin m → P_α.parts, |PA ψ - PB ψ| := by
          simp only [mul_one]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ abs_nonneg _
      _ ≤ (m : ℝ) * ∑ A : P_α.parts, |pA A - pB A| :=
          sum_abs_prod_sub_prod_le pA pB hpA0 hpB0 hpA1 hpB1 m
      _ ≤ (m : ℝ) * k * η_size := by
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact (Finset.sum_le_sum fun A _ ↦ hsize A).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul])
    calc |∑ ψ ∈ goodInj m bad, (PA ψ * dA ψ - PB ψ * dB ψ)|
        ≤ ∑ ψ ∈ goodInj m bad, |PA ψ * dA ψ - PB ψ * dB ψ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ψ ∈ goodInj m bad, (PA ψ * |dA ψ - dB ψ| + |PA ψ - PB ψ| * dB ψ) :=
          Finset.sum_le_sum hpt
      _ = ∑ ψ ∈ goodInj m bad, PA ψ * |dA ψ - dB ψ| + ∑ ψ ∈ goodInj m bad, |PA ψ - PB ψ| * dB ψ :=
          Finset.sum_add_distrib
      _ ≤ (m : ℝ) ^ 2 * η_dens + (m : ℝ) * k * η_size := add_le_add h1 h2
  have h4_16_k : 2 * (m : ℝ) ^ 2 / k + 2 * (m : ℝ) ^ 2 / k ≤ 16 * (m : ℝ) ^ 2 / k := by
    rw [show 2 * (m : ℝ) ^ 2 / k + 2 * (m : ℝ) ^ 2 / k =
      4 * (m : ℝ) ^ 2 / k by ring]; gcongr; norm_num
  have hnonneg_bad : 0 ≤ (m : ℝ) ^ 2 * ε_bad := by positivity
  have hnonneg_out : 0 ≤ (m : ℝ) ^ 2 * ε_out := by positivity
  have hα' : |indSubgraphProb m H' R - ∑ ψ ∈ goodInj m bad, PA ψ * dA ψ| ≤
      2 * (m : ℝ) ^ 2 / k + 4 * (m : ℝ) ^ 2 * ε_bad + (m : ℝ) ^ 2 * ε_out +
        (m : ℝ) ^ 2 / (Fintype.card α : ℝ) := hα
  have hβ' : |∑ ψ ∈ goodInj m bad, PB ψ * dB ψ - indSubgraphProb m G' R| ≤
      2 * (m : ℝ) ^ 2 / k + 4 * (m : ℝ) ^ 2 * ε_bad + (m : ℝ) ^ 2 * ε_out +
        (m : ℝ) ^ 2 / (Fintype.card β : ℝ) := by rw [abs_sub_comm]; exact hβ
  have htri := (abs_sub_le (indSubgraphProb m H' R)
    (∑ ψ ∈ goodInj m bad, PA ψ * dA ψ) (indSubgraphProb m G' R)).trans
    (add_le_add le_rfl (abs_sub_le (∑ ψ ∈ goodInj m bad, PA ψ * dA ψ)
      (∑ ψ ∈ goodInj m bad, PB ψ * dB ψ) (indSubgraphProb m G' R)))
  linarith

/-- Lifts `abs_indSubgraphProb_sub_of_partition_approx` across all `SimpleGraph (Fin m)` patterns
for any canonical weight function `w` bounded by `|w F| ≤ 1`. -/
theorem abs_canonAcceptProb_sub_of_partition_approx {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (H' : SimpleGraph α) [DecidableRel H'.Adj]
    (G' : SimpleGraph β) [DecidableRel G'.Adj]
    (P_α : Finpartition (Finset.univ : Finset α))
    (P_β : Finpartition (Finset.univ : Finset β))
    (φ : P_α.parts ≃ P_β.parts)
    (bad : Finset (P_α.parts × P_α.parts))
    {m : ℕ} (hm1 : 1 ≤ m) (hmα : 2 * m ^ 2 ≤ Fintype.card α) (hmβ : 2 * m ^ 2 ≤ Fintype.card β)
    {ε_out η_dens η_size ε_bad : ℝ}
    (hε_out : 0 < ε_out) (hη_dens : 0 ≤ η_dens) (hη_size : 0 ≤ η_size) (hε_bad : 0 ≤ ε_bad)
    (hmaxA : ∀ A : P_α.parts, (#A.1 : ℝ) / (Fintype.card α : ℝ) ≤ 2 / (#P_α.parts : ℝ))
    (hmaxB : ∀ A : P_α.parts, (#(φ A).1 : ℝ) / (Fintype.card β : ℝ) ≤ 2 / (#P_α.parts : ℝ))
    (hsize : ∀ A : P_α.parts,
      |(#A.1 : ℝ) / (Fintype.card α : ℝ) - (#(φ A).1 : ℝ) / (Fintype.card β : ℝ)| ≤ η_size)
    (hgood : ∀ A B : P_α.parts, A ≠ B → (A, B) ∉ bad →
      H'.IsUniform ε_out A.1 B.1 ∧ G'.IsUniform ε_out (φ A).1 (φ B).1 ∧
      |(H'.edgeDensity A.1 B.1 : ℝ) - (G'.edgeDensity (φ A).1 (φ B).1 : ℝ)| ≤ η_dens)
    (hbad : (#bad : ℝ) ≤ ε_bad * (#P_α.parts : ℝ) ^ 2)
    (w : SimpleGraph (Fin m) → ℝ) (hw : ∀ F, |w F| ≤ 1) :
    |canonAcceptProb w H' - canonAcceptProb w G'| ≤
      (2 ^ (m ^ 2) : ℝ) *
        (16 * (m : ℝ) ^ 2 / (#P_α.parts : ℝ) + 16 * (m : ℝ) ^ 2 * ε_bad +
          4 * (m : ℝ) ^ 2 * ε_out + (m : ℝ) ^ 2 * η_dens +
          (m : ℝ) * (#P_α.parts : ℝ) * η_size +
          (m : ℝ) ^ 2 / (Fintype.card α : ℝ) + (m : ℝ) ^ 2 / (Fintype.card β : ℝ)) := by
  classical
  let B : ℝ := 16 * (m : ℝ) ^ 2 / (#P_α.parts : ℝ) + 16 * (m : ℝ) ^ 2 * ε_bad +
    4 * (m : ℝ) ^ 2 * ε_out + (m : ℝ) ^ 2 * η_dens + (m : ℝ) * (#P_α.parts : ℝ) * η_size +
    (m : ℝ) ^ 2 / (Fintype.card α : ℝ) + (m : ℝ) ^ 2 / (Fintype.card β : ℝ)
  have hpt : ∀ R : SimpleGraph (Fin m), |indSubgraphProb m H' R - indSubgraphProb m G' R| ≤ B :=
    abs_indSubgraphProb_sub_of_partition_approx H' G' P_α P_β φ bad hm1 hmα hmβ
      hε_out hη_dens hη_size hε_bad hmaxA hmaxB hsize hgood hbad
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hpt ⊥)
  have hcard : Fintype.card (SimpleGraph (Fin m)) ≤ 2 ^ (m ^ 2) := by
    calc Fintype.card (SimpleGraph (Fin m)) ≤ Fintype.card ((Fin m × Fin m) → Bool) := by
          refine Fintype.card_le_of_injective
            (fun F : SimpleGraph (Fin m) ↦ fun p : Fin m × Fin m ↦ decide (F.Adj p.1 p.2))
            fun F₁ F₂ hEq ↦ ?_
          ext i j; simpa [decide_eq_decide] using congrFun hEq (i, j)
      _ = 2 ^ (m ^ 2) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, sq]
  have hcardR : (Fintype.card (SimpleGraph (Fin m)) : ℝ) ≤ (2 ^ (m ^ 2) : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr hcard
  calc |canonAcceptProb w H' - canonAcceptProb w G'|
      ≤ ∑ R : SimpleGraph (Fin m), |indSubgraphProb m H' R - indSubgraphProb m G' R| :=
        abs_canonAcceptProb_sub_le hw H' G'
    _ ≤ ∑ _R : SimpleGraph (Fin m), B := Finset.sum_le_sum fun R _ ↦ hpt R
    _ = (Fintype.card (SimpleGraph (Fin m)) : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 ^ (m ^ 2) : ℝ) * B := mul_le_mul_of_nonneg_right hcardR hB0

end PartitionApprox

end PaperLib.QueryComplexity
