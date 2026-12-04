module

public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.Basic

/-!
# Civilised Clique Bootstrap Percolation and Single-Step Chain Criterion

This module formalizes $K_{r+1}^{(r)}$-civilised and forward $K_{r+1}^{(r)}$-civilised
$r$-uniform hypergraphs together with the deterministic single-step chain criterion of Noel and
Ranganathan:

1. **Civilised hypergraphs**: `TauCeti.UniformHypergraph.IsForwardCivilised` (Conditions (1) and
   (3) of Noel and Ranganathan) and `TauCeti.UniformHypergraph.IsCivilised` (Conditions (1), (2),
   and (3)).
2. **Initial trigger freeness and deterministic single-step chain criterion**:
   `IsCivilised.toIsForwardCivilised`, `IsForwardCivilised.notMem_edges_of_mem_copies`,
   `isForwardCivilised_of_chain_criterion`, `isCivilised_of_chain_criterion`,
   `IsForwardCivilised.exists_chain_witness`, and `IsCivilised.exists_chain_witness`.

## Main declarations

- `TauCeti.UniformHypergraph.IsForwardCivilised`
- `TauCeti.UniformHypergraph.IsCivilised`
- `TauCeti.UniformHypergraph.IsCivilised.toIsForwardCivilised`
- `TauCeti.UniformHypergraph.IsForwardCivilised.notMem_edges_of_mem_copies`
- `TauCeti.UniformHypergraph.isForwardCivilised_of_chain_criterion`
- `TauCeti.UniformHypergraph.isCivilised_of_chain_criterion`
- `TauCeti.UniformHypergraph.IsForwardCivilised.exists_chain_witness`
- `TauCeti.UniformHypergraph.IsCivilised.exists_chain_witness`
-/

@[expose] public section

open Filter Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Forward Civilised and Civilised Uniform Hypergraphs -/

section CivilisedDefs

variable {r : ℕ} {V : Type*}

/-- An `r`-uniform hypergraph `G₀` on a finite vertex set `V` is *forward `K_{r+1}^{(r)}`-civilised*
if there exist a trigger hyperedge `e₀ ∈ G₀.edges`, newly infected hyperedges `e₁, …, e_T`, and
newly completed `(r + 1)`-cliques `H₁, …, H_T` (`T = G₀.bootstrapTime (complete r (Fin (r + 1)))`)
satisfying Conditions (1) and (3) of Noel and Ranganathan: at each step `1 ≤ t ≤ T`, exactly one
new hyperedge `e_t` and one new `(r + 1)`-clique `H_t` appear, and `G₀.eraseEdge e₀` is
`K_{r+1}^{(r)}`-bootstrap stable. -/
def IsForwardCivilised [Fintype V] (G₀ : UniformHypergraph r V) : Prop :=
  ∃ (e₀ : Finset V)
    (e : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))) → Finset V)
    (H : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))) → UniformHypergraph r V),
    e₀ ∈ G₀.edges ∧
    (∀ t : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))),
      e t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges ∧
      (∀ f : Finset V,
        f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges ↔
          f = e t ∨ f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges) ∧
      H t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies (complete r (Fin (r + 1))) ∧
      (∀ M : UniformHypergraph r V,
        M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).copies
            (complete r (Fin (r + 1))) ↔
          M = H t ∨
            M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies
              (complete r (Fin (r + 1))))) ∧
    (G₀.eraseEdge e₀).IsBootstrapStable (complete r (Fin (r + 1)))

/-- An `r`-uniform hypergraph `G₀` on a finite vertex set `V` is *`K_{r+1}^{(r)}`-civilised* if
there exist `e₀`, `e₁, …, e_T`, and `H₁, …, H_T` witnessing that `G₀` is forward
`K_{r+1}^{(r)}`-civilised and additionally satisfying Condition (2) of Noel and Ranganathan:
for every `1 ≤ t ≤ T`, `H_t` intersects `{e₀, e₁, …, e_T}` in `{e_{t-1}, e_t}`. -/
def IsCivilised [Fintype V] (G₀ : UniformHypergraph r V) : Prop :=
  ∃ (e₀ : Finset V)
    (e : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))) → Finset V)
    (H : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))) → UniformHypergraph r V),
    e₀ ∈ G₀.edges ∧
    (∀ t : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))),
      e t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges ∧
      (∀ f : Finset V,
        f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges ↔
          f = e t ∨ f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges) ∧
      H t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies (complete r (Fin (r + 1))) ∧
      (∀ M : UniformHypergraph r V,
        M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).copies
            (complete r (Fin (r + 1))) ↔
          M = H t ∨
            M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies
              (complete r (Fin (r + 1))))) ∧
    (∀ (t : Fin (G₀.bootstrapTime (complete r (Fin (r + 1))))) (f : Finset V),
      (f ∈ (H t).edges ∧
        ∃ k : Fin (G₀.bootstrapTime (complete r (Fin (r + 1))) + 1),
          Fin.cases e₀ e k = f) ↔
        f = Fin.cases e₀ e t.castSucc ∨ f = e t) ∧
    (G₀.eraseEdge e₀).IsBootstrapStable (complete r (Fin (r + 1)))

/-- Every `K_{r+1}^{(r)}`-civilised uniform hypergraph is forward `K_{r+1}^{(r)}`-civilised. -/
theorem IsCivilised.toIsForwardCivilised [Fintype V] {G₀ : UniformHypergraph r V}
    (h : G₀.IsCivilised) : G₀.IsForwardCivilised :=
  let ⟨e₀, e, H, he₀, hstep, _, hst⟩ := h
  ⟨e₀, e, H, he₀, hstep, hst⟩

/-- In a forward `K_{r+1}^{(r)}`-civilised hypergraph `G₀` with trigger hyperedge `e₀`, no
`(r + 1)`-clique of `G₀` contains `e₀`. -/
theorem IsForwardCivilised.notMem_edges_of_mem_copies [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} {e : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))) → Finset V}
    {H : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))) → UniformHypergraph r V}
    (h : e₀ ∈ G₀.edges ∧
      (∀ t : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))),
        e t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges ∧
        (∀ f : Finset V,
          f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges ↔
            f = e t ∨ f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges) ∧
        H t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies (complete r (Fin (r + 1))) ∧
        (∀ M : UniformHypergraph r V,
          M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).copies
              (complete r (Fin (r + 1))) ↔
            M = H t ∨
              M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies
                (complete r (Fin (r + 1))))) ∧
      (G₀.eraseEdge e₀).IsBootstrapStable (complete r (Fin (r + 1))))
    {K : UniformHypergraph r V} (hK : K ∈ G₀.copies (complete r (Fin (r + 1)))) :
    e₀ ∉ K.edges := by
  intro he₀K
  rcases mem_copies_iff.mp hK with ⟨hKsub, φ, rfl⟩
  rcases mem_mapEmb_edges_iff.mp he₀K with ⟨a, ha, hae₀⟩
  have hmemStep : e₀ ∈
      ((G₀.eraseEdge e₀).bootstrapStep (complete r (Fin (r + 1)))).edges := by
    refine mem_bootstrapStep_edges_iff_exists_mapEmb.mpr (.inr ⟨φ, ?_, fun b hb ↦ ?_⟩)
    · exact hae₀ ▸ map_mem_mapEmb_edges_iff.mpr ha
    · rw [mem_eraseEdge_edges_iff] at hb ⊢
      exact ⟨hb.1, hKsub hb.2⟩
  have hst := h.2.2
  rw [isBootstrapStable_iff] at hst
  rw [hst, mem_eraseEdge_edges_iff] at hmemStep
  exact hmemStep.1 rfl

end CivilisedDefs

/-! ### 2. Deterministic Single-Step Chain Criterion -/

section ChainCriterion

variable {r : ℕ} {V : Type*}

private noncomputable def candidatePrefixGraph {T : ℕ} (G₀ : UniformHypergraph r V)
    (e : Fin T → Finset V) (he_card : ∀ t : Fin T, #(e t) = r) (k : ℕ) :
    UniformHypergraph r V := by
  classical
  exact ⟨G₀.edges ∪ (univ.filter fun t : Fin T ↦ t.1 < k).image e, fun f hf ↦ by
    rcases mem_union.mp hf with hf₀ | hft
    · exact G₀.edge_card f hf₀
    · rcases mem_image.mp hft with ⟨t, _, rfl⟩
      exact he_card t⟩

private lemma mem_candidatePrefixGraph_edges {T : ℕ} {G₀ : UniformHypergraph r V}
    {e : Fin T → Finset V} {he_card : ∀ t : Fin T, #(e t) = r} {k : ℕ} {f : Finset V} :
    f ∈ (candidatePrefixGraph G₀ e he_card k).edges ↔
      f ∈ G₀.edges ∨ ∃ t : Fin T, t.1 < k ∧ e t = f := by
  classical
  change f ∈ G₀.edges ∪ (univ.filter fun t : Fin T ↦ t.1 < k).image e ↔ _
  simp [mem_union, mem_image, mem_filter]

private lemma candidatePrefixGraph_zero {T : ℕ} (G₀ : UniformHypergraph r V)
    (e : Fin T → Finset V) (he_card : ∀ t : Fin T, #(e t) = r) :
    candidatePrefixGraph G₀ e he_card 0 = G₀ := by
  ext f
  rw [mem_candidatePrefixGraph_edges]
  simp

private lemma candidatePrefixGraph_succ {T : ℕ} (G₀ : UniformHypergraph r V)
    (e : Fin T → Finset V) (he_card : ∀ t : Fin T, #(e t) = r) (t : Fin T) :
    (candidatePrefixGraph G₀ e he_card (t.1 + 1)).edges =
      by classical exact insert (e t) (candidatePrefixGraph G₀ e he_card t.1).edges := by
  classical
  ext f
  rw [mem_insert, mem_candidatePrefixGraph_edges, mem_candidatePrefixGraph_edges]
  refine ⟨?_, ?_⟩
  · rintro (hf₀ | ⟨t', ht', rfl⟩)
    · exact .inr (.inl hf₀)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | hEq
      · exact .inr (.inr ⟨t', hlt, rfl⟩)
      · exact .inl (congrArg e (Fin.ext hEq))
  · rintro (rfl | hf₀ | ⟨t', ht', rfl⟩)
    · exact .inr ⟨t, Nat.lt_succ_self t.1, rfl⟩
    · exact .inl hf₀
    · exact .inr ⟨t', Nat.lt_succ_of_lt ht', rfl⟩

private lemma notMem_candidatePrefixGraph_self {T : ℕ} {G₀ : UniformHypergraph r V}
    {e : Fin T → Finset V} {he_card : ∀ t : Fin T, #(e t) = r}
    (he_notMem : ∀ t : Fin T, e t ∉ G₀.edges) (he_inj : Function.Injective e) (t : Fin T) :
    e t ∉ (candidatePrefixGraph G₀ e he_card t.1).edges := by
  rw [mem_candidatePrefixGraph_edges]
  rintro (h₀ | ⟨t', ht', hEq⟩)
  · exact he_notMem t h₀
  · have : t' = t := he_inj hEq
    omega

private lemma chain_criterion_aux [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ}
    {e : Fin T → Finset V} {U : Fin T → Finset V}
    (he_notMem : ∀ t : Fin T, e t ∉ G₀.edges)
    (he_inj : Function.Injective e)
    (hU_card : ∀ t : Fin T, #(U t) = r + 1)
    (ha : ∀ t : Fin T,
      Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
      e t ∈ (U t).powersetCard r ∧
      ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
        f ∈ G₀.edges ∨ ∃ t' : Fin T, t'.1 < t.1 ∧ e t' = f)
    (hb : ∀ (s : ℤ), -1 ≤ s → s ≤ T → ∀ (f X : Finset V),
      (if s < 0 then f ∉ (G₀.eraseEdge e₀).edges
       else f ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f) →
      #X = r + 1 → f ∈ X.powersetCard r →
      (∀ g ∈ X.powersetCard r, g ≠ f →
        if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
        else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) →
      ∃ t : Fin T, s = t.1 ∧ f = e t ∧ X = U t) :
    ∃ (h_time : G₀.bootstrapTime (complete r (Fin (r + 1))) = T),
      let e' : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))) → Finset V :=
        fun t ↦ e (t.cast h_time)
      let H' : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))) → UniformHypergraph r V :=
        fun t ↦ ⟨(U (t.cast h_time)).powersetCard r, fun _ hf ↦ (mem_powersetCard.mp hf).2⟩
      e₀ ∈ G₀.edges ∧
      (∀ t : Fin (G₀.bootstrapTime (complete r (Fin (r + 1)))),
        e' t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges ∧
        (∀ f : Finset V,
          f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges ↔
            f = e' t ∨ f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges) ∧
        H' t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies (complete r (Fin (r + 1))) ∧
        (∀ M : UniformHypergraph r V,
          M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).copies
              (complete r (Fin (r + 1))) ↔
            M = H' t ∨
              M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies
                (complete r (Fin (r + 1))))) ∧
      (G₀.eraseEdge e₀).IsBootstrapStable (complete r (Fin (r + 1))) := by
  classical
  have he_card : ∀ t : Fin T, #(e t) = r := fun t ↦ (mem_powersetCard.mp (ha t).2.1).2
  set K : UniformHypergraph r (Fin (r + 1)) := complete r (Fin (r + 1))
  have h_erase_stable : (G₀.eraseEdge e₀).IsBootstrapStable K := by
    rw [isBootstrapStable_iff]
    refine UniformHypergraph.ext (Subset.antisymm (fun f hf ↦ ?_)
      (edges_subset_bootstrapStep _ _))
    by_contra hf_not
    rcases (mem_bootstrapStep_complete_succ_iff.mp hf).resolve_left hf_not with
      ⟨_, x, hxf, hall⟩
    let X : Finset V := insert x f
    have hXcard : #X = r + 1 := by
      rw [card_insert_of_notMem hxf, ((G₀.eraseEdge e₀).bootstrapStep K).edge_card f hf]
    have hfX : f ∈ X.powersetCard r :=
      mem_powersetCard.mpr ⟨subset_insert x f,
        ((G₀.eraseEdge e₀).bootstrapStep K).edge_card f hf⟩
    have hneg : ((-1 : ℤ) < 0) := by omega
    obtain ⟨t, ht_eq, _, _⟩ := hb (-1) (by omega) (by omega) f X
      (by simp only [hneg, ↓reduceIte]; exact hf_not) hXcard hfX
      (fun g hg hgf ↦ by simp only [hneg, ↓reduceIte]; exact hall g hg hgf)
    omega
  have h_iter : ∀ k : ℕ, k ≤ T → G₀.bootstrapIter K k = candidatePrefixGraph G₀ e he_card k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [bootstrapIter_zero, candidatePrefixGraph_zero]
    | succ k ih =>
      intro hkT
      rw [bootstrapIter_succ, ih (by omega)]
      let t : Fin T := ⟨k, by omega⟩
      refine UniformHypergraph.ext (Subset.antisymm (fun f hf ↦ ?_) (fun f hf ↦ ?_))
      · rw [candidatePrefixGraph_succ G₀ e he_card t, mem_insert]
        by_cases hf_prev : f ∈ (candidatePrefixGraph G₀ e he_card k).edges
        · exact .inr hf_prev
        · rcases (mem_bootstrapStep_complete_succ_iff.mp hf).resolve_left hf_prev with
            ⟨_, x, hxf, hall⟩
          let X : Finset V := insert x f
          have hXcard : #X = r + 1 := by
            rw [card_insert_of_notMem hxf,
              ((candidatePrefixGraph G₀ e he_card k).bootstrapStep K).edge_card f hf]
          have hfX : f ∈ X.powersetCard r :=
            mem_powersetCard.mpr ⟨subset_insert x f,
              ((candidatePrefixGraph G₀ e he_card k).bootstrapStep K).edge_card f hf⟩
          have hf_cond : f ∉ G₀.edges ∧ ∀ t' : Fin T, (t'.1 : ℤ) < (k : ℤ) → e t' ≠ f := by
            rw [mem_candidatePrefixGraph_edges, not_or] at hf_prev
            exact ⟨hf_prev.1, fun t' ht' hEq ↦ hf_prev.2 ⟨t', by omega, hEq⟩⟩
          have hnot_neg : ¬ ((k : ℤ) < 0) := by omega
          obtain ⟨t', ht'_eq, hfe, _⟩ := hb k (by omega) (by omega) f X
            (by simp only [hnot_neg, ↓reduceIte]; exact hf_cond) hXcard hfX (fun g hg hgf ↦ by
              simp only [hnot_neg, ↓reduceIte]
              have hgp := hall g hg hgf
              rw [mem_candidatePrefixGraph_edges] at hgp
              rcases hgp with hg₀ | ⟨t'', ht'', rfl⟩
              · exact .inl hg₀
              · exact .inr ⟨t'', by omega, rfl⟩)
          have htt' : t' = t := Fin.ext (by dsimp [t]; omega)
          exact .inl (hfe.trans (congrArg e htt'))
      · rw [candidatePrefixGraph_succ G₀ e he_card t, mem_insert] at hf
        rcases hf with rfl | hf_prev
        · have hetU : e t ∈ (U t).powersetCard r := (ha t).2.1
          have hsub : e t ⊆ U t := (mem_powersetCard.mp hetU).1
          have hsdiff : #(U t \ e t) = 1 := by
            rw [card_sdiff_of_subset hsub, hU_card t, he_card t]
            omega
          obtain ⟨x, hx_eq⟩ := card_eq_one.mp hsdiff
          have hxU : x ∈ U t := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).1
          have hx_not : x ∉ e t := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).2
          have hU_ins : insert x (e t) = U t := by
            ext y
            simp only [mem_insert]
            constructor
            · rintro (rfl | hy)
              · exact hxU
              · exact hsub hy
            · intro hyU
              by_cases hye : y ∈ e t
              · exact .inr hye
              · have hy_mem : y ∈ U t \ e t := mem_sdiff.mpr ⟨hyU, hye⟩
                rw [hx_eq, mem_singleton] at hy_mem
                exact .inl hy_mem
          refine mem_bootstrapStep_complete_succ_iff.mpr
            (.inr ⟨he_card t, x, hx_not, fun g hg hge ↦ ?_⟩)
          rw [hU_ins] at hg
          by_cases hg_prev : g = Fin.cases e₀ e t.castSucc
          · subst hg_prev
            cases k with
            | zero =>
              rw [mem_candidatePrefixGraph_edges]
              exact .inl he₀
            | succ k' =>
              rw [mem_candidatePrefixGraph_edges]
              exact .inr ⟨⟨k', by omega⟩, Nat.lt_succ_self k', rfl⟩
          · rw [mem_candidatePrefixGraph_edges]
            exact (ha t).2.2 g hg hg_prev hge
        · exact edges_subset_bootstrapStep _ _ hf_prev
  have h_T_stable : (G₀.bootstrapIter K T).IsBootstrapStable K := by
    rw [isBootstrapStable_iff, h_iter T (le_rfl)]
    refine UniformHypergraph.ext (Subset.antisymm (fun f hf ↦ ?_)
      (edges_subset_bootstrapStep _ _))
    by_contra hf_not
    rcases (mem_bootstrapStep_complete_succ_iff.mp hf).resolve_left hf_not with
      ⟨_, x, hxf, hall⟩
    let X : Finset V := insert x f
    have hXcard : #X = r + 1 := by
      rw [card_insert_of_notMem hxf,
        ((candidatePrefixGraph G₀ e he_card T).bootstrapStep K).edge_card f hf]
    have hfX : f ∈ X.powersetCard r :=
      mem_powersetCard.mpr ⟨subset_insert x f,
        ((candidatePrefixGraph G₀ e he_card T).bootstrapStep K).edge_card f hf⟩
    have hf_cond : f ∉ G₀.edges ∧ ∀ t' : Fin T, (t'.1 : ℤ) < (T : ℤ) → e t' ≠ f := by
      rw [mem_candidatePrefixGraph_edges, not_or] at hf_not
      exact ⟨hf_not.1, fun t' ht' hEq ↦ hf_not.2 ⟨t', by omega, hEq⟩⟩
    have hnot_neg : ¬ ((T : ℤ) < 0) := by omega
    obtain ⟨t, ht_eq, _, _⟩ := hb T (by omega) (by omega) f X
      (by simp only [hnot_neg, ↓reduceIte]; exact hf_cond) hXcard hfX (fun g hg hgf ↦ by
        simp only [hnot_neg, ↓reduceIte]
        have hgp := hall g hg hgf
        rw [mem_candidatePrefixGraph_edges] at hgp
        rcases hgp with hg₀ | ⟨t'', ht'', rfl⟩
        · exact .inl hg₀
        · exact .inr ⟨t'', by omega, rfl⟩)
    omega
  have h_time : G₀.bootstrapTime K = T := by
    refine le_antisymm ?_ ?_
    · rw [bootstrapTime_le_iff, bootstrapIter_succ, isBootstrapStable_iff.mp h_T_stable]
    · rw [le_bootstrapTime_iff]
      intro m hm_lt hEq
      let t : Fin T := ⟨m, hm_lt⟩
      have hmem_succ : e t ∈ (G₀.bootstrapIter K (m + 1)).edges := by
        rw [h_iter (m + 1) (by omega)]
        have hsucc := candidatePrefixGraph_succ G₀ e he_card t
        dsimp [t] at hsucc
        rw [hsucc, mem_insert]
        exact .inl rfl
      rw [← hEq, h_iter m (by omega)] at hmem_succ
      exact notMem_candidatePrefixGraph_self he_notMem he_inj t hmem_succ
  dsimp [K] at h_time h_iter h_erase_stable
  refine ⟨h_time, he₀, fun t ↦ ?_, h_erase_stable⟩
  have ht_lt : t.1 < T := h_time ▸ t.2
  have hsucc := candidatePrefixGraph_succ G₀ e he_card (t.cast h_time)
  dsimp only [Fin.val_cast] at hsucc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h_iter t.1 (by omega)]
    exact notMem_candidatePrefixGraph_self he_notMem he_inj (t.cast h_time)
  · intro f
    rw [h_iter (t.1 + 1) (by omega), h_iter t.1 (by omega), hsucc, mem_insert]
  · intro hmem
    rcases mem_copies_complete_iff.mp hmem with ⟨_, _, hsub, hEq⟩
    have het_mem : e (t.cast h_time) ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges := by
      apply hsub
      rw [← hEq]
      exact (ha (t.cast h_time)).2.1
    rw [h_iter t.1 (by omega)] at het_mem
    exact notMem_candidatePrefixGraph_self he_notMem he_inj (t.cast h_time) het_mem
  · intro M
    refine ⟨fun hM ↦ ?_, ?_⟩
    · by_cases hM_prev : M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies
          (complete r (Fin (r + 1)))
      · exact .inr hM_prev
      · rcases mem_copies_complete_iff.mp hM with ⟨X, hX, hXsub, hMEq⟩
        have hXcard : #X = r + 1 := (mem_powersetCard.mp hX).2
        have h_not_sub : ¬ X.powersetCard r ⊆
            (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges := fun hsub ↦
          hM_prev (mem_copies_complete_iff.mpr ⟨X, hX, hsub, hMEq⟩)
        rw [not_subset] at h_not_sub
        rcases h_not_sub with ⟨f, hfX, hf_not⟩
        have hf_succ : f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges :=
          hXsub hfX
        rw [h_iter (t.1 + 1) (by omega), hsucc, mem_insert] at hf_succ
        rw [h_iter t.1 (by omega)] at hf_not
        have hfe : f = e (t.cast h_time) := hf_succ.resolve_right hf_not
        subst hfe
        have hf_cond : e (t.cast h_time) ∉ G₀.edges ∧
            ∀ t' : Fin T, (t'.1 : ℤ) < (t.1 : ℤ) → e t' ≠ e (t.cast h_time) := by
          rw [mem_candidatePrefixGraph_edges, not_or] at hf_not
          exact ⟨hf_not.1, fun t' ht' hEq ↦ hf_not.2 ⟨t', by omega, hEq⟩⟩
        have hnot_neg : ¬ ((t.1 : ℤ) < 0) := by omega
        obtain ⟨t', ht'_eq, _, hXU⟩ := hb t.1 (by omega) (by omega) (e (t.cast h_time)) X
          (by simp only [hnot_neg, ↓reduceIte]; exact hf_cond) hXcard hfX (fun g hg hgf ↦ by
            simp only [hnot_neg, ↓reduceIte]
            have hg_succ : g ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges :=
              hXsub hg
            rw [h_iter (t.1 + 1) (by omega), hsucc, mem_insert] at hg_succ
            have hgp := hg_succ.resolve_left hgf
            rw [mem_candidatePrefixGraph_edges] at hgp
            rcases hgp with hg₀ | ⟨t'', ht'', rfl⟩
            · exact .inl hg₀
            · exact .inr ⟨t'', by omega, rfl⟩)
        have htt' : t' = t.cast h_time := Fin.ext (by exact_mod_cast ht'_eq.symm)
        exact .inl (UniformHypergraph.ext (hMEq.trans (by rw [hXU, htt'])))
    · rintro (rfl | hM_prev)
      · refine mem_copies_complete_iff.mpr
          ⟨U (t.cast h_time), mem_powersetCard.mpr ⟨subset_univ _, hU_card _⟩, ?_, rfl⟩
        intro g hg
        rw [h_iter (t.1 + 1) (by omega), hsucc, mem_insert]
        by_cases hge : g = e (t.cast h_time)
        · exact .inl hge
        · refine .inr ?_
          by_cases hg_prev : g = Fin.cases e₀ e (t.cast h_time).castSucc
          · rw [hg_prev]
            rcases t with ⟨tv, htv⟩
            dsimp [K] at htv
            cases tv with
            | zero =>
              have hcast : ((⟨0, htv⟩ : Fin (G₀.bootstrapTime (complete r (Fin (r + 1))))).cast
                  h_time).castSucc = 0 := rfl
              rw [hcast, Fin.cases_zero, mem_candidatePrefixGraph_edges]
              exact .inl he₀
            | succ k' =>
              have hcast : ((⟨k' + 1, htv⟩ : Fin (G₀.bootstrapTime (complete r (Fin (r + 1))))).cast
                  h_time).castSucc = Fin.succ ⟨k', by omega⟩ := rfl
              rw [hcast, Fin.cases_succ, mem_candidatePrefixGraph_edges]
              exact .inr ⟨⟨k', by omega⟩, Nat.lt_succ_self k', rfl⟩
          · rw [mem_candidatePrefixGraph_edges]
            exact (ha (t.cast h_time)).2.2 g hg hg_prev hge
      · exact copies_mono (edges_subset_bootstrapStep _ _) hM_prev

/-- **Deterministic single-step chain criterion (forward civilised)**: if `e₀ ∈ G₀.edges`,
`e : Fin T → Finset V` is an injective sequence of hyperedges outside `G₀.edges`, and
`U : Fin T → Finset V` is a sequence of `(r + 1)`-element sets satisfying conditions `(a)` and
`(b)` of Noel and Ranganathan, then `G₀.bootstrapTime (complete r (Fin (r + 1))) = T` and `G₀` is
forward `K_{r+1}^{(r)}`-civilised with trigger `e₀`, infected sequence `e`, and completed cliques
`(V, (U t).powersetCard r)`. -/
theorem isForwardCivilised_of_chain_criterion [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ}
    {e : Fin T → Finset V} {U : Fin T → Finset V}
    (he_notMem : ∀ t : Fin T, e t ∉ G₀.edges)
    (he_inj : Function.Injective e)
    (hU_card : ∀ t : Fin T, #(U t) = r + 1)
    (ha : ∀ t : Fin T,
      Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
      e t ∈ (U t).powersetCard r ∧
      ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
        f ∈ G₀.edges ∨ ∃ t' : Fin T, t'.1 < t.1 ∧ e t' = f)
    (hb : ∀ (s : ℤ), -1 ≤ s → s ≤ T → ∀ (f X : Finset V),
      (if s < 0 then f ∉ (G₀.eraseEdge e₀).edges
       else f ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f) →
      #X = r + 1 → f ∈ X.powersetCard r →
      (∀ g ∈ X.powersetCard r, g ≠ f →
        if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
        else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) →
      ∃ t : Fin T, s = t.1 ∧ f = e t ∧ X = U t) :
    G₀.bootstrapTime (complete r (Fin (r + 1))) = T ∧ G₀.IsForwardCivilised := by
  obtain ⟨h_time, he₀', hstep, hst⟩ :=
    chain_criterion_aux he₀ he_notMem he_inj hU_card ha hb
  exact ⟨h_time, ⟨e₀, _, _, he₀', hstep, hst⟩⟩

/-- **Deterministic single-step chain criterion (full civilised)**: under the stronger
condition `(a⁺)` that every remaining hyperedge of `(U t).powersetCard r \ {e_{t-1}, e_t}`
already lies in `(G₀.eraseEdge e₀).edges`, `G₀` is `K_{r+1}^{(r)}`-civilised with exact running
time `T`. -/
theorem isCivilised_of_chain_criterion [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ}
    {e : Fin T → Finset V} {U : Fin T → Finset V}
    (he_notMem : ∀ t : Fin T, e t ∉ G₀.edges)
    (he_inj : Function.Injective e)
    (hU_card : ∀ t : Fin T, #(U t) = r + 1)
    (ha_plus : ∀ t : Fin T,
      Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
      e t ∈ (U t).powersetCard r ∧
      ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
        f ∈ (G₀.eraseEdge e₀).edges)
    (hb : ∀ (s : ℤ), -1 ≤ s → s ≤ T → ∀ (f X : Finset V),
      (if s < 0 then f ∉ (G₀.eraseEdge e₀).edges
       else f ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f) →
      #X = r + 1 → f ∈ X.powersetCard r →
      (∀ g ∈ X.powersetCard r, g ≠ f →
        if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
        else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) →
      ∃ t : Fin T, s = t.1 ∧ f = e t ∧ X = U t) :
    G₀.bootstrapTime (complete r (Fin (r + 1))) = T ∧ G₀.IsCivilised := by
  classical
  have ha : ∀ t : Fin T,
      Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
      e t ∈ (U t).powersetCard r ∧
      ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
        f ∈ G₀.edges ∨ ∃ t' : Fin T, t'.1 < t.1 ∧ e t' = f := by
    intro t
    refine ⟨(ha_plus t).1, (ha_plus t).2.1, fun f hf h1 h2 ↦ ?_⟩
    exact .inl (mem_eraseEdge_edges_iff.mp ((ha_plus t).2.2 f hf h1 h2)).2
  obtain ⟨h_time, he₀', hstep, hst⟩ :=
    chain_criterion_aux he₀ he_notMem he_inj hU_card ha hb
  have hseq_notMem : ∀ k : Fin (T + 1), Fin.cases e₀ e k ∉ (G₀.eraseEdge e₀).edges := by
    intro k
    refine Fin.cases ?_ (fun t ↦ ?_) k
    · simp
    · rw [mem_eraseEdge_edges_iff]
      exact fun h ↦ he_notMem t h.2
  refine ⟨h_time, ⟨e₀, _, _, he₀', hstep, fun t f ↦ ?_, hst⟩⟩
  constructor
  · rintro ⟨hfH, k, rfl⟩
    by_contra! hne
    have hfj : ∀ j : Fin (G₀.bootstrapTime (complete r (Fin (r + 1))) + 1),
        Fin.cases (motive := fun _ ↦ Finset V) e₀ (fun t ↦ e (t.cast h_time)) j =
          Fin.cases (motive := fun _ ↦ Finset V) e₀ e (j.cast (by omega) : Fin (T + 1)) := by
      intro j
      by_cases hj0 : j.1 = 0
      · have hj_eq0 : j = 0 := Fin.ext hj0
        subst hj_eq0
        rw [Fin.cases_zero, Fin.cast_zero, Fin.cases_zero]
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hj_eqs : j = Fin.succ ⟨j', by omega⟩ := Fin.ext hj'
        rw [hj_eqs, Fin.cases_succ]
        rfl
    rw [hfj k] at hfH hne
    rw [hfj t.castSucc] at hne
    exact hseq_notMem (k.cast (by omega) : Fin (T + 1))
      ((ha_plus (t.cast h_time)).2.2 _ hfH hne.1 hne.2)
  · rintro (rfl | rfl)
    · refine ⟨?_, ⟨t.castSucc, rfl⟩⟩
      rcases t with ⟨tv, htv⟩
      cases tv with
      | zero => exact (ha_plus ⟨0, by omega⟩).1
      | succ k' => exact (ha_plus ⟨k' + 1, by omega⟩).1
    · refine ⟨(ha_plus (t.cast h_time)).2.1, ⟨t.succ, by simp⟩⟩

private lemma exists_chain_witness_aux [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges)
    {T : ℕ} (hT : G₀.bootstrapTime (complete r (Fin (r + 1))) = T)
    {e : Fin T → Finset V} {H : Fin T → UniformHypergraph r V}
    (hstep : ∀ t : Fin T,
      e t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges ∧
      (∀ f : Finset V,
        f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges ↔
          f = e t ∨ f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges) ∧
      H t ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies (complete r (Fin (r + 1))) ∧
      (∀ M : UniformHypergraph r V,
        M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).copies
            (complete r (Fin (r + 1))) ↔
          M = H t ∨
            M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies
              (complete r (Fin (r + 1)))))
    (hst : (G₀.eraseEdge e₀).IsBootstrapStable (complete r (Fin (r + 1)))) :
    ∃ (U : Fin T → Finset V),
      (∀ t : Fin T, (H t).edges = (U t).powersetCard r) ∧
      (∀ t : Fin T, e t ∉ G₀.edges) ∧
      Function.Injective e ∧
      (∀ t : Fin T, #(U t) = r + 1) ∧
      (∀ t : Fin T,
        Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
        e t ∈ (U t).powersetCard r ∧
        ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
          f ∈ G₀.edges ∨ ∃ t' : Fin T, t'.1 < t.1 ∧ e t' = f) ∧
      (∀ (s : ℤ), -1 ≤ s → s ≤ T → ∀ (f X : Finset V),
        (if s < 0 then f ∉ (G₀.eraseEdge e₀).edges
         else f ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f) →
        #X = r + 1 → f ∈ X.powersetCard r →
        (∀ g ∈ X.powersetCard r, g ≠ f →
          if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
          else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) →
        ∃ t : Fin T, s = t.1 ∧ f = e t ∧ X = U t) := by
  classical
  have hsub_iter0 : ∀ k : ℕ, G₀.edges ⊆ (G₀.bootstrapIter (complete r (Fin (r + 1))) k).edges := by
    intro k
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => rw [bootstrapIter_succ]; exact ih.trans (edges_subset_bootstrapStep _ _)
  have he_notMem : ∀ t : Fin T, e t ∉ G₀.edges := fun t hmem ↦ (hstep t).1 (hsub_iter0 t.1 hmem)
  have he_card : ∀ t : Fin T, #(e t) = r := fun t ↦ by
    have hmem : e t ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges :=
      ((hstep t).2.1 (e t)).mpr (.inl rfl)
    exact (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edge_card (e t) hmem
  have he_inj : Function.Injective e := by
    intro t₁ t₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : ∀ k : ℕ, t₁.1 + 1 ≤ k →
          e t₁ ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) k).edges := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => exact ((hstep t₁).2.1 (e t₁)).mpr (.inl rfl)
        | succ d ih =>
          rw [← Nat.add_assoc, bootstrapIter_succ]
          exact edges_subset_bootstrapStep _ _ (ih (by omega))
      exact (hstep t₂).1 (hEq ▸ hsub t₂.1 hlt)
    · have hsub : ∀ k : ℕ, t₂.1 + 1 ≤ k →
          e t₂ ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) k).edges := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => exact ((hstep t₂).2.1 (e t₂)).mpr (.inl rfl)
        | succ d ih =>
          rw [← Nat.add_assoc, bootstrapIter_succ]
          exact edges_subset_bootstrapStep _ _ (ih (by omega))
      exact (hstep t₁).1 (hEq.symm ▸ hsub t₁.1 hgt)
  have hex_U : ∀ t : Fin T, ∃ X : Finset V,
      #X = r + 1 ∧
      X.powersetCard r ⊆ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges ∧
      (H t).edges = X.powersetCard r := by
    intro t
    have hHt : H t ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).copies
        (complete r (Fin (r + 1))) := ((hstep t).2.2.2 (H t)).mpr (.inl rfl)
    rcases mem_copies_complete_iff.mp hHt with ⟨X, hX, hHsub, hHEq⟩
    exact ⟨X, (mem_powersetCard.mp hX).2, hHsub, hHEq⟩
  let U : Fin T → Finset V := fun t ↦ Classical.choose (hex_U t)
  have hU_spec : ∀ t : Fin T, #(U t) = r + 1 ∧
      (U t).powersetCard r ⊆ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).edges ∧
      (H t).edges = (U t).powersetCard r := fun t ↦ Classical.choose_spec (hex_U t)
  refine ⟨U, fun t ↦ (hU_spec t).2.2, he_notMem, he_inj, fun t ↦ (hU_spec t).1, fun t ↦ ?_,
    fun s hs_lo hs_hi f X hf_not hXcard hfX hall ↦ ?_⟩
  · have hpref : ∀ (k : ℕ) (g : Finset V),
        g ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) k).edges →
        g ∈ G₀.edges ∨ ∃ t' : Fin T, t'.1 < k ∧ e t' = g := by
      intro k
      induction k with
      | zero => intro g hg; exact .inl hg
      | succ k ih =>
        intro g hg
        by_cases hkT : k < T
        · rcases ((hstep ⟨k, hkT⟩).2.1 g).mp hg with rfl | hg'
          · exact .inr ⟨⟨k, hkT⟩, Nat.lt_succ_self k, rfl⟩
          · rcases ih g hg' with hg₀ | ⟨t', ht', rfl⟩
            · exact .inl hg₀
            · exact .inr ⟨t', Nat.lt_succ_of_lt ht', rfl⟩
        · have hstab1 := bootstrapIter_eq_bootstrapClosure_of_le (G := G₀)
            (H := complete r (Fin (r + 1)))
            (by omega : G₀.bootstrapTime (complete r (Fin (r + 1))) ≤ k + 1)
          have hstab0 := bootstrapIter_eq_bootstrapClosure_of_le (G := G₀)
            (H := complete r (Fin (r + 1)))
            (by omega : G₀.bootstrapTime (complete r (Fin (r + 1))) ≤ k)
          rw [hstab1, ← hstab0] at hg
          rcases ih g hg with hg₀ | ⟨t', ht', rfl⟩
          · exact .inl hg₀
          · exact .inr ⟨t', by omega, rfl⟩
    have het_in : e t ∈ (U t).powersetCard r := by
      by_contra het_not
      apply (hstep t).2.2.1
      refine mem_copies_complete_iff.mpr
        ⟨U t, mem_powersetCard.mpr ⟨subset_univ _, (hU_spec t).1⟩, fun g hg ↦ ?_, (hU_spec t).2.2⟩
      have hg_succ := (hU_spec t).2.1 hg
      rw [(hstep t).2.1 g] at hg_succ
      exact hg_succ.resolve_left fun hEq ↦ het_not (hEq ▸ hg)
    have hpred_in : Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r := by
      by_contra hpred_not
      rcases t with ⟨tv, htv⟩
      have hsub_erase : ∀ g ∈ (U ⟨tv, htv⟩).powersetCard r, g ≠ e ⟨tv, htv⟩ →
          g ∈ ((G₀.bootstrapIter (complete r (Fin (r + 1))) tv).eraseEdge
            (Fin.cases e₀ e (⟨tv, htv⟩ : Fin T).castSucc)).edges := by
        intro g hg hge
        rw [mem_eraseEdge_edges_iff]
        refine ⟨fun hEq ↦ hpred_not (hEq ▸ hg), ?_⟩
        have hg_succ := (hU_spec ⟨tv, htv⟩).2.1 hg
        rw [(hstep ⟨tv, htv⟩).2.1 g] at hg_succ
        exact hg_succ.resolve_left hge
      have het_step : e ⟨tv, htv⟩ ∈
          (((G₀.bootstrapIter (complete r (Fin (r + 1))) tv).eraseEdge
            (Fin.cases e₀ e (⟨tv, htv⟩ : Fin T).castSucc)).bootstrapStep
              (complete r (Fin (r + 1)))).edges := by
        have hsubU : e ⟨tv, htv⟩ ⊆ U ⟨tv, htv⟩ := (mem_powersetCard.mp het_in).1
        have hsdiff : #(U ⟨tv, htv⟩ \ e ⟨tv, htv⟩) = 1 := by
          rw [card_sdiff_of_subset hsubU, (hU_spec ⟨tv, htv⟩).1, he_card ⟨tv, htv⟩]; omega
        obtain ⟨x, hx_eq⟩ := card_eq_one.mp hsdiff
        have hxU : x ∈ U ⟨tv, htv⟩ := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).1
        have hx_not : x ∉ e ⟨tv, htv⟩ := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).2
        refine mem_bootstrapStep_complete_succ_iff.mpr
          (.inr ⟨he_card ⟨tv, htv⟩, x, hx_not, fun g hg hge ↦ ?_⟩)
        have hU_ins : insert x (e ⟨tv, htv⟩) = U ⟨tv, htv⟩ := by
          ext y; simp only [mem_insert]
          exact ⟨fun h ↦ h.elim (· ▸ hxU) (hsubU ·), fun hyU ↦
            if hye : y ∈ e ⟨tv, htv⟩ then .inr hye
            else .inl (mem_singleton.mp (hx_eq ▸ mem_sdiff.mpr ⟨hyU, hye⟩))⟩
        rw [hU_ins] at hg
        exact hsub_erase g hg hge
      cases tv with
      | zero =>
        have h0 : (⟨0, htv⟩ : Fin T).castSucc = 0 := rfl
        rw [h0, Fin.cases_zero, bootstrapIter_zero, isBootstrapStable_iff.mp hst,
          mem_eraseEdge_edges_iff] at het_step
        exact (hstep ⟨0, htv⟩).1 het_step.2
      | succ k' =>
        have hcast : (⟨k' + 1, htv⟩ : Fin T).castSucc = Fin.succ ⟨k', by omega⟩ := rfl
        rw [hcast, Fin.cases_succ] at het_step
        have hsub_k' : ((G₀.bootstrapIter (complete r (Fin (r + 1))) (k' + 1)).eraseEdge
            (e ⟨k', by omega⟩)).edges ⊆
            (G₀.bootstrapIter (complete r (Fin (r + 1))) k').edges := by
          intro g hg
          rw [mem_eraseEdge_edges_iff, (hstep ⟨k', by omega⟩).2.1] at hg
          exact hg.2.resolve_left hg.1
        have hmono := bootstrapStep_mono hsub_k' het_step
        rw [← bootstrapIter_succ] at hmono
        exact (hstep ⟨k' + 1, htv⟩).1 hmono
    refine ⟨hpred_in, het_in, fun f hf hne1 hne2 ↦ ?_⟩
    have hf_prev : f ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).edges :=
      (((hstep t).2.1 f).mp ((hU_spec t).2.1 hf)).resolve_left hne2
    rcases hpref t.1 f hf_prev with hf₀ | ⟨t', ht', rfl⟩
    · exact .inl hf₀
    · exact .inr ⟨t', ht', rfl⟩
  · have hiter_eq : ∀ k : ℕ, k ≤ T → ∀ g : Finset V,
        g ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) k).edges ↔
          g ∈ G₀.edges ∨ ∃ t : Fin T, t.1 < k ∧ e t = g := by
      intro k
      induction k with
      | zero => intro _ g; simp
      | succ k ih =>
        intro hkT g
        have hstep_k := (hstep ⟨k, hkT⟩).2.1 g
        dsimp at hstep_k
        rw [bootstrapIter_succ, hstep_k, ih (by omega)]
        refine ⟨?_, ?_⟩
        · rintro (rfl | hg₀ | ⟨t', ht', rfl⟩)
          · exact .inr ⟨⟨k, hkT⟩, Nat.lt_succ_self k, rfl⟩
          · exact .inl hg₀
          · exact .inr ⟨t', Nat.lt_succ_of_lt ht', rfl⟩
        · rintro (hg₀ | ⟨t', ht', rfl⟩)
          · exact .inr (.inl hg₀)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | hEq
            · exact .inr (.inr ⟨t', hlt, rfl⟩)
            · exact .inl (congrArg e (Fin.ext hEq))
    by_cases hs0 : s < 0
    · simp only [hs0, ↓reduceIte] at hf_not hall
      exfalso
      have hf_step : f ∈ ((G₀.eraseEdge e₀).bootstrapStep (complete r (Fin (r + 1)))).edges := by
        have hsub : f ⊆ X := (mem_powersetCard.mp hfX).1
        have hf_r : #f = r := (mem_powersetCard.mp hfX).2
        have hsdiff : #(X \ f) = 1 := by rw [card_sdiff_of_subset hsub, hXcard, hf_r]; omega
        obtain ⟨x, hx_eq⟩ := card_eq_one.mp hsdiff
        have hxX : x ∈ X := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).1
        have hx_not : x ∉ f := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).2
        refine mem_bootstrapStep_complete_succ_iff.mpr (.inr ⟨hf_r, x, hx_not, fun g hg hgf ↦ ?_⟩)
        have hX_ins : insert x f = X := by
          ext y; simp only [mem_insert]
          exact ⟨fun h ↦ h.elim (· ▸ hxX) (hsub ·), fun hyX ↦
            if hyf : y ∈ f then .inr hyf
            else .inl (mem_singleton.mp (hx_eq ▸ mem_sdiff.mpr ⟨hyX, hyf⟩))⟩
        rw [hX_ins] at hg
        exact hall g hg hgf
      rw [isBootstrapStable_iff.mp hst] at hf_step
      exact hf_not hf_step
    · obtain ⟨k, hkT, rfl⟩ : ∃ k : ℕ, k ≤ T ∧ s = (k : ℤ) := ⟨s.toNat, by omega, by omega⟩
      simp only [hs0, ↓reduceIte] at hf_not hall
      have hf_not_k : f ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) k).edges := by
        rw [hiter_eq k hkT, not_or]
        exact ⟨hf_not.1, fun ⟨t, ht, hEq⟩ ↦ hf_not.2 t (by exact_mod_cast ht) hEq⟩
      have hf_step : f ∈ ((G₀.bootstrapIter (complete r (Fin (r + 1))) k).bootstrapStep
          (complete r (Fin (r + 1)))).edges := by
        have hsub : f ⊆ X := (mem_powersetCard.mp hfX).1
        have hf_r : #f = r := (mem_powersetCard.mp hfX).2
        have hsdiff : #(X \ f) = 1 := by rw [card_sdiff_of_subset hsub, hXcard, hf_r]; omega
        obtain ⟨x, hx_eq⟩ := card_eq_one.mp hsdiff
        have hxX : x ∈ X := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).1
        have hx_not : x ∉ f := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).2
        refine mem_bootstrapStep_complete_succ_iff.mpr (.inr ⟨hf_r, x, hx_not, fun g hg hgf ↦ ?_⟩)
        have hX_ins : insert x f = X := by
          ext y; simp only [mem_insert]
          exact ⟨fun h ↦ h.elim (· ▸ hxX) (hsub ·), fun hyX ↦
            if hyf : y ∈ f then .inr hyf
            else .inl (mem_singleton.mp (hx_eq ▸ mem_sdiff.mpr ⟨hyX, hyf⟩))⟩
        rw [hX_ins] at hg
        rw [hiter_eq k hkT]
        rcases hall g hg hgf with hg₀ | ⟨t, ht, rfl⟩
        · exact .inl hg₀
        · exact .inr ⟨t, by exact_mod_cast ht, rfl⟩
      rw [← bootstrapIter_succ] at hf_step
      by_cases hk_lt : k < T
      · let t : Fin T := ⟨k, hk_lt⟩
        have hfe : f = e t := (((hstep t).2.1 f).mp hf_step).resolve_right hf_not_k
        let M : UniformHypergraph r V := ⟨X.powersetCard r, fun _ hg ↦ (mem_powersetCard.mp hg).2⟩
        have hM_copy : M ∈ (G₀.bootstrapIter (complete r (Fin (r + 1))) (t.1 + 1)).copies
            (complete r (Fin (r + 1))) :=
          mem_copies_complete_iff.mpr
            ⟨X, mem_powersetCard.mpr ⟨subset_univ _, hXcard⟩, fun g hg ↦ by
            by_cases hgf : g = f
            · exact hgf ▸ hf_step
            · rw [bootstrapIter_succ]
              refine edges_subset_bootstrapStep _ _ ((hiter_eq k hkT g).mpr ?_)
              rcases hall g hg hgf with hg₀ | ⟨t', ht', rfl⟩
              · exact .inl hg₀
              · exact .inr ⟨t', by exact_mod_cast ht', rfl⟩, rfl⟩
        have hM_not : M ∉ (G₀.bootstrapIter (complete r (Fin (r + 1))) t.1).copies
            (complete r (Fin (r + 1))) := by
          intro hM_prev
          rcases mem_copies_complete_iff.mp hM_prev with ⟨_, _, hsub, hMEq⟩
          exact hf_not_k (hsub (hMEq ▸ hfX))
        have hMH : M = H t := (((hstep t).2.2.2 M).mp hM_copy).resolve_right hM_not
        have hXU : X = U t := by
          have hr1 : 1 ≤ r := by
            by_contra hr0
            have he₀0 : e₀ = ∅ := card_eq_zero.mp (by have := G₀.edge_card e₀ he₀; omega)
            have het0 : e t = ∅ := card_eq_zero.mp (by have := he_card t; omega)
            exact he_notMem t (het0.trans he₀0.symm ▸ he₀)
          have hM_edges : X.powersetCard r = (U t).powersetCard r :=
            (congrArg UniformHypergraph.edges hMH).trans (hU_spec t).2.2
          ext v
          constructor
          · intro hvX
            have hne_ex : (X.erase v).Nonempty :=
              card_pos.mp (by rw [card_erase_of_mem hvX, hXcard]; omega)
            obtain ⟨w, hw⟩ := hne_ex
            have hwv : w ≠ v := (mem_erase.mp hw).1
            have hwX : w ∈ X := (mem_erase.mp hw).2
            have her_mem : X.erase w ∈ (U t).powersetCard r := by
              rw [← hM_edges, mem_powersetCard]
              exact ⟨erase_subset _ _, by rw [card_erase_of_mem hwX, hXcard]; omega⟩
            exact (mem_powersetCard.mp her_mem).1 (mem_erase.mpr ⟨hwv.symm, hvX⟩)
          · intro hvU
            have hne_ex : ((U t).erase v).Nonempty :=
              card_pos.mp (by rw [card_erase_of_mem hvU, (hU_spec t).1]; omega)
            obtain ⟨w, hw⟩ := hne_ex
            have hwv : w ≠ v := (mem_erase.mp hw).1
            have hwU : w ∈ U t := (mem_erase.mp hw).2
            have her_mem : (U t).erase w ∈ X.powersetCard r := by
              rw [hM_edges, mem_powersetCard]
              exact ⟨erase_subset _ _, by rw [card_erase_of_mem hwU, (hU_spec t).1]; omega⟩
            exact (mem_powersetCard.mp her_mem).1 (mem_erase.mpr ⟨hwv.symm, hvU⟩)
        exact ⟨t, rfl, hfe, hXU⟩
      · exfalso
        have hk_eq : k = T := by omega
        subst hk_eq
        have hstab := bootstrapTime_le_iff.mp
          (by omega : G₀.bootstrapTime (complete r (Fin (r + 1))) ≤ k)
        rw [← hstab] at hf_step
        exact hf_not_k hf_step

/-- Converse of the forward deterministic chain criterion: every forward `K_{r+1}^{(r)}`-civilised
hypergraph `G₀` admits `(e₀, e, U)` satisfying conditions `(a)` and `(b)`. -/
theorem IsForwardCivilised.exists_chain_witness [Fintype V] {G₀ : UniformHypergraph r V}
    (h : G₀.IsForwardCivilised) :
    let T := G₀.bootstrapTime (complete r (Fin (r + 1)))
    ∃ (e₀ : Finset V) (e : Fin T → Finset V) (U : Fin T → Finset V),
      e₀ ∈ G₀.edges ∧ (∀ t : Fin T, e t ∉ G₀.edges) ∧ Function.Injective e ∧
      (∀ t : Fin T, #(U t) = r + 1) ∧
      (∀ t : Fin T,
        Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
        e t ∈ (U t).powersetCard r ∧
        ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
          f ∈ G₀.edges ∨ ∃ t' : Fin T, t'.1 < t.1 ∧ e t' = f) ∧
      (∀ (s : ℤ), -1 ≤ s → s ≤ T → ∀ (f X : Finset V),
        (if s < 0 then f ∉ (G₀.eraseEdge e₀).edges
         else f ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f) →
        #X = r + 1 → f ∈ X.powersetCard r →
        (∀ g ∈ X.powersetCard r, g ≠ f →
          if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
          else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) →
        ∃ t : Fin T, s = t.1 ∧ f = e t ∧ X = U t) := by
  classical
  rcases h with ⟨e₀, e, H, he₀, hstep, hst⟩
  obtain ⟨U, _, he_notMem, he_inj, hU_card, ha, hb⟩ :=
    exists_chain_witness_aux he₀ rfl hstep hst
  exact ⟨e₀, e, U, he₀, he_notMem, he_inj, hU_card, ha, hb⟩

/-- Converse of the full deterministic chain criterion: every `K_{r+1}^{(r)}`-civilised
hypergraph `G₀` admits `(e₀, e, U)` satisfying conditions `(a⁺)` and `(b)`. -/
theorem IsCivilised.exists_chain_witness [Fintype V] {G₀ : UniformHypergraph r V}
    (h : G₀.IsCivilised) :
    let T := G₀.bootstrapTime (complete r (Fin (r + 1)))
    ∃ (e₀ : Finset V) (e : Fin T → Finset V) (U : Fin T → Finset V),
      e₀ ∈ G₀.edges ∧ (∀ t : Fin T, e t ∉ G₀.edges) ∧ Function.Injective e ∧
      (∀ t : Fin T, #(U t) = r + 1) ∧
      (∀ t : Fin T,
        Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
        e t ∈ (U t).powersetCard r ∧
        ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
          f ∈ (G₀.eraseEdge e₀).edges) ∧
      (∀ (s : ℤ), -1 ≤ s → s ≤ T → ∀ (f X : Finset V),
        (if s < 0 then f ∉ (G₀.eraseEdge e₀).edges
         else f ∉ G₀.edges ∧ ∀ t : Fin T, (t.1 : ℤ) < s → e t ≠ f) →
        #X = r + 1 → f ∈ X.powersetCard r →
        (∀ g ∈ X.powersetCard r, g ≠ f →
          if s < 0 then g ∈ (G₀.eraseEdge e₀).edges
          else g ∈ G₀.edges ∨ ∃ t : Fin T, (t.1 : ℤ) < s ∧ e t = g) →
        ∃ t : Fin T, s = t.1 ∧ f = e t ∧ X = U t) := by
  classical
  rcases h with ⟨e₀, e, H, he₀, hstep, hcond2, hst⟩
  obtain ⟨U, hH_edges, he_notMem, he_inj, hU_card, ha, hb⟩ :=
    exists_chain_witness_aux he₀ rfl hstep hst
  refine ⟨e₀, e, U, he₀, he_notMem, he_inj, hU_card, fun t ↦ ?_, hb⟩
  refine ⟨(ha t).1, (ha t).2.1, fun f hf hne1 hne2 ↦ ?_⟩
  rw [mem_eraseEdge_edges_iff]
  refine ⟨fun hEq0 ↦ ?_, ?_⟩
  · have hmem := (hcond2 t f).mp ⟨(hH_edges t).symm ▸ hf, ⟨0, hEq0.symm⟩⟩
    exact hmem.elim hne1 hne2
  · rcases (ha t).2.2 f hf hne1 hne2 with hf₀ | ⟨t', _, hEqt'⟩
    · exact hf₀
    · have hmem := (hcond2 t f).mp ⟨(hH_edges t).symm ▸ hf, ⟨t'.succ, hEqt'⟩⟩
      exact absurd hmem (not_or.mpr ⟨hne1, hne2⟩)

end ChainCriterion

end TauCeti.UniformHypergraph
