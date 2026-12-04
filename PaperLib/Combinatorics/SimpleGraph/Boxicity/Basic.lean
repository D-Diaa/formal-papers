module

public import PaperLib.Combinatorics.SimpleGraph.Boxicity.Defs
public import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Edge-Count Bounds, Strong Boxicity Lower Bounds, Edit Bounds, and Witnesses

This module develops core upper and lower bounds on `PaperLib.SimpleGraph.boxicity` and
`PaperLib.SimpleGraph.strongBoxicity` for finite simple graphs, single-step minor edit
inequalities, and concrete separation witnesses:

1. **Roberts' vertex- and edge-count bounds (`thm:bx_roberts_edge_bound`)**:
   `PaperLib.SimpleGraph.boxicity_le_card_of_nonempty` and
   `PaperLib.SimpleGraph.boxicity_le_ncard_edgeSet` (`boxicity G ≤ G.edgeSet.ncard` whenever
   `1 ≤ G.edgeSet.ncard`), proved via a maximum matching of the complement on non-isolated
   vertices, handshaking, and coordinate-$0$ shifting of isolated vertices.
2. **Strong boxicity lower bound (`thm:bx_strong_lower_bound`)**:
   `PaperLib.SimpleGraph.not_isStrongBoxRepr_one_pathGraph_three`,
   `PaperLib.SimpleGraph.not_isStrongBoxRepr_one_completeGraph_fin_three`,
   `PaperLib.SimpleGraph.two_le_strongBoxicity_of_exists_degree_ge_two`,
   `PaperLib.SimpleGraph.Connected.two_le_strongBoxicity`, and
   `PaperLib.SimpleGraph.Connected.two_le_strongBoxicity_of_two_le_ncard_edgeSet`.
3. **Single-step minor edit bounds (`thm:bx_vertex_edge_deletion`, `thm:bx_edge_contraction`)**:
   - Vertex deletion: `PaperLib.SimpleGraph.strongBoxicity_induce_compl_le`,
     `PaperLib.SimpleGraph.strongBoxicity_le_induce_compl_add_one`,
     `PaperLib.SimpleGraph.boxicity_induce_compl_le`, and
     `PaperLib.SimpleGraph.boxicity_le_induce_compl_add_one`.
   - Edge deletion: `PaperLib.SimpleGraph.strongBoxicity_deleteEdges_singleton_le_add_one`,
     `PaperLib.SimpleGraph.strongBoxicity_le_deleteEdges_singleton_add_one`,
     `PaperLib.SimpleGraph.boxicity_deleteEdges_singleton_le_add_one`, and
     `PaperLib.SimpleGraph.boxicity_le_deleteEdges_singleton_add_one`.
   - Edge contraction: `PaperLib.SimpleGraph.strongBoxicity_le_contractEdge_add_two` and
     `PaperLib.SimpleGraph.boxicity_le_contractEdge_add_two`.
4. **Concrete separation witnesses (`thm:bx_witnesses`)**: exact evaluations on `pathGraph 3`,
   `completeGraph (Fin 3)`, `(⊥ : SimpleGraph (Fin 3))`, and `cycleGraph 4`.

## Main declarations

- `PaperLib.SimpleGraph.boxicity_le_card_of_nonempty`,
  `PaperLib.SimpleGraph.boxicity_le_ncard_edgeSet`
- `PaperLib.SimpleGraph.not_isStrongBoxRepr_one_pathGraph_three`,
  `PaperLib.SimpleGraph.not_isStrongBoxRepr_one_completeGraph_fin_three`,
  `PaperLib.SimpleGraph.two_le_strongBoxicity_of_exists_degree_ge_two`,
  `PaperLib.SimpleGraph.Connected.two_le_strongBoxicity`,
  `PaperLib.SimpleGraph.Connected.two_le_strongBoxicity_of_two_le_ncard_edgeSet`
- `PaperLib.SimpleGraph.strongBoxicity_induce_compl_le`,
  `PaperLib.SimpleGraph.strongBoxicity_le_induce_compl_add_one`,
  `PaperLib.SimpleGraph.boxicity_induce_compl_le`,
  `PaperLib.SimpleGraph.boxicity_le_induce_compl_add_one`,
  `PaperLib.SimpleGraph.strongBoxicity_deleteEdges_singleton_le_add_one`,
  `PaperLib.SimpleGraph.strongBoxicity_le_deleteEdges_singleton_add_one`,
  `PaperLib.SimpleGraph.boxicity_deleteEdges_singleton_le_add_one`,
  `PaperLib.SimpleGraph.boxicity_le_deleteEdges_singleton_add_one`,
  `PaperLib.SimpleGraph.strongBoxicity_le_contractEdge_add_two`,
  `PaperLib.SimpleGraph.boxicity_le_contractEdge_add_two`
- `PaperLib.SimpleGraph.boxicity_pathGraph_three`,
  `PaperLib.SimpleGraph.strongBoxicity_pathGraph_three`,
  `PaperLib.SimpleGraph.boxicity_completeGraph_fin_three`,
  `PaperLib.SimpleGraph.strongBoxicity_completeGraph_fin_three`,
  `PaperLib.SimpleGraph.strongBoxicity_bot_fin_three`,
  `PaperLib.SimpleGraph.boxicity_cycleGraph_four`,
  `PaperLib.SimpleGraph.strongBoxicity_cycleGraph_four`

## References

- R. Diestel, *Graph Theory*, Springer, 2025. DOI: 10.1007/978-3-662-70107-2.
- W. T. Trotter, *A characterization of robert's inequality for boxicity*, Discrete Mathematics,
  1979. DOI: 10.1016/0012-365x(79)90137-7.
- L. S. Chandran, A. Das, and C. D. Shah, *Cubicity, boxicity, and vertex cover*, Discrete
  Mathematics, 2008. DOI: 10.1016/j.disc.2008.06.003.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.EuclideanGeometry

section RobertsEdgeBound

variable {V : Type*}

/-! ### Roberts' vertex- and edge-count upper bounds -/

/-- A finite nonempty simple graph has boxicity at most `Nat.card V`. -/
theorem boxicity_le_card_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    boxicity G ≤ Nat.card V := by
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  have hle := (exists_isBoxRepr_card_of_finite G).choose_spec.boxicity_le
  rwa [max_eq_right hpos] at hle

private def IsEdgeMatching {α : Type*} (H : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ H.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (e₁ : Set α) (e₂ : Set α)

private lemma exists_max_edgeMatching {α : Type*} [Finite α] (H : SimpleGraph α) :
    ∃ M : Finset (Sym2 α), IsEdgeMatching H M ∧
      ∀ M' : Finset (Sym2 α), IsEdgeMatching H M' → #M' ≤ #M := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let ℳ : Finset (Finset (Sym2 α)) := Finset.univ.filter (IsEdgeMatching H)
  have h_empty : (∅ : Finset (Sym2 α)) ∈ ℳ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  obtain ⟨M, hM_mem, hM_max⟩ := ℳ.exists_max_image Finset.card ⟨∅, h_empty⟩
  exact ⟨M, (Finset.mem_filter.mp hM_mem).2,
    fun M' hM' ↦ hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)⟩

private lemma two_mul_card_le_of_isEdgeMatching {α : Type*} [Finite α] {H : SimpleGraph α}
    {M : Finset (Sym2 α)} (hM : IsEdgeMatching H M) : 2 * #M ≤ Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let φ : M × Bool → α := fun p ↦ if p.2 then p.1.1.out.2 else p.1.1.out.1
  have hinj : Function.Injective φ := by
    rintro ⟨⟨e₁, he₁⟩, b₁⟩ ⟨⟨e₂, he₂⟩, b₂⟩ hφ
    have hadj₁ : H.Adj e₁.out.1 e₁.out.2 := by
      rw [← H.mem_edgeSet, Sym2.mk_fst_out_snd_out e₁]; exact hM.1 e₁ he₁
    have hmem : ∀ (e : Sym2 α) (b : Bool), (if b then e.out.2 else e.out.1) ∈ (e : Set α) := by
      intro e b; cases b
      · exact Sym2.out_fst_mem e
      · exact Sym2.out_snd_mem e
    by_cases he : e₁ = e₂
    · subst he
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hadj₁.ne (by simpa [φ] using hφ))
      · exact False.elim (hadj₁.ne.symm (by simpa [φ] using hφ))
      · rfl
    · exact False.elim (Set.disjoint_left.mp (hM.2 e₁ he₁ e₂ he₂ he)
        (hmem e₁ b₁) (by simpa [φ, hφ] using hmem e₂ b₂))
  have hle : Fintype.card (M × Bool) ≤ Fintype.card α := Fintype.card_le_of_injective φ hinj
  simpa [Nat.card_eq_fintype_card, mul_comm] using hle

private lemma support_ncard_le_two_mul_edgeSet_ncard [Finite V] (G : SimpleGraph V) :
    G.support.ncard ≤ 2 * G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v ∈ G.support.toFinset, 1 ≤ G.degree v := fun v hv ↦ by
    obtain ⟨w, hw⟩ := Set.mem_toFinset.mp hv
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
  calc G.support.ncard = #G.support.toFinset := by
        rw [← Set.ncard_coe_finset G.support.toFinset, Set.coe_toFinset]
    _ = ∑ _v ∈ G.support.toFinset, 1 := by simp
    _ ≤ ∑ v ∈ G.support.toFinset, G.degree v := Finset.sum_le_sum hdeg
    _ = 2 * #G.edgeFinset := G.sum_degrees_support_eq_twice_card_edges
    _ = 2 * G.edgeSet.ncard := by rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]

private noncomputable def robertsLo [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (a b : Fin m → V) (v : V) (i : Fin (max 1 m)) : ℝ :=
  if hi : i.val < m then
    let j : Fin m := ⟨i.val, hi⟩
    if v = a j then 0 else if v = b j then 2 else if G.Adj v (a j) then 0 else 1
  else 0

private noncomputable def robertsHi [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (a b : Fin m → V) (v : V) (i : Fin (max 1 m)) : ℝ :=
  if hi : i.val < m then
    let j : Fin m := ⟨i.val, hi⟩
    if v = a j then 0 else if v = b j then 2 else if G.Adj v (b j) then 2 else 1
  else 0

private lemma robertsLo_le_robertsHi [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (a b : Fin m → V) (v : V) (i : Fin (max 1 m)) :
    robertsLo G m a b v i ≤ robertsHi G m a b v i := by
  dsimp only [robertsLo, robertsHi]
  by_cases hi : i.val < m
  · simp only [hi, ↓reduceDIte]; split_ifs <;> norm_num
  · simp [hi]

private lemma robertsHi_le_two [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (a b : Fin m → V) (v : V) (i : Fin (max 1 m)) :
    robertsHi G m a b v i ≤ 2 := by
  dsimp only [robertsHi]; split_ifs <;> norm_num

private lemma robertsLo_le_robertsHi_of_adj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {a b : Fin m → V} (hab_na : ∀ j, ¬ G.Adj (a j) (b j))
    {u v : V} (hadj : G.Adj u v) (i : Fin (max 1 m)) :
    robertsLo G m a b u i ≤ robertsHi G m a b v i := by
  dsimp only [robertsLo, robertsHi]
  by_cases hi : i.val < m
  · have hnab := hab_na ⟨i.val, hi⟩
    simp only [hi, ↓reduceDIte]
    by_cases h1 : u = a ⟨i.val, hi⟩
    · have hvb : v ≠ b ⟨i.val, hi⟩ := fun h ↦ hnab (h1 ▸ h ▸ hadj)
      have hva : v ≠ a ⟨i.val, hi⟩ := fun h ↦ hadj.ne (h1.trans h.symm)
      simp only [h1, ↓reduceIte, hva, hvb]
      split_ifs <;> norm_num
    · by_cases h2 : u = b ⟨i.val, hi⟩
      · have hva : v ≠ a ⟨i.val, hi⟩ := fun h ↦ hnab (h2 ▸ h ▸ hadj.symm)
        have hvb : v ≠ b ⟨i.val, hi⟩ := fun h ↦ hadj.ne (h2.trans h.symm)
        have hadj_vb : G.Adj v (b ⟨i.val, hi⟩) := h2 ▸ hadj.symm
        simp only [h2, ↓reduceIte, hva, hvb, hadj_vb]
        split_ifs <;> norm_num
      · by_cases h3 : v = a ⟨i.val, hi⟩
        · have hadj_ua : G.Adj u (a ⟨i.val, hi⟩) := h3 ▸ hadj
          simp only [h1, h2, h3, ↓reduceIte, hadj_ua]
          norm_num
        · by_cases h4 : v = b ⟨i.val, hi⟩
          · simp only [h1, h2, h4, ↓reduceIte]
            by_cases hba : b ⟨i.val, hi⟩ = a ⟨i.val, hi⟩
            · exact absurd hba (by intro heq; apply h3; rw [h4, heq])
            · simp only [hba, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> norm_num
  · simp [hi]

/-- **Roberts' edge-count bound**: every finite simple graph with at least one edge satisfies
`boxicity G ≤ G.edgeSet.ncard`. -/
theorem boxicity_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) (he : 1 ≤ G.edgeSet.ncard) :
    boxicity G ≤ G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set V := G.support
  let H : SimpleGraph S := (G.induce S)ᶜ
  obtain ⟨M, hM, hM_max⟩ := exists_max_edgeMatching H
  have hM_card : #M ≤ G.edgeSet.ncard := by
    have h1 := two_mul_card_le_of_isEdgeMatching hM
    have h2 := support_ncard_le_two_mul_edgeSet_ncard G
    dsimp only [S] at h1
    rw [Nat.card_coe_set_eq] at h1
    omega
  have hM_clique : ∀ ⦃x y : S⦄, x ≠ y → (∀ e ∈ M, x ∉ (e : Set S)) →
      (∀ e ∈ M, y ∉ (e : Set S)) → G.Adj x.1 y.1 := by
    intro x y hxy hx hy
    by_contra hnadj
    have hnot : s(x, y) ∉ M := fun hs ↦ hx s(x, y) hs (Sym2.mem_mk_left x y)
    have hM' : IsEdgeMatching H (insert s(x, y) M) := by
      refine ⟨fun e he' ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · rcases Finset.mem_insert.mp he' with rfl | heM
        · exact H.mem_edgeSet.mpr ⟨hxy, hnadj⟩
        · exact hM.1 e heM
      · have hdisj_new : ∀ e ∈ M, Disjoint (s(x, y) : Set S) (e : Set S) := fun e heM ↦
          Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
            rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> [exact hx e heM hz2; exact hy e heM hz2]
        rcases Finset.mem_insert.mp he₁ with rfl | he₁M <;>
          rcases Finset.mem_insert.mp he₂ with rfl | he₂M
        · exact (hne rfl).elim
        · exact hdisj_new e₂ he₂M
        · exact (hdisj_new e₁ he₁M).symm
        · exact hM.2 e₁ he₁M e₂ he₂M hne
    have hle := hM_max (insert s(x, y) M) hM'
    rw [Finset.card_insert_of_notMem hnot] at hle
    omega
  let d : ℕ := max 1 #M
  have hd : 1 ≤ d := le_max_left 1 #M
  let em : Fin (#M) ≃ M := (Finset.equivFin M).symm
  let a : Fin (#M) → V := fun i ↦ (em i).1.out.1.1
  let b : Fin (#M) → V := fun i ↦ (em i).1.out.2.1
  have hab_H : ∀ i, H.Adj (em i).1.out.1 (em i).1.out.2 := fun i ↦ by
    rw [← H.mem_edgeSet, Sym2.mk_fst_out_snd_out (em i).1]; exact hM.1 (em i).1 (em i).2
  have hab_not_adj : ∀ i, ¬ G.Adj (a i) (b i) := fun i ↦ (hab_H i).2
  have hab_ne : ∀ i, a i ≠ b i := fun i heq ↦ (hab_H i).ne (Subtype.ext heq)
  let ei := Fintype.equivFin {v : V // v ∉ S}
  let R : V → ClosedBox d := fun v ↦
    { lower := fun i ↦ if hv : v ∈ S then robertsLo G #M a b v i
        else if i = ⟨0, hd⟩ then 3 + ((ei ⟨v, hv⟩).val : ℝ) else 0
      upper := fun i ↦ if hv : v ∈ S then robertsHi G #M a b v i
        else if i = ⟨0, hd⟩ then 3 + ((ei ⟨v, hv⟩).val : ℝ) else 0
      lower_le_upper := fun i ↦ by
        by_cases hv : v ∈ S
        · simpa [hv] using robertsLo_le_robertsHi G #M a b v i
        · simp only [hv, ↓reduceDIte]; split_ifs <;> exact le_rfl }
  have hR_repr : IsBoxRepr G d R := by
    refine ⟨hd, fun u v huv ↦ ?_⟩
    rw [ClosedBox.toSet_inter_nonempty_iff_le]
    constructor
    · intro hadj i
      have huS : u ∈ S := ⟨v, hadj⟩
      have hvS : v ∈ S := ⟨u, hadj.symm⟩
      simpa [R, huS, hvS] using
        ⟨robertsLo_le_robertsHi_of_adj hab_not_adj hadj i,
          robertsLo_le_robertsHi_of_adj hab_not_adj hadj.symm i⟩
    · intro h
      by_contra hnadj
      by_cases huS : u ∈ S
      · by_cases hvS : v ∈ S
        · have hneS : (⟨u, huS⟩ : S) ≠ ⟨v, hvS⟩ := fun heq ↦ huv (congrArg Subtype.val heq)
          have hex : (∃ e ∈ M, (⟨u, huS⟩ : S) ∈ (e : Set S)) ∨
              ∃ e ∈ M, (⟨v, hvS⟩ : S) ∈ (e : Set S) := by
            by_contra! hnone
            exact hnadj (hM_clique hneS hnone.1 hnone.2)
          have hdisj_at : ∀ j : Fin (#M),
              (u = a j ∨ u = b j ∨ v = a j ∨ v = b j) → False := fun j hmem ↦ by
            have hij := h ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right 1 #M)⟩
            simp only [R, huS, hvS, ↓reduceDIte, robertsLo, robertsHi] at hij
            simp only [j.isLt, ↓reduceDIte] at hij
            have hne_ab := hab_ne j
            rcases hmem with rfl | rfl | rfl | rfl
            · have hna : ¬ G.Adj v (a j) := fun h' ↦ hnadj h'.symm
              simp only [↓reduceIte, huv.symm, hna] at hij; split_ifs at hij <;> linarith
            · have hnb : ¬ G.Adj v (b j) := fun h' ↦ hnadj h'.symm
              simp only [hne_ab.symm, ↓reduceIte, huv.symm, hnb] at hij
              split_ifs at hij <;> linarith
            · simp only [huv, ↓reduceIte, hnadj] at hij; split_ifs at hij <;> linarith
            · simp only [huv, hne_ab.symm, ↓reduceIte, hnadj] at hij
              split_ifs at hij <;> linarith
          have hmem_ab : ∀ {x : S} {e : Sym2 S}, e ∈ M → x ∈ (e : Set S) →
              ∃ j : Fin (#M), x.1 = a j ∨ x.1 = b j := fun {x e} heM hx ↦ by
            let j : Fin (#M) := em.symm ⟨e, heM⟩
            have he_eq : (em j).1 = e :=
              congrArg Subtype.val (em.apply_symm_apply ⟨e, heM⟩)
            rw [← he_eq, ← Sym2.mk_fst_out_snd_out (em j).1] at hx
            rcases Sym2.mem_iff.mp hx with h | h
            · exact ⟨j, Or.inl (congrArg Subtype.val h)⟩
            · exact ⟨j, Or.inr (congrArg Subtype.val h)⟩
          rcases hex with ⟨e, heM, hue⟩ | ⟨e, heM, hve⟩
          · obtain ⟨j, hj | hj⟩ := hmem_ab heM hue
            · exact hdisj_at j (Or.inl hj)
            · exact hdisj_at j (Or.inr (Or.inl hj))
          · obtain ⟨j, hj | hj⟩ := hmem_ab heM hve
            · exact hdisj_at j (Or.inr (Or.inr (Or.inl hj)))
            · exact hdisj_at j (Or.inr (Or.inr (Or.inr hj)))
        · have h0 := h ⟨0, hd⟩
          simp only [R, huS, hvS, ↓reduceDIte, ↓reduceIte] at h0
          linarith [robertsHi_le_two G #M a b u ⟨0, hd⟩]
      · have h0 := h ⟨0, hd⟩
        by_cases hvS : v ∈ S
        · simp only [R, huS, hvS, ↓reduceDIte, ↓reduceIte] at h0
          linarith [robertsHi_le_two G #M a b v ⟨0, hd⟩]
        · simp only [R, huS, hvS, ↓reduceDIte, ↓reduceIte] at h0
          have heq_ei : (ei ⟨u, huS⟩).val = (ei ⟨v, hvS⟩).val := by
            have : ((ei ⟨u, huS⟩).val : ℝ) = ((ei ⟨v, hvS⟩).val : ℝ) := by linarith
            exact_mod_cast this
          exact huv (congrArg Subtype.val (ei.injective (Fin.ext heq_ei)))
  exact hR_repr.boxicity_le.trans (max_le he hM_card)

end RobertsEdgeBound

section StrongBoxicityLowerBound

variable {V : Type*} {G : SimpleGraph V}

/-! ### Strong boxicity lower bound for graphs with a vertex of degree at least two -/

private lemma exists_endpoint_not_mem_of_isStrongBoxRepr_one {R : V → ClosedBox 1}
    (hR : IsStrongBoxRepr G 1 R) (v : V) :
    ∃ t : ℝ, (t = (R v).lower 0 ∨ t = (R v).upper 0) ∧
      (R v).lower 0 ≤ t ∧ t ≤ (R v).upper 0 ∧
      ∀ u ≠ v, ¬ ((R u).lower 0 ≤ t ∧ t ≤ (R u).upper 0) := by
  obtain ⟨x, hx, a, ha, hdisj⟩ := hR.exists_boundary_squareBox v
  obtain ⟨hx_mem, i, hi⟩ := ClosedBox.mem_boundarySet_iff_exists_eq.mp hx
  rw [Fin.fin_one_eq_zero i] at hi
  refine ⟨x 0, hi, (ClosedBox.mem_toSet_iff.mp hx_mem 0).1,
    (ClosedBox.mem_toSet_iff.mp hx_mem 0).2, fun u huv hmem ↦ ?_⟩
  exact Set.disjoint_left.mp (hdisj huv) (ClosedBox.mem_squareBox_self ha.le)
    (ClosedBox.mem_toSet_iff.mpr fun j ↦ Fin.fin_one_eq_zero j ▸ hmem)

private lemma isBoxRepr_one_inter_le {R : V → ClosedBox 1} (hR : IsBoxRepr G 1 R) {u v : V}
    (hadj : G.Adj u v) : (R u).lower 0 ≤ (R v).upper 0 ∧ (R v).lower 0 ≤ (R u).upper 0 :=
  (ClosedBox.toSet_inter_nonempty_iff_le _ _).mp (hR.inter_nonempty_of_adj hadj) 0

/-- `pathGraph 3` admits no strong `1`-dimensional box representation. -/
theorem not_isStrongBoxRepr_one_pathGraph_three (R : Fin 3 → ClosedBox 1) :
    ¬ IsStrongBoxRepr (pathGraph 3) 1 R := by
  intro hR
  obtain ⟨t0, -, hl0, hu0, h0⟩ := exists_endpoint_not_mem_of_isStrongBoxRepr_one hR 0
  obtain ⟨t1, ht1, -, -, h1⟩ := exists_endpoint_not_mem_of_isStrongBoxRepr_one hR 1
  obtain ⟨t2, -, hl2, hu2, h2⟩ := exists_endpoint_not_mem_of_isStrongBoxRepr_one hR 2
  have h01 := isBoxRepr_one_inter_le hR.isBoxRepr (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1)
  have h12 := isBoxRepr_one_inter_le hR.isBoxRepr (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2)
  have hn02 : ¬ ((R 0).toSet ∩ (R 2).toSet).Nonempty :=
    mt (hR.isBoxRepr.adj_iff (by decide : (0 : Fin 3) ≠ 2)).mpr (by simp [pathGraph_adj])
  rw [ClosedBox.toSet_inter_nonempty_iff_le] at hn02
  push Not at hn02
  obtain ⟨i0, hi0⟩ := hn02
  rw [Fin.fin_one_eq_zero i0] at hi0
  have h02 : (R 0).upper 0 < (R 2).lower 0 ∨ (R 2).upper 0 < (R 0).lower 0 := by
    by_cases hle : (R 0).lower 0 ≤ (R 2).upper 0
    · exact Or.inl (hi0 hle)
    · exact Or.inr (lt_of_not_ge hle)
  have hnot_sub0 : ¬ ((R 1).lower 0 ≤ (R 0).lower 0 ∧ (R 0).upper 0 ≤ (R 1).upper 0) :=
    fun ⟨ha, hb⟩ ↦ h0 1 (by decide) ⟨ha.trans hl0, hu0.trans hb⟩
  have hnot_sub2 : ¬ ((R 1).lower 0 ≤ (R 2).lower 0 ∧ (R 2).upper 0 ≤ (R 1).upper 0) :=
    fun ⟨ha, hb⟩ ↦ h2 1 (by decide) ⟨ha.trans hl2, hu2.trans hb⟩
  have h1_not0 := h1 0 (by decide)
  have h1_not2 := h1 2 (by decide)
  rw [not_and_or, not_le, not_le] at hnot_sub0 hnot_sub2 h1_not0 h1_not2
  rcases ht1 with rfl | rfl
  · have hlt0 : (R 1).lower 0 < (R 0).lower 0 := h1_not0.resolve_right (not_lt.mpr h01.2)
    have hlt2 : (R 1).lower 0 < (R 2).lower 0 := h1_not2.resolve_right (not_lt.mpr h12.1)
    rcases h02 with hlt02 | hlt20
    · rcases hnot_sub0 with h | h <;> linarith
    · rcases hnot_sub2 with h | h <;> linarith
  · have hlt0 : (R 0).upper 0 < (R 1).upper 0 := h1_not0.resolve_left (not_lt.mpr h01.1)
    have hlt2 : (R 2).upper 0 < (R 1).upper 0 := h1_not2.resolve_left (not_lt.mpr h12.2)
    rcases h02 with hlt02 | hlt20
    · rcases hnot_sub2 with h | h <;> linarith
    · rcases hnot_sub0 with h | h <;> linarith

private lemma not_isStrongBoxRepr_one_triangle_ordered {R : Fin 3 → ClosedBox 1}
    (hR : IsStrongBoxRepr (completeGraph (Fin 3)) 1 R) {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hla : (R a).lower 0 ≤ (R b).lower 0)
    (hlb : (R b).lower 0 ≤ (R c).lower 0) : False := by
  obtain ⟨tb, htb, -, -, hb⟩ := exists_endpoint_not_mem_of_isStrongBoxRepr_one hR b
  obtain ⟨tc, -, hlc', huc', hc⟩ := exists_endpoint_not_mem_of_isStrongBoxRepr_one hR c
  have h_ab := isBoxRepr_one_inter_le hR.isBoxRepr (by simp [hab] : (completeGraph (Fin 3)).Adj a b)
  have h_bc := isBoxRepr_one_inter_le hR.isBoxRepr (by simp [hbc] : (completeGraph (Fin 3)).Adj b c)
  rcases htb with rfl | rfl
  · exact hb a hab ⟨hla, h_ab.2⟩
  · by_cases hle : (R b).upper 0 ≤ (R c).upper 0
    · exact hb c hbc.symm ⟨h_bc.2, hle⟩
    · exact hc b hbc ⟨hlb.trans hlc', huc'.trans (lt_of_not_ge hle).le⟩

/-- `completeGraph (Fin 3)` admits no strong `1`-dimensional box representation. -/
theorem not_isStrongBoxRepr_one_completeGraph_fin_three (R : Fin 3 → ClosedBox 1) :
    ¬ IsStrongBoxRepr (completeGraph (Fin 3)) 1 R := by
  intro hR
  rcases le_total ((R 0).lower 0) ((R 1).lower 0) with h01 | h10
  · rcases le_total ((R 1).lower 0) ((R 2).lower 0) with h12 | h21
    · exact not_isStrongBoxRepr_one_triangle_ordered hR (by decide) (by decide) h01 h12
    · rcases le_total ((R 0).lower 0) ((R 2).lower 0) with h02 | h20
      · exact not_isStrongBoxRepr_one_triangle_ordered hR (by decide) (by decide) h02 h21
      · exact not_isStrongBoxRepr_one_triangle_ordered hR (by decide) (by decide) h20 h01
  · rcases le_total ((R 0).lower 0) ((R 2).lower 0) with h02 | h20
    · exact not_isStrongBoxRepr_one_triangle_ordered hR (by decide) (by decide) h10 h02
    · rcases le_total ((R 1).lower 0) ((R 2).lower 0) with h12 | h21
      · exact not_isStrongBoxRepr_one_triangle_ordered hR (by decide) (by decide) h12 h20
      · exact not_isStrongBoxRepr_one_triangle_ordered hR (by decide) (by decide) h21 h10

/-- Any finite simple graph containing a vertex with two distinct neighbors `u ≠ w` has strong
boxicity at least `2`. -/
theorem two_le_strongBoxicity_of_exists_degree_ge_two [Finite V]
    (hex : ∃ v u w : V, G.Adj v u ∧ G.Adj v w ∧ u ≠ w) : 2 ≤ strongBoxicity G := by
  by_contra hlt
  have hle1 : strongBoxicity G ≤ 1 := by omega
  obtain ⟨R, hR⟩ := strongBoxicity_le_iff.mp hle1
  obtain ⟨v, u, w, hvu, hvw, huw⟩ := hex
  let f : Fin 3 → V := ![u, v, w]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    exacts [rfl, (hvu.ne.symm hij).elim, (huw hij).elim, (hvu.ne hij).elim, rfl,
      (hvw.ne hij).elim, (huw.symm hij).elim, (hvw.ne.symm hij).elim, rfl]
  by_cases hadj_uw : G.Adj u w
  · let emb : completeGraph (Fin 3) ↪g G :=
      { toFun := f, inj' := hinj, map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [f, hvu, hvu.symm, hvw, hvw.symm, hadj_uw, hadj_uw.symm] }
    exact not_isStrongBoxRepr_one_completeGraph_fin_three (R ∘ emb)
      (Embedding.isStrongBoxRepr emb hR)
  · let emb : pathGraph 3 ↪g G :=
      { toFun := f, inj' := hinj, map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [f, pathGraph_adj, hvu, hvu.symm, hvw, hvw.symm, hadj_uw, mt Adj.symm hadj_uw] }
    exact not_isStrongBoxRepr_one_pathGraph_three (R ∘ emb) (Embedding.isStrongBoxRepr emb hR)

/-- Every finite connected simple graph on at least `3` vertices has strong boxicity at
least `2`. -/
theorem Connected.two_le_strongBoxicity [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 3 ≤ Nat.card V) : 2 ≤ strongBoxicity G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfc : 3 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨v⟩ := hconn.nonempty
  have h1 : 1 < (Finset.univ.erase v).card := by
    have := Finset.card_erase_add_one (Finset.mem_univ v)
    rw [Finset.card_univ] at this; omega
  obtain ⟨a, ha, b, hb, _hab⟩ := Finset.one_lt_card.mp h1
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
  apply two_le_strongBoxicity_of_exists_degree_ge_two
  by_contra hnone
  push Not at hnone
  have hreach_sub : ∀ x : V, x = v ∨ ∃ u : V, G.Adj v u ∧ x = u := fun x ↦ by
    obtain ⟨w, hw⟩ := (hconn.preconnected v x).some.toPath
    cases w with
    | nil => exact Or.inl rfl
    | cons hvu p' =>
      cases p' with
      | nil => exact Or.inr ⟨_, hvu, rfl⟩
      | cons huy p'' =>
        have hy : _ = v := (hnone _ v _ hvu.symm huy).symm
        have hnd := hw.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        exact (hnd.1.2 (hy ▸ Walk.start_mem_support p'')).elim
  obtain ⟨u, hvu, _⟩ := (hreach_sub a).resolve_left ha
  have h_sub : ∀ x : V, x = v ∨ x = u := fun x ↦ by
    rcases hreach_sub x with rfl | ⟨_, hvw, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (hnone v _ u hvw hvu)
  have hcard_le : Fintype.card V ≤ 2 := by
    have hinj : Fintype.card V ≤ Fintype.card ({v, u} : Finset V) :=
      Fintype.card_le_of_injective (fun x ↦ ⟨x, by rcases h_sub x with rfl | rfl <;> simp⟩)
        fun _ _ h ↦ by simpa using h
    rw [Fintype.card_coe] at hinj
    exact hinj.trans Finset.card_le_two
  omega

/-- Every finite connected simple graph with at least `2` edges has strong boxicity at least `2`. -/
theorem Connected.two_le_strongBoxicity_of_two_le_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (he : 2 ≤ G.edgeSet.ncard) : 2 ≤ strongBoxicity G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : 3 ≤ Nat.card V := by
    by_contra hlt
    have hle2 : Fintype.card V ≤ 2 := by rw [← Nat.card_eq_fintype_card]; omega
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : V, G.degree v ≤ 1 := fun v ↦
      Nat.le_of_lt_succ ((G.degree_lt_card_verts v).trans_le hle2)
    have hbound : 2 * #G.edgeFinset ≤ Fintype.card V := by
      calc 2 * #G.edgeFinset = ∑ v : V, G.degree v := hsum.symm
        _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = Fintype.card V := by simp
    rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset] at hbound
    omega
  exact Connected.two_le_strongBoxicity hconn hcard

end StrongBoxicityLowerBound

section SingleStepEditBounds

variable {V : Type*}

/-! ### Single-step vertex-deletion, edge-deletion, and edge-contraction bounds -/

private lemma exists_bounds_closedBox {α : Type*} [Finite α] {d : ℕ} (J : α → ClosedBox d) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ ∀ a i, lo ≤ (J a).lower i ∧ (J a).upper i ≤ hi := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : Finset ℝ :=
    insert (0 : ℝ)
      (Finset.univ.image (fun p : α × Fin d ↦ (J p.1).lower p.2) ∪
        Finset.univ.image (fun p : α × Fin d ↦ (J p.1).upper p.2))
  have hS : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨S.min' hS, S.max' hS, S.min'_le _ (S.max'_mem hS), fun a i ↦ ?_⟩
  have hlo : (J a).lower i ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, i), Finset.mem_univ _, rfl⟩))
  have hhi : (J a).upper i ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, i), Finset.mem_univ _, rfl⟩))
  exact ⟨S.min'_le _ hlo, S.le_max' _ hhi⟩

private def constBox (d : ℕ) (lo hi : ℝ) (hle : lo ≤ hi) : ClosedBox d where
  lower := fun _ ↦ lo
  upper := fun _ ↦ hi
  lower_le_upper := fun _ ↦ hle

private lemma constBox_inter_nonempty {d : ℕ} {lo hi : ℝ} (hle : lo ≤ hi) (B : ClosedBox d)
    (hB : ∀ i, lo ≤ B.lower i ∧ B.upper i ≤ hi) :
    ((constBox d lo hi hle).toSet ∩ B.toSet).Nonempty := by
  rw [ClosedBox.toSet_inter_nonempty_iff_le]
  exact fun i ↦ ⟨(hB i).1.trans (B.lower_le_upper i), (B.lower_le_upper i).trans (hB i).2⟩

private def extendVertexBox [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    {d : ℕ} (J : ({v}ᶜ : Set V) → ClosedBox d) (lo hi : ℝ) (hle : lo ≤ hi) (w : V) :
    ClosedBox (d + 1) :=
  if hw : w = v then (constBox d lo (hi + 1) (by linarith)).snoc 4 6 (by norm_num)
  else if G.Adj v w then (J ⟨w, hw⟩).snoc 2 5 (by norm_num)
  else (J ⟨w, hw⟩).snoc 0 3 (by norm_num)

private lemma isBoxRepr_extendVertexBox [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {d : ℕ} {J : ({v}ᶜ : Set V) → ClosedBox d} {lo hi : ℝ} (hle : lo ≤ hi)
    (hbounds : ∀ a i, lo ≤ (J a).lower i ∧ (J a).upper i ≤ hi)
    (hJ : IsBoxRepr (G.induce {v}ᶜ) d J) :
    IsBoxRepr G (d + 1) (extendVertexBox G v J lo hi hle) := by
  refine ⟨by omega, fun u w huw ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    simp only [extendVertexBox, ↓reduceDIte, huw.symm]
    split_ifs with hadj <;> rw [ClosedBox.toSet_snoc_inter_nonempty_iff]
    · refine ⟨fun _ ↦ ⟨constBox_inter_nonempty (by linarith) (J ⟨w, huw.symm⟩) fun i ↦
        ⟨(hbounds _ i).1, (hbounds _ i).2.trans (by linarith)⟩, ⟨4, by norm_num, by norm_num⟩⟩,
        fun _ ↦ hadj⟩
    · refine ⟨fun h ↦ absurd h hadj, fun ⟨_, ⟨x, hx1, hx2⟩⟩ ↦ ?_⟩
      simp only [Set.mem_Icc] at hx1 hx2; linarith
  · by_cases hwv : w = v
    · subst hwv
      simp only [extendVertexBox, huv, ↓reduceDIte]
      split_ifs with hadj <;> rw [ClosedBox.toSet_snoc_inter_nonempty_iff]
      · refine ⟨fun _ ↦ ⟨?_, ⟨4, by norm_num, by norm_num⟩⟩, fun _ ↦ hadj.symm⟩
        rw [Set.inter_comm]
        exact constBox_inter_nonempty (by linarith) (J ⟨u, huv⟩) fun i ↦
          ⟨(hbounds _ i).1, (hbounds _ i).2.trans (by linarith)⟩
      · refine ⟨fun h ↦ absurd h.symm hadj, fun ⟨_, ⟨x, hx1, hx2⟩⟩ ↦ ?_⟩
        simp only [Set.mem_Icc] at hx1 hx2; linarith
    · have hadj_iff : G.Adj u w ↔ ((J ⟨u, huv⟩).toSet ∩ (J ⟨w, hwv⟩).toSet).Nonempty := by
        simpa using hJ.adj_iff (show (⟨u, huv⟩ : ({v}ᶜ : Set V)) ≠ ⟨w, hwv⟩ from
          fun h ↦ huw (congrArg Subtype.val h))
      simp only [extendVertexBox, huv, hwv, ↓reduceDIte]
      split_ifs <;> rw [ClosedBox.toSet_snoc_inter_nonempty_iff] <;>
        exact hadj_iff.trans ⟨fun h ↦ ⟨h, ⟨2, by norm_num, by norm_num⟩⟩, And.left⟩

private lemma isStrongBoxRepr_extendVertexBox [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {d : ℕ} {J : ({v}ᶜ : Set V) → ClosedBox d} {lo hi : ℝ}
    (hle : lo ≤ hi) (hbounds : ∀ a i, lo ≤ (J a).lower i ∧ (J a).upper i ≤ hi)
    (hJ : IsStrongBoxRepr (G.induce {v}ᶜ) d J) :
    IsStrongBoxRepr G (d + 1) (extendVertexBox G v J lo hi hle) := by
  refine ⟨isBoxRepr_extendVertexBox hle hbounds hJ.isBoxRepr, fun w ↦ ?_⟩
  by_cases hwv : w = v
  · subst hwv
    let x₀ := WithLp.toLp 2 (fun _ : Fin d ↦ hi + 1)
    have hx₀ : x₀ ∈ (constBox d lo (hi + 1) (by linarith)).toSet :=
      ClosedBox.mem_toSet_iff.mpr fun _ ↦ ⟨by simpa [constBox] using (by linarith : lo ≤ hi + 1),
        by simp [x₀, constBox]⟩
    refine ⟨WithLp.toLp 2 (Fin.snoc x₀.ofLp 6), ?_, 1, zero_lt_one, fun u huw ↦ ?_⟩
    · simp only [extendVertexBox, ↓reduceDIte]
      exact ClosedBox.mem_boundarySet_snoc_of_eq_right (by norm_num) hx₀
    · simp only [extendVertexBox, huw, ↓reduceDIte]
      split_ifs <;> refine ClosedBox.disjoint_squareBox_snoc_of_disjoint_Icc (by norm_num) x₀
        (Set.disjoint_left.mpr fun t h1 h2 ↦ by simp only [Set.mem_Icc] at h1 h2; linarith)
  · obtain ⟨x, hx, a, ha, hdisj⟩ := hJ.exists_boundary_squareBox ⟨w, hwv⟩
    let z : ℝ := if G.Adj v w then 2 else 0
    refine ⟨WithLp.toLp 2 (Fin.snoc x.ofLp z), ?_, min a 1, lt_min ha zero_lt_one,
      fun u huw ↦ ?_⟩
    · have hz2 : G.Adj v w → z ∈ Set.Icc (2 : ℝ) 5 := fun h ↦ by simp [z, h]; norm_num
      have hz0 : ¬ G.Adj v w → z ∈ Set.Icc (0 : ℝ) 3 := fun h ↦ by simp [z, h]
      simp only [extendVertexBox, hwv, ↓reduceDIte]
      split_ifs with h1
      · exact ClosedBox.mem_boundarySet_snoc_of_mem_boundarySet (by norm_num) hx (hz2 h1)
      · exact ClosedBox.mem_boundarySet_snoc_of_mem_boundarySet (by norm_num) hx (hz0 h1)
    · by_cases huv : u = v
      · subst huv
        simp only [extendVertexBox, ↓reduceDIte]
        refine ClosedBox.disjoint_squareBox_snoc_of_disjoint_Icc (by norm_num) x
          (Set.disjoint_left.mpr fun t h1 h2 ↦ ?_)
        simp only [Set.mem_Icc] at h1 h2; have hmin := min_le_right a 1
        dsimp only [z] at h1; split_ifs at h1 <;> linarith
      · have hne_sub : (⟨u, huv⟩ : ({v}ᶜ : Set V)) ≠ ⟨w, hwv⟩ :=
          fun h ↦ huw (congrArg Subtype.val h)
        have hdisj_sub : Disjoint (ClosedBox.squareBox x (min a 1)) (J ⟨u, huv⟩).toSet :=
          (hdisj hne_sub).mono_left (ClosedBox.squareBox_mono (min_le_left a 1))
        simp only [extendVertexBox, huv, ↓reduceDIte]
        split_ifs <;> exact ClosedBox.disjoint_squareBox_snoc_of_disjoint (by norm_num) z hdisj_sub

/-- Deleting a vertex cannot increase strong boxicity:
`strongBoxicity (G.induce {v}ᶜ) ≤ strongBoxicity G`. -/
theorem strongBoxicity_induce_compl_le [Finite V] (G : SimpleGraph V) (v : V) :
    strongBoxicity (G.induce {v}ᶜ) ≤ strongBoxicity G :=
  Embedding.strongBoxicity_le (_root_.SimpleGraph.Embedding.induce {v}ᶜ)

/-- Deleting a vertex decreases strong boxicity by at most `1`:
`strongBoxicity G ≤ strongBoxicity (G.induce {v}ᶜ) + 1`. -/
theorem strongBoxicity_le_induce_compl_add_one [Finite V] (G : SimpleGraph V) (v : V) :
    strongBoxicity G ≤ strongBoxicity (G.induce {v}ᶜ) + 1 := by
  classical
  obtain ⟨J, hJ⟩ := exists_isStrongBoxRepr_strongBoxicity (G.induce {v}ᶜ)
  obtain ⟨lo, hi, hle, hbounds⟩ := exists_bounds_closedBox J
  exact (isStrongBoxRepr_extendVertexBox hle hbounds hJ).strongBoxicity_le

/-- Deleting a vertex cannot increase boxicity: `boxicity (G.induce {v}ᶜ) ≤ boxicity G`. -/
theorem boxicity_induce_compl_le [Finite V] (G : SimpleGraph V) (v : V) :
    boxicity (G.induce {v}ᶜ) ≤ boxicity G :=
  Embedding.boxicity_le (_root_.SimpleGraph.Embedding.induce {v}ᶜ)

/-- Deleting a vertex decreases boxicity by at most `1`:
`boxicity G ≤ boxicity (G.induce {v}ᶜ) + 1`. -/
theorem boxicity_le_induce_compl_add_one [Finite V] (G : SimpleGraph V) (v : V) :
    boxicity G ≤ boxicity (G.induce {v}ᶜ) + 1 := by
  classical
  obtain ⟨J, hJ⟩ := exists_isBoxRepr_boxicity (G.induce {v}ᶜ)
  obtain ⟨lo, hi, hle, hbounds⟩ := exists_bounds_closedBox J
  exact (isBoxRepr_extendVertexBox hle hbounds hJ).boxicity_le

private def deleteEdgeBox [DecidableEq V] (u v : V) {d : ℕ} (R : V → ClosedBox d) (w : V) :
    ClosedBox (d + 1) :=
  if w = u then (R w).snoc 1 2 (by norm_num)
  else if w = v then (R w).snoc 3 5 (by norm_num)
  else (R w).snoc 0 4 (by norm_num)

private lemma isBoxRepr_deleteEdgeBox [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {d : ℕ} {R : V → ClosedBox d} (hR : IsBoxRepr G d R) :
    IsBoxRepr (G.deleteEdges {s(u, v)}) (d + 1) (deleteEdgeBox u v R) := by
  refine ⟨by omega, fun a b hab ↦ ?_⟩
  rw [deleteEdges_adj]
  have hR_adj := hR.adj_iff hab
  dsimp only [deleteEdgeBox]
  by_cases ha_u : a = u
  · by_cases hb_v : b = v
    · subst ha_u hb_v
      simp only [↓reduceIte, hadj.ne.symm, ClosedBox.toSet_snoc_inter_nonempty_iff]
      refine ⟨fun ⟨_, hne⟩ ↦ absurd rfl hne, fun ⟨_, hI⟩ ↦ ?_⟩
      rw [Set.Icc_inter_Icc, Set.nonempty_Icc] at hI; norm_num at hI
    · have hb_u : b ≠ u := fun h ↦ hab (ha_u.trans h.symm)
      have hne_s : s(a, b) ≠ s(u, v) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hb_v h2; exact hb_u h2]
      subst ha_u
      simp only [↓reduceIte, hb_u, hb_v, ClosedBox.toSet_snoc_inter_nonempty_iff]
      refine ⟨fun ⟨h1, _⟩ ↦ ⟨hR_adj.mp h1, ⟨1, by norm_num, by norm_num⟩⟩,
        fun ⟨h1, _⟩ ↦ ⟨hR_adj.mpr h1, hne_s⟩⟩
  · by_cases ha_v : a = v
    · by_cases hb_u : b = u
      · subst ha_v hb_u
        simp only [hadj.ne.symm, ↓reduceIte, ClosedBox.toSet_snoc_inter_nonempty_iff]
        refine ⟨fun ⟨_, hne⟩ ↦ absurd Sym2.eq_swap hne, fun ⟨_, hI⟩ ↦ ?_⟩
        rw [Set.Icc_inter_Icc, Set.nonempty_Icc] at hI; norm_num at hI
      · have hb_v : b ≠ v := fun h ↦ hab (ha_v.trans h.symm)
        have hne_s : s(a, b) ≠ s(u, v) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨_, h2⟩ <;> [exact ha_u h2; exact hb_u h2]
        subst ha_v
        simp only [hadj.ne.symm, ↓reduceIte, hb_u, hb_v, ClosedBox.toSet_snoc_inter_nonempty_iff]
        refine ⟨fun ⟨h1, _⟩ ↦ ⟨hR_adj.mp h1, ⟨3, by norm_num, by norm_num⟩⟩,
          fun ⟨h1, _⟩ ↦ ⟨hR_adj.mpr h1, hne_s⟩⟩
    · have hne_s : s(a, b) ≠ s(u, v) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨h2, _⟩ <;> [exact ha_u h2; exact ha_v h2]
      by_cases hb_u : b = u
      · by_cases hb_v : b = v
        · exact absurd (hb_u.symm.trans hb_v) hadj.ne
        · subst hb_u
          simp only [ha_u, ha_v, ↓reduceIte, ClosedBox.toSet_snoc_inter_nonempty_iff]
          refine ⟨fun ⟨h1, _⟩ ↦ ⟨hR_adj.mp h1, ⟨1, by norm_num, by norm_num⟩⟩,
            fun ⟨h1, _⟩ ↦ ⟨hR_adj.mpr h1, hne_s⟩⟩
      · by_cases hb_v : b = v
        · subst hb_v
          simp only [ha_u, ha_v, ↓reduceIte, hadj.ne.symm, ClosedBox.toSet_snoc_inter_nonempty_iff]
          refine ⟨fun ⟨h1, _⟩ ↦ ⟨hR_adj.mp h1, ⟨3, by norm_num, by norm_num⟩⟩,
            fun ⟨h1, _⟩ ↦ ⟨hR_adj.mpr h1, hne_s⟩⟩
        · simp only [ha_u, ha_v, hb_u, hb_v, ↓reduceIte, ClosedBox.toSet_snoc_inter_nonempty_iff]
          refine ⟨fun ⟨h1, _⟩ ↦ ⟨hR_adj.mp h1, ⟨0, by norm_num, by norm_num⟩⟩,
            fun ⟨h1, _⟩ ↦ ⟨hR_adj.mpr h1, hne_s⟩⟩

private lemma isStrongBoxRepr_deleteEdgeBox [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {d : ℕ} {R : V → ClosedBox d} (hR : IsStrongBoxRepr G d R) :
    IsStrongBoxRepr (G.deleteEdges {s(u, v)}) (d + 1) (deleteEdgeBox u v R) := by
  refine ⟨isBoxRepr_deleteEdgeBox hadj hR.isBoxRepr, fun w ↦ ?_⟩
  obtain ⟨x, hx, a, ha, hdisj⟩ := hR.exists_boundary_squareBox w
  let z : ℝ := if w = u then 1 else if w = v then 3 else 0
  refine ⟨WithLp.toLp 2 (Fin.snoc x.ofLp z), ?_, a, ha, fun w' hw' ↦ ?_⟩
  · dsimp only [deleteEdgeBox]
    by_cases h1 : w = u
    · subst h1
      simp only [↓reduceIte]
      exact ClosedBox.mem_boundarySet_snoc_of_mem_boundarySet (by norm_num) hx
        (by simp [z])
    · by_cases h2 : w = v
      · subst h2
        simp only [h1, ↓reduceIte]
        exact ClosedBox.mem_boundarySet_snoc_of_mem_boundarySet (by norm_num) hx
          (by simp [z, h1]; norm_num)
      · simp only [h1, h2, ↓reduceIte]
        exact ClosedBox.mem_boundarySet_snoc_of_mem_boundarySet (by norm_num) hx
          (by simp [z, h1, h2])
  · dsimp only [deleteEdgeBox]
    split_ifs <;> exact ClosedBox.disjoint_squareBox_snoc_of_disjoint (by norm_num) z (hdisj hw')

private def induceComplDeleteEdgesEmb (G : SimpleGraph V) (u v : V) :
    G.induce {v}ᶜ ↪g G.deleteEdges {s(u, v)} where
  toFun x := x.1
  inj' _ _ h := Subtype.ext h
  map_rel_iff' := fun {a b} ↦ by
    rw [deleteEdges_adj, induce_adj]
    refine ⟨fun ⟨hab, _⟩ ↦ hab, fun hab ↦ ⟨hab, fun hs ↦ ?_⟩⟩
    rcases Sym2.eq_iff.mp hs with ⟨_, hbv⟩ | ⟨hav, _⟩
    · exact b.2 hbv
    · exact a.2 hav

/-- Deleting an edge increases strong boxicity by at most `1`:
`strongBoxicity (G.deleteEdges {e}) ≤ strongBoxicity G + 1`. -/
theorem strongBoxicity_deleteEdges_singleton_le_add_one [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    strongBoxicity (G.deleteEdges {e}) ≤ strongBoxicity G + 1 := by
  classical
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨R, hR⟩ := exists_isStrongBoxRepr_strongBoxicity G
    exact (isStrongBoxRepr_deleteEdgeBox (G.mem_edgeSet.mp he) hR).strongBoxicity_le

/-- Deleting an edge decreases strong boxicity by at most `1`:
`strongBoxicity G ≤ strongBoxicity (G.deleteEdges {e}) + 1`. -/
theorem strongBoxicity_le_deleteEdges_singleton_add_one [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) :
    strongBoxicity G ≤ strongBoxicity (G.deleteEdges {e}) + 1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact (strongBoxicity_le_induce_compl_add_one G v).trans
      (Nat.add_le_add_right (Embedding.strongBoxicity_le (induceComplDeleteEdgesEmb G u v)) 1)

/-- Deleting an edge increases boxicity by at most `1`:
`boxicity (G.deleteEdges {e}) ≤ boxicity G + 1`. -/
theorem boxicity_deleteEdges_singleton_le_add_one [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    boxicity (G.deleteEdges {e}) ≤ boxicity G + 1 := by
  classical
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨R, hR⟩ := exists_isBoxRepr_boxicity G
    exact (isBoxRepr_deleteEdgeBox (G.mem_edgeSet.mp he) hR).boxicity_le

/-- Deleting an edge decreases boxicity by at most `1`:
`boxicity G ≤ boxicity (G.deleteEdges {e}) + 1`. -/
theorem boxicity_le_deleteEdges_singleton_add_one [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) :
    boxicity G ≤ boxicity (G.deleteEdges {e}) + 1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact (boxicity_le_induce_compl_add_one G v).trans
      (Nat.add_le_add_right (Embedding.boxicity_le (induceComplDeleteEdgesEmb G u v)) 1)

private def snoc2 {q : ℕ} (B : ClosedBox q) (l₀ u₀ l₁ u₁ : ℝ) (h₀ : l₀ ≤ u₀) (h₁ : l₁ ≤ u₁) :
    ClosedBox (q + 2) :=
  (B.snoc l₀ u₀ h₀).snoc l₁ u₁ h₁

private lemma toSet_snoc2_inter_nonempty_iff {q : ℕ} {A B : ClosedBox q}
    {l₁ u₁ m₁ v₁ l₂ u₂ m₂ v₂ : ℝ} (h₁ : l₁ ≤ u₁) (hm₁ : m₁ ≤ v₁) (h₂ : l₂ ≤ u₂) (hm₂ : m₂ ≤ v₂) :
    ((snoc2 A l₁ u₁ m₁ v₁ h₁ hm₁).toSet ∩ (snoc2 B l₂ u₂ m₂ v₂ h₂ hm₂).toSet).Nonempty ↔
      (A.toSet ∩ B.toSet).Nonempty ∧ max l₁ l₂ ≤ min u₁ u₂ ∧ max m₁ m₂ ≤ min v₁ v₂ := by
  dsimp only [snoc2]
  rw [ClosedBox.toSet_snoc_inter_nonempty_iff, ClosedBox.toSet_snoc_inter_nonempty_iff,
    Set.Icc_inter_Icc, Set.nonempty_Icc, Set.Icc_inter_Icc, Set.nonempty_Icc]
  tauto

private def contractEdgeBox [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u n : V)
    {q : ℕ} (S : Quotient (edgeSetoid s(u, n)) → ClosedBox q) (i : V) : ClosedBox (q + 2) :=
  let s := S (contractProj s(u, n) i)
  if i = u then snoc2 s 0 6 3 7 (by norm_num) (by norm_num)
  else if i = n then snoc2 s 4 10 6 10 (by norm_num) (by norm_num)
  else if G.Adj u i ∧ ¬ G.Adj n i then snoc2 s 0 10 0 5 (by norm_num) (by norm_num)
  else if ¬ G.Adj u i ∧ G.Adj n i then snoc2 s 8 10 0 10 (by norm_num) (by norm_num)
  else snoc2 s 0 10 0 10 (by norm_num) (by norm_num)

private lemma contractProj_ne_of_notMem {u n x y : V} (hxu : x ≠ u) (hxn : x ≠ n) (hxy : x ≠ y) :
    contractProj s(u, n) x ≠ contractProj s(u, n) y := by
  intro heq
  rcases contractProj_eq_iff.mp heq with h | h
  · exact hxy h
  · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hxu rfl; exact hxn rfl]

private lemma contractEdge_adj_proj_notMem {G : SimpleGraph V} {u n x y : V}
    (hxu : x ≠ u) (hxn : x ≠ n) (hyu : y ≠ u) (hyn : y ≠ n) (hxy : x ≠ y) :
    (G.contractEdge s(u, n)).Adj (contractProj s(u, n) x) (contractProj s(u, n) y) ↔
      G.Adj x y := by
  rw [contractEdge_adj_iff]
  refine ⟨fun ⟨_, x', y', hx'y', hx', hy'⟩ ↦ ?_,
    fun h ↦ ⟨contractProj_ne_of_notMem hxu hxn hxy, x, y, h, rfl, rfl⟩⟩
  have hx_eq : x' = x := by
    rcases contractProj_eq_iff.mp hx' with rfl | h
    · rfl
    · exfalso
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hxn h2
      · exact hxu h2
  have hy_eq : y' = y := by
    rcases contractProj_eq_iff.mp hy' with rfl | h
    · rfl
    · exfalso
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hyn h2
      · exact hyu h2
  rwa [← hx_eq, ← hy_eq]

private lemma contractEdge_adj_proj_left {G : SimpleGraph V} {u n j : V}
    (hju : j ≠ u) (hjn : j ≠ n) :
    (G.contractEdge s(u, n)).Adj (contractProj s(u, n) u) (contractProj s(u, n) j) ↔
      G.Adj u j ∨ G.Adj n j := by
  rw [contractEdge_adj_iff]
  refine ⟨fun ⟨_, x, y, hxy, hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hy_eq : y = j := by
      rcases contractProj_eq_iff.mp hy with rfl | hp
      · rfl
      · exfalso
        rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hjn h2
        · exact hju h2
    subst hy_eq
    rcases contractProj_eq_iff.mp hx with rfl | hp
    · exact Or.inl hxy
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl hxy; exact Or.inr hxy]
  · refine ⟨(contractProj_ne_of_notMem hju hjn hju).symm, ?_⟩
    rcases h with huj | hnj
    · exact ⟨u, j, huj, rfl, rfl⟩
    · exact ⟨n, j, hnj, contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap), rfl⟩

private lemma isBoxRepr_contractEdgeBox [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u n : V} (hadj : G.Adj u n) {q : ℕ} {S : Quotient (edgeSetoid s(u, n)) → ClosedBox q}
    (hS : IsBoxRepr (G.contractEdge s(u, n)) q S) :
    IsBoxRepr G (q + 2) (contractEdgeBox G u n S) := by
  have hπ_un : contractProj s(u, n) u = contractProj s(u, n) n :=
    contractProj_eq_iff.mpr (Or.inr rfl)
  refine ⟨by omega, fun i j hij ↦ ?_⟩
  have check_u : ∀ y : V, y ≠ u → y ≠ n →
      (G.Adj u y ↔ ((contractEdgeBox G u n S u).toSet ∩
        (contractEdgeBox G u n S y).toSet).Nonempty) := by
    intro y hyu hyn
    have hπ_ne : contractProj s(u, n) u ≠ contractProj s(u, n) y :=
      (contractProj_ne_of_notMem hyu hyn hyu).symm
    have hS_xy : (G.Adj u y ∨ G.Adj n y) ↔
        ((S (contractProj s(u, n) u)).toSet ∩ (S (contractProj s(u, n) y)).toSet).Nonempty := by
      rw [← contractEdge_adj_proj_left hyu hyn]; exact hS.adj_iff hπ_ne
    dsimp only [contractEdgeBox]
    simp only [↓reduceIte, hyu, hyn]
    split_ifs with h1 h2
    · rw [toSet_snoc2_inter_nonempty_iff]; norm_num
      exact ⟨fun _ ↦ hS_xy.mp (Or.inl h1.1), fun _ ↦ h1.1⟩
    · rw [toSet_snoc2_inter_nonempty_iff]; norm_num; exact fun h ↦ h2.1 h
    · rw [toSet_snoc2_inter_nonempty_iff]; norm_num
      exact (show G.Adj u y ↔ G.Adj u y ∨ G.Adj n y by tauto).trans hS_xy
  have check_n : ∀ y : V, y ≠ u → y ≠ n →
      (G.Adj n y ↔ ((contractEdgeBox G u n S n).toSet ∩
        (contractEdgeBox G u n S y).toSet).Nonempty) := by
    intro y hyu hyn
    have hπ_ne : contractProj s(u, n) u ≠ contractProj s(u, n) y :=
      (contractProj_ne_of_notMem hyu hyn hyu).symm
    have hS_xy : (G.Adj u y ∨ G.Adj n y) ↔
        ((S (contractProj s(u, n) u)).toSet ∩ (S (contractProj s(u, n) y)).toSet).Nonempty := by
      rw [← contractEdge_adj_proj_left hyu hyn]; exact hS.adj_iff hπ_ne
    dsimp only [contractEdgeBox]
    simp only [hadj.ne.symm, ↓reduceIte, hyu, hyn]
    rw [show contractProj s(u, n) n = contractProj s(u, n) u from hπ_un.symm]
    split_ifs with h1 h2
    · rw [toSet_snoc2_inter_nonempty_iff]; norm_num; exact fun h ↦ h1.2 h
    · rw [toSet_snoc2_inter_nonempty_iff]; norm_num
      exact ⟨fun _ ↦ hS_xy.mp (Or.inr h2.2), fun _ ↦ h2.2⟩
    · rw [toSet_snoc2_inter_nonempty_iff]; norm_num
      exact (show G.Adj n y ↔ G.Adj u y ∨ G.Adj n y by tauto).trans hS_xy
  by_cases hiu : i = u <;> by_cases hju : j = u <;>
    by_cases hin : i = n <;> by_cases hjn : j = n
  all_goals try (exfalso; exact hij (hiu.trans hju.symm))
  all_goals try (exfalso; exact hij (hin.trans hjn.symm))
  all_goals try (exfalso; exact hadj.ne (hiu.symm.trans hin))
  all_goals try (exfalso; exact hadj.ne (hju.symm.trans hjn))
  · subst hiu hjn
    simp only [contractEdgeBox, ↓reduceIte, hadj.ne.symm, hadj, toSet_snoc2_inter_nonempty_iff]
    refine ⟨fun _ ↦ ⟨?_, by norm_num⟩, fun _ ↦ trivial⟩
    rw [show contractProj s(i, j) i = contractProj s(i, j) j from hπ_un, Set.inter_self]
    exact (S (contractProj s(i, j) j)).toSet_nonempty
  · subst hiu; exact check_u j hju hjn
  · rw [adj_comm, Set.inter_comm]
    subst hju hin
    simp only [contractEdgeBox, ↓reduceIte, hadj.ne.symm, hadj, toSet_snoc2_inter_nonempty_iff]
    refine ⟨fun _ ↦ ⟨?_, by norm_num⟩, fun _ ↦ trivial⟩
    rw [show contractProj s(j, i) j = contractProj s(j, i) i from hπ_un, Set.inter_self]
    exact (S (contractProj s(j, i) i)).toSet_nonempty
  · rw [adj_comm, Set.inter_comm]; subst hju; exact check_u i hiu hin
  · subst hin; exact check_n j hju hjn
  · rw [adj_comm, Set.inter_comm]; subst hjn; exact check_n i hiu hin
  · have hS_ij : G.Adj i j ↔
        ((S (contractProj s(u, n) i)).toSet ∩ (S (contractProj s(u, n) j)).toSet).Nonempty := by
      rw [← contractEdge_adj_proj_notMem hiu hin hju hjn hij]
      exact hS.adj_iff (contractProj_ne_of_notMem hiu hin hij)
    dsimp only [contractEdgeBox]; simp only [hiu, hin, hju, hjn, ↓reduceIte]
    split_ifs <;> rw [toSet_snoc2_inter_nonempty_iff] <;> norm_num <;> exact hS_ij

private lemma isStrongBoxRepr_contractEdgeBox [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u n : V} (hadj : G.Adj u n) {q : ℕ}
    {S : Quotient (edgeSetoid s(u, n)) → ClosedBox q}
    (hS : IsStrongBoxRepr (G.contractEdge s(u, n)) q S) :
    IsStrongBoxRepr G (q + 2) (contractEdgeBox G u n S) := by
  refine ⟨isBoxRepr_contractEdgeBox hadj hS.isBoxRepr, fun v ↦ ?_⟩
  let π := contractProj s(u, n)
  obtain ⟨x, hx, a, ha, hdisj⟩ := hS.exists_boundary_squareBox (π v)
  have hπ_un : π u = π n := contractProj_eq_iff.mpr (Or.inr rfl)
  have h_snoc2_disj : ∀ (y₁ : EuclideanSpace ℝ (Fin (q + 1))) (z : ℝ) (B : ClosedBox q)
      {l₀ u₀ l₁ u₁ : ℝ} (h₀ : l₀ ≤ u₀) (h₁ : l₁ ≤ u₁) {b : ℝ},
      Disjoint (ClosedBox.squareBox y₁ b) (B.snoc l₀ u₀ h₀).toSet →
      Disjoint (ClosedBox.squareBox (WithLp.toLp 2 (Fin.snoc y₁.ofLp z)) b)
        (snoc2 B l₀ u₀ l₁ u₁ h₀ h₁).toSet := by
    intro y₁ z B l₀ u₀ l₁ u₁ h₀ h₁ b hd
    dsimp only [snoc2]
    exact ClosedBox.disjoint_squareBox_snoc_of_disjoint h₁ z hd
  by_cases hvu : v = u
  · subst hvu
    let y₁ : EuclideanSpace ℝ (Fin (q + 1)) := WithLp.toLp 2 (Fin.snoc x.ofLp 0)
    let y₂ : EuclideanSpace ℝ (Fin (q + 2)) := WithLp.toLp 2 (Fin.snoc y₁.ofLp 3)
    have hy₁ : y₁ ∈ ((S (π v)).snoc 0 6 (by norm_num)).boundarySet :=
      ClosedBox.mem_boundarySet_snoc_of_eq_left (by norm_num)
        (ClosedBox.mem_boundarySet_iff.mp hx).1
    have hy₂ : y₂ ∈ (contractEdgeBox G v n S v).boundarySet := by
      dsimp only [contractEdgeBox, snoc2]; simp only [↓reduceIte]
      exact ClosedBox.mem_boundarySet_snoc_of_eq_left (by norm_num)
        (ClosedBox.mem_boundarySet_iff.mp hy₁).1
    refine ⟨y₂, hy₂, min a 1, lt_min ha zero_lt_one, fun w hwv ↦ ?_⟩
    by_cases hwn : w = n
    · subst hwn
      dsimp only [contractEdgeBox, snoc2]; simp only [hadj.ne.symm, ↓reduceIte]
      refine ClosedBox.disjoint_squareBox_snoc_of_disjoint_Icc (by norm_num) y₁
        (Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_)
      simp only [Set.mem_Icc] at ht1 ht2; have hmin := min_le_right a 1; linarith
    · have hdisj_q : Disjoint (ClosedBox.squareBox x (min a 1)) (S (π w)).toSet :=
        (hdisj (contractProj_ne_of_notMem hwv hwn hwv)).mono_left
          (ClosedBox.squareBox_mono (min_le_left a 1))
      dsimp only [contractEdgeBox]; simp only [hwv, hwn, ↓reduceIte]
      split_ifs <;> exact h_snoc2_disj y₁ 3 (S (π w)) _ _
        (ClosedBox.disjoint_squareBox_snoc_of_disjoint (by norm_num) 0 hdisj_q)
  · by_cases hvn : v = n
    · subst hvn
      let y₁ : EuclideanSpace ℝ (Fin (q + 1)) := WithLp.toLp 2 (Fin.snoc x.ofLp 10)
      let y₂ : EuclideanSpace ℝ (Fin (q + 2)) := WithLp.toLp 2 (Fin.snoc y₁.ofLp 6)
      have hy₁ : y₁ ∈ ((S (π v)).snoc 4 10 (by norm_num)).boundarySet :=
        ClosedBox.mem_boundarySet_snoc_of_eq_right (by norm_num)
          (ClosedBox.mem_boundarySet_iff.mp hx).1
      have hy₂ : y₂ ∈ (contractEdgeBox G u v S v).boundarySet := by
        dsimp only [contractEdgeBox, snoc2]; simp only [hadj.ne.symm, ↓reduceIte]
        exact ClosedBox.mem_boundarySet_snoc_of_eq_left (by norm_num)
          (ClosedBox.mem_boundarySet_iff.mp hy₁).1
      refine ⟨y₂, hy₂, min a 1, lt_min ha zero_lt_one, fun w hwv ↦ ?_⟩
      by_cases hwu : w = u
      · subst hwu
        dsimp only [contractEdgeBox]; simp only [↓reduceIte]
        refine h_snoc2_disj y₁ 6 (S (π w)) _ _
          (ClosedBox.disjoint_squareBox_snoc_of_disjoint_Icc (by norm_num) x
            (Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_))
        simp only [Set.mem_Icc] at ht1 ht2; have hmin := min_le_right a 1; linarith
      · have hne_proj : π w ≠ π v := by
          rw [← hπ_un]; exact contractProj_ne_of_notMem hwu hwv hwu
        have hdisj_q : Disjoint (ClosedBox.squareBox x (min a 1)) (S (π w)).toSet :=
          (hdisj hne_proj).mono_left (ClosedBox.squareBox_mono (min_le_left a 1))
        dsimp only [contractEdgeBox]; simp only [hwu, hwv, ↓reduceIte]
        split_ifs <;> exact h_snoc2_disj y₁ 6 (S (π w)) _ _
          (ClosedBox.disjoint_squareBox_snoc_of_disjoint (by norm_num) 10 hdisj_q)
    · let y₁ : EuclideanSpace ℝ (Fin (q + 1)) := WithLp.toLp 2 (Fin.snoc x.ofLp 8)
      let y₂ : EuclideanSpace ℝ (Fin (q + 2)) := WithLp.toLp 2 (Fin.snoc y₁.ofLp 0)
      have hy₂ : y₂ ∈ (contractEdgeBox G u n S v).boundarySet := by
        dsimp only [contractEdgeBox]; simp only [hvu, hvn, ↓reduceIte]
        split_ifs <;> exact ClosedBox.mem_boundarySet_snoc_of_mem_boundarySet (by norm_num)
          (ClosedBox.mem_boundarySet_snoc_of_mem_boundarySet _ hx (by norm_num)) (by norm_num)
      refine ⟨y₂, hy₂, a, ha, fun w hwv ↦ ?_⟩
      have hne_proj : π w ≠ π v := (contractProj_ne_of_notMem hvu hvn hwv.symm).symm
      dsimp only [contractEdgeBox]
      split_ifs <;> exact h_snoc2_disj y₁ 0 (S (π w)) _ _
        (ClosedBox.disjoint_squareBox_snoc_of_disjoint (by norm_num) 8 (hdisj hne_proj))

/-- Contracting an edge `e ∈ G.edgeSet` decreases strong boxicity by at most `2`:
`strongBoxicity G ≤ strongBoxicity (G.contractEdge e) + 2`. -/
theorem strongBoxicity_le_contractEdge_add_two [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    strongBoxicity G ≤ strongBoxicity (G.contractEdge e) + 2 := by
  classical
  induction e using Sym2.inductionOn with
  | _ u n =>
    have : Finite (Quotient (edgeSetoid s(u, n))) := Quotient.finite _
    obtain ⟨S, hS⟩ := exists_isStrongBoxRepr_strongBoxicity (G.contractEdge s(u, n))
    exact (isStrongBoxRepr_contractEdgeBox (G.mem_edgeSet.mp he) hS).strongBoxicity_le

/-- Contracting an edge `e ∈ G.edgeSet` decreases boxicity by at most `2`:
`boxicity G ≤ boxicity (G.contractEdge e) + 2`. -/
theorem boxicity_le_contractEdge_add_two [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    boxicity G ≤ boxicity (G.contractEdge e) + 2 := by
  classical
  induction e using Sym2.inductionOn with
  | _ u n =>
    have : Finite (Quotient (edgeSetoid s(u, n))) := Quotient.finite _
    obtain ⟨S, hS⟩ := exists_isBoxRepr_boxicity (G.contractEdge s(u, n))
    exact (isBoxRepr_contractEdgeBox (G.mem_edgeSet.mp he) hS).boxicity_le

end SingleStepEditBounds

section Witnesses

/-! ### Concrete `[Nontrivial]` separation witnesses -/

private def box1 (l u : ℝ) (hle : l ≤ u) : ClosedBox 1 where
  lower := fun _ ↦ l
  upper := fun _ ↦ u
  lower_le_upper := fun _ ↦ hle

private def box2 (l₀ u₀ l₁ u₁ : ℝ) (h₀ : l₀ ≤ u₀) (h₁ : l₁ ≤ u₁) : ClosedBox 2 where
  lower := ![l₀, l₁]
  upper := ![u₀, u₁]
  lower_le_upper i := by fin_cases i <;> assumption

private lemma box2_lower_0 {l₀ u₀ l₁ u₁ : ℝ} {h₀ : l₀ ≤ u₀} {h₁ : l₁ ≤ u₁} :
    (box2 l₀ u₀ l₁ u₁ h₀ h₁).lower 0 = l₀ := rfl

private lemma box2_upper_0 {l₀ u₀ l₁ u₁ : ℝ} {h₀ : l₀ ≤ u₀} {h₁ : l₁ ≤ u₁} :
    (box2 l₀ u₀ l₁ u₁ h₀ h₁).upper 0 = u₀ := rfl

private lemma box2_lower_1 {l₀ u₀ l₁ u₁ : ℝ} {h₀ : l₀ ≤ u₀} {h₁ : l₁ ≤ u₁} :
    (box2 l₀ u₀ l₁ u₁ h₀ h₁).lower 1 = l₁ := rfl

private lemma box2_upper_1 {l₀ u₀ l₁ u₁ : ℝ} {h₀ : l₀ ≤ u₀} {h₁ : l₁ ≤ u₁} :
    (box2 l₀ u₀ l₁ u₁ h₀ h₁).upper 1 = u₁ := rfl

private lemma box2_inter_iff {l₀ u₀ l₁ u₁ m₀ v₀ m₁ v₁ : ℝ}
    {h₀ : l₀ ≤ u₀} {h₁ : l₁ ≤ u₁} {g₀ : m₀ ≤ v₀} {g₁ : m₁ ≤ v₁} :
    ((box2 l₀ u₀ l₁ u₁ h₀ h₁).toSet ∩ (box2 m₀ v₀ m₁ v₁ g₀ g₁).toSet).Nonempty ↔
      (l₀ ≤ v₀ ∧ m₀ ≤ u₀) ∧ (l₁ ≤ v₁ ∧ m₁ ≤ u₁) := by
  rw [ClosedBox.toSet_inter_nonempty_iff_le, Fin.forall_fin_two]
  simp only [box2_lower_0, box2_upper_0, box2_lower_1, box2_upper_1]

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

private lemma mem_boundarySet_box2 (l₀ u₀ l₁ u₁ : ℝ) (h₀ : l₀ ≤ u₀) (h₁ : l₁ ≤ u₁) {x y : ℝ}
    (hx : l₀ ≤ x ∧ x ≤ u₀) (hy : l₁ ≤ y ∧ y ≤ u₁)
    (hbd : x = l₀ ∨ x = u₀ ∨ y = l₁ ∨ y = u₁) :
    vec2 x y ∈ (box2 l₀ u₀ l₁ u₁ h₀ h₁).boundarySet := by
  rw [ClosedBox.mem_boundarySet_iff_exists_eq]
  refine ⟨ClosedBox.mem_toSet_iff.mpr fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change l₀ ≤ x ∧ x ≤ u₀; exact hx
    · change l₁ ≤ y ∧ y ≤ u₁; exact hy
  · rcases hbd with h | h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩

private lemma disjoint_squareBox_box2_coord0 {x y l₀ u₀ l₁ u₁ : ℝ}
    (h₀ : l₀ ≤ u₀) (h₁ : l₁ ≤ u₁) (h : u₀ < x - 1 / 2 ∨ x + 1 / 2 < l₀) :
    Disjoint (ClosedBox.squareBox (vec2 x y) 1) (box2 l₀ u₀ l₁ u₁ h₀ h₁).toSet := by
  rw [Set.disjoint_left]
  intro w hw_sq hw_box
  have h1 := ClosedBox.mem_squareBox_iff.mp hw_sq 0
  have h2 := ClosedBox.mem_toSet_iff.mp hw_box 0
  change x - 1 / 2 ≤ w 0 ∧ w 0 ≤ x + 1 / 2 at h1
  change l₀ ≤ w 0 ∧ w 0 ≤ u₀ at h2
  rcases h with h | h <;> linarith

private lemma disjoint_squareBox_box2_coord1 {x y l₀ u₀ l₁ u₁ : ℝ}
    (h₀ : l₀ ≤ u₀) (h₁ : l₁ ≤ u₁) (h : u₁ < y - 1 / 2 ∨ y + 1 / 2 < l₁) :
    Disjoint (ClosedBox.squareBox (vec2 x y) 1) (box2 l₀ u₀ l₁ u₁ h₀ h₁).toSet := by
  rw [Set.disjoint_left]
  intro w hw_sq hw_box
  have h1 := ClosedBox.mem_squareBox_iff.mp hw_sq 1
  have h2 := ClosedBox.mem_toSet_iff.mp hw_box 1
  change y - 1 / 2 ≤ w 1 ∧ w 1 ≤ y + 1 / 2 at h1
  change l₁ ≤ w 1 ∧ w 1 ≤ u₁ at h2
  rcases h with h | h <;> linarith

/-- The `3`-vertex path `pathGraph 3` has boxicity `1`. -/
theorem boxicity_pathGraph_three : boxicity (pathGraph 3) = 1 := by
  refine le_antisymm ?_ (one_le_boxicity _)
  let R : Fin 3 → ClosedBox 1 := ![box1 0 1 (by norm_num), box1 1 2 (by norm_num),
    box1 2 3 (by norm_num)]
  refine IsBoxRepr.boxicity_le (R := R) ⟨le_rfl, fun u v huv ↦ ?_⟩
  rw [ClosedBox.toSet_inter_nonempty_iff_le]
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · simp [R, box1, pathGraph_adj]
  · simp [R, box1, pathGraph_adj]
  · simp [R, box1, pathGraph_adj]
  · exact absurd rfl huv
  · simp [R, box1, pathGraph_adj]
  · simp [R, box1, pathGraph_adj]
  · simp [R, box1, pathGraph_adj]
  · exact absurd rfl huv

/-- The `3`-vertex path `pathGraph 3` has strong boxicity `2`. -/
theorem strongBoxicity_pathGraph_three : strongBoxicity (pathGraph 3) = 2 := by
  have hlo : 2 ≤ strongBoxicity (pathGraph 3) :=
    two_le_strongBoxicity_of_exists_degree_ge_two
      ⟨1, 0, 2, by simp [pathGraph_adj], by simp [pathGraph_adj], by decide⟩
  refine le_antisymm ?_ hlo
  let R : Fin 3 → ClosedBox 2 :=
    ![box2 0 1 0 1 (by norm_num) (by norm_num), box2 1 3 0 2 (by norm_num) (by norm_num),
      box2 2 4 0 1 (by norm_num) (by norm_num)]
  refine IsStrongBoxRepr.strongBoxicity_le (R := R) ⟨⟨by decide, fun u v huv ↦ ?_⟩, fun v ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> dsimp [R]
    · exact absurd rfl huv
    · rw [box2_inter_iff]; simp only [pathGraph_adj]; norm_num
    · rw [box2_inter_iff]; simp only [pathGraph_adj]; norm_num
    · rw [box2_inter_iff]; simp only [pathGraph_adj]; norm_num
    · exact absurd rfl huv
    · rw [box2_inter_iff]; simp only [pathGraph_adj]; norm_num
    · rw [box2_inter_iff]; simp only [pathGraph_adj]; norm_num
    · rw [box2_inter_iff]; simp only [pathGraph_adj]; norm_num
    · exact absurd rfl huv
  · fin_cases v
    · refine ⟨vec2 0 0,
        mem_boundarySet_box2 0 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inl rfl),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact (hu rfl).elim
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inr (by norm_num))
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inr (by norm_num))
    · refine ⟨vec2 2 2,
        mem_boundarySet_box2 1 3 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inr (.inr (.inr rfl))),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact (hu rfl).elim
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inl (by norm_num))
    · refine ⟨vec2 4 0,
        mem_boundarySet_box2 2 4 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inr (.inl rfl)),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact (hu rfl).elim

/-- The complete graph `completeGraph (Fin 3)` has boxicity `1`. -/
theorem boxicity_completeGraph_fin_three : boxicity (completeGraph (Fin 3)) = 1 :=
  boxicity_eq_one_iff_isIntervalGraph.mpr PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_top

/-- The complete graph `completeGraph (Fin 3)` has strong boxicity `2`. -/
theorem strongBoxicity_completeGraph_fin_three : strongBoxicity (completeGraph (Fin 3)) = 2 := by
  have hlo : 2 ≤ strongBoxicity (completeGraph (Fin 3)) :=
    two_le_strongBoxicity_of_exists_degree_ge_two ⟨0, 1, 2, by decide, by decide, by decide⟩
  refine le_antisymm ?_ hlo
  let R : Fin 3 → ClosedBox 2 :=
    ![box2 0 3 0 1 (by norm_num) (by norm_num), box2 0 2 0 2 (by norm_num) (by norm_num),
      box2 0 1 0 3 (by norm_num) (by norm_num)]
  refine IsStrongBoxRepr.strongBoxicity_le (R := R) ⟨⟨by decide, fun u v huv ↦ ?_⟩, fun v ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> dsimp [R]
    · exact absurd rfl huv
    · rw [box2_inter_iff]; norm_num
    · rw [box2_inter_iff]; norm_num
    · rw [box2_inter_iff]; norm_num
    · exact absurd rfl huv
    · rw [box2_inter_iff]; norm_num
    · rw [box2_inter_iff]; norm_num
    · rw [box2_inter_iff]; norm_num
    · exact absurd rfl huv
  · fin_cases v
    · refine ⟨vec2 3 0,
        mem_boundarySet_box2 0 3 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inr (.inl rfl)),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact (hu rfl).elim
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inl (by norm_num))
    · refine ⟨vec2 2 2,
        mem_boundarySet_box2 0 2 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inr (.inl rfl)),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact (hu rfl).elim
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inl (by norm_num))
    · refine ⟨vec2 0 3,
        mem_boundarySet_box2 0 1 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inr (.inr (.inr rfl))),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact (hu rfl).elim

/-- The edgeless `3`-vertex graph `(⊥ : SimpleGraph (Fin 3))` has strong boxicity `1`. -/
theorem strongBoxicity_bot_fin_three : strongBoxicity (⊥ : SimpleGraph (Fin 3)) = 1 := by
  refine le_antisymm ?_ (one_le_strongBoxicity _)
  let R : Fin 3 → ClosedBox 1 := fun i ↦ box1 (2 * (i.val : ℝ)) (2 * (i.val : ℝ)) le_rfl
  refine IsStrongBoxRepr.strongBoxicity_le (R := R) ⟨⟨le_rfl, fun u v huv ↦ ?_⟩, fun v ↦ ?_⟩
  · rw [ClosedBox.toSet_inter_nonempty_iff_le]
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · simp [R, box1]
    · simp [R, box1]
    · simp [R, box1]
    · exact absurd rfl huv
    · simp [R, box1]
    · simp [R, box1]
    · simp [R, box1]
    · exact absurd rfl huv
  · refine ⟨WithLp.toLp 2 (fun _ ↦ 2 * (v.val : ℝ)), ?_, 1, zero_lt_one, fun u hu ↦ ?_⟩
    · rw [ClosedBox.mem_boundarySet_iff_exists_eq]
      exact ⟨ClosedBox.mem_toSet_iff.mpr fun _ ↦ ⟨le_rfl, le_rfl⟩, 0, Or.inl rfl⟩
    · rw [Set.disjoint_left]
      intro w hw_sq hw_box
      have h1 := ClosedBox.mem_squareBox_iff.mp hw_sq 0
      have h2 := ClosedBox.mem_toSet_iff.mp hw_box 0
      simp only [R, box1] at h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hu) with hlt | hgt
      · have : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have : (v.val : ℝ) + 1 ≤ (u.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith

private lemma isStrongBoxRepr_two_cycleGraph_four :
    IsStrongBoxRepr (cycleGraph 4) 2
      ![box2 0 4 0 1 (by norm_num) (by norm_num), box2 3 4 0 4 (by norm_num) (by norm_num),
        box2 0 4 3 4 (by norm_num) (by norm_num), box2 0 1 0 4 (by norm_num) (by norm_num)] := by
  refine ⟨⟨by decide, fun u v huv ↦ ?_⟩, fun v ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> dsimp
    · exact absurd rfl huv
    · rw [box2_inter_iff]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by decide⟩
    · rw [box2_inter_iff]; simp only [cycleGraph_adj]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
    · rw [box2_inter_iff]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by decide⟩
    · rw [box2_inter_iff]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by decide⟩
    · exact absurd rfl huv
    · rw [box2_inter_iff]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by decide⟩
    · rw [box2_inter_iff]; simp only [cycleGraph_adj]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
    · rw [box2_inter_iff]; simp only [cycleGraph_adj]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
    · rw [box2_inter_iff]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by decide⟩
    · exact absurd rfl huv
    · rw [box2_inter_iff]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by decide⟩
    · rw [box2_inter_iff]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by decide⟩
    · rw [box2_inter_iff]; simp only [cycleGraph_adj]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
    · rw [box2_inter_iff]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by decide⟩
    · exact absurd rfl huv
  · fin_cases v
    · refine ⟨vec2 2 0,
        mem_boundarySet_box2 0 4 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inr (.inr (.inl rfl))),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact (hu rfl).elim
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inr (by norm_num))
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inr (by norm_num))
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inl (by norm_num))
    · refine ⟨vec2 4 2,
        mem_boundarySet_box2 3 4 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inr (.inl rfl)),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact (hu rfl).elim
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inr (by norm_num))
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inl (by norm_num))
    · refine ⟨vec2 2 4,
        mem_boundarySet_box2 0 4 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inr (.inr (.inr rfl))),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inr (by norm_num))
      · exact (hu rfl).elim
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inl (by norm_num))
    · refine ⟨vec2 0 2,
        mem_boundarySet_box2 0 1 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.inl rfl),
        1, zero_lt_one, fun u hu ↦ ?_⟩
      fin_cases u
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact disjoint_squareBox_box2_coord0 (by norm_num) (by norm_num) (.inr (by norm_num))
      · exact disjoint_squareBox_box2_coord1 (by norm_num) (by norm_num) (.inr (by norm_num))
      · exact (hu rfl).elim

/-- The `4`-cycle `cycleGraph 4` has boxicity `2`. -/
theorem boxicity_cycleGraph_four : boxicity (cycleGraph 4) = 2 := by
  have hlo : 2 ≤ boxicity (cycleGraph 4) := by
    by_contra hlt
    have hle1 : boxicity (cycleGraph 4) ≤ 1 := by omega
    exact PaperLib.Combinatorics.IntervalGraph.not_isIntervalGraph_cycleGraph_four
      (boxicity_le_one_iff_isIntervalGraph.mp hle1)
  exact le_antisymm isStrongBoxRepr_two_cycleGraph_four.isBoxRepr.boxicity_le hlo

/-- The `4`-cycle `cycleGraph 4` has strong boxicity `2`. -/
theorem strongBoxicity_cycleGraph_four : strongBoxicity (cycleGraph 4) = 2 := by
  have hlo : 2 ≤ strongBoxicity (cycleGraph 4) :=
    boxicity_cycleGraph_four ▸ boxicity_le_strongBoxicity (cycleGraph 4)
  exact le_antisymm isStrongBoxRepr_two_cycleGraph_four.strongBoxicity_le hlo

end Witnesses

end PaperLib.SimpleGraph
