/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.Basic
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.GeneralizedComplete

/-!
# Total Mutual-Visibility in Cartesian Product Graphs

This module develops total mutual-visibility numbers and bypass vertices in Cartesian (box)
product graphs $G \mathbin{\square} H$ and indexed Cartesian products `SimpleGraph.piBoxProd`,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-bypass propagation and $\mu_{\mathrm{t}} = 0$ characterizations**:
   propagation of non-bypass vertices from either factor
   (`PaperLib.SimpleGraph.not_isBypassVertex_boxProd_left`,
   `PaperLib.SimpleGraph.not_isBypassVertex_boxProd_right`), and exact characterization of
   $\mu_{\mathrm{t}}(G \mathbin{\square} H) = 0$ and $\mu_{\mathrm{t}}(\square_i G_i) = 0$
   (`PaperLib.SimpleGraph.Connected.totalMutualVisibilityNumber_boxProd_eq_zero_iff`,
   `PaperLib.SimpleGraph.totalMutualVisibilityNumber_piBoxProd_eq_zero_iff`).
2. **General Cartesian product bounds, $\mu_{\mathrm{t}} = 1$, trees, and complete products**:
   lower bound via independent total mutual-visibility sets
   (`Connected.indepTotalMutualVisibilityNumber_mul_totalMutualVisibilityNumber_le_boxProd`),
   layer upper bounds (`PaperLib.SimpleGraph.totalMutualVisibilityNumber_boxProd_le_mul_card_right`,
   `PaperLib.SimpleGraph.totalMutualVisibilityNumber_boxProd_le_mul_card_left`), combined two-sided
   bounds (`PaperLib.SimpleGraph.Connected.totalMutualVisibilityNumber_boxProd_bounds`), factor
   characterization for $\mu_{\mathrm{t}}(G \mathbin{\square} H) = 1$
   (`PaperLib.SimpleGraph.Connected.totalMutualVisibilityNumber_boxProd_eq_one_imp`), bypass-vertex
   and product formulas for trees (`PaperLib.SimpleGraph.IsTree.bypassVerts_eq_leafSet`,
   `PaperLib.SimpleGraph.IsTree.totalMutualVisibilityNumber_boxProd`,
   `PaperLib.SimpleGraph.IsTree.totalMutualVisibilityNumber_boxProd_top`), and complete-graph
   products (`PaperLib.SimpleGraph.totalMutualVisibilityNumber_top_boxProd_top`).
3. **Generalized complete graphs in Cartesian products**:
   exact bypass set and $\mu_{\mathrm{t}}$-number for non-trivial generalized complete graphs
   (`PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.bypassVerts_eq_compl_singleton`,
   `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_eq`),
   upper bound
   (`IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_boxProd_le`),
   and exact equality characterization by star factors
   (`IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_boxProd_eq_iff`).
4. **Bypass over-visible supermultiplicativity**:
   strict supermultiplicativity
   $\mu_{\mathrm{t}}(G) \mu_{\mathrm{t}}(H) < \mu_{\mathrm{t}}(G \mathbin{\square} H)$
   when both factors are bypass over-visible
   (`PaperLib.SimpleGraph.IsBypassOverVisible.lt_totalMutualVisibilityNumber_boxProd`).
5. **Concrete witnesses**:
   exact evaluation on `pathGraph 3 □ cycleGraph 4`, equality on
   `starGraph (0 : Fin 3) □ generalizedCompleteGraph ![2, 1]`, strict inequality on
   `generalizedCompleteGraph ![2, 1] □ generalizedCompleteGraph ![2, 1]`, and a $6$-vertex
   bypass over-visible product witness.

## Main declarations

All declarations below live in `namespace PaperLib.SimpleGraph`:

- **Non-bypass propagation & $\mu_{\mathrm{t}} = 0$**:
  `PaperLib.SimpleGraph.not_isBypassVertex_boxProd_left`,
  `PaperLib.SimpleGraph.not_isBypassVertex_boxProd_right`,
  `PaperLib.SimpleGraph.Connected.totalMutualVisibilityNumber_boxProd_eq_zero_iff`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_piBoxProd_eq_zero_iff`.
- **Bounds, $\mu_{\mathrm{t}} = 1$, trees & complete products**:
  `Connected.indepTotalMutualVisibilityNumber_mul_totalMutualVisibilityNumber_le_boxProd`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_boxProd_le_mul_card_right`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_boxProd_le_mul_card_left`,
  `PaperLib.SimpleGraph.Connected.totalMutualVisibilityNumber_boxProd_bounds`,
  `PaperLib.SimpleGraph.Connected.totalMutualVisibilityNumber_boxProd_eq_one_imp`,
  `PaperLib.SimpleGraph.IsTree.bypassVerts_eq_leafSet`,
  `PaperLib.SimpleGraph.IsTree.totalMutualVisibilityNumber_boxProd`,
  `PaperLib.SimpleGraph.IsTree.totalMutualVisibilityNumber_boxProd_top`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_top_boxProd_top`.
- **Generalized complete graphs**:
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.bypassVerts_eq_compl_singleton`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_eq`,
  `IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_boxProd_le`,
  `IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_boxProd_eq_iff`.
- **Bypass over-visible supermultiplicativity**:
  `PaperLib.SimpleGraph.IsBypassOverVisible.lt_totalMutualVisibilityNumber_boxProd`.
- **Concrete witnesses**:
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_boxProd_pathGraph_three_cycleGraph_four`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_boxProd_star_three_generalized_two_one`,
  `PaperLib.SimpleGraph.strict_lt_totalMutualVisibilityNumber_boxProd_generalized_two_one`,
  `PaperLib.SimpleGraph.exists_strict_lt_totalMutualVisibilityNumber_boxProd_fin_six`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section WalkHelpers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma mem_support_of_mem_internalVertices :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.internalVertices → x ∈ p.support
  | _, _, _, .nil, hx => by simp at hx
  | _, _, _, .cons _ .nil, hx => by simp at hx
  | _, _, _, .cons _ (.cons _ _), hx => by
    rw [Walk.internalVertices_def] at hx
    exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

private lemma mem_support_and_ne_of_mem_internalVertices_isPath {u v x : V} {p : G.Walk u v}
    (hp : p.IsPath) (hx : x ∈ p.internalVertices) : x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  have hxp : x ∈ p.support := mem_support_of_mem_internalVertices hx
  have hxu : x ≠ u := by
    intro h; subst h
    rw [Walk.internalVertices_def] at hx
    exact hp.start_notMem_tail_support (List.mem_of_mem_dropLast hx)
  have hxv : x ≠ v := by
    intro h; subst h
    have hxrev : x ∈ p.reverse.internalVertices := by
      rw [Walk.internalVertices_reverse, List.mem_reverse]; exact hx
    rw [Walk.internalVertices_def] at hxrev
    exact hp.reverse.start_notMem_tail_support (List.mem_of_mem_dropLast hxrev)
  exact ⟨hxp, hxu, hxv⟩

private lemma mem_internalVertices_of_mem_support_ne :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.support → x ≠ u → x ≠ v → x ∈ p.internalVertices
  | _, _, _, .nil, hx, hxu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | _, _, _, .cons _ .nil, hx, hxu, hxv => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact (hxu rfl).elim
    · exact (hxv rfl).elim
  | _, _, x, .cons (v := m) h₁ (.cons h₂ r), hx, hxu, hxv => by
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_tail
    · exact (hxu rfl).elim
    · have htail_eq : (Walk.cons h₁ (Walk.cons h₂ r)).internalVertices =
          m :: (Walk.cons h₂ r).internalVertices := by
        simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
        exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)
      rw [htail_eq, List.mem_cons]
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr (mem_internalVertices_of_mem_support_ne hx_tail hxm hxv)

private lemma mem_internalVertices_cons {u v w : V} (hadj : G.Adj u v) (p : G.Walk v w) {x : V}
    (hx : x ∈ (Walk.cons hadj p).internalVertices) : x = v ∨ x ∈ p.internalVertices := by
  cases p with
  | nil => simp at hx
  | cons h₂ q =>
    have heq : (Walk.cons hadj (Walk.cons h₂ q)).internalVertices =
        v :: (Walk.cons h₂ q).internalVertices := by
      simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
      exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)
    rw [heq, List.mem_cons] at hx
    exact hx

private lemma mem_internalVertices_append {u v w : V} {p : G.Walk u v} {q : G.Walk v w} {x : V}
    (hx : x ∈ (p.append q).internalVertices) :
    x ∈ p.internalVertices ∨ x = v ∨ x ∈ q.internalVertices := by
  induction p with
  | nil => exact Or.inr (Or.inr hx)
  | @cons a b c hab p' ih =>
    rw [Walk.cons_append] at hx
    rcases mem_internalVertices_cons hab (p'.append q) hx with hxb | hrec
    · subst hxb
      cases p' with
      | nil => exact Or.inr (Or.inl rfl)
      | cons hbc p'' =>
        left
        have heq : (Walk.cons hab (Walk.cons hbc p'')).internalVertices =
            x :: (Walk.cons hbc p'').internalVertices := by
          simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
          exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'')
        rw [heq]
        exact List.mem_cons_self
    · rcases ih hrec with hp' | rfl | hq
      · left
        cases p' with
        | nil => simp at hp'
        | cons hbc p'' =>
          have heq : (Walk.cons hab (Walk.cons hbc p'')).internalVertices =
              b :: (Walk.cons hbc p'').internalVertices := by
            simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
            exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'')
          rw [heq]
          exact List.mem_cons_of_mem _ hp'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hq)

private lemma length_boxProdLeft {g₁ g₂ : V} (p : G.Walk g₁ g₂) (h : W) :
    (p.boxProdLeft H h).length = p.length :=
  Walk.length_map _ p

private lemma length_boxProdRight (g : V) {h₁ h₂ : W} (q : H.Walk h₁ h₂) :
    (q.boxProdRight G g).length = q.length :=
  Walk.length_map _ q

private lemma mem_internalVertices_boxProdLeft {g₁ g₂ : V} (p : G.Walk g₁ g₂) (h : W)
    {z : V × W} (hz : z ∈ (p.boxProdLeft H h).internalVertices) :
    z.1 ∈ p.internalVertices ∧ z.2 = h := by
  change z ∈ (p.map (G.boxProdLeft H h).toHom).internalVertices at hz
  rw [Walk.internalVertices_map, List.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨ha, rfl⟩

private lemma mem_internalVertices_boxProdRight (g : V) {h₁ h₂ : W} (q : H.Walk h₁ h₂)
    {z : V × W} (hz : z ∈ (q.boxProdRight G g).internalVertices) :
    z.1 = g ∧ z.2 ∈ q.internalVertices := by
  change z ∈ (q.map (G.boxProdRight H g).toHom).internalVertices at hz
  rw [Walk.internalVertices_map, List.mem_map] at hz
  obtain ⟨b, hb, rfl⟩ := hz
  exact ⟨rfl, hb⟩

private lemma mem_support_boxProdLeft_snd {g₁ g₂ : V} (p : G.Walk g₁ g₂) (h : W)
    {z : V × W} (hz : z ∈ (p.boxProdLeft H h).support) : z.2 = h := by
  change z ∈ (p.map (G.boxProdLeft H h).toHom).support at hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨a, _, rfl⟩ := hz
  rfl

private lemma mem_support_boxProdRight_fst (g : V) {h₁ h₂ : W} (q : H.Walk h₁ h₂)
    {z : V × W} (hz : z ∈ (q.boxProdRight G g).support) : z.1 = g := by
  change z ∈ (q.map (G.boxProdRight H g).toHom).support at hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨b, _, rfl⟩ := hz
  rfl

private lemma boxProdComm_image_insert_prod (u : V) (v : W) (S_G : Set V) (S_H : Set W) :
    (boxProdComm G H) '' insert (u, v) (S_G ×ˢ S_H) = insert (v, u) (S_H ×ˢ S_G) := by
  ext ⟨b, a⟩
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_prod, Prod.ext_iff,
    boxProdComm_apply, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨⟨x, y⟩, (⟨rfl, rfl⟩ | ⟨hx, hy⟩), rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hy, hx⟩
  · rintro (⟨hbv, hau⟩ | ⟨hb, ha⟩)
    · subst hbv hau; exact ⟨(a, b), Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨(a, b), Or.inr ⟨ha, hb⟩, rfl, rfl⟩

private lemma nat_sSup_le {S : Set ℕ} {k : ℕ} (h : ∀ n ∈ S, n ≤ k) : sSup S ≤ k := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

end WalkHelpers

/-! ### 1. Non-Bypass Propagation and $\mu_{\mathrm{t}} = 0$ Characterization -/

section ZeroAndBypassPropagation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `u` is not a bypass vertex of `G`, then `(u, h)` is not a bypass vertex of `G □ H` for any
`h : W`. -/
theorem not_isBypassVertex_boxProd_left {u : V} (hu : ¬ IsBypassVertex G u) (h : W) :
    ¬ IsBypassVertex (G □ H) (u, h) := by
  rw [isBypassVertex_iff_not_exists_convex_p3] at hu ⊢
  push Not at hu ⊢
  obtain ⟨x, y, hxy, hxu, huy, hnadj, hconv⟩ := hu
  refine ⟨(x, h), (y, h), fun heq ↦ hxy (congrArg Prod.fst heq),
    boxProd_adj_left.mpr hxu, boxProd_adj_left.mpr huy,
    fun hadj ↦ hnadj (boxProd_adj_left.mp hadj), ?_⟩
  have hset : ({(x, h), (u, h), (y, h)} : Set (V × W)) = ({x, u, y} : Set V) ×ˢ ({h} : Set W) := by
    ext ⟨a, b⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [hset]
  exact hconv.boxProd (isConvexSet_singleton H h)

/-- If `h` is not a bypass vertex of `H`, then `(g, h)` is not a bypass vertex of `G □ H` for any
`g : V`. -/
theorem not_isBypassVertex_boxProd_right (g : V) {h : W} (hh : ¬ IsBypassVertex H h) :
    ¬ IsBypassVertex (G □ H) (g, h) :=
  fun hbp ↦ not_isBypassVertex_boxProd_left hh g
    ((Iso.isBypassVertex_iff (boxProdComm G H) (g, h)).mpr hbp)

/-- A Cartesian product `G □ H` of finite connected graphs has total mutual-visibility number `0`
if and only if at least one factor has total mutual-visibility number `0`. -/
theorem Connected.totalMutualVisibilityNumber_boxProd_eq_zero_iff [Finite V] [Finite W]
    (hG : G.Connected) (hH : H.Connected) :
    totalMutualVisibilityNumber (G □ H) = 0 ↔
      totalMutualVisibilityNumber G = 0 ∨ totalMutualVisibilityNumber H = 0 := by
  have hGH : (G □ H).Connected := hG.boxProd hH
  rw [Connected.totalMutualVisibilityNumber_eq_zero_iff_bypassNumber_eq_zero hGH,
    Connected.totalMutualVisibilityNumber_eq_zero_iff_bypassNumber_eq_zero hG,
    Connected.totalMutualVisibilityNumber_eq_zero_iff_bypassNumber_eq_zero hH,
    bypassNumber_def, bypassNumber_def, bypassNumber_def,
    Set.ncard_eq_zero (bypassVerts (G □ H)).toFinite,
    Set.ncard_eq_zero (bypassVerts G).toFinite,
    Set.ncard_eq_zero (bypassVerts H).toFinite,
    Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem]
  simp only [mem_bypassVerts_iff]
  constructor
  · intro hno
    by_contra! hex
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hex
    refine hno (x, y) ?_
    rw [← Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex hGH]
    intro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    by_cases hg : g₁ = g₂
    · subst hg
      obtain ⟨q, hqlen, hqint⟩ :=
        ((Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex hH).mpr hy)
          (u := h₁) (v := h₂)
      refine ⟨q.boxProdRight G g₁, ?_, fun z hz hzx ↦ ?_⟩
      · rw [length_boxProdRight, hqlen, edist_boxProd, edist_self, zero_add]
      · obtain ⟨rfl, hzb⟩ := mem_internalVertices_boxProdRight g₁ q hz
        exact hqint z.2 hzb (by simpa using congrArg Prod.snd (Set.mem_singleton_iff.mp hzx))
    · by_cases hh : h₁ = h₂
      · subst hh
        obtain ⟨p, hplen, hpint⟩ :=
          ((Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex hG).mpr hx)
            (u := g₁) (v := g₂)
        refine ⟨p.boxProdLeft H h₁, ?_, fun z hz hzx ↦ ?_⟩
        · rw [length_boxProdLeft, hplen, edist_boxProd, edist_self, add_zero]
        · obtain ⟨hza, rfl⟩ := mem_internalVertices_boxProdLeft p h₁ hz
          exact hpint z.1 hza (by simpa using congrArg Prod.fst (Set.mem_singleton_iff.mp hzx))
      · obtain ⟨p, hplen⟩ := (hG g₁ g₂).exists_walk_length_eq_edist
        obtain ⟨q, hqlen⟩ := (hH h₁ h₂).exists_walk_length_eq_edist
        let w₁ : (G □ H).Walk (g₁, h₁) (g₂, h₂) :=
          (p.boxProdLeft H h₁).append (q.boxProdRight G g₂)
        let w₂ : (G □ H).Walk (g₁, h₁) (g₂, h₂) :=
          (q.boxProdRight G g₁).append (p.boxProdLeft H h₂)
        have hw₁_len : (w₁.length : ℕ∞) = (G □ H).edist (g₁, h₁) (g₂, h₂) := by
          dsimp only [w₁]
          rw [Walk.length_append, length_boxProdLeft, length_boxProdRight, Nat.cast_add,
            hplen, hqlen, edist_boxProd]
        have hw₂_len : (w₂.length : ℕ∞) = (G □ H).edist (g₁, h₁) (g₂, h₂) := by
          dsimp only [w₂]
          rw [Walk.length_append, length_boxProdRight, length_boxProdLeft, Nat.cast_add,
            hqlen, hplen, add_comm, edist_boxProd]
        by_cases hmem : (x, y) ∈ w₁.internalVertices
        · refine ⟨w₂, hw₂_len, fun z hz hzx ↦ ?_⟩
          rw [Set.mem_singleton_iff.mp hzx] at hz
          obtain ⟨_, hne₁, hne₂⟩ :=
            mem_support_and_ne_of_mem_internalVertices_isPath
              (w₁.isPath_of_length_eq_edist hw₁_len) hmem
          have hsupp₁ := mem_support_of_mem_internalVertices hmem
          have hsupp₂ := mem_support_of_mem_internalVertices hz
          rcases (Walk.mem_support_append_iff _ _).mp hsupp₁ with ha₁ | hb₁
          · have hy₁ : y = h₁ := mem_support_boxProdLeft_snd p h₁ ha₁
            rcases (Walk.mem_support_append_iff _ _).mp hsupp₂ with ha₂ | hb₂
            · exact hne₁ (Prod.ext (mem_support_boxProdRight_fst g₁ q ha₂) hy₁)
            · exact hh (hy₁.symm.trans (mem_support_boxProdLeft_snd p h₂ hb₂))
          · have hx₁ : x = g₂ := mem_support_boxProdRight_fst g₂ q hb₁
            rcases (Walk.mem_support_append_iff _ _).mp hsupp₂ with ha₂ | hb₂
            · exact hg ((mem_support_boxProdRight_fst g₁ q ha₂).symm.trans hx₁)
            · exact hne₂ (Prod.ext hx₁ (mem_support_boxProdLeft_snd p h₂ hb₂))
        · exact ⟨w₁, hw₁_len, fun z hz hzx ↦ hmem (Set.mem_singleton_iff.mp hzx ▸ hz)⟩
  · rintro (hno | hno) ⟨g, h⟩
    · exact not_isBypassVertex_boxProd_left (hno g) h
    · exact not_isBypassVertex_boxProd_right g (hno h)

private def piBoxProdCongrLeft {ι ι' : Type*} (e : ι' ≃ ι) {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) :
    piBoxProd G ≃g piBoxProd (fun k : ι' ↦ G (e k)) where
  toEquiv := (Equiv.piCongrLeft V e).symm
  map_rel_iff' {x y} := by
    simp only [piBoxProd_adj]
    change (∃ k : ι', (G (e k)).Adj (x (e k)) (y (e k)) ∧
        ∀ l : ι', l ≠ k → x (e l) = y (e l)) ↔
      ∃ i : ι, (G i).Adj (x i) (y i) ∧ ∀ j : ι, j ≠ i → x j = y j
    refine ⟨fun ⟨k, hk, heq⟩ ↦ ⟨e k, hk, fun j hj ↦ ?_⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    · obtain ⟨l, rfl⟩ := e.surjective j
      exact heq l (fun h ↦ hj (congrArg e h))
    · obtain ⟨k, rfl⟩ := e.surjective i
      exact ⟨k, hi, fun l hl ↦ heq (e l) (e.injective.ne hl)⟩

private def piBoxProdFinOneIso {V : Fin 1 → Type*} (G : ∀ i, SimpleGraph (V i)) :
    piBoxProd G ≃g G 0 where
  toEquiv := Equiv.piUnique V
  map_rel_iff' {x y} := by
    simp only [piBoxProd_adj]
    change (G 0).Adj (x 0) (y 0) ↔
      ∃ i : Fin 1, (G i).Adj (x i) (y i) ∧ ∀ j : Fin 1, j ≠ i → x j = y j
    refine ⟨fun h ↦ ⟨0, h, fun j hj ↦ False.elim (hj (Fin.eq_zero j))⟩, fun ⟨i, hi, _⟩ ↦ ?_⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    exact hi

private def piBoxProdFinSuccIso {n : ℕ} {V : Fin (n + 1) → Type*}
    (G : ∀ i, SimpleGraph (V i)) :
    piBoxProd G ≃g G 0 □ piBoxProd (fun k : Fin n ↦ G k.succ) where
  toFun x := (x 0, fun k ↦ x k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext rfl (funext fun k ↦ Fin.cons_succ p.1 p.2 k)
  map_rel_iff' {x y} := by
    change ((G 0).Adj (x 0) (y 0) ∧ (fun k : Fin n ↦ x k.succ) = (fun k : Fin n ↦ y k.succ) ∨
        (∃ k : Fin n, (G k.succ).Adj (x k.succ) (y k.succ) ∧
          ∀ l : Fin n, l ≠ k → x l.succ = y l.succ) ∧ x 0 = y 0) ↔
      ∃ i : Fin (n + 1), (G i).Adj (x i) (y i) ∧ ∀ j : Fin (n + 1), j ≠ i → x j = y j
    have hne (k : Fin n) : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp only [funext_iff, Fin.exists_fin_succ, Fin.forall_fin_succ, ne_eq,
      not_true_eq_false, false_implies, true_and, Fin.succ_ne_zero, not_false_eq_true,
      Fin.succ_inj, hne, forall_const]
    tauto

private lemma totalMutualVisibilityNumber_piBoxProd_fin_eq_zero_iff :
    ∀ {n : ℕ} {V : Fin (n + 1) → Type*} [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)},
      (∀ i, (G i).Connected) →
      (totalMutualVisibilityNumber (piBoxProd G) = 0 ↔
        ∃ i : Fin (n + 1), totalMutualVisibilityNumber (G i) = 0)
  | 0, V, _, G, hG => by
    rw [Iso.totalMutualVisibilityNumber_eq (piBoxProdFinOneIso G), Fin.exists_fin_one]
  | n + 1, V, _, G, hG => by
    have hconn_tail : (piBoxProd fun k : Fin (n + 1) ↦ G k.succ).Connected :=
      Connected.piBoxProd fun k ↦ hG k.succ
    rw [Iso.totalMutualVisibilityNumber_eq (piBoxProdFinSuccIso G),
      Connected.totalMutualVisibilityNumber_boxProd_eq_zero_iff (hG 0) hconn_tail,
      totalMutualVisibilityNumber_piBoxProd_fin_eq_zero_iff (fun k ↦ hG k.succ)]
    exact (Fin.exists_fin_succ (P := fun i : Fin (n + 2) ↦
      totalMutualVisibilityNumber (G i) = 0)).symm

/-- A finite nonempty Cartesian product `piBoxProd G` of finite connected graphs has total
mutual-visibility number `0` if and only if at least one factor has total mutual-visibility
number `0`. -/
theorem totalMutualVisibilityNumber_piBoxProd_eq_zero_iff {ι : Type*} [Finite ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) :
    totalMutualVisibilityNumber (piBoxProd G) = 0 ↔
      ∃ i : ι, totalMutualVisibilityNumber (G i) = 0 := by
  have hpos : 0 < Nat.card ι := Nat.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e : Fin (n + 1) ≃ ι := (Finite.equivFinOfCardEq hn).symm
  rw [Iso.totalMutualVisibilityNumber_eq (piBoxProdCongrLeft e G),
    totalMutualVisibilityNumber_piBoxProd_fin_eq_zero_iff (fun k ↦ hG (e k))]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := e.surjective i
  exact ⟨k, hi⟩

end ZeroAndBypassPropagation

/-! ### 2. General Cartesian Product Bounds, $\mu_{\mathrm{t}} = 1$, Trees, and Complete Products -/

section BoundsAndTrees

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def boxProdLeftIsoInduce (G : SimpleGraph V) (H : SimpleGraph W) (h : W) :
    G ≃g (G □ H).induce (Set.range (G.boxProdLeft H h)) where
  toFun g := ⟨(g, h), g, rfl⟩
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv x := by obtain ⟨_, g, rfl⟩ := x; rfl
  map_rel_iff' := by simp

private lemma isTotalMutualVisibilitySet_fst_fiber {X : Set (V × W)}
    (hX : IsTotalMutualVisibilitySet (G □ H) X) (h : W) :
    IsTotalMutualVisibilitySet G {g : V | (g, h) ∈ X} := by
  have hind := IsConvexSet.isTotalMutualVisibilitySet_induce
    (isConvexSet_range_boxProdLeft G H h) hX
  have hpre := (Iso.isTotalMutualVisibilitySet_preimage_iff (boxProdLeftIsoInduce G H h)).mpr hind
  exact hpre

private lemma isTotalMutualVisibilitySet_snd_fiber {X : Set (V × W)}
    (hX : IsTotalMutualVisibilitySet (G □ H) X) (g : V) :
    IsTotalMutualVisibilitySet H {h : W | (g, h) ∈ X} := by
  have hcomm : IsTotalMutualVisibilitySet (H □ G) ((boxProdComm G H) '' X) :=
    (Iso.isTotalMutualVisibilitySet_image_iff (boxProdComm G H)).mpr hX
  have hfib := isTotalMutualVisibilitySet_fst_fiber hcomm g
  have hset : {h : W | (h, g) ∈ (boxProdComm G H) '' X} = {h : W | (g, h) ∈ X} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_image, boxProdComm_apply, Prod.ext_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩; exact hab
    · intro hmem; exact ⟨(g, h), hmem, rfl, rfl⟩
  rwa [hset] at hfib

/-- **General lower bound on Cartesian products.** For any finite connected graphs `G` and `H`,
`indepTotalMutualVisibilityNumber G * totalMutualVisibilityNumber H ≤
totalMutualVisibilityNumber (G □ H)`. -/
theorem Connected.indepTotalMutualVisibilityNumber_mul_totalMutualVisibilityNumber_le_boxProd
    [Finite V] [Finite W] (hG : G.Connected) (hH : H.Connected) :
    indepTotalMutualVisibilityNumber G * totalMutualVisibilityNumber H ≤
      totalMutualVisibilityNumber (G □ H) := by
  obtain ⟨I, hInd, hTotI, hcardI⟩ :=
    Connected.exists_isIndepSet_isTotalMutualVisibilitySet_ncard_eq hG
  obtain ⟨X, hTotX, hcardX⟩ := Connected.exists_isTotalMutualVisibilitySet_ncard_eq hH
  have hprod : IsTotalMutualVisibilitySet (G □ H) (I ×ˢ X) := by
    intro ⟨g, h⟩ ⟨g', h'⟩
    by_cases hg : g = g'
    · subst hg
      obtain ⟨q, hqlen, hqint⟩ := hTotX (u := h) (v := h')
      refine ⟨q.boxProdRight G g, ?_, fun z hz hmem ↦ ?_⟩
      · rw [length_boxProdRight, hqlen, edist_boxProd, edist_self, zero_add]
      · obtain ⟨rfl, hzb⟩ := mem_internalVertices_boxProdRight g q hz
        exact hqint z.2 hzb hmem.2
    · by_cases hh : h = h'
      · subst hh
        obtain ⟨p, hplen, hpint⟩ := hTotI (u := g) (v := g')
        refine ⟨p.boxProdLeft H h, ?_, fun z hz hmem ↦ ?_⟩
        · rw [length_boxProdLeft, hplen, edist_boxProd, edist_self, add_zero]
        · obtain ⟨hza, rfl⟩ := mem_internalVertices_boxProdLeft p h hz
          exact hpint z.1 hza hmem.1
      · obtain ⟨p, hplen, hpint⟩ := hTotI (u := g) (v := g')
        obtain ⟨q, hqlen, hqint⟩ := hTotX (u := h) (v := h')
        cases p with
        | nil => exact (hg rfl).elim
        | cons hadj p' =>
          next g₁ =>
          cases p' with
          | nil =>
            by_cases hgI : g ∈ I
            · have hg'I : g' ∉ I := fun hmem ↦ hInd hgI hmem hadj.ne hadj
              let w : (G □ H).Walk (g, h) (g', h') :=
                Walk.cons (boxProd_adj_left.mpr hadj) (q.boxProdRight G g')
              refine ⟨w, ?_, fun z hz hmem ↦ ?_⟩
              · dsimp only [w]
                rw [Walk.length_cons, length_boxProdRight, Nat.cast_add, Nat.cast_one, add_comm,
                  hqlen, edist_boxProd, edist_eq_one_iff_adj.mpr hadj]
              · rcases mem_internalVertices_cons (boxProd_adj_left.mpr hadj)
                    (q.boxProdRight G g') hz with rfl | hzq
                · exact hg'I hmem.1
                · obtain ⟨hz1, _⟩ := mem_internalVertices_boxProdRight g' q hzq
                  exact hg'I (hz1 ▸ hmem.1)
            · let w : (G □ H).Walk (g, h) (g', h') :=
                (q.boxProdRight G g).concat (boxProd_adj_left.mpr hadj)
              refine ⟨w, ?_, fun z hz hmem ↦ ?_⟩
              · dsimp only [w]
                rw [Walk.length_concat, length_boxProdRight, Nat.cast_add, Nat.cast_one,
                  hqlen, edist_boxProd, edist_eq_one_iff_adj.mpr hadj, add_comm]
              · dsimp only [w] at hz
                rw [Walk.concat_eq_append] at hz
                rcases mem_internalVertices_append hz with hzq | rfl | hlast
                · obtain ⟨hz1, _⟩ := mem_internalVertices_boxProdRight g q hzq
                  exact hgI (hz1 ▸ hmem.1)
                · exact hgI hmem.1
                · simp at hlast
          | cons hadj₂ p'' =>
            have hg₁I : g₁ ∉ I := by
              refine hpint g₁ ?_
              have heq : (Walk.cons hadj (Walk.cons hadj₂ p'')).internalVertices =
                  g₁ :: (Walk.cons hadj₂ p'').internalVertices := by
                simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
                exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'')
              rw [heq]
              exact List.mem_cons_self
            have hp''int : ∀ a ∈ (Walk.cons hadj₂ p'').internalVertices, a ∉ I := by
              intro a ha
              refine hpint a ?_
              have heq : (Walk.cons hadj (Walk.cons hadj₂ p'')).internalVertices =
                  g₁ :: (Walk.cons hadj₂ p'').internalVertices := by
                simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
                exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'')
              rw [heq]
              exact List.mem_cons_of_mem _ ha
            let w : (G □ H).Walk (g, h) (g', h') :=
              Walk.cons (boxProd_adj_left.mpr hadj)
                ((q.boxProdRight G g₁).append ((Walk.cons hadj₂ p'').boxProdLeft H h'))
            refine ⟨w, ?_, fun z hz hmem ↦ ?_⟩
            · dsimp only [w]
              rw [Walk.length_cons, Walk.length_append, length_boxProdRight, length_boxProdLeft]
              have hlen : q.length + (Walk.cons hadj₂ p'').length + 1 =
                  (Walk.cons hadj (Walk.cons hadj₂ p'')).length + q.length := by
                simp [Walk.length_cons]; omega
              rw [hlen, Nat.cast_add, hplen, hqlen, edist_boxProd]
            · rcases mem_internalVertices_cons (boxProd_adj_left.mpr hadj) _ hz with
                rfl | happ
              · exact hg₁I hmem.1
              · rcases mem_internalVertices_append happ with hzq | rfl | hzp
                · obtain ⟨hz1, _⟩ := mem_internalVertices_boxProdRight g₁ q hzq
                  exact hg₁I (hz1 ▸ hmem.1)
                · exact hg₁I hmem.1
                · obtain ⟨hz1, _⟩ :=
                    mem_internalVertices_boxProdLeft (Walk.cons hadj₂ p'') h' hzp
                  exact hp''int z.1 hz1 hmem.1
  calc
    indepTotalMutualVisibilityNumber G * totalMutualVisibilityNumber H
        = I.ncard * X.ncard := by rw [hcardI, hcardX]
    _ = (I ×ˢ X).ncard := (Set.ncard_prod).symm
    _ ≤ totalMutualVisibilityNumber (G □ H) := hprod.ncard_le_totalMutualVisibilityNumber

/-- **Layer upper bound (right card).** On finite graphs, `totalMutualVisibilityNumber (G □ H) ≤
totalMutualVisibilityNumber G * Nat.card W`. -/
theorem totalMutualVisibilityNumber_boxProd_le_mul_card_right [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    totalMutualVisibilityNumber (G □ H) ≤ totalMutualVisibilityNumber G * Nat.card W := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  rw [totalMutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hS⟩
  have hfib : ∀ h : W, (S.filter fun p : V × W ↦ p.2 = h).card ≤
      totalMutualVisibilityNumber G := fun h ↦ by
    let T : Set V := {g : V | (g, h) ∈ (S : Set (V × W))}
    have hT : IsTotalMutualVisibilitySet G T := isTotalMutualVisibilitySet_fst_fiber hS h
    have hinj : (S.filter fun p : V × W ↦ p.2 = h).card ≤ T.ncard := by
      have himg : ((S.filter fun p : V × W ↦ p.2 = h) : Set (V × W)) ⊆
          (fun g : V ↦ (g, h)) '' T := by
        rintro ⟨g, b⟩ hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
        rcases hp with ⟨hpS, rfl⟩
        exact ⟨g, hpS, rfl⟩
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective T (Prod.mk_left_injective h)]
      exact Set.ncard_le_ncard himg
    exact hinj.trans hT.ncard_le_totalMutualVisibilityNumber
  have hsplit : S.card = ∑ h : W, (S.filter fun p : V × W ↦ p.2 = h).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨g, b⟩
      simp
    · intro h₁ _ h₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨g, b⟩ hx hy
      simp only [Finset.mem_filter] at hx hy
      exact hne (hx.2.symm.trans hy.2)
  calc
    S.card = ∑ h : W, (S.filter fun p : V × W ↦ p.2 = h).card := hsplit
    _ ≤ ∑ _h : W, totalMutualVisibilityNumber G := Finset.sum_le_sum fun h _ ↦ hfib h
    _ = totalMutualVisibilityNumber G * Nat.card W := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- **Layer upper bound (left card).** On finite graphs, `totalMutualVisibilityNumber (G □ H) ≤
totalMutualVisibilityNumber H * Nat.card V`. -/
theorem totalMutualVisibilityNumber_boxProd_le_mul_card_left [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    totalMutualVisibilityNumber (G □ H) ≤ totalMutualVisibilityNumber H * Nat.card V := by
  rw [Iso.totalMutualVisibilityNumber_eq (boxProdComm G H)]
  exact totalMutualVisibilityNumber_boxProd_le_mul_card_right H G

/-- **General two-sided bounds on Cartesian products.** For any finite connected graphs `G` and
`H`, `totalMutualVisibilityNumber (G □ H)` is bounded between
`max (indepTotalMutualVisibilityNumber H * totalMutualVisibilityNumber G)
(indepTotalMutualVisibilityNumber G * totalMutualVisibilityNumber H)` and
`min (totalMutualVisibilityNumber G * Nat.card W) (totalMutualVisibilityNumber H * Nat.card V)`. -/
theorem Connected.totalMutualVisibilityNumber_boxProd_bounds [Finite V] [Finite W]
    (hG : G.Connected) (hH : H.Connected) :
    max (indepTotalMutualVisibilityNumber H * totalMutualVisibilityNumber G)
        (indepTotalMutualVisibilityNumber G * totalMutualVisibilityNumber H) ≤
      totalMutualVisibilityNumber (G □ H) ∧
    totalMutualVisibilityNumber (G □ H) ≤
      min (totalMutualVisibilityNumber G * Nat.card W)
        (totalMutualVisibilityNumber H * Nat.card V) := by
  refine ⟨max_le ?_
      (Connected.indepTotalMutualVisibilityNumber_mul_totalMutualVisibilityNumber_le_boxProd hG hH),
    le_min (totalMutualVisibilityNumber_boxProd_le_mul_card_right G H)
      (totalMutualVisibilityNumber_boxProd_le_mul_card_left G H)⟩
  rw [Iso.totalMutualVisibilityNumber_eq (boxProdComm G H)]
  exact Connected.indepTotalMutualVisibilityNumber_mul_totalMutualVisibilityNumber_le_boxProd hH hG

/-- If the Cartesian product `G □ H` of finite connected graphs has total mutual-visibility
number `1`, then both factors have total mutual-visibility number `1`. -/
theorem Connected.totalMutualVisibilityNumber_boxProd_eq_one_imp [Finite V] [Finite W]
    (hG : G.Connected) (hH : H.Connected) (h1 : totalMutualVisibilityNumber (G □ H) = 1) :
    totalMutualVisibilityNumber G = 1 ∧ totalMutualVisibilityNumber H = 1 := by
  have hne : totalMutualVisibilityNumber (G □ H) ≠ 0 := by omega
  have hnot_or : ¬ (totalMutualVisibilityNumber G = 0 ∨ totalMutualVisibilityNumber H = 0) :=
    mt (Connected.totalMutualVisibilityNumber_boxProd_eq_zero_iff hG hH).mpr hne
  push Not at hnot_or
  have hG1 : 1 ≤ totalMutualVisibilityNumber G := Nat.one_le_iff_ne_zero.mpr hnot_or.1
  have hH1 : 1 ≤ totalMutualVisibilityNumber H := Nat.one_le_iff_ne_zero.mpr hnot_or.2
  have hIG1 : 1 ≤ indepTotalMutualVisibilityNumber G := by
    rw [Connected.one_le_indepTotalMutualVisibilityNumber_iff_one_le_totalMutualVisibilityNumber hG]
    exact hG1
  have hIH1 : 1 ≤ indepTotalMutualVisibilityNumber H := by
    rw [Connected.one_le_indepTotalMutualVisibilityNumber_iff_one_le_totalMutualVisibilityNumber hH]
    exact hH1
  obtain ⟨hlow, _⟩ := Connected.totalMutualVisibilityNumber_boxProd_bounds hG hH
  have hG_le : totalMutualVisibilityNumber G ≤ 1 := by
    calc
      totalMutualVisibilityNumber G = 1 * totalMutualVisibilityNumber G := (one_mul _).symm
      _ ≤ indepTotalMutualVisibilityNumber H * totalMutualVisibilityNumber G :=
        Nat.mul_le_mul_right _ hIH1
      _ ≤ totalMutualVisibilityNumber (G □ H) := le_trans (le_max_left _ _) hlow
      _ = 1 := h1
  have hH_le : totalMutualVisibilityNumber H ≤ 1 := by
    calc
      totalMutualVisibilityNumber H = 1 * totalMutualVisibilityNumber H := (one_mul _).symm
      _ ≤ indepTotalMutualVisibilityNumber G * totalMutualVisibilityNumber H :=
        Nat.mul_le_mul_right _ hIG1
      _ ≤ totalMutualVisibilityNumber (G □ H) := le_trans (le_max_right _ _) hlow
      _ = 1 := h1
  exact ⟨le_antisymm hG_le hG1, le_antisymm hH_le hH1⟩

private lemma isTree_not_isBypassVertex_of_not_isLeaf [Nontrivial V] (hT : G.IsTree) {t : V}
    (ht : ¬ G.IsLeaf t) : ¬ IsBypassVertex G t := by
  intro hbp
  obtain ⟨x, hx, y, hy, hxy⟩ := (isNonLeaf_iff_not_isLeaf hT.connected).mpr ht
  rw [mem_neighborSet] at hx hy
  rcases hbp hxy hx.symm hy with hadj | ⟨t', ht't, hxt', ht'y⟩
  · have hp : (Walk.cons hx (Walk.cons hadj Walk.nil)).IsPath := by
      simp [Walk.isPath_def, hx.ne, hadj.ne, hy.ne]
    have hq : (Walk.cons hy Walk.nil).IsPath := Walk.IsPath.of_adj hy
    have heq := congrArg Walk.length <| Subtype.mk.inj
      ((hT.isAcyclic.subsingleton_path t y).elim ⟨_, hp⟩ ⟨_, hq⟩)
    simp at heq
  · have hp : (Walk.cons hx (Walk.cons hxt' Walk.nil)).IsPath := by
      simp [Walk.isPath_def, hx.ne, hxt'.ne, ht't.symm]
    have hq : (Walk.cons hy (Walk.cons ht'y.symm Walk.nil)).IsPath := by
      simp [Walk.isPath_def, hy.ne, ht'y.ne', ht't.symm]
    have heq := congrArg Walk.snd <| Subtype.mk.inj
      ((hT.isAcyclic.subsingleton_path t t').elim ⟨_, hp⟩ ⟨_, hq⟩)
    exact hxy heq

/-- In any finite tree `G` with at least `3` vertices, the bypass vertices are precisely the
leaves of `G`. -/
theorem IsTree.bypassVerts_eq_leafSet [Finite V] (hT : G.IsTree) (hcard : 3 ≤ Nat.card V) :
    bypassVerts G = G.leafSet := by
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  ext t
  rw [mem_bypassVerts_iff, mem_leafSet_iff]
  refine ⟨fun hbp ↦ by_contra fun hnl ↦ isTree_not_isBypassVertex_of_not_isLeaf hT hnl hbp,
    fun hleaf ↦ ?_⟩
  exact (Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex hT.connected).mp
    ((Connected.isTotalMutualVisibilitySet_leafSet hT.connected).subset
      (Set.singleton_subset_iff.mpr hleaf))

/-- **Exact product formula for trees.** For any finite tree `G` with at least `3` vertices and
any finite connected graph `H`,
`totalMutualVisibilityNumber (G □ H) = totalMutualVisibilityNumber G *
totalMutualVisibilityNumber H`. -/
theorem IsTree.totalMutualVisibilityNumber_boxProd [Finite V] [Finite W] (hT : G.IsTree)
    (hcard : 3 ≤ Nat.card V) (hH : H.Connected) :
    totalMutualVisibilityNumber (G □ H) =
      totalMutualVisibilityNumber G * totalMutualVisibilityNumber H := by
  classical
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · obtain ⟨R, hR, hRcard⟩ :=
      Connected.exists_isTotalMutualVisibilitySet_ncard_eq (hT.connected.boxProd hH)
    rw [← hRcard]
    let Rf : Finset (V × W) := R.toFinset
    have hRsub : ∀ p ∈ Rf, p.1 ∈ G.leafSet := fun ⟨t, h⟩ hp ↦ by
      rw [← IsTree.bypassVerts_eq_leafSet hT hcard, mem_bypassVerts_iff]
      by_contra hnbp
      exact hR.not_mem_of_not_isBypassVertex (not_isBypassVertex_boxProd_left hnbp h)
        (Set.mem_toFinset.mp hp)
    have hsplit : Rf = G.leafFinset.biUnion fun t ↦ Rf.filter fun p : V × W ↦ p.1 = t := by
      ext ⟨t, h⟩
      simp only [Finset.mem_biUnion, mem_leafFinset, Finset.mem_filter]
      refine ⟨fun hp ↦ ⟨t, hRsub (t, h) hp, hp, rfl⟩, ?_⟩
      rintro ⟨t', _, hp, rfl⟩
      exact hp
    have hfib : ∀ t : V, (Rf.filter fun p : V × W ↦ p.1 = t).card ≤
        totalMutualVisibilityNumber H := fun t ↦ by
      let T : Set W := {h : W | (t, h) ∈ R}
      have hT_mv : IsTotalMutualVisibilitySet H T := isTotalMutualVisibilitySet_snd_fiber hR t
      have himg : ((Rf.filter fun p : V × W ↦ p.1 = t) : Set (V × W)) ⊆
          (fun h : W ↦ (t, h)) '' T := by
        rintro ⟨a, b⟩ hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Rf, Set.mem_toFinset] at hp
        rcases hp with ⟨hpR, rfl⟩
        exact ⟨b, hpR, rfl⟩
      have hle : (Rf.filter fun p : V × W ↦ p.1 = t).card ≤ T.ncard := by
        rw [← Set.ncard_coe_finset,
          ← Set.ncard_image_of_injective T (Prod.mk_right_injective t)]
        exact Set.ncard_le_ncard himg
      exact hle.trans hT_mv.ncard_le_totalMutualVisibilityNumber
    rw [Set.ncard_eq_toFinset_card' R]
    change Rf.card ≤ _
    calc
      Rf.card = (G.leafFinset.biUnion fun t ↦ Rf.filter fun p : V × W ↦ p.1 = t).card := by
        rw [← hsplit]
      _ ≤ ∑ t ∈ G.leafFinset, (Rf.filter fun p : V × W ↦ p.1 = t).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ G.leafFinset, totalMutualVisibilityNumber H :=
        Finset.sum_le_sum fun t _ ↦ hfib t
      _ = G.leafFinset.card * totalMutualVisibilityNumber H := by
        rw [Finset.sum_const, smul_eq_mul]
      _ = totalMutualVisibilityNumber G * totalMutualVisibilityNumber H := by
        rw [card_leafFinset_eq_ncard_leafSet,
          IsTree.totalMutualVisibilityNumber_eq_ncard_leafSet hT]
  · rw [← IsTree.indepTotalMutualVisibilityNumber_eq_totalMutualVisibilityNumber hT hcard]
    exact Connected.indepTotalMutualVisibilityNumber_mul_totalMutualVisibilityNumber_le_boxProd
      hT.connected hH

/-- For any finite tree `G` with at least `3` vertices and any finite nonempty vertex type `W`,
`totalMutualVisibilityNumber (G □ (⊤ : SimpleGraph W)) =
totalMutualVisibilityNumber G * Nat.card W`. -/
theorem IsTree.totalMutualVisibilityNumber_boxProd_top [Finite V] [Finite W] [Nonempty W]
    (hT : G.IsTree) (hcard : 3 ≤ Nat.card V) :
    totalMutualVisibilityNumber (G □ (⊤ : SimpleGraph W)) =
      totalMutualVisibilityNumber G * Nat.card W := by
  rw [IsTree.totalMutualVisibilityNumber_boxProd hT hcard connected_top,
    totalMutualVisibilityNumber_top]

/-- For finite nonempty vertex types `V` and `W`,
`totalMutualVisibilityNumber ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)) =
max (Nat.card V) (Nat.card W)`. -/
theorem totalMutualVisibilityNumber_top_boxProd_top [Finite V] [Finite W] [Nonempty V]
    [Nonempty W] :
    totalMutualVisibilityNumber ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)) =
      max (Nat.card V) (Nat.card W) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · rw [totalMutualVisibilityNumber_def]
    refine nat_sSup_le ?_
    rintro n ⟨S, rfl, hS⟩
    by_cases hlayer : ∃ h₀ : W, ∃ g₁ g₂ : V, g₁ ≠ g₂ ∧ (g₁, h₀) ∈ S ∧ (g₂, h₀) ∈ S
    · obtain ⟨h₀, g₁, g₂, hg₁₂, hg₁mem, hg₂mem⟩ := hlayer
      have hsub : ∀ p ∈ S, p.2 = h₀ := by
        intro ⟨g, h⟩ hp
        by_contra hh₀
        have hstep : ∀ {a b : V}, a ≠ b → (a, h₀) ∈ S → (b, h) ∈ S → False :=
          fun {a b} hab ha hb ↦ by
            have hed : ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)).edist (a, h) (b, h₀) = 2 := by
              rw [edist_boxProd, edist_top_of_ne hab, edist_top_of_ne hh₀]
              rfl
            obtain ⟨q, hqlen, hqint⟩ := hS (u := (a, h)) (v := (b, h₀))
            obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two
              (Nat.cast_injective (hqlen.trans hed))
            rw [mem_commonNeighbors] at hmem
            simp only [boxProd_adj, top_adj, ne_eq] at hmem
            rcases hq : q.getVert 1 with ⟨x, y⟩
            have hm := hq ▸ hmem
            have hm_mem : (x, y) ∈ (S : Set (V × W)) := by
              rcases hm with ⟨⟨hax, rfl⟩ | ⟨hhy, rfl⟩, ⟨hxb, hy0⟩ | ⟨hyh, rfl⟩⟩
              · exact absurd hy0.symm hh₀
              · exact hb
              · subst hy0; exact ha
              · exact absurd rfl hab
            exact hqint (x, y) (hq ▸ (hlist ▸ List.mem_singleton_self _)) hm_mem
        by_cases hg1 : g = g₁
        · subst hg1; exact hstep hg₁₂.symm hg₂mem hp
        · exact hstep (Ne.symm hg1) hg₁mem hp
      have hinj : Set.InjOn Prod.fst (S : Set (V × W)) := fun p hp q hq heq ↦
        Prod.ext heq ((hsub p hp).trans (hsub q hq).symm)
      have hcard : S.card ≤ Nat.card V := by
        rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
        exact Set.ncard_le_card _
      exact hcard.trans (le_max_left _ _)
    · push Not at hlayer
      have hsplit : S.card = ∑ h : W, (S.filter fun p : V × W ↦ p.2 = h).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨g, b⟩; simp
        · intro h₁ _ h₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro ⟨g, b⟩ hx hy
          simp only [Finset.mem_filter] at hx hy
          exact hne (hx.2.symm.trans hy.2)
      have hle_one : ∀ h : W, (S.filter fun p : V × W ↦ p.2 = h).card ≤ 1 := fun h ↦ by
        refine Finset.card_le_one.mpr fun ⟨g₁, b₁⟩ hp₁ ⟨g₂, b₂⟩ hp₂ ↦ ?_
        simp only [Finset.mem_filter] at hp₁ hp₂
        by_contra hne
        exact hlayer h g₁ g₂ (fun hgg ↦ hne (Prod.ext hgg (hp₁.2.trans hp₂.2.symm)))
          (hp₁.2 ▸ hp₁.1) (hp₂.2 ▸ hp₂.1)
      have hcard : S.card ≤ Nat.card W := by
        calc
          S.card = ∑ h : W, (S.filter fun p : V × W ↦ p.2 = h).card := hsplit
          _ ≤ ∑ _h : W, 1 := Finset.sum_le_sum fun h _ ↦ hle_one h
          _ = Nat.card W := by simp [Nat.card_eq_fintype_card]
      exact hcard.trans (le_max_right _ _)
  · obtain ⟨hlow, _⟩ := Connected.totalMutualVisibilityNumber_boxProd_bounds
      (connected_top (V := V)) (connected_top (V := W))
    rw [indepTotalMutualVisibilityNumber_top, indepTotalMutualVisibilityNumber_top,
      totalMutualVisibilityNumber_top, totalMutualVisibilityNumber_top, one_mul, one_mul] at hlow
    exact hlow

end BoundsAndTrees

/-! ### 3. Generalized Complete Graphs in Cartesian Products -/

section GeneralizedCompleteProducts

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- In a non-trivial generalized complete graph `G` with universal vertex `u`, the set of bypass
vertices `bypassVerts G` is precisely `{u}ᶜ`. -/
theorem IsNontrivialGeneralizedCompleteGraph.bypassVerts_eq_compl_singleton
    (hG : IsNontrivialGeneralizedCompleteGraph G) {u : V} (hu : G.IsUniversal u) :
    bypassVerts G = {u}ᶜ := by
  ext v
  simp only [mem_bypassVerts_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun hbp hvu ↦ ?_, fun hvu ↦
    (IsUniversal.isTotalMutualVisibilitySet_sdiff_singleton hu).subset_bypassVerts hvu⟩
  subst hvu
  have huniq := hG.existsUnique_isUniversal
  obtain ⟨u₀, hu₀, ⟨x, y, hxu₀, hyu₀, hxy, hnadj⟩, htrans⟩ := hG
  have hu_eq : u₀ = v := huniq.unique hu₀ hu
  subst hu_eq
  rcases hbp hxy (hu hxu₀.symm).symm (hu hyu₀.symm) with hadj | ⟨u', hu'v, hxu', hu'y⟩
  · exact hnadj hadj
  · exact hnadj (htrans hxu₀ hu'v hyu₀ hxy hxu' hu'y)

/-- Every finite non-trivial generalized complete graph `G` satisfies
`totalMutualVisibilityNumber G = Nat.card V - 1`. -/
theorem IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_eq [Finite V]
    (hG : IsNontrivialGeneralizedCompleteGraph G) :
    totalMutualVisibilityNumber G = Nat.card V - 1 := by
  have hne := hG.ne_top
  obtain ⟨u, hu, _⟩ := hG
  exact IsUniversal.totalMutualVisibilityNumber_eq_card_sub_one_of_ne_top hu hne

/-- For finite non-trivial generalized complete graphs `G` and `H`,
`totalMutualVisibilityNumber (G □ H) ≤ totalMutualVisibilityNumber G *
totalMutualVisibilityNumber H`, and the right-hand side equals `(Nat.card V - 1) *
(Nat.card W - 1)`. -/
theorem IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_boxProd_le
    [Finite V] [Finite W] (hG : IsNontrivialGeneralizedCompleteGraph G)
    (hH : IsNontrivialGeneralizedCompleteGraph H) :
    totalMutualVisibilityNumber (G □ H) ≤
        totalMutualVisibilityNumber G * totalMutualVisibilityNumber H ∧
      totalMutualVisibilityNumber G * totalMutualVisibilityNumber H =
        (Nat.card V - 1) * (Nat.card W - 1) := by
  have hbpG := fun {u} hu ↦ hG.bypassVerts_eq_compl_singleton (u := u) hu
  have hbpH := fun {v} hv ↦ hH.bypassVerts_eq_compl_singleton (u := v) hv
  have hmutG := hG.totalMutualVisibilityNumber_eq
  have hmutH := hH.totalMutualVisibilityNumber_eq
  obtain ⟨u, hu, _⟩ := hG
  obtain ⟨v, hv, _⟩ := hH
  have hnu : ¬ IsBypassVertex G u := by
    rw [← mem_bypassVerts_iff, hbpG hu]
    simp
  have hnv : ¬ IsBypassVertex H v := by
    rw [← mem_bypassVerts_iff, hbpH hv]
    simp
  have hbp_sub : bypassVerts (G □ H) ⊆ ({u}ᶜ : Set V) ×ˢ ({v}ᶜ : Set W) := by
    rintro ⟨g, h⟩ hp
    rw [mem_bypassVerts_iff] at hp
    refine ⟨fun hgu ↦ ?_, fun hhv ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hgu
      subst hgu
      exact not_isBypassVertex_boxProd_left hnu h hp
    · rw [Set.mem_singleton_iff] at hhv
      subst hhv
      exact not_isBypassVertex_boxProd_right g hnv hp
  have hmul : totalMutualVisibilityNumber G * totalMutualVisibilityNumber H =
      (Nat.card V - 1) * (Nat.card W - 1) := by
    rw [hmutG, hmutH]
  have hle : totalMutualVisibilityNumber (G □ H) ≤ (Nat.card V - 1) * (Nat.card W - 1) := by
    calc
      totalMutualVisibilityNumber (G □ H) ≤ bypassNumber (G □ H) :=
        totalMutualVisibilityNumber_le_bypassNumber (G □ H)
      _ = (bypassVerts (G □ H)).ncard := bypassNumber_def _
      _ ≤ (({u}ᶜ : Set V) ×ˢ ({v}ᶜ : Set W)).ncard :=
        Set.ncard_le_ncard hbp_sub (({u}ᶜ : Set V) ×ˢ ({v}ᶜ : Set W)).toFinite
      _ = ({u}ᶜ : Set V).ncard * ({v}ᶜ : Set W).ncard := Set.ncard_prod
      _ = (Nat.card V - 1) * (Nat.card W - 1) := by simp
  exact ⟨hmul ▸ hle, hmul⟩

private noncomputable def boxProdPairCycleFourIso {g₂ g₃ : V} {h₂ h₃ : W} (hg : G.Adj g₂ g₃)
    (hh : H.Adj h₂ h₃) :
    cycleGraph 4 ≃g (G □ H).induce (({g₂, g₃} : Set V) ×ˢ ({h₂, h₃} : Set W)) where
  toFun
    | 0 => ⟨(g₂, h₂), by simp⟩
    | 1 => ⟨(g₂, h₃), by simp⟩
    | 2 => ⟨(g₃, h₃), by simp⟩
    | 3 => ⟨(g₃, h₂), by simp⟩
  invFun p :=
    let _ := Classical.decEq V
    let _ := Classical.decEq W
    if p.1.1 = g₂ then (if p.1.2 = h₂ then 0 else 1) else (if p.1.2 = h₂ then 3 else 2)
  left_inv x := by fin_cases x <;> simp [hg.ne', hh.ne']
  right_inv p := by
    obtain ⟨⟨a, b⟩, ha, hb⟩ := p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [hg.ne', hh.ne']
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y
    all_goals
      dsimp only [Equiv.coe_fn_mk]
      simp only [induce_adj, boxProd_adj, SimpleGraph.irrefl, hg, hg.symm, hh, hh.symm, hg.ne,
        hg.ne', hh.ne, hh.ne', and_true, and_false, or_self, false_or, or_false]
    all_goals first | (rw [true_iff]; decide) | (rw [false_iff]; decide)

/-- **Equality characterization for Cartesian products of generalized complete graphs.** For
finite non-trivial generalized complete graphs `G` and `H`,
`totalMutualVisibilityNumber (G □ H) = totalMutualVisibilityNumber G *
totalMutualVisibilityNumber H` if and only if at least one of `G` or `H` is a star graph. -/
theorem IsNontrivialGeneralizedCompleteGraph.totalMutualVisibilityNumber_boxProd_eq_iff
    [Finite V] [Finite W] (hG : IsNontrivialGeneralizedCompleteGraph G)
    (hH : IsNontrivialGeneralizedCompleteGraph H) :
    totalMutualVisibilityNumber (G □ H) =
        totalMutualVisibilityNumber G * totalMutualVisibilityNumber H ↔
      IsStarGraph G ∨ IsStarGraph H := by
  refine ⟨fun heq ↦ ?_, fun hstar ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hcliqG := fun {u : V} (hu : G.IsUniversal u) ↦
      (hG.not_isStarGraph_iff_exists_clique_fin3 hu).mp hno.1
    have hcliqH := fun {v : W} (hv : H.IsUniversal v) ↦
      (hH.not_isStarGraph_iff_exists_clique_fin3 hv).mp hno.2
    have hbpG := fun {u : V} (hu : G.IsUniversal u) ↦
      hG.bypassVerts_eq_compl_singleton (u := u) hu
    have hbpH := fun {v : W} (hv : H.IsUniversal v) ↦
      hH.bypassVerts_eq_compl_singleton (u := v) hv
    have hmutG := hG.totalMutualVisibilityNumber_eq
    have hmutH := hH.totalMutualVisibilityNumber_eq
    have hconnG := hG.connected
    have hconnH := hH.connected
    obtain ⟨g₁, hg₁, _⟩ := hG
    obtain ⟨h₁, hh₁, _⟩ := hH
    obtain ⟨g₂, g₃, hg₂, hg₃, hg₂₃, hadj_g, _⟩ := hcliqG hg₁
    obtain ⟨h₂, h₃, hh₂, hh₃, hh₂₃, hadj_h, _⟩ := hcliqH hh₁
    obtain ⟨X, hX, hXcard⟩ :=
      Connected.exists_isTotalMutualVisibilitySet_ncard_eq (hconnG.boxProd hconnH)
    have hnu : ¬ IsBypassVertex G g₁ := by
      rw [← mem_bypassVerts_iff, hbpG hg₁]; simp
    have hnv : ¬ IsBypassVertex H h₁ := by
      rw [← mem_bypassVerts_iff, hbpH hh₁]; simp
    have hXsub : X ⊆ ({g₁}ᶜ : Set V) ×ˢ ({h₁}ᶜ : Set W) := by
      rintro ⟨g, h⟩ hp
      have hbp := hX.subset_bypassVerts hp
      rw [mem_bypassVerts_iff] at hbp
      refine ⟨fun hgg ↦ ?_, fun hhh ↦ ?_⟩
      · rw [Set.mem_singleton_iff] at hgg
        subst hgg
        exact not_isBypassVertex_boxProd_left hnu h hbp
      · rw [Set.mem_singleton_iff] at hhh
        subst hhh
        exact not_isBypassVertex_boxProd_right g hnv hbp
    let Q : Set (V × W) := ({g₂, g₃} : Set V) ×ˢ ({h₂, h₃} : Set W)
    have hQsub : Q ⊆ ({g₁}ᶜ : Set V) ×ˢ ({h₁}ᶜ : Set W) := by
      rintro ⟨g, h⟩ ⟨hg, hh⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg hh
      refine ⟨?_, ?_⟩
      · rcases hg with rfl | rfl <;> assumption
      · rcases hh with rfl | rfl <;> assumption
    have hQcard : Q.ncard = 4 := by
      rw [Set.ncard_prod, Set.ncard_pair hg₂₃, Set.ncard_pair hh₂₃]
    have hXQ : (X ∩ Q).ncard ≤ 2 := by
      let φ := boxProdPairCycleFourIso hadj_g hadj_h
      have hind : IsTotalMutualVisibilitySet ((G □ H).induce Q) (Subtype.val ⁻¹' X) :=
        IsConvexSet.isTotalMutualVisibilitySet_induce
          (isConvexSet_boxProd_pair hadj_g hadj_h) hX
      have hcyc : IsTotalMutualVisibilitySet (cycleGraph 4) (φ ⁻¹' (Subtype.val ⁻¹' X)) :=
        (Iso.isTotalMutualVisibilitySet_preimage_iff φ).mpr hind
      have hle2 : (φ ⁻¹' (Subtype.val ⁻¹' X)).ncard ≤ 2 :=
        hcyc.ncard_le_totalMutualVisibilityNumber.trans
          totalMutualVisibilityNumber_cycleGraph_four.le
      have hpre1 : (φ ⁻¹' (Subtype.val ⁻¹' X)).ncard = (Subtype.val ⁻¹' X : Set Q).ncard :=
        Set.ncard_preimage_of_injective_subset_range φ.injective
          (by rw [φ.surjective.range_eq]; exact Set.subset_univ _)
      have hpre2 : (Subtype.val ⁻¹' X : Set Q).ncard = (X ∩ Q).ncard := by
        rw [← Set.ncard_image_of_injective (Subtype.val ⁻¹' X) Subtype.val_injective]
        congr 1
        ext p
        simp [Set.inter_comm]
      linarith
    have hdiff : (X \ Q).ncard ≤ ((({g₁}ᶜ : Set V) ×ˢ ({h₁}ᶜ : Set W)) \ Q).ncard :=
      Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left hXsub)
    have hXsplit : (X ∩ Q).ncard + (X \ Q).ncard = X.ncard :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard X Q
    have hUsplit : (({g₁}ᶜ : Set V) ×ˢ ({h₁}ᶜ : Set W)).ncard =
        Q.ncard + ((({g₁}ᶜ : Set V) ×ˢ ({h₁}ᶜ : Set W)) \ Q).ncard := by
      rw [add_comm]
      exact (Set.ncard_sdiff_add_ncard_of_subset hQsub).symm
    have hUcard : (({g₁}ᶜ : Set V) ×ˢ ({h₁}ᶜ : Set W)).ncard =
        totalMutualVisibilityNumber G * totalMutualVisibilityNumber H := by
      rw [Set.ncard_prod, Set.ncard_compl, Set.ncard_compl, Set.ncard_singleton,
        Set.ncard_singleton, hmutG, hmutH]
    omega
  · rcases hstar with hGs | hHs
    · exact IsTree.totalMutualVisibilityNumber_boxProd (hG.isTree_iff_isStarGraph.mpr hGs)
        hG.three_le_ncard hH.connected
    · rw [Iso.totalMutualVisibilityNumber_eq (boxProdComm G H), mul_comm]
      exact IsTree.totalMutualVisibilityNumber_boxProd (hH.isTree_iff_isStarGraph.mpr hHs)
        hH.three_le_ncard hG.connected

end GeneralizedCompleteProducts

/-! ### 4. Bypass Over-Visible Supermultiplicativity -/

section OverVisible

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma isMutualVisible_overVisible_same_fst (hH : H.Connected)
    {S_G : Set V} {S_H : Set W} {u : V} {v : W} (huS : u ∉ S_G) (hvBP : IsBypassVertex H v)
    (hTotH : IsTotalMutualVisibilitySet H S_H) (g : V) (h h' : W) :
    (G □ H).IsMutualVisible (insert (u, v) (S_G ×ˢ S_H)) (g, h) (g, h') := by
  by_cases hgS : g ∈ S_G
  · obtain ⟨q, hqlen, hqint⟩ := hTotH (u := h) (v := h')
    refine ⟨q.boxProdRight G g, ?_, fun z hz hmem ↦ ?_⟩
    · rw [length_boxProdRight, hqlen, edist_boxProd, edist_self, zero_add]
    · obtain ⟨hz1, hzb⟩ := mem_internalVertices_boxProdRight g q hz
      rcases hmem with heq | hprod
      · have hgu : g = u := hz1.symm.trans (Prod.ext_iff.mp heq).1
        rw [hgu] at hgS
        exact huS hgS
      · exact hqint z.2 hzb hprod.2
  · by_cases hgu : g = u
    · subst hgu
      obtain ⟨q, hqlen, hqint⟩ :=
        ((Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex hH).mpr hvBP)
          (u := h) (v := h')
      refine ⟨q.boxProdRight G g, ?_, fun z hz hmem ↦ ?_⟩
      · rw [length_boxProdRight, hqlen, edist_boxProd, edist_self, zero_add]
      · obtain ⟨hz1, hzb⟩ := mem_internalVertices_boxProdRight g q hz
        rcases hmem with heq | hprod
        · exact hqint z.2 hzb (by simpa using congrArg Prod.snd heq)
        · exact huS (hz1 ▸ hprod.1)
    · obtain ⟨q, hqlen⟩ := (hH h h').exists_walk_length_eq_edist
      refine ⟨q.boxProdRight G g, ?_, fun z hz hmem ↦ ?_⟩
      · rw [length_boxProdRight, hqlen, edist_boxProd, edist_self, zero_add]
      · obtain ⟨hz1, _⟩ := mem_internalVertices_boxProdRight g q hz
        rcases hmem with heq | hprod
        · exact hgu (hz1.symm.trans (congrArg Prod.fst heq))
        · exact hgS (hz1 ▸ hprod.1)

private lemma isMutualVisible_overVisible_adj_left {I_G S_G : Set V} {S_H : Set W}
    {u : V} {v : W} (hIndG : G.IsIndepSet I_G) (hSubG : S_G ⊆ I_G) (huI : u ∈ I_G)
    {g g' : V} (hadj : G.Adj g g') {h h' : W} (q : H.Walk h h')
    (hqlen : (q.length : ℕ∞) = H.edist h h') :
    (G □ H).IsMutualVisible (insert (u, v) (S_G ×ˢ S_H)) (g, h) (g', h') := by
  by_cases hgI : g ∈ I_G
  · have hg'I : g' ∉ I_G := fun hmem ↦ hIndG hgI hmem hadj.ne hadj
    refine ⟨Walk.cons (boxProd_adj_left.mpr hadj) (q.boxProdRight G g'), ?_, fun z hz hmem ↦ ?_⟩
    · rw [Walk.length_cons, length_boxProdRight, Nat.cast_add, Nat.cast_one, add_comm,
        hqlen, edist_boxProd, edist_eq_one_iff_adj.mpr hadj]
    · have hz1 : z.1 = g' := by
        rcases mem_internalVertices_cons (boxProd_adj_left.mpr hadj) (q.boxProdRight G g') hz with
          rfl | hzq
        · rfl
        · exact (mem_internalVertices_boxProdRight g' q hzq).1
      rcases hmem with heq | hprod
      · exact hg'I (hz1 ▸ (congrArg Prod.fst heq).symm ▸ huI)
      · exact hg'I (hSubG (hz1 ▸ hprod.1))
  · refine ⟨(q.boxProdRight G g).concat (boxProd_adj_left.mpr hadj), ?_, fun z hz hmem ↦ ?_⟩
    · rw [Walk.length_concat, length_boxProdRight, Nat.cast_add, Nat.cast_one,
        hqlen, edist_boxProd, edist_eq_one_iff_adj.mpr hadj, add_comm]
    · have hz1 : z.1 = g := by
        rw [Walk.concat_eq_append] at hz
        rcases mem_internalVertices_append hz with hzq | rfl | hlast
        · exact (mem_internalVertices_boxProdRight g q hzq).1
        · rfl
        · simp at hlast
      rcases hmem with heq | hprod
      · exact hgI (hz1 ▸ (congrArg Prod.fst heq).symm ▸ huI)
      · exact hgI (hSubG (hz1 ▸ hprod.1))

private lemma isMutualVisible_overVisible_notMem_internal {S_G : Set V} {S_H : Set W}
    {u : V} {v : W} {g g' : V} {h h' : W} {p : G.Walk g g'}
    (hp_len : (p.length : ℕ∞) = G.edist g g')
    (hp_two : 2 ≤ p.length) (hp_int : ∀ a ∈ p.internalVertices, a ∉ S_G)
    (hu_nmem : u ∉ p.internalVertices) {q : H.Walk h h'}
    (hq_len : (q.length : ℕ∞) = H.edist h h') :
    (G □ H).IsMutualVisible (insert (u, v) (S_G ×ˢ S_H)) (g, h) (g', h') := by
  cases p with
  | nil => simp at hp_two
  | cons hadj p' =>
    next g₁ =>
    cases p' with
    | nil => simp at hp_two
    | cons hadj₂ p'' =>
      have heq_int : (Walk.cons hadj (Walk.cons hadj₂ p'')).internalVertices =
          g₁ :: (Walk.cons hadj₂ p'').internalVertices := by
        simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
        exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'')
      have hg₁_bad : g₁ ∉ S_G ∧ g₁ ≠ u := by
        have hmem : g₁ ∈ (Walk.cons hadj (Walk.cons hadj₂ p'')).internalVertices := by
          rw [heq_int]; exact List.mem_cons_self
        exact ⟨hp_int g₁ hmem, fun hgu ↦ hu_nmem (hgu ▸ hmem)⟩
      have hp'_bad : ∀ a ∈ (Walk.cons hadj₂ p'').internalVertices, a ∉ S_G ∧ a ≠ u := by
        intro a ha
        have hmem : a ∈ (Walk.cons hadj (Walk.cons hadj₂ p'')).internalVertices := by
          rw [heq_int]; exact List.mem_cons_of_mem _ ha
        exact ⟨hp_int a hmem, fun hau ↦ hu_nmem (hau ▸ hmem)⟩
      let w : (G □ H).Walk (g, h) (g', h') :=
        Walk.cons (boxProd_adj_left.mpr hadj)
          ((q.boxProdRight G g₁).append ((Walk.cons hadj₂ p'').boxProdLeft H h'))
      refine ⟨w, ?_, fun z hz hmem ↦ ?_⟩
      · dsimp only [w]
        rw [Walk.length_cons, Walk.length_append, length_boxProdRight, length_boxProdLeft]
        have hlen : q.length + (Walk.cons hadj₂ p'').length + 1 =
            (Walk.cons hadj (Walk.cons hadj₂ p'')).length + q.length := by
          simp [Walk.length_cons]; omega
        rw [hlen, Nat.cast_add, hp_len, hq_len, edist_boxProd]
      · have hz_bad : z.1 ∉ S_G ∧ z.1 ≠ u := by
          rcases mem_internalVertices_cons (boxProd_adj_left.mpr hadj) _ hz with rfl | happ
          · exact hg₁_bad
          · rcases mem_internalVertices_append happ with hzq | rfl | hzp
            · rw [(mem_internalVertices_boxProdRight g₁ q hzq).1]
              exact hg₁_bad
            · exact hg₁_bad
            · exact hp'_bad z.1 (mem_internalVertices_boxProdLeft (Walk.cons hadj₂ p'') h' hzp).1
        rcases hmem with heq | hprod
        · exact hz_bad.2 (congrArg Prod.fst heq)
        · exact hz_bad.1 hprod.1

/-- **Supermultiplicativity for bypass over-visible graphs.** If `G` and `H` are finite bypass
over-visible graphs, then
`totalMutualVisibilityNumber G * totalMutualVisibilityNumber H <
totalMutualVisibilityNumber (G □ H)`. -/
theorem IsBypassOverVisible.lt_totalMutualVisibilityNumber_boxProd [Finite V] [Finite W]
    (hG : IsBypassOverVisible G) (hH : IsBypassOverVisible H) :
    totalMutualVisibilityNumber G * totalMutualVisibilityNumber H <
      totalMutualVisibilityNumber (G □ H) := by
  classical
  obtain ⟨I_G, S_G, hIndG, hBPG, hSubG, hTotG, hCardG, u, huI, huS⟩ := hG.exists_mem_sdiff
  obtain ⟨I_H, S_H, hIndH, hBPH, hSubH, hTotH, hCardH, v, hvI, hvS⟩ := hH.exists_mem_sdiff
  have hGconn : G.Connected := hG.connected
  have hHconn : H.Connected := hH.connected
  have hvBP : IsBypassVertex H v := hBPH hvI
  let U : Set (V × W) := insert (u, v) (S_G ×ˢ S_H)
  have huv_nmem : (u, v) ∉ S_G ×ˢ S_H := fun h ↦ huS h.1
  have hU_tot : IsTotalMutualVisibilitySet (G □ H) U := by
    intro ⟨g, h⟩ ⟨g', h'⟩
    by_cases hg : g = g'
    · subst hg
      exact isMutualVisible_overVisible_same_fst hHconn huS hvBP hTotH g h h'
    · by_cases hh : h = h'
      · subst hh
        rw [← (boxProdComm G H).isMutualVisible_image_iff,
          boxProdComm_image_insert_prod u v S_G S_H]
        exact isMutualVisible_overVisible_same_fst hGconn hvS (hBPG huI) hTotG h g g'
      · obtain ⟨p, hp_len, hp_int⟩ := hTotG (u := g) (v := g')
        obtain ⟨q, hq_len, hq_int⟩ := hTotH (u := h) (v := h')
        cases p with
        | nil => exact (hg rfl).elim
        | cons hadj₁ p_tail =>
          cases p_tail with
          | nil =>
            exact isMutualVisible_overVisible_adj_left hIndG hSubG.subset huI hadj₁ q hq_len
          | cons hadj₂ p'' =>
            let p0 : G.Walk g g' := Walk.cons hadj₁ (Walk.cons hadj₂ p'')
            have hp0_len : (p0.length : ℕ∞) = G.edist g g' := hp_len
            have hp0_int : ∀ a ∈ p0.internalVertices, a ∉ S_G := hp_int
            have hp2 : 2 ≤ p0.length := by simp [p0]
            cases q with
            | nil => exact (hh rfl).elim
            | cons hbadj₁ q_tail =>
              cases q_tail with
              | nil =>
                rw [← (boxProdComm G H).isMutualVisible_image_iff,
                  boxProdComm_image_insert_prod u v S_G S_H]
                exact isMutualVisible_overVisible_adj_left hIndH hSubH.subset hvI hbadj₁ p0
                  hp0_len
              | cons hbadj₂ q'' =>
                let q0 : H.Walk h h' := Walk.cons hbadj₁ (Walk.cons hbadj₂ q'')
                have hq0_len : (q0.length : ℕ∞) = H.edist h h' := hq_len
                have hq0_int : ∀ b ∈ q0.internalVertices, b ∉ S_H := hq_int
                have hq2 : 2 ≤ q0.length := by simp [q0]
                by_cases hu_mem : u ∈ p0.internalVertices
                · by_cases hv_mem : v ∈ q0.internalVertices
                  · have hp_path : p0.IsPath := p0.isPath_of_length_eq_edist hp0_len
                    have hq_path : q0.IsPath := q0.isPath_of_length_eq_edist hq0_len
                    obtain ⟨hup, hug, hug'⟩ :=
                      mem_support_and_ne_of_mem_internalVertices_isPath hp_path hu_mem
                    obtain ⟨_, hvh, hvh'⟩ :=
                      mem_support_and_ne_of_mem_internalVertices_isPath hq_path hv_mem
                    let p₁₂ := p0.takeUntil u hup
                    let p₂ := p0.dropUntil u hup
                    have hp₁₂_nil : ¬ p₁₂.Nil := (Walk.nil_takeUntil p0 hup).not.mpr hug.symm
                    let p₁ := p₁₂.dropLast
                    let m := p₁₂.penultimate
                    have hadj_m : G.Adj m u := p₁₂.adj_penultimate hp₁₂_nil
                    have hmI : m ∉ I_G := fun hm ↦ hIndG hm huI hadj_m.ne hadj_m
                    have hm_bad : m ∉ S_G ∧ m ≠ u :=
                      ⟨fun hm ↦ hmI (hSubG.subset hm), fun hmu ↦ hmI (hmu ▸ huI)⟩
                    have hp_eq : p₁.append (Walk.cons hadj_m p₂) = p0 := by
                      rw [← Walk.concat_append, p₁₂.concat_dropLast hadj_m, Walk.take_spec]
                    have hp_nd : (p₁.support ++ (Walk.cons hadj_m p₂).support.tail).Nodup := by
                      have hsupp : p0.support =
                          p₁.support ++ (Walk.cons hadj_m p₂).support.tail := by
                        rw [← hp_eq, Walk.support_append]
                      exact hsupp ▸ hp_path.support_nodup
                    have hp₁_sub : ∀ a ∈ p₁.internalVertices, a ∉ S_G := by
                      intro a ha
                      refine hp0_int a (mem_internalVertices_of_mem_support_ne ?_ ?_ ?_)
                      · rw [← hp_eq, Walk.mem_support_append_iff]
                        exact Or.inl (mem_support_of_mem_internalVertices ha)
                      · exact (mem_support_and_ne_of_mem_internalVertices_isPath
                          (hp_eq ▸ hp_path |>.of_append_left) ha).2.1
                      · intro hag'
                        have hg'_tail : g' ∈ (Walk.cons hadj_m p₂).support.tail := by
                          simp only [Walk.support_cons, List.tail_cons]
                          exact p₂.end_mem_support
                        exact (List.disjoint_of_nodup_append hp_nd)
                          (mem_support_of_mem_internalVertices ha) (hag' ▸ hg'_tail)
                    have hp₂_sub : ∀ a ∈ (Walk.cons hadj_m p₂).internalVertices, a ∉ S_G := by
                      intro a ha
                      rcases mem_internalVertices_cons hadj_m p₂ ha with rfl | ha₂
                      · exact huS
                      · refine hp0_int a (mem_internalVertices_of_mem_support_ne ?_ ?_ ?_)
                        · rw [← hp_eq, Walk.mem_support_append_iff, Walk.support_cons]
                          exact Or.inr (List.mem_cons_of_mem _
                            (mem_support_of_mem_internalVertices ha₂))
                        · intro hag
                          have ha_tail : a ∈ (Walk.cons hadj_m p₂).support.tail := by
                            simp only [Walk.support_cons, List.tail_cons]
                            exact mem_support_of_mem_internalVertices ha₂
                          exact (List.disjoint_of_nodup_append hp_nd)
                            (hag ▸ p₁.start_mem_support) ha_tail
                        · exact (mem_support_and_ne_of_mem_internalVertices_isPath
                            (hp_eq ▸ hp_path |>.of_append_right |>.of_cons) ha₂).2.2
                    let w : (G □ H).Walk (g, h) (g', h') :=
                      (p₁.boxProdLeft H h).append
                        ((q0.boxProdRight G m).append ((Walk.cons hadj_m p₂).boxProdLeft H h'))
                    refine ⟨w, ?_, fun z hz hmem ↦ ?_⟩
                    · dsimp only [w]
                      rw [Walk.length_append, Walk.length_append, length_boxProdLeft,
                        length_boxProdRight, length_boxProdLeft]
                      have hlen_p : p₁.length + (Walk.cons hadj_m p₂).length = p0.length := by
                        rw [← Walk.length_append, hp_eq]
                      rw [← add_assoc, add_right_comm p₁.length q0.length, hlen_p, Nat.cast_add,
                        hp0_len, hq0_len, edist_boxProd]
                    · rcases mem_internalVertices_append hz with hzp₁ | rfl | hzq₂
                      · obtain ⟨hza, rfl⟩ := mem_internalVertices_boxProdLeft p₁ h hzp₁
                        rcases hmem with heq | hprod
                        · exact hvh (congrArg Prod.snd heq).symm
                        · exact hp₁_sub z.1 hza hprod.1
                      · rcases hmem with heq | hprod
                        · exact hm_bad.2 (congrArg Prod.fst heq)
                        · exact hm_bad.1 hprod.1
                      · rcases mem_internalVertices_append hzq₂ with hzq | rfl | hzp₂
                        · obtain ⟨hz1, _⟩ := mem_internalVertices_boxProdRight m q0 hzq
                          rcases hmem with heq | hprod
                          · exact hm_bad.2 (hz1.symm.trans (congrArg Prod.fst heq))
                          · exact hm_bad.1 (hz1 ▸ hprod.1)
                        · rcases hmem with heq | hprod
                          · exact hm_bad.2 (congrArg Prod.fst heq)
                          · exact hm_bad.1 hprod.1
                        · obtain ⟨hza, rfl⟩ :=
                            mem_internalVertices_boxProdLeft (Walk.cons hadj_m p₂) h' hzp₂
                          rcases hmem with heq | hprod
                          · exact hvh' (congrArg Prod.snd heq).symm
                          · exact hp₂_sub z.1 hza hprod.1
                  · rw [← (boxProdComm G H).isMutualVisible_image_iff,
                      boxProdComm_image_insert_prod u v S_G S_H]
                    exact isMutualVisible_overVisible_notMem_internal hq0_len hq2 hq0_int hv_mem
                      hp0_len
                · exact isMutualVisible_overVisible_notMem_internal hp0_len hp2 hp0_int hu_mem
                    hq0_len
  have hlt : totalMutualVisibilityNumber G * totalMutualVisibilityNumber H < U.ncard := by
    rw [Set.ncard_insert_of_notMem huv_nmem, Set.ncard_prod, hCardG, hCardH]
    omega
  exact hlt.trans_le hU_tot.ncard_le_totalMutualVisibilityNumber

end OverVisible

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Tree-product witness: `totalMutualVisibilityNumber (pathGraph 3 □ cycleGraph 4) = 4`. -/
theorem totalMutualVisibilityNumber_boxProd_pathGraph_three_cycleGraph_four :
    totalMutualVisibilityNumber (pathGraph 3 □ cycleGraph 4) = 4 := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  rw [IsTree.totalMutualVisibilityNumber_boxProd hT (by simp) hconn,
    totalMutualVisibilityNumber_cycleGraph_four,
    IsTree.totalMutualVisibilityNumber_eq_ncard_leafSet hT]
  have hleaf : (pathGraph 3).leafSet = ({0, 2} : Set (Fin 3)) := by
    ext v
    rw [mem_leafSet_iff_degree_eq_one]
    fin_cases v <;> decide
  rw [hleaf, Set.ncard_pair (by decide)]

/-- Generalized-complete equality witness (star × non-star):
`starGraph (0 : Fin 3) □ generalizedCompleteGraph ![2, 1]` attains the product bound `6`. -/
theorem totalMutualVisibilityNumber_boxProd_star_three_generalized_two_one :
    totalMutualVisibilityNumber (starGraph (0 : Fin 3) □ generalizedCompleteGraph ![2, 1]) =
        totalMutualVisibilityNumber (starGraph (0 : Fin 3)) *
          totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1]) ∧
      totalMutualVisibilityNumber (starGraph (0 : Fin 3) □
          generalizedCompleteGraph ![2, 1]) = 6 := by
  have hS : IsNontrivialGeneralizedCompleteGraph (starGraph (0 : Fin 3)) :=
    isNontrivialGeneralizedCompleteGraph_starGraph_fin3
  have hG : IsNontrivialGeneralizedCompleteGraph (generalizedCompleteGraph ![2, 1]) :=
    isNontrivialGeneralizedCompleteGraph_two_one
  have heq := (hS.totalMutualVisibilityNumber_boxProd_eq_iff hG).mpr
    (Or.inl (isStarGraph_starGraph 0))
  have hval : totalMutualVisibilityNumber (starGraph (0 : Fin 3)) *
      totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1]) = 6 := by
    rw [hS.totalMutualVisibilityNumber_eq, hG.totalMutualVisibilityNumber_eq, Nat.card_fin,
      Nat.card_sum, Nat.card_unique, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [Fin.sum_univ_two]
  exact ⟨heq, heq.trans hval⟩

/-- Generalized-complete strict-inequality witness (neither factor is a star):
`totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1] □ generalizedCompleteGraph ![2, 1]) <
totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1]) ^ 2`. -/
theorem strict_lt_totalMutualVisibilityNumber_boxProd_generalized_two_one :
    totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1] □
        generalizedCompleteGraph ![2, 1]) <
      totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1]) *
        totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1]) := by
  have hG : IsNontrivialGeneralizedCompleteGraph (generalizedCompleteGraph ![2, 1]) :=
    isNontrivialGeneralizedCompleteGraph_two_one
  have hle := (hG.totalMutualVisibilityNumber_boxProd_le hG).1
  have hne : totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1] □
      generalizedCompleteGraph ![2, 1]) ≠
      totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1]) *
        totalMutualVisibilityNumber (generalizedCompleteGraph ![2, 1]) :=
    mt (hG.totalMutualVisibilityNumber_boxProd_eq_iff hG).mp
      (not_or.mpr ⟨not_isStarGraph_generalizedCompleteGraph_two_one,
        not_isStarGraph_generalizedCompleteGraph_two_one⟩)
  exact lt_of_le_of_ne hle hne

/-- Concrete supermultiplicativity witness on `Fin 6`: there exists a bypass over-visible graph
`G : SimpleGraph (Fin 6)` with
`totalMutualVisibilityNumber G * totalMutualVisibilityNumber G <
totalMutualVisibilityNumber (G □ G)`. -/
theorem exists_strict_lt_totalMutualVisibilityNumber_boxProd_fin_six :
    ∃ G : SimpleGraph (Fin 6),
      totalMutualVisibilityNumber G * totalMutualVisibilityNumber G <
        totalMutualVisibilityNumber (G □ G) := by
  obtain ⟨G, hG⟩ := exists_isBypassOverVisible_fin_six
  exact ⟨G, hG.lt_totalMutualVisibilityNumber_boxProd hG⟩

end Witnesses

end PaperLib.SimpleGraph
