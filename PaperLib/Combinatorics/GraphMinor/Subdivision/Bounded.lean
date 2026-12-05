module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Induced
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Edge Subdivisions, Bounded Induced Subdivisions, and Small-Order Bridges

Develops elementary edge subdivisions, universal complete-graph bounds, exact small-order
characterizations, and concrete separation witnesses on top of
`PaperLib.Combinatorics.GraphMinor.Subdivision.Induced`:

1. **Elementary edge subdivisions (`SimpleGraph.subdivideEdge`)**: embedding `G` as an induced
   subdivision of `G.subdivideEdge s(u, v)` (`Adj.isInducedSubdivisionModelWith_subdivideEdge`,
   `Adj.isBoundedInducedSubdivision_subdivideEdge`, `Adj.isRelInducedSubdivision_subdivideEdge`),
   subdivision bound increment (`IsBoundedInducedSubdivision.subdivideEdge_add_one`), and
   preservation of `CliqueFree t` for `4 ≤ t` (`CliqueFree.subdivideEdge`).
2. **Exact bounds and universal `K_t` / `K₂` / `C₃` / `P₄` bridges**: exact characterizations at
   `⊥`, `q < 2`, `(1, 1)`, and self-relative `(H, H)`; universal finite-pattern containment in `K_t`
   for `2 ≤ p` (`IsBoundedInducedSubdivision.of_completeGraph_fin`,
   `IsBoundedInducedSubdivisionFree.completeGraph_fin_of_natCard_le`); `CliqueFree` bridges; exact
   induced-path and chordless-cycle equivalences for `K₂` and `C₃` (`cycleGraph n` for `n ≥ 3`,
   `IsAcyclic` exclusion, `pathGraph 4` bridges).
3. **Nontrivial witnesses**: positive and negative witnesses on `K₂`, `K₃`, `P₃`, `P₄`, `C₅`, `C₆`,
   `⊥` on `Fin 2` (sharpness of `2 ≤ p`), and `subdivideEdge` on `K₃`.

## Main declarations

- `SimpleGraph.Adj.isInducedSubdivisionModelWith_subdivideEdge`,
  `SimpleGraph.Adj.isInducedSubdivision_subdivideEdge`,
  `SimpleGraph.Adj.isBoundedInducedSubdivision_subdivideEdge`,
  `SimpleGraph.Adj.isRelInducedSubdivision_subdivideEdge`,
  `SimpleGraph.IsInducedSubdivisionFree.of_subdivideEdge`,
  `SimpleGraph.IsBoundedInducedSubdivision.subdivideEdge_add_one`,
  `SimpleGraph.IsBoundedInducedSubdivisionFree.of_subdivideEdge_add_one`,
  `SimpleGraph.CliqueFree.subdivideEdge`: elementary edge-subdivision properties.
- `SimpleGraph.isInducedSubdivisionWith_bot_iff`,
  `SimpleGraph.IsBoundedInducedSubdivision.isIndContained_of_lt_two`,
  `SimpleGraph.isBoundedInducedSubdivision_one_iff_isIndContained`,
  `SimpleGraph.isRelInducedSubdivision_self_iff_isIndContained`,
  `SimpleGraph.IsBoundedInducedSubdivisionFree.of_lt_of_ne_bot`,
  `SimpleGraph.IsBoundedInducedSubdivisionFree.of_lt_one`,
  `SimpleGraph.IsBoundedInducedSubdivisionFree.of_completeGraph`,
  `SimpleGraph.IsBoundedInducedSubdivision.of_completeGraph_fin`,
  `SimpleGraph.IsBoundedInducedSubdivisionFree.completeGraph_fin_of_natCard_le`,
  `SimpleGraph.CliqueFree.isRelInducedSubdivisionFree_completeGraph`,
  `SimpleGraph.CliqueFree.isBoundedInducedSubdivisionFree_completeGraph`,
  `SimpleGraph.isBoundedInducedSubdivision_completeGraph_of_not_cliqueFree`,
  `SimpleGraph.CliqueFree.isBoundedInducedSubdivisionFree_subdivideEdge`: exact bounds,
  `CliqueFree` bridges, and `K_t` containment.
- `SimpleGraph.isBoundedInducedSubdivision_completeGraph_fin2_iff_exists_isPath`,
  `SimpleGraph.isInducedSubdivision_cycleGraph_three_iff_exists_isCycle`,
  `SimpleGraph.isBoundedInducedSubdivision_cycleGraph_three_iff_exists_isCycle`,
  `SimpleGraph.isBoundedInducedSubdivision_cycleGraph_three_nat_iff_exists_isCycle`,
  `SimpleGraph.cycleGraph_isInducedSubdivision_cycleGraph_three`,
  `SimpleGraph.IsAcyclic.isInducedSubdivisionFree_cycleGraph_three`,
  `SimpleGraph.IsAcyclic.isInducedSubdivisionFree_completeGraph_fin3`,
  `SimpleGraph.pathGraph_four_embedding_imp_isBoundedInducedSubdivision`,
  `SimpleGraph.pathGraph_four_embedding_imp_isBoundedInducedSubdivision_self`: `K₂`, `C₃`, `Cₙ`,
  acyclic, and `P₄` bridges.
- `SimpleGraph.isBoundedInducedSubdivision_completeGraph_fin2_pathGraph_four`,
  `SimpleGraph.isBoundedInducedSubdivisionFree_completeGraph_fin2_completeGraph_three`,
  `SimpleGraph.not_isBoundedInducedSubdivision_bot_fin2_completeGraph_fin2`,
  `SimpleGraph.isBoundedInducedSubdivision_cycleGraph_three_cycleGraph_six`,
  `SimpleGraph.isInducedSubdivision_cycleGraph_three_cycleGraph_six`,
  `SimpleGraph.isInducedSubdivisionFree_completeGraph_fin3_pathGraph_four`,
  `SimpleGraph.isRelInducedSubdivision_completeGraph_fin3_pathGraph_three_cycleGraph_five`,
  `SimpleGraph.isRelInducedSubdivisionFree_completeGraph_fin3_cycleGraph_five`,
  `SimpleGraph.isInducedSubdivisionFree_pathGraph_three_completeGraph_fin3`,
  `SimpleGraph.isInducedSubdivision_pathGraph_three_subdivideEdge_completeGraph_fin3`: separation
  and sharpness witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 4. Elementary Edge Subdivisions (`subdivideEdge`) -/

section SubdivideEdge

variable {W V : Type*}

/-- For `u ~ v` in `G`, `Sum.inl` extends to an induced subdivision model of `G` in
`G.subdivideEdge s(u, v)` whenever `L` accepts `2` on `s(u, v)` and `1` elsewhere. -/
theorem Adj.isInducedSubdivisionModelWith_subdivideEdge {G : SimpleGraph V} {u v : V}
    {L : Sym2 V → ℕ → Prop} (hadj : G.Adj u v) (huv : L s(u, v) 2)
    (hne : ∀ ⦃x y : V⦄, G.Adj x y → s(x, y) ≠ s(u, v) → L s(x, y) 1) :
    IsInducedSubdivisionModelWith G (G.subdivideEdge s(u, v)) L Sum.inl := by
  classical
  let P : ∀ ⦃x y : V⦄, G.Adj x y → (G.subdivideEdge s(u, v)).Walk (Sum.inl x) (Sum.inl y) :=
    fun x y hxy ↦ if h : s(x, y) = s(u, v) then
      Walk.cons ((subdivideEdge_adj_inl_inr G s(u, v) x ()).mpr (h ▸ Sym2.mem_mk_left x y))
        (Walk.cons ((subdivideEdge_adj_inr_inl G s(u, v) () y).mpr (h ▸ Sym2.mem_mk_right x y))
          .nil)
    else Walk.cons ((subdivideEdge_adj_inl_inl G s(u, v) x y).mpr ⟨hxy, h⟩) .nil
  refine ⟨Sum.inl_injective, P, fun x y _ ↦ ?_, fun x y hxy ↦ ?_,
    fun _ _ hxy ↦ by dsimp [P]; split_ifs with h; exacts [by simpa [h] using huv, hne hxy h],
    fun _ _ _ w hw ↦ by
      dsimp [P] at hw; split_ifs at hw <;> simpa only [Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or,
        or_false, or_self] using hw,
    fun x₁ y₁ x₂ y₂ _ _ hne' z hz₁ hz₂ ↦ ?_, fun a b _ _ hadj_sub ↦ ?_⟩
  · dsimp [P]; by_cases h : s(x, y) = s(u, v)
    · rw [dite_eq_left (Sym2.eq_swap.trans h), dite_eq_left h]; simp [Walk.reverse_cons]
    · rw [dite_eq_right (fun e ↦ h (Sym2.eq_swap.trans e)), dite_eq_right h]; simp
  · dsimp [P]; split_ifs with h
    · refine Walk.IsPath.mk' ?_; have hne_xy : x ≠ y := fun he ↦ hadj.ne (by
        rw [he, Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl); simp [hne_xy]
    · exact Walk.IsPath.of_adj ((subdivideEdge_adj_inl_inl G s(u, v) x y).mpr ⟨hxy, h⟩)
  · dsimp [P] at hz₁ hz₂
    split_ifs at hz₁ with he₁ <;> split_ifs at hz₂ with he₂ <;>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz₁ hz₂
    · exact False.elim (hne' (he₁.trans he₂.symm))
    · rcases hz₁ with h | rfl | h; exacts [⟨.inl h, hz₂⟩,
        False.elim (by rcases hz₂ with h₂ | h₂ <;> cases h₂), ⟨.inr h, hz₂⟩]
    · rcases hz₂ with h | rfl | h; exacts [⟨hz₁, .inl h⟩,
        False.elim (by rcases hz₁ with h₁ | h₁ <;> cases h₁), ⟨hz₁, .inr h⟩]
    · exact ⟨hz₁, hz₂⟩
  · cases a with
    | inl x => cases b with
      | inl y =>
        obtain ⟨hxy, hnuv⟩ := (subdivideEdge_adj_inl_inl G s(u, v) x y).mp hadj_sub
        exact ⟨x, y, hxy, by dsimp [P]; rw [dite_eq_right hnuv]; simp⟩
      | inr p =>
        cases p; rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inl_inr G s(u, v) x ()).mp hadj_sub)
          with rfl | rfl
        exacts [⟨x, v, hadj, by dsimp [P]; rw [dite_eq_left rfl]; simp⟩,
          ⟨u, x, hadj, by dsimp [P]; rw [dite_eq_left rfl]; simp [Sym2.eq_swap]⟩]
    | inr p =>
      cases p; cases b with
      | inl y =>
        rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inr_inl G s(u, v) () y).mp hadj_sub)
          with rfl | rfl
        exacts [⟨y, v, hadj, by dsimp [P]; rw [dite_eq_left rfl]; simp [Sym2.eq_swap]⟩,
          ⟨u, y, hadj, by dsimp [P]; rw [dite_eq_left rfl]; simp⟩]
      | inr q => exact False.elim (subdivideEdge_adj_inr_inr G s(u, v) () q hadj_sub)

/-- Every graph `G` is an induced subdivision of the elementary subdivision of any of its edges. -/
theorem Adj.isInducedSubdivision_subdivideEdge {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    IsInducedSubdivision G (G.subdivideEdge s(u, v)) :=
  ⟨Sum.inl, hadj.isInducedSubdivisionModelWith_subdivideEdge trivial fun _ _ _ _ ↦ trivial⟩

/-- For `p ≤ 1` and `2 ≤ q`, `G` is a `(p, q)`-bounded induced subdivision of
`G.subdivideEdge s(u, v)`. -/
theorem Adj.isBoundedInducedSubdivision_subdivideEdge {G : SimpleGraph V} {u v : V} {p q : ℝ}
    (hadj : G.Adj u v) (hp : p ≤ 1) (hq : 2 ≤ q) :
    IsBoundedInducedSubdivision G (G.subdivideEdge s(u, v)) p q :=
  ⟨Sum.inl, hadj.isInducedSubdivisionModelWith_subdivideEdge
    ⟨hp.trans (by norm_num), by simpa using hq⟩
    fun _ _ _ _ ↦ ⟨by simpa using hp, by simpa using (by norm_num : (1 : ℝ) ≤ 2).trans hq⟩⟩

/-- For `u ~ v` outside `T.edgeSet`, `G` is a `T`-relative induced subdivision of
`G.subdivideEdge s(u, v)`. -/
theorem Adj.isRelInducedSubdivision_subdivideEdge {G T : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (hnot : s(u, v) ∉ T.edgeSet) :
    IsRelInducedSubdivision G T (G.subdivideEdge s(u, v)) :=
  ⟨Sum.inl, hadj.isInducedSubdivisionModelWith_subdivideEdge (fun hm ↦ absurd hm hnot)
    fun _ _ _ _ _ ↦ rfl⟩

/-- If `G.subdivideEdge s(u, v)` is `H`-induced-subdivision-free (`u ~ v`), then so is `G`. -/
theorem IsInducedSubdivisionFree.of_subdivideEdge {G : SimpleGraph V} {H : SimpleGraph W}
    {u v : V} (hfree : (G.subdivideEdge s(u, v)).IsInducedSubdivisionFree H) (hadj : G.Adj u v) :
    G.IsInducedSubdivisionFree H := fun h ↦ hfree (h.trans hadj.isInducedSubdivision_subdivideEdge)

/-- Subdividing an edge of `G` increases the upper bound of any bounded induced subdivision by at
most `1`. -/
theorem IsBoundedInducedSubdivision.subdivideEdge_add_one {H : SimpleGraph W} {G : SimpleGraph V}
    {p q : ℝ} (h : IsBoundedInducedSubdivision H G p q) {u v : V} (hadj : G.Adj u v) :
    IsBoundedInducedSubdivision H (G.subdivideEdge s(u, v)) p (q + 1) := by
  rcases h with ⟨f, hf⟩
  have hg : IsInducedSubdivisionModelWith G (G.subdivideEdge s(u, v))
      (fun e n ↦ (e = s(u, v) → n = 2) ∧ (e ≠ s(u, v) → n = 1)) Sum.inl :=
    hadj.isInducedSubdivisionModelWith_subdivideEdge
      ⟨fun _ ↦ rfl, fun hne ↦ absurd rfl hne⟩
      fun _ _ _ hne ↦ ⟨fun he ↦ absurd he hne, fun _ ↦ rfl⟩
  have h_all_one : ∀ ps : List (Sym2 V × ℕ), (∀ x ∈ ps, x.2 = 1) →
      (ps.map Prod.snd).sum = ps.length := fun ps hps ↦ by
    induction ps with
    | nil => simp
    | cons x xs ih =>
      simp [hps x List.mem_cons_self, ih fun y hy ↦ hps y (List.mem_cons_of_mem _ hy), add_comm]
  have h_bounds : ∀ ps : List (Sym2 V × ℕ), (ps.map Prod.fst).Nodup →
      (∀ x ∈ ps, (x.1 = s(u, v) → x.2 = 2) ∧ (x.1 ≠ s(u, v) → x.2 = 1)) →
      ps.length ≤ (ps.map Prod.snd).sum ∧ (ps.map Prod.snd).sum ≤ ps.length + 1 := by
    intro ps hnd' hmem'
    induction ps with
    | nil => simp
    | cons x rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      obtain ⟨h_eq, h_ne⟩ := hmem' x List.mem_cons_self
      obtain ⟨ih_lo, ih_hi⟩ := ih hnd'.2 fun y hy ↦ hmem' y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      by_cases hx : x.1 = s(u, v)
      · have hrest : (rest.map Prod.snd).sum = rest.length := h_all_one rest fun y hy ↦
          (hmem' y (List.mem_cons_of_mem _ hy)).2 fun he ↦
            hnd'.1 (List.mem_map.mpr ⟨y, hy, he.trans hx.symm⟩)
        rw [h_eq hx, hrest]; omega
      · rw [h_ne hx]; omega
  refine ⟨Sum.inl ∘ f, hf.comp_with_nodup hg
    fun _ _ _ k pairs _ ⟨hk_lo, hk_hi⟩ hlen hnd hmem ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h_bounds pairs hnd fun x hx ↦ (hmem x hx).2
  rw [hlen] at hlo hhi
  exact ⟨hk_lo.trans (by exact_mod_cast hlo), by
    have hhiR : ((pairs.map Prod.snd).sum : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hhi
    linarith⟩

/-- Contrapositive form of `SimpleGraph.IsBoundedInducedSubdivision.subdivideEdge_add_one`. -/
theorem IsBoundedInducedSubdivisionFree.of_subdivideEdge_add_one {G : SimpleGraph V}
    {H : SimpleGraph W} {p q : ℝ} {u v : V}
    (hfree : (G.subdivideEdge s(u, v)).IsBoundedInducedSubdivisionFree H p (q + 1))
    (hadj : G.Adj u v) : G.IsBoundedInducedSubdivisionFree H p q :=
  fun h ↦ hfree (h.subdivideEdge_add_one hadj)

/-- Subdividing an edge preserves `CliqueFree t` for every `4 ≤ t`. -/
theorem CliqueFree.subdivideEdge {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) (hG : G.CliqueFree t)
    (e : Sym2 V) : (G.subdivideEdge e).CliqueFree t := by
  classical
  intro s ⟨hcl, hcard⟩
  by_cases hinr : Sum.inr () ∈ s
  · induction e using Sym2.ind with | _ u v
    have hsub : s ⊆ ({Sum.inr (), Sum.inl u, Sum.inl v} : Finset (V ⊕ Unit)) := fun x hx ↦ by
      cases x with | inr p => cases p; simp | inl y =>
        rcases (by simpa using hcl hx hinr (by simp) : y = u ∨ y = v) with rfl | rfl <;> simp
    have hle : s.card ≤ 3 := (Finset.card_le_card hsub).trans Finset.card_le_three; omega
  · have hinl : ∀ x ∈ s, ∃ y : V, x = Sum.inl y := fun x hx ↦ match x with
      | .inl y => ⟨y, rfl⟩ | .inr p => by cases p; exact absurd hx hinr
    refine hG (s.preimage Sum.inl Sum.inl_injective.injOn) ⟨fun a ha b hb hab ↦ ?_, by
      rw [Finset.card_preimage, Finset.filter_true_of_mem fun x hx ↦
        (hinl x hx).elim fun y hy ↦ ⟨y, hy.symm⟩, hcard]⟩
    rw [Finset.mem_coe, Finset.mem_preimage] at ha hb
    exact ((subdivideEdge_adj_inl_inl G e a b).mp (hcl ha hb (fun h ↦ hab (Sum.inl.inj h)))).1

end SubdivideEdge

/-! ### 5. Exact Bounds, `CliqueFree`, `pathGraph`, and `cycleGraph` Bridges -/

section Bridges

variable {W V : Type*}

private lemma pos_length_of_ne {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (hne : u ≠ v) :
    1 ≤ w.length :=
  Nat.eq_zero_or_pos w.length |>.elim (fun h ↦ absurd (Walk.length_eq_zero_iff.mp h).eq hne) id

private lemma adj_of_walk_length_eq_one {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (hw : w.length = 1) : G.Adj u v := by
  cases w with | nil => simp at hw | cons hadj q =>
    simp only [Walk.length_cons, Nat.add_eq_right] at hw
    cases Walk.length_eq_zero_iff.mp hw; exact hadj

private lemma exists_adj_of_ne_bot {H : SimpleGraph W} (hH : H ≠ ⊥) : ∃ u v : W, H.Adj u v := by
  by_contra hnone; apply hH; ext u v; simpa using not_exists.mp (not_exists.mp hnone u) v

/-- Every constrained induced subdivision of `⊥` is an induced embedding `⊥ ⊴ G`. -/
theorem isInducedSubdivisionWith_bot_iff (G : SimpleGraph V) (L : Sym2 W → ℕ → Prop) :
    IsInducedSubdivisionWith (⊥ : SimpleGraph W) G L ↔ (⊥ : SimpleGraph W) ⊴ G :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨⟨⟨f, hf.injective⟩, fun {_ _} ↦
    ⟨fun h ↦ False.elim (hf.not_adj_of_not_adj (by simp) h), fun h ↦ False.elim h⟩⟩⟩,
   fun h ↦ h.isInducedSubdivisionWith fun {_ _} hadj ↦ False.elim hadj⟩

/-- Any `(p, q)`-bounded induced subdivision with upper bound `q < 2` yields `H ⊴ G`. -/
theorem IsBoundedInducedSubdivision.isIndContained_of_lt_two {H : SimpleGraph W}
    {G : SimpleGraph V} {p q : ℝ} (h : IsBoundedInducedSubdivision H G p q) (hq : q < 2) :
    H ⊴ G := by
  rcases h with ⟨f, hf⟩; have hfc := hf; rcases hf with ⟨hinj, P, _, _, hlen, _, _, _⟩
  refine ⟨⟨⟨f, hinj⟩, fun {u v} ↦ ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩⟩⟩
  · by_contra hnot; exact hfc.not_adj_of_not_adj hnot hG
  · have hlt : (P hH).length < 2 := by exact_mod_cast (hlen hH).2.trans_lt hq
    have hpos := pos_length_of_ne (P hH) (hinj.ne hH.ne)
    exact adj_of_walk_length_eq_one (P hH) (by omega)

/-- `(1, 1)`-bounded induced subdivisions coincide with induced subgraph containment `H ⊴ G`. -/
theorem isBoundedInducedSubdivision_one_iff_isIndContained (H : SimpleGraph W)
    (G : SimpleGraph V) : IsBoundedInducedSubdivision H G 1 1 ↔ H ⊴ G :=
  ⟨fun h ↦ h.isIndContained_of_lt_two (by norm_num),
    fun h ↦ h.isBoundedInducedSubdivision le_rfl le_rfl⟩

/-- Self-relative induced subdivisions `IsRelInducedSubdivision H H G` coincide with `H ⊴ G`. -/
theorem isRelInducedSubdivision_self_iff_isIndContained (H : SimpleGraph W) (G : SimpleGraph V) :
    IsRelInducedSubdivision H H G ↔ H ⊴ G := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, IsIndContained.isRelInducedSubdivision⟩
  have hfc := hf; rcases hf with ⟨hinj, P, _, _, hlen, _, _, _⟩
  refine ⟨⟨⟨f, hinj⟩, fun {u v} ↦ ⟨fun hG ↦ ?_, fun hH ↦
    adj_of_walk_length_eq_one (P hH) (hlen hH hH)⟩⟩⟩
  by_contra hnot; exact hfc.not_adj_of_not_adj hnot hG

/-- If `H ≠ ⊥` and `q < p`, then `G` has no `(p, q)`-bounded induced subdivision of `H`. -/
theorem IsBoundedInducedSubdivisionFree.of_lt_of_ne_bot {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : ℝ} (hH : H ≠ ⊥) (hqp : q < p) : G.IsBoundedInducedSubdivisionFree H p q := by
  rintro ⟨_, _, P, _, _, hlen, _⟩; obtain ⟨_, _, hadj⟩ := exists_adj_of_ne_bot hH
  linarith [(hlen hadj).1, (hlen hadj).2]

/-- If `H ≠ ⊥` and `q < 1`, then `G` has no `(p, q)`-bounded induced subdivision of `H`. -/
theorem IsBoundedInducedSubdivisionFree.of_lt_one {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : ℝ} (hH : H ≠ ⊥) (hq : q < 1) : G.IsBoundedInducedSubdivisionFree H p q := by
  rintro ⟨f, hinj, P, _, _, hlen, _⟩; obtain ⟨_, _, hadj⟩ := exists_adj_of_ne_bot hH
  have h1 : (1 : ℝ) ≤ ((P hadj).length : ℝ) := by
    exact_mod_cast pos_length_of_ne (P hadj) (hinj.ne hadj.ne)
  linarith [(hlen hadj).2]

/-- Complete graphs exclude `(p, q)`-bounded induced subdivisions of any `H ≠ ⊥` for `2 ≤ p`. -/
theorem IsBoundedInducedSubdivisionFree.of_completeGraph {H : SimpleGraph W} {p q : ℝ}
    (hH : H ≠ ⊥) (hp : 2 ≤ p) : (completeGraph V).IsBoundedInducedSubdivisionFree H p q := by
  rintro ⟨f, hf⟩; obtain ⟨u, v, hadj⟩ := exists_adj_of_ne_bot hH
  exact hf.not_adj_of_two_le_length hadj (fun _ hn ↦ by exact_mod_cast hp.trans hn.1)
    ((completeGraph_eq_top (V := V)).symm ▸ (top_adj (f u) (f v)).mpr (hf.injective.ne hadj.ne))

/-- Any `(p, q)`-bounded induced subdivision of `completeGraph (Fin t)` (`2 ≤ p`) contains every
finite pattern `H` on at most `t` vertices as a `(p, q)`-bounded induced subdivision. -/
theorem IsBoundedInducedSubdivision.of_completeGraph_fin [Finite W] {H : SimpleGraph W}
    {G : SimpleGraph V} {t : ℕ} {p q : ℝ}
    (h : IsBoundedInducedSubdivision (completeGraph (Fin t)) G p q) (ht : Nat.card W ≤ t)
    (hp : 2 ≤ p) : IsBoundedInducedSubdivision H G p q := by
  let e : W → Fin t := Fin.castLE ht ∘ Finite.equivFin W
  have he : Function.Injective e := (Fin.castLE_injective ht).comp (Finite.equivFin W).injective
  exact h.of_copy ⟨⟨e, fun hadj ↦ he.ne hadj.ne⟩, he⟩ hp

/-- If `G` excludes `(p, q)`-bounded induced subdivisions of a finite pattern `H` on at most `t`
vertices (`2 ≤ p`), then `G` excludes `(p, q)`-bounded induced subdivisions of
`completeGraph (Fin t)`. -/
theorem IsBoundedInducedSubdivisionFree.completeGraph_fin_of_natCard_le [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ} {p q : ℝ}
    (h : G.IsBoundedInducedSubdivisionFree H p q) (ht : Nat.card W ≤ t) (hp : 2 ≤ p) :
    G.IsBoundedInducedSubdivisionFree (completeGraph (Fin t)) p q :=
  fun hK ↦ h (hK.of_completeGraph_fin ht hp)

/-- `CliqueFree t` excludes `completeGraph (Fin t)`-relative induced subdivisions of
`completeGraph (Fin t)`. -/
theorem CliqueFree.isRelInducedSubdivisionFree_completeGraph {G : SimpleGraph V} {t : ℕ}
    (hG : G.CliqueFree t) :
    G.IsRelInducedSubdivisionFree (completeGraph (Fin t)) (completeGraph (Fin t)) := by
  rw [isRelInducedSubdivisionFree_iff, isRelInducedSubdivision_self_iff_isIndContained,
    top_isIndContained_iff_top_isContained, ← not_cliqueFree_iff_top_isContained]
  exact not_not.mpr hG

/-- `CliqueFree t` excludes `(p, q)`-bounded induced subdivisions of `completeGraph (Fin t)`
for `q < 2`. -/
theorem CliqueFree.isBoundedInducedSubdivisionFree_completeGraph {G : SimpleGraph V} {t : ℕ}
    {p q : ℝ} (hG : G.CliqueFree t) (hq : q < 2) :
    G.IsBoundedInducedSubdivisionFree (completeGraph (Fin t)) p q :=
  fun h ↦ hG.free_top_fin ((h.isIndContained_of_lt_two hq).isContained)

/-- Non-`CliqueFree t` graphs contain `(p, q)`-bounded induced subdivisions of
`completeGraph (Fin t)` whenever `p ≤ 1 ≤ q`. -/
theorem isBoundedInducedSubdivision_completeGraph_of_not_cliqueFree {G : SimpleGraph V} {t : ℕ}
    {p q : ℝ} (hG : ¬ G.CliqueFree t) (hp : p ≤ 1) (hq : 1 ≤ q) :
    IsBoundedInducedSubdivision (completeGraph (Fin t)) G p q :=
  (top_isIndContained_iff_top_isContained.mpr
    ((not_cliqueFree_iff_top_isContained t).mp hG)).isBoundedInducedSubdivision hp hq

/-- `CliqueFree t` (`4 ≤ t`) persists under edge subdivision, excluding `(p, q)`-bounded induced
subdivisions of `completeGraph (Fin t)` for `q < 2`. -/
theorem CliqueFree.isBoundedInducedSubdivisionFree_subdivideEdge {G : SimpleGraph V} {t : ℕ}
    {p q : ℝ} (ht : 4 ≤ t) (hG : G.CliqueFree t) (hq : q < 2) (e : Sym2 V) :
    (G.subdivideEdge e).IsBoundedInducedSubdivisionFree (completeGraph (Fin t)) p q :=
  (hG.subdivideEdge ht e).isBoundedInducedSubdivisionFree_completeGraph hq

/-- `(p, q)`-bounded induced subdivisions of `K₂` (`completeGraph (Fin 2)`) in `G` are exact
induced paths in `G` of length in `[1, ∞) ∩ [p, q]`. -/
theorem isBoundedInducedSubdivision_completeGraph_fin2_iff_exists_isPath
    {G : SimpleGraph V} {p q : ℝ} : IsBoundedInducedSubdivision (completeGraph (Fin 2)) G p q ↔
      ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ 1 ≤ w.length ∧ p ≤ (w.length : ℝ) ∧
        (w.length : ℝ) ≤ q ∧
        ∀ ⦃x y : V⦄, x ∈ w.support → y ∈ w.support → G.Adj x y → s(x, y) ∈ w.edges := by
  constructor
  · rintro ⟨f, hinj, P, hsymm, hpath, hlen, _, _, hind⟩
    have h01 : (completeGraph (Fin 2)).Adj 0 1 := by decide
    refine ⟨f 0, f 1, P h01, hpath h01, pos_length_of_ne (P h01) (hinj.ne h01.ne),
      (hlen h01).1, (hlen h01).2, fun x y hx hy hadjG ↦ ?_⟩
    obtain ⟨a, b, hab, hmem⟩ := hind (.inr ⟨0, 1, h01, hx⟩) (.inr ⟨0, 1, h01, hy⟩) hadjG
    fin_cases a <;> fin_cases b; exacts [absurd rfl hab.ne, hmem,
      by rwa [hsymm h01, Walk.edges_reverse, List.mem_reverse] at hmem, absurd rfl hab.ne]
  · rintro ⟨u, v, w, hw_path, hw_pos, hp, hq, hind⟩
    have huv : u ≠ v := by rintro rfl; cases Walk.isPath_iff_nil.mp hw_path; simp at hw_pos
    let f : Fin 2 → V := fun | 0 => u | 1 => v
    let P : ∀ ⦃a b : Fin 2⦄, (completeGraph (Fin 2)).Adj a b → G.Walk (f a) (f b) := fun a b h ↦
      match a, b with
      | 0, 1 => w
      | 1, 0 => w.reverse
      | 0, 0 => False.elim (h.ne rfl)
      | 1, 1 => False.elim (h.ne rfl)
    refine ⟨f, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [f] at hij
        exacts [rfl, absurd hij huv, absurd hij.symm huv, rfl],
      P, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [P] at h ⊢,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp only [P] at h ⊢ <;>
        first | exact absurd rfl h.ne | exact hw_path | exact hw_path.reverse,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp only [P] at h ⊢ <;>
        first | exact absurd rfl h.ne | exact ⟨hp, hq⟩ |
          exact by simpa [Walk.length_reverse] using ⟨hp, hq⟩,
      fun a b h k _ ↦ by fin_cases a <;> fin_cases b <;> fin_cases k <;> simp at h ⊢,
      fun a₁ b₁ a₂ b₂ _ _ _ ↦ by exfalso; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;>
        fin_cases b₂ <;> simp_all [Sym2.eq_swap], fun x y hx hy hadjG ↦ ?_⟩
    have mem_w : ∀ z, (z ∈ Set.range f ∨ ∃ a b, ∃ h : (completeGraph (Fin 2)).Adj a b,
        z ∈ (P h).support) → z ∈ w.support := fun z hz ↦ hz.elim
      (fun ⟨k, hk⟩ ↦ hk ▸ by fin_cases k <;> [exact w.start_mem_support; exact w.end_mem_support])
      fun ⟨a, b, hab, hz'⟩ ↦ by
        fin_cases a <;> fin_cases b <;>
          simp only [P, Walk.support_reverse, List.mem_reverse] at hab hz'
        exacts [absurd rfl hab.ne, hz', hz', absurd rfl hab.ne]
    exact ⟨0, 1, by decide, hind (mem_w x hx) (mem_w y hy) hadjG⟩

private lemma mem_support_tail_of_isPath {G : SimpleGraph V} {a b z : V} {p : G.Walk a b}
    (hp : p.IsPath) (hz : z ∈ p.support.tail) : z ∈ p.support ∧ z ≠ a := by
  cases p with | nil => simp at hz | cons _ q =>
    rw [Walk.support_cons, List.tail_cons] at hz; rw [Walk.cons_isPath_iff] at hp
    exact ⟨List.mem_cons_of_mem _ hz, fun hza ↦ hp.2 (hza ▸ hz)⟩

private lemma isInducedSubdivisionWith_cycleGraph_three_of_isCycle {G : SimpleGraph V}
    {L : Sym2 (Fin 3) → ℕ → Prop} {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    (hind : ∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges)
    {l₁ l₂ l₃ : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hlen : c.length = l₁ + l₂ + l₃)
    (hL₁ : L s(0, 1) l₁) (hL₂ : L s(1, 2) l₂) (hL₃ : L s(2, 0) l₃) :
    IsInducedSubdivisionWith (cycleGraph 3) G L := by
  let f : Fin 3 → V := fun | 0 => v | 1 => c.getVert l₁ | 2 => c.getVert (l₁ + l₂)
  let idx : Fin 3 → ℕ := fun | 0 => 0 | 1 => l₁ | 2 => l₁ + l₂
  have hidx : ∀ k : Fin 3, idx k ≤ c.length - 1 := fun k ↦ by fin_cases k <;> simp [idx] <;> omega
  have hf_get : ∀ k, f k = c.getVert (idx k) :=
    fun k ↦ by fin_cases k <;> simp [f, idx, c.getVert_zero]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have h := hc.getVert_injOn' (by simpa [Set.mem_ofPred_eq] using hidx i)
      (by simpa [Set.mem_ofPred_eq] using hidx j) ((hf_get i).symm.trans (hij.trans (hf_get j)))
    fin_cases i <;> fin_cases j <;> dsimp only [idx] at h <;> first | rfl | omega
  let p₀₁ : G.Walk (f 0) (f 1) := c.take l₁
  let p₁₂ : G.Walk (f 1) (f 2) := ((c.drop l₁).take l₂).copy rfl (Walk.drop_getVert c l₁ l₂)
  let p₂₀ : G.Walk (f 2) (f 0) := c.drop (l₁ + l₂)
  have hp₀₁_len : p₀₁.length = l₁ := by simp [p₀₁, Nat.min_eq_left (by omega : l₁ ≤ c.length)]
  have hp₁₂_len : p₁₂.length = l₂ := by simp [p₁₂, Nat.min_eq_left (by omega : l₂ ≤ c.length - l₁)]
  have hp₂₀_len : p₂₀.length = l₃ := by simp [p₂₀, hlen]
  have hmem₀₁ : ∀ z ∈ p₀₁.support, ∃ i ≤ l₁, c.getVert i = z := fun z hz ↦ by
    obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [hp₀₁_len] at hle; rw [Walk.take_getVert, Nat.min_eq_right hle] at hi; exact ⟨i, hle, hi⟩
  have hmem₁₂ : ∀ z ∈ p₁₂.support, ∃ i, l₁ ≤ i ∧ i ≤ l₁ + l₂ ∧ c.getVert i = z := fun z hz ↦ by
    rw [Walk.support_copy] at hz; obtain ⟨j, hj, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hle' : j ≤ l₂ := by simpa [Nat.min_eq_left (by omega : l₂ ≤ c.length - l₁)] using hle
    rw [Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right hle'] at hj
    exact ⟨l₁ + j, by omega, by omega, hj⟩
  have hmem₂₀ : ∀ z ∈ p₂₀.support, ∃ i, l₁ + l₂ ≤ i ∧ i ≤ c.length ∧ c.getVert i = z :=
    fun z hz ↦ by
      obtain ⟨k, hk, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      rw [Walk.drop_getVert] at hk; exact ⟨l₁ + l₂ + k, by omega, by omega, hk⟩
  have hget_eq : ∀ {i j : ℕ}, i ≤ c.length → j ≤ c.length → c.getVert i = c.getVert j →
      i = j ∨ (i = 0 ∧ j = c.length) ∨ (i = c.length ∧ j = 0) := fun {i j} hi hj hij ↦ by
    have h3 := hc.three_le_length
    by_cases hi' : i = c.length
    · subst hi'; rw [Walk.getVert_length] at hij
      exact ((hc.getVert_endpoint_iff hj).mp hij.symm).elim
        (fun e ↦ .inr (.inr ⟨rfl, e⟩)) (fun e ↦ .inl e.symm)
    · by_cases hj' : j = c.length
      · subst hj'; rw [Walk.getVert_length] at hij
        exact ((hc.getVert_endpoint_iff hi).mp hij).elim (fun e ↦ .inr (.inl ⟨e, rfl⟩)) .inl
      · exact .inl (hc.getVert_injOn' (by simpa [Set.mem_ofPred_eq] using by omega)
          (by simpa [Set.mem_ofPred_eq] using by omega) hij)
  let P : ∀ ⦃a b : Fin 3⦄, (cycleGraph 3).Adj a b → G.Walk (f a) (f b) := fun a b hab ↦
    match a, b with
    | 0, 1 => p₀₁
    | 1, 0 => p₀₁.reverse
    | 1, 2 => p₁₂
    | 2, 1 => p₁₂.reverse
    | 2, 0 => p₂₀
    | 0, 2 => p₂₀.reverse
    | 0, 0 => False.elim (hab.ne rfl)
    | 1, 1 => False.elim (hab.ne rfl)
    | 2, 2 => False.elim (hab.ne rfl)
  have mem_seg : ∀ ⦃a b : Fin 3⦄ (h : (cycleGraph 3).Adj a b) {z : V}, z ∈ (P h).support →
      (s(a, b) = s(0, 1) ∧ z ∈ p₀₁.support) ∨ (s(a, b) = s(1, 2) ∧ z ∈ p₁₂.support) ∨
        (s(a, b) = s(2, 0) ∧ z ∈ p₂₀.support) := fun a b h z hz ↦ by
    fin_cases a <;> fin_cases b <;> simp only [P, Walk.support_reverse, List.mem_reverse] at h hz
    exacts [absurd rfl h.ne, .inl ⟨rfl, hz⟩, .inr (.inr ⟨Sym2.eq_swap, hz⟩),
      .inl ⟨Sym2.eq_swap, hz⟩, absurd rfl h.ne, .inr (.inl ⟨rfl, hz⟩),
      .inr (.inr ⟨rfl, hz⟩), .inr (.inl ⟨Sym2.eq_swap, hz⟩), absurd rfl h.ne]
  have d01_12 : ∀ z ∈ p₀₁.support, z ∈ p₁₂.support → z = f 1 := fun z ha hb ↦ by
    obtain ⟨i, _, hie⟩ := hmem₀₁ z ha; obtain ⟨j, _, _, hje⟩ := hmem₁₂ z hb
    rcases hget_eq (by omega) (by omega) (hie.trans hje.symm) with rfl | ⟨_, _⟩ | ⟨_, _⟩
    exacts [by rw [show i = l₁ by omega] at hie; exact hie.symm, by omega, by omega]
  have d12_20 : ∀ z ∈ p₁₂.support, z ∈ p₂₀.support → z = f 2 := fun z ha hb ↦ by
    obtain ⟨i, _, _, hie⟩ := hmem₁₂ z ha; obtain ⟨j, _, hj2, hje⟩ := hmem₂₀ z hb
    rcases hget_eq (by omega) hj2 (hie.trans hje.symm) with rfl | ⟨_, _⟩ | ⟨_, _⟩
    exacts [by rw [show i = l₁ + l₂ by omega] at hie; exact hie.symm, by omega, by omega]
  have d20_01 : ∀ z ∈ p₂₀.support, z ∈ p₀₁.support → z = f 0 := fun z ha hb ↦ by
    obtain ⟨i, _, hi2, hie⟩ := hmem₂₀ z ha; obtain ⟨j, _, hje⟩ := hmem₀₁ z hb
    rcases hget_eq hi2 (by omega) (hie.trans hje.symm) with _ | ⟨_, _⟩ | ⟨hi_eq, _⟩
    exacts [by omega, by omega, by rw [← hie, hi_eq, Walk.getVert_length]]
  refine ⟨f, hf_inj, P, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp only [P] at hab ⊢ <;> first
      | exact absurd rfl hab.ne | exact hc.isPath_take (by omega)
      | exact (hc.isPath_take (by omega)).reverse | exact hc.isPath_drop (by omega)
      | exact (hc.isPath_drop (by omega)).reverse
      | exact (Walk.isPath_copy _ _ _).mpr ((hc.isPath_drop (by omega)).take l₂)
      | exact ((Walk.isPath_copy _ _ _).mpr ((hc.isPath_drop (by omega)).take l₂)).reverse,
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp only [P, Walk.length_reverse] at hab ⊢
      exacts [absurd rfl hab.ne, by rw [hp₀₁_len]; exact hL₁,
        by rw [hp₂₀_len, Sym2.eq_swap]; exact hL₃, by rw [hp₀₁_len, Sym2.eq_swap]; exact hL₁,
        absurd rfl hab.ne, by rw [hp₁₂_len]; exact hL₂, by rw [hp₂₀_len]; exact hL₃,
        by rw [hp₁₂_len, Sym2.eq_swap]; exact hL₂, absurd rfl hab.ne],
    ?_, ?_, ?_⟩
  · intro a b hab k hk; rw [hf_get k] at hk; have hkl := hidx k; have h3 := hc.three_le_length
    have es : ∀ {c d : Fin 3}, s(a, b) = s(c, d) → k = c ∨ k = d → k = a ∨ k = b :=
      fun hs hkd ↦ (Sym2.eq_iff.mp hs).elim (fun ⟨rfl, rfl⟩ ↦ hkd) (fun ⟨rfl, rfl⟩ ↦ hkd.symm)
    rcases mem_seg hab hk with ⟨hs, hz⟩ | ⟨hs, hz⟩ | ⟨hs, hz⟩
    · refine es hs ?_; obtain ⟨i, _, hie⟩ := hmem₀₁ _ hz
      rcases hget_eq (by omega) (by omega) hie with hi | ⟨_, _⟩ | ⟨_, _⟩ <;> [skip; omega; omega]
      fin_cases k <;> dsimp only [idx] at hi <;> first | exact .inl rfl | exact .inr rfl | omega
    · refine es hs ?_; obtain ⟨i, _, _, hie⟩ := hmem₁₂ _ hz
      rcases hget_eq (by omega) (by omega) hie with hi | ⟨_, _⟩ | ⟨_, _⟩ <;> [skip; omega; omega]
      fin_cases k <;> dsimp only [idx] at hi <;> first | omega | exact .inl rfl | exact .inr rfl
    · refine es hs ?_; obtain ⟨i, _, hi2, hie⟩ := hmem₂₀ _ hz
      rcases hget_eq hi2 (by omega) hie with hi | ⟨_, _⟩ | ⟨_, hk0⟩
      · fin_cases k <;> dsimp only [idx] at hi <;> first | omega | exact .inl rfl
      · omega
      · fin_cases k <;> dsimp only [idx] at hk0 <;> first | exact .inr rfl | omega
  · intro a₁ b₁ a₂ b₂ h₁ h₂ hne z hz₁ hz₂
    have ee : ∀ {a b c d : Fin 3}, s(a, b) = s(c, d) → z = f c ∨ z = f d → z = f a ∨ z = f b :=
      fun hs hcd ↦ (Sym2.eq_iff.mp hs).elim (fun ⟨rfl, rfl⟩ ↦ hcd) (fun ⟨rfl, rfl⟩ ↦ hcd.symm)
    rcases mem_seg h₁ hz₁ with ⟨hs₁, hz₁'⟩ | ⟨hs₁, hz₁'⟩ | ⟨hs₁, hz₁'⟩ <;>
      rcases mem_seg h₂ hz₂ with ⟨hs₂, hz₂'⟩ | ⟨hs₂, hz₂'⟩ | ⟨hs₂, hz₂'⟩
    exacts [absurd (hs₁.trans hs₂.symm) hne,
      ⟨ee hs₁ (.inr (d01_12 z hz₁' hz₂')), ee hs₂ (.inl (d01_12 z hz₁' hz₂'))⟩,
      ⟨ee hs₁ (.inl (d20_01 z hz₂' hz₁')), ee hs₂ (.inr (d20_01 z hz₂' hz₁'))⟩,
      ⟨ee hs₁ (.inl (d01_12 z hz₂' hz₁')), ee hs₂ (.inr (d01_12 z hz₂' hz₁'))⟩,
      absurd (hs₁.trans hs₂.symm) hne,
      ⟨ee hs₁ (.inr (d12_20 z hz₁' hz₂')), ee hs₂ (.inl (d12_20 z hz₁' hz₂'))⟩,
      ⟨ee hs₁ (.inr (d20_01 z hz₁' hz₂')), ee hs₂ (.inl (d20_01 z hz₁' hz₂'))⟩,
      ⟨ee hs₁ (.inl (d12_20 z hz₂' hz₁')), ee hs₂ (.inr (d12_20 z hz₂' hz₁'))⟩,
      absurd (hs₁.trans hs₂.symm) hne]
  · intro x y hx hy hadjG
    have in_c : ∀ z, (z ∈ Set.range f ∨ ∃ a b, ∃ h : (cycleGraph 3).Adj a b, z ∈ (P h).support) →
        z ∈ c.support := fun z hz ↦ by
      rcases hz with ⟨k, rfl⟩ | ⟨a, b, hab, hz⟩
      · rw [hf_get k]; exact c.getVert_mem_support (idx k)
      rcases mem_seg hab hz with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨i, _, rfl⟩ := hmem₀₁ z h; exact c.getVert_mem_support i
      · obtain ⟨i, _, _, rfl⟩ := hmem₁₂ z h; exact c.getVert_mem_support i
      · obtain ⟨i, _, _, rfl⟩ := hmem₂₀ z h; exact c.getVert_mem_support i
    have hed := hind (in_c x hx) (in_c y hy) hadjG
    have hedges : c.edges = p₀₁.edges ++ p₁₂.edges ++ p₂₀.edges := by
      simp [p₀₁, p₁₂, p₂₀, Walk.edges_take, Walk.edges_drop, Walk.edges_copy, List.append_assoc]
    rw [hedges, List.mem_append, List.mem_append] at hed; rcases hed with (h | h) | h
    exacts [⟨0, 1, by decide, h⟩, ⟨1, 2, by decide, h⟩, ⟨2, 0, by decide, h⟩]

private lemma exists_isCycle_of_cycleGraph_three_model {G : SimpleGraph V}
    {L : Sym2 (Fin 3) → ℕ → Prop} {f : Fin 3 → V}
    (hf : IsInducedSubdivisionModelWith (cycleGraph 3) G L f) :
    ∃ (v : V) (c : G.Walk v v) (l₁ l₂ l₃ : ℕ), c.IsCycle ∧ 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ 1 ≤ l₃ ∧
      L s(0, 1) l₁ ∧ L s(1, 2) l₂ ∧ L s(2, 0) l₃ ∧ c.length = l₁ + l₂ + l₃ ∧
      ∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges := by
  rcases hf with ⟨hinj, P, hsymm, hpath, hlen, _, hdisj, hind⟩
  have h01 : (cycleGraph 3).Adj 0 1 := by decide
  have h12 : (cycleGraph 3).Adj 1 2 := by decide
  have h20 : (cycleGraph 3).Adj 2 0 := by decide
  let q : G.Walk (f 0) (f 2) := (P h01).append (P h12)
  let c : G.Walk (f 0) (f 0) := q.append (P h20)
  have hpos : ∀ ⦃a b : Fin 3⦄ (h : (cycleGraph 3).Adj a b), 1 ≤ (P h).length :=
    fun _ _ h ↦ pos_length_of_ne (P h) (hinj.ne h.ne)
  have hq_path : q.IsPath := by
    rw [Walk.isPath_append]; refine ⟨hpath h01, (hpath h12).tail, fun z hz₁ hz₂ ↦ ?_⟩
    obtain ⟨hz₂s, hz_ne⟩ := mem_support_tail_of_isPath (hpath h12) hz₂
    obtain ⟨h0, h1⟩ := hdisj h01 h12 (by decide) z hz₁ hz₂s
    rcases h0 with rfl | rfl <;> rcases h1 with he | he <;>
      first | exact absurd (hinj he) (by decide) | exact hz_ne he
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]; refine ⟨?_, by
      simp only [c, q, Walk.length_append]
      have := hpos h01; have := hpos h12; have := hpos h20; omega⟩
    have hcn : ¬ c.Nil := Walk.not_nil_iff_lt_length.mpr (by
      simp only [c, q, Walk.length_append]; have := hpos h01; omega)
    have hcsupp : c.support.tail = q.support.tail ++ (P h20).support.tail := by
      simp only [c, Walk.support_append]; cases hqs : q.support with
      | nil => exact absurd hqs (Walk.support_ne_nil q) | cons _ _ => simp
    rw [Walk.isPath_def, Walk.support_tail_of_not_nil c hcn, hcsupp, List.nodup_append]
    refine ⟨hq_path.support_nodup.tail, (hpath h20).support_nodup.tail, fun z hzq z₂ hzp hzz ↦ ?_⟩
    subst hzz; obtain ⟨hzqs, hz_ne0⟩ := mem_support_tail_of_isPath hq_path hzq
    obtain ⟨hzps, hz_ne2⟩ := mem_support_tail_of_isPath (hpath h20) hzp
    rw [Walk.support_append, List.mem_append] at hzqs
    rcases hzqs with hz01 | hz12
    · obtain ⟨h0, h2⟩ := hdisj h01 h20 (by decide) z hz01 hzps
      rcases h0 with rfl | rfl <;> rcases h2 with he | he <;>
        first | exact absurd (hinj he) (by decide) | exact hz_ne0 he
    · obtain ⟨hz12s, _⟩ := mem_support_tail_of_isPath (hpath h12) hz12
      obtain ⟨h1, h2⟩ := hdisj h12 h20 (by decide) z hz12s hzps
      rcases h1 with rfl | rfl <;> rcases h2 with he | he <;>
        first | exact absurd (hinj he) (by decide) | exact hz_ne2 he
  refine ⟨f 0, c, (P h01).length, (P h12).length, (P h20).length, hc_cyc, hpos h01, hpos h12,
    hpos h20, hlen h01, hlen h12, hlen h20, by simp [c, q, Walk.length_append, add_assoc],
    fun x y hx hy hadjG ↦ ?_⟩
  have toP : ∀ z ∈ c.support, ∃ a b, ∃ h : (cycleGraph 3).Adj a b, z ∈ (P h).support :=
    fun z hz ↦ by
      simp only [c, q, Walk.mem_support_append_iff] at hz
      rcases hz with (hz | hz) | hz; exacts [⟨0, 1, h01, hz⟩, ⟨1, 2, h12, hz⟩, ⟨2, 0, h20, hz⟩]
  obtain ⟨u, v₁, huv, hux⟩ := toP x hx; obtain ⟨w, v₂, hwv, hvy⟩ := toP y hy
  obtain ⟨a, b, hab, hmem⟩ := hind (.inr ⟨u, v₁, huv, hux⟩) (.inr ⟨w, v₂, hwv, hvy⟩) hadjG
  simp only [c, q, Walk.edges_append, List.mem_append]; fin_cases a <;> fin_cases b
  exacts [absurd rfl hab.ne, .inl (.inl hmem),
    by rw [hsymm h20, Walk.edges_reverse, List.mem_reverse] at hmem; exact .inr hmem,
    by rw [hsymm h01, Walk.edges_reverse, List.mem_reverse] at hmem; exact .inl (.inl hmem),
    absurd rfl hab.ne, .inl (.inr hmem), .inr hmem,
    by rw [hsymm h12, Walk.edges_reverse, List.mem_reverse] at hmem; exact .inl (.inr hmem),
    absurd rfl hab.ne]

/-- Induced subdivisions of `cycleGraph 3` in `G` are exact chordless cycles in `G`. -/
theorem isInducedSubdivision_cycleGraph_three_iff_exists_isCycle {G : SimpleGraph V} :
    IsInducedSubdivision (cycleGraph 3) G ↔ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      ∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges :=
  ⟨fun ⟨_, hf⟩ ↦ let ⟨v, c, _, _, _, hc, _, _, _, _, _, _, _, hind⟩ :=
      exists_isCycle_of_cycleGraph_three_model hf; ⟨v, c, hc, hind⟩,
   fun ⟨_, c, hc, hind⟩ ↦ have _ : 3 ≤ c.length := hc.three_le_length
    isInducedSubdivisionWith_cycleGraph_three_of_isCycle hc hind le_rfl le_rfl (by omega)
      (by omega : c.length = 1 + 1 + (c.length - 2)) trivial trivial trivial⟩

/-- `(p, q)`-bounded induced subdivisions of `cycleGraph 3` in `G` are exact chordless cycles of
length between `3 * max 1 ⌈p⌉₊` and `3 * ⌊q⌋₊`. -/
theorem isBoundedInducedSubdivision_cycleGraph_three_iff_exists_isCycle {G : SimpleGraph V}
    {p q : ℝ} : IsBoundedInducedSubdivision (cycleGraph 3) G p q ↔
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 3 * max 1 (Nat.ceil p) ≤ c.length ∧
        c.length ≤ 3 * Nat.floor q ∧
        ∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨v, c, l₁, l₂, l₃, hc, hl₁, hl₂, hl₃, hL₁, hL₂, hL₃, hlen, hind⟩ :=
      exists_isCycle_of_cycleGraph_three_model hf
    have hb : ∀ {l : ℕ}, 1 ≤ l → p ≤ (l : ℝ) ∧ (l : ℝ) ≤ q → max 1 (Nat.ceil p) ≤ l ∧
        l ≤ Nat.floor q := fun hl ⟨hp_le, hq_le⟩ ↦ ⟨max_le hl (Nat.ceil_le.mpr hp_le),
      (Nat.le_floor_iff ((Nat.cast_nonneg _).trans hq_le)).mpr hq_le⟩
    obtain ⟨_, _⟩ := hb hl₁ hL₁; obtain ⟨_, _⟩ := hb hl₂ hL₂; obtain ⟨_, _⟩ := hb hl₃ hL₃
    exact ⟨v, c, hc, by omega, by omega, hind⟩
  · rintro ⟨v, c, hc, hlo, hhi, hind⟩
    set m := max 1 (Nat.ceil p); set M := Nat.floor q
    have hm1 : 1 ≤ m := le_max_left _ _; have hmM : m ≤ M := by omega
    have hq0 : 0 ≤ q := by by_contra hn; have h0 := Nat.floor_of_nonpos (le_of_not_ge hn); omega
    let d := c.length - 3 * m
    let d₁ := min d (M - m); let d₂ := min (d - d₁) (M - m); let d₃ := d - d₁ - d₂
    have mk_b : ∀ l : ℕ, m ≤ l → l ≤ M → p ≤ (l : ℝ) ∧ (l : ℝ) ≤ q := fun l hl₁ hl₂ ↦
      ⟨le_trans (Nat.le_ceil p) (by exact_mod_cast (le_max_right 1 ⌈p⌉₊).trans hl₁),
        (Nat.le_floor_iff hq0).mp hl₂⟩
    exact isInducedSubdivisionWith_cycleGraph_three_of_isCycle hc hind (by omega) (by omega)
      (by omega) (by omega : c.length = (m + d₁) + (m + d₂) + (m + d₃))
      (mk_b (m + d₁) (by omega) (by omega)) (mk_b (m + d₂) (by omega) (by omega))
      (mk_b (m + d₃) (by omega) (by omega))

/-- Integer-bounds specialization of
`SimpleGraph.isBoundedInducedSubdivision_cycleGraph_three_iff_exists_isCycle`. -/
theorem isBoundedInducedSubdivision_cycleGraph_three_nat_iff_exists_isCycle {G : SimpleGraph V}
    {a b : ℕ} (ha : 1 ≤ a) : IsBoundedInducedSubdivision (cycleGraph 3) G a b ↔
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 3 * a ≤ c.length ∧ c.length ≤ 3 * b ∧
        ∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges := by
  rw [isBoundedInducedSubdivision_cycleGraph_three_iff_exists_isCycle, Nat.ceil_natCast,
    Nat.floor_natCast, max_eq_right ha]

private lemma getVert_succ_mem_edges {G : SimpleGraph V} : ∀ {u v : V} (w : G.Walk u v) {i : ℕ},
    i < w.length → s(w.getVert i, w.getVert (i + 1)) ∈ w.edges
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, i + 1, hi => by
    simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hi
    simpa [Walk.getVert_cons, Walk.edges_cons] using Or.inr (getVert_succ_mem_edges q hi)

private lemma cycleGraph_cycle_adj_mem_edges (k : ℕ) ⦃x y : Fin (k + 3)⦄
    (hadj : (cycleGraph (k + 3)).Adj x y) : s(x, y) ∈ (cycleGraph.cycle k).edges := by
  have step : ∀ z : Fin (k + 3), s(z, z + 1) ∈ (cycleGraph.cycle k).edges := fun z ↦ by
    let m : ℕ := k + 2 - z.val
    have hm_lt : m < (cycleGraph.cycle k).length := by rw [cycleGraph.length_cycle]; omega
    have hg1 : (cycleGraph.cycle k).getVert m = z + 1 := by
      rw [cycleGraph.getVert_cycle (by omega)]; ext; have hz := z.isLt
      simp only [m, Fin.val_add, Fin.val_one]; congr 1; omega
    have hg2 : (cycleGraph.cycle k).getVert (m + 1) = z := by
      rw [cycleGraph.getVert_cycle (by omega)]; ext; have hz := z.isLt; simp only [m]
      by_cases hz0 : z.val = 0; · simp [hz0]
      · rw [show k + 3 - (k + 2 - z.val + 1) = z.val by omega, Nat.mod_eq_of_lt hz]
    simpa [hg1, hg2, Sym2.eq_swap] using getVert_succ_mem_edges (cycleGraph.cycle k) hm_lt
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  exacts [step x, by rw [Sym2.eq_swap]; exact step y]

/-- Every cycle graph `cycleGraph n` on `n ≥ 3` vertices is an induced subdivision of
`cycleGraph 3`. -/
theorem cycleGraph_isInducedSubdivision_cycleGraph_three {n : ℕ} (hn : 3 ≤ n) :
    IsInducedSubdivision (cycleGraph 3) (cycleGraph n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [isInducedSubdivision_cycleGraph_three_iff_exists_isCycle]
  exact ⟨0, cycleGraph.cycle k, cycleGraph.isCycle_cycle, fun _ _ _ _ h ↦
    cycleGraph_cycle_adj_mem_edges k h⟩

/-- Acyclic graphs are `cycleGraph 3`-induced-subdivision-free. -/
theorem IsAcyclic.isInducedSubdivisionFree_cycleGraph_three {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.IsInducedSubdivisionFree (cycleGraph 3) := by
  rw [isInducedSubdivisionFree_iff, isInducedSubdivision_cycleGraph_three_iff_exists_isCycle]
  rintro ⟨_, c, hc, _⟩; exact hG c hc

/-- Acyclic graphs are `completeGraph (Fin 3)`-induced-subdivision-free. -/
theorem IsAcyclic.isInducedSubdivisionFree_completeGraph_fin3 {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.IsInducedSubdivisionFree (completeGraph (Fin 3)) := by
  have hc := hG.isInducedSubdivisionFree_cycleGraph_three; rwa [cycleGraph_three_eq_top] at hc

/-- Any induced `pathGraph 4` inside `G` yields a `(3, 3)`-bounded induced subdivision of
`completeGraph (Fin 2)` in `G`. -/
theorem pathGraph_four_embedding_imp_isBoundedInducedSubdivision {G : SimpleGraph V}
    (h : Nonempty (pathGraph 4 ↪g G)) :
    IsBoundedInducedSubdivision (completeGraph (Fin 2)) G 3 3 := by
  obtain ⟨e⟩ := h; refine IsBoundedInducedSubdivision.of_embedding ?_ e
  rw [isBoundedInducedSubdivision_completeGraph_fin2_iff_exists_isPath]
  refine ⟨0, 3, Walk.cons (v := (1 : Fin 4)) (by decide)
      (Walk.cons (v := (2 : Fin 4)) (by decide) (Walk.cons (v := (3 : Fin 4)) (by decide) .nil)),
    by rw [Walk.isPath_def]; decide, by simp, by norm_num, by norm_num, fun x y _ _ hadj ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> revert hadj <;> decide

/-- Any induced `pathGraph 4` inside `G` yields a `(1, 1)`-bounded induced subdivision of
`pathGraph 4` in `G`. -/
theorem pathGraph_four_embedding_imp_isBoundedInducedSubdivision_self {G : SimpleGraph V}
    (h : Nonempty (pathGraph 4 ↪g G)) : IsBoundedInducedSubdivision (pathGraph 4) G 1 1 :=
  IsIndContained.isBoundedInducedSubdivision h le_rfl le_rfl

end Bridges

/-! ### 6. Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive bounded witness: `K₂` embeds as a `(3, 3)`-bounded induced subdivision of `P₄`. -/
theorem isBoundedInducedSubdivision_completeGraph_fin2_pathGraph_four :
    IsBoundedInducedSubdivision (completeGraph (Fin 2)) (pathGraph 4) 3 3 :=
  pathGraph_four_embedding_imp_isBoundedInducedSubdivision ⟨Embedding.refl⟩

/-- Negative bounded witness: `K₃` excludes `(p, q)`-bounded induced subdivisions of `K₂` for
`2 ≤ p`. -/
theorem isBoundedInducedSubdivisionFree_completeGraph_fin2_completeGraph_three {p q : ℝ}
    (hp : 2 ≤ p) :
    (completeGraph (Fin 3)).IsBoundedInducedSubdivisionFree (completeGraph (Fin 2)) p q :=
  IsBoundedInducedSubdivisionFree.of_completeGraph
    (by rw [ne_bot_iff_exists_adj]; exact ⟨0, 1, by decide⟩) hp

/-- Negative sharpness witness showing `2 ≤ p` in
`SimpleGraph.IsBoundedInducedSubdivision.of_completeGraph_fin` cannot be relaxed to `p = 1`:
`completeGraph (Fin 2)` embeds into itself at `(1, 1)`, whereas `(⊥ : SimpleGraph (Fin 2))` does
not. -/
theorem not_isBoundedInducedSubdivision_bot_fin2_completeGraph_fin2 :
    ¬ IsBoundedInducedSubdivision (⊥ : SimpleGraph (Fin 2)) (completeGraph (Fin 2)) 1 1 := by
  rw [isBoundedInducedSubdivision_one_iff_isIndContained]
  rintro ⟨e⟩
  exact (e.map_adj_iff (v := 0) (w := 1)).mp
    (by simp only [completeGraph_eq_top, top_adj]; exact e.injective.ne (by decide))

/-- Positive bounded cycle witness: `cycleGraph 3` embeds as a `(2, 2)`-bounded induced
subdivision of `cycleGraph 6`. -/
theorem isBoundedInducedSubdivision_cycleGraph_three_cycleGraph_six :
    IsBoundedInducedSubdivision (cycleGraph 3) (cycleGraph 6) 2 2 := by
  simpa using (isBoundedInducedSubdivision_cycleGraph_three_nat_iff_exists_isCycle
    (G := cycleGraph 6) (a := 2) (b := 2) (by decide)).mpr ⟨0, cycleGraph.cycle 3,
    cycleGraph.isCycle_cycle, by simp, by simp,
    fun _ _ _ _ hadj ↦ cycleGraph_cycle_adj_mem_edges 3 hadj⟩

/-- Positive induced subdivision witness: `cycleGraph 3` is an induced subdivision of
`cycleGraph 6`. -/
theorem isInducedSubdivision_cycleGraph_three_cycleGraph_six :
    IsInducedSubdivision (cycleGraph 3) (cycleGraph 6) :=
  cycleGraph_isInducedSubdivision_cycleGraph_three (by decide)

/-- Negative induced subdivision witness: `pathGraph 4` is `completeGraph (Fin 3)`-induced-
subdivision-free. -/
theorem isInducedSubdivisionFree_completeGraph_fin3_pathGraph_four :
    (pathGraph 4).IsInducedSubdivisionFree (completeGraph (Fin 3)) :=
  IsAcyclic.isInducedSubdivisionFree_completeGraph_fin3 (isAcyclic_pathGraph 4)

/-- Positive relative witness: `completeGraph (Fin 3)` embeds as a `(pathGraph 3)`-relative
induced subdivision of `cycleGraph 5`. -/
theorem isRelInducedSubdivision_completeGraph_fin3_pathGraph_three_cycleGraph_five :
    IsRelInducedSubdivision (completeGraph (Fin 3)) (pathGraph 3) (cycleGraph 5) := by
  change IsRelInducedSubdivision (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) (cycleGraph 5)
  rw [← cycleGraph_three_eq_top, isRelInducedSubdivision_iff]
  exact isInducedSubdivisionWith_cycleGraph_three_of_isCycle (c := cycleGraph.cycle 2)
    cycleGraph.isCycle_cycle (fun _ _ _ _ hadj ↦ cycleGraph_cycle_adj_mem_edges 2 hadj)
    (l₁ := 1) (l₂ := 1) (l₃ := 3) (by decide) (by decide) (by decide)
    (by simp [cycleGraph.length_cycle]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun h ↦ by exfalso; revert h; decide)

/-- Negative relative witness: `cycleGraph 5` excludes `(completeGraph (Fin 3))`-relative induced
subdivisions of `completeGraph (Fin 3)`. -/
theorem isRelInducedSubdivisionFree_completeGraph_fin3_cycleGraph_five :
    (cycleGraph 5).IsRelInducedSubdivisionFree
      (completeGraph (Fin 3)) (completeGraph (Fin 3)) := by
  rw [isRelInducedSubdivisionFree_iff, isRelInducedSubdivision_self_iff_isIndContained]
  rintro ⟨e⟩; have ne02 : e 0 ≠ e 2 := e.injective.ne (by decide)
  have h01 : (cycleGraph 5).Adj (e 0) (e 1) := e.toHom.map_adj (by decide)
  have h12 : (cycleGraph 5).Adj (e 1) (e 2) := e.toHom.map_adj (by decide)
  have h20 : (cycleGraph 5).Adj (e 2) (e 0) := e.toHom.map_adj (by decide)
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h01 with h1 | h1 <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h12 with h2 | h2 <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h20 with h3 | h3 <;> first
    | exact absurd (add_right_cancel (h1.symm.trans h2)) ne02
    | exact absurd (h1.trans h2.symm) ne02
    | (rw [h2, h1] at h3; revert h3; generalize e 0 = a; fin_cases a <;> decide)
    | (have he0 : e 0 = e 2 + 1 + 1 := by rw [h1, h2, add_assoc]
       rw [he0] at h3; revert h3; generalize e 2 = c; fin_cases c <;> decide)

/-- Edge-subdivision creation witness: `completeGraph (Fin 3)` excludes induced subdivisions of
`pathGraph 3`. -/
theorem isInducedSubdivisionFree_pathGraph_three_completeGraph_fin3 :
    (completeGraph (Fin 3)).IsInducedSubdivisionFree (pathGraph 3) := by
  rintro ⟨f, hf⟩
  exact hf.not_adj_of_not_adj (by decide : ¬ (pathGraph 3).Adj 0 2) (hf.injective.ne (by decide))

/-- Elementary edge subdivision of `completeGraph (Fin 3)` contains an induced `pathGraph 3`. -/
theorem isInducedSubdivision_pathGraph_three_subdivideEdge_completeGraph_fin3 :
    IsInducedSubdivision (pathGraph 3) ((completeGraph (Fin 3)).subdivideEdge s(0, 1)) := by
  let f : Fin 3 → Fin 3 ⊕ Unit := ![Sum.inl 0, Sum.inr (), Sum.inl 1]
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  have hmap : ∀ {i j : Fin 3},
      ((completeGraph (Fin 3)).subdivideEdge s(0, 1)).Adj (f i) (f j) ↔ (pathGraph 3).Adj i j :=
    fun {i j} ↦ by fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj]
  exact IsIndContained.isInducedSubdivision ⟨⟨⟨f, hinj⟩, @hmap⟩⟩

end Witnesses

end SimpleGraph
