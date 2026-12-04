module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.EqualEndpoint

/-!
# Proper Conflict-Free Choosability of Outerplanar Graphs

Completes the simultaneous strong induction for boundary-constrained interval extensions and
single-vertex precolored proper conflict-free list colorings on finite outerplanar simple graphs,
derives clean standalone theorems for non-crossing interval extensions and precolored outerplanar
list colorings, and proves the Kashima–Škrekovski–Xu outerplanar
$(\mathrm{degree} + 2)$-choosability theorem with component characterizations and witnesses.

## Main declarations

- **Simultaneous induction completion**:
  `SimpleGraph.precoloredIHAt_of_lt`,
  `SimpleGraph.intervalIHAt_and_precoloredIHAt`.
- **Standalone interval-extension and precolored outerplanar list-coloring theorems**:
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_equal`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_right_anchor`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_general`,
  `SimpleGraph.IsOuterplanar.exists_isPrecoloredPCFListColoring`.
- **Kashima–Škrekovski–Xu outerplanar choosability theorem**:
  `SimpleGraph.IsOuterplanar.isProperConflictFreeDegreePlusChoosable_two_of_connected`,
  `SimpleGraph.IsOuterplanar.isProperConflictFreeDegreePlusChoosable_two_iff`.
- **Benchmark chorded-cycle and sharpness witnesses**:
  `SimpleGraph.chordedCycleFive`,
  `SimpleGraph.chordedCycleFive_def`,
  `SimpleGraph.chordedCycleFive_adj`,
  `SimpleGraph.instDecidableRelChordedCycleFiveAdj`,
  `SimpleGraph.witness_chordedCycleFive_outerplanar_and_choosable`,
  `SimpleGraph.sharpness_outerplanar_cycleGraph_five`,
  `SimpleGraph.sharpness_not_isOuterplanar_completeGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Precolored Induction Step and Simultaneous Strong Induction -/

section SimultaneousInduction

private lemma ncard_neighborSet_comap_equiv {U W : Type*} (G : SimpleGraph W) (e : U ≃ W)
    (u : U) : ((G.comap e.toEmbedding).neighborSet u).ncard = (G.neighborSet (e u)).ncard := by
  have himg : e '' ((G.comap e.toEmbedding).neighborSet u) = G.neighborSet (e u) := by
    ext w
    exact ⟨fun ⟨z, huz, hzw⟩ ↦ hzw ▸ huz,
      fun hew ↦ ⟨e.symm w, by simpa using hew, e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma exists_precolored_of_precoloredIHAt {V C : Type*} [Fintype V] {G : SimpleGraph V}
    (ih : PrecoloredIHAt C (Fintype.card V)) (hO : G.IsOuterplanar) (hconn : G.Connected)
    (v₀ : V) (a₀ ξ₀ : C) (L : V → Finset C)
    (hL : ∀ v : V, v ≠ v₀ → (G.neighborSet v).ncard + 2 ≤ (L v).card) :
    ∃ c : V → C, G.IsPrecoloredPCFListColoring L v₀ a₀ ξ₀ c := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let iso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  obtain ⟨c, hc⟩ := ih (G.comap e.toEmbedding) (iso.isOuterplanar_iff.mpr hO)
    (iso.connected_iff.mpr hconn) (e.symm v₀) a₀ ξ₀ (L ∘ e) fun u hu ↦ by
      rw [ncard_neighborSet_comap_equiv]
      exact hL (e u) fun h ↦ hu (by rw [← h, e.symm_apply_apply])
  exact ⟨c ∘ e.symm, hc.comp_equiv_symm e (e.apply_symm_apply v₀)⟩

private lemma exists_oriented_vertex_cut_union {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {w : V} (hw : G.IsCutVertex w) (v₀ : V) :
    ∃ S₁ S₂ : Set V, S₁ ∪ S₂ = Set.univ ∧ S₁ ∩ S₂ = {w} ∧ v₀ ∈ S₁ ∧
      (S₁ \ {w}).Nonempty ∧ (S₂ \ {w}).Nonempty ∧
      (∀ x ∈ S₁ \ {w}, ∀ y ∈ S₂ \ {w}, ¬ G.Adj x y) ∧
      (G.induce S₁).Connected ∧ (G.induce S₂).Connected := by
  obtain ⟨A, B, hcov, hint, hneA, hneB, hnc, hc⟩ := hw.exists_vertex_cut_union
  obtain ⟨hcA, hcB⟩ := hc hconn
  rcases Set.eq_univ_iff_forall.mp hcov v₀ with hvA | hvB
  · exact ⟨A, B, hcov, hint, hvA, hneA, hneB, hnc, hcA, hcB⟩
  · exact ⟨B, A, Set.union_comm A B ▸ hcov, Set.inter_comm A B ▸ hint, hvB, hneB, hneA,
      fun x hx y hy h ↦ hnc y hy x hx h.symm, hcB, hcA⟩

private lemma two_le_ncard_neighborSet_of_adj_root {m : ℕ} (hm : 3 ≤ m) {H : SimpleGraph (Fin m)}
    (hH : H.IsNoncrossingInterval) (hroot : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) (i : Fin m) :
    2 ≤ (H.neighborSet i).ncard := by
  have pair_le : ∀ {j u v : Fin m}, u ≠ v → H.Adj j u → H.Adj j v →
      2 ≤ (H.neighborSet j).ncard := by
    intro j u v huv hju hjv
    have hsub : ({u, v} : Set (Fin m)) ⊆ H.neighborSet j := fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair huv] at hle
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    exact pair_le (u := ⟨0 + 1, by omega⟩) (v := ⟨m - 1, by omega⟩)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (hH.adj_succ ⟨0, by omega⟩ (by dsimp; omega)) hroot
  · by_cases him : i.val + 1 = m
    · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]
      have hadj_prev : H.Adj ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ := by
        convert hH.adj_succ ⟨m - 2, by omega⟩ (by dsimp; omega) using 1
        ext; dsimp; omega
      exact pair_le (u := ⟨0, by omega⟩) (v := ⟨m - 2, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        hroot.symm hadj_prev.symm
    · have hi_lt : i.val + 1 < m := by have := i.isLt; omega
      have hpred : H.Adj ⟨i.val - 1, by omega⟩ i := by
        convert hH.adj_succ ⟨i.val - 1, by omega⟩ (by dsimp; omega) using 1
        ext; dsimp; omega
      exact pair_le (u := ⟨i.val - 1, by omega⟩) (v := ⟨i.val + 1, hi_lt⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        hpred.symm (hH.adj_succ i hi_lt)

private lemma precolored_fin_two {C : Type*} {G : SimpleGraph (Fin 2)} (hconn : G.Connected)
    (v₀ : Fin 2) (a₀ ξ₀ : C) (L : Fin 2 → Finset C)
    (hL : ∀ v : Fin 2, v ≠ v₀ → (G.neighborSet v).ncard + 2 ≤ (L v).card) :
    ∃ c : Fin 2 → C, G.IsPrecoloredPCFListColoring L v₀ a₀ ξ₀ c := by
  classical
  obtain ⟨u, huv₀, hcover⟩ : ∃ u : Fin 2, u ≠ v₀ ∧ ∀ x : Fin 2, x = v₀ ∨ x = u := by
    refine ⟨⟨1 - v₀.val, by omega⟩, fun h ↦ ?_, fun x ↦ ?_⟩
    · have hval := congrArg Fin.val h; dsimp at hval; have := v₀.isLt; omega
    · by_cases hx : x.val = v₀.val
      · exact Or.inl (Fin.ext hx)
      · exact Or.inr (Fin.ext (by dsimp; have := x.isLt; have := v₀.isLt; omega))
  obtain ⟨p⟩ := hconn.preconnected u v₀
  have hadj : G.Adj u v₀ := by
    cases p with
    | nil => exact absurd rfl huv₀
    | @cons _ z _ huz _ =>
      rcases hcover z with hzv | hzu
      · exact hzv ▸ huz
      · exact absurd hzu.symm huz.ne
  have hdeg_u : 1 ≤ (G.neighborSet u).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hadj⟩
  have hcard_lt : ({a₀, ξ₀} : Finset C).card < (L u).card := by
    have := hL u huv₀; have := Finset.card_le_two (a := a₀) (b := ξ₀); omega
  obtain ⟨b, hbL, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
  let c : Fin 2 → C := fun x ↦ if x = v₀ then a₀ else b
  refine ⟨c, isPrecoloredPCFListColoring_iff.mpr ⟨by simp [c], ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    have hxu : x = u := (hcover x).resolve_left hx
    rw [hxu]; simpa [c, huv₀] using hbL
  · intro x y hxy
    rcases hcover x with hxv | hxu <;> rcases hcover y with hyv | hyu
    · exact absurd (hxv.trans hyv.symm) hxy.ne
    · rw [hxv, hyu]; simpa [c, huv₀] using Ne.symm hb_not.1
    · rw [hxu, hyv]; simpa [c, huv₀] using hb_not.1
    · exact absurd (hxu.trans hyu.symm) hxy.ne
  · intro x hx _
    have hxu : x = u := (hcover x).resolve_left hx
    rw [hxu]
    refine ⟨a₀, v₀, ⟨hadj, by simp [c]⟩, fun y ⟨huy, _⟩ ↦ ?_⟩
    exact (hcover y).resolve_right fun hyu ↦ huy.ne hyu.symm
  · intro y hv₀y
    have hyv₀ : y ≠ v₀ := hv₀y.ne.symm
    simpa [c, hyv₀] using hb_not.2

/-- Establishes the stage-`k` single-vertex precolored outerplanar proper conflict-free list
coloring hypothesis (`SimpleGraph.PrecoloredIHAt C k`) from `PrecoloredIHAt C j` for all `j < k`
together with `SimpleGraph.IntervalIHAt C k`. -/
theorem precoloredIHAt_of_lt {C : Type*} {k : ℕ} (ih_pre : ∀ j < k, PrecoloredIHAt C j)
    (ih_int : IntervalIHAt C k) : PrecoloredIHAt C k := by
  match k with
  | 0 => intro _ _ _ v₀; exact v₀.elim0
  | 1 =>
    intro G _ _ v₀ a₀ ξ₀ L _
    refine ⟨fun _ ↦ a₀, isPrecoloredPCFListColoring_iff.mpr
      ⟨rfl, fun v hv ↦ absurd (Subsingleton.elim v v₀) hv,
        fun u v huv ↦ absurd (Subsingleton.elim u v) huv.ne,
        fun v hv ↦ absurd (Subsingleton.elim v v₀) hv,
        fun u huv ↦ absurd (Subsingleton.elim v₀ u) huv.ne⟩⟩
  | k' + 2 =>
    intro G hO hconn v₀ a₀ ξ₀ L hL
    classical
    by_cases hv₀_cut : G.IsCutVertex v₀
    · obtain ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hno_cross, hconn_sides⟩ :=
        hv₀_cut.exists_vertex_cut_union
      obtain ⟨hconn₁, hconn₂⟩ := hconn_sides hconn
      have hv₀₁ : v₀ ∈ S₁ := ((Set.ext_iff.mp hint v₀).mpr rfl).1
      have hv₀₂ : v₀ ∈ S₂ := ((Set.ext_iff.mp hint v₀).mpr rfl).2
      have hlt₁ : Fintype.card S₁ < k' + 2 := by
        have h := card_subtype_lt_of_nonempty_diff hint hne₂
        rwa [Fintype.card_fin] at h
      have hlt₂ : Fintype.card S₂ < k' + 2 := by
        have h := card_subtype_lt_of_nonempty_diff (Set.inter_comm S₁ S₂ ▸ hint) hne₁
        rwa [Fintype.card_fin] at h
      obtain ⟨c₁, hc₁⟩ := exists_precolored_of_precoloredIHAt (ih_pre _ hlt₁) (hO.induce S₁)
        hconn₁ ⟨v₀, hv₀₁⟩ a₀ ξ₀ (fun x ↦ L x.1) fun x hx ↦ by
          have := ncard_neighborSet_induce_le G S₁ x
          have := hL x.1 (fun h ↦ hx (Subtype.ext h)); omega
      obtain ⟨c₂, hc₂⟩ := exists_precolored_of_precoloredIHAt (ih_pre _ hlt₂) (hO.induce S₂)
        hconn₂ ⟨v₀, hv₀₂⟩ a₀ ξ₀ (fun x ↦ L x.1) fun x hx ↦ by
          have := ncard_neighborSet_induce_le G S₂ x
          have := hL x.1 (fun h ↦ hx (Subtype.ext h)); omega
      exact glueVertexCutPrecoloredSame hcov hint hno_cross hv₀₁ hv₀₂ hc₁ hc₂
    · by_cases hex_cut : ∃ w : Fin (k' + 2), G.IsCutVertex w
      · obtain ⟨w, hw_cut⟩ := hex_cut
        have hv₀w : v₀ ≠ w := fun h ↦ hv₀_cut (h ▸ hw_cut)
        obtain ⟨S₁, S₂, hcov, hint, hv₀₁, _, hne₂, hno_cross, hconn₁, hconn₂⟩ :=
          exists_oriented_vertex_cut_union hconn hw_cut v₀
        have hw₁ : w ∈ S₁ := ((Set.ext_iff.mp hint w).mpr rfl).1
        have hw₂ : w ∈ S₂ := ((Set.ext_iff.mp hint w).mpr rfl).2
        have hlt₁ : Fintype.card S₁ < k' + 2 := by
          have h := card_subtype_lt_of_nonempty_diff hint hne₂
          rwa [Fintype.card_fin] at h
        have hlt₂ : Fintype.card S₂ < k' + 2 := by
          have h := card_subtype_lt_of_nonempty_diff (Set.inter_comm S₁ S₂ ▸ hint)
            ⟨v₀, hv₀₁, hv₀w⟩
          rwa [Fintype.card_fin] at h
        obtain ⟨c₁, hc₁⟩ := exists_precolored_of_precoloredIHAt (ih_pre _ hlt₁) (hO.induce S₁)
          hconn₁ ⟨v₀, hv₀₁⟩ a₀ ξ₀ (fun x ↦ L x.1) fun x hx ↦ by
            have := ncard_neighborSet_induce_le G S₁ x
            have := hL x.1 (fun h ↦ hx (Subtype.ext h)); omega
        refine glueVertexCutPrecoloredOther hcov hint hno_cross hw₁ hw₂ hv₀₁ hv₀w hconn₁ hc₁
          fun γ_w ↦ exists_precolored_of_precoloredIHAt (ih_pre _ hlt₂) (hO.induce S₂) hconn₂
            ⟨w, hw₂⟩ (c₁ ⟨w, hw₁⟩) γ_w (fun x ↦ L x.1) fun x hx ↦ ?_
        have hxv₀ : x.1 ≠ v₀ := fun h ↦ hx <| Subtype.ext <| by
          have : v₀ ∈ ({w} : Set (Fin (k' + 2))) := hint ▸ ⟨hv₀₁, h ▸ x.2⟩
          exact h.trans this
        have := ncard_neighborSet_induce_le G S₂ x; have := hL x.1 hxv₀; omega
      · push Not at hex_cut
        match k' with
        | 0 => exact precolored_fin_two hconn v₀ a₀ ξ₀ L hL
        | k'' + 1 =>
          set m := Nat.card (Fin (k'' + 1 + 2))
          have hm_eq : m = k'' + 1 + 2 := by simp [m]
          have hm3 : 3 ≤ m := by omega
          obtain ⟨e, he0, hNI, hclose⟩ :=
            hO.exists_noncrossingInterval_equiv_of_not_isCutVertex hconn hex_cut hm3 v₀
          have hLH : ∀ p : Fin m, 0 < p.val → p.val + 1 < m →
              ((G.comap e.toEmbedding).neighborSet p).ncard + 2 ≤ ((L ∘ e) p).card := by
            intro p hp0 _
            rw [ncard_neighborSet_comap_equiv]
            exact hL (e p) fun h ↦ by
              have hp_eq : p = ⟨0, by omega⟩ := e.injective (h.trans he0.symm)
              have := congrArg Fin.val hp_eq; dsimp at this; omega
          obtain ⟨F, hF1, _, hF_ext⟩ :=
            (hm_eq.symm ▸ ih_int : IntervalIHAt C m).right_anchor_uniform hm3 hNI hLH a₀ ξ₀
          let last : Fin m := ⟨m - 1, by omega⟩
          have hdeg_last : 2 ≤ (G.neighborSet (e last)).ncard := by
            rw [← ncard_neighborSet_comap_equiv]
            exact two_le_ncard_neighborSet_of_adj_root hm3 hNI hclose last
          have hlast_ne : e last ≠ v₀ := fun h ↦ by
            have h_eq : last = ⟨0, by omega⟩ := e.injective (h.trans he0.symm)
            have := congrArg Fin.val h_eq; dsimp [last] at this; omega
          have hforb_lt : (insert a₀ (insert ξ₀ F)).card < (L (e last)).card := by
            have hle1 := Finset.card_insert_le a₀ (insert ξ₀ F)
            have hle2 := Finset.card_insert_le ξ₀ F
            have := hL (e last) hlast_ne; omega
          obtain ⟨b, hbL, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
          simp only [Finset.mem_insert, not_or] at hb_not
          obtain ⟨c, hc⟩ := hF_ext b hb_not.1 hb_not.2.2
          exact ⟨c ∘ e.symm,
            (hc.isPrecoloredPCFListColoring hm3 hclose hbL hb_not.1 hb_not.2.1).comp_equiv_symm
              e he0⟩

/-- Simultaneous strong induction establishing both `SimpleGraph.IntervalIHAt C m` and
`SimpleGraph.PrecoloredIHAt C m` for every size `m : ℕ` and color type `C`. -/
theorem intervalIHAt_and_precoloredIHAt (C : Type*) (m : ℕ) :
    IntervalIHAt C m ∧ PrecoloredIHAt C m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have h_int : IntervalIHAt C m :=
      intervalIHAt_of_lt (fun k hk ↦ (ih k hk).1) (fun k hk ↦ (ih k hk).2)
    exact ⟨h_int, precoloredIHAt_of_lt (fun k hk ↦ (ih k hk).2) h_int⟩

end SimultaneousInduction

/-! ### 2. Standalone Interval-Extension and Precolored Outerplanar Theorems -/

section StandaloneTheorems

/-- **Equal-endpoint interval extension**: every non-crossing interval graph `H` on `Fin m`
(`4 ≤ m`) admits an `(a, a, ξ, η)`-interval extension for every list assignment `L` satisfying
`|L(p)| ≥ d_H(p) + 2` on interior vertices `1 ≤ p ≤ m - 2`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_equal {C : Type*} {m : ℕ}
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval) (hm : 4 ≤ m)
    {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card)
    (a ξ η : C) :
    H.AdmitsIntervalExtension L a a ξ η :=
  ((intervalIHAt_and_precoloredIHAt C m).1 (by omega) H hH L hL).1 hm a ξ η

/-- **Right-anchor interval extension** (`η = a`): for every non-crossing interval graph `H` on
`Fin m` (`3 ≤ m`) and interior `(degree + 2)`-list assignment `L`, if `m = 5` and `H` is chordless
there is at most one forbidden right endpoint color `b ≠ a`, and otherwise every `b ≠ a` admits an
`(a, b, ξ, a)`-interval extension. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_right_anchor {C : Type*} {m : ℕ}
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval) (hm : 3 ≤ m)
    {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card)
    (a ξ : C) :
    ((m = 5 ∧ H.IsChordlessInterval) →
      ∃ F : Finset C, F.card ≤ 1 ∧
        ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ a) ∧
    (¬ (m = 5 ∧ H.IsChordlessInterval) →
      ∀ b : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ a) :=
  ((intervalIHAt_and_precoloredIHAt C m).1 hm H hH L hL).2.1 a ξ

/-- **General forbidden-pair interval extension**: for every non-crossing interval graph `H` on
`Fin m` (`3 ≤ m`) and interior `(degree + 2)`-list assignment `L`, either `m = 4` and `H` is
chordless (with at most one coupled exceptional color `η_star` having `≤ 2` bad right colors and
zero bad right colors for `η ≠ η_star`), or for every `η` there is at most one bad right color
`b ≠ a`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_general {C : Type*} {m : ℕ}
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval) (hm : 3 ≤ m)
    {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card)
    (a ξ : C) :
    ((m = 4 ∧ H.IsChordlessInterval) →
      (∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧
        ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η) ∨
      (∃ η_star : C, ∃ T : Finset C, T.card ≤ 2 ∧
        (∀ b : C, b ≠ a → b ∉ T → H.AdmitsIntervalExtension L a b ξ η_star) ∧
        (∀ η : C, η ≠ η_star → ∀ b : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ η))) ∧
    (¬ (m = 4 ∧ H.IsChordlessInterval) →
      ∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧
        ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η) := by
  have h_int := (intervalIHAt_and_precoloredIHAt C m).1
  exact ⟨((h_int hm H hH L hL).2.2 a ξ).1,
    fun hnot4 η ↦ h_int.general_not_four hm hH hnot4 hL a ξ η⟩

/-- **Single-vertex precolored proper conflict-free list coloring of outerplanar graphs**: every
finite connected outerplanar simple graph `G` with a precolored vertex `v₀ ↦ a₀`, a neighborhood
forbidden color `ξ₀` at `v₀`, and lists satisfying `|L(v)| ≥ d_G(v) + 2` for all `v ≠ v₀` admits a
precolored proper conflict-free list coloring. -/
theorem IsOuterplanar.exists_isPrecoloredPCFListColoring {V C : Type*} [Finite V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) (hconn : G.Connected)
    (v₀ : V) (a₀ ξ₀ : C) (L : V → Finset C)
    (hL : ∀ v : V, v ≠ v₀ → (G.neighborSet v).ncard + 2 ≤ (L v).card) :
    ∃ c : V → C, G.IsPrecoloredPCFListColoring L v₀ a₀ ξ₀ c := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_precolored_of_precoloredIHAt
    (intervalIHAt_and_precoloredIHAt C (Fintype.card V)).2 hO hconn v₀ a₀ ξ₀ L hL

end StandaloneTheorems

/-! ### 3. Kashima–Škrekovski–Xu Outerplanar $(\mathrm{degree} + 2)$-Choosability Theorem -/

section OuterplanarChoosability

private lemma eq_cycleGraph_two_of_connected (G : SimpleGraph (Fin 2)) (hconn : G.Connected) :
    G = cycleGraph 2 := by
  obtain ⟨p⟩ := hconn.preconnected 0 1
  have hadj01 : G.Adj 0 1 := by
    cases p with
    | @cons _ z _ h0z _ =>
      fin_cases z
      · exact absurd rfl h0z.ne
      · exact h0z
  ext u v
  fin_cases u <;> fin_cases v
  · simp
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hadj01⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hadj01.symm⟩
  · simp

private lemma isProperConflictFreeDegreePlusChoosable_two_fin (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)), G.IsOuterplanar → G.Connected →
      IsEmpty (G ≃g cycleGraph 5) → G.IsProperConflictFreeDegreePlusChoosable 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => intro G _ _ _; exact isProperConflictFreeDegreePlusChoosable_of_isEmpty G 2
    | 1 =>
      intro G _ _ _
      have hG : G = cycleGraph 1 := by
        ext u v
        exact ⟨fun h ↦ absurd (Subsingleton.elim u v) h.ne,
          fun h ↦ absurd (Subsingleton.elim u v) h.ne⟩
      exact hG ▸ isProperConflictFreeDegreePlusChoosable_cycleGraph_two (by decide)
    | 2 =>
      intro G _ hconn _
      exact eq_cycleGraph_two_of_connected G hconn ▸
        isProperConflictFreeDegreePlusChoosable_cycleGraph_two (by decide)
    | n' + 3 =>
      intro G hO hconn hne
      classical
      by_cases hex_cut : ∃ v₀ : Fin (n' + 3), G.IsCutVertex v₀
      · rw [isProperConflictFreeDegreePlusChoosable_iff]
        intro L hL
        obtain ⟨v₀, hv₀_cut⟩ := hex_cut
        obtain ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hno_cross, hconn_sides⟩ :=
          hv₀_cut.exists_vertex_cut_union
        obtain ⟨hconn₁, hconn₂⟩ := hconn_sides hconn
        have hv₀₁ : v₀ ∈ S₁ := ((Set.ext_iff.mp hint v₀).mpr rfl).1
        have hv₀₂ : v₀ ∈ S₂ := ((Set.ext_iff.mp hint v₀).mpr rfl).2
        have hdeg_S₁ : ∀ x : S₁, (G.induce S₁).degree x + 2 ≤ (L x.1).card := fun x ↦ by
          have hle := ncard_neighborSet_induce_le G S₁ x
          rw [ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree] at hle
          have := hL x.1; omega
        have hdeg_v₀ : (G.induce S₁).degree ⟨v₀, hv₀₁⟩ + 3 ≤ (L v₀).card := by
          have hle := ncard_neighborSet_induce_add_one_le_of_vertex_cut hint hv₀₁ hv₀₂ hne₂ hconn₂
          rw [ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree] at hle
          have := hL v₀; omega
        have hc₁_ex : (G.induce S₁).IsProperConflictFreeListColorable (fun x ↦ L x.1) := by
          by_cases h5 : Nonempty (G.induce S₁ ≃g cycleGraph 5)
          · obtain ⟨iso5⟩ := h5
            have hdeg2 : ∀ x : S₁, (G.induce S₁).degree x = 2 := fun x ↦
              (iso5.degree_eq x).symm.trans (cycleGraph_degree_three_le (n := 2) (v := iso5 x))
            exact isProperConflictFreeListColorable_of_iso_cycleGraph_five_of_exists_five iso5
              (fun x ↦ by have := hdeg_S₁ x; rw [hdeg2 x] at this; omega)
              ⟨⟨v₀, hv₀₁⟩, by rw [hdeg2 ⟨v₀, hv₀₁⟩] at hdeg_v₀; exact hdeg_v₀⟩
          · have hlt₁ : Fintype.card S₁ < n' + 3 := by
              have h := card_subtype_lt_of_nonempty_diff hint hne₂
              rwa [Fintype.card_fin] at h
            let e₁ : Fin (Fintype.card S₁) ≃ S₁ := (Fintype.equivFin S₁).symm
            let iso₁ : (G.induce S₁).comap e₁.toEmbedding ≃g G.induce S₁ :=
              { toEquiv := e₁, map_rel_iff' := Iff.rfl }
            have hne₁_c5 : IsEmpty ((G.induce S₁).comap e₁.toEmbedding ≃g cycleGraph 5) :=
              ⟨fun iso5 ↦ h5 ⟨iso₁.symm.trans iso5⟩⟩
            have hch₁ : (G.induce S₁).IsProperConflictFreeDegreePlusChoosable 2 :=
              (iso₁.isProperConflictFreeDegreePlusChoosable_iff 2).mp
                (ih _ hlt₁ _ (iso₁.isOuterplanar_iff.mpr (hO.induce S₁))
                  (iso₁.connected_iff.mpr hconn₁) hne₁_c5)
            exact isProperConflictFreeDegreePlusChoosable_iff.mp hch₁ (fun x ↦ L x.1) hdeg_S₁
        refine glueVertexCutPCF hcov hint hno_cross hv₀₁ hv₀₂ hne₁ hconn₁ hc₁_ex fun a_w γ_w ↦
          (hO.induce S₂).exists_isPrecoloredPCFListColoring hconn₂ ⟨v₀, hv₀₂⟩ a_w γ_w
            (fun x ↦ L x.1) fun x _ ↦ ?_
        have hle := ncard_neighborSet_induce_le G S₂ x
        rw [ncard_neighborSet_eq_degree G x.1] at hle
        have := hL x.1; omega
      · push Not at hex_cut
        set m := Nat.card (Fin (n' + 3))
        have hm3 : 3 ≤ m := by simp [m]
        obtain ⟨e, _, hNI, hclose⟩ :=
          hO.exists_noncrossingInterval_equiv_of_not_isCutVertex hconn hex_cut hm3 ⟨0, by omega⟩
        let iso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
        refine (iso.isProperConflictFreeDegreePlusChoosable_iff 2).mp ?_
        by_cases hch : (G.comap e.toEmbedding).IsChordlessInterval
        · have h_eq_cyc := hNI.eq_cycleGraph_of_isChordlessInterval hm3 hch hclose
          have hm_ne5 : m ≠ 5 := fun hm5 ↦ by
            have iso_m : G ≃g cycleGraph m := iso.symm.trans (h_eq_cyc ▸ Iso.refl)
            exact hne.false (hm5 ▸ iso_m)
          exact h_eq_cyc.symm ▸ isProperConflictFreeDegreePlusChoosable_cycleGraph_two hm_ne5
        · rw [isProperConflictFreeDegreePlusChoosable_iff]
          intro L hL
          have hL4 : ∀ i : Fin m, 4 ≤ (L i).card := fun i ↦ by
            have hdeg2 := two_le_ncard_neighborSet_of_adj_root hm3 hNI hclose i
            rw [ncard_neighborSet_eq_degree] at hdeg2
            have := hL i; omega
          obtain ⟨a, ha⟩ := Finset.card_pos.mp
            (show 0 < (L ⟨0, by omega⟩).card by have := hL4 ⟨0, by omega⟩; omega)
          obtain ⟨b, hb, hba_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a})
            (t := L ⟨m - 1, by omega⟩) (by
              have := hL4 ⟨m - 1, by omega⟩; simp only [Finset.card_singleton]; omega)
          have hba : b ≠ a := Finset.notMem_singleton.mp hba_mem
          have hL_int : ∀ p : Fin m, 0 < p.val → p.val + 1 < m →
              ((G.comap e.toEmbedding).neighborSet p).ncard + 2 ≤ (L p).card := fun p _ _ ↦ by
            rw [ncard_neighborSet_eq_degree]; exact hL p
          have hadm := (hNI.admitsIntervalExtension_right_anchor hm3 hL_int a b).2
            (fun ⟨_, h⟩ ↦ hch h) b hba
          exact hadm.isProperConflictFreeListColorable hm3 hclose ha hb hba

/-- **Kashima–Škrekovski–Xu Outerplanar Choosability Theorem (connected case)**: every finite
connected outerplanar simple graph not isomorphic to the $5$-cycle `SimpleGraph.cycleGraph 5` is
proper conflict-free $(\mathrm{degree} + 2)$-choosable. -/
theorem IsOuterplanar.isProperConflictFreeDegreePlusChoosable_two_of_connected
    {V : Type*} [Finite V] {G : SimpleGraph V} (hO : G.IsOuterplanar) (hconn : G.Connected)
    (hne : IsEmpty (G ≃g cycleGraph 5)) :
    G.IsProperConflictFreeDegreePlusChoosable 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let iso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hne' : IsEmpty (G.comap e.toEmbedding ≃g cycleGraph 5) :=
    ⟨fun iso5 ↦ hne.false (iso.symm.trans iso5)⟩
  exact (iso.isProperConflictFreeDegreePlusChoosable_iff 2).mp
    (isProperConflictFreeDegreePlusChoosable_two_fin (Fintype.card V) _
      (iso.isOuterplanar_iff.mpr hO) (iso.connected_iff.mpr hconn) hne')

private def toSimpleGraphIso {V : Type*} {G : SimpleGraph V} (K : G.ConnectedComponent) :
    K.toSimpleGraph ≃g G.induce {v : V | G.connectedComponentMk v = K} :=
  { toEquiv :=
      { toFun := fun x ↦ ⟨x.1, (K.mem_supp_iff x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (K.mem_supp_iff x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    map_rel_iff' := Iff.rfl }

/-- **Kashima–Škrekovski–Xu Outerplanar Choosability Theorem (general characterization)**: a finite
outerplanar simple graph is proper conflict-free $(\mathrm{degree} + 2)$-choosable if and only if
none of its connected components is isomorphic to `SimpleGraph.cycleGraph 5`. -/
theorem IsOuterplanar.isProperConflictFreeDegreePlusChoosable_two_iff
    {V : Type*} [Finite V] {G : SimpleGraph V} (hO : G.IsOuterplanar) :
    G.IsProperConflictFreeDegreePlusChoosable 2 ↔
      ∀ K : G.ConnectedComponent, IsEmpty (K.toSimpleGraph ≃g cycleGraph 5) := by
  rw [G.isProperConflictFreeDegreePlusChoosable_iff_forall_connectedComponent 2]
  have hO_comp := isOuterplanar_iff_forall_connectedComponent.mp hO
  refine ⟨fun h K ↦ ⟨fun iso5 ↦ ?_⟩, fun h K ↦ ?_⟩
  · have hK := ((toSimpleGraphIso K).isProperConflictFreeDegreePlusChoosable_iff 2).mpr (h K)
    exact not_isProperConflictFreeDegreePlusChoosable_cycleGraph_five_two
      ((iso5.isProperConflictFreeDegreePlusChoosable_iff 2).mp hK)
  · exact ((toSimpleGraphIso K).isProperConflictFreeDegreePlusChoosable_iff 2).mp
      ((hO_comp K).isProperConflictFreeDegreePlusChoosable_two_of_connected
        K.connected_toSimpleGraph (h K))

end OuterplanarChoosability

/-! ### 4. Benchmark Chorded-Cycle and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma connected_cycleGraph_five : (cycleGraph 5).Connected := by
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have h12 : (cycleGraph 5).Adj 1 2 := by decide
  have h23 : (cycleGraph 5).Adj 2 3 := by decide
  have h34 : (cycleGraph 5).Adj 3 4 := by decide
  have hreach0 : ∀ i : Fin 5, (cycleGraph 5).Reachable 0 i := fun i ↦ by
    fin_cases i
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    · exact h01.reachable.trans (h12.reachable.trans (h23.reachable.trans h34.reachable))
  exact ⟨fun i j ↦ (hreach0 i).symm.trans (hreach0 j)⟩

/-- The $5$-vertex outerplanar chorded cycle obtained by adding the internal chord $\{0, 2\}$ to
`SimpleGraph.cycleGraph 5`. -/
def chordedCycleFive : SimpleGraph (Fin 5) :=
  cycleGraph 5 ⊔ SimpleGraph.edge 0 2

/-- Definitional expansion of `SimpleGraph.chordedCycleFive`. -/
lemma chordedCycleFive_def :
    chordedCycleFive = cycleGraph 5 ⊔ SimpleGraph.edge 0 2 := rfl

/-- Adjacency characterization of `SimpleGraph.chordedCycleFive`. -/
@[simp, grind =]
lemma chordedCycleFive_adj (u v : Fin 5) :
    chordedCycleFive.Adj u v ↔
      (cycleGraph 5).Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rw [chordedCycleFive_def, sup_adj, edge_adj]
  refine or_congr_right ?_
  fin_cases u <;> fin_cases v <;> decide

/-- Decidability of adjacency in `SimpleGraph.chordedCycleFive`. -/
instance instDecidableRelChordedCycleFiveAdj : DecidableRel chordedCycleFive.Adj :=
  fun u v ↦ decidable_of_iff' _ (chordedCycleFive_adj u v)

/-- **Intended-domain benchmark witness**: the $5$-vertex chorded cycle `chordedCycleFive` is
connected, outerplanar, non-regular (`degree 0 = 3`), not isomorphic to `cycleGraph 5`, and proper
conflict-free $(\mathrm{degree} + 2)$-choosable. -/
theorem witness_chordedCycleFive_outerplanar_and_choosable :
    chordedCycleFive.Connected ∧
    chordedCycleFive.IsOuterplanar ∧
    chordedCycleFive.degree 0 = 3 ∧
    IsEmpty (chordedCycleFive ≃g cycleGraph 5) ∧
    chordedCycleFive.IsProperConflictFreeDegreePlusChoosable 2 := by
  have hconn : chordedCycleFive.Connected := connected_cycleGraph_five.mono le_sup_left
  have hNC : chordedCycleFive.HasNoncrossingEdges := by
    have hno : ∀ j' l' : Fin 5, 1 ≤ j'.val → j'.val + 2 ≤ l'.val →
        ¬ chordedCycleFive.Adj j' l' := by decide
    rintro ⟨i, j, k, l, hij, hjk, hkl, _, hjl⟩
    rw [Fin.lt_def] at hij hjk hkl
    exact hno j l (by omega) (by omega) hjl
  have hO : chordedCycleFive.IsOuterplanar := hNC.isOuterplanar
  have hdeg : chordedCycleFive.degree 0 = 3 := by decide
  have hne : IsEmpty (chordedCycleFive ≃g cycleGraph 5) := ⟨fun iso ↦ by
    have heq := (iso.degree_eq 0).symm.trans (cycleGraph_degree_three_le (n := 2) (v := iso 0))
    omega⟩
  exact ⟨hconn, hO, hdeg, hne,
    hO.isProperConflictFreeDegreePlusChoosable_two_of_connected hconn hne⟩

/-- **Sharpness of the `cycleGraph 5` exclusion**: `cycleGraph 5` is connected and outerplanar, yet
fails to be proper conflict-free $(\mathrm{degree} + 2)$-choosable. -/
theorem sharpness_outerplanar_cycleGraph_five :
    (cycleGraph 5).Connected ∧
    (cycleGraph 5).IsOuterplanar ∧
    ¬ (cycleGraph 5).IsProperConflictFreeDegreePlusChoosable 2 :=
  ⟨connected_cycleGraph_five, (hasNoncrossingEdges_cycleGraph 5).isOuterplanar,
    not_isProperConflictFreeDegreePlusChoosable_cycleGraph_five_two⟩

/-- **Non-vacuity of the outerplanarity hypothesis**: the complete graph $K_4$ on `Fin 4` is
connected and not isomorphic to `cycleGraph 5`, yet is not outerplanar. -/
theorem sharpness_not_isOuterplanar_completeGraph_four :
    (completeGraph (Fin 4)).Connected ∧
    IsEmpty (completeGraph (Fin 4) ≃g cycleGraph 5) ∧
    ¬ (completeGraph (Fin 4)).IsOuterplanar :=
  ⟨connected_completeGraph_fin 4,
    ⟨fun iso ↦ by have := Fintype.card_congr iso.toEquiv; simp at this⟩,
    not_isOuterplanar_completeGraph_fin4⟩

end Witnesses

end SimpleGraph
