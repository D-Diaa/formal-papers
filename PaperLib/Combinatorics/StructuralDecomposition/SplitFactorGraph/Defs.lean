module

public import PaperLib.Combinatorics.StructuralDecomposition.Split

/-!
# Two-Switches, Tyshkevich Indecomposability, and Split-Graph Factor Graphs

Foundational theory of `2`-switches, active and universal vertices, Tyshkevich joins and
indecomposability, split-graph factor graphs `Φ(S)`, and flow configurations on canonical
`SimpleGraph` carriers.

## Main declarations

- `SimpleGraph.IsTwoSwitchQuad`, `SimpleGraph.twoSwitchSwap`, `SimpleGraph.degree_twoSwitchSwap_eq`,
  `SimpleGraph.IsTwoSwitchAdj`, `SimpleGraph.IsTwoSwitchAdj.degree_eq`
- `SimpleGraph.IsActiveVertex`, `SimpleGraph.IsActiveGraph`, `SimpleGraph.IsUniversalVertex`,
  `SimpleGraph.IsUniversalVertex.not_isActiveVertex`,
  `SimpleGraph.not_isActiveVertex_of_neighborSet_eq_empty`
- `SimpleGraph.tyshkevichJoin`, `SimpleGraph.IsSplitPartition.tyshkevichJoin`,
  `SimpleGraph.IsTyshkevichDecomposable`, `SimpleGraph.IsTyshkevichIndecomposable`,
  `SimpleGraph.Iso.isTyshkevichDecomposable_iff`, `SimpleGraph.Iso.isTyshkevichIndecomposable_iff`
- `SimpleGraph.splitFactorMult`, `SimpleGraph.splitFactorMult_eq_degree_sub_ncard_inter`,
  `SimpleGraph.splitFactorMult_pos_iff`, `SimpleGraph.IsSplitPartition.twoSwitchAdjEquiv`,
  `SimpleGraph.IsSplitPartition.ncard_twoSwitchAdj_eq_splitFactorMult`
- `SimpleGraph.splitFactorGraph`, `SimpleGraph.splitFlowArc`,
  `SimpleGraph.splitFlowArc_iff_adj`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Two-switches, realization adjacency, and active vertices -/

section TwoSwitch

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma nodup_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

private lemma ne_of_nodup_four {a b c d : V} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩

private lemma sym2_ne_of_notMem {u v a b : V} (ha : u ≠ a) (hb : u ≠ b) :
    s(u, v) ≠ s(a, b) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨hua, _⟩ | ⟨hub, _⟩
  · exact ha hua
  · exact hb hub

/-- Four vertices `(a, b, x, y)` form a *2-switch quadruple* in `G` if they are pairwise distinct,
`a` is adjacent to `b`, `x` is adjacent to `y`, and neither `a`–`x` nor `b`–`y` is an edge. -/
def IsTwoSwitchQuad (G : SimpleGraph V) (a b x y : V) : Prop :=
  [a, b, x, y].Nodup ∧ G.Adj a b ∧ G.Adj x y ∧ ¬ G.Adj a x ∧ ¬ G.Adj b y

/-- Definitional expansion of `SimpleGraph.IsTwoSwitchQuad`. -/
lemma isTwoSwitchQuad_def (G : SimpleGraph V) (a b x y : V) :
    G.IsTwoSwitchQuad a b x y =
      ([a, b, x, y].Nodup ∧ G.Adj a b ∧ G.Adj x y ∧ ¬ G.Adj a x ∧ ¬ G.Adj b y) := rfl

/-- Logical characterization of `SimpleGraph.IsTwoSwitchQuad`. -/
@[grind =]
theorem isTwoSwitchQuad_iff {a b x y : V} :
    G.IsTwoSwitchQuad a b x y ↔
      [a, b, x, y].Nodup ∧ G.Adj a b ∧ G.Adj x y ∧ ¬ G.Adj a x ∧ ¬ G.Adj b y := Iff.rfl

/-- The four vertices of a 2-switch quadruple are duplicate-free. -/
theorem IsTwoSwitchQuad.nodup {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    [a, b, x, y].Nodup := h.1

/-- The first pair `(a, b)` of a 2-switch quadruple is an edge of `G`. -/
theorem IsTwoSwitchQuad.adj_ab {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) : G.Adj a b := h.2.1

/-- The second pair `(x, y)` of a 2-switch quadruple is an edge of `G`. -/
theorem IsTwoSwitchQuad.adj_xy {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) : G.Adj x y := h.2.2.1

/-- The cross pair `(a, x)` of a 2-switch quadruple is a non-edge of `G`. -/
theorem IsTwoSwitchQuad.not_adj_ax {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    ¬ G.Adj a x := h.2.2.2.1

/-- The cross pair `(b, y)` of a 2-switch quadruple is a non-edge of `G`. -/
theorem IsTwoSwitchQuad.not_adj_by {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    ¬ G.Adj b y := h.2.2.2.2

/-- Distinctness of `a` and `b` in a 2-switch quadruple. -/
theorem IsTwoSwitchQuad.ne_ab {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) : a ≠ b :=
  (ne_of_nodup_four h.nodup).1

/-- Distinctness of `a` and `x` in a 2-switch quadruple. -/
theorem IsTwoSwitchQuad.ne_ax {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) : a ≠ x :=
  (ne_of_nodup_four h.nodup).2.1

/-- Distinctness of `a` and `y` in a 2-switch quadruple. -/
theorem IsTwoSwitchQuad.ne_ay {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) : a ≠ y :=
  (ne_of_nodup_four h.nodup).2.2.1

/-- Distinctness of `b` and `x` in a 2-switch quadruple. -/
theorem IsTwoSwitchQuad.ne_bx {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) : b ≠ x :=
  (ne_of_nodup_four h.nodup).2.2.2.1

/-- Distinctness of `b` and `y` in a 2-switch quadruple. -/
theorem IsTwoSwitchQuad.ne_by {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) : b ≠ y :=
  (ne_of_nodup_four h.nodup).2.2.2.2.1

/-- Distinctness of `x` and `y` in a 2-switch quadruple. -/
theorem IsTwoSwitchQuad.ne_xy {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) : x ≠ y :=
  (ne_of_nodup_four h.nodup).2.2.2.2.2

/-- Exchanging the two edges `(a, b)` and `(x, y)` preserves `SimpleGraph.IsTwoSwitchQuad`. -/
theorem IsTwoSwitchQuad.swap_edges {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    G.IsTwoSwitchQuad x y a b :=
  ⟨nodup_four h.ne_xy h.ne_ax.symm h.ne_bx.symm h.ne_ay.symm h.ne_by.symm h.ne_ab,
    h.adj_xy, h.adj_ab, fun hadj ↦ h.not_adj_ax hadj.symm, fun hadj ↦ h.not_adj_by hadj.symm⟩

/-- Reversing both edges `(a, b) ↦ (b, a)` and `(x, y) ↦ (y, x)` preserves
`SimpleGraph.IsTwoSwitchQuad`. -/
theorem IsTwoSwitchQuad.flip_edges {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    G.IsTwoSwitchQuad b a y x :=
  ⟨nodup_four h.ne_ab.symm h.ne_by h.ne_bx h.ne_ay h.ne_ax h.ne_xy.symm,
    h.adj_ab.symm, h.adj_xy.symm, h.not_adj_by, h.not_adj_ax⟩

/-- Both swapping and flipping the edges sends `(a, b, x, y)` to `(y, x, b, a)`. -/
theorem IsTwoSwitchQuad.rev {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    G.IsTwoSwitchQuad y x b a := h.swap_edges.flip_edges

/-- Complementing `G` turns a 2-switch quadruple `(a, b, x, y)` into `(a, x, b, y)`. -/
theorem IsTwoSwitchQuad.compl {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    Gᶜ.IsTwoSwitchQuad a x b y := by
  refine ⟨nodup_four h.ne_ax h.ne_ab h.ne_ay h.ne_bx.symm h.ne_xy h.ne_by, ?_, ?_, ?_, ?_⟩ <;>
  · simp [compl_adj, h.ne_ax, h.ne_by, h.ne_ab, h.ne_xy, h.adj_ab, h.adj_xy, h.not_adj_ax,
      h.not_adj_by]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTwoSwitchQuad`. -/
theorem Iso.isTwoSwitchQuad_iff (e : G ≃g H) {a b x y : V} :
    H.IsTwoSwitchQuad (e a) (e b) (e x) (e y) ↔ G.IsTwoSwitchQuad a b x y := by
  rw [SimpleGraph.isTwoSwitchQuad_iff, SimpleGraph.isTwoSwitchQuad_iff]
  simp [e.injective.eq_iff, e.map_adj_iff]

/-- The *2-switch swap* of `G` at `(a, b, x, y)`, obtained by removing `{s(a, b), s(x, y)}` and
inserting `{s(a, x), s(b, y)}`. -/
def twoSwitchSwap (G : SimpleGraph V) (a b x y : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((s(u, v) = s(a, x) ∨ s(u, v) = s(b, y)) ∨
    (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(x, y)))
  symm := ⟨fun _ _ h ↦ by
    rw [Sym2.eq_swap]
    exact ⟨h.1.symm, h.2.imp id fun ⟨hadj, h1, h2⟩ ↦ ⟨hadj.symm, h1, h2⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.twoSwitchSwap`. -/
instance instDecidableRelTwoSwitchSwap (G : SimpleGraph V) (a b x y : V)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (G.twoSwitchSwap a b x y).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((s(u, v) = s(a, x) ∨ s(u, v) = s(b, y)) ∨
    (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(x, y)))))

/-- Definitional expansion of `SimpleGraph.twoSwitchSwap`. -/
lemma twoSwitchSwap_def (G : SimpleGraph V) (a b x y : V) :
    G.twoSwitchSwap a b x y =
      { Adj := fun u v ↦ u ≠ v ∧ ((s(u, v) = s(a, x) ∨ s(u, v) = s(b, y)) ∨
          (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(x, y)))
        symm := ⟨fun _ _ h ↦ by
          rw [Sym2.eq_swap]
          exact ⟨h.1.symm, h.2.imp id fun ⟨hadj, h1, h2⟩ ↦ ⟨hadj.symm, h1, h2⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.twoSwitchSwap`. -/
@[simp, grind =]
theorem twoSwitchSwap_adj {a b x y u v : V} :
    (G.twoSwitchSwap a b x y).Adj u v ↔
      u ≠ v ∧ ((s(u, v) = s(a, x) ∨ s(u, v) = s(b, y)) ∨
        (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(x, y))) := Iff.rfl

/-- Swapping the two pairs `(a, b)` and `(x, y)` leaves `twoSwitchSwap` unchanged. -/
theorem twoSwitchSwap_swap_edges (G : SimpleGraph V) (a b x y : V) :
    G.twoSwitchSwap x y a b = G.twoSwitchSwap a b x y := by
  ext u v; simp only [twoSwitchSwap_adj, Sym2.eq_swap]; tauto

/-- Reversing both pairs `(a, b) ↦ (b, a)` and `(x, y) ↦ (y, x)` leaves `twoSwitchSwap`
unchanged. -/
theorem twoSwitchSwap_flip_edges (G : SimpleGraph V) (a b x y : V) :
    G.twoSwitchSwap b a y x = G.twoSwitchSwap a b x y := by
  ext u v; simp only [twoSwitchSwap_adj, Sym2.eq_swap]; tauto

/-- Reversing the quadruple `(a, b, x, y) ↦ (y, x, b, a)` leaves `twoSwitchSwap` unchanged. -/
theorem twoSwitchSwap_rev (G : SimpleGraph V) (a b x y : V) :
    G.twoSwitchSwap y x b a = G.twoSwitchSwap a b x y := by
  rw [twoSwitchSwap_swap_edges, twoSwitchSwap_flip_edges]

private lemma twoSwitchSwap_adj_fst {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) {w : V} :
    (G.twoSwitchSwap a b x y).Adj a w ↔ w = x ∨ (G.Adj a w ∧ w ≠ b) := by
  simp only [twoSwitchSwap_adj]
  have hnb : s(a, w) ≠ s(b, y) := sym2_ne_of_notMem h.ne_ab h.ne_ay
  have hnx : s(a, w) ≠ s(x, y) := sym2_ne_of_notMem h.ne_ax h.ne_ay
  constructor
  · rintro ⟨haw, (h1 | h2) | ⟨hadj, h3, _⟩⟩
    · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨hax, _⟩
      · exact Or.inl rfl
      · exact absurd hax h.ne_ax
    · exact absurd h2 hnb
    · refine Or.inr ⟨hadj, fun hwb ↦ h3 (hwb ▸ rfl)⟩
  · rintro (rfl | ⟨hadj, hwb⟩)
    · exact ⟨h.ne_ax, Or.inl (Or.inl rfl)⟩
    · refine ⟨hadj.ne, Or.inr ⟨hadj, fun heq ↦ ?_, hnx⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hab, _⟩
      · exact hwb rfl
      · exact h.ne_ab hab

/-- After performing a 2-switch on `G` along `(a, b, x, y)`, the quadruple `(a, x, b, y)` forms
a valid reverse 2-switch quadruple in `G.twoSwitchSwap a b x y`. -/
theorem IsTwoSwitchQuad.isTwoSwitchQuad_twoSwitchSwap {a b x y : V}
    (h : G.IsTwoSwitchQuad a b x y) :
    (G.twoSwitchSwap a b x y).IsTwoSwitchQuad a x b y := by
  refine ⟨nodup_four h.ne_ax h.ne_ab h.ne_ay h.ne_bx.symm h.ne_xy h.ne_by,
    by simp [h.ne_ax], by simp [h.ne_by], ?_, ?_⟩
  · rw [twoSwitchSwap_adj_fst h]
    rintro (hbx | ⟨_, hne⟩)
    · exact h.ne_bx hbx
    · exact hne rfl
  · rw [← twoSwitchSwap_swap_edges, twoSwitchSwap_adj_fst h.swap_edges]
    rintro (hxy | ⟨_, hne⟩)
    · exact h.ne_ay hxy.symm
    · exact hne rfl

/-- Performing the reverse 2-switch `(a, x, b, y)` on `G.twoSwitchSwap a b x y` recovers `G`. -/
theorem IsTwoSwitchQuad.twoSwitchSwap_twoSwitchSwap {a b x y : V}
    (h : G.IsTwoSwitchQuad a b x y) :
    (G.twoSwitchSwap a b x y).twoSwitchSwap a x b y = G := by
  ext u v
  simp only [twoSwitchSwap_adj]
  constructor
  · rintro ⟨_, (h1 | h2) | ⟨⟨_, (h3 | h4) | ⟨hadj, _⟩⟩, h7, h8⟩⟩
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact h.adj_ab; exact h.adj_ab.symm]
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact h.adj_xy; exact h.adj_xy.symm]
    · exact absurd h3 h7
    · exact absurd h4 h8
    · exact hadj
  · intro hadj
    refine ⟨hadj.ne, ?_⟩
    by_cases h1 : s(u, v) = s(a, b)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : s(u, v) = s(x, y)
      · exact Or.inl (Or.inr h2)
      · refine Or.inr ⟨⟨hadj.ne, Or.inr ⟨hadj, h1, h2⟩⟩, ?_, ?_⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact h.not_adj_ax hadj; exact h.not_adj_ax hadj.symm]
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact h.not_adj_by hadj; exact h.not_adj_by hadj.symm]

/-- Performing a valid 2-switch strictly changes the graph. -/
theorem IsTwoSwitchQuad.twoSwitchSwap_ne {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    G.twoSwitchSwap a b x y ≠ G := by
  intro heq
  have h1 : (G.twoSwitchSwap a b x y).Adj a b := by rw [heq]; exact h.adj_ab
  rw [twoSwitchSwap_adj_fst h] at h1
  rcases h1 with hbx | ⟨_, hne⟩
  · exact h.ne_bx hbx
  · exact hne rfl

/-- Any vertex outside `{a, b, x, y}` retains its exact adjacency in `G.twoSwitchSwap a b x y`. -/
theorem twoSwitchSwap_adj_of_notMem {a b x y u v : V}
    (hu : u ≠ a ∧ u ≠ b ∧ u ≠ x ∧ u ≠ y) :
    (G.twoSwitchSwap a b x y).Adj u v ↔ G.Adj u v := by
  simp only [twoSwitchSwap_adj]
  have hn1 := sym2_ne_of_notMem (v := v) hu.1 hu.2.2.1
  have hn2 := sym2_ne_of_notMem (v := v) hu.2.1 hu.2.2.2
  have hn3 := sym2_ne_of_notMem (v := v) hu.1 hu.2.1
  have hn4 := sym2_ne_of_notMem (v := v) hu.2.2.1 hu.2.2.2
  refine ⟨?_, fun hadj ↦ ⟨hadj.ne, Or.inr ⟨hadj, hn3, hn4⟩⟩⟩
  rintro ⟨_, (h | h) | ⟨hadj, _⟩⟩ <;> [exact absurd h hn1; exact absurd h hn2; exact hadj]

private lemma ncard_neighborSet_twoSwitchSwap_fst {a b x y : V}
    (h : G.IsTwoSwitchQuad a b x y) :
    ((G.twoSwitchSwap a b x y).neighborSet a).ncard = (G.neighborSet a).ncard := by
  have hset : (G.twoSwitchSwap a b x y).neighborSet a = insert x (G.neighborSet a \ {b}) := by
    ext w
    simp only [mem_neighborSet, twoSwitchSwap_adj_fst h, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
  rw [hset]
  exact Set.ncard_exchange h.not_adj_ax h.adj_ab

/-- A valid 2-switch preserves vertex degrees. -/
theorem degree_twoSwitchSwap_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x y : V} [DecidableRel (G.twoSwitchSwap a b x y).Adj]
    (h : G.IsTwoSwitchQuad a b x y) (v : V) :
    (G.twoSwitchSwap a b x y).degree v = G.degree v := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  by_cases hva : v = a
  · subst hva; exact ncard_neighborSet_twoSwitchSwap_fst h
  · by_cases hvb : v = b
    · subst hvb; rw [← twoSwitchSwap_flip_edges]
      exact ncard_neighborSet_twoSwitchSwap_fst h.flip_edges
    · by_cases hvx : v = x
      · subst hvx; rw [← twoSwitchSwap_swap_edges]
        exact ncard_neighborSet_twoSwitchSwap_fst h.swap_edges
      · by_cases hvy : v = y
        · subst hvy; rw [← twoSwitchSwap_rev]
          exact ncard_neighborSet_twoSwitchSwap_fst h.rev
        · have hset : (G.twoSwitchSwap a b x y).neighborSet v = G.neighborSet v := by
            ext w; simp only [mem_neighborSet]
            exact twoSwitchSwap_adj_of_notMem ⟨hva, hvb, hvx, hvy⟩
          rw [hset]

/-- Two graphs on `V` are *2-switch adjacent* if `G'` is obtained from `G` by a single valid
2-switch. -/
def IsTwoSwitchAdj (G G' : SimpleGraph V) : Prop :=
  ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧ G' = G.twoSwitchSwap a b x y

/-- Definitional expansion of `SimpleGraph.IsTwoSwitchAdj`. -/
lemma isTwoSwitchAdj_def (G G' : SimpleGraph V) :
    G.IsTwoSwitchAdj G' =
      ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧ G' = G.twoSwitchSwap a b x y := rfl

/-- Logical characterization of `SimpleGraph.IsTwoSwitchAdj`. -/
@[grind =]
theorem isTwoSwitchAdj_iff {G' : SimpleGraph V} :
    G.IsTwoSwitchAdj G' ↔
      ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧ G' = G.twoSwitchSwap a b x y := Iff.rfl

/-- Applying `twoSwitchSwap` along a valid 2-switch quadruple yields a 2-switch adjacent graph. -/
theorem twoSwitchSwap_isTwoSwitchAdj {a b x y : V} (h : G.IsTwoSwitchQuad a b x y) :
    G.IsTwoSwitchAdj (G.twoSwitchSwap a b x y) := ⟨a, b, x, y, h, rfl⟩

/-- 2-switch adjacency is symmetric. -/
theorem IsTwoSwitchAdj.symm {G' : SimpleGraph V} (h : G.IsTwoSwitchAdj G') :
    G'.IsTwoSwitchAdj G := by
  rcases h with ⟨a, b, x, y, hq, rfl⟩
  exact ⟨a, x, b, y, hq.isTwoSwitchQuad_twoSwitchSwap, hq.twoSwitchSwap_twoSwitchSwap.symm⟩

/-- Symmetry equivalence for `SimpleGraph.IsTwoSwitchAdj`. -/
theorem isTwoSwitchAdj_comm {G' : SimpleGraph V} :
    G.IsTwoSwitchAdj G' ↔ G'.IsTwoSwitchAdj G := ⟨IsTwoSwitchAdj.symm, IsTwoSwitchAdj.symm⟩

/-- 2-switch adjacent graphs are distinct. -/
theorem IsTwoSwitchAdj.ne {G' : SimpleGraph V} (h : G.IsTwoSwitchAdj G') : G ≠ G' := by
  rcases h with ⟨a, b, x, y, hq, rfl⟩; exact hq.twoSwitchSwap_ne.symm

/-- 2-switch adjacent graphs have identical vertex degrees. -/
theorem IsTwoSwitchAdj.degree_eq [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (h : G.IsTwoSwitchAdj G') (v : V) :
    G'.degree v = G.degree v := by
  rcases h with ⟨a, b, x, y, hq, rfl⟩
  classical
  have h1 := degree_twoSwitchSwap_eq G hq v
  simpa only [← ncard_neighborSet] using h1

/-- A vertex `v` is *active* in `G` if it participates in some 2-switch quadruple of `G`. -/
def IsActiveVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧ (v = a ∨ v = b ∨ v = x ∨ v = y)

/-- Definitional expansion of `SimpleGraph.IsActiveVertex`. -/
lemma isActiveVertex_def (G : SimpleGraph V) (v : V) :
    G.IsActiveVertex v =
      ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧ (v = a ∨ v = b ∨ v = x ∨ v = y) := rfl

/-- Logical characterization of `SimpleGraph.IsActiveVertex`. -/
@[grind =]
theorem isActiveVertex_iff {v : V} :
    G.IsActiveVertex v ↔
      ∃ a b x y : V, G.IsTwoSwitchQuad a b x y ∧ (v = a ∨ v = b ∨ v = x ∨ v = y) := Iff.rfl

/-- Graph isomorphisms preserve and reflect active vertices. -/
theorem Iso.isActiveVertex_iff (e : G ≃g H) {v : V} :
    H.IsActiveVertex (e v) ↔ G.IsActiveVertex v := by
  constructor
  · rintro ⟨a', b', x', y', hq, hv⟩
    refine ⟨e.symm a', e.symm b', e.symm x', e.symm y', ?_, ?_⟩
    · rw [← e.isTwoSwitchQuad_iff]; simpa using hq
    · rcases hv with h | h | h | h
      · exact Or.inl (by simp [← h])
      · exact Or.inr (Or.inl (by simp [← h]))
      · exact Or.inr (Or.inr (Or.inl (by simp [← h])))
      · exact Or.inr (Or.inr (Or.inr (by simp [← h])))
  · rintro ⟨a, b, x, y, hq, hv⟩
    refine ⟨e a, e b, e x, e y, e.isTwoSwitchQuad_iff.mpr hq, ?_⟩
    rcases hv with rfl | rfl | rfl | rfl <;> simp

/-- If `G` and `G'` are 2-switch adjacent and `u` changes adjacency to some neighbor `w`, then
`u` is active in `G`. -/
theorem IsTwoSwitchAdj.isActiveVertex_of_adj_ne {G' : SimpleGraph V} (h : G.IsTwoSwitchAdj G')
    {u w : V} (hne : G.Adj u w ≠ G'.Adj u w) : G.IsActiveVertex u := by
  rcases h with ⟨a, b, x, y, hq, rfl⟩
  by_contra hnot
  have hu : u ≠ a ∧ u ≠ b ∧ u ≠ x ∧ u ≠ y :=
    ⟨fun heq ↦ hnot ⟨a, b, x, y, hq, Or.inl heq⟩,
     fun heq ↦ hnot ⟨a, b, x, y, hq, Or.inr (Or.inl heq)⟩,
     fun heq ↦ hnot ⟨a, b, x, y, hq, Or.inr (Or.inr (Or.inl heq))⟩,
     fun heq ↦ hnot ⟨a, b, x, y, hq, Or.inr (Or.inr (Or.inr heq))⟩⟩
  exact hne (propext (twoSwitchSwap_adj_of_notMem hu).symm)

/-- A simple graph `G` is *active* if every vertex of `G` is active. -/
def IsActiveGraph (G : SimpleGraph V) : Prop := ∀ v, G.IsActiveVertex v

/-- Definitional expansion of `SimpleGraph.IsActiveGraph`. -/
lemma isActiveGraph_def (G : SimpleGraph V) : G.IsActiveGraph = ∀ v, G.IsActiveVertex v := rfl

/-- Logical characterization of `SimpleGraph.IsActiveGraph`. -/
@[grind =]
theorem isActiveGraph_iff : G.IsActiveGraph ↔ ∀ v, G.IsActiveVertex v := Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsActiveGraph`. -/
theorem Iso.isActiveGraph_iff (e : G ≃g H) : G.IsActiveGraph ↔ H.IsActiveGraph :=
  ⟨fun h w ↦ by simpa using (e.isActiveVertex_iff).mpr (h (e.symm w)),
    fun h v ↦ (e.isActiveVertex_iff).mp (h (e v))⟩

/-- A vertex `v` is *universal* in `G` if it is adjacent to every other vertex `w ≠ v`. -/
def IsUniversalVertex (G : SimpleGraph V) (v : V) : Prop := ∀ w, w ≠ v → G.Adj v w

/-- Definitional expansion of `SimpleGraph.IsUniversalVertex`. -/
lemma isUniversalVertex_def (G : SimpleGraph V) (v : V) :
    G.IsUniversalVertex v = ∀ w, w ≠ v → G.Adj v w := rfl

/-- Logical characterization of `SimpleGraph.IsUniversalVertex`. -/
@[grind =]
theorem isUniversalVertex_iff {v : V} : G.IsUniversalVertex v ↔ ∀ w, w ≠ v → G.Adj v w := Iff.rfl

/-- Graph isomorphisms preserve and reflect universal vertices. -/
theorem Iso.isUniversalVertex_iff (e : G ≃g H) {v : V} :
    H.IsUniversalVertex (e v) ↔ G.IsUniversalVertex v := by
  refine ⟨fun h w hw ↦ e.map_adj_iff.mp (h (e w) (e.injective.ne hw)), fun h w hw ↦ ?_⟩
  have hne : e.symm w ≠ v := fun hEq ↦ hw (by simp [← hEq])
  simpa using (e.map_adj_iff).mpr (h (e.symm w) hne)

/-- Every universal vertex is inactive (no universal vertex can belong to a 2-switch quadruple). -/
theorem IsUniversalVertex.not_isActiveVertex {v : V} (hv : G.IsUniversalVertex v) :
    ¬ G.IsActiveVertex v := by
  rintro ⟨a, b, x, y, hq, hmem⟩
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hq.not_adj_ax (hv x hq.ne_ax.symm)
  · exact hq.not_adj_by (hv y hq.ne_by.symm)
  · exact hq.not_adj_ax (hv a hq.ne_ax).symm
  · exact hq.not_adj_by (hv b hq.ne_by).symm

/-- Every isolated vertex (`G.neighborSet v = ∅`) is inactive. -/
theorem not_isActiveVertex_of_neighborSet_eq_empty {v : V} (hv : G.neighborSet v = ∅) :
    ¬ G.IsActiveVertex v := by
  have hnone : ∀ w, ¬ G.Adj v w := fun w hadj ↦ by
    have hmem : w ∈ G.neighborSet v := hadj; rw [hv] at hmem; exact hmem
  rintro ⟨a, b, x, y, hq, hmem⟩
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hnone b hq.adj_ab
  · exact hnone a hq.adj_ab.symm
  · exact hnone y hq.adj_xy
  · exact hnone x hq.adj_xy.symm

end TwoSwitch

/-! ### 2. Tyshkevich joins and indecomposability -/

section Tyshkevich

universe u

section TyshkevichJoin

variable {V₁ V₂ : Type*}

/-- The *Tyshkevich join* `Sp.tyshkevichJoin K H` on `V₁ ⊕ V₂`, preserving edges of `Sp` on `V₁`
and edges of `H` on `V₂`, and joining every vertex in `K ⊆ V₁` completely to every vertex of
`V₂`. -/
def tyshkevichJoin (Sp : SimpleGraph V₁) (K : Set V₁) (H : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj x y := match x, y with
    | .inl u, .inl v => Sp.Adj u v
    | .inr u, .inr v => H.Adj u v
    | .inl u, .inr _ => u ∈ K
    | .inr _, .inl u => u ∈ K
  symm := ⟨by rintro (u | u) (v | v) h <;> [exact h.symm; exact h; exact h; exact h.symm]⟩
  loopless := ⟨by rintro (u | v) h <;> [exact Sp.irrefl h; exact H.irrefl h]⟩

/-- Decidable adjacency instance for `SimpleGraph.tyshkevichJoin`. -/
instance instDecidableRelTyshkevichJoin (Sp : SimpleGraph V₁) (K : Set V₁) (H : SimpleGraph V₂)
    [DecidableRel Sp.Adj] [DecidablePred (· ∈ K)] [DecidableRel H.Adj] :
    DecidableRel (Sp.tyshkevichJoin K H).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (Sp.Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable (H.Adj u v))
  | .inl u, .inr _ => inferInstanceAs (Decidable (u ∈ K))
  | .inr _, .inl u => inferInstanceAs (Decidable (u ∈ K))

/-- Definitional expansion of `SimpleGraph.tyshkevichJoin`. -/
lemma tyshkevichJoin_def (Sp : SimpleGraph V₁) (K : Set V₁) (H : SimpleGraph V₂) :
    (Sp.tyshkevichJoin K H).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => Sp.Adj u v
      | .inr u, .inr v => H.Adj u v
      | .inl u, .inr _ => u ∈ K
      | .inr _, .inl u => u ∈ K := rfl

@[simp, grind =]
theorem tyshkevichJoin_adj_inl_inl {Sp : SimpleGraph V₁} {K : Set V₁} {H : SimpleGraph V₂}
    {u v : V₁} : (Sp.tyshkevichJoin K H).Adj (.inl u) (.inl v) ↔ Sp.Adj u v := Iff.rfl

@[simp, grind =]
theorem tyshkevichJoin_adj_inr_inr {Sp : SimpleGraph V₁} {K : Set V₁} {H : SimpleGraph V₂}
    {u v : V₂} : (Sp.tyshkevichJoin K H).Adj (.inr u) (.inr v) ↔ H.Adj u v := Iff.rfl

@[simp, grind =]
theorem tyshkevichJoin_adj_inl_inr {Sp : SimpleGraph V₁} {K : Set V₁} {H : SimpleGraph V₂}
    {u : V₁} {v : V₂} : (Sp.tyshkevichJoin K H).Adj (.inl u) (.inr v) ↔ u ∈ K := Iff.rfl

@[simp, grind =]
theorem tyshkevichJoin_adj_inr_inl {Sp : SimpleGraph V₁} {K : Set V₁} {H : SimpleGraph V₂}
    {u : V₁} {v : V₂} : (Sp.tyshkevichJoin K H).Adj (.inr v) (.inl u) ↔ u ∈ K := Iff.rfl

/-- If `(K, I)` is a split partition of `Sp` and `(K', I')` is a split partition of `H`, then
`(Sum.inl '' K ∪ Sum.inr '' K', Sum.inl '' I ∪ Sum.inr '' I')` is a split partition of
`Sp.tyshkevichJoin K H`. -/
theorem IsSplitPartition.tyshkevichJoin {Sp : SimpleGraph V₁} {K I : Set V₁}
    {H : SimpleGraph V₂} {K' I' : Set V₂}
    (hSp : Sp.IsSplitPartition K I) (hH : H.IsSplitPartition K' I') :
    (Sp.tyshkevichJoin K H).IsSplitPartition
      (Sum.inl '' K ∪ Sum.inr '' K') (Sum.inl '' I ∪ Sum.inr '' I') := by
  have hinl {A : Set V₁} {B : Set V₂} {x : V₁} :
      .inl x ∈ Sum.inl '' A ∪ Sum.inr '' B ↔ x ∈ A := by simp
  have hinr {A : Set V₁} {B : Set V₂} {y : V₂} :
      .inr y ∈ Sum.inl '' A ∪ Sum.inr '' B ↔ y ∈ B := by simp
  refine isSplitPartition_iff.mpr ⟨Set.disjoint_left.mpr ?_, Set.ext ?_, ?_, ?_⟩
  · rintro (x | y) hl hr
    · exact Set.disjoint_left.mp hSp.disjoint (hinl.mp hl) (hinl.mp hr)
    · exact Set.disjoint_left.mp hH.disjoint (hinr.mp hl) (hinr.mp hr)
  · rintro (x | y) <;> simp [hinl, hinr, hSp.mem_or_mem, hH.mem_or_mem]
  · rintro (x₁ | y₁) h1 (x₂ | y₂) h2 hne
    · exact hSp.isClique (hinl.mp h1) (hinl.mp h2) fun h ↦ hne (congrArg Sum.inl h)
    · exact hinl.mp h1
    · exact hinl.mp h2
    · exact hH.isClique (hinr.mp h1) (hinr.mp h2) fun h ↦ hne (congrArg Sum.inr h)
  · rintro (x₁ | y₁) h1 (x₂ | y₂) h2 hne
    · exact hSp.isIndepSet (hinl.mp h1) (hinl.mp h2) fun h ↦ hne (congrArg Sum.inl h)
    · exact fun hK ↦ Set.disjoint_left.mp hSp.disjoint hK (hinl.mp h1)
    · exact fun hK ↦ Set.disjoint_left.mp hSp.disjoint hK (hinl.mp h2)
    · exact hH.isIndepSet (hinr.mp h1) (hinr.mp h2) fun h ↦ hne (congrArg Sum.inr h)

/-- The Tyshkevich join `Sp.tyshkevichJoin K H` is split whenever `(K, I)` is a split partition
of `Sp` and `H` is split. -/
theorem IsSplitPartition.isSplit_tyshkevichJoin {Sp : SimpleGraph V₁} {K I : Set V₁}
    {H : SimpleGraph V₂} (hSp : Sp.IsSplitPartition K I) (hH : H.IsSplit) :
    (Sp.tyshkevichJoin K H).IsSplit := by
  rcases hH with ⟨K', I', hH'⟩
  exact ⟨_, _, hSp.tyshkevichJoin hH'⟩

end TyshkevichJoin

section TyshkevichDecomp

/-- A simple graph `G` on `V : Type u` is *Tyshkevich decomposable* if it is isomorphic to a
nontrivial Tyshkevich join `Sp.tyshkevichJoin K H` where `(K, I)` is a split partition of `Sp`
and both `V₁, V₂ : Type u` are nonempty. -/
def IsTyshkevichDecomposable {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (V₁ V₂ : Type u), Nonempty V₁ ∧ Nonempty V₂ ∧
    ∃ (Sp : SimpleGraph V₁) (K I : Set V₁) (H : SimpleGraph V₂),
      Sp.IsSplitPartition K I ∧ Nonempty (G ≃g Sp.tyshkevichJoin K H)

/-- Definitional expansion of `SimpleGraph.IsTyshkevichDecomposable`. -/
lemma isTyshkevichDecomposable_def {V : Type u} (G : SimpleGraph V) :
    G.IsTyshkevichDecomposable =
      (∃ (V₁ V₂ : Type u), Nonempty V₁ ∧ Nonempty V₂ ∧
        ∃ (Sp : SimpleGraph V₁) (K I : Set V₁) (H : SimpleGraph V₂),
          Sp.IsSplitPartition K I ∧ Nonempty (G ≃g Sp.tyshkevichJoin K H)) := rfl

/-- Logical characterization of `SimpleGraph.IsTyshkevichDecomposable`. -/
@[grind =]
theorem isTyshkevichDecomposable_iff {V : Type u} {G : SimpleGraph V} :
    G.IsTyshkevichDecomposable ↔
      ∃ (V₁ V₂ : Type u), Nonempty V₁ ∧ Nonempty V₂ ∧
        ∃ (Sp : SimpleGraph V₁) (K I : Set V₁) (H : SimpleGraph V₂),
          Sp.IsSplitPartition K I ∧ Nonempty (G ≃g Sp.tyshkevichJoin K H) := Iff.rfl

/-- A simple graph `G` is *Tyshkevich indecomposable* if it is not Tyshkevich decomposable. -/
def IsTyshkevichIndecomposable {V : Type u} (G : SimpleGraph V) : Prop :=
  ¬ G.IsTyshkevichDecomposable

/-- Definitional expansion of `SimpleGraph.IsTyshkevichIndecomposable`. -/
lemma isTyshkevichIndecomposable_def {V : Type u} (G : SimpleGraph V) :
    G.IsTyshkevichIndecomposable = ¬ G.IsTyshkevichDecomposable := rfl

/-- Logical characterization of `SimpleGraph.IsTyshkevichIndecomposable`. -/
@[grind =]
theorem isTyshkevichIndecomposable_iff {V : Type u} {G : SimpleGraph V} :
    G.IsTyshkevichIndecomposable ↔ ¬ G.IsTyshkevichDecomposable := Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTyshkevichDecomposable`. -/
theorem Iso.isTyshkevichDecomposable_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.IsTyshkevichDecomposable ↔ H.IsTyshkevichDecomposable := by
  constructor
  · rintro ⟨V₁, V₂, hV₁, hV₂, Sp, K, I, F, hKI, ⟨e'⟩⟩
    exact ⟨V₁, V₂, hV₁, hV₂, Sp, K, I, F, hKI, ⟨e.symm.trans e'⟩⟩
  · rintro ⟨V₁, V₂, hV₁, hV₂, Sp, K, I, F, hKI, ⟨e'⟩⟩
    exact ⟨V₁, V₂, hV₁, hV₂, Sp, K, I, F, hKI, ⟨e.trans e'⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTyshkevichIndecomposable`. -/
theorem Iso.isTyshkevichIndecomposable_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.IsTyshkevichIndecomposable ↔ H.IsTyshkevichIndecomposable :=
  not_congr e.isTyshkevichDecomposable_iff

/-- Every Tyshkevich join of nonempty graphs along a split partition is Tyshkevich decomposable.
-/
theorem isTyshkevichDecomposable_tyshkevichJoin {V₁ V₂ : Type u} [Nonempty V₁] [Nonempty V₂]
    {Sp : SimpleGraph V₁} {K I : Set V₁} (hKI : Sp.IsSplitPartition K I)
    (H : SimpleGraph V₂) :
    (Sp.tyshkevichJoin K H).IsTyshkevichDecomposable :=
  ⟨V₁, V₂, ‹_›, ‹_›, Sp, K, I, H, hKI, ⟨Iso.refl⟩⟩

/-- Every graph on a subsingleton vertex type is Tyshkevich indecomposable. -/
theorem isTyshkevichIndecomposable_of_subsingleton {V : Type u} [Subsingleton V]
    (G : SimpleGraph V) : G.IsTyshkevichIndecomposable := by
  rintro ⟨V₁, V₂, ⟨v₁⟩, ⟨v₂⟩, _, _, _, _, _, ⟨e⟩⟩
  exact absurd (e.symm.injective (Subsingleton.elim (e.symm (.inl v₁)) (e.symm (.inr v₂))))
    Sum.inl_ne_inr

end TyshkevichDecomp

end Tyshkevich

/-! ### 3. Split-graph factor graphs and flow configurations -/

section FactorGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The factor-graph edge multiplicity `σ_{uv} = |N(u) \ N(v)| * |N(v) \ N(u)|` between
vertices `u` and `v` in `G`. -/
noncomputable def splitFactorMult (G : SimpleGraph V) (u v : V) : ℕ :=
  (G.neighborSet u \ G.neighborSet v).ncard * (G.neighborSet v \ G.neighborSet u).ncard

/-- Definitional expansion of `SimpleGraph.splitFactorMult`. -/
lemma splitFactorMult_def (G : SimpleGraph V) (u v : V) :
    G.splitFactorMult u v =
      (G.neighborSet u \ G.neighborSet v).ncard * (G.neighborSet v \ G.neighborSet u).ncard := rfl

/-- Symmetry of `SimpleGraph.splitFactorMult`. -/
theorem splitFactorMult_comm (G : SimpleGraph V) (u v : V) :
    G.splitFactorMult u v = G.splitFactorMult v u := Nat.mul_comm _ _

/-- `G.splitFactorMult u u = 0` for every vertex `u`. -/
@[simp, grind =]
theorem splitFactorMult_self (G : SimpleGraph V) (u : V) : G.splitFactorMult u u = 0 := by
  simp [splitFactorMult_def]

/-- Degree-intersection formula `σ_{uv} = (d_u - |N_u ∩ N_v|) * (d_v - |N_u ∩ N_v|)`. -/
theorem splitFactorMult_eq_degree_sub_ncard_inter [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    G.splitFactorMult u v =
      (G.degree u - (G.neighborSet u ∩ G.neighborSet v).ncard) *
        (G.degree v - (G.neighborSet u ∩ G.neighborSet v).ncard) := by
  rw [splitFactorMult_def, Set.ncard_sdiff'', Set.ncard_sdiff'', G.ncard_neighborSet u,
    G.ncard_neighborSet v, Set.inter_comm (G.neighborSet v)]

/-- On a finite vertex type, `0 < G.splitFactorMult u v` if and only if both private neighborhoods
`N(u) \ N(v)` and `N(v) \ N(u)` are nonempty. -/
theorem splitFactorMult_pos_iff [Finite V] {u v : V} :
    0 < G.splitFactorMult u v ↔
      (G.neighborSet u \ G.neighborSet v).Nonempty ∧
        (G.neighborSet v \ G.neighborSet u).Nonempty := by
  rw [splitFactorMult_def, Nat.pos_iff_ne_zero, mul_ne_zero_iff, ← Nat.pos_iff_ne_zero,
    ← Nat.pos_iff_ne_zero]
  exact and_congr Set.ncard_pos Set.ncard_pos

/-- On a finite vertex type, `0 < G.splitFactorMult u v` if and only if neither `N(u)` nor `N(v)`
is a subset of the other. -/
theorem splitFactorMult_pos_iff_not_subset [Finite V] {u v : V} :
    0 < G.splitFactorMult u v ↔
      ¬ G.neighborSet u ⊆ G.neighborSet v ∧ ¬ G.neighborSet v ⊆ G.neighborSet u := by
  rw [splitFactorMult_pos_iff, Set.sdiff_nonempty, Set.sdiff_nonempty]

/-- In any split partition `(K, I)` of `G`, every 2-switch quadruple `(a, b, x, y)` places two
opposite-edge endpoints in `I` and the remaining two in `K`. -/
theorem IsSplitPartition.two_mem_indep_of_isTwoSwitchQuad {K I : Set V}
    (hKI : G.IsSplitPartition K I) {a b x y : V} (hq : G.IsTwoSwitchQuad a b x y) :
    (a ∈ I ∧ y ∈ I ∧ b ∈ K ∧ x ∈ K) ∨ (b ∈ I ∧ x ∈ I ∧ a ∈ K ∧ y ∈ K) := by
  have mem_K {u v : V} (hu : u ∈ I) (hadj : G.Adj u v) : v ∈ K :=
    (hKI.mem_or_mem v).resolve_right fun hv ↦ hKI.isIndepSet hu hv hadj.ne hadj
  have mem_I {u v : V} (hu : u ∈ K) (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : v ∈ I :=
    (hKI.mem_or_mem v).resolve_left fun hv ↦ hnadj (hKI.isClique hu hv hne)
  rcases hKI.mem_or_mem a with haK | haI
  · have hxI : x ∈ I := mem_I haK hq.ne_ax hq.not_adj_ax
    have hyK : y ∈ K := mem_K hxI hq.adj_xy
    exact Or.inr ⟨mem_I hyK hq.ne_by.symm (fun h ↦ hq.not_adj_by h.symm), hxI, haK, hyK⟩
  · have hbK : b ∈ K := mem_K haI hq.adj_ab
    have hyI : y ∈ I := mem_I hbK hq.ne_by hq.not_adj_by
    exact Or.inl ⟨haI, hyI, hbK, mem_K hyI hq.adj_xy.symm⟩

/-- Every 2-switch quadruple in a split graph `(G, K, I)` has exactly `2` vertices in `I`. -/
theorem IsSplitPartition.ncard_inter_indep_of_isTwoSwitchQuad {K I : Set V}
    (hKI : G.IsSplitPartition K I) {a b x y : V} (hq : G.IsTwoSwitchQuad a b x y) :
    (({a, b, x, y} : Set V) ∩ I).ncard = 2 := by
  have disj {u : V} (huK : u ∈ K) : u ∉ I := Set.disjoint_left.mp hKI.disjoint huK
  rcases hKI.two_mem_indep_of_isTwoSwitchQuad hq with
    ⟨haI, hyI, hbK, hxK⟩ | ⟨hbI, hxI, haK, hyK⟩
  · have hset : ({a, b, x, y} : Set V) ∩ I = {a, y} := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, hv⟩ <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hv (disj hbK) |
            exact absurd hv (disj hxK),
        by rintro (rfl | rfl) <;>
          [exact ⟨Or.inl rfl, haI⟩; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyI⟩]⟩
    rw [hset, Set.ncard_pair hq.ne_ay]
  · have hset : ({a, b, x, y} : Set V) ∩ I = {b, x} := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, hv⟩ <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hv (disj haK) |
            exact absurd hv (disj hyK),
        by rintro (rfl | rfl) <;>
          [exact ⟨Or.inr (Or.inl rfl), hbI⟩; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxI⟩]⟩
    rw [hset, Set.ncard_pair hq.ne_bx]

/-- Every 2-switch quadruple in a split graph `(G, K, I)` has exactly `2` vertices in `K`. -/
theorem IsSplitPartition.ncard_inter_clique_of_isTwoSwitchQuad {K I : Set V}
    (hKI : G.IsSplitPartition K I) {a b x y : V} (hq : G.IsTwoSwitchQuad a b x y) :
    (({a, b, x, y} : Set V) ∩ K).ncard = 2 := by
  have hset : ({a, b, x, y} : Set V) = {a, x, b, y} := by
    ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset]
  exact hKI.compl.ncard_inter_indep_of_isTwoSwitchQuad hq.compl

/-- Given distinct vertices `u, v ∈ I` in a split partition `(K, I)` and private neighbors
`k₁ ∈ N(u) \ N(v)` and `k₂ ∈ N(v) \ N(u)`, `(u, k₁, k₂, v)` is a valid 2-switch quadruple. -/
theorem IsSplitPartition.isTwoSwitchQuad_of_mem_sdiff {K I : Set V}
    (hKI : G.IsSplitPartition K I) {u v k₁ k₂ : V} (huI : u ∈ I) (hvI : v ∈ I) (huv : u ≠ v)
    (hk₁ : k₁ ∈ G.neighborSet u \ G.neighborSet v)
    (hk₂ : k₂ ∈ G.neighborSet v \ G.neighborSet u) :
    G.IsTwoSwitchQuad u k₁ k₂ v := by
  have huk₁ : G.Adj u k₁ := hk₁.1
  have hvk₂ : G.Adj v k₂ := hk₂.1
  have hk₁K : k₁ ∈ K := (hKI.mem_or_mem k₁).resolve_right fun h ↦
    hKI.isIndepSet huI h huk₁.ne huk₁
  have hk₂K : k₂ ∈ K := (hKI.mem_or_mem k₂).resolve_right fun h ↦
    hKI.isIndepSet hvI h hvk₂.ne hvk₂
  have huk₂_ne : u ≠ k₂ := fun heq ↦ Set.disjoint_left.mp hKI.disjoint hk₂K (heq ▸ huI)
  have hvk₁_ne : v ≠ k₁ := fun heq ↦ Set.disjoint_left.mp hKI.disjoint hk₁K (heq ▸ hvI)
  have hk₁k₂_ne : k₁ ≠ k₂ := fun heq ↦ hk₁.2 (heq ▸ hvk₂)
  exact ⟨nodup_four huk₁.ne huk₂_ne huv hk₁k₂_ne hvk₁_ne.symm hvk₂.ne.symm,
    huk₁, hvk₂.symm, hk₂.2, fun hadj ↦ hk₁.2 hadj.symm⟩

/-- In the 2-switch `G.twoSwitchSwap u k₁ k₂ v` determined by `k₁ ∈ N(u) \ N(v)` and
`k₂ ∈ N(v) \ N(u)`, `k₁` (respectively `k₂`) is the unique neighbor of `u` (respectively `v`) in
`G` that becomes non-adjacent after the swap. -/
theorem IsSplitPartition.existsUnique_diff_adj_twoSwitchSwap {K I : Set V}
    (hKI : G.IsSplitPartition K I) {u v k₁ k₂ : V} (huI : u ∈ I) (hvI : v ∈ I) (huv : u ≠ v)
    (hk₁ : k₁ ∈ G.neighborSet u \ G.neighborSet v)
    (hk₂ : k₂ ∈ G.neighborSet v \ G.neighborSet u) :
    (∀ w, G.Adj u w ∧ ¬ (G.twoSwitchSwap u k₁ k₂ v).Adj u w ↔ w = k₁) ∧
      (∀ w, G.Adj v w ∧ ¬ (G.twoSwitchSwap u k₁ k₂ v).Adj v w ↔ w = k₂) := by
  have hq := hKI.isTwoSwitchQuad_of_mem_sdiff huI hvI huv hk₁ hk₂
  constructor
  · intro w
    rw [twoSwitchSwap_adj_fst hq]
    refine ⟨fun ⟨hadj, hn⟩ ↦ by_contra fun hne ↦ hn (Or.inr ⟨hadj, hne⟩), ?_⟩
    rintro rfl
    exact ⟨hq.adj_ab, fun h ↦ by rcases h with h | ⟨_, hne⟩ <;> [exact hq.ne_bx h; exact hne rfl]⟩
  · intro w
    rw [← twoSwitchSwap_rev, twoSwitchSwap_adj_fst hq.rev]
    refine ⟨fun ⟨hadj, hn⟩ ↦ by_contra fun hne ↦ hn (Or.inr ⟨hadj, hne⟩), ?_⟩
    rintro rfl
    exact ⟨hq.adj_xy.symm, fun h ↦ by
      rcases h with h | ⟨_, hne⟩ <;> [exact hq.ne_bx h.symm; exact hne rfl]⟩

/-- Any 2-switch adjacent graph `G'` changing adjacency at both `u ∈ I` and `v ∈ I` (`u ≠ v`)
arises as `G.twoSwitchSwap u k₁ k₂ v` for private neighbors `k₁ ∈ N(u) \ N(v)` and
`k₂ ∈ N(v) \ N(u)`. -/
theorem IsSplitPartition.exists_sdiff_eq_twoSwitchSwap {K I : Set V}
    (hKI : G.IsSplitPartition K I) {u v : V} (huI : u ∈ I) (hvI : v ∈ I) (huv : u ≠ v)
    {G' : SimpleGraph V} (hG' : G.IsTwoSwitchAdj G')
    (huDiff : ∃ w, G.Adj u w ≠ G'.Adj u w) (hvDiff : ∃ w, G.Adj v w ≠ G'.Adj v w) :
    ∃ (k₁ : ↥(G.neighborSet u \ G.neighborSet v))
      (k₂ : ↥(G.neighborSet v \ G.neighborSet u)),
      G' = G.twoSwitchSwap u k₁.1 k₂.1 v := by
  rcases hG' with ⟨a, b, x, y, hq, rfl⟩
  have mem_quad {z : V} (hz : ∃ w, G.Adj z w ≠ (G.twoSwitchSwap a b x y).Adj z w) :
      z = a ∨ z = b ∨ z = x ∨ z = y := by
    by_contra hnot; push Not at hnot; rcases hz with ⟨w, hw⟩
    exact hw (propext (twoSwitchSwap_adj_of_notMem hnot).symm)
  rcases hKI.two_mem_indep_of_isTwoSwitchQuad hq with
    ⟨haI, hyI, hbK, hxK⟩ | ⟨hbI, hxI, haK, hyK⟩
  · have hu_ay : u = a ∨ u = y := by
      rcases mem_quad huDiff with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd huI (Set.disjoint_left.mp hKI.disjoint hbK) |
          exact absurd huI (Set.disjoint_left.mp hKI.disjoint hxK)
    have hv_ay : v = a ∨ v = y := by
      rcases mem_quad hvDiff with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd hvI (Set.disjoint_left.mp hKI.disjoint hbK) |
          exact absurd hvI (Set.disjoint_left.mp hKI.disjoint hxK)
    rcases hu_ay with rfl | rfl <;> rcases hv_ay with rfl | rfl
    · exact absurd rfl huv
    · exact ⟨⟨b, hq.adj_ab, fun h ↦ hq.not_adj_by h.symm⟩,
        ⟨x, hq.adj_xy.symm, hq.not_adj_ax⟩, rfl⟩
    · exact ⟨⟨x, hq.adj_xy.symm, hq.not_adj_ax⟩,
        ⟨b, hq.adj_ab, fun h ↦ hq.not_adj_by h.symm⟩, (twoSwitchSwap_rev G _ _ _ _).symm⟩
    · exact absurd rfl huv
  · have hu_bx : u = b ∨ u = x := by
      rcases mem_quad huDiff with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd huI (Set.disjoint_left.mp hKI.disjoint haK) |
          exact absurd huI (Set.disjoint_left.mp hKI.disjoint hyK)
    have hv_bx : v = b ∨ v = x := by
      rcases mem_quad hvDiff with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd hvI (Set.disjoint_left.mp hKI.disjoint haK) |
          exact absurd hvI (Set.disjoint_left.mp hKI.disjoint hyK)
    rcases hu_bx with rfl | rfl <;> rcases hv_bx with rfl | rfl
    · exact absurd rfl huv
    · exact ⟨⟨a, hq.adj_ab.symm, fun h ↦ hq.not_adj_ax h.symm⟩,
        ⟨y, hq.adj_xy, hq.not_adj_by⟩, (twoSwitchSwap_flip_edges G _ _ _ _).symm⟩
    · exact ⟨⟨y, hq.adj_xy, hq.not_adj_by⟩,
        ⟨a, hq.adj_ab.symm, fun h ↦ hq.not_adj_ax h.symm⟩,
        (twoSwitchSwap_swap_edges G _ _ _ _).symm⟩
    · exact absurd rfl huv

/-- Explicit bijection between `(N(u) \ N(v)) × (N(v) \ N(u))` and the set of graphs 2-switch
adjacent to `G` in which both `u` and `v` change adjacency, for distinct vertices `u, v ∈ I` in
a split partition `(K, I)` of `G`. -/
noncomputable def IsSplitPartition.twoSwitchAdjEquiv {K I : Set V}
    (hKI : G.IsSplitPartition K I) {u v : V} (huI : u ∈ I) (hvI : v ∈ I) (huv : u ≠ v) :
    ↥(G.neighborSet u \ G.neighborSet v) × ↥(G.neighborSet v \ G.neighborSet u) ≃
      {G' : SimpleGraph V //
        G.IsTwoSwitchAdj G' ∧ (∃ w, G.Adj u w ≠ G'.Adj u w) ∧ (∃ w, G.Adj v w ≠ G'.Adj v w)} where
  toFun p :=
    have huw := hKI.existsUnique_diff_adj_twoSwitchSwap huI hvI huv p.1.2 p.2.2
    ⟨G.twoSwitchSwap u p.1.1 p.2.1 v,
      twoSwitchSwap_isTwoSwitchAdj
        (hKI.isTwoSwitchQuad_of_mem_sdiff huI hvI huv p.1.2 p.2.2),
      ⟨p.1.1, fun heq ↦ ((huw.1 p.1.1).mpr rfl).2 (heq ▸ ((huw.1 p.1.1).mpr rfl).1)⟩,
      ⟨p.2.1, fun heq ↦ ((huw.2 p.2.1).mpr rfl).2 (heq ▸ ((huw.2 p.2.1).mpr rfl).1)⟩⟩
  invFun G' := by
    classical
    have hex := hKI.exists_sdiff_eq_twoSwitchSwap huI hvI huv G'.2.1 G'.2.2.1 G'.2.2.2
    exact (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  left_inv p := by
    classical
    have hmem1 := hKI.existsUnique_diff_adj_twoSwitchSwap huI hvI huv p.1.2 p.2.2
    have hex := hKI.exists_sdiff_eq_twoSwitchSwap huI hvI huv
      (twoSwitchSwap_isTwoSwitchAdj (hKI.isTwoSwitchQuad_of_mem_sdiff huI hvI huv p.1.2 p.2.2))
      ⟨p.1.1, fun heq ↦ ((hmem1.1 p.1.1).mpr rfl).2 (heq ▸ ((hmem1.1 p.1.1).mpr rfl).1)⟩
      ⟨p.2.1, fun heq ↦ ((hmem1.2 p.2.1).mpr rfl).2 (heq ▸ ((hmem1.2 p.2.1).mpr rfl).1)⟩
    let k₁ := Classical.choose hex
    let k₂ := Classical.choose (Classical.choose_spec hex)
    have hspec : G.twoSwitchSwap u p.1.1 p.2.1 v = G.twoSwitchSwap u k₁.1 k₂.1 v :=
      Classical.choose_spec (Classical.choose_spec hex)
    have hmem2 := hKI.existsUnique_diff_adj_twoSwitchSwap huI hvI huv k₁.2 k₂.2
    have hk₁_eq : k₁ = p.1 := Subtype.ext <| (hmem1.1 k₁.1).mp <| by
      simpa only [← hspec] using (hmem2.1 k₁.1).mpr rfl
    have hk₂_eq : k₂ = p.2 := Subtype.ext <| (hmem1.2 k₂.1).mp <| by
      simpa only [← hspec] using (hmem2.2 k₂.1).mpr rfl
    exact Prod.ext hk₁_eq hk₂_eq
  right_inv G' := by
    classical
    apply Subtype.ext; dsimp only
    exact (Classical.choose_spec (Classical.choose_spec
      (hKI.exists_sdiff_eq_twoSwitchSwap huI hvI huv G'.2.1 G'.2.2.1 G'.2.2.2))).symm

/-- Forward evaluation of `SimpleGraph.IsSplitPartition.twoSwitchAdjEquiv`. -/
@[simp]
theorem IsSplitPartition.twoSwitchAdjEquiv_apply {K I : Set V}
    (hKI : G.IsSplitPartition K I) {u v : V} (huI : u ∈ I) (hvI : v ∈ I) (huv : u ≠ v)
    (p : ↥(G.neighborSet u \ G.neighborSet v) × ↥(G.neighborSet v \ G.neighborSet u)) :
    (hKI.twoSwitchAdjEquiv huI hvI huv p : SimpleGraph V) = G.twoSwitchSwap u p.1.1 p.2.1 v :=
  rfl

/-- Inverse evaluation of `SimpleGraph.IsSplitPartition.twoSwitchAdjEquiv` on an explicit
`twoSwitchSwap`. -/
@[simp]
theorem IsSplitPartition.twoSwitchAdjEquiv_symm_apply {K I : Set V}
    (hKI : G.IsSplitPartition K I) {u v : V} (huI : u ∈ I) (hvI : v ∈ I) (huv : u ≠ v)
    (k₁ : ↥(G.neighborSet u \ G.neighborSet v)) (k₂ : ↥(G.neighborSet v \ G.neighborSet u))
    (hmem : G.IsTwoSwitchAdj (G.twoSwitchSwap u k₁.1 k₂.1 v) ∧
      (∃ w, G.Adj u w ≠ (G.twoSwitchSwap u k₁.1 k₂.1 v).Adj u w) ∧
      (∃ w, G.Adj v w ≠ (G.twoSwitchSwap u k₁.1 k₂.1 v).Adj v w)) :
    (hKI.twoSwitchAdjEquiv huI hvI huv).symm ⟨G.twoSwitchSwap u k₁.1 k₂.1 v, hmem⟩ = (k₁, k₂) :=
  (hKI.twoSwitchAdjEquiv huI hvI huv).symm_apply_eq.mpr (Subtype.ext rfl)

/-- For distinct vertices `u, v ∈ I` in a split partition `(K, I)` of `G`, the number of
2-switches changing adjacency at both `u` and `v` equals `G.splitFactorMult u v`. -/
theorem IsSplitPartition.ncard_twoSwitchAdj_eq_splitFactorMult {K I : Set V}
    (hKI : G.IsSplitPartition K I) {u v : V} (huI : u ∈ I) (hvI : v ∈ I) (huv : u ≠ v) :
    {G' : SimpleGraph V |
      G.IsTwoSwitchAdj G' ∧ (∃ w, G.Adj u w ≠ G'.Adj u w) ∧
        (∃ w, G.Adj v w ≠ G'.Adj v w)}.ncard = G.splitFactorMult u v := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card {G' : SimpleGraph V //
    G.IsTwoSwitchAdj G' ∧ (∃ w, G.Adj u w ≠ G'.Adj u w) ∧ (∃ w, G.Adj v w ≠ G'.Adj v w)} =
    G.splitFactorMult u v
  rw [← Nat.card_congr (hKI.twoSwitchAdjEquiv huI hvI huv), Nat.card_prod,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, splitFactorMult_def]

/-- The *split-graph factor graph* `Φ(G, I)` on vertex subtype `↥I`, joining distinct `u, v ∈ I`
whenever `0 < G.splitFactorMult u.1 v.1`. -/
def splitFactorGraph (G : SimpleGraph V) (I : Set V) : SimpleGraph ↥I where
  Adj u v := u ≠ v ∧ 0 < G.splitFactorMult u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, G.splitFactorMult_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.splitFactorGraph`. -/
lemma splitFactorGraph_def (G : SimpleGraph V) (I : Set V) :
    G.splitFactorGraph I =
      { Adj := fun u v ↦ u ≠ v ∧ 0 < G.splitFactorMult u.1 v.1
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, G.splitFactorMult_comm _ _ ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.splitFactorGraph`. -/
@[simp, grind =]
theorem splitFactorGraph_adj {I : Set V} {u v : ↥I} :
    (G.splitFactorGraph I).Adj u v ↔ u ≠ v ∧ 0 < G.splitFactorMult u.1 v.1 := Iff.rfl

/-- On a finite vertex type, `u` and `v` are adjacent in `G.splitFactorGraph I` if and only if
their neighbor sets in `G` are incomparable under inclusion. -/
theorem splitFactorGraph_adj_iff_not_subset [Finite V] {I : Set V} {u v : ↥I} :
    (G.splitFactorGraph I).Adj u v ↔
      ¬ G.neighborSet u.1 ⊆ G.neighborSet v.1 ∧ ¬ G.neighborSet v.1 ⊆ G.neighborSet u.1 := by
  rw [splitFactorGraph_adj, ← splitFactorMult_pos_iff_not_subset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  rw [heq, splitFactorMult_self] at h
  exact (Nat.not_lt_zero 0 h).elim

/-- Directed arc predicate for the *flow configuration* `vec(Φ)(G, I)`: an arc from `u` to `v`
exists iff `u ≠ v`, `0 < G.splitFactorMult u.1 v.1`, and `G.degree u.1 ≤ G.degree v.1`. -/
def splitFlowArc [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Set V)
    (u v : ↥I) : Prop :=
  u ≠ v ∧ 0 < G.splitFactorMult u.1 v.1 ∧ G.degree u.1 ≤ G.degree v.1

/-- Definitional expansion of `SimpleGraph.splitFlowArc`. -/
lemma splitFlowArc_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Set V)
    (u v : ↥I) :
    G.splitFlowArc I u v =
      (u ≠ v ∧ 0 < G.splitFactorMult u.1 v.1 ∧ G.degree u.1 ≤ G.degree v.1) := rfl

/-- Logical characterization of `SimpleGraph.splitFlowArc`. -/
@[simp, grind =]
theorem splitFlowArc_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {I : Set V}
    {u v : ↥I} :
    G.splitFlowArc I u v ↔
      u ≠ v ∧ 0 < G.splitFactorMult u.1 v.1 ∧ G.degree u.1 ≤ G.degree v.1 := Iff.rfl

/-- Characterization of `SimpleGraph.splitFlowArc` via adjacency in `G.splitFactorGraph I`. -/
theorem splitFlowArc_iff_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {I : Set V}
    {u v : ↥I} :
    G.splitFlowArc I u v ↔ (G.splitFactorGraph I).Adj u v ∧ G.degree u.1 ≤ G.degree v.1 := by
  rw [splitFlowArc_iff, splitFactorGraph_adj, and_assoc]

end FactorGraph

/-! ### 4. Concrete `[Nontrivial]` witnesses on `Fin 4` -/

section Witnesses

/-- `(0, 1, 2, 3)` is a valid 2-switch quadruple in `pathGraph 4`. -/
theorem isTwoSwitchQuad_pathGraph_four : (pathGraph 4).IsTwoSwitchQuad 0 1 2 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Every vertex of `pathGraph 4` is active. -/
theorem isActiveGraph_pathGraph_four : (pathGraph 4).IsActiveGraph := by
  intro v; refine ⟨0, 1, 2, 3, isTwoSwitchQuad_pathGraph_four, ?_⟩; fin_cases v <;> simp

/-- Every vertex of `⊤ : SimpleGraph (Fin 4)` is universal. -/
theorem isUniversalVertex_top_fin_four (v : Fin 4) :
    (⊤ : SimpleGraph (Fin 4)).IsUniversalVertex v := fun _ hne ↦ hne.symm

/-- No vertex of `⊤ : SimpleGraph (Fin 4)` is active. -/
theorem not_isActiveVertex_top_fin_four (v : Fin 4) :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsActiveVertex v :=
  (isUniversalVertex_top_fin_four v).not_isActiveVertex

/-- `⊤ : SimpleGraph (Fin 4)` is not an active graph. -/
theorem not_isActiveGraph_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsActiveGraph :=
  fun h ↦ not_isActiveVertex_top_fin_four 0 (h 0)

/-- No vertex of `⊥ : SimpleGraph (Fin 4)` is active. -/
theorem not_isActiveVertex_bot_fin_four (v : Fin 4) :
    ¬ (⊥ : SimpleGraph (Fin 4)).IsActiveVertex v :=
  not_isActiveVertex_of_neighborSet_eq_empty (by ext w; simp)

/-- `diamondGraph` is isomorphic to the Tyshkevich join of `K₂` with `2K₁`. -/
def diamondGraphIsoTyshkevichJoin :
    diamondGraph ≃g
      (⊤ : SimpleGraph (Fin 2)).tyshkevichJoin Set.univ (⊥ : SimpleGraph (Fin 2)) where
  toFun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inl 1 | 3 => .inr 1
  invFun | .inl 0 => 1 | .inl 1 => 2 | .inr 0 => 0 | .inr 1 => 3
  left_inv v := by fin_cases v <;> rfl
  right_inv := by rintro (u | u) <;> fin_cases u <;> rfl
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

/-- `diamondGraph` is Tyshkevich decomposable. -/
theorem isTyshkevichDecomposable_diamondGraph : diamondGraph.IsTyshkevichDecomposable :=
  (diamondGraphIsoTyshkevichJoin.isTyshkevichDecomposable_iff).mpr
    (isTyshkevichDecomposable_tyshkevichJoin isSplitPartition_top (⊥ : SimpleGraph (Fin 2)))

private lemma pathGraph_four_not_isSplitPartition_around (y₀ : Fin 4)
    {K' I' : Set (Fin 4)}
    (hpart : ∀ z : Fin 4, z ≠ y₀ → (z ∈ K' ↔ (pathGraph 4).Adj z y₀) ∧
      (z ∈ I' ↔ ¬ (pathGraph 4).Adj z y₀))
    (hK' : (pathGraph 4).IsClique K') (hI' : (pathGraph 4).IsIndepSet I') : False := by
  have hadj : ∀ x y : Fin 4, x ≠ y₀ → y ≠ y₀ → x ≠ y →
      ((pathGraph 4).Adj x y₀ → (pathGraph 4).Adj y y₀ → (pathGraph 4).Adj x y) ∧
      (¬ (pathGraph 4).Adj x y₀ → ¬ (pathGraph 4).Adj y y₀ → ¬ (pathGraph 4).Adj x y) := by
    intro x y hx hy hxy
    refine ⟨fun h1 h2 ↦ hK' ((hpart x hx).1.mpr h1) ((hpart y hy).1.mpr h2) hxy,
      fun h1 h2 ↦ hI' ((hpart x hx).2.mpr h1) ((hpart y hy).2.mpr h2) hxy⟩
  revert hadj; fin_cases y₀ <;> decide

private lemma pathGraph_four_split_external (p : Fin 4 → Bool)
    (h2 : ∃ x₁ x₂ : Fin 4, x₁ ≠ x₂ ∧ p x₁ = true ∧ p x₂ = true)
    (hnot : ∃ z : Fin 4, p z = false) :
    ∃ z : Fin 4, p z = false ∧ ∃ x₁ x₂ : Fin 4, p x₁ = true ∧ p x₂ = true ∧
      (pathGraph 4).Adj z x₁ ∧ ¬ (pathGraph 4).Adj z x₂ := by
  revert p h2 hnot; decide

/-- `pathGraph 4` is Tyshkevich indecomposable. -/
theorem isTyshkevichIndecomposable_pathGraph_four :
    (pathGraph 4).IsTyshkevichIndecomposable := by
  classical
  rintro ⟨V₁, V₂, ⟨v₁₀⟩, ⟨v₂₀⟩, Sp, K, I, H, hKI, ⟨e⟩⟩
  let p : Fin 4 → Bool := fun z ↦ decide (∃ w : V₂, e z = .inr w)
  have hnot : ∃ z : Fin 4, p z = false := by
    refine ⟨e.symm (.inl v₁₀), decide_eq_false ?_⟩
    rintro ⟨w, hw⟩; rw [e.apply_symm_apply] at hw; exact Sum.inl_ne_inr hw
  by_cases hsub : ∀ w : V₂, w = v₂₀
  · let y₀ : Fin 4 := e.symm (.inr v₂₀)
    have hy₀ : e y₀ = .inr v₂₀ := e.apply_symm_apply (.inr v₂₀)
    let K' : Set (Fin 4) := {z : Fin 4 | ∃ u ∈ K, e z = .inl u}
    let I' : Set (Fin 4) := {z : Fin 4 | ∃ u ∈ I, e z = .inl u}
    refine pathGraph_four_not_isSplitPartition_around y₀ (K' := K') (I' := I') ?_ ?_ ?_
    · intro z hz
      obtain ⟨u, hu⟩ : ∃ u : V₁, e z = .inl u := by
        cases he : e z with
        | inl u => exact ⟨u, rfl⟩
        | inr w => exact absurd (e.injective (by rw [he, hy₀, hsub w])) hz
      have hadj_iff : (pathGraph 4).Adj z y₀ ↔ u ∈ K := by
        rw [← e.map_adj_iff, hu, hy₀, tyshkevichJoin_adj_inl_inr]
      constructor
      · refine ⟨fun ⟨u', hu', h⟩ ↦ hadj_iff.mpr ((Sum.inl.inj (h.symm.trans hu)) ▸ hu'),
          fun hadj ↦ ⟨u, hadj_iff.mp hadj, hu⟩⟩
      · refine ⟨fun ⟨u', hu', h⟩ ↦ ?_,
          fun hnadj ↦ ⟨u, (hKI.mem_or_mem u).resolve_left (mt hadj_iff.mpr hnadj), hu⟩⟩
        have heq : u' = u := Sum.inl.inj (h.symm.trans hu)
        exact mt hadj_iff.mp (fun huK ↦ Set.disjoint_left.mp hKI.disjoint huK (heq ▸ hu'))
    · rintro z₁ ⟨u₁, hu₁, h1⟩ z₂ ⟨u₂, hu₂, h2⟩ hne
      rw [← e.map_adj_iff, h1, h2, tyshkevichJoin_adj_inl_inl]
      exact hKI.isClique hu₁ hu₂ fun heq ↦ hne (e.injective (by rw [h1, h2, heq]))
    · rintro z₁ ⟨u₁, hu₁, h1⟩ z₂ ⟨u₂, hu₂, h2⟩ hne
      rw [← e.map_adj_iff, h1, h2, tyshkevichJoin_adj_inl_inl]
      exact hKI.isIndepSet hu₁ hu₂ fun heq ↦ hne (e.injective (by rw [h1, h2, heq]))
  · push Not at hsub
    obtain ⟨w₁, hw₁⟩ := hsub
    have h2 : ∃ x₁ x₂ : Fin 4, x₁ ≠ x₂ ∧ p x₁ = true ∧ p x₂ = true :=
      ⟨e.symm (.inr w₁), e.symm (.inr v₂₀),
        fun h ↦ hw₁ (Sum.inr.inj (e.symm.injective h)),
        decide_eq_true ⟨w₁, e.apply_symm_apply _⟩, decide_eq_true ⟨v₂₀, e.apply_symm_apply _⟩⟩
    obtain ⟨z, hz, x₁, x₂, hx₁, hx₂, hadj1, hnadj2⟩ := pathGraph_four_split_external p h2 hnot
    have hz_not : ¬ ∃ w : V₂, e z = .inr w := by simpa [p] using hz
    obtain ⟨u, hu⟩ : ∃ u : V₁, e z = .inl u := by
      cases he : e z with
      | inl u => exact ⟨u, rfl⟩
      | inr w => exact absurd ⟨w, he⟩ hz_not
    obtain ⟨w₁', hw₁'⟩ := of_decide_eq_true hx₁
    obtain ⟨w₂', hw₂'⟩ := of_decide_eq_true hx₂
    exact (by simpa [hu, hw₂'] using mt e.map_adj_iff.mp hnadj2 : u ∉ K)
      (by simpa [hu, hw₁'] using e.map_adj_iff.mpr hadj1)

/-- In `diamondGraph`, vertices `0` and `3` of the independent part `{0, 3}` have multiplicity `0`
and are non-adjacent in `diamondGraph.splitFactorGraph {0, 3}`. -/
theorem splitFactorMult_diamondGraph_zero_three :
    diamondGraph.splitFactorMult 0 3 = 0 := by
  have hset : diamondGraph.neighborSet 0 = diamondGraph.neighborSet 3 := by
    ext w; fin_cases w <;> simp [mem_neighborSet, diamondGraph_adj]
  rw [splitFactorMult_def, hset, Set.sdiff_self, Set.ncard_empty, zero_mul]

/-- In `diamondGraph`, vertices `0` and `3` are non-adjacent in `splitFactorGraph {0, 3}`. -/
theorem not_splitFactorGraph_adj_diamondGraph :
    ¬ (diamondGraph.splitFactorGraph ({0, 3} : Set (Fin 4))).Adj ⟨0, by simp⟩ ⟨3, by simp⟩ := by
  simp [splitFactorMult_diamondGraph_zero_three]

/-- In `pathGraph 4`, vertices `0` and `3` of the independent part `{0, 3}` have multiplicity `1`
and are adjacent in `(pathGraph 4).splitFactorGraph {0, 3}`. -/
theorem splitFactorMult_pathGraph_four_zero_three :
    (pathGraph 4).splitFactorMult 0 3 = 1 := by
  have h1 : (pathGraph 4).neighborSet 0 \ (pathGraph 4).neighborSet 3 = ({1} : Set (Fin 4)) := by
    ext w; fin_cases w <;> simp [mem_neighborSet, pathGraph_adj]
  have h2 : (pathGraph 4).neighborSet 3 \ (pathGraph 4).neighborSet 0 = ({2} : Set (Fin 4)) := by
    ext w; fin_cases w <;> simp [mem_neighborSet, pathGraph_adj]
  rw [splitFactorMult_def, h1, h2, Set.ncard_singleton, Set.ncard_singleton]

/-- In `pathGraph 4`, vertices `0` and `3` are adjacent in `(pathGraph 4).splitFactorGraph {0, 3}`.
-/
theorem splitFactorGraph_adj_pathGraph_four :
    ((pathGraph 4).splitFactorGraph ({0, 3} : Set (Fin 4))).Adj ⟨0, by simp⟩ ⟨3, by simp⟩ := by
  simp [splitFactorMult_pathGraph_four_zero_three]

/-- In `pathGraph 4`, `(0, 3)` is an arc in the flow configuration on `{0, 3}`. -/
theorem splitFlowArc_pathGraph_four :
    (pathGraph 4).splitFlowArc ({0, 3} : Set (Fin 4)) ⟨0, by simp⟩ ⟨3, by simp⟩ := by
  refine ⟨by decide, by simp [splitFactorMult_pathGraph_four_zero_three], by decide⟩

end Witnesses

end SimpleGraph
