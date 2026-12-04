module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Shared $C_5$-Decomposition Infrastructure for $(2K_2, K_4)$-Free Coloring

This module provides the shared induced-$C_5$ neighborhood decomposition, dihedral symmetries,
vertex replacement, and structural adjacency lemmas used across the $W_5$-containing and
$W_5$-free $C_5$-containing cases of the Gaspers–Huang $4$-coloring theorem for $(2K_2, K_4)$-free
graphs.

## Main declarations

- `PaperLib.SimpleGraph.not_twoK2`, `PaperLib.SimpleGraph.not_K4`
- `PaperLib.SimpleGraph.isIndepSet_union`, `PaperLib.SimpleGraph.colorable_four_of_cover`
- `PaperLib.SimpleGraph.rot5`, `PaperLib.SimpleGraph.refl5`, `PaperLib.SimpleGraph.refl5One`,
  `PaperLib.SimpleGraph.replaceOne`
- `PaperLib.SimpleGraph.c5Z`, `PaperLib.SimpleGraph.c5A`, `PaperLib.SimpleGraph.c5T`,
  `PaperLib.SimpleGraph.c5F`, `PaperLib.SimpleGraph.c5U`, `PaperLib.SimpleGraph.c5FAll`
- `PaperLib.SimpleGraph.c5_partition` and basic adjacency/independence lemmas

## References

- S. Gaspers and S. Huang, *$(2P_2, K_4)$-free graphs are $4$-colorable*, *SIAM Journal on
  Discrete Mathematics* **33**(2) (2019), 1095–1120, doi:10.1137/18M1170667.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section C5Base

variable {V : Type*}

/-- Eliminator for `(2K_2)`-freeness from two disjoint edges with no cross-edges. -/
lemma not_twoK2 {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d) : False :=
  ((isInducedSubgraphFree_iff _ _).mp h2K2).false
    (twoK2GraphEmbedding hab hcd hac had hbc hbd)

/-- Eliminator for `K_4`-freeness from four pairwise adjacent vertices. -/
lemma not_K4 {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  let fn : Fin 4 → V := ![a, b, c, d]
  have hinj : Function.Injective fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact absurd hij hab.ne | exact absurd hij hac.ne | exact absurd hij had.ne
      | exact absurd hij hab.ne.symm | exact absurd hij hbc.ne | exact absurd hij hbd.ne
      | exact absurd hij hac.ne.symm | exact absurd hij hbc.ne.symm | exact absurd hij hcd.ne
      | exact absurd hij had.ne.symm | exact absurd hij hbd.ne.symm
      | exact absurd hij hcd.ne.symm
  refine hK4 (Finset.univ.map ⟨fn, hinj⟩) ⟨?_, by simp⟩
  intro p hp q hq hpq
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, Set.image_univ,
    Set.mem_range] at hp hq
  obtain ⟨i, rfl⟩ := hp; obtain ⟨j, rfl⟩ := hq
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hpq | exact hab | exact hac | exact had
    | exact hab.symm | exact hbc | exact hbd | exact hac.symm | exact hbc.symm | exact hcd
    | exact had.symm | exact hbd.symm | exact hcd.symm

/-- Relative position case split on `Fin 5`. -/
lemma fin5_cases_rel (i j : Fin 5) :
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i - 2 ∨ j = i - 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- A union of two anticomplete independent sets is independent. -/
lemma isIndepSet_union {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : G.IsIndepSet (A ∪ B) := by
  rintro x (hx | hx) y (hy | hy) hne hxy
  · exact hA hx hy hne hxy
  · exact hAB x hx y hy hxy
  · exact hAB y hy x hx hxy.symm
  · exact hB hx hy hne hxy

/-- Covering a graph by four independent sets yields a `4`-coloring. -/
lemma colorable_four_of_cover {G : SimpleGraph V} {C0 C1 C2 C3 : Set V}
    (hcov : ∀ v : V, v ∈ C0 ∨ v ∈ C1 ∨ v ∈ C2 ∨ v ∈ C3)
    (h0 : G.IsIndepSet C0) (h1 : G.IsIndepSet C1)
    (h2 : G.IsIndepSet C2) (h3 : G.IsIndepSet C3) : G.Colorable 4 := by
  classical
  refine ⟨Coloring.mk (fun v ↦
    if v ∈ C0 then 0 else if v ∈ C1 then 1 else if v ∈ C2 then 2 else 3) ?_⟩
  intro x y hxy heq
  by_cases hx0 : x ∈ C0 <;> by_cases hy0 : y ∈ C0
  · exact h0 hx0 hy0 hxy.ne hxy
  · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
  · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
  · by_cases hx1 : x ∈ C1 <;> by_cases hy1 : y ∈ C1
    · exact h1 hx1 hy1 hxy.ne hxy
    · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
    · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
    · by_cases hx2 : x ∈ C2 <;> by_cases hy2 : y ∈ C2
      · exact h2 hx2 hy2 hxy.ne hxy
      · simp only [hx0, hy0, hx1, hy1, hx2, hy2, ↓reduceIte] at heq; cases heq
      · simp only [hx0, hy0, hx1, hy1, hx2, hy2, ↓reduceIte] at heq; cases heq
      · have hx3 : x ∈ C3 := ((hcov x).resolve_left hx0).resolve_left hx1 |>.resolve_left hx2
        have hy3 : y ∈ C3 := ((hcov y).resolve_left hy0).resolve_left hy1 |>.resolve_left hy2
        exact h3 hx3 hy3 hxy.ne hxy

/-- Rotate an induced `C_5` embedding by `k : Fin 5`. -/
@[expose] def rot5 {G : SimpleGraph V} (k : Fin 5) (f : cycleGraph 5 ↪g G) :
    cycleGraph 5 ↪g G where
  toFun i := f (i + k)
  inj' _ _ hij := add_right_cancel (f.injective hij)
  map_rel_iff' {i j} := f.map_rel_iff.trans (by revert i j k; decide)

/-- Reflect an induced `C_5` embedding via `i ↦ -i` (fixing `0`, swapping `1 ↔ 4` and `2 ↔ 3`). -/
@[expose] def refl5 {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : cycleGraph 5 ↪g G where
  toFun i := f (-i)
  inj' _ _ hij := neg_inj.mp (f.injective hij)
  map_rel_iff' {i j} := f.map_rel_iff.trans (by revert i j; decide)

/-- Reflect an induced `C_5` embedding via `i ↦ 1 - i` (`0 ↔ 1`, `2 ↔ 4`, `3` fixed). -/
@[expose] def refl5One {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : cycleGraph 5 ↪g G where
  toFun i := f (1 - i)
  inj' _ _ hij := sub_right_inj.mp (f.injective hij)
  map_rel_iff' {i j} := f.map_rel_iff.trans (by revert i j; decide)

@[simp]
lemma rot5_apply {G : SimpleGraph V} (k : Fin 5) (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    rot5 k f i = f (i + k) := rfl

@[simp]
lemma refl5_apply {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    refl5 f i = f (-i) := rfl

@[simp]
lemma refl5One_apply {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    refl5One f i = f (1 - i) := rfl

/-- Vertices non-adjacent to all five vertices of `f`. -/
@[expose] def c5Z {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : Set V :=
  {x | ∀ i : Fin 5, ¬ G.Adj x (f i)}

/-- Vertices adjacent to `f (i - 1)` and `f (i + 1)` only (a `2`-neighbor clone of `f i`). -/
@[expose] def c5A {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  {x | G.Adj x (f (i - 1)) ∧ G.Adj x (f (i + 1)) ∧
    ¬ G.Adj x (f i) ∧ ¬ G.Adj x (f (i + 2)) ∧ ¬ G.Adj x (f (i - 2))}

/-- Vertices adjacent to `f i`, `f (i + 2)`, `f (i - 2)` only (a `3`-neighbor vertex). -/
@[expose] def c5T {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  {x | G.Adj x (f i) ∧ G.Adj x (f (i + 2)) ∧ G.Adj x (f (i - 2)) ∧
    ¬ G.Adj x (f (i - 1)) ∧ ¬ G.Adj x (f (i + 1))}

/-- Vertices adjacent to all vertices of `f` except `f i` (a `4`-neighbor vertex). -/
@[expose] def c5F {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  {x | ¬ G.Adj x (f i) ∧ ∀ j : Fin 5, j ≠ i → G.Adj x (f j)}

/-- Vertices adjacent to all five vertices of `f` (universal hubs of `W_5`). -/
@[expose] def c5U {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : Set V :=
  {x | ∀ i : Fin 5, G.Adj x (f i)}

/-- Membership characterization of `c5U`. -/
lemma mem_c5U_iff {G : SimpleGraph V} {f : cycleGraph 5 ↪g G} {x : V} :
    x ∈ c5U f ↔ ∀ i : Fin 5, G.Adj x (f i) := Iff.rfl

/-- Union of all `4`-neighbor classes `c5F f i`. -/
@[expose] def c5FAll {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : Set V :=
  {x | ∃ i : Fin 5, x ∈ c5F f i}

private lemma c5_mask_classify :
    ∀ m : Fin 5 → Bool,
      (∃ k i j : Fin 5, m k = true ∧ (cycleGraph 5).Adj i j ∧ m i = false ∧ m j = false ∧
        ¬ (cycleGraph 5).Adj k i ∧ ¬ (cycleGraph 5).Adj k j) ∨
      (∀ i, m i = false) ∨
      (∃ i, m (i - 1) = true ∧ m (i + 1) = true ∧
        m i = false ∧ m (i + 2) = false ∧ m (i - 2) = false) ∨
      (∃ i, m i = true ∧ m (i + 2) = true ∧ m (i - 2) = true ∧
        m (i - 1) = false ∧ m (i + 1) = false) ∨
      (∃ i, m i = false ∧ ∀ j, j ≠ i → m j = true) ∨
      (∀ i, m i = true) := by
  decide

/-- Every vertex of a `2K_2`-free graph lies in `c5Z`, `c5A`, `c5T`, `c5F`, or `c5U` of `f`. -/
lemma c5_partition {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) (x : V) :
    x ∈ c5Z f ∨ (∃ i, x ∈ c5A f i) ∨ (∃ i, x ∈ c5T f i) ∨
      (∃ i, x ∈ c5F f i) ∨ x ∈ c5U f := by
  classical
  let m : Fin 5 → Bool := fun i ↦ decide (G.Adj x (f i))
  rcases c5_mask_classify m with
    ⟨k, i, j, hk, hij, hi, hj, hki, hkj⟩ | hZ | ⟨i, hA⟩ | ⟨i, hT⟩ | ⟨i, hF⟩ | hU
  · exfalso
    exact not_twoK2 h2K2 (of_decide_eq_true hk) (f.map_rel_iff.mpr hij)
      (of_decide_eq_false hi) (of_decide_eq_false hj)
      (fun h ↦ hki (f.map_rel_iff.mp h)) (fun h ↦ hkj (f.map_rel_iff.mp h))
  · exact .inl (fun i ↦ of_decide_eq_false (hZ i))
  · exact .inr (.inl ⟨i, of_decide_eq_true hA.1, of_decide_eq_true hA.2.1,
      of_decide_eq_false hA.2.2.1, of_decide_eq_false hA.2.2.2.1, of_decide_eq_false hA.2.2.2.2⟩)
  · exact .inr (.inr (.inl ⟨i, of_decide_eq_true hT.1, of_decide_eq_true hT.2.1,
      of_decide_eq_true hT.2.2.1, of_decide_eq_false hT.2.2.2.1, of_decide_eq_false hT.2.2.2.2⟩))
  · exact .inr (.inr (.inr (.inl ⟨i, of_decide_eq_false hF.1,
      fun j hji ↦ of_decide_eq_true (hF.2 j hji)⟩)))
  · exact .inr (.inr (.inr (.inr (fun i ↦ of_decide_eq_true (hU i)))))

lemma f_adj_succ {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.Adj (f i) (f (i + 1)) :=
  f.map_rel_iff.mpr (by fin_cases i <;> decide)

lemma f_adj_two_three {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.Adj (f (i + 2)) (f (i - 2)) :=
  f.map_rel_iff.mpr (by fin_cases i <;> decide)

lemma f_nadj {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) {i j : Fin 5}
    (h : ¬ (cycleGraph 5).Adj i j) : ¬ G.Adj (f i) (f j) :=
  fun hadj ↦ h (f.map_rel_iff.mp hadj)

lemma f_mem_c5A {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) : f i ∈ c5A f i :=
  ⟨f.map_rel_iff.mpr (by fin_cases i <;> decide),
   f.map_rel_iff.mpr (by fin_cases i <;> decide),
   G.loopless.irrefl _,
   f_nadj f (by fin_cases i <;> decide),
   f_nadj f (by fin_cases i <;> decide)⟩

lemma c5U_indep {G : SimpleGraph V} (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G) :
    G.IsIndepSet (c5U f) := fun _ hx _ hy _ hxy ↦
  not_K4 hK4 hxy (hx 0) (hx 1) (hy 0) (hy 1) (f_adj_succ f 0)

lemma c5F_indep {G : SimpleGraph V} (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G)
    (i : Fin 5) : G.IsIndepSet (c5F f i) := fun _ hx _ hy _ hxy ↦
  not_K4 hK4 hxy (hx.2 (i + 1) (by fin_cases i <;> decide))
    (hx.2 (i + 2) (by fin_cases i <;> decide))
    (hy.2 (i + 1) (by fin_cases i <;> decide))
    (hy.2 (i + 2) (by fin_cases i <;> decide))
    (f.map_rel_iff.mpr (by fin_cases i <;> decide))

lemma c5T_indep {G : SimpleGraph V} (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G)
    (i : Fin 5) : G.IsIndepSet (c5T f i) := fun _ hx _ hy _ hxy ↦
  not_K4 hK4 hxy hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 (f_adj_two_three f i)

lemma c5A_indep {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) (i : Fin 5) : G.IsIndepSet (c5A f i) := fun _ hx _ hy _ hxy ↦
  not_twoK2 h2K2 hxy (f_adj_two_three f i) hx.2.2.2.1 hx.2.2.2.2 hy.2.2.2.1 hy.2.2.2.2

lemma c5Z_indep {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) : G.IsIndepSet (c5Z f) := fun _ hx _ hy _ hxy ↦
  not_twoK2 h2K2 hxy (f_adj_succ f 0) (hx 0) (hx 1) (hy 0) (hy 1)

lemma c5F_incompat {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G) {i : Fin 5} {x y : V}
    (hx : x ∈ c5F f i) (hy : y ∈ c5F f (i + 2)) : False := by
  by_cases hxy : G.Adj x y
  · exact not_K4 hK4 hxy
      (hx.2 (i - 2) (by fin_cases i <;> decide)) (hx.2 (i - 1) (by fin_cases i <;> decide))
      (hy.2 (i - 2) (by fin_cases i <;> decide)) (hy.2 (i - 1) (by fin_cases i <;> decide))
      (f.map_rel_iff.mpr (by fin_cases i <;> decide))
  · exact not_twoK2 h2K2 (hx.2 (i + 2) (by fin_cases i <;> decide))
      (hy.2 i (by fin_cases i <;> decide)) hxy hx.1 (fun h ↦ hy.1 h.symm)
      (f_nadj f (by fin_cases i <;> decide))

/-! ### Action of `rot5`, `refl5`, `refl5One` on `c5F`, `c5T`, `c5U`, `c5FAll` -/

lemma c5F_rot5 {G : SimpleGraph V} (k : Fin 5) (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    c5F (rot5 k f) i = c5F f (i + k) := by
  ext x
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩⟩
  · have h := h2 (m - k) (fun heq ↦ hm (by rw [← heq]; fin_cases m <;> fin_cases k <;> decide))
    rw [rot5_apply] at h
    have heq : m - k + k = m := by fin_cases m <;> fin_cases k <;> decide
    rwa [heq] at h
  · exact h2 (m + k) (fun heq ↦ hm (add_right_cancel heq))

lemma c5F_refl5 {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    c5F (refl5 f) i = c5F f (-i) := by
  ext x
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩⟩
  · have h := h2 (-m) (fun heq ↦ hm (by rw [← heq]; fin_cases m <;> decide))
    rw [refl5_apply] at h
    have heq : -(-m) = m := by fin_cases m <;> decide
    rwa [heq] at h
  · exact h2 (-m) (fun heq ↦ hm (neg_inj.mp heq))

lemma c5F_refl5One {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    c5F (refl5One f) i = c5F f (1 - i) := by
  ext x
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩⟩
  · have h := h2 (1 - m) (fun heq ↦ hm (by rw [← heq]; fin_cases m <;> decide))
    rw [refl5One_apply] at h
    have heq : 1 - (1 - m) = m := by fin_cases m <;> decide
    rwa [heq] at h
  · exact h2 (1 - m) (fun heq ↦ hm (sub_right_inj.mp heq))

lemma c5T_rot5 {G : SimpleGraph V} (k : Fin 5) (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    c5T (rot5 k f) i = c5T f (i + k) := by
  ext x
  have h1 : i + 2 + k = i + k + 2 := by fin_cases i <;> fin_cases k <;> decide
  have h2 : i - 2 + k = i + k - 2 := by fin_cases i <;> fin_cases k <;> decide
  have h3 : i - 1 + k = i + k - 1 := by fin_cases i <;> fin_cases k <;> decide
  have h4 : i + 1 + k = i + k + 1 := by fin_cases i <;> fin_cases k <;> decide
  simp only [c5T, Set.mem_ofPred_eq, rot5_apply, h1, h2, h3, h4]

lemma c5T_refl5 {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    c5T (refl5 f) i = c5T f (-i) := by
  ext x
  have h1 : -(i + 2) = -i - 2 := by fin_cases i <;> decide
  have h2 : -(i - 2) = -i + 2 := by fin_cases i <;> decide
  have h3 : -(i - 1) = -i + 1 := by fin_cases i <;> decide
  have h4 : -(i + 1) = -i - 1 := by fin_cases i <;> decide
  simp only [c5T, Set.mem_ofPred_eq, refl5_apply, h1, h2, h3, h4]
  tauto

lemma c5T_refl5One {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    c5T (refl5One f) i = c5T f (1 - i) := by
  ext x
  have h1 : 1 - (i + 2) = 1 - i - 2 := by fin_cases i <;> decide
  have h2 : 1 - (i - 2) = 1 - i + 2 := by fin_cases i <;> decide
  have h3 : 1 - (i - 1) = 1 - i + 1 := by fin_cases i <;> decide
  have h4 : 1 - (i + 1) = 1 - i - 1 := by fin_cases i <;> decide
  simp only [c5T, Set.mem_ofPred_eq, refl5One_apply, h1, h2, h3, h4]
  tauto

lemma c5U_rot5 {G : SimpleGraph V} (k : Fin 5) (f : cycleGraph 5 ↪g G) :
    c5U (rot5 k f) = c5U f := by
  ext x
  exact ⟨fun h i ↦ by
    have hi := h (i - k); rw [rot5_apply] at hi
    have heq : i - k + k = i := by fin_cases i <;> fin_cases k <;> decide
    rwa [heq] at hi, fun h i ↦ h (i + k)⟩

lemma c5FAll_rot5 {G : SimpleGraph V} (k : Fin 5) (f : cycleGraph 5 ↪g G) :
    c5FAll (rot5 k f) = c5FAll f := by
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, (c5F_rot5 k f i).subset hi⟩, fun ⟨i, hi⟩ ↦ ⟨i - k, ?_⟩⟩
  rw [c5F_rot5]
  have heq : i - k + k = i := by fin_cases i <;> fin_cases k <;> decide
  rwa [heq]

lemma c5U_refl5 {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : c5U (refl5 f) = c5U f := by
  ext x
  exact ⟨fun h i ↦ by
    have hi := h (-i); rw [refl5_apply] at hi
    have heq : -(-i) = i := by fin_cases i <;> decide
    rwa [heq] at hi, fun h i ↦ h (-i)⟩

lemma c5FAll_refl5 {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) :
    c5FAll (refl5 f) = c5FAll f := by
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨-i, (c5F_refl5 f i).subset hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, ?_⟩⟩
  rw [c5F_refl5]
  have heq : -(-i) = i := by fin_cases i <;> decide
  rwa [heq]

lemma c5U_refl5One {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : c5U (refl5One f) = c5U f := by
  ext x
  exact ⟨fun h i ↦ by
    have hi := h (1 - i); rw [refl5One_apply] at hi
    have heq : 1 - (1 - i) = i := by fin_cases i <;> decide
    rwa [heq] at hi, fun h i ↦ h (1 - i)⟩

lemma c5FAll_refl5One {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) :
    c5FAll (refl5One f) = c5FAll f := by
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨1 - i, (c5F_refl5One f i).subset hi⟩, fun ⟨i, hi⟩ ↦ ⟨1 - i, ?_⟩⟩
  rw [c5F_refl5One]
  have heq : 1 - (1 - i) = i := by fin_cases i <;> decide
  rwa [heq]

/-- Every induced `C_5` in a `(2K_2, K_4)`-free graph can be rotated so `F_2 = F_3 = F_4 = ∅`. -/
lemma exists_rot_c5F_subset {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) :
    ∃ k : Fin 5, ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c5F (rot5 k f) j = ∅ := by
  by_cases hne : ∃ i : Fin 5, (c5F f i).Nonempty
  · obtain ⟨a, xa, hxa⟩ := hne
    by_cases hpred : (c5F f (a - 1)).Nonempty
    · obtain ⟨xb, hxb⟩ := hpred
      refine ⟨a - 1, fun j hj0 hj1 ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
      rw [c5F_rot5] at hy
      rcases fin5_cases_rel 0 j with rfl | rfl | rfl | rfl | rfl
      · exact hj0 rfl
      · exact hj1 rfl
      · have heq : (0 : Fin 5) + 2 + (a - 1) = (a - 1) + 2 := by fin_cases a <;> decide
        rw [heq] at hy; exact c5F_incompat h2K2 hK4 f hxb hy
      · have heq : (0 : Fin 5) - 2 + (a - 1) = a + 2 := by fin_cases a <;> decide
        rw [heq] at hy; exact c5F_incompat h2K2 hK4 f hxa hy
      · have heq : (0 : Fin 5) - 1 + (a - 1) + 2 = a := by fin_cases a <;> decide
        rw [← heq] at hxa; exact c5F_incompat h2K2 hK4 f hy hxa
    · refine ⟨a, fun j hj0 hj1 ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
      rw [c5F_rot5] at hy
      rcases fin5_cases_rel 0 j with rfl | rfl | rfl | rfl | rfl
      · exact hj0 rfl
      · exact hj1 rfl
      · have heq : (0 : Fin 5) + 2 + a = a + 2 := by fin_cases a <;> decide
        rw [heq] at hy; exact c5F_incompat h2K2 hK4 f hxa hy
      · have heq : (0 : Fin 5) - 2 + a + 2 = a := by fin_cases a <;> decide
        rw [← heq] at hxa; exact c5F_incompat h2K2 hK4 f hy hxa
      · have heq : (0 : Fin 5) - 1 + a = a - 1 := by fin_cases a <;> decide
        rw [heq] at hy; exact hpred ⟨y, hy⟩
  · refine ⟨0, fun j _ _ ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
    rw [c5F_rot5, add_zero] at hy
    exact hne ⟨j, y, hy⟩

/-- Replace `f j` by a clone `a ∈ c5A f j` to obtain a new induced `C_5`. -/
@[expose] def replaceOne {G : SimpleGraph V} (f : cycleGraph 5 ↪g G)
    (j : Fin 5) {a : V} (ha : a ∈ c5A f j) : cycleGraph 5 ↪g G where
  toFun k := if k = j then a else f k
  inj' k₁ k₂ h := by
    have hne_f : ∀ k : Fin 5, k ≠ j → a ≠ f k := by
      intro k hk heq; subst heq
      rcases fin5_cases_rel j k with rfl | rfl | rfl | rfl | rfl
      · exact hk rfl
      · exact ha.2.1.ne rfl
      · exact f_nadj f (i := j + 2) (j := j - 1) (by fin_cases j <;> decide) ha.1
      · exact f_nadj f (i := j - 2) (j := j + 1) (by fin_cases j <;> decide) ha.2.1
      · exact ha.1.ne rfl
    by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (hne_f k₂ h2)
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd h.symm (hne_f k₁ h1)
    · simp only [h1, h2, ↓reduceIte] at h; exact f.injective h
  map_rel_iff' {k₁ k₂} := by
    change G.Adj (if k₁ = j then a else f k₁) (if k₂ = j then a else f k₂) ↔
      (cycleGraph 5).Adj k₁ k₂
    by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j
    · subst k₁; subst k₂
      simp only [↓reduceIte]
      exact iff_of_false (G.loopless.irrefl _) ((cycleGraph 5).loopless.irrefl _)
    · subst k₁; simp only [↓reduceIte, h2]
      rcases fin5_cases_rel j k₂ with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h2
      · exact iff_of_true ha.2.1 (by fin_cases j <;> decide)
      · exact iff_of_false ha.2.2.2.1 (by fin_cases j <;> decide)
      · exact iff_of_false ha.2.2.2.2 (by fin_cases j <;> decide)
      · exact iff_of_true ha.1 (by fin_cases j <;> decide)
    · subst k₂; simp only [↓reduceIte, h1]
      rcases fin5_cases_rel j k₁ with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact iff_of_true ha.2.1.symm (by fin_cases j <;> decide)
      · exact iff_of_false (fun h ↦ ha.2.2.2.1 h.symm) (by fin_cases j <;> decide)
      · exact iff_of_false (fun h ↦ ha.2.2.2.2 h.symm) (by fin_cases j <;> decide)
      · exact iff_of_true ha.1.symm (by fin_cases j <;> decide)
    · simp only [h1, h2, ↓reduceIte]
      exact f.map_rel_iff

/-! ### General `C_5` Adjacency and Non-Adjacency Lemmas -/

lemma c5T_adj_succ {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {x y : V} {i : Fin 5}
    (hx : x ∈ c5T f i) (hy : y ∈ c5T f (i + 1)) : G.Adj x y := by
  by_contra hxy
  have hy_m2 : ¬ G.Adj y (f (i + 2)) := by
    have h := hy.2.2.2.2; have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    rwa [heq] at h
  have hy_p3 : G.Adj y (f (i - 1)) := by
    have h := hy.2.2.1; have heq : i + 1 - 2 = i - 1 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hx.2.1 hy_p3 hxy hx.2.2.2.1 (fun h ↦ hy_m2 h.symm)
    (f_nadj f (by fin_cases i <;> decide))

lemma c5F_adj_c5T_two {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {x y : V} {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5T f (i + 2)) : G.Adj x y := by
  by_contra hxy
  have hy_i : G.Adj y (f i) := by
    have h := hy.2.2.1; have heq : i + 2 - 2 = i := by fin_cases i <;> decide
    rwa [heq] at h
  have hy_m2 : ¬ G.Adj y (f (i - 2)) := by
    have h := hy.2.2.2.2; have heq : i + 2 + 1 = i - 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 (hx.2 (i - 2) (by fin_cases i <;> decide)) hy_i hxy hx.1
    (fun h ↦ hy_m2 h.symm) (f_nadj f (by fin_cases i <;> decide))

lemma c5F_adj_c5T_three {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {x y : V} {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5T f (i - 2)) : G.Adj x y := by
  by_contra hxy
  have hy_i : G.Adj y (f i) := by
    have h := hy.2.1; have heq : i - 2 + 2 = i := by fin_cases i <;> decide
    rwa [heq] at h
  have hy_p2 : ¬ G.Adj y (f (i + 2)) := by
    have h := hy.2.2.2.1; have heq : i - 2 - 1 = i + 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 (hx.2 (i + 2) (by fin_cases i <;> decide)) hy_i hxy hx.1
    (fun h ↦ hy_p2 h.symm) (f_nadj f (by fin_cases i <;> decide))

lemma c5F_nadj_c5T_same {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {x y : V} {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5T f i) : ¬ G.Adj x y := fun hxy ↦
  not_K4 hK4 hxy (hx.2 (i + 2) (by fin_cases i <;> decide))
    (hx.2 (i - 2) (by fin_cases i <;> decide)) hy.2.1 hy.2.2.1 (f_adj_two_three f i)

lemma c5F_nadj_c5T_succ {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {x y : V} {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5T f (i + 1)) : ¬ G.Adj x y := fun hxy ↦ by
  have hy_m2 : G.Adj y (f (i - 2)) := by
    have h := hy.2.1; have heq : i + 1 + 2 = i - 2 := by fin_cases i <;> decide
    rwa [heq] at h
  have hy_m1 : G.Adj y (f (i - 1)) := by
    have h := hy.2.2.1; have heq : i + 1 - 2 = i - 1 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_K4 hK4 hxy (hx.2 (i - 2) (by fin_cases i <;> decide))
    (hx.2 (i - 1) (by fin_cases i <;> decide)) hy_m2 hy_m1
    (f.map_rel_iff.mpr (by fin_cases i <;> decide))

lemma c5F_nadj_c5T_pred {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {x y : V} {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5T f (i - 1)) : ¬ G.Adj x y := fun hxy ↦ by
  have hy_p1 : G.Adj y (f (i + 1)) := by
    have h := hy.2.1; have heq : i - 1 + 2 = i + 1 := by fin_cases i <;> decide
    rwa [heq] at h
  have hy_p2 : G.Adj y (f (i + 2)) := by
    have h := hy.2.2.1; have heq : i - 1 - 2 = i + 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_K4 hK4 hxy (hx.2 (i + 1) (by fin_cases i <;> decide))
    (hx.2 (i + 2) (by fin_cases i <;> decide)) hy_p1 hy_p2
    (f.map_rel_iff.mpr (by fin_cases i <;> decide))

lemma c5F_nadj_c5F_succ {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {x y : V} {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5F f (i + 1)) : ¬ G.Adj x y := fun hxy ↦
  not_K4 hK4 hxy (hx.2 (i + 2) (by fin_cases i <;> decide))
    (hx.2 (i - 2) (by fin_cases i <;> decide))
    (hy.2 (i + 2) (by fin_cases i <;> decide))
    (hy.2 (i - 2) (by fin_cases i <;> decide))
    (f_adj_two_three f i)

lemma c5F_adj_c5A_succ {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {i : Fin 5} {x a : V}
    (hx : x ∈ c5F f i) (ha : a ∈ c5A f (i + 1)) : G.Adj x a := by
  by_contra hxa
  have ha_i : G.Adj a (f i) := by
    have h := ha.1; have heq : i + 1 - 1 = i := by fin_cases i <;> decide
    rwa [heq] at h
  have ha_m2 : ¬ G.Adj a (f (i - 2)) := by
    have h := ha.2.2.2.1; have heq : i + 1 + 2 = i - 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 (hx.2 (i - 2) (by fin_cases i <;> decide)) ha_i
    hxa hx.1 (fun h ↦ ha_m2 h.symm) (f_nadj f (by fin_cases i <;> decide))

lemma c5F_adj_c5A_pred {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {i : Fin 5} {x a : V}
    (hx : x ∈ c5F f i) (ha : a ∈ c5A f (i - 1)) : G.Adj x a := by
  by_contra hxa
  have ha_i : G.Adj a (f i) := by
    have h := ha.2.1; have heq : i - 1 + 1 = i := by fin_cases i <;> decide
    rwa [heq] at h
  have ha_p2 : ¬ G.Adj a (f (i + 2)) := by
    have h := ha.2.2.2.2; have heq : i - 1 - 2 = i + 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 (hx.2 (i + 2) (by fin_cases i <;> decide)) ha_i
    hxa hx.1 (fun h ↦ ha_p2 h.symm) (f_nadj f (by fin_cases i <;> decide))

lemma c5T_nadj_c5A_of_c5F_two {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {i : Fin 5} {x t a : V}
    (hx : x ∈ c5F f i) (ht : t ∈ c5T f (i + 2)) (ha : a ∈ c5A f (i + 1)) : ¬ G.Adj t a := by
  intro hta
  have ha_p2 : G.Adj a (f (i + 2)) := by
    have h := ha.2.1; have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_K4 hK4 (c5F_adj_c5T_two h2K2 f hx ht) (c5F_adj_c5A_succ h2K2 f hx ha)
    (hx.2 (i + 2) (by fin_cases i <;> decide)) hta ht.1 ha_p2

lemma c5T_nadj_c5A_of_c5F_three {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {i : Fin 5} {x t a : V}
    (hx : x ∈ c5F f i) (ht : t ∈ c5T f (i - 2)) (ha : a ∈ c5A f (i - 1)) : ¬ G.Adj t a := by
  intro hta
  have ha_m2 : G.Adj a (f (i - 2)) := by
    have h := ha.1; have heq : i - 1 - 1 = i - 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_K4 hK4 (c5F_adj_c5T_three h2K2 f hx ht) (c5F_adj_c5A_pred h2K2 f hx ha)
    (hx.2 (i - 2) (by fin_cases i <;> decide)) hta ht.1 ha_m2

lemma c5T_nadj_c5A_of_c5F_pred {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {i : Fin 5} {x t a : V}
    (hx : x ∈ c5F f i) (hxa : ¬ G.Adj x a)
    (ht : t ∈ c5T f (i - 1)) (ha : a ∈ c5A f i) : ¬ G.Adj t a := by
  intro hta
  have ht_m2 : ¬ G.Adj t (f (i - 2)) := by
    have h := ht.2.2.2.1; have heq : i - 1 - 1 = i - 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hta (hx.2 (i - 2) (by fin_cases i <;> decide))
    (fun h ↦ c5F_nadj_c5T_pred hK4 f hx ht h.symm) ht_m2
    (fun h ↦ hxa h.symm) ha.2.2.2.2

lemma c5T_nadj_c5A_of_c5F_succ {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {i : Fin 5} {x t a : V}
    (hx : x ∈ c5F f i) (hxa : ¬ G.Adj x a)
    (ht : t ∈ c5T f (i + 1)) (ha : a ∈ c5A f i) : ¬ G.Adj t a := by
  intro hta
  have ht_p2 : ¬ G.Adj t (f (i + 2)) := by
    have h := ht.2.2.2.2; have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hta (hx.2 (i + 2) (by fin_cases i <;> decide))
    (fun h ↦ c5F_nadj_c5T_succ hK4 f hx ht h.symm) ht_p2
    (fun h ↦ hxa h.symm) ha.2.2.2.1

lemma c5T0_nadj_c5FAll {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) (hF234 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c5F f j = ∅)
    {x : V} (hx : x ∈ c5T f 0) : ∀ y ∈ c5FAll f, ¬ G.Adj y x := by
  rintro y ⟨m, hym⟩
  rcases fin5_cases_rel 0 m with rfl | rfl | rfl | rfl | rfl
  · exact c5F_nadj_c5T_same hK4 f hym hx
  · exact c5F_nadj_c5T_pred hK4 f hym hx
  · exact absurd hym (by rw [hF234 (0 + 2) (by decide) (by decide)]; exact Set.notMem_empty _)
  · exact absurd hym (by rw [hF234 (0 - 2) (by decide) (by decide)]; exact Set.notMem_empty _)
  · exact absurd hym (by rw [hF234 (0 - 1) (by decide) (by decide)]; exact Set.notMem_empty _)

lemma c5T1_nadj_c5FAll {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) (hF234 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c5F f j = ∅)
    {x : V} (hx : x ∈ c5T f 1) : ∀ y ∈ c5FAll f, ¬ G.Adj y x := by
  rintro y ⟨m, hym⟩
  rcases fin5_cases_rel 0 m with rfl | rfl | rfl | rfl | rfl
  · exact c5F_nadj_c5T_succ hK4 f hym hx
  · exact c5F_nadj_c5T_same hK4 f hym hx
  · exact absurd hym (by rw [hF234 (0 + 2) (by decide) (by decide)]; exact Set.notMem_empty _)
  · exact absurd hym (by rw [hF234 (0 - 2) (by decide) (by decide)]; exact Set.notMem_empty _)
  · exact absurd hym (by rw [hF234 (0 - 1) (by decide) (by decide)]; exact Set.notMem_empty _)

lemma c5_not_mem_U_of_A {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) {i : Fin 5} {x : V}
    (hx : x ∈ c5A f i) : x ∉ c5U f := fun h ↦ hx.2.2.1 (h i)

lemma c5_not_mem_U_of_T {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) {i : Fin 5} {x : V}
    (hx : x ∈ c5T f i) : x ∉ c5U f := fun h ↦ hx.2.2.2.1 (h (i - 1))

lemma c5_not_mem_U_of_F {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) {i : Fin 5} {x : V}
    (hx : x ∈ c5F f i) : x ∉ c5U f := fun h ↦ hx.1 (h i)

end C5Base

end PaperLib.SimpleGraph
