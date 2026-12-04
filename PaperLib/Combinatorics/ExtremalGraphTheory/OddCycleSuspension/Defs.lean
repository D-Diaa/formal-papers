module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Vertex Suspensions, Bipartite-Core Suspension Families, and Suspended Turán Graphs

Develops the structural graph operations and graph families underlying odd-cycle spectral and
subgraph-count stability in Lean with standard axioms:
- Cut-vertex cycle splitting (`SimpleGraph.Walk.IsCycle.support_subset_of_cut_singleton` and
  `SimpleGraph.Copy.range_subset_of_cycleGraph_cut_singleton`), showing that no simple cycle can
  straddle two vertex sets meeting in at most one cut vertex with no cross-edges outside it.
- Asymmetric vertex suspension `SimpleGraph.vertexSuspend B H x y` on `V ⊕ {w : W // w ≠ y}`,
  equipping the glued graph with canonical induced embeddings of `B` and `H`, automatic finiteness
  and decidability instances, and exact vertex and edge counts.
- The bipartite-core suspension family `SimpleGraph.IsBipartiteCoreSuspension r G` ($\mathcal{G}_{n,
  r}$), its flat suspension-map characterization
  `SimpleGraph.isBipartiteCoreSuspension_iff_exists_map`, monotonicity, spanning-subgraph closure,
  isomorphism invariance, `(r - 1)`-colorability, and exact outside-vertex count `r - 1` on
  $\mathcal{G}_{n, r + 1} \setminus \mathcal{G}_{n, r}$.
- The suspended Turán clique family `SimpleGraph.IsSuspendedTuranClique r G` ($\mathcal{T}^*(r, n)$)
  and its concrete canonical representatives `SimpleGraph.suspendedTuranPlus r n` ($T_+(r, n)$) and
  `SimpleGraph.suspendedTuranMinus r n` ($T_-(r, n)$), establishing isomorphism classification,
  parity characterization of $T_+(r, n) \cong T_-(r, n)$, exact edge count
  `⌊(n - r + 1)^2 / 4⌋ + r.choose 2`, chromatic number `r`, membership in
  $\mathcal{G}_{n, r + 1} \setminus \mathcal{G}_{n, r}$, and $C_{2\ell + 1}$-freeness for
  `r ≤ 2 * ℓ`.

## Main declarations

* **Cut-vertex cycle splitting**:
  `SimpleGraph.Walk.IsCycle.support_subset_of_cut_singleton`,
  `SimpleGraph.Copy.range_subset_of_cycleGraph_cut_singleton`.
* **Vertex suspension**:
  `SimpleGraph.vertexSuspend`, `SimpleGraph.vertexSuspendInlEmb`,
  `SimpleGraph.vertexSuspendInrEmb`, `SimpleGraph.card_vertexSuspend_vert`,
  `SimpleGraph.card_edgeFinset_vertexSuspend`.
* **Bipartite-core suspension family**:
  `SimpleGraph.IsBipartiteCoreSuspension`, `SimpleGraph.isBipartiteCoreSuspension_def`,
  `SimpleGraph.isBipartiteCoreSuspension_iff_exists_map`,
  `SimpleGraph.isBipartiteCoreSuspension_iff_exists_map_sdiff`,
  `SimpleGraph.Iso.isBipartiteCoreSuspension_iff`, `SimpleGraph.IsBipartiteCoreSuspension.mono`,
  `SimpleGraph.IsBipartiteCoreSuspension.of_le`,
  `SimpleGraph.IsBipartite.isBipartiteCoreSuspension`,
  `SimpleGraph.IsBipartiteCoreSuspension.vertexSuspend`,
  `SimpleGraph.IsBipartiteCoreSuspension.colorable`,
  `SimpleGraph.IsBipartiteCoreSuspension.chromaticNumber_lt`,
  `SimpleGraph.card_sdiff_eq_of_isBipartiteCoreSuspension_succ`,
  `SimpleGraph.Copy.range_subset_core_or_fiber_of_cycleGraph`.
* **Suspended Turán clique family**:
  `SimpleGraph.IsSuspendedTuranClique`, `SimpleGraph.isSuspendedTuranClique_def`,
  `SimpleGraph.Iso.isSuspendedTuranClique_iff`, `SimpleGraph.suspendedTuranPlus`,
  `SimpleGraph.suspendedTuranMinus`, `SimpleGraph.isSuspendedTuranClique_suspendedTuranPlus`,
  `SimpleGraph.isSuspendedTuranClique_suspendedTuranMinus`,
  `SimpleGraph.isSuspendedTuranClique_iff_nonempty_iso`,
  `SimpleGraph.suspendedTuranPlusIsoMinus`,
  `SimpleGraph.nonempty_iso_suspendedTuranPlus_suspendedTuranMinus_iff`,
  `SimpleGraph.IsSuspendedTuranClique.card_edgeFinset`,
  `SimpleGraph.IsSuspendedTuranClique.isBipartiteCoreSuspension_succ`,
  `SimpleGraph.IsSuspendedTuranClique.chromaticNumber_eq`,
  `SimpleGraph.IsSuspendedTuranClique.not_isBipartiteCoreSuspension`,
  `SimpleGraph.IsSuspendedTuranClique.free_cycleGraph_odd`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cut-Vertex Cycle Splitting -/

section CutVertexCycle

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_mem_inter_of_walk_cross {A B : Set V}
    (hno_cross : ∀ a b, a ∉ B → b ∉ A → ¬ G.Adj a b) {u v : V} (w : G.Walk u v)
    (hsub : ∀ z ∈ w.support, z ∈ A ∨ z ∈ B) (hu : u ∉ B) (hv : v ∉ A) :
    ∃ z ∈ w.support, z ∈ A ∧ z ∈ B := by
  induction w with
  | @nil u =>
    rcases hsub u (by simp) with huA | huB
    · exact False.elim (hv huA)
    · exact False.elim (hu huB)
  | @cons u y v hadj w' ih =>
    by_cases hyB : y ∈ B
    · have hyA : y ∈ A := by
        by_contra hyA
        exact hno_cross u y hu hyA hadj
      exact ⟨y, List.mem_cons_of_mem u (Walk.start_mem_support w'), hyA, hyB⟩
    · obtain ⟨z, hz, hzA, hzB⟩ :=
        ih (fun z hz ↦ hsub z (List.mem_cons_of_mem u hz)) hyB hv
      exact ⟨z, List.mem_cons_of_mem u hz, hzA, hzB⟩

/-- If every vertex of a simple cycle `p` belongs to `A ∪ B`, `A ∩ B` contains at most one vertex
`x`, and no edge of `G` joins `V \ B` to `V \ A`, then `p` is supported entirely in `A` or entirely
in `B`. -/
theorem Walk.IsCycle.support_subset_of_cut_singleton {A B : Set V} {x u : V} {p : G.Walk u u}
    (hp : p.IsCycle) (hsub : ∀ z ∈ p.support, z ∈ A ∨ z ∈ B)
    (hinter : ∀ z, z ∈ A → z ∈ B → z = x)
    (hno_cross : ∀ a b, a ∉ B → b ∉ A → ¬ G.Adj a b) :
    (∀ z ∈ p.support, z ∈ A) ∨ (∀ z ∈ p.support, z ∈ B) := by
  classical
  by_contra! h
  obtain ⟨⟨b, hb, hbA⟩, ⟨a, ha, haB⟩⟩ := h
  let q : G.Walk a a := p.rotate a ha
  have hq : q.IsCycle := hp.rotate ha
  have hsub_q : ∀ z ∈ q.support, z ∈ A ∨ z ∈ B := fun z hz ↦
    hsub z ((Walk.mem_support_rotate_iff p a ha).mp hz)
  have hb_q : b ∈ q.support := (Walk.mem_support_rotate_iff p a ha).mpr hb
  have hab : a ≠ b := by
    rintro rfl
    rcases hsub a ha with haA | haB'
    · exact hbA haA
    · exact haB haB'
  let w₁ : G.Walk a b := q.takeUntil b hb_q
  let w₂ : G.Walk b a := q.dropUntil b hb_q
  have hq_eq : w₁.append w₂ = q := Walk.take_spec q hb_q
  have hsub₁ : ∀ z ∈ w₁.support, z ∈ A ∨ z ∈ B := fun z hz ↦
    hsub_q z (q.support_takeUntil_subset_support hb_q hz)
  have hsub₂ : ∀ z ∈ w₂.reverse.support, z ∈ A ∨ z ∈ B := fun z hz ↦
    hsub_q z (q.support_dropUntil_subset_support hb_q (by simpa using hz))
  obtain ⟨z₁, hz₁, hz₁A, hz₁B⟩ := exists_mem_inter_of_walk_cross hno_cross w₁ hsub₁ haB hbA
  obtain ⟨z₂, hz₂, hz₂A, hz₂B⟩ :=
    exists_mem_inter_of_walk_cross hno_cross w₂.reverse hsub₂ haB hbA
  have hz₁x : z₁ = x := hinter z₁ hz₁A hz₁B
  have hz₂x : z₂ = x := hinter z₂ hz₂A hz₂B
  rw [hz₁x] at hz₁ hz₁A hz₁B
  rw [hz₂x] at hz₂
  have hxa : x ≠ a := fun h ↦ haB (h ▸ hz₁B)
  have hxb : x ≠ b := fun h ↦ hbA (h ▸ hz₁A)
  have hx₁_tail : x ∈ w₁.support.tail := by
    rcases hw₁_eq : w₁ with _ | ⟨_, w₁'⟩
    · exact False.elim (hab rfl)
    · rw [hw₁_eq, Walk.support_cons, List.mem_cons] at hz₁
      exact hz₁.resolve_left hxa
  have hx₂_tail : x ∈ w₂.support.tail := by
    have hz₂' : x ∈ w₂.support := by simpa using hz₂
    rcases hw₂_eq : w₂ with _ | ⟨_, w₂'⟩
    · exact False.elim (hab rfl)
    · rw [hw₂_eq, Walk.support_cons, List.mem_cons] at hz₂'
      exact hz₂'.resolve_left hxb
  have htail_eq : q.support.tail = w₁.support.tail ++ w₂.support.tail := by
    rw [← hq_eq]
    rcases hw₁_eq : w₁ with _ | ⟨_, w₁'⟩
    · exact False.elim (hab rfl)
    · simp [Walk.support_append]
  have hnodup : (w₁.support.tail ++ w₂.support.tail).Nodup := htail_eq ▸ hq.support_nodup
  exact List.disjoint_of_nodup_append hnodup hx₁_tail hx₂_tail

/-- Every copy of `cycleGraph m` (`3 ≤ m`) in a graph `G` decomposed as `A ∪ B` along at most a
single cut vertex `x` with no cross-edges outside `x` has its image contained entirely in `A` or
entirely in `B`. -/
theorem Copy.range_subset_of_cycleGraph_cut_singleton {A B : Set V} {x : V} {m : ℕ}
    (hm : 3 ≤ m) (f : Copy (cycleGraph m) G) (hsub : Set.range f ⊆ A ∪ B)
    (hinter : ∀ z, z ∈ A → z ∈ B → z = x)
    (hno_cross : ∀ a b, a ∉ B → b ∉ A → ¬ G.Adj a b) :
    Set.range f ⊆ A ∨ Set.range f ⊆ B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let c : G.Walk (f 0) (f 0) := (cycleGraph.cycle k).map f.toHom
  have hc : c.IsCycle := cycleGraph.isCycle_cycle.map f.injective
  have hc_sub : ∀ z ∈ c.support, z ∈ A ∨ z ∈ B := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨i, _, rfl⟩ := hz
    exact hsub ⟨i, rfl⟩
  rcases hc.support_subset_of_cut_singleton hc_sub hinter hno_cross with hA | hB
  · left
    rintro _ ⟨i, rfl⟩
    apply hA (f i)
    rw [Walk.support_map]
    exact List.mem_map_of_mem (cycleGraph.mem_support_cycle i)
  · right
    rintro _ ⟨i, rfl⟩
    apply hB (f i)
    rw [Walk.support_map]
    exact List.mem_map_of_mem (cycleGraph.mem_support_cycle i)

private lemma isBipartite_free_cycleGraph_odd {H : SimpleGraph V} (hH : H.IsBipartite)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (cycleGraph (2 * ℓ + 1)).Free H := by
  rintro ⟨f⟩
  obtain ⟨c₀⟩ := hH
  let eBool : Fin 2 ≃ Bool :=
    { toFun := fun i ↦ i.val == 1
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  let cBool : (cycleGraph (2 * ℓ + 1)).Coloring Bool :=
    ((cycleGraph (2 * ℓ + 1)).recolorOfEquiv eBool) (c₀.comp f.toHom)
  have hm : 3 ≤ 2 * ℓ + 1 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  let w : (cycleGraph (k + 3)).Walk 0 0 := cycleGraph.cycle k
  let cBool' : (cycleGraph (k + 3)).Coloring Bool := hk ▸ cBool
  have hodd : Odd w.length := by
    rw [cycleGraph.length_cycle, ← hk]
    exact ⟨ℓ, rfl⟩
  have hcongr := (cBool'.odd_length_iff_not_congr w).mp hodd
  cases hc0 : cBool' 0 <;> simp [hc0] at hcongr

end CutVertexCycle

/-! ### 2. Asymmetric Vertex Suspension -/

section VertexSuspend

variable {V W : Type*}

/-- **Vertex suspension** `B.vertexSuspend H x y` ($B \oplus_{x \sim y} H$), obtained from the
disjoint union of `B : SimpleGraph V` and `H : SimpleGraph W` by identifying `y : W` with the
suspension vertex `x : V` on the carrier `V ⊕ {w : W // w ≠ y}` and adding no further edges. -/
def vertexSuspend (B : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) :
    SimpleGraph (V ⊕ {w : W // w ≠ y}) where
  Adj
    | .inl u₁, .inl u₂ => B.Adj u₁ u₂
    | .inr w₁, .inr w₂ => H.Adj w₁.1 w₂.1
    | .inl u, .inr w => u = x ∧ H.Adj y w.1
    | .inr w, .inl u => u = x ∧ H.Adj w.1 y
  symm := ⟨by
    rintro (u₁ | w₁) (u₂ | w₂) h
    · exact h.symm
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | w) h
    · exact B.loopless.irrefl u h
    · exact H.loopless.irrefl w.1 h⟩

lemma vertexSuspend_def (B : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W)
    (p q : V ⊕ {w : W // w ≠ y}) :
    (B.vertexSuspend H x y).Adj p q ↔
      match p, q with
      | .inl u₁, .inl u₂ => B.Adj u₁ u₂
      | .inr w₁, .inr w₂ => H.Adj w₁.1 w₂.1
      | .inl u, .inr w => u = x ∧ H.Adj y w.1
      | .inr w, .inl u => u = x ∧ H.Adj w.1 y := Iff.rfl

@[simp, grind =] lemma vertexSuspend_adj_inl_inl (B : SimpleGraph V) (H : SimpleGraph W)
    (x : V) (y : W) (u₁ u₂ : V) :
    (B.vertexSuspend H x y).Adj (.inl u₁) (.inl u₂) ↔ B.Adj u₁ u₂ := Iff.rfl

@[simp, grind =] lemma vertexSuspend_adj_inr_inr (B : SimpleGraph V) (H : SimpleGraph W)
    (x : V) (y : W) (w₁ w₂ : {w : W // w ≠ y}) :
    (B.vertexSuspend H x y).Adj (.inr w₁) (.inr w₂) ↔ H.Adj w₁.1 w₂.1 := Iff.rfl

@[simp, grind =] lemma vertexSuspend_adj_inl_inr (B : SimpleGraph V) (H : SimpleGraph W)
    (x : V) (y : W) (u : V) (w : {w : W // w ≠ y}) :
    (B.vertexSuspend H x y).Adj (.inl u) (.inr w) ↔ u = x ∧ H.Adj y w.1 := Iff.rfl

@[simp, grind =] lemma vertexSuspend_adj_inr_inl (B : SimpleGraph V) (H : SimpleGraph W)
    (x : V) (y : W) (w : {w : W // w ≠ y}) (u : V) :
    (B.vertexSuspend H x y).Adj (.inr w) (.inl u) ↔ u = x ∧ H.Adj w.1 y := Iff.rfl

/-- Decidable adjacency instance for `B.vertexSuspend H x y`. -/
instance instDecidableRelVertexSuspendAdj (B : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W)
    [DecidableEq V] [DecidableRel B.Adj] [DecidableRel H.Adj] :
    DecidableRel (B.vertexSuspend H x y).Adj
  | .inl u₁, .inl u₂ => inferInstanceAs (Decidable (B.Adj u₁ u₂))
  | .inr w₁, .inr w₂ => inferInstanceAs (Decidable (H.Adj w₁.1 w₂.1))
  | .inl u, .inr w => inferInstanceAs (Decidable (u = x ∧ H.Adj y w.1))
  | .inr w, .inl u => inferInstanceAs (Decidable (u = x ∧ H.Adj w.1 y))

/-- Canonical induced-subgraph embedding of `B` into `B.vertexSuspend H x y`. -/
def vertexSuspendInlEmb (B : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) :
    B ↪g B.vertexSuspend H x y where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma vertexSuspendInlEmb_apply (B : SimpleGraph V) (H : SimpleGraph W)
    (x : V) (y : W) (u : V) : B.vertexSuspendInlEmb H x y u = .inl u := rfl

/-- Canonical induced-subgraph embedding of `H` into `B.vertexSuspend H x y` sending `y ↦ .inl x`.
-/
def vertexSuspendInrEmb [DecidableEq W] (B : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) :
    H ↪g B.vertexSuspend H x y where
  toFun w := if hw : w = y then .inl x else .inr ⟨w, hw⟩
  inj' w₁ w₂ h := by
    dsimp only at h
    by_cases h₁ : w₁ = y <;> by_cases h₂ : w₂ = y
    · exact h₁.trans h₂.symm
    · simp only [h₁, h₂, ↓reduceDIte] at h; exact nomatch h
    · simp only [h₁, h₂, ↓reduceDIte] at h; exact nomatch h
    · simp only [h₁, h₂, ↓reduceDIte] at h
      exact congrArg Subtype.val (Sum.inr.inj h)
  map_rel_iff' {w₁ w₂} := by
    change (B.vertexSuspend H x y).Adj
      (if hw : w₁ = y then .inl x else .inr ⟨w₁, hw⟩)
      (if hw : w₂ = y then .inl x else .inr ⟨w₂, hw⟩) ↔ H.Adj w₁ w₂
    by_cases h₁ : w₁ = y <;> by_cases h₂ : w₂ = y
    · rw [h₁, h₂]
      simp only [↓reduceDIte, vertexSuspend_adj_inl_inl]
      exact ⟨fun h ↦ False.elim (B.loopless.irrefl x h),
        fun h ↦ False.elim (H.loopless.irrefl y h)⟩
    · subst h₁; simp [h₂]
    · subst h₂; simp [h₁]
    · simp [h₁, h₂]

@[simp, grind =] lemma vertexSuspendInrEmb_apply_base [DecidableEq W] (B : SimpleGraph V)
    (H : SimpleGraph W) (x : V) (y : W) : B.vertexSuspendInrEmb H x y y = .inl x := by
  simp [vertexSuspendInrEmb]

@[simp, grind =] lemma vertexSuspendInrEmb_apply_of_ne [DecidableEq W] (B : SimpleGraph V)
    (H : SimpleGraph W) (x : V) {y w : W} (hw : w ≠ y) :
    B.vertexSuspendInrEmb H x y w = .inr ⟨w, hw⟩ := by
  simp [vertexSuspendInrEmb, hw]

/-- Vertex-count formula `|V(B ⊕ H)| = |V(B)| + |V(H)| - 1`. -/
theorem card_vertexSuspend_vert (V : Type*) [Fintype V] [Fintype W] [DecidableEq W]
    (y : W) : Fintype.card (V ⊕ {w : W // w ≠ y}) = Fintype.card V + Fintype.card W - 1 := by
  have huniq : Fintype.card {w : W // w = y} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨y, rfl⟩, fun ⟨_, hw⟩ ↦ Subtype.ext hw⟩
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun w ↦ w = y), huniq]
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  omega

/-- Edge-count additivity `e(B ⊕ H) = e(B) + e(H)` for vertex suspension. -/
theorem card_edgeFinset_vertexSuspend [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (B : SimpleGraph V) (H : SimpleGraph W) [DecidableRel B.Adj] [DecidableRel H.Adj]
    (x : V) (y : W) :
    (B.vertexSuspend H x y).edgeFinset.card = B.edgeFinset.card + H.edgeFinset.card := by
  let embB : B.edgeFinset ↪ (B.vertexSuspend H x y).edgeFinset :=
    { toFun := fun e ↦ ⟨Sym2.map (B.vertexSuspendInlEmb H x y) e.1,
        mem_edgeFinset.mpr ((B.vertexSuspendInlEmb H x y).toHom.map_mem_edgeSet
          (mem_edgeFinset.mp e.2))⟩
      inj' := fun e₁ e₂ h ↦ Subtype.ext <|
        (Sym2.map.injective (B.vertexSuspendInlEmb H x y).injective) (Subtype.ext_iff.mp h) }
  let embH : H.edgeFinset ↪ (B.vertexSuspend H x y).edgeFinset :=
    { toFun := fun e ↦ ⟨Sym2.map (B.vertexSuspendInrEmb H x y) e.1,
        mem_edgeFinset.mpr ((B.vertexSuspendInrEmb H x y).toHom.map_mem_edgeSet
          (mem_edgeFinset.mp e.2))⟩
      inj' := fun e₁ e₂ h ↦ Subtype.ext <|
        (Sym2.map.injective (B.vertexSuspendInrEmb H x y).injective) (Subtype.ext_iff.mp h) }
  have hdisj : Disjoint (Finset.univ.map embB) (Finset.univ.map embH) := by
    rw [Finset.disjoint_left]
    rintro e heB heH
    rw [Finset.mem_map] at heB heH
    obtain ⟨⟨e₁, he₁⟩, -, rfl⟩ := heB
    obtain ⟨⟨e₂, he₂⟩, -, heq⟩ := heH
    have heq' : Sym2.map (B.vertexSuspendInrEmb H x y) e₂ =
        Sym2.map (B.vertexSuspendInlEmb H x y) e₁ := Subtype.ext_iff.mp heq
    induction e₁ using Sym2.ind with | _ a₁ a₂ =>
    induction e₂ using Sym2.ind with | _ b₁ b₂ =>
    rw [mem_edgeFinset, mem_edgeSet] at he₁ he₂
    have hb : ¬ (b₁ = y ∧ b₂ = y) := fun ⟨h₁, h₂⟩ ↦ H.ne_of_adj he₂ (h₁.trans h₂.symm)
    change s(B.vertexSuspendInrEmb H x y b₁, B.vertexSuspendInrEmb H x y b₂) =
      s(.inl a₁, .inl a₂) at heq'
    rw [Sym2.eq_iff] at heq'
    by_cases hb₁ : b₁ = y
    · have hb₂ : b₂ ≠ y := fun h ↦ hb ⟨hb₁, h⟩
      rw [hb₁, vertexSuspendInrEmb_apply_base, vertexSuspendInrEmb_apply_of_ne B H x hb₂] at heq'
      simp at heq'
    · rw [vertexSuspendInrEmb_apply_of_ne B H x hb₁] at heq'
      simp at heq'
  have hunion : Finset.univ.map embB ∪ Finset.univ.map embH = Finset.univ := by
    ext ⟨e, he⟩
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    induction e using Sym2.ind with | _ p q =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rcases p with u₁ | ⟨w₁, hw₁⟩ <;> rcases q with u₂ | ⟨w₂, hw₂⟩
    · exact Or.inl ⟨⟨s(u₁, u₂), mem_edgeFinset.mpr he⟩, Subtype.ext rfl⟩
    · obtain ⟨rfl, hadj⟩ := he
      refine Or.inr ⟨⟨s(y, w₂), mem_edgeFinset.mpr hadj⟩, Subtype.ext ?_⟩
      change s(B.vertexSuspendInrEmb H u₁ y y, B.vertexSuspendInrEmb H u₁ y w₂) =
        s(.inl u₁, .inr ⟨w₂, hw₂⟩)
      rw [vertexSuspendInrEmb_apply_base, vertexSuspendInrEmb_apply_of_ne B H u₁ hw₂]
    · obtain ⟨rfl, hadj⟩ := he
      refine Or.inr ⟨⟨s(w₁, y), mem_edgeFinset.mpr hadj⟩, Subtype.ext ?_⟩
      change s(B.vertexSuspendInrEmb H u₂ y w₁, B.vertexSuspendInrEmb H u₂ y y) =
        s(.inr ⟨w₁, hw₁⟩, .inl u₂)
      rw [vertexSuspendInrEmb_apply_of_ne B H u₂ hw₁, vertexSuspendInrEmb_apply_base]
    · refine Or.inr ⟨⟨s(w₁, w₂), mem_edgeFinset.mpr he⟩, Subtype.ext ?_⟩
      change s(B.vertexSuspendInrEmb H x y w₁, B.vertexSuspendInrEmb H x y w₂) =
        s(.inr ⟨w₁, hw₁⟩, .inr ⟨w₂, hw₂⟩)
      rw [vertexSuspendInrEmb_apply_of_ne B H x hw₁, vertexSuspendInrEmb_apply_of_ne B H x hw₂]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hcard
  simpa using hcard.symm

end VertexSuspend

/-! ### 3. Bipartite-Core Suspension Family $\mathcal{G}_{n, r}$ -/

section BipartiteCoreSuspension

/-- **Bipartite-core suspension family** $\mathcal{G}_{n, r}$ (`r ≥ 2`, `n = Fintype.card V`):
`G` is obtained from an induced bipartite core `G[C]` by suspending `s` pairwise outside-disjoint
subgraphs on `D 0, …, D (s - 1)` at core vertices `x 0, …, x (s - 1) ∈ C` with total outside
vertex count `∑ i, (D i).card ≤ r - 2`, no edges between distinct `D i` and `D j`, and all edges
between `D i` and `C` landing at `x i`. -/
def IsBipartiteCoreSuspension {V : Type*} (r : ℕ) (G : SimpleGraph V) : Prop :=
  2 ≤ r ∧ ∃ (s : ℕ) (C : Finset V) (D : Fin s → Finset V) (x : Fin s → V),
    (∀ i, x i ∈ C) ∧
    (∀ i, ∀ u ∈ D i, u ∉ C) ∧
    (∀ i j, i ≠ j → ∀ u, u ∈ D i → u ∉ D j) ∧
    (∀ v : V, v ∈ C ∨ ∃ i, v ∈ D i) ∧
    (∑ i, (D i).card) ≤ r - 2 ∧
    (G.induce (C : Set V)).IsBipartite ∧
    (∀ i j, i ≠ j → ∀ u ∈ D i, ∀ v ∈ D j, ¬ G.Adj u v) ∧
    (∀ i, ∀ u ∈ D i, ∀ z ∈ C, G.Adj u z → z = x i)

lemma isBipartiteCoreSuspension_def {V : Type*} (r : ℕ) (G : SimpleGraph V) :
    G.IsBipartiteCoreSuspension r ↔
      2 ≤ r ∧ ∃ (s : ℕ) (C : Finset V) (D : Fin s → Finset V) (x : Fin s → V),
        (∀ i, x i ∈ C) ∧
        (∀ i, ∀ u ∈ D i, u ∉ C) ∧
        (∀ i j, i ≠ j → ∀ u, u ∈ D i → u ∉ D j) ∧
        (∀ v : V, v ∈ C ∨ ∃ i, v ∈ D i) ∧
        (∑ i, (D i).card) ≤ r - 2 ∧
        (G.induce (C : Set V)).IsBipartite ∧
        (∀ i j, i ≠ j → ∀ u ∈ D i, ∀ v ∈ D j, ¬ G.Adj u v) ∧
        (∀ i, ∀ u ∈ D i, ∀ z ∈ C, G.Adj u z → z = x i) := Iff.rfl

/-- Flat suspension-map characterization of `IsBipartiteCoreSuspension` (without `[DecidableEq]`):
`G ∈ 𝒢_{n, r}` iff there exist a core finset `C` (nonempty when `V` is nonempty) and a map
`σ : V → V` sending outside vertices into `C` such that `G[C]` is bipartite,
`Fintype.card V - C.card ≤ r - 2`, all edges from `u ∉ C` to `C` hit `σ u`, and adjacent outside
vertices share the same image under `σ`. -/
theorem isBipartiteCoreSuspension_iff_exists_map {V : Type*} [Fintype V] (r : ℕ)
    (G : SimpleGraph V) :
    G.IsBipartiteCoreSuspension r ↔
      2 ≤ r ∧ ∃ (C : Finset V) (σ : V → V),
        (0 < Fintype.card V → C.Nonempty) ∧
        (G.induce (C : Set V)).IsBipartite ∧
        Fintype.card V - C.card ≤ r - 2 ∧
        (∀ u ∉ C, σ u ∈ C) ∧
        (∀ u ∉ C, ∀ z ∈ C, G.Adj u z → z = σ u) ∧
        (∀ u ∉ C, ∀ v ∉ C, G.Adj u v → σ u = σ v) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨hr, s, C, D, x, hxC, hDC, hDdisj, hcov, hsum, hbip, hno_cross, hhit⟩
    have hCne : 0 < Fintype.card V → C.Nonempty := by
      intro hpos
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      rcases hcov v₀ with hvC | ⟨i, _⟩
      · exact ⟨v₀, hvC⟩
      · exact ⟨x i, hxC i⟩
    have hunion : Finset.biUnion Finset.univ D = Finset.univ \ C := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun ⟨i, hv⟩ ↦ hDC i v hv, fun hvC ↦ (hcov v).resolve_left hvC⟩
    have hpdisj : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint D := by
      intro i _ j _ hij
      change Disjoint (D i) (D j)
      rw [Finset.disjoint_left]
      exact hDdisj i j hij
    have hcard_out : Fintype.card V - C.card = ∑ i, (D i).card := by
      have hc : (Finset.univ \ C).card = Fintype.card V - C.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
      rw [← hc, ← hunion, Finset.card_biUnion hpdisj]
    let idx : ∀ u, u ∉ C → Fin s := fun u hu ↦ ((hcov u).resolve_left hu).choose
    have hidx : ∀ u (hu : u ∉ C), u ∈ D (idx u hu) := fun u hu ↦
      ((hcov u).resolve_left hu).choose_spec
    let σ : V → V := fun u ↦ if hu : u ∈ C then u else x (idx u hu)
    refine ⟨hr, C, σ, hCne, hbip, hcard_out ▸ hsum, ?_, ?_, ?_⟩
    · intro u hu; simp [σ, hu, hxC]
    · intro u hu z hz hadj
      simp only [σ, hu, ↓reduceDIte]
      exact hhit (idx u hu) u (hidx u hu) z hz hadj
    · intro u hu v hv hadj
      simp only [σ, hu, hv, ↓reduceDIte]
      have hij : idx u hu = idx v hv := by
        by_contra hne
        exact hno_cross (idx u hu) (idx v hv) hne u (hidx u hu) v (hidx v hv) hadj
      rw [hij]
  · rintro ⟨hr, C, σ, _, hbip, hcard, hσC, hhit, hsame⟩
    let img : Finset V := (Finset.univ \ C).image σ
    let s : ℕ := img.card
    let eqv : Fin s ≃ {z : V // z ∈ img} := (Finset.equivFin img).symm
    let x : Fin s → V := fun i ↦ (eqv i).1
    let D : Fin s → Finset V := fun i ↦ (Finset.univ \ C).filter (fun u ↦ σ u = x i)
    have hxC : ∀ i, x i ∈ C := by
      intro i
      have hmem : x i ∈ img := (eqv i).2
      rw [Finset.mem_image] at hmem
      obtain ⟨u, hu, hσu⟩ := hmem
      rw [Finset.mem_sdiff] at hu
      exact hσu ▸ hσC u hu.2
    have hDC : ∀ i, ∀ u ∈ D i, u ∉ C := by
      intro i u hu
      rw [Finset.mem_filter, Finset.mem_sdiff] at hu
      exact hu.1.2
    have hDdisj : ∀ i j, i ≠ j → ∀ u, u ∈ D i → u ∉ D j := by
      intro i j hij u hui huj
      rw [Finset.mem_filter] at hui huj
      apply hij
      apply eqv.injective
      ext
      exact hui.2.symm.trans huj.2
    have hcov : ∀ v : V, v ∈ C ∨ ∃ i, v ∈ D i := by
      intro v
      by_cases hv : v ∈ C
      · exact Or.inl hv
      · right
        have hv_sdiff : v ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        have hσ_mem : σ v ∈ img := Finset.mem_image_of_mem σ hv_sdiff
        refine ⟨eqv.symm ⟨σ v, hσ_mem⟩, Finset.mem_filter.mpr ⟨hv_sdiff, ?_⟩⟩
        simp [x]
    have hpdisj : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint D := by
      intro i _ j _ hij
      change Disjoint (D i) (D j)
      rw [Finset.disjoint_left]
      exact hDdisj i j hij
    have hunion : Finset.biUnion Finset.univ D = Finset.univ \ C := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun ⟨i, hu⟩ ↦ hDC i u hu, fun huC ↦ (hcov u).resolve_left huC⟩
    have hsum : (∑ i, (D i).card) ≤ r - 2 := by
      rw [← Finset.card_biUnion hpdisj, hunion,
        Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
      exact hcard
    refine ⟨hr, s, C, D, x, hxC, hDC, hDdisj, hcov, hsum, hbip, ?_, ?_⟩
    · intro i j hij u hui v hvj hadj
      have huC : u ∉ C := hDC i u hui
      have hvC : v ∉ C := hDC j v hvj
      rw [Finset.mem_filter] at hui hvj
      apply hij
      apply eqv.injective
      ext
      exact hui.2.symm.trans ((hsame u huC v hvC hadj).trans hvj.2)
    · intro i u hui z hz hadj
      have huC : u ∉ C := hDC i u hui
      rw [Finset.mem_filter] at hui
      exact (hhit u huC z hz hadj).trans hui.2

/-- Set-difference form of the suspension-map characterization `(Finset.univ \ C).card ≤ r - 2`. -/
@[simp, grind =] theorem isBipartiteCoreSuspension_iff_exists_map_sdiff {V : Type*} [Fintype V]
    [DecidableEq V] (r : ℕ) (G : SimpleGraph V) :
    G.IsBipartiteCoreSuspension r ↔
      2 ≤ r ∧ ∃ (C : Finset V) (σ : V → V),
        (0 < Fintype.card V → C.Nonempty) ∧
        (G.induce (C : Set V)).IsBipartite ∧
        (Finset.univ \ C).card ≤ r - 2 ∧
        (∀ u ∉ C, σ u ∈ C) ∧
        (∀ u ∉ C, ∀ z ∈ C, G.Adj u z → z = σ u) ∧
        (∀ u ∉ C, ∀ v ∉ C, G.Adj u v → σ u = σ v) := by
  rw [isBipartiteCoreSuspension_iff_exists_map]
  simp_rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

private lemma Iso.isBipartiteCoreSuspension_imp {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {r : ℕ}
    (hG : G.IsBipartiteCoreSuspension r) : H.IsBipartiteCoreSuspension r := by
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofFinite W
  rw [isBipartiteCoreSuspension_iff_exists_map] at hG ⊢
  obtain ⟨hr, C, σ, hCne, hbip, hcard, hσC, hhit, hsame⟩ := hG
  let C' : Finset W := C.map f.toEquiv.toEmbedding
  let σ' : W → W := fun w ↦ f (σ (f.symm w))
  have hmem : ∀ w : W, w ∈ C' ↔ f.symm w ∈ C := by
    intro w
    simp only [C', Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨u, hu, hfu⟩ ↦ by simpa [← hfu] using hu, fun h ↦ ⟨f.symm w, h, by simp⟩⟩
  have hind : H.induce (C' : Set W) ≃g G.induce (C : Set V) :=
    { toFun := fun w ↦ ⟨f.symm w.1, (hmem w.1).mp w.2⟩
      invFun := fun u ↦ ⟨f u.1, (hmem (f u.1)).mpr (by simp)⟩
      left_inv := fun w ↦ Subtype.ext (f.apply_symm_apply w.1)
      right_inv := fun u ↦ Subtype.ext (f.symm_apply_apply u.1)
      map_rel_iff' := f.symm.map_rel_iff }
  refine ⟨hr, C', σ', ?_, ⟨hbip.some.comp hind.toHom⟩, ?_, ?_, ?_, ?_⟩
  · intro hpos
    rw [← Fintype.card_congr f.toEquiv] at hpos
    obtain ⟨u₀, hu₀⟩ := hCne hpos
    exact ⟨f u₀, Finset.mem_map.mpr ⟨u₀, hu₀, rfl⟩⟩
  · simpa [C', Fintype.card_congr f.toEquiv] using hcard
  · intro w hw
    rw [hmem] at hw ⊢
    simpa [σ'] using hσC (f.symm w) hw
  · intro w hw z hz hadj
    rw [hmem] at hw hz
    have hadj' : G.Adj (f.symm w) (f.symm z) := f.symm.map_adj_iff.mpr hadj
    have heq := hhit (f.symm w) hw (f.symm z) hz hadj'
    exact f.symm.injective (by simpa [σ'] using heq)
  · intro u hu v hv hadj
    rw [hmem] at hu hv
    have hadj' : G.Adj (f.symm u) (f.symm v) := f.symm.map_adj_iff.mpr hadj
    simp [σ', hsame (f.symm u) hu (f.symm v) hv hadj']

/-- Graph isomorphism invariance of `IsBipartiteCoreSuspension`. -/
theorem Iso.isBipartiteCoreSuspension_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    G.IsBipartiteCoreSuspension r ↔ H.IsBipartiteCoreSuspension r :=
  ⟨e.isBipartiteCoreSuspension_imp, e.symm.isBipartiteCoreSuspension_imp⟩

/-- Monotonicity of `IsBipartiteCoreSuspension` in the parameter `r`. -/
theorem IsBipartiteCoreSuspension.mono {V : Type*} [Finite V] {G : SimpleGraph V} {r r' : ℕ}
    (hrr' : r ≤ r') (hG : G.IsBipartiteCoreSuspension r) : G.IsBipartiteCoreSuspension r' := by
  let : Fintype V := Fintype.ofFinite V
  rw [isBipartiteCoreSuspension_iff_exists_map] at hG ⊢
  obtain ⟨hr, C, σ, hCne, hbip, hcard, hσC, hhit, hsame⟩ := hG
  exact ⟨hr.trans hrr', C, σ, hCne, hbip, hcard.trans (Nat.sub_le_sub_right hrr' 2),
    hσC, hhit, hsame⟩

/-- Spanning-subgraph (edge-deletion) closure of `IsBipartiteCoreSuspension`. -/
theorem IsBipartiteCoreSuspension.of_le {V : Type*} [Finite V] {G G' : SimpleGraph V} {r : ℕ}
    (hle : G' ≤ G) (hG : G.IsBipartiteCoreSuspension r) : G'.IsBipartiteCoreSuspension r := by
  let : Fintype V := Fintype.ofFinite V
  rw [isBipartiteCoreSuspension_iff_exists_map] at hG ⊢
  obtain ⟨hr, C, σ, hCne, hbip, hcard, hσC, hhit, hsame⟩ := hG
  have hbip' : (G'.induce (C : Set V)).IsBipartite :=
    ⟨hbip.some.comp (Hom.ofLE (G₁ := G'.induce (C : Set V)) (G₂ := G.induce (C : Set V))
      fun _ _ h ↦ hle h)⟩
  refine ⟨hr, C, σ, hCne, hbip', hcard, hσC, ?_, ?_⟩
  · exact fun u hu z hz hadj ↦ hhit u hu z hz (hle hadj)
  · exact fun u hu v hv hadj ↦ hsame u hu v hv (hle hadj)

/-- Every finite bipartite graph belongs to `𝒢_{n, r}` for every `r ≥ 2`. -/
theorem IsBipartite.isBipartiteCoreSuspension {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {r : ℕ} (hr : 2 ≤ r) : G.IsBipartiteCoreSuspension r := by
  let : Fintype V := Fintype.ofFinite V
  exact ⟨hr, 0, Finset.univ, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0, fun v ↦ Or.inl (Finset.mem_univ v), by simp,
    ⟨hG.some.comp (Embedding.induce _).toHom⟩, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Suspending a finite nonempty graph `H` on a graph `B ∈ 𝒢_{m, r}` (`m ≥ 1`) produces a graph in
`𝒢_{m + |W| - 1, r + |W| - 1}`. -/
theorem IsBipartiteCoreSuspension.vertexSuspend {V W : Type*} [Finite V] [Fintype W]
    {B : SimpleGraph V} (H : SimpleGraph W) {r : ℕ}
    (hB : B.IsBipartiteCoreSuspension r) (x : V) (y : W) :
    (B.vertexSuspend H x y).IsBipartiteCoreSuspension (r + Fintype.card W - 1) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [isBipartiteCoreSuspension_iff_exists_map] at hB ⊢
  obtain ⟨hr, C, σ, hCne, hbip, hcard, hσC, hhit, hsame⟩ := hB
  have hW : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  let C' : Finset (V ⊕ {w : W // w ≠ y}) := C.map ⟨Sum.inl, Sum.inl_injective⟩
  let baseCore : V := if x ∈ C then x else σ x
  have hbaseCore : baseCore ∈ C := by
    dsimp only [baseCore]
    split_ifs with hx
    · exact hx
    · exact hσC x hx
  let σ' : V ⊕ {w : W // w ≠ y} → V ⊕ {w : W // w ≠ y}
    | .inl u => .inl (σ u)
    | .inr _ => .inl baseCore
  have hmem : ∀ p : V ⊕ {w : W // w ≠ y}, p ∈ C' ↔ ∃ u ∈ C, p = .inl u := by
    intro p; simp [C', eq_comm]
  have hind : (B.vertexSuspend H x y).induce (C' : Set _) ≃g B.induce (C : Set V) :=
    { toFun := fun p ↦ ⟨((hmem p.1).mp p.2).choose, ((hmem p.1).mp p.2).choose_spec.1⟩
      invFun := fun u ↦ ⟨.inl u.1, (hmem (.inl u.1)).mpr ⟨u.1, u.2, rfl⟩⟩
      left_inv := fun p ↦ Subtype.ext ((hmem p.1).mp p.2).choose_spec.2.symm
      right_inv := fun u ↦ Subtype.ext <| Sum.inl.inj
        ((hmem (.inl u.1)).mp ((hmem (.inl u.1)).mpr ⟨u.1, u.2, rfl⟩)).choose_spec.2.symm
      map_rel_iff' := fun {p₁ p₂} ↦ by
        have h₁ := ((hmem p₁.1).mp p₁.2).choose_spec.2
        have h₂ := ((hmem p₂.1).mp p₂.2).choose_spec.2
        change B.Adj _ _ ↔ (B.vertexSuspend H x y).Adj p₁.1 p₂.1
        rw [h₁, h₂]; rfl }
  refine ⟨by omega, C', σ', ?_, ⟨hbip.some.comp hind.toHom⟩, ?_, ?_, ?_, ?_⟩
  · intro _
    obtain ⟨u₀, hu₀⟩ := hCne (Fintype.card_pos_iff.mpr ⟨x⟩)
    exact ⟨.inl u₀, (hmem _).mpr ⟨u₀, hu₀, rfl⟩⟩
  · rw [card_vertexSuspend_vert V y]
    have hC'_card : C'.card = C.card := Finset.card_map _
    have hCV : C.card ≤ Fintype.card V := C.card_le_univ
    omega
  · rintro (u | w) hp
    · have hu : u ∉ C := fun h ↦ hp ((hmem _).mpr ⟨u, h, rfl⟩)
      exact (hmem _).mpr ⟨σ u, hσC u hu, rfl⟩
    · exact (hmem _).mpr ⟨baseCore, hbaseCore, rfl⟩
  · rintro (u | w) hp z hz hadj
    · obtain ⟨z₀, hz₀, rfl⟩ := (hmem z).mp hz
      have hu : u ∉ C := fun h ↦ hp ((hmem _).mpr ⟨u, h, rfl⟩)
      exact congrArg Sum.inl (hhit u hu z₀ hz₀ hadj)
    · obtain ⟨z₀, hz₀, rfl⟩ := (hmem z).mp hz
      obtain ⟨hzx, -⟩ := hadj
      subst hzx
      simp [σ', baseCore, hz₀]
  · rintro (u₁ | w₁) h₁ (u₂ | w₂) h₂ hadj
    · have hu₁ : u₁ ∉ C := fun h ↦ h₁ ((hmem _).mpr ⟨u₁, h, rfl⟩)
      have hu₂ : u₂ ∉ C := fun h ↦ h₂ ((hmem _).mpr ⟨u₂, h, rfl⟩)
      exact congrArg Sum.inl (hsame u₁ hu₁ u₂ hu₂ hadj)
    · obtain ⟨hu₁, -⟩ := hadj
      subst hu₁
      have hx : u₁ ∉ C := fun h ↦ h₁ ((hmem _).mpr ⟨u₁, h, rfl⟩)
      simp [σ', baseCore, hx]
    · obtain ⟨hu₂, -⟩ := hadj
      subst hu₂
      have hx : u₂ ∉ C := fun h ↦ h₂ ((hmem _).mpr ⟨u₂, h, rfl⟩)
      simp [σ', baseCore, hx]
    · rfl

/-- For `r ≥ 3`, every graph in `𝒢_{n, r}` is `(r - 1)`-colorable. -/
theorem IsBipartiteCoreSuspension.colorable {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hr : 3 ≤ r) (hG : G.IsBipartiteCoreSuspension r) : G.Colorable (r - 1) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [isBipartiteCoreSuspension_iff_exists_map_sdiff] at hG
  obtain ⟨-, C, σ, -, ⟨c₀⟩, hcard, hσC, hhit, -⟩ := hG
  let k : ℕ := (Finset.univ \ C).card
  let eqv : {u : V // u ∈ Finset.univ \ C} ≃ Fin k := Finset.equivFin (Finset.univ \ C)
  let col : V → Fin (r - 1) := fun v ↦
    if hv : v ∈ C then
      ⟨(c₀ ⟨v, hv⟩).val, by have := (c₀ ⟨v, hv⟩).isLt; omega⟩
    else
      let b := eqv ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
      if b.val = 0 then
        ⟨1 - (c₀ ⟨σ v, hσC v hv⟩).val, by omega⟩
      else
        ⟨b.val + 1, by have := b.isLt; omega⟩
  refine ⟨Coloring.mk col ?_⟩
  intro u v hadj
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · simp only [col, hu, hv, ↓reduceDIte]
    rw [ne_eq, Fin.ext_iff]
    dsimp only
    exact Fin.val_ne_of_ne (c₀.valid (show (G.induce (C : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj))
  · have hv_eq : u = σ v := hhit v hv u hu hadj.symm
    subst hv_eq
    simp only [col, hu, hv, ↓reduceDIte]
    split_ifs with hb
    · rw [ne_eq, Fin.ext_iff]; dsimp only
      have hlt := (c₀ ⟨σ v, hu⟩).isLt
      omega
    · rw [ne_eq, Fin.ext_iff]; dsimp only
      have hlt := (c₀ ⟨σ v, hu⟩).isLt
      omega
  · have hu_eq : v = σ u := hhit u hu v hv hadj
    subst hu_eq
    simp only [col, hu, hv, ↓reduceDIte]
    split_ifs with hb
    · rw [ne_eq, Fin.ext_iff]; dsimp only
      have hlt := (c₀ ⟨σ u, hv⟩).isLt
      omega
    · rw [ne_eq, Fin.ext_iff]; dsimp only
      have hlt := (c₀ ⟨σ u, hv⟩).isLt
      omega
  · have hne : u ≠ v := G.ne_of_adj hadj
    have hb_ne : eqv ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩ ≠
        eqv ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ := fun h ↦
      hne (Subtype.ext_iff.mp (eqv.injective h))
    simp only [col, hu, hv, ↓reduceDIte]
    split_ifs with hbu hbv hbv
    · exact absurd (Fin.ext (hbu.trans hbv.symm)) hb_ne
    · rw [ne_eq, Fin.ext_iff]; dsimp only; omega
    · rw [ne_eq, Fin.ext_iff]; dsimp only; omega
    · rw [ne_eq, Fin.ext_iff]; dsimp only
      have := Fin.val_ne_of_ne hb_ne
      omega

/-- For `r ≥ 3`, every graph in `𝒢_{n, r}` has chromatic number strictly less than `r`. -/
theorem IsBipartiteCoreSuspension.chromaticNumber_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hr : 3 ≤ r) (hG : G.IsBipartiteCoreSuspension r) :
    G.chromaticNumber < (r : ℕ∞) := by
  have hle : G.chromaticNumber ≤ ((r - 1 : ℕ) : ℕ∞) := (hG.colorable hr).chromaticNumber_le
  exact lt_of_le_of_lt hle (by exact_mod_cast (show r - 1 < r by omega))

/-- For `G ∈ 𝒢_{n, r + 1} \ 𝒢_{n, r}` (`r ≥ 2`), every witnessing bipartite core `C` with at most
`r - 1` outside vertices has `|V \ C| = r - 1` and `|C| = |V| - (r - 1)`. -/
theorem card_sdiff_eq_of_isBipartiteCoreSuspension_succ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r) (hnot : ¬ G.IsBipartiteCoreSuspension r)
    {C : Finset V} {σ : V → V} (hCne : 0 < Fintype.card V → C.Nonempty)
    (hbip : (G.induce (C : Set V)).IsBipartite) (hcard : (Finset.univ \ C).card ≤ r - 1)
    (hσC : ∀ u ∉ C, σ u ∈ C) (hhit : ∀ u ∉ C, ∀ z ∈ C, G.Adj u z → z = σ u)
    (hsame : ∀ u ∉ C, ∀ v ∉ C, G.Adj u v → σ u = σ v) :
    (Finset.univ \ C).card = r - 1 ∧ C.card = Fintype.card V - (r - 1) := by
  have hnle : ¬ (Finset.univ \ C).card ≤ r - 2 := fun hle ↦
    hnot ((isBipartiteCoreSuspension_iff_exists_map_sdiff r G).mpr
      ⟨hr, C, σ, hCne, hbip, hle, hσC, hhit, hsame⟩)
  have hout : (Finset.univ \ C).card = r - 1 := by omega
  have hsum : (Finset.univ \ C).card + C.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C), Finset.card_univ]
  exact ⟨hout, by omega⟩

/-- Every copy of `cycleGraph m` (`3 ≤ m`) in a suspension-map graph `(C, σ)` has its vertex image
contained either entirely in the core `C` or entirely in a single suspended piece
`{v | v = x ∨ (v ∉ C ∧ σ v = x)}` for some `x ∈ C`. -/
theorem Copy.range_subset_core_or_fiber_of_cycleGraph {V : Type*} {G : SimpleGraph V}
    {C : Finset V} {σ : V → V} (hσC : ∀ u ∉ C, σ u ∈ C)
    (hhit : ∀ u ∉ C, ∀ z ∈ C, G.Adj u z → z = σ u)
    (hsame : ∀ u ∉ C, ∀ v ∉ C, G.Adj u v → σ u = σ v) {m : ℕ} (hm : 3 ≤ m)
    (f : Copy (cycleGraph m) G) :
    Set.range f ⊆ (C : Set V) ∨
      ∃ x ∈ C, Set.range f ⊆ {v : V | v = x ∨ (v ∉ C ∧ σ v = x)} := by
  classical
  by_cases hcore : Set.range f ⊆ (C : Set V)
  · exact Or.inl hcore
  · right
    obtain ⟨_, ⟨i₀, rfl⟩, hi₀C⟩ := Set.not_subset.mp hcore
    let x : V := σ (f i₀)
    have hxC : x ∈ C := hσC (f i₀) hi₀C
    let A : Set V := {v : V | v = x ∨ (v ∉ C ∧ σ v = x)}
    let B : Set V := {v : V | v ∈ C ∨ σ v ≠ x}
    have hsub : Set.range f ⊆ A ∪ B := fun v _ ↦ by
      by_cases hv : v ∈ C
      · exact Or.inr (Or.inl hv)
      · by_cases hσ : σ v = x
        · exact Or.inl (Or.inr ⟨hv, hσ⟩)
        · exact Or.inr (Or.inr hσ)
    have hinter : ∀ z, z ∈ A → z ∈ B → z = x := by
      rintro z (rfl | ⟨hzC, hσz⟩) (hzC' | hσz')
      · rfl
      · rfl
      · exact False.elim (hzC hzC')
      · exact False.elim (hσz' hσz)
    have hno_cross : ∀ a b, a ∉ B → b ∉ A → ¬ G.Adj a b := by
      intro a b haB hbA hadj
      have haC : a ∉ C := fun h ↦ haB (Or.inl h)
      have hσa : σ a = x := by by_contra h; exact haB (Or.inr h)
      by_cases hbC : b ∈ C
      · exact hbA (Or.inl ((hhit a haC b hbC hadj).trans hσa))
      · exact hbA (Or.inr ⟨hbC, (hsame a haC b hbC hadj).symm.trans hσa⟩)
    rcases f.range_subset_of_cycleGraph_cut_singleton hm hsub hinter hno_cross with hA | hB
    · exact ⟨x, hxC, hA⟩
    · exact False.elim ((hB ⟨i₀, rfl⟩).elim hi₀C (fun h ↦ h rfl))

end BipartiteCoreSuspension

/-! ### 4. Suspended Turán Clique Family $\mathcal{T}^*(r, n)$ -/

section SuspendedTuranClique

/-- **Suspended Turán clique family** $\mathcal{T}^*(r, n)$ (`1 ≤ r ≤ n`, `n = Fintype.card V`):
`G` is obtained from an induced balanced bipartite Turán core `G[C] ≃g turanGraph (n - r + 1) 2`
by suspending a clique `K_r` on `{x} ∪ (V \ C)` at a single core vertex `x ∈ C`. -/
def IsSuspendedTuranClique {V : Type*} [Fintype V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  1 ≤ r ∧ r ≤ Fintype.card V ∧
    ∃ (C : Finset V) (x : V), x ∈ C ∧
      C.card = Fintype.card V - r + 1 ∧
      Nonempty (G.induce (C : Set V) ≃g turanGraph (Fintype.card V - r + 1) 2) ∧
      G.IsClique {v : V | v = x ∨ v ∉ C} ∧
      ∀ u ∉ C, ∀ z ∈ C, (G.Adj u z ↔ z = x)

lemma isSuspendedTuranClique_def {V : Type*} [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    G.IsSuspendedTuranClique r ↔
      1 ≤ r ∧ r ≤ Fintype.card V ∧
        ∃ (C : Finset V) (x : V), x ∈ C ∧
          C.card = Fintype.card V - r + 1 ∧
          Nonempty (G.induce (C : Set V) ≃g turanGraph (Fintype.card V - r + 1) 2) ∧
          G.IsClique {v : V | v = x ∨ v ∉ C} ∧
          ∀ u ∉ C, ∀ z ∈ C, (G.Adj u z ↔ z = x) := Iff.rfl

private lemma Iso.isSuspendedTuranClique_imp {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {r : ℕ}
    (hG : G.IsSuspendedTuranClique r) : H.IsSuspendedTuranClique r := by
  obtain ⟨hr, hrn, C, x, hxC, hCcard, ⟨φ⟩, hcliq, hcross⟩ := hG
  have hcard_eq : Fintype.card W = Fintype.card V := (Fintype.card_congr f.toEquiv).symm
  let C' : Finset W := C.map f.toEquiv.toEmbedding
  have hmem : ∀ w : W, w ∈ C' ↔ f.symm w ∈ C := fun w ↦ by
    simp only [C', Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨u, hu, hfu⟩ ↦ by simpa [← hfu] using hu, fun h ↦ ⟨f.symm w, h, by simp⟩⟩
  have hind : H.induce (C' : Set W) ≃g G.induce (C : Set V) :=
    { toFun := fun w ↦ ⟨f.symm w.1, (hmem w.1).mp w.2⟩
      invFun := fun u ↦ ⟨f u.1, (hmem (f u.1)).mpr (by simp)⟩
      left_inv := fun w ↦ Subtype.ext (f.apply_symm_apply w.1)
      right_inv := fun u ↦ Subtype.ext (f.symm_apply_apply u.1)
      map_rel_iff' := f.symm.map_rel_iff }
  refine ⟨hr, hcard_eq ▸ hrn, C', f x, (hmem (f x)).mpr (by simpa using hxC),
    by simpa [C', hcard_eq] using hCcard, ⟨hcard_eq ▸ hind.trans φ⟩, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hne
    simp only [Set.mem_ofPred_eq, hmem] at hw₁ hw₂
    exact f.symm.map_adj_iff.mp (hcliq
      (hw₁.imp (fun h ↦ by simpa [← h] using f.symm_apply_apply x) id)
      (hw₂.imp (fun h ↦ by simpa [← h] using f.symm_apply_apply x) id) (f.symm.injective.ne hne))
  · intro w hw z hz
    rw [hmem] at hw hz; rw [← f.symm.map_adj_iff, hcross (f.symm w) hw (f.symm z) hz]
    exact ⟨fun h ↦ by simp [← h], fun h ↦ by subst h; exact f.symm_apply_apply x⟩

/-- Graph isomorphism invariance of `IsSuspendedTuranClique`. -/
theorem Iso.isSuspendedTuranClique_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    G.IsSuspendedTuranClique r ↔ H.IsSuspendedTuranClique r :=
  ⟨e.isSuspendedTuranClique_imp, e.symm.isSuspendedTuranClique_imp⟩

/-- Canonical model `suspendedTuranPlus r n` ($T_+(r, n)$) on `Fin n`, suspending a clique `K_r`
at core vertex `0` (in the part of size `⌈(n - r + 1) / 2⌉` of `turanGraph (n - r + 1) 2`). -/
def suspendedTuranPlus (r n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    (i.val < n - r + 1 ∧ j.val < n - r + 1 ∧ i.val % 2 ≠ j.val % 2) ∨
    (i ≠ j ∧ (i.val = 0 ∨ n - r + 1 ≤ i.val) ∧ (j.val = 0 ∨ n - r + 1 ≤ j.val))
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁, h₃.symm⟩)
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁.symm, h₃, h₂⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h₃⟩ ↦ h₃ rfl) fun ⟨h₁, _, _⟩ ↦ h₁ rfl⟩

/-- Canonical model `suspendedTuranMinus r n` ($T_-(r, n)$) on `Fin n`, suspending a clique `K_r`
at core vertex `1` (in the part of size `⌊(n - r + 1) / 2⌋` of `turanGraph (n - r + 1) 2` when
`r + 1 ≤ n`, falling back to `0` when `n ≤ r`). -/
def suspendedTuranMinus (r n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    let s := if r + 1 ≤ n then 1 else 0
    (i.val < n - r + 1 ∧ j.val < n - r + 1 ∧ i.val % 2 ≠ j.val % 2) ∨
    (i ≠ j ∧ (i.val = s ∨ n - r + 1 ≤ i.val) ∧ (j.val = s ∨ n - r + 1 ≤ j.val))
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁, h₃.symm⟩)
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁.symm, h₃, h₂⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h₃⟩ ↦ h₃ rfl) fun ⟨h₁, _, _⟩ ↦ h₁ rfl⟩

lemma suspendedTuranPlus_adj_iff (r n : ℕ) (i j : Fin n) :
    (suspendedTuranPlus r n).Adj i j ↔
      (i.val < n - r + 1 ∧ j.val < n - r + 1 ∧ i.val % 2 ≠ j.val % 2) ∨
      (i ≠ j ∧ (i.val = 0 ∨ n - r + 1 ≤ i.val) ∧ (j.val = 0 ∨ n - r + 1 ≤ j.val)) := Iff.rfl

lemma suspendedTuranMinus_adj_iff (r n : ℕ) (i j : Fin n) :
    (suspendedTuranMinus r n).Adj i j ↔
      let s := if r + 1 ≤ n then 1 else 0
      (i.val < n - r + 1 ∧ j.val < n - r + 1 ∧ i.val % 2 ≠ j.val % 2) ∨
      (i ≠ j ∧ (i.val = s ∨ n - r + 1 ≤ i.val) ∧ (j.val = s ∨ n - r + 1 ≤ j.val)) := Iff.rfl

/-- Decidable adjacency instance for `suspendedTuranPlus r n`. -/
instance instDecidableRelSuspendedTuranPlusAdj (r n : ℕ) :
    DecidableRel (suspendedTuranPlus r n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.val < n - r + 1 ∧ j.val < n - r + 1 ∧
    i.val % 2 ≠ j.val % 2) ∨
    (i ≠ j ∧ (i.val = 0 ∨ n - r + 1 ≤ i.val) ∧ (j.val = 0 ∨ n - r + 1 ≤ j.val))))

/-- Decidable adjacency instance for `suspendedTuranMinus r n`. -/
instance instDecidableRelSuspendedTuranMinusAdj (r n : ℕ) :
    DecidableRel (suspendedTuranMinus r n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (let s := if r + 1 ≤ n then 1 else 0
    (i.val < n - r + 1 ∧ j.val < n - r + 1 ∧ i.val % 2 ≠ j.val % 2) ∨
    (i ≠ j ∧ (i.val = s ∨ n - r + 1 ≤ i.val) ∧ (j.val = s ∨ n - r + 1 ≤ j.val))))

private def suspendedTuranAt (r n s : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    (i.val < n - r + 1 ∧ j.val < n - r + 1 ∧ i.val % 2 ≠ j.val % 2) ∨
    (i ≠ j ∧ (i.val = s ∨ n - r + 1 ≤ i.val) ∧ (j.val = s ∨ n - r + 1 ≤ j.val))
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁, h₃.symm⟩)
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁.symm, h₃, h₂⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h₃⟩ ↦ h₃ rfl) fun ⟨h₁, _, _⟩ ↦ h₁ rfl⟩

private lemma suspendedTuranPlus_eq_at (r n : ℕ) :
    suspendedTuranPlus r n = suspendedTuranAt r n 0 := rfl

private lemma suspendedTuranMinus_eq_at (r n : ℕ) :
    suspendedTuranMinus r n = suspendedTuranAt r n (if r + 1 ≤ n then 1 else 0) := rfl

private lemma isSuspendedTuranClique_suspendedTuranAt {r n s : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hs : s < n - r + 1) : (suspendedTuranAt r n s).IsSuspendedTuranClique r := by
  rw [isSuspendedTuranClique_def, Fintype.card_fin]
  have hm_le : n - r + 1 ≤ n := by omega
  let C₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n - r + 1)
  let x₀ : Fin n := ⟨s, hs.trans_le hm_le⟩
  have hmem : ∀ i : Fin n, i ∈ C₀ ↔ i.val < n - r + 1 := by simp [C₀]
  let hbij : C₀ ≃ Fin (n - r + 1) :=
    { toFun := fun i ↦ ⟨i.1.val, (hmem i.1).mp i.2⟩
      invFun := fun k ↦ ⟨⟨k.val, k.isLt.trans_le hm_le⟩, (hmem _).mpr k.isLt⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun k ↦ by ext; rfl }
  have hind : (suspendedTuranAt r n s).induce (C₀ : Set (Fin n)) ≃g turanGraph (n - r + 1) 2 :=
    { toEquiv := hbij
      map_rel_iff' := fun {i j} ↦ by
        have hi : i.1.val < n - r + 1 := (hmem i.1).mp i.2
        have hj : j.1.val < n - r + 1 := (hmem j.1).mp j.2
        change i.1.val % 2 ≠ j.1.val % 2 ↔ (suspendedTuranAt r n s).Adj i.1 j.1
        simp only [suspendedTuranAt]
        refine ⟨fun hmod ↦ Or.inl ⟨hi, hj, hmod⟩, fun h ↦ ?_⟩
        rcases h with ⟨-, -, hmod⟩ | ⟨hne, hi', hj'⟩
        · exact hmod
        · exact absurd (Fin.ext ((hi'.resolve_right (by omega)).trans
            (hj'.resolve_right (by omega)).symm)) hne }
  refine ⟨hr, hrn, C₀, x₀, (hmem x₀).mpr hs, by simpa using Fintype.card_congr hbij,
    ⟨hind⟩, ?_, ?_⟩
  · intro i hi j hj hne
    simp only [Set.mem_ofPred_eq, hmem, not_lt, Fin.ext_iff] at hi hj
    exact Or.inr ⟨hne, hi, hj⟩
  · intro u hu z hz
    rw [hmem, not_lt] at hu; rw [hmem] at hz
    simp only [suspendedTuranAt]
    refine ⟨fun h ↦ h.elim (fun ⟨hu', _, _⟩ ↦ by omega)
      fun ⟨_, _, hzs⟩ ↦ Fin.ext (hzs.resolve_right (by omega)), fun h ↦ ?_⟩
    subst h; exact Or.inr ⟨by intro h; subst h; omega, Or.inr hu, Or.inl rfl⟩

/-- `suspendedTuranPlus r n` belongs to $\mathcal{T}^*(r, n)$ whenever `1 ≤ r ≤ n`. -/
theorem isSuspendedTuranClique_suspendedTuranPlus {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (suspendedTuranPlus r n).IsSuspendedTuranClique r := by
  rw [suspendedTuranPlus_eq_at]
  exact isSuspendedTuranClique_suspendedTuranAt (s := 0) hr hrn (by omega)

/-- `suspendedTuranMinus r n` belongs to $\mathcal{T}^*(r, n)$ whenever `1 ≤ r` and
`r + 1 ≤ n`. -/
theorem isSuspendedTuranClique_suspendedTuranMinus {r n : ℕ} (hr : 1 ≤ r) (hrn : r + 1 ≤ n) :
    (suspendedTuranMinus r n).IsSuspendedTuranClique r := by
  rw [suspendedTuranMinus_eq_at, ite_eq_left_iff.mpr (fun h ↦ absurd hrn h)]
  exact isSuspendedTuranClique_suspendedTuranAt (s := 1) hr (by omega) (by omega)

private lemma card_fin_ge {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ m ≤ j.val).card = n - m := by
  let eqv : {j : Fin n // m ≤ j.val} ≃ Fin (n - m) :=
    { toFun := fun j ↦ ⟨j.1.val - m, by have := j.1.isLt; have := j.2; omega⟩
      invFun := fun t ↦ ⟨⟨m + t.val, by have := t.isLt; omega⟩, by dsimp only; omega⟩
      left_inv := fun j ↦ by ext; dsimp only; have := j.2; omega
      right_inv := fun t ↦ by ext; dsimp only; omega }
  simpa [Fintype.card_subtype] using Fintype.card_congr eqv

private lemma card_fin_lt_odd_mod_one {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < 2 * k + 1 ∧ j.val % 2 = 1).card = k := by
  let eqv : {j : Fin n // j.val < 2 * k + 1 ∧ j.val % 2 = 1} ≃ Fin k :=
    { toFun := fun j ↦ ⟨j.1.val / 2, by have := j.2.1; have := j.2.2; omega⟩
      invFun := fun t ↦ ⟨⟨2 * t.val + 1, by have := t.isLt; omega⟩,
        by dsimp only; have := t.isLt; omega⟩
      left_inv := fun j ↦ by ext; dsimp only; have := j.2.2; omega
      right_inv := fun t ↦ by ext; dsimp only; omega }
  simpa [Fintype.card_subtype] using Fintype.card_congr eqv

private lemma card_fin_lt_odd_mod_zero {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < 2 * k + 1 ∧ j.val % 2 = 0).card = k + 1 := by
  let eqv : {j : Fin n // j.val < 2 * k + 1 ∧ j.val % 2 = 0} ≃ Fin (k + 1) :=
    { toFun := fun j ↦ ⟨j.1.val / 2, by have := j.2.1; omega⟩
      invFun := fun t ↦ ⟨⟨2 * t.val, by have := t.isLt; omega⟩,
        by dsimp only; have := t.isLt; omega⟩
      left_inv := fun j ↦ by ext; dsimp only; have := j.2.2; omega
      right_inv := fun t ↦ by ext; dsimp only; omega }
  simpa [Fintype.card_subtype] using Fintype.card_congr eqv

private lemma exists_iso_suspendedTuranAt {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (hG : G.IsSuspendedTuranClique r) :
    Nonempty (G ≃g suspendedTuranPlus r (Fintype.card V)) ∨
      (r + 1 ≤ Fintype.card V ∧ Nonempty (G ≃g suspendedTuranMinus r (Fintype.card V))) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨hr, hrn, C, x, hxC, hCcard, ⟨φ⟩, hcliq, hcross⟩ := hG
  set m : ℕ := n - r + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ n := by omega
  let y : Fin m := φ ⟨x, hxC⟩
  have buildIso : ∀ (s : ℕ) (hs : s < m) (hmod : y.val % 2 = s % 2),
      Nonempty (G ≃g suspendedTuranAt r n s) := by
    intro s hs hmod
    let sFin : Fin m := ⟨s, hs⟩
    let τ : Fin m ≃ Fin m := Equiv.swap y sFin
    have hτ_mod : ∀ z : Fin m, (τ z).val % 2 = z.val % 2 := by
      intro z
      dsimp only [τ]
      by_cases hzy : z = y
      · subst hzy; simp [sFin, hmod]
      · by_cases hzs : z = sFin
        · subst hzs; simp [sFin, hmod]
        · rw [Equiv.swap_apply_of_ne_of_ne hzy hzs]
    let φ' : G.induce (C : Set V) ≃g turanGraph m 2 :=
      { toEquiv := φ.toEquiv.trans τ
        map_rel_iff' := fun {a b} ↦ by
          change (τ (φ a)).val % 2 ≠ (τ (φ b)).val % 2 ↔ (G.induce (C : Set V)).Adj a b
          rw [hτ_mod, hτ_mod]
          exact φ.map_rel_iff }
    have hφ'x : (φ' ⟨x, hxC⟩).val = s := by
      change (τ y).val = s
      simp [τ, sFin]
    have hcard_out : Fintype.card {u : V // u ∉ C} = Fintype.card {k : Fin n // ¬ k.val < m} := by
      have h₁ : Fintype.card {u : V // u ∉ C} = n - m := by
        rw [Fintype.card_subtype_compl (fun u ↦ u ∈ C)]
        have hc : Fintype.card {u : V // u ∈ C} = m := by simpa using hCcard
        rw [hc]
      have h₂ : Fintype.card {k : Fin n // ¬ k.val < m} = n - m := by
        simp_rw [not_lt, Fintype.card_subtype]
        exact card_fin_ge hm_le
      exact h₁.trans h₂.symm
    let ψ : {u : V // u ∉ C} ≃ {k : Fin n // ¬ k.val < m} := Fintype.equivOfCardEq hcard_out
    let eqCore : Fin m ≃ {k : Fin n // k.val < m} :=
      { toFun := fun k ↦ ⟨⟨k.val, k.isLt.trans_le hm_le⟩, k.isLt⟩
        invFun := fun k ↦ ⟨k.1.val, k.2⟩
        left_inv := fun k ↦ by ext; rfl
        right_inv := fun k ↦ by ext; rfl }
    let heqv : V ≃ Fin n :=
      (Equiv.sumCompl (· ∈ C)).symm.trans
        ((Equiv.sumCongr (φ'.toEquiv.trans eqCore) ψ).trans
          (Equiv.sumCompl (fun k : Fin n ↦ k.val < m)))
    have heqv_mem : ∀ (v : V) (hv : v ∈ C), (heqv v).val = (φ' ⟨v, hv⟩).val := by
      intro v hv
      simp [heqv, Equiv.sumCompl_symm_apply_of_pos hv, eqCore]
    have heqv_notMem : ∀ (v : V) (hv : v ∉ C), heqv v = (ψ ⟨v, hv⟩).1 := by
      intro v hv
      simp [heqv, Equiv.sumCompl_symm_apply_of_neg hv]
    refine ⟨{ toEquiv := heqv, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    change (suspendedTuranAt r n s).Adj (heqv a) (heqv b) ↔ G.Adj a b
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · have ha_lt : (heqv a).val < m := by rw [heqv_mem a ha]; exact (φ' ⟨a, ha⟩).isLt
      have hb_lt : (heqv b).val < m := by rw [heqv_mem b hb]; exact (φ' ⟨b, hb⟩).isLt
      have hadj_core : (φ' ⟨a, ha⟩).val % 2 ≠ (φ' ⟨b, hb⟩).val % 2 ↔ G.Adj a b := φ'.map_rel_iff
      simp only [suspendedTuranAt, show n - r + 1 = m from rfl]
      refine ⟨fun h ↦ ?_, fun hadj ↦ Or.inl ⟨ha_lt, hb_lt, ?_⟩⟩
      · rcases h with ⟨-, -, hmod'⟩ | ⟨hne, has, hbs⟩
        · rw [heqv_mem a ha, heqv_mem b hb] at hmod'
          exact hadj_core.mp hmod'
        · have has' : (heqv a).val = s := has.resolve_right (by omega)
          have hbs' : (heqv b).val = s := hbs.resolve_right (by omega)
          exact absurd (Fin.ext (has'.trans hbs'.symm)) hne
      · rw [heqv_mem a ha, heqv_mem b hb]
        exact hadj_core.mpr hadj
    · have ha_lt : (heqv a).val < m := by rw [heqv_mem a ha]; exact (φ' ⟨a, ha⟩).isLt
      have hb_ge : m ≤ (heqv b).val := by
        rw [heqv_notMem b hb]; exact Nat.le_of_not_lt (ψ ⟨b, hb⟩).2
      rw [adj_comm (G := G), hcross b hb a ha]
      have hax : (heqv a).val = s ↔ a = x := by
        rw [heqv_mem a ha, ← hφ'x, Fin.val_inj, φ'.injective.eq_iff, Subtype.mk.injEq]
      simp only [suspendedTuranAt, show n - r + 1 = m from rfl]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨-, hb', -⟩ | ⟨-, has, -⟩
        · omega
        · exact hax.mp (has.resolve_right (by omega))
      · subst h
        exact Or.inr ⟨fun h ↦ by rw [h] at ha_lt; omega, Or.inl (hax.mpr rfl), Or.inr hb_ge⟩
    · have ha_ge : m ≤ (heqv a).val := by
        rw [heqv_notMem a ha]; exact Nat.le_of_not_lt (ψ ⟨a, ha⟩).2
      have hb_lt : (heqv b).val < m := by rw [heqv_mem b hb]; exact (φ' ⟨b, hb⟩).isLt
      rw [hcross a ha b hb]
      have hbx : (heqv b).val = s ↔ b = x := by
        rw [heqv_mem b hb, ← hφ'x, Fin.val_inj, φ'.injective.eq_iff, Subtype.mk.injEq]
      simp only [suspendedTuranAt, show n - r + 1 = m from rfl]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨ha', -, -⟩ | ⟨-, -, hbs⟩
        · omega
        · exact hbx.mp (hbs.resolve_right (by omega))
      · subst h
        exact Or.inr ⟨fun h ↦ by rw [← h] at hb_lt; omega, Or.inr ha_ge, Or.inl (hbx.mpr rfl)⟩
    · have ha_ge : m ≤ (heqv a).val := by
        rw [heqv_notMem a ha]; exact Nat.le_of_not_lt (ψ ⟨a, ha⟩).2
      have hb_ge : m ≤ (heqv b).val := by
        rw [heqv_notMem b hb]; exact Nat.le_of_not_lt (ψ ⟨b, hb⟩).2
      simp only [suspendedTuranAt, show n - r + 1 = m from rfl]
      refine ⟨fun h ↦ ?_, fun hadj ↦ Or.inr ⟨heqv.injective.ne (G.ne_of_adj hadj),
        Or.inr ha_ge, Or.inr hb_ge⟩⟩
      rcases h with ⟨ha', -, -⟩ | ⟨hne, -, -⟩
      · omega
      · exact hcliq (Or.inr ha) (Or.inr hb) fun hab ↦ hne (congrArg heqv hab)
  rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
  · left
    rw [suspendedTuranPlus_eq_at]
    exact buildIso 0 hm_pos hy0
  · have hm2 : 2 ≤ m := by have := y.isLt; omega
    have hrn1 : r + 1 ≤ n := by omega
    right
    refine ⟨hrn1, ?_⟩
    rw [suspendedTuranMinus_eq_at, ite_eq_left_iff.mpr (fun h ↦ absurd hrn1 h)]
    exact buildIso 1 hm2 hy1

/-- Isomorphism classification of $\mathcal{T}^*(r, n)$ when `r + 1 ≤ |V|`: every member is
isomorphic to `suspendedTuranPlus r |V|` or `suspendedTuranMinus r |V|`. -/
theorem isSuspendedTuranClique_iff_nonempty_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (hr : 1 ≤ r) (hrn : r + 1 ≤ Fintype.card V) :
    G.IsSuspendedTuranClique r ↔
      Nonempty (G ≃g suspendedTuranPlus r (Fintype.card V)) ∨
        Nonempty (G ≃g suspendedTuranMinus r (Fintype.card V)) := by
  refine ⟨fun hG ↦ ?_, ?_⟩
  · rcases exists_iso_suspendedTuranAt hG with h₁ | ⟨-, h₂⟩
    · exact Or.inl h₁
    · exact Or.inr h₂
  · intro h
    rcases h with h | h
    · obtain ⟨e⟩ := h
      exact (e.isSuspendedTuranClique_iff r).mpr
        (isSuspendedTuranClique_suspendedTuranPlus hr (by omega))
    · obtain ⟨e⟩ := h
      exact (e.isSuspendedTuranClique_iff r).mpr
        (isSuspendedTuranClique_suspendedTuranMinus hr hrn)

/-- Explicit graph isomorphism `suspendedTuranPlus r n ≃g suspendedTuranMinus r n` when
`n - r + 1` is even (`1 ≤ r ≤ n`). -/
def suspendedTuranPlusIsoMinus {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (heven : Even (n - r + 1)) :
    suspendedTuranPlus r n ≃g suspendedTuranMinus r n := by
  have hm2 : 2 ≤ n - r + 1 := by obtain ⟨k, hk⟩ := heven; omega
  have hrn1 : r + 1 ≤ n := by omega
  set m : ℕ := n - r + 1
  have hm_even : ∀ i : ℕ, i < m → i % 2 = 0 → i + 1 < m := by
    intro i hi hmod; obtain ⟨k, hk⟩ := heven; omega
  let f : Fin n → Fin n := fun i ↦
    if hi : i.val < m then
      if hmod : i.val % 2 = 0 then ⟨i.val + 1, by have := hm_even i.val hi hmod; omega⟩
      else ⟨i.val - 1, by omega⟩
    else i
  have hf_inv : ∀ i : Fin n, f (f i) = i := by
    intro i
    ext
    dsimp only [f]
    by_cases hi : i.val < m
    · by_cases hmod : i.val % 2 = 0
      · have hi1 : i.val + 1 < m := hm_even i.val hi hmod
        have hmod1 : ¬ (i.val + 1) % 2 = 0 := by omega
        simp only [hi, ↓reduceDIte, hmod, Fin.val_mk, hi1, hmod1]; omega
      · have hi1 : i.val - 1 < m := by omega
        have hmod1 : (i.val - 1) % 2 = 0 := by omega
        simp only [hi, ↓reduceDIte, hmod, Fin.val_mk, hi1, hmod1]; omega
    · simp [hi]
  have hf_lt : ∀ i : Fin n, (f i).val < m ↔ i.val < m := by
    intro i; dsimp only [f]
    split_ifs with hi hmod
    · dsimp only; have := hm_even i.val hi hmod; omega
    · dsimp only; omega
    · rfl
  have hf_mod : ∀ i : Fin n, i.val < m → (f i).val % 2 = 1 - i.val % 2 := by
    intro i hi; dsimp only [f]; simp only [hi, ↓reduceDIte]
    split_ifs <;> dsimp only <;> omega
  have hf_zero : ∀ i : Fin n, (f i).val = 1 ↔ i.val = 0 := by
    intro i; dsimp only [f]
    split_ifs with hi hmod
    · dsimp only; omega
    · dsimp only; omega
    · omega
  let eqv : Fin n ≃ Fin n :=
    { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv }
  have hf_inj : Function.Injective f := eqv.injective
  refine { toEquiv := eqv, map_rel_iff' := fun {i j} ↦ ?_ }
  rw [suspendedTuranMinus_adj_iff, suspendedTuranPlus_adj_iff,
    ite_eq_left_iff.mpr (fun h ↦ absurd hrn1 h)]
  change ((f i).val < m ∧ (f j).val < m ∧ (f i).val % 2 ≠ (f j).val % 2) ∨
      (f i ≠ f j ∧ ((f i).val = 1 ∨ m ≤ (f i).val) ∧ ((f j).val = 1 ∨ m ≤ (f j).val)) ↔
    (i.val < m ∧ j.val < m ∧ i.val % 2 ≠ j.val % 2) ∨
      (i ≠ j ∧ (i.val = 0 ∨ m ≤ i.val) ∧ (j.val = 0 ∨ m ≤ j.val))
  simp only [not_lt.symm, hf_inj.ne_iff, hf_lt, hf_zero]
  refine or_congr ⟨fun ⟨hi, hj, hne⟩ ↦ ⟨hi, hj, ?_⟩, fun ⟨hi, hj, hne⟩ ↦ ⟨hi, hj, ?_⟩⟩ Iff.rfl
  · rw [hf_mod i hi, hf_mod j hj] at hne; omega
  · rw [hf_mod i hi, hf_mod j hj]; omega

/-- For `2 ≤ r` and `r + 1 ≤ n`, `suspendedTuranPlus r n` and `suspendedTuranMinus r n` are
isomorphic if and only if `n - r + 1` is even. -/
theorem nonempty_iso_suspendedTuranPlus_suspendedTuranMinus_iff {r n : ℕ} (hr : 2 ≤ r)
    (hrn : r + 1 ≤ n) :
    Nonempty (suspendedTuranPlus r n ≃g suspendedTuranMinus r n) ↔ Even (n - r + 1) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun heven ↦ ⟨suspendedTuranPlusIsoMinus (by omega) (by omega) heven⟩⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have hk_le : 2 * k + 1 ≤ n := by omega
  have hsub_n : n - (2 * k + 1) = r - 1 := by omega
  have deg_plus : ∀ i : Fin n, (suspendedTuranPlus r n).degree i =
      if i.val = 0 then k + r - 1
      else if i.val < 2 * k + 1 then (if i.val % 2 = 0 then k else k + 1)
      else r - 1 := by
    intro i
    rw [degree, neighborFinset_eq_filter]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      have hsub : (Finset.univ.filter fun j : Fin n ↦ (suspendedTuranPlus r n).Adj i j) =
          (Finset.univ.filter fun j : Fin n ↦ j.val < 2 * k + 1 ∧ j.val % 2 = 1) ∪
            (Finset.univ.filter fun j : Fin n ↦ 2 * k + 1 ≤ j.val) := by
        ext j
        have hij_iff : i ≠ j ↔ i.val ≠ j.val := not_congr Fin.ext_iff
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, suspendedTuranPlus_adj_iff,
          Finset.mem_union, hk, hij_iff, hi0]
        refine ⟨fun h ↦ by rcases h with h | h <;> omega, fun h ↦ ?_⟩
        rcases h with h | h
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, Or.inl trivial, Or.inr h⟩
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin n ↦ j.val < 2 * k + 1 ∧ j.val % 2 = 1)
          (Finset.univ.filter fun j : Fin n ↦ 2 * k + 1 ≤ j.val) := by
        rw [Finset.disjoint_left]; intro j hj₁ hj₂; simp only [Finset.mem_filter] at hj₁ hj₂; omega
      rw [hsub, Finset.card_union_of_disjoint hdisj, card_fin_lt_odd_mod_one hk_le,
        card_fin_ge hk_le, hsub_n]
      omega
    · by_cases him : i.val < 2 * k + 1
      · simp only [hi0, ↓reduceIte, him]
        by_cases hip : i.val % 2 = 0
        · simp only [hip, ↓reduceIte]
          have hsub : (Finset.univ.filter fun j : Fin n ↦ (suspendedTuranPlus r n).Adj i j) =
              Finset.univ.filter fun j : Fin n ↦ j.val < 2 * k + 1 ∧ j.val % 2 = 1 := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, suspendedTuranPlus_adj_iff,
              hk, Fin.ne_iff_vne]
            omega
          rw [hsub, card_fin_lt_odd_mod_one hk_le]
        · simp only [hip, ↓reduceIte]
          have hsub : (Finset.univ.filter fun j : Fin n ↦ (suspendedTuranPlus r n).Adj i j) =
              Finset.univ.filter fun j : Fin n ↦ j.val < 2 * k + 1 ∧ j.val % 2 = 0 := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, suspendedTuranPlus_adj_iff,
              hk, Fin.ne_iff_vne]
            omega
          rw [hsub, card_fin_lt_odd_mod_zero hk_le]
      · simp only [hi0, ↓reduceIte, him]
        have hsub : (Finset.univ.filter fun j : Fin n ↦ (suspendedTuranPlus r n).Adj i j) =
            insert ⟨0, by omega⟩
              ((Finset.univ.filter fun j : Fin n ↦ 2 * k + 1 ≤ j.val).erase i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, suspendedTuranPlus_adj_iff, hk,
            Finset.mem_insert, Finset.mem_erase, Fin.ne_iff_vne, Fin.ext_iff]
          omega
        have hnot_mem : (⟨0, by omega⟩ : Fin n) ∉
            (Finset.univ.filter fun j : Fin n ↦ 2 * k + 1 ≤ j.val).erase i := by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have him_ge : i ∈ Finset.univ.filter (fun j : Fin n ↦ 2 * k + 1 ≤ j.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hsub, Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_of_mem him_ge,
          card_fin_ge hk_le, hsub_n]
        omega
  have hdeg_one_minus : (suspendedTuranMinus r n).degree ⟨1, by omega⟩ = k + r := by
    rw [degree, neighborFinset_eq_filter]
    have hsub : (Finset.univ.filter fun j : Fin n ↦
        (suspendedTuranMinus r n).Adj ⟨1, by omega⟩ j) =
        (Finset.univ.filter fun j : Fin n ↦ j.val < 2 * k + 1 ∧ j.val % 2 = 0) ∪
          (Finset.univ.filter fun j : Fin n ↦ 2 * k + 1 ≤ j.val) := by
      ext j
      have h1j_iff : (⟨1, by omega⟩ : Fin n) ≠ j ↔ 1 ≠ j.val := not_congr Fin.ext_iff
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, suspendedTuranMinus_adj_iff,
        hrn, ↓reduceIte, Finset.mem_union, hk, h1j_iff]
      refine ⟨fun h ↦ by rcases h with h | h <;> omega, fun h ↦ ?_⟩
      rcases h with h | h
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, Or.inl trivial, Or.inr h⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin n ↦ j.val < 2 * k + 1 ∧ j.val % 2 = 0)
        (Finset.univ.filter fun j : Fin n ↦ 2 * k + 1 ≤ j.val) := by
      rw [Finset.disjoint_left]; intro j hj₁ hj₂; simp only [Finset.mem_filter] at hj₁ hj₂; omega
    rw [hsub, Finset.card_union_of_disjoint hdisj, card_fin_lt_odd_mod_zero hk_le,
      card_fin_ge hk_le, hsub_n]
    omega
  let v₀ : Fin n := e.symm ⟨1, by omega⟩
  have hv₀_deg : (suspendedTuranPlus r n).degree v₀ = k + r := by
    have hpres := (e.degree_eq v₀).symm
    rwa [e.apply_symm_apply, hdeg_one_minus] at hpres
  rw [deg_plus v₀] at hv₀_deg
  split_ifs at hv₀_deg <;> omega

/-- Exact edge-count formula `e(G) = ⌊(|V| - r + 1)^2 / 4⌋ + r.choose 2` for every
`G ∈ 𝒯^*(r, |V|)`. -/
theorem IsSuspendedTuranClique.card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsSuspendedTuranClique r) :
    G.edgeFinset.card = (Fintype.card V - r + 1) ^ 2 / 4 + r.choose 2 := by
  classical
  obtain ⟨hr, hrn, C, x, hxC, hCcard, ⟨φ⟩, hcliq, hcross⟩ := hG
  let K : Finset V := insert x (Finset.univ \ C)
  have hK_mem : ∀ v : V, v ∈ K ↔ v = x ∨ v ∉ C := by simp [K]
  have hK_card : K.card = r := by
    rw [Finset.card_insert_of_notMem (by simp [hxC]),
      Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hCcard]
    omega
  let indEmb (S : Finset V) : (G.induce (S : Set V)).edgeFinset ↪ G.edgeFinset :=
    { toFun := fun e ↦ ⟨Sym2.map Subtype.val e.1, mem_edgeFinset.mpr
        ((Embedding.induce (S : Set V)).toHom.map_mem_edgeSet (mem_edgeFinset.mp e.2))⟩
      inj' := fun _ _ h ↦ Subtype.ext <|
        (Sym2.map.injective Subtype.val_injective) (Subtype.ext_iff.mp h) }
  let embC := indEmb C
  let embK := indEmb K
  have hdisj : Disjoint (Finset.univ.map embC) (Finset.univ.map embK) := by
    rw [Finset.disjoint_left]
    rintro e heC heK
    rw [Finset.mem_map] at heC heK
    obtain ⟨⟨e₁, he₁⟩, -, rfl⟩ := heC; obtain ⟨⟨e₂, he₂⟩, -, heq⟩ := heK
    induction e₁ using Sym2.ind with | _ a₁ a₂ =>
    induction e₂ using Sym2.ind with | _ b₁ b₂ =>
    rw [mem_edgeFinset, mem_edgeSet] at he₁ he₂
    have heq' : s(b₁.1, b₂.1) = s(a₁.1, a₂.1) := Subtype.ext_iff.mp heq
    rw [Sym2.eq_iff] at heq'
    have hbx : ∀ b : {v : V // v ∈ K}, (b.1 = a₁.1 ∨ b.1 = a₂.1) → b.1 = x := fun b hb ↦
      ((hK_mem b.1).mp b.2).elim id fun h ↦
        False.elim (hb.elim (fun h₁ ↦ h (h₁ ▸ a₁.2)) fun h₂ ↦ h (h₂ ▸ a₂.2))
    have hb₁x : b₁.1 = x := hbx b₁ (heq'.imp And.left And.left)
    have hb₂x : b₂.1 = x := hbx b₂ (heq'.symm.imp And.right And.right)
    exact (G.induce (K : Set V)).ne_of_adj he₂ (Subtype.ext (hb₁x.trans hb₂x.symm))
  have hunion : Finset.univ.map embC ∪ Finset.univ.map embK = Finset.univ := by
    ext ⟨e, he⟩
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · exact Or.inl ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr he⟩, Subtype.ext rfl⟩
    · have hux : u = x := (hcross v hv u hu).mp he.symm
      exact Or.inr ⟨⟨s(⟨u, (hK_mem u).mpr (Or.inl hux)⟩, ⟨v, (hK_mem v).mpr (Or.inr hv)⟩),
        mem_edgeFinset.mpr he⟩, Subtype.ext rfl⟩
    · have hvx : v = x := (hcross u hu v hv).mp he
      exact Or.inr ⟨⟨s(⟨u, (hK_mem u).mpr (Or.inr hu)⟩, ⟨v, (hK_mem v).mpr (Or.inl hvx)⟩),
        mem_edgeFinset.mpr he⟩, Subtype.ext rfl⟩
    · exact Or.inr ⟨⟨s(⟨u, (hK_mem u).mpr (Or.inr hu)⟩, ⟨v, (hK_mem v).mpr (Or.inr hv)⟩),
        mem_edgeFinset.mpr he⟩, Subtype.ext rfl⟩
  have hcard_C : (G.induce (C : Set V)).edgeFinset.card = (Fintype.card V - r + 1) ^ 2 / 4 := by
    rw [φ.card_edgeFinset_eq]
    exact turanNumber_two
  let isoK : G.induce (K : Set V) ≃g (⊤ : SimpleGraph (K : Set V)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦
        ⟨fun hne ↦ hcliq ((hK_mem a.1).mp a.2) ((hK_mem b.1).mp b.2) (Subtype.coe_ne_coe.mpr hne),
          fun hadj ↦ Subtype.coe_ne_coe.mp (G.ne_of_adj hadj)⟩ }
  have hcard_K : (G.induce (K : Set V)).edgeFinset.card = r.choose 2 := by
    rw [isoK.card_edgeFinset_eq, card_edgeFinset_top_eq_card_choose_two]
    simp [hK_card]
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at htot
  simpa [hcard_C, hcard_K] using htot.symm

private lemma isBipartite_turanGraph_two (m : ℕ) : (turanGraph m 2).IsBipartite :=
  ⟨Coloring.mk (fun i : Fin m ↦ ⟨i.val % 2, Nat.mod_lt _ two_pos⟩) fun hadj heq ↦
    hadj (Fin.ext_iff.mp heq)⟩

/-- Every `G ∈ 𝒯^*(r, n)` belongs to `𝒢_{n, r + 1}`. -/
theorem IsSuspendedTuranClique.isBipartiteCoreSuspension_succ {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hG : G.IsSuspendedTuranClique r) :
    G.IsBipartiteCoreSuspension (r + 1) := by
  obtain ⟨hr, hrn, C, x, hxC, hCcard, ⟨φ⟩, -, hcross⟩ := hG
  rw [isBipartiteCoreSuspension_iff_exists_map]
  have hbip : (G.induce (C : Set V)).IsBipartite :=
    ⟨(isBipartite_turanGraph_two _).some.comp φ.toHom⟩
  refine ⟨by omega, C, fun _ ↦ x, fun _ ↦ ⟨x, hxC⟩, hbip, by omega, fun _ _ ↦ hxC, ?_, ?_⟩
  · exact fun u hu z hz hadj ↦ (hcross u hu z hz).mp hadj
  · exact fun _ _ _ _ _ ↦ rfl

/-- For `2 ≤ r`, every `G ∈ 𝒯^*(r, n)` has chromatic number `r`. -/
theorem IsSuspendedTuranClique.chromaticNumber_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (hr2 : 2 ≤ r) (hG : G.IsSuspendedTuranClique r) :
    G.chromaticNumber = (r : ℕ∞) := by
  classical
  have hub : G.chromaticNumber ≤ (r : ℕ∞) := by
    have hcol : G.Colorable r := by
      simpa using hG.isBipartiteCoreSuspension_succ.colorable (by omega)
    exact hcol.chromaticNumber_le
  obtain ⟨_, hrn, C, x, hxC, hCcard, -, hcliq, -⟩ := hG
  let K : Finset V := insert x (Finset.univ \ C)
  have hK_mem : ∀ v : V, v ∈ K ↔ v = x ∨ v ∉ C := by simp [K]
  have hK_card : Nat.card {v : V // v ∈ K} = r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_insert_of_notMem (by simp [hxC]),
      Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hCcard]
    omega
  have hpw : Pairwise (fun a b : {v : V // v ∈ K} ↦ G.Adj a.1 b.1) := by
    intro a b hne
    exact hcliq ((hK_mem a.1).mp a.2) ((hK_mem b.1).mp b.2) (Subtype.coe_ne_coe.mpr hne)
  have hlb : (r : ℕ∞) ≤ G.chromaticNumber :=
    le_chromaticNumber_of_pairwise_adj (le_of_eq hK_card.symm) Subtype.val hpw
  exact le_antisymm hub hlb

/-- For `3 ≤ r`, no member of `𝒯^*(r, n)` belongs to `𝒢_{n, r}`
(`𝒯^*(r, n) ⊆ 𝒢_{n, r + 1} \ 𝒢_{n, r}`). -/
theorem IsSuspendedTuranClique.not_isBipartiteCoreSuspension {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hr3 : 3 ≤ r) (hG : G.IsSuspendedTuranClique r) :
    ¬ G.IsBipartiteCoreSuspension r := by
  intro hmem
  have hlt := hmem.chromaticNumber_lt hr3
  rw [hG.chromaticNumber_eq (by omega)] at hlt
  exact lt_irrefl _ hlt

/-- For `1 ≤ ℓ` and `r ≤ 2 * ℓ`, every `G ∈ 𝒯^*(r, n)` is `C_{2ℓ + 1}`-free. -/
theorem IsSuspendedTuranClique.free_cycleGraph_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hrℓ : r ≤ 2 * ℓ) (hG : G.IsSuspendedTuranClique r) :
    (cycleGraph (2 * ℓ + 1)).Free G := by
  classical
  rintro ⟨f⟩
  obtain ⟨hr, hrn, C, x, hxC, hCcard, ⟨φ⟩, -, hcross⟩ := hG
  let A : Set V := (C : Set V)
  let B : Set V := {v : V | v = x ∨ v ∉ C}
  have hsub : Set.range f ⊆ A ∪ B := fun v _ ↦ by
    by_cases hv : v ∈ C
    · exact Or.inl hv
    · exact Or.inr (Or.inr hv)
  have hinter : ∀ z, z ∈ A → z ∈ B → z = x := by
    intro z hzA hzB
    rcases hzB with rfl | hzC
    · rfl
    · exact False.elim (hzC hzA)
  have hno_cross : ∀ a b, a ∉ B → b ∉ A → ¬ G.Adj a b := by
    intro a b haB hbA hadj
    have haC : a ∈ C := by by_contra haC; exact haB (Or.inr haC)
    have hax : a ≠ x := fun h ↦ haB (Or.inl h)
    exact hax ((hcross b hbA a haC).mp hadj.symm)
  rcases f.range_subset_of_cycleGraph_cut_singleton (by omega) hsub hinter hno_cross with hA | hB
  · let fA : Copy (cycleGraph (2 * ℓ + 1)) (G.induce A) :=
      { toHom :=
          { toFun := fun i ↦ ⟨f i, hA ⟨i, rfl⟩⟩
            map_rel' := fun hadj ↦ f.toHom.map_adj hadj }
        injective' := fun i j h ↦ f.injective (congrArg Subtype.val h) }
    have hbipA : (G.induce A).IsBipartite :=
      ⟨(isBipartite_turanGraph_two _).some.comp φ.toHom⟩
    exact isBipartite_free_cycleGraph_odd hbipA hℓ ⟨fA⟩
  · let K : Finset V := insert x (Finset.univ \ C)
    have hK_mem : ∀ v : V, v ∈ K ↔ v = x ∨ v ∉ C := by simp [K]
    have hK_card : K.card = r := by
      rw [Finset.card_insert_of_notMem (by simp [hxC]),
        Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hCcard]
      omega
    let emb : Fin (2 * ℓ + 1) ↪ {v : V // v ∈ K} :=
      { toFun := fun i ↦ ⟨f i, (hK_mem (f i)).mpr (hB ⟨i, rfl⟩)⟩
        inj' := fun i j h ↦ f.injective (congrArg Subtype.val h) }
    have hle := Fintype.card_le_of_embedding emb
    rw [Fintype.card_fin, Fintype.card_coe, hK_card] at hle
    omega

end SuspendedTuranClique

end SimpleGraph
