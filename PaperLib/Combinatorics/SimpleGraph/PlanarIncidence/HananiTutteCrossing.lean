module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.SimpleGraph.PlanarIncidence.HananiTutteParity
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Piecewise-Linear Strong Hanani–Tutte Theorem

Establishes the piecewise-linear Strong Hanani–Tutte obstruction for $K_5$ and $K_{3,3}$ via the
van Kampen mod-$2$ intersection invariant, and deduces Kuratowski planarity for piecewise-linear
drawings with pairwise disjoint non-incident edges under standard Lean axioms.

## Main definitions

- `PaperLib.PlanarIncidence.PLDrawing`: piecewise-linear drawing of a simple graph in
  $\mathbb{R}^2$.
- `PaperLib.PlanarIncidence.PLDrawing.DisjointNonIncident`: disjointness of non-incident edge
  traces.

## Main results

- `PaperLib.PlanarIncidence.not_plDisjointNonIncident_completeGraph_fin5`,
  `PaperLib.PlanarIncidence.not_plDisjointNonIncident_completeBipartiteGraph_fin3`: neither $K_5$
  nor $K_{3,3}$ admits a piecewise-linear drawing with disjoint non-incident edges.
- `PaperLib.PlanarIncidence.PLDrawing.DisjointNonIncident.isKuratowskiPlanar`: Kuratowski
  planarity of any graph admitting a piecewise-linear drawing with disjoint non-incident edges.

## References

- W. T. Tutte, *Toward a theory of crossing numbers*, J. Combinatorial Theory **8** (1970), 45–53.
-/

public section

namespace PaperLib.PlanarIncidence

/-! ### 1. Piecewise-Linear Drawings and Van Kampen Obstruction -/

section PLDrawings

/-- A piecewise-linear drawing of a simple graph `G` in `ℝ²`: vertex coordinates `pos` and,
for each oriented edge `u ~ v`, a polygonal chain `chain h` of length at least `2` starting at
`pos u`, ending at `pos v`, and reversing under edge reversal. -/
structure PLDrawing {V : Type*} (G : SimpleGraph V) where
  /-- Coordinates of each vertex in `ℝ²`. -/
  pos : V → Fin 2 → ℝ
  /-- Polygonal chain realizing each oriented edge. -/
  chain : ∀ ⦃u v : V⦄, G.Adj u v → List (Fin 2 → ℝ)
  /-- Every edge chain has at least two nodes (its two endpoints). -/
  chain_length : ∀ ⦃u v : V⦄ (h : G.Adj u v), 2 ≤ (chain h).length
  /-- Every edge chain starts at the source vertex. -/
  chain_head : ∀ ⦃u v : V⦄ (h : G.Adj u v), (chain h).head? = some (pos u)
  /-- Every edge chain ends at the target vertex. -/
  chain_last : ∀ ⦃u v : V⦄ (h : G.Adj u v), (chain h).getLast? = some (pos v)
  /-- Reversing the edge reverses the polygonal chain. -/
  chain_symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), chain h.symm = (chain h).reverse

/-- Non-incident (vertex-disjoint) edge traces are pairwise disjoint in `D`. -/
@[expose] def PLDrawing.DisjointNonIncident {V : Type*} {G : SimpleGraph V} (D : PLDrawing G) :
    Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
    (∀ w : V, ¬ (w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂))) →
      Disjoint (plTrace (D.chain h₁)) (plTrace (D.chain h₂))

/-- Restrict a piecewise-linear drawing of `G` to a spanning subgraph `H ≤ G`. -/
@[expose] def PLDrawing.mono {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (D : PLDrawing G) :
    PLDrawing H where
  pos := D.pos
  chain := fun _ _ h ↦ D.chain (hle h)
  chain_length := fun _ _ h ↦ D.chain_length (hle h)
  chain_head := fun _ _ h ↦ D.chain_head (hle h)
  chain_last := fun _ _ h ↦ D.chain_last (hle h)
  chain_symm := fun _ _ h ↦ D.chain_symm (hle h)

/-- Restrict a piecewise-linear drawing of `G` to an induced subgraph `G.induce s`. -/
@[expose] def PLDrawing.induce {V : Type*} {G : SimpleGraph V} (D : PLDrawing G) (s : Set V) :
    PLDrawing (G.induce s) where
  pos := fun v ↦ D.pos v.1
  chain := fun _ _ h ↦ D.chain h
  chain_length := fun _ _ h ↦ D.chain_length h
  chain_head := fun _ _ h ↦ D.chain_head h
  chain_last := fun _ _ h ↦ D.chain_last h
  chain_symm := fun _ _ h ↦ D.chain_symm h

private def PLDrawing.walkChain {V : Type*} {G : SimpleGraph V} (D : PLDrawing G) :
    ∀ {u v : V}, G.Walk u v → List (Fin 2 → ℝ)
  | u, _, .nil => [D.pos u]
  | _, _, .cons h p => D.chain h ++ (D.walkChain p).tail

private lemma PLDrawing.walkChain_head {V : Type*} {G : SimpleGraph V} (D : PLDrawing G)
    {u v : V} (p : G.Walk u v) : (D.walkChain p).head? = some (D.pos u) := by
  cases p with
  | nil => rfl
  | cons h _ =>
    have hne : D.chain h ≠ [] := fun h0 ↦ by have := D.chain_length h; simp [h0] at this
    rw [walkChain, List.head?_append_of_ne_nil _ hne, D.chain_head h]

private lemma PLDrawing.walkChain_last {V : Type*} {G : SimpleGraph V} (D : PLDrawing G)
    {u v : V} (p : G.Walk u v) : (D.walkChain p).getLast? = some (D.pos v) := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    rw [walkChain]
    cases hq' : D.walkChain q with
    | nil => have := D.walkChain_head q; simp [hq'] at this
    | cons y ys =>
      have hy : y = D.pos b := by
        have hh := D.walkChain_head q
        rw [hq', List.head?_cons, Option.some.injEq] at hh
        exact hh
      cases ys with
      | nil =>
        rw [hq', hy, List.getLast?_singleton, Option.some.injEq] at ih
        rw [List.tail_cons, List.append_nil, D.chain_last h, ih]
      | cons z zs =>
        rw [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z zs)]
        rw [hq'] at ih
        simpa using ih

private lemma PLDrawing.walkChain_length_ge_two {V : Type*} {G : SimpleGraph V} (D : PLDrawing G)
    {u v : V} (p : G.Walk u v) (hp : 1 ≤ p.length) : 2 ≤ (D.walkChain p).length := by
  cases p with
  | nil => simp at hp
  | cons h _ =>
    rw [walkChain, List.length_append]
    exact (D.chain_length h).trans (Nat.le_add_right _ _)

private lemma PLDrawing.walkChain_append {V : Type*} {G : SimpleGraph V} (D : PLDrawing G)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    D.walkChain (p.append q) = D.walkChain p ++ (D.walkChain q).tail := by
  induction p with
  | @nil a =>
    cases hq : D.walkChain q with
    | nil => have := D.walkChain_head q; simp [hq] at this
    | cons x xs =>
      have hh : x = D.pos a := by
        have h' := D.walkChain_head q
        rw [hq, List.head?_cons, Option.some.injEq] at h'
        exact h'
      rw [SimpleGraph.Walk.nil_append, walkChain, List.singleton_append, hq, hh, List.tail_cons]
  | @cons a b c h r ih =>
    simp only [SimpleGraph.Walk.cons_append, walkChain, ih]
    cases hr : D.walkChain r with
    | nil => have := D.walkChain_head r; simp [hr] at this
    | cons x xs => rw [List.tail_cons, List.append_assoc]; cases xs <;> simp

private lemma PLDrawing.walkChain_reverse {V : Type*} {G : SimpleGraph V} (D : PLDrawing G)
    {u v : V} (p : G.Walk u v) : D.walkChain p.reverse = (D.walkChain p).reverse := by
  induction p with
  | nil => simp [walkChain]
  | @cons a b c h q ih =>
    rw [SimpleGraph.Walk.reverse_cons, D.walkChain_append, ih]
    cases hq : D.walkChain q with
    | nil => have := D.walkChain_head q; simp [hq] at this
    | cons x xs =>
      have hx : x = D.pos b := by
        have h' := D.walkChain_head q
        rw [hq, List.head?_cons, Option.some.injEq] at h'
        exact h'
      cases hc : D.chain h.symm with
      | nil => have := D.chain_head h.symm; simp [hc] at this
      | cons y ys =>
        have hy : y = D.pos b := by
          have h' := D.chain_head h.symm
          rw [hc, List.head?_cons, Option.some.injEq] at h'
          exact h'
        have ht : (D.walkChain (SimpleGraph.Walk.cons h.symm .nil)).tail = ys := by
          simp [walkChain, hc]
        rw [ht, walkChain, hq, hx, List.tail_cons, List.reverse_append, List.reverse_cons,
          ← D.chain_symm h, hc, hy]
        simp [List.append_assoc]

private lemma PLDrawing.mem_plTrace_walkChain {V : Type*} {G : SimpleGraph V} (D : PLDrawing G)
    {u v : V} (p : G.Walk u v) {x : Fin 2 → ℝ} (hx : x ∈ plTrace (D.walkChain p)) :
    ∃ (a b : V) (hab : G.Adj a b),
      a ∈ p.support ∧ b ∈ p.support ∧ x ∈ plTrace (D.chain hab) := by
  induction p with
  | nil => simp [walkChain] at hx
  | @cons a b c h q ih =>
    rw [walkChain, plTrace_append_tail (D.chain_last h) (D.walkChain_head q)] at hx
    rcases hx with hx1 | hx2
    · exact ⟨a, b, h, SimpleGraph.Walk.start_mem_support _,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), hx1⟩
    · obtain ⟨u', v', huv, hu', hv', hxu⟩ := ih hx2
      exact ⟨u', v', huv, List.mem_cons_of_mem _ hu', List.mem_cons_of_mem _ hv', hxu⟩

/-- A piecewise-linear drawing with disjoint non-incident edges pulls back along a topological
minor embedding. -/
theorem PLDrawing.DisjointNonIncident.of_isTopologicalMinor {W V : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} (hmin : H.IsTopologicalMinor G)
    (D : PLDrawing G) (hD : D.DisjointNonIncident) :
    ∃ DH : PLDrawing H, DH.DisjointNonIncident := by
  obtain ⟨f, hf, P, hPsymm, -, -, hPdisj⟩ := hmin
  refine ⟨{
    pos := fun w ↦ D.pos (f w)
    chain := fun _ _ h ↦ D.walkChain (P h)
    chain_length := fun u v h ↦ D.walkChain_length_ge_two (P h)
      (Nat.pos_of_ne_zero fun h0 ↦ hf.ne h.ne (SimpleGraph.Walk.eq_of_length_eq_zero h0))
    chain_head := fun _ _ h ↦ D.walkChain_head (P h)
    chain_last := fun _ _ h ↦ D.walkChain_last (P h)
    chain_symm := fun _ _ h ↦ by rw [hPsymm h, D.walkChain_reverse]
  }, fun u₁ v₁ u₂ v₂ h₁ h₂ hdisj ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  obtain ⟨a₁, b₁, hab₁, ha₁, hb₁, hxa₁⟩ := D.mem_plTrace_walkChain (P h₁) hx₁
  obtain ⟨a₂, b₂, hab₂, ha₂, hb₂, hxa₂⟩ := D.mem_plTrace_walkChain (P h₂) hx₂
  have hne : s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦
    hdisj u₁ ⟨Sym2.mem_mk_left u₁ v₁, heq ▸ Sym2.mem_mk_left u₁ v₁⟩
  have hsupp : ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support → False :=
    fun z hz₁ hz₂ ↦ by
      obtain ⟨h1 | h1, h2 | h2⟩ := hPdisj h₁ h₂ hne z hz₁ hz₂
      · exact hdisj u₁ ⟨Sym2.mem_mk_left _ _, hf (h1.symm.trans h2) ▸ Sym2.mem_mk_left _ _⟩
      · exact hdisj u₁ ⟨Sym2.mem_mk_left _ _, hf (h1.symm.trans h2) ▸ Sym2.mem_mk_right _ _⟩
      · exact hdisj v₁ ⟨Sym2.mem_mk_right _ _, hf (h1.symm.trans h2) ▸ Sym2.mem_mk_left _ _⟩
      · exact hdisj v₁ ⟨Sym2.mem_mk_right _ _, hf (h1.symm.trans h2) ▸ Sym2.mem_mk_right _ _⟩
  have hedge : ∀ w : V, ¬ (w ∈ s(a₁, b₁) ∧ w ∈ s(a₂, b₂)) :=
    fun w ⟨hw₁, hw₂⟩ ↦ by
      rw [Sym2.mem_iff] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;>
      · first | exact hsupp _ ha₁ ha₂ | exact hsupp _ ha₁ hb₂
              | exact hsupp _ hb₁ ha₂ | exact hsupp _ hb₁ hb₂
  exact Set.disjoint_left.mp (hD hab₁ hab₂ hedge) hxa₁ hxa₂

/-! #### Van Kampen Mod-$2$ Invariant -/

private def EvenDisjointDeg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v → Even (G.neighborFinset w \ {u, v}).card

private lemma zmod2_nsmul_of_even {n : ℕ} (hn : Even n) (x : ZMod 2) : n • x = 0 := by
  rcases hn with ⟨k, rfl⟩
  rw [add_nsmul, zmod2_add_self]

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  rw [← zero_add y, ← zmod2_add_self x, add_assoc, h, add_zero]

private lemma sum_disj_edges_zmod2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heven : EvenDisjointDeg G)
    {u v : V} (huv : G.Adj u v) (f : V → ZMod 2) :
    (∑ e ∈ G.edgeFinset.filter (fun e ↦ u ∉ e ∧ v ∉ e),
      e.lift ⟨fun a b ↦ f a + f b, fun _ _ ↦ add_comm _ _⟩) = 0 := by
  let E_disj := G.edgeFinset.filter (fun e ↦ u ∉ e ∧ v ∉ e)
  have hterm : ∀ e ∈ E_disj,
      e.lift ⟨fun a b ↦ f a + f b, fun _ _ ↦ add_comm _ _⟩ =
        ∑ w ∈ Finset.univ.filter (fun w : V ↦ w ≠ u ∧ w ≠ v), if w ∈ e then f w else 0 := by
    intro e he
    obtain ⟨heG, hu, hv⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
    have ha : a ∈ Finset.univ.filter (fun w : V ↦ w ≠ u ∧ w ≠ v) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hu (h ▸ Sym2.mem_mk_left a b), fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)⟩
    have hb : b ∈ Finset.univ.filter (fun w : V ↦ w ≠ u ∧ w ≠ v) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hu (h ▸ Sym2.mem_mk_right a b), fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)⟩
    have hsum : ∑ w ∈ Finset.univ.filter (fun w : V ↦ w ≠ u ∧ w ≠ v),
        (if w ∈ s(a, b) then f w else 0) = ∑ w ∈ ({a, b} : Finset V), f w := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.mem_iff]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl)
        · exact ⟨(Finset.mem_filter.mp ha).2, Or.inl rfl⟩
        · exact ⟨(Finset.mem_filter.mp hb).2, Or.inr rfl⟩
    rw [hsum, Finset.sum_pair hab]; rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  obtain ⟨hwu, hwv⟩ := (Finset.mem_filter.mp hw).2
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcard : (G.neighborFinset w \ {u, v}).card = (E_disj.filter (fun e ↦ w ∈ e)).card := by
    refine Finset.card_bij (fun z _ ↦ s(w, z)) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hz.1, ?_,
        ?_⟩, Sym2.mem_mk_left w z⟩
      · rw [Sym2.mem_iff]; push Not; exact ⟨hwu.symm, Ne.symm hz.2.1⟩
      · rw [Sym2.mem_iff]; push Not; exact ⟨hwv.symm, Ne.symm hz.2.2⟩
    · intro z₁ _ z₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      obtain ⟨heD, hwe⟩ := Finset.mem_filter.mp he
      obtain ⟨heG, hu, hv⟩ := Finset.mem_filter.mp heD
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · refine ⟨b, ?_, rfl⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hab, fun h ↦ hu (h ▸ Sym2.mem_mk_right _ _),
          fun h ↦ hv (h ▸ Sym2.mem_mk_right _ _)⟩
      · refine ⟨a, ?_, Sym2.eq_swap⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hab.symm, fun h ↦ hu (h ▸ Sym2.mem_mk_left _ _),
          fun h ↦ hv (h ▸ Sym2.mem_mk_left _ _)⟩
  rw [← hcard]
  exact zmod2_nsmul_of_even (heven huv w hwu hwv) _

private def edgeDisjoint {V : Type*} (e₁ e₂ : Sym2 V) : Prop :=
  ∀ w : V, ¬ (w ∈ e₁ ∧ w ∈ e₂)

private instance instDecidableEdgeDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    (e₁ e₂ : Sym2 V) : Decidable (edgeDisjoint e₁ e₂) :=
  Fintype.decidableForallFintype

private lemma edgeDisjoint_symm {V : Type*} {e₁ e₂ : Sym2 V} (h : edgeDisjoint e₁ e₂) :
    edgeDisjoint e₂ e₁ := fun w ⟨h2, h1⟩ ↦ h w ⟨h1, h2⟩

private lemma edgeDisjoint_mk_iff {V : Type*} {u v : V} {e : Sym2 V} :
    edgeDisjoint s(u, v) e ↔ u ∉ e ∧ v ∉ e := by
  constructor
  · intro h; exact ⟨fun hu ↦ h u ⟨Sym2.mem_mk_left u v, hu⟩,
      fun hv ↦ h v ⟨Sym2.mem_mk_right u v, hv⟩⟩
  · rintro ⟨hu, hv⟩ w ⟨hw1, hw2⟩
    rcases Sym2.mem_iff.mp hw1 with rfl | rfl
    · exact hu hw2
    · exact hv hw2

private def disjEdgePairs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Sym2 (Sym2 V)) :=
  ((G.edgeFinset ×ˢ G.edgeFinset).filter fun p ↦ edgeDisjoint p.1 p.2).image fun p ↦ s(p.1, p.2)

private lemma mem_disjEdgePairs {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : Sym2 (Sym2 V)} :
    q ∈ disjEdgePairs G ↔
      ∃ e₁ ∈ G.edgeFinset, ∃ e₂ ∈ G.edgeFinset, edgeDisjoint e₁ e₂ ∧ s(e₁, e₂) = q := by
  simp only [disjEdgePairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨e₁, e₂, ⟨⟨h1, h2⟩, hd⟩, rfl⟩; exact ⟨e₁, h1, e₂, h2, hd, rfl⟩
  · rintro ⟨e₁, h1, e₂, h2, hd, rfl⟩; exact ⟨e₁, e₂, ⟨⟨h1, h2⟩, hd⟩, rfl⟩

private lemma sum_disjEdgePairs_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset)
    (F : Sym2 (Sym2 V) → ZMod 2) :
    (∑ q ∈ (disjEdgePairs G).filter (fun q ↦ e₀ ∈ q), F q) =
      ∑ e' ∈ G.edgeFinset.filter (fun e' ↦ edgeDisjoint e₀ e'), F s(e₀, e') := by
  symm
  refine Finset.sum_bij (fun e' _ ↦ s(e₀, e')) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro e' he'
    obtain ⟨he'G, hd⟩ := Finset.mem_filter.mp he'
    exact Finset.mem_filter.mpr ⟨mem_disjEdgePairs.mpr ⟨e₀, he₀, e', he'G, hd, rfl⟩,
      Sym2.mem_mk_left e₀ e'⟩
  · intro e₁ _ e₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro q hq
    obtain ⟨hqD, hmem⟩ := Finset.mem_filter.mp hq
    obtain ⟨e₁, he₁, e₂, he₂, hd, rfl⟩ := mem_disjEdgePairs.mp hqD
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact ⟨e₂, Finset.mem_filter.mpr ⟨he₂, hd⟩, rfl⟩
    · exact ⟨e₁, Finset.mem_filter.mpr ⟨he₁, edgeDisjoint_symm hd⟩, Sym2.eq_swap⟩

private def pairChain {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (D : PLDrawing G)
    (a b : V) : List (Fin 2 → ℝ) :=
  if h : G.Adj a b then D.chain h else []

private lemma pairChain_of_adj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : PLDrawing G) {a b : V} (h : G.Adj a b) : pairChain D a b = D.chain h := by
  unfold pairChain; split_ifs; rfl

private lemma pairChain_symm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (D : PLDrawing G)
    (a b : V) : pairChain D b a = (pairChain D a b).reverse := by
  unfold pairChain
  by_cases h : G.Adj a b
  · have hs : G.Adj b a := h.symm
    split_ifs; exact D.chain_symm h
  · have hs : ¬ G.Adj b a := fun h' ↦ h h'.symm
    split_ifs; rfl

private noncomputable def edgeCrossParity {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : PLDrawing G) (e₁ e₂ : Sym2 V) : ZMod 2 :=
  e₁.lift ⟨fun a b ↦ e₂.lift ⟨fun c d ↦ chainCrossParity (pairChain D a b) (pairChain D c d),
    fun c d ↦ by dsimp only; rw [pairChain_symm D c d, chainCrossParity_reverse_right]⟩,
    fun a b ↦ by
      induction e₂ using Sym2.ind with | _ c d =>
      simp only [Sym2.lift_mk]
      rw [pairChain_symm D a b, chainCrossParity_reverse_left]⟩

private lemma edgeCrossParity_mk {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : PLDrawing G) (a b c d : V) :
    edgeCrossParity D s(a, b) s(c, d) = chainCrossParity (pairChain D a b) (pairChain D c d) :=
  rfl

private lemma edgeCrossParity_comm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : PLDrawing G) (e₁ e₂ : Sym2 V) : edgeCrossParity D e₁ e₂ = edgeCrossParity D e₂ e₁ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  exact chainCrossParity_comm _ _

private noncomputable def pairCrossParity {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : PLDrawing G) (q : Sym2 (Sym2 V)) : ZMod 2 :=
  q.lift ⟨edgeCrossParity D, edgeCrossParity_comm D⟩

private noncomputable def vanKampenPL {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : PLDrawing G) : ZMod 2 :=
  ∑ q ∈ disjEdgePairs G, pairCrossParity D q

private def straightLineDrawing {V : Type*} (G : SimpleGraph V) (pos : V → Fin 2 → ℝ) :
    PLDrawing G where
  pos := pos
  chain := fun u v _ ↦ [pos u, pos v]
  chain_length := fun _ _ _ ↦ le_rfl
  chain_head := fun _ _ _ ↦ rfl
  chain_last := fun _ _ _ ↦ rfl
  chain_symm := fun _ _ _ ↦ rfl

private noncomputable def vanKampenSL {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → Fin 2 → ℝ) : ZMod 2 :=
  vanKampenPL (straightLineDrawing G pos)

private structure GoodGPPL {V : Type*} {G : SimpleGraph V} (D : PLDrawing G)
    (S : Finset (Fin 2 → ℝ)) : Prop where
  gp : IsGPSet S
  inj : Function.Injective D.pos
  chain_ok : ∀ ⦃u v : V⦄ (h : G.Adj u v), (D.chain h).Nodup ∧ ∀ x ∈ D.chain h, x ∈ S
  disj_chain : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
    edgeDisjoint s(u₁, v₁) s(u₂, v₂) → List.Disjoint (D.chain h₁) (D.chain h₂)

private def totalBends {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (D : PLDrawing G) : ℕ :=
  ∑ e ∈ G.edgeFinset, e.lift ⟨fun a b ↦ (pairChain D a b).length - 2,
    fun a b ↦ by dsimp only; rw [pairChain_symm D a b, List.length_reverse]⟩

private lemma vanKampenPL_eq_vanKampenSL {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heven : EvenDisjointDeg G)
    (S : Finset (Fin 2 → ℝ)) (D : PLDrawing G) (hD : GoodGPPL D S) :
    vanKampenPL D = vanKampenSL G D.pos := by
  suffices h : ∀ n : ℕ, ∀ D : PLDrawing G, GoodGPPL D S → totalBends D = n →
      vanKampenPL D = vanKampenSL G D.pos from h (totalBends D) D hD rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro D hD hbn
  by_cases hn0 : n = 0
  · subst hn0
    have hlen2 : ∀ ⦃u v : V⦄ (h : G.Adj u v), D.chain h = [D.pos u, D.pos v] := by
      intro u v h
      have heG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h
      have h0 : (pairChain D u v).length - 2 = 0 := by
        have := Finset.sum_eq_zero_iff.mp hbn s(u, v) heG
        simpa using this
      rw [pairChain_of_adj D h] at h0
      have hlen : (D.chain h).length = 2 := by have := D.chain_length h; omega
      have hhd := D.chain_head h
      have hlt := D.chain_last h
      match hc : D.chain h with
      | [x, y] =>
        rw [hc] at hhd hlt
        simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq] at hhd hlt
        rw [hhd, hlt]
      | [] => rw [hc] at hlen; simp at hlen
      | [_] => rw [hc] at hlen; simp at hlen
      | _ :: _ :: _ :: _ => rw [hc] at hlen; simp at hlen
    have hpair : ∀ q ∈ disjEdgePairs G,
        pairCrossParity D q = pairCrossParity (straightLineDrawing G D.pos) q := by
      intro q _
      induction q using Sym2.ind with | _ e₁ e₂ =>
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      simp only [pairCrossParity, Sym2.lift_mk, edgeCrossParity_mk]
      have h1 : pairChain D a b = pairChain (straightLineDrawing G D.pos) a b := by
        unfold pairChain straightLineDrawing; by_cases h : G.Adj a b
        · split_ifs; exact hlen2 h
        · split_ifs; rfl
      have h2 : pairChain D c d = pairChain (straightLineDrawing G D.pos) c d := by
        unfold pairChain straightLineDrawing; by_cases h : G.Adj c d
        · split_ifs; exact hlen2 h
        · split_ifs; rfl
      rw [h1, h2]
    exact Finset.sum_congr rfl hpair
  · have hpos : 0 < totalBends D := by omega
    obtain ⟨e₀, he₀G, he₀pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have huv₀ : G.Adj u₀ v₀ := SimpleGraph.mem_edgeFinset.mp he₀G
    have hlen_gt : 2 < (D.chain huv₀).length := by
      simp only [Sym2.lift_mk, pairChain_of_adj D huv₀] at he₀pos; omega
    obtain ⟨a, b, c, t, hchain0⟩ : ∃ a b c t, D.chain huv₀ = a :: b :: c :: t := by
      match hc : D.chain huv₀ with
      | a :: b :: c :: t => exact ⟨a, b, c, t, rfl⟩
      | [] => rw [hc] at hlen_gt; simp at hlen_gt
      | [_] => rw [hc] at hlen_gt; simp at hlen_gt
      | [_, _] => rw [hc] at hlen_gt; simp at hlen_gt
    have ha_pos : a = D.pos u₀ := by
      have := D.chain_head huv₀; rw [hchain0] at this; simpa using this
    have hc_last : (a :: c :: t).getLast? = some (D.pos v₀) := by
      have := D.chain_last huv₀; rw [hchain0] at this; simpa using this
    have hu₀v₀ : u₀ ≠ v₀ := huv₀.ne
    let D' : PLDrawing G := {
      pos := D.pos
      chain := fun u v h ↦
        if u = u₀ ∧ v = v₀ then a :: c :: t
        else if u = v₀ ∧ v = u₀ then (a :: c :: t).reverse
        else D.chain h
      chain_length := fun u v h ↦ by
        split_ifs
        · simp
        · simp
        · exact D.chain_length h
      chain_head := fun u v h ↦ by
        split_ifs with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩; simp [ha_pos]
        · rcases h2 with ⟨rfl, rfl⟩; rw [List.head?_reverse, hc_last]
        · exact D.chain_head h
      chain_last := fun u v h ↦ by
        split_ifs with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩; exact hc_last
        · rcases h2 with ⟨rfl, rfl⟩; rw [List.getLast?_reverse]; simp [ha_pos]
        · exact D.chain_last h
      chain_symm := fun u v h ↦ by
        by_cases h1 : v = u₀ ∧ u = v₀ <;> by_cases h2 : u = u₀ ∧ v = v₀
        · exact (hu₀v₀ (h2.1.symm.trans h1.2)).elim
        · rcases h1 with ⟨rfl, rfl⟩; simp [hu₀v₀.symm]
        · rcases h2 with ⟨rfl, rfl⟩; simp [hu₀v₀.symm]
        · have h3 : ¬ (v = v₀ ∧ u = u₀) := fun ⟨hv, hu⟩ ↦ h2 ⟨hu, hv⟩
          have h4 : ¬ (u = v₀ ∧ v = u₀) := fun ⟨hu, hv⟩ ↦ h1 ⟨hv, hu⟩
          simp [h1, h2, h3, h4, D.chain_symm h]
    }
    have hD'_sub : ∀ ⦃u v : V⦄ (h : G.Adj u v), ∀ x ∈ D'.chain h, x ∈ D.chain h := by
      intro u v h x hx
      dsimp only [D'] at hx
      split_ifs at hx with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩
        rw [hchain0]; rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')
      · rcases h2 with ⟨rfl, rfl⟩
        rw [D.chain_symm huv₀, List.mem_reverse, hchain0]
        rw [List.mem_reverse] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')
      · exact hx
    have hD'_good : GoodGPPL D' S := {
      gp := hD.gp
      inj := hD.inj
      chain_ok := fun u v h ↦ by
        refine ⟨?_, fun x hx ↦ (hD.chain_ok h).2 x (hD'_sub h x hx)⟩
        dsimp only [D']
        split_ifs with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩
          have hnd := (hD.chain_ok huv₀).1; rw [hchain0] at hnd
          obtain ⟨ha_not, hnd1⟩ := List.nodup_cons.mp hnd
          obtain ⟨_, hnd2⟩ := List.nodup_cons.mp hnd1
          exact List.nodup_cons.mpr ⟨fun hm ↦ ha_not (List.mem_cons_of_mem _ hm), hnd2⟩
        · rcases h2 with ⟨rfl, rfl⟩
          have hnd := (hD.chain_ok huv₀).1; rw [hchain0] at hnd
          obtain ⟨ha_not, hnd1⟩ := List.nodup_cons.mp hnd
          obtain ⟨_, hnd2⟩ := List.nodup_cons.mp hnd1
          exact List.nodup_reverse.mpr
            (List.nodup_cons.mpr ⟨fun hm ↦ ha_not (List.mem_cons_of_mem _ hm), hnd2⟩)
        · exact (hD.chain_ok h).1
      disj_chain := fun u₁ v₁ u₂ v₂ h₁ h₂ hd x hx₁ hx₂ ↦
        hD.disj_chain h₁ h₂ hd (hD'_sub h₁ x hx₁) (hD'_sub h₂ x hx₂)
    }
    have hpair_eq_of_ne : ∀ u v : V, s(u, v) ≠ s(u₀, v₀) →
        pairChain D' u v = pairChain D u v := by
      intro u v hne
      unfold pairChain; by_cases h : G.Adj u v
      · have h1 : ¬ (u = u₀ ∧ v = v₀) := fun ⟨hu, hv⟩ ↦ hne (by rw [hu, hv])
        have h2 : ¬ (u = v₀ ∧ v = u₀) := fun ⟨hu, hv⟩ ↦ hne (by rw [hu, hv, Sym2.eq_swap])
        split_ifs; simp [D', h1, h2]
      · split_ifs; rfl
    have hD'_u₀v₀ : pairChain D' u₀ v₀ = a :: c :: t := by
      rw [pairChain_of_adj D' huv₀]; simp [D']
    have hD_u₀v₀ : pairChain D u₀ v₀ = a :: b :: c :: t := by
      rw [pairChain_of_adj D huv₀, hchain0]
    have hbends_lt : totalBends D' < n := by
      rw [← hbn]; unfold totalBends
      have hsplit1 := (Finset.add_sum_erase G.edgeFinset
        (fun e ↦ e.lift ⟨fun x y ↦ (pairChain D' x y).length - 2,
          fun x y ↦ by dsimp only; rw [pairChain_symm D' x y, List.length_reverse]⟩) he₀G).symm
      have hsplit2 := (Finset.add_sum_erase G.edgeFinset
        (fun e ↦ e.lift ⟨fun x y ↦ (pairChain D x y).length - 2,
          fun x y ↦ by dsimp only; rw [pairChain_symm D x y, List.length_reverse]⟩) he₀G).symm
      rw [hsplit1, hsplit2]
      have hrest : ∑ e ∈ G.edgeFinset.erase s(u₀, v₀),
          e.lift ⟨fun x y ↦ (pairChain D' x y).length - 2,
            fun x y ↦ by dsimp only; rw [pairChain_symm D' x y, List.length_reverse]⟩ =
          ∑ e ∈ G.edgeFinset.erase s(u₀, v₀),
          e.lift ⟨fun x y ↦ (pairChain D x y).length - 2,
            fun x y ↦ by dsimp only; rw [pairChain_symm D x y, List.length_reverse]⟩ := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : e ≠ s(u₀, v₀) := (Finset.mem_erase.mp he).1
        induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.lift_mk, hpair_eq_of_ne x y hne]
      rw [hrest]
      simp only [Sym2.lift_mk, hD'_u₀v₀, hD_u₀v₀, List.length_cons]
      omega
    have hvk_eq : vanKampenPL D' = vanKampenPL D := by
      apply zmod2_eq_of_add_eq_zero
      unfold vanKampenPL
      rw [← Finset.sum_add_distrib,
        ← Finset.sum_filter_add_sum_filter_not (disjEdgePairs G) (fun q ↦ s(u₀, v₀) ∈ q)]
      have hnot : (∑ q ∈ (disjEdgePairs G).filter (fun q ↦ ¬ s(u₀, v₀) ∈ q),
          (pairCrossParity D' q + pairCrossParity D q)) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hnot_mem : s(u₀, v₀) ∉ q := (Finset.mem_filter.mp hq).2
        induction q using Sym2.ind with | _ e₁ e₂ =>
        have hne1 : e₁ ≠ s(u₀, v₀) := fun h ↦ hnot_mem (h ▸ Sym2.mem_mk_left _ _)
        have hne2 : e₂ ≠ s(u₀, v₀) := fun h ↦ hnot_mem (h ▸ Sym2.mem_mk_right _ _)
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        simp only [pairCrossParity, Sym2.lift_mk, edgeCrossParity_mk,
          hpair_eq_of_ne x₁ y₁ hne1, hpair_eq_of_ne x₂ y₂ hne2]
        exact zmod2_add_self _
      rw [hnot, add_zero, sum_disjEdgePairs_mem he₀G]
      have hfilt : G.edgeFinset.filter (fun e' ↦ edgeDisjoint s(u₀, v₀) e') =
          G.edgeFinset.filter (fun e' ↦ u₀ ∉ e' ∧ v₀ ∉ e') := by
        ext e'; simp only [Finset.mem_filter, edgeDisjoint_mk_iff]
      rw [hfilt]
      have hnd0 := (hD.chain_ok huv₀).1; rw [hchain0] at hnd0
      have hsub0 := (hD.chain_ok huv₀).2
      have haS : a ∈ S := hsub0 a (by rw [hchain0]; simp)
      have hbS : b ∈ S := hsub0 b (by rw [hchain0]; simp)
      have hcS : c ∈ S := hsub0 c (by rw [hchain0]; simp)
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd0).1 (h ▸ by simp)
      have hac : a ≠ c := fun h ↦ (List.nodup_cons.mp hnd0).1 (h ▸ by simp)
      have hbc : b ≠ c := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (h ▸ by simp)
      have hterm_eq : ∀ e' ∈ G.edgeFinset.filter (fun e' ↦ u₀ ∉ e' ∧ v₀ ∉ e'),
          (pairCrossParity D' s(s(u₀, v₀), e') + pairCrossParity D s(s(u₀, v₀), e')) =
          e'.lift ⟨fun x y ↦ zmod2Ind (InOpenTriangle a b c (D.pos x)) +
            zmod2Ind (InOpenTriangle a b c (D.pos y)), fun _ _ ↦ add_comm _ _⟩ := by
        intro e' he'
        obtain ⟨he'G, hu₀, hv₀⟩ := Finset.mem_filter.mp he'
        induction e' using Sym2.ind with | _ x y =>
        have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he'G
        have hd : edgeDisjoint s(u₀, v₀) s(x, y) := edgeDisjoint_mk_iff.mpr ⟨hu₀, hv₀⟩
        have hne : s(x, y) ≠ s(u₀, v₀) := fun heq ↦ hu₀ (heq ▸ Sym2.mem_mk_left u₀ v₀)
        simp only [pairCrossParity, Sym2.lift_mk, edgeCrossParity_mk,
          hpair_eq_of_ne x y hne, hD'_u₀v₀, hD_u₀v₀, pairChain_of_adj D hxy]
        have hdiff : chainCrossParity (a :: c :: t) (D.chain hxy) +
            chainCrossParity (a :: b :: c :: t) (D.chain hxy) =
            listSegCrossParity (a, b) (plSegs (D.chain hxy)) +
              listSegCrossParity (b, c) (plSegs (D.chain hxy)) +
              listSegCrossParity (c, a) (plSegs (D.chain hxy)) := by
          simp only [chainCrossParity_eq, plSegs_cons_cons, List.map_cons, List.sum_cons]
          have hsw : listSegCrossParity (a, c) (plSegs (D.chain hxy)) =
              listSegCrossParity (c, a) (plSegs (D.chain hxy)) :=
            (listSegCrossParity_swap a c _).symm
          rw [hsw]
          set r := ((plSegs (c :: t)).map fun s ↦ listSegCrossParity s (plSegs (D.chain hxy))).sum
          calc (listSegCrossParity (c, a) (plSegs (D.chain hxy)) + r) +
                (listSegCrossParity (a, b) (plSegs (D.chain hxy)) +
                  (listSegCrossParity (b, c) (plSegs (D.chain hxy)) + r))
              = (listSegCrossParity (a, b) (plSegs (D.chain hxy)) +
                  listSegCrossParity (b, c) (plSegs (D.chain hxy)) +
                  listSegCrossParity (c, a) (plSegs (D.chain hxy))) + (r + r) := by ring
            _ = _ := by rw [zmod2_add_self, add_zero]
        rw [hdiff]
        refine triangle_chain_parity hD.gp haS hbS hcS hab hbc hac (D.chain_length hxy)
          (hD.chain_ok hxy).1 (hD.chain_ok hxy).2 (fun z hz ↦ ?_) (D.chain_head hxy)
          (D.chain_last hxy)
        have hdj := hD.disj_chain huv₀ hxy hd
        rw [hchain0] at hdj
        exact ⟨fun h ↦ hdj (h ▸ by simp) hz, fun h ↦ hdj (h ▸ by simp) hz,
          fun h ↦ hdj (h ▸ by simp) hz⟩
      rw [Finset.sum_congr rfl hterm_eq]
      exact sum_disj_edges_zmod2 heven huv₀ (fun x ↦ zmod2Ind (InOpenTriangle a b c (D.pos x)))
    rw [← hvk_eq]
    exact ih (totalBends D') hbends_lt D' hD'_good rfl

private lemma edgeCrossParity_straightLine {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (pos : V → Fin 2 → ℝ) {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    edgeCrossParity (straightLineDrawing G pos) s(u, v) s(x, y) =
      zmod2Ind (SegCrosses (pos u) (pos v) (pos x) (pos y)) := by
  simp [edgeCrossParity_mk, pairChain_of_adj _ huv, pairChain_of_adj _ hxy, straightLineDrawing,
    chainCrossParity_eq]

private lemma vanKampenSL_update_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heven : EvenDisjointDeg G)
    (pos : V → Fin 2 → ℝ) (w₀ : V) (p' : Fin 2 → ℝ) (S : Finset (Fin 2 → ℝ))
    (hS : IsGPSet S) (hinj : Function.Injective pos) (hsub : ∀ v, pos v ∈ S)
    (hp'S : p' ∈ S) (hp'ne : ∀ v, p' ≠ pos v) :
    vanKampenSL G (Function.update pos w₀ p') = vanKampenSL G pos := by
  let pos' := Function.update pos w₀ p'
  let D := straightLineDrawing G pos
  let D' := straightLineDrawing G pos'
  apply zmod2_eq_of_add_eq_zero
  change vanKampenPL D' + vanKampenPL D = 0
  unfold vanKampenPL
  rw [← Finset.sum_add_distrib]
  let inc : Sym2 (Sym2 V) → Prop := fun q ↦ ∃ e ∈ q, w₀ ∈ e
  rw [← Finset.sum_filter_add_sum_filter_not (disjEdgePairs G) inc]
  have hnot : (∑ q ∈ (disjEdgePairs G).filter (fun q ↦ ¬ inc q),
      (pairCrossParity D' q + pairCrossParity D q)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨hqD, hni⟩ := Finset.mem_filter.mp hq
    obtain ⟨e₁, he₁, e₂, he₂, _, rfl⟩ := mem_disjEdgePairs.mp hqD
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he₁
    have hcd : G.Adj c d := SimpleGraph.mem_edgeFinset.mp he₂
    have ha : a ≠ w₀ := fun h ↦ hni ⟨s(a, b), Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
    have hb : b ≠ w₀ := fun h ↦ hni ⟨s(a, b), Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
    have hc : c ≠ w₀ := fun h ↦ hni ⟨s(c, d), Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
    have hd : d ≠ w₀ := fun h ↦ hni ⟨s(c, d), Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
    simp only [pairCrossParity, Sym2.lift_mk, D', D,
      edgeCrossParity_straightLine pos' hab hcd, edgeCrossParity_straightLine pos hab hcd,
      pos', Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
      Function.update_of_ne hd]
    exact zmod2_add_self _
  rw [hnot, add_zero]
  have hpart : (disjEdgePairs G).filter inc =
      (G.neighborFinset w₀).biUnion fun v ↦ (disjEdgePairs G).filter (fun q ↦ s(w₀, v) ∈ q) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hqD, ⟨e, heq, hw₀e⟩⟩
      obtain ⟨e₁, he₁, e₂, he₂, _, rfl⟩ := mem_disjEdgePairs.mp hqD
      have heG : e ∈ G.edgeFinset := by
        rcases Sym2.mem_iff.mp heq with rfl | rfl
        · exact he₁
        · exact he₂
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      rcases Sym2.mem_iff.mp hw₀e with rfl | rfl
      · exact ⟨b, hab, hqD, heq⟩
      · exact ⟨a, hab.symm, hqD, by rw [Sym2.eq_swap (a := w₀) (b := a)]; exact heq⟩
    · rintro ⟨v, _, hqD, hmem⟩
      exact ⟨hqD, ⟨s(w₀, v), hmem, Sym2.mem_mk_left w₀ v⟩⟩
  have hdisj_bi : Set.PairwiseDisjoint (G.neighborFinset w₀ : Set V)
      (fun v ↦ (disjEdgePairs G).filter (fun q ↦ s(w₀, v) ∈ q)) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨hqD, hm1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hm2⟩ := Finset.mem_filter.mp h2
    obtain ⟨e₁, _, e₂, _, hd, rfl⟩ := mem_disjEdgePairs.mp hqD
    rcases Sym2.mem_iff.mp hm1 with h1e | h1e <;> rcases Sym2.mem_iff.mp hm2 with h2e | h2e
    · exact hne (by
        rcases Sym2.eq_iff.mp (h1e.trans h2e.symm) with ⟨_, h⟩ | ⟨h1', h2'⟩
        · exact h
        · exact h2'.trans h1')
    · exact hd w₀ ⟨h1e ▸ Sym2.mem_mk_left w₀ v₁, h2e ▸ Sym2.mem_mk_left w₀ v₂⟩
    · exact hd w₀ ⟨h2e ▸ Sym2.mem_mk_left w₀ v₂, h1e ▸ Sym2.mem_mk_left w₀ v₁⟩
    · exact hne (by
        rcases Sym2.eq_iff.mp (h1e.trans h2e.symm) with ⟨_, h⟩ | ⟨h1', h2'⟩
        · exact h
        · exact h2'.trans h1')
  rw [hpart, Finset.sum_biUnion hdisj_bi]
  have hinner : ∀ v ∈ G.neighborFinset w₀,
      (∑ q ∈ (disjEdgePairs G).filter (fun q ↦ s(w₀, v) ∈ q),
        (pairCrossParity D' q + pairCrossParity D q)) =
      ∑ e' ∈ G.edgeFinset.filter (fun e' ↦ w₀ ∉ e' ∧ v ∉ e'),
        (e'.lift ⟨fun x y ↦ zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)),
          fun x y ↦ zmod2Ind_congr segCrosses_swap_right⟩ +
        e'.lift ⟨fun x y ↦ zmod2Ind (InOpenTriangle (pos w₀) p' (pos v) (pos x)) +
            zmod2Ind (InOpenTriangle (pos w₀) p' (pos v) (pos y)),
          fun _ _ ↦ add_comm _ _⟩) := by
    intro v hv
    have hwv : G.Adj w₀ v := (G.mem_neighborFinset w₀ v).mp hv
    rw [sum_disjEdgePairs_mem (SimpleGraph.mem_edgeFinset.mpr hwv)]
    have hfilt : G.edgeFinset.filter (fun e' ↦ edgeDisjoint s(w₀, v) e') =
        G.edgeFinset.filter (fun e' ↦ w₀ ∉ e' ∧ v ∉ e') := by
      ext e'; simp only [Finset.mem_filter, edgeDisjoint_mk_iff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun e' he' ↦ ?_
    obtain ⟨he'G, hw₀, hv'⟩ := Finset.mem_filter.mp he'
    induction e' using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he'G
    have hxw : x ≠ w₀ := fun h ↦ hw₀ (h ▸ Sym2.mem_mk_left x y)
    have hyw : y ≠ w₀ := fun h ↦ hw₀ (h ▸ Sym2.mem_mk_right x y)
    have hxv : x ≠ v := fun h ↦ hv' (h ▸ Sym2.mem_mk_left x y)
    have hyv : y ≠ v := fun h ↦ hv' (h ▸ Sym2.mem_mk_right x y)
    have hwv_ne : w₀ ≠ v := hwv.ne
    have hxy_ne : x ≠ y := hxy.ne
    simp only [pairCrossParity, Sym2.lift_mk, D', D,
      edgeCrossParity_straightLine pos' hwv hxy, edgeCrossParity_straightLine pos hwv hxy,
      pos', Function.update_self, Function.update_of_ne hwv_ne.symm,
      Function.update_of_ne hxw, Function.update_of_ne hyw]
    have htri := triangle_segCrosses_parity (a := pos w₀) (b := p') (c := pos v)
      (p := pos x) (q := pos y) (fun i j k hij hjk hik ↦ by
        have hmem : ∀ u : Fin 5, ![pos w₀, p', pos v, pos x, pos y] u ∈ S := fun u ↦ by
          fin_cases u
          · exact hsub w₀
          · exact hp'S
          · exact hsub v
          · exact hsub x
          · exact hsub y
        have hne5 : ∀ u₁ u₂ : Fin 5, u₁ ≠ u₂ →
            ![pos w₀, p', pos v, pos x, pos y] u₁ ≠ ![pos w₀, p', pos v, pos x, pos y] u₂ :=
          fun u₁ u₂ hu ↦ by
            fin_cases u₁ <;> fin_cases u₂
            · exact (hu rfl).elim
            · exact (hp'ne w₀).symm
            · exact hinj.ne hwv_ne
            · exact hinj.ne hxw.symm
            · exact hinj.ne hyw.symm
            · exact hp'ne w₀
            · exact (hu rfl).elim
            · exact hp'ne v
            · exact hp'ne x
            · exact hp'ne y
            · exact hinj.ne hwv_ne.symm
            · exact (hp'ne v).symm
            · exact (hu rfl).elim
            · exact hinj.ne hxv.symm
            · exact hinj.ne hyv.symm
            · exact hinj.ne hxw
            · exact (hp'ne x).symm
            · exact hinj.ne hxv
            · exact (hu rfl).elim
            · exact hinj.ne hxy_ne
            · exact hinj.ne hyw
            · exact (hp'ne y).symm
            · exact hinj.ne hyv
            · exact hinj.ne hxy_ne.symm
            · exact (hu rfl).elim
        exact hS _ (hmem i) _ (hmem j) _ (hmem k) (hne5 i j hij) (hne5 j k hjk) (hne5 i k hik))
    have hsw : zmod2Ind (SegCrosses (pos v) (pos w₀) (pos x) (pos y)) =
        zmod2Ind (SegCrosses (pos w₀) (pos v) (pos x) (pos y)) :=
      zmod2Ind_congr segCrosses_swap_left
    rw [hsw] at htri
    have hadd := congrArg (· + zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y))) htri
    calc zmod2Ind (SegCrosses p' (pos v) (pos x) (pos y)) +
          zmod2Ind (SegCrosses (pos w₀) (pos v) (pos x) (pos y))
        = (zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)) +
            zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y))) +
          (zmod2Ind (SegCrosses p' (pos v) (pos x) (pos y)) +
            zmod2Ind (SegCrosses (pos w₀) (pos v) (pos x) (pos y))) := by
              rw [zmod2_add_self, zero_add]
      _ = (zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)) +
            zmod2Ind (SegCrosses p' (pos v) (pos x) (pos y)) +
            zmod2Ind (SegCrosses (pos w₀) (pos v) (pos x) (pos y))) +
          zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)) := by ring
      _ = (zmod2Ind (InOpenTriangle (pos w₀) p' (pos v) (pos x)) +
            zmod2Ind (InOpenTriangle (pos w₀) p' (pos v) (pos y))) +
          zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)) := hadd
      _ = zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)) +
          (zmod2Ind (InOpenTriangle (pos w₀) p' (pos v) (pos x)) +
            zmod2Ind (InOpenTriangle (pos w₀) p' (pos v) (pos y))) := add_comm _ _
  rw [Finset.sum_congr rfl hinner]
  have hsplit_sum : ∀ v ∈ G.neighborFinset w₀,
      (∑ e' ∈ G.edgeFinset.filter (fun e' ↦ w₀ ∉ e' ∧ v ∉ e'),
        (e'.lift ⟨fun x y ↦ zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)),
          fun x y ↦ zmod2Ind_congr segCrosses_swap_right⟩ +
        e'.lift ⟨fun x y ↦ zmod2Ind (InOpenTriangle (pos w₀) p' (pos v) (pos x)) +
            zmod2Ind (InOpenTriangle (pos w₀) p' (pos v) (pos y)),
          fun _ _ ↦ add_comm _ _⟩)) =
      ∑ e' ∈ G.edgeFinset.filter (fun e' ↦ w₀ ∉ e' ∧ v ∉ e'),
        e'.lift ⟨fun x y ↦ zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)),
          fun x y ↦ zmod2Ind_congr segCrosses_swap_right⟩ := by
    intro v hv
    rw [Finset.sum_add_distrib,
      sum_disj_edges_zmod2 heven ((G.mem_neighborFinset w₀ v).mp hv), add_zero]
  rw [Finset.sum_congr rfl hsplit_sum]
  let g : Sym2 V → ZMod 2 := fun e' ↦
    e'.lift ⟨fun x y ↦ zmod2Ind (SegCrosses (pos w₀) p' (pos x) (pos y)),
      fun x y ↦ zmod2Ind_congr segCrosses_swap_right⟩
  have hswap : (∑ v ∈ G.neighborFinset w₀,
      ∑ e' ∈ G.edgeFinset.filter (fun e' ↦ w₀ ∉ e' ∧ v ∉ e'), g e') =
      ∑ e' ∈ G.edgeFinset.filter (fun e' ↦ w₀ ∉ e'),
        ∑ v ∈ (G.neighborFinset w₀).filter (fun v ↦ v ∉ e'), g e' := by
    have h1 : ∀ v ∈ G.neighborFinset w₀,
        (∑ e' ∈ G.edgeFinset.filter (fun e' ↦ w₀ ∉ e' ∧ v ∉ e'), g e') =
        ∑ e' ∈ G.edgeFinset.filter (fun e' ↦ w₀ ∉ e'), if v ∉ e' then g e' else 0 := by
      intro v _; rw [← Finset.sum_filter, Finset.filter_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ (Finset.sum_filter _ _).symm
  rw [hswap]
  refine Finset.sum_eq_zero fun e' he' ↦ ?_
  obtain ⟨he'G, hw₀⟩ := Finset.mem_filter.mp he'
  induction e' using Sym2.ind with | _ x y =>
  have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he'G
  have hwx : w₀ ≠ x := fun h ↦ hw₀ (h ▸ Sym2.mem_mk_left x y)
  have hwy : w₀ ≠ y := fun h ↦ hw₀ (h ▸ Sym2.mem_mk_right x y)
  have hset : (G.neighborFinset w₀).filter (fun v ↦ v ∉ s(x, y)) =
      G.neighborFinset w₀ \ {x, y} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, Sym2.mem_iff, not_or]
  rw [hset, Finset.sum_const]
  exact zmod2_nsmul_of_even (heven hxy w₀ hwx hwy) _

private lemma vanKampenSL_eq_of_isGeneralPosition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heven : EvenDisjointDeg G)
    {pos₁ pos₂ : V → Fin 2 → ℝ} (h1 : IsGeneralPosition pos₁) (h2 : IsGeneralPosition pos₂) :
    vanKampenSL G pos₁ = vanKampenSL G pos₂ := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hstep_pair : ∀ (pA pB : V → Fin 2 → ℝ), IsGeneralPosition (Sum.elim pA pB) →
      vanKampenSL G pA = vanKampenSL G pB := by
    intro pA pB hAB
    let S : Finset (Fin 2 → ℝ) := Finset.univ.image (Sum.elim pA pB)
    have hS : IsGPSet S := by
      intro x hx y hy z hz hxy hyz hxz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact hAB.2 i j k (fun h ↦ hxy (congrArg _ h)) (fun h ↦ hyz (congrArg _ h))
        (fun h ↦ hxz (congrArg _ h))
    let stepPos : ℕ → V → Fin 2 → ℝ := fun k v ↦ if (eV v).1 < k then pB v else pA v
    have hinv : ∀ k ≤ Fintype.card V, vanKampenSL G (stepPos k) = vanKampenSL G pA := by
      intro k hk
      induction k with
      | zero => simp [stepPos]
      | succ m ih =>
        let w₀ : V := eV.symm ⟨m, hk⟩
        have hupd : stepPos (m + 1) = Function.update (stepPos m) w₀ (pB w₀) := by
          ext v i; dsimp [stepPos]
          by_cases hv : v = w₀
          · subst hv; simp [w₀]
          · have hne : (eV v).1 ≠ m := fun h ↦ hv (by
              apply eV.injective; apply Fin.ext; simpa [w₀] using h)
            have hiff : (eV v).1 < m + 1 ↔ (eV v).1 < m := by omega
            simp [Function.update_of_ne hv, hiff]
        rw [hupd, vanKampenSL_update_eq heven (stepPos m) w₀ (pB w₀) S hS]
        · exact ih (Nat.le_of_succ_le hk)
        · intro u v huv; dsimp [stepPos] at huv
          split_ifs at huv with hu hv hv
          · exact Sum.inr.inj (hAB.1 (a₁ := Sum.inr u) (a₂ := Sum.inr v) huv)
          · exact nomatch hAB.1 (a₁ := Sum.inr u) (a₂ := Sum.inl v) huv
          · exact nomatch hAB.1 (a₁ := Sum.inl u) (a₂ := Sum.inr v) huv
          · exact Sum.inl.inj (hAB.1 (a₁ := Sum.inl u) (a₂ := Sum.inl v) huv)
        · intro v; dsimp [stepPos]; split_ifs
          · exact Finset.mem_image.mpr ⟨Sum.inr v, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨Sum.inl v, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨Sum.inr w₀, Finset.mem_univ _, rfl⟩
        · intro v heq; dsimp [stepPos] at heq
          split_ifs at heq with hv
          · have hvw : v = w₀ := (Sum.inr.inj (hAB.1 (a₁ := Sum.inr w₀) (a₂ := Sum.inr v) heq)).symm
            rw [hvw] at hv; simp [w₀] at hv
          · exact nomatch hAB.1 (a₁ := Sum.inr w₀) (a₂ := Sum.inl v) heq
    have hn : stepPos (Fintype.card V) = pB := by
      ext v i; simp [stepPos, (eV v).2]
    rw [← hinv (Fintype.card V) le_rfl, hn]
  have hp1' : IsGeneralPosition (pos₁ ∘ eV.symm) :=
    ⟨h1.1.comp eV.symm.injective, fun i j k hij hjk hik ↦
      h1.2 _ _ _ (eV.symm.injective.ne hij) (eV.symm.injective.ne hjk) (eV.symm.injective.ne hik)⟩
  have hp2' : IsGeneralPosition (pos₂ ∘ eV.symm) :=
    ⟨h2.1.comp eV.symm.injective, fun i j k hij hjk hik ↦
      h2.2 _ _ _ (eV.symm.injective.ne hij) (eV.symm.injective.ne hjk) (eV.symm.injective.ne hik)⟩
  obtain ⟨pm', hm1', hm2'⟩ :=
    exists_common_generalPosition (pos₁ ∘ eV.symm) (pos₂ ∘ eV.symm) hp1' hp2'
  let pm : V → Fin 2 → ℝ := pm' ∘ eV
  have hlift : ∀ (p : V → Fin 2 → ℝ), IsGeneralPosition (Sum.elim (p ∘ eV.symm) pm') →
      IsGeneralPosition (Sum.elim p pm) := fun p hp ↦ by
    let eS : V ⊕ V ≃ Fin (Fintype.card V) ⊕ Fin (Fintype.card V) := Equiv.sumCongr eV eV
    have hcomp : Sum.elim p pm = Sum.elim (p ∘ eV.symm) pm' ∘ eS := by
      ext x; cases x <;> simp [eS, pm]
    rw [hcomp]
    exact ⟨hp.1.comp eS.injective, fun i j k hij hjk hik ↦
      hp.2 _ _ _ (eS.injective.ne hij) (eS.injective.ne hjk) (eS.injective.ne hik)⟩
  exact (hstep_pair pos₁ pm (hlift pos₁ hm1')).trans (hstep_pair pos₂ pm (hlift pos₂ hm2')).symm

private lemma head?_ofFn_pos {α : Type*} {L : ℕ} (hL : 0 < L) (f : Fin L → α) :
    (List.ofFn f).head? = some (f ⟨0, hL⟩) := by
  rw [List.head?_eq_getElem?]; simp [hL]

private lemma getLast?_ofFn_pos {α : Type*} {L : ℕ} (hL : 0 < L) (f : Fin L → α) :
    (List.ofFn f).getLast? = some (f ⟨L - 1, by omega⟩) := by
  rw [List.getLast?_eq_getElem?]; simp [show L - 1 < L by omega]

private lemma not_plDisjointNonIncident_of_vanKampenSL_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (heven : EvenDisjointDeg G)
    {pos₀ : V → Fin 2 → ℝ} (hpos₀ : IsGeneralPosition pos₀) (hvk : vanKampenSL G pos₀ ≠ 0) :
    ∀ D : PLDrawing G, ¬ D.DisjointNonIncident := by
  classical
  intro D hdisj
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hcanon_ex : ∀ e : G.edgeFinset, ∃ p : V × V, s(p.1, p.2) = e.1 ∧ G.Adj p.1 p.2 ∧
      eV p.1 < eV p.2 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    rcases lt_or_gt_of_ne (eV.injective.ne hab.ne) with hlt | hgt
    · exact ⟨(a, b), rfl, hab, hlt⟩
    · exact ⟨(b, a), Sym2.eq_swap, hab.symm, hgt⟩
  let uOf : G.edgeFinset → V := fun e ↦ (Classical.choose (hcanon_ex e)).1
  let vOf : G.edgeFinset → V := fun e ↦ (Classical.choose (hcanon_ex e)).2
  have hspec : ∀ e : G.edgeFinset, s(uOf e, vOf e) = e.1 ∧ G.Adj (uOf e) (vOf e) ∧
      eV (uOf e) < eV (vOf e) := fun e ↦ Classical.choose_spec (hcanon_ex e)
  have hcanon_uniq : ∀ (e : G.edgeFinset) (u v : V), s(u, v) = e.1 → eV u < eV v →
      u = uOf e ∧ v = vOf e := by
    intro e u v heq hlt
    have hs := hspec e
    rcases Sym2.eq_iff.mp (heq.trans hs.1.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · subst h1; subst h2; exact (lt_asymm hlt hs.2.2).elim
  let cOf : G.edgeFinset → List (Fin 2 → ℝ) := fun e ↦ D.chain (hspec e).2.1
  have hδ_pair : ∀ p ∈ (G.edgeFinset ×ˢ G.edgeFinset).filter fun p ↦ edgeDisjoint p.1 p.2,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (h₁ : p.1 ∈ G.edgeFinset) (h₂ : p.2 ∈ G.edgeFinset),
        ∀ x ∈ plTrace (cOf ⟨p.1, h₁⟩), ∀ y ∈ plTrace (cOf ⟨p.2, h₂⟩), δ ≤ dist x y := by
    intro ⟨e₁, e₂⟩ hp
    obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hmem
    let e₁' : G.edgeFinset := ⟨e₁, he₁⟩
    let e₂' : G.edgeFinset := ⟨e₂, he₂⟩
    have hd' : ∀ w, ¬ (w ∈ s(uOf e₁', vOf e₁') ∧ w ∈ s(uOf e₂', vOf e₂')) := by
      rw [(hspec e₁').1, (hspec e₂').1]; exact hd
    obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_of_disjoint_isCompact
      (isCompact_plTrace (cOf e₁')) (isCompact_plTrace (cOf e₂'))
      (nonempty_plTrace_of_two_le (D.chain_length (hspec e₁').2.1))
      (nonempty_plTrace_of_two_le (D.chain_length (hspec e₂').2.1))
      (hdisj (hspec e₁').2.1 (hspec e₂').2.1 hd')
    exact ⟨δ, hδ, fun _ _ ↦ hsep⟩
  let Pset := (G.edgeFinset ×ˢ G.edgeFinset).filter fun p ↦ edgeDisjoint p.1 p.2
  let δset : Finset ℝ := insert 1 (Pset.attach.image fun p ↦ Classical.choose (hδ_pair p.1 p.2))
  let δ : ℝ := δset.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr'
      exact (Classical.choose_spec (hδ_pair p.1 p.2)).1
  have hδ_sep : ∀ (e₁ e₂ : G.edgeFinset), edgeDisjoint e₁.1 e₂.1 →
      ∀ x ∈ plTrace (cOf e₁), ∀ y ∈ plTrace (cOf e₂), δ ≤ dist x y := by
    intro e₁ e₂ hd x hx y hy
    have hmem : (e₁.1, e₂.1) ∈ Pset :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e₁.2, e₂.2⟩, hd⟩
    have hle : δ ≤ Classical.choose (hδ_pair (e₁.1, e₂.1) hmem) :=
      Finset.min'_le δset _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_attach Pset ⟨(e₁.1, e₂.1), hmem⟩)))
    exact hle.trans ((Classical.choose_spec (hδ_pair (e₁.1, e₂.1) hmem)).2 e₁.2 e₂.2 x hx y hy)
  let Idx := V ⊕ Σ e : G.edgeFinset, Fin ((cOf e).length - 2)
  let origPts : Idx → Fin 2 → ℝ := fun idx ↦ match idx with
    | Sum.inl v => D.pos v
    | Sum.inr ⟨e, i⟩ => (cOf e)[i.1 + 1]'(by have := D.chain_length (hspec e).2.1; omega)
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  obtain ⟨ptsFin', hdistFin', hgpFin'⟩ :=
    exists_generalPosition_perturb (origPts ∘ eIdx.symm) (half_pos hδ_pos)
  let pts' : Idx → Fin 2 → ℝ := ptsFin' ∘ eIdx
  have hpts'_dist : ∀ idx : Idx, dist (pts' idx) (origPts idx) < δ / 2 := fun idx ↦ by
    simpa [pts'] using hdistFin' (eIdx idx)
  have hpts'_gp : IsGeneralPosition pts' :=
    ⟨hgpFin'.1.comp eIdx.injective, fun i j k hij hjk hik ↦
      hgpFin'.2 _ _ _ (eIdx.injective.ne hij) (eIdx.injective.ne hjk) (eIdx.injective.ne hik)⟩
  let nodeIdx : ∀ e : G.edgeFinset, Fin (cOf e).length → Idx := fun e k ↦
    if hk0 : k.1 = 0 then Sum.inl (uOf e)
    else if hkL : k.1 + 1 = (cOf e).length then Sum.inl (vOf e)
    else Sum.inr ⟨e, ⟨k.1 - 1, by omega⟩⟩
  have hnode_orig : ∀ (e : G.edgeFinset) (k : Fin (cOf e).length),
      origPts (nodeIdx e k) = (cOf e)[k.1]'k.2 := by
    intro e k
    dsimp only [nodeIdx]
    split_ifs with hk0 hkL
    · have hh : (cOf e).head? = some (D.pos (uOf e)) := D.chain_head (hspec e).2.1
      have hne : 0 < (cOf e).length := by have := D.chain_length (hspec e).2.1; omega
      have h0 : (cOf e)[0]'hne = D.pos (uOf e) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne] at hh
        exact Option.some.inj hh
      simpa [origPts, hk0] using h0.symm
    · have hl : (cOf e).getLast? = some (D.pos (vOf e)) := D.chain_last (hspec e).2.1
      have hlt : (cOf e).length - 1 < (cOf e).length := by
        have := D.chain_length (hspec e).2.1; omega
      have hlast : (cOf e)[(cOf e).length - 1]'hlt = D.pos (vOf e) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at hl
        exact Option.some.inj hl
      have hk_eq : k.1 = (cOf e).length - 1 := by omega
      simpa [origPts, hk_eq] using hlast.symm
    · have hk1 : k.1 - 1 + 1 = k.1 := by omega
      simp [origPts, hk1]
  have hnode_inj : ∀ e : G.edgeFinset, Function.Injective (nodeIdx e) := by
    intro e i j hij
    have huv_ne : uOf e ≠ vOf e := (hspec e).2.1.ne
    dsimp only [nodeIdx] at hij
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte] at hij
      by_cases hj0 : j.1 = 0
      · exact Fin.ext (by omega)
      · simp only [hj0, ↓reduceDIte] at hij
        by_cases hjL : j.1 + 1 = (cOf e).length
        · simp only [hjL, ↓reduceDIte] at hij
          exact (huv_ne (Sum.inl.inj hij)).elim
        · simp only [hjL, ↓reduceDIte] at hij
          exact nomatch hij
    · simp only [hi0, ↓reduceDIte] at hij
      by_cases hiL : i.1 + 1 = (cOf e).length
      · simp only [hiL, ↓reduceDIte] at hij
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte] at hij
          exact (huv_ne (Sum.inl.inj hij).symm).elim
        · simp only [hj0, ↓reduceDIte] at hij
          by_cases hjL : j.1 + 1 = (cOf e).length
          · exact Fin.ext (by omega)
          · simp only [hjL, ↓reduceDIte] at hij
            exact nomatch hij
      · simp only [hiL, ↓reduceDIte] at hij
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte] at hij
          exact nomatch hij
        · simp only [hj0, ↓reduceDIte] at hij
          by_cases hjL : j.1 + 1 = (cOf e).length
          · simp only [hjL, ↓reduceDIte] at hij
            exact nomatch hij
          · simp only [hjL, ↓reduceDIte] at hij
            have h1 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hij)).2
            have h2 := congrArg Fin.val h1
            dsimp only at h2
            exact Fin.ext (by omega)
  let cNew : G.edgeFinset → List (Fin 2 → ℝ) := fun e ↦ List.ofFn (fun k ↦ pts' (nodeIdx e k))
  let D' : PLDrawing G := {
    pos := fun v ↦ pts' (Sum.inl v)
    chain := fun u v h ↦
      if eV u < eV v then cNew ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩
      else (cNew ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩).reverse
    chain_length := fun u v h ↦ by
      split_ifs <;> simp only [cNew, List.length_reverse, List.length_ofFn]
      · exact D.chain_length (hspec ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩).2.1
      · exact D.chain_length (hspec ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩).2.1
    chain_head := fun u v h ↦ by
      let e : G.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩
      have hlen : 2 ≤ (cOf e).length := D.chain_length (hspec e).2.1
      split_ifs with hlt
      · obtain ⟨hu, _⟩ := hcanon_uniq e u v rfl hlt
        change (cNew e).head? = _
        rw [show cNew e = List.ofFn (fun k ↦ pts' (nodeIdx e k)) from rfl,
          head?_ofFn_pos (by omega)]
        simp [nodeIdx, hu]
      · have hgt : eV v < eV u := lt_of_le_of_ne (not_lt.mp hlt) (eV.injective.ne h.ne.symm)
        obtain ⟨_, hv⟩ := hcanon_uniq e v u Sym2.eq_swap hgt
        change (cNew e).reverse.head? = _
        rw [List.head?_reverse, show cNew e = List.ofFn (fun k ↦ pts' (nodeIdx e k)) from rfl,
          getLast?_ofFn_pos (by omega)]
        simp [nodeIdx, show (cOf e).length - 1 ≠ 0 by omega,
          show (cOf e).length - 1 + 1 = (cOf e).length by omega, hv]
    chain_last := fun u v h ↦ by
      let e : G.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩
      have hlen : 2 ≤ (cOf e).length := D.chain_length (hspec e).2.1
      split_ifs with hlt
      · obtain ⟨_, hv⟩ := hcanon_uniq e u v rfl hlt
        change (cNew e).getLast? = _
        rw [show cNew e = List.ofFn (fun k ↦ pts' (nodeIdx e k)) from rfl,
          getLast?_ofFn_pos (by omega)]
        simp [nodeIdx, show (cOf e).length - 1 ≠ 0 by omega,
          show (cOf e).length - 1 + 1 = (cOf e).length by omega, hv]
      · have hgt : eV v < eV u := lt_of_le_of_ne (not_lt.mp hlt) (eV.injective.ne h.ne.symm)
        obtain ⟨hu, _⟩ := hcanon_uniq e v u Sym2.eq_swap hgt
        change (cNew e).reverse.getLast? = _
        rw [List.getLast?_reverse, show cNew e = List.ofFn (fun k ↦ pts' (nodeIdx e k)) from rfl,
          head?_ofFn_pos (by omega)]
        simp [nodeIdx, hu]
    chain_symm := fun u v h ↦ by
      have heq : (⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr h.symm⟩ : G.edgeFinset) =
          ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩ := Subtype.ext Sym2.eq_swap
      by_cases h1 : eV v < eV u <;> by_cases h2 : eV u < eV v
      · exact (lt_asymm h1 h2).elim
      · simp [h1, h2, heq]
      · simp [h1, h2, heq]
      · exact (h.ne (eV.injective (le_antisymm (not_lt.mp h1) (not_lt.mp h2)))).elim
  }
  let S : Finset (Fin 2 → ℝ) := Finset.univ.image pts'
  have hD'_good : GoodGPPL D' S := {
    gp := by
      intro x hx y hy z hz hxy hyz hxz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact hpts'_gp.2 i j k (fun h ↦ hxy (congrArg _ h)) (fun h ↦ hyz (congrArg _ h))
        (fun h ↦ hxz (congrArg _ h))
    inj := fun u v huv ↦ Sum.inl.inj (hpts'_gp.1 huv)
    chain_ok := fun u v h ↦ by
      let e : G.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩
      have hnd_new : (cNew e).Nodup :=
        List.nodup_ofFn.mpr (hpts'_gp.1.comp (hnode_inj e))
      have hsub_new : ∀ x ∈ cNew e, x ∈ S := fun x hx ↦ by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
        exact Finset.mem_image_of_mem pts' (Finset.mem_univ _)
      dsimp only [D']
      split_ifs
      · exact ⟨hnd_new, hsub_new⟩
      · exact ⟨List.nodup_reverse.mpr hnd_new, fun x hx ↦ hsub_new x (List.mem_reverse.mp hx)⟩
    disj_chain := fun u₁ v₁ u₂ v₂ h₁ h₂ hd x hx₁ hx₂ ↦ by
      let e₁ : G.edgeFinset := ⟨s(u₁, v₁), SimpleGraph.mem_edgeFinset.mpr h₁⟩
      let e₂ : G.edgeFinset := ⟨s(u₂, v₂), SimpleGraph.mem_edgeFinset.mpr h₂⟩
      have hx₁' : x ∈ cNew e₁ := by
        dsimp only [D'] at hx₁; split_ifs at hx₁
        · exact hx₁
        · exact List.mem_reverse.mp hx₁
      have hx₂' : x ∈ cNew e₂ := by
        dsimp only [D'] at hx₂; split_ifs at hx₂
        · exact hx₂
        · exact List.mem_reverse.mp hx₂
      obtain ⟨k₁, hk₁⟩ := List.mem_ofFn.mp hx₁'
      obtain ⟨k₂, hk₂⟩ := List.mem_ofFn.mp hx₂'
      have hidx : nodeIdx e₁ k₁ = nodeIdx e₂ k₂ := hpts'_gp.1 (hk₁.trans hk₂.symm)
      have hne_e : e₁ ≠ e₂ := fun heq ↦ by
        have hval : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val heq
        exact hd u₁ ⟨Sym2.mem_mk_left u₁ v₁, hval ▸ Sym2.mem_mk_left u₁ v₁⟩
      dsimp only [nodeIdx] at hidx
      split_ifs at hidx
      all_goals
        first
        | (have hvw := Sum.inl.inj hidx
           have hm1 : uOf e₁ ∈ e₁.1 := (hspec e₁).1 ▸ Sym2.mem_mk_left _ _
           have hm2 : vOf e₁ ∈ e₁.1 := (hspec e₁).1 ▸ Sym2.mem_mk_right _ _
           have hn1 : uOf e₂ ∈ e₂.1 := (hspec e₂).1 ▸ Sym2.mem_mk_left _ _
           have hn2 : vOf e₂ ∈ e₂.1 := (hspec e₂).1 ▸ Sym2.mem_mk_right _ _
           first
           | exact hd (uOf e₁) ⟨hm1, hvw ▸ hn1⟩
           | exact hd (uOf e₁) ⟨hm1, hvw ▸ hn2⟩
           | exact hd (vOf e₁) ⟨hm2, hvw ▸ hn1⟩
           | exact hd (vOf e₁) ⟨hm2, hvw ▸ hn2⟩)
        | exact hne_e (Sigma.mk.inj_iff.mp (Sum.inr.inj hidx)).1
  }
  have hvk_zero : vanKampenPL D' = 0 := by
    unfold vanKampenPL
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨e₁, he₁, e₂, he₂, hd, rfl⟩ := mem_disjEdgePairs.mp hq
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have h₁ : G.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp he₁
    have h₂ : G.Adj u₂ v₂ := SimpleGraph.mem_edgeFinset.mp he₂
    simp only [pairCrossParity, Sym2.lift_mk, edgeCrossParity_mk,
      pairChain_of_adj D' h₁, pairChain_of_adj D' h₂]
    let e₁' : G.edgeFinset := ⟨s(u₁, v₁), he₁⟩
    let e₂' : G.edgeFinset := ⟨s(u₂, v₂), he₂⟩
    have hch1 : chainCrossParity (D'.chain h₁) (D'.chain h₂) =
        chainCrossParity (cNew e₁') (cNew e₂') := by
      dsimp only [D']
      split_ifs
      · rfl
      · exact chainCrossParity_reverse_right _ _
      · exact chainCrossParity_reverse_left _ _
      · rw [chainCrossParity_reverse_left, chainCrossParity_reverse_right]
    rw [hch1]
    have hno_cross : ∀ s ∈ plSegs (cNew e₁'), ∀ t ∈ plSegs (cNew e₂'),
        ¬ SegCrosses s.1 s.2 t.1 t.2 := by
      intro s hs t ht
      obtain ⟨i, hi, rfl⟩ := plSegs_ofFn_mem _ hs
      obtain ⟨j, hj, rfl⟩ := plSegs_ofFn_mem _ ht
      have hsi : (origPts (nodeIdx e₁' ⟨i, by omega⟩),
          origPts (nodeIdx e₁' ⟨i + 1, hi⟩)) ∈ plSegs (cOf e₁') := by
        rw [hnode_orig, hnode_orig]
        simpa [List.ofFn_getElem] using
          mem_plSegs_ofFn (fun k : Fin (cOf e₁').length ↦ (cOf e₁')[k.1]'k.2) hi
      have htj : (origPts (nodeIdx e₂' ⟨j, by omega⟩),
          origPts (nodeIdx e₂' ⟨j + 1, hj⟩)) ∈ plSegs (cOf e₂') := by
        rw [hnode_orig, hnode_orig]
        simpa [List.ofFn_getElem] using
          mem_plSegs_ofFn (fun k : Fin (cOf e₂').length ↦ (cOf e₂')[k.1]'k.2) hj
      refine not_segCrosses_of_perturb (fun x hx y hy ↦ hδ_sep e₁' e₂' hd x
        ((mem_plTrace_iff_exists_plSegs _ _).mpr ⟨_, hsi, hx⟩) y
        ((mem_plTrace_iff_exists_plSegs _ _).mpr ⟨_, htj, hy⟩))
        (hpts'_dist _) (hpts'_dist _) (hpts'_dist _) (hpts'_dist _)
    rw [chainCrossParity_eq]
    have hlist0 : ∀ l : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
        (∀ s ∈ l, ∀ t ∈ plSegs (cNew e₂'), ¬ SegCrosses s.1 s.2 t.1 t.2) →
        (l.map fun s ↦ listSegCrossParity s (plSegs (cNew e₂'))).sum = 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons s l ih =>
        have hs0 : ∀ ts : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
            (∀ t ∈ ts, ¬ SegCrosses s.1 s.2 t.1 t.2) → listSegCrossParity s ts = 0 := by
          intro ts hts; induction ts with
          | nil => rfl
          | cons t ts iht =>
            simp only [listSegCrossParity_cons, zmod2Ind_neg (hts t List.mem_cons_self),
              iht (fun t' ht' ↦ hts t' (List.mem_cons_of_mem _ ht')), zero_add]
        simp only [List.map_cons, List.sum_cons,
          hs0 _ (hl s List.mem_cons_self),
          ih (fun s' hs' ↦ hl s' (List.mem_cons_of_mem _ hs')), zero_add]
    exact hlist0 _ hno_cross
  have hgp_D' : IsGeneralPosition D'.pos :=
    ⟨hD'_good.inj, fun i j k hij hjk hik ↦
      hpts'_gp.2 (Sum.inl i) (Sum.inl j) (Sum.inl k)
        (fun h ↦ hij (Sum.inl.inj h))
        (fun h ↦ hjk (Sum.inl.inj h))
        (fun h ↦ hik (Sum.inl.inj h))⟩
  have h0 : vanKampenSL G pos₀ = 0 := by
    rw [vanKampenSL_eq_of_isGeneralPosition heven hpos₀ hgp_D',
      ← vanKampenPL_eq_vanKampenSL heven S D' hD'_good, hvk_zero]
  exact hvk h0

/-! #### Parabola Crossing-Pair Criterion -/

private def decidablePairCrossAux {V : Type*} (f : V → ℕ) (e₁ e₂ : Sym2 V) : ZMod 2 :=
  e₁.lift ⟨fun a b ↦ e₂.lift ⟨fun c d ↦
      if natInterleave (f a) (f b) (f c) (f d) then 1 else 0,
    fun c d ↦ by dsimp only; simp [natInterleave_comm_right]⟩,
    fun a b ↦ by
      induction e₂ using Sym2.ind with | _ c d =>
      dsimp only; simp [natInterleave_comm_left]⟩

private lemma decidablePairCrossAux_symm {V : Type*} (f : V → ℕ) (e₁ e₂ : Sym2 V) :
    decidablePairCrossAux f e₁ e₂ = decidablePairCrossAux f e₂ e₁ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [decidablePairCrossAux, Sym2.lift_mk, natInterleave_symm]

private def decidablePairCross {V : Type*} (f : V → ℕ) (q : Sym2 (Sym2 V)) : ZMod 2 :=
  q.lift ⟨decidablePairCrossAux f, decidablePairCrossAux_symm f⟩

private lemma vanKampenSL_parabola_nat_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (hf : Function.Injective f) :
    vanKampenSL G (fun v ↦ parabolaPt (f v : ℝ)) =
      ∑ q ∈ disjEdgePairs G, decidablePairCross f q := by
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨e₁, he₁, e₂, he₂, _, rfl⟩ := mem_disjEdgePairs.mp hq
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he₁
  have hcd : G.Adj c d := SimpleGraph.mem_edgeFinset.mp he₂
  simp only [pairCrossParity, Sym2.lift_mk, edgeCrossParity_straightLine _ hab hcd,
    decidablePairCross, decidablePairCrossAux]
  exact zmod2Ind_segCrosses_parabola_nat (hf.ne hab.ne) (hf.ne hcd.ne)

/-- Unordered pairs of vertex-disjoint edges of `G` whose vertex labels under `f` interleave. -/
def parabolaCrossPairs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) : Finset (Sym2 (Sym2 V)) :=
  (disjEdgePairs G).filter fun q ↦ decidablePairCross f q = 1

/-- Membership characterization for `parabolaCrossPairs`. -/
theorem mem_parabolaCrossPairs {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {q : Sym2 (Sym2 V)} :
    q ∈ parabolaCrossPairs G f ↔
      ∃ a b c d : V, G.Adj a b ∧ G.Adj c d ∧
        (∀ w : V, ¬ (w ∈ s(a, b) ∧ w ∈ s(c, d))) ∧
        natInterleave (f a) (f b) (f c) (f d) = true ∧
        s(s(a, b), s(c, d)) = q := by
  simp only [parabolaCrossPairs, Finset.mem_filter, mem_disjEdgePairs]
  constructor
  · rintro ⟨⟨e₁, he₁, e₂, he₂, hd, rfl⟩, h1⟩
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    refine ⟨a, b, c, d, SimpleGraph.mem_edgeFinset.mp he₁,
      SimpleGraph.mem_edgeFinset.mp he₂, hd, ?_, rfl⟩
    simp only [decidablePairCross, decidablePairCrossAux, Sym2.lift_mk] at h1
    by_contra hf; simp [hf] at h1
  · rintro ⟨a, b, c, d, hab, hcd, hd, hint, rfl⟩
    refine ⟨⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, s(c, d),
      SimpleGraph.mem_edgeFinset.mpr hcd, hd, rfl⟩, ?_⟩
    simp [decidablePairCross, decidablePairCrossAux, hint]

/-- **Van Kampen parabola obstruction**: if every vertex disjoint from an edge of `G` has even
degree outside that edge and `parabolaCrossPairs G f` has odd cardinality for an injective vertex
labeling `f : V → ℕ`, then `G` admits no piecewise-linear drawing with disjoint non-incident
edges. -/
theorem not_plDisjointNonIncident_of_odd_parabolaCrossPairs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (heven : ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v →
      Even (G.neighborFinset w \ {u, v}).card)
    {f : V → ℕ} (hf : Function.Injective f)
    (hodd : Odd (parabolaCrossPairs G f).card)
    (D : PLDrawing G) : ¬ D.DisjointNonIncident := by
  have hsum : ∑ q ∈ disjEdgePairs G, decidablePairCross f q =
      ((parabolaCrossPairs G f).card : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (disjEdgePairs G)
      (fun q ↦ decidablePairCross f q = 1)]
    have h0 : ∑ q ∈ (disjEdgePairs G).filter (fun q ↦ ¬ decidablePairCross f q = 1),
        decidablePairCross f q = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hne : decidablePairCross f q ≠ 1 := (Finset.mem_filter.mp hq).2
      induction q using Sym2.ind with | _ e₁ e₂ =>
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      simp only [decidablePairCross, decidablePairCrossAux, Sym2.lift_mk] at hne ⊢
      split_ifs at hne ⊢ <;> tauto
    rw [h0, add_zero, Finset.sum_congr rfl (fun q hq ↦ (Finset.mem_filter.mp hq).2),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hvk : vanKampenSL G (fun v ↦ parabolaPt (f v : ℝ)) ≠ 0 := by
    rw [vanKampenSL_parabola_nat_eq G f hf, hsum]
    rcases hodd with ⟨k, hk⟩
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
    exact one_ne_zero
  exact not_plDisjointNonIncident_of_vanKampenSL_ne_zero heven
    (isGeneralPosition_parabola_nat f hf) hvk D

/-- Chain of a restricted piecewise-linear drawing coincides with the ambient chain. -/
@[simp]
theorem PLDrawing.mono_chain {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (D : PLDrawing G)
    {u v : V} (h : H.Adj u v) : (D.mono hle).chain h = D.chain (hle h) := rfl

/-- Chain of an induced piecewise-linear drawing coincides with the ambient chain. -/
@[simp]
theorem PLDrawing.induce_chain {V : Type*} {G : SimpleGraph V} (D : PLDrawing G) (s : Set V)
    {u v : s} (h : (G.induce s).Adj u v) : (D.induce s).chain h = D.chain h := rfl

end PLDrawings

end PaperLib.PlanarIncidence
