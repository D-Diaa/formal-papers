module

public import Mathlib.Order.Interval.Set.OrdConnected
public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth
import Mathlib.Tactic.FinCases

/-!
# Convex Bipartite Twin-Width and Sharp Comparison with Ordinary Twin-Width

This module develops ordered bipartite divisions and *convex twin-width*
(`PaperLib.SimpleGraph.ColoredBipartiteGraph.convexTwinWidth`) of finite colored bipartite graphs
equipped with preorders on their vertex parts, proving under standard Lean axioms the sharp
two-sided
comparison $\mathrm{tww}(G) \le \mathrm{ctww}(G, \le) \le \mathrm{tww}(G) + 2$
together with the $2K_2$ counterexample refuting $\mathrm{tww}(G) + 1$.

## Main definitions

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsConvexDivision`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.quotientGraph`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.liftDivision`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.divisionWidth`: convex bipartite divisions, bipartite
  quotient graphs, and their mixed-degree quotient width.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsBipartiteContractionStep`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsBipartiteContractionChain`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsConvexContractionSeq`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.convexSeqWidth`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.HasConvexTwinWidthLe`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.convexTwinWidth`: convex bipartite contraction
  sequences and the convex twin-width invariant.
* `PaperLib.SimpleGraph.matchingTwoBipartite`: the 2-edge matching $2K_2$ on `Fin 2` and `Fin 2`.

## Main results

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.hasTwinWidthLe_of_hasConvexTwinWidthLe`: for every
  finite colored bipartite graph `G` and preorders on `X, Y`,
  `G.HasConvexTwinWidthLe d → HasTwinWidthLe G.toSimpleGraph d`.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.exists_linearOrder_hasConvexTwinWidthLe_add_two`: for
  every finite colored bipartite graph `G` with `HasTwinWidthLe G.toSimpleGraph d`, there exist
  linear orders on `X` and `Y` under which `G.HasConvexTwinWidthLe (d + 2)`.
* `PaperLib.SimpleGraph.twinWidth_matchingTwoBipartite_eq_zero`,
  `PaperLib.SimpleGraph.not_exists_linearOrder_hasConvexTwinWidthLe_one_matchingTwo`:
  $\mathrm{tww}(2K_2) = 0$, whereas $\mathrm{ctww}(2K_2) \ge 2$ for all linear orders
  on `Fin 2` and `Fin 2`.

## References

* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width",
  in *Proc. 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29,
  `doi:10.1145/3531130.3533345`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

namespace ColoredBipartiteGraph

section ConvexTwinWidth

variable {X Y : Type*}

/-- A pair `(PX, PY)` is a *convex division* of an ordered bipartite graph on `(X, Y)` if `PX` is a
partition of `X` into order-convex subsets and `PY` is a partition of `Y` into order-convex
subsets. -/
@[expose]
def IsConvexDivision [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Preorder X] [Preorder Y] (D : Finset (Finset X) × Finset (Finset Y)) : Prop :=
  _root_.SimpleGraph.IsFinsetPartition D.1 ∧
    _root_.SimpleGraph.IsFinsetPartition D.2 ∧
    (∀ A ∈ D.1, Set.OrdConnected (A : Set X)) ∧
    (∀ B ∈ D.2, Set.OrdConnected (B : Set Y))

/-- Lift a bipartite division `(PX, PY)` to a vertex partition of `X ⊕ Y`. -/
@[expose]
def liftDivision [DecidableEq X] [DecidableEq Y]
    (D : Finset (Finset X) × Finset (Finset Y)) : Finset (Finset (X ⊕ Y)) :=
  D.1.image (fun A ↦ A.image Sum.inl) ∪ D.2.image (fun B ↦ B.image Sum.inr)

/-- Membership characterization for `liftDivision D`. -/
theorem mem_liftDivision_iff [DecidableEq X] [DecidableEq Y]
    {D : Finset (Finset X) × Finset (Finset Y)} {W : Finset (X ⊕ Y)} :
    W ∈ liftDivision D ↔
      (∃ A ∈ D.1, A.image Sum.inl = W) ∨ (∃ B ∈ D.2, B.image Sum.inr = W) := by
  simp [liftDivision]

/-- Quotient colored bipartite graph $G / \mathcal{D}$ on parts `(DX, DY)`, in which `A : DX` and
`B : DY` are adjacent if and only if some `x ∈ A` and `y ∈ B` satisfy `G.Adj x y`. -/
@[expose]
def quotientGraph (G : ColoredBipartiteGraph X Y)
    (DX : Finset (Finset X)) (DY : Finset (Finset Y)) :
    ColoredBipartiteGraph DX DY where
  edges := {AB | ∃ x ∈ AB.1.1, ∃ y ∈ AB.2.1, G.Adj x y}

/-- Mixed-degree width of a bipartite division `D = (PX, PY)` in `G : ColoredBipartiteGraph X Y`:
the maximum mixed degree of `G.toSimpleGraph` on `liftDivision D`. -/
@[expose]
noncomputable def divisionWidth [DecidableEq X] [DecidableEq Y]
    (G : ColoredBipartiteGraph X Y) (D : Finset (Finset X) × Finset (Finset Y)) : ℕ :=
  G.toSimpleGraph.partitionWidth (liftDivision D)

/-- Upper-bound characterization of `divisionWidth` via per-part mixed degrees in `liftDivision`. -/
theorem divisionWidth_le_iff [DecidableEq X] [DecidableEq Y]
    {G : ColoredBipartiteGraph X Y} {D : Finset (Finset X) × Finset (Finset Y)} {d : ℕ} :
    G.divisionWidth D ≤ d ↔
      ∀ W ∈ liftDivision D, G.toSimpleGraph.partitionMixedDegree (liftDivision D) W ≤ d :=
  _root_.SimpleGraph.partitionWidth_le_iff G.toSimpleGraph

/-- Single contraction step on bipartite divisions: merging either two parts in `PX` or two parts
in `PY`. -/
@[expose]
def IsBipartiteContractionStep [DecidableEq X] [DecidableEq Y]
    (D D' : Finset (Finset X) × Finset (Finset Y)) : Prop :=
  (_root_.SimpleGraph.IsContractionStep D.1 D'.1 ∧ D'.2 = D.2) ∨
    (D'.1 = D.1 ∧ _root_.SimpleGraph.IsContractionStep D.2 D'.2)

/-- Chain of single bipartite contraction steps. -/
@[expose]
def IsBipartiteContractionChain [DecidableEq X] [DecidableEq Y] :
    List (Finset (Finset X) × Finset (Finset Y)) → Prop
  | [] => True
  | [_] => True
  | D :: D' :: rest => IsBipartiteContractionStep D D' ∧ IsBipartiteContractionChain (D' :: rest)

@[simp]
theorem isBipartiteContractionChain_nil [DecidableEq X] [DecidableEq Y] :
    IsBipartiteContractionChain ([] : List (Finset (Finset X) × Finset (Finset Y))) := trivial

@[simp]
theorem isBipartiteContractionChain_singleton [DecidableEq X] [DecidableEq Y]
    (D : Finset (Finset X) × Finset (Finset Y)) :
    IsBipartiteContractionChain [D] := trivial

/-- A *convex contraction sequence* of an ordered bipartite graph on `(X, Y)` starts at the
singleton division, advances by single merges of convex parts within `X` or within `Y`, maintains
convex divisions throughout, and terminates once each side has at most one part. -/
@[expose]
def IsConvexContractionSeq [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Preorder X] [Preorder Y]
    (seq : List (Finset (Finset X) × Finset (Finset Y))) : Prop :=
  ∃ (h0 : seq ≠ []),
    seq.head h0 =
      (Finset.univ.image (fun x : X ↦ ({x} : Finset X)),
        Finset.univ.image (fun y : Y ↦ ({y} : Finset Y))) ∧
    (∀ D ∈ seq, IsConvexDivision D) ∧
    IsBipartiteContractionChain seq ∧
    (∀ D ∈ seq.getLast?, D.1.card ≤ 1 ∧ D.2.card ≤ 1)

/-- Maximum division width along a sequence of bipartite divisions. -/
@[expose]
noncomputable def convexSeqWidth [DecidableEq X] [DecidableEq Y]
    (G : ColoredBipartiteGraph X Y)
    (seq : List (Finset (Finset X) × Finset (Finset Y))) : ℕ :=
  seq.foldr (fun D acc ↦ max (G.divisionWidth D) acc) 0

@[simp]
theorem convexSeqWidth_nil [DecidableEq X] [DecidableEq Y] (G : ColoredBipartiteGraph X Y) :
    G.convexSeqWidth [] = 0 := rfl

@[simp]
theorem convexSeqWidth_cons [DecidableEq X] [DecidableEq Y] (G : ColoredBipartiteGraph X Y)
    (D : Finset (Finset X) × Finset (Finset Y))
    (rest : List (Finset (Finset X) × Finset (Finset Y))) :
    G.convexSeqWidth (D :: rest) = max (G.divisionWidth D) (G.convexSeqWidth rest) := rfl

/-- `G.convexSeqWidth seq ≤ d` iff every division `D ∈ seq` has `G.divisionWidth D ≤ d`. -/
theorem convexSeqWidth_le_iff [DecidableEq X] [DecidableEq Y]
    {G : ColoredBipartiteGraph X Y}
    {seq : List (Finset (Finset X) × Finset (Finset Y))} {d : ℕ} :
    G.convexSeqWidth seq ≤ d ↔ ∀ D ∈ seq, G.divisionWidth D ≤ d := by
  induction seq with
  | nil => simp [convexSeqWidth]
  | cons D rest ih =>
    simp only [convexSeqWidth, List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

/-- `G.HasConvexTwinWidthLe d` holds if `(X, Y)` admits a convex bipartite contraction sequence of
width at most `d` with respect to the given preorders on `X` and `Y`. -/
@[expose]
def HasConvexTwinWidthLe [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Preorder X] [Preorder Y] (G : ColoredBipartiteGraph X Y) (d : ℕ) : Prop :=
  ∃ seq : List (Finset (Finset X) × Finset (Finset Y)),
    IsConvexContractionSeq seq ∧ G.convexSeqWidth seq ≤ d

/-- The *convex twin-width* `G.convexTwinWidth` of a finite ordered bipartite graph `G`. -/
noncomputable def convexTwinWidth [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Preorder X] [Preorder Y] (G : ColoredBipartiteGraph X Y) : ℕ :=
  sInf {d : ℕ | G.HasConvexTwinWidthLe d}

private lemma isFinsetPartition_liftDivision [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {D : Finset (Finset X) × Finset (Finset Y)}
    (h1 : _root_.SimpleGraph.IsFinsetPartition D.1)
    (h2 : _root_.SimpleGraph.IsFinsetPartition D.2) :
    _root_.SimpleGraph.IsFinsetPartition (liftDivision D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZ
    rcases Finset.mem_union.mp hZ with hZX | hZY
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hZX
      exact (h1.1 A hA).image Sum.inl
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hZY
      exact (h2.1 B hB).image Sum.inr
  · intro Z₁ hZ₁ Z₂ hZ₂ hne
    change Disjoint Z₁ Z₂
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_union.mp hZ₁ with h1X | h1Y <;>
      rcases Finset.mem_union.mp hZ₂ with h2X | h2Y
    · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h1X
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h2X
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hw₂
      cases Sum.inl.inj heq
      exact Finset.disjoint_left.mp (h1.2.1 hA₁ hA₂ fun h ↦ hne (h ▸ rfl)) hx₁ hx₂
    · obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp h1X
      obtain ⟨B₂, _, rfl⟩ := Finset.mem_image.mp h2Y
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hw₂; cases heq
    · obtain ⟨B₁, _, rfl⟩ := Finset.mem_image.mp h1Y
      obtain ⟨A₂, _, rfl⟩ := Finset.mem_image.mp h2X
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨x, _, heq⟩ := Finset.mem_image.mp hw₂; cases heq
    · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp h1Y
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp h2Y
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hw₂
      cases Sum.inr.inj heq
      exact Finset.disjoint_left.mp (h2.2.1 hB₁ hB₂ fun h ↦ hne (h ▸ rfl)) hy₁ hy₂
  · ext w
    simp only [liftDivision, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, id_eq,
      Finset.mem_univ, iff_true]
    rcases w with x | y
    · obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp (h1.2.2 ▸ Finset.mem_univ x)
      exact ⟨A.image Sum.inl, Or.inl ⟨A, hA, rfl⟩, Finset.mem_image_of_mem _ hxA⟩
    · obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp (h2.2.2 ▸ Finset.mem_univ y)
      exact ⟨B.image Sum.inr, Or.inr ⟨B, hB, rfl⟩, Finset.mem_image_of_mem _ hyB⟩

private lemma isContractionStep_liftDivision_of_nonempty [DecidableEq X] [DecidableEq Y]
    {D D' : Finset (Finset X) × Finset (Finset Y)}
    (hXne : ∀ A ∈ D.1, A.Nonempty)
    (hstep : IsBipartiteContractionStep D D') :
    _root_.SimpleGraph.IsContractionStep (liftDivision D) (liftDivision D') := by
  have hinjX : Function.Injective (fun A : Finset X ↦ A.image (Sum.inl : X → X ⊕ Y)) := by
    intro A₁ A₂ h; ext x
    simpa [Sum.inl_injective.eq_iff] using Finset.ext_iff.mp h (Sum.inl x)
  have hinjY : Function.Injective (fun B : Finset Y ↦ B.image (Sum.inr : Y → X ⊕ Y)) := by
    intro B₁ B₂ h; ext y
    simpa [Sum.inr_injective.eq_iff] using Finset.ext_iff.mp h (Sum.inr y)
  have hnoXY : ∀ (A : Finset X) (B : Finset Y), A.Nonempty →
      A.image Sum.inl ≠ B.image Sum.inr := by
    rintro A B ⟨x, hx⟩ h
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem _ hx)
    cases heq
  rcases hstep with ⟨⟨A₁, hA₁, A₂, hA₂, hne, hmem⟩, hYeq⟩ | ⟨hXeq, ⟨B₁, hB₁, B₂, hB₂, hne, hmem⟩⟩
  · refine ⟨A₁.image Sum.inl, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA₁),
      A₂.image Sum.inl, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA₂),
      hinjX.ne hne, fun Z ↦ ?_⟩
    simp only [liftDivision, hYeq, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
      · rw [hmem] at hA
        rcases hA with rfl | ⟨hAP, hA1, hA2⟩
        · exact Or.inl (Finset.image_union _ _)
        · exact Or.inr ⟨Or.inl ⟨A, hAP, rfl⟩, hinjX.ne hA1, hinjX.ne hA2⟩
      · exact Or.inr ⟨Or.inr ⟨B, hB, rfl⟩, (hnoXY A₁ B (hXne A₁ hA₁)).symm,
          (hnoXY A₂ B (hXne A₂ hA₂)).symm⟩
    · rintro (rfl | ⟨⟨A, hAP, rfl⟩ | ⟨B, hBP, rfl⟩, hZ1, hZ2⟩)
      · exact Or.inl ⟨A₁ ∪ A₂, (hmem _).mpr (Or.inl rfl), Finset.image_union _ _⟩
      · exact Or.inl ⟨A, (hmem _).mpr (Or.inr ⟨hAP, fun h ↦ hZ1 (h ▸ rfl),
          fun h ↦ hZ2 (h ▸ rfl)⟩), rfl⟩
      · exact Or.inr ⟨B, hBP, rfl⟩
  · refine ⟨B₁.image Sum.inr, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hB₁),
      B₂.image Sum.inr, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hB₂),
      hinjY.ne hne, fun Z ↦ ?_⟩
    simp only [liftDivision, hXeq, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
      · exact Or.inr ⟨Or.inl ⟨A, hA, rfl⟩, hnoXY A B₁ (hXne A hA), hnoXY A B₂ (hXne A hA)⟩
      · rw [hmem] at hB
        rcases hB with rfl | ⟨hBP, hB1, hB2⟩
        · exact Or.inl (Finset.image_union _ _)
        · exact Or.inr ⟨Or.inr ⟨B, hBP, rfl⟩, hinjY.ne hB1, hinjY.ne hB2⟩
    · rintro (rfl | ⟨⟨A, hAP, rfl⟩ | ⟨B, hBP, rfl⟩, hZ1, hZ2⟩)
      · exact Or.inr ⟨B₁ ∪ B₂, (hmem _).mpr (Or.inl rfl), Finset.image_union _ _⟩
      · exact Or.inl ⟨A, hAP, rfl⟩
      · exact Or.inr ⟨B, (hmem _).mpr (Or.inr ⟨hBP, fun h ↦ hZ1 (h ▸ rfl),
          fun h ↦ hZ2 (h ▸ rfl)⟩), rfl⟩

private lemma getLast?_eq_some_getLast {α : Type*} :
    ∀ (l : List α) (h : l ≠ []), l.getLast? = some (l.getLast h)
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b :: rest, _ => getLast?_eq_some_getLast (b :: rest) (List.cons_ne_nil _ _)

private lemma head_append_eq {α : Type*} :
    ∀ (l₁ l₂ : List α) (h₁ : l₁ ≠ []), (l₁ ++ l₂).head (by simp [h₁]) = l₁.head h₁
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

/-- Every graph's ordinary twin-width is bounded above by its convex twin-width with respect to
any preorders on `X` and `Y`. -/
theorem hasTwinWidthLe_of_hasConvexTwinWidthLe [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Preorder X] [Preorder Y]
    {G : ColoredBipartiteGraph X Y} {d : ℕ} (h : G.HasConvexTwinWidthLe d) :
    _root_.SimpleGraph.HasTwinWidthLe G.toSimpleGraph d := by
  obtain ⟨seq, ⟨h0, hhead, hdiv, hchain, hlast⟩, hw⟩ := h
  let lseq := seq.map liftDivision
  have hl0 : lseq ≠ [] := fun hc ↦ h0 (List.map_eq_nil_iff.mp hc)
  have hpart : ∀ P ∈ lseq, _root_.SimpleGraph.IsFinsetPartition P := by
    intro P hP
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hP
    exact isFinsetPartition_liftDivision (hdiv D hD).1 (hdiv D hD).2.1
  let rec hchain_lift : ∀ l : List (Finset (Finset X) × Finset (Finset Y)),
      (∀ D ∈ l, IsConvexDivision D) → IsBipartiteContractionChain l →
      _root_.SimpleGraph.IsContractionChain (l.map liftDivision)
    | [], _, _ => trivial
    | [_], _, _ => trivial
    | D :: D' :: rest, hd, hc =>
      ⟨isContractionStep_liftDivision_of_nonempty (hd D (by simp)).1.1 hc.1,
        hchain_lift (D' :: rest) (fun E hE ↦ hd E (List.mem_cons_of_mem _ hE)) hc.2⟩
  have hlhead : lseq.head hl0 = Finset.univ.image (fun v : X ⊕ Y ↦ ({v} : Finset (X ⊕ Y))) := by
    obtain ⟨D, rest, rfl⟩ : ∃ D rest, seq = D :: rest :=
      match seq with | [] => absurd rfl h0 | D :: rest => ⟨D, rest, rfl⟩
    rw [List.head_cons] at hhead
    simp only [lseq, List.map_cons, List.head_cons, hhead, liftDivision]
    ext Z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl x, by simp⟩
      · exact ⟨Sum.inr y, by simp⟩
    · rintro ⟨x | y, rfl⟩
      · exact Or.inl ⟨{x}, ⟨x, rfl⟩, by simp⟩
      · exact Or.inr ⟨{y}, ⟨y, rfl⟩, by simp⟩
  let P_end : Finset (Finset (X ⊕ Y)) := lseq.getLast hl0
  have hPend_part : _root_.SimpleGraph.IsFinsetPartition P_end :=
    hpart P_end (List.getLast_mem hl0)
  have hPend_card : P_end.card ≤ 2 := by
    have hmem : P_end ∈ lseq.getLast? := by simp [P_end, getLast?_eq_some_getLast lseq hl0]
    rw [List.getLast?_map] at hmem
    obtain ⟨D, hD, heqD⟩ := Option.mem_map.mp hmem
    obtain ⟨hc1, hc2⟩ := hlast D hD
    rw [← heqD, liftDivision]
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (Nat.add_le_add hc1 hc2))
  by_cases hle1 : P_end.card ≤ 1
  · refine (_root_.SimpleGraph.hasTwinWidthLe_iff_of_fintype inferInstance inferInstance).mpr
      ⟨lseq, ⟨hl0, hlhead, hpart, hchain_lift seq hdiv hchain, ?_⟩, ?_⟩
    · intro Q hQ
      rw [getLast?_eq_some_getLast lseq hl0, Option.mem_def, Option.some.injEq] at hQ
      subst hQ; exact hle1
    · rw [_root_.SimpleGraph.contractionSeqWidth_le_iff]
      intro P hP
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hP
      exact (convexSeqWidth_le_iff.mp hw) D hD
  · have hcard2 : P_end.card = 2 := by omega
    obtain ⟨Z₁, Z₂, hneZ, hPend_eq⟩ := Finset.card_eq_two.mp hcard2
    let Q_final : Finset (Finset (X ⊕ Y)) := {Z₁ ∪ Z₂}
    have hstep_final : _root_.SimpleGraph.IsContractionStep P_end Q_final := by
      have hZ1 : Z₁ ∈ P_end := by simp [hPend_eq]
      have hZ2 : Z₂ ∈ P_end := by simp [hPend_eq]
      convert _root_.SimpleGraph.isContractionStep_insert_erase hZ1 hZ2 hneZ using 1
      ext W; simp [Q_final, hPend_eq, hneZ]
    have hQ_part : _root_.SimpleGraph.IsFinsetPartition Q_final :=
      (hPend_part.of_isContractionStep hstep_final).1
    have hQ_width : G.toSimpleGraph.partitionWidth Q_final = 0 := by
      rw [← Nat.le_zero, _root_.SimpleGraph.partitionWidth_le_iff]
      intro W hW; rw [Finset.mem_singleton] at hW; subst hW
      rw [_root_.SimpleGraph.partitionMixedDegree_def, Nat.le_zero, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro U hU
      rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hU
      simp only [Q_final, Finset.mem_singleton] at hU
      exact hU.2.1 hU.1
    have hchain_append : ∀ (l : List (Finset (Finset (X ⊕ Y)))) (hl : l ≠ []),
        _root_.SimpleGraph.IsContractionChain l →
        _root_.SimpleGraph.IsContractionStep (l.getLast hl) Q_final →
        _root_.SimpleGraph.IsContractionChain (l ++ [Q_final]) := by
      intro l; induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons A rest ih =>
        intro hl hc hst
        cases rest with
        | nil => simp only [List.getLast_singleton] at hst; exact ⟨hst, trivial⟩
        | cons B rest' => exact ⟨hc.1, ih (List.cons_ne_nil _ _) hc.2 (by simpa using hst)⟩
    refine (_root_.SimpleGraph.hasTwinWidthLe_iff_of_fintype inferInstance inferInstance).mpr
      ⟨lseq ++ [Q_final], ⟨by simp, ?_, ?_, hchain_append lseq hl0 (hchain_lift seq hdiv hchain)
        hstep_final, ?_⟩, ?_⟩
    · rw [head_append_eq lseq [Q_final] hl0]; exact hlhead
    · intro P hP
      rcases List.mem_append.mp hP with hPl | hPq
      · exact hpart P hPl
      · simp only [List.mem_singleton] at hPq; subst hPq; exact hQ_part
    · intro P hP
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil Q_final []),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hP
      subst hP; simp [Q_final]
    · rw [_root_.SimpleGraph.contractionSeqWidth_le_iff]
      intro P hP
      rcases List.mem_append.mp hP with hPl | hPq
      · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hPl
        exact (convexSeqWidth_le_iff.mp hw) D hD
      · simp only [List.mem_singleton] at hPq; subst hPq; simp [hQ_width]

private def IsSublistBlock {α : Type*} [DecidableEq α] (L : List (Finset α))
    (S : Finset α) : Prop :=
  ∃ pre mid suf : List (Finset α), L = pre ++ mid ++ suf ∧ mid.foldr (· ∪ ·) ∅ = S

private lemma isSublistBlock_of_mem {α : Type*} [DecidableEq α] {L : List (Finset α)}
    {S : Finset α} (hS : S ∈ L) : IsSublistBlock L S := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hS
  exact ⟨pre, [S], suf, by simp, Finset.union_empty S⟩

private lemma foldr_union_flatMap {α : Type*} [DecidableEq α] (f : Finset α → List (Finset α))
    (hf : ∀ T, (f T).foldr (· ∪ ·) ∅ = T) :
    ∀ mid : List (Finset α), (mid.flatMap f).foldr (· ∪ ·) ∅ = mid.foldr (· ∪ ·) ∅
  | [] => rfl
  | T :: rest => by
    have hfold_append : ∀ l₁ l₂ : List (Finset α),
        (l₁ ++ l₂).foldr (· ∪ ·) ∅ = l₁.foldr (· ∪ ·) ∅ ∪ l₂.foldr (· ∪ ·) ∅ := by
      intro l₁ l₂; induction l₁ with
      | nil => simp
      | cons A r ih => simp [ih, Finset.union_assoc]
    rw [List.flatMap_cons, hfold_append, hf T, foldr_union_flatMap f hf rest]
    rfl

private def IsStutteringContractionChain {α : Type*} [DecidableEq α] :
    List (Finset (Finset α)) → Prop
  | [] => True
  | [_] => True
  | P :: Q :: rest =>
      (Q = P ∨ _root_.SimpleGraph.IsContractionStep P Q) ∧
        IsStutteringContractionChain (Q :: rest)

private lemma exists_leaf_list_of_stutteringChain {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (ps : List (Finset (Finset α))) (hps : ps ≠ []),
      (∀ P ∈ ps, _root_.SimpleGraph.IsFinsetPartition P) →
      IsStutteringContractionChain ps →
      ∃ L : List (Finset α), L.Nodup ∧ L.toFinset = ps.head hps ∧
        ∀ P ∈ ps, ∀ S ∈ P, IsSublistBlock L S
  | [], hps, _, _ => absurd rfl hps
  | [P], _, _, _ =>
    ⟨P.toList, Finset.nodup_toList P, Finset.toList_toFinset P, fun Q hQ S hS ↦ by
      simp only [List.mem_singleton] at hQ; subst hQ
      exact isSublistBlock_of_mem (Finset.mem_toList.mpr hS)⟩
  | P :: Q :: rest, _, hparts, hchain => by
    obtain ⟨L_Q, hnodupQ, htoFinsetQ, hblocksQ⟩ :=
      exists_leaf_list_of_stutteringChain (Q :: rest) (List.cons_ne_nil _ _)
        (fun R hR ↦ hparts R (List.mem_cons_of_mem _ hR)) hchain.2
    rw [List.head_cons] at htoFinsetQ
    rcases hchain.1 with rfl | ⟨X₀, hX₀, Y₀, hY₀, hneXY, hmemQ⟩
    · refine ⟨L_Q, hnodupQ, htoFinsetQ, fun R hR S hS ↦ ?_⟩
      rcases List.mem_cons.mp hR with rfl | hR'
      · exact isSublistBlock_of_mem (List.mem_toFinset.mp (htoFinsetQ.symm ▸ hS))
      · exact hblocksQ R hR' S hS
    · let expand (T : Finset α) : List (Finset α) :=
        if T = X₀ ∪ Y₀ then [X₀, Y₀] else [T]
      let L_P := L_Q.flatMap expand
      have hP := hparts P List.mem_cons_self
      have hexp_union : ∀ T, (expand T).foldr (· ∪ ·) ∅ = T := by
        intro T; dsimp [expand]; split_ifs with hT
        · simp [hT]
        · simp
      have hXY_not_single : ∀ Z ∈ P, Z ≠ X₀ → Z ≠ Y₀ → Z ≠ X₀ ∪ Y₀ := by
        intro Z hZ hZX hZY heq
        obtain ⟨x, hx⟩ := hP.1 X₀ hX₀
        exact Finset.disjoint_left.mp (hP.2.1 hZ hX₀ hZX) (heq ▸ Finset.mem_union_left _ hx) hx
      have htoFinsetP : L_P.toFinset = P := by
        ext S
        simp only [L_P, List.mem_toFinset, List.mem_flatMap]
        constructor
        · rintro ⟨T, hTL, hSexp⟩
          have hTQ : T ∈ Q := htoFinsetQ ▸ List.mem_toFinset.mpr hTL
          dsimp [expand] at hSexp
          split_ifs at hSexp with hTXY
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hSexp
            rcases hSexp with rfl | rfl <;> assumption
          · rcases List.mem_singleton.mp hSexp with rfl
            rcases (hmemQ S).mp hTQ with hEq | ⟨hTP, _, _⟩
            · exact absurd hEq hTXY
            · exact hTP
        · intro hSP
          by_cases hSX : S = X₀
          · subst hSX
            exact ⟨S ∪ Y₀, List.mem_toFinset.mp (htoFinsetQ.symm ▸ (hmemQ _).mpr (Or.inl rfl)),
              by simp [expand]⟩
          · by_cases hSY : S = Y₀
            · subst hSY
              exact ⟨X₀ ∪ S, List.mem_toFinset.mp (htoFinsetQ.symm ▸ (hmemQ _).mpr (Or.inl rfl)),
                by simp [expand]⟩
            · have hSQ : S ∈ Q := (hmemQ S).mpr (Or.inr ⟨hSP, hSX, hSY⟩)
              exact ⟨S, List.mem_toFinset.mp (htoFinsetQ.symm ▸ hSQ),
                by simp [expand, hXY_not_single S hSP hSX hSY]⟩
      have hnodupP : L_P.Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun T _ ↦ ?_, hnodupQ.pairwise_of_forall_ne fun T₁ hT₁ T₂ hT₂ hneT ↦ ?_⟩
        · dsimp [expand]; split_ifs
          · simp [hneXY]
          · simp
        · intro S hS1 hS2
          have hT1Q : T₁ ∈ Q := htoFinsetQ ▸ List.mem_toFinset.mpr hT₁
          have hT2Q : T₂ ∈ Q := htoFinsetQ ▸ List.mem_toFinset.mpr hT₂
          dsimp [expand] at hS1 hS2
          split_ifs at hS1 with h1 <;> split_ifs at hS2 with h2
          · exact hneT (h1.trans h2.symm)
          · simp only [List.mem_singleton] at hS2; subst hS2
            rcases (hmemQ S).mp hT2Q with hEq | ⟨_, hSX, hSY⟩
            · exact h2 hEq
            · simp [hSX, hSY] at hS1
          · simp only [List.mem_singleton] at hS1; subst hS1
            rcases (hmemQ S).mp hT1Q with hEq | ⟨_, hSX, hSY⟩
            · exact h1 hEq
            · simp [hSX, hSY] at hS2
          · simp only [List.mem_singleton] at hS1 hS2
            exact hneT (hS1.symm.trans hS2)
      refine ⟨L_P, hnodupP, htoFinsetP, fun R hR S hS ↦ ?_⟩
      rcases List.mem_cons.mp hR with rfl | hR'
      · exact isSublistBlock_of_mem (List.mem_toFinset.mp (htoFinsetP.symm ▸ hS))
      · obtain ⟨pre, mid, suf, rfl, hmid⟩ := hblocksQ R hR' S hS
        exact ⟨pre.flatMap expand, mid.flatMap expand, suf.flatMap expand,
          by simp [L_P, List.flatMap_append],
          (foldr_union_flatMap expand hexp_union mid).trans hmid⟩

private lemma exists_linearOrder_ordConnected_of_stutteringChain {α : Type*} [Fintype α]
    [DecidableEq α] {ps : List (Finset (Finset α))} (hps : ps ≠ [])
    (hhead : ps.head hps = Finset.univ.image (fun a : α ↦ ({a} : Finset α)))
    (hparts : ∀ P ∈ ps, _root_.SimpleGraph.IsFinsetPartition P)
    (hchain : IsStutteringContractionChain ps) :
    ∃ instL : LinearOrder α,
      ∀ P ∈ ps, ∀ S ∈ P, @Set.OrdConnected α instL.toPreorder (S : Set α) := by
  obtain ⟨L, hnodup, htoFinset, hblocks⟩ :=
    exists_leaf_list_of_stutteringChain ps hps hparts hchain
  rw [hhead] at htoFinset
  have hmemL : ∀ a : α, ({a} : Finset α) ∈ L := fun a ↦
    List.mem_toFinset.mp (htoFinset.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
  let pos (a : α) : ℕ := L.idxOf ({a} : Finset α)
  have hpos_inj : Function.Injective pos := by
    intro a b hab
    have ha := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmemL a))
    have hb := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmemL b))
    have hsing : ({a} : Finset α) = {b} := by
      rw [← ha, ← hb]
      exact congrArg (fun i ↦ L[i]!) hab |> fun h ↦ by
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (hmemL a)),
          List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (hmemL b))] at h
        simpa [ha, hb] using h
    exact Finset.singleton_injective hsing
  let instL : LinearOrder α := LinearOrder.lift' pos hpos_inj
  refine ⟨instL, fun P hP S hS ↦ ⟨fun x hx z hz y ⟨hxy, hyz⟩ ↦ ?_⟩⟩
  change pos x ≤ pos y at hxy
  change pos y ≤ pos z at hyz
  obtain ⟨pre, mid, suf, hLeq, hmid⟩ := hblocks P hP S hS
  have hmem_foldr : ∀ (l : List (Finset α)) (u : α),
      u ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ T ∈ l, u ∈ T := by
    intro l u; induction l with | nil => simp | cons T r ih => simp [ih]
  have hL_sing : ∀ T ∈ L, ∃ u : α, T = {u} := by
    intro T hT
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (htoFinset ▸ List.mem_toFinset.mpr hT)
    exact ⟨u, rfl⟩
  have hmem_S_iff : ∀ u : α, u ∈ (S : Set α) ↔ ({u} : Finset α) ∈ mid := by
    intro u; rw [Finset.mem_coe, ← hmid, hmem_foldr]
    refine ⟨?_, fun hum ↦ ⟨{u}, hum, Finset.mem_singleton_self u⟩⟩
    rintro ⟨T, hTmid, huT⟩
    obtain ⟨w, rfl⟩ := hL_sing T (by rw [hLeq]; simp [hTmid])
    rw [Finset.mem_singleton] at huT; subst huT; exact hTmid
  have hidx_bounds : ∀ u : α, ({u} : Finset α) ∈ mid →
      pre.length ≤ pos u ∧ pos u < pre.length + mid.length := by
    intro u hum
    have hnot_pre : ({u} : Finset α) ∉ pre := by
      intro hpre
      have hn := hnodup
      rw [hLeq, List.append_assoc, List.nodup_append] at hn
      exact hn.2.2 _ hpre _ (List.mem_append_left _ hum) rfl
    dsimp [pos]
    rw [hLeq, List.append_assoc, List.idxOf_append_of_notMem hnot_pre]
    obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hum
    have hnot_m1 : ({u} : Finset α) ∉ m1 := by
      intro hm1
      have hn := hnodup
      rw [hLeq, List.append_assoc, List.nodup_append] at hn
      have h1 := (List.nodup_append.mp hn.2.1).1
      rw [List.nodup_append] at h1
      exact h1.2.2 _ hm1 _ List.mem_cons_self rfl
    rw [List.append_assoc m1, List.idxOf_append_of_notMem hnot_m1, List.cons_append,
      List.idxOf_cons_self]
    simp only [List.length_append, List.length_cons]; omega
  have hx_b := hidx_bounds x ((hmem_S_iff x).mp hx)
  have hz_b := hidx_bounds z ((hmem_S_iff z).mp hz)
  have hy_range : pre.length ≤ pos y ∧ pos y < pre.length + mid.length :=
    ⟨le_trans hx_b.1 hxy, lt_of_le_of_lt hyz hz_b.2⟩
  rw [hmem_S_iff]
  have hget? : L[pos y]? = some {y} :=
    List.getElem?_eq_some_iff.mpr
      ⟨List.idxOf_lt_length_of_mem (hmemL y), List.getElem_idxOf _⟩
  rw [hLeq, List.append_assoc, List.getElem?_append_right hy_range.1,
    List.getElem?_append_left (by omega)] at hget?
  exact List.mem_of_getElem? hget?

private def projEmb {α V : Type*} [Fintype α] [DecidableEq V] (f : α ↪ V) (W : Finset V) :
    Finset α :=
  Finset.univ.filter (fun a ↦ f a ∈ W)

private def divEmb {α V : Type*} [Fintype α] [DecidableEq α] [DecidableEq V] (f : α ↪ V)
    (P : Finset (Finset V)) : Finset (Finset α) :=
  (P.image (projEmb f)).filter Finset.Nonempty

private lemma isFinsetPartition_divEmb {α V : Type*} [Fintype α] [Fintype V] [DecidableEq α]
    [DecidableEq V] (f : α ↪ V) {P : Finset (Finset V)}
    (hP : _root_.SimpleGraph.IsFinsetPartition P) :
    _root_.SimpleGraph.IsFinsetPartition (divEmb f P) := by
  obtain ⟨_, hdisj, hcov⟩ := hP
  refine ⟨fun A hA ↦ (Finset.mem_filter.mp hA).2, ?_, ?_⟩
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA₁).1
    obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA₂).1
    change Disjoint (projEmb f W₁) (projEmb f W₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact Finset.disjoint_left.mp (hdisj hW₁ hW₂ fun h ↦ hne (h ▸ rfl))
      (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
  · ext a
    simp only [divEmb, projEmb, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, id_eq,
      Finset.mem_univ, iff_true]
    obtain ⟨W, hW, haW⟩ := Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ (f a))
    exact ⟨Finset.univ.filter (fun b ↦ f b ∈ W),
      ⟨⟨W, hW, rfl⟩, ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haW⟩⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, haW⟩⟩

private lemma divEmb_step_or_eq {α V : Type*} [Fintype α] [Fintype V] [DecidableEq α]
    [DecidableEq V] (f : α ↪ V) {P Q : Finset (Finset V)}
    (hP : _root_.SimpleGraph.IsFinsetPartition P)
    (hst : _root_.SimpleGraph.IsContractionStep P Q) :
    divEmb f Q = divEmb f P ∨
      _root_.SimpleGraph.IsContractionStep (divEmb f P) (divEmb f Q) := by
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hneZ, hmemQ⟩ := hst
  have hunion : ∀ W₁ W₂ : Finset V, projEmb f (W₁ ∪ W₂) = projEmb f W₁ ∪ projEmb f W₂ := by
    intro W₁ W₂; ext a; simp [projEmb]
  by_cases h1 : (projEmb f Z₁).Nonempty <;> by_cases h2 : (projEmb f Z₂).Nonempty
  · right
    have hdisj12 : Disjoint (projEmb f Z₁) (projEmb f Z₂) := by
      rw [Finset.disjoint_left]; intro a ha₁ ha₂
      exact Finset.disjoint_left.mp (hP.2.1 hZ₁ hZ₂ hneZ)
        (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
    have hne_proj : projEmb f Z₁ ≠ projEmb f Z₂ := by
      obtain ⟨a, ha⟩ := h1; exact fun h ↦ Finset.disjoint_left.mp hdisj12 ha (h ▸ ha)
    refine ⟨projEmb f Z₁, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hZ₁, h1⟩,
      projEmb f Z₂, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hZ₂, h2⟩, hne_proj,
      fun A ↦ ?_⟩
    simp only [divEmb, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨W, hWQ, rfl⟩, hAne⟩
      rcases (hmemQ W).mp hWQ with rfl | ⟨hWP, hWZ1, hWZ2⟩
      · exact Or.inl (hunion Z₁ Z₂)
      · obtain ⟨a, ha⟩ := hAne
        refine Or.inr ⟨⟨⟨W, hWP, rfl⟩, ⟨a, ha⟩⟩, ?_, ?_⟩
        · intro h
          have ha' : a ∈ projEmb f Z₁ := h ▸ ha
          exact Finset.disjoint_left.mp (hP.2.1 hWP hZ₁ hWZ1)
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha').2
        · intro h
          have ha' : a ∈ projEmb f Z₂ := h ▸ ha
          exact Finset.disjoint_left.mp (hP.2.1 hWP hZ₂ hWZ2)
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha').2
    · rintro (rfl | ⟨⟨⟨W, hWP, rfl⟩, hAne⟩, hAZ1, hAZ2⟩)
      · exact ⟨⟨Z₁ ∪ Z₂, (hmemQ _).mpr (Or.inl rfl), hunion Z₁ Z₂⟩,
          h1.mono Finset.subset_union_left⟩
      · exact ⟨⟨W, (hmemQ W).mpr (Or.inr ⟨hWP, fun h ↦ hAZ1 (h ▸ rfl),
          fun h ↦ hAZ2 (h ▸ rfl)⟩), rfl⟩, hAne⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at h2
    ext A; simp only [divEmb, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨W, hWQ, rfl⟩, hAne⟩
      rcases (hmemQ W).mp hWQ with rfl | ⟨hWP, _, _⟩
      · rw [hunion, h2, Finset.union_empty] at hAne ⊢; exact ⟨⟨Z₁, hZ₁, rfl⟩, hAne⟩
      · exact ⟨⟨W, hWP, rfl⟩, hAne⟩
    · rintro ⟨⟨W, hWP, rfl⟩, hAne⟩
      by_cases hWZ1 : W = Z₁
      · subst hWZ1; refine ⟨⟨W ∪ Z₂, (hmemQ _).mpr (Or.inl rfl), ?_⟩, hAne⟩
        rw [hunion, h2, Finset.union_empty]
      · have hWZ2 : W ≠ Z₂ := fun h ↦ by subst h; rw [h2] at hAne; exact hAne.ne_empty rfl
        exact ⟨⟨W, (hmemQ W).mpr (Or.inr ⟨hWP, hWZ1, hWZ2⟩), rfl⟩, hAne⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at h1
    ext A; simp only [divEmb, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨W, hWQ, rfl⟩, hAne⟩
      rcases (hmemQ W).mp hWQ with rfl | ⟨hWP, _, _⟩
      · rw [hunion, h1, Finset.empty_union] at hAne ⊢; exact ⟨⟨Z₂, hZ₂, rfl⟩, hAne⟩
      · exact ⟨⟨W, hWP, rfl⟩, hAne⟩
    · rintro ⟨⟨W, hWP, rfl⟩, hAne⟩
      by_cases hWZ2 : W = Z₂
      · subst hWZ2; refine ⟨⟨Z₁ ∪ W, (hmemQ _).mpr (Or.inl rfl), ?_⟩, hAne⟩
        rw [hunion, h1, Finset.empty_union]
      · have hWZ1 : W ≠ Z₁ := fun h ↦ by subst h; rw [h1] at hAne; exact hAne.ne_empty rfl
        exact ⟨⟨W, (hmemQ W).mpr (Or.inr ⟨hWP, hWZ1, hWZ2⟩), rfl⟩, hAne⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at h1 h2
    ext A; simp only [divEmb, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨W, hWQ, rfl⟩, hAne⟩
      rcases (hmemQ W).mp hWQ with rfl | ⟨hWP, _, _⟩
      · rw [hunion, h1, h2, Finset.empty_union] at hAne; exact absurd rfl hAne.ne_empty
      · exact ⟨⟨W, hWP, rfl⟩, hAne⟩
    · rintro ⟨⟨W, hWP, rfl⟩, hAne⟩
      have hWZ1 : W ≠ Z₁ := fun h ↦ by subst h; rw [h1] at hAne; exact hAne.ne_empty rfl
      have hWZ2 : W ≠ Z₂ := fun h ↦ by subst h; rw [h2] at hAne; exact hAne.ne_empty rfl
      exact ⟨⟨W, (hmemQ W).mpr (Or.inr ⟨hWP, hWZ1, hWZ2⟩), rfl⟩, hAne⟩

private lemma divEmb_singletons {α V : Type*} [Fintype α] [Fintype V] [DecidableEq α]
    [DecidableEq V] (f : α ↪ V) :
    divEmb f (Finset.univ.image (fun v : V ↦ ({v} : Finset V))) =
      Finset.univ.image (fun a : α ↦ ({a} : Finset α)) := by
  ext A
  simp only [divEmb, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, ⟨v, rfl⟩, rfl⟩, ⟨a, ha⟩⟩
    have hfv : f a = v := Finset.mem_singleton.mp (Finset.mem_filter.mp ha).2
    refine ⟨a, ?_⟩
    ext b; simp [projEmb, ← hfv, f.injective.eq_iff]
  · rintro ⟨a, rfl⟩
    have hp : projEmb f ({f a} : Finset V) = {a} := by ext b; simp [projEmb, f.injective.eq_iff]
    exact ⟨⟨{f a}, ⟨f a, rfl⟩, hp⟩, Finset.singleton_nonempty a⟩

private lemma isStutteringContractionChain_map_divEmb {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (f : α ↪ V) :
    ∀ l : List (Finset (Finset V)),
      (∀ P ∈ l, _root_.SimpleGraph.IsFinsetPartition P) →
      _root_.SimpleGraph.IsContractionChain l →
      IsStutteringContractionChain (l.map (divEmb f))
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | P :: Q :: rest, hp, hc =>
    ⟨divEmb_step_or_eq f (hp P List.mem_cons_self) hc.1,
      isStutteringContractionChain_map_divEmb f (Q :: rest)
        (fun R hR ↦ hp R (List.mem_cons_of_mem _ hR)) hc.2⟩

private lemma head_map_divEmb {α V : Type*} [Fintype α] [Fintype V] [DecidableEq α] [DecidableEq V]
    (f : α ↪ V) {seq : List (Finset (Finset V))} (h0 : seq ≠ [])
    (hhead : seq.head h0 = Finset.univ.image (fun v : V ↦ ({v} : Finset V))) :
    (seq.map (divEmb f)).head (fun hc ↦ h0 (List.map_eq_nil_iff.mp hc)) =
      Finset.univ.image (fun a : α ↦ ({a} : Finset α)) := by
  cases seq with
  | nil => exact absurd rfl h0
  | cons P rest => rw [List.head_cons] at hhead; simp [hhead, divEmb_singletons]

/-- **Sharp convex twin-width theorem for bipartite graphs**: for every finite colored bipartite
graph `G : ColoredBipartiteGraph X Y` with twin-width at most `d`, there exist linear orders on `X`
and `Y` under which `G` has convex twin-width at most `d + 2`. -/
theorem exists_linearOrder_hasConvexTwinWidthLe_add_two [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (G : ColoredBipartiteGraph X Y) {d : ℕ}
    (hG : _root_.SimpleGraph.HasTwinWidthLe G.toSimpleGraph d) :
    ∃ (instLX : LinearOrder X) (instLY : LinearOrder Y),
      @HasConvexTwinWidthLe X Y _ _ _ _ instLX.toPreorder instLY.toPreorder G (d + 2) := by
  let _ : DecidableEq (X ⊕ Y) := inferInstance
  obtain ⟨seq, ⟨h0, hhead, hparts, hchain, hlast⟩, hw⟩ :=
    (_root_.SimpleGraph.hasTwinWidthLe_iff_of_fintype inferInstance inferInstance).mp hG
  rw [_root_.SimpleGraph.contractionSeqWidth_le_iff] at hw
  let inlEmb : X ↪ X ⊕ Y := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : Y ↪ X ⊕ Y := ⟨Sum.inr, Sum.inr_injective⟩
  obtain ⟨instLX, hordX⟩ := @exists_linearOrder_ordConnected_of_stutteringChain X _ _
    (seq.map (divEmb inlEmb)) (fun hc ↦ h0 (List.map_eq_nil_iff.mp hc))
    (head_map_divEmb inlEmb h0 hhead)
    (fun PX hPX ↦ by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hPX
      exact isFinsetPartition_divEmb inlEmb (hparts P hP))
    (isStutteringContractionChain_map_divEmb inlEmb seq hparts hchain)
  obtain ⟨instLY, hordY⟩ := @exists_linearOrder_ordConnected_of_stutteringChain Y _ _
    (seq.map (divEmb inrEmb)) (fun hc ↦ h0 (List.map_eq_nil_iff.mp hc))
    (head_map_divEmb inrEmb h0 hhead)
    (fun PY hPY ↦ by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hPY
      exact isFinsetPartition_divEmb inrEmb (hparts P hP))
    (isStutteringContractionChain_map_divEmb inrEmb seq hparts hchain)
  let _ : LinearOrder X := instLX
  let _ : LinearOrder Y := instLY
  have hno_same_X : ∀ A₁ A₂ : Finset X,
      ¬G.toSimpleGraph.IsMixedPair ((A₁.image Sum.inl : Finset (X ⊕ Y)) : Set (X ⊕ Y))
        ((A₂.image Sum.inl : Finset (X ⊕ Y)) : Set (X ⊕ Y)) := by
    rintro A₁ A₂ ⟨⟨u, hu, v, hv, hadj⟩, _⟩
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hadj
  have hno_same_Y : ∀ B₁ B₂ : Finset Y,
      ¬G.toSimpleGraph.IsMixedPair ((B₁.image Sum.inr : Finset (X ⊕ Y)) : Set (X ⊕ Y))
        ((B₂.image Sum.inr : Finset (X ⊕ Y)) : Set (X ⊕ Y)) := by
    rintro B₁ B₂ ⟨⟨u, hu, v, hv, hadj⟩, _⟩
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hadj
  have hmixed_mono : ∀ {A : Finset X} {B : Finset Y} {W U : Finset (X ⊕ Y)},
      A ⊆ projEmb inlEmb W → B ⊆ projEmb inrEmb U →
      G.toSimpleGraph.IsMixedPair ((A.image Sum.inl : Finset (X ⊕ Y)) : Set (X ⊕ Y))
        ((B.image Sum.inr : Finset (X ⊕ Y)) : Set (X ⊕ Y)) →
      G.toSimpleGraph.IsMixedPair (W : Set (X ⊕ Y)) (U : Set (X ⊕ Y)) := by
    rintro A B W U hAW hBU ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu₁)
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu₂)
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₂)
    exact ⟨⟨Sum.inl x₁, (Finset.mem_filter.mp (hAW hx₁)).2,
            Sum.inr y₁, (Finset.mem_filter.mp (hBU hy₁)).2, h1⟩,
           ⟨Sum.inl x₂, (Finset.mem_filter.mp (hAW hx₂)).2,
            Sum.inr y₂, (Finset.mem_filter.mp (hBU hy₂)).2, h2⟩⟩
  let dX (P : Finset (Finset (X ⊕ Y))) : Finset (Finset X) := divEmb inlEmb P
  let dY (P : Finset (Finset (X ⊕ Y))) : Finset (Finset Y) := divEmb inrEmb P
  let mapX (W : Finset (X ⊕ Y)) : Finset (X ⊕ Y) := (projEmb inlEmb W).image Sum.inl
  let mapY (U : Finset (X ⊕ Y)) : Finset (X ⊕ Y) := (projEmb inrEmb U).image Sum.inr
  have hwidth_sync : ∀ P ∈ seq, G.divisionWidth (dX P, dY P) ≤ d + 2 := by
    intro P hPseq
    have hwP := (_root_.SimpleGraph.partitionWidth_le_iff G.toSimpleGraph).mp (hw P hPseq)
    rw [divisionWidth, _root_.SimpleGraph.partitionWidth_le_iff]
    intro Z hZ
    rcases Finset.mem_union.mp hZ with hZX | hZY
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hZX
      obtain ⟨W, hWP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
      have hsub : G.toSimpleGraph.partitionMixedNeighbors (liftDivision (dX P, dY P)) (mapX W) ⊆
          insert (mapY W) ((G.toSimpleGraph.partitionMixedNeighbors P W).image mapY) := by
        intro V' hV'
        rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hV'
        obtain ⟨hV'mem, _, hmix⟩ := hV'
        rcases Finset.mem_union.mp hV'mem with hVX | hVY
        · obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hVX
          exact False.elim (hno_same_X _ A' hmix)
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hVY
          obtain ⟨U, hUP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
          by_cases hUW : U = W
          · subst hUW; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem mapY
              ((_root_.SimpleGraph.mem_partitionMixedNeighbors G.toSimpleGraph).mpr
                ⟨hUP, hUW, hmixed_mono Finset.Subset.rfl Finset.Subset.rfl hmix⟩))
      have hc := Finset.card_le_card hsub
      have hi := Finset.card_insert_le (mapY W)
        ((G.toSimpleGraph.partitionMixedNeighbors P W).image mapY)
      have him := Finset.card_image_le (f := mapY)
        (s := G.toSimpleGraph.partitionMixedNeighbors P W)
      have hwp := hwP W hWP
      rw [_root_.SimpleGraph.partitionMixedDegree_def] at hwp ⊢
      dsimp only [mapX] at hc
      omega
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hZY
      obtain ⟨U, hUP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
      have hsub : G.toSimpleGraph.partitionMixedNeighbors (liftDivision (dX P, dY P)) (mapY U) ⊆
          insert (mapX U) ((G.toSimpleGraph.partitionMixedNeighbors P U).image mapX) := by
        intro V' hV'
        rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hV'
        obtain ⟨hV'mem, _, hmix⟩ := hV'
        rcases Finset.mem_union.mp hV'mem with hVX | hVY
        · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hVX
          obtain ⟨W, hWP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
          by_cases hWU : W = U
          · subst hWU; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem mapX
              ((_root_.SimpleGraph.mem_partitionMixedNeighbors G.toSimpleGraph).mpr
                ⟨hWP, hWU, (hmixed_mono Finset.Subset.rfl Finset.Subset.rfl hmix.symm).symm⟩))
        · obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hVY
          exact False.elim (hno_same_Y _ B' hmix)
      have hc := Finset.card_le_card hsub
      have hi := Finset.card_insert_le (mapX U)
        ((G.toSimpleGraph.partitionMixedNeighbors P U).image mapX)
      have him := Finset.card_image_le (f := mapX)
        (s := G.toSimpleGraph.partitionMixedNeighbors P U)
      have hwp := hwP U hUP
      rw [_root_.SimpleGraph.partitionMixedDegree_def] at hwp ⊢
      dsimp only [mapY] at hc
      omega
  have hwidth_half : ∀ {P Q}, P ∈ seq → Q ∈ seq → _root_.SimpleGraph.IsContractionStep P Q →
      G.divisionWidth (dX Q, dY P) ≤ d + 2 := by
    intro P Q hPseq hQseq ⟨Z₁, hZ₁, Z₂, _, _, hmemQ⟩
    have hP := hparts P hPseq
    have hwP := (_root_.SimpleGraph.partitionWidth_le_iff G.toSimpleGraph).mp (hw P hPseq)
    have hwQ := (_root_.SimpleGraph.partitionWidth_le_iff G.toSimpleGraph).mp (hw Q hQseq)
    rw [divisionWidth, _root_.SimpleGraph.partitionWidth_le_iff]
    intro Z hZ
    rcases Finset.mem_union.mp hZ with hZX | hZY
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hZX
      obtain ⟨W, hWQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
      rcases (hmemQ W).mp hWQ with rfl | ⟨hWP, _, _⟩
      · have hZ12Q : Z₁ ∪ Z₂ ∈ Q := (hmemQ _).mpr (Or.inl rfl)
        have hsub : G.toSimpleGraph.partitionMixedNeighbors (liftDivision (dX Q, dY P))
            (mapX (Z₁ ∪ Z₂)) ⊆ insert (mapY Z₁) (insert (mapY Z₂)
              ((G.toSimpleGraph.partitionMixedNeighbors Q (Z₁ ∪ Z₂)).image mapY)) := by
          intro V' hV'
          rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hV'
          obtain ⟨hV'mem, _, hmix⟩ := hV'
          rcases Finset.mem_union.mp hV'mem with hVX | hVY
          · obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hVX
            exact False.elim (hno_same_X _ A' hmix)
          · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hVY
            obtain ⟨U, hUP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
            by_cases hUZ1 : U = Z₁
            · subst hUZ1; exact Finset.mem_insert_self _ _
            · by_cases hUZ2 : U = Z₂
              · subst hUZ2; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · have hUQ : U ∈ Q := (hmemQ U).mpr (Or.inr ⟨hUP, hUZ1, hUZ2⟩)
                have hneU : U ≠ Z₁ ∪ Z₂ := fun heq ↦ by
                  obtain ⟨x, hx⟩ := hP.1 Z₁ hZ₁
                  exact Finset.disjoint_left.mp (hP.2.1 hUP hZ₁ hUZ1)
                    (heq ▸ Finset.mem_union_left _ hx) hx
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem mapY
                    ((_root_.SimpleGraph.mem_partitionMixedNeighbors G.toSimpleGraph).mpr
                      ⟨hUQ, hneU, hmixed_mono Finset.Subset.rfl Finset.Subset.rfl hmix⟩)))
        have hc := Finset.card_le_card hsub
        have hi1 := Finset.card_insert_le (mapY Z₁)
          (insert (mapY Z₂) ((G.toSimpleGraph.partitionMixedNeighbors Q (Z₁ ∪ Z₂)).image mapY))
        have hi2 := Finset.card_insert_le (mapY Z₂)
          ((G.toSimpleGraph.partitionMixedNeighbors Q (Z₁ ∪ Z₂)).image mapY)
        have him := Finset.card_image_le (f := mapY)
          (s := G.toSimpleGraph.partitionMixedNeighbors Q (Z₁ ∪ Z₂))
        have hwq := hwQ (Z₁ ∪ Z₂) hZ12Q
        rw [_root_.SimpleGraph.partitionMixedDegree_def] at hwq ⊢
        dsimp only [mapX] at hc
        omega
      · have hsub : G.toSimpleGraph.partitionMixedNeighbors (liftDivision (dX Q, dY P)) (mapX W) ⊆
            insert (mapY W) ((G.toSimpleGraph.partitionMixedNeighbors P W).image mapY) := by
          intro V' hV'
          rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hV'
          obtain ⟨hV'mem, _, hmix⟩ := hV'
          rcases Finset.mem_union.mp hV'mem with hVX | hVY
          · obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hVX
            exact False.elim (hno_same_X _ A' hmix)
          · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hVY
            obtain ⟨U, hUP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
            by_cases hUW : U = W
            · subst hUW; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem mapY
                ((_root_.SimpleGraph.mem_partitionMixedNeighbors G.toSimpleGraph).mpr
                  ⟨hUP, hUW, hmixed_mono Finset.Subset.rfl Finset.Subset.rfl hmix⟩))
        have hc := Finset.card_le_card hsub
        have hi := Finset.card_insert_le (mapY W)
          ((G.toSimpleGraph.partitionMixedNeighbors P W).image mapY)
        have him := Finset.card_image_le (f := mapY)
          (s := G.toSimpleGraph.partitionMixedNeighbors P W)
        have hwp := hwP W hWP
        rw [_root_.SimpleGraph.partitionMixedDegree_def] at hwp ⊢
        dsimp only [mapX] at hc
        omega
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hZY
      obtain ⟨U, hUP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
      have hsub : G.toSimpleGraph.partitionMixedNeighbors (liftDivision (dX Q, dY P)) (mapY U) ⊆
          insert (mapX (Z₁ ∪ Z₂)) (insert (mapX U)
            ((G.toSimpleGraph.partitionMixedNeighbors P U).image mapX)) := by
        intro V' hV'
        rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hV'
        obtain ⟨hV'mem, _, hmix⟩ := hV'
        rcases Finset.mem_union.mp hV'mem with hVX | hVY
        · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hVX
          obtain ⟨W, hWQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
          rcases (hmemQ W).mp hWQ with rfl | ⟨hWP, _, _⟩
          · exact Finset.mem_insert_self _ _
          · by_cases hWU : W = U
            · subst hWU; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem mapX
                  ((_root_.SimpleGraph.mem_partitionMixedNeighbors G.toSimpleGraph).mpr
                    ⟨hWP, hWU, (hmixed_mono Finset.Subset.rfl Finset.Subset.rfl hmix.symm).symm⟩)))
        · obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hVY
          exact False.elim (hno_same_Y _ B' hmix)
      have hc := Finset.card_le_card hsub
      have hi1 := Finset.card_insert_le (mapX (Z₁ ∪ Z₂))
        (insert (mapX U) ((G.toSimpleGraph.partitionMixedNeighbors P U).image mapX))
      have hi2 := Finset.card_insert_le (mapX U)
        ((G.toSimpleGraph.partitionMixedNeighbors P U).image mapX)
      have him := Finset.card_image_le (f := mapX)
        (s := G.toSimpleGraph.partitionMixedNeighbors P U)
      have hwp := hwP U hUP
      rw [_root_.SimpleGraph.partitionMixedDegree_def] at hwp ⊢
      dsimp only [mapY] at hc
      omega
  let rec buildBipSeq : ∀ (l : List (Finset (Finset (X ⊕ Y)))) (hl : l ≠ []),
      (∀ P ∈ l, P ∈ seq) →
      _root_.SimpleGraph.IsContractionChain l →
      ∃ (bseq : List (Finset (Finset X) × Finset (Finset Y))) (hb0 : bseq ≠ []),
        bseq.head hb0 = (dX (l.head hl), dY (l.head hl)) ∧
        bseq.getLast hb0 = (dX (l.getLast hl), dY (l.getLast hl)) ∧
        (∀ D ∈ bseq, IsConvexDivision D ∧ G.divisionWidth D ≤ d + 2) ∧
        IsBipartiteContractionChain bseq
    | [], hl, _, _ => absurd rfl hl
    | [P], _, hmem, _ => by
      have hPs := hmem P List.mem_cons_self
      refine ⟨[(dX P, dY P)], List.cons_ne_nil _ _, rfl, rfl, ?_, trivial⟩
      intro D hD; simp only [List.mem_singleton] at hD; subst hD
      exact ⟨⟨isFinsetPartition_divEmb inlEmb (hparts P hPs),
        isFinsetPartition_divEmb inrEmb (hparts P hPs),
        hordX (dX P) (List.mem_map_of_mem hPs), hordY (dY P) (List.mem_map_of_mem hPs)⟩,
        hwidth_sync P hPs⟩
    | P :: Q :: rest, _, hmem, hc => by
      have hPs := hmem P List.mem_cons_self
      have hQs := hmem Q (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨tailSeq, htb0, hthead, htlast, htdiv, htchain⟩ :=
        buildBipSeq (Q :: rest) (List.cons_ne_nil _ _)
          (fun R hR ↦ hmem R (List.mem_cons_of_mem _ hR)) hc.2
      rw [List.head_cons] at hthead
      have hDP : IsConvexDivision (dX P, dY P) ∧ G.divisionWidth (dX P, dY P) ≤ d + 2 :=
        ⟨⟨isFinsetPartition_divEmb inlEmb (hparts P hPs),
          isFinsetPartition_divEmb inrEmb (hparts P hPs),
          hordX (dX P) (List.mem_map_of_mem hPs), hordY (dY P) (List.mem_map_of_mem hPs)⟩,
          hwidth_sync P hPs⟩
      rcases divEmb_step_or_eq inlEmb (hparts P hPs) hc.1 with hXeq | hXst <;>
        rcases divEmb_step_or_eq inrEmb (hparts P hPs) hc.1 with hYeq | hYst
      · refine ⟨tailSeq, htb0, ?_, by simpa using htlast, htdiv, htchain⟩
        rw [List.head_cons, hthead]; exact Prod.ext hXeq hYeq
      · refine ⟨(dX P, dY P) :: tailSeq, List.cons_ne_nil _ _, rfl,
          by simp [List.getLast_cons htb0, htlast], ?_, ?_⟩
        · intro D hD; rcases List.mem_cons.mp hD with rfl | hDt
          · exact hDP
          · exact htdiv D hDt
        · cases tailSeq with
          | nil => exact absurd rfl htb0
          | cons E r' =>
            rw [List.head_cons] at hthead; subst hthead; exact ⟨Or.inr ⟨hXeq, hYst⟩, htchain⟩
      · refine ⟨(dX P, dY P) :: tailSeq, List.cons_ne_nil _ _, rfl,
          by simp [List.getLast_cons htb0, htlast], ?_, ?_⟩
        · intro D hD; rcases List.mem_cons.mp hD with rfl | hDt
          · exact hDP
          · exact htdiv D hDt
        · cases tailSeq with
          | nil => exact absurd rfl htb0
          | cons E r' =>
            rw [List.head_cons] at hthead; subst hthead; exact ⟨Or.inl ⟨hXst, hYeq⟩, htchain⟩
      · have hDhalf : IsConvexDivision (dX Q, dY P) ∧ G.divisionWidth (dX Q, dY P) ≤ d + 2 :=
          ⟨⟨isFinsetPartition_divEmb inlEmb (hparts Q hQs),
            isFinsetPartition_divEmb inrEmb (hparts P hPs),
            hordX (dX Q) (List.mem_map_of_mem hQs), hordY (dY P) (List.mem_map_of_mem hPs)⟩,
            hwidth_half hPs hQs hc.1⟩
        refine ⟨(dX P, dY P) :: (dX Q, dY P) :: tailSeq, List.cons_ne_nil _ _, rfl,
          by simp [List.getLast_cons htb0, htlast], ?_, ⟨Or.inl ⟨hXst, rfl⟩, ?_⟩⟩
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hD1
          · exact hDP
          · rcases List.mem_cons.mp hD1 with rfl | hDt
            · exact hDhalf
            · exact htdiv D hDt
        · cases tailSeq with
          | nil => exact absurd rfl htb0
          | cons E r' =>
            rw [List.head_cons] at hthead; subst hthead; exact ⟨Or.inr ⟨rfl, hYst⟩, htchain⟩
  obtain ⟨bseq, hb0, hbhead, hblast, hbdiv, hbchain⟩ :=
    buildBipSeq seq h0 (fun _ h ↦ h) hchain
  refine ⟨instLX, instLY, ?_⟩
  dsimp [HasConvexTwinWidthLe]
  refine ⟨bseq, ⟨hb0, ?_, fun D hD ↦ ?_, ?_, ?_⟩, ?_⟩
  · rw [hbhead]; dsimp [dX, dY]; rw [hhead, divEmb_singletons, divEmb_singletons]
  · convert (hbdiv D hD).1
  · convert hbchain
  · intro D hD
    rw [getLast?_eq_some_getLast bseq hb0, Option.mem_def, Option.some.injEq] at hD
    subst hD; rw [hblast]
    have hc1 : (seq.getLast h0).card ≤ 1 :=
      hlast _ (by simp [getLast?_eq_some_getLast seq h0])
    exact ⟨(Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hc1),
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hc1)⟩
  · rw [convexSeqWidth_le_iff]
    intro D hD; convert (hbdiv D hD).2

end ConvexTwinWidth

end ColoredBipartiteGraph

/-! ### Counterexample to `ctww ≤ tww + 1`: the 2-Edge Matching $2K_2$ -/

/-- The 2-edge matching $2K_2$ as a colored bipartite graph on `Fin 2` and `Fin 2`. -/
def matchingTwoBipartite : ColoredBipartiteGraph (Fin 2) (Fin 2) where
  edges := {p | p.1 = p.2}

@[simp]
theorem matchingTwoBipartite_adj (x y : Fin 2) :
    matchingTwoBipartite.Adj x y ↔ x = y := Iff.rfl

/-- The underlying simple graph of $2K_2$ has twin-width `0`. -/
theorem twinWidth_matchingTwoBipartite_eq_zero :
    _root_.SimpleGraph.twinWidth matchingTwoBipartite.toSimpleGraph = 0 := by
  have hle : _root_.SimpleGraph.HasTwinWidthLe matchingTwoBipartite.toSimpleGraph 0 := by
    let s0 : Finset (Finset (Fin 2 ⊕ Fin 2)) :=
      Finset.univ.image (fun v : Fin 2 ⊕ Fin 2 ↦ ({v} : Finset (Fin 2 ⊕ Fin 2)))
    let e0 : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
    let e1 : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inr 1}
    let s1 : Finset (Finset (Fin 2 ⊕ Fin 2)) := {e0, {Sum.inl 1}, {Sum.inr 1}}
    let s2 : Finset (Finset (Fin 2 ⊕ Fin 2)) := {e0, e1}
    let s3 : Finset (Finset (Fin 2 ⊕ Fin 2)) := {Finset.univ}
    have hs0 : _root_.SimpleGraph.IsFinsetPartition s0 :=
      _root_.SimpleGraph.isFinsetPartition_singletons _
    have hst01 : _root_.SimpleGraph.IsContractionStep s0 s1 := by
      have h1 : ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2)) ∈ s0 :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : ({Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)) ∈ s0 :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hne : ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2)) ≠ {Sum.inr 0} := by decide
      convert _root_.SimpleGraph.isContractionStep_insert_erase h1 h2 hne using 1; decide
    have hs1 := (hs0.of_isContractionStep hst01).1
    have hst12 : _root_.SimpleGraph.IsContractionStep s1 s2 := by
      have h1 : ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2)) ∈ s1 := by decide
      have h2 : ({Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)) ∈ s1 := by decide
      have hne : ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2)) ≠ {Sum.inr 1} := by decide
      convert _root_.SimpleGraph.isContractionStep_insert_erase h1 h2 hne using 1; decide
    have hs2 := (hs1.of_isContractionStep hst12).1
    have hst23 : _root_.SimpleGraph.IsContractionStep s2 s3 := by
      have h1 : e0 ∈ s2 := by decide
      have h2 : e1 ∈ s2 := by decide
      have hne : e0 ≠ e1 := by decide
      convert _root_.SimpleGraph.isContractionStep_insert_erase h1 h2 hne using 1; decide
    have hs3 := (hs2.of_isContractionStep hst23).1
    have hno_mix : ∀ P ∈ [s0, s1, s2, s3],
        matchingTwoBipartite.toSimpleGraph.partitionWidth P ≤ 0 := by
      intro P hP
      rw [_root_.SimpleGraph.partitionWidth_le_iff]
      intro X hX
      rw [_root_.SimpleGraph.partitionMixedDegree_def, Nat.le_zero, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro Y hY
      rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hY
      obtain ⟨hYP, hneXY, ⟨u₁, hu₁, v₁, hv₁, hadj⟩, ⟨u₂, hu₂, v₂, hv₂, hnot⟩⟩ := hY
      rcases List.mem_cons.mp hP with rfl | hP1
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hYP
        simp only [Finset.mem_coe, Finset.mem_singleton] at hu₁ hv₁ hu₂ hv₂
        subst hu₁; subst hv₁; subst hu₂; subst hv₂
        exact hnot hadj
      · rcases List.mem_cons.mp hP1 with rfl | hP2
        · simp only [s1, Finset.mem_insert, Finset.mem_singleton] at hX hYP
          rcases hX with rfl | rfl | rfl <;> rcases hYP with rfl | rfl | rfl
          · exact hneXY rfl
          · rcases u₁ with x₁ | y₁ <;> rcases v₁ with x₂ | y₂ <;> simp_all [e0]
          · rcases u₁ with x₁ | y₁ <;> rcases v₁ with x₂ | y₂ <;> simp_all [e0]
          · rcases u₁ with x₁ | y₁ <;> rcases v₁ with x₂ | y₂ <;> simp_all [e0]
          · exact hneXY rfl
          · rcases u₁ with x₁ | y₁ <;> rcases v₁ with x₂ | y₂ <;>
              rcases u₂ with x₃ | y₃ <;> rcases v₂ with x₄ | y₄ <;> simp_all
          · rcases u₁ with x₁ | y₁ <;> rcases v₁ with x₂ | y₂ <;> simp_all [e0]
          · rcases u₁ with x₁ | y₁ <;> rcases v₁ with x₂ | y₂ <;>
              rcases u₂ with x₃ | y₃ <;> rcases v₂ with x₄ | y₄ <;> simp_all
          · exact hneXY rfl
        · rcases List.mem_cons.mp hP2 with rfl | hP3
          · simp only [s2, Finset.mem_insert, Finset.mem_singleton] at hX hYP
            rcases hX with rfl | rfl <;> rcases hYP with rfl | rfl
            · exact hneXY rfl
            · rcases u₁ with x₁ | y₁ <;> rcases v₁ with x₂ | y₂ <;> simp_all [e0, e1]
            · rcases u₁ with x₁ | y₁ <;> rcases v₁ with x₂ | y₂ <;> simp_all [e0, e1]
            · exact hneXY rfl
          · simp only [List.mem_singleton] at hP3; subst hP3
            simp only [s3, Finset.mem_singleton] at hX hYP
            exact hneXY (hYP.trans hX.symm)
    refine (_root_.SimpleGraph.hasTwinWidthLe_iff_of_fintype inferInstance inferInstance).mpr
      ⟨[s0, s1, s2, s3], ⟨by simp, rfl, ?_, ⟨hst01, hst12, hst23, trivial⟩, ?_⟩, ?_⟩
    · intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl <;> assumption
    · intro P hP
      simp only [List.getLast?_cons_cons, List.getLast?_singleton,
        Option.mem_def, Option.some.injEq] at hP
      subst hP; simp [s3]
    · rwa [_root_.SimpleGraph.contractionSeqWidth_le_iff]
  exact Nat.eq_zero_of_le_zero hle.twinWidth_le

/-- **Sharpness counterexample refuting `ctww ≤ tww + 1`**: on $2K_2$
(`matchingTwoBipartite`, which has `twinWidth = 0`), there do **not** exist any linear orders on
`Fin 2` and `Fin 2` under which `matchingTwoBipartite` has convex twin-width at most `1`. -/
theorem not_exists_linearOrder_hasConvexTwinWidthLe_one_matchingTwo :
    ¬∃ (instLX : LinearOrder (Fin 2)) (instLY : LinearOrder (Fin 2)),
      @ColoredBipartiteGraph.HasConvexTwinWidthLe (Fin 2) (Fin 2) _ _ _ _
        instLX.toPreorder instLY.toPreorder matchingTwoBipartite 1 := by
  rintro ⟨instLX, instLY, seq, ⟨h0, hhead, hdiv, hchain, hlast⟩, hw⟩
  let _ : LinearOrder (Fin 2) := instLX
  let _ : LinearOrder (Fin 2) := instLY
  rw [ColoredBipartiteGraph.convexSeqWidth_le_iff] at hw
  have hpart_card_pos : ∀ {P : Finset (Finset (Fin 2))},
      _root_.SimpleGraph.IsFinsetPartition P → 1 ≤ P.card := by
    intro P hP; by_contra h0c
    have hemp : P = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcov := hP.2.2; rw [hemp] at hcov
    exact absurd (Finset.mem_univ (0 : Fin 2)) (by simp [← hcov])
  have hcard_one_eq : ∀ {P : Finset (Finset (Fin 2))},
      _root_.SimpleGraph.IsFinsetPartition P → P.card = 1 → P = {Finset.univ} := by
    intro P hP hc1; obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp hc1
    have hcov := hP.2.2; simp only [Finset.singleton_biUnion, id_eq] at hcov; rw [hcov]
  have hcard_two_eq : ∀ {P : Finset (Finset (Fin 2))},
      _root_.SimpleGraph.IsFinsetPartition P → P.card = 2 → P = {{0}, {1}} := by
    intro P hP hc2
    have hle : ∀ S ∈ P, S.card ≤ 1 := by
      intro S hS
      obtain ⟨T, hTP, hTS⟩ : ∃ T ∈ P, T ≠ S := by
        obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hc2
        by_cases hSA : S = A
        · exact ⟨B, by simp, hSA ▸ hAB.symm⟩
        · exact ⟨A, by simp, Ne.symm hSA⟩
      obtain ⟨t, ht⟩ := hP.1 T hTP
      have hsub : S ⊆ Finset.univ.erase t := fun s hs ↦ Finset.mem_erase.mpr
        ⟨fun hst ↦ Finset.disjoint_left.mp (hP.2.1 hS hTP hTS.symm) hs (hst ▸ ht),
          Finset.mem_univ s⟩
      have hcard_er : (Finset.univ.erase t : Finset (Fin 2)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_card hsub).trans (le_of_eq hcard_er)
    ext S; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hS
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp
        (le_antisymm (hle S hS) (Finset.card_pos.mpr (hP.1 S hS)))
      fin_cases x <;> simp
    · rintro (rfl | rfl)
      · obtain ⟨T, hT, h0T⟩ := Finset.mem_biUnion.mp (hP.2.2 ▸ Finset.mem_univ (0 : Fin 2))
        obtain ⟨x, rfl⟩ :=
          Finset.card_eq_one.mp (le_antisymm (hle T hT) (Finset.card_pos.mpr ⟨0, h0T⟩))
        simp only [id_eq, Finset.mem_singleton] at h0T; subst h0T; exact hT
      · obtain ⟨T, hT, h1T⟩ := Finset.mem_biUnion.mp (hP.2.2 ▸ Finset.mem_univ (1 : Fin 2))
        obtain ⟨x, rfl⟩ :=
          Finset.card_eq_one.mp (le_antisymm (hle T hT) (Finset.card_pos.mpr ⟨1, h1T⟩))
        simp only [id_eq, Finset.mem_singleton] at h1T; subst h1T; exact hT
  have hex_three : ∃ D ∈ seq, D.1.card + D.2.card = 3 := by
    have hstart : (seq.head h0).1.card + (seq.head h0).2.card = 4 := by rw [hhead]; decide
    have hend : (seq.getLast h0).1.card + (seq.getLast h0).2.card ≤ 2 := by
      obtain ⟨h1, h2⟩ := hlast (seq.getLast h0)
        (by simp [ColoredBipartiteGraph.getLast?_eq_some_getLast seq h0])
      omega
    have hstep_card : ∀ {D D' : Finset (Finset (Fin 2)) × Finset (Finset (Fin 2))},
        _root_.SimpleGraph.IsFinsetPartition D.1 ∧ _root_.SimpleGraph.IsFinsetPartition D.2 →
        ColoredBipartiteGraph.IsBipartiteContractionStep D D' →
        (D'.1.card + D'.2.card) + 1 = D.1.card + D.2.card := by
      rintro D D' hD (⟨hst, hYeq⟩ | ⟨hXeq, hst⟩)
      · have hc := (hD.1.of_isContractionStep hst).2; rw [hYeq]; omega
      · have hc := (hD.2.of_isContractionStep hst).2; rw [hXeq]; omega
    let rec find3 : ∀ (l : List (Finset (Finset (Fin 2)) × Finset (Finset (Fin 2))))
        (hl : l ≠ []),
        (∀ D ∈ l, _root_.SimpleGraph.IsFinsetPartition D.1 ∧
          _root_.SimpleGraph.IsFinsetPartition D.2) →
        ColoredBipartiteGraph.IsBipartiteContractionChain l →
        3 ≤ (l.head hl).1.card + (l.head hl).2.card →
        (l.getLast hl).1.card + (l.getLast hl).2.card ≤ 2 →
        ∃ D ∈ l, D.1.card + D.2.card = 3
      | [], hl, _, _, _, _ => absurd rfl hl
      | [_], _, _, _, hge, hle => by simp at hge hle; omega
      | D :: D' :: rest, _, hd, hc, hge, hle => by
        by_cases hD3 : D.1.card + D.2.card = 3
        · exact ⟨D, List.mem_cons_self, hD3⟩
        · have hdec := hstep_card (hd D List.mem_cons_self) hc.1
          rw [List.head_cons] at hge
          obtain ⟨E, hE, hE3⟩ := find3 (D' :: rest) (List.cons_ne_nil _ _)
            (fun F hF ↦ hd F (List.mem_cons_of_mem _ hF)) hc.2
            (by simp only [List.head_cons]; omega) (by simpa using hle)
          exact ⟨E, List.mem_cons_of_mem _ hE, hE3⟩
    exact find3 seq h0 (fun D hD ↦ ⟨(hdiv D hD).1, (hdiv D hD).2.1⟩) hchain (by omega) hend
  obtain ⟨D, hDseq, hD3⟩ := hex_three
  have hDd := hdiv D hDseq
  have hwD := hw D hDseq
  have hc1_pos := hpart_card_pos hDd.1
  have hc2_pos := hpart_card_pos hDd.2.1
  by_cases h12 : D.1.card = 2
  · have hD1 := hcard_two_eq hDd.1 h12
    have hD2 := hcard_one_eq hDd.2.1 (by omega)
    have hexp : matchingTwoBipartite.divisionWidth D =
        matchingTwoBipartite.toSimpleGraph.partitionWidth
          (ColoredBipartiteGraph.liftDivision ({{0}, {1}}, {Finset.univ})) := by
      rw [ColoredBipartiteGraph.divisionWidth]; congr 2; ext <;> simp [hD1, hD2]
    rw [hexp, _root_.SimpleGraph.partitionWidth_le_iff] at hwD
    have hY_mem : (Finset.univ.image (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)) ∈
        ColoredBipartiteGraph.liftDivision ({{0}, {1}}, {Finset.univ}) := by decide
    have hdeg := hwD _ hY_mem
    rw [_root_.SimpleGraph.partitionMixedDegree_def] at hdeg
    have hm0 : ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2)) ∈
        matchingTwoBipartite.toSimpleGraph.partitionMixedNeighbors
          (ColoredBipartiteGraph.liftDivision ({{0}, {1}}, {Finset.univ}))
          (Finset.univ.image Sum.inr) := by
      rw [_root_.SimpleGraph.mem_partitionMixedNeighbors]
      exact ⟨by decide, by decide, ⟨Sum.inr 0, by decide, Sum.inl 0, by decide, rfl⟩,
        ⟨Sum.inr 1, by decide, Sum.inl 0, by decide, fun h ↦ nomatch h⟩⟩
    have hm1 : ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2)) ∈
        matchingTwoBipartite.toSimpleGraph.partitionMixedNeighbors
          (ColoredBipartiteGraph.liftDivision ({{0}, {1}}, {Finset.univ}))
          (Finset.univ.image Sum.inr) := by
      rw [_root_.SimpleGraph.mem_partitionMixedNeighbors]
      exact ⟨by decide, by decide, ⟨Sum.inr 1, by decide, Sum.inl 1, by decide, rfl⟩,
        ⟨Sum.inr 0, by decide, Sum.inl 1, by decide, fun h ↦ nomatch h⟩⟩
    have hsub : ({{Sum.inl 0}, {Sum.inl 1}} : Finset (Finset (Fin 2 ⊕ Fin 2))) ⊆
        matchingTwoBipartite.toSimpleGraph.partitionMixedNeighbors
          (ColoredBipartiteGraph.liftDivision ({{0}, {1}}, {Finset.univ}))
          (Finset.univ.image Sum.inr) := by
      intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> assumption
    have h2 : 2 ≤ ({{Sum.inl 0}, {Sum.inl 1}} : Finset (Finset (Fin 2 ⊕ Fin 2))).card := by decide
    have hle_c := (h2.trans (Finset.card_le_card hsub)).trans hdeg
    omega
  · have hD1 := hcard_one_eq hDd.1 (by omega)
    have hD2 := hcard_two_eq hDd.2.1 (by omega)
    have hexp : matchingTwoBipartite.divisionWidth D =
        matchingTwoBipartite.toSimpleGraph.partitionWidth
          (ColoredBipartiteGraph.liftDivision ({Finset.univ}, {{0}, {1}})) := by
      rw [ColoredBipartiteGraph.divisionWidth]; congr 2; ext <;> simp [hD1, hD2]
    rw [hexp, _root_.SimpleGraph.partitionWidth_le_iff] at hwD
    have hX_mem : (Finset.univ.image (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2)) ∈
        ColoredBipartiteGraph.liftDivision ({Finset.univ}, {{0}, {1}}) := by decide
    have hdeg := hwD _ hX_mem
    rw [_root_.SimpleGraph.partitionMixedDegree_def] at hdeg
    have hm0 : ({Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)) ∈
        matchingTwoBipartite.toSimpleGraph.partitionMixedNeighbors
          (ColoredBipartiteGraph.liftDivision ({Finset.univ}, {{0}, {1}}))
          (Finset.univ.image Sum.inl) := by
      rw [_root_.SimpleGraph.mem_partitionMixedNeighbors]
      exact ⟨by decide, by decide, ⟨Sum.inl 0, by decide, Sum.inr 0, by decide, rfl⟩,
        ⟨Sum.inl 1, by decide, Sum.inr 0, by decide, fun h ↦ nomatch h⟩⟩
    have hm1 : ({Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)) ∈
        matchingTwoBipartite.toSimpleGraph.partitionMixedNeighbors
          (ColoredBipartiteGraph.liftDivision ({Finset.univ}, {{0}, {1}}))
          (Finset.univ.image Sum.inl) := by
      rw [_root_.SimpleGraph.mem_partitionMixedNeighbors]
      exact ⟨by decide, by decide, ⟨Sum.inl 1, by decide, Sum.inr 1, by decide, rfl⟩,
        ⟨Sum.inl 0, by decide, Sum.inr 1, by decide, fun h ↦ nomatch h⟩⟩
    have hsub : ({{Sum.inr 0}, {Sum.inr 1}} : Finset (Finset (Fin 2 ⊕ Fin 2))) ⊆
        matchingTwoBipartite.toSimpleGraph.partitionMixedNeighbors
          (ColoredBipartiteGraph.liftDivision ({Finset.univ}, {{0}, {1}}))
          (Finset.univ.image Sum.inl) := by
      intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> assumption
    have h2 : 2 ≤ ({{Sum.inr 0}, {Sum.inr 1}} : Finset (Finset (Fin 2 ⊕ Fin 2))).card := by decide
    have hle_c := (h2.trans (Finset.card_le_card hsub)).trans hdeg
    omega

end PaperLib.SimpleGraph
