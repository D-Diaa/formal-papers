module

public import PaperLib.Geometry.Riemannian.GeodesicTree.FermatPoint
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Geodesic Tree Networks, Intermediate Trees, Fermat Trees, and Steiner Trees

Graph-theoretic formulations of finite geodesic trees in unified constant-curvature space forms
`PaperLib.SpaceForm.Space n c`, including total edge length `PaperLib.SpaceForm.treeLength`,
minimal spanning trees, intermediate trees for fixed tree topologies, Fermat trees, Steiner minimal
trees, full Steiner trees, star and 2-edge path realizations, and Euclidean Fermat-to-intermediate
optimality.

## Main declarations

* `PaperLib.SpaceForm.treeLength`, `PaperLib.SpaceForm.treeLength_def`,
  `PaperLib.SpaceForm.treeLength_nonneg`, `PaperLib.SpaceForm.treeLength_congr_pos`: total geodesic
  edge length of a finite simple graph realization.
* `PaperLib.SpaceForm.starGraph`, `PaperLib.SpaceForm.isTree_starGraph`,
  `PaperLib.SpaceForm.treeLength_starGraph_eq_fermatObj`:
  star tree topology on `ι ⊕ Unit` and identity between star length and `fermatObj`.
* `PaperLib.SpaceForm.pathTwoGraph`, `PaperLib.SpaceForm.isTree_pathTwoGraph`,
  `PaperLib.SpaceForm.treeLength_pathTwoGraph_eq`: 2-edge path tree on `Fin 3`.
* `PaperLib.SpaceForm.IsMinimalSpanningTree`, `PaperLib.SpaceForm.isMinimalSpanningTree_iff`,
  `PaperLib.SpaceForm.isMinimalSpanningTree_pathTwoGraph_of_angle_ge`: minimal spanning trees and
  the `2 * π / 3` 3-vertex path optimality theorem.
* `PaperLib.SpaceForm.IsIntermediateTree`, `PaperLib.SpaceForm.isIntermediateTree_iff`,
  `PaperLib.SpaceForm.isIntermediateTree_starGraph_of_isFermatPoint`: intermediate trees for fixed
  topologies.
* `PaperLib.SpaceForm.IsFermatTree`, `PaperLib.SpaceForm.isFermatTree_iff`,
  `PaperLib.SpaceForm.IsIntermediateTree.isFermatTree`,
  `PaperLib.SpaceForm.isIntermediateTree_of_isFermatTree_of_zero`: Fermat trees and Euclidean global
  intermediate optimality.
* `PaperLib.SpaceForm.IsSteinerTree`, `PaperLib.SpaceForm.isSteinerTree_iff`,
  `PaperLib.SpaceForm.IsFullSteinerTree`, `PaperLib.SpaceForm.isFullSteinerTree_iff`: Steiner and
  full Steiner minimal trees.
-/

public section
noncomputable section

open Filter Function Metric Set SpaceForm
open scoped RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Total Edge Length of a Space-Form Graph Realization -/

section TreeLength

variable {V : Type*} [Fintype V] {n : ℕ} {c : ℝ}

/-- Total intrinsic geodesic edge length of a vertex placement `pos : V → Space n c` along a
finite simple graph `G : SimpleGraph V`. -/
def treeLength (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → Space n c) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ dist (pos x) (pos y), fun _ _ ↦ dist_comm _ _⟩ e

/-- Definitional unfolding of `PaperLib.SpaceForm.treeLength`. -/
theorem treeLength_def (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → Space n c) :
    treeLength G pos =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y ↦ dist (pos x) (pos y), fun _ _ ↦ dist_comm _ _⟩ e := by
  rfl

/-- `PaperLib.SpaceForm.treeLength` is nonnegative. -/
theorem treeLength_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → Space n c) :
    0 ≤ treeLength G pos := by
  rw [treeLength_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => exact dist_nonneg (x := pos x) (y := pos y)

/-- `PaperLib.SpaceForm.treeLength` depends only on the values of `pos`. -/
theorem treeLength_congr_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {pos₁ pos₂ : V → Space n c} (h : ∀ v, pos₁ v = pos₂ v) :
    treeLength G pos₁ = treeLength G pos₂ := by
  simp [treeLength_def, h]

/-- `PaperLib.SpaceForm.treeLength` is independent of the `DecidableRel G.Adj` instance. -/
theorem treeLength_congr_decidable (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) (pos : V → Space n c) :
    @treeLength V _ n c G inst₁ pos = @treeLength V _ n c G inst₂ pos := by
  simp only [treeLength_def, SimpleGraph.edgeFinset]
  congr 1; ext e; simp

end TreeLength

/-! ### 2. Star Trees and Two-Edge Path Trees -/

section CanonicalTrees

/-- The star simple graph on `ι ⊕ Unit` connecting the central hub `.inr ()` to every leaf
`.inl i`. -/
def starGraph (ι : Type*) : SimpleGraph (ι ⊕ Unit) where
  Adj u v := match u, v with
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp at h ⊢⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp] theorem starGraph_adj_inl_inr (ι : Type*) (i : ι) (u : Unit) :
    (starGraph ι).Adj (.inl i) (.inr u) := trivial

@[simp] theorem starGraph_adj_inr_inl (ι : Type*) (u : Unit) (i : ι) :
    (starGraph ι).Adj (.inr u) (.inl i) := trivial

@[simp] theorem not_starGraph_adj_inl_inl (ι : Type*) (i j : ι) :
    ¬ (starGraph ι).Adj (.inl i) (.inl j) := not_false

theorem not_starGraph_adj_inr_inr (ι : Type*) (u v : Unit) :
    ¬ (starGraph ι).Adj (.inr u) (.inr v) := not_false

/-- `starGraph ι` is a tree. -/
theorem isTree_starGraph (ι : Type*) : (starGraph ι).IsTree where
  connected := ⟨fun u v ↦ by
    have hto : ∀ w : ι ⊕ Unit, (starGraph ι).Reachable w (.inr ()) := fun w ↦ by
      rcases w with i | ⟨⟩
      · exact SimpleGraph.Adj.reachable trivial
      · exact SimpleGraph.Reachable.refl _
    exact (hto u).trans (hto v).symm⟩
  isAcyclic := by
    intro v p hp
    have hedge := hp.isTrail.edges_nodup
    cases v with
    | inr u =>
      rcases u with ⟨⟩
      cases p with
      | nil => exact hp.ne_nil rfl
      | @cons _ w₁ _ h₁ p₁ =>
        cases w₁ with
        | inr u₁ => cases h₁
        | inl i₁ =>
          cases p₁ with
          | @cons _ w₂ _ h₂ p₂ =>
            cases w₂ with
            | inl i₂ => cases h₂
            | inr u₂ =>
              rcases u₂ with ⟨⟩
              simp [Sym2.eq_swap] at hedge
    | inl i =>
      cases p with
      | nil => exact hp.ne_nil rfl
      | @cons _ w₁ _ h₁ p₁ =>
        cases w₁ with
        | inl i₁ => cases h₁
        | inr u₁ =>
          rcases u₁ with ⟨⟩
          cases p₁ with
          | @cons _ w₂ _ h₂ p₂ =>
            cases w₂ with
            | inr u₂ => cases h₂
            | inl i₂ =>
              cases p₂ with
              | nil => simp [Sym2.eq_swap] at hedge
              | @cons _ w₃ _ h₃ p₃ =>
                cases w₃ with
                | inl i₃ => cases h₃
                | inr u₃ =>
                  rcases u₃ with ⟨⟩
                  simp [Sym2.eq_swap] at hedge

/-- The total length of `starGraph ι` with center at `o` and leaves at `V i` equals
`fermatObj V o`. -/
theorem treeLength_starGraph_eq_fermatObj {ι : Type*} [Fintype ι]
    [DecidableRel (starGraph ι).Adj] {n : ℕ} {c : ℝ}
    (V : ι → Space n c) (o : Space n c) :
    treeLength (starGraph ι) (Sum.elim V fun _ ↦ o) = fermatObj V o := by
  classical
  rw [treeLength_congr_decidable (starGraph ι) _ (inferInstanceAs (DecidableRel (starGraph ι).Adj)),
    treeLength_def, fermatObj_def]
  have hedge : (starGraph ι).edgeFinset =
      Finset.univ.image (fun i : ι ↦ s((.inl i : ι ⊕ Unit), (.inr () : ι ⊕ Unit))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_univ, true_and, Sym2.eq_iff]
      cases x <;> cases y <;> simp [starGraph]
  rw [hedge, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [dist_comm]
  · intro i _ j _ hij
    simp only [Sym2.eq_iff, Sum.inl.injEq, reduceCtorEq, and_false, or_false] at hij
    exact hij.1

/-- The 2-edge path simple graph `0 — 1 — 2` on `Fin 3`. -/
def pathTwoGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp] theorem pathTwoGraph_adj_iff (i j : Fin 3) :
    pathTwoGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rfl

/-- `pathTwoGraph` on `Fin 3` is a tree. -/
theorem isTree_pathTwoGraph : pathTwoGraph.IsTree where
  connected := ⟨fun i j ↦ by
    have h01 : pathTwoGraph.Reachable 0 1 := SimpleGraph.Adj.reachable (by simp [pathTwoGraph])
    have h12 : pathTwoGraph.Reachable 1 2 := SimpleGraph.Adj.reachable (by simp [pathTwoGraph])
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · exact h01
    · exact h01.trans h12
    · exact h01.symm
    · exact SimpleGraph.Reachable.refl 1
    · exact h12
    · exact (h01.trans h12).symm
    · exact h12.symm
    · exact SimpleGraph.Reachable.refl 2⟩
  isAcyclic := by
    intro v p hp
    have hedge := hp.isTrail.edges_nodup
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ w₁ _ h₁ p₁ =>
      cases p₁ with
      | nil => exact pathTwoGraph.loopless.irrefl v h₁
      | @cons _ w₂ _ h₂ p₂ =>
        cases p₂ with
        | nil => simp [Sym2.eq_swap] at hedge
        | @cons _ w₃ _ h₃ p₃ =>
          cases p₃ with
          | nil =>
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons,
              Sym2.eq_iff, not_or] at hedge
            fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
              simp [pathTwoGraph] at h₁ h₂ h₃ hedge
          | @cons _ w₄ _ h₄ p₄ =>
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons,
              Sym2.eq_iff, not_or] at hedge
            fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> fin_cases w₃ <;> fin_cases w₄ <;>
              simp [pathTwoGraph] at h₂ h₃ h₄ hedge

/-- Total length of `pathTwoGraph` on `P : Fin 3 → Space n c` is
`dist (P 1) (P 0) + dist (P 1) (P 2)`. -/
theorem treeLength_pathTwoGraph_eq [DecidableRel pathTwoGraph.Adj] {n : ℕ} {c : ℝ}
    (P : Fin 3 → Space n c) :
    treeLength pathTwoGraph P = dist (P 1) (P 0) + dist (P 1) (P 2) := by
  classical
  rw [treeLength_congr_decidable pathTwoGraph _ (inferInstanceAs (DecidableRel pathTwoGraph.Adj)),
    treeLength_def]
  have hedge : pathTwoGraph.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases i <;> fin_cases j <;> simp [pathTwoGraph]
  rw [hedge, Finset.sum_pair (by decide)]
  simp [dist_comm]

end CanonicalTrees

/-! ### 3. Minimal Spanning, Intermediate, Fermat, and Steiner Trees -/

section TreeClasses

variable {Vterm Vadd : Type*} [Fintype Vterm] [Fintype Vadd] {n : ℕ} {c : ℝ}

/-- `G : SimpleGraph Vterm` is a minimal spanning tree for `P : Vterm → Space n c` if `G` is a
tree and `treeLength G P ≤ treeLength G' P` for every spanning tree `G'` on `Vterm`. -/
def IsMinimalSpanningTree (G : SimpleGraph Vterm) [DecidableRel G.Adj]
    (P : Vterm → Space n c) : Prop :=
  G.IsTree ∧ ∀ (G' : SimpleGraph Vterm) [DecidableRel G'.Adj], G'.IsTree →
    treeLength G P ≤ treeLength G' P

@[grind =] theorem isMinimalSpanningTree_iff {G : SimpleGraph Vterm} [DecidableRel G.Adj]
    {P : Vterm → Space n c} :
    IsMinimalSpanningTree G P ↔ G.IsTree ∧ ∀ (G' : SimpleGraph Vterm) [DecidableRel G'.Adj],
      G'.IsTree → treeLength G P ≤ treeLength G' P := by rfl

/-- `(G, pos)` is an intermediate tree for `(G, P)` in `K` if `G` is a tree on `Vterm ⊕ Vadd`,
`pos` extends `P` with image in `K`, and `pos` minimizes `treeLength G` among all such
realizations. -/
def IsIntermediateTree (G : SimpleGraph (Vterm ⊕ Vadd)) [DecidableRel G.Adj]
    (P : Vterm → Space n c) (pos : Vterm ⊕ Vadd → Space n c) (K : Set (Space n c)) : Prop :=
  G.IsTree ∧ (∀ v, pos (.inl v) = P v) ∧ Set.range pos ⊆ K ∧
    ∀ pos' : Vterm ⊕ Vadd → Space n c, (∀ v, pos' (.inl v) = P v) → Set.range pos' ⊆ K →
      treeLength G pos ≤ treeLength G pos'

@[grind =] theorem isIntermediateTree_iff {G : SimpleGraph (Vterm ⊕ Vadd)} [DecidableRel G.Adj]
    {P : Vterm → Space n c} {pos : Vterm ⊕ Vadd → Space n c} {K : Set (Space n c)} :
    IsIntermediateTree G P pos K ↔ G.IsTree ∧ (∀ v, pos (.inl v) = P v) ∧ Set.range pos ⊆ K ∧
      ∀ pos' : Vterm ⊕ Vadd → Space n c, (∀ v, pos' (.inl v) = P v) → Set.range pos' ⊆ K →
        treeLength G pos ≤ treeLength G pos' := by rfl

/-- `(G, pos)` is a Fermat tree in `K` if `G` is a tree extending `P` in `K` and at every added
vertex `s : Vadd`, `pos (.inr s)` minimizes the local star objective over `K`. -/
def IsFermatTree (G : SimpleGraph (Vterm ⊕ Vadd)) [DecidableRel G.Adj]
    (P : Vterm → Space n c) (pos : Vterm ⊕ Vadd → Space n c) (K : Set (Space n c)) : Prop :=
  G.IsTree ∧ (∀ v, pos (.inl v) = P v) ∧ Set.range pos ⊆ K ∧
    ∀ s : Vadd, ∀ x ∈ K,
      fermatObj (fun w : G.neighborSet (.inr s) ↦ pos w.1) (pos (.inr s)) ≤
        fermatObj (fun w : G.neighborSet (.inr s) ↦ pos w.1) x

@[grind =] theorem isFermatTree_iff {G : SimpleGraph (Vterm ⊕ Vadd)} [DecidableRel G.Adj]
    {P : Vterm → Space n c} {pos : Vterm ⊕ Vadd → Space n c} {K : Set (Space n c)} :
    IsFermatTree G P pos K ↔ G.IsTree ∧ (∀ v, pos (.inl v) = P v) ∧ Set.range pos ⊆ K ∧
      ∀ s : Vadd, ∀ x ∈ K,
        fermatObj (fun w : G.neighborSet (.inr s) ↦ pos w.1) (pos (.inr s)) ≤
          fermatObj (fun w : G.neighborSet (.inr s) ↦ pos w.1) x := by rfl

/-- `(G, pos)` is a Steiner minimal tree for `P` in `K` if `G` is a tree extending `P` in `K`
that achieves minimal length over all trees `G'` on `Vterm ⊕ Fin m'` (`m' : ℕ`) extending `P`
in `K`. -/
def IsSteinerTree (G : SimpleGraph (Vterm ⊕ Vadd)) [DecidableRel G.Adj]
    (P : Vterm → Space n c) (pos : Vterm ⊕ Vadd → Space n c) (K : Set (Space n c)) : Prop :=
  G.IsTree ∧ (∀ v, pos (.inl v) = P v) ∧ Set.range pos ⊆ K ∧
    ∀ {m' : ℕ} (G' : SimpleGraph (Vterm ⊕ Fin m')) [DecidableRel G'.Adj]
      (pos' : Vterm ⊕ Fin m' → Space n c),
      G'.IsTree → (∀ v, pos' (.inl v) = P v) → Set.range pos' ⊆ K →
        treeLength G pos ≤ treeLength G' pos'

@[grind =] theorem isSteinerTree_iff {G : SimpleGraph (Vterm ⊕ Vadd)} [DecidableRel G.Adj]
    {P : Vterm → Space n c} {pos : Vterm ⊕ Vadd → Space n c} {K : Set (Space n c)} :
    IsSteinerTree G P pos K ↔ G.IsTree ∧ (∀ v, pos (.inl v) = P v) ∧ Set.range pos ⊆ K ∧
      ∀ {m' : ℕ} (G' : SimpleGraph (Vterm ⊕ Fin m')) [DecidableRel G'.Adj]
        (pos' : Vterm ⊕ Fin m' → Space n c),
        G'.IsTree → (∀ v, pos' (.inl v) = P v) → Set.range pos' ⊆ K →
          treeLength G pos ≤ treeLength G' pos' := by rfl

/-- `(G, pos)` is a full Steiner tree for `P` in `K` if it is a Steiner tree in `K` in which
every terminal vertex has degree `1` and every added vertex has degree `3`. -/
def IsFullSteinerTree (G : SimpleGraph (Vterm ⊕ Vadd)) [DecidableRel G.Adj]
    (P : Vterm → Space n c) (pos : Vterm ⊕ Vadd → Space n c) (K : Set (Space n c)) : Prop :=
  IsSteinerTree G P pos K ∧ (∀ v : Vterm, G.degree (.inl v) = 1) ∧
    ∀ s : Vadd, G.degree (.inr s) = 3

@[grind =] theorem isFullSteinerTree_iff {G : SimpleGraph (Vterm ⊕ Vadd)} [DecidableRel G.Adj]
    {P : Vterm → Space n c} {pos : Vterm ⊕ Vadd → Space n c} {K : Set (Space n c)} :
    IsFullSteinerTree G P pos K ↔ IsSteinerTree G P pos K ∧
      (∀ v : Vterm, G.degree (.inl v) = 1) ∧ ∀ s : Vadd, G.degree (.inr s) = 3 := by rfl

/-! ### 4. Bridging Theorems Between Fermat, Intermediate, and Spanning Trees -/

/-- A global Fermat point `o` of `P` yields an intermediate star tree on `Vterm ⊕ Unit`. -/
theorem isIntermediateTree_starGraph_of_isFermatPoint
    [DecidableRel (starGraph Vterm).Adj]
    {P : Vterm → Space n c} {o : Space n c} (ho : IsFermatPoint P o) :
    IsIntermediateTree (starGraph Vterm) P (Sum.elim P fun _ ↦ o) Set.univ := by
  classical
  refine ⟨isTree_starGraph Vterm, fun _ ↦ rfl, Set.subset_univ _, fun pos' hP _ ↦ ?_⟩
  have hpos' : pos' = Sum.elim P (fun _ ↦ pos' (.inr ())) := by
    ext x
    rcases x with v | ⟨⟩
    · exact hP v
    · rfl
  rw [treeLength_starGraph_eq_fermatObj, hpos', treeLength_starGraph_eq_fermatObj]
  exact isFermatPoint_iff.mp ho (pos' (.inr ()))

/-- For three points `P : Fin 3 → Space n c` with `P 0 ≠ P 1`, `P 2 ≠ P 1`, and
`angle (P 1) (P 0) (P 2) ≥ 2 * π / 3` (and `dist (P 1) (P 0), dist (P 1) (P 2) ≤ π / (6 * √c)`
when `0 < c`), `pathTwoGraph` is a minimal spanning tree on `Fin 3`. -/
theorem isMinimalSpanningTree_pathTwoGraph_of_angle_ge [DecidableRel pathTwoGraph.Adj]
    {P : Fin 3 → Space n c} (h0 : P 0 ≠ P 1) (h2 : P 2 ≠ P 1)
    (hc0 : 0 < c → dist (P 1) (P 0) < Real.pi / Real.sqrt c)
    (hc2 : 0 < c → dist (P 1) (P 2) < Real.pi / Real.sqrt c)
    (hang : 2 * Real.pi / 3 ≤ Space.angle (P 1) (P 0) (P 2))
    (hreg : c ≤ 0 ∨
      (0 < c ∧ dist (P 1) (P 0) ≤ Real.pi / (6 * Real.sqrt c) ∧
        dist (P 1) (P 2) ≤ Real.pi / (6 * Real.sqrt c))) :
    IsMinimalSpanningTree pathTwoGraph P := by
  classical
  refine ⟨isTree_pathTwoGraph, fun G' _ hG' ↦ ?_⟩
  rw [treeLength_pathTwoGraph_eq]
  have hferm : IsUniqueFermatPoint (fun i : Fin 3 ↦ ![P 1, P 0, P 2] i) (P 1) :=
    isUniqueFermatPoint_degreeTwo_of_angle_ge h0 h2 hc0 hc2 hang (hreg.imp_right Or.inl)
  have hle0 : dist (P 1) (P 0) + dist (P 1) (P 2) ≤ dist (P 0) (P 1) + dist (P 0) (P 2) := by
    have h := isFermatPoint_iff.mp hferm.isFermatPoint (P 0)
    simp [fermatObj_def, Fin.sum_univ_three] at h
    linarith [dist_comm (P 0) (P 1)]
  have hle2 : dist (P 1) (P 0) + dist (P 1) (P 2) ≤ dist (P 2) (P 1) + dist (P 2) (P 0) := by
    have h := isFermatPoint_iff.mp hferm.isFermatPoint (P 2)
    simp [fermatObj_def, Fin.sum_univ_three] at h
    linarith [dist_comm (P 2) (P 1)]
  have hcard : G'.edgeFinset.card = 2 := by
    have h := hG'.card_edgeFinset
    simpa using h
  have hsub : G'.edgeFinset ⊆ ({s((0 : Fin 3), 1), s((1 : Fin 3), 2), s((0 : Fin 3), 2)} :
      Finset (Sym2 (Fin 3))) := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : G'.Adj i j := SimpleGraph.mem_edgeFinset.mp he
      have hne : i ≠ j := G'.ne_of_adj hadj
      fin_cases i <;> fin_cases j <;> simp at hne ⊢
  rw [treeLength_congr_decidable G' _ (inferInstanceAs (DecidableRel G'.Adj)), treeLength_def]
  have hcases : G'.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} ∨
      G'.edgeFinset = {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} ∨
      G'.edgeFinset = {s((1 : Fin 3), 2), s((0 : Fin 3), 2)} := by
    have hcard_mem : G'.edgeFinset ∈
        ({s((0 : Fin 3), 1), s((1 : Fin 3), 2), s((0 : Fin 3), 2)} :
          Finset (Sym2 (Fin 3))).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
    simp only [Finset.mem_powersetCard] at hcard_mem
    have h01_or : s((0 : Fin 3), 1) ∈ G'.edgeFinset ∨ s((0 : Fin 3), 1) ∉ G'.edgeFinset := by
      exact Classical.em _
    have h12_or : s((1 : Fin 3), 2) ∈ G'.edgeFinset ∨ s((1 : Fin 3), 2) ∉ G'.edgeFinset := by
      exact Classical.em _
    have h02_or : s((0 : Fin 3), 2) ∈ G'.edgeFinset ∨ s((0 : Fin 3), 2) ∉ G'.edgeFinset := by
      exact Classical.em _
    rcases h01_or with h01 | h01 <;> rcases h12_or with h12 | h12 <;>
      rcases h02_or with h02 | h02
    · exfalso
      have hsub3 : ({s((0 : Fin 3), 1), s((1 : Fin 3), 2), s((0 : Fin 3), 2)} :
          Finset (Sym2 (Fin 3))) ⊆ G'.edgeFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hle3 := Finset.card_le_card hsub3
      have hc3 : ({s((0 : Fin 3), 1), s((1 : Fin 3), 2), s((0 : Fin 3), 2)} :
          Finset (Sym2 (Fin 3))).card = 3 := by decide
      omega
    · left; refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hcard])
      have hx' := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx h02
    · right; left; refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hcard])
      have hx' := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx h12
      · exact Or.inr rfl
    · exfalso
      have hsub1 : G'.edgeFinset ⊆ {s((0 : Fin 3), 1)} := fun x hx ↦ by
        have hx' := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl <;> first | rfl | exact absurd hx ‹_›
      have := Finset.card_le_card hsub1; simp [hcard] at this
    · right; right; refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hcard])
      have hx' := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact absurd hx h01
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exfalso
      have hsub1 : G'.edgeFinset ⊆ {s((1 : Fin 3), 2)} := fun x hx ↦ by
        have hx' := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl <;> first | rfl | exact absurd hx ‹_›
      have := Finset.card_le_card hsub1; simp [hcard] at this
    · exfalso
      have hsub1 : G'.edgeFinset ⊆ {s((0 : Fin 3), 2)} := fun x hx ↦ by
        have hx' := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl <;> first | rfl | exact absurd hx ‹_›
      have := Finset.card_le_card hsub1; simp [hcard] at this
    · exfalso
      have hsub0 : G'.edgeFinset ⊆ ∅ := fun x hx ↦ by
        have hx' := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl <;> exact absurd hx ‹_›
      have := Finset.card_le_card hsub0; simp [hcard] at this
  rcases hcases with h1 | h2' | h3
  · rw [h1, Finset.sum_pair (by decide)]; simp [dist_comm]
  · rw [h2', Finset.sum_pair (by decide)]; simp [dist_comm] at hle0 ⊢; linarith
  · rw [h3, Finset.sum_pair (by decide)]; simp [dist_comm] at hle2 ⊢; linarith

/-- Every intermediate tree in `K` is a Fermat tree in `K`. -/
theorem IsIntermediateTree.isFermatTree
    {G : SimpleGraph (Vterm ⊕ Vadd)} [DecidableRel G.Adj]
    {P : Vterm → Space n c} {pos : Vterm ⊕ Vadd → Space n c} {K : Set (Space n c)}
    (h : IsIntermediateTree G P pos K) : IsFermatTree G P pos K := by
  classical
  rcases h with ⟨htree, hP, hK, hmin⟩
  refine ⟨htree, hP, hK, fun s x hxK ↦ ?_⟩
  let pos' : Vterm ⊕ Vadd → Space n c := Function.update pos (.inr s) x
  have hP' : ∀ v, pos' (.inl v) = P v := fun v ↦ by simp [pos', hP v]
  have hK' : Set.range pos' ⊆ K := by
    rintro _ ⟨u, rfl⟩
    by_cases hu : u = .inr s
    · subst hu; simpa [pos'] using hxK
    · simp only [pos', Function.update_of_ne hu]
      exact hK ⟨u, rfl⟩
  have hlen := hmin pos' hP' hK'
  rw [treeLength_congr_decidable G _ (inferInstanceAs (DecidableRel G.Adj))] at hlen
  simp only [treeLength_def] at hlen
  let fpos : Sym2 (Vterm ⊕ Vadd) → ℝ :=
    Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun _ _ ↦ dist_comm _ _⟩
  let fpos' : Sym2 (Vterm ⊕ Vadd) → ℝ :=
    Sym2.lift ⟨fun u v ↦ dist (pos' u) (pos' v), fun _ _ ↦ dist_comm _ _⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not G.edgeFinset
    (fun e : Sym2 (Vterm ⊕ Vadd) ↦ (.inr s : Vterm ⊕ Vadd) ∈ e) fpos
  have hsplit' := Finset.sum_filter_add_sum_filter_not G.edgeFinset
    (fun e : Sym2 (Vterm ⊕ Vadd) ↦ (.inr s : Vterm ⊕ Vadd) ∈ e) fpos'
  have hsame : ∑ e ∈ G.edgeFinset with ¬ (.inr s : Vterm ⊕ Vadd) ∈ e, fpos e =
      ∑ e ∈ G.edgeFinset with ¬ (.inr s : Vterm ⊕ Vadd) ∈ e, fpos' e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hnot : (.inr s : Vterm ⊕ Vadd) ∉ e := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ≠ .inr s := fun h ↦ hnot (h ▸ Sym2.mem_mk_left u v)
      have hv : v ≠ .inr s := fun h ↦ hnot (h ▸ Sym2.mem_mk_right u v)
      simp [fpos, fpos', pos', Function.update_of_ne hu, Function.update_of_ne hv]
  have hinc : ∀ g : Vterm ⊕ Vadd → Space n c,
      ∑ e ∈ G.edgeFinset with (.inr s : Vterm ⊕ Vadd) ∈ e,
        Sym2.lift ⟨fun u v ↦ dist (g u) (g v), fun _ _ ↦ dist_comm _ _⟩ e =
      fermatObj (fun w : G.neighborSet (.inr s) ↦ g w.1) (g (.inr s)) := by
    intro g
    rw [fermatObj_def]
    symm
    refine Finset.sum_bij (fun (w : G.neighborSet (.inr s)) _ ↦ s((.inr s : Vterm ⊕ Vadd), w.1))
      ?_ ?_ ?_ ?_
    · intro w _
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.mem_iff, true_or, and_true]
      exact w.2
    · intro w₁ _ w₂ _ h
      simp only [Sym2.eq_iff, true_and] at h
      rcases h with h | ⟨h1, _⟩
      · exact Subtype.ext h
      · exact absurd h1 (G.ne_of_adj w₂.2)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hmem⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff] at heG hmem
        rcases hmem with rfl | rfl
        · exact ⟨⟨v, heG⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨u, heG.symm⟩, Finset.mem_univ _, Sym2.eq_swap⟩
    · intro w _
      simp [dist_comm]
  have hinc0 : ∑ e ∈ G.edgeFinset with (.inr s : Vterm ⊕ Vadd) ∈ e, fpos e =
      fermatObj (fun w : G.neighborSet (.inr s) ↦ pos w.1) (pos (.inr s)) := hinc pos
  have hinc1 : ∑ e ∈ G.edgeFinset with (.inr s : Vterm ⊕ Vadd) ∈ e, fpos' e =
      fermatObj (fun w : G.neighborSet (.inr s) ↦ pos' w.1) (pos' (.inr s)) := hinc pos'
  have hnbr : fermatObj (fun w : G.neighborSet (.inr s) ↦ pos' w.1) (pos' (.inr s)) =
      fermatObj (fun w : G.neighborSet (.inr s) ↦ pos w.1) x := by
    simp only [fermatObj_def, pos', Function.update_self]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw : w.1 ≠ .inr s := G.ne_of_adj w.2.symm
    simp [Function.update_of_ne hw]
  linarith

private lemma tangentCast_unitDir_euclidean {n : ℕ} {p q : Space n 0}
    {xp xq : EuclideanSpace ℝ (Fin n)} (hp : p = .euclidean rfl xp) (hq : q = .euclidean rfl xq)
    (hpq : p ≠ q) (h : p = .euclidean rfl xp) :
    Space.tangentCast h (Space.unitDir p q) = (dist xp xq)⁻¹ • (xq - xp) := by
  have hd_pos : 0 < dist xp xq := dist_pos.mpr fun heq ↦ hpq (by rw [hp, hq, heq])
  have hn : ‖Space.unitDir p q‖ = 1 :=
    Space.norm_unitDir hpq.symm (fun h0 ↦ absurd h0 (lt_irrefl 0))
  let u : Metric.sphere (0 : Space.TangentAt p) 1 :=
    ⟨Space.unitDir p q, mem_sphere_zero_iff_norm.mpr hn⟩
  have hray := congrArg (Space.euclideanEquiv rfl)
    (Space.geodesicRay_unitDir_dist hpq.symm (fun h0 ↦ absurd h0 (lt_irrefl 0)))
  have hray' : Space.geodesicRay (.euclidean rfl xp)
      ⟨Space.tangentCast h u.1, by simp [u, hn]⟩ (dist p q) =
      Space.geodesicRay p u (dist p q) := by
    subst hp; simp [Space.tangentCast_rfl]
  have hq_eq : Space.euclideanEquiv rfl q = xq := by rw [hq, Space.euclideanEquiv_apply]
  rw [← hray', Space.euclideanEquiv_geodesicRay, hq_eq] at hray
  have hdist : dist p q = dist xp xq := by
    rw [hp, hq, ← (Space.euclideanEquiv rfl).dist_eq]; simp [Space.euclideanEquiv_apply]
  rw [hdist] at hray
  have hsub : dist xp xq • Space.tangentCast h (Space.unitDir p q) = xq - xp := by
    calc dist xp xq • Space.tangentCast h (Space.unitDir p q)
        = (xp + dist xp xq • Space.tangentCast h u.1) - xp := by simp [u]
      _ = xq - xp := by rw [hray]
  rw [← hsub, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]

/-- In Euclidean space (`c = 0`), every edge-nondegenerate Fermat tree on `Set.univ` is a global
intermediate tree. -/
theorem isIntermediateTree_of_isFermatTree_of_zero {G : SimpleGraph (Vterm ⊕ Vadd)}
    [DecidableRel G.Adj] {P : Vterm → Space n 0} {pos : Vterm ⊕ Vadd → Space n 0}
    (hferm : IsFermatTree G P pos Set.univ)
    (hnondeg : ∀ u v, G.Adj u v → pos u ≠ pos v) :
    IsIntermediateTree G P pos Set.univ := by
  classical
  rcases hferm with ⟨htree, hP, hK, hloc⟩
  refine ⟨htree, hP, hK, fun pos' hP' _ ↦ ?_⟩
  rw [treeLength_congr_decidable G _ (inferInstanceAs (DecidableRel G.Adj)), treeLength_def,
    treeLength_def]
  let posEuc : Vterm ⊕ Vadd → EuclideanSpace ℝ (Fin n) := fun u ↦ Space.euclideanEquiv rfl (pos u)
  let posEuc' : Vterm ⊕ Vadd → EuclideanSpace ℝ (Fin n) := fun u ↦ Space.euclideanEquiv rfl (pos' u)
  have hpos_eq : ∀ u : Vterm ⊕ Vadd, pos u = .euclidean rfl (posEuc u) := fun u ↦ by
    have h := (Space.euclideanEquiv (rfl : (0 : ℝ) = 0)).symm_apply_apply (pos u)
    rw [Space.euclideanEquiv_symm_apply] at h
    exact h.symm
  let eucDir : (Vterm ⊕ Vadd) → (Vterm ⊕ Vadd) → EuclideanSpace ℝ (Fin n) := fun u v ↦
    (dist (posEuc u) (posEuc v))⁻¹ • (posEuc v - posEuc u)
  have hdist_euc : ∀ u v, dist (posEuc u) (posEuc v) = dist (pos u) (pos v) := fun u v ↦
    (Space.euclideanEquiv rfl).dist_eq (pos u) (pos v)
  have heucDir_norm : ∀ u v, G.Adj u v → ‖eucDir u v‖ = 1 := fun u v hadj ↦ by
    have huv : posEuc v ≠ posEuc u := fun h ↦
      (hnondeg u v hadj).symm ((Space.euclideanEquiv rfl).injective h)
    have hd : 0 < dist (posEuc v) (posEuc u) := dist_pos.mpr huv
    rw [norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (dist_nonneg (x := posEuc u) (y := posEuc v))),
      ← dist_eq_norm, dist_comm, inv_mul_cancel₀ hd.ne']
  have hbal : ∀ s : Vadd,
      ∑ w ∈ G.neighborFinset (.inr s), eucDir (.inr s) w = 0 := by
    intro s
    have hmin : IsFermatPoint (fun w : G.neighborSet (.inr s) ↦ pos w.1) (pos (.inr s)) :=
      isFermatPoint_iff.mpr fun x ↦ hloc s x (Set.mem_univ x)
    have hkne : ∀ w : G.neighborSet (.inr s), pos w.1 ≠ pos (.inr s) :=
      fun w ↦ (hnondeg (.inr s) w.1 w.2).symm
    have hb := (isBalancedAt_iff.mp
      (isBalancedAt_of_isFermatPoint hmin hkne (fun h ↦ absurd h (lt_irrefl 0)))).2.2
    have hb' : ∑ w ∈ G.neighborFinset (.inr s), Space.unitDir (pos (.inr s)) (pos w) = 0 := by
      rw [← Finset.sum_coe_sort (G.neighborFinset (.inr s))]
      refine Finset.sum_bij
        (fun (w : G.neighborFinset (.inr s)) _ ↦
          (⟨w.1, (SimpleGraph.mem_neighborFinset _ _ _).mp w.2⟩ : G.neighborSet (.inr s)))
        ?_ ?_ ?_ ?_ |>.trans hb
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ _ w₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro w _
        exact ⟨⟨w.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr w.2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hunit_eq : ∀ w ∈ G.neighborFinset (.inr s),
        Space.tangentCast (hpos_eq (.inr s)) (Space.unitDir (pos (.inr s)) (pos w)) =
          eucDir (.inr s) w := fun w hw ↦
      tangentCast_unitDir_euclidean (hpos_eq (.inr s)) (hpos_eq w)
        (hnondeg (.inr s) w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)) (hpos_eq (.inr s))
    have hcast_sum := congrArg (Space.tangentCast (hpos_eq (.inr s))) hb'
    rw [map_sum, map_zero] at hcast_sum
    have hsum_congr : ∑ w ∈ G.neighborFinset (.inr s),
        Space.tangentCast (hpos_eq (.inr s)) (Space.unitDir (pos (.inr s)) (pos w)) =
        ∑ w ∈ G.neighborFinset (.inr s), eucDir (.inr s) w :=
      Finset.sum_congr rfl fun w hw ↦ hunit_eq w hw
    rwa [hsum_congr] at hcast_sum
  have hdir_eq : ∀ u v : Vterm ⊕ Vadd,
      posEuc v - posEuc u = dist (pos u) (pos v) • eucDir u v := by
    intro u v
    by_cases huv : posEuc v = posEuc u
    · have hpu : pos v = pos u := (Space.euclideanEquiv rfl).injective huv
      simp [eucDir, huv, hpu]
    · have hd : 0 < dist (posEuc u) (posEuc v) := dist_pos.mpr (Ne.symm huv)
      dsimp [eucDir]
      rw [← hdist_euc u v, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hedge_low : ∀ u v, G.Adj u v →
      dist (pos u) (pos v) +
        ⟪eucDir u v, (posEuc' v - posEuc v) - (posEuc' u - posEuc u)⟫ ≤
        dist (pos' u) (pos' v) := by
    intro u v hadj
    have hnorm1 : ‖eucDir u v‖ = 1 := heucDir_norm u v hadj
    have hd : dist (pos u) (pos v) +
        ⟪eucDir u v, (posEuc' v - posEuc v) - (posEuc' u - posEuc u)⟫ =
        ⟪eucDir u v, posEuc' v - posEuc' u⟫ := by
      have hdiff : posEuc' v - posEuc' u =
          (posEuc v - posEuc u) + ((posEuc' v - posEuc v) - (posEuc' u - posEuc u)) := by abel
      rw [hdiff, inner_add_right, hdir_eq u v, inner_smul_right, real_inner_self_eq_norm_sq,
        hnorm1, one_pow, mul_one]
    rw [hd]
    calc ⟪eucDir u v, posEuc' v - posEuc' u⟫
        ≤ ‖eucDir u v‖ * ‖posEuc' v - posEuc' u‖ := real_inner_le_norm _ _
      _ = dist (pos' u) (pos' v) := by
          rw [hnorm1, one_mul, dist_comm, ← (Space.euclideanEquiv rfl).dist_eq, dist_eq_norm]
  have hunit_symm : ∀ u v, G.Adj u v → eucDir v u = -eucDir u v := by
    intro u v hadj
    have huv : pos v ≠ pos u := (hnondeg u v hadj).symm
    have hdpos : 0 < dist (pos u) (pos v) := dist_pos.mpr (Ne.symm huv)
    have h1 := hdir_eq u v
    have h2 := hdir_eq v u
    rw [dist_comm] at h2
    have hsum : dist (pos u) (pos v) • (eucDir u v + eucDir v u) = 0 := by
      rw [smul_add, ← h1, ← h2]; abel
    rcases smul_eq_zero.mp hsum with hd0 | hv0
    · exact absurd hd0 hdpos.ne'
    · exact eq_neg_of_add_eq_zero_right hv0
  let Δ : Vterm ⊕ Vadd → EuclideanSpace ℝ (Fin n) := fun u ↦ posEuc' u - posEuc u
  let ord : Vterm ⊕ Vadd ≃ Fin (Fintype.card (Vterm ⊕ Vadd)) := Fintype.equivFin (Vterm ⊕ Vadd)
  have hfilt_gen : ∀ f : (Vterm ⊕ Vadd) → (Vterm ⊕ Vadd) → ℝ,
      ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u, f u v =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : (Vterm ⊕ Vadd) × (Vterm ⊕ Vadd) ↦ G.Adj p.1 p.2),
        f p.1 p.2 := fun f ↦ by
    have hsub_eq : ∀ u : Vterm ⊕ Vadd,
        ∑ v ∈ G.neighborFinset u, f u v =
        ∑ v : Vterm ⊕ Vadd, if G.Adj u v then f u v else 0 := fun u ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hsub_eq]
    rw [← Finset.sum_product', Finset.sum_filter]
  have h2sum_eq : ∀ g : Vterm ⊕ Vadd → Space n 0,
      2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ dist (g u) (g v), fun _ _ ↦ dist_comm _ _⟩ e =
      ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u, dist (g u) (g v) := by
    intro g
    have hpair :
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : (Vterm ⊕ Vadd) × (Vterm ⊕ Vadd) ↦ G.Adj p.1 p.2),
          dist (g p.1) (g p.2) =
        ∑ p ∈ (G.edgeFinset ×ˢ ({false, true} : Finset Bool)),
          Sym2.lift ⟨fun u v ↦ dist (g u) (g v), fun _ _ ↦ dist_comm _ _⟩ p.1 := by
      refine Finset.sum_bij
        (fun (p : (Vterm ⊕ Vadd) × (Vterm ⊕ Vadd)) _ ↦
          (s(p.1, p.2), decide (ord p.1 < ord p.2))) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hp, by cases decide (ord u < ord v) <;> simp⟩
      · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Sym2.eq_iff, decide_eq_decide] at h
        rcases h with ⟨⟨rfl, rfl⟩ | ⟨h1, h2⟩, hord⟩
        · rfl
        · exfalso
          subst h1 h2
          have hne : ord u₁ ≠ ord v₁ := ord.injective.ne (G.ne_of_adj hp₁)
          omega
      · rintro ⟨e, b⟩ hp
        rcases Finset.mem_product.mp hp with ⟨he, hb⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          have hne : ord u ≠ ord v := ord.injective.ne (G.ne_of_adj hadj)
          rcases lt_trichotomy (ord u) (ord v) with hlt | heq | hgt
          · cases b
            · refine ⟨(v, u), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj.symm⟩, ?_⟩
              simp [Sym2.eq_swap, not_lt_of_gt hlt]
            · refine ⟨(u, v), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩, ?_⟩
              simp [hlt]
          · exact absurd heq hne
          · cases b
            · refine ⟨(u, v), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩, ?_⟩
              simp [not_lt_of_gt hgt]
            · refine ⟨(v, u), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj.symm⟩, ?_⟩
              simp [Sym2.eq_swap, hgt]
      · rintro ⟨u, v⟩ _; simp
    rw [hfilt_gen, hpair, Finset.sum_product_right, Finset.sum_pair (by decide), two_mul]
  have h2sum : 2 * ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun _ _ ↦ dist_comm _ _⟩ e ≤
      2 * ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ dist (pos' u) (pos' v), fun _ _ ↦ dist_comm _ _⟩ e := by
    rw [h2sum_eq pos, h2sum_eq pos']
    have hterm : ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u,
        ⟪eucDir u v, Δ v - Δ u⟫ = 0 := by
      have hsplit_inner : ∀ u : Vterm ⊕ Vadd,
          ∑ v ∈ G.neighborFinset u, ⟪eucDir u v, Δ v - Δ u⟫ =
            (∑ v ∈ G.neighborFinset u, ⟪eucDir u v, Δ v⟫) -
            ⟪∑ v ∈ G.neighborFinset u, eucDir u v, Δ u⟫ := by
        intro u
        simp only [inner_sub_right, Finset.sum_sub_distrib, sum_inner]
      simp_rw [hsplit_inner]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u,
          ⟪eucDir u v, Δ v⟫ =
          - ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u,
          ⟪eucDir u v, Δ u⟫ := by
        rw [hfilt_gen (fun u v ↦ ⟪eucDir u v, Δ v⟫), hfilt_gen (fun u v ↦ ⟪eucDir u v, Δ u⟫),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun (p : (Vterm ⊕ Vadd) × (Vterm ⊕ Vadd)) _ ↦ (p.2, p.1))
          ?_ ?_ ?_ ?_
        · rintro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact hp.symm
        · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          cases h; rfl
        · rintro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          exact ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp.symm⟩, rfl⟩
        · rintro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          dsimp
          rw [hunit_symm u v hp, inner_neg_left, neg_neg]
      have h2 : ∑ u : Vterm ⊕ Vadd,
          ⟪∑ v ∈ G.neighborFinset u, eucDir u v, Δ u⟫ = 0 := by
        rw [Fintype.sum_sum_type]
        have ht : ∑ t : Vterm,
            ⟪∑ v ∈ G.neighborFinset (.inl t), eucDir (.inl t) v, Δ (.inl t)⟫ = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by
            have hd0 : Δ (.inl t) = 0 := by
              dsimp [Δ, posEuc, posEuc']
              rw [hP t, hP' t, sub_self]
            rw [hd0, inner_zero_right]
        have ha : ∑ s : Vadd,
            ⟪∑ v ∈ G.neighborFinset (.inr s), eucDir (.inr s) v, Δ (.inr s)⟫ = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by rw [hbal s, inner_zero_left]
        linarith
      have h1' : ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u,
          ⟪eucDir u v, Δ v⟫ =
          - ∑ u : Vterm ⊕ Vadd,
          ⟪∑ v ∈ G.neighborFinset u, eucDir u v, Δ u⟫ := by
        simp_rw [← sum_inner] at h1
        exact h1
      linarith
    have hsum_add : ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u, dist (pos u) (pos v) =
        (∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u, dist (pos u) (pos v)) +
        ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u, ⟪eucDir u v, Δ v - Δ u⟫ := by
      rw [hterm, add_zero]
    calc ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u, dist (pos u) (pos v)
        = ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u,
            (dist (pos u) (pos v) + ⟪eucDir u v, Δ v - Δ u⟫) := by
          rw [hsum_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact (Finset.sum_add_distrib).symm
      _ ≤ ∑ u : Vterm ⊕ Vadd, ∑ v ∈ G.neighborFinset u, dist (pos' u) (pos' v) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
            hedge_low u v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
  linarith

end TreeClasses

end PaperLib.SpaceForm
