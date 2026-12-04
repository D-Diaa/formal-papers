/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Graph-Supported Matrices

This module defines `PaperLib.Matrix.IsGraphSupported`, characterizing square matrices whose
off-diagonal entries vanish outside the edges of a simple undirected graph, together with closure
properties, connected-component block structure, disjoint unions of graphs, and specializations to
path graphs (tridiagonal matrices) and star graphs (arrowhead matrices).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.IsGraphSupported`: predicate that `B : Matrix V V R` vanishes on non-adjacent
  distinct vertices of `G : SimpleGraph V`.
* `PaperLib.SimpleGraph.blockDiagGraph`: disjoint union of an indexed family of simple graphs on a
  product vertex type.

## Main results

* `PaperLib.Matrix.isGraphSupported_pathGraph_iff`: support on `SimpleGraph.pathGraph n`
  characterizes tridiagonal matrices.
* `PaperLib.Matrix.isGraphSupported_starGraph_iff`: support on `SimpleGraph.starGraph c`
  characterizes arrowhead matrices.
* `PaperLib.Matrix.IsGraphSupported.eq_zero_of_connectedComponentMk_ne`: a `G`-supported matrix
  vanishes between distinct connected components of `G`.
* `PaperLib.Matrix.isGraphSupported_blockDiagGraph_iff`: support on
  `PaperLib.SimpleGraph.blockDiagGraph` is equivalent to block-diagonality with each diagonal block
  supported on its component graph.

## References

* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9781107325708`.
* T. A. Davis, *Direct Methods for Sparse Linear Systems*, SIAM, 2006,
  `doi:10.1137/1.9780898718881`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`, `ISBN 978-0-521-54823-6`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

variable {V W R S : Type*}

/-- A square matrix `B : Matrix V V R` is **supported on** a simple graph `G : SimpleGraph V`
if `B u v = 0` whenever `u ≠ v` and `u` is not adjacent to `v` in `G`. -/
@[expose]
def IsGraphSupported [Zero R] (G : SimpleGraph V) (B : Matrix V V R) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → B u v = 0

/-- Definitional unfolding lemma for `PaperLib.Matrix.IsGraphSupported`. -/
theorem isGraphSupported_def [Zero R] (G : SimpleGraph V) (B : Matrix V V R) :
    IsGraphSupported G B ↔ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → B u v = 0 :=
  Iff.rfl

@[simp]
theorem isGraphSupported_top [Zero R] (B : Matrix V V R) : IsGraphSupported ⊤ B := by
  intro u v huv hadj
  exact (hadj ((SimpleGraph.top_adj u v).mpr huv)).elim

@[simp]
theorem isGraphSupported_bot [Zero R] (B : Matrix V V R) :
    IsGraphSupported ⊥ B ↔ B.IsDiag := by
  simp [IsGraphSupported, IsDiag, Pairwise]

@[simp]
theorem isGraphSupported_zero [Zero R] (G : SimpleGraph V) :
    IsGraphSupported G (0 : Matrix V V R) := by
  intro _ _ _ _
  rfl

@[simp]
theorem isGraphSupported_one [Zero R] [One R] [DecidableEq V] (G : SimpleGraph V) :
    IsGraphSupported G (1 : Matrix V V R) := by
  intro u v huv _
  exact Matrix.one_apply_ne huv

@[simp]
theorem isGraphSupported_diagonal [Zero R] [DecidableEq V] (G : SimpleGraph V) (d : V → R) :
    IsGraphSupported G (diagonal d) := by
  intro u v huv _
  exact Matrix.diagonal_apply_ne d huv

@[simp]
theorem isGraphSupported_transpose [Zero R] {G : SimpleGraph V} {B : Matrix V V R} :
    IsGraphSupported G Bᵀ ↔ IsGraphSupported G B := by
  refine ⟨fun h u v huv hadj ↦ ?_, fun h u v huv hadj ↦ ?_⟩
  · simpa using h huv.symm (fun hvu ↦ hadj hvu.symm)
  · simpa using h huv.symm (fun hvu ↦ hadj hvu.symm)

theorem IsGraphSupported.mono [Zero R] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {B : Matrix V V R} (hB : IsGraphSupported G₁ B) : IsGraphSupported G₂ B :=
  fun _ _ huv hadj ↦ hB huv (fun h1 ↦ hadj (hle h1))

theorem IsGraphSupported.add [AddZeroClass R] {G : SimpleGraph V} {A B : Matrix V V R}
    (hA : IsGraphSupported G A) (hB : IsGraphSupported G B) : IsGraphSupported G (A + B) := by
  intro u v huv hadj
  simp [hA huv hadj, hB huv hadj]

theorem IsGraphSupported.neg [AddGroup R] {G : SimpleGraph V} {B : Matrix V V R}
    (hB : IsGraphSupported G B) : IsGraphSupported G (-B) := by
  intro u v huv hadj
  simp [hB huv hadj]

theorem IsGraphSupported.sub [AddGroup R] {G : SimpleGraph V} {A B : Matrix V V R}
    (hA : IsGraphSupported G A) (hB : IsGraphSupported G B) : IsGraphSupported G (A - B) := by
  intro u v huv hadj
  simp [hA huv hadj, hB huv hadj]

theorem IsGraphSupported.smul [Zero R] [SMulZeroClass S R] {G : SimpleGraph V} (c : S)
    {B : Matrix V V R} (hB : IsGraphSupported G B) : IsGraphSupported G (c • B) := by
  intro u v huv hadj
  simp [hB huv hadj]

theorem IsGraphSupported.map [Zero R] [Zero S] {G : SimpleGraph V} {B : Matrix V V R}
    (hB : IsGraphSupported G B) (f : R → S) (hf : f 0 = 0) :
    IsGraphSupported G (B.map f) := by
  intro u v huv hadj
  simp [hB huv hadj, hf]

theorem IsGraphSupported.induce [Zero R] {G : SimpleGraph V} {B : Matrix V V R}
    (hB : IsGraphSupported G B) (s : Set V) :
    IsGraphSupported (G.induce s) (B.submatrix Subtype.val Subtype.val) :=
  fun _ _ huv hadj ↦ hB (Subtype.coe_ne_coe.mpr huv) hadj

@[simp]
theorem isGraphSupported_submatrix_equiv [Zero R] (e : W ≃ V) (G : SimpleGraph V)
    (B : Matrix V V R) :
    IsGraphSupported (G.comap e) (B.submatrix e e) ↔ IsGraphSupported G B := by
  refine ⟨fun h u v huv hadj ↦ ?_, fun h u v huv hadj ↦ ?_⟩
  · have hsub := h (e.symm.injective.ne huv) (by simpa using hadj)
    simpa using hsub
  · exact h (e.injective.ne huv) hadj

/-- Support on `SimpleGraph.pathGraph n` characterizes tridiagonal matrices: off-diagonal
entries with index distance exceeding one vanish. -/
theorem isGraphSupported_pathGraph_iff {n : ℕ} [Zero R] (B : Matrix (Fin n) (Fin n) R) :
    IsGraphSupported (SimpleGraph.pathGraph n) B ↔
      ∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - j) → B i j = 0 := by
  simp only [isGraphSupported_def, SimpleGraph.pathGraph_adj]
  refine ⟨fun h i j hij ↦ h (by omega) (by omega), fun h i j hij hadj ↦ h i j (by omega)⟩

/-- Support on `SimpleGraph.starGraph c` characterizes arrowhead matrices: entries outside
row `c`, column `c`, and the main diagonal vanish. -/
theorem isGraphSupported_starGraph_iff [Zero R] (c : V) (B : Matrix V V R) :
    IsGraphSupported (SimpleGraph.starGraph c) B ↔
      ∀ i j : V, i ≠ c → j ≠ c → i ≠ j → B i j = 0 := by
  simp only [isGraphSupported_def, SimpleGraph.starGraph_adj, not_and, not_or]
  refine ⟨fun h i j hic hjc hij ↦ h hij (fun _ ↦ ⟨hic, hjc⟩),
    fun h i j hij hadj ↦ h i j (hadj hij).1 (hadj hij).2 hij⟩

/-- Any matrix supported on `G` vanishes between vertices in distinct connected components. -/
theorem IsGraphSupported.eq_zero_of_connectedComponentMk_ne [Zero R] {G : SimpleGraph V}
    {B : Matrix V V R} (hB : IsGraphSupported G B) {u v : V}
    (hne : G.connectedComponentMk u ≠ G.connectedComponentMk v) : B u v = 0 := by
  apply hB
  · rintro rfl
    exact hne rfl
  · intro hadj
    exact hne (SimpleGraph.ConnectedComponent.sound hadj.reachable)

/-- A `G`-supported matrix restricted to any connected component `c` is supported on
`c.toSimpleGraph`. -/
theorem IsGraphSupported.connectedComponent [Zero R] {G : SimpleGraph V} {B : Matrix V V R}
    (hB : IsGraphSupported G B) (c : G.ConnectedComponent) :
    IsGraphSupported c.toSimpleGraph (B.submatrix Subtype.val Subtype.val) :=
  hB.induce c.supp

end PaperLib.Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {ι W : Type*}

/-- Disjoint union of an indexed family of simple graphs `G : ι → SimpleGraph W` on `ι × W`. -/
@[expose]
def blockDiagGraph (G : ι → _root_.SimpleGraph W) : _root_.SimpleGraph (ι × W) where
  Adj p q := p.1 = q.1 ∧ (G p.1).Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.1 ▸ h.2.symm⟩⟩
  loopless := ⟨fun p h ↦ (G p.1).ne_of_adj h.2 rfl⟩

instance instDecidableRelAdjBlockDiagGraph (G : ι → _root_.SimpleGraph W)
    [DecidableEq ι] [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (blockDiagGraph G).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ (G p.1).Adj p.2 q.2))

@[simp, grind =]
theorem blockDiagGraph_adj (G : ι → _root_.SimpleGraph W) (p q : ι × W) :
    (blockDiagGraph G).Adj p q ↔ p.1 = q.1 ∧ (G p.1).Adj p.2 q.2 :=
  Iff.rfl

private lemma fst_eq_of_reachable_blockDiagGraph {G : ι → _root_.SimpleGraph W} {p q : ι × W}
    (h : (blockDiagGraph G).Reachable p q) : p.1 = q.1 := by
  obtain ⟨wk⟩ := h
  induction wk with
  | nil => rfl
  | @cons a b _ hab _ ih => exact hab.1.trans ih

private def projectBlockWalk {G : ι → _root_.SimpleGraph W} {i : ι} :
    ∀ {p q : ι × W}, (blockDiagGraph G).Walk p q → p.1 = i → q.1 = i → (G i).Walk p.2 q.2
  | _, _, .nil, _, _ => .nil
  | _, _, .cons hadj rest, hp, hq =>
    Walk.cons (hp ▸ hadj.2) (projectBlockWalk rest (hadj.1.symm.trans hp) hq)

private lemma support_projectBlockWalk {G : ι → _root_.SimpleGraph W} {i : ι} {p q : ι × W}
    (w : (blockDiagGraph G).Walk p q) (hp : p.1 = i) (hq : q.1 = i) :
    (projectBlockWalk w hp hq).support.map (fun z ↦ (i, z)) = w.support := by
  induction w with
  | nil => simp [projectBlockWalk, Prod.ext_iff, hp]
  | @cons a b c hadj rest ih =>
    simp [projectBlockWalk, ih (hadj.1.symm.trans hp) hq, Prod.ext_iff, hp]

private lemma isPath_projectBlockWalk {G : ι → _root_.SimpleGraph W} {i : ι} {x y : W}
    {w : (blockDiagGraph G).Walk (i, x) (i, y)} (hw : w.IsPath) :
    (projectBlockWalk w rfl rfl).IsPath := by
  rw [Walk.isPath_def]
  have hnodup : ((projectBlockWalk w rfl rfl).support.map (fun z ↦ (i, z))).Nodup := by
    rw [support_projectBlockWalk]
    exact hw.support_nodup
  exact hnodup.of_map _

/-- A disjoint union of acyclic graphs is acyclic (a forest). -/
theorem isAcyclic_blockDiagGraph {G : ι → _root_.SimpleGraph W} (hG : ∀ i, (G i).IsAcyclic) :
    (blockDiagGraph G).IsAcyclic := by
  rw [isAcyclic_iff_subsingleton_path]
  rintro ⟨i, x⟩ ⟨j, y⟩
  refine ⟨fun p q ↦ ?_⟩
  obtain rfl : i = j := fst_eq_of_reachable_blockDiagGraph p.1.reachable
  have hp : (projectBlockWalk p.1 rfl rfl).IsPath := isPath_projectBlockWalk p.2
  have hq : (projectBlockWalk q.1 rfl rfl).IsPath := isPath_projectBlockWalk q.2
  have heq : projectBlockWalk p.1 rfl rfl = projectBlockWalk q.1 rfl rfl :=
    congrArg Subtype.val ((hG i).subsingleton_path x y |>.elim ⟨_, hp⟩ ⟨_, hq⟩)
  ext1
  exact Walk.ext_support (by
    rw [← support_projectBlockWalk p.1 rfl rfl, ← support_projectBlockWalk q.1 rfl rfl, heq])

/-- The number of edges of `blockDiagGraph G` is the sum of the edge counts of `G i`. -/
theorem card_edgeFinset_blockDiagGraph [Fintype ι] [Fintype W] [DecidableEq ι]
    (G : ι → _root_.SimpleGraph W) [∀ i, DecidableRel (G i).Adj] :
    (blockDiagGraph G).edgeFinset.card = ∑ i : ι, (G i).edgeFinset.card := by
  rw [← Finset.card_sigma]
  refine (Finset.card_bij
    (fun (ie : Σ i : ι, Sym2 W) _ ↦ ie.2.map (fun w ↦ (ie.1, w)))
    ?_ ?_ ?_).symm
  · rintro ⟨i, e⟩ hie
    rw [Finset.mem_sigma, mem_edgeFinset] at hie
    rw [mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y => exact ⟨rfl, hie.2⟩
  · rintro ⟨i₁, e₁⟩ _ ⟨i₂, e₂⟩ _ heq
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
        · rfl
        · simp only [Sym2.eq_swap]
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ p q =>
      rcases p with ⟨i₁, x⟩
      rcases q with ⟨i₂, y⟩
      obtain ⟨rfl, hxy⟩ := (blockDiagGraph_adj G (i₁, x) (i₂, y)).mp he
      exact ⟨⟨i₁, s(x, y)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_edgeFinset.mpr hxy⟩, rfl⟩

end PaperLib.SimpleGraph

namespace PaperLib.Matrix

open _root_.Matrix

/-- Support on `PaperLib.SimpleGraph.blockDiagGraph G` is equivalent to vanishing between distinct
blocks and having each diagonal block supported on `G i`. -/
theorem isGraphSupported_blockDiagGraph_iff {ι W R : Type*} [Zero R]
    (G : ι → SimpleGraph W) (B : Matrix (ι × W) (ι × W) R) :
    IsGraphSupported (PaperLib.SimpleGraph.blockDiagGraph G) B ↔
      (∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∀ w₁ w₂ : W, B (i₁, w₁) (i₂, w₂) = 0) ∧
      (∀ i : ι, IsGraphSupported (G i) (B.submatrix (fun w ↦ (i, w)) (fun w ↦ (i, w)))) := by
  refine ⟨fun h ↦ ⟨fun i₁ i₂ hne w₁ w₂ ↦ ?_, fun i x y hne hadj ↦ ?_⟩, ?_⟩
  · exact h (fun hpair ↦ hne (Prod.ext_iff.mp hpair).1) (fun hadj ↦ hne hadj.1)
  · exact h (fun hpair ↦ hne (Prod.ext_iff.mp hpair).2) (fun hbd ↦ hadj hbd.2)
  · rintro ⟨hoff, hdiag⟩ ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ hpq hadj
    by_cases hi : i₁ = i₂
    · subst hi
      exact hdiag i₁ (fun hw ↦ hpq (Prod.ext rfl hw)) (fun hG ↦ hadj ⟨rfl, hG⟩)
    · exact hoff i₁ i₂ hi w₁ w₂

end PaperLib.Matrix
