/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import PaperLib.Dynamics.SymbolicDynamics.TreeShift

/-!
# One-Sided, Two-Sided, and Tree Hom Shifts of Directed and Symmetric Graphs

This module develops the general theory of one-sided, two-sided, and free-monoid tree Hom shifts
defined by directed and symmetric graphs (`Digraph V`, permitting self-loops) on discrete vertex
alphabets. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `SymbolicDynamics.FullShift.digraphAdjMatrix`: the `{0, 1}`-valued adjacency matrix over `ℕ`
  recording directed adjacency in `G : Digraph V`.
* `SymbolicDynamics.FullShift.oneSidedHomShift`: the one-sided Hom shift on `ℕ → V` defined as
  the topological Markov shift of `digraphAdjMatrix G`.
* `SymbolicDynamics.FullShift.twoSidedHomShift`: the two-sided Hom shift on `ℤ → V` defined as
  the topological Markov shift of `digraphAdjMatrix G`.
* `SymbolicDynamics.FullShift.homTreeShift`: the tree Hom shift `MulSubshift V (FreeMonoid ι)`
  of graph homomorphisms from the rooted `ι`-ary free-monoid Cayley tree into `G`.
* `SymbolicDynamics.FullShift.DigraphArc`: the subtype of directed arcs `(u, v)` of `G`.
* `SymbolicDynamics.FullShift.goldenMeanDigraph`: the looped golden-mean symmetric digraph on
  `Bool` permitting all pairs except `(true, true)`.

## Main results

* `SymbolicDynamics.FullShift.isZeroOne_digraphAdjMatrix`,
  `SymbolicDynamics.FullShift.digraphAdjMatrix_transpose`: `{0, 1}`-matrix certification and
  reversal duality under matrix transpose.
* `SymbolicDynamics.FullShift.oneSidedHomShift_bot`,
  `SymbolicDynamics.FullShift.oneSidedHomShift_top`,
  `SymbolicDynamics.FullShift.oneSidedHomShift_mono`,
  `SymbolicDynamics.FullShift.oneSidedHomShift_inf`,
  `SymbolicDynamics.FullShift.oneSidedHomShift_hasWindow`,
  `SymbolicDynamics.FullShift.oneSidedHomShift_isOfFiniteType`: lattice properties, `{0, 1}`
  window presentation, and finite-type certification for `oneSidedHomShift`.
* `SymbolicDynamics.FullShift.twoSidedHomShift_bot`,
  `SymbolicDynamics.FullShift.twoSidedHomShift_top`,
  `SymbolicDynamics.FullShift.twoSidedHomShift_mono`,
  `SymbolicDynamics.FullShift.twoSidedHomShift_inf`,
  `SymbolicDynamics.FullShift.twoSidedHomShift_hasWindow`,
  `SymbolicDynamics.FullShift.twoSidedHomShift_isOfFiniteType`: lattice properties, `{0, 1}`
  window presentation, and finite-type certification for `twoSidedHomShift`.
* `SymbolicDynamics.FullShift.homTreeShift_top`,
  `SymbolicDynamics.FullShift.homTreeShift_mono`,
  `SymbolicDynamics.FullShift.homTreeShift_inf`,
  `SymbolicDynamics.FullShift.homTreeShift_isOfFiniteType`: order compatibility, meet
  preservation, and tree-shift of finite type certification for `homTreeShift`.
* `Digraph.Iso.oneSidedHomShiftEquiv`, `Digraph.Iso.twoSidedHomShiftEquiv`,
  `Digraph.Iso.homTreeShiftEquiv`: topological conjugacies induced by digraph isomorphisms.
* `SymbolicDynamics.FullShift.oneSidedHomShiftEdgeShiftEquiv`: topological conjugacy between the
  one-sided edge shift on `DigraphArc G` and `oneSidedHomShift G`.
* `SymbolicDynamics.FullShift.isSymmetric_goldenMeanDigraph`,
  `SymbolicDynamics.FullShift.oneSidedHomShift_goldenMeanDigraph_eq`,
  `SymbolicDynamics.FullShift.homTreeShift_goldenMeanDigraph_eq`,
  `SymbolicDynamics.FullShift.exists_proper_oneSidedHomShift`,
  `SymbolicDynamics.FullShift.exists_proper_homTreeShift`: identification with `goldenMeanSubshift`
  and `goldenMeanTreeShift`, and non-vacuity of proper symmetric one-sided and tree Hom shifts.

## References

* Douglas Lind and Brian Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge
  University Press, 1995, `doi:10.1017/9781108899727`.
* Tullio Ceccherini-Silberstein and Michel Coornaert, *Cellular Automata and Groups*, Springer,
  Berlin, 2010, `doi:10.1007/978-3-642-14034-1`.
* Graham R. Brightwell and Peter Winkler, *Graph Homomorphisms and Phase Transitions*, J. Combin.
  Theory Ser. B **77** (1999), no. 2, 221–262, `doi:10.1006/jctb.1999.1899`.
* Nathalie Aubrun and Marie-Pierre Béal, *Tree-shifts of finite type*, Theoret. Comput. Sci.
  **459** (2012), 16–25, `doi:10.1016/j.tcs.2012.07.020`.
* Nishant Chandgotia and Brian Marcus, *Mixing properties for hom-shifts and the distance between
  walks on associated graphs*, Pacific J. Math. **294** (2018), no. 1, 41–69,
  `doi:10.2140/pjm.2018.294.41`.

## Tags

symbolic dynamics, subshift, hom shift, topological Markov shift, subshift of finite type,
tree-shift, edge shift
-/

public section

open Set
open scoped Matrix

namespace SymbolicDynamics.FullShift

/-! ### Digraph adjacency `{0, 1}`-matrices -/

section DigraphAdjMatrix

/-- The `{0, 1}` **adjacency matrix** over `ℕ` associated to a digraph `G : Digraph V`, taking
value `1` when `G.Adj u v` holds and `0` otherwise. -/
@[expose] noncomputable def digraphAdjMatrix {V : Type*} (G : Digraph V) : Matrix V V ℕ :=
  Matrix.of fun u v ↦ by classical exact if G.Adj u v then 1 else 0

/-- Definitional expansion of `digraphAdjMatrix`. -/
theorem digraphAdjMatrix_def {V : Type*} (G : Digraph V) :
    digraphAdjMatrix G =
      Matrix.of fun u v ↦ by classical exact if G.Adj u v then 1 else 0 := rfl

/-- Entry `(u, v)` of `digraphAdjMatrix G` equals `1` if and only if `G.Adj u v`. -/
@[simp, grind =]
theorem digraphAdjMatrix_apply_eq_one_iff {V : Type*} {G : Digraph V} {u v : V} :
    digraphAdjMatrix G u v = 1 ↔ G.Adj u v := by
  classical
  change (if G.Adj u v then (1 : ℕ) else 0) = 1 ↔ G.Adj u v
  split_ifs with h <;> simp [h]

/-- Entry `(u, v)` of `digraphAdjMatrix G` equals `0` if and only if `¬ G.Adj u v`. -/
@[simp, grind =]
theorem digraphAdjMatrix_apply_eq_zero_iff {V : Type*} {G : Digraph V} {u v : V} :
    digraphAdjMatrix G u v = 0 ↔ ¬ G.Adj u v := by
  classical
  change (if G.Adj u v then (1 : ℕ) else 0) = 0 ↔ ¬ G.Adj u v
  split_ifs with h <;> simp [h]

/-- Every digraph adjacency matrix is a `{0, 1}`-matrix. -/
theorem isZeroOne_digraphAdjMatrix {V : Type*} (G : Digraph V) :
    (digraphAdjMatrix G).IsZeroOne := fun u v ↦ by
  by_cases h : G.Adj u v
  · exact Or.inr (digraphAdjMatrix_apply_eq_one_iff.mpr h)
  · exact Or.inl (digraphAdjMatrix_apply_eq_zero_iff.mpr h)

/-- Transposing `digraphAdjMatrix G` corresponds to reversing all arcs of `G`. -/
theorem digraphAdjMatrix_transpose {V : Type*} (G : Digraph V) :
    (digraphAdjMatrix G)ᵀ = digraphAdjMatrix G.reverse := by
  ext u v
  classical
  simp [digraphAdjMatrix, Digraph.reverse_adj]

end DigraphAdjMatrix

/-! ### One-sided and two-sided Hom shifts -/

section OneAndTwoSidedHomShifts

variable {V : Type*} [TopologicalSpace V] [DiscreteTopology V]

/-- The **one-sided Hom shift** `Hom(ℕ, G)` on `ℕ → V` associated to a digraph `G : Digraph V`,
consisting of all infinite forward directed walks in `G`. -/
@[expose] noncomputable def oneSidedHomShift (G : Digraph V) : Subshift V ℕ :=
  oneSidedMarkovShift (digraphAdjMatrix G)

/-- Definitional expansion of `oneSidedHomShift`. -/
theorem oneSidedHomShift_def (G : Digraph V) :
    oneSidedHomShift G = oneSidedMarkovShift (digraphAdjMatrix G) := rfl

/-- A sequence `x : ℕ → V` belongs to `oneSidedHomShift G` if and only if `G.Adj (x n) (x (n + 1))`
for every `n : ℕ`. -/
@[simp, grind =]
theorem mem_oneSidedHomShift_iff {G : Digraph V} {x : ℕ → V} :
    x ∈ oneSidedHomShift G ↔ ∀ n : ℕ, G.Adj (x n) (x (n + 1)) := by
  simp [oneSidedHomShift]

/-- The one-sided Hom shift of the empty digraph `⊥` is `⊥`. -/
@[simp]
theorem oneSidedHomShift_bot : oneSidedHomShift (⊥ : Digraph V) = ⊥ := by
  ext x
  simp

/-- The one-sided Hom shift of the complete digraph `⊤` is the full shift `⊤`. -/
@[simp]
theorem oneSidedHomShift_top : oneSidedHomShift (⊤ : Digraph V) = ⊤ := by
  ext x
  simp

/-- Spanning subdigraph inclusion `G ≤ H` induces subshift inclusion
`oneSidedHomShift G ≤ oneSidedHomShift H`. -/
@[gcongr, mono]
theorem oneSidedHomShift_mono {G H : Digraph V} (h : G ≤ H) :
    oneSidedHomShift G ≤ oneSidedHomShift H := fun _ hx ↦
  mem_oneSidedHomShift_iff.mpr fun n ↦ h (mem_oneSidedHomShift_iff.mp hx n)

/-- Binary infimum of digraphs corresponds to intersection of one-sided Hom shifts. -/
theorem oneSidedHomShift_inf (G H : Digraph V) :
    oneSidedHomShift (G ⊓ H) = oneSidedHomShift G ⊓ oneSidedHomShift H := by
  ext x
  simp only [mem_oneSidedHomShift_iff, Digraph.inf_adj, Subshift.mem_inf]
  exact forall_and

/-- Over an inhabited discrete vertex set, every one-sided Hom shift has window `{0, 1}`. -/
theorem oneSidedHomShift_hasWindow [Inhabited V] (G : Digraph V) :
    (oneSidedHomShift G).HasWindow ({0, 1} : Finset ℕ) :=
  oneSidedMarkovShift_hasWindow (digraphAdjMatrix G)

/-- Over a finite inhabited discrete vertex set, every one-sided Hom shift is of finite type. -/
theorem oneSidedHomShift_isOfFiniteType [Finite V] [Inhabited V] (G : Digraph V) :
    (oneSidedHomShift G).IsOfFiniteType :=
  oneSidedMarkovShift_isOfFiniteType (digraphAdjMatrix G)

/-- The **two-sided Hom shift** `Hom(ℤ, G)` on `ℤ → V` associated to a digraph `G : Digraph V`,
consisting of all bi-infinite directed walks in `G`. -/
@[expose] noncomputable def twoSidedHomShift (G : Digraph V) : Subshift V ℤ :=
  twoSidedMarkovShift (digraphAdjMatrix G)

/-- Definitional expansion of `twoSidedHomShift`. -/
theorem twoSidedHomShift_def (G : Digraph V) :
    twoSidedHomShift G = twoSidedMarkovShift (digraphAdjMatrix G) := rfl

/-- A bi-infinite sequence `x : ℤ → V` belongs to `twoSidedHomShift G` if and only if
`G.Adj (x n) (x (n + 1))` for every `n : ℤ`. -/
@[simp, grind =]
theorem mem_twoSidedHomShift_iff {G : Digraph V} {x : ℤ → V} :
    x ∈ twoSidedHomShift G ↔ ∀ n : ℤ, G.Adj (x n) (x (n + 1)) := by
  simp [twoSidedHomShift]

/-- The two-sided Hom shift of the empty digraph `⊥` is `⊥`. -/
@[simp]
theorem twoSidedHomShift_bot : twoSidedHomShift (⊥ : Digraph V) = ⊥ := by
  ext x
  simp

/-- The two-sided Hom shift of the complete digraph `⊤` is the full shift `⊤`. -/
@[simp]
theorem twoSidedHomShift_top : twoSidedHomShift (⊤ : Digraph V) = ⊤ := by
  ext x
  simp

/-- Spanning subdigraph inclusion `G ≤ H` induces subshift inclusion
`twoSidedHomShift G ≤ twoSidedHomShift H`. -/
@[gcongr, mono]
theorem twoSidedHomShift_mono {G H : Digraph V} (h : G ≤ H) :
    twoSidedHomShift G ≤ twoSidedHomShift H := fun _ hx ↦
  mem_twoSidedHomShift_iff.mpr fun n ↦ h (mem_twoSidedHomShift_iff.mp hx n)

/-- Binary infimum of digraphs corresponds to intersection of two-sided Hom shifts. -/
theorem twoSidedHomShift_inf (G H : Digraph V) :
    twoSidedHomShift (G ⊓ H) = twoSidedHomShift G ⊓ twoSidedHomShift H := by
  ext x
  simp only [mem_twoSidedHomShift_iff, Digraph.inf_adj, Subshift.mem_inf]
  exact forall_and

/-- Over an inhabited discrete vertex set, every two-sided Hom shift has window `{0, 1}`. -/
theorem twoSidedHomShift_hasWindow [Inhabited V] (G : Digraph V) :
    (twoSidedHomShift G).HasWindow ({0, 1} : Finset ℤ) :=
  twoSidedMarkovShift_hasWindow (digraphAdjMatrix G)

/-- Over a finite inhabited discrete vertex set, every two-sided Hom shift is of finite type. -/
theorem twoSidedHomShift_isOfFiniteType [Finite V] [Inhabited V] (G : Digraph V) :
    (twoSidedHomShift G).IsOfFiniteType :=
  twoSidedMarkovShift_isOfFiniteType (digraphAdjMatrix G)

end OneAndTwoSidedHomShifts

/-! ### Tree Hom shifts over free monoids -/

section TreeHomShift

/-- The **tree Hom shift** `Hom(T_ι, G)` on `FreeMonoid ι → V` associated to a branching
alphabet `ι` and a digraph `G : Digraph V`, consisting of all `V`-labelings of the rooted
`ι`-ary tree sending every parent-child edge `(w, w · i)` to a directed arc of `G`. -/
@[expose] def homTreeShift (ι : Type*) {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    (G : Digraph V) : MulSubshift V (FreeMonoid ι) :=
  MulSubshift.ofFreeMonoidGen
    {t : FreeMonoid ι → V |
      ∀ (w : FreeMonoid ι) (i : ι), G.Adj (t w) (t (w * FreeMonoid.of i))}
    (by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ ?_
      have hc : IsClosed
          ((fun t : FreeMonoid ι → V ↦ (t w, t (w * FreeMonoid.of i))) ⁻¹'
            {p : V × V | G.Adj p.1 p.2}) :=
        (isClosed_discrete {p : V × V | G.Adj p.1 p.2}).preimage
          ((continuous_apply w).prodMk (continuous_apply (w * FreeMonoid.of i)))
      convert hc
      simp only [Set.preimage_ofPred_eq, Set.mem_eq_mem, Set.mem_ofPred_eq])
    (fun j t ht w i ↦ by
      simpa only [mulShift_apply, mul_assoc] using ht (FreeMonoid.of j * w) i)

/-- Definitional expansion of the carrier of `homTreeShift`. -/
theorem homTreeShift_def (ι : Type*) {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    (G : Digraph V) :
    (homTreeShift ι G : Set (FreeMonoid ι → V)) =
      {t : FreeMonoid ι → V |
        ∀ (w : FreeMonoid ι) (i : ι), G.Adj (t w) (t (w * FreeMonoid.of i))} := rfl

/-- A labeled tree `t : FreeMonoid ι → V` belongs to `homTreeShift ι G` if and only if
`G.Adj (t w) (t (w * FreeMonoid.of i))` for every `w : FreeMonoid ι` and `i : ι`. -/
@[simp, grind =]
theorem mem_homTreeShift_iff {ι V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    {G : Digraph V} {t : FreeMonoid ι → V} :
    t ∈ homTreeShift ι G ↔
      ∀ (w : FreeMonoid ι) (i : ι), G.Adj (t w) (t (w * FreeMonoid.of i)) := Iff.rfl

/-- The tree Hom shift of the complete digraph `⊤` is the full tree-shift `⊤`. -/
@[simp]
theorem homTreeShift_top (ι : Type*) {V : Type*} [TopologicalSpace V] [DiscreteTopology V] :
    homTreeShift ι (⊤ : Digraph V) = ⊤ := by
  ext t
  simp

/-- Spanning subdigraph inclusion `G ≤ H` induces tree-shift inclusion
`homTreeShift ι G ≤ homTreeShift ι H`. -/
@[gcongr, mono]
theorem homTreeShift_mono (ι : Type*) {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    {G H : Digraph V} (h : G ≤ H) :
    homTreeShift ι G ≤ homTreeShift ι H := fun _ ht w i ↦ h (ht w i)

/-- Binary infimum of digraphs corresponds to intersection of tree Hom shifts. -/
theorem homTreeShift_inf (ι : Type*) {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    (G H : Digraph V) :
    homTreeShift ι (G ⊓ H) = homTreeShift ι G ⊓ homTreeShift ι H := by
  ext t
  simp only [mem_homTreeShift_iff, Digraph.inf_adj, MulSubshift.mem_inf, forall_and]

private noncomputable def homTreeForbiddenPattern {ι V : Type*} [Inhabited V] (i : ι) (u v : V) :
    Pattern V (FreeMonoid ι) where
  config w := by
    classical exact if w = 1 then u else if w = FreeMonoid.of i then v else default
  support := Finset.cons 1 {FreeMonoid.of i} (by simp)
  condition w hw := by
    classical
    simp only [Finset.mem_cons, Finset.mem_singleton, not_or] at hw
    simp [hw.1, hw.2]

/-- Over a finite branching alphabet `ι` and a finite inhabited discrete vertex set `V`, every
tree Hom shift `homTreeShift ι G` is a tree-shift of finite type. -/
theorem homTreeShift_isOfFiniteType (ι : Type*) {V : Type*} [Finite ι] [TopologicalSpace V]
    [DiscreteTopology V] [Finite V] [Inhabited V] (G : Digraph V) :
    (homTreeShift ι G).IsOfFiniteType := by
  classical
  let S : Set (Pattern V (FreeMonoid ι)) :=
    (fun q : ι × V × V ↦ homTreeForbiddenPattern q.1 q.2.1 q.2.2) ''
      {q : ι × V × V | ¬ G.Adj q.2.1 q.2.2}
  have hS_fin : S.Finite := (Set.toFinite _).image _
  refine ⟨hS_fin.toFinset, ?_⟩
  ext t
  rw [mem_homTreeShift_iff, MulSubshift.mem_ofForbidden_iff, Set.Finite.coe_toFinset]
  simp only [S, mem_image, Set.mem_ofPred_eq, Prod.exists, forall_exists_index, and_imp]
  constructor
  · intro ht _ i u v hadj rfl w hocc
    have h1 := hocc 1 (by simp [homTreeForbiddenPattern])
    have h2 := hocc (FreeMonoid.of i) (by simp [homTreeForbiddenPattern])
    simp only [homTreeForbiddenPattern, mul_one, ↓reduceIte,
      (FreeMonoid.one_ne_of i).symm] at h1 h2
    exact hadj (h1 ▸ h2 ▸ ht w i)
  · intro hforb w i
    by_contra hadj
    refine hforb _ i (t w) (t (w * FreeMonoid.of i)) hadj rfl w fun h hh ↦ ?_
    simp only [homTreeForbiddenPattern, Finset.mem_cons, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · simp [homTreeForbiddenPattern]
    · simp [homTreeForbiddenPattern, (FreeMonoid.one_ne_of i).symm]

end TreeHomShift

end SymbolicDynamics.FullShift

/-! ### Digraph isomorphism invariance -/

namespace Digraph.Iso

section HomShiftEquiv

open SymbolicDynamics.FullShift

variable {V W : Type*} [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace W] [DiscreteTopology W]

/-- A digraph isomorphism `φ : G.Iso H` induces a topological conjugacy between the one-sided Hom
shifts `oneSidedHomShift G` and `oneSidedHomShift H`. -/
@[expose] noncomputable def oneSidedHomShiftEquiv {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    SubshiftEquiv (oneSidedHomShift G) (oneSidedHomShift H) where
  toFun x :=
    ⟨fun n ↦ φ (x.1 n), mem_oneSidedHomShift_iff.mpr fun n ↦
      φ.map_rel_iff.mpr (mem_oneSidedHomShift_iff.mp x.2 n)⟩
  invFun y :=
    ⟨fun n ↦ φ.symm (y.1 n), mem_oneSidedHomShift_iff.mpr fun n ↦
      φ.symm.map_rel_iff.mpr (mem_oneSidedHomShift_iff.mp y.2 n)⟩
  left_inv x := Subtype.ext (funext fun n ↦ φ.symm_apply_apply (x.1 n))
  right_inv y := Subtype.ext (funext fun n ↦ φ.apply_symm_apply (y.1 n))
  continuous_toFun :=
    ((continuous_pi fun n ↦
      (continuous_of_discreteTopology (α := V)).comp (continuous_apply n)).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_pi fun n ↦
      (continuous_of_discreteTopology (α := W)).comp (continuous_apply n)).comp
      continuous_subtype_val).subtype_mk _
  map_shift' _ _ := rfl

/-- Definitional expansion of `Digraph.Iso.oneSidedHomShiftEquiv`. -/
theorem oneSidedHomShiftEquiv_def {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    φ.oneSidedHomShiftEquiv =
      { toFun := fun x ↦
          ⟨fun n ↦ φ (x.1 n), mem_oneSidedHomShift_iff.mpr fun n ↦
            φ.map_rel_iff.mpr (mem_oneSidedHomShift_iff.mp x.2 n)⟩
        invFun := fun y ↦
          ⟨fun n ↦ φ.symm (y.1 n), mem_oneSidedHomShift_iff.mpr fun n ↦
            φ.symm.map_rel_iff.mpr (mem_oneSidedHomShift_iff.mp y.2 n)⟩
        left_inv := fun x ↦ Subtype.ext (funext fun n ↦ φ.symm_apply_apply (x.1 n))
        right_inv := fun y ↦ Subtype.ext (funext fun n ↦ φ.apply_symm_apply (y.1 n))
        continuous_toFun :=
          ((continuous_pi fun n ↦
            (continuous_of_discreteTopology (α := V)).comp (continuous_apply n)).comp
            continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((continuous_pi fun n ↦
            (continuous_of_discreteTopology (α := W)).comp (continuous_apply n)).comp
            continuous_subtype_val).subtype_mk _
        map_shift' := fun _ _ ↦ rfl } := rfl

/-- Coercion of `φ.oneSidedHomShiftEquiv x` applies `φ` coordinatewise. -/
@[simp, grind =]
theorem coe_oneSidedHomShiftEquiv_apply {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (x : oneSidedHomShift G) (n : ℕ) :
    ((φ.oneSidedHomShiftEquiv x : oneSidedHomShift H) : ℕ → W) n = φ (x.1 n) := rfl

/-- Coercion of `φ.oneSidedHomShiftEquiv.symm y` applies `φ.symm` coordinatewise. -/
@[simp, grind =]
theorem coe_oneSidedHomShiftEquiv_symm_apply {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (y : oneSidedHomShift H) (n : ℕ) :
    ((φ.oneSidedHomShiftEquiv.symm y : oneSidedHomShift G) : ℕ → V) n = φ.symm (y.1 n) := rfl

/-- A digraph isomorphism `φ : G.Iso H` induces a topological conjugacy between the two-sided Hom
shifts `twoSidedHomShift G` and `twoSidedHomShift H`. -/
@[expose] noncomputable def twoSidedHomShiftEquiv {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    SubshiftEquiv (twoSidedHomShift G) (twoSidedHomShift H) where
  toFun x :=
    ⟨fun n ↦ φ (x.1 n), mem_twoSidedHomShift_iff.mpr fun n ↦
      φ.map_rel_iff.mpr (mem_twoSidedHomShift_iff.mp x.2 n)⟩
  invFun y :=
    ⟨fun n ↦ φ.symm (y.1 n), mem_twoSidedHomShift_iff.mpr fun n ↦
      φ.symm.map_rel_iff.mpr (mem_twoSidedHomShift_iff.mp y.2 n)⟩
  left_inv x := Subtype.ext (funext fun n ↦ φ.symm_apply_apply (x.1 n))
  right_inv y := Subtype.ext (funext fun n ↦ φ.apply_symm_apply (y.1 n))
  continuous_toFun :=
    ((continuous_pi fun n ↦
      (continuous_of_discreteTopology (α := V)).comp (continuous_apply n)).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_pi fun n ↦
      (continuous_of_discreteTopology (α := W)).comp (continuous_apply n)).comp
      continuous_subtype_val).subtype_mk _
  map_shift' _ _ := rfl

/-- Definitional expansion of `Digraph.Iso.twoSidedHomShiftEquiv`. -/
theorem twoSidedHomShiftEquiv_def {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    φ.twoSidedHomShiftEquiv =
      { toFun := fun x ↦
          ⟨fun n ↦ φ (x.1 n), mem_twoSidedHomShift_iff.mpr fun n ↦
            φ.map_rel_iff.mpr (mem_twoSidedHomShift_iff.mp x.2 n)⟩
        invFun := fun y ↦
          ⟨fun n ↦ φ.symm (y.1 n), mem_twoSidedHomShift_iff.mpr fun n ↦
            φ.symm.map_rel_iff.mpr (mem_twoSidedHomShift_iff.mp y.2 n)⟩
        left_inv := fun x ↦ Subtype.ext (funext fun n ↦ φ.symm_apply_apply (x.1 n))
        right_inv := fun y ↦ Subtype.ext (funext fun n ↦ φ.apply_symm_apply (y.1 n))
        continuous_toFun :=
          ((continuous_pi fun n ↦
            (continuous_of_discreteTopology (α := V)).comp (continuous_apply n)).comp
            continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((continuous_pi fun n ↦
            (continuous_of_discreteTopology (α := W)).comp (continuous_apply n)).comp
            continuous_subtype_val).subtype_mk _
        map_shift' := fun _ _ ↦ rfl } := rfl

/-- Coercion of `φ.twoSidedHomShiftEquiv x` applies `φ` coordinatewise. -/
@[simp, grind =]
theorem coe_twoSidedHomShiftEquiv_apply {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (x : twoSidedHomShift G) (n : ℤ) :
    ((φ.twoSidedHomShiftEquiv x : twoSidedHomShift H) : ℤ → W) n = φ (x.1 n) := rfl

/-- Coercion of `φ.twoSidedHomShiftEquiv.symm y` applies `φ.symm` coordinatewise. -/
@[simp, grind =]
theorem coe_twoSidedHomShiftEquiv_symm_apply {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (y : twoSidedHomShift H) (n : ℤ) :
    ((φ.twoSidedHomShiftEquiv.symm y : twoSidedHomShift G) : ℤ → V) n = φ.symm (y.1 n) := rfl

/-- A digraph isomorphism `φ : G.Iso H` induces a topological conjugacy between the tree Hom
shifts `homTreeShift ι G` and `homTreeShift ι H`. -/
@[expose] def homTreeShiftEquiv (ι : Type*) {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    MulSubshiftEquiv (homTreeShift ι G) (homTreeShift ι H) where
  toFun t :=
    ⟨fun w ↦ φ (t.1 w), mem_homTreeShift_iff.mpr fun w i ↦
      φ.map_rel_iff.mpr (mem_homTreeShift_iff.mp t.2 w i)⟩
  invFun s :=
    ⟨fun w ↦ φ.symm (s.1 w), mem_homTreeShift_iff.mpr fun w i ↦
      φ.symm.map_rel_iff.mpr (mem_homTreeShift_iff.mp s.2 w i)⟩
  left_inv t := Subtype.ext (funext fun w ↦ φ.symm_apply_apply (t.1 w))
  right_inv s := Subtype.ext (funext fun w ↦ φ.apply_symm_apply (s.1 w))
  continuous_toFun :=
    ((continuous_pi fun w ↦
      (continuous_of_discreteTopology (α := V)).comp (continuous_apply w)).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_pi fun w ↦
      (continuous_of_discreteTopology (α := W)).comp (continuous_apply w)).comp
      continuous_subtype_val).subtype_mk _
  map_shift' _ _ := rfl

/-- Definitional expansion of `Digraph.Iso.homTreeShiftEquiv`. -/
theorem homTreeShiftEquiv_def (ι : Type*) {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    φ.homTreeShiftEquiv ι =
      { toFun := fun t ↦
          ⟨fun w ↦ φ (t.1 w), mem_homTreeShift_iff.mpr fun w i ↦
            φ.map_rel_iff.mpr (mem_homTreeShift_iff.mp t.2 w i)⟩
        invFun := fun s ↦
          ⟨fun w ↦ φ.symm (s.1 w), mem_homTreeShift_iff.mpr fun w i ↦
            φ.symm.map_rel_iff.mpr (mem_homTreeShift_iff.mp s.2 w i)⟩
        left_inv := fun t ↦ Subtype.ext (funext fun w ↦ φ.symm_apply_apply (t.1 w))
        right_inv := fun s ↦ Subtype.ext (funext fun w ↦ φ.apply_symm_apply (s.1 w))
        continuous_toFun :=
          ((continuous_pi fun w ↦
            (continuous_of_discreteTopology (α := V)).comp (continuous_apply w)).comp
            continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((continuous_pi fun w ↦
            (continuous_of_discreteTopology (α := W)).comp (continuous_apply w)).comp
            continuous_subtype_val).subtype_mk _
        map_shift' := fun _ _ ↦ rfl } := rfl

/-- Coercion of `φ.homTreeShiftEquiv ι t` applies `φ` at every tree node `w`. -/
@[simp, grind =]
theorem coe_homTreeShiftEquiv_apply (ι : Type*) {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (t : homTreeShift ι G) (w : FreeMonoid ι) :
    ((φ.homTreeShiftEquiv ι t : homTreeShift ι H) : FreeMonoid ι → W) w = φ (t.1 w) := rfl

/-- Coercion of `(φ.homTreeShiftEquiv ι).symm s` applies `φ.symm` at every tree node `w`. -/
@[simp, grind =]
theorem coe_homTreeShiftEquiv_symm_apply (ι : Type*) {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (s : homTreeShift ι H) (w : FreeMonoid ι) :
    (((φ.homTreeShiftEquiv ι).symm s : homTreeShift ι G) : FreeMonoid ι → V) w =
      φ.symm (s.1 w) := rfl

end HomShiftEquiv

end Digraph.Iso

/-! ### Edge-shift presentation of one-sided Hom shifts -/

namespace SymbolicDynamics.FullShift

/-- The type of directed arcs `(u, v)` of a digraph `G : Digraph V` satisfying `G.Adj u v`. -/
abbrev DigraphArc {V : Type*} (G : Digraph V) := {e : V × V // G.Adj e.1 e.2}

/-- Definitional expansion of `DigraphArc`. -/
theorem digraphArc_def {V : Type*} (G : Digraph V) :
    DigraphArc G = {e : V × V // G.Adj e.1 e.2} := rfl

section EdgeShiftPresentation

variable {V : Type*} [TopologicalSpace V] [DiscreteTopology V]

/-- **Edge-shift presentation of one-sided Hom shifts**: the one-sided edge shift on the arc set
`DigraphArc G` with source `e ↦ e.1.1` and target `e ↦ e.1.2` is topologically conjugate to
`oneSidedHomShift G` via the `1`-block initial-vertex projection `e ↦ (e n).1.1` and `2`-block
arc-lift `x ↦ ⟨(x n, x (n + 1)), hx n⟩`. -/
@[expose] noncomputable def oneSidedHomShiftEdgeShiftEquiv (G : Digraph V) :
    SubshiftEquiv
      (oneSidedEdgeShift (fun e : DigraphArc G ↦ e.1.1) (fun e : DigraphArc G ↦ e.1.2))
      (oneSidedHomShift G) where
  toFun e :=
    ⟨fun n ↦ (e.1 n).1.1, mem_oneSidedHomShift_iff.mpr fun n ↦
      mem_oneSidedEdgeShift_iff.mp e.2 n ▸ (e.1 n).2⟩
  invFun x :=
    ⟨fun n ↦ ⟨(x.1 n, x.1 (n + 1)), mem_oneSidedHomShift_iff.mp x.2 n⟩,
      mem_oneSidedEdgeShift_iff.mpr fun _ ↦ rfl⟩
  left_inv e := Subtype.ext (funext fun n ↦
    Subtype.ext (Prod.ext rfl (mem_oneSidedEdgeShift_iff.mp e.2 n).symm))
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_pi fun n ↦
      continuous_fst.comp (continuous_subtype_val.comp (continuous_apply n))).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun n ↦
      (((continuous_apply n).comp continuous_subtype_val).prodMk
        ((continuous_apply (n + 1)).comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  map_shift' _ _ := rfl

/-- Definitional expansion of `oneSidedHomShiftEdgeShiftEquiv`. -/
theorem oneSidedHomShiftEdgeShiftEquiv_def (G : Digraph V) :
    oneSidedHomShiftEdgeShiftEquiv G =
      { toFun := fun e ↦
          ⟨fun n ↦ (e.1 n).1.1, mem_oneSidedHomShift_iff.mpr fun n ↦ by
            have hadj : G.Adj (e.1 n).1.1 (e.1 n).1.2 := (e.1 n).2
            rwa [mem_oneSidedEdgeShift_iff.mp e.2 n] at hadj⟩
        invFun := fun x ↦
          ⟨fun n ↦ ⟨(x.1 n, x.1 (n + 1)), mem_oneSidedHomShift_iff.mp x.2 n⟩,
            mem_oneSidedEdgeShift_iff.mpr fun _ ↦ rfl⟩
        left_inv := fun e ↦ Subtype.ext (funext fun n ↦
          Subtype.ext (Prod.ext rfl (mem_oneSidedEdgeShift_iff.mp e.2 n).symm))
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          ((continuous_pi fun n ↦
            continuous_fst.comp (continuous_subtype_val.comp (continuous_apply n))).comp
            continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          (continuous_pi fun n ↦
            (((continuous_apply n).comp continuous_subtype_val).prodMk
              ((continuous_apply (n + 1)).comp continuous_subtype_val)).subtype_mk _).subtype_mk _
        map_shift' := fun _ _ ↦ rfl } := rfl

/-- Coercion of `oneSidedHomShiftEdgeShiftEquiv G e` projects each arc `e n` to its tail
`(e n).1.1`. -/
@[simp, grind =]
theorem coe_oneSidedHomShiftEdgeShiftEquiv_apply (G : Digraph V)
    (e : oneSidedEdgeShift (fun e : DigraphArc G ↦ e.1.1) (fun e : DigraphArc G ↦ e.1.2))
    (n : ℕ) :
    ((oneSidedHomShiftEdgeShiftEquiv G e : oneSidedHomShift G) : ℕ → V) n = (e.1 n).1.1 := rfl

/-- Coercion of `(oneSidedHomShiftEdgeShiftEquiv G).symm x` lifts consecutive vertices
`(x n, x (n + 1))` to an arc of `G`. -/
@[simp, grind =]
theorem coe_oneSidedHomShiftEdgeShiftEquiv_symm_apply (G : Digraph V)
    (x : oneSidedHomShift G) (n : ℕ) :
    (((oneSidedHomShiftEdgeShiftEquiv G).symm x :
      oneSidedEdgeShift (fun e : DigraphArc G ↦ e.1.1) (fun e : DigraphArc G ↦ e.1.2)) :
      ℕ → DigraphArc G) n =
      ⟨(x.1 n, x.1 (n + 1)), mem_oneSidedHomShift_iff.mp x.2 n⟩ := rfl

end EdgeShiftPresentation

/-! ### Symmetric-graph non-vacuity witnesses on `Bool` -/

section GoldenMeanWitnesses

/-- The looped **golden-mean digraph** on `Bool`, permitting all transitions `(a, b)` except
`(true, true)`. -/
@[expose] def goldenMeanDigraph : Digraph Bool where
  Adj a b := ¬ (a = true ∧ b = true)

/-- Definitional expansion of `goldenMeanDigraph`. -/
theorem goldenMeanDigraph_def :
    goldenMeanDigraph = ⟨fun a b ↦ ¬ (a = true ∧ b = true)⟩ := rfl

/-- Adjacency characterization for `goldenMeanDigraph`. -/
@[simp, grind =]
theorem goldenMeanDigraph_adj (a b : Bool) :
    goldenMeanDigraph.Adj a b ↔ ¬ (a = true ∧ b = true) := Iff.rfl

/-- `goldenMeanDigraph` is symmetric. -/
theorem isSymmetric_goldenMeanDigraph : goldenMeanDigraph.IsSymmetric :=
  fun _ _ hab ⟨hb, ha⟩ ↦ hab ⟨ha, hb⟩

/-- The one-sided Hom shift of `goldenMeanDigraph` equals `goldenMeanSubshift`. -/
theorem oneSidedHomShift_goldenMeanDigraph_eq :
    oneSidedHomShift goldenMeanDigraph = goldenMeanSubshift := by
  ext x
  rw [mem_oneSidedHomShift_iff, mem_goldenMeanSubshift_iff]
  rfl

/-- The tree Hom shift of `goldenMeanDigraph` over `FreeMonoid Bool` equals
`goldenMeanTreeShift`. -/
theorem homTreeShift_goldenMeanDigraph_eq :
    homTreeShift Bool goldenMeanDigraph = goldenMeanTreeShift := by
  ext t
  rw [mem_homTreeShift_iff, mem_goldenMeanTreeShift_iff]
  rfl

/-- Non-vacuity witness on `Bool`: there exists a symmetric digraph whose one-sided Hom shift is
nonempty and strictly contained in the full shift. -/
theorem exists_proper_oneSidedHomShift :
    ∃ G : Digraph Bool, G.IsSymmetric ∧ ⊥ < oneSidedHomShift G ∧ oneSidedHomShift G < ⊤ :=
  ⟨goldenMeanDigraph, isSymmetric_goldenMeanDigraph,
    oneSidedHomShift_goldenMeanDigraph_eq ▸ bot_lt_goldenMeanSubshift,
    oneSidedHomShift_goldenMeanDigraph_eq ▸ goldenMeanSubshift_lt_top⟩

/-- Non-vacuity witness on `Bool`: there exists a symmetric digraph whose tree Hom shift over
`FreeMonoid Bool` is nonempty and strictly contained in the full tree-shift. -/
theorem exists_proper_homTreeShift :
    ∃ G : Digraph Bool, G.IsSymmetric ∧ ⊥ < homTreeShift Bool G ∧ homTreeShift Bool G < ⊤ :=
  ⟨goldenMeanDigraph, isSymmetric_goldenMeanDigraph,
    homTreeShift_goldenMeanDigraph_eq ▸ bot_lt_goldenMeanTreeShift,
    homTreeShift_goldenMeanDigraph_eq ▸ goldenMeanTreeShift_lt_top⟩

end GoldenMeanWitnesses

end SymbolicDynamics.FullShift
