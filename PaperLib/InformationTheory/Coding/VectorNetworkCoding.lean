/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.Network.Menger.Edge

/-!
# Vector Linear Network Coding and the Combination Network

This module develops the algebraic theory of vector linear network coding over finite directed
acyclic multigraphs (`Quiver V`), connecting edge-cut multicast connectivity via Menger's theorem
to local and global encoding kernels, receiver transfer matrices, fractional-rate `(J, L)` linear
solutions, Kronecker scalar-to-vector lifting, and the classical `(n, k)`-combination network. All
results are proved under standard Lean axioms.

1. **Directed multigraph edges, topological depth, and multicast networks**: on any `Quiver V`,
   `NetworkCoding.Edge V` bundles directed arrows `Σ u v : V, (u ⟶ v)` with source/target
   projections, incoming/outgoing edge subtypes `InEdge` and `OutEdge`, and the edge-predecessor
   relation `EdgePrec d e` (`d.tgt = e.src`). On any finite acyclic quiver, strict ancestor count
   defines a topological height `vertexDepth` / `edgeDepth` strictly increasing along directed
   transitions, establishing `WellFounded EdgePrec`. A `MulticastNetwork V` packages a finite
   acyclic multigraph with source, receivers, multicast parameter `ω`, and canonical boundary edge
   indexings; `hasMinCutAtLeast_iff_exists_edgeDisjoint_paths` identifies the `ω`-edge min-cut
   condition `HasMinCutAtLeast` with `ω` pairwise arrow-disjoint directed paths to each receiver.
2. **Vector linear network codes and global encoding kernels**: a `VectorLinearCode N R L` assigns
   local `L × L` encoding matrices `localKernel d e` vanishing on non-adjacent edge pairs. Well-
   founded recursion along `EdgePrec` constructs the unique `globalKernel C e` acting as block
   coordinate projections on outgoing source edges and satisfying the linear recoding recurrence
   on non-source edges, inducing packet propagation `edgeMessage C msg e`.
3. **Receiver transfer matrices, rate-1 and fractional-rate `(J, L)` linear solutions**: stacking
   incoming global kernels at each receiver `t` yields `receiverTransferMatrix C ht`. Over a field
   `F`, full rank (`IsVectorLinearSolution`) is equivalent to invertibility (`IsUnit`), nonzero
   determinant, and existence of a linear decoding right-inverse; fractional-rate solutions
   (`IsRateLinearSolution C Gs`) extend this to source pre-encoding matrices `Gs`, and
   `VectorLinearCode.scalarLift` lifts scalar codes to arbitrary vector dimension `L` via the
   Kronecker product with `I_L`.
4. **The `(n, k)`-combination network**: `combinationNetwork n k` realizes the four-layer
   combination network on `CombVertex n k` with `ω = k`, satisfies `HasMinCutAtLeast`, and admits
   explicit global kernels and receiver transfer matrices for `combinationVectorCode K`. On the
   `(3, 2)`-combination network, a binary single-parity-check code achieves a scalar (`L = 1`)
   linear solution over `ZMod 2`, whereas no pure routing assignment succeeds over any field.

## Main declarations

* `NetworkCoding.Edge`, `NetworkCoding.InEdge`, `NetworkCoding.OutEdge`,
  `NetworkCoding.IsAdjacentPair`, `NetworkCoding.EdgePrec`.
* `NetworkCoding.vertexDepth`, `NetworkCoding.edgeDepth`, `NetworkCoding.wellFounded_edgePrec`.
* `NetworkCoding.MulticastNetwork`, `NetworkCoding.HasMinCutAtLeast`,
  `NetworkCoding.hasMinCutAtLeast_iff_exists_edgeDisjoint_paths`.
* `NetworkCoding.VectorLinearCode`, `NetworkCoding.globalKernel`,
  `NetworkCoding.globalKernel_outSource`, `NetworkCoding.globalKernel_of_src_ne_source`,
  `NetworkCoding.globalKernel_unique`, `NetworkCoding.edgeMessage`.
* `NetworkCoding.receiverTransferMatrix`, `NetworkCoding.IsVectorLinearSolution`,
  `NetworkCoding.isVectorLinearSolution_iff_isUnit`,
  `NetworkCoding.isVectorLinearSolution_iff_det_ne_zero`,
  `NetworkCoding.isVectorLinearSolution_iff_exists_decodingMatrix`,
  `NetworkCoding.IsRateLinearSolution`, `NetworkCoding.VectorLinearCode.scalarLift`.
* `NetworkCoding.CombVertex`, `NetworkCoding.combinationNetwork`,
  `NetworkCoding.combinationNetwork_hasMinCutAtLeast`, `NetworkCoding.combinationVectorCode`,
  `NetworkCoding.receiverTransferMatrix_combinationVectorCode`,
  `NetworkCoding.isVectorLinearSolution_parityCheck32Code`,
  `NetworkCoding.not_isVectorLinearSolution_routing32Code`.
-/

public section

namespace NetworkCoding

open scoped Matrix Kronecker

/-! ### Directed multigraph edges, topological depth, and multicast networks -/

section EdgesAndDepth

/-- Total arrow bundle `Σ u v : V, (u ⟶ v)` of a quiver `V`, keeping parallel directed edges
between the same endpoints distinct. -/
abbrev Edge (V : Type*) [Quiver V] := Σ u v : V, (u ⟶ v)

/-- Source vertex of a directed edge `e : Edge V`. -/
@[expose] def Edge.src {V : Type*} [Quiver V] (e : Edge V) : V := e.1

/-- Target vertex of a directed edge `e : Edge V`. -/
@[expose] def Edge.tgt {V : Type*} [Quiver V] (e : Edge V) : V := e.2.1

/-- Underlying quiver arrow `e.src ⟶ e.tgt` of a directed edge `e : Edge V`. -/
@[expose] def Edge.hom {V : Type*} [Quiver V] (e : Edge V) : Edge.src e ⟶ Edge.tgt e := e.2.2

theorem Edge.src_def {V : Type*} [Quiver V] :
    Edge.src (V := V) = fun e ↦ e.1 := rfl

theorem Edge.tgt_def {V : Type*} [Quiver V] :
    Edge.tgt (V := V) = fun e ↦ e.2.1 := rfl

@[simp, grind =]
theorem Edge.src_mk {V : Type*} [Quiver V] (u v : V) (f : u ⟶ v) :
    Edge.src (⟨u, v, f⟩ : Edge V) = u := rfl

@[simp, grind =]
theorem Edge.tgt_mk {V : Type*} [Quiver V] (u v : V) (f : u ⟶ v) :
    Edge.tgt (⟨u, v, f⟩ : Edge V) = v := rfl

@[simp, grind =]
theorem Edge.hom_mk {V : Type*} [Quiver V] (u v : V) (f : u ⟶ v) :
    Edge.hom (⟨u, v, f⟩ : Edge V) = f := rfl

@[simp]
theorem Edge.eta {V : Type*} [Quiver V] (e : Edge V) :
    (⟨e.src, e.tgt, e.hom⟩ : Edge V) = e := by
  rcases e with ⟨u, v, f⟩
  rfl

/-- Subtype of directed edges entering vertex `v`. -/
abbrev InEdge (V : Type*) [Quiver V] (v : V) := {e : Edge V // e.tgt = v}

/-- Subtype of directed edges leaving vertex `v`. -/
abbrev OutEdge (V : Type*) [Quiver V] (v : V) := {e : Edge V // e.src = v}

/-- Two directed edges `(d, e)` form a consecutive adjacent pair when `d` enters `e.src`. -/
def IsAdjacentPair {V : Type*} [Quiver V] (d e : Edge V) : Prop :=
  d.tgt = e.src

theorem isAdjacentPair_def {V : Type*} [Quiver V] :
    IsAdjacentPair (V := V) = fun d e ↦ d.tgt = e.src := by rfl

@[simp, grind =]
theorem isAdjacentPair_iff {V : Type*} [Quiver V] {d e : Edge V} :
    IsAdjacentPair d e ↔ d.tgt = e.src := by rfl

/-- Edge-predecessor relation `d ≺ e` (`d.tgt = e.src`) along which local recoding occurs. -/
def EdgePrec {V : Type*} [Quiver V] (d e : Edge V) : Prop :=
  d.tgt = e.src

theorem edgePrec_def {V : Type*} [Quiver V] :
    EdgePrec (V := V) = fun d e ↦ d.tgt = e.src := by rfl

@[simp, grind =]
theorem edgePrec_iff {V : Type*} [Quiver V] {d e : Edge V} :
    EdgePrec d e ↔ d.tgt = e.src := by rfl

theorem edgePrec_iff_isAdjacentPair {V : Type*} [Quiver V] {d e : Edge V} :
    EdgePrec d e ↔ IsAdjacentPair d e := by rfl

private lemma path_cons_ne_nil {V : Type*} [Quiver V] {u v : V}
    (p : Quiver.Path u v) (f : v ⟶ u) : p.cons f ≠ Quiver.Path.nil := by
  intro h
  have hlen := congrArg Quiver.Path.length h
  simp at hlen

/-- Topological ancestor height of a vertex `v` in a quiver: the cardinality `Set.ncard` of the
set of vertices `u ≠ v` admitting a directed walk to `v`. -/
noncomputable def vertexDepth {V : Type*} [Quiver V] (v : V) : ℕ :=
  {u : V | u ≠ v ∧ Nonempty (Quiver.Path u v)}.ncard

theorem vertexDepth_def {V : Type*} [Quiver V] :
    vertexDepth (V := V) = fun v ↦
      {u : V | u ≠ v ∧ Nonempty (Quiver.Path u v)}.ncard := by rfl

theorem vertexDepth_apply {V : Type*} [Quiver V] (v : V) :
    vertexDepth v = {u : V | u ≠ v ∧ Nonempty (Quiver.Path u v)}.ncard := by rfl

/-- Topological height of a directed edge `e`, defined as the ancestor height of its source. -/
noncomputable def edgeDepth {V : Type*} [Quiver V] (e : Edge V) : ℕ :=
  vertexDepth e.src

theorem edgeDepth_def {V : Type*} [Quiver V] :
    edgeDepth (V := V) = fun e ↦ vertexDepth e.src := by rfl

@[simp, grind =]
theorem edgeDepth_apply {V : Type*} [Quiver V] (e : Edge V) :
    edgeDepth e = vertexDepth e.src := by rfl

/-- Any vertex with no incoming edges has topological depth `0`. -/
theorem vertexDepth_eq_zero_of_isEmpty_inEdge {V : Type*} [Quiver V] [Finite V] {s : V}
    (hs : IsEmpty (InEdge V s)) : vertexDepth s = 0 := by
  rw [vertexDepth_apply, Set.ncard_eq_zero (s := _), Set.eq_empty_iff_forall_notMem]
  rintro u ⟨hne, ⟨p⟩⟩
  cases p with
  | nil => exact hne rfl
  | @cons w _ q f => exact hs.false ⟨⟨w, s, f⟩, rfl⟩

/-- Along any arrow `u ⟶ v` of a finite acyclic quiver, `vertexDepth` strictly increases. -/
theorem vertexDepth_lt_of_hom {V : Type*} [Quiver V] [Finite V]
    (hacyc : ∀ (v : V) (p : TauCeti.ArrowWalk (@Quiver.Hom V _) v v), p = .nil v)
    {u v : V} (f : u ⟶ v) : vertexDepth u < vertexDepth v := by
  rw [vertexDepth_apply, vertexDepth_apply]
  have huv : u ≠ v := by
    rintro rfl
    exact path_cons_ne_nil Quiver.Path.nil f (hacyc u (Quiver.Path.nil.cons f))
  refine Set.ncard_lt_ncard ⟨?_, ?_⟩
  · rintro w ⟨-, ⟨p⟩⟩
    refine ⟨?_, ⟨p.cons f⟩⟩
    rintro rfl
    exact path_cons_ne_nil p f (hacyc w (p.cons f))
  · intro hsub
    have hu : u ∈ {w : V | w ≠ v ∧ Nonempty (Quiver.Path w v)} :=
      ⟨huv, ⟨Quiver.Path.nil.cons f⟩⟩
    exact (hsub hu).1 rfl

/-- Along any consecutive edge pair (`d.tgt = e.src`) in a finite acyclic quiver, `edgeDepth`
strictly increases. -/
theorem edgeDepth_lt_of_tgt_eq_src {V : Type*} [Quiver V] [Finite V]
    (hacyc : ∀ (v : V) (p : TauCeti.ArrowWalk (@Quiver.Hom V _) v v), p = .nil v)
    {d e : Edge V} (h : d.tgt = e.src) : edgeDepth d < edgeDepth e := by
  rw [edgeDepth_apply, edgeDepth_apply, ← h]
  exact vertexDepth_lt_of_hom hacyc d.hom

theorem edgeDepth_lt_of_edgePrec {V : Type*} [Quiver V] [Finite V]
    (hacyc : ∀ (v : V) (p : TauCeti.ArrowWalk (@Quiver.Hom V _) v v), p = .nil v)
    {d e : Edge V} (h : EdgePrec d e) : edgeDepth d < edgeDepth e :=
  edgeDepth_lt_of_tgt_eq_src hacyc (edgePrec_iff.mp h)

/-- On any finite acyclic quiver, the edge-predecessor relation `EdgePrec` is well-founded. -/
theorem wellFounded_edgePrec {V : Type*} [Quiver V] [Finite V]
    (hacyc : ∀ (v : V) (p : TauCeti.ArrowWalk (@Quiver.Hom V _) v v), p = .nil v) :
    WellFounded (EdgePrec (V := V)) :=
  Subrelation.wf (r := InvImage (· < ·) edgeDepth)
    (fun h ↦ edgeDepth_lt_of_edgePrec hacyc h)
    (InvImage.wf edgeDepth wellFounded_lt)

end EdgesAndDepth

/-! ### Single-source multicast networks and Menger min-cut characterization -/

section MulticastNetwork

/-- A single-source finite acyclic multicast network of parameter `ω`, equipped with canonical
indexings of the `ω` source outgoing edges and the `ω` incoming edges at every receiver. -/
structure MulticastNetwork (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] where
  /-- The unique multicast source vertex. -/
  source : V
  /-- Finite set of multicast receiver (sink) vertices. -/
  receivers : Finset V
  /-- The source is distinct from every receiver. -/
  source_not_mem_receivers : source ∉ receivers
  /-- No edge enters the source vertex. -/
  isEmpty_inEdge_source : IsEmpty (InEdge V source)
  /-- Every closed walk in the underlying quiver is trivial. -/
  isAcyclic : ∀ (v : V) (p : TauCeti.ArrowWalk (@Quiver.Hom V _) v v), p = .nil v
  /-- Multicast rate/cut parameter counting source outgoing and receiver incoming edges. -/
  ω : ℕ
  /-- Canonical `Fin ω` indexing of outgoing edges leaving `source`. -/
  outSourceEquiv : Fin ω ≃ OutEdge V source
  /-- Canonical `Fin ω` indexing of incoming edges entering each receiver `t ∈ receivers`. -/
  inReceiverEquiv : ∀ t ∈ receivers, Fin ω ≃ InEdge V t

section MulticastNetworkAPI

variable {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]

/-- Well-foundedness of `EdgePrec` on the underlying quiver of a `MulticastNetwork`. -/
theorem MulticastNetwork.wellFounded_edgePrec (N : MulticastNetwork V) :
    WellFounded (EdgePrec (V := V)) :=
  NetworkCoding.wellFounded_edgePrec N.isAcyclic

/-- Topological depth of `N.source` is zero. -/
@[simp, grind =]
theorem MulticastNetwork.vertexDepth_source (N : MulticastNetwork V) :
    vertexDepth N.source = 0 :=
  vertexDepth_eq_zero_of_isEmpty_inEdge N.isEmpty_inEdge_source

/-- Strictly increasing edge depth along adjacent edges in `N`. -/
theorem MulticastNetwork.edgeDepth_lt_of_tgt_eq_src (N : MulticastNetwork V)
    {d e : Edge V} (h : d.tgt = e.src) : edgeDepth d < edgeDepth e :=
  NetworkCoding.edgeDepth_lt_of_tgt_eq_src N.isAcyclic h

@[simp, grind =]
theorem MulticastNetwork.outSourceEquiv_src (N : MulticastNetwork V) (i : Fin N.ω) :
    (N.outSourceEquiv i).1.src = N.source :=
  (N.outSourceEquiv i).2

@[simp, grind =]
theorem MulticastNetwork.inReceiverEquiv_tgt (N : MulticastNetwork V) {t : V}
    (ht : t ∈ N.receivers) (i : Fin N.ω) :
    (N.inReceiverEquiv t ht i).1.tgt = t :=
  (N.inReceiverEquiv t ht i).2

/-- Multicast edge-connectivity condition: deleting strictly fewer than `N.ω` edges leaves every
receiver `t ∈ N.receivers` reachable from `N.source`. -/
def HasMinCutAtLeast (N : MulticastNetwork V) : Prop :=
  ∀ t ∈ N.receivers, ∀ F : Finset (Edge V), F.card < N.ω →
    TauCeti.ReachableWithout (Q := @Quiver.Hom V _) (F : Set (Edge V)) N.source t

theorem hasMinCutAtLeast_def :
    HasMinCutAtLeast (V := V) = fun N ↦
      ∀ t ∈ N.receivers, ∀ F : Finset (Edge V), F.card < N.ω →
        TauCeti.ReachableWithout (Q := @Quiver.Hom V _) (F : Set (Edge V)) N.source t := by rfl

theorem hasMinCutAtLeast_iff {N : MulticastNetwork V} :
    HasMinCutAtLeast N ↔
      ∀ t ∈ N.receivers, ∀ F : Finset (Edge V), F.card < N.ω →
        TauCeti.ReachableWithout (Q := @Quiver.Hom V _) (F : Set (Edge V)) N.source t := by rfl

/-- By directed edge-Menger's theorem, `HasMinCutAtLeast N` holds if and only if each receiver
`t ∈ N.receivers` admits `N.ω` pairwise arrow-disjoint directed paths from `N.source`. -/
theorem hasMinCutAtLeast_iff_exists_edgeDisjoint_paths (N : MulticastNetwork V) :
    HasMinCutAtLeast N ↔
      ∀ t ∈ N.receivers, ∃ P : Fin N.ω → TauCeti.ArrowWalk (@Quiver.Hom V _) N.source t,
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows :=
  forall₂_congr fun _ _ ↦
    TauCeti.forall_reachableWithout_iff_exists_paths (Q := @Quiver.Hom V _) N.ω

end MulticastNetworkAPI

end MulticastNetwork

/-! ### Vector linear network codes, global encoding kernels, and packet propagation -/

section VectorLinearCode

variable {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]

/-- An `L`-dimensional vector linear network code on `N` over `R` assigns a local `L × L`
encoding kernel `K_{d, e}` to each edge pair `(d, e)`, vanishing whenever `d.tgt ≠ e.src`. -/
@[ext]
structure VectorLinearCode (N : MulticastNetwork V) (R : Type*) [Zero R] (L : ℕ) where
  /-- Local encoding kernel `K_{d, e} ∈ M_{L × L}(R)`. -/
  localKernel : Edge V → Edge V → Matrix (Fin L) (Fin L) R
  /-- Non-adjacent edge pairs carry the zero local kernel. -/
  localKernel_eq_zero_of_not_adjacent : ∀ d e : Edge V, d.tgt ≠ e.src → localKernel d e = 0

section GlobalKernel

variable {N : MulticastNetwork V} {R : Type*} [Semiring R] {L : ℕ}

/-- Global encoding kernel `F_e ∈ M_{(ω × L) × L}(R)` of edge `e`, constructed by well-founded
recursion along `EdgePrec`: outgoing source edges carry standard block coordinate projections,
while every non-source edge sums `F_d * K_{d, e}` over incoming edges `d ∈ InEdge V e.src`. -/
def globalKernel (C : VectorLinearCode N R L) (e : Edge V) :
    Matrix (Fin N.ω × Fin L) (Fin L) R :=
  N.wellFounded_edgePrec.fix
    (fun e rec ↦
      if h : e.src = N.source then
        Matrix.of fun p b ↦ if N.outSourceEquiv.symm ⟨e, h⟩ = p.1 ∧ p.2 = b then 1 else 0
      else
        ∑ d : InEdge V e.src, rec d.1 d.2 * C.localKernel d.1 e)
    e

private lemma globalKernel_unfold (C : VectorLinearCode N R L) (e : Edge V) :
    globalKernel C e =
      if h : e.src = N.source then
        Matrix.of fun p b ↦ if N.outSourceEquiv.symm ⟨e, h⟩ = p.1 ∧ p.2 = b then 1 else 0
      else
        ∑ d : InEdge V e.src, globalKernel C d.1 * C.localKernel d.1 e :=
  N.wellFounded_edgePrec.fix_eq _ e

/-- On the `i`-th outgoing edge leaving `N.source`, `globalKernel C` is the `i`-th `L × L`
identity block inside `(Fin N.ω × Fin L) × Fin L`. -/
@[simp, grind =]
theorem globalKernel_outSource (C : VectorLinearCode N R L) (i j : Fin N.ω) (a b : Fin L) :
    globalKernel C (N.outSourceEquiv i).1 (j, a) b = if i = j ∧ a = b then 1 else 0 := by
  rw [globalKernel_unfold, dite_eq_left_of_eq_true (eq_true (N.outSourceEquiv i).2)]
  have heq : (⟨(N.outSourceEquiv i).1, (N.outSourceEquiv i).2⟩ : OutEdge V N.source) =
      N.outSourceEquiv i := Subtype.ext rfl
  simp [heq]

/-- Matrix form of `globalKernel` on the `i`-th outgoing edge from `N.source`. -/
theorem globalKernel_outSource_matrix (C : VectorLinearCode N R L) (i : Fin N.ω) :
    globalKernel C (N.outSourceEquiv i).1 =
      Matrix.of fun p b ↦ if i = p.1 ∧ p.2 = b then 1 else 0 := by
  ext ⟨j, a⟩ b
  exact globalKernel_outSource C i j a b

/-- Juxtaposing the global kernels of all `ω` outgoing source edges yields the `(ω L) × (ω L)`
identity matrix. -/
theorem globalKernel_outSource_blockOne (C : VectorLinearCode N R L) :
    Matrix.of (fun p (q : Fin N.ω × Fin L) ↦ globalKernel C (N.outSourceEquiv q.1).1 p q.2) =
      (1 : Matrix (Fin N.ω × Fin L) (Fin N.ω × Fin L) R) := by
  ext ⟨j, a⟩ ⟨i, b⟩
  simp [Matrix.one_apply, Prod.ext_iff, eq_comm]

/-- For any edge `e` whose source is not `N.source`, `globalKernel C e` is the sum of
`globalKernel C d.1 * C.localKernel d.1 e` over incoming edges `d : InEdge V e.src`. -/
theorem globalKernel_of_src_ne_source_inEdge (C : VectorLinearCode N R L) {e : Edge V}
    (he : e.src ≠ N.source) :
    globalKernel C e = ∑ d : InEdge V e.src, globalKernel C d.1 * C.localKernel d.1 e := by
  rw [globalKernel_unfold, dite_eq_right_of_eq_false (eq_false he)]

/-- For any edge `e` whose source is not `N.source`, `globalKernel C e` equals the sum over all
edges `d : Edge V` of `globalKernel C d * C.localKernel d e`. -/
theorem globalKernel_of_src_ne_source (C : VectorLinearCode N R L) {e : Edge V}
    (he : e.src ≠ N.source) :
    globalKernel C e = ∑ d : Edge V, globalKernel C d * C.localKernel d e := by
  rw [globalKernel_of_src_ne_source_inEdge C he,
    ← Fintype.sum_subtype_add_sum_subtype (fun d : Edge V ↦ d.tgt = e.src)
      (fun d ↦ globalKernel C d * C.localKernel d e)]
  have hzero :
      (∑ d : {d : Edge V // ¬ d.tgt = e.src}, globalKernel C d.1 * C.localKernel d.1 e) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ by
      rw [C.localKernel_eq_zero_of_not_adjacent d.1 e d.2, Matrix.mul_zero]
  rw [hzero, add_zero]

/-- Uniqueness of the global encoding kernels: any family `G` matching the source boundary blocks
and the non-source linear recoding equation coincides everywhere with `globalKernel C`. -/
theorem globalKernel_unique (C : VectorLinearCode N R L)
    (G : Edge V → Matrix (Fin N.ω × Fin L) (Fin L) R)
    (hsrc : ∀ (i j : Fin N.ω) (a b : Fin L),
      G (N.outSourceEquiv i).1 (j, a) b = if i = j ∧ a = b then 1 else 0)
    (hrec : ∀ e : Edge V, e.src ≠ N.source → G e = ∑ d : Edge V, G d * C.localKernel d e) :
    G = globalKernel C := by
  funext e
  refine N.wellFounded_edgePrec.induction (C := fun e ↦ G e = globalKernel C e) e fun e ih ↦ ?_
  by_cases he : e.src = N.source
  · let i : Fin N.ω := N.outSourceEquiv.symm ⟨e, he⟩
    have hei : e = (N.outSourceEquiv i).1 := by
      have hsymm := congrArg Subtype.val (N.outSourceEquiv.apply_symm_apply ⟨e, he⟩).symm
      exact hsymm
    rw [hei]
    ext ⟨j, a⟩ b
    rw [hsrc i j a b, globalKernel_outSource C i j a b]
  · rw [hrec e he, globalKernel_of_src_ne_source C he]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : d.tgt = e.src
    · rw [ih d (edgePrec_iff.mpr hd)]
    · rw [C.localKernel_eq_zero_of_not_adjacent d e hd, Matrix.mul_zero, Matrix.mul_zero]

/-- Length-`L` packet vector carried on edge `e` when the source transmits `ω` message vectors
`msg : Fin N.ω → Fin L → R`. -/
def edgeMessage (C : VectorLinearCode N R L) (msg : Fin N.ω → Fin L → R) (e : Edge V) :
    Fin L → R :=
  (fun p : Fin N.ω × Fin L ↦ msg p.1 p.2) ᵥ* globalKernel C e

theorem edgeMessage_def (C : VectorLinearCode N R L) :
    edgeMessage C = fun msg e ↦
      (fun p : Fin N.ω × Fin L ↦ msg p.1 p.2) ᵥ* globalKernel C e := by rfl

@[simp, grind =]
theorem edgeMessage_apply (C : VectorLinearCode N R L) (msg : Fin N.ω → Fin L → R)
    (e : Edge V) (b : Fin L) :
    edgeMessage C msg e b =
      ∑ p : Fin N.ω × Fin L, msg p.1 p.2 * globalKernel C e p b := by rfl

/-- The `i`-th outgoing source edge carries the `i`-th source message vector `msg i`. -/
@[simp, grind =]
theorem edgeMessage_outSource (C : VectorLinearCode N R L) (msg : Fin N.ω → Fin L → R)
    (i : Fin N.ω) :
    edgeMessage C msg (N.outSourceEquiv i).1 = msg i := by
  ext b
  rw [edgeMessage_apply]
  have hsum :
      (∑ p : Fin N.ω × Fin L, msg p.1 p.2 * globalKernel C (N.outSourceEquiv i).1 p b) =
        ∑ p : Fin N.ω × Fin L, if p = (i, b) then msg i b else 0 := by
    refine Finset.sum_congr rfl fun ⟨j, a⟩ _ ↦ ?_
    rw [globalKernel_outSource]
    by_cases hji : i = j
    · subst hji
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    · simp [hji, Ne.symm hji]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (i, b)]
  simp

private lemma vecMul_sum {ι m n : Type*} [Fintype m] (v : m → R) (s : Finset ι)
    (f : ι → Matrix m n R) :
    v ᵥ* (∑ i ∈ s, f i) = ∑ i ∈ s, v ᵥ* f i := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum, Finset.sum_apply]
  exact Finset.sum_comm

/-- Local recoding consistency: on any edge `e` not leaving `N.source`, `edgeMessage C msg e`
equals the sum of `edgeMessage C msg d.1 ᵥ* C.localKernel d.1 e` over incoming edges `d`. -/
theorem edgeMessage_of_src_ne_source (C : VectorLinearCode N R L) (msg : Fin N.ω → Fin L → R)
    {e : Edge V} (he : e.src ≠ N.source) :
    edgeMessage C msg e = ∑ d : InEdge V e.src, edgeMessage C msg d.1 ᵥ* C.localKernel d.1 e := by
  rw [edgeMessage, globalKernel_of_src_ne_source_inEdge C he, vecMul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Matrix.vecMul_vecMul, edgeMessage]

/-- Full-graph local recoding sum for `edgeMessage` on any non-source edge `e`. -/
theorem edgeMessage_of_src_ne_source_sum_edge (C : VectorLinearCode N R L)
    (msg : Fin N.ω → Fin L → R) {e : Edge V} (he : e.src ≠ N.source) :
    edgeMessage C msg e = ∑ d : Edge V, edgeMessage C msg d ᵥ* C.localKernel d e := by
  rw [edgeMessage, globalKernel_of_src_ne_source C he, vecMul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Matrix.vecMul_vecMul, edgeMessage]

end GlobalKernel

/-! ### Receiver transfer matrices, rate-1 and fractional-rate `(J, L)` linear solutions -/

section Solutions

variable {N : MulticastNetwork V}

/-- Square `(ω L) × (ω L)` transfer matrix at receiver `t ∈ N.receivers`, formed by juxtaposing
the global encoding kernels of the `ω` incoming edges at `t`. -/
def receiverTransferMatrix {R : Type*} [Semiring R] {L : ℕ} (C : VectorLinearCode N R L)
    {t : V} (ht : t ∈ N.receivers) :
    Matrix (Fin N.ω × Fin L) (Fin N.ω × Fin L) R :=
  Matrix.of fun p q ↦ globalKernel C (N.inReceiverEquiv t ht q.1).1 p q.2

theorem receiverTransferMatrix_def {R : Type*} [Semiring R] {L : ℕ}
    (C : VectorLinearCode N R L) {t : V} (ht : t ∈ N.receivers) :
    receiverTransferMatrix C ht =
      Matrix.of fun p q ↦ globalKernel C (N.inReceiverEquiv t ht q.1).1 p q.2 := by rfl

@[simp, grind =]
theorem receiverTransferMatrix_apply {R : Type*} [Semiring R] {L : ℕ}
    (C : VectorLinearCode N R L) {t : V} (ht : t ∈ N.receivers)
    (p q : Fin N.ω × Fin L) :
    receiverTransferMatrix C ht p q =
      globalKernel C (N.inReceiverEquiv t ht q.1).1 p q.2 := by rfl

/-- Multiplying the flattened source message vector by `receiverTransferMatrix C ht` produces the
concatenated incoming edge packets observed at receiver `t`. -/
theorem vecMul_receiverTransferMatrix {R : Type*} [Semiring R] {L : ℕ}
    (C : VectorLinearCode N R L) (msg : Fin N.ω → Fin L → R) {t : V} (ht : t ∈ N.receivers) :
    (fun p : Fin N.ω × Fin L ↦ msg p.1 p.2) ᵥ* receiverTransferMatrix C ht =
      fun q : Fin N.ω × Fin L ↦ edgeMessage C msg (N.inReceiverEquiv t ht q.1).1 q.2 := by
  ext ⟨i, b⟩
  rfl

/-- If `D` is a right inverse to `receiverTransferMatrix C ht`, multiplying the stacked incoming
edge packets at `t` by `D` linearly recovers every source message symbol. -/
theorem decode_edgeMessage_of_mul_eq_one {R : Type*} [Semiring R] {L : ℕ}
    (C : VectorLinearCode N R L) {t : V} (ht : t ∈ N.receivers)
    {D : Matrix (Fin N.ω × Fin L) (Fin N.ω × Fin L) R}
    (hD : receiverTransferMatrix C ht * D = 1) (msg : Fin N.ω → Fin L → R) :
    ((fun q : Fin N.ω × Fin L ↦ edgeMessage C msg (N.inReceiverEquiv t ht q.1).1 q.2) ᵥ* D) =
      fun p : Fin N.ω × Fin L ↦ msg p.1 p.2 := by
  rw [← vecMul_receiverTransferMatrix C msg ht, Matrix.vecMul_vecMul, hD, Matrix.vecMul_one]

/-- `C` is a rate-1 `L`-dimensional vector linear multicast solution over a field `F` when every
receiver transfer matrix has full rank `N.ω * L`. -/
def IsVectorLinearSolution {F : Type*} [Field F] {L : ℕ}
    (C : VectorLinearCode N F L) : Prop :=
  ∀ t (ht : t ∈ N.receivers), (receiverTransferMatrix C ht).rank = N.ω * L

theorem isVectorLinearSolution_def {F : Type*} [Field F] {L : ℕ} :
    IsVectorLinearSolution (N := N) (F := F) (L := L) = fun C ↦
      ∀ t (ht : t ∈ N.receivers), (receiverTransferMatrix C ht).rank = N.ω * L := by rfl

theorem isVectorLinearSolution_iff {F : Type*} [Field F] {L : ℕ}
    {C : VectorLinearCode N F L} :
    IsVectorLinearSolution C ↔
      ∀ t (ht : t ∈ N.receivers), (receiverTransferMatrix C ht).rank = N.ω * L := by rfl

private lemma rank_eq_mul_iff_isUnit {F : Type*} [Field F] {m L : ℕ}
    (M : Matrix (Fin m × Fin L) (Fin m × Fin L) F) :
    M.rank = m * L ↔ IsUnit M := by
  have hcard : Fintype.card (Fin m × Fin L) = m * L := by simp
  rw [← hcard, ← Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.mulVec_surjective_iff_isUnit]

/-- A vector linear code over a field is a multicast solution iff every receiver transfer matrix
is a unit in the matrix ring. -/
theorem isVectorLinearSolution_iff_isUnit {F : Type*} [Field F] {L : ℕ}
    {C : VectorLinearCode N F L} :
    IsVectorLinearSolution C ↔
      ∀ t (ht : t ∈ N.receivers), IsUnit (receiverTransferMatrix C ht) :=
  forall₂_congr fun _ ht ↦ rank_eq_mul_iff_isUnit (receiverTransferMatrix C ht)

/-- A vector linear code over a field is a multicast solution iff every receiver transfer matrix
has nonzero determinant. -/
theorem isVectorLinearSolution_iff_det_ne_zero {F : Type*} [Field F] {L : ℕ}
    {C : VectorLinearCode N F L} :
    IsVectorLinearSolution C ↔
      ∀ t (ht : t ∈ N.receivers), (receiverTransferMatrix C ht).det ≠ 0 := by
  rw [isVectorLinearSolution_iff_isUnit]
  refine forall₂_congr fun _ ht ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- A vector linear code over a field is a multicast solution iff every receiver admits a linear
decoding matrix `D` with `receiverTransferMatrix C ht * D = 1`. -/
theorem isVectorLinearSolution_iff_exists_decodingMatrix {F : Type*} [Field F] {L : ℕ}
    {C : VectorLinearCode N F L} :
    IsVectorLinearSolution C ↔
      ∀ t (ht : t ∈ N.receivers),
        ∃ D : Matrix (Fin N.ω × Fin L) (Fin N.ω × Fin L) F,
          receiverTransferMatrix C ht * D = 1 := by
  rw [isVectorLinearSolution_iff]
  refine forall₂_congr fun _ ht ↦ ?_
  have hcard : Fintype.card (Fin N.ω × Fin L) = N.ω * L := by simp
  rw [← hcard, ← Matrix.mulVec_surjective_iff_rank_eq_card,
    Matrix.mulVec_surjective_iff_exists_right_inverse]

/-- Fractional-rate `(J, L)` vector linear multicast solution with source pre-encoding matrix
`Gs : Matrix (Fin N.ω × Fin J) (Fin N.ω × Fin L) F`. -/
def IsRateLinearSolution {F : Type*} [Field F] {J L : ℕ}
    (C : VectorLinearCode N F L)
    (Gs : Matrix (Fin N.ω × Fin J) (Fin N.ω × Fin L) F) : Prop :=
  ∀ t (ht : t ∈ N.receivers), (Gs * receiverTransferMatrix C ht).rank = N.ω * J

theorem isRateLinearSolution_def {F : Type*} [Field F] {J L : ℕ} :
    IsRateLinearSolution (N := N) (F := F) (J := J) (L := L) = fun C Gs ↦
      ∀ t (ht : t ∈ N.receivers), (Gs * receiverTransferMatrix C ht).rank = N.ω * J := by rfl

theorem isRateLinearSolution_iff {F : Type*} [Field F] {J L : ℕ}
    {C : VectorLinearCode N F L}
    {Gs : Matrix (Fin N.ω × Fin J) (Fin N.ω × Fin L) F} :
    IsRateLinearSolution C Gs ↔
      ∀ t (ht : t ∈ N.receivers), (Gs * receiverTransferMatrix C ht).rank = N.ω * J := by rfl

/-- With identity source pre-encoding (`Gs = 1`, `J = L`), `IsRateLinearSolution` coincides with
`IsVectorLinearSolution`. -/
theorem isRateLinearSolution_one_iff {F : Type*} [Field F] {L : ℕ}
    {C : VectorLinearCode N F L} :
    IsRateLinearSolution C (1 : Matrix (Fin N.ω × Fin L) (Fin N.ω × Fin L) F) ↔
      IsVectorLinearSolution C := by
  simp [isRateLinearSolution_iff, isVectorLinearSolution_iff]

/-- Over a field, `(C, Gs)` is a fractional-rate `(J, L)` linear solution iff every receiver `t`
admits a linear decoding matrix `D` satisfying `(Gs * receiverTransferMatrix C ht) * D = 1`. -/
theorem isRateLinearSolution_iff_exists_decodingMatrix {F : Type*} [Field F] {J L : ℕ}
    {C : VectorLinearCode N F L}
    {Gs : Matrix (Fin N.ω × Fin J) (Fin N.ω × Fin L) F} :
    IsRateLinearSolution C Gs ↔
      ∀ t (ht : t ∈ N.receivers),
        ∃ D : Matrix (Fin N.ω × Fin L) (Fin N.ω × Fin J) F,
          (Gs * receiverTransferMatrix C ht) * D = 1 := by
  rw [isRateLinearSolution_iff]
  refine forall₂_congr fun _ ht ↦ ?_
  have hcard : Fintype.card (Fin N.ω × Fin J) = N.ω * J := by simp
  rw [← hcard, ← Matrix.mulVec_surjective_iff_rank_eq_card,
    Matrix.mulVec_surjective_iff_exists_right_inverse]

/-- Any fractional-rate `(J, L)` linear solution on a network with at least one receiver satisfies
the dimension bound `N.ω * J ≤ N.ω * L`. -/
theorem IsRateLinearSolution.mul_le_mul {F : Type*} [Field F] {J L : ℕ}
    {C : VectorLinearCode N F L}
    {Gs : Matrix (Fin N.ω × Fin J) (Fin N.ω × Fin L) F}
    (hsol : IsRateLinearSolution C Gs) (hne : N.receivers.Nonempty) :
    N.ω * J ≤ N.ω * L := by
  rcases hne with ⟨t, ht⟩
  have hle := Matrix.rank_le_card_width (Gs * receiverTransferMatrix C ht)
  rw [hsol t ht] at hle
  simpa using hle

/-- Canonical Kronecker lifting of a scalar linear network code (`L = 1`) to an `L`-dimensional
vector linear network code by acting componentwise via `κ_{d, e} • I_L`. -/
def VectorLinearCode.scalarLift {R : Type*} [Semiring R]
    (C : VectorLinearCode N R 1) (L : ℕ) : VectorLinearCode N R L where
  localKernel d e := C.localKernel d e 0 0 • (1 : Matrix (Fin L) (Fin L) R)
  localKernel_eq_zero_of_not_adjacent d e h := by
    rw [C.localKernel_eq_zero_of_not_adjacent d e h, Matrix.zero_apply, zero_smul]

@[simp, grind =]
theorem VectorLinearCode.scalarLift_localKernel {R : Type*} [Semiring R]
    (C : VectorLinearCode N R 1) (L : ℕ) (d e : Edge V) :
    (C.scalarLift L).localKernel d e =
      C.localKernel d e 0 0 • (1 : Matrix (Fin L) (Fin L) R) := by rfl

/-- Global encoding kernels of `C.scalarLift L` are scalar multiples of `I_L` controlled by the
scalar global encoding kernels of `C`. -/
theorem globalKernel_scalarLift {R : Type*} [Semiring R]
    (C : VectorLinearCode N R 1) (L : ℕ) (e : Edge V) :
    globalKernel (C.scalarLift L) e =
      Matrix.of fun p b ↦ globalKernel C e (p.1, 0) 0 *
        (1 : Matrix (Fin L) (Fin L) R) p.2 b := by
  let G : Edge V → Matrix (Fin N.ω × Fin L) (Fin L) R := fun e' ↦
    Matrix.of fun p b ↦ globalKernel C e' (p.1, 0) 0 * (1 : Matrix (Fin L) (Fin L) R) p.2 b
  suffices hG : G = globalKernel (C.scalarLift L) by exact (congrFun hG e).symm
  refine globalKernel_unique (C.scalarLift L) G (fun i j a b ↦ ?_) (fun e' he' ↦ ?_)
  · simp only [G, Matrix.of_apply, globalKernel_outSource, and_true, Matrix.one_apply]
    split_ifs <;> simp_all
  · ext ⟨j, a⟩ b
    simp only [G, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      VectorLinearCode.scalarLift_localKernel, Matrix.smul_apply, smul_eq_mul]
    rw [globalKernel_of_src_ne_source C he']
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hsum :
        (∑ x : Fin L,
            globalKernel C d (j, 0) 0 * (1 : Matrix (Fin L) (Fin L) R) a x *
              (C.localKernel d e' 0 0 * (1 : Matrix (Fin L) (Fin L) R) x b)) =
          ∑ x : Fin L,
            if x = a then
              globalKernel C d (j, 0) 0 * C.localKernel d e' 0 0 *
                (1 : Matrix (Fin L) (Fin L) R) a b
            else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxa : x = a
      · subst hxa
        simp [Matrix.one_apply]
      · simp [Matrix.one_apply, hxa, Ne.symm hxa]
    rw [hsum, Finset.sum_ite_eq' Finset.univ a]
    simp

/-- Receiver transfer matrix of `C.scalarLift L` is the Kronecker product of the `ω × ω` scalar
transfer matrix of `C` with `I_L`. -/
theorem receiverTransferMatrix_scalarLift_eq_kronecker {R : Type*} [Semiring R]
    (C : VectorLinearCode N R 1) (L : ℕ) {t : V} (ht : t ∈ N.receivers) :
    receiverTransferMatrix (C.scalarLift L) ht =
      (Matrix.of fun i j : Fin N.ω ↦ receiverTransferMatrix C ht (i, 0) (j, 0)) ⊗ₖ
        (1 : Matrix (Fin L) (Fin L) R) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [receiverTransferMatrix_apply, globalKernel_scalarLift]
  rfl

/-- For `L > 0`, `C.scalarLift L` is an `L`-dimensional vector linear solution iff `C` is a
scalar (`L = 1`) linear solution. -/
theorem isVectorLinearSolution_scalarLift_iff {F : Type*} [Field F]
    (C : VectorLinearCode N F 1) {L : ℕ} (hL : 0 < L) :
    IsVectorLinearSolution (C.scalarLift L) ↔ IsVectorLinearSolution C := by
  rw [isVectorLinearSolution_iff_det_ne_zero, isVectorLinearSolution_iff_det_ne_zero]
  refine forall₂_congr fun t ht ↦ ?_
  rw [receiverTransferMatrix_scalarLift_eq_kronecker C L ht, Matrix.det_kronecker, Matrix.det_one,
    one_pow, mul_one, Fintype.card_fin, pow_ne_zero_iff hL.ne']
  let e : Fin N.ω ≃ Fin N.ω × Fin 1 :=
    { toFun := fun i ↦ (i, 0)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, z⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 z) }
  have hsub :
      (Matrix.of fun i j : Fin N.ω ↦ receiverTransferMatrix C ht (i, 0) (j, 0)) =
        (receiverTransferMatrix C ht).submatrix e e := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

end Solutions

end VectorLinearCode

/-! ### The classical `(n, k)`-combination network -/

section CombinationNetwork

/-- Four-layer vertex type of the `(n, k)`-combination network: `source`, `relay`, `n` middle
layer vertices `mid j`, and `Nat.choose n k` receiver vertices `sink S` indexed by `k`-subsets
`S ⊆ Fin n`. -/
inductive CombVertex (n k : ℕ) : Type
  /-- Multicast source vertex `s`. -/
  | source : CombVertex n k
  /-- Bottleneck relay vertex `r` receiving `k` parallel edges from `source`. -/
  | relay : CombVertex n k
  /-- `j`-th middle vertex receiving one edge from `relay`. -/
  | mid (j : Fin n) : CombVertex n k
  /-- Receiver vertex indexed by a `k`-element subset `S ⊆ Fin n`. -/
  | sink (S : {S : Finset (Fin n) // S.card = k}) : CombVertex n k
  deriving DecidableEq

/-- Decomposition of `CombVertex n k` as a disjoint union of its four layers. -/
def CombVertex.equivSum (n k : ℕ) :
    CombVertex n k ≃ Unit ⊕ Unit ⊕ Fin n ⊕ {S : Finset (Fin n) // S.card = k} where
  toFun
    | .source => Sum.inl ()
    | .relay => Sum.inr (Sum.inl ())
    | .mid j => Sum.inr (Sum.inr (Sum.inl j))
    | .sink S => Sum.inr (Sum.inr (Sum.inr S))
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl ()) => .relay
    | Sum.inr (Sum.inr (Sum.inl j)) => .mid j
    | Sum.inr (Sum.inr (Sum.inr S)) => .sink S
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨⟨⟩⟩ | ⟨j | S⟩ <;> rfl

/-- Finite vertex instance on `CombVertex n k`. -/
instance instFintypeCombVertex (n k : ℕ) : Fintype (CombVertex n k) :=
  Fintype.ofEquiv _ (CombVertex.equivSum n k).symm

/-- Directed arrow type between vertices of `CombVertex n k`: `Fin k` parallel edges
`source ⟶ relay`, a unique `Unit` edge `relay ⟶ mid j`, and a `PLift (j ∈ S.1)` edge
`mid j ⟶ sink S`. -/
abbrev CombHom {n k : ℕ} : CombVertex n k → CombVertex n k → Type
  | .source, .relay => Fin k
  | .relay, .mid _ => Unit
  | .mid j, .sink S => PLift (j ∈ S.1)
  | _, _ => Empty

/-- Quiver structure on `CombVertex n k`. -/
instance instQuiverCombVertex (n k : ℕ) : Quiver (CombVertex n k) where
  Hom := CombHom

/-- Finite arrow types between any two vertices of `CombVertex n k`. -/
instance instFintypeCombHom (n k : ℕ) : ∀ u v : CombVertex n k, Fintype (u ⟶ v)
  | .source, .relay => inferInstanceAs (Fintype (Fin k))
  | .relay, .mid _ => inferInstanceAs (Fintype Unit)
  | .mid j, .sink S =>
    if h : j ∈ S.1 then
      { elems := {PLift.up h}
        complete := fun ⟨_⟩ ↦ Finset.mem_singleton_self _ }
    else
      { elems := ∅
        complete := fun ⟨hp⟩ ↦ (h hp).elim }
  | .source, .source | .source, .mid _ | .source, .sink _
  | .relay, .source | .relay, .relay | .relay, .sink _
  | .mid _, .source | .mid _, .relay | .mid _, .mid _
  | .sink _, .source | .sink _, .relay | .sink _, .mid _ | .sink _, .sink _ =>
    inferInstanceAs (Fintype Empty)

/-- Decidable equality on arrows between any two vertices of `CombVertex n k`. -/
instance instDecidableEqCombHom (n k : ℕ) : ∀ u v : CombVertex n k, DecidableEq (u ⟶ v)
  | .source, .relay => inferInstanceAs (DecidableEq (Fin k))
  | .relay, .mid _ => inferInstanceAs (DecidableEq Unit)
  | .mid _, .sink _ => fun ⟨a⟩ ⟨b⟩ ↦ Decidable.isTrue (congrArg PLift.up (Subsingleton.elim a b))
  | .source, .source | .source, .mid _ | .source, .sink _
  | .relay, .source | .relay, .relay | .relay, .sink _
  | .mid _, .source | .mid _, .relay | .mid _, .mid _
  | .sink _, .source | .sink _, .relay | .sink _, .mid _ | .sink _, .sink _ =>
    inferInstanceAs (DecidableEq Empty)

private def combLayer {n k : ℕ} : CombVertex n k → ℕ
  | .source => 0
  | .relay => 1
  | .mid _ => 2
  | .sink _ => 3

private lemma combLayer_lt_of_hom {n k : ℕ} {u v : CombVertex n k} (f : u ⟶ v) :
    combLayer u < combLayer v := by
  cases u <;> cases v <;> cases f <;> simp [combLayer]

private lemma combLayer_le_of_walk {n k : ℕ} {u v : CombVertex n k}
    (p : TauCeti.ArrowWalk (@Quiver.Hom (CombVertex n k) _) u v) :
    combLayer u ≤ combLayer v := by
  induction p with
  | nil => exact le_rfl
  | cons _ f ih => exact ih.trans (combLayer_lt_of_hom f).le

private lemma combWalk_eq_nil {n k : ℕ} (v : CombVertex n k)
    (p : TauCeti.ArrowWalk (@Quiver.Hom (CombVertex n k) _) v v) :
    p = .nil v := by
  cases p with
  | nil => rfl
  | @cons w _ q f =>
    exact absurd (lt_of_le_of_lt (combLayer_le_of_walk q) (combLayer_lt_of_hom f)) (lt_irrefl _)

/-- Finite set of receiver vertices `{.sink S | S.card = k}` in `CombVertex n k`. -/
def CombVertex.receivers (n k : ℕ) : Finset (CombVertex n k) :=
  Finset.univ.image CombVertex.sink

/-- Canonical bijection between `Fin k` and outgoing edges leaving `CombVertex.source`. -/
def CombVertex.outSourceEquiv (n k : ℕ) :
    Fin k ≃ OutEdge (CombVertex n k) .source where
  toFun i := ⟨⟨.source, .relay, i⟩, rfl⟩
  invFun e := by
    rcases e with ⟨⟨u, v, f⟩, hu⟩
    cases hu
    cases v with
    | relay => exact f
    | source => exact Empty.elim f
    | mid _ => exact Empty.elim f
    | sink _ => exact Empty.elim f
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨⟨u, v, f⟩, hu⟩
    cases hu
    cases v with
    | relay => rfl
    | source => exact Empty.elim f
    | mid _ => exact Empty.elim f
    | sink _ => exact Empty.elim f

private def combInSinkSubtypeEquiv {n k : ℕ} (S : {S : Finset (Fin n) // S.card = k}) :
    {j : Fin n // j ∈ S.1} ≃ InEdge (CombVertex n k) (.sink S) where
  toFun j := ⟨⟨.mid j.1, .sink S, PLift.up j.2⟩, rfl⟩
  invFun e := by
    rcases e with ⟨⟨u, v, f⟩, hv⟩
    cases hv
    cases u with
    | mid j => exact ⟨j, f.down⟩
    | source => exact Empty.elim f
    | relay => exact Empty.elim f
    | sink _ => exact Empty.elim f
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨⟨u, v, f⟩, hv⟩
    cases hv
    cases u with
    | mid j =>
      rcases f with ⟨hf⟩
      rfl
    | source => exact Empty.elim f
    | relay => exact Empty.elim f
    | sink _ => exact Empty.elim f

/-- Canonical bijection between `Fin k` and incoming edges entering `CombVertex.sink S`, ordered
by `S.1.orderIsoOfFin S.2`. -/
def CombVertex.inSinkEquiv {n k : ℕ} (S : {S : Finset (Fin n) // S.card = k}) :
    Fin k ≃ InEdge (CombVertex n k) (.sink S) :=
  (S.1.orderIsoOfFin S.2).toEquiv.trans (combInSinkSubtypeEquiv S)

/-- Dispatch incoming-edge equivalences across receiver vertices in `CombVertex.receivers n k`. -/
def CombVertex.inReceiverEquiv {n k : ℕ} :
    ∀ t ∈ CombVertex.receivers n k, Fin k ≃ InEdge (CombVertex n k) t
  | .sink S, _ => CombVertex.inSinkEquiv S
  | .source, ht => False.elim (by simp [CombVertex.receivers] at ht)
  | .relay, ht => False.elim (by simp [CombVertex.receivers] at ht)
  | .mid _, ht => False.elim (by simp [CombVertex.receivers] at ht)

/-- The `(n, k)`-combination multicast network on `CombVertex n k`, with multicast parameter
`ω = k`, source `.source`, and receivers `{.sink S | S.card = k}` ordered by `S.orderEmbOfFin`. -/
abbrev combinationNetwork (n k : ℕ) : MulticastNetwork (CombVertex n k) where
  source := .source
  receivers := CombVertex.receivers n k
  source_not_mem_receivers := by simp [CombVertex.receivers]
  isEmpty_inEdge_source := by
    exact ⟨fun ⟨⟨u, _, f⟩, h⟩ ↦ by cases h; cases u <;> exact Empty.elim f⟩
  isAcyclic := by exact combWalk_eq_nil
  ω := k
  outSourceEquiv := CombVertex.outSourceEquiv n k
  inReceiverEquiv := CombVertex.inReceiverEquiv

theorem combinationNetwork_source (n k : ℕ) :
    (combinationNetwork n k).source = .source := rfl

theorem combinationNetwork_ω (n k : ℕ) :
    (combinationNetwork n k).ω = k := rfl

@[simp, grind =]
theorem mem_combinationNetwork_receivers {n k : ℕ} {v : CombVertex n k} :
    v ∈ CombVertex.receivers n k ↔ ∃ S, v = .sink S := by
  simp [CombVertex.receivers, eq_comm]

theorem sink_mem_combinationNetwork_receivers {n k : ℕ}
    (S : {S : Finset (Fin n) // S.card = k}) :
    CombVertex.sink S ∈ (combinationNetwork n k).receivers :=
  mem_combinationNetwork_receivers.mpr ⟨S, rfl⟩

/-- The `(n, k)`-combination network has at least one receiver iff `k ≤ n`. -/
theorem combinationNetwork_receivers_nonempty_iff (n k : ℕ) :
    (combinationNetwork n k).receivers.Nonempty ↔ k ≤ n := by
  constructor
  · rintro ⟨v, hv⟩
    rcases mem_combinationNetwork_receivers.mp hv with ⟨S, -⟩
    have hle := S.1.card_le_univ
    simpa [S.2] using hle
  · intro hkn
    obtain ⟨S, -, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hkn)
    exact ⟨.sink ⟨S, hcard⟩, sink_mem_combinationNetwork_receivers ⟨S, hcard⟩⟩

@[simp, grind =]
theorem combinationNetwork_outSourceEquiv_apply (n k : ℕ) (i : Fin k) :
    (CombVertex.outSourceEquiv n k i).1 = ⟨.source, .relay, i⟩ := by rfl

@[simp, grind =]
theorem combinationNetwork_inReceiverEquiv_sink_apply {n k : ℕ}
    (S : {S : Finset (Fin n) // S.card = k})
    (ht : CombVertex.sink S ∈ CombVertex.receivers n k) (i : Fin k) :
    (CombVertex.inReceiverEquiv (.sink S) ht i).1 =
      ⟨.mid (S.1.orderEmbOfFin S.2 i), .sink S,
        PLift.up (Finset.orderEmbOfFin_mem S.1 S.2 i)⟩ := by rfl

/-- Explicit `i`-th path `source → relay → mid (S_i) → sink S` in `combinationNetwork n k`. -/
private def combSinkPath {n k : ℕ} (S : {S : Finset (Fin n) // S.card = k}) (i : Fin k) :
    TauCeti.ArrowWalk (@Quiver.Hom (CombVertex n k) _) CombVertex.source (.sink S) :=
  let p₁ : TauCeti.ArrowWalk (@Quiver.Hom (CombVertex n k) _) CombVertex.source .relay :=
    (TauCeti.ArrowWalk.nil CombVertex.source).cons (i : CombVertex.source ⟶ CombVertex.relay)
  let j := S.1.orderEmbOfFin S.2 i
  let p₂ : TauCeti.ArrowWalk (@Quiver.Hom (CombVertex n k) _) CombVertex.source (.mid j) :=
    p₁.cons (() : CombVertex.relay ⟶ CombVertex.mid j)
  p₂.cons (PLift.up (Finset.orderEmbOfFin_mem S.1 S.2 i) : CombVertex.mid j ⟶ CombVertex.sink S)

/-- Every `(n, k)`-combination network satisfies the multicast min-cut condition of capacity `k`:
for every receiver `sink S`, the `k` paths through `mid (S.1.orderEmbOfFin S.2 i)` are simple and
pairwise edge-disjoint. -/
theorem combinationNetwork_hasMinCutAtLeast (n k : ℕ) :
    HasMinCutAtLeast (combinationNetwork n k) := by
  rw [hasMinCutAtLeast_iff_exists_edgeDisjoint_paths]
  intro t ht
  rcases mem_combinationNetwork_receivers.mp ht with ⟨S, rfl⟩
  refine ⟨combSinkPath S, fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
  · rw [TauCeti.ArrowWalk.isPath_def]
    change List.Nodup
      [CombVertex.source, .relay, .mid (S.1.orderEmbOfFin S.2 i), .sink S]
    simp
  · dsimp only
    rw [List.disjoint_iff_ne]
    intro a ha b hb hab
    simp only [combSinkPath, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have hinj := (S.1.orderEmbOfFin S.2).injective
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · cases hab
      exact hne rfl
    · cases hab
    · cases hab
    · cases hab
    · exact hne (hinj (CombVertex.mid.inj (congrArg (fun x ↦ x.2.1) hab)))
    · cases hab
    · cases hab
    · cases hab
    · exact hne (hinj (CombVertex.mid.inj (congrArg Sigma.fst hab)))

/-- Local encoding kernel on `combinationNetwork n k` determined by an `k × n` block matrix `K`
of `L × L` matrices on `(source ⟶ relay, relay ⟶ mid j)` pairs and `1` on `(mid j ⟶ sink S)`. -/
private def combinationLocalKernel {n k L : ℕ} {R : Type*} [Semiring R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin L) (Fin L) R))
    (d e : Edge (CombVertex n k)) : Matrix (Fin L) (Fin L) R :=
  match d, e with
  | ⟨.source, .relay, i⟩, ⟨.relay, .mid j, ()⟩ => K i j
  | ⟨.relay, .mid j, ()⟩, ⟨.mid j', .sink _, _⟩ => if j = j' then 1 else 0
  | _, _ => 0

/-- Canonical `L`-dimensional vector linear code on `combinationNetwork n k` induced by a `k × n`
matrix `K` of `L × L` relay encoding blocks and identity forwarding at middle vertices. -/
def combinationVectorCode {n k L : ℕ} {R : Type*} [Semiring R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin L) (Fin L) R)) :
    VectorLinearCode (combinationNetwork n k) R L where
  localKernel := combinationLocalKernel K
  localKernel_eq_zero_of_not_adjacent d e h := by
    rcases d with ⟨u₁, v₁, f₁⟩
    rcases e with ⟨u₂, v₂, f₂⟩
    cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂
    all_goals first
      | exact Empty.elim f₁
      | exact Empty.elim f₂
      | rfl
      | exact absurd rfl h
      | (cases f₁; dsimp [combinationLocalKernel];
          exact ite_eq_right_iff.mpr fun hjj ↦ absurd (congrArg CombVertex.mid hjj) h)

@[simp, grind =]
theorem combinationVectorCode_localKernel_relay {n k L : ℕ} {R : Type*} [Semiring R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin L) (Fin L) R)) (i : Fin k) (j : Fin n) :
    (combinationVectorCode K).localKernel ⟨.source, .relay, i⟩ ⟨.relay, .mid j, ()⟩ =
      K i j := by rfl

@[simp, grind =]
theorem combinationVectorCode_localKernel_mid {n k L : ℕ} {R : Type*} [Semiring R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin L) (Fin L) R))
    (j j' : Fin n) (S : {S : Finset (Fin n) // S.card = k}) (h : PLift (j' ∈ S.1)) :
    (combinationVectorCode K).localKernel ⟨.relay, .mid j, ()⟩ ⟨.mid j', .sink S, h⟩ =
      if j = j' then 1 else 0 := by rfl

private def combInRelayEquiv (n k : ℕ) :
    Fin k ≃ InEdge (CombVertex n k) .relay where
  toFun i := ⟨⟨.source, .relay, i⟩, rfl⟩
  invFun e := by
    rcases e with ⟨⟨u, v, f⟩, hv⟩
    cases hv
    cases u with
    | source => exact f
    | relay => exact Empty.elim f
    | mid _ => exact Empty.elim f
    | sink _ => exact Empty.elim f
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨⟨u, v, f⟩, hv⟩
    cases hv
    cases u with
    | source => rfl
    | relay => exact Empty.elim f
    | mid _ => exact Empty.elim f
    | sink _ => exact Empty.elim f

private def combInMidEquiv (n k : ℕ) (j : Fin n) :
    Unit ≃ InEdge (CombVertex n k) (.mid j) where
  toFun _ := ⟨⟨.relay, .mid j, ()⟩, rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨⟨u, v, f⟩, hv⟩
    cases hv
    cases u with
    | relay =>
      cases f
      rfl
    | source => exact Empty.elim f
    | mid _ => exact Empty.elim f
    | sink _ => exact Empty.elim f

/-- Global encoding kernel on the `j`-th middle edge `relay ⟶ mid j` of `combinationVectorCode K`
is the `j`-th block column `K · j`. -/
theorem globalKernel_combinationVectorCode_relay_mid {n k L : ℕ} {R : Type*} [Semiring R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin L) (Fin L) R))
    (j : Fin n) (i : Fin k) (a b : Fin L) :
    globalKernel (combinationVectorCode K) ⟨.relay, .mid j, ()⟩ (i, a) b = K i j a b := by
  have he : Edge.src (⟨.relay, .mid j, ()⟩ : Edge (CombVertex n k)) ≠
      (combinationNetwork n k).source := by rintro ⟨⟩
  have hmat :
      globalKernel (combinationVectorCode K) ⟨.relay, .mid j, ()⟩ =
        ∑ r : Fin k,
          globalKernel (combinationVectorCode K) (combInRelayEquiv n k r).1 *
            (combinationVectorCode K).localKernel (combInRelayEquiv n k r).1
              ⟨.relay, .mid j, ()⟩ := by
    rw [globalKernel_of_src_ne_source_inEdge (combinationVectorCode K) he]
    exact ((combInRelayEquiv n k).sum_comp _).symm
  have hentry := congrFun (congrFun hmat (i, a)) b
  rw [hentry, Matrix.sum_apply]
  have hterm : ∀ r : Fin k,
      (globalKernel (combinationVectorCode K) (combInRelayEquiv n k r).1 *
        (combinationVectorCode K).localKernel (combInRelayEquiv n k r).1
          ⟨.relay, .mid j, ()⟩) (i, a) b =
        if r = i then K i j a b else 0 := by
    intro r
    change (globalKernel (combinationVectorCode K)
        ((combinationNetwork n k).outSourceEquiv r).1 * K r j) (i, a) b = _
    rw [Matrix.mul_apply]
    have hinner :
        (∑ c : Fin L, globalKernel (combinationVectorCode K)
            ((combinationNetwork n k).outSourceEquiv r).1 (i, a) c * K r j c b) =
          ∑ c : Fin L, if c = a ∧ r = i then K r j c b else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [globalKernel_outSource]
      by_cases hri : r = i
      · subst hri
        by_cases hca : a = c
        · subst hca
          simp
        · simp [hca, Ne.symm hca]
      · simp [hri]
    rw [hinner]
    by_cases hri : r = i
    · subst hri
      simp
    · simp [hri]
  simp_rw [hterm]
  simp

/-- Global encoding kernel on an incoming sink edge `mid j ⟶ sink S` of `combinationVectorCode K`
equals the `j`-th block column `K · j`. -/
theorem globalKernel_combinationVectorCode_mid_sink {n k L : ℕ} {R : Type*} [Semiring R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin L) (Fin L) R))
    (j : Fin n) (S : {S : Finset (Fin n) // S.card = k}) (h : PLift (j ∈ S.1))
    (i : Fin k) (a b : Fin L) :
    globalKernel (combinationVectorCode K) ⟨.mid j, .sink S, h⟩ (i, a) b = K i j a b := by
  have he : Edge.src (⟨.mid j, .sink S, h⟩ : Edge (CombVertex n k)) ≠
      (combinationNetwork n k).source := by rintro ⟨⟩
  have hmat :
      globalKernel (combinationVectorCode K) ⟨.mid j, .sink S, h⟩ =
        globalKernel (combinationVectorCode K) ⟨.relay, .mid j, ()⟩ := by
    rw [globalKernel_of_src_ne_source_inEdge (combinationVectorCode K) he]
    refine (((combInMidEquiv n k j).sum_comp _).symm).trans ?_
    rw [Fintype.sum_unique]
    dsimp [combInMidEquiv]
    simp [combinationVectorCode_localKernel_mid]
  rw [congrFun (congrFun hmat (i, a)) b]
  exact globalKernel_combinationVectorCode_relay_mid K j i a b

/-- Receiver transfer matrix of `combinationVectorCode K` at `CombVertex.sink S` selects the `k`
block columns of `K` indexed in increasing order by `S.1.orderEmbOfFin S.2`. -/
theorem receiverTransferMatrix_combinationVectorCode {n k L : ℕ} {R : Type*} [Semiring R]
    (K : Matrix (Fin k) (Fin n) (Matrix (Fin L) (Fin L) R))
    (S : {S : Finset (Fin n) // S.card = k})
    (ht : CombVertex.sink S ∈ (combinationNetwork n k).receivers)
    (i r : Fin k) (a b : Fin L) :
    receiverTransferMatrix (combinationVectorCode K) ht (i, a) (r, b) =
      K i (S.1.orderEmbOfFin S.2 r) a b := by
  rw [receiverTransferMatrix_apply]
  change globalKernel (combinationVectorCode K) (CombVertex.inReceiverEquiv (.sink S) ht r).1
      (i, a) b = _
  rw [combinationNetwork_inReceiverEquiv_sink_apply]
  exact globalKernel_combinationVectorCode_mid_sink K (S.1.orderEmbOfFin S.2 r) S
    (PLift.up (Finset.orderEmbOfFin_mem S.1 S.2 r)) i a b

/-- When each block of `K` is a scalar multiple `A i j • I_L`, the receiver transfer matrix at
`sink S` is the Kronecker product `(A.submatrix id (S.1.orderEmbOfFin S.2)) ⊗ₖ I_L`. -/
theorem receiverTransferMatrix_combinationScalarBlock {n k L : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin k) (Fin n) R)
    (S : {S : Finset (Fin n) // S.card = k})
    (ht : CombVertex.sink S ∈ (combinationNetwork n k).receivers) :
    receiverTransferMatrix
        (combinationVectorCode (Matrix.of fun i j ↦ A i j • (1 : Matrix (Fin L) (Fin L) R)))
        ht =
      (A.submatrix id (S.1.orderEmbOfFin S.2)) ⊗ₖ (1 : Matrix (Fin L) (Fin L) R) := by
  ext ⟨i, a⟩ ⟨r, b⟩
  rw [receiverTransferMatrix_combinationVectorCode]
  simp

/-! ### Non-vacuity and routing-insufficiency witnesses on the `(3, 2)`-combination network -/

/-- Binary `2 × 3` single-parity-check matrix `[[1, 0, 1], [0, 1, 1]]` over `ZMod 2`. -/
def parityCheck32Matrix : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) ∨ (j : ℕ) = 2 then 1 else 0

/-- Scalar (`L = 1`) single-parity-check linear network code on `combinationNetwork 3 2` over
`ZMod 2`. -/
def parityCheck32Code : VectorLinearCode (combinationNetwork 3 2) (ZMod 2) 1 :=
  combinationVectorCode
    (Matrix.of fun i j ↦ parityCheck32Matrix i j • (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))

private lemma det_parityCheck32_ne_zero (u v : Fin 3) (huv : u < v) :
    parityCheck32Matrix 0 u * parityCheck32Matrix 1 v -
      parityCheck32Matrix 0 v * parityCheck32Matrix 1 u ≠ 0 := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd huv (by decide)
    | decide

/-- The binary single-parity-check code `parityCheck32Code` is a rate-1 linear multicast solution
on the `(3, 2)`-combination network over `ZMod 2`. -/
theorem isVectorLinearSolution_parityCheck32Code :
    IsVectorLinearSolution parityCheck32Code := by
  rw [isVectorLinearSolution_iff_det_ne_zero]
  intro t ht
  rcases mem_combinationNetwork_receivers.mp ht with ⟨S, rfl⟩
  rw [parityCheck32Code, receiverTransferMatrix_combinationScalarBlock, Matrix.det_kronecker,
    Matrix.det_one, one_pow, mul_one, Fintype.card_fin, pow_one, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq]
  exact det_parityCheck32_ne_zero (S.1.orderEmbOfFin S.2 0) (S.1.orderEmbOfFin S.2 1)
    ((S.1.orderEmbOfFin S.2).strictMono (by decide : (0 : Fin 2) < 1))

/-- Scalar (`L = 1`) pure routing code on `combinationNetwork 3 2` over `F`, in which middle
vertex `j` forwards source symbol `route j`. -/
def routing32Code (F : Type*) [Semiring F] (route : Fin 3 → Fin 2) :
    VectorLinearCode (combinationNetwork 3 2) F 1 :=
  combinationVectorCode
    (Matrix.of fun i j ↦
      (if route j = i then (1 : F) else 0) • (1 : Matrix (Fin 1) (Fin 1) F))

/-- Over any field `F`, no scalar routing code `routing32Code F route` is a multicast solution on
`combinationNetwork 3 2`, even though `HasMinCutAtLeast (combinationNetwork 3 2)` holds. -/
theorem not_isVectorLinearSolution_routing32Code {F : Type*} [Field F] (route : Fin 3 → Fin 2) :
    ¬ IsVectorLinearSolution (routing32Code F route) := by
  rw [isVectorLinearSolution_iff_det_ne_zero]
  push Not
  have hpig : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ route j₁ = route j₂ := by
    by_cases h01 : route 0 = route 1
    · exact ⟨0, 1, by decide, h01⟩
    · by_cases h02 : route 0 = route 2
      · exact ⟨0, 2, by decide, h02⟩
      · refine ⟨1, 2, by decide, Fin.ext ?_⟩
        have h0 := (route 0).2
        have h1 := (route 1).2
        have h2 := (route 2).2
        have h01' : (route 0 : ℕ) ≠ (route 1 : ℕ) := fun h ↦ h01 (Fin.ext h)
        have h02' : (route 0 : ℕ) ≠ (route 2 : ℕ) := fun h ↦ h02 (Fin.ext h)
        omega
  rcases hpig with ⟨j₁, j₂, hne, hroute⟩
  let S : {S : Finset (Fin 3) // S.card = 2} := ⟨{j₁, j₂}, Finset.card_pair hne⟩
  have ht : CombVertex.sink S ∈ (combinationNetwork 3 2).receivers :=
    sink_mem_combinationNetwork_receivers S
  refine ⟨.sink S, ht, ?_⟩
  refine Matrix.det_zero_of_column_eq (i := (0, 0)) (j := (1, 0)) (by decide) fun ⟨i, a⟩ ↦ ?_
  fin_cases a
  rw [routing32Code, receiverTransferMatrix_combinationVectorCode,
    receiverTransferMatrix_combinationVectorCode]
  have hm0 : S.1.orderEmbOfFin S.2 0 ∈ ({j₁, j₂} : Finset (Fin 3)) :=
    Finset.orderEmbOfFin_mem S.1 S.2 0
  have hm1 : S.1.orderEmbOfFin S.2 1 ∈ ({j₁, j₂} : Finset (Fin 3)) :=
    Finset.orderEmbOfFin_mem S.1 S.2 1
  have hr : route (S.1.orderEmbOfFin S.2 0) = route (S.1.orderEmbOfFin S.2 1) := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> rw [h0, h1] <;> simp [hroute]
  simp [hr]

end CombinationNetwork

end NetworkCoding
