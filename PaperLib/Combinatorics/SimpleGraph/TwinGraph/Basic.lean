module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Twin Vertices, Transposition Automorphisms, Twin-Sets, and Twin Equivalence

This module develops the foundational theory of adjacent (true) twins, non-adjacent (false) twins,
twin-sets, and the canonical twin equivalence relation on `SimpleGraph V` under standard Lean
axioms:

1. **Adjacent and non-adjacent twins**: `PaperLib.SimpleGraph.IsAdjTwin`,
   `PaperLib.SimpleGraph.IsNonAdjTwin`, and `PaperLib.SimpleGraph.IsTwin`, characterized both by
   open/closed neighborhoods and by uniform adjacency outside `{u, v}`, together with transposition
   automorphisms `PaperLib.SimpleGraph.IsTwin.swapIso`.
2. **Distance invariance and structural lemmas**: equality of `edist` and `dist` from twins to any
   external vertex `x ∉ {u, v}`, exclusion of mixed adjacent/non-adjacent twin pairs inside any
   3-vertex set, transitivity of `PaperLib.SimpleGraph.IsTwin` on distinct triples, induced-subgraph
   and isomorphism invariance, and the clique/independent-set dichotomy for
   `PaperLib.SimpleGraph.IsTwinSet`.
3. **Twin equivalence relation**: `PaperLib.SimpleGraph.twinSetoid` (`u = v ∨ IsTwin G u v`),
   together with benchmark witnesses on `pathGraph 3` and `⊤ : SimpleGraph (Fin 3)`.

## Main definitions

* `PaperLib.SimpleGraph.IsAdjTwin`: Distinct vertices `u ≠ v` whose closed neighborhoods coincide.
* `PaperLib.SimpleGraph.IsNonAdjTwin`: Distinct vertices `u ≠ v` whose open neighborhoods coincide.
* `PaperLib.SimpleGraph.IsTwin`: Disjunction of adjacent twins and non-adjacent twins.
* `PaperLib.SimpleGraph.IsTwin.swapIso`: Canonical transposition automorphism `G ≃g G` swapping two
  twins `u` and `v`.
* `PaperLib.SimpleGraph.IsTwinSet`: Subset `T` whose distinct pairs are pairwise twins in `G`.
* `PaperLib.SimpleGraph.twinSetoid`: Canonical twin equivalence relation on `V`.

## Main results

* `PaperLib.SimpleGraph.isTwin_iff_forall_ne`: Distinct vertices `u ≠ v` are twins iff every
  external vertex `x ∉ {u, v}` has identical adjacency to `u` and `v`.
* `PaperLib.SimpleGraph.isTwin_iff_swap_adj`: Distinct vertices `u ≠ v` are twins iff swapping `u`
  and `v` preserves adjacency.
* `PaperLib.SimpleGraph.IsTwin.edist_eq` and `PaperLib.SimpleGraph.IsTwin.dist_eq`: Twin distance
  invariance to any external vertex `x ∉ {u, v}`.
* `PaperLib.SimpleGraph.IsAdjTwin.not_isNonAdjTwin_right` and
  `PaperLib.SimpleGraph.not_exists_adjTwin_and_nonAdjTwin_of_ncard_eq_three`: Exclusion of mixed
  adjacent and non-adjacent twin pairs in a 3-vertex set.
* `PaperLib.SimpleGraph.IsTwin.trans_of_ne`: Transitivity of `IsTwin` on distinct triples.
* `PaperLib.SimpleGraph.IsTwinSet.pairwise_isAdjTwin_or_isNonAdjTwin` and
  `PaperLib.SimpleGraph.IsTwinSet.isClique_or_isIndepSet`: Every twin-set is uniformly adjacent or
  uniformly non-adjacent, hence a clique or an independent set.

## References

* A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*, Society for Industrial and
  Applied Mathematics, 1999, doi:10.1137/1.9780898719796.
* R. M. McConnell and J. P. Spinrad, *Modular decomposition and transitive orientation*, Discrete
  Math. (1999), doi:10.1016/s0012-365x(98)00319-7.
* H. L. Bodlaender and R. H. Möhring, *The Pathwidth and Treewidth of Cographs*, SIAM J. Discrete
  Math. (1993), doi:10.1137/0406014.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, Berlin, 2017,
  doi:10.1007/978-3-662-53622-3.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Twins

variable {V W : Type*}

/-- Distinct vertices `u ≠ v` are *adjacent twins* (or *true twins*) in `G` if their closed
neighborhoods `insert u (G.neighborSet u)` and `insert v (G.neighborSet v)` coincide. -/
def IsAdjTwin (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ insert u (G.neighborSet u) = insert v (G.neighborSet v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsAdjTwin`. -/
theorem isAdjTwin_def (G : SimpleGraph V) (u v : V) :
    IsAdjTwin G u v ↔ u ≠ v ∧ insert u (G.neighborSet u) = insert v (G.neighborSet v) := Iff.rfl

/-- Adjacent twins are distinct. -/
theorem IsAdjTwin.ne {G : SimpleGraph V} {u v : V} (h : IsAdjTwin G u v) : u ≠ v := h.1

/-- `IsAdjTwin` is symmetric. -/
theorem IsAdjTwin.symm {G : SimpleGraph V} {u v : V} (h : IsAdjTwin G u v) : IsAdjTwin G v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Symmetry equivalence for `PaperLib.SimpleGraph.IsAdjTwin`. -/
theorem isAdjTwin_comm {G : SimpleGraph V} {u v : V} : IsAdjTwin G u v ↔ IsAdjTwin G v u :=
  ⟨IsAdjTwin.symm, IsAdjTwin.symm⟩

/-- Adjacent twins are adjacent in `G`. -/
theorem IsAdjTwin.adj {G : SimpleGraph V} {u v : V} (h : IsAdjTwin G u v) : G.Adj u v := by
  have hu : u ∈ insert v (G.neighborSet v) := h.2 ▸ Set.mem_insert u _
  rcases Set.mem_insert_iff.mp hu with rfl | huv
  · exact absurd rfl h.1
  · exact huv.symm

/-- Adjacent twins have identical adjacency to every vertex outside `{u, v}`. -/
theorem IsAdjTwin.adj_iff_of_ne {G : SimpleGraph V} {u v x : V} (h : IsAdjTwin G u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : G.Adj u x ↔ G.Adj v x := by
  have hx := Set.ext_iff.mp h.2 x
  simpa [Set.mem_insert_iff, hxu, hxv] using hx

/-- Characterization of `IsAdjTwin` via `G.Adj u v` and identical adjacency outside `{u, v}`. -/
theorem isAdjTwin_iff {G : SimpleGraph V} {u v : V} :
    IsAdjTwin G u v ↔
      G.Adj u v ∧ ∀ x : V, x ≠ u → x ≠ v → (G.Adj u x ↔ G.Adj v x) := by
  refine ⟨fun h ↦ ⟨h.adj, fun _ hxu hxv ↦ h.adj_iff_of_ne hxu hxv⟩, ?_⟩
  rintro ⟨hadj, hiff⟩
  refine ⟨hadj.ne, Set.ext fun x ↦ ?_⟩
  rcases eq_or_ne x u with rfl | hxu
  · simp [hadj.symm]
  · rcases eq_or_ne x v with rfl | hxv
    · simp [hadj]
    · simpa [Set.mem_insert_iff, hxu, hxv] using hiff x hxu hxv

/-- Distinct vertices `u ≠ v` are *non-adjacent twins* (or *false twins*) in `G` if their open
neighborhoods `G.neighborSet u` and `G.neighborSet v` coincide. -/
def IsNonAdjTwin (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.neighborSet u = G.neighborSet v

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsNonAdjTwin`. -/
theorem isNonAdjTwin_def (G : SimpleGraph V) (u v : V) :
    IsNonAdjTwin G u v ↔ u ≠ v ∧ G.neighborSet u = G.neighborSet v := Iff.rfl

/-- Non-adjacent twins are distinct. -/
theorem IsNonAdjTwin.ne {G : SimpleGraph V} {u v : V} (h : IsNonAdjTwin G u v) : u ≠ v := h.1

/-- `IsNonAdjTwin` is symmetric. -/
theorem IsNonAdjTwin.symm {G : SimpleGraph V} {u v : V} (h : IsNonAdjTwin G u v) :
    IsNonAdjTwin G v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Symmetry equivalence for `PaperLib.SimpleGraph.IsNonAdjTwin`. -/
theorem isNonAdjTwin_comm {G : SimpleGraph V} {u v : V} :
    IsNonAdjTwin G u v ↔ IsNonAdjTwin G v u :=
  ⟨IsNonAdjTwin.symm, IsNonAdjTwin.symm⟩

/-- Non-adjacent twins are not adjacent in `G`. -/
theorem IsNonAdjTwin.not_adj {G : SimpleGraph V} {u v : V} (h : IsNonAdjTwin G u v) :
    ¬ G.Adj u v := by
  intro hadj
  have hv : v ∈ G.neighborSet v := h.2 ▸ hadj
  exact G.loopless.irrefl v hv

/-- Non-adjacent twins have identical adjacency to every vertex outside `{u, v}`. -/
theorem IsNonAdjTwin.adj_iff_of_ne {G : SimpleGraph V} {u v x : V} (h : IsNonAdjTwin G u v) :
    G.Adj u x ↔ G.Adj v x :=
  Set.ext_iff.mp h.2 x

/-- Characterization of `IsNonAdjTwin` via `¬ G.Adj u v` and identical adjacency outside
`{u, v}`. -/
theorem isNonAdjTwin_iff {G : SimpleGraph V} {u v : V} :
    IsNonAdjTwin G u v ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ ∀ x : V, x ≠ u → x ≠ v → (G.Adj u x ↔ G.Adj v x) := by
  refine ⟨fun h ↦ ⟨h.1, h.not_adj, fun _ _ _ ↦ h.adj_iff_of_ne⟩, ?_⟩
  rintro ⟨hne, hnadj, hiff⟩
  refine ⟨hne, Set.ext fun x ↦ ?_⟩
  rcases eq_or_ne x u with rfl | hxu
  · simp only [mem_neighborSet]
    exact ⟨fun huu ↦ False.elim (G.loopless.irrefl x huu), fun hvu ↦ False.elim (hnadj hvu.symm)⟩
  · rcases eq_or_ne x v with rfl | hxv
    · simp only [mem_neighborSet]
      exact ⟨fun huv ↦ False.elim (hnadj huv), fun hvv ↦ False.elim (G.loopless.irrefl x hvv)⟩
    · exact hiff x hxu hxv

/-- Two vertices `u, v` are *twins* in `G` if they are either adjacent twins or non-adjacent
twins. -/
def IsTwin (G : SimpleGraph V) (u v : V) : Prop :=
  IsAdjTwin G u v ∨ IsNonAdjTwin G u v

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTwin`. -/
theorem isTwin_def (G : SimpleGraph V) (u v : V) :
    IsTwin G u v ↔ IsAdjTwin G u v ∨ IsNonAdjTwin G u v := Iff.rfl

/-- Twins are distinct vertices. -/
theorem IsTwin.ne {G : SimpleGraph V} {u v : V} (h : IsTwin G u v) : u ≠ v :=
  h.elim IsAdjTwin.ne IsNonAdjTwin.ne

/-- `IsTwin` is symmetric. -/
theorem IsTwin.symm {G : SimpleGraph V} {u v : V} (h : IsTwin G u v) : IsTwin G v u :=
  h.imp IsAdjTwin.symm IsNonAdjTwin.symm

/-- Symmetry equivalence for `PaperLib.SimpleGraph.IsTwin`. -/
theorem isTwin_comm {G : SimpleGraph V} {u v : V} : IsTwin G u v ↔ IsTwin G v u :=
  ⟨IsTwin.symm, IsTwin.symm⟩

/-- Twins cannot simultaneously be adjacent twins and non-adjacent twins. -/
theorem IsAdjTwin.not_isNonAdjTwin {G : SimpleGraph V} {u v : V} (h : IsAdjTwin G u v) :
    ¬ IsNonAdjTwin G u v :=
  fun hn ↦ hn.not_adj h.adj

/-- Twins have identical adjacency to every vertex outside `{u, v}`. -/
theorem IsTwin.adj_iff_of_ne {G : SimpleGraph V} {u v x : V} (h : IsTwin G u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : G.Adj u x ↔ G.Adj v x :=
  h.elim (fun ha ↦ ha.adj_iff_of_ne hxu hxv) (fun hn ↦ hn.adj_iff_of_ne)

/-- Symmetric form of `IsTwin.adj_iff_of_ne` with the external vertex on the left. -/
theorem IsTwin.adj_iff_of_ne_left {G : SimpleGraph V} {u v x : V} (h : IsTwin G u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : G.Adj x u ↔ G.Adj x v := by
  rw [adj_comm, h.adj_iff_of_ne hxu hxv, adj_comm]

/-- Distinct vertices `u ≠ v` are twins in `G` if and only if every `x ∉ {u, v}` has identical
adjacency to `u` and `v`. -/
theorem isTwin_iff_forall_ne {G : SimpleGraph V} {u v : V} :
    IsTwin G u v ↔ u ≠ v ∧ ∀ x : V, x ≠ u → x ≠ v → (G.Adj u x ↔ G.Adj v x) := by
  refine ⟨fun h ↦ ⟨h.ne, fun _ hxu hxv ↦ h.adj_iff_of_ne hxu hxv⟩, ?_⟩
  rintro ⟨hne, hiff⟩
  by_cases hadj : G.Adj u v
  · exact Or.inl (isAdjTwin_iff.mpr ⟨hadj, hiff⟩)
  · exact Or.inr (isNonAdjTwin_iff.mpr ⟨hne, hadj, hiff⟩)

/-- If `u, v` are twins in `G` and `G.Adj u v`, then they are adjacent twins. -/
theorem IsTwin.isAdjTwin_of_adj {G : SimpleGraph V} {u v : V} (h : IsTwin G u v)
    (hadj : G.Adj u v) : IsAdjTwin G u v :=
  h.resolve_right fun hn ↦ hn.not_adj hadj

/-- If `u, v` are twins in `G` and `¬ G.Adj u v`, then they are non-adjacent twins. -/
theorem IsTwin.isNonAdjTwin_of_not_adj {G : SimpleGraph V} {u v : V} (h : IsTwin G u v)
    (hnadj : ¬ G.Adj u v) : IsNonAdjTwin G u v :=
  h.resolve_left fun ha ↦ hnadj ha.adj

/-- Swapping two twins `u` and `v` defines a canonical graph automorphism `G ≃g G`. -/
def IsTwin.swapIso [DecidableEq V] {G : SimpleGraph V} {u v : V} (h : IsTwin G u v) : G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' {x y} := by
    rcases eq_or_ne x u with rfl | hxu
    · rcases eq_or_ne y v with rfl | hyv
      · simp [adj_comm]
      · rcases eq_or_ne y x with rfl | hyu
        · simp
        · simp [Equiv.swap_apply_of_ne_of_ne hyu hyv, h.symm.adj_iff_of_ne hyv hyu]
    · rcases eq_or_ne x v with rfl | hxv
      · rcases eq_or_ne y u with rfl | hyu
        · simp [adj_comm]
        · rcases eq_or_ne y x with rfl | hyv
          · simp
          · simp [Equiv.swap_apply_of_ne_of_ne hyu hyv, h.adj_iff_of_ne hyu hyv]
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
        rcases eq_or_ne y u with rfl | hyu
        · simp [h.symm.adj_iff_of_ne_left hxv hxu]
        · rcases eq_or_ne y v with rfl | hyv
          · simp [h.adj_iff_of_ne_left hxu hxv]
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]

/-- Pointwise evaluation of `PaperLib.SimpleGraph.IsTwin.swapIso` as `Equiv.swap`. -/
@[simp]
theorem IsTwin.swapIso_apply [DecidableEq V] {G : SimpleGraph V} {u v : V} (h : IsTwin G u v)
    (x : V) : h.swapIso x = Equiv.swap u v x := by rfl

/-- Distinct vertices `u ≠ v` are twins in `G` if and only if `Equiv.swap u v` preserves
`G.Adj`. -/
theorem isTwin_iff_swap_adj [DecidableEq V] {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    IsTwin G u v ↔ ∀ x y : V, G.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔ G.Adj x y := by
  refine ⟨fun h x y ↦ h.swapIso.map_rel_iff, fun hswap ↦ isTwin_iff_forall_ne.mpr ⟨hne, ?_⟩⟩
  intro x hxu hxv
  have hx := hswap u x
  simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv] using hx.symm

/-- **Twin distance invariance (`edist`)**: if `u, v` are twins in `G`, then
`G.edist u x = G.edist v x` for every `x ∉ {u, v}`. -/
theorem IsTwin.edist_eq {G : SimpleGraph V} {u v x : V} (h : IsTwin G u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : G.edist u x = G.edist v x := by
  classical
  have hmap := h.swapIso.edist_eq u x
  simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv] using hmap.symm

/-- Right-hand variant of `IsTwin.edist_eq`: `G.edist x u = G.edist x v` for `x ∉ {u, v}`. -/
theorem IsTwin.edist_eq_right {G : SimpleGraph V} {u v x : V} (h : IsTwin G u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : G.edist x u = G.edist x v := by
  rw [edist_comm, h.edist_eq hxu hxv, edist_comm]

/-- **Twin distance invariance (`dist`)**: if `u, v` are twins in `G`, then
`G.dist u x = G.dist v x` for every `x ∉ {u, v}`. -/
theorem IsTwin.dist_eq {G : SimpleGraph V} {u v x : V} (h : IsTwin G u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : G.dist u x = G.dist v x := by
  classical
  have hmap := h.swapIso.dist_eq u x
  simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv] using hmap.symm

/-- Right-hand variant of `IsTwin.dist_eq`: `G.dist x u = G.dist x v` for `x ∉ {u, v}`. -/
theorem IsTwin.dist_eq_right {G : SimpleGraph V} {u v x : V} (h : IsTwin G u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : G.dist x u = G.dist x v := by
  rw [dist_comm, h.dist_eq hxu hxv, dist_comm]

/-- Twins remain twins in any induced subgraph containing both of them. -/
theorem IsTwin.induce {G : SimpleGraph V} {U : Set V} {u v : U} (h : IsTwin G u.1 v.1) :
    IsTwin (G.induce U) u v := by
  refine isTwin_iff_forall_ne.mpr ⟨fun huv ↦ h.ne (congrArg Subtype.val huv), ?_⟩
  intro x hxu hxv
  exact h.adj_iff_of_ne (fun h1 ↦ hxu (Subtype.ext h1)) (fun h2 ↦ hxv (Subtype.ext h2))

/-- Graph isomorphisms preserve `IsAdjTwin`. -/
theorem Iso.isAdjTwin_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {u v : V} :
    IsAdjTwin H (f u) (f v) ↔ IsAdjTwin G u v := by
  rw [PaperLib.SimpleGraph.isAdjTwin_iff, PaperLib.SimpleGraph.isAdjTwin_iff, f.map_rel_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hxu hxv ↦ ?_, fun h y hyu hyv ↦ ?_⟩
  · simpa [f.map_rel_iff] using h (f x) (f.injective.ne hxu) (f.injective.ne hxv)
  · obtain ⟨x, rfl⟩ := f.surjective y
    simpa [f.map_rel_iff] using h x (fun e ↦ hyu (congrArg f e)) (fun e ↦ hyv (congrArg f e))

/-- Graph isomorphisms preserve `IsNonAdjTwin`. -/
theorem Iso.isNonAdjTwin_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {u v : V} :
    IsNonAdjTwin H (f u) (f v) ↔ IsNonAdjTwin G u v := by
  rw [PaperLib.SimpleGraph.isNonAdjTwin_iff, PaperLib.SimpleGraph.isNonAdjTwin_iff,
    f.injective.ne_iff, f.map_rel_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x hxu hxv ↦ ?_, fun h y hyu hyv ↦ ?_⟩
  · simpa [f.map_rel_iff] using h (f x) (f.injective.ne hxu) (f.injective.ne hxv)
  · obtain ⟨x, rfl⟩ := f.surjective y
    simpa [f.map_rel_iff] using h x (fun e ↦ hyu (congrArg f e)) (fun e ↦ hyv (congrArg f e))

/-- Graph isomorphisms preserve `IsTwin`. -/
theorem Iso.isTwin_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {u v : V} :
    IsTwin H (f u) (f v) ↔ IsTwin G u v := by
  rw [isTwin_def, isTwin_def, Iso.isAdjTwin_iff f, Iso.isNonAdjTwin_iff f]

/-- If `u, v` are adjacent twins, then `v` cannot be a non-adjacent twin of any vertex `w`. -/
theorem IsAdjTwin.not_isNonAdjTwin_right {G : SimpleGraph V} {u v w : V}
    (huv : IsAdjTwin G u v) : ¬ IsNonAdjTwin G v w := by
  intro hvw
  rcases eq_or_ne u w with rfl | huw
  · exact huv.not_isNonAdjTwin hvw.symm
  · have h1 : G.Adj u w := ((hvw.adj_iff_of_ne (x := u)).mp huv.adj.symm).symm
    have h2 : ¬ G.Adj u w := fun ha ↦
      hvw.not_adj ((huv.adj_iff_of_ne huw.symm hvw.ne.symm).mp ha)
    exact h2 h1

/-- In any set `S` of three vertices, it is impossible for two vertices of `S` to be adjacent twins
while two vertices of `S` are non-adjacent twins. -/
theorem not_exists_adjTwin_and_nonAdjTwin_of_ncard_eq_three {G : SimpleGraph V} {S : Set V}
    (hS : S.ncard = 3) :
    ¬ ((∃ u ∈ S, ∃ v ∈ S, IsAdjTwin G u v) ∧ (∃ x ∈ S, ∃ y ∈ S, IsNonAdjTwin G x y)) := by
  rintro ⟨⟨u, hu, v, hv, huv⟩, ⟨x, hx, y, hy, hxy⟩⟩
  obtain ⟨a, b, c, _, _, _, rfl⟩ := Set.ncard_eq_three.mp hS
  have hshare : u = x ∨ u = y ∨ v = x ∨ v = y := by
    rcases hu with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl huv.ne
    | exact absurd rfl hxy.ne
    | simp
  rcases hshare with rfl | rfl | rfl | rfl
  · exact huv.symm.not_isNonAdjTwin_right hxy
  · exact huv.symm.not_isNonAdjTwin_right hxy.symm
  · exact huv.not_isNonAdjTwin_right hxy
  · exact huv.not_isNonAdjTwin_right hxy.symm

/-- **Transitivity of `IsTwin` on distinct triples**: if `u ≠ w`, `IsTwin G u v`, and
`IsTwin G v w`, then `IsTwin G u w`. -/
theorem IsTwin.trans_of_ne {G : SimpleGraph V} {u v w : V} (huw : u ≠ w)
    (huv : IsTwin G u v) (hvw : IsTwin G v w) : IsTwin G u w := by
  rcases huv with huv_adj | huv_nadj
  · have hvw_adj : IsAdjTwin G v w :=
      hvw.resolve_right huv_adj.not_isNonAdjTwin_right
    exact Or.inl ⟨huw, huv_adj.2.trans hvw_adj.2⟩
  · have hvw_nadj : IsNonAdjTwin G v w :=
      hvw.resolve_left fun ha ↦ ha.symm.not_isNonAdjTwin_right huv_nadj.symm
    exact Or.inr ⟨huw, huv_nadj.2.trans hvw_nadj.2⟩

/-- A subset `T : Set V` is a *twin-set* of `G` if every pair of distinct vertices in `T` are
twins in `G`. -/
def IsTwinSet (G : SimpleGraph V) (T : Set V) : Prop :=
  T.Pairwise (IsTwin G)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTwinSet`. -/
theorem isTwinSet_def (G : SimpleGraph V) (T : Set V) :
    IsTwinSet G T ↔ T.Pairwise (IsTwin G) := Iff.rfl

/-- Subset monotonicity for `PaperLib.SimpleGraph.IsTwinSet`. -/
theorem IsTwinSet.mono {G : SimpleGraph V} {S T : Set V} (hT : IsTwinSet G T) (hST : S ⊆ T) :
    IsTwinSet G S :=
  Set.Pairwise.mono hST hT

/-- Every twin-set consists either entirely of pairwise adjacent twins or entirely of pairwise
non-adjacent twins. -/
theorem IsTwinSet.pairwise_isAdjTwin_or_isNonAdjTwin {G : SimpleGraph V} {T : Set V}
    (hT : IsTwinSet G T) :
    T.Pairwise (IsAdjTwin G) ∨ T.Pairwise (IsNonAdjTwin G) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnot_adj, hnot_nadj⟩ := hnot
  have hex_nadj : ∃ x ∈ T, ∃ y ∈ T, IsNonAdjTwin G x y := by
    by_contra hall; push Not at hall
    exact hnot_adj fun u hu v hv huv ↦ (hT hu hv huv).resolve_right (hall u hu v hv)
  have hex_adj : ∃ u ∈ T, ∃ v ∈ T, IsAdjTwin G u v := by
    by_contra hall; push Not at hall
    exact hnot_nadj fun u hu v hv huv ↦ (hT hu hv huv).resolve_left (hall u hu v hv)
  obtain ⟨u, hu, _, -, huv⟩ := hex_adj
  obtain ⟨x, hx, _, -, hxy⟩ := hex_nadj
  rcases eq_or_ne u x with rfl | hux
  · exact huv.symm.not_isNonAdjTwin_right hxy
  · rcases hT hu hx hux with hux_adj | hux_nadj
    · exact hux_adj.not_isNonAdjTwin_right hxy
    · exact huv.symm.not_isNonAdjTwin_right hux_nadj

/-- Every twin-set of `G` is either a clique or an independent set in `G`. -/
theorem IsTwinSet.isClique_or_isIndepSet {G : SimpleGraph V} {T : Set V} (hT : IsTwinSet G T) :
    G.IsClique T ∨ G.IsIndepSet T := by
  rcases hT.pairwise_isAdjTwin_or_isNonAdjTwin with ha | hn
  · exact Or.inl fun u hu v hv huv ↦ (ha hu hv huv).adj
  · exact Or.inr fun u hu v hv huv ↦ (hn hu hv huv).not_adj

/-- The canonical *twin equivalence relation* on `V`, identifying `u` and `v` when `u = v` or
`IsTwin G u v`. -/
def twinSetoid (G : SimpleGraph V) : Setoid V where
  r u v := u = v ∨ IsTwin G u v
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := fun h ↦ h.imp Eq.symm IsTwin.symm
    trans := by
      rintro u v w (rfl | huv) (rfl | hvw)
      · exact Or.inl rfl
      · exact Or.inr hvw
      · exact Or.inr huv
      · rcases eq_or_ne u w with rfl | huw
        · exact Or.inl rfl
        · exact Or.inr (huv.trans_of_ne huw hvw)
  }

/-- Characterization of `PaperLib.SimpleGraph.twinSetoid` equivalence. -/
theorem twinSetoid_rel_iff {G : SimpleGraph V} {u v : V} :
    (twinSetoid G).r u v ↔ u = v ∨ IsTwin G u v := Iff.rfl

/-- Benchmark witness: in `pathGraph 3`, endpoints `0` and `2` are non-adjacent twins. -/
theorem isNonAdjTwin_pathGraph_three :
    IsNonAdjTwin (pathGraph 3) (0 : Fin 3) (2 : Fin 3) := by
  refine ⟨by decide, Set.ext fun x ↦ ?_⟩
  fin_cases x <;> simp [pathGraph_adj]

/-- Negative benchmark witness: in `pathGraph 3`, vertices `0` and `1` are not twins. -/
theorem not_isTwin_pathGraph_three_zero_one :
    ¬ IsTwin (pathGraph 3) (0 : Fin 3) (1 : Fin 3) := by
  intro h
  have hadj := h.adj_iff_of_ne (x := (2 : Fin 3)) (by decide) (by decide)
  simp [pathGraph_adj] at hadj

/-- Benchmark witness: in `⊤ : SimpleGraph (Fin 3)`, `0` and `1` are adjacent twins. -/
theorem isAdjTwin_top_fin_three :
    IsAdjTwin (⊤ : SimpleGraph (Fin 3)) 0 1 := by
  refine isAdjTwin_iff.mpr ⟨by decide, fun x hx0 hx1 ↦ ?_⟩
  simp [hx0.symm, hx1.symm]

end Twins

end PaperLib.SimpleGraph
