module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Copy

/-!
# Functional Digraphs of Self-Maps, Orbit Components, and Cycle Decompositions

This module develops the structural and dynamical theory of functional directed graphs (`ofMap f`
and `IsFunctional`) on arbitrary and finite vertex types, bridging `Digraph` combinatorics
(`outDegree`, `inDegree`, `arcCount`, `WCC`, `SCC`, `induce`, `sum`, `disjointCopies`,
`directedCycle`) with discrete dynamics (`Function.IsFixedPt`, `Function.periodicPts`,
`Function.minimalPeriod`, `Function.Semiconj`):

1. **Functional digraphs, neighborhoods, degrees, and self-loops**:
   the functional digraph `Digraph.ofMap f` of a self-map `f : V → V`, injectivity, diagonal
   specialization `ofMap id = diagDigraph V`, the predicate `Digraph.IsFunctional`, isomorphism
   invariance, realization `D.IsFunctional ↔ ∃ f, D = ofMap f`, converse characterization
   `(ofMap f).reverse.IsFunctional ↔ Function.Bijective f`, finite outdegree-one characterization
   `D.IsFunctional ↔ ∀ v, D.outDegree v = 1`, explicit out- and in-neighborhoods, outdegree, arc
   count, indegree fiber cardinality, and fixed-point and looplessness characterizations.
2. **Iterates, reachability, periodic cores, and weakly connected components**:
   directed walk characterizations `reflTransGen_ofMap_iff` and `transGen_ofMap_iff`, periodic-point
   loop criterion `mem_periodicPts_iff_transGen_ofMap_self`, the forward-orbit collision theorem
   `toWCC_ofMap_eq_iff` on arbitrary vertex types, forward-orbit attraction, mutual reachability,
   and equal minimal periods of periodic points within a weakly connected component, existence of
   periodic cores in every finite weakly connected component (`exists_mem_periodicPts_in_wcc`), and
   single-component collapse when all orbits reach an attracting fixed point.
3. **Semiconjugacy morphisms, invariant partitions, and directed cycles**:
   homomorphism functoriality `ofMapHom` and its exact converse `semiconj_of_ofMap_hom`, conjugacy
   isomorphisms `ofMapCongrIso` and converse `semiconj_of_ofMap_iso` with invariance of fixed
   points, periodic points, and minimal periods, induced subdigraphs `induce_ofMap_eq` on invariant
   subsets, disjoint-sum decomposition `ofMapComplSumIso` along completely invariant subsets, and
   canonical realization `directedCycleIsoOfMapAddOne` of `directedCycle n` as `x ↦ x + 1` on
   `ZMod n`.
4. **Cycle decomposition of uniform-period bijections and finite witnesses**:
   divisibility `dvd_card_of_minimalPeriod_eq`, component count
   `natCard_wcc_ofMap_of_minimalPeriod_eq`, canonical component-indexed cycle isomorphism
   `ofMapWCCCycleIso`, and explicit `Fin`-indexed isomorphism `ofMapUniformPeriodIso` decomposing
   any finite bijective functional digraph of uniform minimal period `k > 0` into
   `Fintype.card V / k` disjoint copies of `directedCycle k`, paired with three- and six-vertex
   non-vacuity and sharpness witnesses.

## Main declarations

- `Digraph.ofMap`, `Digraph.IsFunctional`, `Digraph.isFunctional_iff_exists_eq_ofMap`,
  `Digraph.isFunctional_iff_forall_outDegree_eq_one`, `Digraph.isFunctional_reverse_ofMap_iff`,
  `Digraph.outNeighborSet_ofMap`, `Digraph.inNeighborSet_ofMap`, `Digraph.outDegree_ofMap`,
  `Digraph.arcCount_ofMap`, `Digraph.inDegree_ofMap_eq_card_filter`,
  `Digraph.bijective_iff_forall_inDegree_ofMap_eq_one`, `Digraph.ofMap_adj_self_iff`,
  `Digraph.isLoopless_ofMap_iff`
- `Digraph.reflTransGen_ofMap_iff`, `Digraph.transGen_ofMap_iff`,
  `Digraph.mem_periodicPts_iff_transGen_ofMap_self`, `Digraph.toWCC_ofMap_eq_iff`,
  `Digraph.toWCC_ofMap_eq_iff_exists_iterate`, `Digraph.toSCC_ofMap_eq_iff_toWCC_eq`,
  `Digraph.minimalPeriod_eq_of_toWCC_ofMap_eq`, `Digraph.exists_mem_periodicPts_in_wcc`,
  `Digraph.subsingleton_wcc_ofMap_of_forall_iterate`,
  `Digraph.periodicPts_eq_singleton_of_isFixedPt_of_forall_iterate`,
  `Digraph.fixedPoints_eq_singleton_of_isFixedPt_of_forall_iterate`
- `Digraph.ofMapHom`, `Digraph.semiconj_of_ofMap_hom`, `Digraph.ofMapCongrIso`,
  `Digraph.semiconj_of_ofMap_iso`, `Digraph.isFixedPt_iff_of_ofMap_iso`,
  `Digraph.mem_periodicPts_iff_of_ofMap_iso`, `Digraph.minimalPeriod_eq_of_ofMap_iso`,
  `Digraph.induce_ofMap_eq`, `Digraph.ofMapComplSumIso`, `Digraph.directedCycleIsoOfMapAddOne`
- `Digraph.disjointCopiesCongrLeft`, `Digraph.ofMapWCCCycleIso`,
  `Digraph.dvd_card_of_minimalPeriod_eq`, `Digraph.natCard_wcc_ofMap_of_minimalPeriod_eq`,
  `Digraph.ofMapUniformPeriodIso`
- `Digraph.ofMap_zmodThree_add_one_witness`, `Digraph.ofMap_sumZModThree_two_cycles_witness`,
  `Digraph.ofMap_const_finThree_sharpness`
-/

@[expose] public section

namespace Digraph

open Finset Function Relation

/-! ### Section 1: Functional Digraphs, Neighborhoods, Degrees, and Self-Loops -/

section Basic
variable {U V : Type*}

/-- The functional digraph associated to a self-map `f : V → V`, having a directed arc `(x, y)`
if and only if `f x = y`. -/
def ofMap (f : V → V) : Digraph V where
  Adj x y := f x = y

/-- Definitional unfolding of `Digraph.ofMap`. -/
lemma ofMap_def (f : V → V) : ofMap f = ⟨fun x y ↦ f x = y⟩ := rfl

/-- Adjacency characterization for `Digraph.ofMap`. -/
@[simp, grind =] theorem ofMap_adj (f : V → V) (x y : V) :
    (ofMap f).Adj x y ↔ f x = y := .rfl

/-- Decidable adjacency instance for `ofMap f` on a vertex type with decidable equality. -/
instance instDecidableRelOfMapAdj [DecidableEq V] (f : V → V) : DecidableRel (ofMap f).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (f x = y))

/-- Associating a functional digraph to a self-map is injective. -/
theorem ofMap_injective : Injective (ofMap (V := V)) := by
  intro f g h
  funext x
  exact (congrArg (fun D : Digraph V ↦ D.Adj x (g x)) h).mpr rfl

/-- Two self-maps define the same functional digraph if and only if they are equal. -/
@[simp] theorem ofMap_inj {f g : V → V} : ofMap f = ofMap g ↔ f = g :=
  ofMap_injective.eq_iff

/-- The functional digraph of the identity map on `V` is the diagonal digraph `diagDigraph V`. -/
@[simp] theorem ofMap_id : ofMap (id : V → V) = diagDigraph V := rfl

/-- A digraph `D` is functional if every vertex has a unique outgoing neighbor. -/
def IsFunctional (D : Digraph V) : Prop := ∀ v, ∃! w, D.Adj v w

/-- Definitional unfolding of `Digraph.IsFunctional`. -/
lemma isFunctional_def (D : Digraph V) : D.IsFunctional = ∀ v, ∃! w, D.Adj v w := rfl

/-- A digraph `D` is functional if and only if every vertex has a unique out-neighbor. -/
@[grind =] theorem isFunctional_iff {D : Digraph V} :
    D.IsFunctional ↔ ∀ v, ∃! w, D.Adj v w := .rfl

/-- In a functional digraph, two outgoing arcs from the same vertex have equal heads. -/
theorem IsFunctional.eq_of_adj {D : Digraph V} (h : D.IsFunctional) {v w₁ w₂ : V}
    (h₁ : D.Adj v w₁) (h₂ : D.Adj v w₂) : w₁ = w₂ :=
  (h v).unique h₁ h₂

/-- Every digraph of the form `ofMap f` is functional. -/
@[simp] theorem isFunctional_ofMap (f : V → V) : (ofMap f).IsFunctional :=
  fun v ↦ ⟨f v, rfl, fun _ hw ↦ hw.symm⟩

/-- Digraph isomorphisms preserve and reflect functionality. -/
theorem Iso.isFunctional_iff {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    D.IsFunctional ↔ E.IsFunctional := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    obtain ⟨w, hw, huniq⟩ := h x
    refine ⟨φ w, φ.map_rel_iff.mpr hw, fun z hz ↦ ?_⟩
    obtain ⟨u, rfl⟩ := φ.surjective z
    exact congrArg φ (huniq u (φ.map_rel_iff.mp hz))
  · obtain ⟨z, hz, huniq⟩ := h (φ x)
    obtain ⟨w, rfl⟩ := φ.surjective z
    exact ⟨w, φ.map_rel_iff.mp hz, fun u hu ↦ φ.injective (huniq (φ u) (φ.map_rel_iff.mpr hu))⟩

/-- A digraph `D` is functional if and only if `D = ofMap f` for some self-map `f : V → V`. -/
theorem isFunctional_iff_exists_eq_ofMap {D : Digraph V} :
    D.IsFunctional ↔ ∃ f : V → V, D = ofMap f := by
  refine ⟨fun h ↦ ⟨fun v ↦ (h v).choose, ?_⟩, ?_⟩
  · ext v w
    exact ⟨fun hvw ↦ ((h v).choose_spec.2 w hvw).symm, fun hfw ↦ hfw ▸ (h v).choose_spec.1⟩
  · rintro ⟨f, rfl⟩
    exact isFunctional_ofMap f

/-- The converse `(ofMap f).reverse` is functional if and only if `f` is bijective. -/
@[simp] theorem isFunctional_reverse_ofMap_iff (f : V → V) :
    (ofMap f).reverse.IsFunctional ↔ Bijective f := by
  rw [isFunctional_iff, bijective_iff_existsUnique]
  rfl

/-- For any self-equivalence `e : V ≃ V`, reversing `ofMap e` yields `ofMap e.symm`. -/
@[simp] theorem reverse_ofMap_equiv (e : V ≃ V) : (ofMap e).reverse = ofMap e.symm := by
  ext x y
  simp only [reverse_adj, ofMap_adj]
  exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [← h, e.apply_symm_apply]⟩

/-- On a finite vertex type, a digraph is functional if and only if every vertex has outdegree `1`.
-/
theorem isFunctional_iff_forall_outDegree_eq_one [Fintype V] {D : Digraph V} :
    D.IsFunctional ↔ ∀ v, D.outDegree v = 1 := by
  rw [isFunctional_iff]
  refine forall_congr' fun v ↦ ?_
  rw [outDegree_eq_ncard, Set.ncard_eq_one]
  constructor
  · rintro ⟨w, hw, huniq⟩
    exact ⟨w, Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx.symm ▸ hw⟩⟩
  · rintro ⟨w, hw⟩
    have hmem : ∀ x, D.Adj v x ↔ x = w := fun x ↦ by
      simpa [mem_outNeighborSet_iff] using Set.ext_iff.mp hw x
    exact ⟨w, (hmem w).mpr rfl, fun x hx ↦ (hmem x).mp hx⟩

/-- The out-neighborhood of `x` in `ofMap f` is the singleton `{f x}`. -/
@[simp] theorem outNeighborSet_ofMap (f : V → V) (x : V) :
    (ofMap f).outNeighborSet x = {f x} := by
  ext y
  simp [eq_comm]

/-- The in-neighborhood of `y` in `ofMap f` is the fiber `f ⁻¹' {y}`. -/
@[simp] theorem inNeighborSet_ofMap (f : V → V) (y : V) :
    (ofMap f).inNeighborSet y = f ⁻¹' {y} := by
  ext x
  simp

/-- Every vertex in a finite functional digraph `ofMap f` has outdegree `1`. -/
@[simp] theorem outDegree_ofMap [Fintype V] (f : V → V) (x : V) :
    (ofMap f).outDegree x = 1 := by
  rw [outDegree_eq_ncard, outNeighborSet_ofMap, Set.ncard_singleton]

/-- A finite functional digraph `ofMap f` has `Fintype.card V` directed arcs. -/
@[simp] theorem arcCount_ofMap [Fintype V] (f : V → V) :
    (ofMap f).arcCount = Fintype.card V := by
  rw [← sum_outDegree_eq_arcCount]
  simp

/-- On a finite vertex type with decidable equality, the indegree of `y` in `ofMap f` equals the
cardinality of the preimage filter `{x : V | f x = y}`. -/
theorem inDegree_ofMap_eq_card_filter [Fintype V] [DecidableEq V] (f : V → V) (y : V) :
    (ofMap f).inDegree y = #{x : V | f x = y} :=
  inDegree_eq_card_filter (ofMap f) y

/-- A self-map `f` on a finite type `V` is bijective if and only if every vertex of `ofMap f` has
indegree `1`. -/
theorem bijective_iff_forall_inDegree_ofMap_eq_one [Fintype V] {f : V → V} :
    Bijective f ↔ ∀ y, (ofMap f).inDegree y = 1 := by
  rw [← isFunctional_reverse_ofMap_iff, isFunctional_iff_forall_outDegree_eq_one]
  simp [outDegree_reverse]

/-- Vertex `x` has a self-loop in `ofMap f` if and only if `x` is a fixed point of `f`. -/
theorem ofMap_adj_self_iff (f : V → V) (x : V) :
    (ofMap f).Adj x x ↔ IsFixedPt f x := .rfl

/-- The functional digraph `ofMap f` is loopless if and only if `f` has no fixed points. -/
theorem isLoopless_ofMap_iff (f : V → V) :
    (ofMap f).IsLoopless ↔ ∀ x, f x ≠ x := by
  simp [isLoopless_iff]

end Basic

/-! ### Section 2: Iterates, Reachability, Periodic Orbits, and Weakly Connected Components -/

section ReachabilityAndComponents
variable {V : Type*}

/-- Reflexive-transitive reachability in `ofMap f` characterizes forward orbit membership. -/
theorem reflTransGen_ofMap_iff {f : V → V} {x y : V} :
    ReflTransGen (ofMap f).Adj x y ↔ ∃ k : ℕ, (f^[k]) x = y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hzw ih =>
      obtain ⟨k, rfl⟩ := ih
      rw [ofMap_adj] at hzw
      exact ⟨k + 1, by rw [iterate_succ_apply', hzw]⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail (by rw [ofMap_adj, iterate_succ_apply'])

/-- Positive-length reachability in `ofMap f` characterizes positive-step forward iterates. -/
theorem transGen_ofMap_iff {f : V → V} {x y : V} :
    TransGen (ofMap f).Adj x y ↔ ∃ k > 0, (f^[k]) x = y := by
  constructor
  · intro h
    induction h with
    | single hxy =>
      rw [ofMap_adj] at hxy
      exact ⟨1, Nat.one_pos, by simpa using hxy⟩
    | tail _ hzw ih =>
      obtain ⟨k, _, rfl⟩ := ih
      rw [ofMap_adj] at hzw
      exact ⟨k + 1, Nat.succ_pos k, by rw [iterate_succ_apply', hzw]⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    clear hk
    induction m with
    | zero => exact .single (by simp)
    | succ m ih => exact ih.tail (by rw [ofMap_adj, iterate_succ_apply' f (m + 1) x])

/-- A vertex `x` is a periodic point of `f` if and only if `x` reaches itself by a nonempty
directed walk in `ofMap f`. -/
theorem mem_periodicPts_iff_transGen_ofMap_self {f : V → V} {x : V} :
    x ∈ periodicPts f ↔ TransGen (ofMap f).Adj x x := by
  rw [mem_periodicPts, transGen_ofMap_iff]
  rfl

/-- Every forward iterate `(f^[k]) x` lies in the same weakly connected component of `ofMap f` as
`x`. -/
@[simp] theorem toWCC_ofMap_iterate (f : V → V) (x : V) (k : ℕ) :
    (ofMap f).toWCC ((f^[k]) x) = (ofMap f).toWCC x :=
  (toWCC_eq_of_reflTransGen (reflTransGen_ofMap_iff.mpr ⟨k, rfl⟩)).symm

/-- **Weakly connected component characterization via forward-orbit collision**: two vertices `x`
and `y` lie in the same weakly connected component of `ofMap f` if and only if their forward orbits
under `f` eventually collide. -/
theorem toWCC_ofMap_eq_iff {f : V → V} {x y : V} :
    (ofMap f).toWCC x = (ofMap f).toWCC y ↔ ∃ m n : ℕ, (f^[m]) x = (f^[n]) y := by
  constructor
  · rw [toWCC_eq_iff_reachable]
    rintro ⟨p⟩
    induction p with
    | nil => exact ⟨0, 0, rfl⟩
    | @cons u v w hadj _ ih =>
      obtain ⟨m, n, hmn⟩ := ih
      rcases hadj.2 with huv | hvu
      · rw [ofMap_adj] at huv
        exact ⟨m + 1, n, by rw [iterate_succ_apply, huv, hmn]⟩
      · rw [ofMap_adj] at hvu
        refine ⟨m, n + 1, ?_⟩
        rw [← hvu, ← iterate_succ_apply, iterate_succ_apply', hmn, ← iterate_succ_apply' f n w]
  · rintro ⟨m, n, hmn⟩
    rw [← toWCC_ofMap_iterate f x m, ← toWCC_ofMap_iterate f y n, hmn]

/-- If `y` is a periodic point of `f`, then `x` and `y` lie in the same weakly connected component
of `ofMap f` if and only if `y` belongs to the forward orbit of `x`. -/
theorem toWCC_ofMap_eq_iff_exists_iterate {f : V → V} {x y : V} (hy : y ∈ periodicPts f) :
    (ofMap f).toWCC x = (ofMap f).toWCC y ↔ ∃ k : ℕ, (f^[k]) x = y := by
  rw [toWCC_ofMap_eq_iff]
  refine ⟨fun ⟨m, n, hmn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, 0, hk⟩⟩
  obtain ⟨p, hp, hpy⟩ := hy
  have hle : n ≤ (n + 1) * p := (Nat.le_succ n).trans (Nat.le_mul_of_pos_right (n + 1) hp)
  refine ⟨(n + 1) * p - n + m, ?_⟩
  rw [iterate_add_apply, hmn, ← iterate_add_apply, Nat.sub_add_cancel hle]
  exact (hpy.const_mul (n + 1)).eq

/-- Any two periodic points of `f` lie in the same strongly connected component of `ofMap f` if and
only if they lie in the same weakly connected component. -/
theorem toSCC_ofMap_eq_iff_toWCC_eq {f : V → V} {x y : V}
    (hx : x ∈ periodicPts f) (hy : y ∈ periodicPts f) :
    (ofMap f).toSCC x = (ofMap f).toSCC y ↔ (ofMap f).toWCC x = (ofMap f).toWCC y := by
  refine ⟨toWCC_eq_of_toSCC_eq, fun h ↦ toSCC_eq_iff.mpr ?_⟩
  exact ⟨reflTransGen_ofMap_iff.mpr ((toWCC_ofMap_eq_iff_exists_iterate hy).mp h),
    reflTransGen_ofMap_iff.mpr ((toWCC_ofMap_eq_iff_exists_iterate hx).mp h.symm)⟩

/-- Any two periodic points of `f` in the same weakly connected component of `ofMap f` have equal
minimal periods. -/
theorem minimalPeriod_eq_of_toWCC_ofMap_eq {f : V → V} {x y : V}
    (hx : x ∈ periodicPts f) (hy : y ∈ periodicPts f)
    (h : (ofMap f).toWCC x = (ofMap f).toWCC y) :
    minimalPeriod f x = minimalPeriod f y := by
  obtain ⟨k, rfl⟩ := (toWCC_ofMap_eq_iff_exists_iterate hy).mp h
  exact (minimalPeriod_apply_iterate hx k).symm

/-- On a finite vertex type, every forward orbit eventually enters `Function.periodicPts f`. -/
theorem exists_iterate_mem_periodicPts [Finite V] (f : V → V) (v : V) :
    ∃ k : ℕ, (f^[k]) v ∈ periodicPts f := by
  obtain ⟨m, n, hne, hmn⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (f^[k]) v)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨m, n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn]
  · refine ⟨n, m - n, Nat.sub_pos_of_lt hgt, ?_⟩
    rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hgt.le, hmn.symm]

/-- On a finite vertex type, every weakly connected component of `ofMap f` contains at least one
periodic point of `f`. -/
theorem exists_mem_periodicPts_in_wcc [Finite V] (f : V → V) (W : (ofMap f).WCC) :
    ∃ x ∈ W.carrier, x ∈ periodicPts f := by
  obtain ⟨v, hv⟩ := W.carrier_nonempty
  obtain ⟨k, hk⟩ := exists_iterate_mem_periodicPts f v
  exact ⟨(f^[k]) v, (toWCC_ofMap_iterate f v k).trans hv, hk⟩

/-- If every vertex eventually reaches a common vertex `r` under `f`, then `(ofMap f).WCC` is a
subsingleton. -/
theorem subsingleton_wcc_ofMap_of_forall_iterate {f : V → V} {r : V}
    (hreach : ∀ x, ∃ k : ℕ, (f^[k]) x = r) : Subsingleton (ofMap f).WCC := by
  refine ⟨fun W₁ W₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (ofMap f).toWCC_surjective W₁
  obtain ⟨y, rfl⟩ := (ofMap f).toWCC_surjective W₂
  obtain ⟨m, hm⟩ := hreach x
  obtain ⟨n, hn⟩ := hreach y
  exact toWCC_ofMap_eq_iff.mpr ⟨m, n, hm.trans hn.symm⟩

/-- If `r` is a fixed point of `f` and every vertex eventually reaches `r` under `f`, then `r` is
the unique periodic point of `f`. -/
theorem periodicPts_eq_singleton_of_isFixedPt_of_forall_iterate {f : V → V} {r : V}
    (hr : IsFixedPt f r) (hreach : ∀ x, ∃ k : ℕ, (f^[k]) x = r) :
    periodicPts f = {r} := by
  ext x
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hxr ↦ hxr ▸ ⟨1, Nat.one_pos, hr.isPeriodicPt 1⟩⟩
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨k, hk⟩ := hreach x
  have hle : k ≤ (k + 1) * p := (Nat.le_succ k).trans (Nat.le_mul_of_pos_right (k + 1) hp)
  calc
    x = (f^[(k + 1) * p]) x := (hpx.const_mul (k + 1)).eq.symm
    _ = (f^[(k + 1) * p - k + k]) x := by rw [Nat.sub_add_cancel hle]
    _ = (f^[(k + 1) * p - k]) r := by rw [iterate_add_apply, hk]
    _ = r := hr.iterate _

/-- If `r` is a fixed point of `f` and every vertex eventually reaches `r` under `f`, then `r` is
the unique fixed point of `f`. -/
theorem fixedPoints_eq_singleton_of_isFixedPt_of_forall_iterate {f : V → V} {r : V}
    (hr : IsFixedPt f r) (hreach : ∀ x, ∃ k : ℕ, (f^[k]) x = r) :
    fixedPoints f = {r} := by
  ext x
  simp only [mem_fixedPoints, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hxr ↦ hxr ▸ hr⟩
  obtain ⟨k, hk⟩ := hreach x
  exact (hx.iterate k).symm.trans hk

end ReachabilityAndComponents

/-! ### Section 3: Semiconjugacy, Conjugacy Isomorphisms, Invariant Subsets, and Cycles -/

section ConjugacyAndInvariance
variable {U V : Type*}

/-- A semiconjugacy `Function.Semiconj φ f g` induces a digraph homomorphism from `ofMap f` to
`ofMap g`. -/
def ofMapHom {f : U → U} {g : V → V} (φ : U → V) (h : Semiconj φ f g) :
    (ofMap f).Hom (ofMap g) where
  toFun := φ
  map_rel' {x y} hxy := by
    rw [ofMap_adj] at hxy ⊢
    exact (h.eq x).symm.trans (congrArg φ hxy)

/-- Definitional unfolding of `Digraph.ofMapHom`. -/
lemma ofMapHom_def {f : U → U} {g : V → V} (φ : U → V) (h : Semiconj φ f g) :
    (ofMapHom φ h).toFun = φ := rfl

@[simp, grind =] theorem ofMapHom_apply {f : U → U} {g : V → V} (φ : U → V) (h : Semiconj φ f g)
    (x : U) : ofMapHom φ h x = φ x := rfl

/-- Every digraph homomorphism `φ : (ofMap f).Hom (ofMap g)` is a semiconjugacy from `f` to `g`. -/
theorem semiconj_of_ofMap_hom {f : U → U} {g : V → V} (φ : (ofMap f).Hom (ofMap g)) :
    Semiconj φ f g :=
  fun x ↦ ((ofMap_adj g (φ x) (φ (f x))).mp (φ.map_rel ((ofMap_adj f x (f x)).mpr rfl))).symm

/-- A bijection `e : U ≃ V` conjugating `f` to `g` (`Function.Semiconj e f g`) induces a digraph
isomorphism `(ofMap f).Iso (ofMap g)`. -/
def ofMapCongrIso {f : U → U} {g : V → V} (e : U ≃ V) (h : Semiconj e f g) :
    (ofMap f).Iso (ofMap g) where
  toEquiv := e
  map_rel_iff' {x y} := by
    simp only [ofMap_adj]
    rw [← h.eq x]
    exact e.injective.eq_iff

/-- Definitional unfolding of `Digraph.ofMapCongrIso`. -/
lemma ofMapCongrIso_def {f : U → U} {g : V → V} (e : U ≃ V) (h : Semiconj e f g) :
    (ofMapCongrIso e h).toEquiv = e := rfl

@[simp, grind =] theorem ofMapCongrIso_apply {f : U → U} {g : V → V} (e : U ≃ V)
    (h : Semiconj e f g) (x : U) : ofMapCongrIso e h x = e x := rfl

@[simp, grind =] theorem ofMapCongrIso_symm_apply {f : U → U} {g : V → V} (e : U ≃ V)
    (h : Semiconj e f g) (y : V) : (ofMapCongrIso e h).symm y = e.symm y := rfl

/-- Every digraph isomorphism `φ : (ofMap f).Iso (ofMap g)` conjugates `f` to `g`. -/
theorem semiconj_of_ofMap_iso {f : U → U} {g : V → V} (φ : (ofMap f).Iso (ofMap g)) :
    Semiconj φ f g :=
  semiconj_of_ofMap_hom φ.toRelEmbedding.toRelHom

/-- Any isomorphism between functional digraphs preserves and reflects fixed points. -/
theorem isFixedPt_iff_of_ofMap_iso {f : U → U} {g : V → V} (φ : (ofMap f).Iso (ofMap g))
    (x : U) : IsFixedPt g (φ x) ↔ IsFixedPt f x := by
  rw [← ofMap_adj_self_iff, ← ofMap_adj_self_iff]
  exact φ.map_rel_iff

/-- Any isomorphism between functional digraphs preserves and reflects periodic points. -/
theorem mem_periodicPts_iff_of_ofMap_iso {f : U → U} {g : V → V} (φ : (ofMap f).Iso (ofMap g))
    (x : U) : φ x ∈ periodicPts g ↔ x ∈ periodicPts f :=
  ⟨fun h ↦ by simpa using (semiconj_of_ofMap_iso φ.symm).mapsTo_periodicPts h,
    fun h ↦ (semiconj_of_ofMap_iso φ).mapsTo_periodicPts h⟩

/-- Any isomorphism between functional digraphs preserves minimal periods of all vertices. -/
theorem minimalPeriod_eq_of_ofMap_iso {f : U → U} {g : V → V} (φ : (ofMap f).Iso (ofMap g))
    (x : U) : minimalPeriod g (φ x) = minimalPeriod f x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [IsPeriodicPt, IsFixedPt, ← ((semiconj_of_ofMap_iso φ).iterate_right n).eq x]
  exact φ.injective.eq_iff

/-- On an `f`-invariant subset `S` (`Set.MapsTo f S S`), the induced subdigraph `(ofMap f).induce S`
coincides with the functional digraph of the restricted map `hS.restrict f S S`. -/
theorem induce_ofMap_eq {f : V → V} {S : Set V} (hS : Set.MapsTo f S S) :
    (ofMap f).induce S = ofMap (hS.restrict f S S) := by
  ext u v
  simp [Subtype.ext_iff]

/-- Decomposition of `ofMap f` along a completely `f`-invariant subset `S` (`∀ x, f x ∈ S ↔ x ∈ S`)
as the disjoint sum of its induced subdigraphs on `S` and `Sᶜ`. -/
noncomputable def ofMapComplSumIso {f : V → V} (S : Set V) (hS : ∀ x, f x ∈ S ↔ x ∈ S) :
    (ofMap f).Iso (((ofMap f).induce S).sum ((ofMap f).induce Sᶜ)) := by
  classical
  refine RelIso.symm
    { toEquiv := Equiv.Set.sumCompl S
      map_rel_iff' := fun {a b} ↦ ?_ }
  cases a with
  | inl u =>
    cases b with
    | inl v => simp
    | inr v =>
      simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr, ofMap_adj,
        sum_adj_inl_inr, iff_false]
      intro hfu
      exact v.2 (hfu ▸ (hS u.1).mpr u.2)
  | inr u =>
    cases b with
    | inl v =>
      simp only [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl, ofMap_adj,
        sum_adj_inr_inl, iff_false]
      intro hfu
      exact u.2 ((hS u.1).mp (hfu ▸ v.2))
    | inr v => simp

@[simp] theorem ofMapComplSumIso_symm_inl {f : V → V} (S : Set V)
    (hS : ∀ x, f x ∈ S ↔ x ∈ S) (u : S) :
    (ofMapComplSumIso S hS).symm (.inl u) = u.1 := by
  classical
  rfl

@[simp] theorem ofMapComplSumIso_symm_inr {f : V → V} (S : Set V)
    (hS : ∀ x, f x ∈ S ↔ x ∈ S) (u : (Sᶜ : Set V)) :
    (ofMapComplSumIso S hS).symm (.inr u) = u.1 := by
  classical
  rfl

/-- Evaluation of `ofMapComplSumIso S hS` on a vertex `x ∈ S`. -/
theorem ofMapComplSumIso_apply_of_mem {f : V → V} (S : Set V) (hS : ∀ x, f x ∈ S ↔ x ∈ S)
    {x : V} (hx : x ∈ S) :
    ofMapComplSumIso S hS x = .inl ⟨x, hx⟩ := by
  apply (ofMapComplSumIso S hS).symm.injective
  rw [RelIso.symm_apply_apply, ofMapComplSumIso_symm_inl]

/-- Evaluation of `ofMapComplSumIso S hS` on a vertex `x ∉ S`. -/
theorem ofMapComplSumIso_apply_of_notMem {f : V → V} (S : Set V) (hS : ∀ x, f x ∈ S ↔ x ∈ S)
    {x : V} (hx : x ∉ S) :
    ofMapComplSumIso S hS x = .inr ⟨x, hx⟩ := by
  apply (ofMapComplSumIso S hS).symm.injective
  rw [RelIso.symm_apply_apply, ofMapComplSumIso_symm_inr]

/-- Canonical digraph isomorphism between `directedCycle n` on `Fin n` and the functional digraph
`ofMap (fun x : ZMod n ↦ x + 1)` on `ZMod n` for `n ≠ 0`. -/
def directedCycleIsoOfMapAddOne {n : ℕ} [NeZero n] :
    (directedCycle n).Iso (ofMap (fun x : ZMod n ↦ x + 1)) where
  toEquiv := (ZMod.finEquiv n).toEquiv
  map_rel_iff' {i j} := by
    have hval : ∀ x : Fin n, (ZMod.finEquiv n x).val = x.val := fun x ↦ by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ _ => rfl
    simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, ofMap_adj, directedCycle_adj]
    rw [← (ZMod.val_injective n).eq_iff, ZMod.val_add, hval i, hval j, ZMod.val_one_eq_one_mod,
      Nat.add_mod_mod]

/-- Definitional unfolding of `Digraph.directedCycleIsoOfMapAddOne`. -/
lemma directedCycleIsoOfMapAddOne_def {n : ℕ} [NeZero n] :
    (directedCycleIsoOfMapAddOne (n := n)).toEquiv = (ZMod.finEquiv n).toEquiv := rfl

@[simp, grind =] theorem directedCycleIsoOfMapAddOne_apply {n : ℕ} [NeZero n] (i : Fin n) :
    directedCycleIsoOfMapAddOne i = ZMod.finEquiv n i := rfl

@[simp, grind =] theorem directedCycleIsoOfMapAddOne_symm_apply {n : ℕ} [NeZero n] (x : ZMod n) :
    directedCycleIsoOfMapAddOne.symm x = (ZMod.finEquiv n).symm x := rfl

end ConjugacyAndInvariance

/-! ### Section 4: Cycle Decomposition of Uniform-Period Bijections and Finite Witnesses -/

section UniformPeriodDecomposition
variable {V : Type*}

/-- Reindexing the index type of `disjointCopies` along an equivalence `e : ι₁ ≃ ι₂` induces a
digraph isomorphism. -/
def disjointCopiesCongrLeft {ι₁ ι₂ W : Type*} (e : ι₁ ≃ ι₂) (G : Digraph W) :
    (disjointCopies ι₁ G).Iso (disjointCopies ι₂ G) where
  toEquiv := Equiv.prodCongr e (Equiv.refl W)
  map_rel_iff' := by
    simp [e.injective.eq_iff]

/-- Definitional unfolding of `Digraph.disjointCopiesCongrLeft`. -/
lemma disjointCopiesCongrLeft_def {ι₁ ι₂ W : Type*} (e : ι₁ ≃ ι₂) (G : Digraph W) :
    (disjointCopiesCongrLeft e G).toEquiv = Equiv.prodCongr e (Equiv.refl W) := rfl

@[simp, grind =] theorem disjointCopiesCongrLeft_apply {ι₁ ι₂ W : Type*} (e : ι₁ ≃ ι₂)
    (G : Digraph W) (p : ι₁ × W) :
    disjointCopiesCongrLeft e G p = (e p.1, p.2) := rfl

@[simp, grind =] theorem disjointCopiesCongrLeft_symm_apply {ι₁ ι₂ W : Type*} (e : ι₁ ≃ ι₂)
    (G : Digraph W) (q : ι₂ × W) :
    (disjointCopiesCongrLeft e G).symm q = (e.symm q.1, q.2) := rfl

/-- On a finite vertex type `V`, a bijective functional digraph `ofMap f` of uniform minimal period
`k > 0` is isomorphic to `(ofMap f).WCC`-many disjoint copies of `directedCycle k`. -/
noncomputable def ofMapWCCCycleIso [Finite V] {f : V → V} (hf : Bijective f) {k : ℕ} (hk : 0 < k)
    (hper : ∀ x : V, minimalPeriod f x = k) :
    (ofMap f).Iso (disjointCopies (ofMap f).WCC (directedCycle k)) := by
  let rep : (ofMap f).WCC → V := fun W ↦ W.carrier_nonempty.some
  have hrep : ∀ W : (ofMap f).WCC, (ofMap f).toWCC (rep W) = W :=
    fun W ↦ W.carrier_nonempty.some_mem
  let φ : (ofMap f).WCC × Fin k → V := fun p ↦ (f^[p.2.val]) (rep p.1)
  have hφ_wcc : ∀ p : (ofMap f).WCC × Fin k, (ofMap f).toWCC (φ p) = p.1 := fun p ↦ by
    rw [toWCC_ofMap_iterate, hrep]
  have hinj : Injective φ := by
    rintro ⟨W₁, i₁⟩ ⟨W₂, i₂⟩ heq
    have hW : W₁ = W₂ := by
      have := congrArg (ofMap f).toWCC heq
      rwa [hφ_wcc, hφ_wcc] at this
    subst hW
    have hi₁ : i₁.val < minimalPeriod f (rep W₁) := i₁.isLt.trans_eq (hper (rep W₁)).symm
    have hi₂ : i₂.val < minimalPeriod f (rep W₁) := i₂.isLt.trans_eq (hper (rep W₁)).symm
    exact Prod.ext rfl (Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi₁ hi₂).mp heq))
  have hsurj : Surjective φ := fun y ↦ by
    let W : (ofMap f).WCC := (ofMap f).toWCC y
    have hy_per : y ∈ periodicPts f := hf.injective.mem_periodicPts y
    obtain ⟨m, hm⟩ := (toWCC_ofMap_eq_iff_exists_iterate hy_per).mp (hrep W)
    refine ⟨(W, ⟨m % k, Nat.mod_lt m hk⟩), ?_⟩
    dsimp only [φ]
    rw [← hper (rep W), iterate_mod_minimalPeriod_eq, hm]
  refine RelIso.symm
    { toEquiv := Equiv.ofBijective φ ⟨hinj, hsurj⟩
      map_rel_iff' := fun {p q} ↦ ?_ }
  rcases p with ⟨W₁, i₁⟩
  rcases q with ⟨W₂, i₂⟩
  simp only [ofMap_adj, disjointCopies_adj, directedCycle_adj]
  change f ((f^[i₁.val]) (rep W₁)) = (f^[i₂.val]) (rep W₂) ↔ W₁ = W₂ ∧ (i₁.val + 1) % k = i₂.val
  constructor
  · intro hadj
    have hstep : (f^[i₁.val + 1]) (rep W₁) = (f^[i₂.val]) (rep W₂) := by
      rwa [iterate_succ_apply']
    have hW : W₁ = W₂ := by
      have := congrArg (ofMap f).toWCC hstep
      rwa [toWCC_ofMap_iterate, hrep, toWCC_ofMap_iterate, hrep] at this
    subst hW
    rw [← iterate_mod_minimalPeriod_eq, hper (rep W₁)] at hstep
    have hlt₁ : (i₁.val + 1) % k < minimalPeriod f (rep W₁) :=
      (Nat.mod_lt _ hk).trans_eq (hper (rep W₁)).symm
    have hlt₂ : i₂.val < minimalPeriod f (rep W₁) :=
      i₂.isLt.trans_eq (hper (rep W₁)).symm
    exact ⟨rfl, (iterate_eq_iterate_iff_of_lt_minimalPeriod hlt₁ hlt₂).mp hstep⟩
  · rintro ⟨rfl, hmod⟩
    have hm : (i₁.val + 1) % k = (i₁.val + 1) % minimalPeriod f (rep W₁) := by
      rw [hper (rep W₁)]
    rw [← iterate_succ_apply' f i₁.val (rep W₁), ← hmod, hm, iterate_mod_minimalPeriod_eq]

/-- If `f : V → V` is a bijection on a finite type `V` and every vertex has minimal period
`k > 0`, then `k` divides `Fintype.card V`. -/
theorem dvd_card_of_minimalPeriod_eq [Fintype V] {f : V → V} (hf : Bijective f) {k : ℕ}
    (hk : 0 < k) (hper : ∀ x : V, minimalPeriod f x = k) :
    k ∣ Fintype.card V := by
  let _ : Fintype (ofMap f).WCC := Fintype.ofFinite (ofMap f).WCC
  have hcard : Fintype.card V = Fintype.card (ofMap f).WCC * k := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (ofMapWCCCycleIso hf hk hper).toEquiv
  exact ⟨Fintype.card (ofMap f).WCC, by rw [hcard, mul_comm]⟩

/-- For a bijection `f : V → V` on a finite type `V` of uniform minimal period `k > 0`, the number
of weakly connected components of `ofMap f` equals `Fintype.card V / k`. -/
theorem natCard_wcc_ofMap_of_minimalPeriod_eq [Fintype V] {f : V → V} (hf : Bijective f) {k : ℕ}
    (hk : 0 < k) (hper : ∀ x : V, minimalPeriod f x = k) :
    Nat.card (ofMap f).WCC = Fintype.card V / k := by
  let _ : Fintype (ofMap f).WCC := Fintype.ofFinite (ofMap f).WCC
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card V = Fintype.card (ofMap f).WCC * k := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (ofMapWCCCycleIso hf hk hper).toEquiv
  rw [hcard, Nat.mul_div_cancel _ hk]

/-- **Cycle decomposition of uniform-period bijective functional digraphs**: if `f : V → V` is a
bijection on a finite type `V` in which every vertex has minimal period `k > 0`, then `ofMap f` is
isomorphic to `Fintype.card V / k` disjoint copies of `directedCycle k`. -/
noncomputable def ofMapUniformPeriodIso [Fintype V] {f : V → V} (hf : Bijective f) {k : ℕ}
    (hk : 0 < k) (hper : ∀ x : V, minimalPeriod f x = k) :
    (ofMap f).Iso (disjointCopies (Fin (Fintype.card V / k)) (directedCycle k)) := by
  let _ : Fintype (ofMap f).WCC := Fintype.ofFinite (ofMap f).WCC
  have hdiv : Fintype.card (ofMap f).WCC = Fintype.card V / k := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_wcc_ofMap_of_minimalPeriod_eq hf hk hper
  exact (ofMapWCCCycleIso hf hk hper).trans
    (disjointCopiesCongrLeft ((Fintype.equivFin (ofMap f).WCC).trans (finCongr hdiv))
      (directedCycle k))

end UniformPeriodDecomposition

/-! ### Section 5: Finite Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `ZMod 3`: `x ↦ x + 1` is a fixed-point-free bijection of uniform
minimal period `3`, so `ofMap (· + 1)` is loopless, connected (`Nat.card WCC = 1`), and isomorphic
via `ofMapUniformPeriodIso` to `disjointCopies (Fin 1) (directedCycle 3)`. -/
theorem ofMap_zmodThree_add_one_witness :
    let f : ZMod 3 → ZMod 3 := fun x ↦ x + 1
    Bijective f ∧ (ofMap f).IsLoopless ∧ (∀ x : ZMod 3, minimalPeriod f x = 3) ∧
      Nat.card (ofMap f).WCC = 1 ∧
      Nonempty ((ofMap f).Iso (disjointCopies (Fin 1) (directedCycle 3))) := by
  intro f
  have hbij : Bijective f := (Equiv.addRight (1 : ZMod 3)).bijective
  have hloop : (ofMap f).IsLoopless := by
    rw [isLoopless_ofMap_iff]
    decide
  have hper : ∀ x : ZMod 3, minimalPeriod f x = 3 := fun x ↦ by
    have hp3 : IsPeriodicPt f 3 x := by
      change (f^[3]) x = x
      revert x; decide
    have hnf : ¬ IsFixedPt f x := by
      change f x ≠ x
      revert x; decide
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact minimalPeriod_eq_prime hp3 hnf
  have hwcc : Nat.card (ofMap f).WCC = 1 := by
    simpa [ZMod.card] using natCard_wcc_ofMap_of_minimalPeriod_eq hbij (by decide : 0 < 3) hper
  have hcard : Fintype.card (ZMod 3) / 3 = 1 := by simp [ZMod.card]
  refine ⟨hbij, hloop, hper, hwcc, ?_⟩
  exact ⟨(ofMapUniformPeriodIso hbij (by decide : 0 < 3) hper).trans
    (disjointCopiesCongrLeft (finCongr hcard) (directedCycle 3))⟩

/-- Multi-component non-vacuity witness on `ZMod 3 ⊕ ZMod 3`: `Sum.map (· + 1) (· + 1)` is a
bijection of uniform minimal period `3` with `2` weakly connected components, isomorphic to
`disjointCopies (Fin 2) (directedCycle 3)`. -/
theorem ofMap_sumZModThree_two_cycles_witness :
    let g : ZMod 3 ⊕ ZMod 3 → ZMod 3 ⊕ ZMod 3 := Sum.map (fun x ↦ x + 1) (fun x ↦ x + 1)
    Bijective g ∧ (∀ z : ZMod 3 ⊕ ZMod 3, minimalPeriod g z = 3) ∧
      Nat.card (ofMap g).WCC = 2 ∧
      Nonempty ((ofMap g).Iso (disjointCopies (Fin 2) (directedCycle 3))) := by
  intro g
  obtain ⟨hbij₃, _, hper₃, _, _⟩ := ofMap_zmodThree_add_one_witness
  have hbij : Bijective g := hbij₃.sumMap hbij₃
  have hper : ∀ z : ZMod 3 ⊕ ZMod 3, minimalPeriod g z = 3 := by
    rintro (x | y)
    · have hinj : Injective (Sum.inl : ZMod 3 → ZMod 3 ⊕ ZMod 3) := Sum.inl_injective
      have hsc : Semiconj (Sum.inl : ZMod 3 → ZMod 3 ⊕ ZMod 3) (fun a ↦ a + 1) g := fun _ ↦ rfl
      refine (minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_).trans (hper₃ x)
      simp only [IsPeriodicPt, IsFixedPt, ← (hsc.iterate_right n).eq x, hinj.eq_iff]
    · have hinj : Injective (Sum.inr : ZMod 3 → ZMod 3 ⊕ ZMod 3) := Sum.inr_injective
      have hsc : Semiconj (Sum.inr : ZMod 3 → ZMod 3 ⊕ ZMod 3) (fun a ↦ a + 1) g := fun _ ↦ rfl
      refine (minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_).trans (hper₃ y)
      simp only [IsPeriodicPt, IsFixedPt, ← (hsc.iterate_right n).eq y, hinj.eq_iff]
  have hcard : Fintype.card (ZMod 3 ⊕ ZMod 3) / 3 = 2 := by
    simp [Fintype.card_sum, ZMod.card]
  refine ⟨hbij, hper, ?_, ?_⟩
  · rw [natCard_wcc_ofMap_of_minimalPeriod_eq hbij (by decide : 0 < 3) hper, hcard]
  · exact ⟨(ofMapUniformPeriodIso hbij (by decide : 0 < 3) hper).trans
      (disjointCopiesCongrLeft (finCongr hcard) (directedCycle 3))⟩

/-- Hypothesis-sharpness witness on `Fin 3`: the constant self-map `x ↦ 0` is non-bijective, has a
single colliding weakly connected component (`Subsingleton WCC`) with `periodicPts = {0}` and
`fixedPoints = {0}`, and has `minimalPeriod 0 = 1 ≠ 0 = minimalPeriod 1` despite `0` and `1` lying
in the same weakly connected component. -/
theorem ofMap_const_finThree_sharpness :
    let c : Fin 3 → Fin 3 := fun _ ↦ 0
    ¬ Bijective c ∧ ¬ (ofMap c).IsLoopless ∧ Subsingleton (ofMap c).WCC ∧
      periodicPts c = {0} ∧ fixedPoints c = {0} ∧
      (ofMap c).toWCC 0 = (ofMap c).toWCC 1 ∧
      minimalPeriod c 0 = 1 ∧ minimalPeriod c 1 = 0 := by
  intro c
  have hr : IsFixedPt c 0 := rfl
  have hreach : ∀ x : Fin 3, ∃ k : ℕ, (c^[k]) x = 0 := fun _ ↦ ⟨1, rfl⟩
  have hper_eq := periodicPts_eq_singleton_of_isFixedPt_of_forall_iterate hr hreach
  have hfix_eq := fixedPoints_eq_singleton_of_isFixedPt_of_forall_iterate hr hreach
  have hsub := subsingleton_wcc_ofMap_of_forall_iterate hreach
  refine ⟨fun hb ↦ Fin.zero_ne_one (hb.injective rfl), fun hl ↦ hl 0 rfl, hsub, hper_eq, hfix_eq,
    hsub.elim _ _, minimalPeriod_eq_one_iff_isFixedPt.mpr hr, ?_⟩
  rw [minimalPeriod_eq_zero_iff_notMem_periodicPts, hper_eq, Set.mem_singleton_iff]
  exact Fin.zero_ne_one.symm

end Witnesses

end Digraph
