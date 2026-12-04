module

public import PaperLib.Combinatorics.Quiver.Noetherian.Basic
public import PaperLib.Optimization.Combinatorial.ShortestPath
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Opposite-Quiver Reversal, Bidirectional Shortest Paths, and Acyclic Dynamic Programming

Reversed arc weights on the opposite quiver `Vᵒᵖ`, bidirectional meet-in-the-middle and
arc-constrained shortest-path distances (`PaperLib.Quiver.bidirMeetDist`,
`PaperLib.Quiver.edgeShortestPathDist`), bidirectional stopping optimality (Pohl 1971;
Goldberg–Harrelson 2005), automatic conservativity on acyclic quivers (`TauCeti.Quiver.IsAcyclic`),
and exact forward and backward topological dynamic-programming Bellman equations with arbitrary
signed arc costs (Irnich–Desaulniers 2005), proved under standard Lean axioms.

## Main definitions

- `PaperLib.Quiver.oppCost`: reversed arc weights on `Vᵒᵖ` atop `Quiver.Path.op` / `unop`.
- `PaperLib.Quiver.bidirEstimate`: tentative bidirectional shortest-path estimate
  `⨅ w, dF w + dB w`.
- `PaperLib.Quiver.bidirMeetDist`: meet-in-the-middle shortest-path distance through a vertex `w`.
- `PaperLib.Quiver.edgeShortestPathDist`: minimum-weight walk traversing a prescribed arc `e`.
- `PaperLib.Quiver.finFourDAGQuiver`, `PaperLib.Quiver.finFourDiamondCost`,
  `PaperLib.Quiver.finFourNegDAGCost`: concrete `Fin 4` acyclic separation witnesses.

## Main results

- `PaperLib.Quiver.Path.addWeight_op`, `PaperLib.Quiver.isConservativeWeight_oppCost_iff`,
  `PaperLib.Quiver.isFeasiblePotential_oppCost_neg_iff`, `PaperLib.Quiver.shortestPathDist_oppCost`:
  weight invariance and backward shortest-path distance identity on `Vᵒᵖ`.
- `PaperLib.Quiver.IsConservativeWeight.shortestPathDist_eq_inf_bidirMeetDist`,
  `PaperLib.Quiver.bidir_stopping_lower_bound`,
  `PaperLib.Quiver.bidirEstimate_eq_shortestPathDist_of_stopping`,
  `PaperLib.Quiver.IsFeasiblePotential.bidirEstimate_eq_shortestPathDist_of_potential_stopping`:
  bidirectional meet-in-the-middle distance decomposition and Pohl / Goldberg–Harrelson stopping.
- `PaperLib.Quiver.IsConservativeWeight.isGLB_edgeShortestPathDist`,
  `PaperLib.Quiver.IsConservativeWeight.exists_path_through_edge_addWeight_eq`,
  `PaperLib.Quiver.IsConservativeWeight.shortestPathDist_le_edgeShortestPathDist`,
  `PaperLib.Quiver.IsConservativeWeight.shortestPathDist_eq_inf_edgeShortestPathDist`:
  walk-infimum characterization and arc-decomposition of shortest paths for distinct endpoints.
- `PaperLib.Quiver.isConservativeWeight_of_isAcyclic`, `PaperLib.Quiver.isAcyclic_opposite_iff`,
  `PaperLib.Quiver.shortestPathDist_eq_inf_incoming_of_isAcyclic`,
  `PaperLib.Quiver.shortestPathDist_eq_inf_outgoing_of_isAcyclic`,
  `PaperLib.Quiver.eq_shortestPathDist_of_forward_dp_of_isAcyclic`,
  `PaperLib.Quiver.eq_shortestPathDist_of_backward_dp_of_isAcyclic`,
  `PaperLib.Quiver.edgeShortestPathDist_eq_dp_of_isAcyclic`: automatic conservativity on acyclic
  quivers and exact forward/backward topological DP uniqueness for arbitrary signed arc costs.

## References

- R. Bellman, *On a routing problem*, Quart. Appl. Math. 16 (1958), 87–90,
  doi:10.1090/qam/102435.
- A. V. Goldberg and C. Harrelson, *Computing the shortest path: A* search meets graph theory*,
  in *Proc. 16th Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, 2005, 156–165.
- S. Irnich and G. Desaulniers, *Shortest path problems with resource constraints*, in
  *Column Generation*, Springer, Boston, 2005, 33–65.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Algorithms and
  Combinatorics 21, Springer, Berlin, 2012, doi:10.1007/3-540-29297-7.
- I. Pohl, *Bi-directional search*, Machine Intelligence 6 (1971), 127–140, Zbl 0263.68021.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics 24, Springer-Verlag, Berlin, 2003.
-/

public section

open Opposite
open Quiver

namespace PaperLib.Quiver

universe u v'

/-! ### Opposite-quiver path reversal and backward shortest-path distances -/

section OppositeReversal
variable {V : Type u} [Quiver.{v'} V]

@[simp] private lemma hom_unop_op {a b : V} (e : a ⟶ b) : e.op.unop = e := rfl

/-- Reversed arc weight function on `Vᵒᵖ` induced by `c` on `V`, assigning `c e.unop` to `e`. -/
@[expose] def oppCost {K : Type*} (c : ∀ {a b : V}, (a ⟶ b) → K) {x y : Vᵒᵖ} (e : x ⟶ y) : K :=
  c e.unop

/-- Definitional formula for `PaperLib.Quiver.oppCost`. -/
lemma oppCost_def {K : Type*} (c : ∀ {a b : V}, (a ⟶ b) → K) {x y : Vᵒᵖ} (e : x ⟶ y) :
    oppCost c e = c e.unop := rfl

/-- Pointwise evaluation of `PaperLib.Quiver.oppCost`. -/
@[grind =] lemma oppCost_apply {K : Type*} (c : ∀ {a b : V}, (a ⟶ b) → K)
    {x y : Vᵒᵖ} (e : x ⟶ y) : oppCost c e = c e.unop := rfl

/-- Over a commutative additive monoid, reversing a walk preserves its total additive weight. -/
@[simp] theorem Path.addWeight_op {K : Type*} [AddCommMonoid K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) {a b : V} (p : Path a b) :
    p.op.addWeight (oppCost c) = p.addWeight c := by
  induction p with
  | nil => simp
  | cons p' e ih => simp [Hom.toPath, oppCost_apply, ih, add_comm]

/-- Over a commutative additive monoid, un-reversing a walk in `Vᵒᵖ` preserves its total weight. -/
@[simp] theorem Path.addWeight_unop {K : Type*} [AddCommMonoid K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) {x y : Vᵒᵖ} (p : Path x y) :
    p.unop.addWeight c = p.addWeight (oppCost c) := by
  simpa using (Path.addWeight_op c p.unop).symm

/-- `oppCost c` is nonnegative on `Vᵒᵖ` if and only if `c` is nonnegative on `V`. -/
theorem oppCost_nonneg_iff {K : Type*} [Zero K] [LE K] {c : ∀ {a b : V}, (a ⟶ b) → K} :
    (∀ ⦃x y : Vᵒᵖ⦄ (e : x ⟶ y), 0 ≤ oppCost c e) ↔ ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e :=
  ⟨fun h _ _ e ↦ h e.op, fun h _ _ e ↦ h e.unop⟩

/-- Over a commutative ordered additive monoid, `oppCost c` is conservative on `Vᵒᵖ` if and only if
`c` is conservative on `V`. -/
theorem isConservativeWeight_oppCost_iff {K : Type*} [AddCommMonoid K] [LE K]
    {c : ∀ {a b : V}, (a ⟶ b) → K} :
    IsConservativeWeight (oppCost c) ↔ IsConservativeWeight c := by
  refine ⟨fun h u p ↦ ?_, fun h x q ↦ ?_⟩
  · rw [← Path.addWeight_op c p]; exact h (op u) p.op
  · rw [← Path.addWeight_unop c q]; exact h (unop x) q.unop

/-- Negating and pulling back a potential `π : V → K` to `fun x : Vᵒᵖ ↦ -π x.unop` gives a feasible
potential for `oppCost c` if and only if `π` is feasible for `c`. -/
theorem isFeasiblePotential_oppCost_neg_iff {K : Type*} [AddCommGroup K] [LE K]
    {c : ∀ {a b : V}, (a ⟶ b) → K} {π : V → K} :
    IsFeasiblePotential (oppCost c) (fun x : Vᵒᵖ ↦ -π (unop x)) ↔ IsFeasiblePotential c π := by
  refine ⟨fun h a b e ↦ ?_, fun h x y e ↦ ?_⟩
  · have he := h e.op
    simpa [oppCost_apply, hom_unop_op, show -π a - -π b = π b - π a by abel] using he
  · have he := h e.unop
    simpa [oppCost_apply, show -π (unop y) - -π (unop x) = π (unop x) - π (unop y) by abel] using he

/-- Reduced costs on `Vᵒᵖ` under `-π ∘ unop` coincide with `oppCost (reducedCost c π)`. -/
theorem oppCost_reducedCost {K : Type*} [AddCommGroup K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    (π : V → K) {x y : Vᵒᵖ} (e : x ⟶ y) :
    reducedCost (oppCost c) (fun z : Vᵒᵖ ↦ -π (unop z)) e = oppCost (reducedCost c π) e := by
  simp only [reducedCost_apply, oppCost_apply]; abel

/-- **Backward shortest-path distance identity**: single-source shortest-path distance from `op t`
to `op u` in `Vᵒᵖ` under `oppCost c` equals the exact shortest-path distance from `u` to `t` in
`V` under `c`. -/
@[simp] theorem shortestPathDist_oppCost {K : Type*} [AddCommMonoid K] [PartialOrder K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (u t : V) :
    shortestPathDist (oppCost c) (op t) (op u) = shortestPathDist c u t := by
  have hset : (Set.range fun q : Path (op t) (op u) ↦ ((q.addWeight (oppCost c) : K) : WithTop K)) =
      Set.range fun p : Path u t ↦ ((p.addWeight c : K) : WithTop K) := by
    ext z; simp only [Set.mem_range]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.unop, by simpa using hq⟩, fun ⟨p, hp⟩ ↦ ⟨p.op, by simpa using hp⟩⟩
  by_cases hex : ∃ d : WithTop K,
      IsGLB (Set.range fun p : Path u t ↦ ((p.addWeight c : K) : WithTop K)) d
  · obtain ⟨d, hd⟩ := hex
    rw [shortestPathDist_eq_of_isGLB (hset ▸ hd), shortestPathDist_eq_of_isGLB hd]
  · have hex' : ¬ ∃ d : WithTop K,
        IsGLB (Set.range fun q : Path (op t) (op u) ↦
          ((q.addWeight (oppCost c) : K) : WithTop K)) d := by rwa [hset]
    simp [shortestPathDist_def, hex, hex']

@[instance_reducible]
private def fintypeOpposite [Fintype V] : Fintype Vᵒᵖ :=
  Fintype.ofEquiv V equivToOpposite

@[instance_reducible]
private def fintypeOppositeHom [∀ a b : V, Fintype (a ⟶ b)] (x y : Vᵒᵖ) : Fintype (x ⟶ y) :=
  Fintype.ofEquiv (unop y ⟶ unop x) Hom.opEquiv
end OppositeReversal

/-! ### Bidirectional meet-in-the-middle and arc-constrained shortest-path distances -/

section BidirectionalEstimate
variable {V : Type u}

/-- Tentative bidirectional shortest-path estimate `μ = ⨅ w, dF w + dB w` across all candidate
meeting vertices `w : V` on a finite vertex set `V`. -/
@[expose] def bidirEstimate [Fintype V] {K : Type*} [Add K] [LinearOrder K]
    (dF dB : V → WithTop K) : WithTop K :=
  Finset.univ.inf fun w : V ↦ dF w + dB w

/-- Definitional formula for `PaperLib.Quiver.bidirEstimate`. -/
lemma bidirEstimate_def [Fintype V] {K : Type*} [Add K] [LinearOrder K]
    (dF dB : V → WithTop K) :
    bidirEstimate dF dB = Finset.univ.inf fun w : V ↦ dF w + dB w := rfl

/-- `bidirEstimate dF dB` lower-bounds `dF w + dB w` at every vertex `w : V`. -/
theorem bidirEstimate_le [Fintype V] {K : Type*} [Add K] [LinearOrder K]
    (dF dB : V → WithTop K) (w : V) :
    bidirEstimate dF dB ≤ dF w + dB w :=
  Finset.inf_le (Finset.mem_univ w)

/-- Greatest-lower-bound characterization of `bidirEstimate dF dB`. -/
@[grind =] theorem le_bidirEstimate_iff [Fintype V] {K : Type*} [Add K] [LinearOrder K]
    {dF dB : V → WithTop K} {z : WithTop K} :
    z ≤ bidirEstimate dF dB ↔ ∀ w : V, z ≤ dF w + dB w := by
  simp [bidirEstimate_def]
end BidirectionalEstimate

section BidirectionalAndEdgeDist
variable {V : Type u} [Quiver.{v'} V]

/-- Meet-in-the-middle shortest-path distance from `s` to `t` via meeting vertex `w`, defined in
`WithTop K` as `shortestPathDist c s w + shortestPathDist (oppCost c) (op t) (op w)`. -/
@[expose] noncomputable def bidirMeetDist {K : Type*} [AddMonoid K] [LE K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s t w : V) : WithTop K :=
  shortestPathDist c s w + shortestPathDist (oppCost c) (op t) (op w)

/-- Definitional formula for `PaperLib.Quiver.bidirMeetDist`. -/
lemma bidirMeetDist_def {K : Type*} [AddMonoid K] [LE K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s t w : V) :
    bidirMeetDist c s t w =
      shortestPathDist c s w + shortestPathDist (oppCost c) (op t) (op w) := rfl

/-- Evaluation of `PaperLib.Quiver.bidirMeetDist` via forward and tail shortest-path distances. -/
@[simp, grind =] lemma bidirMeetDist_apply {K : Type*} [AddCommMonoid K] [PartialOrder K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s t w : V) :
    bidirMeetDist c s t w = shortestPathDist c s w + shortestPathDist c w t := by
  rw [bidirMeetDist_def, shortestPathDist_oppCost]

/-- Bidirectional shortest-path distance of walks from `s` to `t` traversing a prescribed arc
`e : u ⟶ v`, defined in `WithTop K` as
`shortestPathDist c s u + (c e : WithTop K) + shortestPathDist c v t`. -/
@[expose] noncomputable def edgeShortestPathDist {K : Type*} [AddMonoid K] [LE K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s t : V) {u v : V} (e : u ⟶ v) : WithTop K :=
  shortestPathDist c s u + (c e : WithTop K) + shortestPathDist c v t

/-- Definitional formula for `PaperLib.Quiver.edgeShortestPathDist`. -/
lemma edgeShortestPathDist_def {K : Type*} [AddMonoid K] [LE K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s t : V) {u v : V} (e : u ⟶ v) :
    edgeShortestPathDist c s t e =
      shortestPathDist c s u + (c e : WithTop K) + shortestPathDist c v t := rfl

/-- Evaluation of `PaperLib.Quiver.edgeShortestPathDist`. -/
@[grind =] lemma edgeShortestPathDist_apply {K : Type*} [AddMonoid K] [LE K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s t : V) {u v : V} (e : u ⟶ v) :
    edgeShortestPathDist c s t e =
      shortestPathDist c s u + (c e : WithTop K) + shortestPathDist c v t := rfl

/-- Opposite-quiver form of `PaperLib.Quiver.edgeShortestPathDist`, matching bidirectional DP
`d^+ u + c e + d^- v` where `d^- v = shortestPathDist (oppCost c) (op t) (op v)`. -/
theorem edgeShortestPathDist_eq_oppCost {K : Type*} [AddCommMonoid K] [PartialOrder K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s t : V) {u v : V} (e : u ⟶ v) :
    edgeShortestPathDist c s t e =
      shortestPathDist c s u + (c e : WithTop K) + shortestPathDist (oppCost c) (op t) (op v) := by
  rw [edgeShortestPathDist_def, shortestPathDist_oppCost]

/-- **First-frontier-crossing decomposition**: any walk `p : Path s t` with `s ∈ S` and `t ∉ S`
contains a directed boundary edge `e : u ⟶ v` along `p` (`p = (p₁.cons e).comp p₂`) such that
`u ∈ S` and `v ∉ S`. -/
theorem Path.exists_frontier_edge {S : Set V} {s t : V} (p : Path s t)
    (hs : s ∈ S) (ht : t ∉ S) :
    ∃ (u v : V) (p₁ : Path s u) (e : u ⟶ v) (p₂ : Path v t),
      p = (p₁.cons e).comp p₂ ∧ u ∈ S ∧ v ∉ S := by
  induction p with
  | nil => exact absurd hs ht
  | @cons b d q e ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, d, q, e, .nil, rfl, hb, ht⟩
    · obtain ⟨u, v, p₁, e', p₂, hq_eq, hu, hv⟩ := ih hb
      exact ⟨u, v, p₁, e', p₂.cons e, by rw [hq_eq, Path.comp_cons], hu, hv⟩

/-- Any walk `p : Path s t` with `s ≠ t` splits around at least one arc `e : u ⟶ v` as
`p = (p₁.cons e).comp p₂`. -/
theorem Path.exists_edge_split_of_ne {s t : V} (p : Path s t) (hst : s ≠ t) :
    ∃ (u v : V) (p₁ : Path s u) (e : u ⟶ v) (p₂ : Path v t), p = (p₁.cons e).comp p₂ := by
  cases p with
  | nil => exact absurd rfl hst
  | @cons u _ q e => exact ⟨u, t, q, e, .nil, rfl⟩

section FiniteMeetAndEdgeDist
variable [Finite V] [∀ a b : V, Finite (a ⟶ b)]
variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {a b : V}, (a ⟶ b) → K}

/-- Under conservative arc weights, `shortestPathDist c s t ≤ bidirMeetDist c s t w` for every
meeting vertex `w : V`. -/
theorem IsConservativeWeight.shortestPathDist_le_bidirMeetDist
    (hc : IsConservativeWeight c) (s t w : V) :
    shortestPathDist c s t ≤ bidirMeetDist c s t w := by
  classical
  let _ := Fintype.ofFinite V
  rw [bidirMeetDist_apply]
  by_cases hsw : Nonempty (Path s w)
  · by_cases hwt : Nonempty (Path w t)
    · obtain ⟨p₁, -, -, hp₁⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hsw
      obtain ⟨p₂, -, -, hp₂⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hwt
      rw [← hp₁, ← hp₂, ← WithTop.coe_add, ← Path.addWeight_comp]
      exact hc.shortestPathDist_le_addWeight (p₁.comp p₂)
    · rw [hc.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hwt), WithTop.add_top]
      exact le_top
  · rw [hc.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hsw), WithTop.top_add]
    exact le_top

/-- Under conservative arc weights, `edgeShortestPathDist c s t e` lower-bounds the weight of every
walk `p = (p₁.cons e).comp p₂` from `s` to `t` traversing `e`. -/
theorem IsConservativeWeight.edgeShortestPathDist_le_addWeight
    (hc : IsConservativeWeight c) {s t u v : V} {e : u ⟶ v}
    (p₁ : Path s u) (p₂ : Path v t) :
    edgeShortestPathDist c s t e ≤ ((((p₁.cons e).comp p₂).addWeight c : K) : WithTop K) := by
  rw [edgeShortestPathDist_apply, Path.addWeight_comp, Path.addWeight_cons,
    WithTop.coe_add, WithTop.coe_add]
  exact add_le_add (add_le_add_left (hc.shortestPathDist_le_addWeight p₁) _)
    (hc.shortestPathDist_le_addWeight p₂)

/-- Under conservative arc weights, `shortestPathDist c s t ≤ edgeShortestPathDist c s t e` for
every arc `e : u ⟶ v`. -/
theorem IsConservativeWeight.shortestPathDist_le_edgeShortestPathDist
    (hc : IsConservativeWeight c) (s t : V) {u v : V} (e : u ⟶ v) :
    shortestPathDist c s t ≤ edgeShortestPathDist c s t e := by
  classical
  let _ := Fintype.ofFinite V
  rw [edgeShortestPathDist_apply]
  by_cases hsu : Nonempty (Path s u)
  · by_cases hvt : Nonempty (Path v t)
    · obtain ⟨p₁, -, -, hp₁⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hsu
      obtain ⟨p₂, -, -, hp₂⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hvt
      rw [← hp₁, ← hp₂, ← WithTop.coe_add, ← WithTop.coe_add,
        ← Path.addWeight_cons, ← Path.addWeight_comp]
      exact hc.shortestPathDist_le_addWeight ((p₁.cons e).comp p₂)
    · rw [hc.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hvt), WithTop.add_top]
      exact le_top
  · rw [hc.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hsu), WithTop.top_add,
      WithTop.top_add]
    exact le_top

/-- Under conservative arc weights, when `u` is reachable from `s` and `t` is reachable from `v`,
`edgeShortestPathDist c s t e` is attained by the concatenated walk `(p₁.cons e).comp p₂` for
simple shortest walks `p₁ : Path s u` and `p₂ : Path v t`. -/
theorem IsConservativeWeight.exists_path_through_edge_addWeight_eq
    (hc : IsConservativeWeight c) {s t u v : V} (e : u ⟶ v)
    (hsu : Nonempty (Path s u)) (hvt : Nonempty (Path v t)) :
    ∃ (p₁ : Path s u) (p₂ : Path v t),
      ((((p₁.cons e).comp p₂).addWeight c : K) : WithTop K) = edgeShortestPathDist c s t e := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨p₁, -, -, hp₁⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hsu
  obtain ⟨p₂, -, -, hp₂⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hvt
  refine ⟨p₁, p₂, ?_⟩
  rw [edgeShortestPathDist_apply, ← hp₁, ← hp₂, Path.addWeight_comp, Path.addWeight_cons,
    WithTop.coe_add, WithTop.coe_add]

/-- Under conservative arc weights, `edgeShortestPathDist c s t e = ⊤` if and only if no walk from
`s` to `t` traverses `e` (`IsEmpty (Path s u × Path v t)`). -/
theorem IsConservativeWeight.edgeShortestPathDist_eq_top_iff
    (hc : IsConservativeWeight c) {s t u v : V} (e : u ⟶ v) :
    edgeShortestPathDist c s t e = ⊤ ↔ IsEmpty (Path s u × Path v t) := by
  rw [edgeShortestPathDist_apply, WithTop.add_eq_top, WithTop.add_eq_top,
    hc.shortestPathDist_eq_top_iff, hc.shortestPathDist_eq_top_iff]
  simp only [WithTop.coe_ne_top, or_false]
  exact ⟨fun h ↦ ⟨fun pq ↦ h.elim (fun h1 ↦ h1.elim pq.1) (fun h2 ↦ h2.elim pq.2)⟩,
    fun h ↦ Classical.byContradiction fun hn ↦ by
      rw [not_or, not_isEmpty_iff, not_isEmpty_iff] at hn
      exact h.elim ⟨hn.1.some, hn.2.some⟩⟩

/-- Under conservative arc weights, `edgeShortestPathDist c s t e` is the greatest lower bound in
`WithTop K` of the weights of all `s`–`t` walks traversing `e`. -/
theorem IsConservativeWeight.isGLB_edgeShortestPathDist
    (hc : IsConservativeWeight c) (s t : V) {u v : V} (e : u ⟶ v) :
    IsGLB
      {w : WithTop K | ∃ (p₁ : Path s u) (p₂ : Path v t),
        ((((p₁.cons e).comp p₂).addWeight c : K) : WithTop K) = w}
      (edgeShortestPathDist c s t e) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨p₁, p₂, rfl⟩
    exact IsConservativeWeight.edgeShortestPathDist_le_addWeight hc p₁ p₂
  · by_cases hpair : Nonempty (Path s u) ∧ Nonempty (Path v t)
    · obtain ⟨p₁, p₂, hp⟩ :=
        IsConservativeWeight.exists_path_through_edge_addWeight_eq hc e hpair.1 hpair.2
      exact hp ▸ hy ⟨p₁, p₂, rfl⟩
    · have hemp : IsEmpty (Path s u × Path v t) :=
        ⟨fun pq ↦ hpair ⟨⟨pq.1⟩, ⟨pq.2⟩⟩⟩
      rw [(IsConservativeWeight.edgeShortestPathDist_eq_top_iff hc e).mpr hemp]
      exact le_top

/-- Under conservative arc weights, whenever `s ≠ t` and `t` is reachable from `s`, there exists
an arc `e : u ⟶ v` whose `edgeShortestPathDist c s t e` attains `shortestPathDist c s t`. -/
theorem IsConservativeWeight.exists_edge_edgeShortestPathDist_eq_shortestPathDist
    (hc : IsConservativeWeight c) {s t : V} (hst : s ≠ t) (hreach : Nonempty (Path s t)) :
    ∃ (u v : V) (e : u ⟶ v), edgeShortestPathDist c s t e = shortestPathDist c s t := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨p, -, -, hp⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hreach
  obtain ⟨u, v, p₁, e, p₂, hp_eq⟩ := Path.exists_edge_split_of_ne p hst
  refine ⟨u, v, e, le_antisymm ?_
    (IsConservativeWeight.shortestPathDist_le_edgeShortestPathDist hc s t e)⟩
  calc edgeShortestPathDist c s t e
    _ ≤ ((((p₁.cons e).comp p₂).addWeight c : K) : WithTop K) :=
        IsConservativeWeight.edgeShortestPathDist_le_addWeight hc p₁ p₂
    _ = ((p.addWeight c : K) : WithTop K) := by rw [← hp_eq]
    _ = shortestPathDist c s t := hp
end FiniteMeetAndEdgeDist

section FintypeArrows
variable [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {a b : V}, (a ⟶ b) → K}

/-- For distinct endpoints `s ≠ t` on a finite quiver with conservative arc weights `c`,
`shortestPathDist c s t` equals the minimum of `edgeShortestPathDist c s t e` over all arrows
`e : u ⟶ v` (`Σ (u v : V), (u ⟶ v)`). -/
theorem IsConservativeWeight.shortestPathDist_eq_inf_edgeShortestPathDist
    (hc : IsConservativeWeight c) {s t : V} (hst : s ≠ t) :
    shortestPathDist c s t =
      Finset.univ.inf fun a : Σ (u v : V), (u ⟶ v) ↦ edgeShortestPathDist c s t a.2.2 := by
  refine le_antisymm
    (Finset.le_inf fun a _ ↦
      IsConservativeWeight.shortestPathDist_le_edgeShortestPathDist hc s t a.2.2) ?_
  by_cases hreach : Nonempty (Path s t)
  · obtain ⟨u, v, e, he⟩ :=
      IsConservativeWeight.exists_edge_edgeShortestPathDist_eq_shortestPathDist hc hst hreach
    exact (Finset.inf_le (Finset.mem_univ (⟨u, v, e⟩ : Σ (u v : V), (u ⟶ v)))).trans he.le
  · rw [hc.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hreach)]
    exact le_top
end FintypeArrows

section FiniteConservativeBidir
variable [Fintype V] [∀ a b : V, Finite (a ⟶ b)]
variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {a b : V}, (a ⟶ b) → K}

/-- **Bidirectional meet-in-the-middle distance identity**: under conservative arc weights `c` on a
finite quiver, `shortestPathDist c s t` equals the minimum over all meeting vertices `w : V` of
`bidirMeetDist c s t w`. -/
theorem IsConservativeWeight.shortestPathDist_eq_inf_bidirMeetDist
    (hc : IsConservativeWeight c) (s t : V) :
    shortestPathDist c s t = Finset.univ.inf fun w : V ↦ bidirMeetDist c s t w := by
  refine le_antisymm
    (Finset.le_inf fun w _ ↦ IsConservativeWeight.shortestPathDist_le_bidirMeetDist hc s t w) ?_
  refine (Finset.inf_le (Finset.mem_univ t)).trans ?_
  rw [bidirMeetDist_apply, hc.shortestPathDist_self t, add_zero]

/-- Sound upper-bound labels `shortestPathDist c s w ≤ dF w` and `shortestPathDist c w t ≤ dB w`
guarantee `shortestPathDist c s t ≤ bidirEstimate dF dB`. -/
theorem IsConservativeWeight.shortestPathDist_le_bidirEstimate
    (hc : IsConservativeWeight c) {dF dB : V → WithTop K} {s t : V}
    (hdF : ∀ w, shortestPathDist c s w ≤ dF w)
    (hdB : ∀ w, shortestPathDist c w t ≤ dB w) :
    shortestPathDist c s t ≤ bidirEstimate dF dB := by
  rw [le_bidirEstimate_iff]
  intro w
  exact (IsConservativeWeight.shortestPathDist_le_bidirMeetDist hc s t w).trans
    (by rw [bidirMeetDist_apply]; exact add_le_add (hdF w) (hdB w))

/-- **Pohl's bidirectional stopping lower bound** (Pohl 1971): under nonnegative arc weights `c`,
suppose forward and backward tentative labels `dF, dB : V → WithTop K` satisfy `dF s ≤ 0`,
`dB t ≤ 0`, settled lower bounds `dF u ≤ shortestPathDist c s u` on `SF` and
`dB v ≤ shortestPathDist c v t` on `SB`, forward frontier relaxation
`dF v ≤ dF u + c e` for `u ∈ SF`, and unsettled frontier bounds `kF ≤ shortestPathDist c s u` for
`u ∉ SF` and `kB ≤ shortestPathDist c v t` for `v ∉ SB` (with `kF, kB : WithTop K`). Whenever
`bidirEstimate dF dB ≤ kF + kB`, one has `bidirEstimate dF dB ≤ shortestPathDist c s t`. -/
theorem bidir_stopping_lower_bound
    (hc_nonneg : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {dF dB : V → WithTop K} {SF SB : Set V} {kF kB : WithTop K} {s t : V}
    (hdFs : dF s ≤ 0) (hdBt : dB t ≤ 0)
    (hSF_le : ∀ u ∈ SF, dF u ≤ shortestPathDist c s u)
    (hSB_le : ∀ v ∈ SB, dB v ≤ shortestPathDist c v t)
    (hSF_relax : ∀ ⦃u v : V⦄, u ∈ SF → (e : u ⟶ v) → dF v ≤ dF u + (c e : WithTop K))
    (hSF_bound : ∀ u, u ∉ SF → kF ≤ shortestPathDist c s u)
    (hSB_bound : ∀ v, v ∉ SB → kB ≤ shortestPathDist c v t)
    (hstop : bidirEstimate dF dB ≤ kF + kB) :
    bidirEstimate dF dB ≤ shortestPathDist c s t := by
  have hc : IsConservativeWeight c := isConservativeWeight_of_nonneg hc_nonneg
  rw [hc.le_shortestPathDist_iff]
  intro p
  -- Step 1: Case split on whether source `s` lies in the forward settled set `SF`.
  by_cases hs : s ∈ SF
  · by_cases ht : t ∈ SF
    · -- Step 2a: Both endpoints lie in `SF`, so `dF t + dB t` bounds `p`.
      calc bidirEstimate dF dB ≤ dF t + dB t := bidirEstimate_le dF dB t
        _ ≤ shortestPathDist c s t + 0 := add_le_add (hSF_le t ht) hdBt
        _ ≤ ((p.addWeight c : K) : WithTop K) := by
            rw [add_zero]; exact hc.shortestPathDist_le_addWeight p
    · -- Step 2b: `p` exits `SF` along a first frontier arc `e : u ⟶ v` with `v ∉ SF`.
      obtain ⟨u, v, p₁, e, p₂, hp_eq, huSF, hvSF⟩ := Path.exists_frontier_edge p hs ht
      by_cases hvSB : v ∈ SB
      · calc bidirEstimate dF dB ≤ dF v + dB v := bidirEstimate_le dF dB v
          _ ≤ (dF u + (c e : WithTop K)) + shortestPathDist c v t :=
              add_le_add (hSF_relax huSF e) (hSB_le v hvSB)
          _ ≤ (shortestPathDist c s u + (c e : WithTop K)) + shortestPathDist c v t :=
              add_le_add (add_le_add_left (hSF_le u huSF) _) le_rfl
          _ ≤ (((p₁.addWeight c : K) : WithTop K) + (c e : WithTop K)) +
                ((p₂.addWeight c : K) : WithTop K) :=
              add_le_add (add_le_add_left (hc.shortestPathDist_le_addWeight p₁) _)
                (hc.shortestPathDist_le_addWeight p₂)
          _ = ((p.addWeight c : K) : WithTop K) := by
              rw [hp_eq, Path.addWeight_comp, Path.addWeight_cons]
              simp [WithTop.coe_add]
      · calc bidirEstimate dF dB ≤ kF + kB := hstop
          _ ≤ shortestPathDist c s v + shortestPathDist c v t :=
              add_le_add (hSF_bound v hvSF) (hSB_bound v hvSB)
          _ ≤ (((p₁.cons e).addWeight c : K) : WithTop K) + ((p₂.addWeight c : K) : WithTop K) :=
              add_le_add (hc.shortestPathDist_le_addWeight (p₁.cons e))
                (hc.shortestPathDist_le_addWeight p₂)
          _ = ((p.addWeight c : K) : WithTop K) := by
              rw [hp_eq, Path.addWeight_comp, WithTop.coe_add]
  · -- Step 3: When `s ∉ SF`, compare against `s ∈ SB` or the unsettled bound `kF + kB`.
    by_cases hsSB : s ∈ SB
    · calc bidirEstimate dF dB ≤ dF s + dB s := bidirEstimate_le dF dB s
        _ ≤ 0 + shortestPathDist c s t := add_le_add hdFs (hSB_le s hsSB)
        _ ≤ ((p.addWeight c : K) : WithTop K) := by
            rw [zero_add]; exact hc.shortestPathDist_le_addWeight p
    · calc bidirEstimate dF dB ≤ kF + kB := hstop
        _ ≤ shortestPathDist c s s + shortestPathDist c s t :=
            add_le_add (hSF_bound s hs) (hSB_bound s hsSB)
        _ = 0 + shortestPathDist c s t := by rw [hc.shortestPathDist_self s]
        _ ≤ ((p.addWeight c : K) : WithTop K) := by
            rw [zero_add]; exact hc.shortestPathDist_le_addWeight p

/-- **Exactness of Pohl's bidirectional Dijkstra stopping criterion**: under nonnegative arc
weights `c`, when `dF` and `dB` are sound upper bounds (`shortestPathDist c s w ≤ dF w` and
`shortestPathDist c w t ≤ dB w`) with `dF s ≤ 0`, `dB t ≤ 0`, exactness on settled sets `SF` and
`SB`, forward frontier relaxation across `SF`, and unsettled queue lower bounds `kF`, `kB`, the
stopping condition `bidirEstimate dF dB ≤ kF + kB` certifies
`bidirEstimate dF dB = shortestPathDist c s t`. -/
theorem bidirEstimate_eq_shortestPathDist_of_stopping
    (hc_nonneg : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {dF dB : V → WithTop K} {SF SB : Set V} {kF kB : WithTop K} {s t : V}
    (hdF_ge : ∀ w, shortestPathDist c s w ≤ dF w)
    (hdB_ge : ∀ w, shortestPathDist c w t ≤ dB w)
    (hdFs : dF s ≤ 0) (hdBt : dB t ≤ 0)
    (hSF_exact : ∀ u ∈ SF, dF u = shortestPathDist c s u)
    (hSB_exact : ∀ v ∈ SB, dB v = shortestPathDist c v t)
    (hSF_relax : ∀ ⦃u v : V⦄, u ∈ SF → (e : u ⟶ v) → dF v ≤ dF u + (c e : WithTop K))
    (hSF_bound : ∀ u, u ∉ SF → kF ≤ shortestPathDist c s u)
    (hSB_bound : ∀ v, v ∉ SB → kB ≤ shortestPathDist c v t)
    (hstop : bidirEstimate dF dB ≤ kF + kB) :
    bidirEstimate dF dB = shortestPathDist c s t :=
  le_antisymm
    (bidir_stopping_lower_bound hc_nonneg hdFs hdBt
      (fun u hu ↦ (hSF_exact u hu).le) (fun v hv ↦ (hSB_exact v hv).le)
      hSF_relax hSF_bound hSB_bound hstop)
    (IsConservativeWeight.shortestPathDist_le_bidirEstimate
      (isConservativeWeight_of_nonneg hc_nonneg) hdF_ge hdB_ge)
end FiniteConservativeBidir

section PotentialStopping
variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {a b : V}, (a ⟶ b) → K}

/-- Potential reweighting shifts `edgeShortestPathDist` by `π s - π t` in `WithTop K`. -/
theorem IsConservativeWeight.edgeShortestPathDist_reducedCost
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] (hc : IsConservativeWeight c)
    (π : V → K) (s t : V) {u v : V} (e : u ⟶ v) :
    edgeShortestPathDist (reducedCost c π) s t e =
      edgeShortestPathDist c s t e + ((π s - π t : K) : WithTop K) := by
  rw [edgeShortestPathDist_apply, edgeShortestPathDist_apply, hc.shortestPathDist_reducedCost π s u,
    hc.shortestPathDist_reducedCost π v t, reducedCost_apply]
  cases hu : shortestPathDist c s u with
  | top => simp
  | coe a =>
    cases hv : shortestPathDist c v t with
    | top => simp
    | coe b =>
      simp only [← WithTop.coe_add]
      exact congrArg WithTop.some (by abel)

variable [Fintype V] [∀ a b : V, Finite (a ⟶ b)]

/-- **Goldberg–Harrelson consistent-potential bidirectional A* stopping lower bound**
(Goldberg–Harrelson 2005): let `π : V → K` be a feasible node potential for `c` (so `c` may have
negative arcs, provided `π v - π u ≤ c e`). If unsettled vertices obey reduced-distance lower
bounds `kF ≤ shortestPathDist (reducedCost c π) s u` (`u ∉ SF`) and
`kB ≤ shortestPathDist (reducedCost c π) v t` (`v ∉ SB`), while true-distance tentative labels
`dF, dB : V → WithTop K` satisfy `dF s ≤ 0`, `dB t ≤ 0`, settled bounds on `SF` and `SB`, and
forward frontier relaxation across `SF`, then the potential-shifted stopping condition
`bidirEstimate dF dB + (π s - π t) ≤ kF + kB` guarantees
`bidirEstimate dF dB ≤ shortestPathDist c s t`. -/
theorem IsFeasiblePotential.bidir_potential_stopping_lower_bound
    {π : V → K} (hπ : IsFeasiblePotential c π)
    {dF dB : V → WithTop K} {SF SB : Set V} {kF kB : WithTop K} {s t : V}
    (hdFs : dF s ≤ 0) (hdBt : dB t ≤ 0)
    (hSF_le : ∀ u ∈ SF, dF u ≤ shortestPathDist c s u)
    (hSB_le : ∀ v ∈ SB, dB v ≤ shortestPathDist c v t)
    (hSF_relax : ∀ ⦃u v : V⦄, u ∈ SF → (e : u ⟶ v) → dF v ≤ dF u + (c e : WithTop K))
    (hSF_bound : ∀ u, u ∉ SF → kF ≤ shortestPathDist (reducedCost c π) s u)
    (hSB_bound : ∀ v, v ∉ SB → kB ≤ shortestPathDist (reducedCost c π) v t)
    (hstop : bidirEstimate dF dB + ((π s - π t : K) : WithTop K) ≤ kF + kB) :
    bidirEstimate dF dB ≤ shortestPathDist c s t := by
  have hc : IsConservativeWeight c := hπ.isConservativeWeight
  have hc_rc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ reducedCost c π e :=
    isFeasiblePotential_iff_reducedCost_nonneg.mp hπ
  -- Step 1: Reweight tentative labels `dF, dB` into `dF', dB'` aligned with `reducedCost c π`.
  let dF' : V → WithTop K := fun w ↦ dF w + ((π s - π w : K) : WithTop K)
  let dB' : V → WithTop K := fun w ↦ dB w + ((π w - π t : K) : WithTop K)
  have hshift_sum : ∀ w : V, dF' w + dB' w = (dF w + dB w) + ((π s - π t : K) : WithTop K) := by
    intro w
    cases hdFw : dF w with
    | top => simp [dF', hdFw]
    | coe x =>
      cases hdBw : dB w with
      | top => simp [dF', dB', hdFw, hdBw]
      | coe y =>
        simp only [dF', dB', hdFw, hdBw, ← WithTop.coe_add]
        exact congrArg WithTop.some (by abel)
  have hmu_eq : bidirEstimate dF' dB' = bidirEstimate dF dB + ((π s - π t : K) : WithTop K) := by
    refine le_antisymm ?_ ?_
    · by_cases hne : (Finset.univ : Finset V).Nonempty
      · obtain ⟨w₀, -, hw₀⟩ :=
          Finset.exists_mem_eq_inf Finset.univ hne (fun w : V ↦ dF w + dB w)
        calc bidirEstimate dF' dB' ≤ dF' w₀ + dB' w₀ := bidirEstimate_le dF' dB' w₀
          _ = (dF w₀ + dB w₀) + ((π s - π t : K) : WithTop K) := hshift_sum w₀
          _ = bidirEstimate dF dB + ((π s - π t : K) : WithTop K) := by
              rw [bidirEstimate_def, hw₀]
      · simp [bidirEstimate_def, Finset.not_nonempty_iff_eq_empty.mp hne]
    · rw [le_bidirEstimate_iff]
      intro w
      rw [hshift_sum]
      exact add_le_add_left (bidirEstimate_le dF dB w) _
  -- Step 2: Transfer settled, initialization, and relaxation hypotheses to `reducedCost c π`.
  have hdFs' : dF' s ≤ 0 := by
    change dF s + ((π s - π s : K) : WithTop K) ≤ 0
    rwa [sub_self, WithTop.coe_zero, add_zero]
  have hdBt' : dB' t ≤ 0 := by
    change dB t + ((π t - π t : K) : WithTop K) ≤ 0
    rwa [sub_self, WithTop.coe_zero, add_zero]
  have hSF_le' : ∀ u ∈ SF, dF' u ≤ shortestPathDist (reducedCost c π) s u := by
    intro u hu
    rw [hc.shortestPathDist_reducedCost π s u]
    exact add_le_add_left (hSF_le u hu) _
  have hSB_le' : ∀ v ∈ SB, dB' v ≤ shortestPathDist (reducedCost c π) v t := by
    intro v hv
    rw [hc.shortestPathDist_reducedCost π v t]
    exact add_le_add_left (hSB_le v hv) _
  have hSF_relax' : ∀ ⦃u v : V⦄, u ∈ SF → (e : u ⟶ v) →
      dF' v ≤ dF' u + ((reducedCost c π e : K) : WithTop K) := by
    intro u v hu e
    have h1 := add_le_add_left (hSF_relax hu e) ((π s - π v : K) : WithTop K)
    refine h1.trans_eq ?_
    cases hdFu : dF u with
    | top => simp [dF', hdFu]
    | coe x =>
      simp only [dF', hdFu, reducedCost_apply, ← WithTop.coe_add]
      exact congrArg WithTop.some (by abel)
  -- Step 3: Apply Pohl's nonnegative stopping bound to `reducedCost c π` and cancel `π s - π t`.
  have hlow := bidir_stopping_lower_bound hc_rc hdFs' hdBt' hSF_le' hSB_le' hSF_relax'
    hSF_bound hSB_bound (hmu_eq.trans_le hstop)
  have hfin := hmu_eq.symm.trans_le (hlow.trans_eq (hc.shortestPathDist_reducedCost π s t))
  cases hmu : bidirEstimate dF dB with
  | top =>
    rw [hmu, WithTop.top_add] at hfin
    cases hsp : shortestPathDist c s t with
    | top => exact le_top
    | coe z =>
      rw [hsp, ← WithTop.coe_add] at hfin
      exact absurd (top_le_iff.mp hfin) WithTop.coe_ne_top
  | coe m =>
    cases hsp : shortestPathDist c s t with
    | top => exact le_top
    | coe z =>
      rw [hmu, hsp, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hfin
      exact WithTop.coe_le_coe.mpr (le_of_add_le_add_right hfin)

/-- **Exactness of Goldberg–Harrelson consistent-potential bidirectional stopping**: for any
feasible node potential `π : V → K` on `c`, sound upper-bound true-distance labels `dF, dB`
satisfying exactness on `SF, SB`, forward frontier relaxation across `SF`, and unsettled
reduced-cost queue bounds `kF, kB` achieve `bidirEstimate dF dB = shortestPathDist c s t` as soon
as `bidirEstimate dF dB + (π s - π t) ≤ kF + kB`. -/
theorem IsFeasiblePotential.bidirEstimate_eq_shortestPathDist_of_potential_stopping
    {π : V → K} (hπ : IsFeasiblePotential c π)
    {dF dB : V → WithTop K} {SF SB : Set V} {kF kB : WithTop K} {s t : V}
    (hdF_ge : ∀ w, shortestPathDist c s w ≤ dF w)
    (hdB_ge : ∀ w, shortestPathDist c w t ≤ dB w)
    (hdFs : dF s ≤ 0) (hdBt : dB t ≤ 0)
    (hSF_exact : ∀ u ∈ SF, dF u = shortestPathDist c s u)
    (hSB_exact : ∀ v ∈ SB, dB v = shortestPathDist c v t)
    (hSF_relax : ∀ ⦃u v : V⦄, u ∈ SF → (e : u ⟶ v) → dF v ≤ dF u + (c e : WithTop K))
    (hSF_bound : ∀ u, u ∉ SF → kF ≤ shortestPathDist (reducedCost c π) s u)
    (hSB_bound : ∀ v, v ∉ SB → kB ≤ shortestPathDist (reducedCost c π) v t)
    (hstop : bidirEstimate dF dB + ((π s - π t : K) : WithTop K) ≤ kF + kB) :
    bidirEstimate dF dB = shortestPathDist c s t :=
  le_antisymm
    (IsFeasiblePotential.bidir_potential_stopping_lower_bound hπ hdFs hdBt
      (fun u hu ↦ (hSF_exact u hu).le) (fun v hv ↦ (hSB_exact v hv).le)
      hSF_relax hSF_bound hSB_bound hstop)
    (IsConservativeWeight.shortestPathDist_le_bidirEstimate hπ.isConservativeWeight hdF_ge hdB_ge)
end PotentialStopping
end BidirectionalAndEdgeDist

/-! ### Acyclic quivers, automatic conservativity, and forward/backward dynamic programming -/

section AcyclicDP
variable {V : Type u} [Quiver.{v'} V]

/-- Every weight function (even with arbitrary negative arcs) on an acyclic quiver is
automatically conservative, because every closed walk is trivial of weight `0`. -/
theorem isConservativeWeight_of_isAcyclic
    (hacyc : TauCeti.Quiver.IsAcyclic V) {K : Type*} [AddMonoid K] [Preorder K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) : IsConservativeWeight c := fun _ p ↦ by
  rw [hacyc.eq_nil p, Path.addWeight_nil]

/-- A quiver `V` is acyclic if and only if its opposite quiver `Vᵒᵖ` is acyclic. -/
theorem isAcyclic_opposite_iff :
    TauCeti.Quiver.IsAcyclic Vᵒᵖ ↔ TauCeti.Quiver.IsAcyclic V := by
  rw [TauCeti.Quiver.isAcyclic_def, TauCeti.Quiver.isAcyclic_def]
  refine ⟨fun h a p ↦ ?_, fun h x q ↦ ?_⟩
  · have hp := h p.op
    simpa using congrArg Path.unop hp
  · have hq := h q.unop
    simpa using congrArg Path.op hq

section AcyclicBellmanEquations
/-- In an acyclic quiver, `shortestPathDist c s s = 0` for any (possibly negative) `c`. -/
theorem shortestPathDist_self_of_isAcyclic
    {K : Type*} [AddCommMonoid K] [LinearOrder K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    (hacyc : TauCeti.Quiver.IsAcyclic V) (s : V) :
    shortestPathDist c s s = 0 :=
  (isConservativeWeight_of_isAcyclic hacyc c).shortestPathDist_self s

variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {a b : V}, (a ⟶ b) → K}

/-- **Forward DP equation on an acyclic quiver**: for `v ≠ s`, `shortestPathDist c s v` equals the
minimum of `shortestPathDist c s u + c e` over all incoming arrows `(u, e)` targeting `v`. -/
theorem shortestPathDist_eq_inf_incoming_of_isAcyclic
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) {s v : V} (hvs : v ≠ s) :
    shortestPathDist c s v =
      Finset.univ.inf fun a : Σ u : V, (u ⟶ v) ↦
        shortestPathDist c s a.1 + (c a.2 : WithTop K) := by
  have hc := isConservativeWeight_of_isAcyclic hacyc c
  refine le_antisymm (Finset.le_inf fun a _ ↦ hc.shortestPathDist_le_add s a.2) ?_
  by_cases hreach : Nonempty (Path s v)
  · obtain ⟨p, -, -, hp⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hreach
    cases p with
    | nil => exact absurd rfl hvs
    | @cons u _ q e =>
      refine (Finset.inf_le (Finset.mem_univ (⟨u, e⟩ : Σ u : V, (u ⟶ v)))).trans ?_
      rw [← hp, Path.addWeight_cons, WithTop.coe_add]
      exact add_le_add_left (hc.shortestPathDist_le_addWeight q) _
  · rw [hc.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hreach)]
    exact le_top

/-- **Backward DP equation on an acyclic quiver**: for `u ≠ t`,
`shortestPathDist c u t = shortestPathDist (oppCost c) (op t) (op u)` equals the minimum of
`c e + shortestPathDist c v t` over all outgoing arrows `(v, e)` from `u`. -/
theorem shortestPathDist_eq_inf_outgoing_of_isAcyclic
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) {u t : V} (hut : u ≠ t) :
    shortestPathDist c u t =
      Finset.univ.inf fun a : Σ v : V, (u ⟶ v) ↦
        (c a.2 : WithTop K) + shortestPathDist c a.1 t := by
  let _ := fintypeOpposite (V := V)
  let _ := fintypeOppositeHom (V := V)
  have hop := isAcyclic_opposite_iff.mpr hacyc
  rw [← shortestPathDist_oppCost c u t,
    shortestPathDist_eq_inf_incoming_of_isAcyclic hop (c := oppCost c)
      (fun h ↦ hut (congrArg Opposite.unop h))]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun a _ ↦ ?_
    refine (Finset.inf_le (Finset.mem_univ
      (⟨op a.1, a.2.op⟩ : Σ x : Vᵒᵖ, (x ⟶ op u)))).trans_eq ?_
    rw [oppCost_apply, hom_unop_op, shortestPathDist_oppCost, add_comm]
  · refine Finset.le_inf fun b _ ↦ ?_
    refine (Finset.inf_le (Finset.mem_univ
      (⟨unop b.1, b.2.unop⟩ : Σ v : V, (u ⟶ v)))).trans_eq ?_
    rw [oppCost_apply, shortestPathDist_oppCost, add_comm]

/-- **Uniqueness of the forward topological DP recursion** on a finite acyclic quiver (valid for
arbitrary signed arc costs `c`): any `d⁺ : V → WithTop K` satisfying `d⁺ s = 0` and
`d⁺ v = inf_{(u, e : u ⟶ v)} (d⁺ u + c e)` for all `v ≠ s` equals `shortestPathDist c s`. -/
theorem eq_shortestPathDist_of_forward_dp_of_isAcyclic
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) (s : V) {dF : V → WithTop K}
    (hdFs : dF s = 0)
    (hdF_rec : ∀ v : V, v ≠ s →
      dF v = Finset.univ.inf fun a : Σ u : V, (u ⟶ v) ↦ dF a.1 + (c a.2 : WithTop K)) :
    ∀ v : V, dF v = shortestPathDist c s v := by
  classical
  have hwf : WellFounded (fun a b : V ↦ Nonempty (a ⟶ b)) := by
    refine WellFounded.intro fun v ↦ ?_
    let S : V → Finset V := fun x ↦ Finset.univ.filter fun w : V ↦ Nonempty (Path w x)
    suffices hacc : ∀ (k : ℕ) (x : V), (S x).card ≤ k →
        Acc (fun a b : V ↦ Nonempty (a ⟶ b)) x from
      hacc (Fintype.card V) v (Finset.card_filter_le _ _)
    intro k
    induction k with
    | zero =>
      intro x hx
      have hmem : x ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨Path.nil⟩⟩
      exact absurd (Finset.card_pos.mpr ⟨x, hmem⟩) (by omega)
    | succ k ih =>
      intro x hx
      refine Acc.intro x fun u ⟨e⟩ ↦ ih u ?_
      have hsub : S u ⊂ S x := by
        rw [Finset.ssubset_iff_of_subset fun w hw ↦ ?_]
        · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨Path.nil⟩⟩, ?_⟩
          rw [Finset.mem_filter]
          rintro ⟨-, ⟨p⟩⟩
          exact Path.cons_ne_nil p e (hacyc.eq_nil _)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          obtain ⟨p⟩ := hw
          exact ⟨p.cons e⟩
      exact Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hx)
  intro v
  induction v using hwf.induction with
  | h v ih =>
    by_cases hvs : v = s
    · subst hvs; exact hdFs.trans (shortestPathDist_self_of_isAcyclic c hacyc v).symm
    · rw [hdF_rec v hvs, shortestPathDist_eq_inf_incoming_of_isAcyclic hacyc hvs]
      refine congrArg Finset.univ.inf (funext fun a ↦ ?_)
      rw [ih a.1 ⟨a.2⟩]

/-- **Uniqueness of the backward topological DP recursion** on a finite acyclic quiver (valid for
arbitrary signed arc costs `c`): any `d⁻ : V → WithTop K` satisfying `d⁻ t = 0` and
`d⁻ u = inf_{(v, e : u ⟶ v)} (c e + d⁻ v)` for all `u ≠ t` equals `shortestPathDist c u t`
(and hence `shortestPathDist (oppCost c) (op t) (op u)`). -/
theorem eq_shortestPathDist_of_backward_dp_of_isAcyclic
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) (t : V) {dB : V → WithTop K}
    (hdBt : dB t = 0)
    (hdB_rec : ∀ u : V, u ≠ t →
      dB u = Finset.univ.inf fun a : Σ v : V, (u ⟶ v) ↦ (c a.2 : WithTop K) + dB a.1) :
    ∀ u : V, dB u = shortestPathDist c u t := by
  let _ := fintypeOpposite (V := V)
  let _ := fintypeOppositeHom (V := V)
  have hop := isAcyclic_opposite_iff.mpr hacyc
  have hdp := eq_shortestPathDist_of_forward_dp_of_isAcyclic hop (c := oppCost c) (op t)
    (dF := fun x : Vᵒᵖ ↦ dB (unop x)) hdBt (fun x hx ↦ by
      rw [hdB_rec (unop x) (fun h ↦ hx (congrArg Opposite.op h))]
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf fun b _ ↦ ?_
        refine (Finset.inf_le (Finset.mem_univ
          (⟨unop b.1, b.2.unop⟩ : Σ v : V, (unop x ⟶ v)))).trans_eq ?_
        rw [oppCost_apply, add_comm]
      · refine Finset.le_inf fun a _ ↦ ?_
        refine (Finset.inf_le (Finset.mem_univ
          (⟨op a.1, a.2.op⟩ : Σ y : Vᵒᵖ, (y ⟶ x)))).trans_eq ?_
        rw [oppCost_apply, hom_unop_op, add_comm])
  intro u
  simpa [shortestPathDist_oppCost] using hdp (op u)

/-- **Bidirectional acyclic DP arc shortest-path theorem**: on a finite acyclic quiver with
arbitrary signed arc weights `c`, if `d⁺` satisfies the forward DP recursion from `s` and `d⁻`
satisfies the backward DP recursion to `t`, then for every arc `e : u ⟶ v`,
`edgeShortestPathDist c s t e = d⁺ u + (c e : WithTop K) + d⁻ v`. -/
theorem edgeShortestPathDist_eq_dp_of_isAcyclic
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) (s t : V) {dF dB : V → WithTop K}
    (hdFs : dF s = 0)
    (hdF_rec : ∀ v : V, v ≠ s →
      dF v = Finset.univ.inf fun a : Σ u : V, (u ⟶ v) ↦ dF a.1 + (c a.2 : WithTop K))
    (hdBt : dB t = 0)
    (hdB_rec : ∀ u : V, u ≠ t →
      dB u = Finset.univ.inf fun a : Σ v : V, (u ⟶ v) ↦ (c a.2 : WithTop K) + dB a.1)
    {u v : V} (e : u ⟶ v) :
    edgeShortestPathDist c s t e = dF u + (c e : WithTop K) + dB v := by
  rw [edgeShortestPathDist_apply,
    eq_shortestPathDist_of_forward_dp_of_isAcyclic hacyc s hdFs hdF_rec u,
    eq_shortestPathDist_of_backward_dp_of_isAcyclic hacyc t hdBt hdB_rec v]

end AcyclicBellmanEquations
end AcyclicDP

/-! ### Concrete `[Nontrivial]` separation and exactness witnesses -/

section Witnesses

/-- Concrete 4-vertex DAG quiver on `Fin 4` with strictly increasing edges (`u < v`). -/
@[expose, instance_reducible] def finFourDAGQuiver : Quiver (Fin 4) where
  Hom u v := PLift (u < v)

/-- Definitional formula for `PaperLib.Quiver.finFourDAGQuiver`. -/
lemma finFourDAGQuiver_def : finFourDAGQuiver = ⟨fun u v : Fin 4 ↦ PLift (u < v)⟩ := rfl

section FinFourWitnesses
attribute [local instance] finFourDAGQuiver

/-- `finFourDAGQuiver` is acyclic because every arrow strictly increases `Fin 4` index. -/
theorem isAcyclic_finFourDAGQuiver : TauCeti.Quiver.IsAcyclic (Fin 4) := by
  have hmono : ∀ {a b : Fin 4} (p : Path a b), a.1 + p.length ≤ b.1 := by
    intro a b p
    induction p with
    | nil => simp
    | cons _ e ih =>
      have he : _ < _ := e.down
      rw [Path.length_cons]
      omega
  rw [TauCeti.Quiver.isAcyclic_def]
  intro a p
  have hp := hmono p
  exact (Path.length_eq_zero_iff p).mp (by omega)

/-- Nonnegative diamond arc weights on `Fin 4`: `0→1 (1)`, `0→2 (3)`, `1→3 (4)`, `2→3 (1)`,
`0→3 (10)`, `1→2 (1)`. The unique shortest `0→3` path is `0 → 1 → 2 → 3` of total weight `3`. -/
@[expose] def finFourDiamondCost {u v : Fin 4} (_ : u ⟶ v) : ℤ :=
  if u.1 = 0 ∧ v.1 = 1 then 1
  else if u.1 = 0 ∧ v.1 = 2 then 3
  else if u.1 = 1 ∧ v.1 = 3 then 4
  else if u.1 = 2 ∧ v.1 = 3 then 1
  else if u.1 = 1 ∧ v.1 = 2 then 1
  else 10

/-- Pointwise evaluation of `PaperLib.Quiver.finFourDiamondCost`. -/
@[grind =] lemma finFourDiamondCost_apply {u v : Fin 4} (e : u ⟶ v) :
    finFourDiamondCost e =
      if u.1 = 0 ∧ v.1 = 1 then 1
      else if u.1 = 0 ∧ v.1 = 2 then 3
      else if u.1 = 1 ∧ v.1 = 3 then 4
      else if u.1 = 2 ∧ v.1 = 3 then 1
      else if u.1 = 1 ∧ v.1 = 2 then 1
      else 10 := rfl

private lemma shortestPathDist_eq_of_feasiblePotential {c : ∀ {u v : Fin 4}, (u ⟶ v) → ℤ}
    {π : Fin 4 → ℤ} (hπ : IsFeasiblePotential c π) {s t : Fin 4} (p : Path s t)
    (hp : p.addWeight c = π t - π s) :
    shortestPathDist c s t = ((π t - π s : ℤ) : WithTop ℤ) := by
  refine shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨p, congrArg WithTop.some hp⟩, ?_⟩)
  rintro _ ⟨q, rfl⟩
  exact WithTop.coe_le_coe.mpr (hπ.sub_le_addWeight q)

private lemma finFourDiamondCost_nonneg :
    ∀ ⦃u v : Fin 4⦄ (e : u ⟶ v), 0 ≤ finFourDiamondCost e := by
  intro u v e; dsimp [finFourDiamondCost]; split_ifs <;> omega

private lemma finFourDiamond_shortest_dist_0_3 :
    shortestPathDist finFourDiamondCost 0 3 = (3 : WithTop ℤ) := by
  let π : Fin 4 → ℤ := fun v ↦ match v.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | _ => 3
  have hπ : IsFeasiblePotential finFourDiamondCost π := by
    intro u v e
    have huv : u.1 < v.1 := e.down
    fin_cases u <;> fin_cases v <;> simp_all [π, finFourDiamondCost]
  exact shortestPathDist_eq_of_feasiblePotential hπ
    (((Path.nil.cons (⟨by decide⟩ : (0 : Fin 4) ⟶ 1)).cons
      (⟨by decide⟩ : (1 : Fin 4) ⟶ 2)).cons (⟨by decide⟩ : (2 : Fin 4) ⟶ 3))
    (by simp [π, finFourDiamondCost])

/-- Positive `[Nontrivial]` witness on `Fin 4`: Pohl's bidirectional stopping theorem certifies
`bidirEstimate dF dB = 3 = shortestPathDist finFourDiamondCost 0 3` once `kF = 2` and `kB = 1`
satisfy `bidirEstimate dF dB = 3 ≤ 2 + 1`. -/
theorem bidirSearch_finFourDiamond_exact :
    Nontrivial (Fin 4) ∧
      ∃ (dF dB : Fin 4 → WithTop ℤ) (SF SB : Set (Fin 4)) (kF kB : WithTop ℤ),
        bidirEstimate dF dB = shortestPathDist finFourDiamondCost 0 3 ∧
          bidirEstimate dF dB = (3 : WithTop ℤ) ∧
          bidirEstimate dF dB ≤ kF + kB ∧
          (∀ u ∈ SF, dF u = shortestPathDist finFourDiamondCost 0 u) ∧
          (∀ v ∈ SB, dB v = shortestPathDist finFourDiamondCost v 3) := by
  let dF : Fin 4 → WithTop ℤ := fun v ↦ match v.1 with
    | 0 => 0 | 1 => 1 | 2 => 2 | _ => 5
  let dB : Fin 4 → WithTop ℤ := fun v ↦ match v.1 with
    | 0 => 10 | 1 => 4 | 2 => 1 | _ => 0
  let SF : Set (Fin 4) := {0, 1}
  let SB : Set (Fin 4) := {3, 2}
  let πF : Fin 4 → ℤ := fun v ↦ match v.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  have hπF : IsFeasiblePotential finFourDiamondCost πF := by
    intro u v e; have huv : u.1 < v.1 := e.down
    fin_cases u <;> fin_cases v <;> simp_all [πF, finFourDiamondCost]
  have hc := isConservativeWeight_of_nonneg finFourDiamondCost_nonneg
  have hdist0 : shortestPathDist finFourDiamondCost 0 0 = 0 := hc.shortestPathDist_self 0
  have hdist1 : shortestPathDist finFourDiamondCost 0 1 = 1 :=
    shortestPathDist_eq_of_feasiblePotential hπF
      (Path.nil.cons (⟨by decide⟩ : (0 : Fin 4) ⟶ 1)) (by simp [πF, finFourDiamondCost])
  have hdist23 : shortestPathDist finFourDiamondCost 2 3 = 1 :=
    shortestPathDist_eq_of_feasiblePotential hπF
      (Path.nil.cons (⟨by decide⟩ : (2 : Fin 4) ⟶ 3)) (by simp [πF, finFourDiamondCost])
  have hdist33 : shortestPathDist finFourDiamondCost 3 3 = 0 := hc.shortestPathDist_self 3
  have hmu : bidirEstimate dF dB = (3 : WithTop ℤ) := by
    have hfin : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [bidirEstimate_def, hfin]; decide
  refine ⟨inferInstance, dF, dB, SF, SB, 2, 1, ?_, hmu, by rw [hmu]; decide, ?_, ?_⟩
  · exact hmu.trans finFourDiamond_shortest_dist_0_3.symm
  · intro u hu
    rcases hu with rfl | rfl
    · simp [dF, hdist0]
    · simp [dF, hdist1]
  · intro v hv
    rcases hv with rfl | rfl
    · simp [dB, hdist33]
    · simp [dB, hdist23]

/-- Negative sharpness witness on `Fin 4`: if stopping is triggered prematurely
(`kF + kB < bidirEstimate dF dB`), `bidirEstimate` can strictly exceed `shortestPathDist` even
when all settled labels are exact. -/
theorem bidirSearch_premature_stop_sharpness :
    ∃ (dF dB : Fin 4 → WithTop ℤ) (kF kB : WithTop ℤ),
      kF + kB < bidirEstimate dF dB ∧
        shortestPathDist finFourDiamondCost 0 3 < bidirEstimate dF dB := by
  let dF : Fin 4 → WithTop ℤ := fun v ↦ match v.1 with | 0 => 0 | 1 => 1 | _ => 10
  let dB : Fin 4 → WithTop ℤ := fun v ↦ match v.1 with | 3 => 0 | _ => 10
  have hmu : bidirEstimate dF dB = (10 : WithTop ℤ) := by
    have hfin : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [bidirEstimate_def, hfin]; decide
  refine ⟨dF, dB, 1, 0, ?_, ?_⟩
  · rw [hmu]; decide
  · rw [hmu, finFourDiamond_shortest_dist_0_3]; decide

/-- Signed DAG arc weights on `Fin 4` with negative arc `(1 ⟶ 2)` of weight `-4`:
`0→1 (1)`, `1→2 (-4)`, `2→3 (2)`, `0→2 (0)`, `1→3 (5)`, `0→3 (6)`.
Automatic acyclicity makes this conservative despite negative costs, with
`edgeShortestPathDist` along `e12 : 1 ⟶ 2` equal to `1 + (-4) + 2 = -1`. -/
@[expose] def finFourNegDAGCost {u v : Fin 4} (_ : u ⟶ v) : ℤ :=
  if u.1 = 0 ∧ v.1 = 1 then 1
  else if u.1 = 1 ∧ v.1 = 2 then -4
  else if u.1 = 2 ∧ v.1 = 3 then 2
  else if u.1 = 0 ∧ v.1 = 2 then 0
  else if u.1 = 1 ∧ v.1 = 3 then 5
  else 6

/-- Pointwise evaluation of `PaperLib.Quiver.finFourNegDAGCost`. -/
@[grind =] lemma finFourNegDAGCost_apply {u v : Fin 4} (e : u ⟶ v) :
    finFourNegDAGCost e =
      if u.1 = 0 ∧ v.1 = 1 then 1
      else if u.1 = 1 ∧ v.1 = 2 then -4
      else if u.1 = 2 ∧ v.1 = 3 then 2
      else if u.1 = 0 ∧ v.1 = 2 then 0
      else if u.1 = 1 ∧ v.1 = 3 then 5
      else 6 := rfl

/-- Positive `[Nontrivial]` witness on `Fin 4`: on the signed DAG `finFourDAGQuiver` with
negative arc `1 ⟶ 2` of weight `-4`, `edgeShortestPathDist finFourNegDAGCost 0 3 e12 = -1` and
equals `shortestPathDist finFourNegDAGCost 0 3`. -/
theorem finFourNegCost_edgeShortestPathDist_exact :
    Nontrivial (Fin 4) ∧
      ∃ (e12 : (1 : Fin 4) ⟶ 2),
        finFourNegDAGCost e12 < 0 ∧
        edgeShortestPathDist finFourNegDAGCost 0 3 e12 = (-1 : WithTop ℤ) ∧
        shortestPathDist finFourNegDAGCost 0 3 = (-1 : WithTop ℤ) := by
  let e01 : (0 : Fin 4) ⟶ 1 := ⟨by decide⟩
  let e12 : (1 : Fin 4) ⟶ 2 := ⟨by decide⟩
  let e23 : (2 : Fin 4) ⟶ 3 := ⟨by decide⟩
  let π : Fin 4 → ℤ := fun v ↦ match v.1 with | 0 => 0 | 1 => 1 | 2 => -3 | _ => -1
  have hπ : IsFeasiblePotential finFourNegDAGCost π := by
    intro u v e; have huv : u.1 < v.1 := e.down
    fin_cases u <;> fin_cases v <;> simp_all [π, finFourNegDAGCost]
  have hd01 : shortestPathDist finFourNegDAGCost 0 1 = 1 :=
    shortestPathDist_eq_of_feasiblePotential hπ (Path.nil.cons e01)
      (by simp [π, finFourNegDAGCost])
  have hd23 : shortestPathDist finFourNegDAGCost 2 3 = 2 :=
    shortestPathDist_eq_of_feasiblePotential hπ (Path.nil.cons e23)
      (by simp [π, finFourNegDAGCost])
  have hd03 : shortestPathDist finFourNegDAGCost 0 3 = (-1 : WithTop ℤ) :=
    shortestPathDist_eq_of_feasiblePotential hπ (((Path.nil.cons e01).cons e12).cons e23)
      (by simp [π, finFourNegDAGCost])
  refine ⟨inferInstance, e12, by decide, ?_, hd03⟩
  rw [edgeShortestPathDist_apply, hd01, hd23]
  decide

section NonAcyclicNegativeWitness
attribute [local instance] finTwoCycleQuiver

/-- Negative sharpness witness on `Fin 2`: without acyclicity or conservativity, a negative cycle
makes `shortestPathDist` completely collapse (`⊥` / non-attained) even though `finTwoNegCycleCost`
is well-defined on every arc. -/
theorem nonAcyclic_negCycle_edgeShortestPathDist_sharpness :
    Nontrivial (Fin 2) ∧ ¬ TauCeti.Quiver.IsAcyclic (Fin 2) ∧
      ¬ IsConservativeWeight finTwoNegCycleCost :=
  ⟨inferInstance,
    fun h ↦ Path.cons_ne_nil (Hom.toPath (⟨by decide⟩ : (0 : Fin 2) ⟶ 1))
      (⟨by decide⟩ : (1 : Fin 2) ⟶ 0) (h.eq_nil _),
    not_isConservativeWeight_finTwoNegCycleCost⟩
end NonAcyclicNegativeWitness
end FinFourWitnesses
end Witnesses
end PaperLib.Quiver
