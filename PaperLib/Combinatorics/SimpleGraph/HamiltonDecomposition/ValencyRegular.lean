/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.SimpleGraph.IrregularSubgraph.Iso
public import PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic

/-!
# Valency Regularity, Hamiltonian Cycle Subgraphs, and Two-Cycle Decompositions

This module develops `k`-valency-regularity (`PaperLib.Graph.IsDegreeRegular`, counting loops
twice) and spanning-complement degree subtraction on arbitrary multigraphs `G : Graph α β`, extends
the Hamiltonian walk/cycle and Hamiltonian cycle subgraph API of
`PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic` with cyclic walk rotation
(`PaperLib.Graph.Walk.rotate`), walk-induced spanning subgraphs
(`PaperLib.Graph.Walk.toSpanningSubgraph`), the Euler--Hierholzer characterization of Hamiltonian
cycle subgraphs as finite connected `2`-valency-regular spanning subgraphs, isomorphism covariance
on `PaperLib.Graph.hamiltonianCycles`, `SimpleGraph` bridges, two-factor Hamiltonian decompositions
(`PaperLib.Graph.IsTwoHamiltonianDecomposition`), and concrete benchmarks on bouquets, digons,
`K₁`, `K₂`, and cycle graphs `Cₙ` (`3 ≤ n`).
-/

public section

open Set Function
open scoped Graph Sym2

universe u v u' v'

namespace PaperLib.Graph
open _root_.Graph

/-! ### Valency Regularity and Spanning Complement Degree Subtraction -/

section DegreeRegular

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G H : Graph α β} {G' : Graph α' β'} {k m : ℕ}

/-- `G` is `k`-valency-regular if every `x ∈ V(G)` has `G.eDegree x = k` (loops count twice). -/
def IsDegreeRegular (G : Graph α β) (k : ℕ) : Prop := ∀ x ∈ V(G), G.eDegree x = k

/-- Unfolding characterization of `PaperLib.Graph.IsDegreeRegular`. -/
theorem isDegreeRegular_def (G : Graph α β) (k : ℕ) :
    IsDegreeRegular G k ↔ ∀ x ∈ V(G), G.eDegree x = k := Iff.rfl

/-- Every actual vertex of a `k`-valency-regular multigraph has extended valency `k`. -/
theorem IsDegreeRegular.eDegree_eq (h : IsDegreeRegular G k) {x : α} (hx : x ∈ V(G)) :
    G.eDegree x = k := h x hx

/-- Every ambient point `x : α` of a `k`-valency-regular multigraph has finite incidence set. -/
theorem IsDegreeRegular.finite_incidenceSet (h : IsDegreeRegular G k) (x : α) :
    (G.incidenceSet x).Finite := by
  by_cases hx : x ∈ V(G)
  · rw [G.finite_incidenceSet_iff_eDegree_ne_top, h.eDegree_eq hx]; exact ENat.natCast_ne_top k
  · rw [G.incidenceSet_eq_empty_of_notMem hx]; exact finite_empty

/-- Every actual vertex of a `k`-valency-regular multigraph has natural-number valency `k`. -/
theorem IsDegreeRegular.degree_eq (h : IsDegreeRegular G k) {x : α} (hx : x ∈ V(G)) :
    G.degree x = k := by rw [G.degree_def, h.eDegree_eq hx, ENat.toNat_natCast]

/-- Under local incidence finiteness on `V(G)`, `G` is `k`-valency-regular iff every actual vertex
has natural-number valency `k`. -/
theorem isDegreeRegular_iff_degree (hfin : ∀ x ∈ V(G), (G.incidenceSet x).Finite) :
    IsDegreeRegular G k ↔ ∀ x ∈ V(G), G.degree x = k :=
  ⟨fun h _ hx ↦ h.degree_eq hx, fun h x hx ↦ by rw [← G.cast_degree_eq (hfin x hx), h x hx]⟩

/-- Under `[Finite E(G)]`, `IsDegreeRegular G k` holds iff every actual vertex has degree `k`. -/
theorem isDegreeRegular_iff_degree_of_finite [Finite E(G)] :
    IsDegreeRegular G k ↔ ∀ x ∈ V(G), G.degree x = k :=
  isDegreeRegular_iff_degree fun x _ ↦ G.finite_incidenceSet x

/-- On a loopless multigraph, `IsDegreeRegular` coincides with `Graph.IsRegularOfDegree`. -/
theorem isDegreeRegular_iff_isRegularOfDegree [G.Loopless] :
    IsDegreeRegular G k ↔ G.IsRegularOfDegree k := by
  rw [isDegreeRegular_def, isRegularOfDegree_def]; simp only [eDegree_eq_encard_incidenceSet]

/-- On `Graph.ofSimpleGraph S` for locally finite `S`, `IsDegreeRegular` agrees with
`SimpleGraph.IsRegularOfDegree`. -/
@[simp] theorem isDegreeRegular_ofSimpleGraph_iff {S : SimpleGraph α} [S.LocallyFinite] :
    IsDegreeRegular (_root_.Graph.ofSimpleGraph S) k ↔ S.IsRegularOfDegree k := by
  rw [isDegreeRegular_iff_isRegularOfDegree, isRegularOfDegree_ofSimpleGraph_iff]

/-- A `k`-valency-regular multigraph on finite `V(G)` has finite `E(G)`. -/
theorem IsDegreeRegular.finite_edgeSet [Finite V(G)] (h : IsDegreeRegular G k) : E(G).Finite := by
  refine ((Set.toFinite V(G)).biUnion fun x _ ↦ h.finite_incidenceSet x).subset fun e he ↦ ?_
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact mem_iUnion₂.mpr ⟨x, hxy.left_mem, hxy.inc_left⟩

/-- **Handshaking Formula for Regular Multigraphs**: `2 * E(G).ncard = k * V(G).ncard`. -/
theorem IsDegreeRegular.two_mul_ncard_edgeSet [Finite V(G)] (h : IsDegreeRegular G k) :
    2 * E(G).ncard = k * V(G).ncard := by
  let _ : Finite E(G) := h.finite_edgeSet.to_subtype
  rw [← G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet]
  have hdeg : ∀ x ∈ (Set.toFinite V(G)).toFinset, G.degree x = k :=
    fun x hx ↦ h.degree_eq ((Set.Finite.mem_toFinset _).mp hx)
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset]

/-- Every `k`-valency-regular multigraph with `Even k` is even (`Graph.IsEven`). -/
theorem IsDegreeRegular.isEven (h : IsDegreeRegular G k) (hk : Even k) : G.IsEven :=
  G.isEven_def.mpr fun x hx ↦ ⟨h.finite_incidenceSet x, h.degree_eq hx ▸ hk⟩

private theorem Iso.isDegreeRegular_of_symm {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {r : ℕ} (Φ : G₁.Iso G₂) (h₂ : IsDegreeRegular G₂ r) :
    IsDegreeRegular G₁ r := fun x hx ↦
  (Φ.eDegree_eq ⟨x, hx⟩).symm.trans (h₂ (Φ.vertexEquiv ⟨x, hx⟩) (Φ.vertexEquiv ⟨x, hx⟩).2)

/-- Multigraph isomorphisms preserve and reflect `k`-valency-regularity. -/
theorem Iso.isDegreeRegular_iff (Φ : G.Iso G') : IsDegreeRegular G k ↔ IsDegreeRegular G' k :=
  ⟨Iso.isDegreeRegular_of_symm Φ.symm, Iso.isDegreeRegular_of_symm Φ⟩

/-- `Graph.noEdge X β` is `k`-valency-regular iff `X = ∅` or `k = 0`. -/
@[simp] theorem isDegreeRegular_noEdge {X : Set α} :
    IsDegreeRegular (_root_.Graph.noEdge X β) k ↔ X = ∅ ∨ k = 0 := by
  rw [isDegreeRegular_def, vertexSet_noEdge]
  refine ⟨fun h ↦ X.eq_empty_or_nonempty.elim .inl fun ⟨x, hx⟩ ↦ ?_, ?_⟩
  · have hk := h x hx; rw [eDegree_noEdge] at hk; exact .inr (Nat.cast_eq_zero.mp hk.symm)
  · rintro (rfl | rfl) x hx
    exacts [(notMem_empty x hx).elim, by rw [eDegree_noEdge, Nat.cast_zero]]

/-- The empty multigraph `⊥` is vacuously `k`-valency-regular for every `k : ℕ`. -/
@[simp] theorem isDegreeRegular_bot (k : ℕ) : IsDegreeRegular (⊥ : Graph α β) k :=
  fun _ hx ↦ (notMem_empty _ hx).elim

/-- `Graph.bouquet v F` with finite loop set `F` is `(2 * F.ncard)`-valency-regular. -/
theorem isDegreeRegular_bouquet (v : α) {F : Set β} (hF : F.Finite) :
    IsDegreeRegular (_root_.Graph.bouquet v F) (2 * F.ncard) := by
  intro x hx; rw [vertexSet_bouquet, mem_singleton_iff] at hx; subst hx
  rw [eDegree_bouquet, ← hF.cast_ncard_eq, Nat.cast_mul, Nat.cast_two]

/-- For `u ≠ w` and finite `F`, `Graph.banana u w F` is `F.ncard`-valency-regular. -/
theorem isDegreeRegular_banana {u w : α} {F : Set β} (huw : u ≠ w) (hF : F.Finite) :
    IsDegreeRegular (_root_.Graph.banana u w F) F.ncard := by
  intro x hx; rw [vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  exacts [by rw [eDegree_banana_left F huw, hF.cast_ncard_eq],
    by rw [eDegree_banana_right F huw, hF.cast_ncard_eq]]

/-- **Subgraph Degree Splitting**: `(G.deleteEdges E(H)).degree x + H.degree x = G.degree x`. -/
theorem degree_deleteEdges_edgeSet_add_degree (hHG : H ≤ G) {x : α}
    (hfin : (G.incidenceSet x).Finite) :
    (G.deleteEdges E(H)).degree x + H.degree x = G.degree x := by
  have hinc : G.incidenceSet x ∩ E(H) = H.incidenceSet x := Set.ext fun e ↦
    ⟨fun ⟨heG, heH⟩ ↦ (hHG.inc_congr heH).mpr heG, fun heH ↦ ⟨heH.mono hHG, heH.edge_mem⟩⟩
  have hloop : G.loopSet x ∩ E(H) = H.loopSet x := Set.ext fun e ↦
    ⟨fun ⟨heG, heH⟩ ↦ (hHG.isLoopAt_congr heH).mpr heG, fun heH ↦ ⟨heH.mono hHG, heH.edge_mem⟩⟩
  have hfinH : (H.incidenceSet x).Finite := hinc ▸ hfin.inter_of_left E(H)
  have hdel := G.degree_deleteEdges_add_ncard_inter E(H) hfin
  rwa [hinc, hloop, add_assoc, ← H.degree_eq_ncard_add_ncard hfinH] at hdel

/-- If `H ≤ G` with `V(H).Nonempty`, `IsDegreeRegular G k`, and `IsDegreeRegular H m`, then
`m ≤ k`. -/
theorem IsDegreeRegular.le_of_le (hG : IsDegreeRegular G k) (hH : IsDegreeRegular H m)
    (hHG : H ≤ G) (hne : V(H).Nonempty) : m ≤ k := by
  obtain ⟨x, hxH⟩ := hne
  have hadd := degree_deleteEdges_edgeSet_add_degree hHG (hG.finite_incidenceSet x)
  rw [hH.degree_eq hxH, hG.degree_eq (hHG.vertexSet_mono hxH)] at hadd; omega

/-- **Spanning Complement Degree Subtraction**: if `IsDegreeRegular G k`, `H ≤s G`, and
`IsDegreeRegular H m`, then `IsDegreeRegular (G.deleteEdges E(H)) (k - m)`. -/
theorem IsDegreeRegular.deleteEdges_of_isSpanningSubgraph (hG : IsDegreeRegular G k)
    (hHG : H ≤s G) (hH : IsDegreeRegular H m) :
    IsDegreeRegular (G.deleteEdges E(H)) (k - m) := by
  have hfin : ∀ x ∈ V(G.deleteEdges E(H)), ((G.deleteEdges E(H)).incidenceSet x).Finite :=
    fun x _ ↦ G.incidenceSet_deleteEdges E(H) x ▸ (hG.finite_incidenceSet x).sdiff
  rw [isDegreeRegular_iff_degree hfin]; intro x hx; rw [vertexSet_deleteEdges] at hx
  have hadd := degree_deleteEdges_edgeSet_add_degree hHG.le (hG.finite_incidenceSet x)
  rw [hH.degree_eq (hHG.vertexSet_eq.symm ▸ hx), hG.degree_eq hx] at hadd; omega

end DegreeRegular

/-! ### Hamiltonian Walks, Cyclic Walk Rotation, and Hamiltonian Cycles -/

namespace Walk
open _root_.Graph.Walk

section HamiltonianWalk

variable {α : Type u} {β : Type v} {G : Graph α β} {x y : α}

/-- Every Hamiltonian walk is a path (`p.IsPath`). -/
theorem IsHamiltonian.isPath {p : G.Walk x y} (hp : IsHamiltonian p) : p.IsPath :=
  (isHamiltonian_iff.mp hp).1

/-- A Hamiltonian walk visits every actual vertex of `G`. -/
theorem IsHamiltonian.mem_support {p : G.Walk x y} (hp : IsHamiltonian p) {v : α}
    (hv : v ∈ V(G)) : v ∈ p.support := (isHamiltonian_iff.mp hp).2 v hv

/-- Under `[DecidableEq α]`, every actual vertex has multiplicity `1` in `p.support`. -/
theorem IsHamiltonian.count_support [DecidableEq α] {p : G.Walk x y} (hp : IsHamiltonian p)
    {v : α} (hv : v ∈ V(G)) : p.support.count v = 1 :=
  le_antisymm (List.nodup_iff_count_le_one.mp hp.isPath.support_nodup v)
    (List.count_pos_iff.mpr (hp.mem_support hv))

/-- If `x ∈ V(G)`, the ending vertex of a Hamiltonian walk `p : G.Walk x y` belongs to `V(G)`. -/
theorem IsHamiltonian.end_mem {p : G.Walk x y} (_hp : IsHamiltonian p) (hx : x ∈ V(G)) :
    y ∈ V(G) := p.end_mem_vertexSet hx

/-- For a Hamiltonian walk `p` starting at `x ∈ V(G)`, `p.length + 1 = V(G).ncard`. -/
theorem IsHamiltonian.length_add_one_eq {p : G.Walk x y} (hp : IsHamiltonian p) (hx : x ∈ V(G)) :
    p.length + 1 = V(G).ncard := by
  have hpos : 0 < V(G).ncard := (Set.ncard_pos hp.finite_vertexSet).mpr ⟨x, hx⟩
  have := hp.length_eq hx; omega

/-- Any multigraph admitting a Hamiltonian walk starting in `V(G)` is connected. -/
theorem IsHamiltonian.connected {p : G.Walk x y} (hp : IsHamiltonian p) (hx : x ∈ V(G)) :
    G.Connected :=
  connected_iff_forall_reachable.mpr ⟨⟨x, hx⟩, fun _ _ hu hv ↦
    (p.reachable_walkGraph_of_mem_support (hp.mem_support hu) (hp.mem_support hv)).mono
      (p.walkGraph_le hx)⟩

/-- Copying endpoints preserves and reflects `Walk.IsHamiltonian`. -/
theorem isHamiltonian_copy {x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    IsHamiltonian (p.copy hx hy) ↔ IsHamiltonian p := by subst hx; subst hy; rw [copy_rfl_rfl]

/-- Walk reversal preserves and reflects `Walk.IsHamiltonian`. -/
theorem isHamiltonian_reverse (p : G.Walk x y) :
    IsHamiltonian p.reverse ↔ IsHamiltonian p :=
  ⟨fun h ↦ by simpa using h.reverse, fun h ↦ h.reverse⟩

end HamiltonianWalk

section Rotate

variable {α : Type u} {β : Type v} {G : Graph α β} [DecidableEq α] {x v : α}

/-- Cyclic rotation of a closed walk `p : G.Walk x x` to `v ∈ p.support`. -/
def rotate (p : G.Walk x x) {v : α} (hv : v ∈ p.support) : G.Walk v v :=
  (p.dropUntil v hv).append (p.takeUntil v hv)

/-- Unfolding characterization of `PaperLib.Graph.Walk.rotate`. -/
theorem rotate_def (p : G.Walk x x) (hv : v ∈ p.support) :
    rotate p hv = (p.dropUntil v hv).append (p.takeUntil v hv) := (rfl)

/-- Cyclic rotation preserves walk length. -/
@[simp, grind =] theorem length_rotate (p : G.Walk x x) (hv : v ∈ p.support) :
    (rotate p hv).length = p.length := by
  have h := congrArg length (p.takeUntil_append_dropUntil hv)
  rw [rotate_def, length_append]; rw [length_append] at h; omega

/-- The traversed edge list of `rotate p hv` is a permutation of `p.edges`. -/
theorem edges_rotate_perm (p : G.Walk x x) (hv : v ∈ p.support) :
    (rotate p hv).edges.Perm p.edges := by
  have h := congrArg edges (p.takeUntil_append_dropUntil hv)
  rw [edges_append] at h; rw [rotate_def, edges_append]
  exact List.perm_append_comm.trans (h ▸ List.Perm.refl _)

/-- `(rotate p hv).support.tail` is a permutation of `p.support.tail`. -/
theorem tail_support_rotate_perm (p : G.Walk x x) (hv : v ∈ p.support) :
    (rotate p hv).support.tail.Perm p.support.tail := by
  have htail {a b : α} (q : G.Walk a b) (r : G.Walk b a) :
      (q.append r).support.tail = q.support.tail ++ r.support.tail := by
    rw [support_append, ← q.cons_tail_support]; simp
  have hp := congrArg (fun w ↦ w.support.tail) (p.takeUntil_append_dropUntil hv)
  rw [htail] at hp; rw [rotate_def, htail, ← hp]; exact List.perm_append_comm

/-- Cyclic rotation preserves edge membership. -/
@[simp] theorem mem_edges_rotate (p : G.Walk x x) (hv : v ∈ p.support) {e : β} :
    e ∈ (rotate p hv).edges ↔ e ∈ p.edges := (edges_rotate_perm p hv).mem_iff

/-- Cyclic rotation preserves vertex support membership. -/
@[simp] theorem mem_support_rotate (p : G.Walk x x) (hv : v ∈ p.support) {w : α} :
    w ∈ (rotate p hv).support ↔ w ∈ p.support := by
  cases p with
  | nil => have hvx : v = x := by simpa using hv
           subst hvx; simp [rotate_def]
  | @cons _ y _ e h q =>
    let r := cons e h q
    have hr_tail : ∀ z : α, z ∈ r.support ↔ z ∈ r.support.tail := fun z ↦
      (r.mem_support_iff).trans
        ⟨fun hz ↦ hz.elim (fun hzx ↦ by simpa [r] using hzx ▸ q.end_mem_support) id, Or.inr⟩
    have hrot_pos : 0 < (rotate r hv).length := by simp [r]
    have hrot_tail : ∀ z : α, z ∈ (rotate r hv).support ↔ z ∈ (rotate r hv).support.tail := by
      cases hrot : rotate r hv with
      | nil => simp [hrot] at hrot_pos
      | cons _ _ s =>
        exact fun z ↦ (mem_support_iff _).trans
          ⟨fun hz ↦ hz.elim (fun hzv ↦ by simpa using hzv ▸ s.end_mem_support) id, Or.inr⟩
    rw [hrot_tail, hr_tail]; exact (tail_support_rotate_perm r hv).mem_iff

/-- Cyclic rotation preserves and reflects trails. -/
@[simp] theorem isTrail_rotate (p : G.Walk x x) (hv : v ∈ p.support) :
    (rotate p hv).IsTrail ↔ p.IsTrail := by
  rw [isTrail_def, isTrail_def]; exact (edges_rotate_perm p hv).nodup_iff

/-- Cyclic rotation preserves and reflects cycles. -/
@[simp] theorem isCycle_rotate (p : G.Walk x x) (hv : v ∈ p.support) :
    (rotate p hv).IsCycle ↔ p.IsCycle := by
  simp only [isCycle_def, ne_eq, eq_nil_iff_nil, ← length_eq_zero_iff, length_rotate]
  exact and_congr_right fun _ ↦
    and_congr (edges_rotate_perm p hv).nodup_iff (tail_support_rotate_perm p hv).nodup_iff

end Rotate

section HamiltonCycle

variable {α : Type u} {β : Type v} {G : Graph α β} {x : α}

/-- The basepoint of a Hamiltonian cycle belongs to `V(G)`. -/
theorem IsHamiltonCycle.start_mem {p : G.Walk x x} (hp : IsHamiltonCycle p) : x ∈ V(G) :=
  (isHamiltonCycle_iff.mp hp).1

/-- Every Hamiltonian cycle is a cycle (`p.IsCycle`). -/
theorem IsHamiltonCycle.isCycle {p : G.Walk x x} (hp : IsHamiltonCycle p) : p.IsCycle :=
  (isHamiltonCycle_iff.mp hp).2.1

/-- Every actual vertex of `G` lies in `p.support` for any Hamiltonian cycle `p`. -/
theorem IsHamiltonCycle.mem_support {p : G.Walk x x} (hp : IsHamiltonCycle p) {v : α}
    (hv : v ∈ V(G)) : v ∈ p.support := (isHamiltonCycle_iff.mp hp).2.2 v hv

/-- Every actual vertex of `G` lies in `p.support.tail` for any Hamiltonian cycle `p`. -/
theorem IsHamiltonCycle.mem_support_tail {p : G.Walk x x} (hp : IsHamiltonCycle p) {v : α}
    (hv : v ∈ V(G)) : v ∈ p.support.tail := by
  cases p with
  | nil => exact (hp.isCycle.ne_nil rfl).elim
  | @cons _ y _ e h q =>
    have hmv := hp.mem_support hv
    rw [support_cons, List.mem_cons] at hmv; rw [support_cons, List.tail_cons]
    exact hmv.elim (fun hvx ↦ hvx ▸ q.end_mem_support) id

/-- Under `[DecidableEq α]`, every actual vertex occurs once in `p.support.tail`. -/
theorem IsHamiltonCycle.count_support_tail [DecidableEq α] {p : G.Walk x x}
    (hp : IsHamiltonCycle p) {v : α} (hv : v ∈ V(G)) : p.support.tail.count v = 1 :=
  le_antisymm (List.nodup_iff_count_le_one.mp hp.isCycle.support_tail_nodup v)
    (List.count_pos_iff.mpr (hp.mem_support_tail hv))

/-- `p` is a Hamiltonian cycle iff `p` is a cycle and every `v ∈ V(G)` lies in `p.support`. -/
theorem isHamiltonCycle_iff_isCycle_and_forall_mem (p : G.Walk x x) :
    IsHamiltonCycle p ↔ p.IsCycle ∧ ∀ v ∈ V(G), v ∈ p.support := by
  refine ⟨fun hp ↦ ⟨hp.isCycle, (isHamiltonCycle_iff.mp hp).2.2⟩, fun ⟨hc, hm⟩ ↦ ?_⟩
  cases p with
  | nil => exact (hc.ne_nil rfl).elim
  | cons _ h _ => exact isHamiltonCycle_iff.mpr ⟨h.left_mem, hc, hm⟩

/-- The traversed edge list of a Hamiltonian cycle has length `V(G).ncard`. -/
theorem IsHamiltonCycle.edges_length_eq {p : G.Walk x x} (hp : IsHamiltonCycle p) :
    p.edges.length = V(G).ncard := by rw [p.length_edges, hp.length_eq]

/-- On finite `V(G)`, `p` is a Hamiltonian cycle iff `p` is a cycle and `p.length = V(G).ncard`. -/
theorem isHamiltonCycle_iff_isCycle_and_length_eq [Finite V(G)] (p : G.Walk x x) :
    IsHamiltonCycle p ↔ p.IsCycle ∧ p.length = V(G).ncard := by
  refine ⟨fun hp ↦ ⟨hp.isCycle, hp.length_eq⟩, fun ⟨hc, hlen⟩ ↦ ?_⟩
  classical
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (length_eq_zero_iff.mp h0)
  have hx : x ∈ V(G) := p.support_subset_vertexSet_of_pos hpos x p.start_mem_support
  let S : Set α := (p.support.tail.toFinset : Set α)
  have hsub : S ⊆ V(G) := fun v hv ↦
    p.support_subset_vertexSet hx v (List.mem_of_mem_tail (List.mem_toFinset.mp hv))
  have hlen_tail : p.support.tail.length = p.length := by
    have hs := p.length_support; rw [← p.cons_tail_support, List.length_cons] at hs; omega
  have hcardS : S.ncard = V(G).ncard := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_tail_nodup, hlen_tail, hlen]
  have hSV : S = V(G) := Set.eq_of_subset_of_ncard_le hsub hcardS.ge (Set.toFinite V(G))
  refine (isHamiltonCycle_iff_isCycle_and_forall_mem p).mpr ⟨hc, fun v hv ↦ ?_⟩
  have hvS : v ∈ S := hSV.symm ▸ hv
  exact List.mem_of_mem_tail (List.mem_toFinset.mp hvS)

/-- Any multigraph admitting a Hamiltonian cycle is connected. -/
theorem IsHamiltonCycle.connected {p : G.Walk x x} (hp : IsHamiltonCycle p) : G.Connected :=
  connected_iff_forall_reachable.mpr ⟨⟨x, hp.start_mem⟩, fun _ _ hu hv ↦
    (p.reachable_walkGraph_of_mem_support (hp.mem_support hu) (hp.mem_support hv)).mono
      (p.walkGraph_le hp.start_mem)⟩

/-- Copying the basepoint preserves and reflects `Walk.IsHamiltonCycle`. -/
theorem isHamiltonCycle_copy {x' : α} (p : G.Walk x x) (hx : x = x') :
    IsHamiltonCycle (p.copy hx hx) ↔ IsHamiltonCycle p := by subst hx; rw [copy_rfl_rfl]

/-- Walk reversal preserves and reflects `Walk.IsHamiltonCycle`. -/
theorem isHamiltonCycle_reverse (p : G.Walk x x) :
    IsHamiltonCycle p.reverse ↔ IsHamiltonCycle p := by
  rw [isHamiltonCycle_iff_isCycle_and_forall_mem, isHamiltonCycle_iff_isCycle_and_forall_mem,
    isCycle_reverse]
  simp only [support_reverse, List.mem_reverse]

/-- Cyclic rotation preserves and reflects `Walk.IsHamiltonCycle`. -/
theorem isHamiltonCycle_rotate [DecidableEq α] (p : G.Walk x x) {v : α}
    (hv : v ∈ p.support) : IsHamiltonCycle (rotate p hv) ↔ IsHamiltonCycle p := by
  rw [isHamiltonCycle_iff_isCycle_and_forall_mem, isHamiltonCycle_iff_isCycle_and_forall_mem,
    isCycle_rotate]
  simp only [mem_support_rotate]

end HamiltonCycle

end Walk

section WalkBridges

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {G' : Graph α' β'}

/-- Multigraph isomorphism transport preserves and reflects Hamiltonian walks. -/
theorem Iso.isHamiltonian_mapWalk_iff (Φ : G.Iso G') {x y : V(G)} (p : G.Walk x y) :
    Walk.IsHamiltonian (Φ.mapWalk p) ↔ Walk.IsHamiltonian p := by
  rw [Walk.isHamiltonian_iff, Walk.isHamiltonian_iff, Φ.isPath_mapWalk]
  refine and_congr_right fun _ ↦ ⟨fun hm v hv ↦ ?_, fun hm w hw ↦ ?_⟩
  · exact (Φ.vertexEquiv_mem_support_mapWalk_iff p ⟨v, hv⟩).mp
      (hm (Φ.vertexEquiv ⟨v, hv⟩) (Φ.vertexEquiv ⟨v, hv⟩).2)
  · let z : V(G) := Φ.vertexEquiv.symm ⟨w, hw⟩
    have hz : (Φ.vertexEquiv z : α') = w := congrArg Subtype.val (Φ.vertexEquiv.apply_symm_apply _)
    exact hz ▸ (Φ.vertexEquiv_mem_support_mapWalk_iff p z).mpr (hm z.1 z.2)

/-- Multigraph isomorphism transport preserves and reflects Hamiltonian cycles. -/
theorem Iso.isHamiltonCycle_mapWalk_iff (Φ : G.Iso G') {x : V(G)} (p : G.Walk x x) :
    Walk.IsHamiltonCycle (Φ.mapWalk p) ↔ Walk.IsHamiltonCycle p := by
  rw [Walk.isHamiltonCycle_iff_isCycle_and_forall_mem,
    Walk.isHamiltonCycle_iff_isCycle_and_forall_mem, Φ.isCycle_mapWalk]
  refine and_congr_right fun _ ↦ ⟨fun hm v hv ↦ ?_, fun hm w hw ↦ ?_⟩
  · exact (Φ.vertexEquiv_mem_support_mapWalk_iff p ⟨v, hv⟩).mp
      (hm (Φ.vertexEquiv ⟨v, hv⟩) (Φ.vertexEquiv ⟨v, hv⟩).2)
  · let z : V(G) := Φ.vertexEquiv.symm ⟨w, hw⟩
    have hz : (Φ.vertexEquiv z : α') = w := congrArg Subtype.val (Φ.vertexEquiv.apply_symm_apply _)
    exact hz ▸ (Φ.vertexEquiv_mem_support_mapWalk_iff p z).mpr (hm z.1 z.2)

/-- Forgetting edge labels on `Graph.ofSimpleGraph S` identifies Hamiltonian walks. -/
theorem Walk.isHamiltonian_toSimpleGraph_iff [DecidableEq α] {S : SimpleGraph α} {x y : α}
    (p : (_root_.Graph.ofSimpleGraph S).Walk x y) :
    p.toSimpleGraph.IsHamiltonian ↔ Walk.IsHamiltonian p := by
  rw [_root_.SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support,
    Walk.isHamiltonian_iff, _root_.Graph.Walk.isPath_toSimpleGraph_iff,
    _root_.Graph.Walk.support_toSimpleGraph]
  simp [vertexSet_ofSimpleGraph]

/-- Equivalence between `PaperLib.Graph.Walk.IsHamiltonian` on `Graph.ofSimpleGraph S` and
`SimpleGraph.Walk.IsHamiltonian`. -/
theorem Walk.isHamiltonian_iff_toSimpleGraph [DecidableEq α] {S : SimpleGraph α} {x y : α}
    (p : (_root_.Graph.ofSimpleGraph S).Walk x y) :
    Walk.IsHamiltonian p ↔ p.toSimpleGraph.IsHamiltonian :=
  (Walk.isHamiltonian_toSimpleGraph_iff p).symm

/-- Forgetting edge labels on `Graph.ofSimpleGraph S` identifies Hamiltonian cycles. -/
theorem Walk.isHamiltonCycle_toSimpleGraph_iff [DecidableEq α] {S : SimpleGraph α}
    {x : α} (p : (_root_.Graph.ofSimpleGraph S).Walk x x) :
    p.toSimpleGraph.IsHamiltonianCycle ↔ Walk.IsHamiltonCycle p := by
  rw [_root_.SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support,
    Walk.isHamiltonCycle_iff_isCycle_and_forall_mem, _root_.Graph.Walk.isCycle_toSimpleGraph_iff,
    _root_.Graph.Walk.support_toSimpleGraph]
  simp [vertexSet_ofSimpleGraph]

/-- Equivalence between `PaperLib.Graph.Walk.IsHamiltonCycle` on `Graph.ofSimpleGraph S` and
`SimpleGraph.Walk.IsHamiltonianCycle`. -/
theorem Walk.isHamiltonCycle_iff_toSimpleGraph [DecidableEq α] {S : SimpleGraph α} {x : α}
    (p : (_root_.Graph.ofSimpleGraph S).Walk x x) :
    Walk.IsHamiltonCycle p ↔ p.toSimpleGraph.IsHamiltonianCycle :=
  (Walk.isHamiltonCycle_toSimpleGraph_iff p).symm

end WalkBridges

end PaperLib.Graph

namespace PaperLib.SimpleGraph.Walk
open _root_.SimpleGraph.Walk

variable {α : Type u} [DecidableEq α] {S : SimpleGraph α} {x y : α}

/-- Lifting a simple-graph walk to `Graph.ofSimpleGraph S` preserves and reflects Hamiltonicity. -/
theorem isHamiltonian_toGraph_iff (p : S.Walk x y) :
    PaperLib.Graph.Walk.IsHamiltonian p.toGraph ↔ p.IsHamiltonian := by
  rw [← PaperLib.Graph.Walk.isHamiltonian_toSimpleGraph_iff, toSimpleGraph_toGraph]

/-- Lifting a simple-graph walk to `Graph.ofSimpleGraph S` preserves and reflects Hamiltonian
cycles. -/
theorem isHamiltonCycle_toGraph_iff (p : S.Walk x x) :
    PaperLib.Graph.Walk.IsHamiltonCycle p.toGraph ↔ p.IsHamiltonianCycle := by
  rw [← PaperLib.Graph.Walk.isHamiltonCycle_toSimpleGraph_iff, toSimpleGraph_toGraph]

end PaperLib.SimpleGraph.Walk

namespace PaperLib.Graph
open _root_.Graph

/-! ### Walk-Induced Spanning Subgraphs, Hamiltonian Cycle Subgraphs, and Enumeration -/

section CycleSubgraphs

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- Every spanning subgraph `H ≤s G` equals the edge restriction `G.restrict E(H)`. -/
theorem IsSpanningSubgraph.eq_restrict (hHG : H ≤s G) : H = G.restrict E(H) :=
  (Compatible.of_le_le hHG.le restrict_le).ext hHG.vertexSet_eq
    (by rw [edgeSet_restrict, inter_eq_right.mpr hHG.le.edgeSet_mono])

namespace Walk
open _root_.Graph.Walk

/-- The spanning subgraph `G.restrict {e | e ∈ p.edges}` of `G` retaining `V(G)` and the edges
traversed by `p`. -/
def toSpanningSubgraph {x y : α} (p : G.Walk x y) : Graph α β := G.restrict {e | e ∈ p.edges}

/-- Unfolding characterization of `PaperLib.Graph.Walk.toSpanningSubgraph`. -/
theorem toSpanningSubgraph_def {x y : α} (p : G.Walk x y) :
    toSpanningSubgraph p = G.restrict {e | e ∈ p.edges} := (rfl)

/-- The vertex set of `toSpanningSubgraph p` is `V(G)`. -/
@[simp, grind =] theorem vertexSet_toSpanningSubgraph {x y : α} (p : G.Walk x y) :
    V(toSpanningSubgraph p) = V(G) := (rfl)

/-- The edge set of `toSpanningSubgraph p` is `{e | e ∈ p.edges}`. -/
@[simp, grind =] theorem edgeSet_toSpanningSubgraph {x y : α} (p : G.Walk x y) :
    E(toSpanningSubgraph p) = {e | e ∈ p.edges} := by
  rw [toSpanningSubgraph_def, edgeSet_restrict,
    inter_eq_right.mpr fun _ he ↦ p.edges_subset_edgeSet he]

/-- For every walk `p` in `G`, `toSpanningSubgraph p` is a spanning subgraph of `G`. -/
theorem toSpanningSubgraph_isSpanningSubgraph {x y : α} (p : G.Walk x y) :
    toSpanningSubgraph p ≤s G := ⟨restrict_le, rfl⟩

/-- Links in `toSpanningSubgraph p` are links of `G` whose edge identity lies in `p.edges`. -/
@[simp, grind =] theorem toSpanningSubgraph_isLink {x y : α} (p : G.Walk x y) (e : β) (u v : α) :
    (toSpanningSubgraph p).IsLink e u v ↔ e ∈ p.edges ∧ G.IsLink e u v := Iff.rfl

/-- Cyclic rotation preserves `Walk.toSpanningSubgraph`. -/
@[simp] theorem toSpanningSubgraph_rotate [DecidableEq α] {x : α} (p : G.Walk x x) {v : α}
    (hv : v ∈ p.support) : toSpanningSubgraph (rotate p hv) = toSpanningSubgraph p :=
  congrArg G.restrict (Set.ext fun _ ↦ mem_edges_rotate p hv)

/-- Walk reversal preserves `Walk.toSpanningSubgraph`. -/
@[simp] theorem toSpanningSubgraph_reverse {x y : α} (p : G.Walk x y) :
    toSpanningSubgraph p.reverse = toSpanningSubgraph p :=
  congrArg G.restrict (Set.ext fun _ ↦ by simp [edges_reverse])

/-- Copying walk endpoints preserves `Walk.toSpanningSubgraph`. -/
@[simp] theorem toSpanningSubgraph_copy {x y x' y' : α} (p : G.Walk x y) (hx : x = x')
    (hy : y = y') : toSpanningSubgraph (p.copy hx hy) = toSpanningSubgraph p := by
  subst hx; subst hy; rw [copy_rfl_rfl]

end Walk

/-- Walk-induced spanning-subgraph characterization of `PaperLib.Graph.IsHamiltonianCycleSubgraph`:
`H` is a Hamiltonian cycle subgraph of `G` iff `H = Walk.toSpanningSubgraph p` for some `x ∈ V(G)`
and Hamiltonian cycle `p : G.Walk x x`. -/
theorem isHamiltonianCycleSubgraph_iff_exists_toSpanningSubgraph :
    IsHamiltonianCycleSubgraph G H ↔
      ∃ x ∈ V(G), ∃ p : G.Walk x x, Walk.IsHamiltonCycle p ∧ H = Walk.toSpanningSubgraph p := by
  rw [isHamiltonianCycleSubgraph_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hHG, x, q, hq, hE⟩
    let p : G.Walk x x := q.mapLe hHG.le
    refine ⟨x, hHG.vertexSet_eq ▸ hq.start_mem, p, ?_, ?_⟩
    · rw [Walk.isHamiltonCycle_iff_isCycle_and_forall_mem]
      refine ⟨(_root_.Graph.Walk.isCycle_mapLe hHG.le q).mpr hq.isCycle, fun v hv ↦ ?_⟩
      rw [_root_.Graph.Walk.support_mapLe_eq_support]
      exact hq.mem_support (hHG.vertexSet_eq.symm ▸ hv)
    · exact (Compatible.of_le_le hHG.le (Walk.toSpanningSubgraph_isSpanningSubgraph p).le).ext
        hHG.vertexSet_eq
        (by rw [Walk.edgeSet_toSpanningSubgraph, _root_.Graph.Walk.edges_mapLe_eq_edges, hE])
  · rintro ⟨x, hx, p, hp, rfl⟩
    let q : (Walk.toSpanningSubgraph p).Walk x x :=
      p.transfer (Walk.toSpanningSubgraph_isSpanningSubgraph p).le fun _ he ↦ by simp [he]
    refine ⟨Walk.toSpanningSubgraph_isSpanningSubgraph p, x, q, ?_, ?_⟩
    · rw [Walk.isHamiltonCycle_iff]
      refine ⟨hx, (_root_.Graph.Walk.isCycle_transfer ..).mpr hp.isCycle, fun v hv ↦ ?_⟩
      rw [_root_.Graph.Walk.support_transfer]; exact hp.mem_support hv
    · rw [Walk.edgeSet_toSpanningSubgraph, _root_.Graph.Walk.edges_transfer]

private theorem isDegreeRegular_two_of_isHamiltonCycle_edges_eq {x : α} {q : H.Walk x x}
    (hq : Walk.IsHamiltonCycle q) (hE : E(H) = {e | e ∈ q.edges}) : IsDegreeRegular H 2 := by
  classical
  intro v hv
  have hv_supp : v ∈ q.support := hq.mem_support hv
  have hr : Walk.IsHamiltonCycle (Walk.rotate q hv_supp) :=
    (Walk.isHamiltonCycle_rotate q hv_supp).mpr hq
  have hrE : E(H) = {e | e ∈ (Walk.rotate q hv_supp).edges} := by
    rw [hE]; exact Set.ext fun _ ↦ (Walk.mem_edges_rotate q hv_supp).symm
  rcases hrot : Walk.rotate q hv_supp with _ | @⟨_, y, _, e₁, h₁, s⟩
  · rw [hrot] at hr; exact (hr.isCycle.ne_nil rfl).elim
  rw [hrot] at hr hrE
  obtain ⟨hs_path, he₁_not⟩ := (_root_.Graph.Walk.cons_isCycle_iff e₁ h₁ s).mp hr.isCycle
  rcases s with _ | @⟨_, z, _, e₀, h₀, s₀⟩
  · have hE₁ : E(H) = {e₁} := by simp [hrE]
    have hinc₁ : H.incidenceSet v = {e₁} := Subset.antisymm
      (fun _ he ↦ hE₁ ▸ H.incidenceSet_subset_edgeSet v he) (singleton_subset_iff.mpr h₁.inc_left)
    have hloop₁ : H.loopSet v = {e₁} := Subset.antisymm
      (fun _ he ↦ hinc₁ ▸ H.loopSet_subset_incidenceSet v he) (singleton_subset_iff.mpr h₁)
    rw [H.eDegree_def, hinc₁, hloop₁, encard_singleton]; rfl
  · let s' : H.Walk y v := .cons e₀ h₀ s₀
    have hs'_not_nil : ¬ s'.Nil := _root_.Graph.Walk.not_nil_cons
    have hs'_rev_path : s'.reverse.IsPath := (_root_.Graph.Walk.isPath_reverse s').mpr hs_path
    have hs'_rev_pos : 0 < s'.reverse.length := by simp [s']
    rcases hrev : s'.reverse with _ | @⟨_, w, _, e₂, h₂, t⟩
    · simp [hrev] at hs'_rev_pos
    rw [hrev] at hs'_rev_path
    obtain ⟨_, hv_not_t⟩ := (_root_.Graph.Walk.isPath_cons e₂ h₂ t).mp hs'_rev_path
    have he₂_mem_s' : e₂ ∈ s'.edges := by
      have hm : e₂ ∈ s'.reverse.edges := by simp [hrev]
      rwa [_root_.Graph.Walk.edges_reverse, List.mem_reverse] at hm
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ he₁_not (h ▸ he₂_mem_s')
    have hinc : H.incidenceSet v = {e₁, e₂} := Set.ext fun e ↦ by
      simp only [mem_incidenceSet, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun hev ↦ ?_, fun h ↦ h.elim (fun he ↦ he ▸ h₁.inc_left) (fun he ↦ he ▸ h₂.inc_left)⟩
      have he_mem : e ∈ {f | f ∈ (_root_.Graph.Walk.cons e₁ h₁ s').edges} := hrE ▸ hev.edge_mem
      rw [mem_ofPred_eq, _root_.Graph.Walk.edges_cons] at he_mem
      rcases List.mem_cons.mp he_mem with rfl | hes'
      · exact .inl rfl
      · have het : e ∈ (_root_.Graph.Walk.cons e₂ h₂ t).edges := by
          rw [← hrev, _root_.Graph.Walk.edges_reverse, List.mem_reverse]; exact hes'
        rw [_root_.Graph.Walk.edges_cons] at het
        rcases List.mem_cons.mp het with rfl | het'
        · exact .inr rfl
        · obtain ⟨u, huv⟩ := hev
          exact (hv_not_t (t.mem_support_of_isLink_of_mem_edges huv het')).elim
    have hloop : H.loopSet v = ∅ := eq_empty_of_forall_notMem fun e hl ↦ by
      have he_inc : e ∈ ({e₁, e₂} : Set β) := hinc ▸ H.loopSet_subset_incidenceSet v hl
      rcases mem_insert_iff.mp he_inc with rfl | he₂
      · have hyv : y = v := h₁.right_unique hl
        subst hyv; exact hs'_not_nil (_root_.Graph.Walk.isPath_iff_nil.mp hs_path)
      · rw [mem_singleton_iff] at he₂; subst he₂
        exact hs_path.not_isLoopAt_of_mem_edges he₂_mem_s' v hl
    rw [H.eDegree_def, hinc, hloop, encard_pair he₁₂, encard_empty, add_zero]; rfl

/-- **Connected `2`-Valency-Regular Characterization of Hamiltonian Cycle Subgraphs**: `H` is a
Hamiltonian cycle subgraph of `G` iff `H ≤s G`, `V(H).Finite`, `H.Connected`, and
`IsDegreeRegular H 2`. -/
theorem isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two :
    IsHamiltonianCycleSubgraph G H ↔
      H ≤s G ∧ V(H).Finite ∧ H.Connected ∧ IsDegreeRegular H 2 := by
  refine ⟨?_, ?_⟩
  · rw [isHamiltonianCycleSubgraph_iff_exists_toSpanningSubgraph]
    rintro ⟨x, _, p, hp, rfl⟩
    let q : (Walk.toSpanningSubgraph p).Walk x x :=
      p.transfer (Walk.toSpanningSubgraph_isSpanningSubgraph p).le fun _ he ↦ by simp [he]
    have hq : Walk.IsHamiltonCycle q := by
      rw [Walk.isHamiltonCycle_iff_isCycle_and_forall_mem]
      refine ⟨(_root_.Graph.Walk.isCycle_transfer ..).mpr hp.isCycle, fun v hv ↦ ?_⟩
      rw [_root_.Graph.Walk.support_transfer]; exact hp.mem_support hv
    refine ⟨Walk.toSpanningSubgraph_isSpanningSubgraph p, hp.finite_vertexSet, hq.connected,
      isDegreeRegular_two_of_isHamiltonCycle_edges_eq hq ?_⟩
    rw [Walk.edgeSet_toSpanningSubgraph, _root_.Graph.Walk.edges_transfer]
  · rintro ⟨hHG, hVfin, hConn, hReg⟩
    classical
    let _ : Finite V(H) := hVfin.to_subtype; let _ : Finite E(H) := hReg.finite_edgeSet.to_subtype
    have hCardE : E(H).ncard = V(H).ncard := by have := hReg.two_mul_ncard_edgeSet; omega
    obtain ⟨x, hxH, q, hq⟩ := H.hasEulerianCircuit_def.mp
      (H.hasEulerianCircuit_iff.mpr ⟨hConn.nonempty, hConn.isActiveConnected, hReg.isEven even_two⟩)
    obtain ⟨hq_trail, hq_edges⟩ :=
      (_root_.Graph.Walk.isEulerianTrail_iff_setOf_mem_edges_eq q).mp hq
    have hq_nodup : q.edges.Nodup := (_root_.Graph.Walk.isTrail_def q).mp hq_trail
    have hq_len : q.length = V(H).ncard := by
      have hset : (q.edges.toFinset : Set β) = E(H) := by rw [← hq_edges]; ext; simp
      rw [← hCardE, ← hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hq_nodup,
        q.length_edges]
    have hpos : 0 < q.length := hq_len ▸ (Set.ncard_pos hVfin).mpr hConn.nonempty
    have hq_ne_nil : q ≠ .nil := fun hnil ↦ by simp [hnil] at hpos
    have hmem_supp : ∀ v ∈ V(H), v ∈ q.support := fun v hv ↦ by
      have hne_deg : H.eDegree v ≠ 0 := by rw [hReg.eDegree_eq hv]; decide
      obtain ⟨e, _, he⟩ := nonempty_iff_ne_empty.mpr ((H.eDegree_eq_zero_iff v).not.mp hne_deg)
      have heq : e ∈ {f | f ∈ q.edges} := hq_edges.symm ▸ he.edge_mem
      exact q.mem_support_of_isLink_of_mem_edges he heq
    have hmem_tail : ∀ v ∈ V(H), v ∈ q.support.tail := by
      cases q with
      | nil => exact (hq_ne_nil rfl).elim
      | cons _ _ r =>
        intro v hv; have hmv := hmem_supp v hv; rw [_root_.Graph.Walk.support_cons] at hmv
        rw [_root_.Graph.Walk.support_cons, List.tail_cons]
        exact (List.mem_cons.mp hmv).elim (fun hvx ↦ hvx ▸ r.end_mem_support) id
    have htail_set : (q.support.tail.toFinset : Set α) = V(H) := Set.ext fun v ↦ by
      simp only [Finset.mem_coe, List.mem_toFinset]
      exact ⟨fun hv ↦ q.support_subset_vertexSet hxH v (List.mem_of_mem_tail hv), hmem_tail v⟩
    have htail_len : q.support.tail.length = V(H).ncard := by
      have hs := q.length_support; rw [← q.cons_tail_support, List.length_cons] at hs; omega
    have htail_nodup : q.support.tail.Nodup := by
      have hdedup_len : q.support.tail.dedup.length = q.support.tail.length := by
        rw [← List.card_toFinset, ← Set.ncard_coe_finset, htail_set, htail_len]
      exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length hdedup_len)
    have hq_cyc : q.IsCycle :=
      (_root_.Graph.Walk.isCycle_def q).mpr ⟨hq_ne_nil, hq_nodup, htail_nodup⟩
    exact isHamiltonianCycleSubgraph_iff.mpr
      ⟨hHG, x, q, (Walk.isHamiltonCycle_iff_isCycle_and_length_eq q).mpr ⟨hq_cyc, hq_len⟩,
        hq_edges.symm⟩

/-- The set `{H | IsHamiltonianCycleSubgraph G H}` of Hamiltonian cycle subgraphs of `G`. -/
def hamiltonianCycles (G : Graph α β) : Set (Graph α β) := {H | IsHamiltonianCycleSubgraph G H}

/-- Unfolding characterization of `PaperLib.Graph.hamiltonianCycles`. -/
theorem hamiltonianCycles_def (G : Graph α β) :
    hamiltonianCycles G = {H | IsHamiltonianCycleSubgraph G H} := (rfl)

/-- Membership in `hamiltonianCycles G` is `IsHamiltonianCycleSubgraph G`. -/
@[simp, grind =] theorem mem_hamiltonianCycles_iff :
    H ∈ hamiltonianCycles G ↔ IsHamiltonianCycleSubgraph G H := Iff.rfl

/-- Any multigraph `G` with finitely many edges has finitely many Hamiltonian cycle subgraphs. -/
theorem finite_hamiltonianCycles (G : Graph α β) [Finite E(G)] : (hamiltonianCycles G).Finite :=
  ((Set.toFinite E(G)).powerset.image G.restrict).subset fun H hH ↦
    ⟨E(H), hH.isSpanningSubgraph.le.edgeSet_mono,
      (IsSpanningSubgraph.eq_restrict hH.isSpanningSubgraph).symm⟩

end CycleSubgraphs

/-! ### Isomorphism Covariance of Spanning Subgraphs and Hamiltonian Cycles -/

section IsomorphismCovariance

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G H : Graph α β} {G' : Graph α' β'}

namespace Iso
open _root_.Graph.Iso

/-- Transporting `H ≤s G` along `Φ` and back along `Φ.symm` recovers `H`. -/
@[simp] theorem symm_mapSpanningSubgraph_mapSpanningSubgraph (Φ : G.Iso G') (hHG : H ≤s G) :
    mapSpanningSubgraph Φ.symm (mapSpanningSubgraph Φ H) = H := by
  refine (Compatible.of_le_le (mapSpanningSubgraph_isSpanningSubgraph Φ.symm _).le hHG.le).ext
    ((vertexSet_mapSpanningSubgraph Φ.symm _).trans hHG.vertexSet_eq.symm) ?_
  rw [edgeSet_mapSpanningSubgraph Φ.symm, edgeSet_mapSpanningSubgraph Φ,
    Φ.symm_mapEdgeSet_mapEdgeSet hHG.le.edgeSet_mono]

/-- Restrict `Φ : G.Iso G'` to `H ≤s G`, yielding `H.Iso (mapSpanningSubgraph Φ H)`. -/
@[expose] noncomputable def restrictSpanningSubgraph (Φ : G.Iso G') (hHG : H ≤s G) :
    H.Iso (mapSpanningSubgraph Φ H) := spanningSubgraphIso Φ hHG

private theorem connected_of_iso {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Ψ : G₁.Iso G₂) (h₁ : G₁.Connected) :
    G₂.Connected := by
  rw [connected_iff_forall_reachable]; obtain ⟨x₀, hx₀⟩ := h₁.nonempty
  refine ⟨⟨(Ψ.vertexEquiv ⟨x₀, hx₀⟩).1, (Ψ.vertexEquiv ⟨x₀, hx₀⟩).2⟩, fun x y hx hy ↦ ?_⟩
  let x' : V(G₁) := Ψ.vertexEquiv.symm ⟨x, hx⟩; let y' : V(G₁) := Ψ.vertexEquiv.symm ⟨y, hy⟩
  simpa [x', y'] using (Ψ.reachable_iff x' y').mpr (h₁.reachable x'.2 y'.2)

/-- For `H ≤s G`, `mapSpanningSubgraph Φ H` is a Hamiltonian cycle subgraph of `G'` iff `H` is a
Hamiltonian cycle subgraph of `G`. -/
theorem isHamiltonianCycleSubgraph_map_iff (Φ : G.Iso G') (hHG : H ≤s G) :
    IsHamiltonianCycleSubgraph G' (mapSpanningSubgraph Φ H) ↔
      IsHamiltonianCycleSubgraph G H := by
  let Ψ := restrictSpanningSubgraph Φ hHG
  rw [isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two,
    isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two]
  have hfin : V(mapSpanningSubgraph Φ H).Finite ↔ V(H).Finite := by
    rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]; exact Ψ.vertexEquiv.symm.finite_iff
  have hconn : (mapSpanningSubgraph Φ H).Connected ↔ H.Connected :=
    ⟨connected_of_iso Ψ.symm, connected_of_iso Ψ⟩
  rw [and_iff_right (mapSpanningSubgraph_isSpanningSubgraph Φ H), and_iff_right hHG, hfin, hconn,
    isDegreeRegular_iff Ψ]

/-- Equivalence `hamiltonianCycles G ≃ hamiltonianCycles G'` induced by `Φ : G.Iso G'`. -/
@[expose] def hamiltonianCyclesEquiv (Φ : G.Iso G') :
    hamiltonianCycles G ≃ hamiltonianCycles G' where
  toFun H := ⟨mapSpanningSubgraph Φ H.1, mem_hamiltonianCycles_iff.mpr <|
    (isHamiltonianCycleSubgraph_map_iff Φ
      (mem_hamiltonianCycles_iff.mp H.2).isSpanningSubgraph).mpr
      (mem_hamiltonianCycles_iff.mp H.2)⟩
  invFun H' := ⟨mapSpanningSubgraph Φ.symm H'.1, mem_hamiltonianCycles_iff.mpr <|
    (isHamiltonianCycleSubgraph_map_iff Φ.symm
      (mem_hamiltonianCycles_iff.mp H'.2).isSpanningSubgraph).mpr
      (mem_hamiltonianCycles_iff.mp H'.2)⟩
  left_inv H := Subtype.ext <| symm_mapSpanningSubgraph_mapSpanningSubgraph Φ
    (mem_hamiltonianCycles_iff.mp H.2).isSpanningSubgraph
  right_inv H' := Subtype.ext (by
    simpa only [symm_symm] using symm_mapSpanningSubgraph_mapSpanningSubgraph Φ.symm
      (mem_hamiltonianCycles_iff.mp H'.2).isSpanningSubgraph)

/-- Applying `hamiltonianCyclesEquiv Φ` acts on underlying graphs by `mapSpanningSubgraph Φ`. -/
@[simp, grind =] theorem coe_hamiltonianCyclesEquiv_apply (Φ : G.Iso G')
    (H : hamiltonianCycles G) :
    (hamiltonianCyclesEquiv Φ H : Graph α' β') = mapSpanningSubgraph Φ H.1 := (rfl)

/-- The inverse of `hamiltonianCyclesEquiv Φ` is `hamiltonianCyclesEquiv Φ.symm`. -/
@[simp] theorem hamiltonianCyclesEquiv_symm (Φ : G.Iso G') :
    (hamiltonianCyclesEquiv Φ).symm = hamiltonianCyclesEquiv Φ.symm :=
  Equiv.ext fun _ ↦ Subtype.ext rfl

/-- Isomorphic multigraphs have the same number of Hamiltonian cycle subgraphs. -/
theorem ncard_hamiltonianCycles_eq (Φ : G.Iso G') :
    (hamiltonianCycles G).ncard = (hamiltonianCycles G').ncard := by
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (hamiltonianCyclesEquiv Φ)

end Iso

end IsomorphismCovariance

/-! ### Hamiltonicity, Simple-Graph Bridges, and Two-Hamiltonian Decompositions -/

section HamiltonicityAndDecomposition

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G H H₁ H₂ : Graph α β} {G' : Graph α' β'}

/-- A multigraph `G` has a Hamiltonian cycle if `hamiltonianCycles G` is nonempty. -/
def HasHamiltonianCycle (G : Graph α β) : Prop := (hamiltonianCycles G).Nonempty

/-- Unfolding characterization of `PaperLib.Graph.HasHamiltonianCycle`. -/
theorem hasHamiltonianCycle_def (G : Graph α β) :
    HasHamiltonianCycle G ↔ (hamiltonianCycles G).Nonempty := Iff.rfl

/-- `G` has a Hamiltonian cycle iff some `x ∈ V(G)` admits a Hamiltonian cycle walk `p`. -/
theorem hasHamiltonianCycle_iff_exists_walk :
    HasHamiltonianCycle G ↔ ∃ x ∈ V(G), ∃ p : G.Walk x x, Walk.IsHamiltonCycle p := by
  simp only [hasHamiltonianCycle_def, Set.Nonempty, mem_hamiltonianCycles_iff,
    isHamiltonianCycleSubgraph_iff_exists_toSpanningSubgraph]
  exact ⟨fun ⟨_, x, hx, p, hp, _⟩ ↦ ⟨x, hx, p, hp⟩,
    fun ⟨x, hx, p, hp⟩ ↦ ⟨Walk.toSpanningSubgraph p, x, hx, p, hp, rfl⟩⟩

/-- Every multigraph admitting a Hamiltonian cycle is connected. -/
theorem HasHamiltonianCycle.connected (hG : HasHamiltonianCycle G) : G.Connected :=
  let ⟨_, _, _, hp⟩ := hasHamiltonianCycle_iff_exists_walk.mp hG; hp.connected

/-- Every multigraph admitting a Hamiltonian cycle has finite vertex set. -/
theorem HasHamiltonianCycle.finite_vertexSet (hG : HasHamiltonianCycle G) : V(G).Finite :=
  let ⟨_, _, _, hp⟩ := hasHamiltonianCycle_iff_exists_walk.mp hG; hp.finite_vertexSet

/-- Multigraph isomorphisms preserve and reflect `PaperLib.Graph.HasHamiltonianCycle`. -/
theorem Iso.hasHamiltonianCycle_iff (Φ : G.Iso G') :
    HasHamiltonianCycle G ↔ HasHamiltonianCycle G' := by
  rw [hasHamiltonianCycle_def, hasHamiltonianCycle_def, ← Set.nonempty_coe_sort,
    ← Set.nonempty_coe_sort]; exact (Iso.hamiltonianCyclesEquiv Φ).nonempty_congr

/-- **Simple-Graph Cycle-Subgraph Bridge**: on finite `α`, for simple graphs `S, C` with
`C.LocallyFinite`, `IsHamiltonianCycleSubgraph (Graph.ofSimpleGraph S) (Graph.ofSimpleGraph C)`
holds iff `C ≤ S`, `C.Connected`, and `C.IsRegularOfDegree 2`. -/
theorem isHamiltonianCycleSubgraph_ofSimpleGraph_iff_connected_isRegularOfDegree [Finite α]
    {S C : SimpleGraph α} [C.LocallyFinite] :
    IsHamiltonianCycleSubgraph (_root_.Graph.ofSimpleGraph S) (_root_.Graph.ofSimpleGraph C) ↔
      C ≤ S ∧ C.Connected ∧ C.IsRegularOfDegree 2 := by
  rw [isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two,
    isDegreeRegular_ofSimpleGraph_iff]
  have hle : _root_.Graph.ofSimpleGraph C ≤s _root_.Graph.ofSimpleGraph S ↔ C ≤ S := by
    rw [isSpanningSubgraph_iff, vertexSet_ofSimpleGraph, vertexSet_ofSimpleGraph,
      and_iff_left rfl, isSubgraph_iff]
    simp only [vertexSet_ofSimpleGraph, Subset.rfl, true_and, ofSimpleGraph_isLink]
    exact ⟨fun h x y hxy ↦ (S.mem_edgeSet).mp ((h ⟨rfl, (C.mem_edgeSet).mpr hxy⟩).2),
      fun h _ _ _ ⟨he, hxy⟩ ↦
        ⟨he, he ▸ (S.mem_edgeSet).mpr (h ((C.mem_edgeSet).mp (he ▸ hxy)))⟩⟩
  have hconn : (_root_.Graph.ofSimpleGraph C).Connected ↔ C.Connected := by
    rw [connected_iff_toSimpleGraph_connected]
    exact (_root_.Graph.toSimpleGraphOfSimpleGraphIso C).connected_iff
  rw [hle, hconn, vertexSet_ofSimpleGraph, and_iff_right Set.finite_univ]

/-- `HasHamiltonianCycle (Graph.ofSimpleGraph S)` holds iff `S` admits a Hamiltonian cycle walk. -/
theorem hasHamiltonianCycle_ofSimpleGraph_iff_exists_walk [DecidableEq α] {S : SimpleGraph α} :
    HasHamiltonianCycle (_root_.Graph.ofSimpleGraph S) ↔
      ∃ a : α, ∃ p : S.Walk a a, p.IsHamiltonianCycle := by
  rw [hasHamiltonianCycle_iff_exists_walk]
  simp only [vertexSet_ofSimpleGraph, mem_univ, true_and]
  exact ⟨fun ⟨a, p, hp⟩ ↦
      ⟨a, p.toSimpleGraph, (Walk.isHamiltonCycle_toSimpleGraph_iff p).mpr hp⟩,
    fun ⟨a, p, hp⟩ ↦
      ⟨a, p.toGraph, (PaperLib.SimpleGraph.Walk.isHamiltonCycle_toGraph_iff p).mpr hp⟩⟩

/-- **Simple-Graph Hamiltonicity Bridge**: when `Fintype.card α ≠ 1`,
`HasHamiltonianCycle (Graph.ofSimpleGraph S)` agrees with `S.IsHamiltonian`. -/
theorem hasHamiltonianCycle_ofSimpleGraph_iff [DecidableEq α] [Fintype α] {S : SimpleGraph α}
    (hcard : Fintype.card α ≠ 1) :
    HasHamiltonianCycle (_root_.Graph.ofSimpleGraph S) ↔ S.IsHamiltonian := by
  rw [hasHamiltonianCycle_ofSimpleGraph_iff_exists_walk]
  refine ⟨fun ⟨_, _, hp⟩ ↦ hp.isHamiltonian, fun hS ↦ ?_⟩
  by_cases hempty : IsEmpty α
  · exact (_root_.SimpleGraph.not_isHamiltonian_of_isEmpty hS).elim
  · obtain ⟨a⟩ := not_isEmpty_iff.mp hempty
    let _ : Nonempty α := ⟨a⟩
    have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by
      have hpos : 0 < Fintype.card α := Fintype.card_pos; omega)
    obtain ⟨p, hp⟩ := hS.exists_isHamiltonianCycle a; exact ⟨a, p, hp⟩

/-- `(H₁, H₂)` is a two-Hamiltonian decomposition of `G` if `H₁` and `H₂` are edge-disjoint
Hamiltonian cycle subgraphs of `G` covering `E(G)`. -/
def IsTwoHamiltonianDecomposition (G H₁ H₂ : Graph α β) : Prop :=
  IsHamiltonianCycleSubgraph G H₁ ∧ IsHamiltonianCycleSubgraph G H₂ ∧
    Disjoint E(H₁) E(H₂) ∧ E(H₁) ∪ E(H₂) = E(G)

/-- Unfolding characterization of `PaperLib.Graph.IsTwoHamiltonianDecomposition`. -/
theorem isTwoHamiltonianDecomposition_def (G H₁ H₂ : Graph α β) :
    IsTwoHamiltonianDecomposition G H₁ H₂ ↔
      IsHamiltonianCycleSubgraph G H₁ ∧ IsHamiltonianCycleSubgraph G H₂ ∧
        Disjoint E(H₁) E(H₂) ∧ E(H₁) ∪ E(H₂) = E(G) := Iff.rfl

/-- Symmetry of `PaperLib.Graph.IsTwoHamiltonianDecomposition` in its two cycle factors. -/
theorem IsTwoHamiltonianDecomposition.symm (h : IsTwoHamiltonianDecomposition G H₁ H₂) :
    IsTwoHamiltonianDecomposition G H₂ H₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, union_comm E(H₂) E(H₁) ▸ h.2.2.2⟩

/-- Edge-deletion characterization of `PaperLib.Graph.IsTwoHamiltonianDecomposition`. -/
theorem isTwoHamiltonianDecomposition_iff_deleteEdges :
    IsTwoHamiltonianDecomposition G H₁ H₂ ↔
      IsHamiltonianCycleSubgraph G H₁ ∧ H₂ = G.deleteEdges E(H₁) ∧
        IsHamiltonianCycleSubgraph G (G.deleteEdges E(H₁)) := by
  refine ⟨fun ⟨h₁, h₂, hdisj, hunion⟩ ↦ ?_, fun ⟨h₁, hH₂, hdel⟩ ↦ ?_⟩
  · have hE₂ : E(H₂) = E(G) \ E(H₁) := Set.ext fun e ↦
      ⟨fun he₂ ↦ ⟨hunion ▸ .inr he₂, disjoint_right.mp hdisj he₂⟩,
        fun ⟨heG, he₁⟩ ↦ (hunion ▸ heG).resolve_left he₁⟩
    have hH₂ : H₂ = G.deleteEdges E(H₁) := by
      rw [IsSpanningSubgraph.eq_restrict h₂.isSpanningSubgraph, hE₂,
        restrict_edgeSet_sdiff_eq_deleteEdges]
    exact ⟨h₁, hH₂, hH₂ ▸ h₂⟩
  · refine ⟨h₁, hH₂.symm ▸ hdel, ?_, ?_⟩
    · rw [hH₂, edgeSet_deleteEdges]; exact disjoint_sdiff_right
    · rw [hH₂, edgeSet_deleteEdges]
      exact Set.union_sdiff_cancel' Subset.rfl h₁.isSpanningSubgraph.le.edgeSet_mono

/-- Every multigraph admitting a two-Hamiltonian decomposition is `4`-valency-regular. -/
theorem IsTwoHamiltonianDecomposition.isDegreeRegular_four
    (h : IsTwoHamiltonianDecomposition G H₁ H₂) : IsDegreeRegular G 4 := by
  obtain ⟨h₁, _, hdel⟩ := isTwoHamiltonianDecomposition_iff_deleteEdges.mp h
  obtain ⟨hHG₁, _, _, hReg₁⟩ := isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two.mp h₁
  obtain ⟨_, _, _, hReg₂⟩ := isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two.mp hdel
  let _ : Finite E(G) := (h.2.2.2 ▸ h₁.finite_edgeSet.union h.2.1.finite_edgeSet).to_subtype
  rw [isDegreeRegular_iff_degree_of_finite]; intro x hx
  have hadd := degree_deleteEdges_edgeSet_add_degree hHG₁.le (G.finite_incidenceSet x)
  have hx₂ : x ∈ V(G.deleteEdges E(H₁)) := by rwa [vertexSet_deleteEdges]
  rw [hReg₁.degree_eq (hHG₁.vertexSet_eq.symm ▸ hx), hReg₂.degree_eq hx₂] at hadd; exact hadd.symm

/-- On a `4`-valency-regular multigraph `G`, `(H₁, H₂)` is a two-Hamiltonian decomposition iff
`H₁` is a Hamiltonian cycle subgraph, `H₂ = G.deleteEdges E(H₁)`, and `G.deleteEdges E(H₁)` is
connected. -/
theorem IsDegreeRegular.isTwoHamiltonianDecomposition_iff_connected_deleteEdges
    (hG : IsDegreeRegular G 4) :
    IsTwoHamiltonianDecomposition G H₁ H₂ ↔
      IsHamiltonianCycleSubgraph G H₁ ∧ H₂ = G.deleteEdges E(H₁) ∧
        (G.deleteEdges E(H₁)).Connected := by
  rw [isTwoHamiltonianDecomposition_iff_deleteEdges]
  refine and_congr_right fun h₁ ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨hHG₁, hVfin, _, hReg₁⟩ :=
    isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two.mp h₁
  rw [isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two]
  have hVdel : V(G.deleteEdges E(H₁)).Finite := by
    rw [vertexSet_deleteEdges, ← hHG₁.vertexSet_eq]; exact hVfin
  rw [and_iff_right (G.deleteEdges_isSpanningSubgraph E(H₁)), and_iff_right hVdel,
    and_iff_left (hG.deleteEdges_of_isSpanningSubgraph hHG₁ hReg₁)]

/-- Multigraph isomorphism covariance of `PaperLib.Graph.IsTwoHamiltonianDecomposition` on spanning
subgraphs. -/
theorem Iso.isTwoHamiltonianDecomposition_map_iff (Φ : G.Iso G') (h₁ : H₁ ≤s G) (h₂ : H₂ ≤s G) :
    IsTwoHamiltonianDecomposition G' (Iso.mapSpanningSubgraph Φ H₁)
        (Iso.mapSpanningSubgraph Φ H₂) ↔
      IsTwoHamiltonianDecomposition G H₁ H₂ := by
  rw [isTwoHamiltonianDecomposition_def, isTwoHamiltonianDecomposition_def,
    Iso.isHamiltonianCycleSubgraph_map_iff Φ h₁, Iso.isHamiltonianCycleSubgraph_map_iff Φ h₂,
    Iso.edgeSet_mapSpanningSubgraph Φ, Iso.edgeSet_mapSpanningSubgraph Φ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [disjoint_left, disjoint_left]
    refine ⟨fun hd e he₁ he₂ ↦ ?_, fun hd e' he₁' he₂' ↦ ?_⟩
    · let eG : E(G) := ⟨e, h₁.le.edgeSet_mono he₁⟩
      exact hd ((Φ.mem_mapEdgeSet_iff E(H₁) (Φ.edgeEquiv eG)).mpr (by simpa [eG] using he₁))
        ((Φ.mem_mapEdgeSet_iff E(H₂) (Φ.edgeEquiv eG)).mpr (by simpa [eG] using he₂))
    · let eG' : E(G') := ⟨e', Φ.mapEdgeSet_subset_edgeSet E(H₁) he₁'⟩
      exact hd ((Φ.mem_mapEdgeSet_iff E(H₁) eG').mp he₁')
        ((Φ.mem_mapEdgeSet_iff E(H₂) eG').mp he₂')
  · refine ⟨fun hu ↦ Subset.antisymm (union_subset h₁.le.edgeSet_mono h₂.le.edgeSet_mono)
      fun e heG ↦ ?_, fun hu ↦ Subset.antisymm
        (union_subset (Φ.mapEdgeSet_subset_edgeSet _) (Φ.mapEdgeSet_subset_edgeSet _))
        fun e' heG' ↦ ?_⟩
    · have hm : (Φ.edgeEquiv ⟨e, heG⟩ : β') ∈ Φ.mapEdgeSet E(H₁) ∪ Φ.mapEdgeSet E(H₂) :=
        hu.symm ▸ (Φ.edgeEquiv ⟨e, heG⟩).2
      exact hm.elim
        (fun hm₁ ↦ .inl (by simpa using (Φ.mem_mapEdgeSet_iff E(H₁) (Φ.edgeEquiv ⟨e, heG⟩)).mp hm₁))
        (fun hm₂ ↦ .inr (by simpa using (Φ.mem_mapEdgeSet_iff E(H₂) (Φ.edgeEquiv ⟨e, heG⟩)).mp hm₂))
    · have hm : (Φ.edgeEquiv.symm ⟨e', heG'⟩ : β) ∈ E(H₁) ∪ E(H₂) :=
        hu.symm ▸ (Φ.edgeEquiv.symm ⟨e', heG'⟩).2
      exact hm.elim (fun hm₁ ↦ .inl ((Φ.mem_mapEdgeSet_iff E(H₁) ⟨e', heG'⟩).mpr hm₁))
        (fun hm₂ ↦ .inr ((Φ.mem_mapEdgeSet_iff E(H₂) ⟨e', heG'⟩).mpr hm₂))

/-- Existence of a two-Hamiltonian decomposition is invariant under multigraph isomorphism. -/
theorem Iso.exists_isTwoHamiltonianDecomposition_iff (Φ : G.Iso G') :
    (∃ H₁ H₂, IsTwoHamiltonianDecomposition G H₁ H₂) ↔
      ∃ H₁' H₂', IsTwoHamiltonianDecomposition G' H₁' H₂' :=
  ⟨fun ⟨H₁, H₂, h⟩ ↦ ⟨Iso.mapSpanningSubgraph Φ H₁, Iso.mapSpanningSubgraph Φ H₂,
      (Iso.isTwoHamiltonianDecomposition_map_iff Φ
        h.1.isSpanningSubgraph h.2.1.isSpanningSubgraph).mpr h⟩,
    fun ⟨H₁', H₂', h'⟩ ↦ ⟨Iso.mapSpanningSubgraph Φ.symm H₁', Iso.mapSpanningSubgraph Φ.symm H₂',
      (Iso.isTwoHamiltonianDecomposition_map_iff Φ.symm h'.1.isSpanningSubgraph
        h'.2.1.isSpanningSubgraph).mpr h'⟩⟩

/-- Bridge between binary `PaperLib.Graph.IsTwoHamiltonianDecomposition` and `Fin 2`-indexed
`PaperLib.Graph.IsHamiltonDecomposition`. -/
theorem isTwoHamiltonianDecomposition_iff_isHamiltonDecomposition :
    IsTwoHamiltonianDecomposition G H₁ H₂ ↔ IsHamiltonDecomposition G ![H₁, H₂] := by
  have hunion : (⋃ i : Fin 2, E(![H₁, H₂] i)) = E(H₁) ∪ E(H₂) := by
    ext e; simp [Fin.exists_fin_two]
  rw [isTwoHamiltonianDecomposition_def, isHamiltonDecomposition_iff, Fin.forall_fin_two,
    hunion, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ h (by decide : (0 : Fin 2) ≠ 1)⟩
  fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]

end HamiltonicityAndDecomposition

/-! ### Concrete Non-Vacuity and Sharpness Benchmarks -/

section Benchmarks

/-- The two-loop bouquet `Graph.bouquet () (Set.univ : Set (Fin 2))` is `4`-valency-regular. -/
theorem isDegreeRegular_bouquet_fin_two :
    IsDegreeRegular (_root_.Graph.bouquet () (Set.univ : Set (Fin 2))) 4 := by
  simpa using isDegreeRegular_bouquet () (Set.finite_univ : (Set.univ : Set (Fin 2)).Finite)

private theorem isHamiltonianCycleSubgraph_bouquet_singleton (i : Fin 2) :
    IsHamiltonianCycleSubgraph (_root_.Graph.bouquet () (Set.univ : Set (Fin 2)))
      (_root_.Graph.bouquet () ({i} : Set (Fin 2))) := by
  rw [isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two]
  have hreg := isDegreeRegular_bouquet () (finite_singleton i)
  rw [ncard_singleton, mul_one] at hreg
  exact ⟨_root_.Graph.IsSpanningSubgraph.banana_mono (subset_univ {i}),
    by rw [vertexSet_bouquet]; exact finite_singleton (),
    connected_of_vertexSet_eq_singleton (vertexSet_bouquet () {i}), hreg⟩

/-- The two-loop bouquet `Graph.bouquet () (Set.univ : Set (Fin 2))` admits a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_bouquet_fin_two :
    HasHamiltonianCycle (_root_.Graph.bouquet () (Set.univ : Set (Fin 2))) :=
  ⟨_root_.Graph.bouquet () {0}, isHamiltonianCycleSubgraph_bouquet_singleton 0⟩

/-- The two-loop bouquet `Graph.bouquet () (Set.univ : Set (Fin 2))` decomposes into `{0}` and
`{1}`. -/
theorem isTwoHamiltonianDecomposition_bouquet_fin_two :
    IsTwoHamiltonianDecomposition (_root_.Graph.bouquet () (Set.univ : Set (Fin 2)))
      (_root_.Graph.bouquet () ({0} : Set (Fin 2)))
      (_root_.Graph.bouquet () ({1} : Set (Fin 2))) := by
  refine ⟨isHamiltonianCycleSubgraph_bouquet_singleton 0,
    isHamiltonianCycleSubgraph_bouquet_singleton 1, ?_, ?_⟩
  · rw [edgeSet_banana, edgeSet_banana, disjoint_singleton]; decide
  · rw [edgeSet_banana, edgeSet_banana, edgeSet_banana]; ext e; fin_cases e <;> simp

/-- The two-loop bouquet `Graph.bouquet () (Set.univ : Set (Fin 2))` has `2` Hamiltonian cycles. -/
theorem ncard_hamiltonianCycles_bouquet_fin_two :
    (hamiltonianCycles (_root_.Graph.bouquet () (Set.univ : Set (Fin 2)))).ncard = 2 := by
  let B := _root_.Graph.bouquet () (Set.univ : Set (Fin 2))
  let H₀ := _root_.Graph.bouquet () ({0} : Set (Fin 2))
  let H₁ := _root_.Graph.bouquet () ({1} : Set (Fin 2))
  have hset : hamiltonianCycles B = {H₀, H₁} := Set.ext fun H ↦ by
    simp only [mem_hamiltonianCycles_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hH ↦ ?_, fun h ↦ h.elim
      (fun h0 ↦ h0 ▸ isHamiltonianCycleSubgraph_bouquet_singleton 0)
      (fun h1 ↦ h1 ▸ isHamiltonianCycleSubgraph_bouquet_singleton 1)⟩
    have hcard : E(H).ncard = 1 := by rw [hH.ncard_edgeSet, vertexSet_bouquet, ncard_singleton]
    obtain ⟨i, hi⟩ := ncard_eq_one.mp hcard
    have hHeq : H = _root_.Graph.bouquet () {i} :=
      hi ▸ eq_bouquet_iff.mpr (hH.isSpanningSubgraph.vertexSet_eq.trans (vertexSet_bouquet () _))
    fin_cases i
    exacts [.inl hHeq, .inr hHeq]
  have hne : H₀ ≠ H₁ := fun h ↦ by
    have hE := congrArg _root_.Graph.edgeSet h; simp only [H₀, H₁, edgeSet_banana] at hE
    have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hE ▸ mem_singleton 0; simp at h0
  rw [hset, ncard_pair hne]

/-- The two-edge digon `Graph.banana false true (Set.univ : Set (Fin 2))` is `2`-valency-regular. -/
theorem isDegreeRegular_banana_fin_two :
    IsDegreeRegular (_root_.Graph.banana false true (Set.univ : Set (Fin 2))) 2 := by
  simpa using isDegreeRegular_banana Bool.false_ne_true
    (Set.finite_univ : (Set.univ : Set (Fin 2)).Finite)

/-- The two-edge digon `Graph.banana false true (Set.univ : Set (Fin 2))` admits a Hamiltonian
cycle. -/
theorem hasHamiltonianCycle_banana_fin_two :
    HasHamiltonianCycle (_root_.Graph.banana false true (Set.univ : Set (Fin 2))) := by
  refine ⟨_root_.Graph.banana false true (Set.univ : Set (Fin 2)),
    isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two.mpr ⟨.rfl, ?_, ?_,
      isDegreeRegular_banana_fin_two⟩⟩
  · rw [vertexSet_banana]; exact Set.toFinite _
  · exact componentCount_eq_one_iff.mp (componentCount_banana ⟨0, trivial⟩)

/-- The two-edge digon `Graph.banana false true (Set.univ : Set (Fin 2))` has `1` Hamiltonian
cycle subgraph. -/
theorem ncard_hamiltonianCycles_banana_fin_two :
    (hamiltonianCycles (_root_.Graph.banana false true (Set.univ : Set (Fin 2)))).ncard = 1 := by
  let D := _root_.Graph.banana false true (Set.univ : Set (Fin 2))
  have hD : IsHamiltonianCycleSubgraph D D := by
    refine isHamiltonianCycleSubgraph_iff_connected_isDegreeRegular_two.mpr ⟨.rfl, ?_, ?_,
      isDegreeRegular_banana_fin_two⟩
    · rw [vertexSet_banana]; exact Set.toFinite _
    · exact componentCount_eq_one_iff.mp (componentCount_banana ⟨0, trivial⟩)
  have hset : hamiltonianCycles D = {D} := Set.ext fun H ↦ by
    simp only [mem_hamiltonianCycles_iff, mem_singleton_iff]
    refine ⟨fun hH ↦ ?_, fun h ↦ h ▸ hD⟩
    have hcardH : E(H).ncard = 2 := by
      rw [hH.ncard_edgeSet, vertexSet_banana, ncard_pair Bool.false_ne_true]
    have hcardD : E(D).ncard = 2 := by simp [D]
    exact hH.isSpanningSubgraph.ext_of_edgeSet (Set.eq_of_subset_of_ncard_le
      hH.isSpanningSubgraph.le.edgeSet_mono (by omega)
      (by rw [edgeSet_banana]; exact Set.finite_univ))
  rw [hset, ncard_singleton]

/-- Unlike the two-edge digon, the simple complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`) has no
Hamiltonian cycle. -/
theorem not_hasHamiltonianCycle_ofSimpleGraph_top_fin_two :
    ¬ HasHamiltonianCycle (_root_.Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) := by
  rw [hasHamiltonianCycle_ofSimpleGraph_iff (by decide : Fintype.card (Fin 2) ≠ 1)]
  exact _root_.SimpleGraph.not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2)

/-- Sharpness of `Fintype.card α ≠ 1` in `hasHamiltonianCycle_ofSimpleGraph_iff` on `Unit`. -/
theorem not_hasHamiltonianCycle_ofSimpleGraph_top_unit :
    (⊤ : SimpleGraph Unit).IsHamiltonian ∧
      ¬ HasHamiltonianCycle (_root_.Graph.ofSimpleGraph (⊤ : SimpleGraph Unit)) := by
  refine ⟨_root_.SimpleGraph.IsHamiltonian.of_unique, ?_⟩
  rw [hasHamiltonianCycle_ofSimpleGraph_iff_exists_walk]; rintro ⟨_, p, hp⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons h _ => exact h.ne (Subsingleton.elim _ _)

/-- For `3 ≤ n`, `Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)` is `2`-valency-regular. -/
theorem isDegreeRegular_ofSimpleGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsDegreeRegular (_root_.Graph.ofSimpleGraph (_root_.SimpleGraph.cycleGraph n)) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [isDegreeRegular_ofSimpleGraph_iff]
  exact fun _ ↦ _root_.SimpleGraph.cycleGraph_degree_three_le

/-- For `3 ≤ n`, `Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)` admits a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_ofSimpleGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    HasHamiltonianCycle (_root_.Graph.ofSimpleGraph (_root_.SimpleGraph.cycleGraph n)) := by
  rw [hasHamiltonianCycle_ofSimpleGraph_iff (by rw [Fintype.card_fin]; omega)]
  exact _root_.SimpleGraph.isHamiltonian_cycleGraph hn

end Benchmarks

end PaperLib.Graph
