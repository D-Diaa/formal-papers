module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Kasteleyn Pfaffian Orientations and Perfect Matching Determinants

Formalization of Kasteleyn's Pfaffian orientation theory on finite simple graphs, proving that the
determinant of the Kasteleyn skew-adjacency matrix equals the square of the number of perfect
matchings, together with the bipartite reduction and a concrete non-vacuity witness on
`SimpleGraph.cycleGraph 4`.

## Main declarations
- `Combinatorics.KasteleynConleyBellman.IsSkewOrientation`,
  `Combinatorics.KasteleynConleyBellman.kasteleynSkewAdjacency`,
  `Combinatorics.KasteleynConleyBellman.kasteleynSkewAdjacency_transpose`: skew orientations and
  skew-adjacency matrices on simple graphs.
- `Combinatorics.KasteleynConleyBellman.IsAlternatingCycle`,
  `Combinatorics.KasteleynConleyBellman.IsPfaffianOrientation`,
  `Combinatorics.KasteleynConleyBellman.isPfaffianOrientation_map_iso_iff`,
  `Combinatorics.KasteleynConleyBellman.isPfaffianOrientation_gauge_iff`: alternating cycles,
  Pfaffian orientations, graph-isomorphism invariance, and vertex-sign gauge invariance.
- `Combinatorics.KasteleynConleyBellman.kasteleynSkewAdjacency_det_eq_matchingSq`: Kasteleyn's
  determinant theorem `det K(G, σ) = (#PerfectMatchings(G)) ^ 2`.
- `Combinatorics.KasteleynConleyBellman.bipartiteKasteleynMatrix`,
  `Combinatorics.KasteleynConleyBellman.kasteleynSkewAdjacency_det_eq_bipartite_det_sq`,
  `Combinatorics.KasteleynConleyBellman.abs_bipartiteKasteleynMatrix_det_eq_matching`: bipartite
  Kasteleyn matrix and `|det B| = #PerfectMatchings(G)`.
- `Combinatorics.KasteleynConleyBellman.cycle4Sign`,
  `Combinatorics.KasteleynConleyBellman.isPfaffianOrientation_cycle4Sign`,
  `Combinatorics.KasteleynConleyBellman.cycle4_kasteleynSkewAdjacency_det`,
  `Combinatorics.KasteleynConleyBellman.cycle4_perfectMatching_card`: explicit Pfaffian witness on
  `SimpleGraph.cycleGraph 4`.
-/

public section

namespace Combinatorics.KasteleynConleyBellman

section PfaffianOrientation
variable {V W : Type*}

/-- A skew orientation of `G` assigns `±1` to oriented edges, satisfies `σ v u = -σ u v`,
and vanishes on non-edges. -/
def IsSkewOrientation (G : SimpleGraph V) (σ : V → V → ℤ) : Prop :=
  (∀ u v, G.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
  (∀ u v, σ v u = -σ u v) ∧ (∀ u v, ¬ G.Adj u v → σ u v = 0)

/-- Characterization of `IsSkewOrientation` by its three defining conditions. -/
theorem isSkewOrientation_iff (G : SimpleGraph V) (σ : V → V → ℤ) :
    IsSkewOrientation G σ ↔ (∀ u v, G.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
      (∀ u v, σ v u = -σ u v) ∧ (∀ u v, ¬ G.Adj u v → σ u v = 0) := by
  unfold IsSkewOrientation; exact Iff.rfl

/-- Definitional equality for `IsSkewOrientation`. -/
theorem isSkewOrientation_def (G : SimpleGraph V) (σ : V → V → ℤ) :
    IsSkewOrientation G σ = ((∀ u v, G.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
      (∀ u v, σ v u = -σ u v) ∧ (∀ u v, ¬ G.Adj u v → σ u v = 0)) :=
  propext (isSkewOrientation_iff G σ)

variable {G : SimpleGraph V} {H : SimpleGraph W} {σ : V → V → ℤ}

/-- A skew orientation takes values in `{1, -1}` on adjacent vertices. -/
theorem IsSkewOrientation.adj_eq_one_or_neg_one (h : IsSkewOrientation G σ) {u v : V}
    (ha : G.Adj u v) : σ u v = 1 ∨ σ u v = -1 := h.1 u v ha

/-- A skew orientation is antisymmetric in its two vertex arguments. -/
theorem IsSkewOrientation.skew (h : IsSkewOrientation G σ) (u v : V) : σ v u = -σ u v := h.2.1 u v

/-- A skew orientation vanishes on the diagonal. -/
theorem IsSkewOrientation.self_eq_zero (h : IsSkewOrientation G σ) (u : V) : σ u u = 0 :=
  h.2.2 u u (G.loopless.irrefl u)

/-- A skew orientation vanishes on non-adjacent vertex pairs. -/
theorem IsSkewOrientation.not_adj (h : IsSkewOrientation G σ) {u v : V} (ha : ¬ G.Adj u v) :
    σ u v = 0 := h.2.2 u v ha

/-- Negating all signs of a skew orientation yields a skew orientation. -/
theorem IsSkewOrientation.neg (h : IsSkewOrientation G σ) :
    IsSkewOrientation G (fun u v ↦ -σ u v) :=
  ⟨fun u v ha ↦ by rcases h.1 u v ha with h1 | h1 <;> simp [h1],
   fun u v ↦ by simp [h.2.1 u v], fun u v ha ↦ by simp [h.2.2 u v ha]⟩

/-- Transporting a skew orientation along a graph isomorphism preserves the skew property. -/
theorem IsSkewOrientation.map_iso (e : G ≃g H) (h : IsSkewOrientation G σ) :
    IsSkewOrientation H (fun u v ↦ σ (e.symm u) (e.symm v)) :=
  ⟨fun _ _ ha ↦ h.1 _ _ (e.symm.map_rel_iff.mpr ha), fun _ _ ↦ h.2.1 _ _,
   fun _ _ ha ↦ h.2.2 _ _ fun h' ↦ ha (e.symm.map_rel_iff.mp h')⟩

/-- Rescaling a skew orientation by a `±1`-valued vertex gauge preserves the skew property. -/
theorem IsSkewOrientation.gauge (h : IsSkewOrientation G σ) {ε : V → ℤ}
    (hε : ∀ v, ε v = 1 ∨ ε v = -1) : IsSkewOrientation G (fun u v ↦ ε u * ε v * σ u v) :=
  ⟨fun u v ha ↦ by
      rcases hε u with hu | hu <;> rcases hε v with hv | hv <;>
        rcases h.1 u v ha with hs | hs <;> simp [hu, hv, hs],
   fun u v ↦ by dsimp only; rw [h.2.1 u v]; ring, fun u v ha ↦ by simp [h.2.2 u v ha]⟩

/-- The Kasteleyn skew-adjacency matrix of `G` with respect to orientation `σ`. -/
noncomputable def kasteleynSkewAdjacency (G : SimpleGraph V) (σ : V → V → ℤ) : Matrix V V ℤ :=
  let _ := Classical.decRel G.Adj
  Matrix.of fun u v ↦ if G.Adj u v then σ u v else 0

/-- Entry evaluation of `kasteleynSkewAdjacency` on adjacent vertices. -/
@[simp] theorem kasteleynSkewAdjacency_apply_of_adj {u v : V} (h : G.Adj u v) :
    kasteleynSkewAdjacency G σ u v = σ u v := by classical simp [kasteleynSkewAdjacency, h]

/-- Entry evaluation of `kasteleynSkewAdjacency` on non-adjacent vertices. -/
@[simp] theorem kasteleynSkewAdjacency_apply_of_not_adj {u v : V} (h : ¬ G.Adj u v) :
    kasteleynSkewAdjacency G σ u v = 0 := by classical simp [kasteleynSkewAdjacency, h]

/-- Definitional formula for `kasteleynSkewAdjacency`. -/
theorem kasteleynSkewAdjacency_def (G : SimpleGraph V) (σ : V → V → ℤ) :
    kasteleynSkewAdjacency G σ = let _ := Classical.decRel G.Adj
      Matrix.of fun u v ↦ if G.Adj u v then σ u v else 0 := by
  ext u v; by_cases h : G.Adj u v <;> simp [h]

/-- For a skew orientation, `kasteleynSkewAdjacency G σ` equals `Matrix.of σ`. -/
theorem kasteleynSkewAdjacency_eq_of_isSkewOrientation (hσ : IsSkewOrientation G σ) :
    kasteleynSkewAdjacency G σ = Matrix.of σ := by
  ext u v; by_cases h : G.Adj u v <;> simp [h, hσ.not_adj]

/-- Entry evaluation of `kasteleynSkewAdjacency` for a skew orientation. -/
@[simp] theorem kasteleynSkewAdjacency_apply (hσ : IsSkewOrientation G σ) (u v : V) :
    kasteleynSkewAdjacency G σ u v = σ u v := by
  rw [kasteleynSkewAdjacency_eq_of_isSkewOrientation hσ, Matrix.of_apply]

/-- The Kasteleyn skew-adjacency matrix of a skew orientation is skew-symmetric. -/
theorem kasteleynSkewAdjacency_transpose (hσ : IsSkewOrientation G σ) :
    Matrix.transpose (kasteleynSkewAdjacency G σ) = -kasteleynSkewAdjacency G σ := by
  ext u v; simp [hσ, hσ.skew u v]

/-- An injective cycle `v : Fin (2 * k) → V` (`2 ≤ k`) is alternating in `G` if its even-indexed
edges `{v (2i), v (2i+1)}` extend to a perfect matching of `G`. -/
def IsAlternatingCycle (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (v : Fin (2 * k) → V) : Prop :=
  2 ≤ k ∧ Function.Injective v ∧
  (∀ i : Fin (2 * k), G.Adj (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∧
  ∃ M : G.Subgraph, M.IsPerfectMatching ∧
    ∀ i : Fin k, M.Adj (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩)

/-- Characterization of `IsAlternatingCycle` by injectivity, cyclic adjacency, and matching
extension. -/
theorem isAlternatingCycle_iff (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (v : Fin (2 * k) → V) :
    IsAlternatingCycle G hk v ↔ Function.Injective v ∧
      (∀ i : Fin (2 * k), G.Adj (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        ∀ i : Fin k, M.Adj (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩) := by
  unfold IsAlternatingCycle; simp only [hk, true_and]

/-- Definitional equality for `IsAlternatingCycle`. -/
theorem isAlternatingCycle_def (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (v : Fin (2 * k) → V) :
    IsAlternatingCycle G hk v = (2 ≤ k ∧ Function.Injective v ∧
      (∀ i : Fin (2 * k), G.Adj (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        ∀ i : Fin k, M.Adj (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩)) := by
  unfold IsAlternatingCycle; rfl

/-- The vertex map of an alternating cycle is injective. -/
theorem IsAlternatingCycle.injective {k : ℕ} {hk : 2 ≤ k} {v : Fin (2 * k) → V}
    (hv : IsAlternatingCycle G hk v) : Function.Injective v := hv.2.1

/-- Consecutive vertices along an alternating cycle are adjacent in `G`. -/
theorem IsAlternatingCycle.adj {k : ℕ} {hk : 2 ≤ k} {v : Fin (2 * k) → V}
    (hv : IsAlternatingCycle G hk v) (i : Fin (2 * k)) :
    G.Adj (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := hv.2.2.1 i

/-- An alternating cycle extends to a perfect matching of `G` containing all even-indexed edges. -/
theorem IsAlternatingCycle.exists_perfectMatching {k : ℕ} {hk : 2 ≤ k} {v : Fin (2 * k) → V}
    (hv : IsAlternatingCycle G hk v) : ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ i : Fin k, M.Adj (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩) := hv.2.2.2

/-- A graph isomorphism carries alternating cycles to alternating cycles. -/
theorem IsAlternatingCycle.map_iso (e : G ≃g H) {k : ℕ} {hk : 2 ≤ k} {v : Fin (2 * k) → V}
    (hv : IsAlternatingCycle G hk v) : IsAlternatingCycle H hk (e ∘ v) := by
  obtain ⟨M, hM, hadj⟩ := hv.exists_perfectMatching
  refine ⟨hk, e.injective.comp hv.injective, fun i ↦ e.map_rel_iff.mpr (hv.adj i),
    ⟨e '' M.verts, fun u w ↦ M.Adj (e.symm u) (e.symm w),
      fun h ↦ e.symm.map_rel_iff.mp (M.adj_sub h),
      fun h ↦ ⟨_, M.edge_vert h, e.apply_symm_apply _⟩, ⟨fun _ _ h ↦ M.symm.symm _ _ h⟩⟩,
    SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun u ↦ ?_, fun i ↦ by simpa using hadj i⟩
  obtain ⟨w, hw, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM (e.symm u)
  exact ⟨e w, by simpa using hw, fun y hy ↦ e.symm.injective (by simpa using hu (e.symm y) hy)⟩

/-- A skew orientation `σ` of `G` is Pfaffian if every alternating cycle of length `2k ≥ 4`
has edge-sign product `-1`. -/
def IsPfaffianOrientation (G : SimpleGraph V) (σ : V → V → ℤ) : Prop :=
  IsSkewOrientation G σ ∧ ∀ {k : ℕ} (hk : 2 ≤ k) (v : Fin (2 * k) → V),
    IsAlternatingCycle G hk v →
      (∏ i : Fin (2 * k), σ (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) = -1

/-- Characterization of `IsPfaffianOrientation` by skewness and alternating-cycle sign products. -/
theorem isPfaffianOrientation_iff (G : SimpleGraph V) (σ : V → V → ℤ) :
    IsPfaffianOrientation G σ ↔ IsSkewOrientation G σ ∧
      ∀ {k : ℕ} (hk : 2 ≤ k) (v : Fin (2 * k) → V), IsAlternatingCycle G hk v →
        (∏ i : Fin (2 * k), σ (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) = -1 := by
  unfold IsPfaffianOrientation; exact Iff.rfl

/-- Definitional equality for `IsPfaffianOrientation`. -/
theorem isPfaffianOrientation_def (G : SimpleGraph V) (σ : V → V → ℤ) :
    IsPfaffianOrientation G σ = (IsSkewOrientation G σ ∧
      ∀ {k : ℕ} (hk : 2 ≤ k) (v : Fin (2 * k) → V), IsAlternatingCycle G hk v →
        (∏ i : Fin (2 * k), σ (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) = -1) :=
  propext (isPfaffianOrientation_iff G σ)

/-- Every Pfaffian orientation is a skew orientation. -/
theorem IsPfaffianOrientation.isSkewOrientation (h : IsPfaffianOrientation G σ) :
    IsSkewOrientation G σ := h.1

/-- Under a Pfaffian orientation, every alternating cycle has cyclic edge-sign product `-1`. -/
theorem IsPfaffianOrientation.prod_alternatingCycle_eq_neg_one (h : IsPfaffianOrientation G σ)
    {k : ℕ} (hk : 2 ≤ k) {v : Fin (2 * k) → V} (hv : IsAlternatingCycle G hk v) :
    (∏ i : Fin (2 * k), σ (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) = -1 :=
  h.2 hk v hv

/-- Transporting a Pfaffian orientation along a graph isomorphism yields a Pfaffian orientation. -/
theorem IsPfaffianOrientation.map_iso (e : G ≃g H) (h : IsPfaffianOrientation G σ) :
    IsPfaffianOrientation H (fun u v ↦ σ (e.symm u) (e.symm v)) :=
  ⟨h.isSkewOrientation.map_iso e, fun hk _ hv ↦ by
    simpa using h.prod_alternatingCycle_eq_neg_one hk (hv.map_iso e.symm)⟩

/-- Pfaffianity is invariant under transport along a graph isomorphism. -/
theorem isPfaffianOrientation_map_iso_iff (e : G ≃g H) (σ : V → V → ℤ) :
    IsPfaffianOrientation H (fun u v ↦ σ (e.symm u) (e.symm v)) ↔ IsPfaffianOrientation G σ :=
  ⟨fun h ↦ by
    have h' := h.map_iso e.symm
    rwa [show (fun u v ↦ σ (e.symm (e.symm.symm u)) (e.symm (e.symm.symm v))) = σ from
      funext fun _ ↦ funext fun _ ↦ by simp] at h', fun h ↦ h.map_iso e⟩

/-- Rescaling a Pfaffian orientation by a `±1`-valued vertex gauge preserves Pfaffianity. -/
theorem IsPfaffianOrientation.gauge (h : IsPfaffianOrientation G σ) {ε : V → ℤ}
    (hε : ∀ v, ε v = 1 ∨ ε v = -1) : IsPfaffianOrientation G (fun u v ↦ ε u * ε v * σ u v) := by
  refine ⟨h.isSkewOrientation.gauge hε, fun {k} hk v hv ↦ ?_⟩
  let _ : NeZero (2 * k) := ⟨by omega⟩
  have hfin : ∀ i : Fin (2 * k),
      (⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i + 1 :=
    fun i ↦ Fin.ext (by simp [Fin.val_add])
  have hsh : (∏ i : Fin (2 * k), ε (v (i + 1))) = ∏ i : Fin (2 * k), ε (v i) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (2 * k))) (fun i ↦ ε (v i))
  have hsq : (∏ i : Fin (2 * k), ε (v i)) * (∏ i : Fin (2 * k), ε (v i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rcases hε (v i) with hi | hi <;> simp [hi]
  have hb := h.prod_alternatingCycle_eq_neg_one hk hv
  simp only [hfin] at hb ⊢; simp only [Finset.prod_mul_distrib, hsh, hsq, one_mul, hb]

/-- Pfaffianity is invariant under `±1`-valued vertex gauge transformations. -/
theorem isPfaffianOrientation_gauge_iff (σ : V → V → ℤ) {ε : V → ℤ}
    (hε : ∀ v, ε v = 1 ∨ ε v = -1) :
    IsPfaffianOrientation G (fun u v ↦ ε u * ε v * σ u v) ↔ IsPfaffianOrientation G σ :=
  ⟨fun h ↦ by
    have h' := h.gauge hε
    rwa [show (fun u v ↦ ε u * ε v * (ε u * ε v * σ u v)) = σ from funext fun u ↦ funext fun v ↦
      by rcases hε u with hu | hu <;> rcases hε v with hv | hv <;> simp [hu, hv]] at h',
   fun h ↦ h.gauge hε⟩

/-- Scoped `DecidablePred` for `IsPerfectMatching` on finite graphs. -/
noncomputable scoped instance instDecidablePredIsPerfectMatching [Fintype V] :
    DecidablePred (SimpleGraph.Subgraph.IsPerfectMatching : G.Subgraph → Prop) := fun M ↦
  let _ := Classical.decRel M.Adj
  decidable_of_iff (∀ v : V, (Finset.univ.filter (fun w ↦ M.Adj v w)).card = 1)
    ⟨fun h ↦ SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (h v)
      exact ⟨w, (Finset.mem_filter.mp (hw ▸ Finset.mem_singleton_self w)).2, fun y hy ↦ by
        have hm := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
        rwa [hw, Finset.mem_singleton] at hm⟩,
    fun h v ↦ by
      obtain ⟨w, hw, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp h v
      exact Finset.card_eq_one.mpr ⟨w, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
          fun y hy ↦ hu y (Finset.mem_filter.mp hy).2⟩⟩⟩

/-- Scoped `Fintype` instance on perfect matchings of a finite simple graph. -/
noncomputable scoped instance instFintypePerfectMatching [Finite V] (G : SimpleGraph V) :
    Fintype {M : G.Subgraph // M.IsPerfectMatching} := Fintype.ofFinite _

/-! ### Proof of Kasteleyn's Determinant Theorem -/

section KasteleynProof
open Equiv.Perm Finset
variable [Fintype V] [DecidableEq V]

private def permWeight (σ : V → V → ℤ) (f : Equiv.Perm V) : ℤ :=
  (f.sign : ℤ) * ∏ v : V, σ v (f v)

private def adjPerms (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Equiv.Perm V) :=
  univ.filter fun f ↦ ∀ v, G.Adj v (f v)

private def oddCycles (f : Equiv.Perm V) : Finset (Equiv.Perm V) :=
  f.cycleFactorsFinset.filter fun c ↦ Odd c.support.card

private theorem det_kasteleyn_eq_sum_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → V → ℤ) (hσ : IsSkewOrientation G σ) :
    (kasteleynSkewAdjacency G σ).det = ∑ f ∈ adjPerms G, permWeight σ f := by
  classical
  rw [Matrix.det_apply, ← sum_filter_add_sum_filter_not (s := univ)
    (p := fun f : Equiv.Perm V ↦ ∀ v, G.Adj v (f v))]
  have h0 : (∑ f ∈ univ.filter (fun f : Equiv.Perm V ↦ ¬ ∀ v, G.Adj v (f v)),
      (sign f : ℤˣ) • ∏ v : V, kasteleynSkewAdjacency G σ (f v) v) = 0 :=
    sum_eq_zero fun f hf ↦ by
      obtain ⟨v, hv⟩ := not_forall.mp (mem_filter.mp hf).2
      have hp : (∏ u : V, kasteleynSkewAdjacency G σ (f u) u) = 0 :=
        prod_eq_zero (mem_univ v)
          (kasteleynSkewAdjacency_apply_of_not_adj fun h ↦ hv ((G.adj_comm _ _).mp h))
      simp [hp]
  rw [h0, add_zero]
  refine sum_bij (fun f _ ↦ f⁻¹) (fun f hf ↦ mem_filter.mpr ⟨mem_univ _, fun v ↦ by
      simpa using (G.adj_comm _ _).mp ((mem_filter.mp hf).2 (f⁻¹ v))⟩)
    (fun _ _ _ _ h ↦ inv_injective h) (fun f hf ↦ ⟨f⁻¹, mem_filter.mpr ⟨mem_univ _, fun v ↦ by
      simpa using (G.adj_comm _ _).mp ((mem_filter.mp hf).2 (f⁻¹ v))⟩, inv_inv f⟩) fun f _ ↦ ?_
  have hp : (∏ v : V, kasteleynSkewAdjacency G σ (f v) v) = ∏ v : V, σ v (f⁻¹ v) := by
    rw [← Equiv.prod_comp f⁻¹ (fun v ↦ kasteleynSkewAdjacency G σ (f v) v)]
    exact prod_congr rfl fun v _ ↦ by simp [hσ]
  simp [permWeight, Units.smul_def, hp]

private theorem cycleOf_eq_of_mem_cycleFactors {f c : Equiv.Perm V}
    (hc : c ∈ f.cycleFactorsFinset) {x : V} (hx : x ∈ c.support) : f.cycleOf x = c := by
  have hxs : x ∈ f.support := by
    rw [mem_support, ← (mem_cycleFactorsFinset_iff.mp hc).2 x hx]; exact mem_support.mp hx
  by_contra hne
  exact disjoint_left.mp (f.cycleFactorsFinset_pairwise_disjoint
    (cycleOf_mem_cycleFactorsFinset_iff.mpr hxs) hc hne).disjoint_support
    (by rw [mem_support, cycleOf_apply_self]; exact mem_support.mp hxs) hx

private theorem isCycle_pow_eq_self_iff {c : Equiv.Perm V} (hc : c.IsCycle) {x₀ : V}
    (hx₀ : x₀ ∈ c.support) {n : ℕ} : (c ^ n) x₀ = x₀ ↔ c.support.card ∣ n := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq⟩ ↦ by
    have ho : c ^ c.support.card = 1 := by rw [← hc.orderOf, pow_orderOf_eq_one]
    rw [hq, pow_mul, ho, one_pow]; rfl⟩
  rw [← hc.orderOf]; refine orderOf_dvd_of_pow_eq_one (Equiv.ext fun y ↦ ?_)
  by_cases hy : y ∈ c.support
  · obtain ⟨m, rfl⟩ := hc.exists_pow_eq (mem_support.mp hx₀) (mem_support.mp hy)
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hp]; rfl
  · exact notMem_support.mp fun hm ↦ hy (support_pow_le c n hm)

private theorem revOddCycle_spec [LinearOrder V] {f : Equiv.Perm V} (h : (oddCycles f).Nonempty) :
    let v₀ := ((oddCycles f).biUnion Equiv.Perm.support).min' (by
      obtain ⟨c, hc⟩ := h
      obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp (mem_filter.mp hc).1).1.nonempty_support
      exact ⟨x, mem_biUnion.mpr ⟨c, hc, hx⟩⟩)
    let c₀ := f.cycleOf v₀; let f' := c₀⁻¹ * (c₀⁻¹ * f)
    c₀ ∈ oddCycles f ∧ v₀ ∈ c₀.support ∧ (∀ x ∈ c₀.support, f' x = c₀⁻¹ x) ∧
    (∀ x ∉ c₀.support, f' x = f x) ∧
    f'.cycleFactorsFinset = insert c₀⁻¹ (f.cycleFactorsFinset.erase c₀) ∧
    oddCycles f' = insert c₀⁻¹ ((oddCycles f).erase c₀) := by
  intro v₀ c₀ f'
  obtain ⟨c₁, hc₁, hv₀⟩ := mem_biUnion.mp (min'_mem ((oddCycles f).biUnion Equiv.Perm.support) _)
  have heqc : c₀ = c₁ := cycleOf_eq_of_mem_cycleFactors (mem_filter.mp hc₁).1 hv₀
  have hc₀_odd_mem : c₀ ∈ oddCycles f := heqc ▸ hc₁
  have hv₀_c₀ : v₀ ∈ c₀.support := heqc ▸ hv₀
  obtain ⟨hc₀_fac, hc₀_odd⟩ := mem_filter.mp hc₀_odd_mem
  have hc₀_cyc : c₀.IsCycle := (mem_cycleFactorsFinset_iff.mp hc₀_fac).1
  set g : Equiv.Perm V := c₀⁻¹ * f
  have hpw_disj : ((f.cycleFactorsFinset.erase c₀ : Finset (Equiv.Perm V)) :
      Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint :=
    f.cycleFactorsFinset_pairwise_disjoint.mono (erase_subset c₀ _)
  have hpw_comm : ((f.cycleFactorsFinset.erase c₀ : Finset (Equiv.Perm V)) :
      Set (Equiv.Perm V)).Pairwise Commute := fun _ ha _ hb hab ↦ (hpw_disj ha hb hab).commute
  have hg_prod : g = (f.cycleFactorsFinset.erase c₀).noncommProd id hpw_comm := by
    have hcf := mul_noncommProd_erase f.cycleFactorsFinset hc₀_fac (f := id)
      (comm := f.cycleFactorsFinset_mem_commute)
    change id c₀ * _ = f.cycleFactorsFinset.noncommProd id _ at hcf
    rw [id_eq, f.cycleFactorsFinset_noncommProd] at hcf; exact (eq_inv_mul_of_mul_eq hcf).symm
  have hg_fix : ∀ x ∈ c₀.support, g x = x := fun x hx ↦ by
    rw [hg_prod]; exact noncommProd_induction _ id hpw_comm (fun p ↦ p x = x)
      (fun _ _ ha hb ↦ by simp [ha, hb]) rfl fun c hc ↦ notMem_support.mp (disjoint_left.mp
        (f.cycleFactorsFinset_pairwise_disjoint hc₀_fac (mem_erase.mp hc).2
          (mem_erase.mp hc).1.symm).disjoint_support hx)
  have hdisj : Equiv.Perm.Disjoint c₀⁻¹ g := disjoint_iff_eq_or_eq.mpr fun x ↦
    if hx : x ∈ c₀.support then Or.inr (hg_fix x hx)
    else Or.inl (notMem_support.mp (by rw [support_inv]; exact hx))
  have h3 : f'.cycleFactorsFinset = insert c₀⁻¹ (f.cycleFactorsFinset.erase c₀) := by
    have hg_fac : g.cycleFactorsFinset = f.cycleFactorsFinset.erase c₀ :=
      cycleFactorsFinset_eq_finset.mpr ⟨fun c hc ↦ (mem_cycleFactorsFinset_iff.mp
        (mem_erase.mp hc).2).1, hpw_disj, hg_prod.symm⟩
    rw [show f' = c₀⁻¹ * g from rfl, hdisj.cycleFactorsFinset_mul_eq_union,
      IsCycle.cycleFactorsFinset_eq_singleton hc₀_cyc.inv, hg_fac, singleton_union]
  refine ⟨hc₀_odd_mem, hv₀_c₀, fun x hx ↦ by
      rw [show f' = c₀⁻¹ * g from rfl, Equiv.Perm.mul_apply, hg_fix x hx],
    fun x hx ↦ ?_, h3, ?_⟩
  · have hfn : f x ∉ c₀.support := fun hm ↦ hx <| by
      have hi : c₀⁻¹ (f x) ∈ c₀.support :=
        support_inv c₀ ▸ apply_mem_support.mpr (support_inv c₀ ▸ hm)
      have heq := (mem_cycleFactorsFinset_iff.mp hc₀_fac).2 _ hi
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, coe_one, id_eq] at heq; rwa [f.injective heq]
    have hfix : c₀⁻¹ (f x) = f x := notMem_support.mp (by rw [support_inv]; exact hfn)
    rw [show f' x = c₀⁻¹ (c₀⁻¹ (f x)) from rfl, hfix, hfix]
  · ext c; simp only [oddCycles, h3, mem_filter, mem_insert, mem_erase]
    rcases eq_or_ne c c₀⁻¹ with rfl | hne
    · simp [support_inv, hc₀_odd]
    · simp only [hne, false_or]; tauto

private theorem sum_oddCyclePerms_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → V → ℤ) (hσ : IsSkewOrientation G σ) :
    ∑ f ∈ (adjPerms G).filter (fun f ↦ (oddCycles f).Nonempty), permWeight σ f = 0 := by
  let e := (Fintype.truncEquivFin V).out
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  let minV : ∀ f : Equiv.Perm V, (oddCycles f).Nonempty → V := fun f h ↦
    ((oddCycles f).biUnion Equiv.Perm.support).min' (by
      obtain ⟨c, hc⟩ := h
      obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp (mem_filter.mp hc).1).1.nonempty_support
      exact ⟨x, mem_biUnion.mpr ⟨c, hc, hx⟩⟩)
  let rev : Equiv.Perm V → Equiv.Perm V := fun f ↦
    if h : (oddCycles f).Nonempty then let c₀ := f.cycleOf (minV f h); c₀⁻¹ * (c₀⁻¹ * f) else f
  refine sum_involution (fun f _ ↦ rev f) (fun f hf ↦ ?_) (fun f hf _ ↦ ?_)
    (fun f hf ↦ ?_) (fun f hf ↦ ?_)
  · obtain ⟨_, ho⟩ := mem_filter.mp hf; obtain ⟨hc₀, _, h1, h2, _, _⟩ := revOddCycle_spec ho
    set c₀ := f.cycleOf (minV f ho); have hfac := (mem_filter.mp hc₀).1
    have hrev : rev f = c₀⁻¹ * (c₀⁻¹ * f) := dite_eq_left ho
    have hsign : (rev f).sign = f.sign := by
      rw [hrev, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, sign_inv, ← mul_assoc]; simp
    have hpin : (∏ x ∈ c₀.support, σ x (rev f x)) = -∏ x ∈ c₀.support, σ x (f x) := by
      have hbij : (∏ x ∈ c₀.support, σ x (c₀⁻¹ x)) = ∏ x ∈ c₀.support, σ (c₀ x) x :=
        prod_bij (fun x _ ↦ c₀⁻¹ x)
          (fun _ hx ↦ support_inv c₀ ▸ apply_mem_support.mpr (support_inv c₀ ▸ hx))
          (fun _ _ _ _ h ↦ c₀⁻¹.injective h)
          (fun y hy ↦ ⟨c₀ y, apply_mem_support.mpr hy, by simp⟩) (fun _ _ ↦ by simp)
      have hl : (∏ x ∈ c₀.support, σ x (rev f x)) = ∏ x ∈ c₀.support, σ x (c₀⁻¹ x) :=
        prod_congr rfl fun x hx ↦ by rw [hrev, h1 x hx]
      have hr : (∏ x ∈ c₀.support, σ x (f x)) = ∏ x ∈ c₀.support, σ x (c₀ x) :=
        prod_congr rfl fun x hx ↦ by rw [(mem_cycleFactorsFinset_iff.mp hfac).2 x hx]
      rw [hl, hr, hbij, prod_congr rfl (fun x _ ↦ hσ.skew x (c₀ x)), prod_neg,
        (mem_filter.mp hc₀).2.neg_one_pow, neg_one_mul]
    have hpout : (∏ x ∈ univ \ c₀.support, σ x (rev f x)) = ∏ x ∈ univ \ c₀.support, σ x (f x) :=
      prod_congr rfl fun x hx ↦ by rw [hrev, h2 x (mem_sdiff.mp hx).2]
    have hsp : ∀ g : Equiv.Perm V, (∏ x : V, σ x (g x)) =
        (∏ x ∈ c₀.support, σ x (g x)) * (∏ x ∈ univ \ c₀.support, σ x (g x)) :=
      fun g ↦ (prod_sdiff (subset_univ c₀.support)).symm.trans (mul_comm _ _)
    simp only [permWeight, hsign, hsp (rev f), hsp f, hpin, hpout]; ring
  · obtain ⟨_, ho⟩ := mem_filter.mp hf; obtain ⟨hc₀, hv₀, h1, _, _, _⟩ := revOddCycle_spec ho
    set v₀ := minV f ho; set c₀ := f.cycleOf v₀; have hfac := (mem_filter.mp hc₀).1
    intro heq; have hv := congrArg (fun p : Equiv.Perm V ↦ p v₀) heq
    rw [show rev f = c₀⁻¹ * (c₀⁻¹ * f) from dite_eq_left ho, h1 v₀ hv₀,
      ((mem_cycleFactorsFinset_iff.mp hfac).2 v₀ hv₀).symm] at hv
    have hp2 : (c₀ ^ 2) v₀ = v₀ := by
      rw [sq, Equiv.Perm.mul_apply, ← hv]; exact Equiv.apply_symm_apply c₀ v₀
    have hcyc := (mem_cycleFactorsFinset_iff.mp hfac).1
    have h2 : c₀.support.card = 2 := le_antisymm
      (Nat.le_of_dvd (by decide) ((isCycle_pow_eq_self_iff hcyc hv₀).mp hp2))
      hcyc.two_le_card_support
    exact (by decide : ¬ Odd 2) (h2 ▸ (mem_filter.mp hc₀).2)
  · obtain ⟨ha, ho⟩ := mem_filter.mp hf
    simp only [adjPerms, mem_filter, mem_univ, true_and] at ha ⊢
    obtain ⟨hc₀, _, h1, h2, _, h4⟩ := revOddCycle_spec ho
    set c₀ := f.cycleOf (minV f ho); have hrev : rev f = c₀⁻¹ * (c₀⁻¹ * f) := dite_eq_left ho
    refine ⟨fun x ↦ ?_, ⟨c₀⁻¹, hrev ▸ h4 ▸ mem_insert_self _ _⟩⟩
    by_cases hx : x ∈ c₀.support
    · rw [hrev, h1 x hx]
      have hx' : c₀⁻¹ x ∈ c₀.support := support_inv c₀ ▸ apply_mem_support.mpr (support_inv c₀ ▸ hx)
      have h' := ha (c₀⁻¹ x)
      rw [← (mem_cycleFactorsFinset_iff.mp (mem_filter.mp hc₀).1).2 _ hx',
        show c₀ (c₀⁻¹ x) = x from Equiv.apply_symm_apply c₀ x] at h'
      exact (G.adj_comm _ _).mp h'
    · rw [hrev, h2 x hx]; exact ha x
  · obtain ⟨_, ho⟩ := mem_filter.mp hf; obtain ⟨hc₀, hv₀, _, _, h3, h4⟩ := revOddCycle_spec ho
    set v₀ := minV f ho; set c₀ := f.cycleOf v₀; have hrev1 : rev f = c₀⁻¹ * (c₀⁻¹ * f) :=
      dite_eq_left ho
    have ho' : (oddCycles (rev f)).Nonempty := ⟨c₀⁻¹, hrev1 ▸ h4 ▸ mem_insert_self _ _⟩
    have hmin : minV (rev f) ho' = v₀ := by
      dsimp [minV]; congr 1; ext x; simp only [mem_biUnion, hrev1, h4, mem_insert, mem_erase]
      refine ⟨fun ⟨c, hc, hx⟩ ↦ ?_, fun ⟨c, hc, hx⟩ ↦ ?_⟩
      · rcases hc with rfl | ⟨_, hc⟩
        · exact ⟨c₀, hc₀, support_inv c₀ ▸ hx⟩
        · exact ⟨c, hc, hx⟩
      · rcases eq_or_ne c c₀ with rfl | hne
        · exact ⟨c₀⁻¹, Or.inl rfl, (support_inv c₀).symm ▸ hx⟩
        · exact ⟨c, Or.inr ⟨hne, hc⟩, hx⟩
    have hc₀' : (rev f).cycleOf v₀ = c₀⁻¹ := cycleOf_eq_of_mem_cycleFactors
      (hrev1 ▸ h3 ▸ mem_insert_self _ _) ((support_inv c₀).symm ▸ hv₀)
    have hrev2 : rev (rev f) = ((rev f).cycleOf (minV (rev f) ho'))⁻¹ *
        (((rev f).cycleOf (minV (rev f) ho'))⁻¹ * rev f) := dite_eq_left ho'
    rw [hrev2, hmin, hc₀', inv_inv, hrev1]; simp

private theorem sign_noncommProd_eq_prod (s : Finset (Equiv.Perm V))
    (hcomm : (s : Set (Equiv.Perm V)).Pairwise Commute) :
    ((s.noncommProd id hcomm).sign : ℤ) = ∏ c ∈ s, (c.sign : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [noncommProd_empty, Equiv.Perm.sign_one]; simp
  | @insert c s hc ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hc, id_eq, Equiv.Perm.sign_mul]
    simp only [Units.val_mul, ih (hcomm.mono (coe_subset.mpr (subset_insert c s))), prod_insert hc]

private theorem cycle_pow_parity_diff {c : Equiv.Perm V} (hc : c.IsCycle)
    (heven : Even c.support.card) {x₀ : V} (hx₀ : x₀ ∈ c.support) {n₁ n₂ : ℕ}
    (heq : (c ^ n₁) x₀ = (c ^ n₂) x₀) : Even n₁ ↔ Even n₂ := by
  have haux : ∀ a b : ℕ, a ≤ b → (c ^ a) x₀ = (c ^ b) x₀ → (Even a ↔ Even b) := fun a b hle hab ↦ by
    have hs : (c ^ (b - a)) x₀ = x₀ := (c ^ a).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, ← hab]
    obtain ⟨k, hk⟩ := heven; obtain ⟨q, hq⟩ := (isCycle_pow_eq_self_iff hc hx₀).mp hs
    have : b - a = 2 * (k * q) := by rw [hq, show c.support.card = 2 * k by omega, mul_assoc]
    rw [show b = a + 2 * (k * q) by omega, Nat.even_add]; simp
  rcases le_total n₁ n₂ with hle | hle
  · exact haux n₁ n₂ hle heq
  · exact (haux n₂ n₁ hle heq.symm).symm

private noncomputable def altColor (f : Equiv.Perm V) (b : Equiv.Perm V → V) (x : V) : Prop :=
  ∃ n : ℕ, Even n ∧ ((f.cycleOf x) ^ n) (b (f.cycleOf x)) = x

private theorem altColor_step {f : Equiv.Perm V} (hnf : ∀ x, f x ≠ x)
    (he : ∀ c ∈ f.cycleFactorsFinset, Even c.support.card) (b : Equiv.Perm V → V)
    (hb : ∀ d ∈ f.cycleFactorsFinset, b d ∈ d.support) (x : V) :
    altColor f b (f x) ↔ ¬ altColor f b x := by
  have hfac := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hnf x))
  have hcyc := (mem_cycleFactorsFinset_iff.mp hfac).1
  have hsame : f.cycleOf (f x) = f.cycleOf x := by
    have h1 := cycleOf_self_apply_pow f 1 x; rwa [pow_one] at h1
  have hxm : x ∈ (f.cycleOf x).support := by rw [mem_support, cycleOf_apply_self]; exact hnf x
  have hfx := ((mem_cycleFactorsFinset_iff.mp hfac).2 x hxm).symm
  dsimp [altColor]; refine ⟨fun ⟨n, hn, hp⟩ ⟨m, hm, hpm⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · rw [hsame] at hp
    have hd := cycle_pow_parity_diff hcyc (he _ hfac) (hb _ hfac)
      (hp.trans (by rw [pow_succ', Equiv.Perm.mul_apply, hpm, hfx]))
    rw [Nat.even_add_one] at hd; exact (hd.mp hn) hm
  · obtain ⟨m, hpm⟩ := hcyc.exists_pow_eq (mem_support.mp (hb _ hfac)) (mem_support.mp hxm)
    exact ⟨m + 1, Nat.even_add_one.mpr fun hm ↦ hnot ⟨m, hm, hpm⟩, by
      rw [hsame, pow_succ', Equiv.Perm.mul_apply, hpm, hfx]⟩

private noncomputable def altSplit (f : Equiv.Perm V) (hnf : ∀ x, f x ≠ x)
    (he : ∀ c ∈ f.cycleFactorsFinset, Even c.support.card) (b : Equiv.Perm V → V)
    (hb : ∀ d ∈ f.cycleFactorsFinset, b d ∈ d.support) [DecidablePred (altColor f b)] :
    {pair : Equiv.Perm V × Equiv.Perm V // pair.1 * pair.1 = 1 ∧ pair.2 * pair.2 = 1 ∧
      (∀ x, pair.1 x = if altColor f b x then f x else f⁻¹ x) ∧
      (∀ x, pair.2 x = if altColor f b x then f⁻¹ x else f x)} := by
  have hst := altColor_step hnf he b hb
  have hinv : ∀ x, altColor f b (f⁻¹ x) ↔ ¬ altColor f b x := fun x ↦ by
    have h := hst (f⁻¹ x); rw [show f (f⁻¹ x) = x by simp] at h
    exact ⟨fun h1 h0 ↦ h.mp h0 h1, fun h0 ↦ by_contra fun hn ↦ h0 (h.mpr hn)⟩
  have h1 : Function.Involutive (fun x ↦ if altColor f b x then f x else f⁻¹ x) := fun x ↦ by
    dsimp only; split_ifs with hx hfx hfi
    · exact ((hst x).mp hfx hx).elim
    · simp
    · simp
    · exact (hfi ((hinv x).mpr hx)).elim
  have h2 : Function.Involutive (fun x ↦ if altColor f b x then f⁻¹ x else f x) := fun x ↦ by
    dsimp only; split_ifs with hx hfi hfx
    · exact ((hinv x).mp hfi hx).elim
    · simp
    · simp
    · exact (hfx ((hst x).mpr hx)).elim
  exact ⟨(h1.toPerm, h2.toPerm), by ext x; exact h1 x, by ext x; exact h2 x, fun _ ↦ rfl,
    fun _ ↦ rfl⟩

private theorem permWeight_eq_one_of_evenCycles [DecidableRel G.Adj]
    (hσ : IsPfaffianOrientation G σ) {f : Equiv.Perm V} (hfa : f ∈ adjPerms G)
    (hfe : ¬ (oddCycles f).Nonempty) : permWeight σ f = 1 := by
  classical
  have hadj : ∀ v, G.Adj v (f v) := (mem_filter.mp hfa).2
  have hnf : ∀ x : V, f x ≠ x := fun x ↦ (G.ne_of_adj (hadj x)).symm
  have heven : ∀ c ∈ f.cycleFactorsFinset, Even c.support.card := fun c hc ↦
    by_contra fun ho ↦ hfe ⟨c, mem_filter.mpr ⟨hc, Nat.not_even_iff_odd.mp ho⟩⟩
  have hpfac := f.cycleFactorsFinset_noncommProd
  have hbi : f.cycleFactorsFinset.biUnion Equiv.Perm.support = univ := by
    have h1 := support_noncommProd f.cycleFactorsFinset_pairwise_disjoint
    change (f.cycleFactorsFinset.noncommProd id _).support = _ at h1
    rw [hpfac, eq_univ_iff_forall.mpr fun x ↦ mem_support.mpr (hnf x)] at h1; exact h1.symm
  have hsp : (f.sign : ℤ) = ∏ c ∈ f.cycleFactorsFinset, (c.sign : ℤ) := by
    have hs := sign_noncommProd_eq_prod _ f.cycleFactorsFinset_mem_commute; rwa [hpfac] at hs
  have hσp : (∏ x : V, σ x (f x)) = ∏ c ∈ f.cycleFactorsFinset, ∏ x ∈ c.support, σ x (c x) := by
    rw [← hbi, prod_biUnion fun _ h₁ _ h₂ hne ↦
      (f.cycleFactorsFinset_pairwise_disjoint h₁ h₂ hne).disjoint_support]
    exact prod_congr rfl fun c hc ↦ prod_congr rfl fun x hx ↦ by
      rw [(mem_cycleFactorsFinset_iff.mp hc).2 x hx]
  simp only [permWeight]; rw [hsp, hσp, ← prod_mul_distrib]
  refine prod_eq_one fun c hc ↦ ?_
  have hcyc := (mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨k, hk⟩ := heven c hc; have hcard : c.support.card = 2 * k := by omega
  have hge2 := hcyc.two_le_card_support; have hk1 : 1 ≤ k := by omega
  have hsc : (c.sign : ℤ) = -1 := by rw [hcyc.sign, hcard, Even.neg_one_pow ⟨k, by omega⟩]; norm_num
  obtain ⟨x₀, hx₀⟩ := hcyc.nonempty_support
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hcard2 : c.support.card = 2 := by omega
    have hne : x₀ ≠ c x₀ := fun h ↦ (mem_support.mp hx₀) h.symm
    have hpair : c.support = {x₀, c x₀} := (eq_of_subset_of_card_le (fun z hz ↦ by
      rcases mem_insert.mp hz with rfl | hz
      · exact hx₀
      · exact (mem_singleton.mp hz) ▸ apply_mem_support.mpr hx₀)
      (by rw [card_pair hne, hcard2])).symm
    have hc2 : c (c x₀) = x₀ := by
      have h := (isCycle_pow_eq_self_iff hcyc hx₀).mpr (by rw [hcard2])
      simpa [sq, Equiv.Perm.mul_apply] using h
    have ha0 : G.Adj x₀ (c x₀) := by rw [(mem_cycleFactorsFinset_iff.mp hc).2 x₀ hx₀]; exact hadj x₀
    rw [hsc, hpair, prod_pair hne, hc2, hσ.isSkewOrientation.skew x₀ (c x₀)]
    rcases hσ.isSkewOrientation.adj_eq_one_or_neg_one ha0 with h1 | h1 <;> simp [h1]
  · let _ : NeZero (2 * k) := ⟨by omega⟩; let v : Fin (2 * k) → V := fun i ↦ (c ^ i.1) x₀
    have hmod : ∀ n : ℕ, c ^ n = c ^ (n % (2 * k)) := fun n ↦ by
      have ho : c ^ (2 * k) = 1 := by rw [← hcard, ← hcyc.orderOf, pow_orderOf_eq_one]
      conv_lhs => rw [← Nat.div_add_mod n (2 * k), pow_add, pow_mul, ho, one_pow, one_mul]
    have hv_mem : ∀ i : Fin (2 * k), v i ∈ c.support := fun i ↦ by
      dsimp [v]; induction i.1 with
      | zero => simpa using hx₀
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact apply_mem_support.mpr ih
    have hv_inj : Function.Injective v := fun i j hij ↦ Fin.ext <| by
      have ha : ∀ a b : Fin (2 * k), a.1 ≤ b.1 → (c ^ a.1) x₀ = (c ^ b.1) x₀ → a.1 = b.1 :=
        fun a b hle hab ↦ by
          have hs : (c ^ (b.1 - a.1)) x₀ = x₀ := (c ^ a.1).injective <| by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, ← hab]
          have hz := Nat.eq_zero_of_dvd_of_lt ((isCycle_pow_eq_self_iff hcyc hx₀).mp hs) (by omega)
          omega
      rcases le_total i.1 j.1 with hle | hle
      · exact ha i j hle hij
      · exact (ha j i hle hij.symm).symm
    have hv_succ : ∀ i : Fin (2 * k), v (i + 1) = c (v i) := fun i ↦ by
      dsimp [v]; rw [show (i + 1 : Fin (2 * k)).1 = (i.1 + 1) % (2 * k) from by simp [Fin.val_add],
        ← hmod (i.1 + 1), pow_succ', Equiv.Perm.mul_apply]
    let b : Equiv.Perm V → V := fun d ↦ if d = c then x₀ else
      if hd : d ∈ f.cycleFactorsFinset then
        (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support.choose
      else x₀
    have hb : ∀ d ∈ f.cycleFactorsFinset, b d ∈ d.support := fun d hd ↦ by
      dsimp [b]; split_ifs with hdc
      · exact hdc ▸ hx₀
      · exact (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support.choose_spec
    set sp := altSplit f hnf heven b hb; set p₁ := sp.1.1
    let M : G.Subgraph :=
      { verts := Set.univ, Adj := fun u w ↦ p₁ u = w,
        adj_sub := fun h ↦ h ▸ by
          rw [sp.2.2.2.1]; split_ifs
          · exact hadj _
          · exact (G.adj_comm _ _).mp (by simpa using hadj (f⁻¹ _)),
        edge_vert := fun _ ↦ Set.mem_univ _,
        symm := ⟨fun u w (h : p₁ u = w) ↦ by
          have h1 : (p₁ * p₁) u = u := by rw [sp.2.1]; rfl
          simpa [Equiv.Perm.mul_apply, h] using h1⟩ }
    have hpf := hσ.prod_alternatingCycle_eq_neg_one (by omega : 2 ≤ k)
      ⟨by omega, hv_inj, fun i ↦ by
          rw [show (⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i + 1 from
            Fin.ext (by simp [Fin.val_add]), hv_succ i,
            (mem_cycleFactorsFinset_iff.mp hc).2 (v i) (hv_mem i)]
          exact hadj (v i),
        M, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun u ↦
          ⟨p₁ u, rfl, fun _ hy ↦ Eq.symm hy⟩,
        fun i ↦ by
          change p₁ (v ⟨2 * i.1, by omega⟩) = v ⟨2 * i.1 + 1, by omega⟩
          have hbc : b c = x₀ := by dsimp [b]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
          have halt : altColor f b (v ⟨2 * i.1, by omega⟩) :=
            ⟨2 * i.1, even_two_mul i.1, by rw [cycleOf_eq_of_mem_cycleFactors hc (hv_mem _), hbc]⟩
          rw [sp.2.2.2.1, ite_eq_left_iff.mpr fun hn ↦ (hn halt).elim,
            ← (mem_cycleFactorsFinset_iff.mp hc).2 _ (hv_mem _)]
          have hnext : (⟨2 * i.1, by omega⟩ : Fin (2 * k)) + 1 = ⟨2 * i.1 + 1, by omega⟩ :=
            Fin.ext <| by
              change (2 * i.1 + (1 : Fin (2 * k)).1) % (2 * k) = 2 * i.1 + 1
              rw [show (1 : Fin (2 * k)).1 = 1 from Nat.mod_eq_of_lt (show 1 < 2 * k by omega)]
              exact Nat.mod_eq_of_lt (by omega)
          change c (v ⟨2 * i.1, by omega⟩) = _; rw [← hnext]; exact (hv_succ _).symm⟩
    have hpc : (∏ x ∈ c.support, σ x (c x)) = -1 := by
      have h1 : (∏ x ∈ c.support, σ x (c x)) = ∏ i : Fin (2 * k), σ (v i) (c (v i)) :=
        (prod_bij (fun i _ ↦ v i) (fun i _ ↦ hv_mem i) (fun _ _ _ _ h ↦ hv_inj h) (fun y hy ↦ by
          obtain ⟨m, hm⟩ := hcyc.exists_pow_eq (mem_support.mp hx₀) (mem_support.mp hy)
          exact ⟨⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩, mem_univ _,
            by dsimp [v]; rw [← hmod m, hm]⟩) (fun _ _ ↦ rfl)).symm
      rw [h1, ← hpf]
      exact prod_congr rfl fun i _ ↦ by
        rw [show (⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i + 1 from
          Fin.ext (by simp [Fin.val_add]), hv_succ i]
    rw [hsc, hpc]; norm_num

private noncomputable def matchingEquivInv
    (G : SimpleGraph V) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃
      {p : Equiv.Perm V // p * p = 1 ∧ ∀ v, G.Adj v (p v)} := by
  classical
  let pm := @SimpleGraph.Subgraph.isPerfectMatching_iff V G
  let toSub : {p : Equiv.Perm V // p * p = 1 ∧ ∀ v, G.Adj v (p v)} →
      {M : G.Subgraph // M.IsPerfectMatching} := fun ⟨p, hsq, hadj⟩ ↦
    ⟨{ verts := Set.univ, Adj := fun u v ↦ p u = v, adj_sub := fun h ↦ h ▸ hadj _,
       edge_vert := fun _ ↦ Set.mem_univ _,
       symm := ⟨fun u _ (h : p u = _) ↦ by
         have h1 : (p * p) u = u := by rw [hsq]; rfl
         simpa [Equiv.Perm.mul_apply, h] using h1⟩ },
     pm.mpr fun v ↦ ⟨p v, rfl, fun _ hy ↦ Eq.symm hy⟩⟩
  refine
    { toFun := fun ⟨M, hM⟩ ↦
        let f := fun v ↦ Classical.choose (pm.mp hM v).exists
        have ha : ∀ v, M.Adj v (f v) := fun v ↦ Classical.choose_spec (pm.mp hM v).exists
        have hi : Function.Involutive f := fun v ↦
          ((pm.mp hM (f v)).unique (M.symm.symm _ _ (ha v)) (ha (f v))).symm
        ⟨hi.toPerm, by ext v; exact hi v, fun v ↦ M.adj_sub (ha v)⟩
      invFun := toSub
      left_inv := fun ⟨M, hM⟩ ↦ Subtype.ext (SimpleGraph.Subgraph.ext
        (by ext v; exact ⟨fun _ ↦ M.edge_vert (Classical.choose_spec (pm.mp hM v).exists),
          fun _ ↦ Set.mem_univ _⟩)
        (by ext v w; have hs := Classical.choose_spec (pm.mp hM v).exists
            exact ⟨fun h ↦ h ▸ hs, fun hvw ↦ (pm.mp hM v).unique hs hvw⟩))
      right_inv := fun ⟨p, hsq, hadj⟩ ↦ by
        ext v; exact Eq.symm (Classical.choose_spec (pm.mp (toSub ⟨p, hsq, hadj⟩).2 v).exists) }

omit [Fintype V] [DecidableEq V] in
private theorem inv_conj_g {p₁ p₂ : Equiv.Perm V}
    (hp₁ : p₁ * p₁ = 1) (hp₂ : p₂ * p₂ = 1) (n : ℕ) (x : V) :
    p₁ (((p₂ * p₁) ^ n) x) = (((p₂ * p₁)⁻¹) ^ n) (p₁ x) := by
  have hgi : (p₂ * p₁)⁻¹ = p₁ * p₂ := by
    simp [mul_inv_rev, inv_eq_of_mul_eq_one_right hp₁, inv_eq_of_mul_eq_one_right hp₂]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply,
      show p₁ ((p₂ * p₁) _) = (p₂ * p₁)⁻¹ (p₁ _) from by rw [hgi]; rfl,
      ih, ← Equiv.Perm.mul_apply, ← pow_succ']

omit [Fintype V] [DecidableEq V] in
private theorem two_inv_disjoint_parity {p₁ p₂ : Equiv.Perm V}
    (hp₁ : p₁ * p₁ = 1) (hp₂ : p₂ * p₂ = 1) (hf₁ : ∀ v, p₁ v ≠ v) (hf₂ : ∀ v, p₂ v ≠ v)
    (m : V) (r s : ℕ) : ((p₂ * p₁) ^ r) m ≠ p₁ (((p₂ * p₁) ^ s) m) := by
  set g := p₂ * p₁; intro heq; rw [inv_conj_g hp₁ hp₂] at heq
  have hN : (g ^ (r + s)) m = p₁ m := by
    have h1 := congrArg (⇑(g ^ s)) heq
    rwa [← Equiv.Perm.mul_apply, ← pow_add, add_comm s r, ← Equiv.Perm.mul_apply, inv_pow,
      mul_inv_cancel, coe_one, id_eq] at h1
  have ca : ∀ k a, (g ^ a) ((g ^ k) m) = p₁ m → (g ^ k) m = ((g⁻¹) ^ a) (p₁ m) := fun k a h ↦ by
    have h1 := congrArg (⇑((g⁻¹) ^ a)) h
    have hm : (g⁻¹) ^ a * g ^ a = 1 := by rw [inv_pow, inv_mul_cancel]
    rwa [← Equiv.Perm.mul_apply, hm, coe_one, id_eq] at h1
  rcases Nat.even_or_odd (r + s) with ⟨a, _⟩ | ⟨a, _⟩
  · rw [show r + s = a + a by omega, pow_add, Equiv.Perm.mul_apply] at hN
    have h2 := ca a a hN; rw [← inv_conj_g hp₁ hp₂] at h2; exact hf₁ _ h2.symm
  · rw [show r + s = a + (a + 1) by omega, pow_add, Equiv.Perm.mul_apply] at hN
    have h2 := ca (a + 1) a hN
    rw [← inv_conj_g hp₁ hp₂, pow_succ', Equiv.Perm.mul_apply] at h2
    exact hf₂ (p₁ ((g ^ a) m)) (by simpa [g, Equiv.Perm.mul_apply] using h2)

private noncomputable def twoInvOrbit (p₁ p₂ : Equiv.Perm V) (x : V) : Finset V :=
  univ.filter fun y ↦ (p₂ * p₁).SameCycle x y ∨ (p₂ * p₁).SameCycle x (p₁ y)

private theorem twoInvOrbit_eq_of_mem
    {p₁ p₂ : Equiv.Perm V} (hp₁ : p₁ * p₁ = 1) (hp₂ : p₂ * p₂ = 1) {x y : V}
    (hxy : y ∈ twoInvOrbit p₁ p₂ x) : twoInvOrbit p₁ p₂ y = twoInvOrbit p₁ p₂ x := by
  classical
  set g := p₂ * p₁
  have hp₁s : ∀ z, p₁ (p₁ z) = z := fun z ↦ by rw [← Equiv.Perm.mul_apply, hp₁]; rfl
  have hsp : ∀ a b, g.SameCycle a b → g.SameCycle (p₁ a) (p₁ b) := fun a b h ↦ by
    obtain ⟨n, hn⟩ := SameCycle.exists_pow_eq g h
    have h1 := inv_conj_g hp₁ hp₂ n a; rw [hn.2.2] at h1
    exact ⟨-(n : ℤ), by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact h1.symm⟩
  have hsymm : ∀ a b, (g.SameCycle a b ∨ g.SameCycle a (p₁ b)) →
      (g.SameCycle b a ∨ g.SameCycle b (p₁ a)) := fun a b ↦ by
    rintro (h | h)
    · exact Or.inl h.symm
    · have h1 := hsp a (p₁ b) h; rw [hp₁s] at h1; exact Or.inr h1.symm
  have htrans : ∀ a b c, (g.SameCycle a b ∨ g.SameCycle a (p₁ b)) →
      (g.SameCycle b c ∨ g.SameCycle b (p₁ c)) → (g.SameCycle a c ∨ g.SameCycle a (p₁ c)) :=
    fun a b c hab hbc ↦ by
      rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
      · exact Or.inr (h1.trans (hsp b c h2))
      · have h2' := hsp b (p₁ c) h2; rw [hp₁s] at h2'; exact Or.inl (h1.trans h2')
  simp only [twoInvOrbit, mem_filter, mem_univ, true_and] at hxy
  ext z; simp only [twoInvOrbit, mem_filter, mem_univ, true_and]
  exact ⟨fun hyz ↦ htrans x y z hxy hyz, fun hxz ↦ htrans y x z (hsymm x y hxy) hxz⟩

private theorem cycle_support_eq_twoInvOrbit
    {p₁ p₂ f : Equiv.Perm V} (hp₁ : p₁ * p₁ = 1) (hp₂ : p₂ * p₂ = 1) (hnf : ∀ x, f x ≠ x)
    (C : V → Prop) [DecidablePred C] (hCp₁ : ∀ x, C (p₁ x) ↔ ¬ C x) (hCp₂ : ∀ x, C (p₂ x) ↔ ¬ C x)
    (hf_eq : ∀ x, f x = if C x then p₁ x else p₂ x) (x : V) :
    (f.cycleOf x).support = twoInvOrbit p₁ p₂ x := by
  classical
  have hp₁s : ∀ z, p₁ (p₁ z) = z := fun z ↦ by rw [← Equiv.Perm.mul_apply, hp₁]; rfl
  have hp₂s : ∀ z, p₂ (p₂ z) = z := fun z ↦ by rw [← Equiv.Perm.mul_apply, hp₂]; rfl
  have hsc₁ : ∀ z, f.SameCycle z (p₁ z) := fun z ↦ by
    by_cases hz : C z
    · exact ⟨(1 : ℤ), by simp [hf_eq, hz]⟩
    · exact ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact (eq_inv_iff_eq.mpr (by
        simp [hf_eq, (hCp₁ z).mpr hz, hp₁s])).symm⟩
  have hsc₂ : ∀ z, f.SameCycle z (p₂ z) := fun z ↦ by
    by_cases hz : C z
    · exact ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact (eq_inv_iff_eq.mpr (by
        simp [hf_eq, show ¬ C (p₂ z) from fun h ↦ (hCp₂ z).mp h hz, hp₂s])).symm⟩
    · exact ⟨(1 : ℤ), by simp [hf_eq, hz]⟩
  have hpg : ∀ n : ℕ, ∀ z, f.SameCycle z (((p₂ * p₁) ^ n) z) := fun n ↦ by
    induction n with
    | zero => intro z; simp [SameCycle.refl]
    | succ n ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply]
                   exact (ih z).trans ((hsc₁ _).trans (hsc₂ _))
  ext y; rw [mem_support, cycleOf_apply]
  have hsp : (if f.SameCycle x y then f y else y) ≠ y ↔ f.SameCycle x y := by
    split_ifs with h <;> simp [h, hnf y]
  rw [hsp]; simp only [twoInvOrbit, mem_filter, mem_univ, true_and]; constructor
  · intro hxy; obtain ⟨n, hn⟩ := SameCycle.exists_pow_eq f hxy
    have hpo : ∀ k : ℕ, (f ^ k) x ∈ twoInvOrbit p₁ p₂ x := fun k ↦ by
      induction k with
      | zero => simp [twoInvOrbit, SameCycle.refl]
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← twoInvOrbit_eq_of_mem hp₁ hp₂ ih]
        simp only [twoInvOrbit, mem_filter, mem_univ, true_and]; rw [hf_eq]; split_ifs
        · exact Or.inr (by rw [hp₁s])
        · exact Or.inr ⟨(-1 : ℤ), by rw [zpow_neg_one, mul_inv_rev,
            inv_eq_of_mul_eq_one_right hp₁, inv_eq_of_mul_eq_one_right hp₂, Equiv.Perm.mul_apply]⟩
    have hm := hn.2.2 ▸ hpo n; simp only [twoInvOrbit, mem_filter, mem_univ,
      true_and] at hm; exact hm
  · rintro (h | h)
    · obtain ⟨n, hn⟩ := SameCycle.exists_pow_eq (p₂ * p₁) h; exact hn.2.2 ▸ hpg n x
    · obtain ⟨n, hn⟩ := SameCycle.exists_pow_eq (p₂ * p₁) h
      have h1 := hsc₁ (p₁ y); rw [hp₁s] at h1; exact (hn.2.2 ▸ hpg n x).trans h1

private noncomputable def twoInvMin [LinearOrder V] (p₁ p₂ : Equiv.Perm V) (x : V) : V :=
  (twoInvOrbit p₁ p₂ x).min' ⟨x, by simp [twoInvOrbit, SameCycle.refl]⟩

private def twoInvColor [LinearOrder V] (p₁ p₂ : Equiv.Perm V) (x : V) : Prop :=
  (p₂ * p₁).SameCycle (twoInvMin p₁ p₂ x) x

private theorem twoInvColor_spec [LinearOrder V]
    {p₁ p₂ : Equiv.Perm V} (hp₁ : p₁ * p₁ = 1) (hp₂ : p₂ * p₂ = 1) (hf₁ : ∀ v, p₁ v ≠ v)
    (hf₂ : ∀ v, p₂ v ≠ v) :
    (∀ x, twoInvColor p₁ p₂ (twoInvMin p₁ p₂ x)) ∧
    (∀ x, twoInvColor p₁ p₂ (p₁ x) ↔ ¬ twoInvColor p₁ p₂ x) ∧
    (∀ x, twoInvColor p₁ p₂ (p₂ x) ↔ ¬ twoInvColor p₁ p₂ x) := by
  classical
  set g := p₂ * p₁; set m := twoInvMin p₁ p₂
  have hp₁s : ∀ x, p₁ (p₁ x) = x := fun x ↦ by rw [← Equiv.Perm.mul_apply, hp₁]; rfl
  have hp₂s : ∀ x, p₂ (p₂ x) = x := fun x ↦ by rw [← Equiv.Perm.mul_apply, hp₂]; rfl
  have hm_eq : ∀ x y, y ∈ twoInvOrbit p₁ p₂ x → m y = m x := fun x y hy ↦ by
    dsimp [m, twoInvMin]; congr 1; exact twoInvOrbit_eq_of_mem hp₁ hp₂ hy
  have hm₁ : ∀ x, m (p₁ x) = m x := fun x ↦ hm_eq x (p₁ x) <| by
    simp only [twoInvOrbit, mem_filter, mem_univ, true_and]; exact Or.inr (by rw [hp₁s])
  have hm₂ : ∀ x, m (p₂ x) = m x := fun x ↦ hm_eq x (p₂ x) <| by
    simp only [twoInvOrbit, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨(-1 : ℤ), by rw [zpow_neg_one, mul_inv_rev,
      inv_eq_of_mul_eq_one_right hp₁, inv_eq_of_mul_eq_one_right hp₂, Equiv.Perm.mul_apply]⟩
  have horb_m : ∀ x, g.SameCycle (m x) x ∨ g.SameCycle (m x) (p₁ x) := fun x ↦ by
    have hmin : m x ∈ twoInvOrbit p₁ p₂ x := min'_mem _ _
    have hm : x ∈ twoInvOrbit p₁ p₂ (m x) := by
      rw [twoInvOrbit_eq_of_mem hp₁ hp₂ hmin]; simp [twoInvOrbit, SameCycle.refl]
    simpa [twoInvOrbit] using hm
  have h1 : ∀ x, g.SameCycle (m x) x → ¬ g.SameCycle (m x) (p₁ x) := fun x hx hx1 ↦ by
    obtain ⟨r, hr⟩ := SameCycle.exists_pow_eq g hx
    obtain ⟨s, hs⟩ := SameCycle.exists_pow_eq g hx1
    exact two_inv_disjoint_parity hp₁ hp₂ hf₁ hf₂ (m x) r s (hr.2.2.trans (by rw [hs.2.2, hp₁s]))
  have h2 : ∀ x, ¬ g.SameCycle (m x) x → g.SameCycle (m x) (p₂ x) := fun x hn ↦ by
    obtain ⟨r, hr⟩ := SameCycle.exists_pow_eq g ((horb_m x).resolve_left hn)
    exact ⟨((r + 1 : ℕ) : ℤ), by
      rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hr.2.2, Equiv.Perm.mul_apply, hp₁s]⟩
  have h3 : ∀ y, g.SameCycle (m y) y → ¬ g.SameCycle (m y) (p₂ y) := fun y hy hy2 ↦ by
    have hgi : g⁻¹ = p₁ * p₂ := by
      simp [g, mul_inv_rev, inv_eq_of_mul_eq_one_right hp₁, inv_eq_of_mul_eq_one_right hp₂]
    exact h1 y hy (by rw [show p₁ y = g⁻¹ (p₂ y) by rw [hgi, Equiv.Perm.mul_apply, hp₂s]]
                      exact hy2.trans ⟨(-1 : ℤ), by simp⟩)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change g.SameCycle (m (m x)) (m x); rw [hm_eq x (m x) (min'_mem _ _)]
  · change g.SameCycle (m (p₁ x)) (p₁ x) ↔ ¬ g.SameCycle (m x) x
    rw [hm₁]; exact ⟨fun h h0 ↦ h1 x h0 h, (horb_m x).resolve_left⟩
  · change g.SameCycle (m (p₂ x)) (p₂ x) ↔ ¬ g.SameCycle (m x) x
    rw [hm₂]; exact ⟨fun h h0 ↦ h3 x h0 h, h2 x⟩

private theorem altColor_iff_twoInvColor [LinearOrder V]
    [Nonempty V] {p₁ p₂ f : Equiv.Perm V} (hp₁ : p₁ * p₁ = 1) (hp₂ : p₂ * p₂ = 1)
    (hf₁ : ∀ v, p₁ v ≠ v) (hf₂ : ∀ v, p₂ v ≠ v) (hnf : ∀ x, f x ≠ x)
    (heven : ∀ c ∈ f.cycleFactorsFinset, Even c.support.card)
    (hCf : ∀ x, twoInvColor p₁ p₂ (f x) ↔ ¬ twoInvColor p₁ p₂ x)
    (horb : ∀ x, (f.cycleOf x).support = twoInvOrbit p₁ p₂ x) (x : V) :
    altColor f (fun d ↦ if hd : d.support.Nonempty then d.support.min' hd else
      Classical.arbitrary V) x ↔ twoInvColor p₁ p₂ x := by
  classical
  let bOf : Equiv.Perm V → V := fun d ↦
    if hd : d.support.Nonempty then d.support.min' hd else Classical.arbitrary V
  have hfac := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hnf x))
  have hcyc := (mem_cycleFactorsFinset_iff.mp hfac).1
  have hbm : bOf (f.cycleOf x) = twoInvMin p₁ p₂ x := by
    dsimp [bOf, twoInvMin]; rw [dite_eq_left hcyc.nonempty_support]; congr 1; exact horb x
  have hbm_mem : bOf (f.cycleOf x) ∈ (f.cycleOf x).support := by
    dsimp [bOf]; rw [dite_eq_left hcyc.nonempty_support]; exact min'_mem _ _
  have hCm : twoInvColor p₁ p₂ (bOf (f.cycleOf x)) :=
    hbm ▸ (twoInvColor_spec hp₁ hp₂ hf₁ hf₂).1 x
  have hpC : ∀ n : ℕ, (f.cycleOf x ^ n) (bOf (f.cycleOf x)) ∈ (f.cycleOf x).support ∧
      (twoInvColor p₁ p₂ ((f.cycleOf x ^ n) (bOf (f.cycleOf x))) ↔ Even n) := fun n ↦ by
    induction n with
    | zero => exact ⟨hbm_mem, by simpa using hCm⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hq := (mem_cycleFactorsFinset_iff.mp hfac).2 _ ih.1
      rw [hq, hCf, ih.2, Nat.even_add_one]
      exact ⟨by rw [← hq]; exact apply_mem_support.mpr ih.1, Iff.rfl⟩
  have hxm : x ∈ (f.cycleOf x).support := by rw [mem_support, cycleOf_apply_self]; exact hnf x
  obtain ⟨k, hk⟩ := hcyc.exists_pow_eq (mem_support.mp hbm_mem) (mem_support.mp hxm)
  have hCx : twoInvColor p₁ p₂ x ↔ Even k := hk ▸ (hpC k).2
  exact ⟨fun ⟨n, hn, hp⟩ ↦ hCx.mpr ((cycle_pow_parity_diff hcyc (heven _ hfac) hbm_mem
    (hk.trans hp.symm)).mpr hn), fun hcx ↦ ⟨k, hCx.mp hcx, hk⟩⟩

private theorem evenCyclePerms_card_eq_inv_sq
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card {f : Equiv.Perm V // f ∈ adjPerms G ∧ ¬ (oddCycles f).Nonempty} =
      Fintype.card ({p : Equiv.Perm V // p * p = 1 ∧ ∀ v, G.Adj v (p v)} ×
        {p : Equiv.Perm V // p * p = 1 ∧ ∀ v, G.Adj v (p v)}) := by
  classical
  by_cases hneV : Nonempty V
  · let _ : Nonempty V := hneV
    let bOf : Equiv.Perm V → V := fun d ↦
      if hd : d.support.Nonempty then d.support.min' hd else Classical.arbitrary V
    have hbOf : ∀ (f d : Equiv.Perm V), d ∈ f.cycleFactorsFinset → bOf d ∈ d.support :=
      fun _ d hd ↦ by
        dsimp [bOf]; rw [dite_eq_left (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support]
        exact min'_mem _ _
    have hhe : ∀ {f : Equiv.Perm V}, ¬ (oddCycles f).Nonempty →
        ∀ c ∈ f.cycleFactorsFinset, Even c.support.card := fun hfe c hc ↦
      by_contra fun ho ↦ hfe ⟨c, mem_filter.mpr ⟨hc, Nat.not_even_iff_odd.mp ho⟩⟩
    let toPair : {f : Equiv.Perm V // f ∈ adjPerms G ∧ ¬ (oddCycles f).Nonempty} →
        {p : Equiv.Perm V // p * p = 1 ∧ ∀ v, G.Adj v (p v)} ×
        {p : Equiv.Perm V // p * p = 1 ∧ ∀ v, G.Adj v (p v)} := fun ⟨f, hfa, hfe⟩ ↦
      let ha := (mem_filter.mp hfa).2
      let sp := altSplit f (fun x ↦ (G.ne_of_adj (ha x)).symm) (hhe hfe) bOf (hbOf f)
      (⟨sp.1.1, sp.2.1, fun v ↦ by
          rw [sp.2.2.2.1 v]; split_ifs
          · exact ha v
          · exact (G.adj_comm _ _).mp (by simpa using ha (f⁻¹ v))⟩,
       ⟨sp.1.2, sp.2.2.1, fun v ↦ by
          rw [sp.2.2.2.2 v]; split_ifs
          · exact (G.adj_comm _ _).mp (by simpa using ha (f⁻¹ v))
          · exact ha v⟩)
    let fromPair : ({p : Equiv.Perm V // p * p = 1 ∧ ∀ v, G.Adj v (p v)} ×
        {p : Equiv.Perm V // p * p = 1 ∧ ∀ v, G.Adj v (p v)}) →
        {f : Equiv.Perm V // f ∈ adjPerms G ∧ ¬ (oddCycles f).Nonempty} :=
      fun ⟨⟨p₁, hp₁, ha₁⟩, ⟨p₂, hp₂, ha₂⟩⟩ ↦
        have hf₁ : ∀ v, p₁ v ≠ v := fun v ↦ (G.ne_of_adj (ha₁ v)).symm
        have hf₂ : ∀ v, p₂ v ≠ v := fun v ↦ (G.ne_of_adj (ha₂ v)).symm
        have hp₁s : ∀ x, p₁ (p₁ x) = x := fun x ↦ by rw [← Equiv.Perm.mul_apply, hp₁]; rfl
        have hp₂s : ∀ x, p₂ (p₂ x) = x := fun x ↦ by rw [← Equiv.Perm.mul_apply, hp₂]; rfl
        have ⟨_, hCp₁, hCp₂⟩ := twoInvColor_spec hp₁ hp₂ hf₁ hf₂
        let C := twoInvColor p₁ p₂
        let f : Equiv.Perm V :=
          ⟨fun x ↦ if C x then p₁ x else p₂ x, fun y ↦ if C y then p₂ y else p₁ y,
            fun x ↦ by
              dsimp only; split_ifs with hx h1 h2
              · exact ((hCp₁ x).mp h1 hx).elim
              · exact hp₁s x
              · exact hp₂s x
              · exact (h2 ((hCp₂ x).mpr hx)).elim,
            fun y ↦ by
              dsimp only; split_ifs with hy h1 h2
              · exact ((hCp₂ y).mp h1 hy).elim
              · exact hp₂s y
              · exact hp₁s y
              · exact (h2 ((hCp₁ y).mpr hy)).elim⟩
        have hfa : f ∈ adjPerms G := mem_filter.mpr ⟨mem_univ _, fun v ↦ by
          change G.Adj v (if C v then p₁ v else p₂ v); split_ifs <;> [exact ha₁ v; exact ha₂ v]⟩
        have hCf : ∀ x, C (f x) ↔ ¬ C x := fun x ↦ by
          change C (if C x then p₁ x else p₂ x) ↔ _; split_ifs <;> [exact hCp₁ x; exact hCp₂ x]
        ⟨f, hfa, fun ⟨c, hc⟩ ↦ by
          obtain ⟨hfac, hodd⟩ := mem_filter.mp hc
          have hbij : (c.support.filter C).card = (c.support.filter fun z ↦ ¬ C z).card :=
            card_bij (fun z _ ↦ c z)
              (fun z hz ↦ mem_filter.mpr ⟨apply_mem_support.mpr (mem_filter.mp hz).1,
                by rw [(mem_cycleFactorsFinset_iff.mp hfac).2 z (mem_filter.mp hz).1]
                   exact fun h ↦ (hCf z).mp h (mem_filter.mp hz).2⟩)
              (fun _ _ _ _ h ↦ c.injective h)
              (fun y hy ↦ by
                obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
                have hyi : c⁻¹ y ∈ c.support :=
                  support_inv c ▸ apply_mem_support.mpr (support_inv c ▸ hy1)
                have hfy : f (c⁻¹ y) = y := by
                  rw [← (mem_cycleFactorsFinset_iff.mp hfac).2 _ hyi]
                  exact Equiv.apply_symm_apply c y
                exact ⟨c⁻¹ y, mem_filter.mpr ⟨hyi, by_contra fun hn ↦ hy2 (hfy ▸ (hCf _).mpr hn)⟩,
                  Equiv.apply_symm_apply c y⟩)
          have hsum := card_filter_add_card_filter_not (s := c.support) C
          exact (Nat.not_even_iff_odd.mpr hodd) ⟨(c.support.filter C).card, by omega⟩⟩
    refine Fintype.card_congr ⟨toPair, fromPair, fun ⟨f, hfa, hfe⟩ ↦ ?_,
      fun ⟨⟨p₁, hp₁, ha₁⟩, ⟨p₂, hp₂, ha₂⟩⟩ ↦ ?_⟩
    · have ha := (mem_filter.mp hfa).2
      have hnf : ∀ x, f x ≠ x := fun x ↦ (G.ne_of_adj (ha x)).symm
      set sp := altSplit f hnf (hhe hfe) bOf (hbOf f)
      have hst := altColor_step hnf (hhe hfe) bOf (hbOf f)
      have hinv : ∀ x, altColor f bOf (f⁻¹ x) ↔ ¬ altColor f bOf x := fun x ↦ by
        have h := hst (f⁻¹ x); rw [show f (f⁻¹ x) = x by simp] at h
        exact ⟨fun h1 h0 ↦ h.mp h0 h1, fun h0 ↦ by_contra fun hn ↦ h0 (h.mpr hn)⟩
      have hfeq : ∀ x, f x = if altColor f bOf x then sp.1.1 x else sp.1.2 x := fun x ↦ by
        rw [sp.2.2.2.1, sp.2.2.2.2]; by_cases hx : altColor f bOf x <;> simp [hx]
      have horb := cycle_support_eq_twoInvOrbit sp.2.1 sp.2.2.1 hnf (altColor f bOf)
        (fun x ↦ by rw [sp.2.2.2.1]; split_ifs <;> [exact hst x; exact hinv x])
        (fun x ↦ by rw [sp.2.2.2.2]; split_ifs <;> [exact hinv x; exact hst x]) hfeq
      have hf₁ : ∀ v, sp.1.1 v ≠ v := fun v ↦ (G.ne_of_adj ((toPair ⟨f, hfa, hfe⟩).1.2.2 v)).symm
      have hf₂ : ∀ v, sp.1.2 v ≠ v := fun v ↦ (G.ne_of_adj ((toPair ⟨f, hfa, hfe⟩).2.2.2 v)).symm
      have ⟨_, hCp₁, hCp₂⟩ := twoInvColor_spec sp.2.1 sp.2.2.1 hf₁ hf₂
      have hCf : ∀ x, twoInvColor sp.1.1 sp.1.2 (f x) ↔ ¬ twoInvColor sp.1.1 sp.1.2 x :=
        fun x ↦ by rw [hfeq x]; split_ifs <;> [exact hCp₁ x; exact hCp₂ x]
      have halt := altColor_iff_twoInvColor sp.2.1 sp.2.2.1 hf₁ hf₂ hnf (hhe hfe) hCf horb
      apply Subtype.ext; ext x
      change (if twoInvColor sp.1.1 sp.1.2 x then sp.1.1 x else sp.1.2 x) = f x
      rw [hfeq x]; rw [show altColor f bOf x ↔ twoInvColor sp.1.1 sp.1.2 x from halt x]
    · have hf₁ : ∀ v, p₁ v ≠ v := fun v ↦ (G.ne_of_adj (ha₁ v)).symm
      have hf₂ : ∀ v, p₂ v ≠ v := fun v ↦ (G.ne_of_adj (ha₂ v)).symm
      have ⟨_, hCp₁, hCp₂⟩ := twoInvColor_spec hp₁ hp₂ hf₁ hf₂
      set f' := fromPair (⟨p₁, hp₁, ha₁⟩, ⟨p₂, hp₂, ha₂⟩)
      have hnf : ∀ x, f'.1 x ≠ x := fun x ↦ (G.ne_of_adj ((mem_filter.mp f'.2.1).2 x)).symm
      have horb := cycle_support_eq_twoInvOrbit hp₁ hp₂ hnf (twoInvColor p₁ p₂) hCp₁ hCp₂
        (fun _ ↦ rfl)
      have hCf : ∀ x, twoInvColor p₁ p₂ (f'.1 x) ↔ ¬ twoInvColor p₁ p₂ x := fun x ↦ by
        change twoInvColor p₁ p₂ (if twoInvColor p₁ p₂ x then p₁ x else p₂ x) ↔ _
        split_ifs <;> [exact hCp₁ x; exact hCp₂ x]
      have halt := altColor_iff_twoInvColor hp₁ hp₂ hf₁ hf₂ hnf (hhe f'.2.2) hCf horb
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext v
      · change (if altColor f'.1 bOf v then f'.1 v else f'.1⁻¹ v) = p₁ v
        rw [show altColor f'.1 bOf v ↔ twoInvColor p₁ p₂ v from halt v]
        by_cases hv : twoInvColor p₁ p₂ v <;> simp [hv, f', fromPair]
      · change (if altColor f'.1 bOf v then f'.1⁻¹ v else f'.1 v) = p₂ v
        rw [show altColor f'.1 bOf v ↔ twoInvColor p₁ p₂ v from halt v]
        by_cases hv : twoInvColor p₁ p₂ v <;> simp [hv, f', fromPair]
  · have hemp : IsEmpty V := not_nonempty_iff.mp hneV
    exact Fintype.card_congr
      { toFun := fun _ ↦ (⟨1, rfl, fun v ↦ hemp.elim v⟩, ⟨1, rfl, fun v ↦ hemp.elim v⟩)
        invFun := fun _ ↦ ⟨1, mem_filter.mpr ⟨mem_univ _, fun v ↦ hemp.elim v⟩,
          fun ⟨c, hc⟩ ↦ by simp [oddCycles] at hc⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by ext v; exact hemp.elim v)
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦
          Prod.ext (Subtype.ext (by ext v; exact hemp.elim v))
            (Subtype.ext (by ext v; exact hemp.elim v)) }

end KasteleynProof

/-- For any finite graph `G` and Pfaffian orientation `σ`, the determinant of the Kasteleyn
skew-adjacency matrix equals the square of the number of perfect matchings of `G`. -/
theorem kasteleynSkewAdjacency_det_eq_matchingSq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : V → V → ℤ) (hσ : IsPfaffianOrientation G σ) :
    (kasteleynSkewAdjacency G σ).det =
      ((Fintype.card {M : G.Subgraph // M.IsPerfectMatching} : ℕ) : ℤ) ^ 2 := by
  classical
  let e := (Fintype.truncEquivFin V).out
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  rw [det_kasteleyn_eq_sum_adj G σ hσ.isSkewOrientation,
    ← Finset.sum_filter_add_sum_filter_not (s := adjPerms G) (p := fun f ↦ (oddCycles f).Nonempty),
    sum_oddCyclePerms_eq_zero G σ hσ.isSkewOrientation, zero_add,
    Finset.sum_congr rfl fun f hf ↦
      permWeight_eq_one_of_evenCycles hσ (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((adjPerms G).filter (fun f ↦ ¬ (oddCycles f).Nonempty)).card =
      Fintype.card {f : Equiv.Perm V // f ∈ adjPerms G ∧ ¬ (oddCycles f).Nonempty} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter)
  rw [hcard, evenCyclePerms_card_eq_inv_sq G, Fintype.card_prod,
    ← Fintype.card_congr (matchingEquivInv G), Nat.cast_mul, sq]

/-- The bipartite Kasteleyn matrix of a graph on `W ⊕ B` with orientation `σ`. -/
noncomputable def bipartiteKasteleynMatrix {W B : Type*} (G : SimpleGraph (W ⊕ B))
    (σ : (W ⊕ B) → (W ⊕ B) → ℤ) : Matrix W B ℤ :=
  let _ := Classical.decRel G.Adj
  Matrix.of fun w b ↦ if G.Adj (Sum.inl w) (Sum.inr b) then σ (Sum.inl w) (Sum.inr b) else 0

/-- Entry evaluation of `bipartiteKasteleynMatrix` on adjacent vertices. -/
@[simp] theorem bipartiteKasteleynMatrix_apply_of_adj {W B : Type*} {G : SimpleGraph (W ⊕ B)}
    {σ : (W ⊕ B) → (W ⊕ B) → ℤ} {w : W} {b : B} (h : G.Adj (Sum.inl w) (Sum.inr b)) :
    bipartiteKasteleynMatrix G σ w b = σ (Sum.inl w) (Sum.inr b) := by
  classical simp [bipartiteKasteleynMatrix, h]

/-- Entry evaluation of `bipartiteKasteleynMatrix` on non-adjacent vertices. -/
@[simp] theorem bipartiteKasteleynMatrix_apply_of_not_adj {W B : Type*} {G : SimpleGraph (W ⊕ B)}
    {σ : (W ⊕ B) → (W ⊕ B) → ℤ} {w : W} {b : B} (h : ¬ G.Adj (Sum.inl w) (Sum.inr b)) :
    bipartiteKasteleynMatrix G σ w b = 0 := by
  classical simp [bipartiteKasteleynMatrix, h]

/-- Definitional formula for `bipartiteKasteleynMatrix`. -/
theorem bipartiteKasteleynMatrix_def {W B : Type*} (G : SimpleGraph (W ⊕ B))
    (σ : (W ⊕ B) → (W ⊕ B) → ℤ) :
    bipartiteKasteleynMatrix G σ = let _ := Classical.decRel G.Adj
      Matrix.of fun w b ↦
        if G.Adj (Sum.inl w) (Sum.inr b) then σ (Sum.inl w) (Sum.inr b) else 0 := by
  ext w b; by_cases h : G.Adj (Sum.inl w) (Sum.inr b) <;> simp [h]

/-- For a balanced bipartite graph on `W ⊕ W` with a skew orientation, the determinant of the
full Kasteleyn skew-adjacency matrix equals the square of the bipartite Kasteleyn determinant. -/
theorem kasteleynSkewAdjacency_det_eq_bipartite_det_sq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph (W ⊕ W)) (σ : (W ⊕ W) → (W ⊕ W) → ℤ) (hσ : IsSkewOrientation G σ)
    (hbipL : ∀ w₁ w₂ : W, ¬ G.Adj (Sum.inl w₁) (Sum.inl w₂))
    (hbipR : ∀ b₁ b₂ : W, ¬ G.Adj (Sum.inr b₁) (Sum.inr b₂)) :
    (kasteleynSkewAdjacency G σ).det = (bipartiteKasteleynMatrix G σ).det ^ 2 := by
  classical
  let K := bipartiteKasteleynMatrix G σ
  let J : Matrix (W ⊕ W) (W ⊕ W) ℤ := Matrix.fromBlocks 0 1 (-1) 0
  have hmat : kasteleynSkewAdjacency G σ = J * Matrix.fromBlocks K.transpose 0 0 K := by
    rw [Matrix.fromBlocks_multiply]
    ext (w | b) (w' | b')
    · simp [hbipL w w']
    · by_cases hadj : G.Adj (Sum.inl w) (Sum.inr b') <;> simp [K, hadj]
    · by_cases hadj : G.Adj (Sum.inl w') (Sum.inr b)
      · simp [K, hadj, (G.adj_comm _ _).mp hadj, hσ.skew (Sum.inr b) (Sum.inl w')]
      · simp [K, hadj,
          show ¬ G.Adj (Sum.inr b) (Sum.inl w') from fun h ↦ hadj ((G.adj_comm _ _).mp h)]
    · simp [hbipR b b']
  let e : W ⊕ W ≃ W × Fin 2 :=
    { toFun := Sum.elim (fun w ↦ (w, 0)) (fun w ↦ (w, 1))
      invFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      left_inv := fun z ↦ by cases z <;> simp
      right_inv := fun ⟨w, i⟩ ↦ by fin_cases i <;> simp }
  let J₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![-1, 0]]
  have hJ : Matrix.reindex e e J = Matrix.kroneckerMap (· * ·) (1 : Matrix W W ℤ) J₂ := by
    ext ⟨w, i⟩ ⟨w', j⟩; fin_cases i <;> fin_cases j <;> by_cases hw : w = w' <;> simp [e, J, J₂, hw]
  have hJdet : J.det = 1 := by
    rw [← Matrix.det_reindex_self e J, hJ, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
    rw [show J₂.det = 1 by rw [Matrix.det_fin_two]; decide, one_pow]
  rw [hmat, Matrix.det_mul, hJdet, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, sq]

/-- For a balanced bipartite graph on `W ⊕ W` with a Pfaffian orientation, the absolute value of
the bipartite Kasteleyn determinant equals the number of perfect matchings of `G`. -/
theorem abs_bipartiteKasteleynMatrix_det_eq_matching {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph (W ⊕ W)) (σ : (W ⊕ W) → (W ⊕ W) → ℤ) (hσ : IsPfaffianOrientation G σ)
    (hbipL : ∀ w₁ w₂ : W, ¬ G.Adj (Sum.inl w₁) (Sum.inl w₂))
    (hbipR : ∀ b₁ b₂ : W, ¬ G.Adj (Sum.inr b₁) (Sum.inr b₂)) :
    |(bipartiteKasteleynMatrix G σ).det| =
      (Fintype.card {M : G.Subgraph // M.IsPerfectMatching} : ℤ) := by
  have habs : |(bipartiteKasteleynMatrix G σ).det| ^ 2 =
      ((Fintype.card {M : G.Subgraph // M.IsPerfectMatching} : ℕ) : ℤ) ^ 2 := by
    rw [sq_abs, ← kasteleynSkewAdjacency_det_eq_bipartite_det_sq G σ
      hσ.isSkewOrientation hbipL hbipR]
    exact kasteleynSkewAdjacency_det_eq_matchingSq G σ hσ
  have := abs_nonneg (bipartiteKasteleynMatrix G σ).det
  have : (0 : ℤ) ≤ (Fintype.card {M : G.Subgraph // M.IsPerfectMatching} : ℕ) :=
    Int.natCast_nonneg _
  nlinarith

/-! ### Non-Vacuity Witness: 4-Cycle `SimpleGraph.cycleGraph 4` -/

/-- A canonical Pfaffian orientation on `SimpleGraph.cycleGraph 4`: `+1` on `0→1, 1→2, 2→3` and
`-1` on `3→0`. -/
def cycle4Sign : Fin 4 → Fin 4 → ℤ :=
  fun u v ↦
    if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 0 then -1
    else if u = 1 ∧ v = 2 then 1 else if u = 2 ∧ v = 1 then -1
    else if u = 2 ∧ v = 3 then 1 else if u = 3 ∧ v = 2 then -1
    else if u = 3 ∧ v = 0 then -1 else if u = 0 ∧ v = 3 then 1
    else 0

/-- `cycle4Sign` is a skew orientation of `SimpleGraph.cycleGraph 4`. -/
theorem isSkewOrientation_cycle4Sign :
    IsSkewOrientation (SimpleGraph.cycleGraph 4) cycle4Sign := by
  refine ⟨fun u v h ↦ ?_, fun u v ↦ ?_, fun u v h ↦ ?_⟩
  · rw [SimpleGraph.cycleGraph_adj] at h; revert u v h; decide
  · revert u v; decide
  · rw [SimpleGraph.cycleGraph_adj] at h; revert u v h; decide

/-- `cycle4Sign` is a Pfaffian orientation of `SimpleGraph.cycleGraph 4`. -/
theorem isPfaffianOrientation_cycle4Sign :
    IsPfaffianOrientation (SimpleGraph.cycleGraph 4) cycle4Sign := by
  refine ⟨isSkewOrientation_cycle4Sign, fun {k} hk v hv ↦ ?_⟩
  have hle : 2 * k ≤ 4 := by
    have hcard := Fintype.card_le_of_injective v hv.injective
    simpa using hcard
  have hk2 : k = 2 := by omega
  subst hk2
  have h1 : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a - b = 1 ∨ b - a = 1) →
      (b - c = 1 ∨ c - b = 1) →
      (c - d = 1 ∨ d - c = 1) →
      (d - a = 1 ∨ a - d = 1) →
      cycle4Sign a b * cycle4Sign b c * cycle4Sign c d * cycle4Sign d a = -1 := by
    decide
  have hprod : (∏ i : Fin (2 * 2),
      cycle4Sign (v i) (v ⟨(i.1 + 1) % (2 * 2), Nat.mod_lt _ (by omega)⟩)) =
      cycle4Sign (v 0) (v 1) * cycle4Sign (v 1) (v 2) *
        cycle4Sign (v 2) (v 3) * cycle4Sign (v 3) (v 0) := by
    simp [Fin.prod_univ_four, mul_assoc]
  rw [hprod]
  exact h1 (v 0) (v 1) (v 2) (v 3)
    (fun h ↦ by cases hv.injective h) (fun h ↦ by cases hv.injective h)
    (fun h ↦ by cases hv.injective h) (fun h ↦ by cases hv.injective h)
    (fun h ↦ by cases hv.injective h) (fun h ↦ by cases hv.injective h)
    (SimpleGraph.cycleGraph_adj.mp (hv.adj 0)) (SimpleGraph.cycleGraph_adj.mp (hv.adj 1))
    (SimpleGraph.cycleGraph_adj.mp (hv.adj 2)) (SimpleGraph.cycleGraph_adj.mp (hv.adj 3))

/-- The Kasteleyn skew-adjacency determinant of `SimpleGraph.cycleGraph 4` with `cycle4Sign`
equals `4`. -/
theorem cycle4_kasteleynSkewAdjacency_det :
    (kasteleynSkewAdjacency (SimpleGraph.cycleGraph 4) cycle4Sign).det = 4 := by
  have heq : kasteleynSkewAdjacency (SimpleGraph.cycleGraph 4) cycle4Sign = Matrix.of cycle4Sign :=
    kasteleynSkewAdjacency_eq_of_isSkewOrientation isSkewOrientation_cycle4Sign
  rw [heq]; decide

/-- `SimpleGraph.cycleGraph 4` admits exactly `2` perfect matchings. -/
theorem cycle4_perfectMatching_card :
    Fintype.card {M : (SimpleGraph.cycleGraph 4).Subgraph // M.IsPerfectMatching} = 2 := by
  have hsq := kasteleynSkewAdjacency_det_eq_matchingSq (SimpleGraph.cycleGraph 4) cycle4Sign
    isPfaffianOrientation_cycle4Sign
  rw [cycle4_kasteleynSkewAdjacency_det] at hsq
  have hnat : Fintype.card {M : (SimpleGraph.cycleGraph 4).Subgraph // M.IsPerfectMatching} ^ 2 =
      4 := by
    exact_mod_cast hsq.symm
  nlinarith

end PfaffianOrientation

end Combinatorics.KasteleynConleyBellman
