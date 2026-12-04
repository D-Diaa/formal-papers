module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Optimization.Combinatorial.DiamondNetwork
public import PaperLib.Optimization.Combinatorial.RobustNetworkDesign
public import PaperLib.Optimization.Combinatorial.RobustNetworkDuality

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static-vs-Dynamic Routing Gaps on Series-Parallel Diamond Networks

This module proves an elementary `Ω(log |V|)` separation between static (oblivious) and dynamic
fractional routing on the recursive series-parallel diamond network family `D_m`
(`PaperLib.RobustNetwork.Diamond.network`):

* Every static routing on `D_m` incurs congestion at least `m / 2` on the unit-capacity dynamic
  demand polytope `unitDemandPolytope m`.
* Since `|V(D_m)| ≤ 4 ^ m` for `m ≥ 1`, static congestion is at least `(1 / 4) * log₂ |V(D_m)|`,
  whereas dynamic congestion is `1`.
* Combining this with strong Lagrange duality (`exists_linearCost_gap_of_congestion_gap`) yields
  strictly positive linear reservation costs on `D_m` whose static-to-dynamic optimal cost ratio
  is at least `m / 4` (and hence `Ω(log |V(D_m)|)`).

## Main definitions

* `PaperLib.RobustNetwork.Diamond.SubDiamond`: embedded sub-diamonds of depth `j` inside `D_m`.
* `PaperLib.RobustNetwork.Diamond.SubDiamond.netFlow`: signed net static flow across the `s`-cut
  of a sub-diamond.

## Main results

* `PaperLib.RobustNetwork.Diamond.half_le_minCongestion_stat`: static congestion on `D_m` is at
  least `m / 2`.
* `PaperLib.RobustNetwork.Diamond.exists_linearCost_gap`: existence of strictly positive linear
  edge costs on `D_m` with static-to-dynamic optimal cost ratio at least `m / 4`.
* `PaperLib.RobustNetwork.Diamond.exists_linearCost_log_gap`: logarithmic form
  `minLinearCost lam stat / minLinearCost lam dyn ≥ log |V(D_m)| / (8 * log 2)` for `m ≥ 1`.

## References

* N. Goyal, N. Olver, and F. B. Shepherd, *The VPN conjecture is true*, Journal of the ACM 60(3)
  (2013), Article 17 (preliminary version STOC 2008).
* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129.
-/

public section

namespace PaperLib

namespace RobustNetwork

namespace Diamond

open Finset

private lemma sum_edge_succ {j : ℕ} (g : Edge (j + 1) → ℝ) :
    (∑ e : Edge (j + 1), g e) = ∑ k : Fin 4, ∑ e : Edge j, g (k, e) :=
  Fintype.sum_prod_type g

/-- A sub-diamond of depth `j` embedded inside `D_m`. -/
inductive SubDiamond (m : ℕ) : ℕ → Type
  | root : SubDiamond m m
  | child {j : ℕ} (G : SubDiamond m (j + 1)) (k : Fin 4) : SubDiamond m j

namespace SubDiamond

/-- Vertex embedding of a depth-`j` sub-diamond into `D_m`. -/
def embVert {m : ℕ} : ∀ {j : ℕ}, SubDiamond m j → Vert j → Vert m
  | _, root, v => v
  | _, child G k, v => G.embVert (embedVert k v)

/-- Edge embedding of a depth-`j` sub-diamond into `D_m`. -/
def embEdge {m : ℕ} : ∀ {j : ℕ}, SubDiamond m j → Edge j → Edge m
  | _, root, e => e
  | _, child G k, e => G.embEdge ⟨k, e⟩

/-- Commodity embedding of a depth-`j` sub-diamond into `D_m`. -/
def embComm {m : ℕ} : ∀ {j : ℕ}, SubDiamond m j → Comm j → Comm m
  | _, root, h => h
  | _, child G k, h => G.embComm (Sum.inr ⟨k, h⟩)

@[simp]
theorem embVert_root {m : ℕ} (v : Vert m) : (SubDiamond.root (m := m)).embVert v = v := by rfl

@[simp]
theorem embVert_child {m j : ℕ} (G : SubDiamond m (j + 1)) (k : Fin 4) (v : Vert j) :
    (G.child k).embVert v = G.embVert (embedVert k v) := by rfl

@[simp]
theorem embEdge_root {m : ℕ} (e : Edge m) : (SubDiamond.root (m := m)).embEdge e = e := by rfl

@[simp]
theorem embEdge_child {m j : ℕ} (G : SubDiamond m (j + 1)) (k : Fin 4) (e : Edge j) :
    (G.child k).embEdge e = G.embEdge ⟨k, e⟩ := by rfl

@[simp]
theorem embComm_root {m : ℕ} (h : Comm m) : (SubDiamond.root (m := m)).embComm h = h := by rfl

@[simp]
theorem embComm_child {m j : ℕ} (G : SubDiamond m (j + 1)) (k : Fin 4) (h : Comm j) :
    (G.child k).embComm h = G.embComm (Sum.inr ⟨k, h⟩) := by rfl

theorem embVert_injective {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j), Function.Injective G.embVert
  | _, root => Function.injective_id
  | _, child G k => (embVert_injective G).comp (embedVert_injective k)

theorem embEdge_injective {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j), Function.Injective G.embEdge
  | _, root => Function.injective_id
  | _, child G _k => fun _ _ h => (Prod.mk.inj (embEdge_injective G h)).2

theorem embComm_injective {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j), Function.Injective G.embComm
  | _, root => Function.injective_id
  | _, child G _k => fun _ _ h => (Prod.mk.inj (Sum.inr.inj (embComm_injective G h))).2

theorem embVert_edgeSrc {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j) (e : Edge j),
    (network m).edgeSrc (G.embEdge e) = G.embVert ((network j).edgeSrc e)
  | _, root, _ => rfl
  | _, child G k, e => by
      rw [embEdge_child, embVert_edgeSrc G (k, e), network_succ_edgeSrc, embVert_child]

theorem embVert_edgeDst {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j) (e : Edge j),
    (network m).edgeDst (G.embEdge e) = G.embVert ((network j).edgeDst e)
  | _, root, _ => rfl
  | _, child G k, e => by
      rw [embEdge_child, embVert_edgeDst G (k, e), network_succ_edgeDst, embVert_child]

theorem embVert_commSrc {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j) (h : Comm j),
    (network m).commSrc (G.embComm h) = G.embVert ((network j).commSrc h)
  | _, root, _ => rfl
  | _, child G k, h => by
      rw [embComm_child, embVert_commSrc G (Sum.inr (k, h)), network_succ_commSrc_inr,
        embVert_child]

theorem embVert_commDst {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j) (h : Comm j),
    (network m).commDst (G.embComm h) = G.embVert ((network j).commDst h)
  | _, root, _ => rfl
  | _, child G k, h => by
      rw [embComm_child, embVert_commDst G (Sum.inr (k, h)), network_succ_commDst_inr,
        embVert_child]

/-- Set of internal vertices of sub-diamond `G` in `D_m`. -/
def intVerts {m j : ℕ} (G : SubDiamond m j) : Set (Vert m) :=
  Set.range fun v : IntVert j => G.embVert (Sum.inr v)

theorem child_intVerts_subset {m j : ℕ} (G : SubDiamond m (j + 1)) (k : Fin 4) :
    (G.child k).intVerts ⊆ G.intVerts := by
  rintro _ ⟨v, rfl⟩
  exact ⟨(Sum.inr (k, v) : IntVert (j + 1)), by dsimp only; rw [embVert_child, embedVert_inr]; rfl⟩

/-- Every edge of `D_m` incident to an internal vertex of `G` belongs to `G`. -/
theorem edge_mem_of_intVert {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j) (e : Edge m)
    (v : IntVert j),
    ((network m).edgeSrc e = G.embVert (Sum.inr v) ∨
      (network m).edgeDst e = G.embVert (Sum.inr v)) →
    ∃ e' : Edge j, G.embEdge e' = e
  | _, root, e, _, _ => ⟨e, rfl⟩
  | _, child G k, e, v, hinc => by
      rw [embVert_child, embedVert_inr] at hinc
      have hG : ∃ e₀ : Edge (_ + 1), G.embEdge e₀ = e :=
        edge_mem_of_intVert G e (Sum.inr (k, v)) hinc
      obtain ⟨⟨k', e'⟩, rfl⟩ := hG
      have hsame : k' = k := by
        rcases hinc with h1 | h1
        · rw [embVert_edgeSrc G (k', e')] at h1
          have h2 := embVert_injective G h1
          rw [network_succ_edgeSrc] at h2
          exact embedVert_eq_inr_inr_fst h2
        · rw [embVert_edgeDst G (k', e')] at h1
          have h2 := embVert_injective G h1
          rw [network_succ_edgeDst] at h2
          exact embedVert_eq_inr_inr_fst h2
      subst hsame
      exact ⟨e', rfl⟩

/-- Lifting a nonnegative demand vector and routing flow from `D_j` into `D_m` along `G`. -/
theorem liftFlow {m : ℕ} : ∀ {j : ℕ} (G : SubDiamond m j) {d : Comm j → ℝ}
    (_hd0 : ∀ h, 0 ≤ d h) (_f : RoutingFlow (network j) d),
    ∃ (d' : Comm m → ℝ) (f' : RoutingFlow (network m) d'),
      (∀ h : Comm m, 0 ≤ d' h) ∧
      (∀ h : Comm j, d' (G.embComm h) = d h) ∧
      (∀ h : Comm m, d' h ≠ 0 → ∃ h' : Comm j, G.embComm h' = h) ∧
      (∀ e : Edge j, f'.edgeLoad (G.embEdge e) = _f.edgeLoad e) ∧
      (∀ e : Edge m, (∀ e' : Edge j, G.embEdge e' ≠ e) → f'.edgeLoad e = 0)
  | _, root, d, hd0, f =>
      ⟨d, f, hd0, fun _ => rfl, fun h _ => ⟨h, rfl⟩, fun _ => rfl,
        fun e h => (h e rfl).elim⟩
  | _, child G k, d, hd0, f => by
      let d₁ : Comm (_ + 1) → ℝ := fun h => match h with
        | Sum.inr ⟨k', h'⟩ => if k' = k then d h' else 0
        | _ => 0
      have hd₁ : ∀ h, 0 ≤ d₁ h := by
        rintro (u | ⟨k', h'⟩)
        · cases u; exact le_rfl
        · dsimp [d₁]; split_ifs
          · exact hd0 h'
          · exact le_rfl
      obtain ⟨d', f', hd'0, hd'eq, hd'supp, hload_in, hload_out⟩ :=
        liftFlow G hd₁ (Diamond.liftFlow k f)
      refine ⟨d', f', hd'0, fun h => ?_, fun h hh => ?_, fun e => ?_, fun e he => ?_⟩
      · simpa [embComm, d₁] using hd'eq (Sum.inr ⟨k, h⟩)
      · obtain ⟨h₁, rfl⟩ := hd'supp h hh
        rw [hd'eq] at hh
        rcases h₁ with u | ⟨k', h'⟩
        · cases u; exact absurd rfl hh
        · dsimp [d₁] at hh
          by_cases hk : k' = k
          · subst hk; exact ⟨h', rfl⟩
          · simp [hk] at hh
      · have hfl := liftFlow_edgeLoad k f k e
        simp only [↓reduceIte] at hfl
        rw [embEdge_child, hload_in (k, e)]
        exact hfl
      · by_cases hG : ∃ e₀ : Edge (_ + 1), G.embEdge e₀ = e
        · obtain ⟨⟨k', e'⟩, rfl⟩ := hG
          have hne : k' ≠ k := fun hk => by subst hk; exact he e' rfl
          have hfl := liftFlow_edgeLoad k f k' e'
          simp only [hne, ↓reduceIte] at hfl
          rw [hload_in (k', e')]
          exact hfl
        · push Not at hG
          exact hload_out e hG

/-- Signed net static flow of commodity `h` crossing the `s`-cut of sub-diamond `G`. -/
def netFlow {m j : ℕ} (x : StaticTemplate (network m)) (G : SubDiamond m j) (h : Comm m) : ℝ :=
  ∑ e : Edge j,
    ((if (network j).edgeSrc e ∈ sSide j then (1 : ℝ) else 0) -
      (if (network j).edgeDst e ∈ sSide j then (1 : ℝ) else 0)) *
    (x.fwd h (G.embEdge e) - x.bwd h (G.embEdge e))

theorem netFlow_eq_add {m j : ℕ} (x : StaticTemplate (network m))
    (G : SubDiamond m (j + 1)) (h : Comm m) :
    netFlow x G h = netFlow x (G.child 0) h + netFlow x (G.child 2) h := by
  simp only [netFlow, embEdge_child]
  rw [sum_edge_succ, Fin.sum_univ_four]
  simp only [network_succ_edgeSrc, network_succ_edgeDst]
  have h1 : (∑ e : Edge j,
      ((if embedVert 1 ((network j).edgeSrc e) ∈ sSide (j + 1) then (1 : ℝ) else 0) -
        (if embedVert 1 ((network j).edgeDst e) ∈ sSide (j + 1) then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (1, e)) - x.bwd h (G.embEdge (1, e)))) = 0 := by
    simp [embedVert_notMem_sSide 1 (Or.inl rfl)]
  have h3 : (∑ e : Edge j,
      ((if embedVert 3 ((network j).edgeSrc e) ∈ sSide (j + 1) then (1 : ℝ) else 0) -
        (if embedVert 3 ((network j).edgeDst e) ∈ sSide (j + 1) then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (3, e)) - x.bwd h (G.embEdge (3, e)))) = 0 := by
    simp [embedVert_notMem_sSide 3 (Or.inr rfl)]
  have h0 : ∀ e : Edge j,
      (embedVert 0 ((network j).edgeSrc e) ∈ sSide (j + 1) ↔ (network j).edgeSrc e ∈ sSide j) ∧
      (embedVert 0 ((network j).edgeDst e) ∈ sSide (j + 1) ↔ (network j).edgeDst e ∈ sSide j) :=
    fun e => ⟨embedVert_mem_sSide_iff 0 (Or.inl rfl) _, embedVert_mem_sSide_iff 0 (Or.inl rfl) _⟩
  have h2 : ∀ e : Edge j,
      (embedVert 2 ((network j).edgeSrc e) ∈ sSide (j + 1) ↔ (network j).edgeSrc e ∈ sSide j) ∧
      (embedVert 2 ((network j).edgeDst e) ∈ sSide (j + 1) ↔ (network j).edgeDst e ∈ sSide j) :=
    fun e => ⟨embedVert_mem_sSide_iff 2 (Or.inr rfl) _, embedVert_mem_sSide_iff 2 (Or.inr rfl) _⟩
  rw [h1, h3, add_zero, add_zero]
  simp only [h0, h2]

/-- Vertex cut around `a` inside sub-diamond `G`. -/
def midCutAB {m j : ℕ} (G : SubDiamond m (j + 1)) : Finset (Vert m) :=
  ((Finset.univ : Finset (Vert j)).filter (· ∉ sSide j)).image (G.child 0).embVert ∪
    (sSide j).image (G.child 1).embVert

/-- Vertex cut around `b` inside sub-diamond `G`. -/
def midCutCD {m j : ℕ} (G : SubDiamond m (j + 1)) : Finset (Vert m) :=
  ((Finset.univ : Finset (Vert j)).filter (· ∉ sSide j)).image (G.child 2).embVert ∪
    (sSide j).image (G.child 3).embVert

private theorem mem_midCutAB_iff {m j : ℕ} (G : SubDiamond m (j + 1)) (v : Vert m) :
    v ∈ midCutAB G ↔
      (∃ w : Vert j, w ∉ sSide j ∧ (G.child 0).embVert w = v) ∨
      (∃ w : Vert j, w ∈ sSide j ∧ (G.child 1).embVert w = v) := by
  simp [midCutAB]

private theorem mem_midCutCD_iff {m j : ℕ} (G : SubDiamond m (j + 1)) (v : Vert m) :
    v ∈ midCutCD G ↔
      (∃ w : Vert j, w ∉ sSide j ∧ (G.child 2).embVert w = v) ∨
      (∃ w : Vert j, w ∈ sSide j ∧ (G.child 3).embVert w = v) := by
  simp [midCutCD]

private theorem midCutAB_subset_intVerts {m j : ℕ} (G : SubDiamond m (j + 1)) :
    ∀ v ∈ midCutAB G, v ∈ G.intVerts := by
  intro v hv
  rw [mem_midCutAB_iff] at hv
  rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · rcases w with (_ | _) | w
    · exact (hw (srcVert_mem_sSide j)).elim
    · exact ⟨(Sum.inl false : IntVert (j + 1)), by
        change G.embVert (Sum.inr (Sum.inl false)) = (G.child 0).embVert (dstVert j)
        rw [embVert_child, embedVert_zero_dst]; rfl⟩
    · exact ⟨(Sum.inr (0, w) : IntVert (j + 1)), by
        dsimp only; rw [embVert_child, embedVert_inr]; rfl⟩
  · rcases w with (_ | _) | w
    · exact ⟨(Sum.inl false : IntVert (j + 1)), by
        change G.embVert (Sum.inr (Sum.inl false)) = (G.child 1).embVert (srcVert j)
        rw [embVert_child, embedVert_one_src]; rfl⟩
    · exact (dstVert_notMem_sSide j hw).elim
    · exact ⟨(Sum.inr (1, w) : IntVert (j + 1)), by
        dsimp only; rw [embVert_child, embedVert_inr]; rfl⟩

private theorem midCutCD_subset_intVerts {m j : ℕ} (G : SubDiamond m (j + 1)) :
    ∀ v ∈ midCutCD G, v ∈ G.intVerts := by
  intro v hv
  rw [mem_midCutCD_iff] at hv
  rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · rcases w with (_ | _) | w
    · exact (hw (srcVert_mem_sSide j)).elim
    · exact ⟨(Sum.inl true : IntVert (j + 1)), by
        change G.embVert (Sum.inr (Sum.inl true)) = (G.child 2).embVert (dstVert j)
        rw [embVert_child, embedVert_two_dst]; rfl⟩
    · exact ⟨(Sum.inr (2, w) : IntVert (j + 1)), by
        dsimp only; rw [embVert_child, embedVert_inr]; rfl⟩
  · rcases w with (_ | _) | w
    · exact ⟨(Sum.inl true : IntVert (j + 1)), by
        change G.embVert (Sum.inr (Sum.inl true)) = (G.child 3).embVert (srcVert j)
        rw [embVert_child, embedVert_three_src]; rfl⟩
    · exact (dstVert_notMem_sSide j hw).elim
    · exact ⟨(Sum.inr (3, w) : IntVert (j + 1)), by
        dsimp only; rw [embVert_child, embedVert_inr]; rfl⟩

theorem netFlow_midAB {m j : ℕ} (x : StaticTemplate (network m))
    (G : SubDiamond m (j + 1)) (h : Comm m) :
    -netFlow x (G.child 0) h + netFlow x (G.child 1) h =
      (if (network m).commSrc h ∈ midCutAB G then (1 : ℝ) else 0) -
        (if (network m).commDst h ∈ midCutAB G then (1 : ℝ) else 0) := by
  have hcons := x.sum_cut_conserve h (midCutAB G)
  rw [mul_one] at hcons
  rw [← hcons]
  have h0 (w : Vert j) : (G.child 0).embVert w ∈ midCutAB G ↔ w ∉ sSide j := by
    rw [mem_midCutAB_iff]
    constructor
    · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
      · exact (embVert_injective _ heq) ▸ hu
      · have hw := (embedVert_zero_eq_one (embVert_injective G heq).symm).1
        rw [hw]; exact dstVert_notMem_sSide j
    · intro hw; exact Or.inl ⟨w, hw, rfl⟩
  have h1 (w : Vert j) : (G.child 1).embVert w ∈ midCutAB G ↔ w ∈ sSide j := by
    rw [mem_midCutAB_iff]
    constructor
    · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
      · have hw := (embedVert_zero_eq_one (embVert_injective G heq)).2
        rw [hw]; exact srcVert_mem_sSide j
      · exact (embVert_injective _ heq) ▸ hu
    · intro hw; exact Or.inr ⟨w, hw, rfl⟩
  have h23 (k : Fin 4) (hk : k = 2 ∨ k = 3) (w : Vert j) : (G.child k).embVert w ∉ midCutAB G := by
    rw [mem_midCutAB_iff]
    rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
    · rcases embedVert_eq_of_left_right (Or.inl rfl) hk (embVert_injective G heq) with
        ⟨-, -, rfl, -⟩ | ⟨h01, -, -, -⟩
      · exact hu (srcVert_mem_sSide j)
      · exact absurd h01 (by decide)
    · rcases embedVert_eq_of_left_right (Or.inr rfl) hk (embVert_injective G heq) with
        ⟨h10, -, -, -⟩ | ⟨-, -, rfl, -⟩
      · exact absurd h10 (by decide)
      · exact dstVert_notMem_sSide j hu
  have hsplit :
      (∑ e : Edge m, ((if (network m).edgeSrc e ∈ midCutAB G then (1 : ℝ) else 0) -
        (if (network m).edgeDst e ∈ midCutAB G then (1 : ℝ) else 0)) * (x.fwd h e - x.bwd h e)) =
      ∑ e' : Edge (j + 1),
        ((if (network m).edgeSrc (G.embEdge e') ∈ midCutAB G then (1 : ℝ) else 0) -
          (if (network m).edgeDst (G.embEdge e') ∈ midCutAB G then (1 : ℝ) else 0)) *
        (x.fwd h (G.embEdge e') - x.bwd h (G.embEdge e')) := by
    let g : Edge m → ℝ := fun e =>
      ((if (network m).edgeSrc e ∈ midCutAB G then (1 : ℝ) else 0) -
        (if (network m).edgeDst e ∈ midCutAB G then (1 : ℝ) else 0)) * (x.fwd h e - x.bwd h e)
    symm
    change ∑ e' : Edge (j + 1), g (G.embEdge e') = ∑ e : Edge m, g e
    rw [← Finset.sum_image (f := g) (g := G.embEdge) (fun a _ b _ hab => embEdge_injective G hab)]
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    have hnot : ∀ e' : Edge (j + 1), G.embEdge e' ≠ e := fun e' h' =>
      he (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, h'⟩)
    have hsrc : (network m).edgeSrc e ∉ midCutAB G := fun hs => by
      obtain ⟨v, hv⟩ := midCutAB_subset_intVerts G _ hs
      obtain ⟨e', he'⟩ := edge_mem_of_intVert G e v (Or.inl hv.symm)
      exact hnot e' he'
    have hdst : (network m).edgeDst e ∉ midCutAB G := fun hd => by
      obtain ⟨v, hv⟩ := midCutAB_subset_intVerts G _ hd
      obtain ⟨e', he'⟩ := edge_mem_of_intVert G e v (Or.inr hv.symm)
      exact hnot e' he'
    simp [g, hsrc, hdst]
  rw [hsplit, sum_edge_succ, Fin.sum_univ_four]
  have hz2 : (∑ e : Edge j,
      ((if (network m).edgeSrc (G.embEdge (2, e)) ∈ midCutAB G then (1 : ℝ) else 0) -
        (if (network m).edgeDst (G.embEdge (2, e)) ∈ midCutAB G then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (2, e)) - x.bwd h (G.embEdge (2, e)))) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have hs : (network m).edgeSrc (G.embEdge (2, e)) ∉ midCutAB G := by
      rw [← embEdge_child, embVert_edgeSrc]; exact h23 2 (Or.inl rfl) _
    have hd : (network m).edgeDst (G.embEdge (2, e)) ∉ midCutAB G := by
      rw [← embEdge_child, embVert_edgeDst]; exact h23 2 (Or.inl rfl) _
    simp [hs, hd]
  have hz3 : (∑ e : Edge j,
      ((if (network m).edgeSrc (G.embEdge (3, e)) ∈ midCutAB G then (1 : ℝ) else 0) -
        (if (network m).edgeDst (G.embEdge (3, e)) ∈ midCutAB G then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (3, e)) - x.bwd h (G.embEdge (3, e)))) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have hs : (network m).edgeSrc (G.embEdge (3, e)) ∉ midCutAB G := by
      rw [← embEdge_child, embVert_edgeSrc]; exact h23 3 (Or.inr rfl) _
    have hd : (network m).edgeDst (G.embEdge (3, e)) ∉ midCutAB G := by
      rw [← embEdge_child, embVert_edgeDst]; exact h23 3 (Or.inr rfl) _
    simp [hs, hd]
  have ht0 : (∑ e : Edge j,
      ((if (network m).edgeSrc (G.embEdge (0, e)) ∈ midCutAB G then (1 : ℝ) else 0) -
        (if (network m).edgeDst (G.embEdge (0, e)) ∈ midCutAB G then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (0, e)) - x.bwd h (G.embEdge (0, e)))) = -netFlow x (G.child 0) h := by
    simp only [netFlow, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs : (network m).edgeSrc ((G.child 0).embEdge e) ∈ midCutAB G ↔
        (network j).edgeSrc e ∉ sSide j := by
      rw [embVert_edgeSrc]; exact h0 _
    have hd : (network m).edgeDst ((G.child 0).embEdge e) ∈ midCutAB G ↔
        (network j).edgeDst e ∉ sSide j := by
      rw [embVert_edgeDst]; exact h0 _
    rw [← embEdge_child]
    simp only [hs, hd]
    split_ifs <;> ring
  have ht1 : (∑ e : Edge j,
      ((if (network m).edgeSrc (G.embEdge (1, e)) ∈ midCutAB G then (1 : ℝ) else 0) -
        (if (network m).edgeDst (G.embEdge (1, e)) ∈ midCutAB G then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (1, e)) - x.bwd h (G.embEdge (1, e)))) = netFlow x (G.child 1) h := by
    simp only [netFlow]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs : (network m).edgeSrc ((G.child 1).embEdge e) ∈ midCutAB G ↔
        (network j).edgeSrc e ∈ sSide j := by
      rw [embVert_edgeSrc]; exact h1 _
    have hd : (network m).edgeDst ((G.child 1).embEdge e) ∈ midCutAB G ↔
        (network j).edgeDst e ∈ sSide j := by
      rw [embVert_edgeDst]; exact h1 _
    rw [← embEdge_child]
    simp only [hs, hd]
  rw [hz2, hz3, ht0, ht1, add_zero, add_zero]

theorem netFlow_midCD {m j : ℕ} (x : StaticTemplate (network m))
    (G : SubDiamond m (j + 1)) (h : Comm m) :
    -netFlow x (G.child 2) h + netFlow x (G.child 3) h =
      (if (network m).commSrc h ∈ midCutCD G then (1 : ℝ) else 0) -
        (if (network m).commDst h ∈ midCutCD G then (1 : ℝ) else 0) := by
  have hcons := x.sum_cut_conserve h (midCutCD G)
  rw [mul_one] at hcons
  rw [← hcons]
  have h2 (w : Vert j) : (G.child 2).embVert w ∈ midCutCD G ↔ w ∉ sSide j := by
    rw [mem_midCutCD_iff]
    constructor
    · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
      · exact (embVert_injective _ heq) ▸ hu
      · have hw := (embedVert_two_eq_three (embVert_injective G heq).symm).1
        rw [hw]; exact dstVert_notMem_sSide j
    · intro hw; exact Or.inl ⟨w, hw, rfl⟩
  have h3 (w : Vert j) : (G.child 3).embVert w ∈ midCutCD G ↔ w ∈ sSide j := by
    rw [mem_midCutCD_iff]
    constructor
    · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
      · have hw := (embedVert_two_eq_three (embVert_injective G heq)).2
        rw [hw]; exact srcVert_mem_sSide j
      · exact (embVert_injective _ heq) ▸ hu
    · intro hw; exact Or.inr ⟨w, hw, rfl⟩
  have h01 (k : Fin 4) (hk : k = 0 ∨ k = 1) (w : Vert j) : (G.child k).embVert w ∉ midCutCD G := by
    rw [mem_midCutCD_iff]
    rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
    · rcases embedVert_eq_of_left_right hk (Or.inl rfl) (embVert_injective G heq).symm with
        ⟨-, -, -, rfl⟩ | ⟨-, h23, -, -⟩
      · exact hu (srcVert_mem_sSide j)
      · exact absurd h23 (by decide)
    · rcases embedVert_eq_of_left_right hk (Or.inr rfl) (embVert_injective G heq).symm with
        ⟨-, h32, -, -⟩ | ⟨-, -, -, rfl⟩
      · exact absurd h32 (by decide)
      · exact dstVert_notMem_sSide j hu
  have hsplit :
      (∑ e : Edge m, ((if (network m).edgeSrc e ∈ midCutCD G then (1 : ℝ) else 0) -
        (if (network m).edgeDst e ∈ midCutCD G then (1 : ℝ) else 0)) * (x.fwd h e - x.bwd h e)) =
      ∑ e' : Edge (j + 1),
        ((if (network m).edgeSrc (G.embEdge e') ∈ midCutCD G then (1 : ℝ) else 0) -
          (if (network m).edgeDst (G.embEdge e') ∈ midCutCD G then (1 : ℝ) else 0)) *
        (x.fwd h (G.embEdge e') - x.bwd h (G.embEdge e')) := by
    let g : Edge m → ℝ := fun e =>
      ((if (network m).edgeSrc e ∈ midCutCD G then (1 : ℝ) else 0) -
        (if (network m).edgeDst e ∈ midCutCD G then (1 : ℝ) else 0)) * (x.fwd h e - x.bwd h e)
    symm
    change ∑ e' : Edge (j + 1), g (G.embEdge e') = ∑ e : Edge m, g e
    rw [← Finset.sum_image (f := g) (g := G.embEdge) (fun a _ b _ hab => embEdge_injective G hab)]
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    have hnot : ∀ e' : Edge (j + 1), G.embEdge e' ≠ e := fun e' h' =>
      he (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, h'⟩)
    have hsrc : (network m).edgeSrc e ∉ midCutCD G := fun hs => by
      obtain ⟨v, hv⟩ := midCutCD_subset_intVerts G _ hs
      obtain ⟨e', he'⟩ := edge_mem_of_intVert G e v (Or.inl hv.symm)
      exact hnot e' he'
    have hdst : (network m).edgeDst e ∉ midCutCD G := fun hd => by
      obtain ⟨v, hv⟩ := midCutCD_subset_intVerts G _ hd
      obtain ⟨e', he'⟩ := edge_mem_of_intVert G e v (Or.inr hv.symm)
      exact hnot e' he'
    simp [g, hsrc, hdst]
  rw [hsplit, sum_edge_succ, Fin.sum_univ_four]
  have hz0 : (∑ e : Edge j,
      ((if (network m).edgeSrc (G.embEdge (0, e)) ∈ midCutCD G then (1 : ℝ) else 0) -
        (if (network m).edgeDst (G.embEdge (0, e)) ∈ midCutCD G then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (0, e)) - x.bwd h (G.embEdge (0, e)))) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have hs : (network m).edgeSrc (G.embEdge (0, e)) ∉ midCutCD G := by
      rw [← embEdge_child, embVert_edgeSrc]; exact h01 0 (Or.inl rfl) _
    have hd : (network m).edgeDst (G.embEdge (0, e)) ∉ midCutCD G := by
      rw [← embEdge_child, embVert_edgeDst]; exact h01 0 (Or.inl rfl) _
    simp [hs, hd]
  have hz1 : (∑ e : Edge j,
      ((if (network m).edgeSrc (G.embEdge (1, e)) ∈ midCutCD G then (1 : ℝ) else 0) -
        (if (network m).edgeDst (G.embEdge (1, e)) ∈ midCutCD G then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (1, e)) - x.bwd h (G.embEdge (1, e)))) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have hs : (network m).edgeSrc (G.embEdge (1, e)) ∉ midCutCD G := by
      rw [← embEdge_child, embVert_edgeSrc]; exact h01 1 (Or.inr rfl) _
    have hd : (network m).edgeDst (G.embEdge (1, e)) ∉ midCutCD G := by
      rw [← embEdge_child, embVert_edgeDst]; exact h01 1 (Or.inr rfl) _
    simp [hs, hd]
  have ht2 : (∑ e : Edge j,
      ((if (network m).edgeSrc (G.embEdge (2, e)) ∈ midCutCD G then (1 : ℝ) else 0) -
        (if (network m).edgeDst (G.embEdge (2, e)) ∈ midCutCD G then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (2, e)) - x.bwd h (G.embEdge (2, e)))) = -netFlow x (G.child 2) h := by
    simp only [netFlow, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs : (network m).edgeSrc ((G.child 2).embEdge e) ∈ midCutCD G ↔
        (network j).edgeSrc e ∉ sSide j := by
      rw [embVert_edgeSrc]; exact h2 _
    have hd : (network m).edgeDst ((G.child 2).embEdge e) ∈ midCutCD G ↔
        (network j).edgeDst e ∉ sSide j := by
      rw [embVert_edgeDst]; exact h2 _
    rw [← embEdge_child]
    simp only [hs, hd]
    split_ifs <;> ring
  have ht3 : (∑ e : Edge j,
      ((if (network m).edgeSrc (G.embEdge (3, e)) ∈ midCutCD G then (1 : ℝ) else 0) -
        (if (network m).edgeDst (G.embEdge (3, e)) ∈ midCutCD G then (1 : ℝ) else 0)) *
      (x.fwd h (G.embEdge (3, e)) - x.bwd h (G.embEdge (3, e)))) = netFlow x (G.child 3) h := by
    simp only [netFlow]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs : (network m).edgeSrc ((G.child 3).embEdge e) ∈ midCutCD G ↔
        (network j).edgeSrc e ∈ sSide j := by
      rw [embVert_edgeSrc]; exact h3 _
    have hd : (network m).edgeDst ((G.child 3).embEdge e) ∈ midCutCD G ↔
        (network j).edgeDst e ∈ sSide j := by
      rw [embVert_edgeDst]; exact h3 _
    rw [← embEdge_child]
    simp only [hs, hd]
  rw [hz0, hz1, ht2, ht3, zero_add, zero_add]

/-- Core inductive descent: for any static template `x` on `D_m` and any `r + j = m`, there is a
depth-`j` sub-diamond `G` and a demand `d` dynamically routable in `D_m \ E(G)` at unit capacity
whose net static flow through `G` is at least `(r / 2) * 2 ^ j`. -/
theorem exists_descent {m : ℕ} (x : StaticTemplate (network m)) :
    ∀ (r j : ℕ), r + j = m →
      ∃ (G : SubDiamond m j) (d : Comm m → ℝ) (f : RoutingFlow (network m) d),
        (∀ h, 0 ≤ d h) ∧
        (∀ e, f.edgeLoad e ≤ 1) ∧
        (∀ e : Edge j, f.edgeLoad (G.embEdge e) = 0) ∧
        (∀ h, d h ≠ 0 → (network m).commSrc h ∉ G.intVerts ∧
          (network m).commDst h ∉ G.intVerts) ∧
        (r : ℝ) / 2 * (2 : ℝ) ^ j ≤ ∑ h : Comm m, d h * |netFlow x G h|
  | 0, j, hrj => by
      have hj : j = m := by omega
      subst hj
      refine ⟨root, 0, RoutingFlow.zero _, fun _ => le_rfl, fun _ => by simp,
        fun _ => by simp, fun _ h => (h rfl).elim, by simp⟩
  | r + 1, j, hrj => by
      obtain ⟨G, d, f, hd0, hfload, hfzero, hsupp, hphi⟩ :=
        exists_descent x r (j + 1) (by omega)
      let hTop : Comm m := G.embComm (Sum.inl ())
      have hsrcTop : (network m).commSrc hTop = G.embVert (midA j) := by
        rw [embVert_commSrc G (Sum.inl ()), network_succ_commSrc_inl]
      have hdstTop : (network m).commDst hTop = G.embVert (midB j) := by
        rw [embVert_commDst G (Sum.inl ()), network_succ_commDst_inl]
      have hTopAB : |netFlow x (G.child 0) hTop| + |netFlow x (G.child 1) hTop| ≥ 1 := by
        have h := netFlow_midAB x G hTop
        have ha : (network m).commSrc hTop ∈ midCutAB G := by
          rw [hsrcTop, mem_midCutAB_iff]
          exact Or.inr ⟨srcVert j, srcVert_mem_sSide j, by rw [embVert_child, embedVert_one_src]⟩
        have hb : (network m).commDst hTop ∉ midCutAB G := by
          rw [hdstTop, mem_midCutAB_iff]
          rintro (⟨w, -, hw⟩ | ⟨w, -, hw⟩)
          · exact embedVert_ne_midB_of_left (Or.inl rfl) w (embVert_injective G hw)
          · exact embedVert_ne_midB_of_left (Or.inr rfl) w (embVert_injective G hw)
        simp only [ha, hb, ↓reduceIte, sub_zero] at h
        have htri : |netFlow x (G.child 1) hTop - netFlow x (G.child 0) hTop| ≤
            |netFlow x (G.child 0) hTop| + |netFlow x (G.child 1) hTop| := by
          have := abs_sub (netFlow x (G.child 1) hTop) (netFlow x (G.child 0) hTop)
          linarith
        have h1 : netFlow x (G.child 1) hTop - netFlow x (G.child 0) hTop = 1 := by linarith
        rw [h1, abs_one] at htri
        exact htri
      have hTopCD : |netFlow x (G.child 2) hTop| + |netFlow x (G.child 3) hTop| ≥ 1 := by
        have h := netFlow_midCD x G hTop
        have ha : (network m).commSrc hTop ∉ midCutCD G := by
          rw [hsrcTop, mem_midCutCD_iff]
          rintro (⟨w, -, hw⟩ | ⟨w, -, hw⟩)
          · exact embedVert_ne_midA_of_right (Or.inl rfl) w (embVert_injective G hw)
          · exact embedVert_ne_midA_of_right (Or.inr rfl) w (embVert_injective G hw)
        have hb : (network m).commDst hTop ∈ midCutCD G := by
          rw [hdstTop, mem_midCutCD_iff]
          exact Or.inr ⟨srcVert j, srcVert_mem_sSide j, by rw [embVert_child, embedVert_three_src]⟩
        simp only [ha, hb, ↓reduceIte, zero_sub] at h
        have htri : |netFlow x (G.child 3) hTop - netFlow x (G.child 2) hTop| ≤
            |netFlow x (G.child 2) hTop| + |netFlow x (G.child 3) hTop| := by
          have := abs_sub (netFlow x (G.child 3) hTop) (netFlow x (G.child 2) hTop)
          linarith
        have h1 : netFlow x (G.child 3) hTop - netFlow x (G.child 2) hTop = -1 := by linarith
        rw [h1, abs_neg, abs_one] at htri
        exact htri
      let dNew : Comm m → ℝ := fun h => d h + (if h = hTop then (2 : ℝ) ^ j else 0)
      have hsum4 : 4 * (((r + 1 : ℕ) : ℝ) / 2 * (2 : ℝ) ^ j) ≤
          ∑ k : Fin 4, ∑ h : Comm m, dNew h * |netFlow x (G.child k) h| := by
        have hswap : (∑ k : Fin 4, ∑ h : Comm m, dNew h * |netFlow x (G.child k) h|) =
            (∑ h : Comm m, d h * ∑ k : Fin 4, |netFlow x (G.child k) h|) +
              (2 : ℝ) ^ j * ∑ k : Fin 4, |netFlow x (G.child k) hTop| := by
          rw [Finset.sum_comm]
          simp only [dNew, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hswap]
        have hpart1 : 2 * (∑ h : Comm m, d h * |netFlow x G h|) ≤
            ∑ h : Comm m, d h * ∑ k : Fin 4, |netFlow x (G.child k) h| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun h _ => ?_
          by_cases hdh : d h = 0
          · simp [hdh]
          · have hs := hsupp h hdh
            have hAB : netFlow x (G.child 0) h = netFlow x (G.child 1) h := by
              have hc := netFlow_midAB x G h
              have hs' : (network m).commSrc h ∉ midCutAB G :=
                fun hm => hs.1 (midCutAB_subset_intVerts G _ hm)
              have hd' : (network m).commDst h ∉ midCutAB G :=
                fun hm => hs.2 (midCutAB_subset_intVerts G _ hm)
              simp only [hs', hd', ↓reduceIte, sub_self] at hc
              linarith
            have hCD : netFlow x (G.child 2) h = netFlow x (G.child 3) h := by
              have hc := netFlow_midCD x G h
              have hs' : (network m).commSrc h ∉ midCutCD G :=
                fun hm => hs.1 (midCutCD_subset_intVerts G _ hm)
              have hd' : (network m).commDst h ∉ midCutCD G :=
                fun hm => hs.2 (midCutCD_subset_intVerts G _ hm)
              simp only [hs', hd', ↓reduceIte, sub_self] at hc
              linarith
            have hadd := netFlow_eq_add x G h
            have htri : |netFlow x G h| ≤
                |netFlow x (G.child 0) h| + |netFlow x (G.child 2) h| := by
              rw [hadd]; exact abs_add_le _ _
            have h4k : ∑ k : Fin 4, |netFlow x (G.child k) h| =
                2 * (|netFlow x (G.child 0) h| + |netFlow x (G.child 2) h|) := by
              rw [Fin.sum_univ_four, hAB, hCD]; ring
            rw [h4k]
            have hdn := hd0 h
            nlinarith
        have hpart2 : 2 * (2 : ℝ) ^ j ≤
          (2 : ℝ) ^ j * ∑ k : Fin 4, |netFlow x (G.child k) hTop| := by
          rw [Fin.sum_univ_four]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
          nlinarith
        have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
        rw [hpow] at hphi
        push_cast
        linarith
      have hexk : ∃ k : Fin 4,
          (((r + 1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ j ≤
            ∑ h : Comm m, dNew h * |netFlow x (G.child k) h| := by
        by_contra hno
        push Not at hno
        have hlt : (∑ k : Fin 4, ∑ h : Comm m, dNew h * |netFlow x (G.child k) h|) <
            ∑ _k : Fin 4, (((r + 1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ j :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hno k
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        linarith
      obtain ⟨k, hk⟩ := hexk
      have hd_ab0 : ∀ h : Comm (j + 1),
          0 ≤ (match h with | Sum.inl () => (2 : ℝ) ^ j | _ => 0) := by
        rintro (u | _)
        · cases u; positivity
        · positivity
      let f_ab : RoutingFlow (network (j + 1))
          (fun h => match h with | Sum.inl () => (2 : ℝ) ^ j | _ => 0) :=
        if k = 0 ∨ k = 2 then abFlowRight j else abFlowLeft j
      obtain ⟨d_ab, f_ab', hd_ab', hd_abeq, hd_absupp, hload_in, hload_out⟩ :=
        liftFlow G hd_ab0 f_ab
      have hdNew_eq : d + d_ab = dNew := by
        ext h
        simp only [Pi.add_apply, dNew]
        by_cases hh : h = hTop
        · subst hh; simp [hTop, hd_abeq (Sum.inl ())]
        · have hzero : d_ab h = 0 := by
            by_contra hnz
            obtain ⟨h', rfl⟩ := hd_absupp h hnz
            rcases h' with u | h'
            · cases u; exact hh rfl
            · exact hnz (hd_abeq (Sum.inr h'))
          simp [hh, hzero]
      let fNew : RoutingFlow (network m) dNew := hdNew_eq ▸ f.add f_ab'
      have hfNew_load : ∀ e : Edge m, fNew.edgeLoad e = f.edgeLoad e + f_ab'.edgeLoad e := by
        intro e
        have hadd : ∀ (d₁ d₂ d' : Comm m → ℝ) (hd : d₁ + d₂ = d')
            (f₁ : RoutingFlow (network m) d₁) (f₂ : RoutingFlow (network m) d₂),
            (hd ▸ f₁.add f₂ : RoutingFlow (network m) d').edgeLoad e =
              f₁.edgeLoad e + f₂.edgeLoad e := by
          rintro d₁ d₂ _ rfl f₁ f₂
          exact RoutingFlow.edgeLoad_add f₁ f₂ e
        exact hadd _ _ _ _ _ _
      refine ⟨G.child k, dNew, fNew,
        fun h => by rw [← hdNew_eq]; exact add_nonneg (hd0 h) (hd_ab' h),
        fun e => ?_, fun e => ?_, fun h hh => ?_, hk⟩
      · rw [hfNew_load e]
        by_cases hG : ∃ e₀ : Edge (j + 1), G.embEdge e₀ = e
        · obtain ⟨e₀, rfl⟩ := hG
          rw [hfzero e₀, zero_add, hload_in e₀]
          by_cases hk02 : k = 0 ∨ k = 2 <;> simp only [f_ab, hk02, ↓reduceIte]
          · exact abFlowRight_edgeLoad_le j e₀
          · exact abFlowLeft_edgeLoad_le j e₀
        · push Not at hG
          rw [hload_out e hG, add_zero]
          exact hfload e
      · rw [hfNew_load ((G.child k).embEdge e), embEdge_child, hfzero (k, e), zero_add,
          hload_in (k, e)]
        by_cases hk02 : k = 0 ∨ k = 2 <;> simp only [f_ab, hk02, ↓reduceIte]
        · exact abFlowRight_edgeLoad_eq_zero_left j k hk02 e
        · have hk13 : k = 1 ∨ k = 3 := by fin_cases k <;> simp at hk02 ⊢
          exact abFlowLeft_edgeLoad_eq_zero_right j k hk13 e
      · by_cases hdh : d h ≠ 0
        · exact ⟨fun hm => (hsupp h hdh).1 (child_intVerts_subset G k hm),
            fun hm => (hsupp h hdh).2 (child_intVerts_subset G k hm)⟩
        · push Not at hdh
          have hhTop : h = hTop := by
            by_contra hne
            exact hh (by simp [dNew, hdh, hne])
          subst hhTop
          constructor
          · rintro ⟨v, hv⟩
            rw [hsrcTop] at hv
            exact embedVert_inr_ne_midA k v (embVert_injective G hv)
          · rintro ⟨v, hv⟩
            rw [hdstTop] at hv
            exact embedVert_inr_ne_midB k v (embVert_injective G hv)

end SubDiamond

/-- Explicit static routing template on `D_m`. -/
noncomputable def defaultTemplate : ∀ m, StaticTemplate (network m)
  | 0 => {
      fwd := fun h => h.elim
      bwd := fun h => h.elim
      fwd_nonneg := fun h => h.elim
      bwd_nonneg := fun h => h.elim
      conserve := fun h => h.elim
    }
  | m + 1 => {
      fwd := fun h e => match h with
        | Sum.inl () => ((2 : ℝ) ^ m)⁻¹ * (abFlowLeft m).fwd (Sum.inl ()) e
        | Sum.inr ⟨k, h'⟩ => if e.1 = k then (defaultTemplate m).fwd h' e.2 else 0
      bwd := fun h e => match h with
        | Sum.inl () => ((2 : ℝ) ^ m)⁻¹ * (abFlowLeft m).bwd (Sum.inl ()) e
        | Sum.inr ⟨k, h'⟩ => if e.1 = k then (defaultTemplate m).bwd h' e.2 else 0
      fwd_nonneg := fun h e => by
        rcases h with u | ⟨k, h'⟩
        · cases u; exact mul_nonneg (by positivity) ((abFlowLeft m).fwd_nonneg _ _)
        · dsimp; split_ifs
          · exact (defaultTemplate m).fwd_nonneg h' e.2
          · exact le_rfl
      bwd_nonneg := fun h e => by
        rcases h with u | ⟨k, h'⟩
        · cases u; exact mul_nonneg (by positivity) ((abFlowLeft m).bwd_nonneg _ _)
        · dsimp; split_ifs
          · exact (defaultTemplate m).bwd_nonneg h' e.2
          · exact le_rfl
      conserve := fun h v => by
        rcases h with u | ⟨k, h'⟩
        · cases u
          have hc := congrArg (((2 : ℝ) ^ m)⁻¹ * ·) ((abFlowLeft m).conserve (Sum.inl ()) v)
          simp only [Finset.mul_sum, mul_sub] at hc ⊢
          convert hc using 1
          · refine Finset.sum_congr rfl fun e _ => ?_
            ring
          · simp only [network_succ_commSrc_inl, network_succ_commDst_inl]
            split_ifs <;> simp
        · rw [sum_edge_succ]
          simp only [network_succ_edgeSrc, network_succ_edgeDst, network_succ_commSrc_inr,
            network_succ_commDst_inr]
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte]
            by_cases hv : ∃ u : Vert m, embedVert k u = v
            · obtain ⟨u, rfl⟩ := hv
              simpa only [(embedVert_injective k).eq_iff] using (defaultTemplate m).conserve h' u
            · push Not at hv; simp [hv]
          · intro k' _ hk'; simp [hk']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
    }

theorem statCapSet_nonempty (m : ℕ) :
    (statCapSet (network m) (unitDemandPolytope m)).Nonempty := by
  let x := defaultTemplate m
  let u : Edge m → ℝ := fun e => ∑ h : Comm m, (4 : ℝ) ^ m * (x.fwd h e + x.bwd h e)
  refine ⟨u, mem_statCapSet_iff.mpr ⟨fun e => Finset.sum_nonneg fun h _ =>
    mul_nonneg (by positivity) (add_nonneg (x.fwd_nonneg h e) (x.bwd_nonneg h e)),
    x, fun d hd => isStatRoutableBy_iff.mpr fun e => ?_⟩⟩
  refine Finset.sum_le_sum fun h _ => ?_
  have hbound : d h ≤ (4 : ℝ) ^ m := by
    have hcut := (mem_unitDemandPolytope_iff.mp hd).2.cut_lower_bound {(network m).commSrc h}
    have hne_end : ∀ (k : ℕ) (c : Comm k), (network k).commSrc c ≠ (network k).commDst c := by
      intro k
      induction k with
      | zero => intro c; exact c.elim
      | succ k ih =>
          rintro (u | ⟨j, c⟩)
          · cases u; rw [network_succ_commSrc_inl, network_succ_commDst_inl]; exact midA_ne_midB k
          · intro hc
            rw [network_succ_commSrc_inr, network_succ_commDst_inr] at hc
            exact ih c (embedVert_injective j hc)
    have hmem : h ∈ Finset.univ.filter (fun h' : Comm m =>
        (network m).commSrc h' ∈ ({(network m).commSrc h} : Finset (Vert m)) ↔
          (network m).commDst h' ∉ ({(network m).commSrc h} : Finset (Vert m))) := by
      simp [(hne_end m h).symm]
    calc d h ≤ |d h| := le_abs_self _
      _ ≤ ∑ h' : Comm m with
            ((network m).commSrc h' ∈ ({(network m).commSrc h} : Finset (Vert m)) ↔
              (network m).commDst h' ∉ ({(network m).commSrc h} : Finset (Vert m))),
            |d h'| := Finset.single_le_sum (fun h' _ => abs_nonneg (d h')) hmem
      _ ≤ ∑ _e : Edge m with
            ((network m).edgeSrc _e ∈ ({(network m).commSrc h} : Finset (Vert m)) ↔
              (network m).edgeDst _e ∉ ({(network m).commSrc h} : Finset (Vert m))), (1 : ℝ) := hcut
      _ ≤ ∑ _e : Edge m, (1 : ℝ) := Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one
      _ = (4 : ℝ) ^ m := by simp [card_edge]
  exact mul_le_mul_of_nonneg_right hbound (add_nonneg (x.fwd_nonneg h e) (x.bwd_nonneg h e))

/-- **Static congestion lower bound on `D_m`**: every static routing on the depth-`m` diamond
network `D_m` with unit capacities incurs congestion at least `m / 2`. -/
theorem half_le_minCongestion_stat (m : ℕ) :
    (m : ℝ) / 2 ≤ minCongestion (fun _ => 1) (statCapSet (network m) (unitDemandPolytope m)) := by
  rw [minCongestion_eq_sInf]
  refine le_csInf (primalCongestionSet_nonempty (fun _ => zero_lt_one) (statCapSet_nonempty m)) ?_
  rintro β ⟨_, u, hu, hle⟩
  obtain ⟨_, x, hx⟩ := mem_statCapSet_iff.mp hu
  obtain ⟨G, d, f, hd0, hfload, _, _, hphi⟩ := SubDiamond.exists_descent x m 0 (add_zero m)
  have hd_mem : d ∈ unitDemandPolytope m :=
    mem_unitDemandPolytope_iff.mpr ⟨hd0, isDynRoutable_iff.mpr ⟨f, hfload⟩⟩
  let eStar : Edge m := G.embEdge ()
  have hload_star := isStatRoutableBy_iff.mp (hx d hd_mem) eStar
  have hnet : ∀ h : Comm m, |SubDiamond.netFlow x G h| ≤ x.fwd h eStar + x.bwd h eStar := by
    intro h
    have hu0 : ∀ g : Edge 0 → ℝ, (∑ e : Edge 0, g e) = g (() : Edge 0) :=
      fun g => Fintype.sum_unique (fun e : Unit => g e)
    rw [SubDiamond.netFlow, hu0, network_zero_edgeSrc (() : Edge 0),
      network_zero_edgeDst (() : Edge 0)]
    simp only [srcVert_mem_sSide, dstVert_notMem_sSide, ↓reduceIte, sub_zero, one_mul]
    have h1 := x.fwd_nonneg h eStar
    have h2 := x.bwd_nonneg h eStar
    rw [abs_le]; constructor <;> linarith
  have hsum_le : (∑ h : Comm m, d h * |SubDiamond.netFlow x G h|) ≤
      ∑ h : Comm m, d h * (x.fwd h eStar + x.bwd h eStar) :=
    Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hnet h) (hd0 h)
  have hbeta : u eStar ≤ β := by simpa using hle eStar
  simp only [pow_zero, mul_one] at hphi
  linarith

/-- **Static-vs-dynamic linear reservation cost gap on `D_m`**: for every `m ≥ 1`, there exist
strictly positive edge reservation costs `lam` on `D_m` whose static-to-dynamic optimal
linear-cost ratio is at least `m / 4`. -/
theorem exists_linearCost_gap {m : ℕ} (hm : 1 ≤ m) :
    ∃ lam : Edge m → ℝ, (∀ e, 0 < lam e) ∧
      0 < minLinearCost lam (dynCapSet (network m) (unitDemandPolytope m)) ∧
      (m : ℝ) / 4 ≤
        minLinearCost lam (statCapSet (network m) (unitDemandPolytope m)) /
          minLinearCost lam (dynCapSet (network m) (unitDemandPolytope m)) := by
  obtain ⟨S, hS, hEq⟩ := exists_finite_convexHull_unitDemandPolytope m
  have hstat_poly : IsMatrixPolyhedron (statCapSet (network m) (unitDemandPolytope m)) := by
    rw [hEq]; exact isMatrixPolyhedron_statCapSet_of_convexHull (network m) hS
  have hdyn_poly : IsMatrixPolyhedron (dynCapSet (network m) (unitDemandPolytope m)) := by
    rw [hEq]; exact isMatrixPolyhedron_dynCapSet_of_convexHull (network m) hS
  have hdyn_ne : (dynCapSet (network m) (unitDemandPolytope m)).Nonempty :=
    ⟨fun _ => 1, mem_dynCapSet_iff.mpr ⟨fun _ => zero_le_one,
      fun _ hd => (mem_unitDemandPolytope_iff.mp hd).2⟩⟩
  have hdyn_eq : minCongestion (fun _ => 1) (dynCapSet (network m) (unitDemandPolytope m)) = 1 :=
    minCongestion_dyn_eq_one hm
  obtain ⟨lam, _, hlam_pos, hdyn_pos, hgap⟩ :=
    exists_linearCost_gap_of_congestion_gap (c := fun _ : Edge m => (1 : ℝ))
      (fun _ => zero_lt_one) (statCapSet_nonempty m) (fun _ hu => (mem_statCapSet_iff.mp hu).1)
      hstat_poly hdyn_ne (fun _ hu => (mem_dynCapSet_iff.mp hu).1) hdyn_poly
      (by rw [hdyn_eq]; exact zero_lt_one) (ε := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨lam, hlam_pos, hdyn_pos, ?_⟩
  rw [hdyn_eq, div_one] at hgap
  have hstat := half_le_minCongestion_stat m
  linarith

/-- **Logarithmic static-vs-dynamic linear-cost gap**: on `D_m` (`m ≥ 1`), the static-to-dynamic
linear-cost ratio is at least `log |V(D_m)| / (8 * log 2)`. -/
theorem exists_linearCost_log_gap {m : ℕ} (hm : 1 ≤ m) :
    ∃ lam : Edge m → ℝ, (∀ e, 0 < lam e) ∧
      0 < minLinearCost lam (dynCapSet (network m) (unitDemandPolytope m)) ∧
      Real.log (Fintype.card (Vert m) : ℝ) / (8 * Real.log 2) ≤
        minLinearCost lam (statCapSet (network m) (unitDemandPolytope m)) /
          minLinearCost lam (dynCapSet (network m) (unitDemandPolytope m)) := by
  obtain ⟨lam, hpos, hdyn, hgap⟩ := exists_linearCost_gap hm
  refine ⟨lam, hpos, hdyn, le_trans ?_ hgap⟩
  have hcard : (Fintype.card (Vert m) : ℝ) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast card_vert_le_four_pow hm
  have hcard_pos : (0 : ℝ) < (Fintype.card (Vert m) : ℝ) := by
    have : 0 < Fintype.card (Vert m) := by
      have := card_vert m
      have : 0 < 4 ^ m := by positivity
      omega
    exact_mod_cast this
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log (Fintype.card (Vert m) : ℝ) ≤ (2 * (m : ℝ)) * Real.log 2 := by
    calc Real.log (Fintype.card (Vert m) : ℝ)
        ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log hcard_pos hcard
      _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m
      _ = (m : ℝ) * Real.log ((2 : ℝ) ^ 2) := by norm_num
      _ = (m : ℝ) * (2 * Real.log 2) := by rw [Real.log_pow]; norm_num
      _ = (2 * (m : ℝ)) * Real.log 2 := by ring
  rw [div_le_iff₀ (by positivity)]
  calc Real.log (Fintype.card (Vert m) : ℝ)
      ≤ (2 * (m : ℝ)) * Real.log 2 := hlog
    _ = (m : ℝ) / 4 * (8 * Real.log 2) := by ring

end Diamond

end RobustNetwork

end PaperLib
