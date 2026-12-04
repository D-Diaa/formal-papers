module

public import PaperLib.Combinatorics.SimpleGraph.TokenSwapping.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Distance Lower Bounds and Walk-Avoidance Bridges for Token Swapping

This module develops classical metric lower bounds for the token swapping distance on a simple
graph $H$ together with vertex-deletion walk/path distance equivalences under standard Lean axioms:

1. **Basic distance lower bound**:
   - `PaperLib.SimpleGraph.sum_dist_le_two_mul_length`: every valid swap sequence $S$ realizing
     $\sigma$ satisfies $\sum_{v \in V} \mathrm{dist}_H(v, \sigma(v)) \le 2 |S|$.
   - `PaperLib.SimpleGraph.Connected.ceil_half_sum_dist_le_tokenSwapDist`: on a finite connected
     graph $H$, $\lceil \frac{1}{2} \sum_{v \in V} \mathrm{dist}_H(v, \sigma(v)) \rceil \le
     \mathrm{tokenSwapDist}_H(\sigma)$.
2. **Vertex-deletion walk and path distance bridges**:
   - `PaperLib.SimpleGraph.le_edist_induce_ne_iff_forall_walk`,
     `PaperLib.SimpleGraph.le_edist_induce_ne_iff_forall_path`,
     `PaperLib.SimpleGraph.Reachable.le_dist_induce_ne_iff_forall_walk`,
     `PaperLib.SimpleGraph.Reachable.le_dist_induce_ne_iff_forall_path`: equivalence between
     distance lower bounds in the vertex-deleted induced subgraph $H[V \setminus \{b\}]$ and
     walk/path avoidance lower bounds in $H$.

## Main results

- `PaperLib.SimpleGraph.sum_dist_le_two_mul_length`,
  `PaperLib.SimpleGraph.Connected.ceil_half_sum_dist_le_tokenSwapDist`: basic distance lower
  bound.
- `PaperLib.SimpleGraph.le_edist_induce_ne_iff_forall_walk`,
  `PaperLib.SimpleGraph.le_edist_induce_ne_iff_forall_path`,
  `PaperLib.SimpleGraph.Reachable.le_dist_induce_ne_iff_forall_walk`,
  `PaperLib.SimpleGraph.Reachable.le_dist_induce_ne_iff_forall_path`: walk-avoidance /
  vertex-deletion distance bridge.

## References

- É. Bonnet, T. Miltzow, and P. Rzążewski, *Complexity of Token Swapping and Its Variants*,
  Algorithmica **80**(9) (2018), 2656–2682, DOI: `10.1007/s00453-017-0387-0`.
- J. Kawahara, T. Saitoh, and R. Yoshinaka, *The Time Complexity of the Token Swapping Problem and
  Its Parallel Variants*, in: WALCOM 2017, LNCS **10167**, Springer, 2017, pp. 448–459,
  DOI: `10.1007/978-3-319-53925-6_35`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, DOI: `10.1007/978-1-4612-0619-4`.
- S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer, 2011, DOI: `10.1007/978-3-642-17364-6`.
- B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer, 2001, DOI: `10.1007/978-1-4757-6804-6`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section BasicDistanceBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_dist_adj_swap {H : SimpleGraph V} {a b : V} (hadj : H.Adj a b) :
    ∑ v : V, H.dist v (Equiv.swap a b v) = 2 := by
  have hab : a ≠ b := hadj.ne
  have h1 : ∑ v : V, H.dist v (Equiv.swap a b v) =
      H.dist a (Equiv.swap a b a) + ∑ v ∈ Finset.univ.erase a, H.dist v (Equiv.swap a b v) :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ H.dist v (Equiv.swap a b v))
      (Finset.mem_univ a)).symm
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h2 : ∑ v ∈ Finset.univ.erase a, H.dist v (Equiv.swap a b v) =
      H.dist b (Equiv.swap a b b) +
        ∑ v ∈ (Finset.univ.erase a).erase b, H.dist v (Equiv.swap a b v) :=
    (Finset.add_sum_erase (Finset.univ.erase a) (fun v ↦ H.dist v (Equiv.swap a b v)) hb_mem).symm
  have hrest : ∑ v ∈ (Finset.univ.erase a).erase b, H.dist v (Equiv.swap a b v) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    rw [Equiv.swap_apply_of_ne_of_ne hv.2.1 hv.1, dist_self]
  rw [h1, h2, hrest, Equiv.swap_apply_left, Equiv.swap_apply_right,
    dist_eq_one_iff_adj.mpr hadj, dist_eq_one_iff_adj.mpr hadj.symm]

/-- Every valid swap sequence `S` realizing `σ : Equiv.Perm V` on `H` satisfies
`∑ v : V, H.dist v (σ v) ≤ 2 * S.length`. -/
theorem sum_dist_le_two_mul_length {H : SimpleGraph V} {σ : Equiv.Perm V}
    {S : List (Equiv.Perm V)} (hS : IsSwapSeq H σ S) :
    ∑ v : V, H.dist v (σ v) ≤ 2 * S.length := by
  induction S generalizing σ with
  | nil =>
    have h1 : σ = 1 := by simpa using (isSwapSeq_iff.mp hS).2.symm
    simp [h1]
  | cons τ S ih =>
    rw [isSwapSeq_iff] at hS
    have hτ : IsAdjSwap H τ := hS.1 τ (by simp)
    have htail : IsSwapSeq H (applySwapSeq S) S :=
      isSwapSeq_iff.mpr ⟨fun x hx ↦ hS.1 x (by simp [hx]), rfl⟩
    have hσ : σ = applySwapSeq S * τ := by
      simpa using hS.2.symm
    obtain ⟨a, b, hadj, rfl⟩ := isAdjSwap_iff.mp hτ
    have hreach : ∀ v : V, H.Reachable v (Equiv.swap a b v) := fun v ↦ by
      by_cases hva : v = a
      · rw [hva, Equiv.swap_apply_left]
        exact hadj.reachable
      · by_cases hvb : v = b
        · rw [hvb, Equiv.swap_apply_right]
          exact hadj.symm.reachable
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
    have htri : ∀ v : V, H.dist v (σ v) ≤
        H.dist v (Equiv.swap a b v) +
          H.dist (Equiv.swap a b v) (applySwapSeq S (Equiv.swap a b v)) :=
      fun v ↦ by
        rw [hσ, Equiv.Perm.mul_apply]
        exact (hreach v).dist_triangle_left (applySwapSeq S (Equiv.swap a b v))
    have hsum_le : ∑ v : V, H.dist v (σ v) ≤
        ∑ v : V, H.dist v (Equiv.swap a b v) +
          ∑ v : V, H.dist (Equiv.swap a b v) (applySwapSeq S (Equiv.swap a b v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ ↦ htri v
    have hcomp : ∑ v : V, H.dist (Equiv.swap a b v) (applySwapSeq S (Equiv.swap a b v)) =
        ∑ w : V, H.dist w (applySwapSeq S w) :=
      Equiv.sum_comp (Equiv.swap a b) (fun w ↦ H.dist w (applySwapSeq S w))
    have hih := ih htail
    rw [sum_dist_adj_swap hadj, hcomp] at hsum_le
    rw [List.length_cons]
    omega

/-- Basic distance lower bound: on a finite connected graph `H`, the ceiling of half the total
displacement `(∑ v : V, H.dist v (σ v) + 1) / 2` lower-bounds `tokenSwapDist H σ`. -/
theorem Connected.ceil_half_sum_dist_le_tokenSwapDist {H : SimpleGraph V} (hH : H.Connected)
    (σ : Equiv.Perm V) : (∑ v : V, H.dist v (σ v) + 1) / 2 ≤ tokenSwapDist H σ := by
  obtain ⟨S, hS, hlen⟩ := Connected.exists_isSwapSeq_length_eq hH σ
  have hle := sum_dist_le_two_mul_length hS
  omega

end BasicDistanceBound

section WalkAvoidanceBridge

variable {V : Type*}

private lemma walk_induce_ne_length {H : SimpleGraph V} {b u v : V} (p : H.Walk u v)
    (hp : b ∉ p.support) :
    (p.induce {w : V | w ≠ b} (fun _ hw hwb ↦ hp (hwb ▸ hw))).length = p.length := by
  have hmap := congrArg Walk.length
    (@Walk.map_induce V H {w : V | w ≠ b} u v p (fun _ hw hwb ↦ hp (hwb ▸ hw)))
  rw [Walk.length_map] at hmap
  exact hmap

private lemma notMem_support_map_induce_ne {H : SimpleGraph V} {b u v : V}
    {hu : u ≠ b} {hv : v ≠ b} (p : (H.induce {w : V | w ≠ b}).Walk ⟨u, hu⟩ ⟨v, hv⟩) :
    b ∉ (p.map (Embedding.induce {w : V | w ≠ b}).toHom).support := by
  rw [Walk.support_map, List.mem_map]
  rintro ⟨⟨w, hw⟩, _, hwb⟩
  exact hw hwb

/-- Walk-avoidance / vertex-deletion extended-distance bridge: for `b ≠ u` and `b ≠ v`, the
extended distance in `H.induce {w : V | w ≠ b}` between `u` and `v` is at least `k` if and only
if every walk `p : H.Walk u v` avoiding `b` has length at least `k`. -/
theorem le_edist_induce_ne_iff_forall_walk {H : SimpleGraph V} {b u v : V}
    (hu : u ≠ b) (hv : v ≠ b) {k : ℕ} :
    (k : ℕ∞) ≤ (H.induce {w : V | w ≠ b}).edist ⟨u, hu⟩ ⟨v, hv⟩ ↔
      ∀ p : H.Walk u v, b ∉ p.support → k ≤ p.length := by
  refine ⟨fun hk p hp ↦ ?_, fun hk ↦ ?_⟩
  · have hmem : ∀ w ∈ p.support, w ∈ {w : V | w ≠ b} := fun w hw hwb ↦ hp (hwb ▸ hw)
    have hle := (p.induce {w : V | w ≠ b} hmem).edist_le
    have hlen := walk_induce_ne_length p hp
    have hcomb : (k : ℕ∞) ≤ (p.length : ℕ∞) := by
      calc
        (k : ℕ∞) ≤ (H.induce {w : V | w ≠ b}).edist ⟨u, hu⟩ ⟨v, hv⟩ := hk
        _ ≤ ((p.induce {w : V | w ≠ b} hmem).length : ℕ∞) := hle
        _ = (p.length : ℕ∞) := by rw [hlen]
    exact Nat.cast_le.mp hcomb
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    have hlen : k ≤ (p.map (Embedding.induce {w : V | w ≠ b}).toHom).length :=
      hk _ (notMem_support_map_induce_ne p)
    rw [Walk.length_map] at hlen
    exact Nat.cast_le.mpr hlen

/-- Path-avoidance / vertex-deletion extended-distance bridge: for `b ≠ u` and `b ≠ v`, the
extended distance in `H.induce {w : V | w ≠ b}` between `u` and `v` is at least `k` if and only
if every simple path `p : H.Path u v` avoiding `b` has length at least `k`. -/
theorem le_edist_induce_ne_iff_forall_path {H : SimpleGraph V} {b u v : V}
    (hu : u ≠ b) (hv : v ≠ b) {k : ℕ} :
    (k : ℕ∞) ≤ (H.induce {w : V | w ≠ b}).edist ⟨u, hu⟩ ⟨v, hv⟩ ↔
      ∀ p : H.Path u v, b ∉ p.1.support → k ≤ p.1.length := by
  classical
  rw [le_edist_induce_ne_iff_forall_walk hu hv]
  refine ⟨fun h p hp ↦ h p.1 hp, fun h p hp ↦ ?_⟩
  have hsub : b ∉ p.toPath.1.support :=
    fun hmem ↦ hp (Walk.support_toPath_subset_support p hmem)
  exact (h p.toPath hsub).trans (Walk.length_bypass_le_length p)

/-- Walk-avoidance / vertex-deletion distance bridge: when `u` and `v` are reachable in
`H.induce {w : V | w ≠ b}`, `k ≤ (H.induce {w : V | w ≠ b}).dist ⟨u, hu⟩ ⟨v, hv⟩` if and only if
every walk `p : H.Walk u v` avoiding `b` has length at least `k`. -/
theorem Reachable.le_dist_induce_ne_iff_forall_walk {H : SimpleGraph V} {b u v : V}
    {hu : u ≠ b} {hv : v ≠ b}
    (hr : (H.induce {w : V | w ≠ b}).Reachable ⟨u, hu⟩ ⟨v, hv⟩) {k : ℕ} :
    k ≤ (H.induce {w : V | w ≠ b}).dist ⟨u, hu⟩ ⟨v, hv⟩ ↔
      ∀ p : H.Walk u v, b ∉ p.support → k ≤ p.length := by
  rw [← Nat.cast_le (α := ℕ∞), hr.coe_dist_eq_edist, le_edist_induce_ne_iff_forall_walk hu hv]

/-- Path-avoidance / vertex-deletion distance bridge: when `u` and `v` are reachable in
`H.induce {w : V | w ≠ b}`, `k ≤ (H.induce {w : V | w ≠ b}).dist ⟨u, hu⟩ ⟨v, hv⟩` if and only if
every simple path `p : H.Path u v` avoiding `b` has length at least `k`. -/
theorem Reachable.le_dist_induce_ne_iff_forall_path {H : SimpleGraph V} {b u v : V}
    {hu : u ≠ b} {hv : v ≠ b}
    (hr : (H.induce {w : V | w ≠ b}).Reachable ⟨u, hu⟩ ⟨v, hv⟩) {k : ℕ} :
    k ≤ (H.induce {w : V | w ≠ b}).dist ⟨u, hu⟩ ⟨v, hv⟩ ↔
      ∀ p : H.Path u v, b ∉ p.1.support → k ≤ p.1.length := by
  rw [← Nat.cast_le (α := ℕ∞), hr.coe_dist_eq_edist, le_edist_induce_ne_iff_forall_path hu hv]

end WalkAvoidanceBridge

end PaperLib.SimpleGraph
