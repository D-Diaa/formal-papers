module

public import PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star


/-!
# Walecki's Construction and Endpoint-Prescribed Path Decompositions

Walecki's cyclic zigzag sequences on `ZMod (2 * h)`, edge-sum residue classification of the
resulting Hamiltonian path subgraphs, decomposition of even complete graphs $K_{2h}$ into $h$
edge-disjoint Hamiltonian paths, automatic disjointness and realization of arbitrary prescribed
endpoint-pair partitions (Hartsfield--Ringel) with exact enumeration on $K_4$, apex extension to
odd complete graphs $K_{2h+1}$, the parity criterion for Hamilton decomposability of $K_n$, and
the star line-graph isomorphism $L(K_{1, m}) \cong K_m$.

## Main declarations
* `PaperLib.SimpleGraph.waleckiZigzagVert`, `PaperLib.SimpleGraph.bijective_waleckiZigzagVert`,
  `PaperLib.SimpleGraph.waleckiZigzagEquiv`, `PaperLib.SimpleGraph.waleckiZigzagVert_add_succ`,
  `PaperLib.SimpleGraph.waleckiPathSubgraph`,
  `PaperLib.SimpleGraph.waleckiPathSubgraph_adj_iff_add_mem`,
  `PaperLib.SimpleGraph.isHamiltonianPathSubgraph_waleckiPathSubgraph`,
  `PaperLib.SimpleGraph.isHamiltonianPathDecomposition_waleckiPathSubgraph`.
* `PaperLib.SimpleGraph.IsHamiltonianPathSubgraph.ne_of_two_le_natCard`,
  `PaperLib.SimpleGraph.IsHamiltonianPathSubgraph.setOf_encard_neighborSet_eq_one`,
  `PaperLib.SimpleGraph.IsHamiltonianPathDecomposition.endpoints_partition_of_natCard_top`,
  `PaperLib.SimpleGraph.exists_isHamiltonianPathDecomposition_top_of_natCard`,
  `PaperLib.SimpleGraph.exists_isHamiltonianPathDecomposition_top`,
  `PaperLib.SimpleGraph.ncard_isHamiltonianPathDecomposition_top_four`.
* `PaperLib.SimpleGraph.apexCycleSubgraph`,
  `PaperLib.SimpleGraph.IsHamiltonianPathSubgraph.apexCycleSubgraph`,
  `PaperLib.SimpleGraph.IsHamiltonianPathDecomposition.apexCycleSubgraph`,
  `PaperLib.SimpleGraph.waleckiCycleSubgraph`,
  `PaperLib.SimpleGraph.isHamiltonDecomposition_waleckiCycleSubgraph`,
  `PaperLib.SimpleGraph.isHamiltonDecomposableInto_top_odd_of_natCard`,
  `PaperLib.SimpleGraph.isHamiltonDecomposableInto_top_odd`,
  `PaperLib.SimpleGraph.isHamiltonDecomposableInto_top_iff`,
  `PaperLib.SimpleGraph.isHamiltonDecomposable_top_iff`,
  `PaperLib.SimpleGraph.completeBipartiteGraphOneLineGraphIso`,
  `PaperLib.SimpleGraph.starGraphLineGraphIso`,
  `PaperLib.SimpleGraph.isHamiltonDecomposableInto_lineGraph_completeBipartiteGraph_one`,
  `PaperLib.SimpleGraph.isHamiltonDecomposable_lineGraph_completeBipartiteGraph_one_iff`,
  `PaperLib.SimpleGraph.isHamiltonDecomposableInto_two_lineGraph_k15`.
-/

public section

open Set Function
open scoped Sym2

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

section ChainHelpers
private theorem adj_zero_of_adj {V : Type*} {P : SimpleGraph V} {m : ℕ} {w : Fin (m + 2) → V}
    (hadj : ∀ t : Fin (m + 1), P.Adj (w t.castSucc) (w t.succ)) :
    P.Adj (w 0) (w (Fin.succ 0)) := hadj 0

private def chainWalk {V : Type*} {P : SimpleGraph V} :
    ∀ {m : ℕ} (w : Fin (m + 1) → V),
      (∀ t : Fin m, P.Adj (w t.castSucc) (w t.succ)) → P.Walk (w 0) (w (Fin.last m))
  | 0, _, _ => .nil
  | m + 1, w, hadj =>
    .cons (adj_zero_of_adj hadj) (chainWalk (fun k : Fin (m + 1) ↦ w k.succ) fun t ↦ hadj t.succ)

private theorem support_chainWalk {V : Type*} {P : SimpleGraph V} :
    ∀ {m : ℕ} (w : Fin (m + 1) → V) (hadj : ∀ t : Fin m, P.Adj (w t.castSucc) (w t.succ)),
      (chainWalk w hadj).support = List.ofFn w
  | 0, _, _ => by simp [chainWalk]
  | _ + 1, w, hadj => by rw [chainWalk, Walk.support_cons, support_chainWalk, ← List.ofFn_succ]

private theorem edges_chainWalk {V : Type*} {P : SimpleGraph V} :
    ∀ {m : ℕ} (w : Fin (m + 1) → V) (hadj : ∀ t : Fin m, P.Adj (w t.castSucc) (w t.succ)),
      (chainWalk w hadj).edges = List.ofFn fun t : Fin m ↦ s(w t.castSucc, w t.succ)
  | 0, _, _ => by simp [chainWalk]
  | _ + 1, w, hadj => by rw [chainWalk, Walk.edges_cons, edges_chainWalk, List.ofFn_succ]; simp

private theorem isHamiltonianPathSubgraph_of_bijective {V : Type*} {G P : SimpleGraph V}
    {m : ℕ} (w : Fin (m + 1) → V) (hw : Bijective w) (hPG : P ≤ G)
    (hPadj : ∀ x y : V, P.Adj x y ↔ ∃ t : Fin m, s(x, y) = s(w t.castSucc, w t.succ)) :
    IsHamiltonianPathSubgraph G P (w 0) (w (Fin.last m)) := by
  classical
  have hadj : ∀ t : Fin m, P.Adj (w t.castSucc) (w t.succ) := fun t ↦ (hPadj _ _).mpr ⟨t, rfl⟩
  let p : P.Walk (w 0) (w (Fin.last m)) := chainWalk w hadj
  have hp_path : p.IsPath :=
    Walk.IsPath.mk' ((support_chainWalk w hadj).symm ▸ List.nodup_ofFn.mpr hw.injective)
  have hp_ham : p.IsHamiltonian := Walk.isHamiltonian_iff_isPath_and_forall_mem_support.mpr
    ⟨hp_path, fun v ↦ (support_chainWalk w hadj).symm ▸ List.mem_ofFn.mpr (hw.surjective v)⟩
  refine isHamiltonianPathSubgraph_iff.mpr ⟨hPG, p, hp_ham, fun x y ↦ ?_⟩
  rw [hPadj x y, edges_chainWalk, List.mem_ofFn]; exact exists_congr fun _ ↦ eq_comm
end ChainHelpers

/-! ### Part 1: Walecki's Cyclic Zigzag Paths on `ZMod (2 * h)` -/

section WaleckiZigzag
/-- Walecki's cyclic zigzag vertex sequence on `ZMod (2 * h)` for shift `i : Fin h` and step
`t : Fin (2 * h)`: maps even steps `2 * m` to `i - m` and odd steps `2 * m + 1` to `i + (m + 1)`. -/
def waleckiZigzagVert (h : ℕ) (i : Fin h) (t : Fin (2 * h)) : ZMod (2 * h) :=
  if t.1 % 2 = 0 then (i.1 : ZMod (2 * h)) - ((t.1 / 2 : ℕ) : ZMod (2 * h))
  else (i.1 : ZMod (2 * h)) + ((t.1 / 2 + 1 : ℕ) : ZMod (2 * h))

theorem waleckiZigzagVert_def (h : ℕ) (i : Fin h) (t : Fin (2 * h)) :
    waleckiZigzagVert h i t =
      if t.1 % 2 = 0 then (i.1 : ZMod (2 * h)) - ((t.1 / 2 : ℕ) : ZMod (2 * h))
      else (i.1 : ZMod (2 * h)) + ((t.1 / 2 + 1 : ℕ) : ZMod (2 * h)) := by rfl

/-- Evaluation of `waleckiZigzagVert` at an even step index `t.1 % 2 = 0`. -/
theorem waleckiZigzagVert_of_mod_two_eq_zero {h : ℕ} (i : Fin h) {t : Fin (2 * h)}
    (ht : t.1 % 2 = 0) :
    waleckiZigzagVert h i t = (i.1 : ZMod (2 * h)) - ((t.1 / 2 : ℕ) : ZMod (2 * h)) := by
  simp [waleckiZigzagVert_def, ht]

/-- Evaluation of `waleckiZigzagVert` at an odd step index `t.1 % 2 = 1`. -/
theorem waleckiZigzagVert_of_mod_two_eq_one {h : ℕ} (i : Fin h) {t : Fin (2 * h)}
    (ht : t.1 % 2 = 1) :
    waleckiZigzagVert h i t = (i.1 : ZMod (2 * h)) + ((t.1 / 2 + 1 : ℕ) : ZMod (2 * h)) := by
  have hne : t.1 % 2 ≠ 0 := by omega
  simp [waleckiZigzagVert_def, hne]

private theorem waleckiZigzagVert_two_mul {h : ℕ} (i : Fin h) {m : ℕ} (hm : 2 * m < 2 * h) :
    waleckiZigzagVert h i ⟨2 * m, hm⟩ = (i.1 : ZMod (2 * h)) - (m : ZMod (2 * h)) := by
  rw [waleckiZigzagVert_of_mod_two_eq_zero i (by simp)]; simp

private theorem waleckiZigzagVert_two_mul_add_one {h : ℕ} (i : Fin h) {m : ℕ}
    (hm : 2 * m + 1 < 2 * h) :
    waleckiZigzagVert h i ⟨2 * m + 1, hm⟩ =
      (i.1 : ZMod (2 * h)) + ((m + 1 : ℕ) : ZMod (2 * h)) := by
  rw [waleckiZigzagVert_of_mod_two_eq_one i (by dsimp; omega)]
  congr 2; exact Nat.succ_inj.mpr (by dsimp; omega)

/-- At step `0`, `waleckiZigzagVert h i` starts at `(i.1 : ZMod (2 * h))`. -/
theorem waleckiZigzagVert_zero {h : ℕ} (hh : 1 ≤ h) (i : Fin h) :
    waleckiZigzagVert h i ⟨0, by omega⟩ = (i.1 : ZMod (2 * h)) := by simp [waleckiZigzagVert_def]

/-- At step `2 * h - 1` (`1 ≤ h`), `waleckiZigzagVert h i` ends at `i + h`. -/
theorem waleckiZigzagVert_last {h : ℕ} (hh : 1 ≤ h) (i : Fin h) :
    waleckiZigzagVert h i ⟨2 * h - 1, by omega⟩ = (i.1 : ZMod (2 * h)) + (h : ZMod (2 * h)) := by
  rw [waleckiZigzagVert_of_mod_two_eq_one i (by omega : (2 * h - 1) % 2 = 1)]
  simp [show (2 * h - 1) / 2 + 1 = h by omega]

/-- Shifting `waleckiZigzagVert` by `i : Fin h` translates the base sequence at `0`. -/
theorem waleckiZigzagVert_eq_add_zero {h : ℕ} (hh : 1 ≤ h) (i : Fin h) (t : Fin (2 * h)) :
    waleckiZigzagVert h i t = (i.1 : ZMod (2 * h)) + waleckiZigzagVert h ⟨0, hh⟩ t := by
  by_cases ht : t.1 % 2 = 0 <;> simp [waleckiZigzagVert_def, ht, sub_eq_add_neg]

private theorem zmod_sub_natCast_of_val_eq {h : ℕ} [NeZero (2 * h)] {u : ZMod (2 * h)} {m : ℕ}
    (hm : m ≤ 2 * h) (hval : u.val = 2 * h - m) : u = -((m : ℕ) : ZMod (2 * h)) := by
  have hsum : u.val + m = 2 * h := by omega
  calc u = ((u.val + m : ℕ) : ZMod (2 * h)) - ((m : ℕ) : ZMod (2 * h)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
    _ = -((m : ℕ) : ZMod (2 * h)) := by rw [hsum]; simp

/-- For `1 ≤ h` and `i : Fin h`, `waleckiZigzagVert h i : Fin (2 * h) → ZMod (2 * h)` is bijective.
-/
theorem bijective_waleckiZigzagVert {h : ℕ} (hh : 1 ≤ h) (i : Fin h) :
    Bijective (waleckiZigzagVert h i) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  refine (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨fun z ↦ ?_, by rw [Fintype.card_fin, ZMod.card]⟩
  let u : ZMod (2 * h) := z - (i.1 : ZMod (2 * h))
  have hz_eq : (i.1 : ZMod (2 * h)) + u = z := by dsimp [u]; ring
  have hu_lt : u.val < 2 * h := u.val_lt
  by_cases hu0 : u.val = 0
  · have hu' : u = 0 := by rw [← ZMod.natCast_zmod_val u, hu0, Nat.cast_zero]
    exact ⟨⟨0, by omega⟩, by rw [waleckiZigzagVert_zero hh i, ← hz_eq, hu', add_zero]⟩
  · by_cases hle : u.val ≤ h
    · refine ⟨⟨2 * (u.val - 1) + 1, by omega⟩, ?_⟩
      rw [waleckiZigzagVert_two_mul_add_one, show u.val - 1 + 1 = u.val by omega,
        ZMod.natCast_zmod_val, hz_eq]
    · let m : ℕ := 2 * h - u.val
      refine ⟨⟨2 * m, by omega⟩, ?_⟩
      rw [waleckiZigzagVert_two_mul, sub_eq_add_neg,
        ← zmod_sub_natCast_of_val_eq (u := u) (m := m) (by omega) (by omega), hz_eq]

/-- Bundled equivalence `Fin (2 * h) ≃ ZMod (2 * h)` given by `waleckiZigzagVert h i`. -/
noncomputable def waleckiZigzagEquiv {h : ℕ} (hh : 1 ≤ h) (i : Fin h) :
    Fin (2 * h) ≃ ZMod (2 * h) :=
  Equiv.ofBijective (waleckiZigzagVert h i) (bijective_waleckiZigzagVert hh i)

@[simp, grind =]
theorem waleckiZigzagEquiv_apply {h : ℕ} (hh : 1 ≤ h) (i : Fin h) (t : Fin (2 * h)) :
    waleckiZigzagEquiv hh i t = waleckiZigzagVert h i t := by rfl

/-- At an even step `t.1 % 2 = 0` (`t : Fin (2 * h - 1)`, `1 ≤ h`), consecutive vertices of
`waleckiZigzagVert h i` sum to `(2 * i.1 : ZMod (2 * h)) + 1`. -/
theorem waleckiZigzagVert_add_succ_of_even {h : ℕ} (hh : 1 ≤ h) (i : Fin h)
    {t : Fin (2 * h - 1)} (ht : t.1 % 2 = 0) :
    waleckiZigzagVert h i ⟨t.1, by omega⟩ + waleckiZigzagVert h i ⟨t.1 + 1, by omega⟩ =
      (2 * i.1 : ZMod (2 * h)) + 1 := by
  rw [waleckiZigzagVert_of_mod_two_eq_zero i ht,
    waleckiZigzagVert_of_mod_two_eq_one i (by omega : (t.1 + 1) % 2 = 1)]
  simp only [show (t.1 + 1) / 2 = t.1 / 2 by omega, Nat.cast_add, Nat.cast_one]; ring

/-- At an odd step `t.1 % 2 = 1` (`t : Fin (2 * h - 1)`, `1 ≤ h`), consecutive vertices of
`waleckiZigzagVert h i` sum to `(2 * i.1 : ZMod (2 * h))`. -/
theorem waleckiZigzagVert_add_succ_of_odd {h : ℕ} (hh : 1 ≤ h) (i : Fin h)
    {t : Fin (2 * h - 1)} (ht : t.1 % 2 = 1) :
    waleckiZigzagVert h i ⟨t.1, by omega⟩ + waleckiZigzagVert h i ⟨t.1 + 1, by omega⟩ =
      (2 * i.1 : ZMod (2 * h)) := by
  rw [waleckiZigzagVert_of_mod_two_eq_one i ht,
    waleckiZigzagVert_of_mod_two_eq_zero i (by omega : (t.1 + 1) % 2 = 0)]
  simp only [show (t.1 + 1) / 2 = t.1 / 2 + 1 by omega]; ring

/-- **Sum-Residue Invariant**: for `t : Fin (2 * h - 1)` (`1 ≤ h`), consecutive vertices sum to
`(2 * i.1 : ZMod (2 * h)) + 1` for even `t.1` and `(2 * i.1 : ZMod (2 * h))` for odd `t.1`. -/
theorem waleckiZigzagVert_add_succ {h : ℕ} (hh : 1 ≤ h) (i : Fin h) (t : Fin (2 * h - 1)) :
    waleckiZigzagVert h i ⟨t.1, by omega⟩ + waleckiZigzagVert h i ⟨t.1 + 1, by omega⟩ =
      if t.1 % 2 = 0 then (2 * i.1 : ZMod (2 * h)) + 1 else (2 * i.1 : ZMod (2 * h)) := by
  split_ifs with ht
  exacts [waleckiZigzagVert_add_succ_of_even hh i ht,
    waleckiZigzagVert_add_succ_of_odd hh i (by omega)]

/-- The `i`-th Walecki Hamiltonian path subgraph on `ZMod (2 * h)`, generated by the `2 * h - 1`
consecutive edges of `waleckiZigzagVert h i`. -/
def waleckiPathSubgraph (h : ℕ) (i : Fin h) : SimpleGraph (ZMod (2 * h)) :=
  fromEdgeSet {e : Sym2 (ZMod (2 * h)) | ∃ t : Fin (2 * h - 1),
    e = s(waleckiZigzagVert h i ⟨t.1, by have := i.2; omega⟩,
      waleckiZigzagVert h i ⟨t.1 + 1, by have := i.2; omega⟩)}

theorem waleckiPathSubgraph_def (h : ℕ) (i : Fin h) :
    waleckiPathSubgraph h i = fromEdgeSet {e : Sym2 (ZMod (2 * h)) | ∃ t : Fin (2 * h - 1),
      e = s(waleckiZigzagVert h i ⟨t.1, by have := i.2; omega⟩,
        waleckiZigzagVert h i ⟨t.1 + 1, by have := i.2; omega⟩)} := by rfl

@[simp, grind =]
theorem waleckiPathSubgraph_adj {h : ℕ} (i : Fin h) (x y : ZMod (2 * h)) :
    (waleckiPathSubgraph h i).Adj x y ↔ ∃ t : Fin (2 * h - 1),
      s(x, y) = s(waleckiZigzagVert h i ⟨t.1, by have := i.2; omega⟩,
        waleckiZigzagVert h i ⟨t.1 + 1, by have := i.2; omega⟩) := by
  have hh : 1 ≤ h := by have := i.2; omega
  rw [waleckiPathSubgraph_def, fromEdgeSet_adj, mem_ofPred_eq]
  refine ⟨fun hxy ↦ hxy.1, fun ⟨t, ht⟩ ↦ ⟨⟨t, ht⟩, fun hxy ↦ ?_⟩⟩
  subst hxy
  have hne := (bijective_waleckiZigzagVert hh i).injective.ne
    (show (⟨t.1, by omega⟩ : Fin (2 * h)) ≠ ⟨t.1 + 1, by omega⟩ by simp [Fin.ext_iff])
  rcases Sym2.eq_iff.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [hne (h1.symm.trans h2), hne (h2.symm.trans h1)]

private theorem nat_add_eq_of_mod_eq {a b N r : ℕ} (ha : a < N) (hb : b < N)
    (hmod : (a + b) % N = r) : a + b = r ∨ a + b = N + r := by
  have hdiv := Nat.div_add_mod (a + b) N; rw [hmod] at hdiv
  match hq : (a + b) / N with
  | 0 => rw [hq, mul_zero, zero_add] at hdiv; exact .inl hdiv.symm
  | 1 => rw [hq, mul_one] at hdiv; exact .inr hdiv.symm
  | k + 2 =>
    rw [hq] at hdiv
    have hle : N + N ≤ a + b := calc
      N + N = N * 2 := (Nat.mul_two N).symm
      _ ≤ N * (k + 2) := Nat.mul_le_mul_left N (Nat.le_add_left 2 k)
      _ ≤ N * (k + 2) + r := Nat.le_add_right _ _
      _ = a + b := hdiv
    omega

private theorem waleckiPathSubgraph_adj_of_val_lt {h : ℕ} [NeZero (2 * h)] (hh : 1 ≤ h)
    (i : Fin h) {x y : ZMod (2 * h)}
    (hlt : (x - (i.1 : ZMod (2 * h))).val < (y - (i.1 : ZMod (2 * h))).val)
    (hsum : x + y = (2 * i.1 : ZMod (2 * h)) ∨ x + y = (2 * i.1 : ZMod (2 * h)) + 1) :
    (waleckiPathSubgraph h i).Adj x y := by
  rw [waleckiPathSubgraph_adj]
  let u : ZMod (2 * h) := x - (i.1 : ZMod (2 * h)); let v : ZMod (2 * h) := y - (i.1 : ZMod (2 * h))
  have hu_lt_v : u.val < v.val := hlt
  have hu_lt : u.val < 2 * h := u.val_lt; have hv_lt : v.val < 2 * h := v.val_lt
  have hx_eq : x = (i.1 : ZMod (2 * h)) + u := by dsimp [u]; ring
  have hy_eq : y = (i.1 : ZMod (2 * h)) + v := by dsimp [v]; ring
  rcases hsum with h0 | h1
  · have huv0 : u + v = 0 := by
      dsimp [u, v]; rw [sub_add_sub_comm, h0, ← two_mul, sub_self]
    have hmod0 : (u.val + v.val) % (2 * h) = 0 := by
      have hv0 : (u + v).val = 0 := by rw [huv0, ZMod.val_zero]
      rwa [ZMod.val_add] at hv0
    have hval_sum : u.val + v.val = 2 * h := by
      rcases nat_add_eq_of_mod_eq hu_lt hv_lt hmod0 with _ | _ <;> omega
    let m : ℕ := u.val - 1
    refine ⟨⟨2 * m + 1, by omega⟩, Sym2.eq_iff.mpr (.inl ⟨?_, ?_⟩)⟩
    · rw [waleckiZigzagVert_two_mul_add_one, show m + 1 = u.val by omega,
        ZMod.natCast_zmod_val, hx_eq]
    · change y = waleckiZigzagVert h i ⟨2 * (m + 1), by omega⟩
      rw [waleckiZigzagVert_two_mul, hy_eq, sub_eq_add_neg,
        zmod_sub_natCast_of_val_eq (u := v) (m := m + 1) (by omega) (by omega)]
  · have huv1 : u + v = 1 := by
      dsimp [u, v]; rw [sub_add_sub_comm, h1, ← two_mul, add_sub_cancel_left]
    have hmod1 : (u.val + v.val) % (2 * h) = 1 := by
      have hv1 : (u + v).val = 1 := by
        rw [huv1]; exact ZMod.val_one_eq_one_mod (2 * h) ▸ Nat.mod_eq_of_lt (by omega)
      rwa [ZMod.val_add] at hv1
    rcases nat_add_eq_of_mod_eq hu_lt hv_lt hmod1 with hs1 | hs2
    · refine ⟨⟨0, by omega⟩, Sym2.eq_iff.mpr (.inl ⟨?_, ?_⟩)⟩
      · have hu' : u = 0 := by rw [← ZMod.natCast_zmod_val u, show u.val = 0 by omega]; simp
        rw [waleckiZigzagVert_zero hh i, hx_eq, hu', add_zero]
      · have hv' : v = 1 := by rw [← ZMod.natCast_zmod_val v, show v.val = 1 by omega]; simp
        change y = waleckiZigzagVert h i ⟨2 * 0 + 1, by omega⟩
        rw [waleckiZigzagVert_two_mul_add_one, hy_eq, hv']; simp
    · let m : ℕ := u.val - 1
      refine ⟨⟨2 * m, by omega⟩, Sym2.eq_iff.mpr (.inr ⟨?_, ?_⟩)⟩
      · rw [waleckiZigzagVert_two_mul_add_one, show m + 1 = u.val by omega,
          ZMod.natCast_zmod_val, hx_eq]
      · rw [waleckiZigzagVert_two_mul, hy_eq, sub_eq_add_neg,
          zmod_sub_natCast_of_val_eq (u := v) (m := m) (by omega) (by omega)]

/-- **Edge-Sum Classification**: `x` and `y` are adjacent in `waleckiPathSubgraph h i` if and only
if `x ≠ y` and `x + y ∈ {2 * i.1, 2 * i.1 + 1}` in `ZMod (2 * h)`. -/
theorem waleckiPathSubgraph_adj_iff_add_mem {h : ℕ} (i : Fin h) {x y : ZMod (2 * h)} :
    (waleckiPathSubgraph h i).Adj x y ↔
      x ≠ y ∧ (x + y = (2 * i.1 : ZMod (2 * h)) ∨ x + y = (2 * i.1 : ZMod (2 * h)) + 1) := by
  have hh : 1 ≤ h := by have := i.2; omega
  have : NeZero (2 * h) := ⟨by omega⟩
  refine ⟨fun hadj ↦ ⟨(waleckiPathSubgraph h i).ne_of_adj hadj, ?_⟩, fun ⟨hne, hsum⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (waleckiPathSubgraph_adj i x y).mp hadj
    have hxy : x + y = waleckiZigzagVert h i ⟨t.1, by omega⟩ +
        waleckiZigzagVert h i ⟨t.1 + 1, by omega⟩ := by
      rcases Sym2.eq_iff.mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, add_comm _ _]
    rw [hxy, waleckiZigzagVert_add_succ hh i t]
    split_ifs <;> [exact .inr rfl; exact .inl rfl]
  · have hvne : (x - (i.1 : ZMod (2 * h))).val ≠ (y - (i.1 : ZMod (2 * h))).val := fun hv ↦
      hne (sub_left_inj.mp (ZMod.val_injective _ hv))
    rcases Nat.lt_or_gt_of_ne hvne with hlt | hgt
    exacts [waleckiPathSubgraph_adj_of_val_lt hh i hlt hsum,
      (waleckiPathSubgraph_adj_of_val_lt hh i hgt (add_comm x y ▸ hsum)).symm]

/-- For `1 ≤ h` and `i : Fin h`, `waleckiPathSubgraph h i` is a Hamiltonian path subgraph of `⊤`
from `(i.1 : ZMod (2 * h))` to `(i.1 : ZMod (2 * h)) + (h : ZMod (2 * h))`. -/
theorem isHamiltonianPathSubgraph_waleckiPathSubgraph {h : ℕ} (hh : 1 ≤ h) (i : Fin h) :
    IsHamiltonianPathSubgraph (⊤ : SimpleGraph (ZMod (2 * h))) (waleckiPathSubgraph h i)
      (i.1 : ZMod (2 * h)) ((i.1 : ZMod (2 * h)) + (h : ZMod (2 * h))) := by
  let eFin : Fin ((2 * h - 1) + 1) ≃ Fin (2 * h) := finCongr (by omega)
  let w : Fin ((2 * h - 1) + 1) → ZMod (2 * h) := fun t ↦ waleckiZigzagVert h i (eFin t)
  have hw0 : w 0 = (i.1 : ZMod (2 * h)) := waleckiZigzagVert_zero hh i
  have hwl : w (Fin.last (2 * h - 1)) = (i.1 : ZMod (2 * h)) + (h : ZMod (2 * h)) :=
    waleckiZigzagVert_last hh i
  rw [← hwl, ← hw0]
  exact isHamiltonianPathSubgraph_of_bijective w
    ((bijective_waleckiZigzagVert hh i).comp eFin.bijective) le_top
    fun x y ↦ by rw [waleckiPathSubgraph_adj]; rfl

private theorem zmod_add_mem_iff_val_div_two {h : ℕ} [NeZero (2 * h)] (i : Fin h)
    (z : ZMod (2 * h)) :
    (z = (2 * i.1 : ZMod (2 * h)) ∨ z = (2 * i.1 : ZMod (2 * h)) + 1) ↔ z.val / 2 = i.1 := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · rintro (rfl | rfl)
    · rw [show (2 * i.1 : ZMod (2 * h)) = ((2 * i.1 : ℕ) : ZMod (2 * h)) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega)]; omega
    · rw [show (2 * i.1 : ZMod (2 * h)) + 1 = ((2 * i.1 + 1 : ℕ) : ZMod (2 * h)) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega)]; omega
  · rcases (show z.val = 2 * i.1 ∨ z.val = 2 * i.1 + 1 by omega) with hz0 | hz1
    exacts [.inl (by rw [← ZMod.natCast_zmod_val z, hz0]; push_cast; rfl),
      .inr (by rw [← ZMod.natCast_zmod_val z, hz1]; push_cast; rfl)]

/-- **Walecki's Even-Clique Path Decomposition**: for `1 ≤ h`, the `h` subgraphs
`waleckiPathSubgraph h` form a Hamiltonian path decomposition of
`(⊤ : SimpleGraph (ZMod (2 * h)))` with endpoints `i` and `i + h` (`i : Fin h`). -/
theorem isHamiltonianPathDecomposition_waleckiPathSubgraph {h : ℕ} (hh : 1 ≤ h) :
    IsHamiltonianPathDecomposition (⊤ : SimpleGraph (ZMod (2 * h))) (waleckiPathSubgraph h)
      (fun i ↦ (i.1 : ZMod (2 * h))) (fun i ↦ (i.1 : ZMod (2 * h)) + (h : ZMod (2 * h))) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  refine isHamiltonianPathDecomposition_iff.mpr
    ⟨fun i ↦ isHamiltonianPathSubgraph_waleckiPathSubgraph hh i, fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [_root_.SimpleGraph.disjoint_left]; intro x y hi hj
    rw [waleckiPathSubgraph_adj_iff_add_mem, zmod_add_mem_iff_val_div_two] at hi hj
    exact hij (Fin.ext (hi.2.symm.trans hj.2))
  · refine le_antisymm (iSup_le fun _ ↦ le_top) fun x y hxy ↦ iSup_adj.mpr ?_
    let i₀ : Fin h := ⟨(x + y).val / 2, by have := (x + y).val_lt; omega⟩
    exact ⟨i₀, (waleckiPathSubgraph_adj_iff_add_mem i₀).mpr
      ⟨hxy, (zmod_add_mem_iff_val_div_two i₀ (x + y)).mpr rfl⟩⟩
end WaleckiZigzag

/-! ### Part 2: Endpoint-Prescribed Hamiltonian Path Decompositions of $K_{2h}$ and $K_4$ Count -/

section EvenCliqueEndpoints
/-- On a vertex type with `2 ≤ Nat.card V`, the endpoints of any Hamiltonian path subgraph are
distinct. -/
theorem IsHamiltonianPathSubgraph.ne_of_two_le_natCard {V : Type*} {G P : SimpleGraph V}
    {u v : V} (h : IsHamiltonianPathSubgraph G P u v) (hcard : 2 ≤ Nat.card V) : u ≠ v := by
  classical
  rintro rfl; obtain ⟨_, p, hp, _⟩ := isHamiltonianPathSubgraph_iff.mp h
  have hlen := (Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq.mp hp).2.2
  rw [(Walk.isPath_iff_nil.mp hp.isPath).eq_nil, Walk.length_nil] at hlen; omega

/-- On a vertex type with `2 ≤ Nat.card V`, the unordered endpoint pair `{u, v}` of a Hamiltonian
path subgraph `P` is uniquely recovered as the set of degree-`1` vertices of `P`. -/
theorem IsHamiltonianPathSubgraph.setOf_encard_neighborSet_eq_one {V : Type*}
    {G P : SimpleGraph V} {u v : V} (h : IsHamiltonianPathSubgraph G P u v)
    (hcard : 2 ≤ Nat.card V) : {w : V | (P.neighborSet w).encard = 1} = {u, v} := by
  have huv : u ≠ v := h.ne_of_two_le_natCard hcard
  ext w; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    rw [h.encard_neighborSet_of_ne hnot.1 hnot.2] at hw; exact absurd hw (by decide)
  · rcases hw with rfl | rfl
    exacts [h.encard_neighborSet_left huv, h.encard_neighborSet_right huv]

private theorem degree_eq_ite_of_isHamiltonianPathSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    {G P : SimpleGraph V} {u v : V} [DecidableRel P.Adj]
    (h : IsHamiltonianPathSubgraph G P u v) (huv : u ≠ v) (x : V) :
    P.degree x = if x = u ∨ x = v then 1 else 2 := by
  split_ifs with hx
  · have henc : (P.neighborSet x).encard = 1 := by
      rcases hx with rfl | rfl
      exacts [h.encard_neighborSet_left huv, h.encard_neighborSet_right huv]
    rw [P.encard_neighborSet x] at henc; exact Nat.cast_injective henc
  · push Not at hx; have henc := h.encard_neighborSet_of_ne hx.1 hx.2
    rw [P.encard_neighborSet x] at henc; exact Nat.cast_injective henc

private theorem card_filter_mem_endpoints_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {h : ℕ} (hh : 1 ≤ h) (hcard : Fintype.card V = 2 * h)
    {P : Fin h → SimpleGraph V} {u v : Fin h → V}
    (hP : IsHamiltonianPathDecomposition (⊤ : SimpleGraph V) P u v) (x : V) :
    (Finset.univ.filter fun i : Fin h ↦ x = u i ∨ x = v i).card = 1 := by
  classical
  obtain ⟨hsub, hdisj, hsup⟩ := isHamiltonianPathDecomposition_iff.mp hP
  have h2 : 2 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card, hcard]; omega
  have hne : ∀ i, u i ≠ v i := fun i ↦ (hsub i).ne_of_two_le_natCard h2
  have hdisj_nb : ((Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
      (fun i ↦ (P i).neighborFinset x) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun y hyi hyj ↦
      _root_.SimpleGraph.disjoint_left.mp (hdisj hij) x y ((mem_neighborFinset _ _ _).mp hyi)
        ((mem_neighborFinset _ _ _).mp hyj)
  have hcov : (⊤ : SimpleGraph V).neighborFinset x =
      Finset.univ.biUnion (fun i ↦ (P i).neighborFinset x) := by
    ext y; simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [← hsup, iSup_adj]
  have hdeg_top : ∑ i : Fin h, (P i).degree x = 2 * h - 1 := by
    have hd := congrArg Finset.card hcov
    rw [card_neighborFinset_eq_degree, complete_graph_degree, hcard,
      Finset.card_biUnion hdisj_nb] at hd
    simpa only [card_neighborFinset_eq_degree] using hd.symm
  have hdeg_i : ∀ i : Fin h,
      (P i).degree x + (if x = u i ∨ x = v i then 1 else 0) = 2 := fun i ↦ by
    rw [degree_eq_ite_of_isHamiltonianPathSubgraph (hsub i) (hne i) x]; split_ifs <;> rfl
  have hsum2 : (∑ i : Fin h, (P i).degree x) +
      (∑ i : Fin h, if x = u i ∨ x = v i then 1 else 0) = 2 * h := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hdeg_i i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [Finset.card_filter]; omega

/-- **Automatic Endpoint Partition**: for `[Finite V]` with `Nat.card V = 2 * h` (`1 ≤ h`), the
`2 * h` endpoints of any `Fin h`-indexed Hamiltonian path decomposition of `⊤` are pairwise
distinct and partition `V` into `h` disjoint `2`-element sets. -/
theorem IsHamiltonianPathDecomposition.endpoints_partition_of_natCard_top
    {V : Type*} [Finite V] {h : ℕ} (hh : 1 ≤ h) (hcard : Nat.card V = 2 * h)
    {P : Fin h → SimpleGraph V} {u v : Fin h → V}
    (hP : IsHamiltonianPathDecomposition (⊤ : SimpleGraph V) P u v) :
    (∀ i, u i ≠ v i) ∧ Pairwise (fun i j ↦ Disjoint ({u i, v i} : Set V) {u j, v j}) ∧
      (⋃ i, ({u i, v i} : Set V)) = Set.univ := by
  classical
  cases nonempty_fintype V
  have hcard' : Fintype.card V = 2 * h := Nat.card_eq_fintype_card.symm.trans hcard
  refine ⟨fun i ↦ ((isHamiltonianPathDecomposition_iff.mp hP).1 i).ne_of_two_le_natCard (by omega),
    fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · have h1 := card_filter_mem_endpoints_eq_one hh hcard' hP x
    have hi : i ∈ Finset.univ.filter (fun k : Fin h ↦ x = u k ∨ x = v k) := by simpa using hxi
    have hj : j ∈ Finset.univ.filter (fun k : Fin h ↦ x = u k ∨ x = v k) := by simpa using hxj
    have h2 := Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩; omega
  · have hpos : 0 < (Finset.univ.filter fun k : Fin h ↦ x = u k ∨ x = v k).card := by
      rw [card_filter_mem_endpoints_eq_one hh hcard' hP x]; decide
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact mem_iUnion.mpr ⟨i, by simpa using hi⟩

/-- `Fintype` version of `IsHamiltonianPathDecomposition.endpoints_partition_of_natCard_top`. -/
theorem IsHamiltonianPathDecomposition.endpoints_partition_top
    {V : Type*} [Fintype V] {h : ℕ} (hh : 1 ≤ h) (hcard : Fintype.card V = 2 * h)
    {P : Fin h → SimpleGraph V} {u v : Fin h → V}
    (hP : IsHamiltonianPathDecomposition (⊤ : SimpleGraph V) P u v) :
    (∀ i, u i ≠ v i) ∧ Pairwise (fun i j ↦ Disjoint ({u i, v i} : Set V) {u j, v j}) ∧
      (⋃ i, ({u i, v i} : Set V)) = Set.univ :=
  hP.endpoints_partition_of_natCard_top hh (Nat.card_eq_fintype_card.trans hcard)

/-- **Hartsfield--Ringel Endpoint-Prescribed Path Decomposition** (`Nat.card` form): for any finite
vertex type `V` with `Nat.card V = 2 * h` (`1 ≤ h`) and any `h` pairwise disjoint pairs
`{u i, v i}` with `u i ≠ v i`, `(⊤ : SimpleGraph V)` admits a Hamiltonian path decomposition with
prescribed endpoints `(u i, v i)`. -/
theorem exists_isHamiltonianPathDecomposition_top_of_natCard {V : Type*} [Finite V] {h : ℕ}
    (hh : 1 ≤ h) (hcard : Nat.card V = 2 * h) {u v : Fin h → V} (hne : ∀ i, u i ≠ v i)
    (hdisj : Pairwise fun i j ↦ Disjoint ({u i, v i} : Set V) {u j, v j}) :
    ∃ P : Fin h → SimpleGraph V,
      IsHamiltonianPathDecomposition (⊤ : SimpleGraph V) P u v := by
  cases nonempty_fintype V
  have : NeZero (2 * h) := ⟨by omega⟩
  have hcard' : Fintype.card V = 2 * h := Nat.card_eq_fintype_card.symm.trans hcard
  have heq_idx : ∀ {i₁ i₂ : Fin h} {x : V},
      x ∈ ({u i₁, v i₁} : Set V) → x ∈ ({u i₂, v i₂} : Set V) → i₁ = i₂ := fun {i₁ i₂ _} h₁ h₂ ↦ by
    by_contra hij; exact Set.disjoint_left.mp (hdisj hij) h₁ h₂
  let f : ZMod (2 * h) → V := fun z ↦
    if hz : z.val < h then u ⟨z.val, hz⟩ else v ⟨z.val - h, by have := z.val_lt; omega⟩
  have hfinj : Injective f := fun z₁ z₂ heq ↦ by
    dsimp only [f] at heq; split_ifs at heq with hz₁ hz₂ hz₂
    · exact ZMod.val_injective _ (congrArg Fin.val (heq_idx (Or.inl rfl) (Or.inl heq)))
    · have hij := heq_idx (i₁ := ⟨z₁.val, hz₁⟩)
        (i₂ := ⟨z₂.val - h, by have := z₂.val_lt; omega⟩) (Or.inl rfl) (Or.inr heq)
      exact False.elim (hne _ (congrArg v hij.symm ▸ heq))
    · have hij := heq_idx (i₁ := ⟨z₁.val - h, by have := z₁.val_lt; omega⟩)
        (i₂ := ⟨z₂.val, hz₂⟩) (Or.inr rfl) (Or.inl heq)
      exact False.elim (hne _ (congrArg v hij ▸ heq.symm))
    · have hsub := congrArg Fin.val (heq_idx (i₁ := ⟨z₁.val - h, by have := z₁.val_lt; omega⟩)
        (i₂ := ⟨z₂.val - h, by have := z₂.val_lt; omega⟩) (Or.inr rfl) (Or.inr heq))
      dsimp only at hsub; exact ZMod.val_injective _ (by omega)
  let e := Iso.completeGraph (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [ZMod.card, hcard']⟩))
  have hdecomp := (isHamiltonianPathDecomposition_waleckiPathSubgraph hh).congr e
  have hu_eq : (e ∘ fun i : Fin h ↦ (i.1 : ZMod (2 * h))) = u := by
    ext i; change f (i.1 : ZMod (2 * h)) = u i
    have hval : ((i.1 : ZMod (2 * h))).val = i.1 := ZMod.val_natCast_of_lt (by omega)
    dsimp only [f]; split_ifs with hlt <;> [exact congrArg u (Fin.ext hval); omega]
  have hv_eq : (e ∘ fun i : Fin h ↦ (i.1 : ZMod (2 * h)) + (h : ZMod (2 * h))) = v := by
    ext i; change f ((i.1 : ZMod (2 * h)) + (h : ZMod (2 * h))) = v i
    have hval : ((i.1 : ZMod (2 * h)) + (h : ZMod (2 * h))).val = i.1 + h := by
      rw [← Nat.cast_add]; exact ZMod.val_natCast_of_lt (by omega)
    dsimp only [f]; split_ifs with hlt <;>
      [omega; exact congrArg v (Fin.ext (by dsimp only; rw [hval]; omega))]
  rw [hu_eq, hv_eq] at hdecomp; exact ⟨_, hdecomp⟩

/-- **Hartsfield--Ringel Endpoint-Prescribed Path Decomposition** (`Fintype` form): for any
`[Fintype V]` with `Fintype.card V = 2 * h` (`1 ≤ h`) and any `h` pairwise disjoint pairs
`{u i, v i}` with `u i ≠ v i`, `(⊤ : SimpleGraph V)` admits a Hamiltonian path decomposition with
prescribed endpoints `(u i, v i)`. -/
theorem exists_isHamiltonianPathDecomposition_top {V : Type*} [Fintype V] {h : ℕ}
    (hh : 1 ≤ h) (hcard : Fintype.card V = 2 * h) {u v : Fin h → V} (hne : ∀ i, u i ≠ v i)
    (hdisj : Pairwise fun i j ↦ Disjoint ({u i, v i} : Set V) {u j, v j}) :
    ∃ P : Fin h → SimpleGraph V, IsHamiltonianPathDecomposition (⊤ : SimpleGraph V) P u v :=
  exists_isHamiltonianPathDecomposition_top_of_natCard hh
    (Nat.card_eq_fintype_card.trans hcard) hne hdisj

/-! ### Exact $K_4$ ($h = 2$) Classification and Count $= 2$ -/

private def pathFour (a b c d : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    SimpleGraph (Fin 4) where
  Adj x y := s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, d)
  symm.symm _ _ h := by rwa [Sym2.eq_swap]
  loopless := ⟨fun _ hx ↦ by
    rcases hx with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [hab (h1.symm.trans h2), hab (h2.symm.trans h1), hbc (h1.symm.trans h2),
      hbc (h2.symm.trans h1), hcd (h1.symm.trans h2), hcd (h2.symm.trans h1)]⟩

private instance instDecidableRelPathFour (a b c d : Fin 4) (hab : a ≠ b) (hbc : b ≠ c)
    (hcd : c ≠ d) : DecidableRel (pathFour a b c d hab hbc hcd).Adj := fun x y ↦
  inferInstanceAs (Decidable (s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, d)))

private def k4Start : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 0 else 2

private def k4End : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 3

private def k4DecompA (i : Fin 2) : SimpleGraph (Fin 4) :=
  if i = 0 then pathFour 0 2 3 1 (by decide) (by decide) (by decide)
  else pathFour 2 1 0 3 (by decide) (by decide) (by decide)

private def k4DecompB (i : Fin 2) : SimpleGraph (Fin 4) :=
  if i = 0 then pathFour 0 3 2 1 (by decide) (by decide) (by decide)
  else pathFour 2 0 1 3 (by decide) (by decide) (by decide)

private theorem isHamiltonianPathDecomposition_of_k4 {P : Fin 2 → SimpleGraph (Fin 4)}
    (w₀ w₁ : Fin 4 → Fin 4) (hw₀ : Bijective w₀) (hw₁ : Bijective w₁)
    (hw₀_0 : w₀ 0 = k4Start 0) (hw₀_3 : w₀ (Fin.last 3) = k4End 0)
    (hw₁_0 : w₁ 0 = k4Start 1) (hw₁_3 : w₁ (Fin.last 3) = k4End 1)
    (ha₀ : ∀ x y, (P 0).Adj x y ↔ ∃ t : Fin 3, s(x, y) = s(w₀ t.castSucc, w₀ t.succ))
    (ha₁ : ∀ x y, (P 1).Adj x y ↔ ∃ t : Fin 3, s(x, y) = s(w₁ t.castSucc, w₁ t.succ))
    (hd : ∀ x y, (P 0).Adj x y → ¬ (P 1).Adj x y)
    (hs : ∀ x y, (P 0).Adj x y ∨ (P 1).Adj x y ↔ x ≠ y) :
    IsHamiltonianPathDecomposition (⊤ : SimpleGraph (Fin 4)) P k4Start k4End := by
  refine isHamiltonianPathDecomposition_iff.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    fun i j hij ↦ ?_, by ext x y; simpa only [iSup_adj, Fin.exists_fin_two, top_adj] using hs x y⟩
  · rw [← hw₀_0, ← hw₀_3]; exact isHamiltonianPathSubgraph_of_bijective w₀ hw₀ le_top ha₀
  · rw [← hw₁_0, ← hw₁_3]; exact isHamiltonianPathSubgraph_of_bijective w₁ hw₁ le_top ha₁
  · fin_cases i <;> fin_cases j <;> [exact absurd rfl hij;
      exact _root_.SimpleGraph.disjoint_left.mpr hd;
      exact (_root_.SimpleGraph.disjoint_left.mpr hd).symm; exact absurd rfl hij]

private theorem isHamiltonianPathDecomposition_k4DecompA :
    IsHamiltonianPathDecomposition (⊤ : SimpleGraph (Fin 4)) k4DecompA k4Start k4End :=
  isHamiltonianPathDecomposition_of_k4 ![0, 2, 3, 1] ![2, 1, 0, 3] (by decide) (by decide)
    rfl rfl rfl rfl
    (fun x y ↦ by dsimp [k4DecompA, pathFour]; fin_cases x <;> fin_cases y <;> decide)
    (fun x y ↦ by dsimp [k4DecompA, pathFour]; fin_cases x <;> fin_cases y <;> decide)
    (fun x y ↦ by dsimp [k4DecompA, pathFour]; fin_cases x <;> fin_cases y <;> decide)
    (fun x y ↦ by dsimp [k4DecompA, pathFour]; fin_cases x <;> fin_cases y <;> decide)

private theorem isHamiltonianPathDecomposition_k4DecompB :
    IsHamiltonianPathDecomposition (⊤ : SimpleGraph (Fin 4)) k4DecompB k4Start k4End :=
  isHamiltonianPathDecomposition_of_k4 ![0, 3, 2, 1] ![2, 0, 1, 3] (by decide) (by decide)
    rfl rfl rfl rfl
    (fun x y ↦ by dsimp [k4DecompB, pathFour]; fin_cases x <;> fin_cases y <;> decide)
    (fun x y ↦ by dsimp [k4DecompB, pathFour]; fin_cases x <;> fin_cases y <;> decide)
    (fun x y ↦ by dsimp [k4DecompB, pathFour]; fin_cases x <;> fin_cases y <;> decide)
    (fun x y ↦ by dsimp [k4DecompB, pathFour]; fin_cases x <;> fin_cases y <;> decide)

private theorem eq_k4DecompA_or_k4DecompB {P : Fin 2 → SimpleGraph (Fin 4)}
    (hP : IsHamiltonianPathDecomposition (⊤ : SimpleGraph (Fin 4)) P k4Start k4End) :
    P = k4DecompA ∨ P = k4DecompB := by
  obtain ⟨hsub, hdisj, hsup⟩ := isHamiltonianPathDecomposition_iff.mp hP
  have hcompl : ∀ x y : Fin 4, (P 1).Adj x y ↔ x ≠ y ∧ ¬ (P 0).Adj x y := fun x y ↦ by
    have hcov : ((P 0).Adj x y ∨ (P 1).Adj x y) ↔ x ≠ y := by
      rw [← top_adj, ← hsup, iSup_adj, Fin.exists_fin_two]
    have hd : ¬ ((P 0).Adj x y ∧ (P 1).Adj x y) := fun ⟨h0, h1⟩ ↦
      _root_.SimpleGraph.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) x y h0 h1
    tauto
  have hsub0 : IsHamiltonianPathSubgraph (⊤ : SimpleGraph (Fin 4)) (P 0) 0 1 := hsub 0
  obtain ⟨_, p, hp, hadj⟩ := isHamiltonianPathSubgraph_iff.mp hsub0
  have hlen : p.length = 3 := by simpa using hp.length_eq
  rcases p with _ | ⟨hab, _ | ⟨hbc, _ | ⟨hcd, _ | ⟨_, r⟩⟩⟩⟩
  · nomatch hlen
  · nomatch hlen
  · rename_i b c
    have hnodup : ([0, b, c, 1] : List (Fin 4)).Nodup := by simpa using hp.isPath.support_nodup
    rcases (show (b = 2 ∧ c = 3) ∨ (b = 3 ∧ c = 2) by
      fin_cases b <;> fin_cases c <;> simp at hnodup ⊢) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inl (funext (Fin.forall_fin_two.mpr
        ⟨by ext x y; rw [hadj x y]; simp [k4DecompA, pathFour],
         by ext x y; rw [hcompl x y, hadj x y]; dsimp [k4DecompA, pathFour]
            fin_cases x <;> fin_cases y <;> decide⟩))
    · refine .inr (funext (Fin.forall_fin_two.mpr
        ⟨by ext x y; rw [hadj x y]; simp [k4DecompB, pathFour],
         by ext x y; rw [hcompl x y, hadj x y]; dsimp [k4DecompB, pathFour]
            fin_cases x <;> fin_cases y <;> decide⟩))
  · change r.length + 4 = 3 at hlen; omega

/-- **Exact $K_4$ Endpoint-Prescribed Count**: on any finite vertex type `V` with `Nat.card V = 4`
and disjoint endpoint pairs `{u 0, v 0}`, `{u 1, v 1}` with `u i ≠ v i`, there are *exactly `2`*
ordered Hamiltonian path decompositions of `(⊤ : SimpleGraph V)` with endpoints `(u, v)`. -/
theorem ncard_isHamiltonianPathDecomposition_top_four {V : Type*} [Finite V]
    (hcard : Nat.card V = 4) {u v : Fin 2 → V} (hne : ∀ i, u i ≠ v i)
    (hdisj : Disjoint ({u 0, v 0} : Set V) {u 1, v 1}) :
    {P : Fin 2 → SimpleGraph V |
      IsHamiltonianPathDecomposition (⊤ : SimpleGraph V) P u v}.ncard = 2 := by
  cases nonempty_fintype V
  have hcard' : Fintype.card V = 4 := Nat.card_eq_fintype_card.symm.trans hcard
  let ψ : Fin 4 → V := fun k ↦
    if k = 0 then u 0 else if k = 1 then v 0 else if k = 2 then u 1 else v 1
  have hψ_inj : Injective ψ := by
    have h01 := hne 0; have h23 := hne 1
    have h02 : u 0 ≠ u 1 := fun h ↦ Set.disjoint_left.mp hdisj (Or.inl rfl) (Or.inl h)
    have h03 : u 0 ≠ v 1 := fun h ↦ Set.disjoint_left.mp hdisj (Or.inl rfl) (Or.inr h)
    have h12 : v 0 ≠ u 1 := fun h ↦ Set.disjoint_left.mp hdisj (Or.inr rfl) (Or.inl h)
    have h13 : v 0 ≠ v 1 := fun h ↦ Set.disjoint_left.mp hdisj (Or.inr rfl) (Or.inr h)
    intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [ψ] at hab <;>
      first | rfl | exact absurd hab h01 | exact absurd hab.symm h01 |
        exact absurd hab h23 | exact absurd hab.symm h23 | exact absurd hab h02 |
        exact absurd hab.symm h02 | exact absurd hab h03 | exact absurd hab.symm h03 |
        exact absurd hab h12 | exact absurd hab.symm h12 | exact absurd hab h13 |
        exact absurd hab.symm h13
  let φ : Fin 4 ≃ V := Equiv.ofBijective ψ
    ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by rw [Fintype.card_fin, hcard']⟩)
  let e : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph V) := Iso.completeGraph φ
  let mapFam : (Fin 2 → SimpleGraph (Fin 4)) ≃ (Fin 2 → SimpleGraph V) :=
    { toFun := fun P i ↦ (P i).map e.toEquiv.toEmbedding
      invFun := fun Q i ↦ (Q i).map e.symm.toEquiv.toEmbedding
      left_inv := fun P ↦ funext fun i ↦ by
        dsimp only; ext x y; rw [_root_.SimpleGraph.map_map]
        change ((P i).map (φ.trans φ.symm).toEmbedding).Adj x y ↔ (P i).Adj x y; simp
      right_inv := fun Q ↦ funext fun i ↦ by
        dsimp only; ext x y; rw [_root_.SimpleGraph.map_map]
        change ((Q i).map (φ.symm.trans φ).toEmbedding).Adj x y ↔ (Q i).Adj x y; simp }
  have hu_eq : (e ∘ k4Start) = u := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hv_eq : (e ∘ k4End) = v := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have himg : {Q : Fin 2 → SimpleGraph V |
      IsHamiltonianPathDecomposition (⊤ : SimpleGraph V) Q u v} =
      mapFam '' {k4DecompA, k4DecompB} := by
    ext Q; simp only [mem_ofPred_eq, mem_image, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hQ ↦ ⟨mapFam.symm Q, ?_, mapFam.apply_symm_apply Q⟩, ?_⟩
    · have hQ' := hQ.congr e.symm
      rw [show e.symm ∘ u = k4Start by
            rw [← hu_eq]; exact funext (Fin.forall_fin_two.mpr ⟨φ.symm_apply_apply 0,
              φ.symm_apply_apply 2⟩),
          show e.symm ∘ v = k4End by
            rw [← hv_eq]; exact funext (Fin.forall_fin_two.mpr ⟨φ.symm_apply_apply 1,
              φ.symm_apply_apply 3⟩)] at hQ'
      exact eq_k4DecompA_or_k4DecompB hQ'
    · rintro ⟨P, rfl | rfl, rfl⟩
      · simpa [mapFam, hu_eq, hv_eq] using isHamiltonianPathDecomposition_k4DecompA.congr e
      · simpa [mapFam, hu_eq, hv_eq] using isHamiltonianPathDecomposition_k4DecompB.congr e
  have hne_AB : k4DecompA ≠ k4DecompB := fun heq ↦ by
    have h02 : (k4DecompA 0).Adj 0 2 := by dsimp [k4DecompA, pathFour]; decide
    rw [heq] at h02; exact absurd h02 (by dsimp [k4DecompB, pathFour]; decide)
  rw [himg, ncard_image_of_injective _ mapFam.injective, ncard_pair hne_AB]
end EvenCliqueEndpoints

/-! ### Part 3: Apex Extension, Walecki's Odd-Clique Theorem, and Star Line Graphs -/

section OddCliqueAndStar
/-- Apex extension of a simple graph `P : SimpleGraph V₀` with distinguished vertices `u, v : V₀`
to `Option V₀`: keeps `P` on `some '' Set.univ` and joins `none` solely to `some u` and `some v`. -/
def apexCycleSubgraph {V₀ : Type*} (P : SimpleGraph V₀) (u v : V₀) :
    SimpleGraph (Option V₀) where
  Adj
    | none, none => False
    | none, some x => x = u ∨ x = v
    | some x, none => x = u ∨ x = v
    | some x, some y => P.Adj x y
  symm.symm a b := by cases a <;> cases b <;> simp [adj_comm]
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

theorem apexCycleSubgraph_adj_def {V₀ : Type*} (P : SimpleGraph V₀) (u v : V₀)
    (a b : Option V₀) : (apexCycleSubgraph P u v).Adj a b =
      match a, b with
      | none, none => False
      | none, some x => x = u ∨ x = v
      | some x, none => x = u ∨ x = v
      | some x, some y => P.Adj x y := by rfl

@[simp, grind =]
theorem apexCycleSubgraph_adj_none_some {V₀ : Type*} (P : SimpleGraph V₀) (u v x : V₀) :
    (apexCycleSubgraph P u v).Adj none (some x) ↔ x = u ∨ x = v := Iff.rfl

@[simp, grind =]
theorem apexCycleSubgraph_adj_some_none {V₀ : Type*} (P : SimpleGraph V₀) (u v x : V₀) :
    (apexCycleSubgraph P u v).Adj (some x) none ↔ x = u ∨ x = v := Iff.rfl

@[simp, grind =]
theorem apexCycleSubgraph_adj_some_some {V₀ : Type*} (P : SimpleGraph V₀) (u v x y : V₀) :
    (apexCycleSubgraph P u v).Adj (some x) (some y) ↔ P.Adj x y := Iff.rfl

/-- Closing a Hamiltonian path subgraph `P` with distinct endpoints `u ≠ v` by an apex vertex
`none` produces a Hamiltonian cycle subgraph of `(⊤ : SimpleGraph (Option V₀))`. -/
theorem IsHamiltonianPathSubgraph.apexCycleSubgraph {V₀ : Type*} {G₀ P : SimpleGraph V₀}
    {u v : V₀} (hP : IsHamiltonianPathSubgraph G₀ P u v) (huv : u ≠ v) :
    IsHamiltonianCycleSubgraph (⊤ : SimpleGraph (Option V₀))
      (PaperLib.SimpleGraph.apexCycleSubgraph P u v) := by
  classical
  obtain ⟨_, p, hp, hadj⟩ := isHamiltonianPathSubgraph_iff.mp hP
  let C := PaperLib.SimpleGraph.apexCycleSubgraph P u v
  let ι : P →g C := ⟨Option.some, fun hxy ↦ hxy⟩
  have hinj_ι : Injective ι := Option.some_injective V₀
  have hu : C.Adj none (some u) := .inl rfl
  have hv : C.Adj (some v) none := .inr rfl
  let q : C.Walk none none := .cons hu ((p.map ι).concat hv)
  have hpath_concat : ((p.map ι).concat hv).IsPath := by
    rw [Walk.isPath_concat]
    exact ⟨Walk.IsPath.mk' ((Walk.support_map ι p).symm ▸ hp.isPath.support_nodup.map hinj_ι),
      by simp [ι]⟩
  have hnot_mem_edges : s(none, some u) ∉ ((p.map ι).concat hv).edges := by
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
      Walk.edges_map]
    rintro (hm | heq)
    · obtain ⟨⟨_, _⟩, _, he⟩ := List.mem_map.mp hm
      rcases Sym2.eq_iff.mp he with ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩
    · rcases Sym2.eq_iff.mp heq with ⟨⟨⟩, _⟩ | ⟨_, h⟩; exact huv (Option.some.inj h)
  have hq_ham : q.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨(Walk.cons_isCycle_iff _ hu).mpr ⟨hpath_concat, hnot_mem_edges⟩, fun z ↦ by
        rcases z with _ | x
        · exact q.start_mem_support
        · rw [Walk.support_cons, Walk.support_concat, Walk.support_map]
          exact List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map.mpr ⟨x, hp.mem_support x, rfl⟩))⟩
  have hnone_iff : ∀ y : V₀, C.Adj none (some y) ↔ s(none, some y) ∈ q.edges := fun y ↦ by
    have hιv : (ι v : Option V₀) = some v := rfl
    simp only [q, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, Walk.edges_map, hιv,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    change (y = u ∨ y = v) ↔ _
    refine ⟨fun hy ↦ hy.elim (fun h ↦ .inl (by rw [h]))
      (fun h ↦ .inr (.inr (by rw [h, Sym2.eq_swap]))), fun hm ↦ ?_⟩
    rcases hm with h | hm | h
    · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨⟨⟩, _⟩; exact .inl (Option.some.inj h)
    · obtain ⟨⟨_, _⟩, _, heq⟩ := List.mem_map.mp hm
      rcases Sym2.eq_iff.mp heq with ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩
    · rcases Sym2.eq_iff.mp h with ⟨⟨⟩, _⟩ | ⟨_, h⟩; exact .inr (Option.some.inj h)
  refine isHamiltonianCycleSubgraph_iff.mpr ⟨le_top, none, q, hq_ham, fun a b ↦ ?_⟩
  have hinj : Injective (Sym2.map (ι : V₀ → Option V₀)) := Sym2.map.injective hinj_ι
  have hιv : (ι v : Option V₀) = some v := rfl
  rcases a with _ | x <;> rcases b with _ | y
  · simp only [q, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, Walk.edges_map, hιv,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    refine ⟨False.elim, fun hm ↦ ?_⟩
    rcases hm with h | hm | h
    · rcases Sym2.eq_iff.mp h with ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩
    · obtain ⟨⟨_, _⟩, _, heq⟩ := List.mem_map.mp hm
      rcases Sym2.eq_iff.mp heq with ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩
    · rcases Sym2.eq_iff.mp h with ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩
  · exact hnone_iff y
  · rw [C.adj_comm, Sym2.eq_swap]; exact hnone_iff x
  · simp only [q, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, Walk.edges_map, hιv,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    change P.Adj x y ↔ s(some x, some y) = s(none, some u) ∨
      Sym2.map ι s(x, y) ∈ List.map (Sym2.map ι) p.edges ∨ s(some x, some y) = s(some v, none)
    rw [List.mem_map_of_injective hinj, ← hadj x y]
    exact ⟨fun h ↦ .inr (.inl h), fun hm ↦ hm.elim
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩) fun hm' ↦ hm'.elim id
        fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩⟩

/-- **Apex Extension Lemma**: if `P` is a Hamiltonian path decomposition of `(⊤ : SimpleGraph V₀)`
whose endpoints `(u i, v i)` satisfy `u i ≠ v i` and partition `V₀` into pairwise disjoint pairs,
then adjoining `none` joined to `{some (u i), some (v i)}` yields a Hamilton decomposition of
`(⊤ : SimpleGraph (Option V₀))`. -/
theorem IsHamiltonianPathDecomposition.apexCycleSubgraph {V₀ ι : Type*}
    {P : ι → SimpleGraph V₀} {u v : ι → V₀}
    (hP : IsHamiltonianPathDecomposition (⊤ : SimpleGraph V₀) P u v) (hne : ∀ i, u i ≠ v i)
    (hdisj : Pairwise fun i j ↦ Disjoint ({u i, v i} : Set V₀) {u j, v j})
    (hcov : (⋃ i, ({u i, v i} : Set V₀)) = Set.univ) :
    IsHamiltonDecomposition (⊤ : SimpleGraph (Option V₀))
      (fun i ↦ PaperLib.SimpleGraph.apexCycleSubgraph (P i) (u i) (v i)) := by
  obtain ⟨hsub, hP_disj, hP_sup⟩ := isHamiltonianPathDecomposition_iff.mp hP
  refine isHamiltonDecomposition_iff.mpr
    ⟨fun i ↦ (hsub i).apexCycleSubgraph (hne i), fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [_root_.SimpleGraph.disjoint_left]; intro a b hi hj
    rcases a with _ | x <;> rcases b with _ | y
    exacts [hi, Set.disjoint_left.mp (hdisj hij) hi hj, Set.disjoint_left.mp (hdisj hij) hi hj,
      _root_.SimpleGraph.disjoint_left.mp (hP_disj hij) x y hi hj]
  · refine le_antisymm (iSup_le fun _ ↦ le_top) fun a b hab ↦ iSup_adj.mpr ?_
    rcases a with _ | x <;> rcases b with _ | y
    · exact absurd rfl hab
    · exact mem_iUnion.mp (hcov.symm ▸ mem_univ y)
    · exact mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    · have hxy : (⊤ : SimpleGraph V₀).Adj x y := fun h ↦ hab (congrArg some h)
      rwa [← hP_sup, iSup_adj] at hxy

/-- The `i`-th Walecki Hamiltonian cycle subgraph on `Option (ZMod (2 * h))`, obtained by apex
extension of `waleckiPathSubgraph h i` with apex edges joining `none` to `(i.1 : ZMod (2 * h))`
and `(i.1 : ZMod (2 * h)) + (h : ZMod (2 * h))`. -/
def waleckiCycleSubgraph (h : ℕ) (i : Fin h) : SimpleGraph (Option (ZMod (2 * h))) :=
  apexCycleSubgraph (waleckiPathSubgraph h i) (i.1 : ZMod (2 * h))
    ((i.1 : ZMod (2 * h)) + (h : ZMod (2 * h)))

theorem waleckiCycleSubgraph_def (h : ℕ) (i : Fin h) :
    waleckiCycleSubgraph h i = apexCycleSubgraph (waleckiPathSubgraph h i) (i.1 : ZMod (2 * h))
      ((i.1 : ZMod (2 * h)) + (h : ZMod (2 * h))) := by rfl

@[simp, grind =]
theorem waleckiCycleSubgraph_adj_none_some {h : ℕ} (i : Fin h) (x : ZMod (2 * h)) :
    (waleckiCycleSubgraph h i).Adj none (some x) ↔
      x = (i.1 : ZMod (2 * h)) ∨ x = (i.1 : ZMod (2 * h)) + (h : ZMod (2 * h)) := Iff.rfl

@[simp, grind =]
theorem waleckiCycleSubgraph_adj_some_none {h : ℕ} (i : Fin h) (x : ZMod (2 * h)) :
    (waleckiCycleSubgraph h i).Adj (some x) none ↔
      x = (i.1 : ZMod (2 * h)) ∨ x = (i.1 : ZMod (2 * h)) + (h : ZMod (2 * h)) := Iff.rfl

@[simp, grind =]
theorem waleckiCycleSubgraph_adj_some_some {h : ℕ} (i : Fin h) (x y : ZMod (2 * h)) :
    (waleckiCycleSubgraph h i).Adj (some x) (some y) ↔ (waleckiPathSubgraph h i).Adj x y := Iff.rfl

/-- For `1 ≤ h` and `i : Fin h`, `waleckiCycleSubgraph h i` is a Hamiltonian cycle subgraph of
`(⊤ : SimpleGraph (Option (ZMod (2 * h))))`. -/
theorem isHamiltonianCycleSubgraph_waleckiCycleSubgraph {h : ℕ} (hh : 1 ≤ h) (i : Fin h) :
    IsHamiltonianCycleSubgraph (⊤ : SimpleGraph (Option (ZMod (2 * h))))
      (waleckiCycleSubgraph h i) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  have hcard : Nat.card (ZMod (2 * h)) = 2 * h := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hp := isHamiltonianPathSubgraph_waleckiPathSubgraph hh i
  exact hp.apexCycleSubgraph (hp.ne_of_two_le_natCard (by omega))

/-- **Walecki's Odd-Clique Decomposition on `Option (ZMod (2 * h))`**: for `1 ≤ h`, the `h`
subgraphs `waleckiCycleSubgraph h` form a Hamilton decomposition of
`(⊤ : SimpleGraph (Option (ZMod (2 * h))))`. -/
theorem isHamiltonDecomposition_waleckiCycleSubgraph {h : ℕ} (hh : 1 ≤ h) :
    IsHamiltonDecomposition (⊤ : SimpleGraph (Option (ZMod (2 * h))))
      (waleckiCycleSubgraph h) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  have hcard : Nat.card (ZMod (2 * h)) = 2 * h := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hP := isHamiltonianPathDecomposition_waleckiPathSubgraph hh
  obtain ⟨hne, hdisj, hcov⟩ := hP.endpoints_partition_of_natCard_top hh hcard
  exact hP.apexCycleSubgraph hne hdisj hcov

/-- **Walecki's Odd-Clique Theorem** (`Nat.card` form): every complete graph on `2 * h + 1`
vertices (`1 ≤ h`) is Hamilton-decomposable into `h` Hamiltonian cycles. -/
theorem isHamiltonDecomposableInto_top_odd_of_natCard {V : Type*} [Finite V] {h : ℕ}
    (hh : 1 ≤ h) (hcard : Nat.card V = 2 * h + 1) :
    IsHamiltonDecomposableInto (⊤ : SimpleGraph V) h := by
  cases nonempty_fintype V; have : NeZero (2 * h) := ⟨by omega⟩
  have hcard' : Fintype.card (Option (ZMod (2 * h))) = Fintype.card V := by
    rw [Fintype.card_option, ZMod.card, ← Nat.card_eq_fintype_card, hcard]
  exact isHamiltonDecomposableInto_iff.mpr ⟨_,
    (isHamiltonDecomposition_waleckiCycleSubgraph hh).congr
      (Iso.completeGraph (Fintype.equivOfCardEq hcard'))⟩

/-- **Walecki's Odd-Clique Theorem** (`Fintype` form): every complete graph on `2 * h + 1`
vertices (`1 ≤ h`) is Hamilton-decomposable into `h` Hamiltonian cycles. -/
theorem isHamiltonDecomposableInto_top_odd {V : Type*} [Fintype V] {h : ℕ}
    (hh : 1 ≤ h) (hcard : Fintype.card V = 2 * h + 1) :
    IsHamiltonDecomposableInto (⊤ : SimpleGraph V) h :=
  isHamiltonDecomposableInto_top_odd_of_natCard hh (Nat.card_eq_fintype_card.trans hcard)

/-- For `1 ≤ h` and `[Fintype V]`, `(⊤ : SimpleGraph V)` is Hamilton-decomposable into `h` cycles
if and only if `Fintype.card V = 2 * h + 1`. -/
theorem isHamiltonDecomposableInto_top_iff {V : Type*} [Fintype V] {h : ℕ} (hh : 1 ≤ h) :
    IsHamiltonDecomposableInto (⊤ : SimpleGraph V) h ↔ Fintype.card V = 2 * h + 1 := by
  classical
  refine ⟨fun hdec ↦ ?_, isHamiltonDecomposableInto_top_odd hh⟩
  obtain ⟨H, hH⟩ := isHamiltonDecomposableInto_iff.mp hdec
  have hcyc := (isHamiltonDecomposition_iff.mp hH).1 ⟨0, hh⟩
  have h3 : 3 ≤ Fintype.card V := by
    have := hcyc.three_le_natCard; rwa [Nat.card_eq_fintype_card] at this
  obtain ⟨v₀⟩ := hcyc.nonempty
  have hdeg : (⊤ : SimpleGraph V).degree v₀ = 2 * Fintype.card (Fin h) :=
    (hH.isRegularOfDegree (ι := Fin h)) v₀
  rw [complete_graph_degree, Fintype.card_fin] at hdeg; omega

/-- **Complete-Graph Hamilton Decomposability Criterion**: on a finite vertex type `V`, the
complete graph `(⊤ : SimpleGraph V)` is Hamilton-decomposable if and only if `Fintype.card V` is
odd and `3 ≤ Fintype.card V`. -/
theorem isHamiltonDecomposable_top_iff {V : Type*} [Fintype V] :
    IsHamiltonDecomposable (⊤ : SimpleGraph V) ↔
      Odd (Fintype.card V) ∧ 3 ≤ Fintype.card V := by
  rw [isHamiltonDecomposable_iff]
  refine ⟨fun ⟨h, hh, hdec⟩ ↦ ?_, fun ⟨⟨h, hcard⟩, h3⟩ ↦ ?_⟩
  · have hcard := (isHamiltonDecomposableInto_top_iff hh).mp hdec
    exact ⟨⟨h, hcard⟩, by omega⟩
  · have hh : 1 ≤ h := by have : 3 ≤ 2 * h + 1 := hcard ▸ h3; omega
    exact ⟨h, hh, isHamiltonDecomposableInto_top_odd hh hcard⟩

/-! ### Star Line-Graph Isomorphisms and Corollaries -/

private def completeBipartiteGraphOneLineGraphFwd (W : Type*)
    (e : (completeBipartiteGraph (Fin 1) W).edgeSet) : W :=
  (Sym2.lift ⟨fun (a b : Fin 1 ⊕ W) ↦ match a, b with
    | .inl _, .inr w => some w | .inr w, .inl _ => some w | _, _ => none,
    fun a b ↦ by cases a <;> cases b <;> rfl⟩ e.1).get
    (by refine Sym2.ind (fun x y hxy ↦ ?_) e.1 e.2
        rcases x with _ | _ <;> rcases y with _ | _ <;> [simp at hxy; rfl; rfl; simp at hxy])

/-- Canonical graph isomorphism `(completeBipartiteGraph (Fin 1) W).lineGraph ≃g ⊤` identifying
each star edge `s(Sum.inl 0, Sum.inr w)` with its leaf `w : W`. -/
def completeBipartiteGraphOneLineGraphIso (W : Type*) :
    (completeBipartiteGraph (Fin 1) W).lineGraph ≃g (⊤ : SimpleGraph W) where
  toFun := completeBipartiteGraphOneLineGraphFwd W
  invFun w := ⟨s(Sum.inl 0, Sum.inr w), by simp⟩
  left_inv := fun ⟨e, he⟩ ↦ by
    apply Subtype.ext; refine Sym2.ind (fun x y hxy ↦ ?_) e he
    rcases x with i | w <;> rcases y with j | w' <;>
      [simp at hxy;
       simp [completeBipartiteGraphOneLineGraphFwd, Subsingleton.elim i 0];
       simp [completeBipartiteGraphOneLineGraphFwd, Subsingleton.elim j 0, Sym2.eq_swap];
       simp at hxy]
  right_inv _ := rfl
  map_rel_iff' {e₁ e₂} := by
    let inv : W → (completeBipartiteGraph (Fin 1) W).edgeSet :=
      fun w ↦ ⟨s(Sum.inl 0, Sum.inr w), by simp⟩
    have hli : ∀ e, inv (completeBipartiteGraphOneLineGraphFwd W e) = e := fun ⟨e, he⟩ ↦ by
      apply Subtype.ext; refine Sym2.ind (fun x y hxy ↦ ?_) e he
      rcases x with i | w <;> rcases y with j | w' <;>
        [simp at hxy;
         simp [inv, completeBipartiteGraphOneLineGraphFwd, Subsingleton.elim i 0];
         simp [inv, completeBipartiteGraphOneLineGraphFwd, Subsingleton.elim j 0, Sym2.eq_swap];
         simp at hxy]
    change (⊤ : SimpleGraph W).Adj (completeBipartiteGraphOneLineGraphFwd W e₁)
      (completeBipartiteGraphOneLineGraphFwd W e₂) ↔
      (completeBipartiteGraph (Fin 1) W).lineGraph.Adj e₁ e₂
    rw [top_adj, (LeftInverse.injective hli).ne_iff, lineGraph_adj_iff_exists]
    exact ⟨fun hne ↦ ⟨hne, Sum.inl 0, by rw [← hli e₁]; exact Sym2.mem_mk_left _ _,
      by rw [← hli e₂]; exact Sym2.mem_mk_left _ _⟩, fun h ↦ h.1⟩

/-- Evaluation of `completeBipartiteGraphOneLineGraphIso` on `s(Sum.inl 0, Sum.inr w)`. -/
theorem completeBipartiteGraphOneLineGraphIso_apply_inl_inr (W : Type*) (w : W)
    (h : s(Sum.inl (0 : Fin 1), Sum.inr w) ∈ (completeBipartiteGraph (Fin 1) W).edgeSet) :
    completeBipartiteGraphOneLineGraphIso W ⟨s(Sum.inl 0, Sum.inr w), h⟩ = w := by rfl

/-- Evaluation of `completeBipartiteGraphOneLineGraphIso` on `s(Sum.inr w, Sum.inl 0)`. -/
theorem completeBipartiteGraphOneLineGraphIso_apply_inr_inl (W : Type*) (w : W)
    (h : s(Sum.inr w, Sum.inl (0 : Fin 1)) ∈ (completeBipartiteGraph (Fin 1) W).edgeSet) :
    completeBipartiteGraphOneLineGraphIso W ⟨s(Sum.inr w, Sum.inl 0), h⟩ = w := by rfl

/-- Evaluation of `(completeBipartiteGraphOneLineGraphIso W).symm`. -/
@[simp, grind =]
theorem completeBipartiteGraphOneLineGraphIso_symm_apply (W : Type*) (w : W) :
    (completeBipartiteGraphOneLineGraphIso W).symm w =
      ⟨s(Sum.inl 0, Sum.inr w), by simp⟩ := by rfl

/-- Canonical graph isomorphism `(starGraph r).lineGraph ≃g ⊤` identifying each spoke `s(r, v)`
(`v ≠ r`) of `starGraph r` with `⟨v, hv⟩ : {v : V // v ≠ r}`. -/
noncomputable def starGraphLineGraphIso {V : Type*} (r : V) :
    (starGraph r).lineGraph ≃g (⊤ : SimpleGraph {v : V // v ≠ r}) where
  __ := (Equiv.ofBijective (fun u : {v : V // v ≠ r} ↦
    (⟨s(r, u.1), starGraph_center_adj u.2.symm⟩ : (starGraph r).edgeSet))
    ⟨fun u₁ u₂ heq ↦ by rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨-, h⟩ | ⟨_, h⟩
                        exacts [Subtype.ext h, absurd h u₁.2],
     fun ⟨e, he⟩ ↦ by refine Sym2.ind (fun x y hxy ↦ ?_) e he
                      have hadj : x ≠ y ∧ (x = r ∨ y = r) := by simpa using hxy
                      rcases hadj.2 with rfl | rfl
                      exacts [⟨⟨y, hadj.1.symm⟩, rfl⟩,
                        ⟨⟨x, hadj.1⟩, Subtype.ext Sym2.eq_swap⟩]⟩).symm
  map_rel_iff' {e₁ e₂} := by
    let f := (Equiv.ofBijective (fun u : {v : V // v ≠ r} ↦
      (⟨s(r, u.1), starGraph_center_adj u.2.symm⟩ : (starGraph r).edgeSet))
      ⟨fun u₁ u₂ heq ↦ by rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨-, h⟩ | ⟨_, h⟩
                          exacts [Subtype.ext h, absurd h u₁.2],
       fun ⟨e, he⟩ ↦ by refine Sym2.ind (fun x y hxy ↦ ?_) e he
                        have hadj : x ≠ y ∧ (x = r ∨ y = r) := by simpa using hxy
                        rcases hadj.2 with rfl | rfl
                        exacts [⟨⟨y, hadj.1.symm⟩, rfl⟩,
                          ⟨⟨x, hadj.1⟩, Subtype.ext Sym2.eq_swap⟩]⟩).symm
    change (⊤ : SimpleGraph {v : V // v ≠ r}).Adj (f e₁) (f e₂) ↔
      (starGraph r).lineGraph.Adj e₁ e₂
    rw [top_adj, f.injective.ne_iff, lineGraph_adj_iff_exists]
    exact ⟨fun hne ↦ ⟨hne, r, by rw [← f.left_inv e₁]; exact Sym2.mem_mk_left _ _,
      by rw [← f.left_inv e₂]; exact Sym2.mem_mk_left _ _⟩, fun h ↦ h.1⟩

/-- Evaluation of `(starGraphLineGraphIso r).symm`. -/
@[simp, grind =]
theorem starGraphLineGraphIso_symm_apply {V : Type*} (r : V) (u : {v : V // v ≠ r}) :
    (starGraphLineGraphIso r).symm u = ⟨s(r, u.1), starGraph_center_adj u.2.symm⟩ := by rfl

/-- Evaluation of `starGraphLineGraphIso r` on `s(r, v)`. -/
theorem starGraphLineGraphIso_apply_center_left {V : Type*} (r v : V)
    (h : s(r, v) ∈ (starGraph r).edgeSet) :
    starGraphLineGraphIso r ⟨s(r, v), h⟩ = ⟨v, ((starGraph r).mem_edgeSet.mp h).ne.symm⟩ :=
  ((starGraphLineGraphIso r).toEquiv.eq_symm_apply).mp rfl

/-- Evaluation of `starGraphLineGraphIso r` on `s(v, r)`. -/
theorem starGraphLineGraphIso_apply_center_right {V : Type*} (r v : V)
    (h : s(v, r) ∈ (starGraph r).edgeSet) :
    starGraphLineGraphIso r ⟨s(v, r), h⟩ = ⟨v, ((starGraph r).mem_edgeSet.mp h).ne⟩ :=
  ((starGraphLineGraphIso r).toEquiv.eq_symm_apply).mp (Subtype.ext Sym2.eq_swap)

/-- **Star Line-Graph Hamilton Decomposability**: for `1 ≤ h`, the line graph of the star graph
`completeBipartiteGraph (Fin 1) (Fin (2 * h + 1))` ($L(K_{1, 2h+1}) \cong K_{2h+1}$) is
Hamilton-decomposable into `h` Hamiltonian cycles. -/
theorem isHamiltonDecomposableInto_lineGraph_completeBipartiteGraph_one {h : ℕ} (hh : 1 ≤ h) :
    IsHamiltonDecomposableInto (completeBipartiteGraph (Fin 1) (Fin (2 * h + 1))).lineGraph h :=
  (Iso.isHamiltonDecomposableInto_iff
    (completeBipartiteGraphOneLineGraphIso (Fin (2 * h + 1)))).mpr
    (isHamiltonDecomposableInto_top_odd hh (Fintype.card_fin (2 * h + 1)))

/-- For every `m : ℕ`, the star line graph `(completeBipartiteGraph (Fin 1) (Fin m)).lineGraph` is
Hamilton-decomposable if and only if `m` is odd and `3 ≤ m`. -/
theorem isHamiltonDecomposable_lineGraph_completeBipartiteGraph_one_iff {m : ℕ} :
    IsHamiltonDecomposable (completeBipartiteGraph (Fin 1) (Fin m)).lineGraph ↔
      Odd m ∧ 3 ≤ m := by
  rw [Iso.isHamiltonDecomposable_iff (completeBipartiteGraphOneLineGraphIso (Fin m)),
    isHamiltonDecomposable_top_iff, Fintype.card_fin]

/-- Concrete specialization at $h = 2$: the line graph of $K_{1, 5}$
(`completeBipartiteGraph (Fin 1) (Fin 5)`) is Hamilton-decomposable into `2` Hamiltonian cycles. -/
theorem isHamiltonDecomposableInto_two_lineGraph_k15 :
    IsHamiltonDecomposableInto (completeBipartiteGraph (Fin 1) (Fin 5)).lineGraph 2 :=
  isHamiltonDecomposableInto_lineGraph_completeBipartiteGraph_one (h := 2) (by decide)
end OddCliqueAndStar

end PaperLib.SimpleGraph

