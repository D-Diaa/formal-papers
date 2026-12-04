module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Miller–Tucker–Zemlin and Dantzig–Fulkerson–Johnson Subtour Elimination

Reusable combinatorial optimization theory for Miller–Tucker–Zemlin (MTZ) node-potential
orderings and Dantzig–Fulkerson–Johnson (DFJ) subtour-elimination inequalities on directed arc
matrices `z : V → V → ℝ`:

1. **Predicates and elementary properties**:
   - `PaperLib.Optimization.IsMtzOrdered`: finite-vertex MTZ potential system
     `s u - s v + |V| * z u v ≤ |V| - 1` (`u ≠ v`) with `0 ≤ s u ≤ |V| - 1`, together with its
     arc-reversal duality (`PaperLib.Optimization.IsMtzOrdered.reverse`).
   - `PaperLib.Optimization.IsSubtourFree`: DFJ subtour-elimination inequalities
     `∑ u ∈ S, ∑ v ∈ S, z u v ≤ |S| - 1` over all nonempty finite vertex subsets `S : Finset V`.
   - `PaperLib.Optimization.IsDirectedCycle` and `PaperLib.Optimization.IsSimpleDirectedCycle`:
     directed cycle predicates on vertex lists `L : List V`, with elementary
     cycle-simplification extraction (`PaperLib.Optimization.IsDirectedCycle.exists_simple`).
2. **Cycle elimination and MTZ soundness**:
   - `PaperLib.Optimization.IsMtzOrdered.no_directed_cycle`,
     `PaperLib.Optimization.IsMtzOrdered.no_directed_cycle_of_adj_ne`,
     `PaperLib.Optimization.IsMtzOrdered.no_directed_cycle_of_nodup`: potential-telescoping
     elimination of directed cycles.
   - `PaperLib.Optimization.IsSubtourFree.no_directed_cycle`: elimination of directed cycles for
     nonnegative subtour-free matrices.
   - `PaperLib.Optimization.IsMtzOrdered.isSubtourFree` and
     `PaperLib.Optimization.IsMtzOrdered.isSubtourFree_of_inDegree_le_one`: extremal-vertex proof
     that MTZ ordering together with looplessness and unit out-degree (or unit in-degree) bounds
     implies `IsSubtourFree z`.
3. **Transitive-predecessor rank and MTZ completeness**:
   - `PaperLib.Optimization.predecessorCount`, `PaperLib.Optimization.predecessorCount_lt_card`,
     `PaperLib.Optimization.isMtzOrdered_predecessorCount`: explicit rank in
     `Fin (Fintype.card V)` constructing an integer-valued MTZ ordering on any acyclic binary arc
     matrix.
   - `PaperLib.Optimization.exists_isMtzOrdered_of_isSubtourFree`,
     `PaperLib.Optimization.exists_fin_isMtzOrdered_of_isSubtourFree`,
     `PaperLib.Optimization.isSubtourFree_iff_exists_isMtzOrdered`, and
     `PaperLib.Optimization.isSubtourFree_iff_exists_isMtzOrdered_of_inDegree`.
4. **Explicit chain-arc construction and sharpness witnesses**:
   - `PaperLib.Optimization.IsChainArc`, `PaperLib.Optimization.chainArc`,
     `PaperLib.Optimization.chainOrder`, `PaperLib.Optimization.isMtzOrdered_of_chain`,
     `PaperLib.Optimization.isSubtourFree_of_chain`.
   - Sharpness and LP-relaxation gap witnesses on `Fin 2` and `Fin 3` separating out-degree
     bounds, looplessness, `2`-cycle subtours, and binary integrality.

## Main declarations

- `PaperLib.Optimization.IsMtzOrdered`, `PaperLib.Optimization.IsSubtourFree`,
  `PaperLib.Optimization.IsDirectedCycle`, `PaperLib.Optimization.IsSimpleDirectedCycle`,
  `PaperLib.Optimization.IsMtzOrdered.reverse`.
- `PaperLib.Optimization.IsMtzOrdered.no_directed_cycle_of_adj_ne`,
  `PaperLib.Optimization.IsMtzOrdered.no_directed_cycle`,
  `PaperLib.Optimization.IsMtzOrdered.no_directed_cycle_of_nodup`,
  `PaperLib.Optimization.IsSubtourFree.no_directed_cycle`.
- `PaperLib.Optimization.IsMtzOrdered.isSubtourFree`,
  `PaperLib.Optimization.IsMtzOrdered.isSubtourFree_of_inDegree_le_one`.
- `PaperLib.Optimization.predecessorCount`,
  `PaperLib.Optimization.exists_fin_isMtzOrdered_of_isSubtourFree`,
  `PaperLib.Optimization.exists_isMtzOrdered_of_isSubtourFree`,
  `PaperLib.Optimization.isSubtourFree_iff_exists_isMtzOrdered`,
  `PaperLib.Optimization.isSubtourFree_iff_exists_isMtzOrdered_of_inDegree`.
- `PaperLib.Optimization.IsChainArc`, `PaperLib.Optimization.chainArc`,
  `PaperLib.Optimization.chainOrder`, `PaperLib.Optimization.isMtzOrdered_of_chain`,
  `PaperLib.Optimization.isSubtourFree_of_chain`.

## References

- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
- B. Korte and J. Vygen, *Combinatorial Optimization*, Springer, 2012,
  `doi:10.1007/978-3-642-24488-9`.
- C. E. Miller, A. W. Tucker, and R. A. Zemlin, *Integer Programming Formulation of Traveling
  Salesman Problems*, J. ACM, 1960, `doi:10.1145/321043.321046`.
- M. Padberg and G. Rinaldi, *A Branch-and-Cut Algorithm for the Resolution of Large-Scale
  Symmetric Traveling Salesman Problems*, SIAM Review, 1991, `doi:10.1137/1033004`.
- M. Held and R. M. Karp, *The traveling-salesman problem and minimum spanning trees: Part II*,
  Mathematical Programming, 1971, `doi:10.1007/bf01584070`.
- U. Pferschy and R. Staněk, *Generating subtour elimination constraints for the TSP from pure
  integer solutions*, Central European Journal of Operations Research, 2017,
  `doi:10.1007/s10100-016-0437-8`.
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization (IsBinary isBinary_ite)

/-! ### MTZ ordering, DFJ subtour elimination, and directed cycles -/

section Definitions

/-- Miller–Tucker–Zemlin (MTZ) ordering predicate for a directed arc matrix `z : V → V → ℝ` and
node potentials `s : V → ℝ` on a finite vertex type `V`:
`s u - s v + |V| * z u v ≤ |V| - 1` for all `u ≠ v`, and `0 ≤ s u ≤ |V| - 1` for all `u`. -/
@[expose] def IsMtzOrdered {V : Type*} [Fintype V] (z : V → V → ℝ) (s : V → ℝ) : Prop :=
  (∀ u v, u ≠ v → s u - s v + (Fintype.card V : ℝ) * z u v ≤ (Fintype.card V : ℝ) - 1) ∧
    (∀ u, 0 ≤ s u ∧ s u ≤ (Fintype.card V : ℝ) - 1)

lemma isMtzOrdered_def {V : Type*} [Fintype V] (z : V → V → ℝ) (s : V → ℝ) :
    IsMtzOrdered z s =
      ((∀ u v, u ≠ v → s u - s v + (Fintype.card V : ℝ) * z u v ≤ (Fintype.card V : ℝ) - 1) ∧
        (∀ u, 0 ≤ s u ∧ s u ≤ (Fintype.card V : ℝ) - 1)) := rfl

@[grind =]
lemma isMtzOrdered_iff {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ} :
    IsMtzOrdered z s ↔
      (∀ u v, u ≠ v → s u - s v + (Fintype.card V : ℝ) * z u v ≤ (Fintype.card V : ℝ) - 1) ∧
        (∀ u, 0 ≤ s u ∧ s u ≤ (Fintype.card V : ℝ) - 1) := Iff.rfl

/-- Dantzig–Fulkerson–Johnson (DFJ) subtour-elimination predicate on an arbitrary vertex type `V`:
for every nonempty finite vertex subset `S`, `∑ u ∈ S, ∑ v ∈ S, z u v ≤ |S| - 1`. -/
@[expose] def IsSubtourFree {V : Type*} (z : V → V → ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∑ u ∈ S, ∑ v ∈ S, z u v ≤ (S.card : ℝ) - 1

lemma isSubtourFree_def {V : Type*} (z : V → V → ℝ) :
    IsSubtourFree z =
      (∀ S : Finset V, S.Nonempty → ∑ u ∈ S, ∑ v ∈ S, z u v ≤ (S.card : ℝ) - 1) := rfl

@[grind =]
lemma isSubtourFree_iff {V : Type*} {z : V → V → ℝ} :
    IsSubtourFree z ↔
      ∀ S : Finset V, S.Nonempty → ∑ u ∈ S, ∑ v ∈ S, z u v ≤ (S.card : ℝ) - 1 := Iff.rfl

/-- Directed cycle predicate on a list of vertices `L : List V`: `L` is nonempty and every cyclic
step `(L[i], L[(i + 1) % L.length])` carries value `z = 1`. -/
@[expose] def IsDirectedCycle {V : Type*} (z : V → V → ℝ) (L : List V) : Prop :=
  1 ≤ L.length ∧
    ∀ i : Fin L.length, z L[i.val] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos)) = 1

lemma isDirectedCycle_def {V : Type*} (z : V → V → ℝ) (L : List V) :
    IsDirectedCycle z L =
      (1 ≤ L.length ∧
        ∀ i : Fin L.length, z L[i.val] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos)) = 1) :=
  rfl

@[grind =]
lemma isDirectedCycle_iff {V : Type*} {z : V → V → ℝ} {L : List V} :
    IsDirectedCycle z L ↔
      1 ≤ L.length ∧
        ∀ i : Fin L.length, z L[i.val] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos)) = 1 :=
  Iff.rfl

/-- Simple directed cycle predicate: a duplicate-free directed cycle for `z`. -/
@[expose] def IsSimpleDirectedCycle {V : Type*} (z : V → V → ℝ) (L : List V) : Prop :=
  L.Nodup ∧ IsDirectedCycle z L

lemma isSimpleDirectedCycle_def {V : Type*} (z : V → V → ℝ) (L : List V) :
    IsSimpleDirectedCycle z L = (L.Nodup ∧ IsDirectedCycle z L) := rfl

@[grind =]
lemma isSimpleDirectedCycle_iff {V : Type*} {z : V → V → ℝ} {L : List V} :
    IsSimpleDirectedCycle z L ↔ L.Nodup ∧ IsDirectedCycle z L := Iff.rfl

section ElementaryProperties

lemma IsMtzOrdered.arc_ineq {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (h : IsMtzOrdered z s) {u v : V} (hne : u ≠ v) :
    s u - s v + (Fintype.card V : ℝ) * z u v ≤ (Fintype.card V : ℝ) - 1 :=
  h.1 u v hne

lemma IsMtzOrdered.nonneg {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (h : IsMtzOrdered z s) (u : V) : 0 ≤ s u :=
  (h.2 u).1

lemma IsMtzOrdered.le_card_sub_one {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (h : IsMtzOrdered z s) (u : V) : s u ≤ (Fintype.card V : ℝ) - 1 :=
  (h.2 u).2

/-- Arc-reversal duality for MTZ orderings: reversing `z` replaces `s` by `|V| - 1 - s`. -/
theorem IsMtzOrdered.reverse {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (h : IsMtzOrdered z s) :
    IsMtzOrdered (fun u v ↦ z v u) (fun u ↦ (Fintype.card V : ℝ) - 1 - s u) := by
  refine ⟨fun u v hne ↦ ?_, fun u ↦ ⟨?_, ?_⟩⟩
  · have hineq := h.arc_ineq hne.symm
    linarith
  · linarith [h.le_card_sub_one u]
  · linarith [h.nonneg u]

/-- In an MTZ-ordered matrix, every off-diagonal unit arc `z u v = 1` forces `s u + 1 ≤ s v`. -/
theorem IsMtzOrdered.add_one_le_of_eq_one {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (h : IsMtzOrdered z s) {u v : V} (hne : u ≠ v) (huv : z u v = 1) : s u + 1 ≤ s v := by
  have hineq := h.arc_ineq hne
  rw [huv, mul_one] at hineq
  linarith

/-- In an MTZ-ordered matrix, every off-diagonal unit arc `z u v = 1` forces `s u < s v`. -/
theorem IsMtzOrdered.lt_of_eq_one {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (h : IsMtzOrdered z s) {u v : V} (hne : u ≠ v) (huv : z u v = 1) : s u < s v := by
  linarith [h.add_one_le_of_eq_one hne huv]

/-- An MTZ-ordered matrix cannot simultaneously carry `z u v = 1` and `z v u = 1` for `u ≠ v`. -/
theorem IsMtzOrdered.not_both_one {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (h : IsMtzOrdered z s) {u v : V} (hne : u ≠ v) : ¬ (z u v = 1 ∧ z v u = 1) := by
  rintro ⟨huv, hvu⟩
  linarith [h.add_one_le_of_eq_one hne huv, h.add_one_le_of_eq_one hne.symm hvu]

/-- Any subtour-free matrix satisfies `z u u ≤ 0` at every vertex `u`. -/
theorem IsSubtourFree.diag_nonpos {V : Type*} {z : V → V → ℝ} (h : IsSubtourFree z) (u : V) :
    z u u ≤ 0 := by
  simpa using h {u} (Finset.singleton_nonempty u)

/-- Any nonnegative subtour-free matrix is loopless (`z u u = 0`). -/
theorem IsSubtourFree.diag_eq_zero {V : Type*} {z : V → V → ℝ} (h : IsSubtourFree z)
    (hnn : ∀ u, 0 ≤ z u u) (u : V) : z u u = 0 :=
  le_antisymm (h.diag_nonpos u) (hnn u)

/-- Any binary subtour-free matrix is loopless (`z u u = 0`). -/
theorem IsSubtourFree.diag_eq_zero_of_isBinary {V : Type*} {z : V → V → ℝ} (h : IsSubtourFree z)
    (hbin : ∀ u v, IsBinary (z u v)) (u : V) : z u u = 0 :=
  h.diag_eq_zero (fun w ↦ (hbin w w).nonneg) u

/-- Applying `IsSubtourFree` to `{u, v}` (`u ≠ v`) yields `z u v + z v u ≤ 1` when `z u u ≥ 0`
and `z v v ≥ 0`. -/
theorem IsSubtourFree.add_le_one {V : Type*} {z : V → V → ℝ} (h : IsSubtourFree z)
    (hnn : ∀ w, 0 ≤ z w w) {u v : V} (hne : u ≠ v) : z u v + z v u ≤ 1 := by
  classical
  have hS := h {u, v} (Finset.insert_nonempty u {v})
  rw [Finset.card_pair hne, Finset.sum_pair hne] at hS
  have hu : ∑ x ∈ ({u, v} : Finset V), z u x = z u u + z u v := Finset.sum_pair hne
  have hv : ∑ x ∈ ({u, v} : Finset V), z v x = z v u + z v v := Finset.sum_pair hne
  rw [hu, hv, h.diag_eq_zero hnn u, h.diag_eq_zero hnn v] at hS
  norm_num at hS
  linarith

lemma IsDirectedCycle.length_pos {V : Type*} {z : V → V → ℝ} {L : List V}
    (h : IsDirectedCycle z L) : 0 < L.length :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one h.1

lemma IsDirectedCycle.arc_eq_one {V : Type*} {z : V → V → ℝ} {L : List V}
    (h : IsDirectedCycle z L) (i : Fin L.length) :
    z L[i.val] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos)) = 1 :=
  h.2 i

private lemma exists_lt_getElem_eq_of_not_nodup {V : Type*} :
    ∀ L : List V, ¬ L.Nodup →
      ∃ (i j : ℕ) (_ : i < j) (_ : j < L.length), L[i] = L[j]
  | [], hnd => (hnd List.nodup_nil).elim
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hmem : a ∈ as
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, rfl⟩
    · have has : ¬ as.Nodup := fun h ↦ hnd ⟨hmem, h⟩
      obtain ⟨i, j, hij, hj, heq⟩ := exists_lt_getElem_eq_of_not_nodup as has
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj, heq⟩

/-- Every directed cycle `L` contains a simple directed cycle `L'` whose vertices belong to `L`. -/
theorem IsDirectedCycle.exists_simple {V : Type*} {z : V → V → ℝ} {L : List V}
    (h : IsDirectedCycle z L) :
    ∃ L' : List V, IsSimpleDirectedCycle z L' ∧ ∀ v ∈ L', v ∈ L := by
  have aux : ∀ n : ℕ, ∀ L : List V, L.length = n → IsDirectedCycle z L →
      ∃ L' : List V, IsSimpleDirectedCycle z L' ∧ ∀ v ∈ L', v ∈ L := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro L hlen hcyc
      by_cases hnd : L.Nodup
      · exact ⟨L, ⟨hnd, hcyc⟩, fun _ hv ↦ hv⟩
      · obtain ⟨i, j, hij, hj, heq⟩ := exists_lt_getElem_eq_of_not_nodup L hnd
        let L₁ : List V := (L.drop i).take (j - i)
        have hL₁_len : L₁.length = j - i := by
          dsimp only [L₁]
          exact List.length_take_of_le (by rw [List.length_drop]; omega)
        have hL₁_cyc : IsDirectedCycle z L₁ := by
          refine ⟨by omega, fun k ↦ ?_⟩
          have hk : k.val < j - i := by rw [← hL₁_len]; exact k.isLt
          have hgetk : L₁[k.val] = L[i + k.val] := by
            dsimp only [L₁]; rw [List.getElem_take, List.getElem_drop]
          rw [hgetk]
          by_cases hlast : k.val + 1 < j - i
          · have hmod₁ : (k.val + 1) % L₁.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hgetn : L₁[(k.val + 1) % L₁.length]'(Nat.mod_lt _ k.pos) =
                L[i + (k.val + 1)] := by
              simp only [hmod₁]; dsimp only [L₁]; rw [List.getElem_take, List.getElem_drop]
            have harc := hcyc.arc_eq_one ⟨i + k.val, by omega⟩
            have hmod₂ : (i + k.val + 1) % L.length = i + (k.val + 1) :=
              Nat.mod_eq_of_lt (by omega)
            simp only [hmod₂] at harc
            rw [hgetn]; exact harc
          · have hmod₁ : (k.val + 1) % L₁.length = 0 := by
              rw [show k.val + 1 = L₁.length by omega, Nat.mod_self]
            have hget0 : L₁[(k.val + 1) % L₁.length]'(Nat.mod_lt _ k.pos) = L[i] := by
              simp only [hmod₁]; dsimp only [L₁]
              simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
            have harc := hcyc.arc_eq_one ⟨i + k.val, by omega⟩
            have hmod₂ : (i + k.val + 1) % L.length = j := by
              rw [show i + k.val + 1 = j by omega]; exact Nat.mod_eq_of_lt hj
            simp only [hmod₂] at harc
            rw [hget0, heq]; exact harc
        obtain ⟨L', hsimple, hsub'⟩ := ih L₁.length (by rw [← hlen, hL₁_len]; omega) L₁ rfl hL₁_cyc
        exact ⟨L', hsimple, fun v hv ↦ List.mem_of_mem_drop (List.mem_of_mem_take (hsub' v hv))⟩
  exact aux L.length L rfl h

end ElementaryProperties
end Definitions

/-! ### Cycle elimination and soundness of MTZ ordering -/

section CycleAndSoundness

/-- Potential-telescoping cycle elimination: if `IsMtzOrdered z s` and consecutive cyclic vertices
of `L` are pairwise distinct, then `L` cannot be a directed cycle for `z`. -/
theorem IsMtzOrdered.no_directed_cycle_of_adj_ne {V : Type*} [Fintype V] {z : V → V → ℝ}
    {s : V → ℝ} (hmtz : IsMtzOrdered z s) {L : List V}
    (hadj : ∀ i : Fin L.length,
      L[i.val] ≠ L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos)) :
    ¬ IsDirectedCycle z L := by
  intro hcyc
  have hsum : ∑ i : Fin L.length, (s L[i.val] + 1) ≤
      ∑ i : Fin L.length, s (L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos)) :=
    Finset.sum_le_sum fun i _ ↦ hmtz.add_one_le_of_eq_one (hadj i) (hcyc.arc_eq_one i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsum
  let nextEquiv : Fin L.length ≃ Fin L.length :=
    { toFun := fun i ↦ ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩
      invFun := fun j ↦ ⟨(j.val + (L.length - 1)) % L.length, Nat.mod_lt _ j.pos⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only; rw [Nat.mod_add_mod,
          show i.val + 1 + (L.length - 1) = i.val + L.length by have := i.pos; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun j ↦ Fin.ext (by
        dsimp only; rw [Nat.mod_add_mod,
          show j.val + (L.length - 1) + 1 = j.val + L.length by have := j.pos; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]) }
  have hrot : ∑ i : Fin L.length, s (L[(i.val + 1) % L.length]'(Nat.mod_lt _ i.pos)) =
      ∑ i : Fin L.length, s L[i.val] :=
    Equiv.sum_comp nextEquiv (fun i : Fin L.length ↦ s L[i.val])
  rw [hrot] at hsum
  have hlen : (1 : ℝ) ≤ (L.length : ℝ) := by exact_mod_cast hcyc.1
  linarith

/-- MTZ ordering together with looplessness (`∀ u, z u u = 0`) eliminates every directed cycle of
length at least `1`. -/
theorem IsMtzOrdered.no_directed_cycle {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (hmtz : IsMtzOrdered z s) (hdiag : ∀ u, z u u = 0) (L : List V) :
    ¬ IsDirectedCycle z L := by
  intro hcyc
  refine hmtz.no_directed_cycle_of_adj_ne (L := L) (fun i heq ↦ ?_) hcyc
  have h1 := hcyc.arc_eq_one i
  rw [heq, hdiag] at h1
  norm_num at h1

/-- Without assuming looplessness, MTZ ordering eliminates every duplicate-free directed cycle of
length at least `2`. -/
theorem IsMtzOrdered.no_directed_cycle_of_nodup {V : Type*} [Fintype V] {z : V → V → ℝ}
    {s : V → ℝ} (hmtz : IsMtzOrdered z s) {L : List V} (h2 : 2 ≤ L.length) (hnd : L.Nodup) :
    ¬ IsDirectedCycle z L := by
  refine hmtz.no_directed_cycle_of_adj_ne fun i heq ↦ ?_
  have hinj := (List.Nodup.getElem_inj_iff hnd).mp heq
  by_cases hlast : i.val + 1 < L.length
  · rw [Nat.mod_eq_of_lt hlast] at hinj; omega
  · have hiEq : i.val + 1 = L.length := by omega
    rw [hiEq, Nat.mod_self] at hinj; omega

/-- Without assuming looplessness, MTZ ordering eliminates every simple directed cycle of length
at least `2`. -/
theorem IsMtzOrdered.no_simpleDirectedCycle_of_two_le {V : Type*} [Fintype V] {z : V → V → ℝ}
    {s : V → ℝ} (hmtz : IsMtzOrdered z s) {L : List V} (h2 : 2 ≤ L.length) :
    ¬ IsSimpleDirectedCycle z L :=
  fun h ↦ hmtz.no_directed_cycle_of_nodup h2 h.1 h.2

/-- Every nonnegative subtour-free matrix admits no directed cycle of any length. -/
theorem IsSubtourFree.no_directed_cycle {V : Type*} {z : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ z u v) (hsub : IsSubtourFree z) (L : List V) :
    ¬ IsDirectedCycle z L := by
  classical
  intro hcyc
  obtain ⟨L', ⟨hnd, hcyc'⟩, _⟩ := hcyc.exists_simple
  let S : Finset V := L'.toFinset
  have hS_ne : S.Nonempty := ⟨L'[0]'hcyc'.length_pos, List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let arc : Fin L'.length → V × V :=
    fun i ↦ (L'[i.val], L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ i.pos))
  have harc_inj : Function.Injective arc := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Prod.fst hij))
  have harc_sub : Finset.univ.image arc ⊆ S ×ˢ S := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.isLt),
      List.mem_toFinset.mpr (List.getElem_mem (Nat.mod_lt _ i.pos))⟩
  have hsum_arcs : (L'.length : ℝ) = ∑ p ∈ Finset.univ.image arc, z p.1 p.2 := by
    rw [Finset.sum_image (fun i _ j _ h ↦ harc_inj h)]
    have h1 : ∑ i : Fin L'.length, z (arc i).1 (arc i).2 = ∑ _i : Fin L'.length, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ hcyc'.arc_eq_one i
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_le : ∑ p ∈ Finset.univ.image arc, z p.1 p.2 ≤ ∑ u ∈ S, ∑ v ∈ S, z u v := by
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg harc_sub fun p _ _ ↦ hnn p.1 p.2
  have hdfj := hsub S hS_ne
  rw [List.toFinset_card_of_nodup hnd] at hdfj
  linarith

/-- Soundness of MTZ ordering (out-degree form): on a finite vertex type `V`, if `z` is binary,
loopless (`∀ u, z u u = 0`), satisfies out-degree bounds `∀ u, ∑ v, z u v ≤ 1`, and admits an
MTZ ordering `s`, then `z` satisfies DFJ subtour elimination (`IsSubtourFree z`). -/
theorem IsMtzOrdered.isSubtourFree {V : Type*} [Fintype V] {z : V → V → ℝ} {s : V → ℝ}
    (hbin : ∀ u v, IsBinary (z u v)) (hdiag : ∀ u, z u u = 0)
    (hout : ∀ u, ∑ v, z u v ≤ 1) (hmtz : IsMtzOrdered z s) :
    IsSubtourFree z := by
  classical
  intro S hS
  obtain ⟨u₀, hu₀S, hu₀max⟩ := Finset.exists_max_image S s hS
  have hrow_le : ∀ u : V, ∑ v ∈ S, z u v ≤ 1 := fun u ↦
    (Finset.sum_le_univ_sum_of_nonneg fun v ↦ (hbin u v).nonneg).trans (hout u)
  have hu₀_zero : ∑ v ∈ S, z u₀ v = 0 := by
    refine Finset.sum_eq_zero fun v hvS ↦ (hbin u₀ v).eq_zero_of_ne_one fun h1 ↦ ?_
    have hne : u₀ ≠ v := fun heq ↦ by rw [heq, hdiag] at h1; norm_num at h1
    linarith [hmtz.add_one_le_of_eq_one hne h1, hu₀max v hvS]
  rw [← Finset.add_sum_erase S (fun u ↦ ∑ v ∈ S, z u v) hu₀S, hu₀_zero, zero_add]
  calc ∑ u ∈ S.erase u₀, ∑ v ∈ S, z u v
      ≤ ∑ _u ∈ S.erase u₀, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hrow_le u
    _ = ((S.erase u₀).card : ℝ) := by simp
    _ = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hu₀S, Nat.cast_sub (Finset.Nonempty.card_pos hS), Nat.cast_one]

/-- Soundness of MTZ ordering (in-degree form): on a finite vertex type `V`, if `z` is binary,
loopless (`∀ u, z u u = 0`), satisfies in-degree bounds `∀ v, ∑ u, z u v ≤ 1`, and admits an
MTZ ordering `s`, then `z` satisfies DFJ subtour elimination (`IsSubtourFree z`). -/
theorem IsMtzOrdered.isSubtourFree_of_inDegree_le_one {V : Type*} [Fintype V] {z : V → V → ℝ}
    {s : V → ℝ} (hbin : ∀ u v, IsBinary (z u v)) (hdiag : ∀ u, z u u = 0)
    (hin : ∀ v, ∑ u, z u v ≤ 1) (hmtz : IsMtzOrdered z s) :
    IsSubtourFree z := by
  have hsub := hmtz.reverse.isSubtourFree (fun u v ↦ hbin v u) hdiag hin
  intro S hS
  rw [Finset.sum_comm]
  exact hsub S hS

end CycleAndSoundness

/-! ### Transitive-predecessor rank and completeness -/

section Completeness

private lemma exists_path_of_transGen {V : Type*} {z : V → V → ℝ} {u v : V}
    (h : Relation.TransGen (fun a b ↦ z a b = 1) u v) :
    ∃ (L : List V) (hpos : 0 < L.length),
      L[0] = u ∧ z L[L.length - 1] v = 1 ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length), z L[i] L[i + 1] = 1 := by
  induction h with
  | single huv => exact ⟨[u], by simp, rfl, huv, fun _ hi ↦ by simp at hi⟩
  | @tail w v _ hwv ih =>
    obtain ⟨L, hpos, h0, hlast, hstep⟩ := ih
    refine ⟨L ++ [w], by simp, ?_, ?_, fun i hi ↦ ?_⟩
    · rw [List.getElem_append_left hpos]; exact h0
    · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [List.getElem_append_right (le_refl L.length)]
      simpa using hwv
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]; exact hstep i hil
      · have hieq : i = L.length - 1 := by omega
        subst hieq
        rw [List.getElem_append_left (by omega)]
        simp only [show L.length - 1 + 1 = L.length by omega,
          List.getElem_append_right (le_refl L.length), Nat.sub_self, List.getElem_singleton]
        exact hlast

/-- Any positive-length closed walk in the unit-arc digraph of `z` yields a directed cycle
`IsDirectedCycle z L`. -/
theorem exists_isDirectedCycle_of_transGen_self {V : Type*} {z : V → V → ℝ} {u : V}
    (h : Relation.TransGen (fun a b ↦ z a b = 1) u u) :
    ∃ L : List V, IsDirectedCycle z L := by
  obtain ⟨L, hpos, h0, hlast, hstep⟩ := exists_path_of_transGen h
  refine ⟨L, hpos, fun i ↦ ?_⟩
  by_cases hil : i.val + 1 < L.length
  · simp only [Nat.mod_eq_of_lt hil]; exact hstep i.val hil
  · have hieq : i.val = L.length - 1 := by omega
    have hmod : (i.val + 1) % L.length = 0 := by
      rw [show i.val + 1 = L.length by omega, Nat.mod_self]
    simp only [hmod]
    rw [h0]; simp only [hieq]; exact hlast

/-- Every nonnegative subtour-free matrix is acyclic in the unit-arc relation `z a b = 1`. -/
theorem IsSubtourFree.isAcyclic_arc {V : Type*} {z : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ z u v) (hsub : IsSubtourFree z) (u : V) :
    ¬ Relation.TransGen (fun a b ↦ z a b = 1) u u := by
  intro h
  obtain ⟨L, hcyc⟩ := exists_isDirectedCycle_of_transGen_self h
  exact hsub.no_directed_cycle hnn L hcyc

/-- Transitive-predecessor cardinality `predecessorCount z u`: the number of vertices `w` from
which `u` is reachable along one or more unit arcs `z a b = 1`. -/
@[expose] noncomputable def predecessorCount {V : Type*} [Fintype V] (z : V → V → ℝ) (u : V) : ℕ :=
  (@Finset.filter V (fun w ↦ Relation.TransGen (fun a b ↦ z a b = 1) w u)
    (Classical.decPred _) Finset.univ).card

lemma predecessorCount_def {V : Type*} [Fintype V] (z : V → V → ℝ) (u : V) :
    predecessorCount z u =
      (@Finset.filter V (fun w ↦ Relation.TransGen (fun a b ↦ z a b = 1) w u)
        (Classical.decPred _) Finset.univ).card := rfl

@[grind =]
lemma predecessorCount_apply {V : Type*} [Fintype V] (z : V → V → ℝ) (u : V) :
    predecessorCount z u =
      (@Finset.filter V (fun w ↦ Relation.TransGen (fun a b ↦ z a b = 1) w u)
        (Classical.decPred _) Finset.univ).card := rfl

/-- In an acyclic unit-arc digraph on finite `V`, every vertex has strictly fewer than
`Fintype.card V` transitive predecessors. -/
theorem predecessorCount_lt_card {V : Type*} [Fintype V] {z : V → V → ℝ}
    (hacyc : ∀ w, ¬ Relation.TransGen (fun a b ↦ z a b = 1) w w) (u : V) :
    predecessorCount z u < Fintype.card V := by
  classical
  rw [predecessorCount_def, ← Finset.card_univ]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ?_)
  exact ⟨u, Finset.mem_univ u, fun hu ↦ hacyc u (Finset.mem_filter.mp hu).2⟩

/-- In an acyclic unit-arc digraph on finite `V`, every unit arc `z u v = 1` strictly increases
the transitive-predecessor count: `predecessorCount z u < predecessorCount z v`. -/
theorem predecessorCount_lt_of_arc {V : Type*} [Fintype V] {z : V → V → ℝ}
    (hacyc : ∀ w, ¬ Relation.TransGen (fun a b ↦ z a b = 1) w w) {u v : V} (huv : z u v = 1) :
    predecessorCount z u < predecessorCount z v := by
  classical
  rw [predecessorCount_def, predecessorCount_def]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ w, hw.2.tail huv⟩
  · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.TransGen.single huv⟩,
      fun hu ↦ hacyc u (Finset.mem_filter.mp hu).2⟩

/-- The transitive-predecessor count yields an MTZ ordering on any finite acyclic binary matrix. -/
theorem isMtzOrdered_predecessorCount {V : Type*} [Fintype V] {z : V → V → ℝ}
    (hbin : ∀ u v, IsBinary (z u v))
    (hacyc : ∀ w, ¬ Relation.TransGen (fun a b ↦ z a b = 1) w w) :
    IsMtzOrdered z (fun u ↦ (predecessorCount z u : ℝ)) := by
  have hbounds : ∀ u : V,
      0 ≤ (predecessorCount z u : ℝ) ∧ (predecessorCount z u : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    intro u
    have hlt := predecessorCount_lt_card hacyc u
    have hpos : 0 < Fintype.card V := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hreal : (predecessorCount z u : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pred_of_lt hlt
    rwa [Nat.cast_sub hpos, Nat.cast_one] at hreal
  refine ⟨fun u v _ ↦ ?_, hbounds⟩
  rcases hbin u v with h0 | h1
  · rw [h0, mul_zero, add_zero]; linarith [(hbounds u).2, (hbounds v).1]
  · rw [h1, mul_one]
    have hreal : (predecessorCount z u : ℝ) + 1 ≤ (predecessorCount z v : ℝ) := by
      exact_mod_cast predecessorCount_lt_of_arc hacyc h1
    linarith

/-- Completeness of MTZ ordering in `Fin (Fintype.card V)` rank form: on a finite vertex type `V`,
every binary subtour-free matrix is loopless and admits a rank map `r : V → Fin (Fintype.card V)`
whose real cast is an MTZ ordering for `z`. -/
theorem exists_fin_isMtzOrdered_of_isSubtourFree {V : Type*} [Fintype V] {z : V → V → ℝ}
    (hbin : ∀ u v, IsBinary (z u v)) (hsub : IsSubtourFree z) :
    (∀ u, z u u = 0) ∧
      ∃ r : V → Fin (Fintype.card V), IsMtzOrdered z (fun u ↦ ((r u).val : ℝ)) := by
  have hacyc : ∀ w, ¬ Relation.TransGen (fun a b ↦ z a b = 1) w w :=
    hsub.isAcyclic_arc (fun u v ↦ (hbin u v).nonneg)
  refine ⟨hsub.diag_eq_zero_of_isBinary hbin,
    ⟨fun u ↦ ⟨predecessorCount z u, predecessorCount_lt_card hacyc u⟩, ?_⟩⟩
  simpa using isMtzOrdered_predecessorCount hbin hacyc

/-- Completeness of MTZ ordering: on a finite vertex type `V`, every binary subtour-free matrix is
loopless and admits a real potential `s : V → ℝ` satisfying `IsMtzOrdered z s`. -/
theorem exists_isMtzOrdered_of_isSubtourFree {V : Type*} [Fintype V] {z : V → V → ℝ}
    (hbin : ∀ u v, IsBinary (z u v)) (hsub : IsSubtourFree z) :
    (∀ u, z u u = 0) ∧ ∃ s : V → ℝ, IsMtzOrdered z s := by
  obtain ⟨hdiag, r, hr⟩ := exists_fin_isMtzOrdered_of_isSubtourFree hbin hsub
  exact ⟨hdiag, fun u ↦ ((r u).val : ℝ), hr⟩

/-- Exact equivalence between DFJ subtour elimination and MTZ ordering under binary integrality
and unit out-degree bounds (`∀ u, ∑ v, z u v ≤ 1`). -/
theorem isSubtourFree_iff_exists_isMtzOrdered {V : Type*} [Fintype V] {z : V → V → ℝ}
    (hbin : ∀ u v, IsBinary (z u v)) (hout : ∀ u, ∑ v, z u v ≤ 1) :
    ((∀ u, z u u = 0) ∧ ∃ s : V → ℝ, IsMtzOrdered z s) ↔ IsSubtourFree z :=
  ⟨fun ⟨hdiag, _, hs⟩ ↦ hs.isSubtourFree hbin hdiag hout,
    fun hsub ↦ exists_isMtzOrdered_of_isSubtourFree hbin hsub⟩

/-- Exact equivalence between DFJ subtour elimination and MTZ ordering under binary integrality
and unit in-degree bounds (`∀ v, ∑ u, z u v ≤ 1`). -/
theorem isSubtourFree_iff_exists_isMtzOrdered_of_inDegree {V : Type*} [Fintype V] {z : V → V → ℝ}
    (hbin : ∀ u v, IsBinary (z u v)) (hin : ∀ v, ∑ u, z u v ≤ 1) :
    ((∀ u, z u u = 0) ∧ ∃ s : V → ℝ, IsMtzOrdered z s) ↔ IsSubtourFree z :=
  ⟨fun ⟨hdiag, _, hs⟩ ↦ hs.isSubtourFree_of_inDegree_le_one hbin hdiag hin,
    fun hsub ↦ exists_isMtzOrdered_of_isSubtourFree hbin hsub⟩

end Completeness

/-! ### Explicit chain-arc construction -/

section ChainConstruction

/-- Chain-arc adjacency predicate: `(u, v)` occurs as a consecutive pair in `L : List V`. -/
@[expose] def IsChainArc {V : Type*} (L : List V) (u v : V) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = u ∧ L[i + 1] = v

lemma isChainArc_def {V : Type*} (L : List V) (u v : V) :
    IsChainArc L u v = (∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = u ∧ L[i + 1] = v) := rfl

@[grind =]
lemma isChainArc_iff {V : Type*} {L : List V} {u v : V} :
    IsChainArc L u v ↔ ∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = u ∧ L[i + 1] = v := Iff.rfl

lemma IsChainArc.mem_left {V : Type*} {L : List V} {u v : V} (h : IsChainArc L u v) :
    u ∈ L := by
  obtain ⟨i, hi, rfl, _⟩ := h; exact List.getElem_mem (by omega)

lemma IsChainArc.mem_right {V : Type*} {L : List V} {u v : V} (h : IsChainArc L u v) :
    v ∈ L := by
  obtain ⟨i, hi, _, rfl⟩ := h; exact List.getElem_mem hi

lemma IsChainArc.not_self {V : Type*} {L : List V} (hL : L.Nodup) {u : V} :
    ¬ IsChainArc L u u := by
  rintro ⟨i, hi, hu, hv⟩
  have heq := (List.Nodup.getElem_inj_iff hL).mp (hu.trans hv.symm)
  omega

lemma IsChainArc.right_unique {V : Type*} {L : List V} (hL : L.Nodup) {u v₁ v₂ : V}
    (h1 : IsChainArc L u v₁) (h2 : IsChainArc L u v₂) : v₁ = v₂ := by
  obtain ⟨i₁, _, hu₁, hv₁⟩ := h1
  obtain ⟨i₂, _, hu₂, hv₂⟩ := h2
  have heq := (List.Nodup.getElem_inj_iff hL).mp (hu₁.trans hu₂.symm)
  subst heq; exact hv₁.symm.trans hv₂

lemma IsChainArc.left_unique {V : Type*} {L : List V} (hL : L.Nodup) {u₁ u₂ v : V}
    (h1 : IsChainArc L u₁ v) (h2 : IsChainArc L u₂ v) : u₁ = u₂ := by
  obtain ⟨i₁, _, hu₁, hv₁⟩ := h1
  obtain ⟨i₂, _, hu₂, hv₂⟩ := h2
  have heq := (List.Nodup.getElem_inj_iff hL).mp (hv₁.trans hv₂.symm)
  have hidx : i₁ = i₂ := by omega
  subst hidx; exact hu₁.symm.trans hu₂

/-- Binary chain-arc indicator matrix: `1` on consecutive pairs of `L` and `0` elsewhere. -/
@[expose] noncomputable def chainArc {V : Type*} (L : List V) (u v : V) : ℝ :=
  @ite ℝ (IsChainArc L u v) (Classical.propDecidable _) 1 0

lemma chainArc_def {V : Type*} (L : List V) (u v : V) :
    chainArc L u v = @ite ℝ (IsChainArc L u v) (Classical.propDecidable _) 1 0 := rfl

lemma isBinary_chainArc {V : Type*} (L : List V) (u v : V) : IsBinary (chainArc L u v) :=
  @isBinary_ite (IsChainArc L u v) (Classical.propDecidable _)

@[simp, grind =]
lemma chainArc_eq_one_iff {V : Type*} {L : List V} {u v : V} :
    chainArc L u v = 1 ↔ IsChainArc L u v := by
  rw [chainArc_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun ha ↦ (h ha).elim⟩

@[simp, grind =]
lemma chainArc_eq_zero_iff {V : Type*} {L : List V} {u v : V} :
    chainArc L u v = 0 ↔ ¬ IsChainArc L u v := by
  rw [chainArc_def]; split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hna ↦ (hna h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

lemma chainArc_self_eq_zero {V : Type*} {L : List V} (hL : L.Nodup) (u : V) :
    chainArc L u u = 0 :=
  chainArc_eq_zero_iff.mpr (IsChainArc.not_self hL)

/-- Canonical chain-order potential `chainOrder L u`: the `0`-based position of `u` in `L` if
`u ∈ L`, and `0` otherwise. -/
@[expose] noncomputable def chainOrder {V : Type*} (L : List V) (u : V) : ℝ :=
  @ite ℝ (u ∈ L) (Classical.propDecidable _)
    ((@List.idxOf V (@instBEqOfDecidableEq V (Classical.decEq V)) u L : ℕ) : ℝ) 0

lemma chainOrder_def {V : Type*} (L : List V) (u : V) :
    chainOrder L u =
      @ite ℝ (u ∈ L) (Classical.propDecidable _)
        ((@List.idxOf V (@instBEqOfDecidableEq V (Classical.decEq V)) u L : ℕ) : ℝ) 0 := rfl

@[grind =]
lemma chainOrder_apply {V : Type*} (L : List V) (u : V) :
    chainOrder L u =
      @ite ℝ (u ∈ L) (Classical.propDecidable _)
        ((@List.idxOf V (@instBEqOfDecidableEq V (Classical.decEq V)) u L : ℕ) : ℝ) 0 := rfl

private lemma idxOf_eq_of_nodup_getElem {V : Type*} (d : DecidableEq V) {L : List V}
    (hL : L.Nodup) {i : ℕ} (hi : i < L.length) :
    @List.idxOf V (@instBEqOfDecidableEq V d) L[i] L = i := by
  let _ := d; exact List.Nodup.idxOf_getElem hL i hi

private lemma idxOf_lt_length_of_mem {V : Type*} (d : DecidableEq V) {L : List V} {u : V}
    (hu : u ∈ L) : @List.idxOf V (@instBEqOfDecidableEq V d) u L < L.length := by
  let _ := d; exact List.idxOf_lt_length_iff.mpr hu

private lemma sum_indicator_le_one_of_unique {V : Type*} (S : Finset V) {P : V → Prop}
    (huniq : ∀ w₁ ∈ S, ∀ w₂ ∈ S, P w₁ → P w₂ → w₁ = w₂) :
    ∑ w ∈ S, (@ite ℝ (P w) (Classical.propDecidable _) 1 0) ≤ 1 := by
  classical
  by_cases hex : ∃ w ∈ S, P w
  · obtain ⟨w, hwS, hwP⟩ := hex
    rw [← Finset.add_sum_erase S (fun x ↦ @ite ℝ (P x) (Classical.propDecidable _) 1 0) hwS]
    have h1 : @ite ℝ (P w) (Classical.propDecidable _) 1 0 = 1 := by simp only [hwP, ↓reduceIte]
    have h0 : ∑ x ∈ S.erase w, @ite ℝ (P x) (Classical.propDecidable _) 1 0 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        split_ifs with hxP
        · exact absurd (huniq x (Finset.mem_of_mem_erase hx) w hwS hxP hwP)
            (Finset.ne_of_mem_erase hx)
        · rfl
    rw [h1, h0, add_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero fun x hx ↦ by split_ifs with hxP <;> [exact (hex x hx hxP).elim; rfl]]
    exact zero_le_one

/-- On a finite vertex type `V`, any duplicate-free list `L` yields `IsMtzOrdered` for
`(chainArc L, chainOrder L)`. -/
theorem isMtzOrdered_of_chain {V : Type*} [Fintype V] {L : List V} (hL : L.Nodup) :
    IsMtzOrdered (chainArc L) (chainOrder L) := by
  classical
  have hlen : L.length ≤ Fintype.card V := hL.length_le_card
  have hbounds : ∀ u : V,
      0 ≤ chainOrder L u ∧ chainOrder L u ≤ (Fintype.card V : ℝ) - 1 := by
    intro u
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [chainOrder_def]
    split_ifs with hu
    · refine ⟨Nat.cast_nonneg _, ?_⟩
      have hlt : @List.idxOf V (@instBEqOfDecidableEq V (Classical.decEq V)) u L <
          Fintype.card V :=
        lt_of_lt_of_le (idxOf_lt_length_of_mem (Classical.decEq V) hu) hlen
      have hle : (@List.idxOf V (@instBEqOfDecidableEq V (Classical.decEq V)) u L : ℝ) ≤
          ((Fintype.card V - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_pred_of_lt hlt
      rwa [Nat.cast_sub hpos, Nat.cast_one] at hle
    · refine ⟨le_rfl, ?_⟩
      have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hpos
      linarith
  refine ⟨fun u v _ ↦ ?_, hbounds⟩
  by_cases harc : IsChainArc L u v
  · rw [chainArc_eq_one_iff.mpr harc, mul_one]
    obtain ⟨i, hi, rfl, rfl⟩ := harc
    have huMem : L[i] ∈ L := List.getElem_mem (by omega)
    have hvMem : L[i + 1] ∈ L := List.getElem_mem hi
    have hidx₁ : @List.idxOf V (@instBEqOfDecidableEq V (Classical.decEq V)) L[i] L = i :=
      idxOf_eq_of_nodup_getElem (Classical.decEq V) hL (by omega)
    have hidx₂ : @List.idxOf V (@instBEqOfDecidableEq V (Classical.decEq V)) L[i + 1] L = i + 1 :=
      idxOf_eq_of_nodup_getElem (Classical.decEq V) hL hi
    simp only [chainOrder_apply, huMem, hvMem, ↓reduceIte, hidx₁, hidx₂]
    push_cast; linarith
  · rw [chainArc_eq_zero_iff.mpr harc, mul_zero, add_zero]
    linarith [(hbounds u).2, (hbounds v).1]

/-- Any duplicate-free chain `L` has out-degree at most `1` on finite `V`. -/
theorem sum_out_chainArc_le_one {V : Type*} [Fintype V] {L : List V} (hL : L.Nodup) (u : V) :
    ∑ v : V, chainArc L u v ≤ 1 :=
  sum_indicator_le_one_of_unique Finset.univ fun _ _ _ _ h1 h2 ↦ h1.right_unique hL h2

/-- Any duplicate-free chain `L` has in-degree at most `1` on finite `V`. -/
theorem sum_in_chainArc_le_one {V : Type*} [Fintype V] {L : List V} (hL : L.Nodup) (v : V) :
    ∑ u : V, chainArc L u v ≤ 1 :=
  sum_indicator_le_one_of_unique Finset.univ fun _ _ _ _ h1 h2 ↦ h1.left_unique hL h2

/-- On an arbitrary (possibly infinite) vertex type `V`, the chain-arc matrix `chainArc L` of any
duplicate-free list `L` satisfies DFJ subtour elimination (`IsSubtourFree (chainArc L)`). -/
theorem isSubtourFree_of_chain {V : Type*} {L : List V} (hL : L.Nodup) :
    IsSubtourFree (chainArc L) := by
  classical
  intro S hS
  have hrow : ∀ u : V, ∑ v ∈ S, chainArc L u v ≤ 1 := fun u ↦
    sum_indicator_le_one_of_unique S fun _ _ _ _ h1 h2 ↦ h1.right_unique hL h2
  let SL : Finset V := S.filter (fun u ↦ u ∈ L)
  by_cases hSL : SL.Nonempty
  · let idx : V → ℕ := fun u ↦ @List.idxOf V (@instBEqOfDecidableEq V (Classical.decEq V)) u L
    obtain ⟨u₀, hu₀SL, hu₀max⟩ := Finset.exists_max_image SL idx hSL
    have hu₀S : u₀ ∈ S := (Finset.mem_filter.mp hu₀SL).1
    have hu₀_zero : ∑ v ∈ S, chainArc L u₀ v = 0 := by
      refine Finset.sum_eq_zero fun v hvS ↦ chainArc_eq_zero_iff.mpr fun harc ↦ ?_
      have hmax := hu₀max v (Finset.mem_filter.mpr ⟨hvS, harc.mem_right⟩)
      obtain ⟨i, hi, rfl, rfl⟩ := harc
      have hidx₁ : idx L[i] = i := idxOf_eq_of_nodup_getElem (Classical.decEq V) hL (by omega)
      have hidx₂ : idx L[i + 1] = i + 1 := idxOf_eq_of_nodup_getElem (Classical.decEq V) hL hi
      omega
    rw [← Finset.add_sum_erase S (fun u ↦ ∑ v ∈ S, chainArc L u v) hu₀S, hu₀_zero, zero_add]
    calc ∑ u ∈ S.erase u₀, ∑ v ∈ S, chainArc L u v
        ≤ ∑ _u ∈ S.erase u₀, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hrow u
      _ = ((S.erase u₀).card : ℝ) := by simp
      _ = (S.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hu₀S, Nat.cast_sub (Finset.Nonempty.card_pos hS), Nat.cast_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSL
    have hzero : ∑ u ∈ S, ∑ v ∈ S, chainArc L u v = 0 := by
      refine Finset.sum_eq_zero fun u huS ↦ Finset.sum_eq_zero fun v _ ↦
        chainArc_eq_zero_iff.mpr fun harc ↦ ?_
      have huSL : u ∈ SL := Finset.mem_filter.mpr ⟨huS, harc.mem_left⟩
      rw [hSL] at huSL
      exact Finset.notMem_empty u huSL
    rw [hzero]
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hS
    linarith

end ChainConstruction

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 3`: the duplicate-free chain `[0, 1, 2]` induces a binary,
loopless, degree-bounded arc matrix satisfying both `IsMtzOrdered` and `IsSubtourFree` with no
directed cycles. -/
private theorem exists_fin_three_chain_mtz_witness :
    let L : List (Fin 3) := [0, 1, 2]
    (∀ u v, IsBinary (chainArc L u v)) ∧ (∀ u, chainArc L u u = 0) ∧
      (∀ u, ∑ v, chainArc L u v ≤ 1) ∧ (∀ v, ∑ u, chainArc L u v ≤ 1) ∧
      IsMtzOrdered (chainArc L) (chainOrder L) ∧ IsSubtourFree (chainArc L) ∧
      (∀ C : List (Fin 3), ¬ IsDirectedCycle (chainArc L) C) := by
  have hnd : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hmtz := isMtzOrdered_of_chain hnd
  have hdiag := chainArc_self_eq_zero hnd
  exact ⟨isBinary_chainArc _, hdiag, sum_out_chainArc_le_one hnd,
    sum_in_chainArc_le_one hnd, hmtz, isSubtourFree_of_chain hnd,
    fun C ↦ hmtz.no_directed_cycle hdiag C⟩

/-- Out-degree bound sharpness on `Fin 3`: the transitive tournament (`0 → 1, 0 → 2, 1 → 2`)
is binary, loopless, and MTZ-ordered by `s u = u.val`, yet violates `IsSubtourFree` on
`Finset.univ` (`3 > 3 - 1`) because vertex `0` has out-degree `2 > 1`. -/
private theorem exists_fin_three_transitiveTournament_witness :
    ∃ (z : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ),
      (∀ u v, IsBinary (z u v)) ∧ (∀ u, z u u = 0) ∧
      IsMtzOrdered z s ∧ ¬ IsSubtourFree z ∧ (∑ v, z 0 v = 2) := by
  let z : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u < v then 1 else 0
  let s : Fin 3 → ℝ := fun u ↦ (u.val : ℝ)
  refine ⟨z, s, fun u v ↦ isBinary_ite _, fun u ↦ by simp [z], ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v hne
    dsimp only [z, s]
    fin_cases u <;> fin_cases v <;> simp_all <;> norm_num
  · intro u; dsimp only [s]; fin_cases u <;> norm_num
  · intro hsub
    have hU := hsub Finset.univ Finset.univ_nonempty
    simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, z] at hU
    norm_num at hU
  · dsimp only [z]; rw [Fin.sum_univ_three]; norm_num

/-- Looplessness sharpness on `Fin 2`: a self-loop (`z 0 0 = 1`, `0` elsewhere) is binary,
satisfies both unit degree bounds `≤ 1` and the off-diagonal MTZ constraints with `s ≡ 0`, yet
exhibits the length-`1` directed cycle `[0]` and violates `IsSubtourFree` on `{0}`. -/
private theorem exists_fin_two_selfLoop_witness :
    ∃ (z : Fin 2 → Fin 2 → ℝ) (s : Fin 2 → ℝ),
      (∀ u v, IsBinary (z u v)) ∧ (∀ u, ∑ v, z u v ≤ 1) ∧ (∀ v, ∑ u, z u v ≤ 1) ∧
      IsMtzOrdered z s ∧ IsSimpleDirectedCycle z [0] ∧ ¬ IsSubtourFree z := by
  let z : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 0 then 1 else 0
  let s : Fin 2 → ℝ := fun _ ↦ 0
  have hcyc : IsSimpleDirectedCycle z [0] := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i; simp [z]
  refine ⟨z, s, fun u v ↦ isBinary_ite _, ?_, ?_, ⟨?_, ?_⟩, hcyc, ?_⟩
  · intro u; fin_cases u <;> simp [z]
  · intro v; fin_cases v <;> simp [z]
  · intro u v hne; dsimp only [z, s]; fin_cases u <;> fin_cases v <;> simp_all
  · intro u; norm_num [s]
  · intro hsub; have h0 := hsub {0} (Finset.singleton_nonempty 0); simp [z] at h0

/-- Disjoint `2`-cycle witness on `Fin 2` (`0 ↔ 1`): binary, loopless, tight unit out- and
in-degrees (`= 1`), yet forms a simple directed `2`-cycle `[0, 1]`, admits no MTZ ordering, and
violates `IsSubtourFree`. -/
private theorem exists_fin_two_twoCycle_witness :
    ∃ z : Fin 2 → Fin 2 → ℝ,
      (∀ u v, IsBinary (z u v)) ∧ (∀ u, z u u = 0) ∧
      (∀ u, ∑ v, z u v = 1) ∧ (∀ v, ∑ u, z u v = 1) ∧
      IsSimpleDirectedCycle z [0, 1] ∧ (¬ ∃ s, IsMtzOrdered z s) ∧ ¬ IsSubtourFree z := by
  let z : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u ≠ v then 1 else 0
  have hcyc : IsSimpleDirectedCycle z [0, 1] := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i <;> simp [z]
  refine ⟨z, fun u v ↦ isBinary_ite _, fun u ↦ by simp [z], ?_, ?_, hcyc, ?_, ?_⟩
  · intro u; fin_cases u <;> simp [Fin.sum_univ_two, z]
  · intro v; fin_cases v <;> simp [Fin.sum_univ_two, z]
  · rintro ⟨s, hs⟩; exact hs.no_simpleDirectedCycle_of_two_le (by decide) hcyc
  · intro hsub; exact hsub.no_directed_cycle (fun u v ↦ (isBinary_ite (u ≠ v)).nonneg) [0, 1] hcyc.2

/-- Fractional LP-relaxation sharpness on `Fin 3`: setting `z 0 1 = z 1 0 = 2 / 3` (`0` elsewhere)
satisfies `0 ≤ z u v ≤ 1`, looplessness, row/column sums `≤ 1`, and `IsMtzOrdered z (fun _ ↦ 0)`,
yet violates `IsSubtourFree` on `{0, 1}` (`4 / 3 > 1`). -/
private theorem exists_fin_three_fractional_mtz_witness :
    ∃ (z : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ),
      (∀ u v, 0 ≤ z u v ∧ z u v ≤ 1) ∧ (∀ u, z u u = 0) ∧
      (∀ u, ∑ v, z u v ≤ 1) ∧ (∀ v, ∑ u, z u v ≤ 1) ∧
      IsMtzOrdered z s ∧ ¬ IsSubtourFree z := by
  let z : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2 / 3 else 0
  let s : Fin 3 → ℝ := fun _ ↦ 0
  refine ⟨z, s, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro u v; dsimp only [z]; split_ifs <;> norm_num
  · intro u; fin_cases u <;> simp [z]
  · intro u; fin_cases u <;> simp [z] <;> norm_num
  · intro v; fin_cases v <;> simp [z] <;> norm_num
  · intro u v _; dsimp only [z, s]; split_ifs <;> norm_num
  · intro u; norm_num [s]
  · intro hsub
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hS := hsub {0, 1} (Finset.insert_nonempty 0 {1})
    rw [Finset.card_pair h01, Finset.sum_pair h01] at hS
    simp only [Finset.sum_pair h01, z] at hS
    norm_num at hS

end Witnesses

end PaperLib.Optimization
