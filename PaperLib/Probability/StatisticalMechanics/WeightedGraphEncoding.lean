module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Computability.Complexity.RealRAM.Randomized

/-!
# Weighted-Graph Real-RAM Encoding and Empty-Graph Partition Program

This module defines the canonical structured randomized Real-RAM memory encoding of a
vertex-weighted finite simple graph `(G, w)` with accuracy parameter `ε`, together with the
deterministic counted-loop program computing the edgeless-graph hard-core partition function
`∏ i : Fin n, (1 + w i)`.

## Main declarations

- **Weighted-graph memory encoding**:
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_def`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_imem_zero`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_rmem_zero`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_randIdx`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_steps`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_rarr_zero`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_rarr_zero_fin`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_iarr_zero`,
  `PaperLib.Probability.StatisticalMechanics.encodeWeightedGraph_iarr_zero_fin`.
- **Empty-graph partition-function program**:
  `PaperLib.Probability.StatisticalMechanics.emptyGraphPartitionProg`,
  `PaperLib.Probability.StatisticalMechanics.emptyGraphPartitionProg_def`,
  `PaperLib.Probability.StatisticalMechanics.emptyGraphPartitionProg_isDeterministic`,
  `PaperLib.Probability.StatisticalMechanics.execStmt_emptyGraphPartitionProg`,
  `PaperLib.Probability.StatisticalMechanics.isRandMulApprox_emptyGraphPartitionProg`.

## References

- D. Weitz, *Counting independent sets up to the tree threshold*, in Proceedings of the
  Thirty-Eighth Annual ACM Symposium on Theory of Computing (STOC), ACM, 2006
  (doi:10.1145/1132516.1132538).
- M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomized Algorithms and Probabilistic
  Analysis*, Cambridge University Press, 2005 (doi:10.1017/CBO9780511813603).
- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., Walter de Gruyter, 2011
  (doi:10.1515/9783110250329).

## Axioms

All results in this module are proved under standard Lean axioms.
-/

open MeasureTheory PaperLib.Computability.Complexity.RealRAM
open scoped NNReal

public section

namespace PaperLib.Probability.StatisticalMechanics

/-! ### Section 1: Canonical Weighted-Graph Memory Encoding -/

section GraphEncoding
variable (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ)

/-- Canonical Real-RAM memory encoding of a vertex-weighted finite simple graph `(G, w)` with
accuracy parameter `ε`: `imem 0 = n`, `rmem 0 = ε`, `rarr 0 i = w i` for `0 ≤ i < n`, and
`iarr 0 (u * n + v) = 1` iff `G.Adj u v`. -/
def encodeWeightedGraph : RandMem :=
  RandMem.init
    (fun k ↦ if k = 0 then (n : ℤ) else 0)
    (fun k ↦ if k = 0 then ε else 0)
    (fun a k ↦ if a = 0 then
        if h : 0 ≤ k ∧ k.toNat < n * n then
          if G.Adj ⟨k.toNat / n, Nat.div_lt_of_lt_mul h.right⟩
              ⟨k.toNat % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left
                (Nat.lt_of_le_of_lt (Nat.zero_le _) h.right))⟩
          then 1 else 0
        else 0
      else 0)
    (fun a i ↦ if a = 0 then
        if h : 0 ≤ i ∧ i.toNat < n then (w ⟨i.toNat, h.right⟩ : ℝ) else 0
      else 0)

/-- Definitional expansion of `encodeWeightedGraph`. -/
theorem encodeWeightedGraph_def :
    encodeWeightedGraph n G w ε =
      RandMem.init
        (fun k ↦ if k = 0 then (n : ℤ) else 0)
        (fun k ↦ if k = 0 then ε else 0)
        (fun a k ↦ if a = 0 then
            if h : 0 ≤ k ∧ k.toNat < n * n then
              if G.Adj ⟨k.toNat / n, Nat.div_lt_of_lt_mul h.right⟩
                  ⟨k.toNat % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left
                    (Nat.lt_of_le_of_lt (Nat.zero_le _) h.right))⟩
              then 1 else 0
            else 0
          else 0)
        (fun a i ↦ if a = 0 then
            if h : 0 ≤ i ∧ i.toNat < n then (w ⟨i.toNat, h.right⟩ : ℝ) else 0
          else 0) := by rfl

@[simp] theorem encodeWeightedGraph_imem_zero :
    (encodeWeightedGraph n G w ε).imem 0 = (n : ℤ) := by simp [encodeWeightedGraph_def]

@[simp] theorem encodeWeightedGraph_rmem_zero :
    (encodeWeightedGraph n G w ε).rmem 0 = ε := by simp [encodeWeightedGraph_def]

@[simp] theorem encodeWeightedGraph_randIdx :
    (encodeWeightedGraph n G w ε).randIdx = 0 := by simp [encodeWeightedGraph_def]

@[simp] theorem encodeWeightedGraph_steps :
    (encodeWeightedGraph n G w ε).steps = 0 := by simp [encodeWeightedGraph_def]

@[simp] theorem encodeWeightedGraph_rarr_zero (i : ℤ) :
    (encodeWeightedGraph n G w ε).rarr 0 i =
      if h : 0 ≤ i ∧ i.toNat < n then (w ⟨i.toNat, h.right⟩ : ℝ) else 0 := by
  simp [encodeWeightedGraph_def]

/-- Real array `0` at vertex index `(i : ℤ)` holds the vertex weight `(w i : ℝ)`. -/
theorem encodeWeightedGraph_rarr_zero_fin (i : Fin n) :
    (encodeWeightedGraph n G w ε).rarr 0 (i : ℤ) = (w i : ℝ) := by
  simp [encodeWeightedGraph_rarr_zero, i.isLt]

@[simp] theorem encodeWeightedGraph_iarr_zero (k : ℤ) :
    (encodeWeightedGraph n G w ε).iarr 0 k =
      if h : 0 ≤ k ∧ k.toNat < n * n then
        if G.Adj ⟨k.toNat / n, Nat.div_lt_of_lt_mul h.right⟩
            ⟨k.toNat % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left
              (Nat.lt_of_le_of_lt (Nat.zero_le _) h.right))⟩
        then 1 else 0
      else 0 := by simp [encodeWeightedGraph_def]

/-- Integer array `0` at flattened index `u * n + v` holds `1` if `G.Adj u v` and `0` otherwise. -/
theorem encodeWeightedGraph_iarr_zero_fin (u v : Fin n) :
    (encodeWeightedGraph n G w ε).iarr 0 ((u : ℤ) * (n : ℤ) + (v : ℤ)) =
      if G.Adj u v then 1 else 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hnn : 0 ≤ (u : ℤ) * (n : ℤ) + (v : ℤ) := by positivity
  have htoNat : ((u : ℤ) * (n : ℤ) + (v : ℤ)).toNat = u.1 * n + v.1 := by
    have hcast : ((u : ℤ) * (n : ℤ) + (v : ℤ)) = ((u.1 * n + v.1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.toNat_natCast]
  have hlt : u.1 * n + v.1 < n * n := by
    calc u.1 * n + v.1 < u.1 * n + n := Nat.add_lt_add_left v.isLt _
      _ = (u.1 + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n u.isLt
  have hdiv : (u.1 * n + v.1) / n = u.1 := by
    rw [mul_comm u.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, add_zero]
  have hmod : (u.1 * n + v.1) % n = v.1 := by
    rw [mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have hcond : 0 ≤ (u : ℤ) * (n : ℤ) + (v : ℤ) ∧
      ((u : ℤ) * (n : ℤ) + (v : ℤ)).toNat < n * n := ⟨hnn, by rwa [htoNat]⟩
  rw [encodeWeightedGraph_iarr_zero, dite_eq_left_of_eq_true (eq_true hcond)]
  have hu : (⟨((u : ℤ) * (n : ℤ) + (v : ℤ)).toNat / n,
      Nat.div_lt_of_lt_mul hcond.2⟩ : Fin n) = u := Fin.ext (by simp [htoNat, hdiv])
  have hv : (⟨((u : ℤ) * (n : ℤ) + (v : ℤ)).toNat % n,
      Nat.mod_lt _ (Nat.pos_of_mul_pos_left
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hcond.2))⟩ : Fin n) = v :=
    Fin.ext (by simp [htoNat, hmod])
  rw [hu, hv]

end GraphEncoding

/-! ### Section 2: Deterministic Empty-Graph Partition-Function Program -/

/-- Deterministic program computing `∏ i : Fin n, (1 + w i)` into `rmem 0` from
`encodeWeightedGraph n G w ε`. -/
def emptyGraphPartitionProg : RandStmt :=
  .seq (.setR 0 (.qConst 1))
    (.forLoop 1 (.var 0)
      (.setR 0 (.mul (.var 0) (.add (.qConst 1) (.arr 0 (.var 1))))))

/-- Definitional expansion of `emptyGraphPartitionProg`. -/
theorem emptyGraphPartitionProg_def :
    emptyGraphPartitionProg =
      .seq (.setR 0 (.qConst 1))
        (.forLoop 1 (.var 0)
          (.setR 0 (.mul (.var 0) (.add (.qConst 1) (.arr 0 (.var 1)))))) := by rfl

/-- `emptyGraphPartitionProg` is deterministic. -/
theorem emptyGraphPartitionProg_isDeterministic : emptyGraphPartitionProg.IsDeterministic := by
  simp [emptyGraphPartitionProg_def]

private theorem execForLoop_emptyGraphPartition (m : RandMem) (ω : ℕ → ℝ) (k : ℕ) :
    (execForLoop (fun m' ↦ execStmt
        (.setR 0 (.mul (.var 0) (.add (.qConst 1) (.arr 0 (.var 1))))) m' ω) 1 k 0 m).rmem 0 =
      m.rmem 0 * ∏ i ∈ Finset.range k, (1 + m.rarr 0 (i : ℤ)) ∧
    (execForLoop (fun m' ↦ execStmt
        (.setR 0 (.mul (.var 0) (.add (.qConst 1) (.arr 0 (.var 1))))) m' ω) 1 k 0 m).rarr =
      m.rarr ∧
    (execForLoop (fun m' ↦ execStmt
        (.setR 0 (.mul (.var 0) (.add (.qConst 1) (.arr 0 (.var 1))))) m' ω) 1 k 0 m).steps =
      m.steps + 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hrmem, hrarr, hsteps⟩
    rw [execForLoop_succ_right]
    dsimp only
    rw [execStmt_setR]
    simp only [evalReal_mul, evalReal_var, evalReal_add, evalReal_qConst, evalReal_arr,
      evalInt_var, Function.update_self, Rat.cast_one]
    exact ⟨by rw [hrmem, hrarr, Finset.prod_range_succ, mul_assoc], hrarr, by omega⟩

/-- On any weighted graph encoding, `emptyGraphPartitionProg` computes `∏ i : Fin n, (1 + w i)`
into `rmem 0` in at most `4 * n + 5` steps (exact cost `2 * n + 2`). -/
theorem execStmt_emptyGraphPartitionProg (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ≥0) (ε : ℝ) (ω : ℕ → ℝ) :
    (execStmt emptyGraphPartitionProg (encodeWeightedGraph n G w ε) ω).rmem 0 =
      ∏ i : Fin n, (1 + (w i : ℝ)) ∧
    (execStmt emptyGraphPartitionProg (encodeWeightedGraph n G w ε) ω).steps ≤ 4 * n + 5 := by
  rw [emptyGraphPartitionProg_def, execStmt_seq, execStmt_setR, execStmt_forLoop]
  simp only [evalReal_qConst, Rat.cast_one, evalInt_var, encodeWeightedGraph_imem_zero,
    Int.toNat_natCast]
  have hloop := execForLoop_emptyGraphPartition
    { { encodeWeightedGraph n G w ε with
          rmem := Function.update (encodeWeightedGraph n G w ε).rmem 0 1,
          steps := (encodeWeightedGraph n G w ε).steps + 1 } with
        steps := (encodeWeightedGraph n G w ε).steps + 1 + 1 } ω n
  rcases hloop with ⟨hrmem, _, hsteps⟩
  refine ⟨?_, ?_⟩
  · rw [hrmem]
    simp only [Function.update_self, one_mul]
    rw [← Fin.prod_univ_eq_prod_range
      (fun i : ℕ ↦ 1 + (encodeWeightedGraph n G w ε).rarr 0 (i : ℤ)) n]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    simp
  · rw [hsteps]
    dsimp only
    rw [encodeWeightedGraph_steps]
    omega

/-- `emptyGraphPartitionProg` gives a randomized `ε`-multiplicative approximation to
`∏ i : Fin n, (1 + w i)` for every `ε ≥ 0`. -/
theorem isRandMulApprox_emptyGraphPartitionProg (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsRandMulApprox unifStreamMeasure ε (∏ i : Fin n, (1 + (w i : ℝ)))
      (fun ω ↦ (execStmt emptyGraphPartitionProg (encodeWeightedGraph n G w ε) ω).rmem 0) := by
  refine IsRandMulApprox.of_deterministic unifStreamMeasure (fun ω ↦ ?_)
  rw [(execStmt_emptyGraphPartitionProg n G w ε ω).1]
  exact IsMulApprox.refl hε (Finset.prod_nonneg (fun i _ ↦ by positivity))

end PaperLib.Probability.StatisticalMechanics

end
