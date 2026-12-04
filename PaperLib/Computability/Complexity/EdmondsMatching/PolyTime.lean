module

public import PaperLib.Computability.Complexity.MaxWeightMatching
public import PaperLib.Computability.Complexity.EdmondsMatching.Correctness
public import PaperLib.Computability.Complexity.EdmondsMatching.StepPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Edmonds' Maximum Weight Matching Algorithm: Polynomial-Time Decision Procedure

This module combines the optimality proof in `EdmondsMatching.Correctness` with the single-step
polynomial-time certificates in `EdmondsMatching.StepPolyTime` and the standard doubling +
denominator-clearing reduction from general simple weighted graphs (possibly non-perfect matchings
with arbitrary nonnegative rational weights) to scaled complete graphs `K_{2n}`, proving
unconditionally under standard Lean axioms that `MaxWeightMatching ∈ P encMaxWeightMatching`.

## Main definitions

* `PaperLib.Complexity.Edmonds.decideMaxWeightMatching`: polynomial-time Boolean decider for
  `PaperLib.Complexity.MaxWeightMatching`.

## Main results

* `PaperLib.Complexity.Edmonds.computableInPolyTime_decideMaxWeightMatching`:
  `decideMaxWeightMatching` is computable in polynomial time under `encMaxWeightMatching`.
* `PaperLib.Complexity.Edmonds.decideMaxWeightMatching_eq_true_iff`:
  `decideMaxWeightMatching x = true ↔ x ∈ MaxWeightMatching`.
* `PaperLib.Complexity.Edmonds.edmonds_maxWeightMatching_mem_P_proof`:
  `MaxWeightMatching ∈ P encMaxWeightMatching` under standard Lean axioms.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
-/

public section

namespace PaperLib.Complexity.Edmonds

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable well-formedness check -/

private def mwmWellFormedBool (x : MaxWeightMatchingInstance) : Bool :=
  (x.edges.all fun e =>
    decide (e.u < x.numVertices) && decide (e.v < x.numVertices) &&
      decide (e.u ≠ e.v) && decide (0 ≤ e.weight)) &&
    decide (x.edges.map WeightedEdge.pairKey).Nodup

private theorem mwmWellFormedBool_iff (x : MaxWeightMatchingInstance) :
    mwmWellFormedBool x = true ↔ x.IsWellFormed := by
  simp only [mwmWellFormedBool, MaxWeightMatchingInstance.isWellFormed_iff, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, and_assoc]

private theorem computableInPolyTime_mwmWellFormedBool :
    ComputableInPolyTime mwmWellFormedBool encMaxWeightMatching encBool := by
  have hn : ComputableInPolyTime (fun x : MaxWeightMatchingInstance => x.numVertices)
      encMaxWeightMatching encNat :=
    unary_to_binary.comp (encMaxWeightMatching_numVertices_polyTime id')
  have hstep : ComputableInPolyTime
      (fun p : ℕ × WeightedEdge =>
        decide (p.2.u < p.1) && decide (p.2.v < p.1) &&
          decide (p.2.u ≠ p.2.v) && decide (0 ≤ p.2.weight))
      (encPair encNat encWeightedEdge) encBool := by fun_prop
  have hall : ComputableInPolyTime
      (fun x : MaxWeightMatchingInstance => x.edges.all fun e =>
        decide (e.u < x.numVertices) && decide (e.v < x.numVertices) &&
          decide (e.u ≠ e.v) && decide (0 ≤ e.weight))
      encMaxWeightMatching encBool :=
    allWith hstep hn (encMaxWeightMatching_edges_polyTime id')
  have hkeys : ComputableInPolyTime
      (fun x : MaxWeightMatchingInstance => x.edges.map WeightedEdge.pairKey)
      encMaxWeightMatching (encList encNatPair) := by
    have hk : ComputableInPolyTime WeightedEdge.pairKey encWeightedEdge encNatPair := by
      have hite : ComputableInPolyTime
          (fun e : WeightedEdge =>
            if decide (e.u ≤ e.v) then (e.u, e.v) else (e.v, e.u))
          encWeightedEdge encNatPair := by fun_prop
      exact hite.of_enc_eq fun e => by
        congr 1; simp_rw [WeightedEdge.pairKey_eq]; split_ifs with h
        · rw [decide_eq_true_eq] at h; rw [min_eq_left h, max_eq_right h]
        · rw [decide_eq_true_eq] at h
          rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    exact (map hk).comp (encMaxWeightMatching_edges_polyTime id')
  have hnd : ComputableInPolyTime
      (fun x : MaxWeightMatchingInstance => decide (x.edges.map WeightedEdge.pairKey).Nodup)
      encMaxWeightMatching encBool :=
    decide_nodup hkeys
  unfold mwmWellFormedBool
  fun_prop

/-! ### Denominator clearing and doubled complete-graph reduction -/

private def commonDenomInt (x : MaxWeightMatchingInstance) : ℤ :=
  ((x.threshold.den : ℤ) :: x.edges.map fun e => (e.weight.den : ℤ)).prod

private def commonDenomNat (x : MaxWeightMatchingInstance) : ℕ :=
  (commonDenomInt x).toNat

private def scaleRatInt (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D / q.den : ℕ) : ℤ)

private def doublingScale (n : ℕ) : ℤ :=
  ((2 ^ (3 * (2 * n) * (2 * n) + 1) : ℕ) : ℤ)

private def edgeLookupWeight (edges : List WeightedEdge) (D : ℕ) (scale : ℤ) (a b : ℕ) : ℤ :=
  (edges.find? fun e => (e.u == a && e.v == b) || (e.u == b && e.v == a)).elim 0 fun e =>
    scale * scaleRatInt D e.weight

private def doubledWeightMatrix (x : MaxWeightMatchingInstance) : List ℤ :=
  let n := x.numVertices
  let N := 2 * n
  let D := commonDenomNat x
  let scale := doublingScale n
  (List.range N).flatMap fun u => (List.range N).map fun v =>
    if u < n && v < n && u != v then
      edgeLookupWeight x.edges D scale u v
    else if n ≤ u && n ≤ v && u != v then
      edgeLookupWeight x.edges D scale (u - n) (v - n)
    else 0

private def edmondsIterCount (x : MaxWeightMatchingInstance) : ℕ :=
  if mwmWellFormedBool x && decide (0 < x.numVertices) then
    3 * (2 * x.numVertices) * (2 * x.numVertices)
  else 0

private def edmondsRunGuarded (x : MaxWeightMatchingInstance) : EdmondsState :=
  let N := 2 * x.numVertices
  let W := doubledWeightMatrix x
  (edmondsStep N W)^[edmondsIterCount x] (edmondsInit N W)

/-- Executable polynomial-time Boolean decider for `PaperLib.Complexity.MaxWeightMatching`. -/
def decideMaxWeightMatching (x : MaxWeightMatchingInstance) : Bool :=
  if !mwmWellFormedBool x then
    false
  else if x.numVertices == 0 then
    decide (x.threshold ≤ 0)
  else
    let n := x.numVertices
    let N := 2 * n
    let D := commonDenomNat x
    let scale := doublingScale n
    let W := doubledWeightMatrix x
    let st := edmondsRunGuarded x
    decide (2 * scale * scaleRatInt D x.threshold ≤ matchingTotalWeight N W st.matching)

/-! ### Arithmetic properties of denominator clearing and `doubledWeightMatrix` -/

private theorem prod_pos_of_pos {l : List ℤ} (h : ∀ z ∈ l, 0 < z) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_pos (h a List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem dvd_prod_of_mem {l : List ℤ} {a : ℤ} (ha : a ∈ l) : a ∣ l.prod := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact dvd_mul_right a xs.prod
    · exact dvd_mul_of_dvd_right (ih hxs) x

private theorem commonDenomNat_pos (x : MaxWeightMatchingInstance) :
    0 < commonDenomNat x ∧ (commonDenomNat x : ℤ) = commonDenomInt x := by
  have hpos : 0 < commonDenomInt x := by
    unfold commonDenomInt
    refine prod_pos_of_pos fun z hz => ?_
    rcases List.mem_cons.mp hz with rfl | hm
    · exact_mod_cast x.threshold.den_pos
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hm
      exact_mod_cast e.weight.den_pos
  have heq : (commonDenomNat x : ℤ) = commonDenomInt x := Int.toNat_of_nonneg (le_of_lt hpos)
  exact ⟨by omega, heq⟩

private theorem den_dvd_commonDenomNat_threshold (x : MaxWeightMatchingInstance) :
    x.threshold.den ∣ commonDenomNat x := by
  have hd : (x.threshold.den : ℤ) ∣ commonDenomInt x :=
    dvd_prod_of_mem List.mem_cons_self
  rw [← (commonDenomNat_pos x).2] at hd
  exact Int.natCast_dvd_natCast.mp hd

private theorem den_dvd_commonDenomNat_edge (x : MaxWeightMatchingInstance) {e : WeightedEdge}
    (he : e ∈ x.edges) : e.weight.den ∣ commonDenomNat x := by
  have hd : (e.weight.den : ℤ) ∣ commonDenomInt x :=
    dvd_prod_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  rw [← (commonDenomNat_pos x).2] at hd
  exact Int.natCast_dvd_natCast.mp hd

private theorem scaleRatInt_cast {D : ℕ} {q : ℚ} (hd : q.den ∣ D) :
    (scaleRatInt D q : ℚ) = q * (D : ℚ) := by
  unfold scaleRatInt
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdiv : ((D / q.den : ℕ) : ℚ) = (D : ℚ) / (q.den : ℚ) := Nat.cast_div hd hqden
  rw [Int.cast_mul, Int.cast_natCast, hdiv]
  conv_rhs => rw [← Rat.num_div_den q]
  ring

private theorem scaleRatInt_nonneg {D : ℕ} {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ scaleRatInt D q := by
  unfold scaleRatInt
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  exact mul_nonneg hnum (Int.natCast_nonneg _)

private theorem doubledWeightMatrix_length (x : MaxWeightMatchingInstance) :
    (doubledWeightMatrix x).length = (2 * x.numVertices) * (2 * x.numVertices) := by
  unfold doubledWeightMatrix
  simp only [List.length_flatMap, List.length_map, List.length_range]
  have h : ((List.range (2 * x.numVertices)).map fun _ => 2 * x.numVertices).sum =
      (2 * x.numVertices) * (2 * x.numVertices) := by
    simp
  exact h

private theorem wGet_doubledWeightMatrix (x : MaxWeightMatchingInstance) {u v : ℕ}
    (hu : u < 2 * x.numVertices) (hv : v < 2 * x.numVertices) :
    let n := x.numVertices
    let N := 2 * n
    let D := commonDenomNat x
    let scale := doublingScale n
    wGet N (doubledWeightMatrix x) u v =
      if u < n && v < n && u != v then edgeLookupWeight x.edges D scale u v
      else if n ≤ u && n ≤ v && u != v then edgeLookupWeight x.edges D scale (u - n) (v - n)
      else 0 := by
  dsimp only
  set n := x.numVertices with hn_def
  set N := 2 * n
  set D := commonDenomNat x
  set scale := doublingScale n
  let f : ℕ → ℕ → ℤ := fun a b =>
    if a < n && b < n && a != b then edgeLookupWeight x.edges D scale a b
    else if n ≤ a && n ≤ b && a != b then edgeLookupWeight x.edges D scale (a - n) (b - n)
    else 0
  have hflat : ∀ (k : ℕ) (a b : ℕ), a < k → b < N →
      (((List.range k).flatMap fun i => (List.range N).map fun j => f i j).getD (a * N + b) 0) =
        f a b := by
    intro k
    induction k with
    | zero => intro _ _ ha; omega
    | succ k' ih =>
      intro a b ha hb
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen1 : ((List.range k').flatMap fun i => (List.range N).map fun j => f i j).length =
          k' * N := by
        simp only [List.length_flatMap, List.length_map, List.length_range]
        simp
      by_cases hak : a < k'
      · have hidx : a * N + b < k' * N := by
          have : a * N + b < (a + 1) * N := by nlinarith
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right N (by omega))
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        exact ih a b hak hb
      · have haeq : a = k' := by omega
        subst haeq
        have hlt_tot : a * N + b <
            (((List.range a).flatMap fun i => (List.range N).map fun j => f i j) ++
              (List.range N).map fun j => f a j).length := by
          rw [List.length_append, hlen1, List.length_map, List.length_range]; omega
        rw [List.getD_eq_getElem _ _ hlt_tot, List.getElem_append_right (by omega)]
        simp only [hlen1, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
  exact hflat N u v hu hv

private theorem edgeLookupWeight_comm {x : MaxWeightMatchingInstance} (a b : ℕ) :
    edgeLookupWeight x.edges (commonDenomNat x) (doublingScale x.numVertices) a b =
      edgeLookupWeight x.edges (commonDenomNat x) (doublingScale x.numVertices) b a := by
  unfold edgeLookupWeight
  have hpred : (fun e : WeightedEdge => (e.u == a && e.v == b) || (e.u == b && e.v == a)) =
      (fun e : WeightedEdge => (e.u == b && e.v == a) || (e.u == a && e.v == b)) := by
    funext e; exact Bool.or_comm _ _
  rw [hpred]

private theorem edgeLookupWeight_eq_of_mem {x : MaxWeightMatchingInstance} (hwf : x.IsWellFormed)
    {e : WeightedEdge} (he : e ∈ x.edges) {a b : ℕ}
    (hab : (e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a)) :
    edgeLookupWeight x.edges (commonDenomNat x) (doublingScale x.numVertices) a b =
      doublingScale x.numVertices * scaleRatInt (commonDenomNat x) e.weight := by
  unfold edgeLookupWeight
  have hmatch : ((e.u == a && e.v == b) || (e.u == b && e.v == a)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; exact hab
  cases hf : x.edges.find? fun e' => (e'.u == a && e'.v == b) || (e'.u == b && e'.v == a) with
  | none =>
    have := List.find?_eq_none.mp hf e he
    exact absurd hmatch this
  | some e' =>
    have he'm := List.mem_of_find?_eq_some hf
    have he'p := List.find?_some hf
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he'p
    have hpk : e'.pairKey = e.pairKey := by
      simp_rw [WeightedEdge.pairKey_eq]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases he'p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, min_comm, max_comm]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hij : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hwf.2)
      (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using hpk))
    subst hij
    rfl

private theorem doubledWeightMatrix_valid {x : MaxWeightMatchingInstance} (hwf : x.IsWellFormed)
    (hn : 0 < x.numVertices) :
    ValidWeightMatrix (2 * x.numVertices) (doubledWeightMatrix x)
      (3 * (2 * x.numVertices) * (2 * x.numVertices) + 1) := by
  set n := x.numVertices with hn_def
  set N := 2 * n
  set T := 3 * N * N + 1
  refine ⟨by omega, by omega, doubledWeightMatrix_length x, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    rw [wGet_doubledWeightMatrix x hu hv, wGet_doubledWeightMatrix x hv hu, ← hn_def]
    by_cases h1 : u < n ∧ v < n ∧ u ≠ v
    · have ha : (decide (u < n) && decide (v < n) && (u != v)) = true := by
        simp [h1.1, h1.2.1, h1.2.2]
      have hb : (decide (v < n) && decide (u < n) && (v != u)) = true := by
        simp [h1.1, h1.2.1, h1.2.2.symm]
      simp only [ha, hb, ↓reduceIte]
      exact edgeLookupWeight_comm u v
    · have ha : (decide (u < n) && decide (v < n) && (u != v)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
        by_contra h; push Not at h; exact h1 ⟨h.1.1, h.1.2, h.2⟩
      have hb : (decide (v < n) && decide (u < n) && (v != u)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
        by_contra h; push Not at h; exact h1 ⟨h.1.2, h.1.1, h.2.symm⟩
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : n ≤ u ∧ n ≤ v ∧ u ≠ v
      · have ha2 : (decide (n ≤ u) && decide (n ≤ v) && (u != v)) = true := by
          simp [h2.1, h2.2.1, h2.2.2]
        have hb2 : (decide (n ≤ v) && decide (n ≤ u) && (v != u)) = true := by
          simp [h2.1, h2.2.1, h2.2.2.symm]
        simp only [ha2, hb2, ↓reduceIte]
        exact edgeLookupWeight_comm (u - n) (v - n)
      · have ha2 : (decide (n ≤ u) && decide (n ≤ v) && (u != v)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
          by_contra h; push Not at h; exact h2 ⟨h.1.1, h.1.2, h.2⟩
        have hb2 : (decide (n ≤ v) && decide (n ≤ u) && (v != u)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
          by_contra h; push Not at h; exact h2 ⟨h.1.2, h.1.1, h.2.symm⟩
        simp only [ha2, hb2, Bool.false_eq_true, ↓reduceIte]
  · intro u hu
    rw [wGet_doubledWeightMatrix x hu hu]
    simp
  · intro u hu v hv
    rw [wGet_doubledWeightMatrix x hu hv]
    have hlookup_nn : ∀ a b,
        0 ≤ edgeLookupWeight x.edges (commonDenomNat x) (doublingScale n) a b :=
      fun a b => by
        unfold edgeLookupWeight
        cases hf : x.edges.find? fun e => (e.u == a && e.v == b) || (e.u == b && e.v == a) with
        | none => simp
        | some e =>
          simp only [Option.elim_some]
          exact mul_nonneg (Int.natCast_nonneg _)
            (scaleRatInt_nonneg (hwf.1 e (List.mem_of_find?_eq_some hf)).2.2.2)
    split_ifs
    · exact hlookup_nn u v
    · exact hlookup_nn (u - n) (v - n)
    · exact le_rfl
  · intro u hu v hv
    rw [wGet_doubledWeightMatrix x hu hv]
    have hsc : doublingScale n = (2 : ℤ) ^ T := by unfold doublingScale; push_cast; rfl
    have hlookup_dvd : ∀ a b,
        (2 : ℤ) ^ T ∣ edgeLookupWeight x.edges (commonDenomNat x) (doublingScale n) a b :=
      fun a b => by
        unfold edgeLookupWeight
        cases x.edges.find? fun e => (e.u == a && e.v == b) || (e.u == b && e.v == a) with
        | none => exact dvd_zero _
        | some e => simp only [Option.elim_some, hsc]; exact dvd_mul_right _ _
    split_ifs
    · exact hlookup_dvd u v
    · exact hlookup_dvd (u - n) (v - n)
    · exact dvd_zero _

/-! ### Correctness of the doubling reduction -/

private theorem decideMaxWeightMatching_eq_true_iff_of_pos {x : MaxWeightMatchingInstance}
    (hwf : x.IsWellFormed) (hn : 0 < x.numVertices) :
    2 * doublingScale x.numVertices * scaleRatInt (commonDenomNat x) x.threshold ≤
      matchingTotalWeight (2 * x.numVertices) (doubledWeightMatrix x)
        (edmondsRun (2 * x.numVertices) (doubledWeightMatrix x)).matching ↔
      ∃ M : Finset WeightedEdge, x.IsMatching M ∧ x.threshold ≤ matchingWeight M := by
  set n := x.numVertices with hn_def
  set N := 2 * n
  set D := commonDenomNat x
  set scale := doublingScale n
  set W := doubledWeightMatrix x
  set T := 3 * N * N + 1
  have hW : ValidWeightMatrix N W T := doubledWeightMatrix_valid hwf hn
  obtain ⟨hOptPerf, hOptMax⟩ := edmondsRun_optimal hW (by omega)
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (commonDenomNat_pos x).1
  have hSpos : (0 : ℚ) < (scale : ℚ) := by
    unfold scale doublingScale
    exact_mod_cast pow_pos (by norm_num : 0 < 2) T
  constructor
  · -- Backward: split optimal perfect matching `M*` on `K_{2n}` into two matchings `M₁, M₂` on `x`
    intro hge
    set Mstar := (edmondsRun N W).matching
    have hsplit : ∀ (L : List (ℕ × ℕ)), IsMatchingList N L →
        ∃ M₁ M₂ : Finset WeightedEdge,
          x.IsMatching M₁ ∧ x.IsMatching M₂ ∧
          (matchingTotalWeight N W L : ℚ) =
            (scale : ℚ) * (D : ℚ) * (matchingWeight M₁ + matchingWeight M₂) := by
      intro L hL
      -- Copy-1 edges (`e.1 < n ∧ e.2 < n`) and Copy-2 edges (`n ≤ e.1 ∧ n ≤ e.2`)
      let lookupEdge (a b : ℕ) : Option WeightedEdge :=
        x.edges.find? fun e => (e.u == a && e.v == b) || (e.u == b && e.v == a)
      let L1 : List WeightedEdge :=
        (L.filter fun e => decide (e.1 < n) && decide (e.2 < n)).filterMap fun e =>
          lookupEdge e.1 e.2
      let L2 : List WeightedEdge :=
        (L.filter fun e => decide (n ≤ e.1) && decide (n ≤ e.2)).filterMap fun e =>
          lookupEdge (e.1 - n) (e.2 - n)
      have hL1_disj : ∀ e₁ ∈ L1.toFinset, ∀ e₂ ∈ L1.toFinset, e₁ ≠ e₂ → e₁.Disjoint e₂ := by
        intro e₁ h₁ e₂ h₂ hne
        rw [List.mem_toFinset, List.mem_filterMap] at h₁ h₂
        obtain ⟨p₁, hp₁, hfe₁⟩ := h₁
        obtain ⟨p₂, hp₂, hfe₂⟩ := h₂
        have ⟨hp₁M, hp₁c⟩ := List.mem_filter.mp hp₁
        have ⟨hp₂M, hp₂c⟩ := List.mem_filter.mp hp₂
        have hp₁_e := List.find?_some hfe₁
        have hp₂_e := List.find?_some hfe₂
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp₁_e hp₂_e
        have hp12_ne : p₁ ≠ p₂ := fun h => by
          subst h; rw [hfe₁] at hfe₂; exact hne (Option.some.inj hfe₂)
        have hlt1 := hL.1 p₁ hp₁M; have hlt2 := hL.1 p₂ hp₂M
        have hdisj_p : p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
          refine ⟨fun h => hp12_ne (hL.eq_of_inc (by omega) hp₁M hp₂M (Or.inl rfl) (Or.inl h.symm)),
            fun h => hp12_ne (hL.eq_of_inc (by omega) hp₁M hp₂M (Or.inl rfl) (Or.inr h.symm)),
            fun h => hp12_ne (hL.eq_of_inc hlt1.2 hp₁M hp₂M (Or.inr rfl) (Or.inl h.symm)),
            fun h => hp12_ne (hL.eq_of_inc hlt1.2 hp₁M hp₂M (Or.inr rfl) (Or.inr h.symm))⟩
        simp_rw [WeightedEdge.disjoint_iff]
        rcases hp₁_e with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hp₂_e with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
          exact ⟨by omega, by omega, by omega, by omega⟩
      have hL2_disj : ∀ e₁ ∈ L2.toFinset, ∀ e₂ ∈ L2.toFinset, e₁ ≠ e₂ → e₁.Disjoint e₂ := by
        intro e₁ h₁ e₂ h₂ hne
        rw [List.mem_toFinset, List.mem_filterMap] at h₁ h₂
        obtain ⟨p₁, hp₁, hfe₁⟩ := h₁
        obtain ⟨p₂, hp₂, hfe₂⟩ := h₂
        have ⟨hp₁M, hp₁c⟩ := List.mem_filter.mp hp₁
        have ⟨hp₂M, hp₂c⟩ := List.mem_filter.mp hp₂
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp₁c hp₂c
        have hp₁_e := List.find?_some hfe₁
        have hp₂_e := List.find?_some hfe₂
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp₁_e hp₂_e
        have hp12_ne : p₁ ≠ p₂ := fun h => by
          subst h; rw [hfe₁] at hfe₂; exact hne (Option.some.inj hfe₂)
        have hlt1 := hL.1 p₁ hp₁M; have hlt2 := hL.1 p₂ hp₂M
        have hdisj_p : p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
          refine ⟨fun h => hp12_ne (hL.eq_of_inc (by omega) hp₁M hp₂M (Or.inl rfl) (Or.inl h.symm)),
            fun h => hp12_ne (hL.eq_of_inc (by omega) hp₁M hp₂M (Or.inl rfl) (Or.inr h.symm)),
            fun h => hp12_ne (hL.eq_of_inc hlt1.2 hp₁M hp₂M (Or.inr rfl) (Or.inl h.symm)),
            fun h => hp12_ne (hL.eq_of_inc hlt1.2 hp₁M hp₂M (Or.inr rfl) (Or.inr h.symm))⟩
        simp_rw [WeightedEdge.disjoint_iff]
        rcases hp₁_e with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hp₂_e with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
          exact ⟨by omega, by omega, by omega, by omega⟩
      have hfm_nd : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Option WeightedEdge), l.Nodup →
          (∀ a ∈ l, ∀ b ∈ l, ∀ y, f a = some y → f b = some y → a = b) →
          (l.filterMap f).Nodup := by
        intro l f hl hinj'; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hl
          simp only [List.filterMap_cons]
          cases hfa : f a with
          | none =>
            exact ih hl.2 fun x hx y hy z h1 h2 =>
              hinj' x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z h1 h2
          | some v =>
            rw [List.nodup_cons]
            refine ⟨fun hv => ?_, ih hl.2 fun x hx y hy z h1 h2 =>
              hinj' x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z h1 h2⟩
            obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hv
            exact hl.1 ((hinj' a List.mem_cons_self b (List.mem_cons_of_mem _ hb) v hfa hfb) ▸ hb)
      have hL1_nd : L1.Nodup := by
        have hsub_nd := (isMatchingList_nodup hL).filter
          (fun e => decide (e.1 < n) && decide (e.2 < n))
        refine hfm_nd _ _ hsub_nd fun p₁ hp₁ p₂ hp₂ e he1 he2 => ?_
        have h1 := List.find?_some he1; have h2 := List.find?_some he2
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
        have hlt1 := (hL.1 p₁ (List.mem_filter.mp hp₁).1).1
        have hlt2 := (hL.1 p₂ (List.mem_filter.mp hp₂).1).1
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
          exact Prod.ext (by omega) (by omega)
      have hL2_nd : L2.Nodup := by
        have hsub_nd := (isMatchingList_nodup hL).filter
          (fun e => decide (n ≤ e.1) && decide (n ≤ e.2))
        refine hfm_nd _ _ hsub_nd fun p₁ hp₁ p₂ hp₂ e he1 he2 => ?_
        have h1 := List.find?_some he1; have h2 := List.find?_some he2
        have hc1 := (List.mem_filter.mp hp₁).2; have hc2 := (List.mem_filter.mp hp₂).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hc2
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
        have hlt1 := (hL.1 p₁ (List.mem_filter.mp hp₁).1).1
        have hlt2 := (hL.1 p₂ (List.mem_filter.mp hp₂).1).1
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
          exact Prod.ext (by omega) (by omega)
      refine ⟨L1.toFinset, L2.toFinset, ⟨fun e he => ?_, hL1_disj⟩, ⟨fun e he => ?_, hL2_disj⟩, ?_⟩
      · rw [List.mem_toFinset, List.mem_filterMap] at he
        obtain ⟨_, _, hfe⟩ := he; exact List.mem_of_find?_eq_some hfe
      · rw [List.mem_toFinset, List.mem_filterMap] at he
        obtain ⟨_, _, hfe⟩ := he; exact List.mem_of_find?_eq_some hfe
      · simp_rw [matchingTotalWeight_eq, matchingWeight_eq_sum]
        rw [List.sum_toFinset _ hL1_nd, List.sum_toFinset _ hL2_nd]
        have hsum_eq : ∀ (K : List (ℕ × ℕ)), (∀ p ∈ K, p.1 < p.2 ∧ p.2 < N) →
            (((K.map fun p => wGet N W p.1 p.2).sum : ℤ) : ℚ) =
              (scale : ℚ) * (D : ℚ) *
                ((((K.filter fun e => decide (e.1 < n) && decide (e.2 < n)).filterMap fun e =>
                    lookupEdge e.1 e.2).map WeightedEdge.weight).sum +
                 (((K.filter fun e => decide (n ≤ e.1) && decide (n ≤ e.2)).filterMap fun e =>
                    lookupEdge (e.1 - n) (e.2 - n)).map WeightedEdge.weight).sum) := by
          intro K hK; induction K with
          | nil => simp
          | cons p ps ih =>
            have hp := hK p List.mem_cons_self
            have ih' := ih fun q hq => hK q (List.mem_cons_of_mem _ hq)
            simp only [List.map_cons, List.sum_cons, Int.cast_add, List.filter_cons]
            rw [wGet_doubledWeightMatrix x (by omega) hp.2, ← hn_def]
            have hne : (p.1 != p.2) = true := bne_iff_ne.mpr (Nat.ne_of_lt hp.1)
            by_cases hc1 : p.1 < n ∧ p.2 < n
            · have hb1 : (decide (p.1 < n) && decide (p.2 < n)) = true := by simp [hc1]
              have hb2 : (decide (n ≤ p.1) && decide (n ≤ p.2)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              simp only [hb1, hb2, hne, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                List.filterMap_cons]
              unfold edgeLookupWeight
              cases hlu : lookupEdge p.1 p.2 with
              | none =>
                dsimp only [lookupEdge] at hlu
                simp only [hlu, Option.elim_none, Int.cast_zero, zero_add]
                exact ih'
              | some e =>
                have hem : e ∈ x.edges := List.mem_of_find?_eq_some hlu
                dsimp only [lookupEdge] at hlu
                simp only [hlu, Option.elim_some, List.map_cons, List.sum_cons]
                rw [Int.cast_mul, scaleRatInt_cast (den_dvd_commonDenomNat_edge x hem), ih']
                dsimp only [scale, D, n]; ring
            · by_cases hc2 : n ≤ p.1 ∧ n ≤ p.2
              · have hb1 : (decide (p.1 < n) && decide (p.2 < n)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                have hb2 : (decide (n ≤ p.1) && decide (n ≤ p.2)) = true := by simp [hc2]
                simp only [hb1, hb2, hne, Bool.true_and, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, List.filterMap_cons]
                unfold edgeLookupWeight
                cases hlu : lookupEdge (p.1 - n) (p.2 - n) with
                | none =>
                  dsimp only [lookupEdge] at hlu
                  simp only [hlu, Option.elim_none, Int.cast_zero, zero_add]
                  exact ih'
                | some e =>
                  have hem : e ∈ x.edges := List.mem_of_find?_eq_some hlu
                  dsimp only [lookupEdge] at hlu
                  simp only [hlu, Option.elim_some, List.map_cons, List.sum_cons]
                  rw [Int.cast_mul, scaleRatInt_cast (den_dvd_commonDenomNat_edge x hem), ih']
                  dsimp only [scale, D, n]; ring
              · have hb1 : (decide (p.1 < n) && decide (p.2 < n)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                have hb2 : (decide (n ≤ p.1) && decide (n ≤ p.2)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                simp only [hb1, hb2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
                  zero_add]
                exact ih'
        exact hsum_eq L hL.1
    obtain ⟨M₁, M₂, hM₁, hM₂, hwt_eq⟩ := hsplit Mstar hOptPerf.1
    have hge_q : ((2 * scale * scaleRatInt D x.threshold : ℤ) : ℚ) ≤
        ((matchingTotalWeight N W Mstar : ℤ) : ℚ) := by exact_mod_cast hge
    rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat,
      scaleRatInt_cast (den_dvd_commonDenomNat_threshold x), hwt_eq] at hge_q
    have hsum_ge : 2 * x.threshold ≤ matchingWeight M₁ + matchingWeight M₂ := by
      have hSD : (0 : ℚ) < (scale : ℚ) * (D : ℚ) := mul_pos hSpos hDpos
      nlinarith
    by_cases h1 : x.threshold ≤ matchingWeight M₁
    · exact ⟨M₁, hM₁, h1⟩
    · exact ⟨M₂, hM₂, by linarith⟩
  · -- Forward: lift any matching `M` on `x` to a doubled perfect matching `M'` on `K_{2n}`
    rintro ⟨M, hM, hwt⟩
    let L := M.toList
    have hL_nd : L.Nodup := M.nodup_toList
    have hL_mem : ∀ e, e ∈ L ↔ e ∈ M := fun e => Finset.mem_toList
    let M1 : List (ℕ × ℕ) := L.map fun e => canonEdge e.1 e.2
    let M2 : List (ℕ × ℕ) := L.map fun e => canonEdge (e.1 + n) (e.2 + n)
    let matched : List ℕ := L.flatMap fun e => [e.1, e.2]
    let M3 : List (ℕ × ℕ) := ((List.range n).filter fun v => !decide (v ∈ matched)).map fun v =>
      (v, v + n)
    let M' : List (ℕ × ℕ) := M1 ++ M2 ++ M3
    have hinc_L : ∀ v < n, (L.filter fun e => e.1 == v || e.2 == v).length ≤ 1 := by
      intro v _
      by_contra hgt
      have h2 : 2 ≤ (L.filter fun e => e.1 == v || e.2 == v).length := by omega
      have hnd_f : (L.filter fun e => e.1 == v || e.2 == v).Nodup := hL_nd.filter _
      set F := L.filter fun e => e.1 == v || e.2 == v
      have h0 : F[0]'(by omega) ∈ F := List.getElem_mem _
      have h1 : F[1]'(by omega) ∈ F := List.getElem_mem _
      have hne : F[0]'(by omega) ≠ F[1]'(by omega) := fun h => by
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_f)
          (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h)
        simp at this
      have hd := hM.2 _ ((hL_mem _).mp (List.mem_filter.mp h0).1) _
        ((hL_mem _).mp (List.mem_filter.mp h1).1) hne
      have hp0 := (List.mem_filter.mp h0).2; have hp1 := (List.mem_filter.mp h1).2
      simp only [Bool.or_eq_true, beq_iff_eq] at hp0 hp1
      rcases hp0 with h0a | h0b <;> rcases hp1 with h1a | h1b
      · exact hd.1 (h0a.trans h1a.symm)
      · exact hd.2.1 (h0a.trans h1b.symm)
      · exact hd.2.2.1 (h0b.trans h1a.symm)
      · exact hd.2.2.2 (h0b.trans h1b.symm)
    have hv_in_matched : ∀ v, v ∈ matched ↔ ∃ e ∈ L, e.1 = v ∨ e.2 = v := fun v => by
      simp [matched, List.mem_flatMap, eq_comm]
    have hM1_inc : ∀ v, (M1.filter fun p => p.1 == v || p.2 == v).length =
        (L.filter fun e => e.1 == v || e.2 == v).length := by
      intro v; simp only [M1, List.filter_map, List.length_map]
      congr 1; apply List.filter_congr; intro e _
      simp only [Function.comp_apply]
      rcases canonEdge_mem_endpoints (a := e.1) (b := e.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Bool.or_comm]
    have hM2_inc : ∀ v, (M2.filter fun p => p.1 == v || p.2 == v).length =
        if n ≤ v then (L.filter fun e => e.1 == v - n || e.2 == v - n).length else 0 := by
      intro v; simp only [M2, List.filter_map, List.length_map]
      split_ifs with hv
      · congr 1; apply List.filter_congr; intro e _
        simp only [Function.comp_apply]
        rcases canonEdge_mem_endpoints (a := e.1 + n) (b := e.2 + n) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, beq_iff_eq]; constructor <;> intro h' <;> omega
        · rw [h1, h2, Bool.or_comm]; apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, beq_iff_eq]; constructor <;> intro h' <;> omega
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e _
        simp only [Function.comp_apply, Bool.or_eq_true, beq_iff_eq, not_or]
        rcases canonEdge_mem_endpoints (a := e.1 + n) (b := e.2 + n) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (rw [h1, h2]; constructor <;> omega)
    have hM1_ge_zero : ∀ v, n ≤ v → (M1.filter fun p => p.1 == v || p.2 == v).length = 0 := by
      intro v hv; rw [hM1_inc, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; have := hwf.1 e (hM.1 e ((hL_mem e).mp he))
      simp only [Bool.or_eq_true, beq_iff_eq, not_or]; omega
    have hM3_inc : ∀ v < N, (M3.filter fun p => p.1 == v || p.2 == v).length =
        if (if v < n then v else v - n) ∈ matched then 0 else 1 := by
      intro v hv
      simp only [M3, List.filter_map, List.length_map]
      set u0 := if v < n then v else v - n
      have hu0_lt : u0 < n := by dsimp [u0]; split_ifs <;> omega
      have hpred : ∀ w ∈ (List.range n).filter (fun w => !decide (w ∈ matched)),
          ((fun p : ℕ × ℕ => p.1 == v || p.2 == v) ∘ fun w => (w, w + n)) w = (w == u0) := by
        intro w hw; have hwlt := List.mem_range.mp (List.mem_filter.mp hw).1
        simp only [Function.comp_apply]; apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, beq_iff_eq]
        dsimp [u0]; split_ifs <;> omega
      have hfeq := List.filter_congr hpred
      rw [hfeq, List.filter_filter]
      by_cases hm : u0 ∈ matched
      · simp only [hm, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro w _; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          beq_iff_eq, not_and]; intro h1 h2; subst h1; exact h2 hm
      · simp only [hm, ↓reduceIte]
        have hsing : ((List.range n).filter fun w => (w == u0) && !decide (w ∈ matched)) =
            [u0] := by
          have hsub : ∀ w ∈ List.range n,
              ((w == u0) && !decide (w ∈ matched)) = (w == u0) := fun w _ => by
            by_cases hw : w = u0
            · subst hw; simp [hm]
            · simp [hw]
          rw [List.filter_congr hsub]
          have hnd_r : (List.range n).Nodup := List.nodup_range
          have hmem_f : ∀ w, w ∈ (List.range n).filter (fun w => w == u0) ↔ w = u0 := fun w => by
            simp only [List.mem_filter, List.mem_range, beq_iff_eq]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hu0_lt, h⟩⟩
          have hlen1 : ((List.range n).filter fun w => w == u0).length = 1 := by
            rw [← List.toFinset_card_of_nodup (hnd_r.filter _)]
            have : ((List.range n).filter fun w => w == u0).toFinset = {u0} := by
              ext w; rw [List.mem_toFinset, Finset.mem_singleton, hmem_f]
            rw [this, Finset.card_singleton]
          cases hf : (List.range n).filter (fun w => w == u0) with
          | nil => rw [hf] at hlen1; simp at hlen1
          | cons a t =>
            rw [hf] at hlen1; simp only [List.length_cons, Nat.add_eq_right] at hlen1
            have ht : t = [] := List.length_eq_zero_iff.mp hlen1
            subst ht
            have ha : a = u0 := (hmem_f a).mp (hf ▸ List.mem_cons_self)
            subst ha; rfl
        rw [hsing]; rfl
    have hM'_valid : IsMatchingList N M' := by
      refine ⟨fun p hp => ?_, fun v hv => ?_⟩
      · simp only [M', List.mem_append] at hp
        rcases hp with (h1 | h2) | h3
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
          have hw := hwf.1 e (hM.1 e ((hL_mem e).mp he))
          have hlt2 : (canonEdge e.1 e.2).2 < N := by
            rcases canonEdge_mem_endpoints (a := e.1) (b := e.2) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              (rw [h2]; omega)
          exact ⟨canonEdge_fst_lt_snd hw.2.2.1, hlt2⟩
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
          have hw := hwf.1 e (hM.1 e ((hL_mem e).mp he))
          have hne : e.1 + n ≠ e.2 + n := by omega
          have hlt2 : (canonEdge (e.1 + n) (e.2 + n)).2 < N := by
            rcases canonEdge_mem_endpoints (a := e.1 + n) (b := e.2 + n) with
              ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [h2]; omega)
          exact ⟨canonEdge_fst_lt_snd hne, hlt2⟩
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h3
          have hvlt := List.mem_range.mp (List.mem_filter.mp hv).1
          exact ⟨by omega, by omega⟩
      · simp only [M', List.filter_append, List.length_append]
        rw [hM3_inc v hv]
        by_cases hvn : v < n
        · have hnotge : ¬(n ≤ v) := by omega
          simp only [hvn, hnotge, ↓reduceIte, hM1_inc, hM2_inc, Nat.add_zero]
          by_cases hm : v ∈ matched
          · simp only [hm, ↓reduceIte]; have := hinc_L v hvn; omega
          · simp only [hm, ↓reduceIte]
            have h0 : (L.filter fun e => e.1 == v || e.2 == v).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro e he hinc; simp only [Bool.or_eq_true, beq_iff_eq] at hinc
              exact hm ((hv_in_matched v).mpr ⟨e, he, hinc⟩)
            omega
        · have hge : n ≤ v := by omega
          simp only [hvn, hge, ↓reduceIte, hM1_ge_zero v hge, Nat.zero_add, hM2_inc]
          by_cases hm : v - n ∈ matched
          · simp only [hm, ↓reduceIte]; have := hinc_L (v - n) (by omega); omega
          · simp only [hm, ↓reduceIte]
            have h0 : (L.filter fun e => e.1 == v - n || e.2 == v - n).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro e he hinc; simp only [Bool.or_eq_true, beq_iff_eq] at hinc
              exact hm ((hv_in_matched (v - n)).mpr ⟨e, he, hinc⟩)
            omega
    have hM'_perf : IsPerfectMatchingList N M' := by
      refine ⟨hM'_valid, ?_⟩
      -- Count `M1.length + M2.length + M3.length = n`:
      have hmatched_nd : matched.Nodup := by
        -- Each vertex appears at most once in `L`:
        rw [List.nodup_iff_count_le_one]
        intro v
        have hcnt : matched.count v = (L.filter fun e => e.1 == v || e.2 == v).length := by
          have haux : ∀ (K : List WeightedEdge), (∀ e ∈ K, e.u ≠ e.v) →
              (K.flatMap fun e => [e.u, e.v]).count v =
                (K.filter fun e => e.u == v || e.v == v).length := by
            intro K hK; induction K with
            | nil => simp
            | cons e es ih =>
              have hne := hK e List.mem_cons_self
              have ihes := ih fun e' he' => hK e' (List.mem_cons_of_mem _ he')
              simp only [List.flatMap_cons, List.count_append, List.filter_cons, ihes]
              by_cases h1 : e.u = v
              · subst h1; have h2 : e.v ≠ e.u := hne.symm
                simp [h2]; omega
              · by_cases h2 : e.v = v
                · subst h2; simp [h1]; omega
                · have hb : (e.u == v || e.v == v) = false := by
                    simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
                  simp [h1, h2, hb]
          exact haux L fun e he => (hwf.1 e (hM.1 e ((hL_mem e).mp he))).2.2.1
        rw [hcnt]
        by_cases hvn : v < n
        · exact hinc_L v hvn
        · have h0 : (L.filter fun e => e.1 == v || e.2 == v).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; have := hwf.1 e (hM.1 e ((hL_mem e).mp he))
            simp only [Bool.or_eq_true, beq_iff_eq, not_or]; omega
          omega
      have hmatched_len : matched.length = 2 * L.length := by
        simp only [matched, List.length_flatMap, List.length_cons, List.length_nil]
        have : (L.map fun _ => 2).sum = 2 * L.length := by simp; ring
        exact this
      have hmatched_sub : matched.toFinset ⊆ Finset.range n := fun v hv => by
        rw [List.mem_toFinset, hv_in_matched] at hv
        obtain ⟨e, he, h1 | h2⟩ := hv
        · have := hwf.1 e (hM.1 e ((hL_mem e).mp he)); rw [Finset.mem_range]; omega
        · have := hwf.1 e (hM.1 e ((hL_mem e).mp he)); rw [Finset.mem_range]; omega
      have hM3_len : M3.length = n - 2 * L.length := by
        simp only [M3, List.length_map]
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        have hset : ((List.range n).filter fun v => !decide (v ∈ matched)).toFinset =
            Finset.range n \ matched.toFinset := by
          ext v; simp [List.mem_toFinset]
        rw [hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hmatched_sub, Finset.card_range,
          List.toFinset_card_of_nodup hmatched_nd, hmatched_len]
      have h2L_le : 2 * L.length ≤ n := by
        rw [← hmatched_len, ← List.toFinset_card_of_nodup hmatched_nd]
        exact (Finset.card_le_card hmatched_sub).trans (by simp)
      simp only [M', M1, M2, List.length_append, List.length_map, hM3_len]; omega
    have hM'_wt : (matchingTotalWeight N W M' : ℚ) =
        2 * (scale : ℚ) * (D : ℚ) * matchingWeight M := by
      simp_rw [matchingTotalWeight_eq]
      simp only [M', List.map_append, List.sum_append]
      have hM1_wt : (M1.map fun p => wGet N W p.1 p.2).sum =
          (L.map fun e => scale * scaleRatInt D e.weight).sum := by
        simp only [M1, List.map_map]; congr 1; apply List.map_congr_left; intro e he
        have hw := hwf.1 e (hM.1 e ((hL_mem e).mp he))
        simp only [Function.comp_apply]
        have hlt1 : (canonEdge e.1 e.2).1 < n := by
          rcases canonEdge_mem_endpoints (a := e.1) (b := e.2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            (rw [h1]; omega)
        have hlt2 : (canonEdge e.1 e.2).2 < n := by
          rcases canonEdge_mem_endpoints (a := e.1) (b := e.2) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            (rw [h2]; omega)
        have hne : (canonEdge e.1 e.2).1 ≠ (canonEdge e.1 e.2).2 :=
          Nat.ne_of_lt (canonEdge_fst_lt_snd hw.2.2.1)
        rw [wGet_doubledWeightMatrix x (by omega) (by omega), ← hn_def]
        have hcond : (decide ((canonEdge e.1 e.2).1 < n) && decide ((canonEdge e.1 e.2).2 < n) &&
            ((canonEdge e.1 e.2).1 != (canonEdge e.1 e.2).2)) = true := by
          simp [hlt1, hlt2, hne]
        simp only [hcond, ↓reduceIte]
        exact edgeLookupWeight_eq_of_mem hwf (hM.1 e ((hL_mem e).mp he))
          ((canonEdge_mem_endpoints (a := e.1) (b := e.2)).imp
            (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩))
      have hM2_wt : (M2.map fun p => wGet N W p.1 p.2).sum =
          (L.map fun e => scale * scaleRatInt D e.weight).sum := by
        simp only [M2, List.map_map]; congr 1; apply List.map_congr_left; intro e he
        have hw := hwf.1 e (hM.1 e ((hL_mem e).mp he))
        simp only [Function.comp_apply]
        have hne0 : e.1 + n ≠ e.2 + n := by omega
        have hge1 : n ≤ (canonEdge (e.1 + n) (e.2 + n)).1 ∧
            (canonEdge (e.1 + n) (e.2 + n)).1 < N := by
          rcases canonEdge_mem_endpoints (a := e.1 + n) (b := e.2 + n) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            (rw [h1]; omega)
        have hge2 : n ≤ (canonEdge (e.1 + n) (e.2 + n)).2 ∧
            (canonEdge (e.1 + n) (e.2 + n)).2 < N := by
          rcases canonEdge_mem_endpoints (a := e.1 + n) (b := e.2 + n) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            (rw [h2]; omega)
        have hne : (canonEdge (e.1 + n) (e.2 + n)).1 ≠ (canonEdge (e.1 + n) (e.2 + n)).2 :=
          Nat.ne_of_lt (canonEdge_fst_lt_snd hne0)
        rw [wGet_doubledWeightMatrix x hge1.2 hge2.2, ← hn_def]
        have hc1 : (decide ((canonEdge (e.1 + n) (e.2 + n)).1 < n) &&
            decide ((canonEdge (e.1 + n) (e.2 + n)).2 < n) &&
            ((canonEdge (e.1 + n) (e.2 + n)).1 != (canonEdge (e.1 + n) (e.2 + n)).2)) = false := by
          have : ¬((canonEdge (e.1 + n) (e.2 + n)).1 < n) := by omega
          simp [this]
        have hc2 : (decide (n ≤ (canonEdge (e.1 + n) (e.2 + n)).1) &&
            decide (n ≤ (canonEdge (e.1 + n) (e.2 + n)).2) &&
            ((canonEdge (e.1 + n) (e.2 + n)).1 != (canonEdge (e.1 + n) (e.2 + n)).2)) = true := by
          simp [hge1.1, hge2.1, hne]
        simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
        refine edgeLookupWeight_eq_of_mem hwf (hM.1 e ((hL_mem e).mp he)) ?_
        rcases canonEdge_mem_endpoints (a := e.1 + n) (b := e.2 + n) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [h1, h2]; omega
        · right; rw [h1, h2]; omega
      have hM3_wt : (M3.map fun p => wGet N W p.1 p.2).sum = 0 := by
        have hzero : ∀ p ∈ M3, wGet N W p.1 p.2 = 0 := by
          intro p hp
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
          have hvlt := List.mem_range.mp (List.mem_filter.mp hv).1
          rw [wGet_doubledWeightMatrix x (by omega) (by omega), ← hn_def]
          have h1 : ¬(v + n < n) := by omega
          have h2 : ¬(n ≤ v) := by omega
          simp [h1, h2]
        have : M3.map (fun p => wGet N W p.1 p.2) = M3.map (fun _ => (0 : ℤ)) :=
          List.map_congr_left hzero
        rw [this]; simp
      rw [hM1_wt, hM2_wt, hM3_wt, add_zero]
      have hL_q : (((L.map fun e => scale * scaleRatInt D e.weight).sum : ℤ) : ℚ) =
          (scale : ℚ) * (D : ℚ) * matchingWeight M := by
        simp_rw [matchingWeight_eq_sum]
        have hconv : L.toFinset = M := by ext e; simp [hL_mem]
        rw [← hconv, List.sum_toFinset _ hL_nd]
        have haux : ∀ (K : List WeightedEdge), (∀ e ∈ K, e ∈ x.edges) →
            (((K.map fun e => scale * scaleRatInt D e.weight).sum : ℤ) : ℚ) =
              (scale : ℚ) * (D : ℚ) * (K.map WeightedEdge.weight).sum := by
          intro K hK; induction K with
          | nil => simp
          | cons e es ih =>
            have he := hK e List.mem_cons_self
            have ihes := ih fun e' he' => hK e' (List.mem_cons_of_mem _ he')
            simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, ihes]
            rw [scaleRatInt_cast (den_dvd_commonDenomNat_edge x he)]
            ring
        exact haux L fun e he => hM.1 e ((hL_mem e).mp he)
      rw [Int.cast_add, hL_q]; ring
    have hopt := hOptMax M' hM'_perf
    have hopt_q : ((matchingTotalWeight N W M' : ℤ) : ℚ) ≤
        ((matchingTotalWeight N W (edmondsRun N W).matching : ℤ) : ℚ) := by exact_mod_cast hopt
    have hreq_q : ((2 * scale * scaleRatInt D x.threshold : ℤ) : ℚ) ≤
        ((matchingTotalWeight N W (edmondsRun N W).matching : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat,
        scaleRatInt_cast (den_dvd_commonDenomNat_threshold x)]
      have hmul : 2 * (scale : ℚ) * (D : ℚ) * x.threshold ≤
          2 * (scale : ℚ) * (D : ℚ) * matchingWeight M :=
        mul_le_mul_of_nonneg_left hwt (by positivity)
      linarith
    exact_mod_cast hreq_q

/-- Correctness of `decideMaxWeightMatching`: returns `true` iff `x ∈ MaxWeightMatching`. -/
theorem decideMaxWeightMatching_eq_true_iff (x : MaxWeightMatchingInstance) :
    decideMaxWeightMatching x = true ↔ x ∈ MaxWeightMatching := by
  unfold decideMaxWeightMatching
  by_cases hwf : mwmWellFormedBool x = true
  · have hwf' : x.IsWellFormed := (mwmWellFormedBool_iff x).mp hwf
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : x.numVertices = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hedges : x.edges = [] := by
        cases h : x.edges with
        | nil => rfl
        | cons e es =>
          have := (hwf'.1 e (h ▸ List.mem_cons_self)).1; omega
      constructor
      · intro hle
        exact ⟨hwf', ∅, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, by simpa using hle⟩
      · rintro ⟨_, M, hM, hwt⟩
        have hMe : M = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]
          intro he; have := hM.1 e he; rw [hedges] at this; cases this
        rw [hMe, matchingWeight_empty] at hwt; exact hwt
    · have hpos : 0 < x.numVertices := by omega
      have h0b : (x.numVertices == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hrun : edmondsRunGuarded x = edmondsRun (2 * x.numVertices) (doubledWeightMatrix x) := by
        unfold edmondsRunGuarded edmondsIterCount; simp_rw [edmondsRun_eq]
        simp [hwf, hpos]
      rw [hrun, decideMaxWeightMatching_eq_true_iff_of_pos hwf' hpos]
      exact ⟨fun h => ⟨hwf', h⟩, fun h => h.2⟩
  · have hwf_f : mwmWellFormedBool x = false := by
      cases h : mwmWellFormedBool x <;> simp_all
    simp only [hwf_f, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hmem
    exact hwf ((mwmWellFormedBool_iff x).mpr hmem.1)

/-! ### Polynomial state-size bound across `edmondsRun` iterations -/

private def RootEdgeZero (st : EdmondsState) : Prop :=
  ∀ tn ∈ st.tree, tn.parent = none → tn.parentEdge = (0, 0)

private theorem rootEdgeZero_edmondsInit (N : ℕ) (W : List ℤ) :
    RootEdgeZero (edmondsInit N W) := by
  intro tn htn _
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp htn
  rfl

private theorem rootEdgeZero_edmondsStep {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hT : TreeInv N W st) (hR : RootEdgeZero st) :
    RootEdgeZero (edmondsStep N W st) := by
  simp_rw [edmondsStep_eq]
  split_ifs
  · exact hR
  · cases hf1 : st.tree.find? (fun tn => tn.isOdd && decide (N ≤ tn.pid) &&
        ((st.blossoms.find? fun B => B.bid == tn.pid).elim false fun B => B.z == 0)) with
    | some tnB =>
      dsimp only
      cases hfB : st.blossoms.find? fun B => B.bid == tnB.pid with
      | none => exact hR
      | some B =>
        dsimp only
        have htnB_m := List.mem_of_find?_eq_some hf1
        have htnB_odd : tnB.isOdd = true := by
          have hp := List.find?_some hf1; simp only [Bool.and_eq_true] at hp; exact hp.1.1
        have htnB_par_ne : tnB.parent ≠ none := fun hpar => by
          have := (hT.2.2.2.1 tnB htnB_m hpar).1; rw [htnB_odd] at this; cases this
        intro tn htn hpar
        simp_rw [expandStep_eq] at htn
        rw [List.mem_append, List.mem_cons] at htn
        rcases htn with hbase | rfl | hchain
        · obtain ⟨tn0, htn0, hmap⟩ := List.mem_map.mp hbase
          have htn0_m := (List.mem_filter.mp htn0).1
          split_ifs at hmap
          · rw [← hmap] at hpar; cases hpar
          · rw [← hmap] at hpar ⊢; exact hR tn0 htn0_m hpar
        · exact absurd hpar htnB_par_ne
        · split_ifs at hchain
          · obtain ⟨_, _, hpair⟩ := List.mem_flatMap.mp hchain
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl <;> cases hpar
          · obtain ⟨_, _, hpair⟩ := List.mem_flatMap.mp hchain
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl <;> cases hpar
    | none =>
      dsimp only
      cases ((List.range N).flatMap fun u => (List.range N).map fun v => (u, v)).find?
          (fun e => isEven st.tree (surface st.blossoms e.1) &&
            isUnlabeled st.tree (surface st.blossoms e.2) && (slack N W st e.1 e.2 == 0)) with
      | some uv =>
        rcases uv with ⟨u, v⟩; dsimp only
        cases surfaceMate? st.blossoms st.matching (surface st.blossoms v) with
        | none => exact hR
        | some m =>
          rcases m with ⟨r, a, b⟩
          intro tn htn hpar
          simp_rw [growStep_eq] at htn
          rw [List.mem_append] at htn
          rcases htn with hold | hnew
          · exact hR tn hold hpar
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
            rcases hnew with rfl | rfl <;> cases hpar
      | none =>
        dsimp only
        cases ((List.range N).flatMap fun u => (List.range N).map fun v => (u, v)).find?
            (fun e => surface st.blossoms e.1 != surface st.blossoms e.2 &&
              isEven st.tree (surface st.blossoms e.1) &&
              isEven st.tree (surface st.blossoms e.2) && (slack N W st e.1 e.2 == 0)) with
        | none => exact hR
        | some uv =>
          rcases uv with ⟨u, v⟩; dsimp only
          split_ifs
          · intro tn htn _
            simp_rw [augmentStep_eq, initTree_eq] at htn
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp htn; rfl
          · intro tn htn hpar
            simp_rw [shrinkStep_eq] at htn
            rw [List.mem_append, List.mem_singleton] at htn
            rcases htn with hkept | rfl
            · obtain ⟨tn0, htn0, hmap⟩ := List.mem_map.mp hkept
              have htn0_m := (List.mem_filter.mp htn0).1
              rw [← hmap] at hpar ⊢
              cases hp0 : tn0.parent with
              | none => exact hR tn0 htn0_m hp0
              | some par =>
                dsimp only at hpar; rw [hp0] at hpar; dsimp only at hpar
                split_ifs at hpar
            · cases hf : treeNode? st.tree _ with
              | none => simp
              | some tn0 =>
                rw [hf] at hpar; simp only [Option.getD_some] at hpar ⊢
                exact hR tn0 (List.mem_of_find?_eq_some hf) hpar

private theorem rootEdgeZero_iter {N T : ℕ} {W : List ℤ} (hW : ValidWeightMatrix N W T) :
    ∀ k ≤ T, RootEdgeZero ((edmondsStep N W)^[k] (edmondsInit N W)) := by
  intro k hk
  induction k with
  | zero => exact rootEdgeZero_edmondsInit N W
  | succ k' ih =>
    rw [Function.iterate_succ_apply']
    have hInv' := (edmondsRun_iter_inv hW k' (by omega)).1
    exact rootEdgeZero_edmondsStep hInv'.2.2.2.2.2.2.2.2.2.2.2 (ih (by omega))

private theorem length_encNat_le_self (a : ℕ) : (encNat a).length ≤ a := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_self a

private theorem length_encIntBin_of_abs_le {z M₀ : ℤ} {k SW : ℕ}
    (habs : |z| ≤ (8 : ℤ) ^ k * M₀) (hM0 : M₀.natAbs.size ≤ SW) :
    (encIntBin z).length ≤ 3 * k + SW + 2 := by
  rw [length_encIntBin]
  have hz_le : z.natAbs ≤ 8 ^ k * M₀.natAbs := by
    have h1 : (z.natAbs : ℤ) ≤ (8 : ℤ) ^ k * (M₀.natAbs : ℤ) := by
      have hab : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
      have hM : M₀ ≤ (M₀.natAbs : ℤ) := Int.le_natAbs
      have h8 : (0 : ℤ) ≤ (8 : ℤ) ^ k := by positivity
      calc (z.natAbs : ℤ) = |z| := hab
        _ ≤ (8 : ℤ) ^ k * M₀ := habs
        _ ≤ (8 : ℤ) ^ k * (M₀.natAbs : ℤ) := mul_le_mul_of_nonneg_left hM h8
    exact_mod_cast h1
  have hMlt : M₀.natAbs < 2 ^ SW := Nat.size_le.mp hM0
  have hpow : 8 ^ k = 2 ^ (3 * k) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  have hz_lt : z.natAbs < 2 ^ (3 * k + SW) := by
    calc z.natAbs ≤ 8 ^ k * M₀.natAbs := hz_le
      _ < 8 ^ k * 2 ^ SW := Nat.mul_lt_mul_of_pos_left hMlt (by positivity)
      _ = 2 ^ (3 * k + SW) := by rw [hpow, ← pow_add]
  have hsz : z.natAbs.size ≤ 3 * k + SW := Nat.size_le.mpr hz_lt
  omega

private theorem length_nodup_lt_le {l : List ℕ} {B : ℕ} (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < B) : l.length ≤ B := by
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : l.toFinset ⊆ Finset.range B := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem state_enc_length_bound {N T k : ℕ} {W : List ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k (W.foldl max 0) st)
    (hR : RootEdgeZero st) (hk : k ≤ 3 * N * N) :
    let S := N + (encIntList W).length + 2
    (encEdmondsState st).length ≤ 4000 * S ^ 6 := by
  dsimp only
  set SW := (encIntList W).length
  set S := N + SW + 2
  set Bid := 4 * S * S
  set Bz := 10 * S * S
  have hS2 : 2 ≤ S := by omega
  have hN_le : N ≤ S := by omega
  have hSW_le : SW ≤ S := by omega
  have hnext_le : st.nextBid ≤ Bid := by
    have hnb := hInv.2.2.2.2.2.2.2.2.2.1
    have hN2 : N * N ≤ S * S := Nat.mul_le_mul hN_le hN_le
    have hSS : S ≤ S * S := Nat.le_mul_of_pos_right S (by omega)
    have h3 : 3 * N * N = 3 * (N * N) := by ring
    have h4 : Bid = 4 * (S * S) := by dsimp [Bid]; ring
    omega
  have hN_lt_Bid : N ≤ Bid := by
    have : S ≤ S * S := Nat.le_mul_of_pos_right S (by omega)
    have : Bid = 4 * (S * S) := by dsimp [Bid]; ring
    omega
  have hM0_sz : (W.foldl max 0).natAbs.size ≤ SW := by
    have hmem : W.foldl max 0 = 0 ∨ W.foldl max 0 ∈ W := by
      have haux : ∀ (l : List ℤ) (acc : ℤ), l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
        intro l; induction l with
        | nil => intro acc; exact Or.inl rfl
        | cons a t ih =>
          intro acc; simp only [List.foldl_cons]
          rcases ih (max acc a) with h | h
          · by_cases hle : acc ≤ a
            · rw [h, max_eq_right hle]; exact Or.inr List.mem_cons_self
            · rw [h, max_eq_left (le_of_not_ge hle)]; exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ h)
      exact haux W 0
    rcases hmem with h0 | hm
    · rw [h0]; simp
    · have h1 := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encIntList) W _ hm
      rw [length_encIntBin] at h1; omega
  have hB := hInv.2.2.2.2.2.2.2.2.2.2.1
  have hT := hInv.2.2.2.2.2.2.2.2.2.2.2
  have hM := hInv.1
  -- 1. Matching length bound:
  have hM_len : st.matching.length ≤ N := by
    have hsum := sum_incident_eq_two_mul List.nodup_range fun e he =>
      ⟨(hM.1 e he).1, List.mem_range.mpr (by have := hM.1 e he; omega),
        List.mem_range.mpr (hM.1 e he).2⟩
    have hle : ((List.range N).map fun u =>
        (st.matching.filter fun e => e.1 == u || e.2 == u).length).sum ≤ N := by
      have haux : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ u ∈ l, f u ≤ 1) → (l.map f).sum ≤ l.length := by
        intro l f hf; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := hf a List.mem_cons_self
          have := ih fun u hu => hf u (List.mem_cons_of_mem _ hu); omega
      simpa using haux (List.range N) _ fun u hu => hM.2 u (List.mem_range.mp hu)
    omega
  have hM_enc : (encNatPairList st.matching).length ≤ N * (6 * Bid + 3) := by
    have h1 := length_encList_le encNatPair st.matching (b := 3 * Bid + 1) fun e he => by
      have hlt := hM.1 e he; rw [length_encPair]
      have := length_encNat_le_self e.1; have := length_encNat_le_self e.2; omega
    rw [show 2 * (3 * Bid + 1) + 1 = 6 * Bid + 3 by omega] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hM_len)
  have hBz_ge : 3 * k + SW + 2 ≤ Bz := by
    have hN2 : N * N ≤ S * S := Nat.mul_le_mul hN_le hN_le
    have hSS : S ≤ S * S := Nat.le_mul_of_pos_right S (by omega)
    have : 3 * N * N = 3 * (N * N) := by ring
    have : Bz = 10 * (S * S) := by dsimp [Bz]; ring
    omega
  -- 2. Vertex duals `y` length bound:
  have hy_enc : (encIntList st.y).length ≤ N * (2 * Bz + 1) := by
    have h1 := length_encList_le encIntBin st.y (b := Bz) fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      have hi' : i < N := hInv.2.1 ▸ hi
      have hbd := hInv.2.2.2.2.2.2.2.1 i hi'
      rw [List.getD_eq_getElem _ _ hi] at hbd
      exact (length_encIntBin_of_abs_le hbd hM0_sz).trans hBz_ge
    rw [hInv.2.1] at h1; exact h1
  -- 3. Blossoms length bound:
  have hB_len : st.blossoms.length ≤ N := by
    have := hB.two_mul_length_lt (by have := hW.1; omega); omega
  have hB_elem : ∀ B ∈ st.blossoms, (encBlossom B).length ≤ 35 * Bid * Bid + Bz := by
    intro B hBm
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
    have hcy := hB.2.2.2.1 idx hidx
    have hbid : (encNat st.blossoms[idx].bid).length ≤ Bid :=
      (length_encNat_le_self _).trans (by have := (hB.1 _ (List.getElem_mem hidx)).2; omega)
    have hmems_len : st.blossoms[idx].members.length ≤ N :=
      length_nodup_lt_le (hB.2.2.1 _ (List.getElem_mem hidx)).1
        (hB.2.2.1 _ (List.getElem_mem hidx)).2.1
    have hmems_enc : (encNatList st.blossoms[idx].members).length ≤ N * (2 * Bid + 1) :=
      (length_encList_le encNat _ (b := Bid) fun v hv => (length_encNat_le_self v).trans
        (by have := (hB.2.2.1 _ (List.getElem_mem hidx)).2.1 v hv; omega)).trans
        (Nat.mul_le_mul_right _ hmems_len)
    have hcyc_lt : ∀ c ∈ st.blossoms[idx].cycle, c < Bid := fun c hc => by
      rcases hcy.2.2.2.2.1 c hc with hlt | ⟨k, hki, hkb⟩
      · omega
      · have := (hB.1 _ (List.getElem_mem (hki.trans hidx))).2; omega
    have hcyc_len : st.blossoms[idx].cycle.length ≤ Bid := length_nodup_lt_le hcy.1 hcyc_lt
    have hcyc_enc : (encNatList st.blossoms[idx].cycle).length ≤ Bid * (2 * Bid + 1) :=
      (length_encList_le encNat _ (b := Bid) fun c hc =>
        (length_encNat_le_self c).trans (le_of_lt (hcyc_lt c hc))).trans
        (Nat.mul_le_mul_right _ hcyc_len)
    have hce_enc : (encNatPairList st.blossoms[idx].cycleEdges).length ≤ Bid * (6 * Bid + 3) := by
      have h1 := length_encList_le encNatPair st.blossoms[idx].cycleEdges (b := 3 * Bid + 1)
        fun e he => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
          have hj' : j < st.blossoms[idx].cycle.length := hcy.2.2.2.1 ▸ hj
          have hes := hcy.2.2.2.2.2.2.2 j hj'
          rw [List.getD_eq_getElem _ _ hj] at hes
          have hc1 : st.blossoms[idx].cycle.getD j 0 ∈ st.blossoms[idx].cycle := by
            rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
          have hc2 : st.blossoms[idx].cycle.getD ((j + 1) % st.blossoms[idx].cycle.length) 0 ∈
              st.blossoms[idx].cycle := by
            rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
          have he1lt : st.blossoms[idx].cycleEdges[j].1 < N :=
            (hB.2.2.1 _ (List.getElem_mem hidx)).2.1 _ (hB.mem_members_of_child hidx hc1 hes.1)
          have he2lt : st.blossoms[idx].cycleEdges[j].2 < N :=
            (hB.2.2.1 _ (List.getElem_mem hidx)).2.1 _ (hB.mem_members_of_child hidx hc2 hes.2.1)
          rw [length_encPair]
          have := length_encNat_le_self st.blossoms[idx].cycleEdges[j].1
          have := length_encNat_le_self st.blossoms[idx].cycleEdges[j].2
          omega
      rw [hcy.2.2.2.1, show 2 * (3 * Bid + 1) + 1 = 6 * Bid + 3 by omega] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hcyc_len)
    have hz_enc : (encIntBin st.blossoms[idx].z).length ≤ Bz :=
      (length_encIntBin_of_abs_le (hInv.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hidx)) hM0_sz).trans
        hBz_ge
    rw [encBlossom_apply]; simp only [encBlossomFields, length_encPair]
    have h1 : N * (2 * Bid + 1) ≤ Bid * (2 * Bid + 1) := Nat.mul_le_mul_right _ hN_lt_Bid
    have h2 : Bid ≤ Bid * Bid := Nat.le_mul_of_pos_right Bid (by omega)
    have h3 : Bid * (2 * Bid + 1) = 2 * (Bid * Bid) + Bid := by ring
    have h4 : Bid * (6 * Bid + 3) = 6 * (Bid * Bid) + 3 * Bid := by ring
    have h5 : 35 * Bid * Bid = 35 * (Bid * Bid) := by ring
    have h6 : 4 ≤ Bid * Bid := by nlinarith only [hN_lt_Bid, hW.1]
    omega
  have hB_enc : (encBlossomList st.blossoms).length ≤ N * (70 * Bid * Bid + 2 * Bz + 1) := by
    have h1 := length_encList_le encBlossom st.blossoms (b := 35 * Bid * Bid + Bz) hB_elem
    rw [show 2 * (35 * Bid * Bid + Bz) + 1 = 70 * Bid * Bid + 2 * Bz + 1 by ring] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hB_len)
  -- 4. Tree length bound:
  have htn_pid_lt : ∀ tn ∈ st.tree, tn.pid < Bid := fun tn htn => by
    obtain ⟨v, hv, hs⟩ := hT.2.1 tn htn
    rcases hs ▸ hB.surface_lt_or_mem hv with hlt | ⟨B, hBm, hBb⟩
    · omega
    · have := (hB.1 B hBm).2; omega
  have hT_len : st.tree.length ≤ Bid := by
    have h := length_nodup_lt_le hT.1 fun x hx => by
      obtain ⟨tn, htn, rfl⟩ := List.mem_map.mp hx; exact htn_pid_lt tn htn
    simpa using h
  have hT_elem : ∀ tn ∈ st.tree, (encTreeNode tn).length ≤ 14 * Bid + 20 := by
    intro tn htn
    have hpid : (encNat tn.pid).length ≤ Bid :=
      (length_encNat_le_self _).trans (le_of_lt (htn_pid_lt tn htn))
    have hpar : (encOptNat tn.parent).length ≤ Bid + 1 := by
      cases hp : tn.parent with
      | none => simp [encOption_none]
      | some par =>
        obtain ⟨tpar, htpar_m, htpar_pid, _⟩ := hT.2.2.2.2.1 tn htn par hp
        rw [encOption_some, List.length_cons]
        have := length_encNat_le_self par
        have := htn_pid_lt tpar htpar_m; omega
    have hpe : (encNatPair tn.parentEdge).length ≤ 3 * Bid + 1 := by
      cases hp : tn.parent with
      | none =>
        rw [hR tn htn hp, length_encPair]; simp [encNat_apply]
      | some par =>
        obtain ⟨tpar, htpar_m, htpar_pid, _, _, he1, he2, _, _⟩ := hT.2.2.2.2.1 tn htn par hp
        obtain ⟨v1, hv1, hs1⟩ := hT.2.1 tn htn
        obtain ⟨v2, hv2, hs2⟩ := hT.2.1 tpar htpar_m
        have h1 := (hB.membersOf_nodup_and_lt (hs1 ▸ hB.surface_lt_or_mem hv1)).2.1 _ he1
        have h2 := (hB.membersOf_nodup_and_lt (hs2 ▸ hB.surface_lt_or_mem hv2)).2.1 _
          (htpar_pid.symm ▸ he2)
        rw [length_encPair]
        have := length_encNat_le_self tn.parentEdge.1
        have := length_encNat_le_self tn.parentEdge.2; omega
    have hroot : (encNat tn.root).length ≤ Bid := by
      have hP := hT.pathFromRoot_spec htn
      have hrm : tn.root ∈ pathFromRoot N st.tree tn.pid := List.mem_of_head? hP.2.2.2.1
      obtain ⟨tr, htr_m, htr_pid, _⟩ := hP.2.2.2.2.2.1 tn.root hrm
      exact (length_encNat_le_self _).trans (le_of_lt (htr_pid ▸ htn_pid_lt tr htr_m))
    rw [encTreeNode_apply]
    simp only [encTreeNodeFields, length_encPair] at hpe ⊢
    have hbool : (encBool tn.isOdd).length = 1 := by cases tn.isOdd <;> rfl
    rw [hbool]; omega
  have hT_enc : (encTreeNodeList st.tree).length ≤ Bid * (28 * Bid + 41) := by
    have h1 := length_encList_le encTreeNode st.tree (b := 14 * Bid + 20) hT_elem
    rw [show 2 * (14 * Bid + 20) + 1 = 28 * Bid + 41 by omega] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hT_len)
  have hnb_enc : (encNat st.nextBid).length ≤ Bid := (length_encNat_le_self _).trans hnext_le
  rw [encEdmondsState_apply]; simp only [encEdmondsStateFields, length_encPair]
  have hSp : ∀ d ≤ 6, S ^ d ≤ S ^ 6 := fun _ hd => Nat.pow_le_pow_right (by omega) hd
  have hS1 := hSp 1 (by omega); have hS2' := hSp 2 (by omega)
  have hS3 := hSp 3 (by omega); have hS4 := hSp 4 (by omega); have hS5 := hSp 5 (by omega)
  have hM_s : N * (6 * Bid + 3) ≤ 27 * S ^ 6 := by
    have h1 : N * (6 * Bid + 3) ≤ S * (24 * S ^ 2 + 3) :=
      Nat.mul_le_mul hN_le (by dsimp [Bid]; nlinarith only [])
    have : S * (24 * S ^ 2 + 3) = 24 * S ^ 3 + 3 * S ^ 1 := by ring
    omega
  have hy_s : N * (2 * Bz + 1) ≤ 21 * S ^ 6 := by
    have h1 : N * (2 * Bz + 1) ≤ S * (20 * S ^ 2 + 1) :=
      Nat.mul_le_mul hN_le (by dsimp [Bz]; nlinarith only [])
    have : S * (20 * S ^ 2 + 1) = 20 * S ^ 3 + S ^ 1 := by ring
    omega
  have hB_s : N * (70 * Bid * Bid + 2 * Bz + 1) ≤ 1200 * S ^ 6 := by
    have h1 : 70 * Bid * Bid + 2 * Bz + 1 = 1120 * S ^ 4 + 20 * S ^ 2 + 1 := by
      dsimp [Bid, Bz]; ring
    rw [h1]
    have h2 := Nat.mul_le_mul_right (1120 * S ^ 4 + 20 * S ^ 2 + 1) hN_le
    have h3 : S * (1120 * S ^ 4 + 20 * S ^ 2 + 1) = 1120 * S ^ 5 + 20 * S ^ 3 + S ^ 1 := by ring
    omega
  have hT_s : Bid * (28 * Bid + 41) ≤ 620 * S ^ 6 := by
    have h1 : Bid * (28 * Bid + 41) = 448 * S ^ 4 + 164 * S ^ 2 := by dsimp [Bid]; ring
    omega
  have hnb_s : Bid ≤ 4 * S ^ 6 := by
    have : Bid = 4 * S ^ 2 := by dsimp [Bid]; ring
    omega
  have hS6_ge : 1 ≤ S ^ 6 := by have := Nat.pow_le_pow_left hS2 6; omega
  omega

/-! ### Polynomial-time certificate for `decideMaxWeightMatching` -/

private theorem computableInPolyTime_commonDenomNat :
    ComputableInPolyTime commonDenomNat encMaxWeightMatching encNat := by
  unfold commonDenomNat commonDenomInt
  have hhd := intBin_natCast.comp (rat_den.comp (encMaxWeightMatching_threshold_polyTime id'))
  have htl := mapWith (encP := encBool)
    (intBin_natCast.comp (rat_den.comp
      (encWeightedEdge_weight_polyTime (snd encBool encWeightedEdge))))
    (const false) (encMaxWeightMatching_edges_polyTime id')
  exact intBin_toNat.comp (intBin_prod.comp ((cons encIntBin).comp (hhd.prod htl)))

private theorem computableInPolyTime_scaleRatInt :
    ComputableInPolyTime (fun p : ℕ × ℚ => scaleRatInt p.1 p.2)
      (encPair encNat encRat) encIntBin := by
  unfold scaleRatInt
  exact intBin_mul' (rat_num.comp (snd encNat encRat))
    (intBin_natCast.comp (binary_div' (fst encNat encRat) (rat_den.comp (snd encNat encRat))))

private theorem computableInPolyTime_doublingScale :
    ComputableInPolyTime doublingScale encUnary encIntBin := by
  unfold doublingScale
  have hexp : ComputableInPolyTime (fun n : ℕ => 3 * (2 * n) * (2 * n) + 1) encUnary encUnary :=
    unary_add' (unary_mul' (unary_mul' (const 3) (unary_mul' (const 2) id'))
      (unary_mul' (const 2) id')) (const 1)
  exact intBin_natCast.comp (binary_two_pow.comp hexp)

private theorem computableInPolyTime_edgeLookupWeight :
    ComputableInPolyTime
      (fun p : ((List WeightedEdge × ℕ) × ℤ) × (ℕ × ℕ) =>
        edgeLookupWeight p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encWeightedEdgeList encNat) encIntBin) encNatPair) encIntBin := by
  unfold edgeLookupWeight
  set encED := encPair encWeightedEdgeList encNat
  set encP := encPair encED encIntBin
  set encIn := encPair encP encNatPair
  have hedges := (fst encWeightedEdgeList encNat).comp
    ((fst encED encIntBin).comp (fst encP encNatPair))
  have hD := (snd encWeightedEdgeList encNat).comp
    ((fst encED encIntBin).comp (fst encP encNatPair))
  have hsc := (snd encED encIntBin).comp (fst encP encNatPair)
  have ha := (fst encNat encNat).comp (snd encP encNatPair)
  have hb := (snd encNat encNat).comp (snd encP encNatPair)
  have hfind : ComputableInPolyTime
      (fun p : ((List WeightedEdge × ℕ) × ℤ) × (ℕ × ℕ) =>
        p.1.1.1.find? fun e => (e.u == p.2.1 && e.v == p.2.2) || (e.u == p.2.2 && e.v == p.2.1))
      encIn (encOption encWeightedEdge) := by
    refine findWithInput hedges ?_
    have heu := encWeightedEdge_u_polyTime (snd encIn encWeightedEdge)
    have hev := encWeightedEdge_v_polyTime (snd encIn encWeightedEdge)
    have ha' := ha.comp (fst encIn encWeightedEdge)
    have hb' := hb.comp (fst encIn encWeightedEdge)
    exact bool_or' (bool_and' (beq heu ha') (beq hev hb'))
      (bool_and' (beq heu hb') (beq hev ha'))
  exact optionElimWithInput hfind (const (0 : ℤ))
    (intBin_mul' (hsc.comp (fst encIn encWeightedEdge))
      (computableInPolyTime_scaleRatInt.comp
        ((hD.comp (fst encIn encWeightedEdge)).prod
          (encWeightedEdge_weight_polyTime (snd encIn encWeightedEdge)))))

attribute [local irreducible] encMaxWeightMatching encWeightedEdge encBlossom encTreeNode
  encEdmondsState encNat encUnary encIntBin encRat in
private theorem computableInPolyTime_doubledWeightMatrix :
    ComputableInPolyTime doubledWeightMatrix encMaxWeightMatching encIntList := by
  have hn := encMaxWeightMatching_numVertices_polyTime id'
  have hN := unary_mul' (const 2) hn
  have hnBin := unary_to_binary.comp hn
  have hD := computableInPolyTime_commonDenomNat
  have hsc := computableInPolyTime_doublingScale.comp hn
  have hedges := encMaxWeightMatching_edges_polyTime id'
  have hrange : ComputableInPolyTime (fun x : MaxWeightMatchingInstance =>
      List.range (2 * x.numVertices)) encMaxWeightMatching encNatList := by
    have hr : ComputableInPolyTime (fun x : MaxWeightMatchingInstance =>
        List.range (2 * x.numVertices)) encMaxWeightMatching (encList encUnary) := range.comp hN
    have h := (map unary_to_binary).comp hr
    exact h.of_enc_eq fun x => congrArg encNatList (by simp)
  set encXU := encPair encMaxWeightMatching encNat
  have hx := (fst encMaxWeightMatching encNat).comp (fst encXU encNat)
  have hu := (snd encMaxWeightMatching encNat).comp (fst encXU encNat)
  have hv := snd encXU encNat
  have hnB := hnBin.comp hx
  have hpar := ((hedges.comp hx).prod (hD.comp hx)).prod (hsc.comp hx)
  have hcond1 := bool_and' (bool_and' (binary_lt' hu hnB) (binary_lt' hv hnB)) (bne hu hv)
  have hle_u := bool_not.comp (binary_lt' hu hnB)
  have hle_v := bool_not.comp (binary_lt' hv hnB)
  have hcond2 : ComputableInPolyTime
      (fun q : (MaxWeightMatchingInstance × ℕ) × ℕ =>
        q.1.1.numVertices ≤ q.1.2 && q.1.1.numVertices ≤ q.2 && q.1.2 != q.2)
      (encPair encXU encNat) encBool := by
    have h := bool_and' (bool_and' hle_u hle_v) (bne hu hv)
    exact h.of_enc_eq fun q => congrArg encBool (by
      simp only [Function.comp_apply]
      by_cases h1 : q.1.1.numVertices ≤ q.1.2 <;> by_cases h2 : q.1.1.numVertices ≤ q.2 <;>
        simp [h1, h2, show ¬(q.1.2 < q.1.1.numVertices) ↔ q.1.1.numVertices ≤ q.1.2 by omega,
          show ¬(q.2 < q.1.1.numVertices) ↔ q.1.1.numVertices ≤ q.2 by omega])
  have hval1 := computableInPolyTime_edgeLookupWeight.comp (hpar.prod (hu.prod hv))
  have hval2 := computableInPolyTime_edgeLookupWeight.comp
    (hpar.prod ((binary_sub' hu hnB).prod (binary_sub' hv hnB)))
  have hbody := ite' hcond1 hval1 (ite' hcond2 hval2 (const (0 : ℤ)))
  have hinner := mapWith hbody id' (hrange.comp (fst encMaxWeightMatching encNat))
  have hfull := flatMapWith hinner id' hrange
  exact hfull.of_enc_eq fun x => congrArg encIntList (by unfold doubledWeightMatrix; rfl)

attribute [local irreducible] encMaxWeightMatching encWeightedEdge encBlossom encTreeNode
  encEdmondsState encNat encUnary encIntBin encRat in
private theorem computableInPolyTime_edmondsRunGuarded :
    ComputableInPolyTime edmondsRunGuarded encMaxWeightMatching encEdmondsState := by
  unfold edmondsRunGuarded
  have hn := encMaxWeightMatching_numVertices_polyTime id'
  have hN := unary_mul' (const 2) hn
  have hW := computableInPolyTime_doubledWeightMatrix
  have hpar := hN.prod hW
  have hcount : ComputableInPolyTime edmondsIterCount encMaxWeightMatching encUnary := by
    unfold edmondsIterCount
    have hcond := bool_and' computableInPolyTime_mwmWellFormedBool
      (unary_lt' (const 0) hn)
    exact ite' hcond (unary_mul' (unary_mul' (const 3) hN) hN) (const 0)
  have hinit := computableInPolyTime_edmondsInit.comp hpar
  let S : MaxWeightMatchingInstance → ℕ := fun x =>
    2 * x.numVertices + (encIntList (doubledWeightMatrix x)).length + 2
  have hS_poly : PolyBounded (fun x => (encMaxWeightMatching x).length) S :=
    ((PolyBounded.const 2).mul hn.polyBounded).add hW.polyBounded_length |>.add (.const 2)
  have hbound_poly : PolyBounded (fun x => (encMaxWeightMatching x).length)
      (fun x => 4000 * (S x) ^ 6 + (encEdmondsState (edmondsInit (2 * x.numVertices)
        (doubledWeightMatrix x))).length) := by
    have h6 : PolyBounded (fun x => (encMaxWeightMatching x).length)
        (fun x => (S x * S x) * (S x * S x) * (S x * S x)) :=
      ((hS_poly.mul hS_poly).mul (hS_poly.mul hS_poly)).mul (hS_poly.mul hS_poly)
    have h6' : PolyBounded (fun x => (encMaxWeightMatching x).length) (fun x => (S x) ^ 6) := by
      convert h6 using 1; funext x; ring
    exact ((PolyBounded.const 4000).mul h6').add hinit.polyBounded_length
  refine iterateWith (step := fun nw st => edmondsStep nw.1 nw.2 st)
    hpar hcount hinit computableInPolyTime_edmondsStep
    (bound := fun x => 4000 * (S x) ^ 6 + (encEdmondsState (edmondsInit (2 * x.numVertices)
      (doubledWeightMatrix x))).length)
    hbound_poly (fun x i hi => ?_)
  by_cases hvalid : mwmWellFormedBool x = true ∧ 0 < x.numVertices
  · have hwf := (mwmWellFormedBool_iff x).mp hvalid.1
    have hcnt : edmondsIterCount x = 3 * (2 * x.numVertices) * (2 * x.numVertices) := by
      unfold edmondsIterCount; simp [hvalid.1, hvalid.2]
    rw [hcnt] at hi
    have hWvalid := doubledWeightMatrix_valid hwf hvalid.2
    have hInv := (edmondsRun_iter_inv hWvalid i (by omega)).1
    have hR := rootEdgeZero_iter hWvalid i (by omega)
    exact (state_enc_length_bound hWvalid hInv hR hi).trans (Nat.le_add_right _ _)
  · have hcnt : edmondsIterCount x = 0 := by
      unfold edmondsIterCount
      have hb : (mwmWellFormedBool x && decide (0 < x.numVertices)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hvalid h
      simp [hb]
    rw [hcnt] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact Nat.le_add_left _ _

attribute [local irreducible] encMaxWeightMatching encWeightedEdge encBlossom encTreeNode
  encEdmondsState encNat encUnary encIntBin encRat in
/-- `decideMaxWeightMatching` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_decideMaxWeightMatching :
    ComputableInPolyTime decideMaxWeightMatching encMaxWeightMatching encBool := by
  unfold decideMaxWeightMatching
  have hwf := computableInPolyTime_mwmWellFormedBool
  have hn := encMaxWeightMatching_numVertices_polyTime id'
  have hN := unary_mul' (const 2) hn
  have hD := computableInPolyTime_commonDenomNat
  have hsc := computableInPolyTime_doublingScale.comp hn
  have hW := computableInPolyTime_doubledWeightMatrix
  have hst := computableInPolyTime_edmondsRunGuarded
  have hthr := encMaxWeightMatching_threshold_polyTime id'
  have hlhs := intBin_mul' (intBin_mul' (const (2 : ℤ)) hsc)
    (computableInPolyTime_scaleRatInt.comp (hD.prod hthr))
  have hrhs := computableInPolyTime_matchingTotalWeight.comp
    ((hN.prod hW).prod (encEdmondsState_matching_polyTime hst))
  have hcmp := intBin_le' hlhs hrhs
  have hzero := rat_le' hthr (const (0 : ℚ))
  exact ite' (bool_not.comp hwf) (const false)
    (ite' (unary_beq hn (const 0)) hzero hcmp)

/-- **Edmonds' Maximum Weight Matching Theorem (proved under standard Lean axioms)**:
deciding whether a simple weighted undirected graph admits a matching of total weight at least a
given rational threshold belongs to `P`. -/
theorem edmonds_maxWeightMatching_mem_P_proof :
    MaxWeightMatching ∈ P encMaxWeightMatching :=
  mem_P.mpr ⟨decideMaxWeightMatching, computableInPolyTime_decideMaxWeightMatching,
    fun x => (decideMaxWeightMatching_eq_true_iff x).symm⟩

end PaperLib.Complexity.Edmonds
