module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Optimization.Combinatorial.RobustNetworkApprox
public import PaperLib.Optimization.Combinatorial.RobustNetworkEncoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import PaperLib.Optimization.LinearProgramming.EllipsoidComplexity

/-!
# Polynomial-Time `O(log |V|)` Approximation for Linear-Cost Robust Network Design

This module proves an unconditional multi-tape Turing machine polynomial-time certificate
(`Turing.MultiTapeTM.ComputableInPolyTime`) for `PaperLib.RobustNetwork.linearCostLogApprox`
and combines it with `PaperLib.RobustNetwork.isLinearCostVectorApprox_linearCostLogApprox`
to establish `PaperLib.RobustNetwork.exists_polytime_log_linearCost_approx` under standard Lean
axioms alone (zero `megatheorem` axioms).

## Main results

* `PaperLib.RobustNetwork.computableInPolyTime_linearCostLogApprox`: unconditional multi-tape
  Turing machine polynomial-time certificate for `linearCostLogApprox`.
* `PaperLib.RobustNetwork.exists_polytime_log_linearCost_approx`: unconditional existence of a
  universal constant `C > 0` (specifically `C = 144`) and a polynomial-time
  `C * log (max 2 |V|)`-approximation algorithm for dynamic linear-cost robust network design.

## References

* A. Gupta, *A note on the oblivious routing problem*, manuscript (2004).
* J. Fakcharoenphol, S. Rao, and K. Talwar, *A tight bound on approximating arbitrary metrics by
  tree metrics*, Journal of Computer and System Sciences 69(3) (2004), 485–497.
  DOI: 10.1016/j.jcss.2004.04.011.
* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313. DOI: 10.1007/s11081-005-1741-7.
* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129. DOI: 10.1145/1324215.1324242.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Cslib.Complexity
open PaperLib.Optimization.EllipsoidLP
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Local polynomial-time combinators and primitive helpers -/

private theorem binary_decide_eq {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  (bool_and' (binary_le' hf hg) (binary_le' hg hf)).of_enc_eq fun _ =>
    congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))

private theorem unary_decide_eq {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  (bool_and' (unary_le' hf hg) (unary_le' hg hf)).of_enc_eq fun _ =>
    congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))

private theorem unary_max_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encUnary :=
  ((unary_le' hf hg).ite' hg hf).of_enc_eq fun x => by
    simp only [decide_eq_true_eq]
    split_ifs with h
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]

private theorem poly_unitRow {α : Type} {encIn : α ↪ List Bool}
    {n j : α → ℕ} {v : α → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hv : ComputableInPolyTime v encIn encIntBin) :
    ComputableInPolyTime (fun x => unitRow (n x) (j x) (v x)) encIn (encList encIntBin) := by
  refine (mapWithInput (range.comp hn) ?_).of_enc_eq fun _ => rfl
  have heq := unary_decide_eq (snd encIn encUnary) (hj.comp (fst encIn encUnary))
  exact (heq.ite' (hv.comp (fst encIn encUnary)) (const 0)).of_enc_eq fun _ => by simp

private theorem poly_gridUnitRow {α : Type} {encIn : α ↪ List Bool}
    {rows cols r0 c0 : α → ℕ} {val : α → ℤ}
    (hrows : ComputableInPolyTime rows encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encUnary)
    (hr0 : ComputableInPolyTime r0 encIn encUnary)
    (hc0 : ComputableInPolyTime c0 encIn encUnary)
    (hval : ComputableInPolyTime val encIn encIntBin) :
    ComputableInPolyTime (fun x => gridUnitRow (rows x) (cols x) (r0 x) (c0 x) (val x))
      encIn (encList encIntBin) := by
  refine (flatMapWithInput (range.comp hrows) ?_).of_enc_eq fun _ => rfl
  refine mapWithInput (range.comp (hcols.comp (fst encIn encUnary))) ?_
  let encP := encPair (encPair encIn encUnary) encUnary
  have hf1 : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => p.1) encP (encPair encIn encUnary) :=
    fst (encPair encIn encUnary) encUnary
  have heqR : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => decide (p.1.2 = r0 p.1.1))
      encP encBool :=
    unary_decide_eq hf1.snd' (hr0.comp hf1.fst')
  have heqC : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => decide (p.2 = c0 p.1.1))
      encP encBool :=
    unary_decide_eq (snd (encPair encIn encUnary) encUnary) (hc0.comp hf1.fst')
  have hand : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => decide (p.1.2 = r0 p.1.1) && decide (p.2 = c0 p.1.1))
      encP encBool :=
    bool_and' heqR heqC
  exact (hand.ite' (hval.comp hf1.fst') (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq fun _ => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply]

private theorem poly_edgeIncInt {α : Type} {encIn : α ↪ List Bool}
    {edges : α → List (ℕ × ℕ)} {e v : α → ℕ}
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encNat encNat)))
    (he : ComputableInPolyTime e encIn encUnary)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => edgeIncInt (edges x) (e x) (v x)) encIn encIntBin := by
  have hep : ComputableInPolyTime (fun x => (edges x).getD (e x) (0, 0))
      encIn (encPair encNat encNat) :=
    listGetDWithInput hedges he (0, 0)
  have h1 : ComputableInPolyTime
      (fun x => if ((edges x).getD (e x) (0, 0)).1 = v x then (1 : ℤ) else 0) encIn encIntBin :=
    ((binary_decide_eq hep.fst' hv).ite' (const (encOut := encIntBin) (1 : ℤ))
      (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq fun _ => by simp
  have h2 : ComputableInPolyTime
      (fun x => if ((edges x).getD (e x) (0, 0)).2 = v x then (1 : ℤ) else 0) encIn encIntBin :=
    ((binary_decide_eq hep.snd' hv).ite' (const (encOut := encIntBin) (1 : ℤ))
      (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq fun _ => by simp
  exact (intBin_sub' h1 h2).of_enc_eq fun _ => rfl

/-! ### 2. Polynomial-time active vertices, reachability, active auxiliaries, and cost clearing -/

private theorem poly_activeVerts :
    ComputableInPolyTime activeVerts encEncodedNetwork (encList encNat) := by
  have h : activeVerts = fun N => N.edges.flatMap fun e => [e.1, e.2] := rfl
  rw [h]
  fun_prop

private theorem poly_activeVerts' {α : Type} {encIn : α ↪ List Bool} {f : α → EncodedNetwork}
    (hf : ComputableInPolyTime f encIn encEncodedNetwork) :
    ComputableInPolyTime (fun x => activeVerts (f x)) encIn (encList encNat) :=
  poly_activeVerts.comp hf

private theorem poly_reachStep :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × List Bool => reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) (encList encBool))
      (encList encBool) := by
  let encP :=
    encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) (encList encBool)
  have hV : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × List Bool => p.1.2)
      encP (encList encNat) := (fst _ _).snd'
  have hE : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × List Bool => p.1.1)
      encP (encList (encPair encNat encNat)) := (fst _ _).fst'
  have hR : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × List Bool => p.2)
      encP (encList encBool) := snd _ _
  refine (mapWithInput hV ?_).of_enc_eq fun _ => rfl
  -- Inside `V.map fun v => (List.range V.length).any fun i => ...`
  refine anyWithInput (range.comp ((length (enc := encNat)).comp (hV.comp (fst _ _)))) ?_
  let encQ := encPair (encPair encP encNat) encUnary
  have hRi : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ => q.1.1.2.getD q.2 false)
      encQ encBool :=
    listGetDWithInput (hR.comp ((fst _ _).fst')) (snd _ _) false
  have hVi : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ => q.1.1.1.2.getD q.2 0)
      encQ encNat :=
    listGetDWithInput (hV.comp ((fst _ _).fst')) (snd _ _) 0
  have hv : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ => q.1.2) encQ encNat :=
    (fst _ _).snd'
  have hEqV := binary_decide_eq hVi hv
  have hAnyE : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ =>
        q.1.1.1.1.any fun e =>
          (decide (e.1 = q.1.1.1.2.getD q.2 0) && decide (e.2 = q.1.2)) ||
          (decide (e.2 = q.1.1.1.2.getD q.2 0) && decide (e.1 = q.1.2)))
      encQ encBool := by
    refine anyWithInput (hE.comp ((fst _ _).fst')) ?_
    have he1 : ComputableInPolyTime
        (fun r : ((((List (ℕ × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ) × (ℕ × ℕ) => r.2.1)
        (encPair encQ (encPair encNat encNat)) encNat := (snd _ _).fst'
    have he2 : ComputableInPolyTime
        (fun r : ((((List (ℕ × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ) × (ℕ × ℕ) => r.2.2)
        (encPair encQ (encPair encNat encNat)) encNat := (snd _ _).snd'
    have hVi' := hVi.comp (fst encQ (encPair encNat encNat))
    have hv' := hv.comp (fst encQ (encPair encNat encNat))
    exact bool_or'
      (bool_and' (binary_decide_eq he1 hVi') (binary_decide_eq he2 hv'))
      (bool_and' (binary_decide_eq he2 hVi') (binary_decide_eq he1 hv'))
  exact bool_and' hRi (bool_or' hEqV hAnyE)

private theorem length_encList_encBool (l : List Bool) :
    (encList encBool l).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons, ih]
      have hb : (encBool b).length = 1 := by cases b <;> rfl
      omega

private theorem length_reachStep (edges : List (ℕ × ℕ)) (V : List ℕ) (R : List Bool) :
    (reachStep edges V R).length = V.length :=
  reachStep_length edges V R

private theorem poly_reachBools :
    ComputableInPolyTime (fun p : EncodedNetwork × ℕ => reachBools p.1 p.2)
      (encPair encEncodedNetwork encNat) (encList encBool) := by
  let encP := encPair encEncodedNetwork encNat
  let step : List (ℕ × ℕ) × List ℕ → List Bool → ℕ → List Bool :=
    fun ev acc _ => reachStep ev.1 ev.2 acc
  have hE : ComputableInPolyTime (fun p : EncodedNetwork × ℕ => p.1.edges)
      encP (encList (encPair encNat encNat)) := by fun_prop
  have hV : ComputableInPolyTime (fun p : EncodedNetwork × ℕ => activeVerts p.1)
      encP (encList encNat) := poly_activeVerts' (fst _ _)
  have hinit : ComputableInPolyTime
      (fun p : EncodedNetwork × ℕ => (activeVerts p.1).map fun v => decide (v = p.2))
      encP (encList encBool) :=
    mapWithInput hV (binary_decide_eq (snd _ _) ((snd _ _).comp (fst _ _)))
  have hrange : ComputableInPolyTime (fun p : EncodedNetwork × ℕ => List.range (p.1.edges.length +
    1))
      encP (encList encUnary) :=
    range.comp (unary_add' ((length (enc := encPair encNat encNat)).comp hE) (const 1))
  have hstep : ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ) × List ℕ) × List Bool) × ℕ => step q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encList (encPair encNat encNat)) (encList encNat))
        (encList encBool)) encUnary)
      (encList encBool) :=
    poly_reachStep.comp (fst _ _)
  have hlen_V : ∀ N : EncodedNetwork, (activeVerts N).length = 2 * N.edges.length :=
    activeVerts_length
  refine (foldlWith (encA := encUnary) (encB := encList encBool) (encL := encList encUnary)
    (encP := encPair (encList (encPair encNat encNat)) (encList encNat))
    (step := step) (hE.prod hV) hrange hinit hstep
    (B := fun p => 6 * p.1.edges.length + 1)
    (by
      obtain ⟨c, k, hck⟩ := hE.polyBounded_length.exists_le
      refine PolyBounded.of_forall_le (6 * c + 1) k fun p => ?_
      have h1 : p.1.edges.length ≤ (encList (encPair encNat encNat) p.1.edges).length :=
        length_le_length_encList _ _
      have h2 := hck p
      have h3 : 1 ≤ ((encP p).length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)
    (fun p i _ => ?_)).of_enc_eq fun _ => rfl
  have hinv : ∀ (l : List ℕ) (acc : List Bool),
      acc.length = (activeVerts p.1).length →
      (l.foldl (step (p.1.edges, activeVerts p.1)) acc).length = (activeVerts p.1).length := by
    intro l
    induction l with
    | nil => intro _ h; exact h
    | cons _ xs ih =>
        intro acc _
        rw [List.foldl_cons]
        exact ih _ (length_reachStep _ _ _)
  rw [length_encList_encBool, hinv _ _ (by simp), hlen_V]
  omega

private theorem poly_isCommConnected :
    ComputableInPolyTime (fun p : EncodedNetwork × (ℕ × ℕ) => isCommConnected p.1 p.2.1 p.2.2)
      (encPair encEncodedNetwork (encPair encNat encNat)) encBool := by
  let encP := encPair encEncodedNetwork (encPair encNat encNat)
  have hN : ComputableInPolyTime (fun p : EncodedNetwork × (ℕ × ℕ) => p.1)
      encP encEncodedNetwork := fst _ _
  have hs : ComputableInPolyTime (fun p : EncodedNetwork × (ℕ × ℕ) => p.2.1) encP encNat :=
    (snd _ _).fst'
  have ht : ComputableInPolyTime (fun p : EncodedNetwork × (ℕ × ℕ) => p.2.2) encP encNat :=
    (snd _ _).snd'
  have hV := poly_activeVerts' hN
  have hR := poly_reachBools.comp (hN.prod hs)
  have hany : ComputableInPolyTime
      (fun p : EncodedNetwork × (ℕ × ℕ) =>
        (List.range (activeVerts p.1).length).any fun i =>
          (reachBools p.1 p.2.1).getD i false && decide ((activeVerts p.1).getD i 0 = p.2.2))
      encP encBool := by
    refine anyWithInput (range.comp ((length (enc := encNat)).comp hV)) ?_
    exact bool_and' (listGetDWithInput (hR.comp (fst _ _)) (snd _ _) false)
      (binary_decide_eq (listGetDWithInput (hV.comp (fst _ _)) (snd _ _) 0) (ht.comp (fst _ _)))
  exact (bool_or' (binary_decide_eq hs ht) hany).of_enc_eq fun _ => rfl

private theorem poly_isCommConnected' {α : Type} {encIn : α ↪ List Bool}
    {N : α → EncodedNetwork} {s t : α → ℕ}
    (hN : ComputableInPolyTime N encIn encEncodedNetwork)
    (hs : ComputableInPolyTime s encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => isCommConnected (N x) (s x) (t x)) encIn encBool :=
  poly_isCommConnected.comp (hN.prod (hs.prod ht))

private theorem foldl_max_le_bound {α : Type*} (f : α → ℕ) (l : List α) {init B : ℕ}
    (hinit : init ≤ B) (hf : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun a x => max a (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      rw [List.foldl_cons]
      exact ih (max_le hinit (hf x List.mem_cons_self))
        fun y hy => hf y (List.mem_cons_of_mem _ hy)

private theorem poly_maxRowLen :
    ComputableInPolyTime maxRowLen LPFeasibility.encSystem encUnary := by
  have hcoeffs : ComputableInPolyTime LinearInequality.coeffs encLinearInequality
      (encList encIntBin) := by fun_prop
  refine (foldlWith (encA := encLinearInequality) (encB := encUnary)
    (encL := LPFeasibility.encSystem) (encP := encUnary)
    (step := fun _ acc c => max acc c.coeffs.length)
    (const 0) id' (const 0)
    (unary_max_poly ((fst _ _).snd') ((length (enc := encIntBin)).comp (hcoeffs.comp (snd _ _))))
    (B := fun C => (LPFeasibility.encSystem C).length + 1)
    (by refine PolyBounded.of_forall_le 2 1 fun C => ?_; simp only [pow_one]; omega)
    (fun C i _ => ?_)).of_enc_eq fun _ => rfl
  simp only [encUnary_apply, List.length_replicate]
  refine foldl_max_le_bound (fun c : LinearInequality => c.coeffs.length) (C.take i)
    (Nat.zero_le _) fun c hc => ?_
  have hcC := List.mem_of_mem_take hc
  have h1 : c.coeffs.length ≤ (encList encIntBin c.coeffs).length :=
    length_le_length_encList _ _
  have h2 : (encList encIntBin c.coeffs).length ≤ (encLinearInequality c).length := by
    change (encList encIntBin c.coeffs).length ≤
      (encPair (encList encIntBin) encIntBin (c.coeffs, c.bound)).length
    rw [length_encPair]; dsimp only; omega
  have h3 : (encLinearInequality c).length ≤ (LPFeasibility.encSystem C).length :=
    length_le_encList_of_mem encLinearInequality hcC
  omega

private theorem poly_activeAux {α : Type} {encIn : α ↪ List Bool}
    {P : α → EncodedPolytope} {k : α → ℕ}
    (hP : ComputableInPolyTime P encIn encEncodedPolytope)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => activeAux (P x) (k x)) encIn encUnary := by
  have hC : ComputableInPolyTime (fun x => (P x).constraints) encIn LPFeasibility.encSystem :=
    (show ComputableInPolyTime EncodedPolytope.constraints encEncodedPolytope
      LPFeasibility.encSystem by fun_prop).comp hP
  have hA : ComputableInPolyTime (fun x => (P x).numAux) encIn encNat :=
    (show ComputableInPolyTime EncodedPolytope.numAux encEncodedPolytope encNat by fun_prop).comp hP
  have hsub : ComputableInPolyTime (fun x => maxRowLen (P x).constraints - k x) encIn encUnary :=
    unary_sub.comp ((poly_maxRowLen.comp hC).prod hk)
  exact (binary_min_unary' hsub hA).of_enc_eq fun x => by
    rw [activeAux_eq_min, Nat.min_comm]

private theorem poly_ratDenomProd :
    ComputableInPolyTime ratDenomProd (encList encRat) encNat := by
  refine (foldlWith (encA := encRat) (encB := encNat) (encL := encList encRat)
    (encP := encUnary) (step := fun _ acc q => acc * q.den)
    (const 0) id' (const 1)
    (binary_mul' ((fst _ _).snd') (rat_den.comp (snd _ _)))
    (B := fun qs => (encList encRat qs).length + 1)
    (by refine PolyBounded.of_forall_le 2 1 fun qs => ?_; simp only [pow_one]; omega)
    (fun qs i _ => ?_)).of_enc_eq fun _ => rfl
  have hinv : ∀ l : List ℚ,
      (l.foldl (fun acc (q : ℚ) => acc * q.den) 1).size ≤ (encList encRat l).length + 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l q ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen : (encList encRat (l ++ [q])).length =
            (encList encRat l).length + (2 * (encRat q).length + 1) := by
          simp only [encList_append, List.length_append, encList_cons, encList_nil,
            List.append_nil, length_frame]
        have hmul := Nat.size_mul_le (l.foldl (fun acc (q : ℚ) => acc * q.den) 1) q.den
        have hden : q.den.size ≤ (encRat q).length := by
          rw [encRat_apply, encRatData, length_encPair]
          have hs : q.den.size = (encNat q.den).length := by
            rw [encNat_apply, Nat.size_eq_bits_len]
          dsimp only; omega
        omega
  have htake : (encList encRat (qs.take i)).length ≤ (encList encRat qs).length := by
    calc (encList encRat (qs.take i)).length
        ≤ (encList encRat (qs.take i)).length + (encList encRat (qs.drop i)).length :=
          Nat.le_add_right _ _
      _ = (encList encRat (qs.take i ++ qs.drop i)).length := by
          simp only [encList_append, List.length_append]
      _ = (encList encRat qs).length := by rw [List.take_append_drop]
  have hsize : (encNat ((qs.take i).foldl (fun acc (q : ℚ) => acc * q.den) 1)).length =
      ((qs.take i).foldl (fun acc (q : ℚ) => acc * q.den) 1).size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
  rw [hsize]
  exact (hinv (qs.take i)).trans (by omega)

private theorem poly_clearRatList :
    ComputableInPolyTime clearRatList (encList encRat) (encList encIntBin) := by
  refine (mapWithInput id' ?_).of_enc_eq fun _ => rfl
  have hD : ComputableInPolyTime (fun p : List ℚ × ℚ => ratDenomProd p.1)
      (encPair (encList encRat) encRat) encNat :=
    poly_ratDenomProd.comp (fst _ _)
  have hq : ComputableInPolyTime (fun p : List ℚ × ℚ => p.2)
      (encPair (encList encRat) encRat) encRat := snd _ _
  exact intBin_mul' (rat_num.comp hq) (intBin_natCast.comp (binary_div' hD (rat_den.comp hq)))

/-! ### 3. Modular polynomial-time certificates for the 5 constraint blocks of `staticRoutingLP` -/

attribute [local fun_prop] poly_unitRow poly_gridUnitRow poly_edgeIncInt poly_activeVerts'
  poly_isCommConnected' poly_activeAux

private def lpNVars (inst : EncodedLinearCostInstance) : ℕ :=
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  m + 2 * k * m + m * R

private def lpNonnegRows (inst : EncodedLinearCostInstance) : List LinearInequality :=
  let nVars := lpNVars inst
  (List.range nVars).map fun idx => ⟨unitRow nVars idx (-1), 0⟩

private def lpFlowRows (inst : EncodedLinearCostInstance) : List LinearInequality :=
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  let V := activeVerts inst.network
  let zU := List.replicate m (0 : ℤ)
  let zPi := List.replicate (m * R) (0 : ℤ)
  (List.range k).flatMap fun h =>
    let st := inst.network.commodities.getD h (0, 0)
    let conn := isCommConnected inst.network st.1 st.2
    V.flatMap fun v =>
      let rhs : ℤ :=
        if conn then (if st.1 = v then (1 : ℤ) else 0) - (if st.2 = v then (1 : ℤ) else 0)
        else 0
      let posF := (List.range k).flatMap fun h' =>
        (List.range m).map fun e => if h' = h then edgeIncInt inst.network.edges e v else 0
      let posG := (List.range k).flatMap fun h' =>
        (List.range m).map fun e => if h' = h then -(edgeIncInt inst.network.edges e v) else 0
      let negF := (List.range k).flatMap fun h' =>
        (List.range m).map fun e => if h' = h then -(edgeIncInt inst.network.edges e v) else 0
      let negG := (List.range k).flatMap fun h' =>
        (List.range m).map fun e => if h' = h then edgeIncInt inst.network.edges e v else 0
      [⟨zU ++ posF ++ posG ++ zPi, rhs⟩, ⟨zU ++ negF ++ negG ++ zPi, -rhs⟩]

private def lpDemandRows (inst : EncodedLinearCostInstance) : List LinearInequality :=
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  let zU := List.replicate m (0 : ℤ)
  (List.range m).flatMap fun e =>
    (List.range k).map fun h =>
      let fg := gridUnitRow k m h e 1
      let piBlock := (List.range m).flatMap fun e' =>
        (List.range R).map fun r =>
          if e' = e then -((inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD h 0) else 0
      ⟨zU ++ fg ++ fg ++ piBlock, 0⟩

private def lpAuxRows (inst : EncodedLinearCostInstance) : List LinearInequality :=
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  let A := activeAux inst.polytope k
  let zU := List.replicate m (0 : ℤ)
  let zFG := List.replicate (k * m) (0 : ℤ)
  (List.range m).flatMap fun e =>
    (List.range A).flatMap fun a =>
      let posPi := (List.range m).flatMap fun e' =>
        (List.range R).map fun r =>
          if e' = e then (inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD (k + a) 0 else 0
      let negPi := (List.range m).flatMap fun e' =>
        (List.range R).map fun r =>
          if e' = e then -((inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD (k + a) 0) else 0
      [⟨zU ++ zFG ++ zFG ++ posPi, 0⟩, ⟨zU ++ zFG ++ zFG ++ negPi, 0⟩]

private def lpCapRows (inst : EncodedLinearCostInstance) : List LinearInequality :=
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  let zFG := List.replicate (k * m) (0 : ℤ)
  (List.range m).map fun e =>
    let piBlock := (List.range m).flatMap fun e' =>
      (List.range R).map fun r =>
        if e' = e then (inst.polytope.constraints.getD r ⟨[], 0⟩).bound else 0
    ⟨unitRow m e (-1) ++ zFG ++ zFG ++ piBlock, 0⟩

private def lpAllRows (inst : EncodedLinearCostInstance) : List LinearInequality :=
  lpNonnegRows inst ++ lpFlowRows inst ++ lpDemandRows inst ++ lpAuxRows inst ++ lpCapRows inst

private def lpObj (inst : EncodedLinearCostInstance) : List ℤ :=
  clearRatList inst.costs

private theorem poly_lpNVars :
    ComputableInPolyTime lpNVars encEncodedLinearCostInstance encUnary := by
  have h : lpNVars = fun inst =>
      inst.network.edges.length + 2 * inst.network.commodities.length * inst.network.edges.length +
      inst.network.edges.length * inst.polytope.constraints.length := rfl
  rw [h]; fun_prop

private theorem poly_linearInequality_mk :
    ComputableInPolyTime (fun p : List ℤ × ℤ => LinearInequality.mk p.1 p.2)
      (encPair (encList encIntBin) encIntBin) encLinearInequality := by
  fun_prop

private theorem poly_nonneg_rows_gen {α : Type} {encIn : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime
      (fun x => (List.range (n x)).map fun idx => LinearInequality.mk (unitRow (n x) idx (-1)) 0)
      encIn LPFeasibility.encSystem := by
  refine mapWithInput (range.comp hn) ?_
  have hu : ComputableInPolyTime (fun p : α × ℕ => unitRow (n p.1) p.2 (-1))
      (encPair encIn encUnary) (encList encIntBin) :=
    poly_unitRow (hn.comp (fst encIn encUnary)) (snd encIn encUnary)
      (const (encOut := encIntBin) (-1 : ℤ))
  exact (poly_linearInequality_mk.comp (hu.prod (const (encOut := encIntBin) (0 : ℤ)))).of_enc_eq
    fun _ => rfl

private theorem poly_lpNonnegRows :
    ComputableInPolyTime lpNonnegRows encEncodedLinearCostInstance LPFeasibility.encSystem :=
  poly_nonneg_rows_gen poly_lpNVars

private theorem poly_unary_ite_int {α : Type} {encIn : α ↪ List Bool}
    {a b : α → ℕ} {t f : α → ℤ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (ht : ComputableInPolyTime t encIn encIntBin)
    (hf : ComputableInPolyTime f encIn encIntBin) :
    ComputableInPolyTime (fun x => if a x = b x then t x else f x) encIn encIntBin :=
  ((unary_decide_eq ha hb).ite' ht hf).of_enc_eq fun _ => by simp

private theorem poly_binary_ite_int {α : Type} {encIn : α ↪ List Bool}
    {a b : α → ℕ} {t f : α → ℤ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (ht : ComputableInPolyTime t encIn encIntBin)
    (hf : ComputableInPolyTime f encIn encIntBin) :
    ComputableInPolyTime (fun x => if a x = b x then t x else f x) encIn encIntBin :=
  ((binary_decide_eq ha hb).ite' ht hf).of_enc_eq fun _ => by simp

attribute [local fun_prop] poly_unary_ite_int poly_binary_ite_int

private theorem poly_lpFlowRows :
    ComputableInPolyTime lpFlowRows encEncodedLinearCostInstance LPFeasibility.encSystem := by
  have h : lpFlowRows = fun inst =>
      (List.range inst.network.commodities.length).flatMap fun h =>
        (activeVerts inst.network).flatMap fun v =>
          let st := inst.network.commodities.getD h (0, 0)
          let rhs : ℤ :=
            if isCommConnected inst.network st.1 st.2 then
              (if st.1 = v then (1 : ℤ) else 0) - (if st.2 = v then (1 : ℤ) else 0)
            else 0
          let posF := (List.range inst.network.commodities.length).flatMap fun h' =>
            (List.range inst.network.edges.length).map fun e =>
              if h' = h then edgeIncInt inst.network.edges e v else 0
          let posG := (List.range inst.network.commodities.length).flatMap fun h' =>
            (List.range inst.network.edges.length).map fun e =>
              if h' = h then -(edgeIncInt inst.network.edges e v) else 0
          let negF := (List.range inst.network.commodities.length).flatMap fun h' =>
            (List.range inst.network.edges.length).map fun e =>
              if h' = h then -(edgeIncInt inst.network.edges e v) else 0
          let negG := (List.range inst.network.commodities.length).flatMap fun h' =>
            (List.range inst.network.edges.length).map fun e =>
              if h' = h then edgeIncInt inst.network.edges e v else 0
          [LinearInequality.mk
              (List.replicate inst.network.edges.length (0 : ℤ) ++ posF ++ posG ++
                List.replicate (inst.network.edges.length * inst.polytope.constraints.length) 0)
              rhs,
           LinearInequality.mk
              (List.replicate inst.network.edges.length (0 : ℤ) ++ negF ++ negG ++
                List.replicate (inst.network.edges.length * inst.polytope.constraints.length) 0)
              (-rhs)] := rfl
  rw [h]
  fun_prop

private theorem poly_lpDemandRows :
    ComputableInPolyTime lpDemandRows encEncodedLinearCostInstance LPFeasibility.encSystem := by
  have h : lpDemandRows = fun inst =>
      (List.range inst.network.edges.length).flatMap fun e =>
        (List.range inst.network.commodities.length).map fun h =>
          let fg := gridUnitRow inst.network.commodities.length inst.network.edges.length h e 1
          let piBlock := (List.range inst.network.edges.length).flatMap fun e' =>
            (List.range inst.polytope.constraints.length).map fun r =>
              if e' = e then -((inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD h 0) else 0
          LinearInequality.mk
            (List.replicate inst.network.edges.length (0 : ℤ) ++ fg ++ fg ++ piBlock) 0 := rfl
  rw [h]
  fun_prop

private theorem poly_zeroIntPrefix :
    ComputableInPolyTime
      (fun inst : EncodedLinearCostInstance =>
        List.replicate inst.network.edges.length (0 : ℤ) ++
        List.replicate (inst.network.commodities.length * inst.network.edges.length) (0 : ℤ) ++
        List.replicate (inst.network.commodities.length * inst.network.edges.length) (0 : ℤ))
      encEncodedLinearCostInstance (encList encIntBin) := by
  have hm : ComputableInPolyTime (fun inst : EncodedLinearCostInstance => inst.network.edges.length)
      encEncodedLinearCostInstance encUnary := by fun_prop
  have hk : ComputableInPolyTime
      (fun inst : EncodedLinearCostInstance => inst.network.commodities.length)
      encEncodedLinearCostInstance encUnary := by fun_prop
  have hzU : ComputableInPolyTime
      (fun inst : EncodedLinearCostInstance => List.replicate inst.network.edges.length (0 : ℤ))
      encEncodedLinearCostInstance (encList encIntBin) :=
    replicate hm (const (encOut := encIntBin) (0 : ℤ))
  have hzFG : ComputableInPolyTime
      (fun inst : EncodedLinearCostInstance =>
        List.replicate (inst.network.commodities.length * inst.network.edges.length) (0 : ℤ))
      encEncodedLinearCostInstance (encList encIntBin) :=
    replicate (unary_mul.comp (hk.prod hm)) (const (encOut := encIntBin) (0 : ℤ))
  exact (listAppend encIntBin).comp (((listAppend encIntBin).comp (hzU.prod hzFG)).prod hzFG)

private theorem poly_auxPiBlock :
    ComputableInPolyTime
      (fun p : (EncodedLinearCostInstance × ℕ) × ℕ =>
        (List.range p.1.1.network.edges.length).flatMap fun e' =>
          (List.range p.1.1.polytope.constraints.length).map fun r =>
            if e' = p.1.2 then
              (p.1.1.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD
                (p.1.1.network.commodities.length + p.2) 0
            else 0)
      (encPair (encPair encEncodedLinearCostInstance encUnary) encUnary) (encList encIntBin) := by
  fun_prop

private theorem poly_auxPiBlockNeg :
    ComputableInPolyTime
      (fun p : (EncodedLinearCostInstance × ℕ) × ℕ =>
        (List.range p.1.1.network.edges.length).flatMap fun e' =>
          (List.range p.1.1.polytope.constraints.length).map fun r =>
            if e' = p.1.2 then
              -((p.1.1.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD
                (p.1.1.network.commodities.length + p.2) 0)
            else 0)
      (encPair (encPair encEncodedLinearCostInstance encUnary) encUnary) (encList encIntBin) := by
  fun_prop

private theorem poly_pair_list {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x => [f x, g x]) encA (encList encB) := by
  fun_prop

private theorem poly_aux_rows_gen {α : Type} {encIn : α ↪ List Bool}
    {m aLen : α → ℕ} {pre : α → List ℤ} {posPi negPi : α → ℕ → ℕ → List ℤ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (haLen : ComputableInPolyTime aLen encIn encUnary)
    (hpre : ComputableInPolyTime pre encIn (encList encIntBin))
    (hpos : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => posPi p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encUnary) encUnary) (encList encIntBin))
    (hneg : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => negPi p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encUnary) encUnary) (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => (List.range (m x)).flatMap fun e =>
        (List.range (aLen x)).flatMap fun a =>
          [LinearInequality.mk (pre x ++ posPi x e a) 0,
           LinearInequality.mk (pre x ++ negPi x e a) 0])
      encIn LPFeasibility.encSystem := by
  refine flatMapWithInput (range.comp hm) ?_
  refine flatMapWithInput (range.comp (haLen.comp (fst encIn encUnary))) ?_
  let encP := encPair (encPair encIn encUnary) encUnary
  have hpreP : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => pre p.1.1) encP (encList encIntBin) :=
    hpre.comp (fst (encPair encIn encUnary) encUnary).fst'
  have hc1 := (listAppend encIntBin).comp (hpreP.prod hpos)
  have hc2 := (listAppend encIntBin).comp (hpreP.prod hneg)
  have hi1 := poly_linearInequality_mk.comp (hc1.prod (const (encOut := encIntBin) (0 : ℤ)))
  have hi2 := poly_linearInequality_mk.comp (hc2.prod (const (encOut := encIntBin) (0 : ℤ)))
  exact (poly_pair_list hi1 hi2).of_enc_eq fun _ => rfl

private theorem poly_lpAuxRows :
    ComputableInPolyTime lpAuxRows encEncodedLinearCostInstance LPFeasibility.encSystem := by
  have hm : ComputableInPolyTime (fun inst : EncodedLinearCostInstance => inst.network.edges.length)
      encEncodedLinearCostInstance encUnary := by fun_prop
  have hA : ComputableInPolyTime
      (fun inst : EncodedLinearCostInstance =>
        activeAux inst.polytope inst.network.commodities.length)
      encEncodedLinearCostInstance encUnary := by fun_prop
  exact poly_aux_rows_gen hm hA poly_zeroIntPrefix poly_auxPiBlock poly_auxPiBlockNeg

private theorem poly_capPiBlock :
    ComputableInPolyTime
      (fun p : EncodedLinearCostInstance × ℕ =>
        (List.range p.1.network.edges.length).flatMap fun e' =>
          (List.range p.1.polytope.constraints.length).map fun r =>
            if e' = p.2 then (p.1.polytope.constraints.getD r ⟨[], 0⟩).bound else 0)
      (encPair encEncodedLinearCostInstance encUnary) (encList encIntBin) := by
  fun_prop

private theorem poly_cap_rows_gen {α : Type} {encIn : α ↪ List Bool}
    {m k : α → ℕ} {piBlock : α → ℕ → List ℤ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hpi : ComputableInPolyTime (fun p : α × ℕ => piBlock p.1 p.2)
      (encPair encIn encUnary) (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => (List.range (m x)).map fun e =>
        let zFG := List.replicate (k x * m x) (0 : ℤ)
        LinearInequality.mk (unitRow (m x) e (-1) ++ zFG ++ zFG ++ piBlock x e) 0)
      encIn LPFeasibility.encSystem := by
  refine mapWithInput (range.comp hm) ?_
  let encP := encPair encIn encUnary
  have hx : ComputableInPolyTime (fun p : α × ℕ => p.1) encP encIn := fst encIn encUnary
  have he : ComputableInPolyTime (fun p : α × ℕ => p.2) encP encUnary := snd encIn encUnary
  have hunit : ComputableInPolyTime (fun p : α × ℕ => unitRow (m p.1) p.2 (-1))
      encP (encList encIntBin) :=
    poly_unitRow (hm.comp hx) he (const (encOut := encIntBin) (-1 : ℤ))
  have hzFG : ComputableInPolyTime (fun p : α × ℕ => List.replicate (k p.1 * m p.1) (0 : ℤ))
      encP (encList encIntBin) :=
    replicate (unary_mul.comp ((hk.comp hx).prod (hm.comp hx)))
      (const (encOut := encIntBin) (0 : ℤ))
  have hcoeffs := (listAppend encIntBin).comp
    (((listAppend encIntBin).comp (((listAppend encIntBin).comp (hunit.prod hzFG)).prod hzFG)).prod
      hpi)
  exact (poly_linearInequality_mk.comp (hcoeffs.prod (const (encOut :=
    encIntBin) (0 : ℤ)))).of_enc_eq
    fun _ => rfl

private theorem poly_lpCapRows :
    ComputableInPolyTime lpCapRows encEncodedLinearCostInstance LPFeasibility.encSystem := by
  have hm : ComputableInPolyTime (fun inst : EncodedLinearCostInstance => inst.network.edges.length)
      encEncodedLinearCostInstance encUnary := by fun_prop
  have hk : ComputableInPolyTime
      (fun inst : EncodedLinearCostInstance => inst.network.commodities.length)
      encEncodedLinearCostInstance encUnary := by fun_prop
  exact poly_cap_rows_gen hm hk poly_capPiBlock

private theorem poly_lpAllRows :
    ComputableInPolyTime lpAllRows encEncodedLinearCostInstance LPFeasibility.encSystem := by
  unfold lpAllRows
  have ha := listAppend encLinearInequality
  exact ha.comp
    ((ha.comp ((ha.comp ((ha.comp (poly_lpNonnegRows.prod poly_lpFlowRows)).prod
      poly_lpDemandRows)).prod poly_lpAuxRows)).prod poly_lpCapRows)

private theorem poly_lpObj :
    ComputableInPolyTime lpObj encEncodedLinearCostInstance (encList encIntBin) :=
  poly_clearRatList.comp (show ComputableInPolyTime EncodedLinearCostInstance.costs
    encEncodedLinearCostInstance (encList encRat) by fun_prop)

private theorem linearCostLogApprox_eq (inst : EncodedLinearCostInstance) :
    linearCostLogApprox inst =
      (lpMinimize (lpNVars inst) (lpAllRows inst) (lpObj inst)).elim
        (List.replicate inst.network.edges.length (0 : ℚ))
        (fun z => z.take inst.network.edges.length) := by
  rw [linearCostLogApprox_eq_elim]
  rfl

/-! ### 4. Main unconditional polynomial-time approximation theorems -/

private theorem poly_take_or_zero {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {sol : α → Option (List ℚ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hsol : ComputableInPolyTime sol encIn (encOption (encList encRat))) :
    ComputableInPolyTime
      (fun x => (sol x).elim (List.replicate (m x) (0 : ℚ)) (fun z => z.take (m x)))
      encIn (encList encRat) :=
  optionElimWithInput (body := fun x z => z.take (m x)) hsol
    (replicate hm (const (encOut := encRat) (0 : ℚ)))
    (listTakeWithInput (snd encIn (encList encRat)) (hm.comp (fst encIn (encList encRat))))

/-- **Unconditional polynomial-time certificate for `linearCostLogApprox`**: solving the dualized
connected-static routing LP via Khachiyan's ellipsoid LP minimizer runs in polynomial time on
multi-tape Turing machines. -/
theorem computableInPolyTime_linearCostLogApprox :
    ComputableInPolyTime linearCostLogApprox encEncodedLinearCostInstance (encList encRat) := by
  have hm : ComputableInPolyTime (fun inst : EncodedLinearCostInstance => inst.network.edges.length)
      encEncodedLinearCostInstance encUnary := by fun_prop
  have hsol : ComputableInPolyTime
      (fun inst : EncodedLinearCostInstance =>
        lpMinimize (lpNVars inst) (lpAllRows inst) (lpObj inst))
      encEncodedLinearCostInstance (encOption (encList encRat)) :=
    (computableInPolyTime_lpMinimize.comp
      ((poly_lpNVars.prod poly_lpAllRows).prod poly_lpObj)).of_enc_eq fun _ => rfl
  exact (poly_take_or_zero hm hsol).of_enc_eq fun inst =>
    congrArg (encList encRat) (linearCostLogApprox_eq inst)

/-- **Unconditional polynomial-time `O(log |V|)` approximation for dynamic linear-cost robust
network design**: there exist a universal constant `C > 0` (`C = 144`) and a polynomial-time
algorithm computing, for every well-formed encoded dynamic linear-cost instance `inst`, a feasible
capacity reservation vector `u ∈ inst.capSet` whose reservation cost is at most
`C * log (max 2 |V|) * inst.optCost` (proved under standard Lean axioms alone). -/
theorem exists_polytime_log_linearCost_approx :
    ∃ (C : ℝ) (alg : EncodedLinearCostInstance → List ℚ),
      0 < C ∧
      ComputableInPolyTime alg encEncodedLinearCostInstance (encList encRat) ∧
      IsLinearCostVectorApprox alg (fun inst => C * Real.log (max 2 inst.network.numVertices)) :=
  ⟨144, linearCostLogApprox, by norm_num, computableInPolyTime_linearCostLogApprox,
    isLinearCostVectorApprox_linearCostLogApprox⟩

end RobustNetwork

end PaperLib
