module

public import PaperLib.Optimization.Combinatorial.RobustNetworkEllipsoid
public import PaperLib.Optimization.LinearProgramming.EllipsoidPolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Lagrange-Dual Ellipsoid Reduction for Robust Network Design

This module proves unconditional `ComputableInPolyTime` certificates for
`PaperLib.RobustNetwork.ellipsoidCongestionSearch` and specializes the Lagrange-dual ellipsoid
reduction to both dynamic multicommodity routing (`EncodedCongestionInstance`) and
two-path-restricted routing (`EncodedTwoPathCongestionInstance`).

## Main definitions

* `PaperLib.RobustNetwork.congestionFromLinearCostOracle`,
  `PaperLib.RobustNetwork.twoPathCongestionFromLinearCostOracle`: specializations to dynamic and
  two-path-restricted encoded congestion instances.

## Main results

* `PaperLib.RobustNetwork.computableInPolyTime_ellipsoidCongestionSearch`: unconditional
  polynomial-time certificate for the generic Lagrange-dual ellipsoid routine.
* `PaperLib.RobustNetwork.polytime_congestion_of_linearCost_oracle`,
  `PaperLib.RobustNetwork.polytime_twoPath_congestion_of_linearCost_oracle`: polynomial-time
  `(1 + ε) α`-approximation theorems for dynamic and two-path-restricted congestion.

## References

* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988, Section 3.2.
* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset Matrix
open PaperLib.Optimization.RationalEllipsoid
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 4. Polynomial-time certificate for `ellipsoidCongestionSearch` -/

/-- Unconditional polynomial-time certificate for `ellipsoidCongestionSearch`. -/
theorem computableInPolyTime_ellipsoidCongestionSearch {γ : Type} {encIn : γ ↪ List Bool}
    {caps : γ → List ℚ} {eps : γ → ℚ} {uAp : γ → List ℚ → List ℚ}
    (hcaps : ComputableInPolyTime caps encIn (encList encRat))
    (heps : ComputableInPolyTime eps encIn encRat)
    (huAp : ComputableInPolyTime (fun p : γ × List ℚ => uAp p.1 p.2)
      (encPair encIn (encList encRat)) (encList encRat)) :
    ComputableInPolyTime (fun x => ellipsoidCongestionSearch (caps x) (eps x) (uAp x))
      encIn encRat := by
  have hm : ComputableInPolyTime (fun x => (caps x).length) encIn encUnary :=
    (length (enc := encRat)).comp hcaps
  have hm_eq0 : ComputableInPolyTime (fun x => decide ((caps x).length = 0)) encIn encBool := by
    exact (unary_le' hm (const 0)).of_enc_eq fun x =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have hm_eq1 : ComputableInPolyTime (fun x => decide ((caps x).length = 1)) encIn encBool := by
    have h1 := unary_le' hm (const 1)
    have h2 := unary_le' (const 1) hm
    exact (bool_and' h1 h2).of_enc_eq fun x =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
  -- Branch `m = 1`:
  have hbr1 : ComputableInPolyTime
      (fun x =>
        let c0 := (caps x).getD 0 1
        let lam0 : List ℚ := [1 / c0]
        let u0 := uAp x lam0
        (1 / c0) * u0.getD 0 0) encIn encRat := by
    have hc0 : ComputableInPolyTime (fun x => (caps x).getD 0 1) encIn encRat :=
      listGetDWithInput hcaps (const 0) 1
    have h1c0 : ComputableInPolyTime (fun x => (1 : ℚ) / (caps x).getD 0 1) encIn encRat :=
      rat_div' (const 1) hc0
    have hlam0 : ComputableInPolyTime (fun x => [(1 : ℚ) / (caps x).getD 0 1])
        encIn (encList encRat) :=
      ((ComputableInPolyTime.cons encRat).comp
        (h1c0.prod (const (encIn := encIn) (encOut := encList encRat) []))).of_enc_eq fun _ => rfl
    have hu0 : ComputableInPolyTime (fun x => uAp x [(1 : ℚ) / (caps x).getD 0 1])
        encIn (encList encRat) :=
      huAp.comp (id'.prod hlam0)
    exact rat_mul' h1c0 (listGetDWithInput hu0 (const 0) 0)
  -- General branch `m ≥ 2`:
  have hcSum : ComputableInPolyTime (fun x => qSum (caps x)) encIn encRat :=
    computableInPolyTime_qSum' hcaps
  have hcMin : ComputableInPolyTime (fun x => minCapVal (caps x)) encIn encRat := by
    let stepMin : List ℚ → ℚ → ℕ → ℚ := fun p acc j =>
      let q := p.getD j 0; if q < acc then q else acc
    refine foldlWith (encA := encUnary) (encB := encRat) (encL := encList encUnary)
      (encP := encList encRat) (step := stepMin) hcaps (range.comp hm)
      (listGetDWithInput hcaps (const 0) 0) ?_
      (B := fun x => (encList encRat (caps x)).length + 4)
      (by
        obtain ⟨c, k, hck⟩ := hcaps.polyBounded_length.exists_le
        refine PolyBounded.of_forall_le (c + 4) k fun x => ?_
        have h1 := hck x
        have h2 : (1 : ℕ) ≤ ((encIn x).length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
      (fun x i _ => ?_)
    · have hget : ComputableInPolyTime (fun p : (List ℚ × ℚ) × ℕ => p.1.1.getD p.2 0)
          (encPair (encPair (encList encRat) encRat) encUnary) encRat :=
        listGetDWithInput ((fst _ _).fst') (snd _ _) 0
      exact ((rat_lt' hget ((fst _ _).snd')).ite' hget ((fst _ _).snd')).of_enc_eq fun _ => by
        dsimp only [stepMin]; simp
    · have hinv : ∀ (l : List ℕ),
          let r := l.foldl (stepMin (caps x)) ((caps x).getD 0 0)
          r = 0 ∨ r ∈ caps x := by
        intro l
        induction l using List.reverseRecOn with
        | nil =>
            by_cases h0 : 0 < (caps x).length
            · exact Or.inr (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
                exact List.getElem_mem h0)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h0),
                Option.getD_none]
              exact Or.inl rfl
        | append_singleton l j ih =>
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [stepMin]
            split_ifs
            · by_cases hj : j < (caps x).length
              · exact Or.inr (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                  exact List.getElem_mem hj)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj),
                  Option.getD_none]
                exact Or.inl rfl
            · exact ih
      rcases hinv ((List.range (caps x).length).take i) with h0 | hmem
      · rw [h0, length_encRat]; norm_num
      · exact (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
          (caps x) _ hmem).trans (by omega)
  have heMax : ComputableInPolyTime (fun x => maxCapIdx (caps x)) encIn encUnary := by
    let stepMax : List ℚ → ℕ → ℕ → ℕ := fun p acc j =>
      if p.getD acc 0 < p.getD j 0 then j else acc
    refine foldlWith (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
      (encP := encList encRat) (step := stepMax) hcaps (range.comp hm) (const 0) ?_
      (B := fun x => (caps x).length + 2)
      (by
        obtain ⟨c, k, hck⟩ := hm.polyBounded_length.exists_le
        refine PolyBounded.of_forall_le (c + 2) k fun x => ?_
        have h1 := hck x
        simp only [encUnary_apply, List.length_replicate] at h1
        have h2 : (1 : ℕ) ≤ ((encIn x).length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
      (fun x i _ => ?_)
    · let encM := encPair (encPair (encList encRat) encUnary) encUnary
      have h1 : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.1.getD p.1.2 0) encM encRat :=
        listGetDWithInput ((fst _ _).fst') ((fst _ _).snd') (0 : ℚ)
      have h2 : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.1.getD p.2 0) encM encRat :=
        listGetDWithInput ((fst _ _).fst') (snd _ _) (0 : ℚ)
      exact ((rat_lt' h1 h2).ite' (snd _ _) ((fst _ _).snd')).of_enc_eq fun _ => by
        dsimp only [stepMax]; simp
    · have hinv : ∀ (l : List ℕ),
          (∀ j ∈ l, j < (caps x).length) → l.foldl (stepMax (caps x)) 0 ≤ (caps x).length := by
        have hgen : ∀ (l : List ℕ) (k : ℕ),
            (∀ j ∈ l, j < (caps x).length) → k ≤ (caps x).length →
            l.foldl (stepMax (caps x)) k ≤ (caps x).length := by
          intro l
          induction l with
          | nil => intro k _ hk; exact hk
          | cons j js ih =>
              intro k hl hk
              rw [List.foldl_cons]
              refine ih _ (fun t ht => hl t (List.mem_cons_of_mem _ ht)) ?_
              dsimp only [stepMax]
              split_ifs
              · exact (hl j List.mem_cons_self).le
              · exact hk
        exact fun l hl => hgen l 0 hl (Nat.zero_le _)
      simp only [encUnary_apply, List.length_replicate]
      exact (hinv ((List.range (caps x).length).take i) fun j hj =>
        List.mem_range.mp (List.mem_of_mem_take hj)).trans (by omega)
  have hlamUnif : ComputableInPolyTime (fun x => List.replicate (caps x).length (1 / qSum (caps x)))
      encIn (encList encRat) :=
    replicate hm (rat_div' (const 1) hcSum)
  have hv0 : ComputableInPolyTime
      (fun x => qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
        (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))) encIn encRat :=
    computableInPolyTime_qDot hm hlamUnif (huAp.comp (id'.prod hlamUnif))
  have hv0_le0 : ComputableInPolyTime
      (fun x => decide (qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
        (uAp x (List.replicate (caps x).length (1 / qSum (caps x)))) ≤ 0)) encIn encBool :=
    rat_le' hv0 (const 0)
  have hdelta : ComputableInPolyTime (fun x => eps x / 4) encIn encRat :=
    rat_div' heps (const 4)
  have hM : ComputableInPolyTime (fun x => qSum (caps x) / minCapVal (caps x)) encIn encRat :=
    rat_div' hcSum hcMin
  have hhi0 : ComputableInPolyTime
      (fun x => (qSum (caps x) / minCapVal (caps x)) *
        qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
          (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))) encIn encRat :=
    rat_mul' hM hv0
  have hd : ComputableInPolyTime (fun x => (caps x).length - 1) encIn encUnary :=
    unary_sub' hm (const 1)
  have hr : ComputableInPolyTime
      (fun x => ((eps x / 4) * (eps x / 4)) / ((4 * ((caps x).length : ℚ)) * qSum (caps x)))
      encIn encRat :=
    rat_div' (rat_mul' hdelta hdelta)
      (rat_mul' (rat_mul' (const 4) (rat_natCast.comp (unary_to_binary.comp hm))) hcSum)
  have hR : ComputableInPolyTime (fun x => (1 : ℚ) / minCapVal (caps x)) encIn encRat :=
    rat_div' (const 1) hcMin
  have hpar : ComputableInPolyTime
      (fun x => mkParams ((caps x).length - 1)
        (((eps x / 4) * (eps x / 4)) / ((4 * ((caps x).length : ℚ)) * qSum (caps x)))
        ((1 : ℚ) / minCapVal (caps x)) []) encIn encParams :=
    computableInPolyTime_mkParams hd hr hR (const [])
  have hinit : ComputableInPolyTime
      (fun x => initState ((caps x).length - 1) ((1 : ℚ) / minCapVal (caps x)) [])
      encIn encState :=
    computableInPolyTime_initState hd hR (const [])
  have hT : ComputableInPolyTime
      (fun x => (Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) +
        1).size)
      encIn encUnary :=
    binary_size.comp (binary_add' (intBin_toNat.comp (rat_floor' (rat_div' hM hdelta))) (const 1))
  have hscale : ComputableInPolyTime
      (fun x => 2 ^ (Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) +
        1).size)
      encIn encNat :=
    binary_two_pow.comp hT
  -- Prove `simplexSepOracle` is polynomial-time in `((x, tau), y)`.
  have hsep_poly : ComputableInPolyTime
      (fun p : (γ × ℚ) × List ℚ =>
        simplexSepOracle (caps p.1.1) (maxCapIdx (caps p.1.1)) p.1.2 (uAp p.1.1) p.2)
      (encPair (encPair encIn encRat) (encList encRat)) (encOption (encList encRat)) := by
    let encP := encPair (encPair encIn encRat) (encList encRat)
    have hX : ComputableInPolyTime (fun p : (γ × ℚ) × List ℚ => p.1.1) encP encIn := (fst _ _).fst'
    have hTau : ComputableInPolyTime (fun p : (γ × ℚ) × List ℚ => p.1.2) encP encRat :=
      (fst _ _).snd'
    have hY : ComputableInPolyTime (fun p : (γ × ℚ) × List ℚ => p.2) encP (encList encRat) :=
      snd _ _
    have hCapsP := hcaps.comp hX
    have hmP := hm.comp hX
    have hdP := hd.comp hX
    have heMaxP := heMax.comp hX
    -- `skipIdx` and `unskipIdx` on unary indices:
    have hskip : ∀ {β : Type} {encB : β ↪ List Bool} {e f : β → ℕ},
        ComputableInPolyTime e encB encUnary → ComputableInPolyTime f encB encUnary →
        ComputableInPolyTime (fun z => skipIdx (e z) (f z)) encB encUnary := by
      intro β encB e f he hf
      simp only [skipIdx_eq_ite]
      exact ((unary_lt' hf he).ite' hf (unary_add' hf (const 1))).of_enc_eq fun _ => by simp
    have hunskip : ∀ {β : Type} {encB : β ↪ List Bool} {e f : β → ℕ},
        ComputableInPolyTime e encB encUnary → ComputableInPolyTime f encB encUnary →
        ComputableInPolyTime (fun z => unskipIdx (e z) (f z)) encB encUnary := by
      intro β encB e f he hf
      simp only [unskipIdx_eq_ite]
      exact ((unary_lt' hf he).ite' hf (unary_sub' hf (const 1))).of_enc_eq fun _ => by simp
    -- `liftSimplex` is polynomial-time:
    have hliftP : ComputableInPolyTime
        (fun p : (γ × ℚ) × List ℚ => liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)
        encP (encList encRat) := by
      have hsP : ComputableInPolyTime
          (fun p : (γ × ℚ) × List ℚ =>
            qSum ((List.range ((caps p.1.1).length - 1)).map fun j =>
              (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 * p.2.getD j 0))
          encP encRat := by
        refine computableInPolyTime_qSum' (mapWithInput (encA := encUnary) (encB := encRat)
          (range.comp hdP) ?_)
        have h1 := listGetDWithInput (hCapsP.comp (fst _ _))
          (hskip (heMaxP.comp (fst _ _)) (snd _ _)) 0
        have h2 := listGetDWithInput (hY.comp (fst _ _)) (snd _ _) 0
        exact rat_mul' h1 h2
      refine mapWithInput (encA := encUnary) (encB := encRat) (range.comp hmP) ?_
      have heq : ComputableInPolyTime
          (fun q : ((γ × ℚ) × List ℚ) × ℕ => decide (q.2 = maxCapIdx (caps q.1.1.1)))
          (encPair encP encUnary) encBool :=
        (unary_beq (snd encP encUnary) (heMaxP.comp (fst encP encUnary))).of_enc_eq fun _ =>
          congrArg encBool (Bool.eq_iff_iff.2 (by simp))
      have hcMaxQ := listGetDWithInput (hCapsP.comp (fst encP encUnary))
        (heMaxP.comp (fst encP encUnary)) 0
      have hbr1 := rat_div' (rat_sub' (const 1) (hsP.comp (fst encP encUnary))) hcMaxQ
      have hbr2 := listGetDWithInput (hY.comp (fst encP encUnary))
        (hunskip (heMaxP.comp (fst encP encUnary)) (snd encP encUnary)) 0
      exact (heq.ite' hbr1 hbr2).of_enc_eq fun _ => by simp
    -- `negIdx` via `find?` (use `foldlWith` or `find?` — check if `listFind?` exists; instead
    -- implement via `foldlWith` returning `Option ℕ` or check directly!).
    -- Actually `find?` is a direct `foldl` over `List.range d` keeping the first `some j`!
    have hnegIdx : ComputableInPolyTime
        (fun p : (γ × ℚ) × List ℚ =>
          (List.range ((caps p.1.1).length - 1)).find? fun j => decide (p.2.getD j 0 < 0))
        encP (encOption encUnary) := by
      have hfind_eq : ∀ (y : List ℚ) (l : List ℕ),
          l.find? (fun j => decide (y.getD j 0 < 0)) =
          l.foldl (fun o j => match o with
            | some k => some k
            | none => if decide (y.getD j 0 < 0) then some j else none) none := by
        intro y l
        have haux : ∀ (l : List ℕ) (k : ℕ),
            l.foldl (fun o j => match o with
              | some t => some t
              | none => if decide (y.getD j 0 < 0) then some j else none) (some k) = some k := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons _ _ ih => intro k; exact ih k
        induction l with
        | nil => rfl
        | cons j js ih =>
            simp only [List.find?_cons, List.foldl_cons]
            cases h : decide (y.getD j 0 < 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
            · simp only [↓reduceIte]; exact (haux js j).symm
      let stepFind : List ℚ → Option ℕ → ℕ → Option ℕ := fun y o j =>
        match o with
        | some k => some k
        | none => if decide (y.getD j 0 < 0) then some j else none
      refine (foldlWith (encA := encUnary) (encB := encOption encUnary) (encL := encList encUnary)
        (encP := encList encRat) (step := stepFind) hY (range.comp hdP) (const none) ?_
        (B := fun p => (caps p.1.1).length + 4)
        (by
          obtain ⟨c, k, hck⟩ := hmP.polyBounded_length.exists_le
          refine PolyBounded.of_forall_le (c + 4) k fun p => ?_
          have h1 := hck p
          simp only [Function.comp_apply, encUnary_apply, List.length_replicate] at h1
          have h2 : (1 : ℕ) ≤ ((encP p).length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
          nlinarith)
        (fun p i _ => ?_)).of_enc_eq fun p =>
          congrArg (encOption encUnary) (hfind_eq p.2 (List.range ((caps p.1.1).length - 1)))
      · let encS := encPair (encPair (encList encRat) (encOption encUnary)) encUnary
        have hY1 : ComputableInPolyTime (fun q : (List ℚ × Option ℕ) × ℕ => q.1.1)
            encS (encList encRat) :=
          (fst _ _).fst'
        have hO1 : ComputableInPolyTime (fun q : (List ℚ × Option ℕ) × ℕ => q.1.2)
            encS (encOption encUnary) :=
          (fst _ _).snd'
        have hJ1 : ComputableInPolyTime (fun q : (List ℚ × Option ℕ) × ℕ => q.2) encS encUnary :=
          snd _ _
        have hlt := rat_lt' (listGetDWithInput hY1 hJ1 0) (const 0)
        let findBody : ((List ℚ × Option ℕ) × ℕ) → ℕ → Option ℕ := fun _ k => some k
        have hfindBody : ComputableInPolyTime (fun r => findBody r.1 r.2)
            (encPair encS encUnary) (encOption encUnary) :=
          (optionSome encUnary).comp (snd encS encUnary)
        exact (optionElimWithInput (encB := encUnary) (encC := encOption encUnary) hO1
          (hlt.ite' ((optionSome encUnary).comp hJ1) (const none))
          hfindBody).of_enc_eq fun q => by
            dsimp only [stepFind, findBody]
            cases q.1.2 <;> simp
      · have hinv : ∀ (l : List ℕ),
            (∀ j ∈ l, j < (caps p.1.1).length) →
            ∀ k, l.foldl (stepFind p.2) none = some k → k < (caps p.1.1).length := by
          have hgen : ∀ (l : List ℕ) (acc : Option ℕ) (k : ℕ),
              (∀ j ∈ l, j < (caps p.1.1).length) →
              (∀ t, acc = some t → t < (caps p.1.1).length) →
              l.foldl (stepFind p.2) acc = some k → k < (caps p.1.1).length := by
            intro l
            induction l with
            | nil => intro acc k _ hacc h; exact hacc k h
            | cons j js ih =>
                intro acc k hl hacc h
                rw [List.foldl_cons] at h
                refine ih _ k (fun t ht => hl t (List.mem_cons_of_mem _ ht)) (fun t ht => ?_) h
                dsimp only [stepFind] at ht
                cases acc with
                | some a => exact hacc t ht
                | none =>
                    split_ifs at ht
                    · cases ht; exact hl j List.mem_cons_self
          exact fun l hl k hk => hgen l none k hl (fun _ h => by simp at h) hk
        dsimp only [Function.comp_apply]
        set r := ((List.range ((caps p.1.1).length - 1)).take i).foldl (stepFind p.2) none
        cases hr_eq : r with
        | none => rw [encOption_none]; simp
        | some k =>
            have hk := hinv ((List.range ((caps p.1.1).length - 1)).take i)
              (fun j hj => by
                have := List.mem_range.mp (List.mem_of_mem_take hj); omega) k hr_eq
            rw [encOption_some]
            simp only [encUnary_apply, List.length_cons, List.length_replicate]
            omega
    -- Branch `none` of `negIdx`:
    have hsP : ComputableInPolyTime
        (fun p : (γ × ℚ) × List ℚ =>
          qSum ((List.range ((caps p.1.1).length - 1)).map fun j =>
            (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 * p.2.getD j 0))
        encP encRat := by
      refine computableInPolyTime_qSum' (mapWithInput (encA := encUnary) (encB := encRat)
        (range.comp hdP) ?_)
      have h1 := listGetDWithInput (hCapsP.comp (fst _ _))
        (hskip (heMaxP.comp (fst _ _)) (snd _ _)) 0
      have h2 := listGetDWithInput (hY.comp (fst _ _)) (snd _ _) 0
      exact rat_mul' h1 h2
    have hbr_s1 : ComputableInPolyTime
        (fun p : (γ × ℚ) × List ℚ =>
          some ((List.range ((caps p.1.1).length - 1)).map fun j =>
            (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0))
        encP (encOption (encList encRat)) := by
      refine (optionSome (encList encRat)).comp
        (mapWithInput (encA := encUnary) (encB := encRat) (range.comp hdP) ?_)
      exact listGetDWithInput (hCapsP.comp (fst _ _))
        (hskip (heMaxP.comp (fst _ _)) (snd _ _)) 0
    have huP : ComputableInPolyTime
        (fun p : (γ × ℚ) × List ℚ =>
          uAp p.1.1 (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2))
        encP (encList encRat) :=
      huAp.comp (hX.prod hliftP)
    have hvalP : ComputableInPolyTime
        (fun p : (γ × ℚ) × List ℚ =>
          qDot (caps p.1.1).length (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)
            (uAp p.1.1 (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)))
        encP encRat :=
      computableInPolyTime_qDot hmP hliftP huP
    have hbr_cut : ComputableInPolyTime
        (fun p : (γ × ℚ) × List ℚ =>
          some ((List.range ((caps p.1.1).length - 1)).map fun j =>
            ((caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 /
              (caps p.1.1).getD (maxCapIdx (caps p.1.1)) 0) *
              (uAp p.1.1 (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)).getD
                (maxCapIdx (caps p.1.1)) 0 -
              (uAp p.1.1 (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)).getD
                (skipIdx (maxCapIdx (caps p.1.1)) j) 0))
        encP (encOption (encList encRat)) := by
      refine (optionSome (encList encRat)).comp
        (mapWithInput (encA := encUnary) (encB := encRat) (range.comp hdP) ?_)
      have hcj := listGetDWithInput (hCapsP.comp (fst encP encUnary))
        (hskip (heMaxP.comp (fst encP encUnary)) (snd encP encUnary)) 0
      have hcmax := listGetDWithInput (hCapsP.comp (fst encP encUnary))
        (heMaxP.comp (fst encP encUnary)) 0
      have humax := listGetDWithInput (huP.comp (fst encP encUnary))
        (heMaxP.comp (fst encP encUnary)) 0
      have huj := listGetDWithInput (huP.comp (fst encP encUnary))
        (hskip (heMaxP.comp (fst encP encUnary)) (snd encP encUnary)) 0
      exact rat_sub' (rat_mul' (rat_div' hcj hcmax) humax) huj
    have hbr_none : ComputableInPolyTime
        (fun p : (γ × ℚ) × List ℚ =>
          let s := qSum ((List.range ((caps p.1.1).length - 1)).map fun j =>
            (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 * p.2.getD j 0)
          if 1 < s then
            some ((List.range ((caps p.1.1).length - 1)).map fun j =>
              (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0)
          else
            let lam := liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2
            let u := uAp p.1.1 lam
            if qDot (caps p.1.1).length lam u < p.1.2 then
              some ((List.range ((caps p.1.1).length - 1)).map fun j =>
                ((caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 /
                  (caps p.1.1).getD (maxCapIdx (caps p.1.1)) 0) *
                  u.getD (maxCapIdx (caps p.1.1)) 0 -
                  u.getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0)
            else none) encP (encOption (encList encRat)) :=
      ((rat_lt' (const 1) hsP).ite' hbr_s1
        ((rat_lt' hvalP hTau).ite' hbr_cut (const none))).of_enc_eq fun _ => by simp
    let sepBody : ((γ × ℚ) × List ℚ) → ℕ → Option (List ℚ) := fun q j =>
      some ((List.range ((caps q.1.1).length - 1)).map fun k => if k = j then (-1 : ℚ) else 0)
    have hbr_some : ComputableInPolyTime (fun r => sepBody r.1 r.2)
        (encPair encP encUnary) (encOption (encList encRat)) := by
      refine (optionSome (encList encRat)).comp
        (mapWithInput (encA := encUnary) (encB := encRat) (range.comp (hdP.comp (fst _ _))) ?_)
      let encPP := encPair encP encUnary
      have heq : ComputableInPolyTime
          (fun r : (((γ × ℚ) × List ℚ) × ℕ) × ℕ => decide (r.2 = r.1.2))
          (encPair encPP encUnary) encBool :=
        (unary_beq (snd encPP encUnary) ((fst encPP encUnary).snd')).of_enc_eq fun _ =>
          congrArg encBool (Bool.eq_iff_iff.2 (by simp))
      exact (heq.ite' (const (encOut := encRat) (-1)) (const (encOut := encRat) 0)).of_enc_eq
        fun _ => by simp
    exact (optionElimWithInput (encB := encUnary) (encC := encOption (encList encRat))
      hnegIdx hbr_none hbr_some).of_enc_eq fun p => by
        rw [simplexSepOracle_eq]
        dsimp only [sepBody]
        cases h : (List.range ((caps p.1.1).length -
          1)).find? (fun j => decide (p.2.getD j 0 < 0)) <;> rfl
  -- Binary search step `step x ab` is polynomial-time:
  have hbinStep : ComputableInPolyTime
      (fun q : γ × (ℕ × ℕ) =>
        let x := q.1
        let ab := q.2
        let mid := (ab.1 + ab.2) / 2
        let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
        let lo0 := qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
          (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))
        let hi0 := (qSum (caps x) / minCapVal (caps x)) * lo0
        let tau := lo0 + ((mid : ℚ) / (scale : ℚ)) * (hi0 - lo0)
        let par := mkParams ((caps x).length - 1)
          (((eps x / 4) * (eps x / 4)) / ((4 * ((caps x).length : ℚ)) * qSum (caps x)))
          ((1 : ℚ) / minCapVal (caps x)) []
        let init := initState ((caps x).length - 1) ((1 : ℚ) / minCapVal (caps x)) []
        match run par
            (simplexSepOracle (caps x) (maxCapIdx (caps x)) tau (uAp x)) init with
        | some _ => (mid, ab.2)
        | none => (ab.1, mid))
      (encPair encIn (encPair encNat encNat)) (encPair encNat encNat) := by
    let encQ := encPair encIn (encPair encNat encNat)
    have hX : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.1) encQ encIn := fst _ _
    have hA : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.2.1) encQ encNat := (snd _ _).fst'
    have hB : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.2.2) encQ encNat := (snd _ _).snd'
    have hmid : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => (q.2.1 + q.2.2) / 2) encQ encNat :=
      binary_div' (binary_add' hA hB) (const 2)
    have htau : ComputableInPolyTime
        (fun q : γ × (ℕ × ℕ) =>
          let x := q.1
          let mid := (q.2.1 + q.2.2) / 2
          let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
            ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
          let lo0 := qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
            (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))
          let hi0 := (qSum (caps x) / minCapVal (caps x)) * lo0
          lo0 + ((mid : ℚ) / (scale : ℚ)) * (hi0 - lo0)) encQ encRat :=
      rat_add' (hv0.comp hX)
        (rat_mul' (rat_div' (rat_natCast.comp hmid) (rat_natCast.comp (hscale.comp hX)))
        (rat_sub' (hhi0.comp hX) (hv0.comp hX)))
    have hrun := computableInPolyTime_run
      (sep := fun (p : γ × ℚ) (y : List ℚ) =>
        simplexSepOracle (caps p.1) (maxCapIdx (caps p.1)) p.2 (uAp p.1) y)
      (hpar.comp hX) (hX.prod htau) (hinit.comp hX) hsep_poly
    let binBody : (γ × (ℕ × ℕ)) → List ℚ → ℕ × ℕ := fun q _ => ((q.2.1 + q.2.2) / 2, q.2.2)
    have hbinBody : ComputableInPolyTime (fun r => binBody r.1 r.2)
        (encPair encQ (encList encRat)) (encPair encNat encNat) :=
      (hmid.comp (fst encQ (encList encRat))).prod (hB.comp (fst encQ (encList encRat)))
    exact (optionElimWithInput (encB := encList encRat) (encC := encPair encNat encNat) hrun
      (hA.prod hmid) hbinBody).of_enc_eq fun q =>
        congrArg (encPair encNat encNat) (by
          dsimp only [Function.comp_apply, binBody]
          cases run (mkParams ((caps q.1).length - 1)
              (((eps q.1 / 4) * (eps q.1 / 4)) /
                ((4 * ((caps q.1).length : ℚ)) * qSum (caps q.1)))
              ((1 : ℚ) / minCapVal (caps q.1)) [])
            (fun y => simplexSepOracle (caps q.1) (maxCapIdx (caps q.1))
              (qDot (caps q.1).length
                (List.replicate (caps q.1).length (1 / qSum (caps q.1)))
                (uAp q.1 (List.replicate (caps q.1).length (1 / qSum (caps q.1)))) +
                (((q.2.1 + q.2.2) / 2 : ℕ) : ℚ) /
                  ((2 ^ (Int.toNat (Rat.floor
                    ((qSum (caps q.1) / minCapVal (caps q.1)) / (eps q.1 / 4))) + 1).size :
                      ℕ) : ℚ) *
                  ((qSum (caps q.1) / minCapVal (caps q.1)) *
                    qDot (caps q.1).length
                      (List.replicate (caps q.1).length (1 / qSum (caps q.1)))
                      (uAp q.1 (List.replicate (caps q.1).length (1 / qSum (caps q.1)))) -
                    qDot (caps q.1).length
                      (List.replicate (caps q.1).length (1 / qSum (caps q.1)))
                      (uAp q.1 (List.replicate (caps q.1).length (1 / qSum (caps q.1))))))
              (uAp q.1) y)
            (initState ((caps q.1).length - 1) ((1 : ℚ) / minCapVal (caps q.1)) []) <;> rfl)
  -- Iterate `hbinStep` for `T` steps starting from `(0, scale)`:
  let binStepFn : γ → ℕ × ℕ → ℕ × ℕ := fun x ab =>
    let mid := (ab.1 + ab.2) / 2
    let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
      ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
    let lo0 := qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
      (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))
    let hi0 := (qSum (caps x) / minCapVal (caps x)) * lo0
    let tau := lo0 + ((mid : ℚ) / (scale : ℚ)) * (hi0 - lo0)
    let par := mkParams ((caps x).length - 1)
      (((eps x / 4) * (eps x / 4)) / ((4 * ((caps x).length : ℚ)) * qSum (caps x)))
      ((1 : ℚ) / minCapVal (caps x)) []
    let init := initState ((caps x).length - 1) ((1 : ℚ) / minCapVal (caps x)) []
    match run par (simplexSepOracle (caps x) (maxCapIdx (caps x)) tau (uAp x)) init with
    | some _ => (mid, ab.2)
    | none => (ab.1, mid)
  have hbinIter : ComputableInPolyTime
      (fun x =>
        let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
        (binStepFn x)^[(Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size] (0, scale))
      encIn (encPair encNat encNat) := by
    let bound : γ → ℕ := fun x =>
      3 * ((Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size +
        2) + 4
    have hbound_poly : PolyBounded (fun x => (encIn x).length) bound := by
      obtain ⟨c, k, hck⟩ := hT.polyBounded_length.exists_le
      refine PolyBounded.of_forall_le (3 * c + 10) k fun x => ?_
      have h1 := hck x
      simp only [encUnary_apply, List.length_replicate] at h1
      have h2 : (1 : ℕ) ≤ ((encIn x).length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp [bound]; nlinarith
    refine iterateWith (encPar := encIn) (par := fun x => x) (count := fun x =>
        (Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size)
      (init := fun x => (0,
        2 ^ (Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size))
      (step := binStepFn)
      id' hT ((const 0).prod hscale) hbinStep hbound_poly fun x i _ => ?_
    -- Show every iterate `(a, b)` satisfies `a ≤ 2^T ∧ b ≤ 2^T`.
    set T := (Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
    have hle_scale : ∀ k,
        ((binStepFn x)^[k] (0, 2 ^ T)).1 ≤ 2 ^ T ∧ ((binStepFn x)^[k] (0, 2 ^ T)).2 ≤ 2 ^ T := by
      intro k
      induction k with
      | zero => exact ⟨Nat.zero_le _, le_rfl⟩
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          obtain ⟨h1, h2⟩ := ih
          set ab := (binStepFn x)^[k] (0, 2 ^ T)
          dsimp only [binStepFn]
          cases run _ _ _ <;> dsimp only <;> omega
    obtain ⟨h1, h2⟩ := hle_scale i
    have hs1 : ((binStepFn x)^[i] (0, 2 ^ T)).1.bits.length ≤ T + 1 := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le_size h1).trans (by rw [Nat.size_pow])
    have hs2 : ((binStepFn x)^[i] (0, 2 ^ T)).2.bits.length ≤ T + 1 := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le_size h2).trans (by rw [Nat.size_pow])
    change (encPair encNat encNat ((binStepFn x)^[i] (0, 2 ^ T))).length ≤ bound x
    simp only [length_encPair, encNat_apply]
    dsimp only [bound]
    omega
  have hbr_main : ComputableInPolyTime
      (fun x =>
        let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
        let lo0 := qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
          (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))
        let hi0 := (qSum (caps x) / minCapVal (caps x)) * lo0
        let final := (binStepFn x)^[(Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size] (0, scale)
        let hi := lo0 + ((final.2 : ℚ) / (scale : ℚ)) * (hi0 - lo0)
        hi / (1 - eps x / 4)) encIn encRat :=
    rat_div'
      (rat_add' hv0
        (rat_mul' (rat_div' (rat_natCast.comp hbinIter.snd') (rat_natCast.comp hscale))
          (rat_sub' hhi0 hv0)))
      (rat_sub' (const 1) hdelta)
  exact (hm_eq0.ite' (const 0)
    (hm_eq1.ite' hbr1 (hv0_le0.ite' (const 0) hbr_main))).of_enc_eq fun x =>
      congrArg encRat (by simp only [binStepFn, decide_eq_true_eq]; rfl)

/-! ### 5. Specializations to dynamic and two-path encoded congestion instances -/

/-- Dynamic minimum-congestion algorithm built from a linear-cost approximation oracle `alg` and
accuracy parameter `ε`. -/
def congestionFromLinearCostOracle (alg : EncodedLinearCostInstance → List ℚ) (eps : ℚ)
    (inst : EncodedCongestionInstance) : ℚ :=
  ellipsoidCongestionSearch inst.capacities eps fun costs => alg (inst.withCosts costs)

/-- Two-path-restricted minimum-congestion algorithm built from a two-path linear-cost
approximation oracle `alg` and accuracy parameter `ε`. -/
def twoPathCongestionFromLinearCostOracle (alg : EncodedTwoPathLinearCostInstance → List ℚ)
    (eps : ℚ) (inst : EncodedTwoPathCongestionInstance) : ℚ :=
  ellipsoidCongestionSearch inst.capacities eps fun costs => alg (inst.withCosts costs)

/-- **Polynomial-time Lagrange-dual reduction (dynamic routing)**: any polynomial-time
`α`-approximation algorithm for dynamic linear-cost robust network design yields, for every
rational `0 < ε ≤ 1`, a polynomial-time `(1 + ε) α`-approximation algorithm for dynamic minimum
congestion. -/
theorem polytime_congestion_of_linearCost_oracle
    {alg : EncodedLinearCostInstance → List ℚ}
    {αLin : EncodedLinearCostInstance → ℝ} {αCong : EncodedCongestionInstance → ℝ}
    (halg_poly : ComputableInPolyTime alg encEncodedLinearCostInstance (encList encRat))
    (halg_approx : IsLinearCostVectorApprox alg αLin)
    (hα_le : ∀ inst costs, inst.WellFormed → (inst.withCosts costs).WellFormed →
      αLin (inst.withCosts costs) ≤ αCong inst)
    (hα_one : ∀ inst, inst.WellFormed → 1 ≤ αCong inst)
    {eps : ℚ} (heps_pos : 0 < eps) (heps_le : eps ≤ 1) :
    ComputableInPolyTime (congestionFromLinearCostOracle alg eps)
      encEncodedCongestionInstance encRat ∧
    IsCongestionApprox (congestionFromLinearCostOracle alg eps)
      (fun inst => (1 + (eps : ℝ)) * αCong inst) := by
  constructor
  · unfold congestionFromLinearCostOracle
    refine computableInPolyTime_ellipsoidCongestionSearch
      (encEncodedCongestionInstance_capacities_polyTime id') (const eps) ?_
    have hwc : ComputableInPolyTime
        (fun p : EncodedCongestionInstance × List ℚ => p.1.withCosts p.2)
        (encPair encEncodedCongestionInstance (encList encRat)) encEncodedLinearCostInstance :=
      (encEncodedLinearCostInstance_mk_polyTime
        (encEncodedCongestionInstance_network_polyTime (fst _ _)) (snd _ _)
        (encEncodedCongestionInstance_polytope_polyTime (fst _ _))).of_enc_eq fun p =>
          congrArg encEncodedLinearCostInstance (by ext <;> simp)
    exact halg_poly.comp hwc
  · rw [isCongestionApprox_iff]
    intro inst hwf
    have hwf_d := (EncodedCongestionInstance.wellFormed_iff inst).mp hwf
    have hcaps_len : inst.capacities.length = inst.network.edges.length := hwf_d.2.2.1
    have hspec := ellipsoidCongestionSearch_spec (caps := inst.capacities)
      (hm := hcaps_len ▸ hwf_d.2.1) (hc_pos := hwf_d.2.2.2.1)
      (heps_pos := heps_pos) (heps_le := heps_le)
      (U := {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet})
      (hU_poly := by
        obtain ⟨m, A, b, hEq⟩ := isMatrixPolyhedron_iff.mp (inst.isMatrixPolyhedron_capSet hwf)
        refine isMatrixPolyhedron_iff.mpr
          ⟨m, Matrix.of fun i j => A i (Fin.cast hcaps_len j), b, ?_⟩
        ext u
        simp only [Set.mem_ofPred_eq, hEq]
        constructor <;> intro h i
        · have hi := h i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
          refine le_trans (le_of_eq ?_) hi
          refine Fintype.sum_equiv (finCongr hcaps_len) _ _ fun e => ?_
          simp [Function.comp_apply, finCongr_apply]
        · have hi := h i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
          refine le_trans (le_of_eq ?_) hi
          refine Fintype.sum_equiv (finCongr hcaps_len.symm) _ _ fun e => ?_
          simp [Function.comp_apply, finCongr_apply])
      (hU_ne := by
        obtain ⟨u, hu⟩ := hwf_d.2.2.2.2.2.2.2
        refine ⟨u ∘ Fin.cast hcaps_len, ?_⟩
        change (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm ∈ inst.capSet
        have hcomp : (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm = u := by ext e; simp
        rw [hcomp]; exact hu)
      (hU_nn := fun u hu e =>
        (mem_dynCapSet_iff.mp (EncodedCongestionInstance.capSet_eq _ ▸ hu)).1
          (Fin.cast hcaps_len e))
      (hα := hα_one inst hwf)
      (uAp := fun costs => alg (inst.withCosts costs))
      (huAp := fun costs hlen hnn => by
        have hwf' := inst.wellFormed_withCosts hwf (hlen.trans hcaps_len) hnn
        have hlen' : inst.capacities.length = (inst.withCosts costs).network.edges.length :=
          hcaps_len
        obtain ⟨h1, h2, h3⟩ := (isLinearCostVectorApprox_iff.mp halg_approx)
          (inst.withCosts costs) hwf'
        refine ⟨h1.trans hcaps_len.symm, ?_, ?_⟩
        · change ((fun e : Fin inst.capacities.length =>
            ((alg (inst.withCosts costs)).getD e.1 0 : ℝ)) ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet
          have hfn :
              ((fun e : Fin inst.capacities.length =>
                ((alg (inst.withCosts costs)).getD e.1 0 : ℝ)) ∘ Fin.cast hcaps_len.symm) =
              fun e : Fin inst.network.edges.length =>
                ((alg (inst.withCosts costs)).getD e.1 0 : ℝ) := by
            ext e; simp
          rw [hfn, ← EncodedCongestionInstance.withCosts_capSet inst costs]
          exact h2
        · have hle_α := hα_le inst costs hwf hwf'
          have hsum_eq :
              (∑ e : Fin inst.capacities.length,
                (costs.getD e.1 0 : ℝ) * ((alg (inst.withCosts costs)).getD e.1 0 : ℝ)) =
              ∑ e : Fin (inst.withCosts costs).network.edges.length,
                (inst.withCosts costs).costVec e * ((alg (inst.withCosts costs)).getD e.1 0 : ℝ)
                  := by
            refine Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_
            rw [EncodedLinearCostInstance.costVec_eq_getD,
              EncodedCongestionInstance.withCosts_costs]
            simp [finCongr_apply]
          have hmin_eq :
              minLinearCost (fun e : Fin inst.capacities.length => (costs.getD e.1 0 : ℝ))
                {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet} =
              (inst.withCosts costs).optCost := by
            rw [EncodedLinearCostInstance.optCost_eq, minLinearCost_eq_sInf, minLinearCost_eq_sInf]
            congr 1; ext v; constructor
            · rintro ⟨u, hu, rfl⟩
              refine ⟨u ∘ Fin.cast hlen'.symm,
                (EncodedCongestionInstance.withCosts_capSet inst costs).symm ▸ hu, ?_⟩
              refine (Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_).symm
              rw [EncodedLinearCostInstance.costVec_eq_getD,
                EncodedCongestionInstance.withCosts_costs]
              simp [Function.comp_apply, finCongr_apply]
            · rintro ⟨u, hu, rfl⟩
              refine ⟨u ∘ Fin.cast hlen', ?_, ?_⟩
              · change (u ∘ Fin.cast hlen') ∘ Fin.cast hlen'.symm ∈ inst.capSet
                rw [EncodedCongestionInstance.withCosts_capSet inst costs] at hu
                have hcomp : (u ∘ Fin.cast hlen') ∘ Fin.cast hlen'.symm = u := by ext e; simp
                rw [hcomp]; exact hu
              · refine Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_
                rw [EncodedLinearCostInstance.costVec_eq_getD,
                  EncodedCongestionInstance.withCosts_costs]
                simp [Function.comp_apply, finCongr_apply]
          have hopt_nn : 0 ≤ (inst.withCosts costs).optCost := by
            rw [EncodedLinearCostInstance.optCost_eq]
            exact minLinearCost_nonneg (EncodedLinearCostInstance.costVec_nonneg hwf')
              fun _ hu => (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq _ ▸ hu)).1
          rw [hsum_eq, hmin_eq]
          exact h3.trans (mul_le_mul_of_nonneg_right hle_α hopt_nn))
    -- Transport `minCongestion` back along `hcaps_len`.
    have hmc_eq :
        minCongestion (fun e : Fin inst.capacities.length => (inst.capacities.getD e.1 0 : ℝ))
          {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet} =
        inst.optCongestion := by
      rw [EncodedCongestionInstance.optCongestion_eq, minCongestion_eq_sInf, minCongestion_eq_sInf]
      congr 1; ext β; constructor
      · rintro ⟨hβ, u, hu, hle⟩
        refine ⟨hβ, u ∘ Fin.cast hcaps_len.symm, hu, fun e => ?_⟩
        simpa [EncodedCongestionInstance.capacityVec_eq_getD, Function.comp_apply] using
          hle (Fin.cast hcaps_len.symm e)
      · rintro ⟨hβ, u, hu, hle⟩
        refine ⟨hβ, u ∘ Fin.cast hcaps_len, ?_, fun e => ?_⟩
        · change (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm ∈ inst.capSet
          have hcomp : (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm = u := by ext e; simp
          rw [hcomp]; exact hu
        · simpa [EncodedCongestionInstance.capacityVec_eq_getD, Function.comp_apply] using
            hle (Fin.cast hcaps_len e)
    dsimp only at hspec
    rw [hmc_eq] at hspec
    exact hspec

/-- **Polynomial-time Lagrange-dual reduction (two-path routing)**: any polynomial-time
`α`-approximation algorithm for two-path-restricted linear-cost robust network design yields, for
every rational `0 < ε ≤ 1`, a polynomial-time `(1 + ε) α`-approximation algorithm for
two-path-restricted minimum congestion. -/
theorem polytime_twoPath_congestion_of_linearCost_oracle
    {alg : EncodedTwoPathLinearCostInstance → List ℚ}
    {αLin : EncodedTwoPathLinearCostInstance → ℝ}
    {αCong : EncodedTwoPathCongestionInstance → ℝ}
    (halg_poly : ComputableInPolyTime alg encEncodedTwoPathLinearCostInstance (encList encRat))
    (halg_approx : IsTwoPathLinearCostVectorApprox alg αLin)
    (hα_le : ∀ inst costs, inst.WellFormed → (inst.withCosts costs).WellFormed →
      αLin (inst.withCosts costs) ≤ αCong inst)
    (hα_one : ∀ inst, inst.WellFormed → 1 ≤ αCong inst)
    {eps : ℚ} (heps_pos : 0 < eps) (heps_le : eps ≤ 1) :
    ComputableInPolyTime (twoPathCongestionFromLinearCostOracle alg eps)
      encEncodedTwoPathCongestionInstance encRat ∧
    IsTwoPathCongestionApprox (twoPathCongestionFromLinearCostOracle alg eps)
      (fun inst => (1 + (eps : ℝ)) * αCong inst) := by
  constructor
  · unfold twoPathCongestionFromLinearCostOracle
    refine computableInPolyTime_ellipsoidCongestionSearch
      (encEncodedTwoPathCongestionInstance_capacities_polyTime id') (const eps) ?_
    have hwc : ComputableInPolyTime
        (fun p : EncodedTwoPathCongestionInstance × List ℚ => p.1.withCosts p.2)
        (encPair encEncodedTwoPathCongestionInstance (encList encRat))
        encEncodedTwoPathLinearCostInstance :=
      (encEncodedTwoPathLinearCostInstance_mk_polyTime
        (encEncodedTwoPathCongestionInstance_network_polyTime (fst _ _)) (snd _ _)
        (encEncodedTwoPathCongestionInstance_paths_polyTime (fst _ _))
        (encEncodedTwoPathCongestionInstance_polytope_polyTime (fst _ _))).of_enc_eq fun p =>
          congrArg encEncodedTwoPathLinearCostInstance (by ext <;> simp)
    exact halg_poly.comp hwc
  · rw [isTwoPathCongestionApprox_iff]
    intro inst hwf
    have hwf_d := (EncodedTwoPathCongestionInstance.wellFormed_iff inst).mp hwf
    have hcaps_len : inst.capacities.length = inst.network.edges.length := hwf_d.2.2.1
    have hspec := ellipsoidCongestionSearch_spec (caps := inst.capacities)
      (hm := hcaps_len ▸ hwf_d.2.1) (hc_pos := hwf_d.2.2.2.1)
      (heps_pos := heps_pos) (heps_le := heps_le)
      (U := {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet})
      (hU_poly := by
        obtain ⟨m, A, b, hEq⟩ := isMatrixPolyhedron_iff.mp (inst.isMatrixPolyhedron_capSet hwf)
        refine isMatrixPolyhedron_iff.mpr
          ⟨m, Matrix.of fun i j => A i (Fin.cast hcaps_len j), b, ?_⟩
        ext u
        simp only [Set.mem_ofPred_eq, hEq]
        constructor <;> intro h i
        · have hi := h i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
          refine le_trans (le_of_eq ?_) hi
          refine Fintype.sum_equiv (finCongr hcaps_len) _ _ fun e => ?_
          simp [Function.comp_apply, finCongr_apply]
        · have hi := h i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
          refine le_trans (le_of_eq ?_) hi
          refine Fintype.sum_equiv (finCongr hcaps_len.symm) _ _ fun e => ?_
          simp [Function.comp_apply, finCongr_apply])
      (hU_ne := by
        obtain ⟨u, hu⟩ := hwf_d.2.2.2.2.2.2.2.2
        refine ⟨u ∘ Fin.cast hcaps_len, ?_⟩
        change (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm ∈ inst.capSet
        have hcomp : (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm = u := by ext e; simp
        rw [hcomp]; exact hu)
      (hU_nn := fun u hu e =>
        (mem_pathCapSet_iff.mp (EncodedTwoPathCongestionInstance.capSet_eq _ ▸ hu)).1
          (Fin.cast hcaps_len e))
      (hα := hα_one inst hwf)
      (uAp := fun costs => alg (inst.withCosts costs))
      (huAp := fun costs hlen hnn => by
        have hwf' := inst.wellFormed_withCosts hwf (hlen.trans hcaps_len) hnn
        have hlen' : inst.capacities.length = (inst.withCosts costs).network.edges.length :=
          hcaps_len
        obtain ⟨h1, h2, h3⟩ := (isTwoPathLinearCostVectorApprox_iff.mp halg_approx)
          (inst.withCosts costs) hwf'
        refine ⟨h1.trans hcaps_len.symm, ?_, ?_⟩
        · change ((fun e : Fin inst.capacities.length =>
            ((alg (inst.withCosts costs)).getD e.1 0 : ℝ)) ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet
          have hfn :
              ((fun e : Fin inst.capacities.length =>
                ((alg (inst.withCosts costs)).getD e.1 0 : ℝ)) ∘ Fin.cast hcaps_len.symm) =
              fun e : Fin inst.network.edges.length =>
                ((alg (inst.withCosts costs)).getD e.1 0 : ℝ) := by
            ext e; simp
          rw [hfn, ← EncodedTwoPathCongestionInstance.withCosts_capSet inst costs]
          exact h2
        · have hle_α := hα_le inst costs hwf hwf'
          have hsum_eq :
              (∑ e : Fin inst.capacities.length,
                (costs.getD e.1 0 : ℝ) * ((alg (inst.withCosts costs)).getD e.1 0 : ℝ)) =
              ∑ e : Fin (inst.withCosts costs).network.edges.length,
                (inst.withCosts costs).costVec e * ((alg (inst.withCosts costs)).getD e.1 0 : ℝ)
                  := by
            refine Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_
            rw [EncodedTwoPathLinearCostInstance.costVec_eq_getD,
              EncodedTwoPathCongestionInstance.withCosts_costs]
            simp [finCongr_apply]
          have hmin_eq :
              minLinearCost (fun e : Fin inst.capacities.length => (costs.getD e.1 0 : ℝ))
                {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet} =
              (inst.withCosts costs).optCost := by
            rw [EncodedTwoPathLinearCostInstance.optCost_eq, minLinearCost_eq_sInf,
              minLinearCost_eq_sInf]
            congr 1; ext v; constructor
            · rintro ⟨u, hu, rfl⟩
              refine ⟨u ∘ Fin.cast hlen'.symm,
                (EncodedTwoPathCongestionInstance.withCosts_capSet inst costs).symm ▸ hu, ?_⟩
              refine (Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_).symm
              rw [EncodedTwoPathLinearCostInstance.costVec_eq_getD,
                EncodedTwoPathCongestionInstance.withCosts_costs]
              simp [Function.comp_apply, finCongr_apply]
            · rintro ⟨u, hu, rfl⟩
              refine ⟨u ∘ Fin.cast hlen', ?_, ?_⟩
              · change (u ∘ Fin.cast hlen') ∘ Fin.cast hlen'.symm ∈ inst.capSet
                rw [EncodedTwoPathCongestionInstance.withCosts_capSet inst costs] at hu
                have hcomp : (u ∘ Fin.cast hlen') ∘ Fin.cast hlen'.symm = u := by ext e; simp
                rw [hcomp]; exact hu
              · refine Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_
                rw [EncodedTwoPathLinearCostInstance.costVec_eq_getD,
                  EncodedTwoPathCongestionInstance.withCosts_costs]
                simp [Function.comp_apply, finCongr_apply]
          have hopt_nn : 0 ≤ (inst.withCosts costs).optCost := by
            rw [EncodedTwoPathLinearCostInstance.optCost_eq]
            exact minLinearCost_nonneg (EncodedTwoPathLinearCostInstance.costVec_nonneg hwf')
              fun _ hu => (mem_pathCapSet_iff.mp
                (EncodedTwoPathLinearCostInstance.capSet_eq _ ▸ hu)).1
          rw [hsum_eq, hmin_eq]
          exact h3.trans (mul_le_mul_of_nonneg_right hle_α hopt_nn))
    have hmc_eq :
        minCongestion (fun e : Fin inst.capacities.length => (inst.capacities.getD e.1 0 : ℝ))
          {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet} =
        inst.optCongestion := by
      rw [EncodedTwoPathCongestionInstance.optCongestion_eq, minCongestion_eq_sInf,
        minCongestion_eq_sInf]
      congr 1; ext β; constructor
      · rintro ⟨hβ, u, hu, hle⟩
        refine ⟨hβ, u ∘ Fin.cast hcaps_len.symm, hu, fun e => ?_⟩
        simpa [EncodedTwoPathCongestionInstance.capacityVec_eq_getD, Function.comp_apply] using
          hle (Fin.cast hcaps_len.symm e)
      · rintro ⟨hβ, u, hu, hle⟩
        refine ⟨hβ, u ∘ Fin.cast hcaps_len, ?_, fun e => ?_⟩
        · change (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm ∈ inst.capSet
          have hcomp : (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm = u := by ext e; simp
          rw [hcomp]; exact hu
        · simpa [EncodedTwoPathCongestionInstance.capacityVec_eq_getD, Function.comp_apply] using
            hle (Fin.cast hcaps_len e)
    dsimp only at hspec
    rw [hmc_eq] at hspec
    exact hspec

end RobustNetwork

end PaperLib
