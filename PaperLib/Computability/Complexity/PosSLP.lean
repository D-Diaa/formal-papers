/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.ResidueSign
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Space
public import CslibFrontier.Computability.Complexity.Reduction
public import PaperLib.Computability.Circuit.ArithmeticCircuitComplexity

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The PosSLP Decision Problem, Counting-Hierarchy Membership, and Rational SLP Evaluation

This module defines the decision problem `PosSLP` (`intSLPVal P > 0`) on constant-free integer
straight-line programs, proves under standard Lean axioms that `PosSLP` lies in the counting
hierarchy (`CountingLevel 9 encIntSLP`) and hence in `PSPACE`, and constructs a polynomial-time
many-one reduction to `PosSLP` from rational straight-line program positivity (`evalRatPosSLP`).

## Main definitions

* `PaperLib.Computability.PosSLP`: the set of `P : IntSLP` with `0 < intSLPVal P`.
* `PaperLib.Computability.evalIntSLPMod`, `PaperLib.Computability.intSLPResidueAccess`: modular
  gate-by-gate SLP evaluator and `IntegerResidueAccess` structure.
* `PaperLib.Computability.evalRatPosSLP`: SLP transformation reducing positivity of $F(p / q)$ for
  $q \neq 0$ to `PosSLP`.

## Main results

* `PaperLib.Computability.posSLP_mem_countingLevel_nine`,
  `PaperLib.Computability.posSLP_mem_PSPACE`: `PosSLP ∈ CountingLevel 9 encIntSLP ⊆ PSPACE` proved
  under standard Lean axioms.
* `PaperLib.Computability.polyTimeReducible_evalRatPos_posSLP`: polynomial-time many-one reduction
  from rational SLP positivity to `PosSLP`.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, `doi:10.1137/070697926`.
-/

public section

namespace PaperLib.Computability

open Cslib.Circuits Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### The `PosSLP` decision problem and modular residue evaluation -/

/-- **`PosSLP`** (Allender et al. 2009): the set of variable-free straight-line programs
`P : IntSLP` whose computed integer `intSLPVal P` is strictly positive. -/
def PosSLP : Set IntSLP := {P : IntSLP | 0 < intSLPVal P}

/-- Unfolding characterization of membership in `PosSLP`. -/
theorem mem_PosSLP_iff {P : IntSLP} : P ∈ PosSLP ↔ 0 < intSLPVal P := Iff.rfl

private def evalModGateStep (m : ℕ) (vals : List ℕ) (g : ConstFreeOp × List ℕ) : List ℕ :=
  let a := if g.2.length < 1 then 0 else vals.getD (g.2.getD 0 0) 0
  let b := if g.2.length < 2 then 0 else vals.getD (g.2.getD 1 0) 0
  let next :=
    if m = 0 then 0
    else
      match g.1 with
      | .one => 1 % m
      | .add => (a + b) % m
      | .sub => (a + (m - b % m)) % m
      | .mul => (a * b) % m
  vals ++ [next]

/-- Evaluate `P : IntSLP` modulo a natural number `m` gate by gate; returns `0` when `m = 0`. -/
def evalIntSLPMod (Pm : IntSLP × ℕ) : ℕ :=
  let vals := Pm.1.code.1.foldl (evalModGateStep Pm.2) []
  vals.getD (Pm.1.code.2.getD 0 0) 0

private lemma evalModGateStep_eq_zmod {m : ℕ} (hm : 0 < m)
    (gates : List (ConstFreeOp × List ℕ)) :
    (gates.foldl (evalModGateStep m) []).map (Nat.cast : ℕ → ZMod m) =
      Cslib.Circuits.evalCode (constFreeInterpretation (ZMod m)) 0 [] gates := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, evalModGateStep, List.map_append,
      List.map_singleton, ih, Cslib.Circuits.evalCode_append_singleton]
    congr 2
    have hget (idx : ℕ) :
        (((gates.foldl (evalModGateStep m) []).getD idx 0 : ℕ) : ZMod m) =
          (Cslib.Circuits.evalCode (constFreeInterpretation (ZMod m)) 0 [] gates).getD idx 0 := by
      rw [← ih]
      rcases lt_or_ge idx (gates.foldl (evalModGateStep m) []).length with hlt | hge
      · rw [List.getD_eq_getElem _ _ hlt,
          List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map]
      · rw [List.getD_eq_default _ _ hge,
          List.getD_eq_default _ _ (by simpa using hge), Nat.cast_zero]
    let a :=
      if g.2.length < 1 then 0 else (gates.foldl (evalModGateStep m) []).getD (g.2.getD 0 0) 0
    let b :=
      if g.2.length < 2 then 0 else (gates.foldl (evalModGateStep m) []).getD (g.2.getD 1 0) 0
    have ha0 : (g.2[0]?.elim 0 ((Cslib.Circuits.evalCode (constFreeInterpretation (ZMod m)) 0 []
        gates).getD · 0)) = (a : ZMod m) := by
      rcases g with ⟨op, _ | ⟨w0, rest⟩⟩
      · simp [a]
      · dsimp [a]; exact (hget w0).symm
    have ha1 : (g.2[1]?.elim 0 ((Cslib.Circuits.evalCode (constFreeInterpretation (ZMod m)) 0 []
        gates).getD · 0)) = (b : ZMod m) := by
      rcases g with ⟨op, _ | ⟨w0, _ | ⟨w1, rest⟩⟩⟩
      · simp [b]
      · simp [b]
      · dsimp [b]; exact (hget w1).symm
    simp only [Nat.ne_of_gt hm, ↓reduceIte]
    cases g.1 with
    | one => simp [ZMod.natCast_mod]
    | add =>
      change (((a + b) % m : ℕ) : ZMod m) = _
      rw [ZMod.natCast_mod, Nat.cast_add, constFreeInterpretation_add, ha0, ha1]
    | sub =>
      change (((a + (m - b % m)) % m : ℕ) : ZMod m) = _
      rw [ZMod.natCast_mod, Nat.cast_add, constFreeInterpretation_sub, ha0, ha1]
      have hmod_le : b % m ≤ m := (Nat.mod_lt b hm).le
      have hsub : ((m - b % m : ℕ) : ZMod m) = -((b : ZMod m)) := by
        rw [Nat.cast_sub hmod_le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      rw [hsub, sub_eq_add_neg]
    | mul =>
      change (((a * b) % m : ℕ) : ZMod m) = _
      rw [ZMod.natCast_mod, Nat.cast_mul, constFreeInterpretation_mul, ha0, ha1]

private lemma foldl_evalModGateStep_lt {m : ℕ} (hm : 0 < m)
    (gates : List (ConstFreeOp × List ℕ)) :
    ∀ v ∈ gates.foldl (evalModGateStep m) [], v < m := by
  induction gates using List.reverseRecOn with
  | nil => simp
  | append_singleton gates g ih =>
    intro v hv
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, evalModGateStep,
      Nat.ne_of_gt hm, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact ih v hv
    · cases g.1 <;> exact Nat.mod_lt _ hm

/-- For every positive modulus `m`, `evalIntSLPMod (P, m)` equals the canonical nonnegative residue
`(intSLPVal P % (m : ℤ)).toNat`. -/
theorem evalIntSLPMod_eq (P : IntSLP) {m : ℕ} (hm : 0 < m) :
    evalIntSLPMod (P, m) = (intSLPVal P % (m : ℤ)).toNat := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hlt : evalIntSLPMod (P, m) < m := by
    unfold evalIntSLPMod
    rcases List.getD_mem_or (P.code.1.foldl (evalModGateStep m) []) (P.code.2.getD 0 0) 0 with
      hmem | hzero
    · exact foldl_evalModGateStep_lt hm P.code.1 _ hmem
    · rw [hzero]; exact hm
  have hzmod : ((evalIntSLPMod (P, m) : ℕ) : ZMod m) = (intSLPVal P : ZMod m) := by
    have hhom := map_evalConstFreeSLP P (Int.castRingHom (ZMod m)) Fin.elim0
    have heq_in : (Int.castRingHom (ZMod m) ∘ (Fin.elim0 : Fin 0 → ℤ)) = Fin.elim0 :=
      funext fun i ↦ i.elim0
    change (intSLPVal P : ZMod m) =
      evalConstFreeSLP P (Int.castRingHom (ZMod m) ∘ Fin.elim0) at hhom
    rw [hhom, heq_in]
    change _ = P.eval (constFreeInterpretation (ZMod m)) Fin.elim0 0
    rw [Circuit.eval_eq_getD P (constFreeInterpretation (ZMod m)) 0]
    have hnil : List.ofFn (Fin.elim0 : Fin 0 → ZMod m) = [] := rfl
    rw [hnil, ← evalModGateStep_eq_zmod hm P.code.1]
    have hout : P.code.2.getD 0 0 = (P.outputs 0).toNat := by
      simp [Circuit.code, List.getD_eq_getElem?_getD]
    unfold evalIntSLPMod
    rw [hout]
    set l := P.code.1.foldl (evalModGateStep m) []
    rcases lt_or_ge (P.outputs 0).toNat l.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi),
        List.getElem_map]
    · rw [List.getD_eq_default _ _ hi, List.getD_eq_default _ _ (by simpa using hi), Nat.cast_zero]
  have hrem_nonneg : 0 ≤ intSLPVal P % (m : ℤ) := Int.emod_nonneg _ (by omega)
  have hrem_lt : (intSLPVal P % (m : ℤ)).toNat < m := by
    have := Int.emod_lt_of_pos (intSLPVal P) (by omega : 0 < (m : ℤ))
    omega
  have hzmod2 : (((intSLPVal P % (m : ℤ)).toNat : ℕ) : ZMod m) = (intSLPVal P : ZMod m) := by
    have hcast : (((intSLPVal P % (m : ℤ)).toNat : ℕ) : ℤ) = intSLPVal P % (m : ℤ) :=
      Int.toNat_of_nonneg hrem_nonneg
    have hcastZ : (((intSLPVal P % (m : ℤ)).toNat : ℕ) : ZMod m) =
        ((intSLPVal P % (m : ℤ) : ℤ) : ZMod m) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod m) hcast
    exact hcastZ.trans (by simp [ZMod.intCast_mod])
  have heq_zmod := hzmod.trans hzmod2.symm
  rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt hrem_lt] at heq_zmod

/-- `evalIntSLPMod` is computable in deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evalIntSLPMod :
    ComputableInPolyTime evalIntSLPMod (encPair encIntSLP encNat) encNat := by
  open ComputableInPolyTime in
  have hcode : ComputableInPolyTime (fun x : IntSLP × ℕ ↦ x.1.code)
      (encPair encIntSLP encNat) (Circuit.encCode encConstFreeOp) :=
    (of_eq (encIn := encIntSLP) (encOut := Circuit.encCode encConstFreeOp)
      fun _ ↦ rfl).comp (fst _ _)
  have hgates := hcode.fst'
  have houts := hcode.snd'
  have hm := snd encIntSLP encNat
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ConstFreeOp × List ℕ) ↦ evalModGateStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList encNat)) (Circuit.encGate encConstFreeOp))
      (encList encNat) := by
    have hmod := (fst (encPair encNat (encList encNat)) (Circuit.encGate encConstFreeOp)).fst'
    have hvals := (fst (encPair encNat (encList encNat)) (Circuit.encGate encConstFreeOp)).snd'
    have hgate := snd (encPair encNat (encList encNat)) (Circuit.encGate encConstFreeOp)
    have hop := hgate.fst'
    have hargs := hgate.snd'
    have hlen_args := unary_to_binary.comp ((length_list encNat).comp hargs)
    have ha_raw := listGetD_binary (encA := encNat) 0 hvals
      (listGetD_binary (encA := encNat) 0 hargs (const 0))
    have hb_raw := listGetD_binary (encA := encNat) 0 hvals
      (listGetD_binary (encA := encNat) 0 hargs (const 1))
    have ha := (binary_lt' hlen_args (const 1)).ite' (const 0) ha_raw
    have hb := (binary_lt' hlen_args (const 2)).ite' (const 0) hb_raw
    have hz : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ConstFreeOp × List ℕ) ↦ decide (q.1.1 = 0))
        (encPair (encPair encNat (encList encNat)) (Circuit.encGate encConstFreeOp)) encBool := by
      convert binary_le.comp (hmod.prod (const 0)) using 1
      funext q; simp
    have hone := binary_mod.comp ((const 1).prod hmod)
    have hadd := binary_mod.comp ((binary_add' ha hb).prod hmod)
    have hsub := binary_mod.comp
      ((binary_add' ha (binary_sub.comp (hmod.prod (binary_mod.comp (hb.prod hmod))))).prod hmod)
    have hmul := binary_mod.comp ((binary_mul' ha hb).prod hmod)
    have h_is_one : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ConstFreeOp × List ℕ) ↦ decide (q.2.1 = .one)) _ encBool :=
      (of_finite fun op : ConstFreeOp ↦ decide (op = .one)).comp hop
    have h_is_add : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ConstFreeOp × List ℕ) ↦ decide (q.2.1 = .add)) _ encBool :=
      (of_finite fun op : ConstFreeOp ↦ decide (op = .add)).comp hop
    have h_is_sub : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ConstFreeOp × List ℕ) ↦ decide (q.2.1 = .sub)) _ encBool :=
      (of_finite fun op : ConstFreeOp ↦ decide (op = .sub)).comp hop
    have hnext := hz.ite' (const 0)
      (h_is_one.ite' hone (h_is_add.ite' hadd (h_is_sub.ite' hsub hmul)))
    have happ := listAppend' hvals (hnext.cons' (const []))
    refine happ.of_enc_eq fun q ↦ congrArg (encList encNat) ?_
    rcases q with ⟨⟨m, vals⟩, ⟨op, args⟩⟩
    by_cases hm0 : m = 0
    · simp [evalModGateStep, hm0]
    · cases op <;> simp [evalModGateStep, hm0]
  have hle_m (m : ℕ) (gates : List (ConstFreeOp × List ℕ)) :
      ∀ v ∈ gates.foldl (evalModGateStep m) [], v ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0
      induction gates using List.reverseRecOn with
      | nil => simp
      | append_singleton gs g ih =>
        intro v hv
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, evalModGateStep] at hv
        simp only [ ↓reduceIte, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact ih v hv
        · exact le_rfl
    · exact fun v hv ↦ (foldl_evalModGateStep_lt (Nat.pos_of_ne_zero hm0) gates v hv).le
  have hlen_fold (m : ℕ) (gates : List (ConstFreeOp × List ℕ)) :
      (encList encNat (gates.foldl (evalModGateStep m) [])).length ≤
        gates.length * (2 * (encNat m).length + 2) := by
    have hlen_list : ∀ l : List ℕ, (∀ v ∈ l, v ≤ m) →
        (encList encNat l).length ≤ l.length * (2 * (encNat m).length + 2) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons v vs ih =>
        intro hall
        have hv : (encNat v).length ≤ (encNat m).length := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact Nat.size_le_size (hall v (by simp))
        have hvs := ih (fun u hu ↦ hall u (by simp [hu]))
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        nlinarith
    have hcard : (gates.foldl (evalModGateStep m) []).length = gates.length := by
      induction gates using List.reverseRecOn with
      | nil => rfl
      | append_singleton gs g ih => simp [evalModGateStep, ih]
    simpa [hcard] using hlen_list _ (hle_m m gates)
  have hfold : ComputableInPolyTime
      (fun x : IntSLP × ℕ ↦ x.1.code.1.foldl (evalModGateStep x.2) [])
      (encPair encIntSLP encNat) (encList encNat) := by
    refine foldlWith hm hgates (const []) hstep
      (B := fun x ↦ (encPair encIntSLP encNat x).length *
        (2 * (encPair encIntSLP encNat x).length + 2))
      (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 2))) ?_
    intro x i hi
    have h1 := hlen_fold x.2 (x.1.code.1.take i)
    have htake : (x.1.code.1.take i).length ≤ (encPair encIntSLP encNat x).length := by
      have hg_le : x.1.code.1.length ≤ (encIntSLP x.1).length := by
        have hs := SizedListEncoding.length_le (encA := Circuit.encGate encConstFreeOp)
          (encL := encList (Circuit.encGate encConstFreeOp)) x.1.code.1
        have hp := length_le_encPair_left (encList (Circuit.encGate encConstFreeOp))
          (encList encNat) x.1.code
        exact hs.trans hp
      exact (List.length_take_le' i _).trans
        (hg_le.trans (length_le_encPair_left encIntSLP encNat x))
    have hm_le : (encNat x.2).length ≤ (encPair encIntSLP encNat x).length :=
      length_le_encPair_right encIntSLP encNat x
    nlinarith
  exact listGetD_binary (encA := encNat) 0 hfold
    (listGetD_binary (encA := encNat) 0 houts (const 0))

/-- Uniform `IntegerResidueAccess` witness for `intSLPVal : IntSLP → ℤ` with magnitude exponent
`2 ^ P.size` and polynomial-time modular residue evaluator `evalIntSLPMod`. -/
def intSLPResidueAccess : IntegerResidueAccess intSLPVal where
  magnitudeExponent P := 2 ^ P.size
  admissible _ m := 0 < m
  modulus_pos _ _ hm := hm
  residue := evalIntSLPMod
  magnitude_le := natAbs_intSLPVal_le
  residue_eq P _ hm := evalIntSLPMod_eq P hm

/-- Under standard Lean axioms, `PosSLP` belongs to `CountingLevel 9 encIntSLP` in the counting
hierarchy (via modular residue sign recovery). -/
theorem posSLP_mem_countingLevel_nine : PosSLP ∈ CountingLevel 9 encIntSLP := by
  open ComputableInPolyTime in
  have hcode : ComputableInPolyTime (fun P : IntSLP ↦ P.code)
      encIntSLP (Circuit.encCode encConstFreeOp) := of_eq fun _ ↦ rfl
  have hsize : ComputableInPolyTime (fun P : IntSLP ↦ P.size) encIntSLP encUnary :=
    ((length_list (Circuit.encGate encConstFreeOp)).comp hcode.fst').of_enc_eq fun P ↦
      congrArg encUnary (Circuit.length_code_fst P).symm
  have hexp : ComputableInPolyTime intSLPResidueAccess.magnitudeExponent encIntSLP encNat :=
    binary_two_pow.comp hsize
  have hacc : intSLPResidueAccess.InCountingFunction 0 encIntSLP :=
    ⟨hexp, CountingFunction.of_polyTime computableInPolyTime_evalIntSLPMod⟩
  have hsign : (fun P : IntSLP ↦ (intSLPVal P).sign) ∈ CountingFunction 8 encIntSLP encIntBin := by
    simpa using intSLPResidueAccess.sign_mem_CountingFunction intSLPDecoder hacc
      (L := fun _ ↦ 0) (const 0) (fun P p hp ↦ (Cslib.PrimeWindowSign.prime _ _ ⟨p, hp⟩).pos)
  have hpos_bool : ComputableInPolyTime (fun z : ℤ ↦ decide (0 < z)) encIntBin encBool :=
    (intBin_lt.comp ((const (0 : ℤ)).prod id')).of_enc_eq fun _ ↦ rfl
  have hbool : (fun P : IntSLP ↦ decide (0 < (intSLPVal P).sign)) ∈
      CountingFunction 8 encIntSLP encBool :=
    CountingFunction.map hsign hpos_bool
  have hmem := CountingFunction.decision hbool
  have hset : {P : IntSLP | decide (0 < (intSLPVal P).sign) = true} = PosSLP := by
    ext P
    simp [PosSLP, Int.sign_pos_iff]
  rwa [hset] at hmem

/-- Under standard Lean axioms, `PosSLP` belongs to `PSPACE encIntSLP`. -/
theorem posSLP_mem_PSPACE : PosSLP ∈ PSPACE encIntSLP :=
  CountingLevel_subset_PSPACE 9 posSLP_mem_countingLevel_nine

/-! ### Polynomial-time reduction from rational SLP positivity to `PosSLP` -/

private def ratBase (x : UnivariateSLP × (ℤ × ℤ)) : Circuit constFreeSignature 0 (1 + 1 + 1) :=
  ((intConstSLP 0 x.2.1).append (intConstSLP 0 x.2.2)).append (oneConstFreeSLP 0)

private def ratInitGates (x : UnivariateSLP × (ℤ × ℤ)) : List (ConstFreeOp × List ℕ) :=
  let base := ratBase x
  let L0 := base.code.1.length
  let wP := base.code.2.getD 0 0
  let wQ := base.code.2.getD 1 0
  let w1 := base.code.2.getD 2 0
  base.code.1 ++
    [(.add, [wP, w1]), (.sub, [L0, w1]),
     (.add, [wQ, w1]), (.sub, [L0 + 2, w1]),
     (.one, [])]

private def ratInitState (x : UnivariateSLP × (ℤ × ℤ)) :
    List (ConstFreeOp × List ℕ) × List (ℕ × ℕ) :=
  let L0 := (ratBase x).code.1.length
  (ratInitGates x, [(L0 + 1, L0 + 3)])

private def ratStepPar (idx1 : ℕ) (st : List (ConstFreeOp × List ℕ) × List (ℕ × ℕ))
    (g : ConstFreeOp × List ℕ) : List (ConstFreeOp × List ℕ) × List (ℕ × ℕ) :=
  let gates := st.1
  let pairs := st.2
  let s := gates.length
  let nd0 := pairs.getD (g.2.getD 0 0) (idx1, idx1)
  let nd1 := pairs.getD (g.2.getD 1 0) (idx1, idx1)
  match g.1 with
  | .one => (gates, pairs ++ [(idx1, idx1)])
  | .add =>
    (gates ++ [(.mul, [nd0.1, nd1.2]), (.mul, [nd1.1, nd0.2]),
      (.add, [s, s + 1]), (.mul, [nd0.2, nd1.2])],
      pairs ++ [(s + 2, s + 3)])
  | .sub =>
    (gates ++ [(.mul, [nd0.1, nd1.2]), (.mul, [nd1.1, nd0.2]),
      (.sub, [s, s + 1]), (.mul, [nd0.2, nd1.2])],
      pairs ++ [(s + 2, s + 3)])
  | .mul =>
    (gates ++ [(.mul, [nd0.1, nd1.1]), (.mul, [nd0.2, nd1.2])],
      pairs ++ [(s, s + 1)])

private def ratFinalState (x : UnivariateSLP × (ℤ × ℤ)) :
    List (ConstFreeOp × List ℕ) × List (ℕ × ℕ) :=
  x.1.code.1.foldl (ratStepPar ((ratBase x).code.1.length + 4)) (ratInitState x)

private def ratAllCode (x : UnivariateSLP × (ℤ × ℤ)) :
    List (ConstFreeOp × List ℕ) × List ℕ :=
  let idx1 := (ratBase x).code.1.length + 4
  let finalSt := ratFinalState x
  let outND := finalSt.2.getD (x.1.code.2.getD 0 0) (idx1, idx1)
  (finalSt.1 ++ [(.mul, [outND.1, outND.2])], [finalSt.1.length])

/-- Construct an `IntSLP` from `(P, p, q) : UnivariateSLP × (ℤ × ℤ)` computing an integer `r * s`
such that when `q ≠ 0`, `(univariateSLPPoly P).eval₂ (algebraMap ℤ ℚ) (p / q) = r / s` with
`s ≠ 0`, so `0 < r * s ↔ 0 < F(p / q)`. -/
def evalRatPosSLP (x : UnivariateSLP × (ℤ × ℤ)) : IntSLP :=
  (Circuit.ofCode 0 1 (ratAllCode x)).getD (zeroConstFreeSLP 0)

private def evalZCode (gates : List (ConstFreeOp × List ℕ)) : List ℤ :=
  Cslib.Circuits.evalCode (constFreeInterpretation ℤ) 0 [] gates

private def evalQCode (r : ℚ) (gates : List (ConstFreeOp × List ℕ)) : List ℚ :=
  Cslib.Circuits.evalCode (constFreeInterpretation ℚ) 0 [r] gates

@[simp]
private lemma length_evalZCode (gates : List (ConstFreeOp × List ℕ)) :
    (evalZCode gates).length = gates.length := by
  simp [evalZCode]

@[simp]
private lemma length_evalQCode (r : ℚ) (gates : List (ConstFreeOp × List ℕ)) :
    (evalQCode r gates).length = 1 + gates.length := by
  simp [evalQCode]

private lemma evalZCode_append_singleton (gates : List (ConstFreeOp × List ℕ))
    (g : ConstFreeOp × List ℕ) :
    evalZCode (gates ++ [g]) = evalZCode gates ++
      [constFreeInterpretation ℤ g.1 fun a ↦ g.2[a.val]?.elim 0 ((evalZCode gates).getD · 0)] :=
  Cslib.Circuits.evalCode_append_singleton _ _ _ _ _

private lemma evalQCode_append_singleton (r : ℚ) (gates : List (ConstFreeOp × List ℕ))
    (g : ConstFreeOp × List ℕ) :
    evalQCode r (gates ++ [g]) = evalQCode r gates ++
      [constFreeInterpretation ℚ g.1 fun a ↦ g.2[a.val]?.elim 0 ((evalQCode r gates).getD · 0)] :=
  Cslib.Circuits.evalCode_append_singleton _ _ _ _ _

private lemma getD_evalZCode_append_of_lt {gates ext : List (ConstFreeOp × List ℕ)} {w : ℕ}
    (hw : w < gates.length) :
    (evalZCode (gates ++ ext)).getD w 0 = (evalZCode gates).getD w 0 := by
  unfold evalZCode
  rw [Cslib.Circuits.evalCode_append]
  exact Cslib.Circuits.getD_evalCode_of_lt _ _ _ _ (by simpa using hw)

private lemma evalZCode_push_one (gates : List (ConstFreeOp × List ℕ)) :
    evalZCode (gates ++ [(.one, [])]) = evalZCode gates ++ [1] :=
  evalZCode_append_singleton _ _

private lemma evalZCode_push_add (gates : List (ConstFreeOp × List ℕ)) (u v : ℕ) :
    evalZCode (gates ++ [(.add, [u, v])]) =
      evalZCode gates ++ [(evalZCode gates).getD u 0 + (evalZCode gates).getD v 0] :=
  evalZCode_append_singleton _ _

private lemma evalZCode_push_sub (gates : List (ConstFreeOp × List ℕ)) (u v : ℕ) :
    evalZCode (gates ++ [(.sub, [u, v])]) =
      evalZCode gates ++ [(evalZCode gates).getD u 0 - (evalZCode gates).getD v 0] :=
  evalZCode_append_singleton _ _

private lemma evalZCode_push_mul (gates : List (ConstFreeOp × List ℕ)) (u v : ℕ) :
    evalZCode (gates ++ [(.mul, [u, v])]) =
      evalZCode gates ++ [(evalZCode gates).getD u 0 * (evalZCode gates).getD v 0] :=
  evalZCode_append_singleton _ _

private lemma isCodeFrom_push_bin {op : ConstFreeOp} (har : op.arity = 2) (u v : ℕ)
    {gates : List (ConstFreeOp × List ℕ)}
    (hc : Program.IsCodeFrom constFreeSignature 0 0 gates)
    (hu : u < gates.length) (hv : v < gates.length) :
    Program.IsCodeFrom constFreeSignature 0 0 (gates ++ [(op, [u, v])]) := by
  rw [Program.isCodeFrom_append]
  refine ⟨hc, ⟨har.symm, ?_⟩, trivial⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> omega

private lemma isCodeFrom_push_one {gates : List (ConstFreeOp × List ℕ)}
    (hc : Program.IsCodeFrom constFreeSignature 0 0 gates) :
    Program.IsCodeFrom constFreeSignature 0 0 (gates ++ [(.one, [])]) := by
  rw [Program.isCodeFrom_append]
  exact ⟨hc, ⟨rfl, fun _ hi ↦ by simp only [List.not_mem_nil] at hi⟩, trivial⟩

private lemma ratBase_wire_lt (x : UnivariateSLP × (ℤ × ℤ)) (j : Fin 3) :
    (ratBase x).code.2.getD j.val 0 < (ratBase x).code.1.length := by
  have hbase_v := (Circuit.isSome_ofCode_iff (σ := constFreeSignature) (n := 0) (m := 3)
    (code := (ratBase x).code)).mp (by simp)
  have hlen : (ratBase x).code.2.length = 3 := hbase_v.2.1
  have hmem : (ratBase x).code.2.getD j.val 0 ∈ (ratBase x).code.2 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hb := hbase_v.2.2 _ hmem
  omega

private lemma ratInitState_wf (x : UnivariateSLP × (ℤ × ℤ)) :
    let L0 := (ratBase x).code.1.length
    Program.IsCodeFrom constFreeSignature 0 0 (ratInitGates x) ∧
      L0 + 4 < (ratInitGates x).length ∧
      ∀ nd ∈ (ratInitState x).2, nd.1 < (ratInitGates x).length ∧
        nd.2 < (ratInitGates x).length := by
  have hbase_v := (Circuit.isSome_ofCode_iff (σ := constFreeSignature) (n := 0) (m := 3)
    (code := (ratBase x).code)).mp (by simp)
  set L0 := (ratBase x).code.1.length
  set wP := (ratBase x).code.2.getD 0 0
  set wQ := (ratBase x).code.2.getD 1 0
  set w1 := (ratBase x).code.2.getD 2 0
  have h0 : wP < L0 := ratBase_wire_lt x 0
  have h1 : wQ < L0 := ratBase_wire_lt x 1
  have h2 : w1 < L0 := ratBase_wire_lt x 2
  have hg_eq : ratInitGates x =
      (((((ratBase x).code.1 ++ [(.add, [wP, w1])]) ++ [(.sub, [L0, w1])]) ++
        [(.add, [wQ, w1])]) ++ [(.sub, [L0 + 2, w1])]) ++ [(.one, [])] := by
    dsimp only [ratInitGates, L0, wP, wQ, w1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hc1 := isCodeFrom_push_bin (op := .add) rfl wP w1 hbase_v.1 h0 h2
  have hc2 := isCodeFrom_push_bin (op := .sub) rfl L0 w1 hc1
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
  have hc3 := isCodeFrom_push_bin (op := .add) rfl wQ w1 hc2
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
  have hc4 := isCodeFrom_push_bin (op := .sub) rfl (L0 + 2) w1 hc3
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
  have hc5 := isCodeFrom_push_one hc4
  rw [← hg_eq] at hc5
  have hlen_ig : (ratInitGates x).length = L0 + 5 := by
    dsimp only [ratInitGates]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨hc5, by omega, ?_⟩
  intro nd hnd
  dsimp only [ratInitState] at hnd
  rw [List.mem_singleton] at hnd
  subst hnd
  exact ⟨by omega, by omega⟩

private lemma ratAllCode_isSome (x : UnivariateSLP × (ℤ × ℤ)) :
    (Circuit.ofCode (σ := constFreeSignature) 0 1 (ratAllCode x)).isSome := by
  set L0 := (ratBase x).code.1.length
  have hwf_fold : ∀ gs : List (ConstFreeOp × List ℕ),
      let st := gs.foldl (ratStepPar (L0 + 4)) (ratInitState x)
      Program.IsCodeFrom constFreeSignature 0 0 st.1 ∧ L0 + 4 < st.1.length ∧
        ∀ nd ∈ st.2, nd.1 < st.1.length ∧ nd.2 < st.1.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => exact ratInitState_wf x
    | append_singleton gs g ih =>
      dsimp only at ih ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := gs.foldl (ratStepPar (L0 + 4)) (ratInitState x)
      obtain ⟨hc, h4, hnd⟩ := ih
      have hlk (k : ℕ) : (st.2.getD k (L0 + 4, L0 + 4)).1 < st.1.length ∧
          (st.2.getD k (L0 + 4, L0 + 4)).2 < st.1.length := by
        rcases List.getD_mem_or st.2 k (L0 + 4, L0 + 4) with hm | hd
        · exact hnd _ hm
        · rw [hd]; exact ⟨h4, h4⟩
      rcases g with ⟨op, args⟩
      obtain ⟨h01, h02⟩ := hlk (args.getD 0 0)
      obtain ⟨h11, h12⟩ := hlk (args.getD 1 0)
      set nd0 := st.2.getD (args.getD 0 0) (L0 + 4, L0 + 4)
      set nd1 := st.2.getD (args.getD 1 0) (L0 + 4, L0 + 4)
      cases op <;> dsimp only [ratStepPar]
      · refine ⟨hc, h4, fun nd hm ↦ ?_⟩
        rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hnd nd hm
        · exact ⟨h4, h4⟩
      · have c1 := isCodeFrom_push_bin (op := .mul) rfl nd0.1 nd1.2 hc h01 h12
        have c2 := isCodeFrom_push_bin (op := .mul) rfl nd1.1 nd0.2 c1
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have c3 := isCodeFrom_push_bin (op := .add) rfl st.1.length (st.1.length + 1) c2
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have c4 := isCodeFrom_push_bin (op := .mul) rfl nd0.2 nd1.2 c3
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at c4
        refine ⟨c4, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
          fun nd hm ↦ ?_⟩
        rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · obtain ⟨a, b⟩ := hnd nd hm
          simp only [List.length_append, List.length_cons, List.length_nil]
          exact ⟨by omega, by omega⟩
        · simp only [List.length_append, List.length_cons, List.length_nil]
          exact ⟨by omega, by omega⟩
      · have c1 := isCodeFrom_push_bin (op := .mul) rfl nd0.1 nd1.2 hc h01 h12
        have c2 := isCodeFrom_push_bin (op := .mul) rfl nd1.1 nd0.2 c1
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have c3 := isCodeFrom_push_bin (op := .sub) rfl st.1.length (st.1.length + 1) c2
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        have c4 := isCodeFrom_push_bin (op := .mul) rfl nd0.2 nd1.2 c3
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at c4
        refine ⟨c4, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
          fun nd hm ↦ ?_⟩
        rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · obtain ⟨a, b⟩ := hnd nd hm
          simp only [List.length_append, List.length_cons, List.length_nil]
          exact ⟨by omega, by omega⟩
        · simp only [List.length_append, List.length_cons, List.length_nil]
          exact ⟨by omega, by omega⟩
      · have c1 := isCodeFrom_push_bin (op := .mul) rfl nd0.1 nd1.1 hc h01 h11
        have c2 := isCodeFrom_push_bin (op := .mul) rfl nd0.2 nd1.2 c1
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at c2
        refine ⟨c2, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
          fun nd hm ↦ ?_⟩
        rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · obtain ⟨a, b⟩ := hnd nd hm
          simp only [List.length_append, List.length_cons, List.length_nil]
          exact ⟨by omega, by omega⟩
        · simp only [List.length_append, List.length_cons, List.length_nil]
          exact ⟨by omega, by omega⟩
  obtain ⟨hc_f, h4_f, hnd_f⟩ := hwf_fold x.1.code.1
  set finSt := ratFinalState x
  set outND := finSt.2.getD (x.1.code.2.getD 0 0) (L0 + 4, L0 + 4)
  have hout_wf : outND.1 < finSt.1.length ∧ outND.2 < finSt.1.length := by
    rcases List.getD_mem_or finSt.2 (x.1.code.2.getD 0 0) (L0 + 4, L0 + 4) with hm | hd
    · exact hnd_f _ hm
    · dsimp only [outND]; rw [hd]; exact ⟨h4_f, h4_f⟩
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_push_bin (op := .mul) rfl outND.1 outND.2 hc_f hout_wf.1 hout_wf.2, rfl, ?_⟩
  dsimp only [ratAllCode, finSt]
  intro i hi
  simp only [List.mem_singleton] at hi
  subst hi
  simp only [List.length_append, List.length_singleton]
  omega

private lemma evalZCode_addSub_ext {op : ConstFreeOp}
    (hop : op = .add ∨ op = .sub) (gates : List (ConstFreeOp × List ℕ)) (nd0 nd1 : ℕ × ℕ)
    (h02 : nd0.2 < gates.length) (h11 : nd1.1 < gates.length) (h12 : nd1.2 < gates.length) :
    let s := gates.length
    let a0 := (evalZCode gates).getD nd0.1 0
    let b0 := (evalZCode gates).getD nd0.2 0
    let a1 := (evalZCode gates).getD nd1.1 0
    let b1 := (evalZCode gates).getD nd1.2 0
    let num := if op = .add then a0 * b1 + a1 * b0 else a0 * b1 - a1 * b0
    evalZCode (gates ++ [(.mul, [nd0.1, nd1.2]), (.mul, [nd1.1, nd0.2]),
      (op, [s, s + 1]), (.mul, [nd0.2, nd1.2])]) =
      evalZCode gates ++ [a0 * b1, a1 * b0, num, b0 * b1] := by
  dsimp only
  set s := gates.length
  let a0 := (evalZCode gates).getD nd0.1 0
  let b0 := (evalZCode gates).getD nd0.2 0
  let a1 := (evalZCode gates).getD nd1.1 0
  let b1 := (evalZCode gates).getD nd1.2 0
  have e1 : evalZCode (gates ++ [(.mul, [nd0.1, nd1.2])]) = evalZCode gates ++ [a0 * b1] :=
    evalZCode_push_mul gates nd0.1 nd1.2
  have e2 : evalZCode ((gates ++ [(.mul, [nd0.1, nd1.2])]) ++ [(.mul, [nd1.1, nd0.2])]) =
      evalZCode gates ++ [a0 * b1, a1 * b0] := by
    rw [evalZCode_push_mul, e1,
      List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact h11),
      List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact h02)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  have e3 : evalZCode (((gates ++ [(.mul, [nd0.1, nd1.2])]) ++ [(.mul, [nd1.1, nd0.2])]) ++
      [(op, [s, s + 1])]) =
      evalZCode gates ++ [a0 * b1, a1 * b0,
        if op = .add then a0 * b1 + a1 * b0 else a0 * b1 - a1 * b0] := by
    have rs0 : (evalZCode gates ++ [a0 * b1, a1 * b0]).getD s 0 = a0 * b1 := by
      rw [List.getD_append_right _ _ _ _ (by rw [length_evalZCode]), length_evalZCode,
        Nat.sub_self, List.getD_cons_zero]
    have rs1 : (evalZCode gates ++ [a0 * b1, a1 * b0]).getD (s + 1) 0 = a1 * b0 := by
      rw [List.getD_append_right _ _ _ _ (by rw [length_evalZCode]; omega), length_evalZCode,
        show s + 1 - s = 1 by omega]; rfl
    rcases hop with rfl | rfl
    · rw [evalZCode_push_add, e2, rs0, rs1]
      simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    · rw [evalZCode_push_sub, e2, rs0, rs1]
      simp only [reduceCtorEq, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  have hext_eq : gates ++ [(.mul, [nd0.1, nd1.2]), (.mul, [nd1.1, nd0.2]),
      (op, [s, s + 1]), (.mul, [nd0.2, nd1.2])] =
      (((gates ++ [(.mul, [nd0.1, nd1.2])]) ++ [(.mul, [nd1.1, nd0.2])]) ++
        [(op, [s, s + 1])]) ++ [(.mul, [nd0.2, nd1.2])] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hext_eq, evalZCode_push_mul, e3,
    List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact h02),
    List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact h12)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl

/-- When `q ≠ 0`, `evalRatPosSLP (P, p, q) ∈ PosSLP` holds if and only if the rational value
`Polynomial.aeval ((p : ℚ) / (q : ℚ)) (univariateSLPPoly P)` is strictly positive. -/
theorem evalRatPosSLP_mem_PosSLP_iff (P : UnivariateSLP) (p q : ℤ) (hq : q ≠ 0) :
    evalRatPosSLP (P, (p, q)) ∈ PosSLP ↔
      0 < Polynomial.aeval ((p : ℚ) / (q : ℚ)) (univariateSLPPoly P) := by
  let x : UnivariateSLP × (ℤ × ℤ) := (P, (p, q))
  let base := ratBase x
  let wP := base.code.2.getD 0 0
  let wQ := base.code.2.getD 1 0
  let w1 := base.code.2.getD 2 0
  let L0 := base.code.1.length
  let initGates := ratInitGates x
  let idxP := L0 + 1
  let idxQ := L0 + 3
  let idx1 := L0 + 4
  have hwP_lt : wP < L0 := ratBase_wire_lt x 0
  have hwQ_lt : wQ < L0 := ratBase_wire_lt x 1
  have hw1_lt : w1 < L0 := ratBase_wire_lt x 2
  have hbase_vals :
      (evalZCode base.code.1).getD wP 0 = p ∧
      (evalZCode base.code.1).getD wQ 0 = q ∧
      (evalZCode base.code.1).getD w1 0 = 1 := by
    have hev (j : Fin 3) :
        base.eval (constFreeInterpretation ℤ) Fin.elim0 j =
          (evalZCode base.code.1).getD (base.code.2.getD j.val 0) 0 := by
      have hout : base.code.2.getD j.val 0 = (base.outputs j).toNat := by
        fin_cases j <;> rfl
      rw [hout]
      exact Circuit.eval_eq_getD base (constFreeInterpretation ℤ) 0 Fin.elim0 j
    refine ⟨?_, ?_, ?_⟩
    · refine (hev 0).symm.trans ?_
      dsimp only [base, ratBase, x]
      rw [Circuit.eval_append]
      refine (Fin.append_left _ _ (0 : Fin 2)).trans ?_
      rw [Circuit.eval_append]
      exact (Fin.append_left _ _ (0 : Fin 1)).trans (eval_intConstSLP 0 p Fin.elim0)
    · refine (hev 1).symm.trans ?_
      dsimp only [base, ratBase, x]
      rw [Circuit.eval_append]
      refine (Fin.append_left _ _ (1 : Fin 2)).trans ?_
      rw [Circuit.eval_append]
      exact (Fin.append_right _ _ (0 : Fin 1)).trans (eval_intConstSLP 0 q Fin.elim0)
    · refine (hev 2).symm.trans ?_
      dsimp only [base, ratBase, x]
      rw [Circuit.eval_append]
      exact (Fin.append_right _ _ (0 : Fin 1)).trans (eval_oneConstFreeSLP 0 Fin.elim0)
  have hinit_vals :
      initGates.length = L0 + 5 ∧
      (evalZCode initGates).getD idxP 0 = p ∧
      (evalZCode initGates).getD idxQ 0 = q ∧
      (evalZCode initGates).getD idx1 0 = 1 := by
    let gA : List (ConstFreeOp × List ℕ) := base.code.1 ++ [(.add, [wP, w1])]
    let gB : List (ConstFreeOp × List ℕ) := gA ++ [(.sub, [L0, w1])]
    let gC : List (ConstFreeOp × List ℕ) := gB ++ [(.add, [wQ, w1])]
    let gD : List (ConstFreeOp × List ℕ) := gC ++ [(.sub, [L0 + 2, w1])]
    have hg1 : initGates = gD ++ [(.one, [])] := by
      dsimp only [initGates, ratInitGates, base, wP, wQ, w1, L0, gD, gC, gB, gA]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hlen0 : (evalZCode base.code.1).length = L0 := length_evalZCode _
    have evA : evalZCode gA = evalZCode base.code.1 ++ [p + 1] := by
      dsimp only [gA]
      rw [evalZCode_push_add, hbase_vals.1, hbase_vals.2.2]
    have hlenA : (evalZCode gA).length = L0 + 1 := by
      rw [evA, List.length_append, hlen0, List.length_singleton]
    have evB : evalZCode gB = evalZCode gA ++ [p] := by
      dsimp only [gB]
      rw [evalZCode_push_sub]
      have h0 : (evalZCode gA).getD L0 0 = p + 1 := by
        rw [evA, List.getD_append_right _ _ _ _ (by omega), hlen0, Nat.sub_self,
          List.getD_cons_zero]
      have h1 : (evalZCode gA).getD w1 0 = 1 := by
        rw [evA, List.getD_append _ _ _ _ (by omega)]; exact hbase_vals.2.2
      rw [h0, h1, add_sub_cancel_right]
    have hlenB : (evalZCode gB).length = L0 + 2 := by
      rw [evB, List.length_append, hlenA, List.length_singleton]
    have evC : evalZCode gC = evalZCode gB ++ [q + 1] := by
      dsimp only [gC]
      rw [evalZCode_push_add]
      have hQ' : (evalZCode gB).getD wQ 0 = q := by
        rw [evB, evA, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
        exact hbase_vals.2.1
      have h1' : (evalZCode gB).getD w1 0 = 1 := by
        rw [evB, evA, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
        exact hbase_vals.2.2
      rw [hQ', h1']
    have hlenC : (evalZCode gC).length = L0 + 3 := by
      rw [evC, List.length_append, hlenB, List.length_singleton]
    have evD : evalZCode gD = evalZCode gC ++ [q] := by
      dsimp only [gD]
      rw [evalZCode_push_sub]
      have h2 : (evalZCode gC).getD (L0 + 2) 0 = q + 1 := by
        rw [evC, List.getD_append_right _ _ _ _ (by omega), hlenB, Nat.sub_self,
          List.getD_cons_zero]
      have h1' : (evalZCode gC).getD w1 0 = 1 := by
        rw [evC, evB, evA]
        simp only [List.append_assoc]
        rw [List.getD_append _ _ _ _ (by omega)]
        exact hbase_vals.2.2
      rw [h2, h1', add_sub_cancel_right]
    have hlenD : (evalZCode gD).length = L0 + 4 := by
      rw [evD, List.length_append, hlenC, List.length_singleton]
    have evE : evalZCode initGates = evalZCode gD ++ [1] := by
      rw [hg1, evalZCode_push_one]
    have hlen_ig : initGates.length = L0 + 5 := by
      dsimp only [initGates, ratInitGates, base, L0]
      simp only [List.length_append, List.length_cons, List.length_nil]
    refine ⟨hlen_ig, ?_, ?_, ?_⟩
    · rw [evE, evD, evC, evB]
      simp only [idxP, List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getD_append_right _ _ _ _ (by omega), hlenA, Nat.sub_self, List.getD_cons_zero]
    · rw [evE, evD]
      simp only [idxQ, List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getD_append_right _ _ _ _ (by omega), hlenC, Nat.sub_self, List.getD_cons_zero]
    · rw [evE]
      dsimp only [idx1]
      rw [List.getD_append_right _ _ _ _ (by omega), hlenD, Nat.sub_self, List.getD_cons_zero]
  let qRat : ℚ := (p : ℚ) / (q : ℚ)
  have hfold_inv : ∀ (gs : List (ConstFreeOp × List ℕ)),
      Program.IsCodeFrom constFreeSignature 1 0 gs →
      let st := gs.foldl (ratStepPar idx1) (ratInitState x)
      initGates <+: st.1 ∧
      st.2.length = 1 + gs.length ∧
      (∀ nd ∈ st.2, nd.1 < st.1.length ∧ nd.2 < st.1.length ∧
        (evalZCode st.1).getD nd.2 0 ≠ 0) ∧
      (∀ i < 1 + gs.length,
        let nd := st.2.getD i (idx1, idx1)
        (((evalZCode st.1).getD nd.1 0 : ℤ) : ℚ) / (((evalZCode st.1).getD nd.2 0 : ℤ) : ℚ) =
          (evalQCode qRat gs).getD i 0) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _
      dsimp only [List.foldl_nil, ratInitState]
      refine ⟨List.prefix_refl _, by simp, ?_, ?_⟩
      · intro nd hnd
        simp only [List.mem_singleton] at hnd
        subst hnd
        have hlen_i : initGates.length = L0 + 5 := hinit_vals.1
        change L0 + 1 < initGates.length ∧ L0 + 3 < initGates.length ∧
          (evalZCode initGates).getD idxQ 0 ≠ 0
        refine ⟨by omega, by omega, ?_⟩
        rw [hinit_vals.2.2.1]; exact hq
      · intro i hi
        simp only [List.length_nil, Nat.add_zero] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        change (((evalZCode initGates).getD idxP 0 : ℤ) : ℚ) /
          (((evalZCode initGates).getD idxQ 0 : ℤ) : ℚ) = (evalQCode qRat []).getD 0 0
        rw [hinit_vals.2.1, hinit_vals.2.2.1]; rfl
    | append_singleton gs g ih =>
      intro hcode_gs
      rw [Program.isCodeFrom_append] at hcode_gs
      rcases g with ⟨op, args⟩
      obtain ⟨hgs_code, ⟨hg_len, hg_mem⟩, -⟩ := hcode_gs
      have ih' := ih hgs_code
      dsimp only at ih' ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := gs.foldl (ratStepPar idx1) (ratInitState x)
      obtain ⟨hpref_st, hlen_st, hnd_st, hrat_st⟩ := ih'
      have hidx1_lt : idx1 < st.1.length := by
        obtain ⟨t, ht⟩ := hpref_st
        have hlt_t := congrArg List.length ht
        have hlen_i := hinit_vals.1
        simp only [List.length_append] at hlt_t
        dsimp only [idx1]; omega
      have hidx1_val : (evalZCode st.1).getD idx1 0 = 1 := by
        obtain ⟨t, ht⟩ := hpref_st
        rw [← ht, getD_evalZCode_append_of_lt (by rw [hinit_vals.1]; dsimp [idx1]; omega)]
        exact hinit_vals.2.2.2
      let nd0 := st.2.getD (args.getD 0 0) (idx1, idx1)
      let nd1 := st.2.getD (args.getD 1 0) (idx1, idx1)
      have hnd_lookup (w : ℕ) :
          let nd := st.2.getD w (idx1, idx1)
          nd.1 < st.1.length ∧ nd.2 < st.1.length ∧ (evalZCode st.1).getD nd.2 0 ≠ 0 := by
        rcases List.getD_mem_or st.2 w (idx1, idx1) with hmem | hdef
        · exact hnd_st _ hmem
        · dsimp only; rw [hdef]; exact ⟨hidx1_lt, hidx1_lt, by rw [hidx1_val]; decide⟩
      have hnd0 := hnd_lookup (args.getD 0 0)
      have hnd1 := hnd_lookup (args.getD 1 0)
      have hbin_args (h2 : args.length = 2) :
          args.getD 0 0 < 1 + gs.length ∧ args.getD 1 0 < 1 + gs.length ∧
            (args[0]?.elim 0 ((evalQCode qRat gs).getD · 0)) =
              (evalQCode qRat gs).getD (args.getD 0 0) 0 ∧
            (args[1]?.elim 0 ((evalQCode qRat gs).getD · 0)) =
              (evalQCode qRat gs).getD (args.getD 1 0) 0 := by
        rcases args with _ | ⟨w0, _ | ⟨w1, _ | ⟨_, _⟩⟩⟩
        · simp at h2
        · simp at h2
        · have hm0 : w0 < 1 + (0 + gs.length) := hg_mem w0 (by simp)
          have hm1 : w1 < 1 + (0 + gs.length) := hg_mem w1 (by simp)
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact ⟨by omega, by omega, rfl, rfl⟩
        · simp at h2
      cases op with
      | one =>
        dsimp only [ratStepPar]
        refine ⟨hpref_st, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
        · intro nd hnd
          rw [List.mem_append, List.mem_singleton] at hnd
          rcases hnd with hnd | rfl
          · exact hnd_st nd hnd
          · exact ⟨hidx1_lt, hidx1_lt, by rw [hidx1_val]; decide⟩
        · intro i hi
          rw [evalQCode_append_singleton]
          simp only [List.length_append, List.length_singleton] at hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (1 + gs.length) + 1)) with
            hlt | rfl
          · rw [List.getD_append _ _ _ _ (by omega),
              List.getD_append _ _ _ _ (by rw [length_evalQCode]; omega)]
            exact hrat_st i hlt
          · rw [List.getD_append_right _ _ _ _ (by omega), hlen_st, Nat.sub_self,
              List.getD_cons_zero, List.getD_append_right _ _ _ _ (by rw [length_evalQCode]),
              length_evalQCode, Nat.sub_self, List.getD_cons_zero, hidx1_val]
            simp
      | add =>
        dsimp only [ratStepPar]
        set s := st.1.length
        let a0 := (evalZCode st.1).getD nd0.1 0
        let b0 := (evalZCode st.1).getD nd0.2 0
        let a1 := (evalZCode st.1).getD nd1.1 0
        let b1 := (evalZCode st.1).getD nd1.2 0
        have hev := evalZCode_addSub_ext (op := .add) (Or.inl rfl) st.1 nd0 nd1
          hnd0.2.1 hnd1.1 hnd1.2.1
        dsimp only [↓reduceIte] at hev
        set ext : List (ConstFreeOp × List ℕ) :=
          [(.mul, [nd0.1, nd1.2]), (.mul, [nd1.1, nd0.2]), (.add, [s, s + 1]),
            (.mul, [nd0.2, nd1.2])]
        have hnum_val : (evalZCode (st.1 ++ ext)).getD (s + 2) 0 = a0 * b1 + a1 * b0 := by
          rw [hev, List.getD_append_right _ _ _ _ (by rw [length_evalZCode]; omega),
            length_evalZCode, show s + 2 - s = 2 by omega]; rfl
        have hden_val : (evalZCode (st.1 ++ ext)).getD (s + 3) 0 = b0 * b1 := by
          rw [hev, List.getD_append_right _ _ _ _ (by rw [length_evalZCode]; omega),
            length_evalZCode, show s + 3 - s = 3 by omega]; rfl
        refine ⟨hpref_st.trans (List.prefix_append _ _),
          by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
        · intro nd hnd
          rw [List.mem_append, List.mem_singleton] at hnd
          rcases hnd with hnd | rfl
          · obtain ⟨h1, h2, h3⟩ := hnd_st nd hnd
            refine ⟨by simp only [ext, List.length_append, List.length_cons,
              List.length_nil]; omega,
              by simp only [ext, List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
            rwa [getD_evalZCode_append_of_lt h2]
          · refine ⟨by simp only [ext, s, List.length_append, List.length_cons,
            List.length_nil]; omega,
              by simp only [ext, s, List.length_append, List.length_cons, List.length_nil]; omega,
                ?_⟩
            rw [hden_val]; exact mul_ne_zero hnd0.2.2 hnd1.2.2
        · intro i hi
          rw [evalQCode_append_singleton]
          simp only [List.length_append, List.length_singleton] at hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (1 + gs.length) + 1)) with
            hlt | rfl
          · have hnd_i := hnd_st (st.2.getD i (idx1, idx1)) (by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
            rw [List.getD_append _ _ _ _ (by omega),
              List.getD_append _ _ _ _ (by rw [length_evalQCode]; omega),
              getD_evalZCode_append_of_lt hnd_i.1, getD_evalZCode_append_of_lt hnd_i.2.1]
            exact hrat_st i hlt
          · rw [List.getD_append_right _ _ _ _ (by omega), hlen_st, Nat.sub_self,
              List.getD_cons_zero, List.getD_append_right _ _ _ _ (by rw [length_evalQCode]),
              length_evalQCode, Nat.sub_self, List.getD_cons_zero, hnum_val, hden_val]
            obtain ⟨hw0_lt, hw1_lt', harg0, harg1⟩ := hbin_args hg_len
            have hr0 := hrat_st (args.getD 0 0) hw0_lt
            have hr1 := hrat_st (args.getD 1 0) hw1_lt'
            simp only [constFreeInterpretation_add, harg0, harg1, ← hr0, ← hr1]
            push_cast [a0, b0, a1, b1]
            rw [div_add_div _ _ (Int.cast_ne_zero.mpr hnd0.2.2) (Int.cast_ne_zero.mpr hnd1.2.2)]
            dsimp only [nd0, nd1]; ring
      | sub =>
        dsimp only [ratStepPar]
        set s := st.1.length
        let a0 := (evalZCode st.1).getD nd0.1 0
        let b0 := (evalZCode st.1).getD nd0.2 0
        let a1 := (evalZCode st.1).getD nd1.1 0
        let b1 := (evalZCode st.1).getD nd1.2 0
        have hev := evalZCode_addSub_ext (op := .sub) (Or.inr rfl) st.1 nd0 nd1
          hnd0.2.1 hnd1.1 hnd1.2.1
        dsimp only [reduceCtorEq, ↓reduceIte] at hev
        set ext : List (ConstFreeOp × List ℕ) :=
          [(.mul, [nd0.1, nd1.2]), (.mul, [nd1.1, nd0.2]), (.sub, [s, s + 1]),
            (.mul, [nd0.2, nd1.2])]
        have hnum_val : (evalZCode (st.1 ++ ext)).getD (s + 2) 0 = a0 * b1 - a1 * b0 := by
          rw [hev, List.getD_append_right _ _ _ _ (by rw [length_evalZCode]; omega),
            length_evalZCode, show s + 2 - s = 2 by omega]; rfl
        have hden_val : (evalZCode (st.1 ++ ext)).getD (s + 3) 0 = b0 * b1 := by
          rw [hev, List.getD_append_right _ _ _ _ (by rw [length_evalZCode]; omega),
            length_evalZCode, show s + 3 - s = 3 by omega]; rfl
        refine ⟨hpref_st.trans (List.prefix_append _ _),
          by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
        · intro nd hnd
          rw [List.mem_append, List.mem_singleton] at hnd
          rcases hnd with hnd | rfl
          · obtain ⟨h1, h2, h3⟩ := hnd_st nd hnd
            refine ⟨by simp only [ext, List.length_append, List.length_cons,
              List.length_nil]; omega,
              by simp only [ext, List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
            rwa [getD_evalZCode_append_of_lt h2]
          · refine ⟨by simp only [ext, s, List.length_append, List.length_cons,
            List.length_nil]; omega,
              by simp only [ext, s, List.length_append, List.length_cons, List.length_nil]; omega,
                ?_⟩
            rw [hden_val]; exact mul_ne_zero hnd0.2.2 hnd1.2.2
        · intro i hi
          rw [evalQCode_append_singleton]
          simp only [List.length_append, List.length_singleton] at hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (1 + gs.length) + 1)) with
            hlt | rfl
          · have hnd_i := hnd_st (st.2.getD i (idx1, idx1)) (by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
            rw [List.getD_append _ _ _ _ (by omega),
              List.getD_append _ _ _ _ (by rw [length_evalQCode]; omega),
              getD_evalZCode_append_of_lt hnd_i.1, getD_evalZCode_append_of_lt hnd_i.2.1]
            exact hrat_st i hlt
          · rw [List.getD_append_right _ _ _ _ (by omega), hlen_st, Nat.sub_self,
              List.getD_cons_zero, List.getD_append_right _ _ _ _ (by rw [length_evalQCode]),
              length_evalQCode, Nat.sub_self, List.getD_cons_zero, hnum_val, hden_val]
            obtain ⟨hw0_lt, hw1_lt', harg0, harg1⟩ := hbin_args hg_len
            have hr0 := hrat_st (args.getD 0 0) hw0_lt
            have hr1 := hrat_st (args.getD 1 0) hw1_lt'
            simp only [constFreeInterpretation_sub, harg0, harg1, ← hr0, ← hr1]
            push_cast [a0, b0, a1, b1]
            rw [div_sub_div _ _ (Int.cast_ne_zero.mpr hnd0.2.2) (Int.cast_ne_zero.mpr hnd1.2.2)]
            dsimp only [nd0, nd1]; ring
      | mul =>
        dsimp only [ratStepPar]
        set s := st.1.length
        set ext : List (ConstFreeOp × List ℕ) :=
          [(.mul, [nd0.1, nd1.1]), (.mul, [nd0.2, nd1.2])]
        let a0 := (evalZCode st.1).getD nd0.1 0
        let b0 := (evalZCode st.1).getD nd0.2 0
        let a1 := (evalZCode st.1).getD nd1.1 0
        let b1 := (evalZCode st.1).getD nd1.2 0
        have hev_ext : evalZCode (st.1 ++ ext) = evalZCode st.1 ++ [a0 * a1, b0 * b1] := by
          have e1 : evalZCode (st.1 ++ [(.mul, [nd0.1, nd1.1])]) = evalZCode st.1 ++ [a0 * a1] :=
            evalZCode_push_mul st.1 nd0.1 nd1.1
          have hext_eq : st.1 ++ ext = (st.1 ++ [(.mul, [nd0.1, nd1.1])]) ++
              [(.mul, [nd0.2, nd1.2])] := by
            simp only [ext, List.append_assoc, List.cons_append, List.nil_append]
          rw [hext_eq, evalZCode_push_mul, e1,
            List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact hnd0.2.1),
            List.getD_append _ _ _ _ (by rw [length_evalZCode]; exact hnd1.2.1)]
          simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
        have hnum_val : (evalZCode (st.1 ++ ext)).getD s 0 = a0 * a1 := by
          rw [hev_ext, List.getD_append_right _ _ _ _ (by rw [length_evalZCode]), length_evalZCode,
            Nat.sub_self, List.getD_cons_zero]
        have hden_val : (evalZCode (st.1 ++ ext)).getD (s + 1) 0 = b0 * b1 := by
          rw [hev_ext, List.getD_append_right _ _ _ _ (by rw [length_evalZCode]; omega),
            length_evalZCode, show s + 1 - s = 1 by omega]; rfl
        refine ⟨hpref_st.trans (List.prefix_append _ _),
          by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
        · intro nd hnd
          rw [List.mem_append, List.mem_singleton] at hnd
          rcases hnd with hnd | rfl
          · obtain ⟨h1, h2, h3⟩ := hnd_st nd hnd
            refine ⟨by simp only [ext, List.length_append, List.length_cons,
              List.length_nil]; omega,
              by simp only [ext, List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
            rwa [getD_evalZCode_append_of_lt h2]
          · refine ⟨by simp only [ext, s, List.length_append, List.length_cons,
            List.length_nil]; omega,
              by simp only [ext, s, List.length_append, List.length_cons, List.length_nil]; omega,
                ?_⟩
            rw [hden_val]; exact mul_ne_zero hnd0.2.2 hnd1.2.2
        · intro i hi
          rw [evalQCode_append_singleton]
          simp only [List.length_append, List.length_singleton] at hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (1 + gs.length) + 1)) with
            hlt | rfl
          · have hnd_i := hnd_st (st.2.getD i (idx1, idx1)) (by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
            rw [List.getD_append _ _ _ _ (by omega),
              List.getD_append _ _ _ _ (by rw [length_evalQCode]; omega),
              getD_evalZCode_append_of_lt hnd_i.1, getD_evalZCode_append_of_lt hnd_i.2.1]
            exact hrat_st i hlt
          · rw [List.getD_append_right _ _ _ _ (by omega), hlen_st, Nat.sub_self,
              List.getD_cons_zero, List.getD_append_right _ _ _ _ (by rw [length_evalQCode]),
              length_evalQCode, Nat.sub_self, List.getD_cons_zero, hnum_val, hden_val]
            obtain ⟨hw0_lt, hw1_lt', harg0, harg1⟩ := hbin_args hg_len
            have hr0 := hrat_st (args.getD 0 0) hw0_lt
            have hr1 := hrat_st (args.getD 1 0) hw1_lt'
            simp only [constFreeInterpretation_mul, harg0, harg1, ← hr0, ← hr1]
            push_cast [a0, b0, a1, b1]
            rw [div_mul_div_comm]
  have hP_valid := (Circuit.isSome_ofCode_iff (σ := constFreeSignature) (n := 1) (m := 1)
    (code := P.code)).mp (by simp)
  obtain ⟨_, hlen_fin, hnd_fin, hrat_fin⟩ := hfold_inv P.code.1 hP_valid.1
  set finalSt := ratFinalState x
  have hout_lt : P.code.2.getD 0 0 < 1 + P.code.1.length :=
    hP_valid.2.2 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  let outND := finalSt.2.getD (P.code.2.getD 0 0) (idx1, idx1)
  have houtND := hnd_fin outND (by
    dsimp only [outND]
    rw [List.getD_eq_getElem _ _
      (by rw [show finalSt.2.length = 1 + P.code.1.length from hlen_fin]; exact hout_lt)]
    exact List.getElem_mem _)
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (ratAllCode_isSome x)
  have hC_code := Circuit.code_of_ofCode_eq_some hC
  have heval_eq : evalRatPosSLP x = C := by rw [evalRatPosSLP, hC, Option.getD_some]
  let rZ := (evalZCode finalSt.1).getD outND.1 0
  let sZ := (evalZCode finalSt.1).getD outND.2 0
  have hintVal : intSLPVal C = rZ * sZ := by
    change C.eval (constFreeInterpretation ℤ) Fin.elim0 0 = rZ * sZ
    rw [Circuit.eval_eq_getD C (constFreeInterpretation ℤ) 0]
    have houtC : (C.outputs 0).toNat = finalSt.1.length := by
      have := congrArg Prod.snd hC_code
      simpa [Circuit.code, ratAllCode, finalSt] using this
    have hgC : C.code.1 = finalSt.1 ++ [(.mul, [outND.1, outND.2])] :=
      congrArg Prod.fst hC_code
    change (evalZCode C.code.1).getD (C.outputs 0).toNat 0 = rZ * sZ
    rw [houtC, hgC, evalZCode_append_singleton]
    have hev_mul : (constFreeInterpretation ℤ ConstFreeOp.mul fun a ↦
        [outND.1, outND.2][a.val]?.elim 0 ((evalZCode finalSt.1).getD · 0)) = rZ * sZ := by
      simp [rZ, sZ]
    rw [hev_mul, List.getD_append_right _ _ _ _ (by simp), length_evalZCode, Nat.sub_self,
      List.getD_cons_zero]
  have hrat_out : (rZ : ℚ) / (sZ : ℚ) =
      Polynomial.aeval ((p : ℚ) / (q : ℚ)) (univariateSLPPoly P) := by
    rw [aeval_univariateSLPPoly]
    change _ = P.eval (constFreeInterpretation ℚ) (fun _ ↦ (p : ℚ) / (q : ℚ)) 0
    rw [Circuit.eval_eq_getD P (constFreeInterpretation ℚ) 0]
    have houtP : P.code.2.getD 0 0 = (P.outputs 0).toNat := by
      simp [Circuit.code, List.getD_eq_getElem?_getD]
    change (rZ : ℚ) / (sZ : ℚ) = (evalQCode qRat P.code.1).getD (P.outputs 0).toNat 0
    rw [← houtP]
    exact hrat_fin (P.code.2.getD 0 0) hout_lt
  rw [mem_PosSLP_iff, show evalRatPosSLP (P, (p, q)) = C from heval_eq, hintVal, ← hrat_out]
  have hsZ_ne : sZ ≠ 0 := houtND.2.2
  have hsQ_sq : 0 < (sZ : ℚ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hsZ_ne)
  constructor
  · intro hpos
    have hposQ : (0 : ℚ) < (rZ : ℚ) * (sZ : ℚ) := by exact_mod_cast hpos
    have hdiv := div_pos hposQ hsQ_sq
    have hsQ : (sZ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsZ_ne
    have hsimp : ((rZ : ℚ) * (sZ : ℚ)) / (sZ : ℚ) ^ 2 = (rZ : ℚ) / (sZ : ℚ) := by
      rw [sq, mul_div_mul_right (rZ : ℚ) (sZ : ℚ) hsQ]
    rwa [hsimp] at hdiv
  · intro hdiv
    have hmul : (0 : ℚ) < ((rZ : ℚ) / (sZ : ℚ)) * (sZ : ℚ) ^ 2 := mul_pos hdiv hsQ_sq
    have hsimp : ((rZ : ℚ) / (sZ : ℚ)) * (sZ : ℚ) ^ 2 = (rZ : ℚ) * (sZ : ℚ) := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hsZ_ne)]
    rw [hsimp] at hmul
    exact_mod_cast hmul

private abbrev encRatIn : UnivariateSLP × (ℤ × ℤ) ↪ List Bool :=
  encPair encUnivariateSLP (encPair encIntBin encIntBin)

private abbrev encRatSt : (List (ConstFreeOp × List ℕ) × List (ℕ × ℕ)) ↪ List Bool :=
  encPair (encList (Circuit.encGate encConstFreeOp)) (encList (encPair encNat encNat))

private lemma encList_append_singleton_len {α : Type} (eA : α ↪ List Bool) (l : List α) (a : α) :
    (encList eA (l ++ [a])).length = (encList eA l).length + (2 * (eA a).length + 1) := by
  induction l with
  | nil => simp [encList_cons, length_frame]
  | cons b bs ihb =>
    rw [List.cons_append, encList_cons, encList_cons, List.length_append, List.length_append,
      length_frame, ihb]
    omega

private lemma encList_append_two_len {α : Type} (eA : α ↪ List Bool) (l : List α) (a b : α) :
    (encList eA (l ++ [a, b])).length =
      (encList eA l).length + (2 * (eA a).length + 1) + (2 * (eA b).length + 1) := by
  have h : l ++ [a, b] = (l ++ [a]) ++ [b] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [h, encList_append_singleton_len, encList_append_singleton_len]

private lemma encList_append_four_len {α : Type} (eA : α ↪ List Bool) (l : List α)
    (a b c d : α) :
    (encList eA (l ++ [a, b, c, d])).length =
      (encList eA l).length + (2 * (eA a).length + 1) + (2 * (eA b).length + 1) +
        (2 * (eA c).length + 1) + (2 * (eA d).length + 1) := by
  have h : l ++ [a, b, c, d] = ((l ++ [a, b]) ++ [c]) ++ [d] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [h, encList_append_singleton_len, encList_append_singleton_len, encList_append_two_len]

private lemma ratStepPar_foldl_enc_le (x : UnivariateSLP × (ℤ × ℤ)) (W : ℕ)
    (gs : List (ConstFreeOp × List ℕ))
    (hW : (ratBase x).code.1.length + 5 + 4 * gs.length ≤ W) :
    let st := gs.foldl (ratStepPar ((ratBase x).code.1.length + 4)) (ratInitState x)
    st.1.length ≤ (ratBase x).code.1.length + 5 + 4 * gs.length ∧
      (∀ nd ∈ st.2, nd.1 < W ∧ nd.2 < W) ∧
      (encRatSt st).length ≤ (encRatSt (ratInitState x)).length + gs.length * (200 * (W + 15)) := by
  set L0 := (ratBase x).code.1.length
  set initS := ratInitState x
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_, by simp⟩
    · dsimp only [initS, ratInitState, ratInitGates, L0, List.foldl_nil]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro nd hnd
      simp only [List.foldl_nil, initS, ratInitState, List.mem_singleton] at hnd
      subst hnd
      exact ⟨by omega, by omega⟩
  | append_singleton gs g ih =>
    dsimp only at ih ⊢
    simp only [List.length_append, List.length_singleton] at hW ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hslen, hndW, henc_le⟩ := ih (by omega)
    set st := gs.foldl (ratStepPar (L0 + 4)) initS
    have hidx1_W : L0 + 4 < W := by omega
    have hlookupW (k : ℕ) :
        (st.2.getD k (L0 + 4, L0 + 4)).1 < W ∧ (st.2.getD k (L0 + 4, L0 + 4)).2 < W := by
      rcases List.getD_mem_or st.2 k (L0 + 4, L0 + 4) with hm | hd
      · exact hndW _ hm
      · rw [hd]; exact ⟨hidx1_W, hidx1_W⟩
    have hbitW {v : ℕ} (hv : v < W) : (encNat v).length ≤ W := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self v).trans hv.le
    have hgate_len (op : ConstFreeOp) (u v : ℕ) (hu : u < W) (hv : v < W) :
        (Circuit.encGate encConstFreeOp (op, [u, v])).length ≤ 6 * W + 25 := by
      have hop_le : (encConstFreeOp op).length ≤ 5 := by cases op <;> decide
      have := hbitW hu; have := hbitW hv
      simp only [Circuit.encGate, length_encPair, encList_cons, encList_nil,
        List.length_append, length_frame, List.length_nil]
      omega
    have hpair_len (u v : ℕ) (hu : u < W) (hv : v < W) :
        (encPair encNat encNat (u, v)).length ≤ 3 * W + 5 := by
      have := hbitW hu; have := hbitW hv
      simp only [length_encPair]
      omega
    rcases g with ⟨op, args⟩
    have h0W := hlookupW (args.getD 0 0)
    have h1W := hlookupW (args.getD 1 0)
    cases op with
    | one =>
      dsimp only [ratStepPar]
      refine ⟨by omega, ?_, ?_⟩
      · intro nd hnd
        rw [List.mem_append, List.mem_singleton] at hnd
        rcases hnd with hnd | rfl
        · exact hndW nd hnd
        · exact ⟨hidx1_W, hidx1_W⟩
      · have hp1 := hpair_len (L0 + 4) (L0 + 4) hidx1_W hidx1_W
        simp only [encRatSt, length_encPair] at henc_le ⊢
        rw [encList_append_singleton_len, Nat.add_one_mul gs.length (200 * (W + 15))]
        omega
    | add =>
      dsimp only [ratStepPar]
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_⟩
      · intro nd hnd
        rw [List.mem_append, List.mem_singleton] at hnd
        rcases hnd with hnd | rfl
        · exact hndW nd hnd
        · exact ⟨by omega, by omega⟩
      · have hg1 := hgate_len .mul _ _ h0W.1 h1W.2
        have hg2 := hgate_len .mul _ _ h1W.1 h0W.2
        have hg3 := hgate_len .add st.1.length (st.1.length + 1) (by omega) (by omega)
        have hg4 := hgate_len .mul _ _ h0W.2 h1W.2
        have hp1 := hpair_len (st.1.length + 2) (st.1.length + 3) (by omega) (by omega)
        simp only [encRatSt, length_encPair] at henc_le ⊢
        rw [encList_append_four_len, encList_append_singleton_len,
          Nat.add_one_mul gs.length (200 * (W + 15))]
        omega
    | sub =>
      dsimp only [ratStepPar]
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_⟩
      · intro nd hnd
        rw [List.mem_append, List.mem_singleton] at hnd
        rcases hnd with hnd | rfl
        · exact hndW nd hnd
        · exact ⟨by omega, by omega⟩
      · have hg1 := hgate_len .mul _ _ h0W.1 h1W.2
        have hg2 := hgate_len .mul _ _ h1W.1 h0W.2
        have hg3 := hgate_len .sub st.1.length (st.1.length + 1) (by omega) (by omega)
        have hg4 := hgate_len .mul _ _ h0W.2 h1W.2
        have hp1 := hpair_len (st.1.length + 2) (st.1.length + 3) (by omega) (by omega)
        simp only [encRatSt, length_encPair] at henc_le ⊢
        rw [encList_append_four_len, encList_append_singleton_len,
          Nat.add_one_mul gs.length (200 * (W + 15))]
        omega
    | mul =>
      dsimp only [ratStepPar]
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_⟩
      · intro nd hnd
        rw [List.mem_append, List.mem_singleton] at hnd
        rcases hnd with hnd | rfl
        · exact hndW nd hnd
        · exact ⟨by omega, by omega⟩
      · have hg1 := hgate_len .mul _ _ h0W.1 h1W.1
        have hg2 := hgate_len .mul _ _ h0W.2 h1W.2
        have hp1 := hpair_len st.1.length (st.1.length + 1) (by omega) (by omega)
        simp only [encRatSt, length_encPair] at henc_le ⊢
        rw [encList_append_two_len, encList_append_singleton_len,
          Nat.add_one_mul gs.length (200 * (W + 15))]
        omega

private lemma computableInPolyTime_ratStepPar :
    ComputableInPolyTime
      (fun q : (ℕ × (List (ConstFreeOp × List ℕ) × List (ℕ × ℕ))) × (ConstFreeOp × List ℕ) ↦
        ratStepPar q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encRatSt) (Circuit.encGate encConstFreeOp)) encRatSt := by
  open ComputableInPolyTime in
  have mkGate2 (op : ConstFreeOp) {γ : Type} {eG : γ ↪ List Bool} {u v : γ → ℕ}
      (hu : ComputableInPolyTime u eG encNat) (hv : ComputableInPolyTime v eG encNat) :
      ComputableInPolyTime (fun a ↦ (op, [u a, v a])) eG (Circuit.encGate encConstFreeOp) :=
    (const op).prod (hu.cons' (hv.cons' (const [])))
  have hp_idx1 := (fst (encPair encNat encRatSt) (Circuit.encGate encConstFreeOp)).fst'
  have hst := (fst (encPair encNat encRatSt) (Circuit.encGate encConstFreeOp)).snd'
  have hgates := hst.fst'
  have hpairs := hst.snd'
  have hg := snd (encPair encNat encRatSt) (Circuit.encGate encConstFreeOp)
  have hop := hg.fst'
  have hargs := hg.snd'
  have hs := unary_to_binary.comp
    ((length_list (Circuit.encGate encConstFreeOp)).comp hgates)
  have hplen := unary_to_binary.comp ((length_list (encPair encNat encNat)).comp hpairs)
  have lookupPair (k : ℕ) : ComputableInPolyTime
      (fun q : (ℕ × (List (ConstFreeOp × List ℕ) × List (ℕ × ℕ))) × (ConstFreeOp × List ℕ) ↦
        q.1.2.2.getD (q.2.2.getD k 0) (q.1.1, q.1.1))
      (encPair (encPair encNat encRatSt) (Circuit.encGate encConstFreeOp))
      (encPair encNat encNat) := by
    have hw := listGetD_binary (encA := encNat) 0 hargs (const k)
    have hin := binary_lt' hw hplen
    have hraw := listGetD_binary (encA := encPair encNat encNat) (0, 0) hpairs hw
    refine (hin.ite' hraw (hp_idx1.prod hp_idx1)).of_enc_eq fun q ↦
      congrArg (encPair encNat encNat) ?_
    dsimp only [Function.comp_apply]
    by_cases hlt : q.2.2.getD k 0 < q.1.2.2.length
    · rw [ite_eq_left (decide_eq_true hlt), List.getD_eq_getElem _ _ hlt,
        List.getD_eq_getElem _ _ hlt]
    · rw [ite_eq_right (by simpa using hlt), List.getD_eq_default _ _ (not_lt.mp hlt)]
  have hnd0 := lookupPair 0
  have hnd1 := lookupPair 1
  have h_one := hgates.prod (listAppend' hpairs ((hp_idx1.prod hp_idx1).cons' (const [])))
  have h_add := (listAppend' hgates
      ((mkGate2 .mul hnd0.fst' hnd1.snd').cons'
        ((mkGate2 .mul hnd1.fst' hnd0.snd').cons'
          ((mkGate2 .add hs (binary_add' hs (const 1))).cons'
            ((mkGate2 .mul hnd0.snd' hnd1.snd').cons' (const [])))))).prod
    (listAppend' hpairs
      (((binary_add' hs (const 2)).prod (binary_add' hs (const 3))).cons' (const [])))
  have h_sub := (listAppend' hgates
      ((mkGate2 .mul hnd0.fst' hnd1.snd').cons'
        ((mkGate2 .mul hnd1.fst' hnd0.snd').cons'
          ((mkGate2 .sub hs (binary_add' hs (const 1))).cons'
            ((mkGate2 .mul hnd0.snd' hnd1.snd').cons' (const [])))))).prod
    (listAppend' hpairs
      (((binary_add' hs (const 2)).prod (binary_add' hs (const 3))).cons' (const [])))
  have h_mul := (listAppend' hgates
      ((mkGate2 .mul hnd0.fst' hnd1.fst').cons'
        ((mkGate2 .mul hnd0.snd' hnd1.snd').cons' (const [])))).prod
    (listAppend' hpairs ((hs.prod (binary_add' hs (const 1))).cons' (const [])))
  have isOp (o : ConstFreeOp) : ComputableInPolyTime
      (fun q : (ℕ × (List (ConstFreeOp × List ℕ) × List (ℕ × ℕ))) × (ConstFreeOp × List ℕ) ↦
        decide (q.2.1 = o)) _ encBool :=
    (of_finite fun op : ConstFreeOp ↦ decide (op = o)).comp hop
  refine ((isOp .one).ite' h_one
    ((isOp .add).ite' h_add ((isOp .sub).ite' h_sub h_mul))).of_enc_eq
    fun q ↦ congrArg encRatSt ?_
  rcases q with ⟨⟨idx1, gates, pairs⟩, ⟨op, args⟩⟩
  cases op <;> rfl

/-- `evalRatPosSLP` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evalRatPosSLP :
    ComputableInPolyTime evalRatPosSLP
      (encPair encUnivariateSLP (encPair encIntBin encIntBin)) encIntSLP := by
  open ComputableInPolyTime in
  have hP_code : ComputableInPolyTime (fun x : UnivariateSLP × (ℤ × ℤ) ↦ x.1.code)
      encRatIn (Circuit.encCode encConstFreeOp) :=
    (of_eq (encIn := encUnivariateSLP) (encOut := Circuit.encCode encConstFreeOp)
      fun _ ↦ rfl).comp (fst encUnivariateSLP (encPair encIntBin encIntBin))
  have hpq_in := snd encUnivariateSLP (encPair encIntBin encIntBin)
  have hp_slp := (computableInPolyTime_intConstSLP 0).comp hpq_in.fst'
  have hq_slp := (computableInPolyTime_intConstSLP 0).comp hpq_in.snd'
  have hp_code := (of_eq (encIn := encIntSLP) (encOut := Circuit.encCode encConstFreeOp)
    fun _ ↦ rfl).comp hp_slp
  have hq_code := (of_eq (encIn := encIntSLP) (encOut := Circuit.encCode encConstFreeOp)
    fun _ ↦ rfl).comp hq_slp
  have hpq_code := Circuit.computableInPolyTime_appendCode (const 0) hp_code hq_code
  have hbase_code : ComputableInPolyTime (fun x ↦ (ratBase x).code)
      encRatIn (Circuit.encCode encConstFreeOp) := by
    refine (Circuit.computableInPolyTime_appendCode (const 0) hpq_code
      (const (oneConstFreeSLP 0).code)).of_enc_eq
      fun x ↦ congrArg (Circuit.encCode encConstFreeOp) ?_
    simp [ratBase, Circuit.code_append]
  have hwP := listGetD_binary (encA := encNat) 0 hbase_code.snd' (const 0)
  have hwQ := listGetD_binary (encA := encNat) 0 hbase_code.snd' (const 1)
  have hw1 := listGetD_binary (encA := encNat) 0 hbase_code.snd' (const 2)
  have hL0 := unary_to_binary.comp
    ((length_list (Circuit.encGate encConstFreeOp)).comp hbase_code.fst')
  have hidxP := binary_add' hL0 (const 1)
  have hidxQ := binary_add' hL0 (const 3)
  have hidx1 := binary_add' hL0 (const 4)
  have mkGate2 (op : ConstFreeOp) {u v : UnivariateSLP × (ℤ × ℤ) → ℕ}
      (hu : ComputableInPolyTime u encRatIn encNat)
      (hv : ComputableInPolyTime v encRatIn encNat) :
      ComputableInPolyTime (fun a ↦ (op, [u a, v a])) encRatIn
        (Circuit.encGate encConstFreeOp) :=
    (const op).prod (hu.cons' (hv.cons' (const [])))
  have hinitGates : ComputableInPolyTime ratInitGates
      encRatIn (encList (Circuit.encGate encConstFreeOp)) :=
    (listAppend' hbase_code.fst'
      ((mkGate2 .add hwP hw1).cons'
        ((mkGate2 .sub hL0 hw1).cons'
          ((mkGate2 .add hwQ hw1).cons'
            ((mkGate2 .sub (binary_add' hL0 (const 2)) hw1).cons'
              (const [(.one, [])])))))).of_enc_eq fun _ ↦
      congrArg (encList (Circuit.encGate encConstFreeOp)) rfl
  have hinitSt : ComputableInPolyTime ratInitState encRatIn encRatSt :=
    (hinitGates.prod ((hidxP.prod hidxQ).cons' (const []))).of_enc_eq fun _ ↦ congrArg encRatSt rfl
  obtain ⟨cI, dI, hI_len⟩ := hinitSt.polyBounded_length.exists_le
  have hfold : ComputableInPolyTime ratFinalState encRatIn encRatSt := by
    have hpI : PolyBounded (fun x : UnivariateSLP × (ℤ × ℤ) ↦ (encRatIn x).length)
        (fun x ↦ cI * ((encRatIn x).length + 1) ^ dI) :=
      PolyBounded.of_forall_le cI dI fun _ ↦ le_rfl
    have hB : PolyBounded (fun x : UnivariateSLP × (ℤ × ℤ) ↦ (encRatIn x).length)
        (fun x ↦ cI * ((encRatIn x).length + 1) ^ dI +
          200 * ((encRatIn x).length + 1) *
            ((cI * ((encRatIn x).length + 1) ^ dI + 4 * (encRatIn x).length) + 20)) :=
      hpI.add ((((PolyBounded.const 200).mul (PolyBounded.self.add (.const 1))).mul
        ((hpI.add ((PolyBounded.const 4).mul PolyBounded.self)).add (.const 20))))
    refine (foldlWith (encIn := encRatIn) (encA := Circuit.encGate encConstFreeOp)
      (encL := encList (Circuit.encGate encConstFreeOp)) (encB := encRatSt) (encP := encNat)
      hidx1 hP_code.fst' hinitSt computableInPolyTime_ratStepPar hB ?_).of_enc_eq fun _ ↦
      congrArg encRatSt rfl
    intro x i _
    have hinit_le : (encRatSt (ratInitState x)).length ≤
        cI * ((encRatIn x).length + 1) ^ dI := hI_len x
    have hL0_le : (ratBase x).code.1.length ≤ (encRatSt (ratInitState x)).length := by
      have hs := SizedListEncoding.length_le (encA := Circuit.encGate encConstFreeOp)
        (encL := encList (Circuit.encGate encConstFreeOp)) (ratInitState x).1
      have hp := length_le_encPair_left (encList (Circuit.encGate encConstFreeOp))
        (encList (encPair encNat encNat)) (ratInitState x)
      have : (ratBase x).code.1.length ≤ (ratInitState x).1.length := by
        simp [ratInitState, ratInitGates]
      dsimp only [encRatSt]
      omega
    have htake_le : (x.1.code.1.take i).length ≤ (encRatIn x).length := by
      have hs := SizedListEncoding.length_le (encA := Circuit.encGate encConstFreeOp)
        (encL := encList (Circuit.encGate encConstFreeOp)) x.1.code.1
      have hp := length_le_encPair_left (encList (Circuit.encGate encConstFreeOp))
        (encList encNat) x.1.code
      have hx := length_le_encPair_left encUnivariateSLP (encPair encIntBin encIntBin) x
      exact (List.length_take_le' i _).trans (hs.trans (hp.trans hx))
    let W := (ratBase x).code.1.length + 5 + 4 * (x.1.code.1.take i).length
    have hres := (ratStepPar_foldl_enc_le x W (x.1.code.1.take i) le_rfl).2.2
    have hW20 : 200 * (W + 15) ≤
        200 * ((cI * ((encRatIn x).length + 1) ^ dI + 4 * (encRatIn x).length) + 20) := by
      dsimp only [W]; omega
    have hmul_le : (x.1.code.1.take i).length * (200 * (W + 15)) ≤
        200 * ((encRatIn x).length + 1) *
          ((cI * ((encRatIn x).length + 1) ^ dI + 4 * (encRatIn x).length) + 20) := by
      calc (x.1.code.1.take i).length * (200 * (W + 15))
          ≤ ((encRatIn x).length + 1) *
              (200 * ((cI * ((encRatIn x).length + 1) ^ dI + 4 * (encRatIn x).length) + 20)) :=
            Nat.mul_le_mul (htake_le.trans (Nat.le_succ _)) hW20
        _ = 200 * ((encRatIn x).length + 1) *
              ((cI * ((encRatIn x).length + 1) ^ dI + 4 * (encRatIn x).length) + 20) := by ring
    exact hres.trans (Nat.add_le_add hinit_le hmul_le)
  have hplen_fin := unary_to_binary.comp
    ((length_list (encPair encNat encNat)).comp hfold.snd')
  have hout_idx := listGetD_binary (encA := encNat) 0 hP_code.snd' (const 0)
  have houtND : ComputableInPolyTime
      (fun x : UnivariateSLP × (ℤ × ℤ) ↦
        (ratFinalState x).2.getD (x.1.code.2.getD 0 0)
          ((ratBase x).code.1.length + 4, (ratBase x).code.1.length + 4))
      encRatIn (encPair encNat encNat) := by
    have hin := binary_lt' hout_idx hplen_fin
    have hraw := listGetD_binary (encA := encPair encNat encNat) (0, 0) hfold.snd' hout_idx
    refine (hin.ite' hraw (hidx1.prod hidx1)).of_enc_eq fun x ↦
      congrArg (encPair encNat encNat) ?_
    dsimp only [Function.comp_apply]
    by_cases hlt : x.1.code.2.getD 0 0 < (ratFinalState x).2.length
    · rw [ite_eq_left (decide_eq_true hlt), List.getD_eq_getElem _ _ hlt,
        List.getD_eq_getElem _ _ hlt]
    · rw [ite_eq_right (by simpa using hlt), List.getD_eq_default _ _ (not_lt.mp hlt)]
  have hallLen := unary_to_binary.comp
    ((length_list (Circuit.encGate encConstFreeOp)).comp hfold.fst')
  have hallCode : ComputableInPolyTime ratAllCode encRatIn (Circuit.encCode encConstFreeOp) :=
    ((listAppend' hfold.fst' ((mkGate2 .mul houtND.fst' houtND.snd').cons' (const []))).prod
      (hallLen.cons' (const []))).of_enc_eq fun _ ↦
      congrArg (Circuit.encCode encConstFreeOp) rfl
  refine hallCode.of_enc_eq fun x ↦ congrArg (Circuit.encCode encConstFreeOp) ?_
  change (evalRatPosSLP x).code = ratAllCode x
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (ratAllCode_isSome x)
  rw [evalRatPosSLP, hC, Option.getD_some, Circuit.code_of_ofCode_eq_some hC]

/-- Polynomial-time many-one reduction from testing positivity of a univariate SLP at a rational
point `p / q` (encoded as `(P, (p, q))` with guard `q ≠ 0`) to `PosSLP`. -/
theorem polyTimeReducible_evalRatPos_posSLP :
    PolyTimeReducible (encPair encUnivariateSLP (encPair encIntBin encIntBin)) encIntSLP
      {x : UnivariateSLP × (ℤ × ℤ) |
        x.2.2 ≠ 0 ∧ 0 < Polynomial.aeval ((x.2.1 : ℚ) / (x.2.2 : ℚ)) (univariateSLPPoly x.1)}
      PosSLP := by
  open ComputableInPolyTime in
  have hq_ne : ComputableInPolyTime
      (fun x : UnivariateSLP × (ℤ × ℤ) ↦ decide (x.2.2 ≠ 0))
      (encPair encUnivariateSLP (encPair encIntBin encIntBin)) encBool := by
    have hq := (snd encUnivariateSLP (encPair encIntBin encIntBin)).snd'
    have hlt0 := intBin_lt.comp (hq.prod (const 0))
    have hgt0 := intBin_lt.comp ((const 0).prod hq)
    refine (bool_or.comp (hlt0.prod hgt0)).of_enc_eq fun x ↦ congrArg encBool ?_
    dsimp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    omega
  refine ⟨fun x ↦ if decide (x.2.2 ≠ 0) then evalRatPosSLP x else zeroConstFreeSLP 0,
    hq_ne.ite' computableInPolyTime_evalRatPosSLP (const (zeroConstFreeSLP 0)), fun x ↦ ?_⟩
  by_cases hq : x.2.2 ≠ 0
  · simp [hq, evalRatPosSLP_mem_PosSLP_iff x.1 x.2.1 x.2.2 hq]
  · simp [hq, PosSLP]

end PaperLib.Computability
