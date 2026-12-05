/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.DecisionProblems

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Move Verification and $\mathrm{NP}$ Membership for Firefighting

Polynomial-time field extractors for canonical firefighting instance encodings, deterministic
polynomial-time single-step move verification (`Computability.stepMoveValidLanguage_inP`),
$\mathrm{NP}$ membership (`Computability.InNP`) for classical `$b$-Firefighter` (general,
bipartite, connected, and connected bipartite singleton-fire), distance-restricted (`DR-$b$-FF`),
distance-path-restricted (`DPR-$b$-FF`, general and bipartite), and weighted `DPR-$b$-FF`
(`Weighted-DPR-$b$-FF`), together with separating witnesses on `SimpleGraph.pathGraph 5`.

## Main declarations

- **Polynomial-time instance extractors**: `Computability.computableInPolyTime_firefighter_*`,
  `Computability.computableInPolyTime_distFirefighter_*`,
  `Computability.computableInPolyTime_weightedDistFirefighter_*`, and
  `Computability.computableInPolyTime_stepMove_*`.
- **Single-step move verification in $\mathrm{P}$**: `Computability.stepMoveValidLanguage_inP`.
- **$\mathrm{NP}$ membership**: `Computability.bFirefighterLanguage_inNP`,
  `Computability.bFirefighterBipartiteLanguage_inNP`,
  `Computability.bFirefighterConnectedLanguage_inNP`,
  `Computability.bFirefighterConnectedBipartiteSingletonLanguage_inNP`,
  `Computability.drFirefighterLanguage_inNP`, `Computability.dprFirefighterLanguage_inNP`,
  `Computability.dprFirefighterBipartiteLanguage_inNP`,
  `Computability.weightedDprFirefighterLanguage_inNP`.
- **Non-vacuity witnesses**: `Computability.exists_stepMoveValidLanguage_witness`,
  `Computability.exists_drFirefighterLanguage_witness`,
  `Computability.exists_dprFirefighterLanguage_witness`,
  `Computability.exists_weightedDprFirefighterLanguage_witness`.
-/

public section

namespace Computability

open PaperLib.Computability
open Turing.MultiTapeTM (encPair encBits encUnary encBool encList)

private abbrev MT := @Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Local List Helpers, Encodings, and Multi-Tape Primitives -/

section Helpers

open Turing.MultiTapeTM.ComputableInPolyTime (id' const fst snd range anyWithInput allWithInput
  anyConst allConst iterateWith foldlWith mapToBitsWithInput bitsGetDWithInput
  filterWithInput countPWithInput length_list bool_not decide_eq' unary_min
  unary_lt unary_le unary_add' unary_mul' of_eq)

private noncomputable def encFinGraph : SimpleGraph.FinGraph ↪ List Bool :=
  ⟨SimpleGraph.encodeFinGraph, SimpleGraph.encodeFinGraph_injective⟩

private noncomputable def encFirefighter : FirefighterInstance ↪ List Bool :=
  ⟨encodeFirefighter, encodeFirefighter_injective⟩

private noncomputable def encDistFirefighter : DistFirefighterInstance ↪ List Bool :=
  ⟨encodeDistFirefighter, encodeDistFirefighter_injective⟩

private noncomputable def encWeightedDistFirefighter :
    WeightedDistFirefighterInstance ↪ List Bool :=
  ⟨encodeWeightedDistFirefighter, encodeWeightedDistFirefighter_injective⟩

private noncomputable def encStepMove (b : ℕ) : StepMoveInstance b ↪ List Bool :=
  ⟨encodeStepMove b, encodeStepMove_injective b⟩

private local instance instHasCslibEncodingFinGraph :
    HasCslibEncoding SimpleGraph.encodeFinGraph encFinGraph := .of_eq fun _ ↦ rfl

private local instance instHasCslibEncodingFirefighter :
    HasCslibEncoding encodeFirefighter encFirefighter := .of_eq fun _ ↦ rfl

private local instance instHasCslibEncodingDistFirefighter :
    HasCslibEncoding encodeDistFirefighter encDistFirefighter := .of_eq fun _ ↦ rfl

private local instance instHasCslibEncodingWeightedDistFirefighter :
    HasCslibEncoding encodeWeightedDistFirefighter encWeightedDistFirefighter :=
  .of_eq fun _ ↦ rfl

private local instance instHasCslibEncodingStepMove (b : ℕ) :
    HasCslibEncoding (encodeStepMove b) (encStepMove b) := .of_eq fun _ ↦ rfl

private lemma finGraphAdjBit_iff (G : SimpleGraph.FinGraph) (x y : Fin G.fst) :
    finGraphAdjBit G x.val y.val = true ↔ G.snd.Adj x y := by
  classical
  change (SimpleGraph.encodeFinGraph G).getD (x.val * G.fst + y.val) false = true ↔ _
  rw [getD_encodeFinGraph_eq]; simp

private lemma encodeFirefighter_eq_tokens (I : FirefighterInstance) :
    encodeFirefighter I = [I.graph.fst, I.target].flatMap encodeUnaryNat ++
      (SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.fst).map I.initFire) := by
  simp [encodeFirefighter_def, List.append_assoc]

private lemma encodeDistFirefighter_eq_tokens (I : DistFirefighterInstance) :
    encodeDistFirefighter I = [I.graph.fst, I.distBound, I.target].flatMap encodeUnaryNat ++
      (SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.fst).map I.initFire) := by
  simp [encodeDistFirefighter_def, List.append_assoc]

private lemma encodeWeightedDistFirefighter_eq_tokens (I : WeightedDistFirefighterInstance) :
    encodeWeightedDistFirefighter I =
      ([I.graph.fst, I.distBound, I.target] ++ (List.finRange I.graph.fst).map I.weights).flatMap
        encodeUnaryNat ++
      (SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.fst).map I.initFire) := by
  simp [encodeWeightedDistFirefighter_def, List.flatMap_map, List.append_assoc]

private lemma encodeStepMove_eq_tokens (b : ℕ) (I : StepMoveInstance b) :
    encodeStepMove b I =
      ([I.graph.fst, I.distBound] ++ (List.finRange b).map (fun i ↦ (I.prevPos i).val) ++
          (List.finRange b).map (fun i ↦ (I.nextPos i).val)).flatMap encodeUnaryNat ++
        ([I.pathRestricted] ++
          SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.fst).map I.burnt) := by
  change encodeUnaryNat I.graph.fst ++ encodeUnaryNat I.distBound ++
      ((List.finRange b).flatMap fun i ↦ encodeUnaryNat (I.prevPos i).val) ++
      ((List.finRange b).flatMap fun i ↦ encodeUnaryNat (I.nextPos i).val) ++
      [I.pathRestricted] ++ SimpleGraph.encodeFinGraph I.graph ++
      (List.finRange I.graph.fst).map I.burnt = _
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map,
    List.append_nil, List.append_assoc]

@[local fun_prop] private lemma unary_eq_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : MT f enc encUnary) (hg : MT g enc encUnary) :
    MT (fun a ↦ decide (f a = g a)) enc encBool := decide_eq' hf hg

private lemma raw_bits_mt {α : Type} (enc : α ↪ List Bool) : MT (fun a ↦ enc a) enc encBits :=
  of_eq fun _ ↦ rfl

@[local fun_prop] private lemma nthUnaryToken_base :
    MT (fun p : List Bool × ℕ ↦ nthUnaryToken p.fst p.snd) (encPair encBits encUnary) encUnary := by
  have hfb : MT (fun p : List Bool × ℕ ↦ falseBefore p.fst p.snd)
      (encPair encBits encUnary) encUnary := by simp_rw [falseBefore_def]; fun_prop
  simp_rw [nthUnaryToken_def]; fun_prop

private lemma tok_eq_mt {α : Type} {enc : α ↪ List Bool} (ts : α → List ℕ) (tail : α → List Bool)
    (heq : ∀ a, enc a = (ts a).flatMap encodeUnaryNat ++ tail a) (k : ℕ) {f : α → ℕ}
    (hk : ∀ a, k < (ts a).length := by intro _; simp)
    (hv : ∀ a, (ts a)[k]'(hk a) = f a := by intro _; rfl) : MT f enc encUnary :=
  (nthUnaryToken_base.comp ((raw_bits_mt enc).prod (const k))).of_enc_eq fun a ↦
    congrArg encUnary (by
      simp only [Function.comp_apply, heq a, nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (hk a),
        hv a])

private lemma finGraph_numVertices_mt :
    MT (fun G : SimpleGraph.FinGraph ↦ G.fst) encFinGraph encUnary := by
  have hraw := raw_bits_mt encFinGraph
  have hcnt : MT (fun G : SimpleGraph.FinGraph ↦
      ((List.range (encFinGraph G).length).filter fun k ↦
        decide (k * k < (encFinGraph G).length)).length) encFinGraph encUnary := by fun_prop
  refine hcnt.of_enc_eq fun G ↦ congrArg encUnary ?_
  rw [show (encFinGraph G).length = G.fst * G.fst from SimpleGraph.length_encodeFinGraph G,
    List.filter_congr (q := fun k ↦ decide (k < G.fst)) fun k _ ↦ by
      rw [decide_eq_decide]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩]
  exact (length_filter_range_lt (G.fst * G.fst) G.fst (Nat.le_mul_self G.fst)).symm

private lemma adjOf_mt {α : Type} {enc : α ↪ List Bool} {graph : α → SimpleGraph.FinGraph}
    (hg : MT graph enc encFinGraph) :
    MT (fun q : (α × ℕ) × ℕ ↦ finGraphAdjBit (graph q.fst.fst) q.fst.snd q.snd)
      (encPair (encPair enc encUnary) encUnary) encBool :=
  (bitsGetDWithInput ((raw_bits_mt encFinGraph).comp (fst _ _).fst')
    (unary_add' (unary_mul' ((fst _ _).snd') (finGraph_numVertices_mt.comp (fst _ _).fst'))
      (snd _ _)) false).comp (((hg.comp (fst _ _).fst').prod ((fst _ _).snd')).prod (snd _ _))

private lemma extractGraph_of_split {α : Type} {enc : α ↪ List Bool}
    {graph : α → SimpleGraph.FinGraph} {mask : ∀ a, Fin (graph a).fst → Bool}
    (pfx : α → List Bool)
    (heq : ∀ a, enc a = pfx a ++ (SimpleGraph.encodeFinGraph (graph a) ++
      (List.finRange (graph a).fst).map (mask a)))
    (hn : MT (fun a ↦ (graph a).fst) enc encUnary) : MT graph enc encFinGraph := by
  have hraw := raw_bits_mt enc
  refine (by fun_prop : MT (fun a ↦
      ((enc a).drop ((enc a).length - ((graph a).fst * (graph a).fst + (graph a).fst))).take
        ((graph a).fst * (graph a).fst)) enc encBits).of_enc_eq fun a ↦ ?_
  change SimpleGraph.encodeFinGraph (graph a) = _
  rw [show (enc a).length - ((graph a).fst * (graph a).fst + (graph a).fst) = (pfx a).length by
      rw [heq a]; simp [SimpleGraph.length_encodeFinGraph],
    heq a, List.drop_left, ← SimpleGraph.length_encodeFinGraph, List.take_left]; rfl

private lemma extractMask_of_split {α : Type} {enc : α ↪ List Bool}
    {graph : α → SimpleGraph.FinGraph} {mask : ∀ a, Fin (graph a).fst → Bool}
    (pfx : α → List Bool)
    (heq : ∀ a, enc a = pfx a ++ (SimpleGraph.encodeFinGraph (graph a) ++
      (List.finRange (graph a).fst).map (mask a)))
    (hn : MT (fun a ↦ (graph a).fst) enc encUnary) :
    MT (fun p : α × ℕ ↦ if h : p.snd < (graph p.fst).fst then mask p.fst ⟨p.snd, h⟩ else false)
      (encPair enc encUnary) encBool := by
  have hraw : MT (fun p : α × ℕ ↦ enc p.fst) (encPair enc encUnary) encBits :=
    (raw_bits_mt enc).comp (fst _ _)
  have hn' : MT (fun p : α × ℕ ↦ (graph p.fst).fst) (encPair enc encUnary) encUnary :=
    hn.comp (fst _ _)
  refine (by fun_prop : MT (fun p : α × ℕ ↦
      ((enc p.fst).drop ((enc p.fst).length - (graph p.fst).fst)).getD p.snd false)
      (encPair enc encUnary) encBool).of_enc_eq fun ⟨a, v⟩ ↦ congrArg encBool ?_
  have hcat : enc a = (pfx a ++ SimpleGraph.encodeFinGraph (graph a)) ++
      (List.finRange (graph a).fst).map (mask a) := by rw [heq a, List.append_assoc]
  rw [show (enc a).length - (graph a).fst = (pfx a ++ SimpleGraph.encodeFinGraph (graph a)).length
      by rw [hcat, List.length_append, List.length_map, List.length_finRange]; omega,
    hcat, List.drop_left]
  by_cases hv : v < (graph a).fst
  · rw [getD_map_finRange _ false hv]; simp [hv]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map, List.length_finRange]; omega)]; simp [hv]

private lemma bfsReachBool_mt {α : Type} {enc : α ↪ List Bool}
    {fn fk fu fv : α → ℕ} {adj : α → ℕ → ℕ → Bool} {avoid : α → ℕ → Bool}
    (hfn : MT fn enc encUnary) (hfk : MT fk enc encUnary)
    (hfu : MT fu enc encUnary) (hfv : MT fv enc encUnary)
    (hadj : MT (fun q : (α × ℕ) × ℕ ↦ adj q.fst.fst q.fst.snd q.snd)
      (encPair (encPair enc encUnary) encUnary) encBool)
    (havoid : MT (fun p : α × ℕ ↦ avoid p.fst p.snd) (encPair enc encUnary) encBool) :
    MT (fun a ↦ bfsReachBool (fn a) (adj a) (avoid a) (fu a) (fv a) (fk a)) enc encBool := by
  have heq (a : α) (k : ℕ) : bfsReachVec (fn a) (adj a) (avoid a) (fu a) k =
      (bfsReachStep (fn a) (adj a) (avoid a))^[k]
        ((List.range (fn a)).map fun y ↦ decide (y = fu a) && !avoid a (fu a)) := by
    induction k with
    | zero => exact iterUnary_zero _ _ ()
    | succ k ih =>
      exact (iterUnary_succ _ _ () k).trans (by rw [Function.iterate_succ_apply', ← ih]; rfl)
  have hinitBody : MT (fun p : α × ℕ ↦ decide (p.snd = fu p.fst) && !avoid p.fst (fu p.fst))
      (encPair enc encUnary) encBool :=
    (unary_eq_mt (snd _ _) (hfu.comp (fst _ _))).bool_and'
      (bool_not.comp (havoid.comp ((fst _ _).prod (hfu.comp (fst _ _)))))
  have hstep : MT (fun p : α × List Bool ↦ bfsReachStep (fn p.fst) (adj p.fst) (avoid p.fst) p.snd)
      (encPair enc encBits) encBits :=
    mapToBitsWithInput (range.comp (hfn.comp (fst _ _)))
      ((bool_not.comp (havoid.comp (((fst _ _).fst').prod (snd _ _)))).bool_and'
        ((bitsGetDWithInput ((fst _ _).snd') (snd _ _) false).bool_or'
          (anyWithInput (range.comp (hfn.comp (fst _ _).fst'))
            ((bitsGetDWithInput ((fst _ _).fst'.snd') (snd _ _) false).bool_and'
              (hadj.comp ((((fst _ _).fst'.fst').prod (snd _ _)).prod ((fst _ _).snd')))))))
  exact bitsGetDWithInput ((iterateWith (par := id) (count := fk)
    (init := fun a ↦ (List.range (fn a)).map fun y ↦ decide (y = fu a) && !avoid a (fu a))
    (step := fun a s ↦ bfsReachStep (fn a) (adj a) (avoid a) s)
    .id' hfk (mapToBitsWithInput (range.comp hfn) hinitBody) hstep hfn.polyBounded fun a i _ ↦ by
      cases i with
      | zero => simp [Turing.MultiTapeTM.encBits_apply]
      | succ i =>
        rw [Function.iterate_succ_apply', Turing.MultiTapeTM.encBits_apply]
        exact ((List.length_map _).trans List.length_range).le
    ).of_enc_eq fun a ↦ congrArg encBits (heq a (fk a))) hfv false

/-! ### 2. Polynomial-Time Instance Extractors -/

private lemma mt_ff_n : MT (fun I : FirefighterInstance ↦ I.graph.fst) encFirefighter encUnary :=
  tok_eq_mt _ _ encodeFirefighter_eq_tokens 0

/-- Polynomial-time extractor for `I.graph.1` from `encodeFirefighter`. -/
theorem computableInPolyTime_firefighter_numVertices :
    ComputableInPolyTime encodeFirefighter unaryUnit (fun I ↦ I.graph.1) :=
  computableInPolyTime_of_cslib mt_ff_n

/-- Polynomial-time extractor for `I.target` from `encodeFirefighter`. -/
theorem computableInPolyTime_firefighter_target :
    ComputableInPolyTime encodeFirefighter unaryUnit (fun I ↦ I.target) :=
  computableInPolyTime_of_cslib <| tok_eq_mt _ _ encodeFirefighter_eq_tokens 1

/-- Polynomial-time extractor for `I.graph` from `encodeFirefighter`. -/
theorem computableInPolyTime_firefighter_graph :
    ComputableInPolyTime encodeFirefighter SimpleGraph.encodeFinGraph (fun I ↦ I.graph) :=
  computableInPolyTime_of_cslib <| extractGraph_of_split _ encodeFirefighter_eq_tokens mt_ff_n

/-- Polynomial-time extractor for `finGraphAdjBit I.graph x y` from `encodeFirefighter`. -/
theorem computableInPolyTime_firefighter_adj :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeFirefighter unaryUnit) unaryUnit)
      encodeBool (fun q ↦ finGraphAdjBit q.1.1.graph q.1.2 q.2) :=
  computableInPolyTime_of_cslib <|
    adjOf_mt (extractGraph_of_split _ encodeFirefighter_eq_tokens mt_ff_n)

/-- Polynomial-time extractor for `I.initFire` (totalized outside `Fin I.graph.1`) from
`encodeFirefighter`. -/
theorem computableInPolyTime_firefighter_initFire :
    ComputableInPolyTime (encodeProdList encodeFirefighter unaryUnit) encodeBool
      (fun p ↦ if h : p.2 < p.1.graph.1 then p.1.initFire ⟨p.2, h⟩ else false) :=
  computableInPolyTime_of_cslib <| extractMask_of_split _ encodeFirefighter_eq_tokens mt_ff_n

private lemma mt_dff_n :
    MT (fun I : DistFirefighterInstance ↦ I.graph.fst) encDistFirefighter encUnary :=
  tok_eq_mt _ _ encodeDistFirefighter_eq_tokens 0

/-- Polynomial-time extractor for `I.graph.1` from `encodeDistFirefighter`. -/
theorem computableInPolyTime_distFirefighter_numVertices :
    ComputableInPolyTime encodeDistFirefighter unaryUnit (fun I ↦ I.graph.1) :=
  computableInPolyTime_of_cslib mt_dff_n

/-- Polynomial-time extractor for `I.distBound` from `encodeDistFirefighter`. -/
theorem computableInPolyTime_distFirefighter_distBound :
    ComputableInPolyTime encodeDistFirefighter unaryUnit (fun I ↦ I.distBound) :=
  computableInPolyTime_of_cslib <| tok_eq_mt _ _ encodeDistFirefighter_eq_tokens 1

/-- Polynomial-time extractor for `I.target` from `encodeDistFirefighter`. -/
theorem computableInPolyTime_distFirefighter_target :
    ComputableInPolyTime encodeDistFirefighter unaryUnit (fun I ↦ I.target) :=
  computableInPolyTime_of_cslib <| tok_eq_mt _ _ encodeDistFirefighter_eq_tokens 2

/-- Polynomial-time extractor for `I.graph` from `encodeDistFirefighter`. -/
theorem computableInPolyTime_distFirefighter_graph :
    ComputableInPolyTime encodeDistFirefighter SimpleGraph.encodeFinGraph (fun I ↦ I.graph) :=
  computableInPolyTime_of_cslib <| extractGraph_of_split _ encodeDistFirefighter_eq_tokens mt_dff_n

/-- Polynomial-time extractor for `finGraphAdjBit I.graph x y` from `encodeDistFirefighter`. -/
theorem computableInPolyTime_distFirefighter_adj :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeDistFirefighter unaryUnit) unaryUnit)
      encodeBool (fun q ↦ finGraphAdjBit q.1.1.graph q.1.2 q.2) :=
  computableInPolyTime_of_cslib <|
    adjOf_mt (extractGraph_of_split _ encodeDistFirefighter_eq_tokens mt_dff_n)

/-- Polynomial-time extractor for `I.initFire` (totalized outside `Fin I.graph.1`) from
`encodeDistFirefighter`. -/
theorem computableInPolyTime_distFirefighter_initFire :
    ComputableInPolyTime (encodeProdList encodeDistFirefighter unaryUnit) encodeBool
      (fun p ↦ if h : p.2 < p.1.graph.1 then p.1.initFire ⟨p.2, h⟩ else false) :=
  computableInPolyTime_of_cslib <| extractMask_of_split _ encodeDistFirefighter_eq_tokens mt_dff_n

private lemma mt_wff_n :
    MT (fun I : WeightedDistFirefighterInstance ↦ I.graph.fst)
      encWeightedDistFirefighter encUnary := tok_eq_mt _ _ encodeWeightedDistFirefighter_eq_tokens 0

private lemma mt_wff_weight :
    MT (fun p : WeightedDistFirefighterInstance × ℕ ↦
      if h : p.snd < p.fst.graph.fst then p.fst.weights ⟨p.snd, h⟩ else 0)
      (encPair encWeightedDistFirefighter encUnary) encUnary := by
  have hraw := (raw_bits_mt encWeightedDistFirefighter).comp (fst _ encUnary)
  have hn' := mt_wff_n.comp (fst _ encUnary)
  refine (by fun_prop : MT (fun p : WeightedDistFirefighterInstance × ℕ ↦
      if decide (p.snd < p.fst.graph.fst) then
        nthUnaryToken (encWeightedDistFirefighter p.fst) (3 + p.snd) else 0)
      (encPair encWeightedDistFirefighter encUnary) encUnary).of_enc_eq fun ⟨I, v⟩ ↦
        congrArg encUnary ?_
  by_cases hv : v < I.graph.fst
  · simp only [hv, decide_true, ↓reduceIte, ↓reduceDIte]
    change I.weights ⟨v, hv⟩ = nthUnaryToken (encodeWeightedDistFirefighter I) (3 + v)
    rw [encodeWeightedDistFirefighter_eq_tokens,
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_finRange]; omega),
      List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp
  · simp [hv]

/-- Polynomial-time extractor for `I.graph.1` from `encodeWeightedDistFirefighter`. -/
theorem computableInPolyTime_weightedDistFirefighter_numVertices :
    ComputableInPolyTime encodeWeightedDistFirefighter unaryUnit (fun I ↦ I.graph.1) :=
  computableInPolyTime_of_cslib mt_wff_n

/-- Polynomial-time extractor for `I.distBound` from `encodeWeightedDistFirefighter`. -/
theorem computableInPolyTime_weightedDistFirefighter_distBound :
    ComputableInPolyTime encodeWeightedDistFirefighter unaryUnit (fun I ↦ I.distBound) :=
  computableInPolyTime_of_cslib <| tok_eq_mt _ _ encodeWeightedDistFirefighter_eq_tokens 1

/-- Polynomial-time extractor for `I.target` from `encodeWeightedDistFirefighter`. -/
theorem computableInPolyTime_weightedDistFirefighter_target :
    ComputableInPolyTime encodeWeightedDistFirefighter unaryUnit (fun I ↦ I.target) :=
  computableInPolyTime_of_cslib <| tok_eq_mt _ _ encodeWeightedDistFirefighter_eq_tokens 2

/-- Polynomial-time extractor for `I.weights v` (totalized to `0` outside `Fin I.graph.1`) from
`encodeWeightedDistFirefighter`. -/
theorem computableInPolyTime_weightedDistFirefighter_weight :
    ComputableInPolyTime (encodeProdList encodeWeightedDistFirefighter unaryUnit) unaryUnit
      (fun p ↦ if h : p.2 < p.1.graph.1 then p.1.weights ⟨p.2, h⟩ else 0) :=
  computableInPolyTime_of_cslib mt_wff_weight

/-- Polynomial-time extractor for `I.graph` from `encodeWeightedDistFirefighter`. -/
theorem computableInPolyTime_weightedDistFirefighter_graph :
    ComputableInPolyTime encodeWeightedDistFirefighter SimpleGraph.encodeFinGraph
      (fun I ↦ I.graph) :=
  computableInPolyTime_of_cslib <|
    extractGraph_of_split _ encodeWeightedDistFirefighter_eq_tokens mt_wff_n

/-- Polynomial-time extractor for `finGraphAdjBit I.graph x y` from
`encodeWeightedDistFirefighter`. -/
theorem computableInPolyTime_weightedDistFirefighter_adj :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeWeightedDistFirefighter unaryUnit) unaryUnit)
      encodeBool (fun q ↦ finGraphAdjBit q.1.1.graph q.1.2 q.2) :=
  computableInPolyTime_of_cslib <|
    adjOf_mt (extractGraph_of_split _ encodeWeightedDistFirefighter_eq_tokens mt_wff_n)

/-- Polynomial-time extractor for `I.initFire` (totalized outside `Fin I.graph.1`) from
`encodeWeightedDistFirefighter`. -/
theorem computableInPolyTime_weightedDistFirefighter_initFire :
    ComputableInPolyTime (encodeProdList encodeWeightedDistFirefighter unaryUnit) encodeBool
      (fun p ↦ if h : p.2 < p.1.graph.1 then p.1.initFire ⟨p.2, h⟩ else false) :=
  computableInPolyTime_of_cslib <|
    extractMask_of_split _ encodeWeightedDistFirefighter_eq_tokens mt_wff_n

private lemma encodeStepMove_eq_split (b : ℕ) (I : StepMoveInstance b) :
    encStepMove b I =
      (([I.graph.fst, I.distBound] ++ (List.finRange b).map (fun i ↦ (I.prevPos i).val) ++
          (List.finRange b).map (fun i ↦ (I.nextPos i).val)).flatMap encodeUnaryNat ++
        [I.pathRestricted]) ++
      (SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.fst).map I.burnt) := by
  change encodeStepMove b I = _; rw [encodeStepMove_eq_tokens]; simp [List.append_assoc]

private lemma mt_sm_n (b : ℕ) :
    MT (fun I : StepMoveInstance b ↦ I.graph.fst) (encStepMove b) encUnary :=
  tok_eq_mt _ _ (encodeStepMove_eq_tokens b) 0

private lemma mt_sm_prev (b : ℕ) (i : Fin b) :
    MT (fun I : StepMoveInstance b ↦ (I.prevPos i).val) (encStepMove b) encUnary :=
  tok_eq_mt _ _ (encodeStepMove_eq_tokens b) (2 + i.val)
    (fun _ ↦ by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_finRange]; omega) fun I ↦ by
    rw [List.getElem_append_left
      (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_finRange]; omega),
      List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp

private lemma mt_sm_next (b : ℕ) (i : Fin b) :
    MT (fun I : StepMoveInstance b ↦ (I.nextPos i).val) (encStepMove b) encUnary :=
  tok_eq_mt _ _ (encodeStepMove_eq_tokens b) (2 + b + i.val)
    (fun _ ↦ by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_finRange]; omega) fun I ↦ by
    rw [List.getElem_append_right
      (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_finRange]; omega),
      List.getElem_map, List.getElem_finRange]
    congr 2; ext
    simp only [Fin.val_cast, List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_finRange]; omega

private lemma mt_sm_pr (b : ℕ) :
    MT (fun I : StepMoveInstance b ↦ I.pathRestricted) (encStepMove b) encBool := by
  have hraw := raw_bits_mt (encStepMove b); have hn := mt_sm_n b
  refine (by fun_prop : MT (fun I : StepMoveInstance b ↦
      ((encStepMove b I).drop
        ((encStepMove b I).length - (I.graph.fst * I.graph.fst + I.graph.fst + 1))).getD 0 false)
      (encStepMove b) encBool).of_enc_eq fun I ↦ congrArg encBool ?_
  have heq := encodeStepMove_eq_tokens b I
  change I.pathRestricted = ((encodeStepMove b I).drop _).getD 0 false
  rw [show (encStepMove b I).length - (I.graph.fst * I.graph.fst + I.graph.fst + 1) =
      (([I.graph.fst, I.distBound] ++ (List.finRange b).map (fun i ↦ (I.prevPos i).val) ++
        (List.finRange b).map (fun i ↦ (I.nextPos i).val)).flatMap encodeUnaryNat).length by
      change (encodeStepMove b I).length - _ = _
      rw [heq]
      simp only [List.length_append, List.length_singleton, SimpleGraph.length_encodeFinGraph,
        List.length_map, List.length_finRange]; omega,
    heq, List.drop_left]; rfl

/-- Polynomial-time extractor for `I.graph.1` from `encodeStepMove b`. -/
theorem computableInPolyTime_stepMove_numVertices (b : ℕ) :
    ComputableInPolyTime (encodeStepMove b) unaryUnit (fun I ↦ I.graph.1) :=
  computableInPolyTime_of_cslib (mt_sm_n b)

/-- Polynomial-time extractor for `I.distBound` from `encodeStepMove b`. -/
theorem computableInPolyTime_stepMove_distBound (b : ℕ) :
    ComputableInPolyTime (encodeStepMove b) unaryUnit (fun I ↦ I.distBound) :=
  computableInPolyTime_of_cslib <| tok_eq_mt _ _ (encodeStepMove_eq_tokens b) 1

/-- Polynomial-time extractor for `(I.prevPos i).1` from `encodeStepMove b`. -/
theorem computableInPolyTime_stepMove_prevPos (b : ℕ) (i : Fin b) :
    ComputableInPolyTime (encodeStepMove b) unaryUnit (fun I ↦ (I.prevPos i).1) :=
  computableInPolyTime_of_cslib (mt_sm_prev b i)

/-- Polynomial-time extractor for `(I.nextPos i).1` from `encodeStepMove b`. -/
theorem computableInPolyTime_stepMove_nextPos (b : ℕ) (i : Fin b) :
    ComputableInPolyTime (encodeStepMove b) unaryUnit (fun I ↦ (I.nextPos i).1) :=
  computableInPolyTime_of_cslib (mt_sm_next b i)

/-- Polynomial-time extractor for `I.pathRestricted` from `encodeStepMove b`. -/
theorem computableInPolyTime_stepMove_pathRestricted (b : ℕ) :
    ComputableInPolyTime (encodeStepMove b) encodeBool (fun I ↦ I.pathRestricted) :=
  computableInPolyTime_of_cslib (mt_sm_pr b)

/-- Polynomial-time extractor for `I.graph` from `encodeStepMove b`. -/
theorem computableInPolyTime_stepMove_graph (b : ℕ) :
    ComputableInPolyTime (encodeStepMove b) SimpleGraph.encodeFinGraph (fun I ↦ I.graph) :=
  computableInPolyTime_of_cslib <| extractGraph_of_split _ (encodeStepMove_eq_split b) (mt_sm_n b)

/-- Polynomial-time extractor for `finGraphAdjBit I.graph x y` from `encodeStepMove b`. -/
theorem computableInPolyTime_stepMove_adj (b : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeStepMove b) unaryUnit) unaryUnit)
      encodeBool (fun q ↦ finGraphAdjBit q.1.1.graph q.1.2 q.2) :=
  computableInPolyTime_of_cslib <|
    adjOf_mt (extractGraph_of_split _ (encodeStepMove_eq_split b) (mt_sm_n b))

/-- Polynomial-time extractor for `I.burnt` (totalized outside `Fin I.graph.1`) from
`encodeStepMove b`. -/
theorem computableInPolyTime_stepMove_burnt (b : ℕ) :
    ComputableInPolyTime (encodeProdList (encodeStepMove b) unaryUnit) encodeBool
      (fun p ↦ if h : p.2 < p.1.graph.1 then p.1.burnt ⟨p.2, h⟩ else false) :=
  computableInPolyTime_of_cslib <| extractMask_of_split _ (encodeStepMove_eq_split b) (mt_sm_n b)

/-! ### 3. Deterministic Polynomial-Time Step Move Verification -/

/-- Single-step firefighter move verification (`stepMoveValidLanguage b`) belongs to `InP` for
every fixed firefighter count `b : ℕ`. -/
theorem stepMoveValidLanguage_inP (b : ℕ) : InP (encodeStepMove b) (stepMoveValidLanguage b) := by
  classical
  let avoid (I : StepMoveInstance b) (v : ℕ) : Bool :=
    I.pathRestricted && if h : v < I.graph.fst then I.burnt ⟨v, h⟩ else false
  refine inP_iff.mpr ⟨fun I ↦ (Finset.univ : Finset (Equiv.Perm (Fin b))).toList.any fun m ↦
      (List.finRange b).all fun i ↦ bfsReachBool I.graph.fst (finGraphAdjBit I.graph) (avoid I)
        (I.prevPos i).val (I.nextPos (m i)).val (min I.distBound I.graph.fst), fun I ↦ ?_,
    computableInPolyTime_of_cslib <|
      anyConst (Finset.univ : Finset (Equiv.Perm (Fin b))).toList fun m _ ↦
        allConst (List.finRange b) fun i _ ↦
          bfsReachBool_mt (mt_sm_n b)
            (unary_min.comp ((tok_eq_mt (f := fun I : StepMoveInstance b ↦ I.distBound) _ _
              (encodeStepMove_eq_tokens b) 1 (fun _ ↦ by simp) (fun _ ↦ rfl)).prod (mt_sm_n b)))
            (mt_sm_prev b i) (mt_sm_next b (m i))
            (adjOf_mt (extractGraph_of_split _ (encodeStepMove_eq_split b) (mt_sm_n b)))
            (((mt_sm_pr b).comp (fst _ _)).bool_and'
              (extractMask_of_split _ (encodeStepMove_eq_split b) (mt_sm_n b)))⟩
  rw [mem_stepMoveValidLanguage_iff, ← SimpleGraph.exists_perm_canStepMove_iff_isPerfectMatching]
  simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
    List.all_eq_true, List.mem_finRange, true_implies]
  refine exists_congr fun m ↦ forall_congr' fun i ↦ ?_
  cases hpr : I.pathRestricted <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact (canStepMove_dist_iff_bfs (G := I.graph) (B := fireSet I.burnt)
      (finGraphAdjBit_iff I.graph) I.distBound (I.prevPos i) (I.nextPos (m i))).trans
      (by simp [avoid, hpr])
  · exact canStepMove_pathRestricted_iff_bfs (G := I.graph) (avoid := I.burnt)
      (avoidN := avoid I) (fun x ↦ by simp [avoid, hpr, x.isLt])
      (finGraphAdjBit_iff I.graph) I.distBound (I.prevPos i) (I.nextPos (m i))

/-! ### 4. Shared Strategy-Schedule Witness Encoding and $\mathrm{NP}$ Membership -/

private def decodeWitnessPos (n b : ℕ) (w : List Bool) (t i : ℕ) : ℕ :=
  (List.range (n - 1)).countP fun j ↦ w.getD ((t * b + i) * (n - 1) + j) false

private lemma decodeWitnessPos_lt (n b : ℕ) (w : List Bool) (t i : ℕ) (hn : 0 < n) :
    decodeWitnessPos n b w t i < n := by
  have hle : decodeWitnessPos n b w t i ≤ (List.range (n - 1)).length := List.countP_le_length
  rw [List.length_range] at hle; omega

private def encodeScheduleWitness (n b : ℕ) (pos₀ : Fin (n + 1) → Fin b → Fin n) : List Bool :=
  (List.finRange (n + 1)).flatMap fun t ↦ (List.finRange b).flatMap fun i ↦
    List.replicate (pos₀ t i).val true ++ List.replicate (n - 1 - (pos₀ t i).val) false

private lemma length_encodeScheduleWitness_row (n b : ℕ) (f : Fin b → Fin n) :
    ((List.finRange b).flatMap fun i ↦
      List.replicate (f i).val true ++ List.replicate (n - 1 - (f i).val) false).length =
      b * (n - 1) := by
  rw [length_flatMap_const (m := n - 1) fun i ↦ by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega,
    List.length_finRange]

private lemma decodeWitnessPos_encodeScheduleWitness (n b : ℕ)
    (pos₀ : Fin (n + 1) → Fin b → Fin n) (t : Fin (n + 1)) (i : Fin b) :
    decodeWitnessPos n b (encodeScheduleWitness n b pos₀) t.val i.val = (pos₀ t i).val := by
  rw [decodeWitnessPos, List.countP_eq_length_filter, List.filter_congr
      (q := fun j ↦ decide (j < (pos₀ t i).val)) fun j hj ↦ ?_,
    length_filter_range_lt (n - 1) (pos₀ t i).val (by omega)]
  have hjlt : j < n - 1 := List.mem_range.mp hj
  have hijlt : i.val * (n - 1) + j < b * (n - 1) := by
    have := Nat.mul_le_mul_right (n - 1) i.isLt; rw [Nat.add_one_mul] at this; omega
  rw [show (t.val * b + i.val) * (n - 1) + j = t.val * (b * (n - 1)) + (i.val * (n - 1) + j)
      by ring, encodeScheduleWitness,
    getD_flatMap_const (fun t' ↦ length_encodeScheduleWitness_row n b (pos₀ t')) _ _
      (by simp [t.isLt]) hijlt, List.getElem_finRange,
    getD_flatMap_const (fun i' ↦ by
      rw [List.length_append, List.length_replicate, List.length_replicate]; omega) _ _
      (by simp [i.isLt]) hjlt,
    List.getElem_finRange, List.getD_eq_getElem?_getD]
  by_cases hjp : j < (pos₀ t i).val
  · rw [List.getElem?_append_left (by simp [hjp]), List.getElem?_replicate]; simp [hjp]
  · rw [List.getElem?_append_right
        (by simp only [List.length_replicate, Fin.cast_mk, Fin.eta]; omega),
      List.length_replicate, List.getElem?_replicate]
    simp [show j - (pos₀ t i).val < n - 1 - (pos₀ t i).val by omega, hjp]

@[local fun_prop] private lemma decodeWitnessPos_mt {α : Type} {enc : α ↪ List Bool}
    {fn ft fi : α → ℕ} {fw : α → List Bool} (b : ℕ)
    (hfn : MT fn enc encUnary) (hfw : MT fw enc encBits)
    (hft : MT ft enc encUnary) (hfi : MT fi enc encUnary) :
    MT (fun x ↦ decodeWitnessPos (fn x) b (fw x) (ft x) (fi x)) enc encUnary := by
  dsimp only [decodeWitnessPos]; fun_prop

private def decodeWitnessFin {n : ℕ} (hn : 0 < n) (b : ℕ) (w : List Bool) (t i : ℕ) : Fin n :=
  ⟨decodeWitnessPos n b w t i, decodeWitnessPos_lt n b w t i hn⟩

private def decodeSchedule {n : ℕ} (hn : 0 < n) (b : ℕ) (w : List Bool) : ℕ → Fin b → Fin n :=
  SimpleGraph.freezeSchedule n fun t i ↦ decodeWitnessFin hn b w t.val i.val

private def defendedUpToBool (n b : ℕ) (w : List Bool) (t v : ℕ) : Bool :=
  (List.range (t + 1)).any fun s ↦
    (List.range b).any fun i ↦ decide (decodeWitnessPos n b w s i = v)

private lemma defendedUpToBool_iff {n b : ℕ} (hn : 0 < n) (w : List Bool) (t : ℕ) (ht : t ≤ n)
    (v : Fin n) :
    defendedUpToBool n b w t v.val = true ↔
      v ∈ SimpleGraph.defendSeq (decodeSchedule hn b w) t := by
  rw [decodeSchedule, SimpleGraph.mem_defendSeq_iff]
  simp only [defendedUpToBool, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨s, hs, i, hi, h⟩ ↦ ⟨s, Nat.lt_succ_iff.mp hs, ⟨i, hi⟩, by
      rw [SimpleGraph.freezeSchedule_of_le n _ (by omega)]; exact Fin.ext h⟩,
    fun ⟨s, hs, i, h⟩ ↦ ⟨s, Nat.lt_succ_iff.mpr hs, i.val, i.isLt, by
      rw [SimpleGraph.freezeSchedule_of_le n _ (by omega)] at h; exact congrArg Fin.val h⟩⟩

@[local fun_prop] private lemma defendedUpToBool_mt {α : Type} {enc : α ↪ List Bool}
    {fn ft fv : α → ℕ} {fw : α → List Bool} (b : ℕ)
    (hfn : MT fn enc encUnary) (hfw : MT fw enc encBits)
    (hft : MT ft enc encUnary) (hfv : MT fv enc encUnary) :
    MT (fun x ↦ defendedUpToBool (fn x) b (fw x) (ft x) (fv x)) enc encBool := by
  dsimp only [defendedUpToBool]; fun_prop

private def burntVecStep (n b : ℕ) (adj : ℕ → ℕ → Bool) (w : List Bool) (t : ℕ)
    (prev : List Bool) : List Bool :=
  (List.range n).map fun v ↦
    prev.getD v false ||
      (((List.range n).any fun u ↦ prev.getD u false && adj u v) && !(defendedUpToBool n b w t v))

private def burntVec (n b : ℕ) (adj : ℕ → ℕ → Bool) (initFire : ℕ → Bool) (w : List Bool) :
    ℕ → List Bool
  | 0 => (List.range n).map initFire
  | t + 1 => burntVecStep n b adj w t (burntVec n b adj initFire w t)

private lemma burntVec_iff_mem_burntSeq {G : SimpleGraph.FinGraph} {F : Fin G.fst → Bool}
    {adj : ℕ → ℕ → Bool} {initFire : ℕ → Bool}
    (hadj : ∀ x y : Fin G.fst, adj x.val y.val = true ↔ G.snd.Adj x y)
    (hinit : ∀ x : Fin G.fst, initFire x.val = F x) (b : ℕ) (w : List Bool) (hn : 0 < G.fst) :
    ∀ t ≤ G.fst + 1, ∀ v : Fin G.fst,
      (burntVec G.fst b adj initFire w t).getD v.val false = true ↔
        v ∈ SimpleGraph.burntSeq (b := b) G.snd (fireSet F) (decodeSchedule hn b w) t := by
  intro t; induction t with
  | zero => intro _ v; simp [burntVec, hinit v]
  | succ t ih =>
    intro ht v; have iht := ih (by omega)
    have hdef : (!defendedUpToBool G.fst b w t v.val) = true ↔
        v ∉ SimpleGraph.defendSeq (decodeSchedule hn b w) t := by
      cases hx : defendedUpToBool G.fst b w t v.val <;>
        simpa [hx] using (defendedUpToBool_iff (b := b) hn w t (by omega) v).not
    rw [burntVec, burntVecStep, getD_map_range_lt _ false v.isLt, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, SimpleGraph.burntSeq_succ, Set.mem_union, Set.mem_ofPred_eq, iht v, hdef]
    simp only [List.mem_range, Bool.and_eq_true]
    exact or_congr Iff.rfl (and_congr
      ⟨fun ⟨u, hu, hb, ha⟩ ↦ ⟨⟨u, hu⟩, (iht ⟨u, hu⟩).mp hb, (hadj ⟨u, hu⟩ v).mp ha⟩,
       fun ⟨u, hb, ha⟩ ↦ ⟨u.val, u.isLt, (iht u).mpr hb, (hadj u v).mpr ha⟩⟩ Iff.rfl)

private lemma burntVec_mt {α : Type} {enc : α ↪ List Bool}
    {fn ft : α → ℕ} {fw : α → List Bool} {adj : α → ℕ → ℕ → Bool} {initFire : α → ℕ → Bool}
    (b : ℕ) (hfn : MT fn enc encUnary) (hfw : MT fw enc encBits) (hft : MT ft enc encUnary)
    (hadj : MT (fun q : (α × ℕ) × ℕ ↦ adj q.fst.fst q.fst.snd q.snd)
      (encPair (encPair enc encUnary) encUnary) encBool)
    (hinit : MT (fun p : α × ℕ ↦ initFire p.fst p.snd) (encPair enc encUnary) encBool) :
    MT (fun y ↦ burntVec (fn y) b (adj y) (initFire y) (fw y) (ft y)) enc encBits := by
  let st (y : α) (s : ℕ × List Bool) : ℕ × List Bool :=
    (s.fst + 1, burntVecStep (fn y) b (adj y) (fw y) s.fst s.snd)
  have heq (y : α) (k : ℕ) : (st y)^[k] (0, (List.range (fn y)).map (initFire y)) =
      (k, burntVec (fn y) b (adj y) (initFire y) (fw y) k) := by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hbd : MT (fun y ↦ 2 * ft y + 2 + fn y) enc encUnary := by fun_prop
  have hstepVec : MT (fun p : α × (ℕ × List Bool) ↦
      burntVecStep (fn p.fst) b (adj p.fst) (fw p.fst) p.snd.fst p.snd.snd)
      (encPair enc (encPair encUnary encBits)) encBits :=
    mapToBitsWithInput (range.comp (hfn.comp (fst _ _)))
      ((bitsGetDWithInput ((fst _ _).snd'.snd') (snd _ _) false).bool_or'
        ((anyWithInput (range.comp (hfn.comp (fst _ _).fst'))
          ((bitsGetDWithInput ((fst _ _).fst'.snd'.snd') (snd _ _) false).bool_and'
            (hadj.comp ((((fst _ _).fst'.fst').prod (snd _ _)).prod ((fst _ _).snd'))))).bool_and'
          (bool_not.comp (defendedUpToBool_mt b (hfn.comp (fst _ _).fst')
            (hfw.comp (fst _ _).fst') ((fst _ _).snd'.fst') (snd _ _)))))
  exact ((snd encUnary encBits).comp (iterateWith (par := id) (count := ft)
    (init := fun y ↦ (0, (List.range (fn y)).map (initFire y))) (step := st)
    .id' hft ((const 0).prod (mapToBitsWithInput (range.comp hfn) hinit))
    ((unary_add' ((snd enc (encPair encUnary encBits)).fst') (const 1)).prod hstepVec)
    hbd.polyBounded fun y i hi ↦ by
      dsimp only [id_eq]
      rw [heq y i, Turing.MultiTapeTM.encPair_apply, List.length_append,
        Turing.MultiTapeTM.length_frame, Turing.MultiTapeTM.encUnary_apply, List.length_replicate,
        Turing.MultiTapeTM.encBits_apply]; dsimp only
      have hbl : (burntVec (fn y) b (adj y) (initFire y) (fw y) i).length = fn y := by
        cases i <;> simp [burntVec, burntVecStep]
      omega)).of_enc_eq fun y ↦ congrArg encBits (by simp only [Function.comp_apply, id_eq, heq])

private lemma savedWeight_mt {α : Type} {enc : α ↪ List Bool}
    {fn : α → ℕ} {fburnt : α → List Bool} {fweight : α → ℕ → ℕ}
    (hW : ∀ y, ∑ v ∈ Finset.range (fn y), fweight y v ≤ (enc y).length)
    (hfn : MT fn enc encUnary) (hburnt : MT fburnt enc encBits)
    (hweight : MT (fun p : α × ℕ ↦ fweight p.fst p.snd) (encPair enc encUnary) encUnary) :
    MT (fun y ↦ ∑ v ∈ Finset.range (fn y),
      if !((fburnt y).getD v false) then fweight y v else 0) enc encUnary := by
  have heq (y : α) (k : ℕ) : (List.range k).foldl
      (fun acc v ↦ acc + if !((fburnt y).getD v false) then fweight y v else 0) 0 =
      ∑ v ∈ Finset.range k, if !((fburnt y).getD v false) then fweight y v else 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
  refine (foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (par := id) (list := fun y ↦ List.range (fn y)) (init := fun _ ↦ 0)
    (step := fun y acc v ↦ acc + if !((fburnt y).getD v false) then fweight y v else 0)
    .id' (range.comp hfn) (const 0)
    (unary_add' ((fst _ _).snd')
      ((bool_not.comp (bitsGetDWithInput (hburnt.comp (fst _ _).fst') (snd _ _) false)).ite'
        (hweight.comp (((fst _ _).fst').prod (snd _ _))) (const 0)))
    .self fun y i hi ↦ ?_).of_enc_eq fun y ↦ congrArg encUnary (heq y (fn y)).symm
  dsimp only [id_eq]
  rw [List.take_range, heq, Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  exact ((Finset.sum_le_sum fun v _ ↦ by cases (fburnt y).getD v false <;> simp).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by rw [List.length_range] at hi; omega)))
    ).trans (hW y)

private lemma savedWeight_eq_sum_range_burntVec {G : SimpleGraph.FinGraph} {F : Fin G.fst → Bool}
    {adj : ℕ → ℕ → Bool} {initFire : ℕ → Bool}
    (hadj : ∀ x y : Fin G.fst, adj x.val y.val = true ↔ G.snd.Adj x y)
    (hinit : ∀ x : Fin G.fst, initFire x.val = F x)
    (b : ℕ) (w : List Bool) (hn : 0 < G.fst) (fweight : ℕ → ℕ) :
    SimpleGraph.savedWeight (b := b) (fun v ↦ (fweight v.val : ℝ)) G.snd (fireSet F)
      (decodeSchedule hn b w) =
      ((∑ v ∈ Finset.range G.fst,
        if !((burntVec G.fst b adj initFire w G.fst).getD v false) then fweight v else 0 : ℕ) :
        ℝ) := by
  classical
  rw [SimpleGraph.savedWeight_def, Finset.sum_filter,
    show ∑ v : Fin G.fst, (if v ∈ SimpleGraph.finalSavedSet G.snd (fireSet F)
        (decodeSchedule hn b w) then (fweight v.val : ℝ) else 0) =
      ∑ v : Fin G.fst, if !((burntVec G.fst b adj initFire w G.fst).getD v.val false) then
        (fweight v.val : ℝ) else 0 from Finset.sum_congr rfl fun v _ ↦ by
      have hmem : v ∈ SimpleGraph.finalSavedSet G.snd (fireSet F) (decodeSchedule hn b w) ↔
          (burntVec G.fst b adj initFire w G.fst).getD v.val false = false := by
        rw [SimpleGraph.finalSavedSet_def,
          ← SimpleGraph.burntSeq_eq_finalBurntSet_of_card_le G.snd (fireSet F) _ (T := G.fst)
            (by simp), Set.mem_compl_iff,
          ← burntVec_iff_mem_burntSeq hadj hinit b w hn G.fst (by omega) v]
        cases (burntVec G.fst b adj initFire w G.fst).getD v.val false <;> simp
      cases hbv : (burntVec G.fst b adj initFire w G.fst).getD v.val false <;>
        (rw [hbv] at hmem; simp [hmem]),
    Fin.sum_univ_eq_sum_range (fun v ↦
      if !((burntVec G.fst b adj initFire w G.fst).getD v false) then (fweight v : ℝ) else 0)]
  push_cast; rfl

private lemma stepReachBool_iff_canStepMove {G : SimpleGraph.FinGraph} {F : Fin G.fst → Bool}
    {adj : ℕ → ℕ → Bool} {initFire : ℕ → Bool}
    (hadj : ∀ x y : Fin G.fst, adj x.val y.val = true ↔ G.snd.Adj x y)
    (hinit : ∀ x : Fin G.fst, initFire x.val = F x) (b : ℕ) (w : List Bool) (hn : 0 < G.fst)
    (d : ℕ) (checkDist pathRestricted : Bool) (t : ℕ) (ht : t < G.fst) (i : Fin b) :
    (if checkDist then
      bfsReachBool G.fst adj
        (fun v ↦ if pathRestricted then (burntVec G.fst b adj initFire w (t + 1)).getD v false
          else false)
        (decodeWitnessPos G.fst b w t i.val) (decodeWitnessPos G.fst b w (t + 1) i.val)
        (min d G.fst)
    else true) = true ↔
    SimpleGraph.CanStepMove G.snd
      (SimpleGraph.burntSeq (b := b) G.snd (fireSet F) (decodeSchedule hn b w) (t + 1))
      (if checkDist then
        (if pathRestricted then .pathRestricted d else .dist d) else .unrestricted)
      (decodeWitnessFin hn b w t i.val) (decodeWitnessFin hn b w (t + 1) i.val) := by
  cases checkDist
  · simp [SimpleGraph.canStepMove_unrestricted]
  · cases pathRestricted <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact (canStepMove_dist_iff_bfs (G := G)
        (B := SimpleGraph.burntSeq G.snd (fireSet F) (decodeSchedule hn b w) (t + 1)) hadj d
        (decodeWitnessFin hn b w t i.val) (decodeWitnessFin hn b w (t + 1) i.val)).symm
    · let avoidFin : Fin G.fst → Bool :=
        fun z ↦ (burntVec G.fst b adj initFire w (t + 1)).getD z.val false
      rw [show SimpleGraph.burntSeq G.snd (fireSet F) (decodeSchedule hn b w) (t + 1) =
          {z | avoidFin z = true} from
        Set.ext fun z ↦ (burntVec_iff_mem_burntSeq hadj hinit b w hn (t + 1) (by omega) z).symm]
      exact (canStepMove_pathRestricted_iff_bfs (G := G) (avoid := avoidFin)
        (avoidN := fun z ↦ (burntVec G.fst b adj initFire w (t + 1)).getD z false)
        (fun _ ↦ rfl) hadj d
        (decodeWitnessFin hn b w t i.val) (decodeWitnessFin hn b w (t + 1) i.val)).symm

private lemma inNP_firefighter_core {α : Type} {ea : α → List Bool} {enc : α ↪ List Bool}
    [HasCslibEncoding ea enc] (b : ℕ) (graph : α → SimpleGraph.FinGraph)
    (initFireFin : ∀ a, Fin (graph a).fst → Bool) (pfx : α → List Bool)
    (heq : ∀ a, enc a = pfx a ++ (SimpleGraph.encodeFinGraph (graph a) ++
      (List.finRange (graph a).fst).map (initFireFin a)))
    (distBound target : α → ℕ) (weights : α → ℕ → ℕ) (checkDist pathRestricted : Bool)
    (hN : ∀ a, (graph a).fst + 1 ≤ (ea a).length)
    (hW : ∀ a, ∑ v ∈ Finset.range (graph a).fst, weights a v ≤ (enc a).length)
    (hn : MT (fun a ↦ (graph a).fst) enc encUnary) (hdist : MT distBound enc encUnary)
    (htarget : MT target enc encUnary)
    (hweight : MT (fun p : α × ℕ ↦ weights p.fst p.snd) (encPair enc encUnary) encUnary) :
    InNP ea {a | 1 ≤ target a ∧ (if checkDist then 1 ≤ distBound a else True) ∧
      (target a : ℝ) ≤ SimpleGraph.weightedMaxSavedMode
        (fun v ↦ (weights a v.val : ℝ)) (graph a).snd (fireSet (initFireFin a)) b
        (if checkDist then
          (if pathRestricted then .pathRestricted (distBound a) else .dist (distBound a))
        else .unrestricted)} := by
  let initFire (a : α) (v : ℕ) : Bool :=
    if h : v < (graph a).fst then initFireFin a ⟨v, h⟩ else false
  have hinit_eq : ∀ a (v : Fin (graph a).fst), initFire a v.val = initFireFin a v := fun a v ↦ by
    simp [initFire, v.isLt]
  have hadj := adjOf_mt (extractGraph_of_split pfx heq hn)
  have hinit : MT (fun p : α × ℕ ↦ initFire p.fst p.snd) (encPair enc encUnary) encBool :=
    extractMask_of_split pfx heq hn
  let bVec (p : α × List Bool) (t : ℕ) :=
    burntVec (graph p.fst).fst b (finGraphAdjBit (graph p.fst)) (initFire p.fst) p.snd t
  let posOf (p : α × List Bool) (t i : ℕ) := decodeWitnessPos (graph p.fst).fst b p.snd t i
  let V (p : α × List Bool) : Bool :=
    decide (0 < (graph p.fst).fst) && decide (1 ≤ target p.fst) &&
      (if checkDist then decide (1 ≤ distBound p.fst) else true) &&
      ((List.range b).all fun i ↦ !(initFire p.fst (posOf p 0 i))) &&
      ((List.range (graph p.fst).fst).all fun t ↦ (List.range b).all fun i ↦
        !((bVec p (t + 1)).getD (posOf p (t + 1) i) false) &&
          (if checkDist then
            bfsReachBool (graph p.fst).fst (finGraphAdjBit (graph p.fst))
              (fun v ↦ if pathRestricted then (bVec p (t + 1)).getD v false else false)
              (posOf p t i) (posOf p (t + 1) i) (min (distBound p.fst) (graph p.fst).fst)
          else true)) &&
      decide (target p.fst ≤ ∑ v ∈ Finset.range (graph p.fst).fst,
        if !((bVec p (graph p.fst).fst).getD v false) then weights p.fst v else 0)
  have hV : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V := by
    refine computableInPolyTime_of_cslib (f := V) ?_
    let eP := encPair enc encBits; let eT := encPair eP encUnary
    have hna : MT (fun p : α × List Bool ↦ (graph p.fst).fst) eP encUnary := hn.comp (fst _ _)
    have hta : MT (fun p : α × List Bool ↦ target p.fst) eP encUnary := htarget.comp (fst _ _)
    have hbVecT : MT (fun r : (α × List Bool) × ℕ ↦ bVec r.fst r.snd) eT encBits :=
      burntVec_mt b (hna.comp (fst _ _)) ((fst _ _).snd') (snd _ _)
        (hadj.comp ((((fst _ _).fst'.fst'.fst').prod ((fst _ _).snd')).prod (snd _ _)))
        (hinit.comp (((fst _ _).fst'.fst').prod (snd _ _)))
    have haT : MT (fun q : (α × List Bool) × ℕ ↦ q.fst.fst) eT enc := (fst _ _).fst'
    have hnT : MT (fun q : (α × List Bool) × ℕ ↦ (graph q.fst.fst).fst) eT encUnary := hn.comp haT
    have hkT : MT (fun q : (α × List Bool) × ℕ ↦ min (distBound q.fst.fst) (graph q.fst.fst).fst)
        eT encUnary := unary_min.comp ((hdist.comp haT).prod hnT)
    have ht1T := unary_add' (snd eP encUnary) (const 1)
    have hburntT : MT (fun q : (α × List Bool) × ℕ ↦ bVec q.fst (q.snd + 1)) eT encBits :=
      hbVecT.comp ((fst eP encUnary).prod ht1T)
    have hadjT : MT (fun r : (((α × List Bool) × ℕ) × ℕ) × ℕ ↦
        finGraphAdjBit (graph r.fst.fst.fst.fst) r.fst.snd r.snd)
        (encPair (encPair eT encUnary) encUnary) encBool :=
      hadj.comp (((haT.comp (fst _ _).fst').prod ((fst _ _).snd')).prod (snd _ _))
    have havoidT : MT (fun r : ((α × List Bool) × ℕ) × ℕ ↦
        if pathRestricted then (bVec r.fst.fst (r.fst.snd + 1)).getD r.snd false else false)
        (encPair eT encUnary) encBool := by
      cases pathRestricted
      · exact const false
      · exact bitsGetDWithInput (hburntT.comp (fst _ _)) (snd _ _) false
    exact (((((unary_lt.comp ((const 0).prod hna)).bool_and'
      (unary_le.comp ((const 1).prod hta))).bool_and'
      (by cases checkDist
          · exact const true
          · exact unary_le.comp ((const 1).prod (hdist.comp (fst _ _)))
        : MT (fun p : α × List Bool ↦ if checkDist then decide (1 ≤ distBound p.fst) else true)
            eP encBool)).bool_and'
      (allConst (List.range b) fun i _ ↦ bool_not.comp (hinit.comp
        ((fst enc encBits).prod (decodeWitnessPos_mt b hna (snd enc encBits) (const 0) (const i)))))
      ).bool_and'
      (allWithInput (range.comp hna) <| allConst (List.range b) fun i _ ↦
        have hposNext := decodeWitnessPos_mt b hnT ((fst _ _).snd') ht1T (const i)
        (bool_not.comp (bitsGetDWithInput hburntT hposNext false)).bool_and' <| by
          cases checkDist
          · exact const true
          · exact bfsReachBool_mt hnT hkT
              (decodeWitnessPos_mt b hnT ((fst _ _).snd') (snd _ _) (const i)) hposNext
              hadjT havoidT)).bool_and'
      (unary_le.comp (hta.prod (savedWeight_mt (enc := eP)
        (fun p ↦ (hW p.fst).trans (Turing.MultiTapeTM.length_le_encPair_left _ _ p))
        hna (hbVecT.comp (id'.prod hna)) (hweight.comp (((fst _ _).fst').prod (snd _ _))))))
  refine inNP_iff.mpr ⟨Polynomial.C b * Polynomial.X ^ 2, V, hV, fun a ↦ ?_⟩
  let G := graph a; let F := initFireFin a
  let mode : SimpleGraph.MoveMode := if checkDist then
    (if pathRestricted then .pathRestricted (distBound a) else .dist (distBound a))
  else .unrestricted
  change (1 ≤ target a ∧ (if checkDist then 1 ≤ distBound a else True) ∧
      (target a : ℝ) ≤ SimpleGraph.weightedMaxSavedMode (fun v ↦ (weights a v.val : ℝ))
        G.snd (fireSet F) b mode) ↔
    ∃ w : List Bool, w.length ≤ (Polynomial.C b * Polynomial.X ^ 2).eval (ea a).length ∧
      V (a, w) = true
  constructor
  · rintro ⟨htarg, hdist_ok, hmax⟩
    have hcontra : (∀ pos, SimpleGraph.IsFirefighterStrategy G.snd (fireSet F) b mode pos →
        SimpleGraph.savedWeight (fun v ↦ (weights a v.val : ℝ)) G.snd (fireSet F) pos ≤ 0) →
        False := fun hle ↦ by
      have ht1 : (1 : ℝ) ≤ (target a : ℝ) := by exact_mod_cast htarg
      have : SimpleGraph.weightedMaxSavedMode (fun v ↦ (weights a v.val : ℝ)) G.snd (fireSet F) b
          mode ≤ 0 := Real.sSup_le (fun r ⟨pos, hp, hr⟩ ↦ hr ▸ hle pos hp) le_rfl
      linarith
    have hnpos : 0 < G.fst := by
      by_contra hn0; have hemp : IsEmpty (Fin G.fst) := (by omega : G.fst = 0) ▸ Fin.isEmpty
      exact hcontra fun _ _ ↦ (Finset.sum_eq_zero fun v _ ↦ (hemp.false v).elim).le
    have hne : b = 0 ∨ ((fireSet F)ᶜ : Set (Fin G.fst)).Nonempty := by
      by_contra hno; push Not at hno
      have hb0 : 0 < b := Nat.pos_of_ne_zero hno.left
      exact hcontra fun pos hp ↦ absurd (by
        by_contra hv; exact (Set.eq_empty_iff_forall_notMem.mp hno.right _ hv).elim :
        pos 0 ⟨0, hb0⟩ ∈ fireSet F) (hp.left ⟨0, hb0⟩)
    obtain ⟨pos, hstrat, hscore_ge⟩ :=
      (SimpleGraph.le_weightedMaxSavedMode_iff hne (target a : ℝ)).mp hmax
    let pos₀ : Fin (G.fst + 1) → Fin b → Fin G.fst := fun t i ↦ pos t.val i
    let w := encodeScheduleWitness G.fst b pos₀
    have hburn_eq := SimpleGraph.burntSeq_freezeSchedule_eq G.fst (G := G.snd) (F := fireSet F)
      (decodeSchedule hnpos b w) pos fun t ht ↦ by
        rw [decodeSchedule, show (fun t' i' ↦ decodeWitnessFin hnpos b w t'.val i'.val) = pos₀ from
            funext fun t' ↦ funext fun i' ↦
              Fin.ext (decodeWitnessPos_encodeScheduleWitness G.fst b pos₀ t' i'),
          SimpleGraph.freezeSchedule_of_le G.fst pos₀ ht]
    refine ⟨w, by
      have hNa : G.fst + 1 ≤ (ea a).length := hN a
      dsimp only [w]
      rw [encodeScheduleWitness, length_flatMap_const (m := b * (G.fst - 1)) fun t ↦
          length_encodeScheduleWitness_row G.fst b (pos₀ t),
        List.length_finRange, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, sq]
      calc (G.fst + 1) * (b * (G.fst - 1)) = b * ((G.fst + 1) * (G.fst - 1)) := by ring
        _ ≤ b * ((ea a).length * (ea a).length) :=
          Nat.mul_le_mul_left b (Nat.mul_le_mul hNa (by omega)), ?_⟩
    simp only [V, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨hnpos, htarg⟩, by cases checkDist <;> [rfl; simpa using hdist_ok]⟩,
      fun i hi ↦ ?_⟩, fun t (ht : t < G.fst) i hi ↦ ?_⟩, ?_⟩
    · have h0 := hstrat.left ⟨i, hi⟩
      rw [show posOf (a, w) 0 i = (pos 0 ⟨i, hi⟩).val from
        decodeWitnessPos_encodeScheduleWitness G.fst b pos₀ 0 ⟨i, hi⟩, hinit_eq a (pos 0 ⟨i, hi⟩)]
      cases hF : F (pos 0 ⟨i, hi⟩) <;> simp_all [F, mem_fireSet_iff]
    · have hfin_eq : ∀ s (hs : s ≤ G.fst), decodeWitnessFin hnpos b w s i = pos s ⟨i, hi⟩ :=
        fun s hs ↦ Fin.ext
          (decodeWitnessPos_encodeScheduleWitness G.fst b pos₀ ⟨s, by omega⟩ ⟨i, hi⟩)
      refine ⟨by
          rw [Bool.not_eq_true', Bool.eq_false_iff]; intro htrue
          have hmem := (burntVec_iff_mem_burntSeq (finGraphAdjBit_iff G) (hinit_eq a) b w hnpos
            (t + 1) (by omega) (decodeWitnessFin hnpos b w (t + 1) i)).mp htrue
          rw [hfin_eq (t + 1) (by omega), hburn_eq (t + 1) (by omega)] at hmem
          exact (hstrat.right t ⟨i, hi⟩).left hmem,
        (stepReachBool_iff_canStepMove (finGraphAdjBit_iff G) (hinit_eq a) b w
          hnpos (distBound a) checkDist pathRestricted t ht ⟨i, hi⟩).mpr (by
            rw [hfin_eq t (by omega), hfin_eq (t + 1) (by omega), hburn_eq (t + 1) (by omega)]
            exact (hstrat.right t ⟨i, hi⟩).right)⟩
    · classical
      rw [show SimpleGraph.savedWeight (fun v ↦ (weights a v.val : ℝ)) G.snd (fireSet F) pos =
          SimpleGraph.savedWeight (fun v ↦ (weights a v.val : ℝ)) G.snd (fireSet F)
            (decodeSchedule hnpos b w) by
          simp only [SimpleGraph.savedWeight_def, SimpleGraph.finalSavedSet_def,
            ← SimpleGraph.burntSeq_eq_finalBurntSet_of_card_le G.snd (fireSet F) _ (T := G.fst)
              (by simp), hburn_eq G.fst (by omega)],
        savedWeight_eq_sum_range_burntVec (finGraphAdjBit_iff G) (hinit_eq a) b w hnpos
          (weights a)] at hscore_ge
      exact_mod_cast hscore_ge
  · rintro ⟨w, _, hw⟩
    simp only [V, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hw
    rcases hw with ⟨⟨⟨⟨⟨hnpos, htarg⟩, hdist_ok⟩, hinit_ok⟩, hsteps_ok⟩, hscore_ok⟩
    refine ⟨htarg, by cases checkDist <;> simp_all, ?_⟩
    have h0_pos : ∀ i : Fin b, decodeWitnessFin hnpos b w 0 i.val ∉ fireSet F := fun i hi ↦ by
      have h1 := hinit_ok i.val i.isLt
      have h2 : initFire a (posOf (a, w) 0 i.val) = true := by
        change initFire a (decodeWitnessFin hnpos b w 0 i.val).val = true
        rw [hinit_eq]; exact mem_fireSet_iff.mp hi
      simp_all
    exact (SimpleGraph.le_weightedMaxSavedMode_iff
      (if hb0 : b = 0 then Or.inl hb0
       else Or.inr ⟨decodeWitnessFin hnpos b w 0 0, h0_pos ⟨0, Nat.pos_of_ne_zero hb0⟩⟩)
      (target a : ℝ)).mpr ⟨decodeSchedule hnpos b w,
        SimpleGraph.isFirefighterStrategy_freeze h0_pos (fun t (ht : t < G.fst) i ↦ by
          obtain ⟨hnb, hreach⟩ := hsteps_ok t ht i.val i.isLt
          refine ⟨fun hmem ↦ ?_, (stepReachBool_iff_canStepMove (finGraphAdjBit_iff G) (hinit_eq a)
            b w hnpos (distBound a) checkDist pathRestricted t ht i).mp hreach⟩
          have htrue := (burntVec_iff_mem_burntSeq (finGraphAdjBit_iff G) (hinit_eq a) b w hnpos
            (t + 1) (by omega) (decodeWitnessFin hnpos b w (t + 1) i.val)).mpr hmem
          change (bVec (a, w) (t + 1)).getD (posOf (a, w) (t + 1) i.val) false = true at htrue
          rw [htrue] at hnb; cases hnb), by
        rw [savedWeight_eq_sum_range_burntVec (finGraphAdjBit_iff G) (hinit_eq a) b w hnpos
          (weights a)]
        exact_mod_cast hscore_ok⟩

private lemma inP_of_graph {α αΓ : Type} {ea : α → List αΓ} {graph : α → SimpleGraph.FinGraph}
    {L : Set SimpleGraph.FinGraph} (hL : InP SimpleGraph.encodeFinGraph L)
    (hgraph : ComputableInPolyTime ea SimpleGraph.encodeFinGraph graph) :
    InP ea {a | graph a ∈ L} :=
  hL.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨graph, hgraph, fun _ ↦ Iff.rfl⟩)

/-- Classical `$b$-Firefighter` belongs to `InNP encodeFirefighter`. -/
theorem bFirefighterLanguage_inNP (b : ℕ) :
    InNP encodeFirefighter (bFirefighterLanguage b) := by
  convert inNP_firefighter_core (ea := encodeFirefighter) (enc := encFirefighter) b
    (fun I ↦ I.graph) (fun I ↦ I.initFire) _ encodeFirefighter_eq_tokens
    (fun _ ↦ 0) (fun I ↦ I.target) (fun _ _ ↦ 1) false false
    (fun I ↦ by simp [length_encodeFirefighter])
    (fun I ↦ by simp [encFirefighter, length_encodeFirefighter])
    mt_ff_n (const 0) (tok_eq_mt _ _ encodeFirefighter_eq_tokens 1) (const 1) using 1
  ext I; simp [mem_bFirefighterLanguage_iff, SimpleGraph.weightedMaxSavedMode_one]

/-- Bipartite `$b$-Firefighter` belongs to `InNP encodeFirefighter`. -/
theorem bFirefighterBipartiteLanguage_inNP (b : ℕ) :
    InNP encodeFirefighter (bFirefighterBipartiteLanguage b) := by
  convert (bFirefighterLanguage_inNP b).inter_inP
    (inP_of_graph isBipartiteFinGraphLanguage_inP computableInPolyTime_firefighter_graph) using 1
  ext I; simp only [Set.mem_inter_iff, mem_bFirefighterBipartiteLanguage_iff]; rfl

/-- Connected `$b$-Firefighter` belongs to `InNP encodeFirefighter`. -/
theorem bFirefighterConnectedLanguage_inNP (b : ℕ) :
    InNP encodeFirefighter (bFirefighterConnectedLanguage b) := by
  convert (bFirefighterLanguage_inNP b).inter_inP
    (inP_of_graph isConnectedFinGraphLanguage_inP computableInPolyTime_firefighter_graph) using 1
  ext I; simp only [Set.mem_inter_iff, mem_bFirefighterConnectedLanguage_iff]; rfl

/-- Connected bipartite singleton-fire `$b$-Firefighter` belongs to `InNP encodeFirefighter`. -/
theorem bFirefighterConnectedBipartiteSingletonLanguage_inNP (b : ℕ) :
    InNP encodeFirefighter (bFirefighterConnectedBipartiteSingletonLanguage b) := by
  have hsing : InP encodeFirefighter {I : FirefighterInstance | (fireSet I.initFire).ncard = 1} :=
    inP_iff.mpr ⟨fun I ↦ decide ((List.range I.graph.fst).countP
      (fun v ↦ if h : v < I.graph.fst then I.initFire ⟨v, h⟩ else false) = 1), fun I ↦ by
      have hcard : (fireSet I.initFire).ncard = (List.range I.graph.fst).countP
          fun v ↦ if h : v < I.graph.fst then I.initFire ⟨v, h⟩ else false := by
        rw [fireSet_def, Set.ncard_eq_toFinset_card' _,
          show ({v : Fin I.graph.fst | I.initFire v = true}.toFinset).card =
            ((List.finRange I.graph.fst).filter I.initFire).length from by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
            congr 1; ext v; simp, List.countP_eq_length_filter,
          ← show (List.finRange I.graph.fst).map Fin.val = List.range I.graph.fst from
            List.ext_getElem (by simp) fun i hi _ ↦ by simp, List.filter_map, List.length_map]
        exact congrArg List.length (List.filter_congr fun v _ ↦ by simp [v.isLt])
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq, hcard],
      computableInPolyTime_of_cslib <| unary_eq_mt (countPWithInput (range.comp mt_ff_n)
        (extractMask_of_split _ encodeFirefighter_eq_tokens mt_ff_n)) (const 1)⟩
  convert ((bFirefighterBipartiteLanguage_inNP b).inter_inP
    (inP_of_graph isConnectedFinGraphLanguage_inP computableInPolyTime_firefighter_graph)).inter_inP
    hsing using 1
  ext I
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_bFirefighterConnectedBipartiteSingletonLanguage_iff, and_assoc]; rfl

private lemma distFirefighter_mode_inNP (b : ℕ) (pathRestricted : Bool) :
    InNP encodeDistFirefighter
      {I : DistFirefighterInstance | 1 ≤ I.distBound ∧ 1 ≤ I.target ∧
        I.target ≤ SimpleGraph.maxVerticesSavedMode I.graph.snd (fireSet I.initFire) b
          (if pathRestricted then .pathRestricted I.distBound else .dist I.distBound)} := by
  convert inNP_firefighter_core (ea := encodeDistFirefighter) (enc := encDistFirefighter) b
    (fun I ↦ I.graph) (fun I ↦ I.initFire) _ encodeDistFirefighter_eq_tokens
    (fun I ↦ I.distBound) (fun I ↦ I.target) (fun _ _ ↦ 1) true pathRestricted
    (fun I ↦ by simp [length_encodeDistFirefighter])
    (fun I ↦ by simp [encDistFirefighter, length_encodeDistFirefighter])
    mt_dff_n (tok_eq_mt _ _ encodeDistFirefighter_eq_tokens 1)
    (tok_eq_mt _ _ encodeDistFirefighter_eq_tokens 2) (const 1) using 1
  ext I; simp [SimpleGraph.weightedMaxSavedMode_one, and_left_comm]

/-- Distance-restricted firefighting (`DR-$b$-FF`) belongs to `InNP encodeDistFirefighter`. -/
theorem drFirefighterLanguage_inNP (b : ℕ) :
    InNP encodeDistFirefighter (drFirefighterLanguage b) := by
  convert distFirefighter_mode_inNP b false using 1; ext I; simp [mem_drFirefighterLanguage_iff]

/-- Distance-path-restricted firefighting (`DPR-$b$-FF`) belongs to `InNP encodeDistFirefighter`.
-/
theorem dprFirefighterLanguage_inNP (b : ℕ) :
    InNP encodeDistFirefighter (dprFirefighterLanguage b) := by
  convert distFirefighter_mode_inNP b true using 1; ext I; simp [mem_dprFirefighterLanguage_iff]

/-- Bipartite distance-path-restricted firefighting (`DPR-$b$-FF`) belongs to
`InNP encodeDistFirefighter`. -/
theorem dprFirefighterBipartiteLanguage_inNP (b : ℕ) :
    InNP encodeDistFirefighter (dprFirefighterBipartiteLanguage b) := by
  convert (dprFirefighterLanguage_inNP b).inter_inP
    (inP_of_graph isBipartiteFinGraphLanguage_inP
      computableInPolyTime_distFirefighter_graph) using 1
  ext I; simp only [Set.mem_inter_iff, mem_dprFirefighterBipartiteLanguage_iff]; rfl

/-- Weighted distance-path-restricted firefighting (`Weighted-DPR-$b$-FF`) belongs to
`InNP encodeWeightedDistFirefighter`. -/
theorem weightedDprFirefighterLanguage_inNP (b : ℕ) :
    InNP encodeWeightedDistFirefighter (weightedDprFirefighterLanguage b) := by
  convert inNP_firefighter_core (ea := encodeWeightedDistFirefighter)
    (enc := encWeightedDistFirefighter) b
    (fun I ↦ I.graph) (fun I ↦ I.initFire) _ encodeWeightedDistFirefighter_eq_tokens
    (fun I ↦ I.distBound) (fun I ↦ I.target)
    (fun I v ↦ if h : v < I.graph.fst then I.weights ⟨v, h⟩ else 0) true true
    (fun I ↦ by simp [encodeWeightedDistFirefighter_def]) (fun I ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun v ↦ if h : v < I.graph.fst then I.weights ⟨v, h⟩ else 0)]
      have h2 : ∑ v : Fin I.graph.fst, I.weights v ≤
          ((List.finRange I.graph.fst).flatMap fun v ↦ encodeUnaryNat (I.weights v)).length := by
        rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _)]
        simpa using Finset.sum_le_sum fun _ _ ↦ Nat.le_succ _
      exact (Finset.sum_congr rfl fun v _ ↦ by simp [v.isLt]).le.trans (h2.trans (by
        simp only [encWeightedDistFirefighter, encodeWeightedDistFirefighter_def,
          Function.Embedding.coeFn_mk, List.length_append]; omega)))
    mt_wff_n (tok_eq_mt _ _ encodeWeightedDistFirefighter_eq_tokens 1)
    (tok_eq_mt _ _ encodeWeightedDistFirefighter_eq_tokens 2) mt_wff_weight using 1
  ext I; simp [mem_weightedDprFirefighterLanguage_iff, and_left_comm]

end Helpers

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

private lemma pathGraph_five_not_mem_walk {S : Set (Fin 5)} (h2 : (2 : Fin 5) ∈ S)
    {a b : ↥Sᶜ} (w : ((SimpleGraph.pathGraph 5).induce Sᶜ).Walk a b) :
    (a.val.val < 2 ↔ b.val.val < 2) := by
  induction w with
  | nil => exact Iff.rfl
  | @cons u v _ huv _ ih =>
    have hadj : (SimpleGraph.pathGraph 5).Adj u.val v.val := huv
    rw [SimpleGraph.pathGraph_adj] at hadj
    have : u.val.val ≠ 2 ∧ v.val.val ≠ 2 :=
      ⟨fun h ↦ u.property ((Fin.ext h : u.val = 2) ▸ h2),
       fun h ↦ v.property ((Fin.ext h : v.val = 2) ▸ h2)⟩
    exact (by omega : u.val.val < 2 ↔ v.val.val < 2).trans ih

private lemma pathGraph5_walk_of_le (a b : ℕ) (hb : b < 5) (hab : a ≤ b) :
    ∃ w : (SimpleGraph.pathGraph 5).Walk ⟨a, by omega⟩ ⟨b, hb⟩, w.length = b - a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero => exact ⟨.nil, by simp⟩
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih (a + 1) (by omega) (by omega)
    exact ⟨.cons (by rw [SimpleGraph.pathGraph_adj]; simp)
      (w.copy rfl (Fin.ext (Nat.add_right_comm a 1 d))), by simp [hw]⟩

private lemma p5_side_savedWeight_le {w : Fin 5 → ℕ} {pos : ℕ → Fin 1 → Fin 5}
    {u₁ u₂ d e : Fin 5} (hu₁ : (SimpleGraph.pathGraph 5).Adj 2 u₁)
    (hu₂ : (SimpleGraph.pathGraph 5).Adj u₁ u₂) (h1 : pos 0 0 ≠ u₁) (h2 : ∀ s, pos s 0 ≠ u₂)
    (hne : d ≠ e) (hsub : ∀ v : Fin 5, v ≠ 2 → v ≠ u₁ → v ≠ u₂ → v = d ∨ v = e) :
    SimpleGraph.savedWeight (fun v ↦ (w v : ℝ)) (SimpleGraph.pathGraph 5) {(2 : Fin 5)} pos ≤
      (w d : ℝ) + w e := by
  classical
  have hb1 : u₁ ∈ SimpleGraph.burntSeq (SimpleGraph.pathGraph 5) {(2 : Fin 5)} pos 1 :=
    Or.inr ⟨⟨2, rfl, hu₁⟩, fun ⟨i, hi⟩ ↦ h1 (Fin.eq_zero i ▸ hi)⟩
  have hb2 : u₂ ∈ SimpleGraph.burntSeq (SimpleGraph.pathGraph 5) {(2 : Fin 5)} pos 2 :=
    Or.inr ⟨⟨u₁, hb1, hu₂⟩, fun h ↦ by
      obtain ⟨s, _, i, hi⟩ := (SimpleGraph.mem_defendSeq_iff pos).mp h
      exact h2 s (Fin.eq_zero i ▸ hi)⟩
  rw [SimpleGraph.savedWeight_def, ← Finset.sum_pair (f := fun v ↦ (w v : ℝ)) hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ by
    have hs := (Finset.mem_filter.mp hv).right
    rcases hsub v (fun h ↦ hs (h ▸ SimpleGraph.burntSeq_subset_finalBurntSet _ _ _ 0 rfl))
      (fun h ↦ hs (h ▸ SimpleGraph.burntSeq_subset_finalBurntSet _ _ _ 1 hb1))
      (fun h ↦ hs (h ▸ SimpleGraph.burntSeq_subset_finalBurntSet _ _ _ 2 hb2)) with
      rfl | rfl <;> simp) fun _ _ _ ↦ Nat.cast_nonneg _

/-- Positive and negative non-vacuity witnesses for `stepMoveValidLanguage 2` on `P_5` with
burning cut vertex `2`, separating valid swapped permutation moves from moves crossing the fire. -/
theorem exists_stepMoveValidLanguage_witness :
    ∃ I₁ I₂ : StepMoveInstance 2,
      I₁ ∈ stepMoveValidLanguage 2 ∧ I₂ ∉ stepMoveValidLanguage 2 := by
  let B : Fin 5 → Bool := fun v ↦ decide (v.val = 2)
  refine ⟨⟨⟨5, SimpleGraph.pathGraph 5⟩, B, 2, true, fun i ↦ if i = 0 then 0 else 4,
      fun i ↦ if i = 0 then 3 else 1⟩,
    ⟨⟨5, SimpleGraph.pathGraph 5⟩, B, 4, true, fun i ↦ if i = 0 then 0 else 1,
      fun i ↦ if i = 0 then 3 else 4⟩, ⟨Equiv.swap 0 1, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i <;>
      exact ⟨by simp [B], by simp [B], .cons (by simp [SimpleGraph.pathGraph_adj]) .nil, by decide⟩
  · rintro ⟨m, hm⟩; have hm0 := hm 0
    change SimpleGraph.CanStepMove _ _ (.pathRestricted _) _ _ at hm0
    rw [SimpleGraph.canStepMove_def] at hm0; rcases hm0 with ⟨_, _, w, _⟩
    have hb := (pathGraph_five_not_mem_walk (by simp [B] : (2 : Fin 5) ∈ fireSet B) w).mp
      (by decide : (0 : Fin 5).val < 2)
    generalize hx : m 0 = x; fin_cases x <;> simp [hx] at hb

/-- Positive and negative non-vacuity witnesses for `drFirefighterLanguage 1` on `P_5` with
center initial fire `{2}` and distance bound `4`. -/
theorem exists_drFirefighterLanguage_witness :
    ∃ I₁ I₂ : DistFirefighterInstance,
      I₁ ∈ drFirefighterLanguage 1 ∧ I₂ ∉ drFirefighterLanguage 1 := by
  let F : Fin 5 → Bool := fun v ↦ decide (v.val = 2)
  have hdiam : (SimpleGraph.pathGraph 5).ediam ≤ 4 := SimpleGraph.ediam_le_of_edist_le fun u v ↦ by
    rcases le_total u.val v.val with huv | hvu
    · obtain ⟨w, hw⟩ := pathGraph5_walk_of_le u.val v.val v.isLt huv
      exact ((SimpleGraph.pathGraph 5).edist_le w).trans (by exact_mod_cast hw.le.trans (by omega))
    · obtain ⟨w, hw⟩ := pathGraph5_walk_of_le v.val u.val u.isLt hvu
      exact ((SimpleGraph.pathGraph 5).edist_le w.reverse).trans (by
        simp only [SimpleGraph.Walk.length_reverse, hw]
        exact_mod_cast (by omega : u.val - v.val ≤ 4))
  have heq :
      SimpleGraph.maxVerticesSavedDist (SimpleGraph.pathGraph 5) (fireSet F) 1 (4 : ℕ∞) = 3 := by
    rw [show fireSet F = {(2 : Fin 5)} by ext v; simp [F, Fin.ext_iff],
      SimpleGraph.maxVerticesSavedDist_eq_maxVerticesSaved_of_ediam_le _
        (SimpleGraph.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hdiam)) hdiam]
    exact SimpleGraph.maxVerticesSaved_pathGraph_five_two
  refine ⟨⟨⟨5, SimpleGraph.pathGraph 5⟩, F, 4, 3⟩, ⟨⟨5, SimpleGraph.pathGraph 5⟩, F, 4, 4⟩,
    ?_, ?_⟩ <;> simp [heq]

/-- Positive and negative non-vacuity witnesses for `dprFirefighterLanguage 1` on `P_5` with
center initial fire `{2}` and distance bound `2`. -/
theorem exists_dprFirefighterLanguage_witness :
    ∃ I₁ I₂ : DistFirefighterInstance,
      I₁ ∈ dprFirefighterLanguage 1 ∧ I₂ ∉ dprFirefighterLanguage 1 := by
  let F : Fin 5 → Bool := fun v ↦ decide (v.val = 2)
  have heq :
      SimpleGraph.maxVerticesSavedPath (SimpleGraph.pathGraph 5) (fireSet F) 1 (2 : ℕ∞) = 2 := by
    simpa [show fireSet F = {(2 : Fin 5)} by ext v; simp [F, Fin.ext_iff]] using
      SimpleGraph.maxVerticesSavedPath_pathGraph_five_two 2
  refine ⟨⟨⟨5, SimpleGraph.pathGraph 5⟩, F, 2, 2⟩, ⟨⟨5, SimpleGraph.pathGraph 5⟩, F, 2, 3⟩,
    ?_, ?_⟩ <;> simp [heq]

/-- Positive and negative non-vacuity witnesses for `weightedDprFirefighterLanguage 1` on `P_5`
with non-uniform vertex weights `(3, 1, 1, 1, 1)`. -/
theorem exists_weightedDprFirefighterLanguage_witness :
    ∃ I₁ I₂ : WeightedDistFirefighterInstance,
      I₁ ∈ weightedDprFirefighterLanguage 1 ∧ I₂ ∉ weightedDprFirefighterLanguage 1 := by
  let F : Fin 5 → Bool := fun v ↦ decide (v.val = 2)
  let w : Fin 5 → ℕ := fun v ↦ if v.val = 0 then 3 else 1
  have hF : fireSet F = {(2 : Fin 5)} := by ext v; simp [F, Fin.ext_iff]
  refine ⟨⟨⟨5, SimpleGraph.pathGraph 5⟩, F, 2, w, 4⟩, ⟨⟨5, SimpleGraph.pathGraph 5⟩, F, 2, w, 5⟩,
    ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_⟩; dsimp only; rw [hF]
    let pos : ℕ → Fin 1 → Fin 5 := fun _ _ ↦ 1
    have hburn : ∀ t, SimpleGraph.burntSeq (SimpleGraph.pathGraph 5) {(2 : Fin 5)} pos t ⊆
        {(2 : Fin 5), 3, 4} := fun t ↦ by
      induction t with
      | zero => rintro x rfl; left; rfl
      | succ t ih =>
        rintro x (hx | ⟨⟨u, hu, hadj⟩, hndef⟩)
        · exact ih hx
        · have hne1 : x ≠ (1 : Fin 5) := fun h ↦
            hndef (h ▸ (SimpleGraph.mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, 0, rfl⟩)
          rcases ih hu with rfl | rfl | rfl <;> rw [SimpleGraph.pathGraph_adj] at hadj <;>
            fin_cases x <;> simp_all
    exact (SimpleGraph.le_weightedMaxSavedMode_iff (Or.inr ⟨0, by simp⟩) (4 : ℝ)).mpr
      ⟨pos, ⟨fun _ ↦ by simp [pos], fun t i ↦
        have hn : pos (t + 1) i ∉ SimpleGraph.burntSeq (SimpleGraph.pathGraph 5) {(2 : Fin 5)} pos
            (t + 1) := fun h ↦ by rcases hburn (t + 1) h with h | h | h <;> simp [pos] at h
        ⟨hn, SimpleGraph.canStepMove_self hn⟩⟩, by
        classical
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v ↦ (w v : ℝ))
          (s := {(0 : Fin 5), 1}) (t := Finset.univ.filter
            (· ∈ SimpleGraph.finalSavedSet (SimpleGraph.pathGraph 5) {(2 : Fin 5)} pos))
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hb ↦ by
            rcases Set.mem_iUnion.mp hb with ⟨t, ht⟩
            rcases hburn t ht with rfl | rfl | rfl <;> simp at hv⟩) fun _ _ _ ↦ Nat.cast_nonneg _
        rw [Finset.sum_pair (by decide)] at hle; rw [SimpleGraph.savedWeight_def]
        linarith [(by norm_num [w] : (w 0 : ℝ) + w 1 = 4)]⟩
  · rintro ⟨_, _, hle⟩; dsimp only at hle; rw [hF] at hle
    have hsup : SimpleGraph.weightedMaxSavedMode (fun v ↦ (w v : ℝ))
        (SimpleGraph.pathGraph 5) {(2 : Fin 5)} 1 (.pathRestricted (2 : ℕ∞)) ≤ 4 :=
      Real.sSup_le (by
        rintro r ⟨pos, hpos, rfl⟩
        have hstay : ∀ t, (pos 0 0).val < 2 ↔ (pos t 0).val < 2 := fun t ↦ by
          induction t with
          | zero => exact Iff.rfl
          | succ t ih =>
            refine ih.trans ?_; rcases (hpos.right t 0).right with ⟨_, _, walk, _⟩
            exact pathGraph_five_not_mem_walk
              (SimpleGraph.burntSeq_mono _ _ _ (Nat.zero_le _) (Set.mem_singleton _)) walk
        rcases Nat.lt_trichotomy (pos 0 0).val 2 with hlt | heq | hgt
        · linarith [p5_side_savedWeight_le (w := w) (pos := pos) (u₁ := 3) (u₂ := 4)
            (d := 0) (e := 1) (by rw [SimpleGraph.pathGraph_adj]; decide)
            (by rw [SimpleGraph.pathGraph_adj]; decide)
            (fun h ↦ by have : (pos 0 0).val = 3 := congrArg Fin.val h; omega)
            (fun s h ↦ by
              have := (hstay s).mp hlt; have : (pos s 0).val = 4 := congrArg Fin.val h; omega)
            (by decide) (fun v h2 h3 h4 ↦ by fin_cases v <;> simp_all),
            (by norm_num [w] : (w 0 : ℝ) + w 1 = 4)]
        · exact absurd (Fin.ext heq : pos 0 0 = 2) (hpos.left 0)
        · linarith [p5_side_savedWeight_le (w := w) (pos := pos) (u₁ := 1) (u₂ := 0)
            (d := 3) (e := 4) (by rw [SimpleGraph.pathGraph_adj]; decide)
            (by rw [SimpleGraph.pathGraph_adj]; decide)
            (fun h ↦ by have : (pos 0 0).val = 1 := congrArg Fin.val h; omega)
            (fun s h ↦ by
              have : ¬ (pos s 0).val < 2 := fun hs ↦ by have := (hstay s).mpr hs; omega
              have : (pos s 0).val = 0 := congrArg Fin.val h; omega)
            (by decide) (fun v h2 h1 h0 ↦ by fin_cases v <;> simp_all),
            (by norm_num [w] : (w 3 : ℝ) + w 4 = 2)]) (by norm_num)
    exact absurd ((by simpa using hle : (5 : ℝ) ≤ SimpleGraph.weightedMaxSavedMode
      (fun v ↦ (w v : ℝ)) (SimpleGraph.pathGraph 5) {(2 : Fin 5)} 1
      (.pathRestricted (2 : ℕ∞))).trans hsup) (by norm_num)

end Witnesses

end Computability
