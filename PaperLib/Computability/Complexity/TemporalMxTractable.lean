module

public import PaperLib.Computability.Complexity.TemporalCSPTractable
public import PaperLib.Logic.Temporal.LinearNormalForms
import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Tractability of `mx`-Preserved Temporal CSPs

This module proves unconditionally under standard Lean axioms that any finite-signature temporal
structure `(L, ℚ)` preserved by `opMx` has its constraint satisfaction problem in
`Cslib.Complexity.P`.

Using `isPolymorphism_opMx_iff_chiZero_subspace`, each positive-arity temporal relation preserved
by `opMx` is characterized by a finite family of `GF(2)` parity equations on the `minIndicator`
vectors of its nonempty coordinate projections. The polynomial-time decision algorithm iteratively
extracts a nonzero solution to the active `GF(2)` linear system via dense Gaussian elimination
(`Cslib.Complexity.XORSAT.Dense.decide`) and self-reduction, peeling the solution variables in at
most `|F.vars|` outer rounds.

## Main results

* `PaperLib.CSP.structureCSP_mem_P_of_opMx`: `StructureCSP L ℚ ∈ P` whenever `(L, ℚ)` is a
  finite-signature temporal structure preserved by `opMx`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Chapter 12.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

section GF2Helpers

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem boolToZMod2_eq_zero_iff (b : Bool) :
    boolToZMod2 b = 0 ↔ b = false := by
  cases b <;> decide

/-- Over `ZMod 2`, membership in a submodule `W ≤ (I → ZMod 2)` is completely determined by
orthogonality to all vectors in the orthogonal complement of `W`. -/
private theorem mem_submodule_zmod2_iff_ortho {I : Type*} [Fintype I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) (v : I → ZMod 2) :
    v ∈ W ↔ ∀ a : I → ZMod 2, (∀ w ∈ W, ∑ i : I, a i * w i = 0) → ∑ i : I, a i * v i = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hv a ha; exact ha v hv
  · intro hortho
    by_contra hv
    let L : Submodule (ZMod 2) (I → ZMod 2) := Submodule.span (ZMod 2) {v}
    have hWL : W ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxW, hxL⟩
      dsimp only [L] at hxL
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxL
      obtain ⟨r, rfl⟩ := hxL
      have hr : r = 0 ∨ r = 1 := by fin_cases r <;> [left; right] <;> rfl
      rcases hr with rfl | rfl
      · simp
      · rw [one_smul] at hxW; exact absurd hxW hv
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W ⊔ L)
    have hcompl : IsCompl (W ⊔ C) L := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        intro x ⟨hxWC, hxL⟩
        obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.mp hxWC
        have hcWL : c ∈ W ⊔ L := by
          have : c = (w + c) - w := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_right hxL) (Submodule.mem_sup_left hw)
        have hc0 : c = 0 := by simpa using hC.disjoint.le_bot ⟨hcWL, hc⟩
        subst hc0
        rw [add_zero] at hxL ⊢
        exact hWL ▸ ⟨hw, hxL⟩
      · rw [codisjoint_iff, sup_assoc, sup_comm C L, ← sup_assoc, hC.codisjoint.eq_top]
    have hv_ne : v ≠ 0 := fun h0 => hv (h0 ▸ W.zero_mem)
    let proj : (I → ZMod 2) →ₗ[ZMod 2] L := L.projectionOnto (W ⊔ C) hcompl.symm
    let toK : L ≃ₗ[ZMod 2] ZMod 2 :=
      (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (I → ZMod 2) v hv_ne).symm
    let φ : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2 := toK.toLinearMap.comp proj
    have hφ_eq : ∀ x : I → ZMod 2, φ x = ∑ i : I, φ (Pi.single i 1) * x i := by
      intro x
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
    have hφ_W : ∀ w ∈ W, ∑ i : I, φ (Pi.single i 1) * w i = 0 := by
      intro w hw
      rw [← hφ_eq w]
      have hp : proj w = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨w, Submodule.mem_sup_left hw⟩
      simp [φ, hp]
    have hφ_v : φ v = 1 := by
      have hvL : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
      have hp : proj v = ⟨v, hvL⟩ :=
        Submodule.projectionOnto_apply_of_mem_left hcompl.symm hvL
      change toK (proj v) = 1
      rw [hp]
      apply (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (I → ZMod 2) v hv_ne).injective
      simp [toK]
    have h0 := hortho (fun i => φ (Pi.single i 1)) hφ_W
    rw [← hφ_eq v, hφ_v] at h0
    exact one_ne_zero h0

private theorem dot_replicate_false (m : ℕ) (a : List Bool) :
    XORSAT.Dense.dot (List.replicate m false) a = false := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    cases a with
    | nil => rfl
    | cons b a =>
      simp only [List.replicate_succ, XORSAT.Dense.dot, ih]
      cases b <;> rfl

private theorem dot_listSingle {m i : ℕ} (hi : i < m) {a : List Bool} (ha : a.length = m) :
    XORSAT.Dense.dot (Cslib.BitString.listSingle m i) a = a[i]'(ha ▸ hi) := by
  induction m generalizing i a with
  | zero => omega
  | succ m ih =>
    cases a with
    | nil => simp at ha
    | cons b a =>
      have ha' : a.length = m := by simpa using ha
      cases i with
      | zero =>
        rw [Cslib.BitString.listSingle_succ_zero]
        simp only [XORSAT.Dense.dot, dot_replicate_false, List.getElem_cons_zero]
        cases b <;> rfl
      | succ i =>
        rw [Cslib.BitString.listSingle_succ_succ]
        simp only [XORSAT.Dense.dot, List.getElem_cons_succ]
        rw [ih (Nat.lt_of_succ_lt_succ hi) ha']
        cases b <;> cases a[i]'(ha' ▸ Nat.lt_of_succ_lt_succ hi) <;> rfl

private theorem dot_zipWith_xor {u v : List Bool} (h : u.length = v.length) (a : List Bool) :
    XORSAT.Dense.dot (u.zipWith Bool.xor v) a = (XORSAT.Dense.dot u a ^^ XORSAT.Dense.dot v a) := by
  induction u generalizing v a with
  | nil => cases v <;> simp_all [XORSAT.Dense.dot]
  | cons b bs ih =>
    cases v with
    | nil => simp at h
    | cons c cs =>
      cases a with
      | nil => simp [XORSAT.Dense.dot]
      | cons x xs =>
        have h' : bs.length = cs.length := by simpa using h
        simp only [List.zipWith_cons_cons, XORSAT.Dense.dot, ih h']
        cases b <;> cases c <;> cases x <;> cases XORSAT.Dense.dot bs xs <;>
          cases XORSAT.Dense.dot cs xs <;> rfl

private theorem foldl_xor_cons (b : Bool) (bs : List Bool) :
    bs.foldl Bool.xor b = (b ^^ bs.foldl Bool.xor false) := by
  induction bs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ x), ih x]
    cases b <;> cases x <;> cases xs.foldl Bool.xor false <;> decide

private theorem listXor_nil (m : ℕ) :
    Cslib.BitString.listXor m [] = List.replicate m false := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [Cslib.BitString.listXor]

private theorem listXor_cons (m : ℕ) (w : List Bool) (hw : w.length = m) (ws : List (List Bool)) :
    Cslib.BitString.listXor m (w :: ws) = w.zipWith Bool.xor (Cslib.BitString.listXor m ws) := by
  apply List.ext_getElem (by simp [hw])
  intro i hi _
  have hi' : i < m := by simpa using hi
  simp only [Cslib.BitString.listXor, List.getElem_map, List.getElem_range, List.map_cons,
    List.foldl_cons, List.getElem_zipWith, Bool.false_xor, List.getElem?_eq_getElem (hw ▸ hi'),
    Option.getD_some]
  exact foldl_xor_cons _ _

private theorem dot_listXor {m : ℕ} (ws : List (List Bool)) (hws : ∀ w ∈ ws, w.length = m)
    {a : List Bool} :
    XORSAT.Dense.dot (Cslib.BitString.listXor m ws) a =
      (ws.map fun w => XORSAT.Dense.dot w a).foldl Bool.xor false := by
  induction ws with
  | nil => rw [listXor_nil, dot_replicate_false]; rfl
  | cons w ws ih =>
    have hw : w.length = m := hws w List.mem_cons_self
    have hws' : ∀ u ∈ ws, u.length = m := fun u hu => hws u (List.mem_cons_of_mem w hu)
    rw [listXor_cons m w hw ws, dot_zipWith_xor (by simp [hw]), ih hws', List.map_cons,
      List.foldl_cons, Bool.false_xor, ← foldl_xor_cons]

private theorem length_listSingle (m i : ℕ) : (Cslib.BitString.listSingle m i).length = m := by
  simp [Cslib.BitString.listSingle]

private theorem foldl_xor_eq_false_iff_zmod2_sum {l : List Bool} :
    l.foldl Bool.xor false = false ↔ (l.map boolToZMod2).sum = 0 := by
  rw [← boolToZMod2_eq_zero_iff]
  suffices boolToZMod2 (l.foldl Bool.xor false) = (l.map boolToZMod2).sum by rw [this]
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.false_xor, List.map_cons, List.sum_cons]
    rw [foldl_xor_cons, boolToZMod2_xor, ih]

end GF2Helpers

section PolyHelpersMx

private theorem computableInPolyTime_maskInMx {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {M : γ → List Bool} {v : γ → ℕ}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hM : ComputableInPolyTime M encIn encBits)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => maskIn (vs x) (M x) (v x)) encIn encBool :=
  ComputableInPolyTime.bitsGetDWithInput hM (ComputableInPolyTime.idxOfWithInput hvs hv) false

private theorem computableInPolyTime_bitsMapOfListMx {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {list : γ → List α} {f : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).map (f x)) encIn encBits :=
  (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.mapWithInput hlist hf)

private theorem computableInPolyTime_bitsAnyIdMx {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List Bool} (hM : ComputableInPolyTime M encIn encBits) :
    ComputableInPolyTime (fun x => (M x).any id) encIn encBool := by
  have hL : ComputableInPolyTime M encIn (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hM
  exact ComputableInPolyTime.anyWithInput hL (ComputableInPolyTime.snd encIn encBool)

private theorem computableInPolyTime_allConstMx {γ : Type} {ι : Type*} {encIn : γ ↪ List Bool}
    (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encBool) :
    ComputableInPolyTime (fun x => l.all (f x)) encIn encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const true
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (ha.bool_and' hl).of_enc_eq fun _ => rfl

end PolyHelpersMx

section OpMxAlgorithm

variable {L : Language.{0, 0}}

private noncomputable def mxCheckStatic [L.Structure ℚ] (c : Constraint (AtomSym L) ℕ) : Bool :=
  match c.rel with
  | .falsum => false
  | .eq => true
  | .rel 0 r => @decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ)) (Classical.propDecidable _)
  | .rel (_ + 1) _ => true

private def mxSingleRow (m j : ℕ) (rhs : Bool) : XORSAT.Dense.Row :=
  ⟨Cslib.BitString.listSingle m j, rhs⟩

private def mxXorRow (m : ℕ) (idxs : List ℕ) : XORSAT.Dense.Row :=
  ⟨Cslib.BitString.listXor m (idxs.map (Cslib.BitString.listSingle m)), false⟩

private def mxConstraintRows
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1))))
    (vs : List ℕ) (active : List Bool) (c : Constraint (AtomSym L) ℕ) : XORSAT.Dense.System :=
  let m := vs.length
  match c.rel with
  | .falsum => []
  | .eq => [mxXorRow m [vs.idxOf (c.scope.getD 0 0), vs.idxOf (c.scope.getD 1 0)] ]
  | .rel 0 _ => []
  | .rel (k + 1) r =>
    (peq k r).map fun p =>
      if p.1.all fun i => maskIn vs active (c.scope.getD i.1 0) then
        mxXorRow m (p.2.map fun i => vs.idxOf (c.scope.getD i.1 0))
      else mxXorRow m []

private def mxSys
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1))))
    (F : CSP (AtomSym L) ℕ) (active : List Bool) : XORSAT.Dense.System :=
  let vs := F.vars
  let m := vs.length
  let inactiveRows := (vs.zipIdx.filter fun p => !maskIn vs active p.1).map fun p =>
    mxSingleRow m p.2 false
  let dupRows := vs.zipIdx.map fun p => mxXorRow m [p.2, vs.idxOf p.1]
  inactiveRows ++ dupRows ++ F.flatMap (mxConstraintRows peq vs active)

private def mxExtractStep
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1))))
    (p : (CSP (AtomSym L) ℕ × List Bool) × ℕ) (pref : List Bool) : List Bool :=
  let F := p.1.1; let active := p.1.2; let j₀ := p.2
  let m := F.vars.length
  let sys := mxSys peq F active
  let fixRows := pref.zipIdx.map fun pb => mxSingleRow m pb.2 pb.1
  let ok0 := XORSAT.Dense.decide
    ⟨m, mxSingleRow m pref.length false :: (fixRows ++ mxSingleRow m j₀ true :: sys)⟩
  pref ++ [!ok0]

private def mxExtractSol
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1))))
    (F : CSP (AtomSym L) ℕ) (active : List Bool) (j₀ : ℕ) : List Bool :=
  (mxExtractStep peq ((F, active), j₀))^[F.vars.length] []

private def mxCandOk
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1))))
    (F : CSP (AtomSym L) ℕ) (active : List Bool) (p : ℕ × ℕ) : Bool :=
  maskIn F.vars active p.1 &&
    XORSAT.Dense.decide ⟨F.vars.length, mxSingleRow F.vars.length p.2 true :: mxSys peq F active⟩

private def mxPeelStep
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1))))
    (F : CSP (AtomSym L) ℕ) (active : List Bool) : List Bool :=
  let cands := F.vars.zipIdx.filter (mxCandOk peq F active)
  if cands.isEmpty then active
  else
    let j₀ := (cands.headD (0, 0)).2
    let sol := mxExtractSol peq F active j₀
    F.vars.map fun v => maskIn F.vars active v && !maskIn F.vars sol v

private def mxInitActive (F : CSP (AtomSym L) ℕ) : List Bool :=
  F.vars.map fun _ => true

private noncomputable def mxDec [L.Structure ℚ]
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1))))
    (F : CSP (AtomSym L) ℕ) : Bool :=
  CSP.validArity atomArity F && F.all (mxCheckStatic (L := L)) &&
    !((mxPeelStep peq F)^[F.vars.length] (mxInitActive F)).any id

private theorem computableInPolyTime_mxSys [Finite (AtomSym L)]
    (enc : AtomSym L ↪ List Bool)
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1)))) :
    ComputableInPolyTime (fun q : CSP (AtomSym L) ℕ × List Bool => mxSys peq q.1 q.2)
      (encPair (encCSP enc encNat) encBits) XORSAT.Dense.encSystem := by
  let encF := encCSP enc encNat; let encC := encConstraint enc encNat
  let encFA := encPair encF encBits; let encZ := encPair encNat encUnary
  have hvars := computableInPolyTime_cspVars enc
  have hlen : ComputableInPolyTime (fun F : CSP (AtomSym L) ℕ => F.vars.length) encF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvars
  have hmkRow : ∀ {γ : Type} {encIn : γ ↪ List Bool} {co : γ → List Bool} {rh : γ → Bool},
      ComputableInPolyTime co encIn encBits → ComputableInPolyTime rh encIn encBool →
      ComputableInPolyTime (fun x => (⟨co x, rh x⟩ : XORSAT.Dense.Row))
        encIn XORSAT.Dense.encRow := fun hco hrh => XORSAT.Dense.encRow_mk_polyTime hco hrh
  have hmkSingle : ∀ {γ : Type} {encIn : γ ↪ List Bool}
      {m j : γ → ℕ} {rh : γ → Bool},
      ComputableInPolyTime m encIn encUnary → ComputableInPolyTime j encIn encUnary →
      ComputableInPolyTime rh encIn encBool →
      ComputableInPolyTime (fun x => mxSingleRow (m x) (j x) (rh x))
        encIn XORSAT.Dense.encRow := fun hm hj hrh =>
    hmkRow (ComputableInPolyTime.bitsSingle.comp (hm.prod hj)) hrh
  have hF := ComputableInPolyTime.fst encF encBits; have hA := ComputableInPolyTime.snd encF encBits
  have hvs := hvars.comp hF; have hm := hlen.comp hF
  have hzip : ComputableInPolyTime (fun q : CSP (AtomSym L) ℕ × List Bool => q.1.vars.zipIdx)
      encFA (encList encZ) := (ComputableInPolyTime.zipIdx encNat).comp hvs
  have hinact : ComputableInPolyTime
      (fun q : CSP (AtomSym L) ℕ × List Bool =>
        (q.1.vars.zipIdx.filter fun p => !maskIn q.1.vars q.2 p.1).map fun p =>
          mxSingleRow q.1.vars.length p.2 false) encFA XORSAT.Dense.encSystem := by
    have hfilt : ComputableInPolyTime
        (fun q : CSP (AtomSym L) ℕ × List Bool =>
          q.1.vars.zipIdx.filter fun p => !maskIn q.1.vars q.2 p.1) encFA (encList encZ) := by
      refine ComputableInPolyTime.filterWithInput hzip ?_
      have hbase := ComputableInPolyTime.fst encFA encZ
      have hp1 := (ComputableInPolyTime.fst encNat encUnary).comp
        (ComputableInPolyTime.snd encFA encZ)
      exact ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_maskInMx (hvs.comp hbase) (hA.comp hbase) hp1)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hbase := ComputableInPolyTime.fst encFA encZ
    have hp2 := (ComputableInPolyTime.snd encNat encUnary).comp
      (ComputableInPolyTime.snd encFA encZ)
    exact hmkSingle (hm.comp hbase) hp2 (ComputableInPolyTime.const false)
  have hdup : ComputableInPolyTime
      (fun q : CSP (AtomSym L) ℕ × List Bool =>
        q.1.vars.zipIdx.map fun p => mxXorRow q.1.vars.length [p.2, q.1.vars.idxOf p.1])
      encFA XORSAT.Dense.encSystem := by
    refine ComputableInPolyTime.mapWithInput hzip ?_
    have hbase := ComputableInPolyTime.fst encFA encZ
    have hm' := hm.comp hbase
    have hp1 := (ComputableInPolyTime.fst encNat encUnary).comp
      (ComputableInPolyTime.snd encFA encZ)
    have hp2 := (ComputableInPolyTime.snd encNat encUnary).comp
      (ComputableInPolyTime.snd encFA encZ)
    have hidx := ComputableInPolyTime.idxOfWithInput (hvs.comp hbase) hp1
    have hw1 := ComputableInPolyTime.bitsSingle.comp (hm'.prod hp2)
    have hw2 := ComputableInPolyTime.bitsSingle.comp (hm'.prod hidx)
    have hws : ComputableInPolyTime
        (fun x : (CSP (AtomSym L) ℕ × List Bool) × (ℕ × ℕ) =>
          [Cslib.BitString.listSingle x.1.1.vars.length x.2.2,
           Cslib.BitString.listSingle x.1.1.vars.length (x.1.1.vars.idxOf x.2.1)])
        (encPair encFA encZ) (encList encBits) :=
      ComputableInPolyTime.cons' hw1
        (ComputableInPolyTime.cons' hw2
          (ComputableInPolyTime.const (encOut := encList encBits) []))
    exact hmkRow (ComputableInPolyTime.bitsXorWithInput hm' hws) (ComputableInPolyTime.const false)
  have hcrows : ComputableInPolyTime
      (fun q : CSP (AtomSym L) ℕ × List Bool =>
        q.1.flatMap (mxConstraintRows peq q.1.vars q.2)) encFA XORSAT.Dense.encSystem := by
    refine ComputableInPolyTime.flatMapWithInput hF ?_
    have hbase := ComputableInPolyTime.fst encFA encC
    have hvs_c := hvs.comp hbase
    have hA_c := hA.comp hbase
    have hm_c := hm.comp hbase
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encFA encC)
    have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd encFA encC)
    have hget (i : ℕ) := ComputableInPolyTime.listGetDWithInput hsc
      (ComputableInPolyTime.const i) 0
    have hidxAt (i : ℕ) := ComputableInPolyTime.idxOfWithInput hvs_c (hget i)
    have hsingleAt (i : ℕ) := ComputableInPolyTime.bitsSingle.comp (hm_c.prod (hidxAt i))
    have hzeroRow : ComputableInPolyTime
        (fun x : (CSP (AtomSym L) ℕ × List Bool) × Constraint (AtomSym L) ℕ =>
          mxXorRow x.1.1.vars.length []) (encPair encFA encC) XORSAT.Dense.encRow :=
      hmkRow (ComputableInPolyTime.bitsXorWithInput hm_c
        (ComputableInPolyTime.const (encOut := encList encBits) []))
        (ComputableInPolyTime.const false)
    refine (ComputableInPolyTime.finite_cases (output := XORSAT.Dense.encSystem) htag
      (branch := fun (s : AtomSym L)
        (x : (CSP (AtomSym L) ℕ × List Bool) × Constraint (AtomSym L) ℕ) =>
        match s with
        | .falsum => []
        | .eq => [mxXorRow x.1.1.vars.length
            [x.1.1.vars.idxOf (x.2.scope.getD 0 0), x.1.1.vars.idxOf (x.2.scope.getD 1 0)] ]
        | .rel 0 _ => []
        | .rel (k + 1) r =>
          (peq k r).map fun p =>
            if p.1.all fun i => maskIn x.1.1.vars x.1.2 (x.2.scope.getD i.1 0) then
              mxXorRow x.1.1.vars.length
                (p.2.map fun i => x.1.1.vars.idxOf (x.2.scope.getD i.1 0))
            else mxXorRow x.1.1.vars.length [])
      (fun s => by
        cases s with
        | falsum => exact ComputableInPolyTime.const (encOut := XORSAT.Dense.encSystem) []
        | eq =>
          have hws := ComputableInPolyTime.cons' (hsingleAt 0)
            (ComputableInPolyTime.cons' (hsingleAt 1)
              (ComputableInPolyTime.const (encOut := encList encBits) []))
          have hr := hmkRow (ComputableInPolyTime.bitsXorWithInput hm_c hws)
            (ComputableInPolyTime.const false)
          exact ComputableInPolyTime.cons' hr
            (ComputableInPolyTime.const (encOut := XORSAT.Dense.encSystem) [])
        | rel k r =>
          cases k with
          | zero => exact ComputableInPolyTime.const (encOut := XORSAT.Dense.encSystem) []
          | succ k =>
            refine ComputableInPolyTime.mapConst (peq k r) fun p _ => ?_
            have hcond := computableInPolyTime_allConstMx p.1 fun i _ =>
              computableInPolyTime_maskInMx hvs_c hA_c (hget i.1)
            have hws : ComputableInPolyTime
                (fun x : (CSP (AtomSym L) ℕ × List Bool) × Constraint (AtomSym L) ℕ =>
                  (p.2.map fun i => x.1.1.vars.idxOf (x.2.scope.getD i.1 0)).map
                    (Cslib.BitString.listSingle x.1.1.vars.length))
                (encPair encFA encC) (encList encBits) := by
              have hmap := ComputableInPolyTime.mapConst p.2 fun i _ => hsingleAt i.1
              exact hmap.of_enc_eq fun x => by simp [List.map_map]
            have hrow := hmkRow (ComputableInPolyTime.bitsXorWithInput hm_c hws)
              (ComputableInPolyTime.const false)
            exact hcond.ite hrow hzeroRow)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hinact hdup) hcrows

private theorem computableInPolyTime_mxExtractSol [Finite (AtomSym L)]
    (enc : AtomSym L ↪ List Bool)
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1)))) :
    ComputableInPolyTime
      (fun p : (CSP (AtomSym L) ℕ × List Bool) × ℕ => mxExtractSol peq p.1.1 p.1.2 p.2)
      (encPair (encPair (encCSP enc encNat) encBits) encUnary) encBits := by
  let encF := encCSP enc encNat; let encFA := encPair encF encBits
  let encFAJ := encPair encFA encUnary
  have hvars := computableInPolyTime_cspVars enc
  have hsys_poly := computableInPolyTime_mxSys enc peq
  have hlen : ComputableInPolyTime (fun F : CSP (AtomSym L) ℕ => F.vars.length) encF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvars
  have hmkSingle : ∀ {γ : Type} {encIn : γ ↪ List Bool}
      {m j : γ → ℕ} {rh : γ → Bool},
      ComputableInPolyTime m encIn encUnary → ComputableInPolyTime j encIn encUnary →
      ComputableInPolyTime rh encIn encBool →
      ComputableInPolyTime (fun x => mxSingleRow (m x) (j x) (rh x))
        encIn XORSAT.Dense.encRow := fun hm hj hrh =>
    XORSAT.Dense.encRow_mk_polyTime (ComputableInPolyTime.bitsSingle.comp (hm.prod hj)) hrh
  have hFA := ComputableInPolyTime.fst encFA encUnary
  have hcnt := (hlen.comp (ComputableInPolyTime.fst encF encBits)).comp hFA
  have hinit : ComputableInPolyTime
      (fun _ : (CSP (AtomSym L) ℕ × List Bool) × ℕ => ([] : List Bool)) encFAJ encBits :=
    ComputableInPolyTime.const (encOut := encBits) []
  have hstep : ComputableInPolyTime
      (fun q : ((CSP (AtomSym L) ℕ × List Bool) × ℕ) × List Bool => mxExtractStep peq q.1 q.2)
      (encPair encFAJ encBits) encBits := by
    let encQ := encPair encFAJ encBits
    have hpar := ComputableInPolyTime.fst encFAJ encBits
    have hpref := ComputableInPolyTime.snd encFAJ encBits
    have hfa := hFA.comp hpar; have hj0 := (ComputableInPolyTime.snd encFA encUnary).comp hpar
    have hm := (hlen.comp (ComputableInPolyTime.fst encF encBits)).comp hfa
    have hsys := hsys_poly.comp hfa
    have hprefL : ComputableInPolyTime
        (fun q : ((CSP (AtomSym L) ℕ × List Bool) × ℕ) × List Bool => q.2)
        encQ (encList encBool) := (bits_encList_polyTime encBool).1.comp hpref
    have hprefLen : ComputableInPolyTime
        (fun q : ((CSP (AtomSym L) ℕ × List Bool) × ℕ) × List Bool => q.2.length)
        encQ encUnary := (ComputableInPolyTime.length_list encBool).comp hprefL
    have hprefZip : ComputableInPolyTime
        (fun q : ((CSP (AtomSym L) ℕ × List Bool) × ℕ) × List Bool => q.2.zipIdx)
        encQ (encList (encPair encBool encUnary)) :=
      (ComputableInPolyTime.zipIdx encBool).comp hprefL
    have hfix : ComputableInPolyTime
        (fun q : ((CSP (AtomSym L) ℕ × List Bool) × ℕ) × List Bool =>
          q.2.zipIdx.map fun pb => mxSingleRow q.1.1.1.vars.length pb.2 pb.1)
        encQ XORSAT.Dense.encSystem := by
      refine ComputableInPolyTime.mapWithInput hprefZip ?_
      have hbase := ComputableInPolyTime.fst encQ (encPair encBool encUnary)
      have hpb := ComputableInPolyTime.snd encQ (encPair encBool encUnary)
      exact hmkSingle (hm.comp hbase)
        ((ComputableInPolyTime.snd encBool encUnary).comp hpb)
        ((ComputableInPolyTime.fst encBool encUnary).comp hpb)
    have hr0 := hmkSingle hm hprefLen (ComputableInPolyTime.const false)
    have hrj := hmkSingle hm hj0 (ComputableInPolyTime.const true)
    have hallRows := ComputableInPolyTime.cons' hr0
      (ComputableInPolyTime.listAppend' hfix (ComputableInPolyTime.cons' hrj hsys))
    have hok0 := XORSAT.Dense.computableInPolyTime_decide.comp
      (XORSAT.Dense.encInput_mk_polyTime hm hallRows)
    have htail : ComputableInPolyTime
        (fun q : ((CSP (AtomSym L) ℕ × List Bool) × ℕ) × List Bool =>
          [!XORSAT.Dense.decide ⟨q.1.1.1.vars.length,
            mxSingleRow q.1.1.1.vars.length q.2.length false ::
              ((q.2.zipIdx.map fun pb => mxSingleRow q.1.1.1.vars.length pb.2 pb.1) ++
                mxSingleRow q.1.1.1.vars.length q.1.2 true :: mxSys peq q.1.1.1 q.1.1.2)⟩])
        encQ encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.cons' (ComputableInPolyTime.bool_not.comp hok0)
          (ComputableInPolyTime.const (encOut := encList encBool) []))
    exact ComputableInPolyTime.bitsAppend hpref htail
  exact ComputableInPolyTime.iterateWithInput_of_bounded_growth hcnt hinit hstep
    ⟨.const 1, fun _ pref => by simp [mxExtractStep]⟩

private theorem computableInPolyTime_mxDec [Finite (AtomSym L)] [L.Structure ℚ]
    (enc : AtomSym L ↪ List Bool)
    (peq : ∀ k, L.Relations (k + 1) → List (List (Fin (k + 1)) × List (Fin (k + 1)))) :
    ComputableInPolyTime (mxDec (L := L) peq) (encCSP enc encNat) encBool := by
  classical
  let encF := encCSP enc encNat; let encC := encConstraint enc encNat
  let encFA := encPair encF encBits; let encZ := encPair encNat encUnary
  have hvars := computableInPolyTime_cspVars enc
  have hlen : ComputableInPolyTime (fun F : CSP (AtomSym L) ℕ => F.vars.length) encF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvars
  have hcheckStatic : ComputableInPolyTime
      (fun F : CSP (AtomSym L) ℕ => F.all (mxCheckStatic (L := L))) encF encBool := by
    refine ComputableInPolyTime.allWithInput ComputableInPolyTime.id' ?_
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encF encC)
    refine (ComputableInPolyTime.finite_cases (output := encBool) htag
      (branch := fun (s : AtomSym L) (_ : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ) =>
        match s with
        | .falsum => false | .eq => true
        | .rel 0 r => decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ))
        | .rel (_ + 1) _ => true)
      (fun s => by
        cases s with
        | falsum => exact ComputableInPolyTime.const false
        | eq => exact ComputableInPolyTime.const true
        | rel k r =>
          cases k with
          | zero => exact ComputableInPolyTime.const _
          | succ k => exact ComputableInPolyTime.const true)).of_enc_eq fun x => by
            cases h : x.2.rel <;> simp [mxCheckStatic, h]
  have hsys_poly := computableInPolyTime_mxSys enc peq
  have hextract_poly := computableInPolyTime_mxExtractSol enc peq
  have hpeel_poly : ComputableInPolyTime
      (fun q : CSP (AtomSym L) ℕ × List Bool => mxPeelStep peq q.1 q.2) encFA encBits := by
    have hF := ComputableInPolyTime.fst encF encBits
    have hA := ComputableInPolyTime.snd encF encBits
    have hzip : ComputableInPolyTime (fun q : CSP (AtomSym L) ℕ × List Bool => q.1.vars.zipIdx)
        encFA (encList encZ) := (ComputableInPolyTime.zipIdx encNat).comp (hvars.comp hF)
    have hcands : ComputableInPolyTime
        (fun q : CSP (AtomSym L) ℕ × List Bool => q.1.vars.zipIdx.filter (mxCandOk peq q.1 q.2))
        encFA (encList encZ) := by
      refine ComputableInPolyTime.filterWithInput hzip ?_
      have hfa := ComputableInPolyTime.fst encFA encZ
      have hp := ComputableInPolyTime.snd encFA encZ
      have hp1 := (ComputableInPolyTime.fst encNat encUnary).comp hp
      have hp2 := (ComputableInPolyTime.snd encNat encUnary).comp hp
      have hF_fa := (ComputableInPolyTime.fst encF encBits).comp hfa
      have hA_fa := (ComputableInPolyTime.snd encF encBits).comp hfa; have hm := hlen.comp hF_fa
      have hrj := XORSAT.Dense.encRow_mk_polyTime
        (ComputableInPolyTime.bitsSingle.comp (hm.prod hp2)) (ComputableInPolyTime.const true)
      exact (computableInPolyTime_maskInMx (hvars.comp hF_fa) hA_fa hp1).bool_and'
        (XORSAT.Dense.computableInPolyTime_decide.comp
          (XORSAT.Dense.encInput_mk_polyTime hm
            (ComputableInPolyTime.cons' hrj (hsys_poly.comp hfa))))
    have hemp := (ComputableInPolyTime.listIsEmpty' encZ).comp hcands
    have hhd := ComputableInPolyTime.listHeadDWithInput hcands
      (ComputableInPolyTime.const (encOut := encZ) (0, 0))
    have hj0 := (ComputableInPolyTime.snd encNat encUnary).comp hhd
    have hsol := hextract_poly.comp (ComputableInPolyTime.id'.prod hj0)
    have hsub : ComputableInPolyTime
        (fun q : CSP (AtomSym L) ℕ × List Bool =>
          q.1.vars.map fun v => maskIn q.1.vars q.2 v &&
            !maskIn q.1.vars (mxExtractSol peq q.1 q.2
              (((q.1.vars.zipIdx.filter (mxCandOk peq q.1 q.2)).headD (0, 0)).2)) v)
        encFA encBits := by
      refine computableInPolyTime_bitsMapOfListMx (hvars.comp hF) ?_
      have hbase := ComputableInPolyTime.fst encFA encNat
      have hv := ComputableInPolyTime.snd encFA encNat; have hvs := hvars.comp (hF.comp hbase)
      exact (computableInPolyTime_maskInMx hvs (hA.comp hbase) hv).bool_and'
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_maskInMx hvs (hsol.comp hbase) hv))
    exact hemp.ite hA hsub
  have hinit_poly : ComputableInPolyTime (mxInitActive (L := L)) encF encBits :=
    computableInPolyTime_bitsMapOfListMx hvars
      (ComputableInPolyTime.const (encIn := encPair encF encNat) true)
  have hfinal_poly : ComputableInPolyTime
      (fun F : CSP (AtomSym L) ℕ => (mxPeelStep peq F)^[F.vars.length] (mxInitActive F))
      encF encBits :=
    ComputableInPolyTime.iterateWithInput_of_bounded_growth hlen hinit_poly hpeel_poly
      ⟨.mono .self (length_cspVars_le_length_encCSP enc), fun F A => by
        change (mxPeelStep peq F A).length ≤ A.length + F.vars.length
        dsimp only [mxPeelStep]; split_ifs
        · omega
        · simp only [List.length_map]; omega⟩
  exact ((CSP.computableInPolyTime_validArity enc atomArity).bool_and' hcheckStatic).bool_and'
    (ComputableInPolyTime.bool_not.comp (computableInPolyTime_bitsAnyIdMx hfinal_poly))

end OpMxAlgorithm

section OpMxTractable

/-- **Polynomial-time tractability for `opMx`-preserved temporal CSPs.**
If `(L, ℚ)` is a finite-signature temporal structure preserved by `opMx`, then
`StructureCSP L ℚ ∈ P (encCSP enc encNat)`. -/
theorem structureCSP_mem_P_of_opMx (L : Language.{0, 0}) [L.IsRelational] [Finite (AtomSym L)]
    [L.Structure ℚ] [htemp : IsTemporalStructure L] (enc : AtomSym L ↪ List Bool)
    (hmx : IsStructurePolymorphism L opMx) :
    StructureCSP L ℚ ∈ P (encCSP enc encNat) := by
  classical
  have hsub_ex : ∀ (k : ℕ) (r : L.Relations (k + 1)),
      ∃ W : ∀ (I : Finset (Fin (k + 1))), I.Nonempty → Submodule (ZMod 2) (I → ZMod 2),
        {x : Fin (k + 1) → ℚ | Structure.RelMap r x} =
          {t | ∀ (I : Finset (Fin (k + 1))) (hI : I.Nonempty),
            @minIndicator I _ hI.to_subtype (fun i => t i.1) ∈ W I hI} := fun k r =>
    (isPolymorphism_opMx_iff_chiZero_subspace _).mp
      ⟨htemp.definable_rel r, (isStructurePolymorphism_iff_forall_rel.mp hmx) r⟩
  choose WOf hWOf using hsub_ex
  let orthoSupports (k : ℕ) (r : L.Relations (k + 1)) (I : Finset (Fin (k + 1)))
      (hI : I.Nonempty) : List (List (Fin (k + 1))) :=
    (Finset.univ.filter fun a : I → ZMod 2 =>
      ∀ w ∈ WOf k r I hI, ∑ i : I, a i * w i = 0).toList.map fun a =>
      (I.attach.filter fun i => a i = 1).toList.map Subtype.val
  let parityEqsOf (k : ℕ) (r : L.Relations (k + 1)) :
      List (List (Fin (k + 1)) × List (Fin (k + 1))) :=
    (Finset.univ.filter fun I : Finset (Fin (k + 1)) => I.Nonempty).toList.flatMap fun I =>
      if hI : I.Nonempty then (orthoSupports k r I hI).map fun A => (I.toList, A) else []
  let checkStatic (c : Constraint (AtomSym L) ℕ) : Bool :=
    match c.rel with
    | .falsum => false
    | .eq => true
    | .rel 0 r => decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ))
    | .rel (_ + 1) _ => true
  let mkSingleRow (m j : ℕ) (rhs : Bool) : XORSAT.Dense.Row :=
    ⟨Cslib.BitString.listSingle m j, rhs⟩
  let mkXorRow (m : ℕ) (idxs : List ℕ) : XORSAT.Dense.Row :=
    ⟨Cslib.BitString.listXor m (idxs.map (Cslib.BitString.listSingle m)), false⟩
  let constraintRows (vs : List ℕ) (active : List Bool) (c : Constraint (AtomSym L) ℕ) :
      XORSAT.Dense.System :=
    let m := vs.length
    match c.rel with
    | .falsum => []
    | .eq => [mkXorRow m [vs.idxOf (c.scope.getD 0 0), vs.idxOf (c.scope.getD 1 0)] ]
    | .rel 0 _ => []
    | .rel (k + 1) r =>
      (parityEqsOf k r).map fun p =>
        if p.1.all fun i => maskIn vs active (c.scope.getD i.1 0) then
          mkXorRow m (p.2.map fun i => vs.idxOf (c.scope.getD i.1 0))
        else mkXorRow m []
  let mxSystem (F : CSP (AtomSym L) ℕ) (active : List Bool) : XORSAT.Dense.System :=
    let vs := F.vars
    let m := vs.length
    let inactiveRows := (vs.zipIdx.filter fun p => !maskIn vs active p.1).map fun p =>
      mkSingleRow m p.2 false
    let dupRows := vs.zipIdx.map fun p => mkXorRow m [p.2, vs.idxOf p.1]
    inactiveRows ++ dupRows ++ F.flatMap (constraintRows vs active)
  let extractStep (p : (CSP (AtomSym L) ℕ × List Bool) × ℕ) (pref : List Bool) : List Bool :=
    let F := p.1.1; let active := p.1.2; let j₀ := p.2
    let m := F.vars.length
    let sys := mxSystem F active
    let fixRows := pref.zipIdx.map fun pb => mkSingleRow m pb.2 pb.1
    let ok0 := XORSAT.Dense.decide
      ⟨m, mkSingleRow m pref.length false :: (fixRows ++ mkSingleRow m j₀ true :: sys)⟩
    pref ++ [!ok0]
  let extractSol (F : CSP (AtomSym L) ℕ) (active : List Bool) (j₀ : ℕ) : List Bool :=
    (extractStep ((F, active), j₀))^[F.vars.length] []
  let candOk (F : CSP (AtomSym L) ℕ) (active : List Bool) (p : ℕ × ℕ) : Bool :=
    maskIn F.vars active p.1 &&
      XORSAT.Dense.decide ⟨F.vars.length, mkSingleRow F.vars.length p.2 true :: mxSystem F active⟩
  let peelStep (F : CSP (AtomSym L) ℕ) (active : List Bool) : List Bool :=
    let cands := F.vars.zipIdx.filter (candOk F active)
    if cands.isEmpty then active
    else
      let j₀ := (cands.headD (0, 0)).2
      let sol := extractSol F active j₀
      F.vars.map fun v => maskIn F.vars active v && !maskIn F.vars sol v
  let initActive (F : CSP (AtomSym L) ℕ) : List Bool := F.vars.map fun _ => true
  let dec (F : CSP (AtomSym L) ℕ) : Bool :=
    CSP.validArity atomArity F && F.all checkStatic &&
      !((peelStep F)^[F.vars.length] (initActive F)).any id
  have hdec_poly : ComputableInPolyTime dec (encCSP enc encNat) encBool :=
    (computableInPolyTime_mxDec enc parityEqsOf).of_enc_eq fun F => by
      have hst : mxCheckStatic (L := L) = checkStatic := funext fun c => by
        cases h : c.rel with
        | falsum | eq => simp [mxCheckStatic, checkStatic, h]
        | rel k r =>
          cases k with
          | zero => simp [mxCheckStatic, checkStatic, h]
          | succ k => simp [mxCheckStatic, checkStatic, h]
      have hpeel : mxPeelStep parityEqsOf F = peelStep F := funext fun _ => rfl
      simp [mxDec, dec, hst, hpeel, mxInitActive, initActive]
  -- Correctness of `dec`.
  refine ⟨dec, hdec_poly, fun F => Iff.symm ?_⟩
  simp only [dec, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    CSP.validArity_eq_true_iff]
  let m := F.vars.length
  let A (t : ℕ) : List Bool := (peelStep F)^[t] (initActive F)
  have hA_map : ∀ t, ∃ P, A t = F.vars.map P := fun t => by
    induction t with
    | zero => exact ⟨fun _ => true, rfl⟩
    | succ t ih =>
      rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _]
      dsimp only [peelStep]; split_ifs
      · exact ih
      · exact ⟨_, rfl⟩
  have hsys_width : ∀ active, XORSAT.Dense.Width m (mxSystem F active) := by
    intro active r hr
    simp only [mxSystem, List.mem_append, List.mem_map, List.mem_flatMap] at hr
    rcases hr with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨c, _, hcr⟩
    · exact length_listSingle m _
    · exact Cslib.BitString.length_listXor m _
    · cases hrel : c.rel with
      | falsum => simp [constraintRows, hrel] at hcr
      | eq =>
        simp only [constraintRows, hrel, List.mem_singleton] at hcr
        subst hcr; exact Cslib.BitString.length_listXor m _
      | rel k rel =>
        cases k with
        | zero => simp [constraintRows, hrel] at hcr
        | succ k =>
          simp only [constraintRows, hrel, List.mem_map] at hcr
          obtain ⟨_, _, rfl⟩ := hcr
          split_ifs <;> exact Cslib.BitString.length_listXor m _
  -- Self-reduction correctness: if `mkSingleRow m j₀ true :: mxSystem F active` is satisfiable,
  -- then `extractSol F active j₀` is an actual solution of length `m` satisfying it.
  have hextract_ok : ∀ active j₀, j₀ < m →
      XORSAT.Dense.Satisfiable m (mkSingleRow m j₀ true :: mxSystem F active) →
      (extractSol F active j₀).length = m ∧
        XORSAT.Dense.Holds
          (mkSingleRow m j₀ true :: mxSystem F active) (extractSol F active j₀) := by
    intro active j₀ hj₀ hsat
    let sys := mxSystem F active
    let base := mkSingleRow m j₀ true :: sys
    have hbase_w : XORSAT.Dense.Width m base := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact length_listSingle m j₀
      · exact hsys_width active r hr'
    have hinv : ∀ t ≤ m,
        ((extractStep ((F, active), j₀))^[t] []).length = t ∧
        ∃ a : List Bool, a.length = m ∧ XORSAT.Dense.Holds base a ∧
          a.take t = (extractStep ((F, active), j₀))^[t] [] := by
      intro t
      induction t with
      | zero =>
        intro _
        obtain ⟨a, ha_len, ha_holds⟩ := hsat
        exact ⟨rfl, a, ha_len, ha_holds, by simp⟩
      | succ t ih =>
        intro ht
        obtain ⟨hlen_t, a, ha_len, ha_holds, htake⟩ := ih (by omega)
        let pref := (extractStep ((F, active), j₀))^[t] []
        have hpref_len : pref.length = t := hlen_t
        have hstep_eq :
            (extractStep ((F, active), j₀))^[t + 1] [] = extractStep ((F, active), j₀) pref :=
          Function.iterate_succ_apply' _ _ _
        rw [hstep_eq]
        dsimp only [extractStep]
        refine ⟨by simp [hpref_len], ?_⟩
        let fixRows := pref.zipIdx.map fun pb => mkSingleRow m pb.2 pb.1
        let q0 : XORSAT.Dense.Input :=
          ⟨m, mkSingleRow m pref.length false :: (fixRows ++ base)⟩
        have hfix_w : XORSAT.Dense.Width m fixRows := fun r hr => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact length_listSingle m _
        have hq0_w : XORSAT.Dense.Width m q0.rows := fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr1
          · exact length_listSingle m _
          · rcases List.mem_append.mp hr1 with h1 | h2
            · exact hfix_w r h1
            · exact hbase_w r h2
        have hfix_holds_iff : ∀ b : List Bool, b.length = m →
            (XORSAT.Dense.Holds fixRows b ↔ b.take t = pref) := by
          intro b hb_len
          have htake_len : (b.take t).length = pref.length := by
            rw [List.length_take, hb_len, hpref_len]; omega
          constructor
          · intro hfix_h
            apply List.ext_getElem htake_len
            intro i hi _
            have hi_pref : i < pref.length := htake_len ▸ hi
            have hi_m : i < m := by omega
            have hzip_mem : (pref[i]'hi_pref, i) ∈ pref.zipIdx :=
              (List.mem_zipIdx_iff_getElem? (l := pref)).mpr
                (by rw [List.getElem?_eq_getElem hi_pref])
            have hr := hfix_h _ (List.mem_map.mpr ⟨(pref[i]'hi_pref, i), hzip_mem, rfl⟩)
            dsimp only [mkSingleRow] at hr
            rw [dot_listSingle hi_m hb_len] at hr
            simpa [List.getElem_take] using hr
          · intro htake_b r hr
            obtain ⟨⟨val, idx⟩, hzip_mem, rfl⟩ := List.mem_map.mp hr
            have hget := (List.mem_zipIdx_iff_getElem? (l := pref)).mp hzip_mem
            have hidx_lt : idx < pref.length := by
              by_contra hge
              rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; simp at hget
            have hidx_m : idx < m := by omega
            have hval : pref[idx]'hidx_lt = val := by
              rw [List.getElem?_eq_getElem hidx_lt, Option.some.injEq] at hget; exact hget
            dsimp only [mkSingleRow]
            rw [dot_listSingle hidx_m hb_len]
            have h1 : (b.take t)[idx]'(htake_len.symm ▸ hidx_lt) = pref[idx]'hidx_lt := by
              simp [htake_b]
            simpa [List.getElem_take, hval] using h1
        cases hdec0 : XORSAT.Dense.decide q0 with
        | true =>
          obtain ⟨_, a0, ha0_len, ha0_holds⟩ := (XORSAT.Dense.decide_eq_true_iff q0).mp hdec0
          have ht_m : t < m := by omega
          have ha0_t : a0[t]'(ha0_len.symm ▸ ht_m) = false := by
            have hr := ha0_holds _ List.mem_cons_self
            dsimp only [mkSingleRow] at hr
            rwa [hpref_len, dot_listSingle ht_m ha0_len] at hr
          have ha0_fix : a0.take t = pref := (hfix_holds_iff a0 ha0_len).mp
            fun r hr => ha0_holds r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
          have ha0_base : XORSAT.Dense.Holds base a0 :=
            fun r hr => ha0_holds r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
          refine ⟨a0, ha0_len, ha0_base, ?_⟩
          rw [List.take_add_one, List.getElem?_eq_getElem (ha0_len.symm ▸ ht_m),
            Option.toList_some, ha0_fix, ha0_t]
          rfl
        | false =>
          have ht_m : t < m := by omega
          have ha_t : a[t]'(ha_len.symm ▸ ht_m) = true := by
            by_contra hne
            have hfalse : a[t]'(ha_len.symm ▸ ht_m) = false := Bool.eq_false_iff.mpr hne
            have hsat0 : XORSAT.Dense.Satisfiable m q0.rows := by
              refine ⟨a, ha_len, fun r hr => ?_⟩
              rcases List.mem_cons.mp hr with rfl | hr1
              · dsimp only [mkSingleRow]
                rwa [hpref_len, dot_listSingle ht_m ha_len]
              · rcases List.mem_append.mp hr1 with h1 | h2
                · exact (hfix_holds_iff a ha_len).mpr htake r h1
                · exact ha_holds r h2
            have htrue := (XORSAT.Dense.decide_eq_true_iff q0).mpr ⟨hq0_w, hsat0⟩
            exact Bool.false_ne_true (hdec0.symm.trans htrue)
          refine ⟨a, ha_len, ha_holds, ?_⟩
          rw [List.take_add_one, List.getElem?_eq_getElem (ha_len.symm ▸ ht_m),
            Option.toList_some, htake, ha_t]
          rfl
    obtain ⟨hlen, a, ha_len, ha_holds, htake⟩ := hinv m le_rfl
    have heq : extractSol F active j₀ = a := by
      have : a.take m = a := List.take_of_length_le ha_len.le
      exact htake.symm.trans this
    exact ⟨hlen, heq ▸ ha_holds⟩
  -- Helper: if `a` satisfies `dupRows`, then `a` agrees at all indices with `maskIn F.vars a`.
  have hsol_aligned : ∀ active (a : List Bool), (ha_len : a.length = m) →
      XORSAT.Dense.Holds (mxSystem F active) a →
      ∀ i (hi : i < m), a[i]'(ha_len.symm ▸ hi) = maskIn F.vars a (F.vars[i]'hi) := by
    intro active a ha_len ha_holds i hi
    have hzip_mem : (F.vars[i]'hi, i) ∈ F.vars.zipIdx :=
      (List.mem_zipIdx_iff_getElem? (l := F.vars)).mpr (by rw [List.getElem?_eq_getElem hi])
    have hr := ha_holds _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(F.vars[i]'hi, i), hzip_mem, rfl⟩)))
    have hidx_lt : F.vars.idxOf (F.vars[i]'hi) < m :=
      List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
    dsimp only [mkXorRow] at hr
    rw [dot_listXor _ (fun w hw => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact length_listSingle m _)] at hr
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hr
    rw [dot_listSingle (m := m) hi ha_len, dot_listSingle (m := m) hidx_lt ha_len] at hr
    have hmask :
        maskIn F.vars a (F.vars[i]'hi) =
          a[F.vars.idxOf (F.vars[i]'hi)]'(ha_len.symm ▸ hidx_lt) :=
      maskIn_eq_getElem (ha_len.symm ▸ hidx_lt)
    rw [hmask]
    cases ha1 : a[i]'(ha_len.symm ▸ hi) <;>
      cases ha2 : a[F.vars.idxOf (F.vars[i]'hi)]'(ha_len.symm ▸ hidx_lt) <;> simp_all
  -- Helper: orthogonality to `orthoSupports` characterizes membership in `WOf k r I hI`.
  have hmem_W_iff_parity : ∀ (k : ℕ) (r : L.Relations (k + 1)) (I : Finset (Fin (k + 1)))
      (hI : I.Nonempty) (f : Fin (k + 1) → Bool),
      (fun i : I => boolToZMod2 (f i.1)) ∈ WOf k r I hI ↔
        ∀ A ∈ orthoSupports k r I hI, (A.map f).foldl Bool.xor false = false := by
    intro k r I hI f
    have hdot_eq : ∀ a : I → ZMod 2,
        ((((I.attach.filter fun i => a i = 1).toList).map
          (fun i : I => boolToZMod2 (f i.1)))).sum = ∑ i : I, a i * boolToZMod2 (f i.1) := by
      intro a
      have hsum : ((((I.attach.filter fun i => a i = 1).toList).map
          (fun i : I => boolToZMod2 (f i.1)))).sum =
          ∑ i ∈ I.attach.filter fun i => a i = 1, boolToZMod2 (f i.1) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => a i = 1)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : I => ¬a i = 1),
          a i * boolToZMod2 (f i.1) = 0 := Finset.sum_eq_zero fun i hi => by
        have hne1 : a i ≠ 1 := (Finset.mem_filter.mp hi).2
        have ha0 : a i = 0 := by
          generalize hv : a i = v at hne1 ⊢
          fin_cases v
          · rfl
          · exact absurd rfl hne1
        simp [ha0]
      rw [hzero, add_zero, show (Finset.univ : Finset I).filter (fun i : I => a i = 1) =
        I.attach.filter (fun i => a i = 1) by ext i; simp]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    rw [mem_submodule_zmod2_iff_ortho]
    constructor
    · intro hortho A hA
      obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hA
      have ha_ortho := (Finset.mem_filter.mp (Finset.mem_toList.mp ha_mem)).2
      rw [foldl_xor_eq_false_iff_zmod2_sum, List.map_map, List.map_map]
      exact (hdot_eq a).trans (hortho a ha_ortho)
    · intro hall a ha_ortho
      have hxor := hall _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ortho⟩), rfl⟩)
      rw [foldl_xor_eq_false_iff_zmod2_sum, List.map_map, List.map_map] at hxor
      exact (hdot_eq a).symm.trans hxor
  constructor
  · rintro ⟨⟨hWF, hstat⟩, hdone⟩
    refine ⟨hWF, ?_⟩
    have hm_false : ∀ v ∈ F.vars, maskIn F.vars (A m) v = false := by
      intro v hv
      obtain ⟨P, hP⟩ := hA_map m
      by_contra hne
      have hany : (A m).any id = true := by
        rw [hP, any_id_eq_true_iff_maskSet_nonempty]
        exact ⟨v, mem_maskSet_iff.mpr ⟨hv, hP ▸ Bool.eq_true_of_not_eq_false hne⟩⟩
      exact Bool.false_ne_true (hdone.symm.trans hany)
    obtain ⟨rk, hrk_spec, hrk_lt⟩ := exists_peel_rank A
      (fun v hv => maskIn_map (fun _ => true) hv)
      (fun t v hv h => by
        rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _] at h
        dsimp only [peelStep] at h
        split_ifs at h
        · exact h
        · rw [maskIn_map _ hv, Bool.and_eq_true] at h; exact h.1)
      hm_false
    refine ⟨fun v => (rk v : ℚ), fun c hc => ?_⟩
    have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars := fun i hi =>
      List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
    have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi := fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    -- At any round `t` where some variable leaves `A t`, `sol_t` is a genuine solution of
    -- `mxSystem F (A t)` and `rk w = t ↔ maskIn F.vars sol_t w = true` for `w ∈ F.vars`.
    have hround_sol : ∀ t, (∃ v ∈ F.vars, rk v = t) →
        ∃ sol : List Bool, sol.length = m ∧ XORSAT.Dense.Holds (mxSystem F (A t)) sol ∧
          ∀ w ∈ F.vars, maskIn F.vars sol w = true ↔ rk w = t := by
      intro t ⟨v, hv, hrv⟩
      subst hrv
      obtain ⟨_, hAt, hAt1⟩ := hrk_spec v hv
      have hAt1' := hAt1
      rw [show A (rk v + 1) = peelStep F (A (rk v)) from
        Function.iterate_succ_apply' _ _ _] at hAt1'
      dsimp only [peelStep] at hAt1'
      have hne_cands : (F.vars.zipIdx.filter (candOk F (A (rk v)))).isEmpty = false := by
        by_contra h
        have ht : (F.vars.zipIdx.filter (candOk F (A (rk v)))).isEmpty = true :=
          Bool.eq_true_of_not_eq_false h
        simp only [ht, ↓reduceIte] at hAt1'
        exact Bool.false_ne_true (hAt1'.symm.trans hAt)
      have hhead_mem : (F.vars.zipIdx.filter (candOk F (A (rk v)))).headD (0, 0) ∈
          F.vars.zipIdx.filter (candOk F (A (rk v))) := by
        cases hcs : F.vars.zipIdx.filter (candOk F (A (rk v))) with
        | nil => simp [hcs] at hne_cands
        | cons _ _ => simp
      obtain ⟨hhead_zip, hhead_ok⟩ := List.mem_filter.mp hhead_mem
      let j₀ := ((F.vars.zipIdx.filter (candOk F (A (rk v)))).headD (0, 0)).2
      have hj₀_lt : j₀ < m := by
        have hget := (List.mem_zipIdx_iff_getElem? (l := F.vars)).mp hhead_zip
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; simp at hget
      simp only [candOk, Bool.and_eq_true] at hhead_ok
      have hsat_j0 := ((XORSAT.Dense.decide_eq_true_iff _).mp hhead_ok.2).2
      obtain ⟨hsol_len, hsol_holds⟩ := hextract_ok (A (rk v)) j₀ hj₀_lt hsat_j0
      let sol := extractSol F (A (rk v)) j₀
      have hsys_holds : XORSAT.Dense.Holds (mxSystem F (A (rk v))) sol :=
        fun r hr => hsol_holds r (List.mem_cons_of_mem _ hr)
      refine ⟨sol, hsol_len, hsys_holds, fun w hw => ?_⟩
      constructor
      · intro hSw
        have hAw : maskIn F.vars (A (rk v)) w = true := by
          by_contra hnotA
          have hAf : maskIn F.vars (A (rk v)) w = false := Bool.eq_false_iff.mpr hnotA
          have hidx_lt : F.vars.idxOf w < m := List.idxOf_lt_length_iff.mpr hw
          have hzip_w : (w, F.vars.idxOf w) ∈ F.vars.zipIdx :=
            (List.mem_zipIdx_iff_getElem? (l := F.vars)).mpr
              (by rw [List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf hidx_lt])
          have hfilt_w : (w, F.vars.idxOf w) ∈
              F.vars.zipIdx.filter fun p => !maskIn F.vars (A (rk v)) p.1 :=
            List.mem_filter.mpr ⟨hzip_w, by simp [hAf]⟩
          have hr := hsys_holds _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨(w, F.vars.idxOf w), hfilt_w, rfl⟩)))
          dsimp only [mkSingleRow] at hr
          rw [dot_listSingle hidx_lt hsol_len] at hr
          have hSw' : sol[F.vars.idxOf w]'(hsol_len.symm ▸ hidx_lt) = true := by
            rwa [maskIn_eq_getElem (hsol_len.symm ▸ hidx_lt)] at hSw
          exact Bool.false_ne_true (hr.symm.trans hSw')
        have hnotlt : ¬(rk w < rk v) := fun hlt =>
          Bool.false_ne_true (((hrk_lt (rk v) w hw).mp hlt).symm.trans hAw)
        have hAw1 : maskIn F.vars (A (rk v + 1)) w = false := by
          rw [show A (rk v + 1) = peelStep F (A (rk v)) from Function.iterate_succ_apply' _ _ _]
          dsimp only [peelStep]
          simp only [hne_cands, Bool.false_eq_true, ↓reduceIte, maskIn_map _ hw]
          change (maskIn F.vars (A (rk v)) w && !maskIn F.vars sol w) = false
          simp [hSw]
        have hlt1 : rk w < rk v + 1 := (hrk_lt (rk v + 1) w hw).mpr hAw1
        omega
      · intro hrw
        obtain ⟨_, hAw, hAw1⟩ := hrk_spec w hw
        rw [hrw] at hAw hAw1
        rw [show A (rk v + 1) = peelStep F (A (rk v)) from
          Function.iterate_succ_apply' _ _ _] at hAw1
        dsimp only [peelStep] at hAw1
        simp only [hne_cands, Bool.false_eq_true, ↓reduceIte, maskIn_map _ hw, hAw, Bool.true_and,
          Bool.not_eq_false'] at hAw1
        exact hAw1
    cases hr : c.rel with
    | falsum =>
      have hst := hstat c hc; simp [checkStatic, hr] at hst
    | eq =>
      have hlen : c.scope.length = 2 := by simpa [hr] using hWF c hc
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      have hv0 := hsc_mem 0 h0
      have hv1 := hsc_mem 1 h1
      rw [constraintHolds_of_rel_eq hr]
      refine ⟨hlen, ?_⟩
      obtain ⟨sol, hsol_len, hsol_holds, hsol_iff⟩ := hround_sol (rk (c.scope[0]'h0)) ⟨_, hv0, rfl⟩
      have hrow_mem : mkXorRow m [F.vars.idxOf (c.scope.getD 0 0),
          F.vars.idxOf (c.scope.getD 1 0)] ∈ mxSystem F (A (rk (c.scope[0]'h0))) :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp [constraintRows, hr, m]⟩)
      have hdot := hsol_holds _ hrow_mem
      dsimp only [mkXorRow] at hdot
      rw [dot_listXor _ (fun w hw => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact length_listSingle m _)] at hdot
      have hi0 : F.vars.idxOf (c.scope[0]'h0) < m := List.idxOf_lt_length_iff.mpr hv0
      have hi1 : F.vars.idxOf (c.scope[1]'h1) < m := List.idxOf_lt_length_iff.mpr hv1
      simp only [hgetD 0 h0, hgetD 1 h1, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil, Bool.false_xor, dot_listSingle hi0 hsol_len,
        dot_listSingle hi1 hsol_len] at hdot
      have hS0 : sol[F.vars.idxOf (c.scope[0]'h0)]'(hsol_len.symm ▸ hi0) = true := by
        have hm0 := (hsol_iff _ hv0).mpr rfl
        rwa [maskIn_eq_getElem (hsol_len.symm ▸ hi0)] at hm0
      have hS1 : sol[F.vars.idxOf (c.scope[1]'h1)]'(hsol_len.symm ▸ hi1) = true := by
        rw [hS0] at hdot
        cases h1' : sol[F.vars.idxOf (c.scope[1]'h1)]'(hsol_len.symm ▸ hi1) <;> simp_all
      have hm1 : maskIn F.vars sol (c.scope[1]'h1) = true := by
        rwa [maskIn_eq_getElem (hsol_len.symm ▸ hi1)]
      exact congrArg Nat.cast ((hsol_iff _ hv1).mp hm1).symm
    | rel k r =>
      have hlen : c.scope.length = k := by simpa [hr] using hWF c hc
      rw [constraintHolds_of_rel_rel hr]
      refine ⟨hlen, ?_⟩
      cases k with
      | zero =>
        have hst := hstat c hc
        simp only [checkStatic, hr, decide_eq_true_eq] at hst
        have heq : (fun i : Fin 0 => (rk (c.scope[i.1]'(hlen.symm ▸ i.2)) : ℚ)) = Fin.elim0 := by
          ext i; exact Fin.elim0 i
        exact heq ▸ hst
      | succ k =>
        change (fun i : Fin (k + 1) => (rk (c.scope[i.1]'(hlen.symm ▸ i.2)) : ℚ)) ∈
          {x | Structure.RelMap r x}
        rw [hWOf k r]
        intro I hI
        let _ : Nonempty I := hI.to_subtype
        let tI (i : I) : ℚ := (rk (c.scope[i.1.1]'(hlen.symm ▸ i.1.2)) : ℚ)
        obtain ⟨i₀, hi₀⟩ := exists_eq_minVal tI
        let t₀ := rk (c.scope[i₀.1.1]'(hlen.symm ▸ i₀.1.2))
        obtain ⟨sol, hsol_len, hsol_holds, hsol_iff⟩ :=
          hround_sol t₀ ⟨_, hsc_mem i₀.1.1 (hlen.symm ▸ i₀.1.2), rfl⟩
        have hI_active : ∀ i ∈ I, maskIn F.vars (A t₀) (c.scope[i.1]'(hlen.symm ▸ i.2)) = true := by
          intro i hi
          have hle : (t₀ : ℚ) ≤ (rk (c.scope[i.1]'(hlen.symm ▸ i.2)) : ℚ) := by
            have := minVal_le tI ⟨i, hi⟩
            simpa [tI, t₀, ← hi₀] using this
          have hle' : t₀ ≤ rk (c.scope[i.1]'(hlen.symm ▸ i.2)) := by exact_mod_cast hle
          by_contra hnot
          have hlt := (hrk_lt t₀ _ (hsc_mem i.1 (hlen.symm ▸ i.2))).mpr (Bool.eq_false_iff.mpr hnot)
          omega
        have hchi_eq : minIndicator tI =
            fun i : I => boolToZMod2 (maskIn F.vars sol (c.scope[i.1.1]'(hlen.symm ▸ i.1.2))) := by
          ext i
          rw [minIndicator_eq_ite]
          dsimp only [boolToZMod2]
          have hiff : tI i = minVal tI ↔
              maskIn F.vars sol (c.scope[i.1.1]'(hlen.symm ▸ i.1.2)) = true := by
            rw [← hi₀, hsol_iff _ (hsc_mem i.1.1 (hlen.symm ▸ i.1.2))]
            change (rk (c.scope[i.1.1]'(hlen.symm ▸ i.1.2)) : ℚ) = (t₀ : ℚ) ↔ _
            exact Nat.cast_inj
          by_cases h : tI i = minVal tI
          · simp [h, hiff.mp h]
          · have hf : maskIn F.vars sol (c.scope[i.1.1]'(hlen.symm ▸ i.1.2)) = false :=
              Bool.eq_false_iff.mpr (mt hiff.mpr h)
            simp [h, hf]
        rw [hchi_eq,
          hmem_W_iff_parity k r I hI (fun j : Fin (k + 1) =>
            maskIn F.vars sol (c.scope[j.1]'(hlen.symm ▸ j.2)))]
        intro A_eq hA_eq
        have hp_mem : (I.toList, A_eq) ∈ parityEqsOf k r := by
          refine List.mem_flatMap.mpr ⟨I, Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩), ?_⟩
          simp only [hI, ↓reduceDIte, List.mem_map]
          exact ⟨A_eq, hA_eq, rfl⟩
        have hcond_true : (I.toList.all fun i =>
            maskIn F.vars (A t₀) (c.scope.getD i.1 0)) = true := by
          rw [List.all_eq_true]
          intro i hi
          rw [hgetD i.1 (hlen.symm ▸ i.2)]
          exact hI_active i (Finset.mem_toList.mp hi)
        have hrow_mem : mkXorRow m (A_eq.map fun i => F.vars.idxOf (c.scope.getD i.1 0)) ∈
            mxSystem F (A t₀) := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
          simp only [constraintRows, hr, List.mem_map]
          exact ⟨(I.toList, A_eq), hp_mem, by simp only [hcond_true, ↓reduceIte]; rfl⟩
        have hdot := hsol_holds _ hrow_mem
        dsimp only [mkXorRow] at hdot
        rw [dot_listXor _ (fun w hw => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact length_listSingle m _)] at hdot
        have hmap_eq : ((A_eq.map fun i => F.vars.idxOf (c.scope.getD i.1 0)).map
            (Cslib.BitString.listSingle m)).map (fun w => XORSAT.Dense.dot w sol) =
            A_eq.map (fun i => maskIn F.vars sol (c.scope[i.1]'(hlen.symm ▸ i.2))) := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun i _ => ?_
          have hvi : c.scope[i.1]'(hlen.symm ▸ i.2) ∈ F.vars := hsc_mem i.1 (hlen.symm ▸ i.2)
          have hidx_lt : F.vars.idxOf (c.scope[i.1]'(hlen.symm ▸ i.2)) < m :=
            List.idxOf_lt_length_iff.mpr hvi
          simp only [Function.comp_def, hgetD i.1 (hlen.symm ▸ i.2)]
          rw [dot_listSingle hidx_lt hsol_len, maskIn_eq_getElem (hsol_len.symm ▸ hidx_lt)]
        rwa [hmap_eq] at hdot
  · rintro ⟨hWF, σ, hσ⟩
    refine ⟨⟨hWF, fun c hc => ?_⟩, ?_⟩
    · have hsat := hσ c hc
      cases hr : c.rel with
      | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
      | eq => simp [checkStatic, hr]
      | rel k r =>
        cases k with
        | zero =>
          obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
          have heq : (fun i : Fin 0 => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) = Fin.elim0 := by
            ext i; exact Fin.elim0 i
          simp only [checkStatic, hr, decide_eq_true_eq]
          exact heq ▸ hrel
        | succ k => simp [checkStatic, hr]
    · -- Completeness: invariant that `.eq`-related variables stay synchronized in `A t`, and for
      -- every nonempty `A t`, the indicator of `argmin_{A t}(σ)` solves `mxSystem F (A t)`.
      have hsync : ∀ t, ∀ c ∈ F, c.rel = .eq → ∀ (hlen : c.scope.length = 2),
          maskIn F.vars (A t) (c.scope[0]'(by omega)) =
            maskIn F.vars (A t) (c.scope[1]'(by omega)) := by
        intro t
        induction t with
        | zero =>
          intro c hc _ hlen
          have h0 : 0 < c.scope.length := by omega
          have h1 : 1 < c.scope.length := by omega
          simp only [A, Function.iterate_zero, id_eq, initActive]
          rw [maskIn_map (vs := F.vars) (fun _ => true)
              (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h0⟩),
            maskIn_map (vs := F.vars) (fun _ => true)
              (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h1⟩)]
        | succ t ih =>
          intro c hc hr hlen
          have h0 : 0 < c.scope.length := by omega
          have h1 : 1 < c.scope.length := by omega
          have hv0 : c.scope[0]'h0 ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h0⟩
          have hv1 : c.scope[1]'h1 ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h1⟩
          have hih := ih c hc hr hlen
          rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _]
          dsimp only [peelStep]
          split_ifs with hemp
          · exact hih
          · rw [maskIn_map _ hv0, maskIn_map _ hv1, hih]
            have hhead_mem : (F.vars.zipIdx.filter (candOk F (A t))).headD (0, 0) ∈
                F.vars.zipIdx.filter (candOk F (A t)) := by
              cases hcs : F.vars.zipIdx.filter (candOk F (A t)) with
              | nil => simp [hcs] at hemp
              | cons _ _ => simp
            obtain ⟨hhead_zip, hhead_ok⟩ := List.mem_filter.mp hhead_mem
            let j₀ := ((F.vars.zipIdx.filter (candOk F (A t))).headD (0, 0)).2
            have hj₀_lt : j₀ < m := by
              have hget := (List.mem_zipIdx_iff_getElem? (l := F.vars)).mp hhead_zip
              by_contra hge
              rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; simp at hget
            simp only [candOk, Bool.and_eq_true] at hhead_ok
            have hsat_j0 := ((XORSAT.Dense.decide_eq_true_iff _).mp hhead_ok.2).2
            obtain ⟨hsol_len, hsol_holds⟩ := hextract_ok (A t) j₀ hj₀_lt hsat_j0
            let sol := extractSol F (A t) j₀
            change sol.length = m at hsol_len
            change XORSAT.Dense.Holds _ sol at hsol_holds
            have hgetD0 : c.scope.getD 0 0 = c.scope[0]'h0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]
            have hgetD1 : c.scope.getD 1 0 = c.scope[1]'h1 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
            have hrow := hsol_holds _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨c, hc, by
                change mkXorRow m [F.vars.idxOf (c.scope.getD 0 0),
                  F.vars.idxOf (c.scope.getD 1 0)] ∈ constraintRows F.vars (A t) c
                simp only [constraintRows, hr, List.mem_singleton]; rfl⟩)))
            dsimp only [mkXorRow] at hrow
            rw [dot_listXor _ (fun w hw => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact length_listSingle m _)] at hrow
            have hi0 : F.vars.idxOf (c.scope[0]'h0) < m := List.idxOf_lt_length_iff.mpr hv0
            have hi1 : F.vars.idxOf (c.scope[1]'h1) < m := List.idxOf_lt_length_iff.mpr hv1
            simp only [hgetD0, hgetD1, List.map_cons, List.map_nil, List.foldl_cons,
              List.foldl_nil, Bool.false_xor] at hrow
            rw [dot_listSingle (m := m) hi0 hsol_len, dot_listSingle (m := m) hi1 hsol_len] at hrow
            have hseq : maskIn F.vars sol (c.scope[0]'h0) = maskIn F.vars sol (c.scope[1]'h1) := by
              rw [maskIn_eq_getElem (hsol_len.symm ▸ hi0), maskIn_eq_getElem (hsol_len.symm ▸ hi1)]
              cases h1' : sol[F.vars.idxOf (c.scope[0]'h0)]'(hsol_len.symm ▸ hi0) <;>
                cases h2' : sol[F.vars.idxOf (c.scope[1]'h1)]'(hsol_len.symm ▸ hi1) <;> simp_all
            rw [hseq]
      have hcard_dec : ∀ t, (maskSet F.vars (A t)).card + t ≤ m ∨ maskSet F.vars (A t) = ∅ := by
        intro t
        induction t with
        | zero => left; simpa [m] using maskSet_card_le F.vars (A 0)
        | succ t ih =>
          have hsub : maskSet F.vars (A (t + 1)) ⊆ maskSet F.vars (A t) := fun v hv => by
            rw [mem_maskSet_iff] at hv ⊢
            have h2 := hv.2
            rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _] at h2
            dsimp only [peelStep] at h2
            split_ifs at h2
            · exact ⟨hv.1, h2⟩
            · rw [maskIn_map _ hv.1, Bool.and_eq_true] at h2; exact ⟨hv.1, h2.1⟩
          rcases ih with hle | hemp
          · by_cases hne : (maskSet F.vars (A t)).Nonempty
            · obtain ⟨v₀, hv₀, hmin_v₀⟩ := Finset.exists_min_image (maskSet F.vars (A t)) σ hne
              let aMin : List Bool := F.vars.map fun v =>
                maskIn F.vars (A t) v && decide (σ v = σ v₀)
              have haMin_len : aMin.length = m := List.length_map _
              have haMin_get : ∀ j (hj : j < m),
                  aMin[j]'(haMin_len.symm ▸ hj) =
                    (maskIn F.vars (A t) (F.vars[j]'hj) && decide (σ (F.vars[j]'hj) = σ v₀)) :=
                fun j hj => by simp [aMin]
              have haMin_holds : XORSAT.Dense.Holds (mxSystem F (A t)) aMin := by
                have hzip_elem : ∀ {v j}, (v, j) ∈ F.vars.zipIdx →
                    ∃ hj : j < m, F.vars[j]'hj = v := fun {v j} hzip => by
                  have hget := (List.mem_zipIdx_iff_getElem? (l := F.vars)).mp hzip
                  have hj : j < m := by
                    by_contra hge
                    rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; simp at hget
                  exact ⟨hj, by
                    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hget; exact hget⟩
                intro r hr
                simp only [mxSystem, List.mem_append, List.mem_map, List.mem_flatMap] at hr
                rcases hr with (⟨⟨v, j⟩, hfilt, rfl⟩ | ⟨⟨v, j⟩, hzip, rfl⟩) | ⟨c, hc, hcr⟩
                · obtain ⟨hzip, hnotA⟩ := List.mem_filter.mp hfilt
                  obtain ⟨hj, hvj⟩ := hzip_elem hzip
                  dsimp only [mkSingleRow]
                  rw [dot_listSingle hj haMin_len, haMin_get j hj, hvj]
                  simp only [Bool.not_eq_true'] at hnotA; simp [hnotA]
                · obtain ⟨hj, hvj⟩ := hzip_elem hzip
                  have hidx_lt : F.vars.idxOf v < m :=
                    List.idxOf_lt_length_iff.mpr (hvj ▸ List.getElem_mem hj)
                  dsimp only [mkXorRow]
                  rw [dot_listXor _ (fun w hw => by
                    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact length_listSingle m _)]
                  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
                    Bool.false_xor]
                  rw [dot_listSingle (m := m) hj haMin_len,
                    dot_listSingle (m := m) hidx_lt haMin_len,
                    haMin_get j hj, haMin_get (F.vars.idxOf v) hidx_lt, hvj,
                    List.getElem_idxOf hidx_lt, Bool.xor_self]
                · have hsat := hσ c hc
                  have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi :=
                    fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
                  have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars :=
                    fun i hi => List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
                  cases hrel : c.rel with
                  | falsum => simp [constraintRows, hrel] at hcr
                  | eq =>
                    obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hrel).mp hsat
                    have h0 : 0 < c.scope.length := by omega
                    have h1 : 1 < c.scope.length := by omega
                    simp only [constraintRows, hrel, List.mem_singleton] at hcr
                    subst hcr
                    have hi0 : F.vars.idxOf (c.scope[0]'h0) < m :=
                      List.idxOf_lt_length_iff.mpr (hsc_mem 0 h0)
                    have hi1 : F.vars.idxOf (c.scope[1]'h1) < m :=
                      List.idxOf_lt_length_iff.mpr (hsc_mem 1 h1)
                    dsimp only [mkXorRow]
                    rw [dot_listXor _ (fun w hw => by
                      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact length_listSingle m _)]
                    simp only [hgetD 0 h0, hgetD 1 h1, List.map_cons, List.map_nil,
                      List.foldl_cons, List.foldl_nil, Bool.false_xor]
                    rw [dot_listSingle (m := m) hi0 haMin_len,
                      dot_listSingle (m := m) hi1 haMin_len,
                      haMin_get _ hi0, haMin_get _ hi1, List.getElem_idxOf hi0,
                      List.getElem_idxOf hi1, heq, hsync t c hc hrel hlen, Bool.xor_self]
                  | rel k rel =>
                    cases k with
                    | zero => simp [constraintRows, hrel] at hcr
                    | succ k =>
                      obtain ⟨hlen, hrel_sat⟩ := (constraintHolds_of_rel_rel hrel).mp hsat
                      simp only [constraintRows, hrel, List.mem_map] at hcr
                      obtain ⟨⟨I_list, A_eq⟩, hp_mem, rfl⟩ := hcr
                      split_ifs with hcond
                      · simp only [parityEqsOf, List.mem_flatMap] at hp_mem
                        obtain ⟨I, hI_mem, hIA⟩ := hp_mem
                        have hI : I.Nonempty :=
                          (Finset.mem_filter.mp (Finset.mem_toList.mp hI_mem)).2
                        simp only [hI, ↓reduceDIte, List.mem_map] at hIA
                        obtain ⟨A', hA'_mem, hpair⟩ := hIA
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                        rw [dot_listXor _ (fun w hw => by
                          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact length_listSingle m _)]
                        have hmap_eq : ((A'.map fun i => F.vars.idxOf (c.scope.getD i.1 0)).map
                            (Cslib.BitString.listSingle m)).map (fun w => XORSAT.Dense.dot w aMin) =
                            A'.map (fun i => maskIn F.vars (A t) (c.scope[i.1]'(hlen.symm ▸ i.2)) &&
                              decide (σ (c.scope[i.1]'(hlen.symm ▸ i.2)) = σ v₀)) := by
                          rw [List.map_map, List.map_map]
                          refine List.map_congr_left fun i _ => ?_
                          have hi_lt : F.vars.idxOf (c.scope[i.1]'(hlen.symm ▸ i.2)) < m :=
                            List.idxOf_lt_length_iff.mpr (hsc_mem i.1 (hlen.symm ▸ i.2))
                          simp only [Function.comp_def, hgetD i.1 (hlen.symm ▸ i.2),
                            dot_listSingle hi_lt haMin_len, haMin_get _ hi_lt,
                            List.getElem_idxOf hi_lt]
                        rw [hmap_eq]
                        have hI_act : ∀ i ∈ I,
                            maskIn F.vars (A t) (c.scope[i.1]'(hlen.symm ▸ i.2)) = true := by
                          intro i hi
                          have h1 := List.all_eq_true.mp hcond i (Finset.mem_toList.mpr hi)
                          rwa [hgetD i.1 (hlen.symm ▸ i.2)] at h1
                        by_cases hhit : ∃ i ∈ I, σ (c.scope[i.1]'(hlen.symm ▸ i.2)) = σ v₀
                        · let _ : Nonempty I := hI.to_subtype
                          let tI : I → ℚ := fun i => σ (c.scope[i.1.1]'(hlen.symm ▸ i.1.2))
                          have hmin_eq : minVal tI = σ v₀ := by
                            apply le_antisymm
                            · obtain ⟨i1, hi1, hσ1⟩ := hhit
                              exact (minVal_le tI ⟨i1, hi1⟩).trans hσ1.le
                            · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ => ?_
                              exact hmin_v₀ _ (mem_maskSet_iff.mpr
                                ⟨hsc_mem i.1.1 (hlen.symm ▸ i.1.2), hI_act i.1 i.2⟩)
                          have hW_mem : minIndicator tI ∈ WOf k rel I hI := by
                            have h1 : (fun i : Fin (k + 1) => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) ∈
                                {x | Structure.RelMap rel x} := hrel_sat
                            rw [hWOf k rel] at h1
                            exact h1 I hI
                          have hchi_eq : minIndicator tI =
                              fun i : I => boolToZMod2
                                (maskIn F.vars (A t) (c.scope[i.1.1]'(hlen.symm ▸ i.1.2)) &&
                                  decide (σ (c.scope[i.1.1]'(hlen.symm ▸ i.1.2)) = σ v₀)) := by
                            ext i
                            rw [minIndicator_eq_ite, hmin_eq, hI_act i.1 i.2, Bool.true_and]
                            dsimp only [tI, boolToZMod2]
                            by_cases he : σ (c.scope[i.1.1]'(hlen.symm ▸ i.1.2)) = σ v₀ <;>
                              simp [he]
                          rw [hchi_eq,
                            hmem_W_iff_parity k rel I hI (fun j : Fin (k + 1) =>
                              maskIn F.vars (A t) (c.scope[j.1]'(hlen.symm ▸ j.2)) &&
                                decide (σ (c.scope[j.1]'(hlen.symm ▸ j.2)) = σ v₀))] at hW_mem
                          exact hW_mem A' hA'_mem
                        · push Not at hhit
                          have hall_false : ∀ i ∈ A',
                              (maskIn F.vars (A t) (c.scope[i.1]'(hlen.symm ▸ i.2)) &&
                                decide (σ (c.scope[i.1]'(hlen.symm ▸ i.2)) = σ v₀)) = false := by
                            intro i hi
                            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA'_mem
                            obtain ⟨⟨j, hjI⟩, _, rfl⟩ := List.mem_map.mp hi
                            simp [hhit j hjI]
                          have hzeros : A'.map (fun i =>
                              maskIn F.vars (A t) (c.scope[i.1]'(hlen.symm ▸ i.2)) &&
                                decide (σ (c.scope[i.1]'(hlen.symm ▸ i.2)) = σ v₀)) =
                              List.replicate A'.length false := by
                            apply List.ext_getElem (by simp)
                            intro j hj _
                            simp [hall_false _ (List.getElem_mem (by simpa using hj))]
                          rw [hzeros]
                          clear hzeros hall_false hmap_eq hhit
                          induction A'.length with
                          | zero => rfl
                          | succ n ih_n => simp [List.replicate_succ, ih_n]
                      · dsimp only [mkXorRow]
                        rw [List.map_nil, listXor_nil, dot_replicate_false]
              -- Therefore `(v₀, F.vars.idxOf v₀)` passes `candOk F (A t)`.
              have hv0_vars : v₀ ∈ F.vars := (mem_maskSet_iff.mp hv₀).1
              have hidx0 : F.vars.idxOf v₀ < m := List.idxOf_lt_length_iff.mpr hv0_vars
              have hzip0 : (v₀, F.vars.idxOf v₀) ∈ F.vars.zipIdx :=
                (List.mem_zipIdx_iff_getElem? (l := F.vars)).mpr
                  (by rw [List.getElem?_eq_getElem hidx0, List.getElem_idxOf hidx0])
              have hcand0 : candOk F (A t) (v₀, F.vars.idxOf v₀) = true := by
                simp only [candOk, Bool.and_eq_true]
                refine ⟨(mem_maskSet_iff.mp hv₀).2,
                  (XORSAT.Dense.decide_eq_true_iff _).mpr ⟨?_, ?_⟩⟩
                · intro r hr
                  rcases List.mem_cons.mp hr with rfl | hr'
                  · exact length_listSingle m _
                  · exact hsys_width (A t) r hr'
                · refine ⟨aMin, haMin_len, fun r hr => ?_⟩
                  rcases List.mem_cons.mp hr with rfl | hr'
                  · dsimp only [mkSingleRow]
                    rw [dot_listSingle hidx0 haMin_len, haMin_get _ hidx0,
                      List.getElem_idxOf hidx0, (mem_maskSet_iff.mp hv₀).2]
                    simp
                  · exact haMin_holds r hr'
              have hmem0 : (v₀, F.vars.idxOf v₀) ∈ F.vars.zipIdx.filter (candOk F (A t)) :=
                List.mem_filter.mpr ⟨hzip0, hcand0⟩
              have hne_cands : (F.vars.zipIdx.filter (candOk F (A t))).isEmpty = false := by
                cases hcs : F.vars.zipIdx.filter (candOk F (A t)) with
                | nil => rw [hcs] at hmem0; simp at hmem0
                | cons _ _ => rfl
              let p₀ := (F.vars.zipIdx.filter (candOk F (A t))).headD (0, 0)
              have hp0_mem : p₀ ∈ F.vars.zipIdx.filter (candOk F (A t)) := by
                dsimp only [p₀]
                cases hcs : F.vars.zipIdx.filter (candOk F (A t)) with
                | nil => simp [hcs] at hne_cands
                | cons _ _ => simp
              obtain ⟨hp0_zip, hp0_ok⟩ := List.mem_filter.mp hp0_mem
              have hget_p0 := (List.mem_zipIdx_iff_getElem? (l := F.vars)).mp hp0_zip
              have hp0_lt : p₀.2 < m := by
                by_contra hge
                rw [List.getElem?_eq_none (not_lt.mp hge)] at hget_p0; simp at hget_p0
              have hp0_eq : F.vars[p₀.2]'hp0_lt = p₀.1 := by
                rw [List.getElem?_eq_getElem hp0_lt, Option.some.injEq] at hget_p0; exact hget_p0
              have hp0_vars : p₀.1 ∈ F.vars := hp0_eq ▸ List.getElem_mem hp0_lt
              simp only [candOk, Bool.and_eq_true] at hp0_ok
              have hp0_in : p₀.1 ∈ maskSet F.vars (A t) := mem_maskSet_iff.mpr ⟨hp0_vars, hp0_ok.1⟩
              have hsat_p0 := ((XORSAT.Dense.decide_eq_true_iff _).mp hp0_ok.2).2
              obtain ⟨hsol_len, hsol_holds⟩ := hextract_ok (A t) p₀.2 hp0_lt hsat_p0
              have hsol_j0 : (extractSol F (A t) p₀.2)[p₀.2]'(hsol_len.symm ▸ hp0_lt) = true := by
                have hr := hsol_holds _ List.mem_cons_self
                dsimp only [mkSingleRow] at hr
                rwa [dot_listSingle hp0_lt hsol_len] at hr
              have hsol_p0 : maskIn F.vars (extractSol F (A t) p₀.2) p₀.1 = true := by
                have hal := hsol_aligned (A t) (extractSol F (A t) p₀.2) hsol_len
                  (fun r hr => hsol_holds r (List.mem_cons_of_mem _ hr)) p₀.2 hp0_lt
                rw [hp0_eq] at hal
                exact hal.symm.trans hsol_j0
              have hp0_not : p₀.1 ∉ maskSet F.vars (A (t + 1)) := by
                intro hmem
                have h2 := (mem_maskSet_iff.mp hmem).2
                rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _] at h2
                dsimp only [peelStep] at h2
                simp only [hne_cands, Bool.false_eq_true, ↓reduceIte, maskIn_map _ hp0_vars] at h2
                change (maskIn F.vars (A t) p₀.1 && !maskIn F.vars (extractSol F (A t) p₀.2) p₀.1) =
                  true at h2
                simp [hsol_p0] at h2
              have hlt : (maskSet F.vars (A (t + 1))).card < (maskSet F.vars (A t)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨hsub, fun heq => hp0_not (heq ▸ hp0_in)⟩)
              left; omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              right; exact Finset.subset_empty.mp (hne ▸ hsub)
          · right; exact Finset.subset_empty.mp (hemp ▸ hsub)
      have hemp_m : maskSet F.vars (A m) = ∅ := by
        rcases hcard_dec m with hle | hemp
        · exact Finset.card_eq_zero.mp (by omega)
        · exact hemp
      obtain ⟨P, hP⟩ := hA_map m
      rw [Bool.eq_false_iff]
      intro hany
      change (A m).any id = true at hany
      rw [hP, any_id_eq_true_iff_maskSet_nonempty, ← hP, hemp_m] at hany
      exact Finset.not_nonempty_empty hany

end OpMxTractable

end PaperLib.CSP
