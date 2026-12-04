module

public import PaperLib.Logic.SecondOrder.FaginExistentialSOHurwicz.FaginTableau

import PaperLib.Computability.Complexity.CookLevin.MicroMachine
import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import PaperLib.Logic.SecondOrder.FaginExistentialSOHurwicz.ExistentialSecondOrder
import PaperLib.Logic.SecondOrder.FaginExistentialSOHurwicz.FaginEncoding
import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Soundness of Fagin's Existential Second-Order Computation Tableau

Proves that any finite relational structure `S` of cardinality `≥ 2` satisfying the existential
second-order computation tableau sentence `ctx.esoSentence` belongs to the NP class `K` decided
by the underlying polynomial-time verifier (`FaginTableauCtx.models_imp_mem`), under standard
Lean axioms.
-/

public section

namespace Logic.LindstromFaginJankov

open FirstOrder FirstOrder.Language RelModelTheory Computability PaperLib.Logic.SecondOrder
  PaperLib.RelModelTheory

namespace FaginTableauCtx

section PrivateHelpers

variable {sig : RelSignature.{0}} {m : ℕ} {eP : sig.Pred ≃ Fin m} (ctx : FaginTableauCtx eP)
  (S : FinRelStruct sig) (Rs : ∀ i : Fin ctx.numF, Set (Fin (ctx.ar i) → Fin S.size))

private abbrev pUP (u : Fin S.size) (p : Fin ctx.D → Fin S.size) : Prop :=
  (Fin.cons u p ∘ Fin.cast ((ctx.ar_eSym .unaryPos).trans rfl)) ∈ Rs (ctx.eSym .unaryPos)

private abbrev pDel (p : Fin ctx.D → Fin S.size) : Prop :=
  (p ∘ Fin.cast ((ctx.ar_eSym .delim).trans rfl)) ∈ Rs (ctx.eSym .delim)

private abbrev pBP (r : Fin m) (u : Fin (sig.arity (eP.symm r)) → Fin S.size)
    (p : Fin ctx.D → Fin S.size) : Prop :=
  (fAppend u p ∘ Fin.cast ((ctx.ar_eSym (.blockPos r)).trans rfl)) ∈ Rs (ctx.eSym (.blockPos r))

private abbrev pWE (p : Fin ctx.D → Fin S.size) : Prop :=
  (p ∘ Fin.cast ((ctx.ar_eSym .wEnd).trans rfl)) ∈ Rs (ctx.eSym .wEnd)

private abbrev pCtrl (opc : Option (Fin ctx.M.nPC)) (v : Fin ctx.M.nσ)
    (t : Fin ctx.D → Fin S.size) : Prop :=
  (t ∘ Fin.cast ((ctx.ar_eSym (.ctrl opc v)).trans rfl)) ∈ Rs (ctx.eSym (.ctrl opc v))

private abbrev pCell (k : Fin ctx.M.nK) (os : Option (Fin ctx.M.C))
    (t : Fin ctx.D → Fin S.size) (j : Fin (ctx.D + 1) → Fin S.size) : Prop :=
  (fAppend t j ∘ Fin.cast ((ctx.ar_eSym (.cell k os)).trans rfl)) ∈ Rs (ctx.eSym (.cell k os))

private lemma memUP {n} (u : Fin n) (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ n
      (ctx.rUP u p) Empty.elim env ↔ pUP ctx S Rs (env u) (env ∘ p) := by
  change ((env ∘ Fin.cons u p) ∘ Fin.cast _) ∈ Rs (ctx.eSym .unaryPos) ↔ _
  rw [show env ∘ Fin.cons u p = Fin.cons (env u) (env ∘ p) from
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i]

private lemma memDel {n} (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ n
      (ctx.rDel p) Empty.elim env ↔ pDel ctx S Rs (env ∘ p) := Iff.rfl

private lemma memBP (r : Fin m) {n} (u : Fin (sig.arity (eP.symm r)) → Fin n)
    (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ n
      (ctx.rBP r u p) Empty.elim env ↔ pBP ctx S Rs r (env ∘ u) (env ∘ p) := by
  have h : env ∘ fAppend u p = fAppend (env ∘ u) (env ∘ p) := funext fun i ↦ by
    simp only [Function.comp_apply, fAppend_apply]; split_ifs <;> rfl
  exact iff_of_eq (congrArg (· ∈ Rs (ctx.eSym (.blockPos r)))
    (congrArg (· ∘ Fin.cast ((ctx.ar_eSym (.blockPos r)).trans rfl)) h))

private lemma memWE {n} (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ n
      (ctx.rWE p) Empty.elim env ↔ pWE ctx S Rs (env ∘ p) := Iff.rfl

private lemma memCtrl (opc : Option (Fin ctx.M.nPC)) (v : Fin ctx.M.nσ) {n}
    (t : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ n
      (ctx.rCtrl opc v t) Empty.elim env ↔ pCtrl ctx S Rs opc v (env ∘ t) := Iff.rfl

private lemma memCell (k : Fin ctx.M.nK) (os : Option (Fin ctx.M.C)) {n}
    (t : Fin ctx.D → Fin n) (j : Fin (ctx.D + 1) → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ n
      (ctx.rCell k os t j) Empty.elim env ↔ pCell ctx S Rs k os (env ∘ t) (env ∘ j) := by
  have h : env ∘ fAppend t j = fAppend (env ∘ t) (env ∘ j) := funext fun i ↦ by
    simp only [Function.comp_apply, fAppend_apply]; split_ifs <;> rfl
  exact iff_of_eq (congrArg (· ∈ Rs (ctx.eSym (.cell k os)))
    (congrArg (· ∘ Fin.cast ((ctx.ar_eSym (.cell k os)).trans rfl)) h))

private lemma decodeTuple_last (N : ℕ) :
    ∀ (a : ℕ) (x : ℕ) (hx : x < N ^ (a + 1)),
      (decodeTuple N x hx (Fin.last a)).1 = x / N ^ a
  | 0, x, hx => by simp [decodeTuple_succ, Nat.mod_eq_of_lt (by simpa using hx)]
  | a + 1, x, hx => by
    have hq : x / N < N ^ (a + 1) := by rw [pow_succ'] at hx; exact Nat.div_lt_of_lt_mul hx
    have hstep : decodeTuple N x hx (Fin.last (a + 1)) =
        decodeTuple N (x / N) hq (Fin.last a) := by
      rw [decodeTuple_succ]; exact Fin.cons_succ _ _ (Fin.last a)
    rw [hstep, decodeTuple_last N a (x / N) hq, Nat.div_div_eq_div_mul, ← pow_succ']

private lemma decodeTuple_castSucc (N : ℕ) :
    ∀ (a : ℕ) (x : ℕ) (hx : x < N ^ a) (hx1 : x < N ^ (a + 1)) (i : Fin a),
      decodeTuple N x hx1 i.castSucc = decodeTuple N x hx i
  | 0, _, _, _, i => Fin.elim0 i
  | a + 1, x, hx, hx1, i => by
    refine Fin.cases rfl (fun i' ↦ ?_) i
    have hq1 : x / N < N ^ (a + 1) := by rw [pow_succ'] at hx1; exact Nat.div_lt_of_lt_mul hx1
    have hq : x / N < N ^ a := by rw [pow_succ'] at hx; exact Nat.div_lt_of_lt_mul hx
    have h1 : decodeTuple N x hx1 i'.succ.castSucc = decodeTuple N (x / N) hq1 i'.castSucc := by
      rw [decodeTuple_succ, Fin.castSucc_succ, Fin.cons_succ]
    have h2 : decodeTuple N x hx i'.succ = decodeTuple N (x / N) hq i' := by
      rw [decodeTuple_succ, Fin.cons_succ]
    rw [h1, h2]
    exact decodeTuple_castSucc N a (x / N) hq hq1 i'

private lemma tupleIdx_encTuple {N a : ℕ} (eS : Fin N ≃ Fin N) (idx : ℕ) (h : idx < N ^ a) :
    tupleIdx (eS.symm ∘ fun i ↦ eS (decodeTuple N idx h i)) = idx := by
  have : eS.symm ∘ (fun i ↦ eS (decodeTuple N idx h i)) = decodeTuple N idx h :=
    funext fun i ↦ eS.symm_apply_apply _
  rw [this, tupleIdx_decodeTuple]

private lemma soundness_inputLayout (hS2 : 2 ≤ S.size)
    (eS : Fin S.size ≃ Fin S.size)
    (heS : ∀ x y : Fin S.size, (![x, y] ∘ Fin.cast ctx.hLT) ∈ Rs ctx.pLT ↔ eS.symm x < eS.symm y)
    (hUP : @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ 0 ctx.φUP
      Empty.elim Fin.elim0)
    (hDel : @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ 0 ctx.φDel
      Empty.elim Fin.elim0)
    (hBlocks : @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ 0 ctx.φBlocks
      Empty.elim Fin.elim0)
    (hWE : @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ 0 ctx.φWE
      Empty.elim Fin.elim0) :
    (∀ (i : Fin S.size) (p : Fin ctx.D → Fin S.size),
      pUP ctx S Rs (eS i) p ↔ tupleIdx (eS.symm ∘ p) = i.1) ∧
    (∀ p : Fin ctx.D → Fin S.size, pDel ctx S Rs p ↔ tupleIdx (eS.symm ∘ p) = S.size) ∧
    (∀ (r : Fin m) (u : Fin (sig.arity (eP.symm r)) → Fin S.size) (p : Fin ctx.D → Fin S.size),
      pBP ctx S Rs r (eS ∘ u) p ↔
        tupleIdx (eS.symm ∘ p) = predBlockOffset eP S.size r + tupleIdx u) ∧
    (∀ p : Fin ctx.D → Fin S.size,
      @BoundedFormula.Realize _ (Fin S.size)
        (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ ctx.D
        (ctx.prevEnd m le_rfl (fun i ↦ i)) Empty.elim p ↔
        tupleIdx (eS.symm ∘ p) =
          S.size + ∑ j : Fin m with j.1 < m, S.size ^ sig.arity (eP.symm j)) ∧
    ∃ pW : Fin ctx.D → Fin S.size,
      pWE ctx S Rs pW ∧
      encStructLen eP S.size - 1 ≤ tupleIdx (eS.symm ∘ pW) ∧
      tupleIdx (eS.symm ∘ pW) + 1 < S.size ^ ctx.D := by
  have hSpos : 0 < S.size := by omega
  obtain ⟨hD_inp, _⟩ := ctx.hD_bounds S.size hS2
  let instS := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs
  obtain ⟨hMin, hMax, hSucc⟩ :=
    realize_fOrd_helpers hSpos (fun P t ↦ S.rel P t = true) Rs ctx.pLT ctx.hLT eS heS
  have hVec :=
    realize_fVec_order hSpos (fun P t ↦ S.rel P t = true) Rs ctx.pLT ctx.hLT eS heS
  have hMinV {a n} (u : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u u env).1
  have hMaxV {a n} (u : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u u env).2.1
  have hLtV {a n} (u v : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u v env).2.2.1
  have hSuccV {a n} (u v : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u v env).2.2.2
  let encD (idx : ℕ) (h : idx < S.size ^ ctx.D) : Fin ctx.D → Fin S.size :=
    fun i ↦ eS (decodeTuple S.size idx h i)
  have hidxD (idx : ℕ) (h : idx < S.size ^ ctx.D) : tupleIdx (eS.symm ∘ encD idx h) = idx :=
    tupleIdx_encTuple eS idx h
  -- 1. UnaryPos
  have hUP_exact : ∀ (i : Fin S.size) (p : Fin ctx.D → Fin S.size),
      pUP ctx S Rs (eS i) p ↔ tupleIdx (eS.symm ∘ p) = i.1 := by
    rw [φUP_def] at hUP
    simp only [BoundedFormula.realize_inf] at hUP
    rcases hUP with ⟨⟨⟨_, _⟩, hUP_0⟩, hUP_step⟩
    rw [realize_fAllVec0] at hUP_0 hUP_step
    have hgo : ∀ (j : ℕ) (hj : j < S.size), ∀ p : Fin ctx.D → Fin S.size,
        pUP ctx S Rs (eS ⟨j, hj⟩) p ↔ tupleIdx (eS.symm ∘ p) = j := by
      intro j; induction j with
      | zero =>
        intro hj p
        let env : Fin (1 + ctx.D) → Fin S.size := fAppend ![eS ⟨0, hj⟩] p
        have h0' := hUP_0 env
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf] at h0'
        have he0 : env ⟨0, by omega⟩ = eS ⟨0, hj⟩ := by simp [env, fAppend_apply]
        have hmin : @BoundedFormula.Realize _ (Fin S.size) instS _ _
            (fMin ctx.pLT ctx.hLT (⟨0, by omega⟩ : Fin (1 + ctx.D))) Empty.elim env := by
          rw [hMin, he0, eS.symm_apply_apply]
        have hiff := h0' hmin
        have hp_eq : env ∘ shift 1 ctx.D (by omega) = p := funext fun i ↦ by
          simp [env, shift_apply, fAppend_apply]
        rw [memUP, hMinV, he0, hp_eq] at hiff
        exact ⟨hiff.1, hiff.2⟩
      | succ j ih =>
        intro hj p
        have hj' : j < S.size := by omega
        have hltD : j < S.size ^ ctx.D := by
          have : S.size ≤ encStructLen eP S.size := by simp only [encStructLen_def]; omega
          omega
        let pPrev : Fin ctx.D → Fin S.size := encD j hltD
        have hpPrev : pUP ctx S Rs (eS ⟨j, hj'⟩) pPrev := (ih hj' pPrev).mpr (hidxD j hltD)
        let e2 : Fin (2 + ctx.D + ctx.D) → Fin S.size :=
          fAppend (fAppend ![eS ⟨j, hj'⟩, eS ⟨j + 1, hj⟩] pPrev) p
        have hst := hUP_step e2
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hst
        have he0 : e2 ⟨0, by omega⟩ = eS ⟨j, hj'⟩ := by simp [e2, fAppend_apply]
        have he1 : e2 ⟨1, by omega⟩ = eS ⟨j + 1, hj⟩ := by
          simp [e2, fAppend_apply, show 1 < 2 + ctx.D by omega]
        have hsc : @BoundedFormula.Realize _ (Fin S.size) instS _ _
            (fSucc ctx.pLT ctx.hLT (⟨0, by omega⟩ : Fin (2 + ctx.D + ctx.D)) ⟨1, by omega⟩)
            Empty.elim e2 := by
          rw [hSucc, he0, he1, eS.symm_apply_apply, eS.symm_apply_apply]
        have hsh1 : e2 ∘ shift 2 ctx.D (by omega) = pPrev := funext fun i ↦ by
          simp only [Function.comp_apply, e2, shift_apply, fAppend_apply,
            show 2 + i.1 < 2 + ctx.D by omega, show ¬ 2 + i.1 < 2 by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp)
        have hsh2 : e2 ∘ shift (2 + ctx.D) ctx.D (by omega) = p := funext fun i ↦ by
          simp only [Function.comp_apply, e2, shift_apply, fAppend_apply,
            show ¬ 2 + ctx.D + i.1 < 2 + ctx.D by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp)
        have hiff := hst hsc (by rw [memUP, he0, hsh1]; exact hpPrev)
        rw [memUP, hSuccV, he1, hsh1, hsh2, hidxD j hltD] at hiff
        exact ⟨hiff.1, hiff.2⟩
    intro i p; exact hgo i.1 i.2 p
  -- 2. Delim
  have hDel_exact : ∀ p : Fin ctx.D → Fin S.size,
      pDel ctx S Rs p ↔ tupleIdx (eS.symm ∘ p) = S.size := by
    rw [φDel_def] at hDel
    simp only [BoundedFormula.realize_inf] at hDel
    rcases hDel with ⟨⟨_, _⟩, hDel_step⟩
    rw [realize_fAllVec0] at hDel_step
    intro p
    have hltD : S.size - 1 < S.size ^ ctx.D := by
      have : S.size ≤ encStructLen eP S.size := by simp only [encStructLen_def]; omega
      omega
    let pLast := encD (S.size - 1) hltD
    let e1 : Fin (1 + ctx.D + ctx.D) → Fin S.size :=
      fAppend (fAppend ![eS ⟨S.size - 1, by omega⟩] pLast) p
    have hst := hDel_step e1
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hst
    have he0 : e1 ⟨0, by omega⟩ = eS ⟨S.size - 1, by omega⟩ := by simp [e1, fAppend_apply]
    have hmx : @BoundedFormula.Realize _ (Fin S.size) instS _ _
        (fMax ctx.pLT ctx.hLT (⟨0, by omega⟩ : Fin (1 + ctx.D + ctx.D))) Empty.elim e1 := by
      rw [hMax, he0, eS.symm_apply_apply]; dsimp; omega
    have hsh1 : e1 ∘ shift 1 ctx.D (by omega) = pLast := funext fun i ↦ by
      simp only [Function.comp_apply, e1, shift_apply, fAppend_apply,
        show 1 + i.1 < 1 + ctx.D by omega, show ¬ 1 + i.1 < 1 by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have hsh2 : e1 ∘ shift (1 + ctx.D) ctx.D (by omega) = p := funext fun i ↦ by
      simp only [Function.comp_apply, e1, shift_apply, fAppend_apply,
        show ¬ 1 + ctx.D + i.1 < 1 + ctx.D by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have hup_last : pUP ctx S Rs (eS ⟨S.size - 1, by omega⟩) pLast :=
      (hUP_exact ⟨S.size - 1, by omega⟩ pLast).mpr (hidxD _ hltD)
    have hiff := hst hmx (by rw [memUP, he0, hsh1]; exact hup_last)
    rw [memDel, hSuccV, hsh1, hsh2, hidxD _ hltD, Nat.sub_add_cancel hSpos] at hiff
    exact ⟨hiff.1, hiff.2⟩
  -- 3. BlockPos_r
  have hBlock_all : ∀ (k : ℕ) (hk : k ≤ m),
      (∀ (r : Fin m), r.1 < k → ∀ (u : Fin (sig.arity (eP.symm r)) → Fin S.size)
        (p : Fin ctx.D → Fin S.size),
        pBP ctx S Rs r (eS ∘ u) p ↔
          tupleIdx (eS.symm ∘ p) = predBlockOffset eP S.size r + tupleIdx u) ∧
      (∀ p : Fin ctx.D → Fin S.size,
        @BoundedFormula.Realize _ (Fin S.size) instS _ ctx.D
          (ctx.prevEnd k hk (fun i ↦ i)) Empty.elim p ↔
          tupleIdx (eS.symm ∘ p) =
            S.size + ∑ j : Fin m with j.1 < k, S.size ^ sig.arity (eP.symm j)) := by
    rw [φBlocks_def] at hBlocks
    rw [realize_fBigAnd] at hBlocks
    intro k; induction k with
    | zero =>
      intro hk; refine ⟨fun r hr ↦ by omega, fun p ↦ ?_⟩
      simp only [prevEnd_zero, memDel, Finset.filter_false_of_mem (fun _ _ ↦ Nat.not_lt_zero _),
        Finset.sum_empty, add_zero]
      exact hDel_exact p
    | succ k ih =>
      intro hk
      obtain ⟨ihBP, ihPrev⟩ := ih (by omega)
      let r : Fin m := ⟨k, hk⟩
      let a := sig.arity (eP.symm r)
      have hrB := hBlocks _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
      simp only [BoundedFormula.realize_inf] at hrB
      rcases hrB with ⟨⟨⟨_, _⟩, hB_start⟩, hB_step⟩
      rw [realize_fAllVec0] at hB_start hB_step
      have hOff_lt :
          S.size + ∑ j : Fin m with j.1 < k, S.size ^ sig.arity (eP.symm j) < S.size ^ ctx.D := by
        have hle : ∑ j : Fin m with j.1 < k, S.size ^ sig.arity (eP.symm j) ≤
            ∑ j : Fin m, S.size ^ sig.arity (eP.symm j) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have : encStructLen eP S.size < S.size ^ ctx.D := by omega
        simp only [encStructLen_def] at this; omega
      have hBlock_r : ∀ (idx : ℕ) (hidx : idx < S.size ^ a) (p : Fin ctx.D → Fin S.size),
          pBP ctx S Rs r (eS ∘ decodeTuple S.size idx hidx) p ↔
            tupleIdx (eS.symm ∘ p) = predBlockOffset eP S.size r + idx := by
        intro idx; induction idx with
        | zero =>
          intro hidx p
          let u0 := decodeTuple S.size 0 hidx
          let pPrev := encD
            (S.size + ∑ j : Fin m with j.1 < k, S.size ^ sig.arity (eP.symm j)) hOff_lt
          let env : Fin (a + ctx.D + ctx.D) → Fin S.size := fAppend (fAppend (eS ∘ u0) pPrev) p
          have hst := hB_start env
          simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hst
          have hshU : env ∘ shift 0 a (by omega) = eS ∘ u0 := funext fun i ↦ by
            simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
              show 0 + i.1 < a + ctx.D by omega, show 0 + i.1 < a by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          have hshP1 : env ∘ shift a ctx.D (by omega) = pPrev := funext fun i ↦ by
            simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
              show a + i.1 < a + ctx.D by omega, show ¬ a + i.1 < a by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          have hshP2 : env ∘ shift (a + ctx.D) ctx.D (by omega) = p := funext fun i ↦ by
            simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
              show ¬ a + ctx.D + i.1 < a + ctx.D by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          have hminU : @BoundedFormula.Realize _ (Fin S.size) instS _ _
              (fMinVec ctx.pLT ctx.hLT a (shift 0 a (by omega))) Empty.elim env := by
            rw [hMinV, hshU]
            have : eS.symm ∘ eS ∘ u0 = u0 := funext fun i ↦ eS.symm_apply_apply _
            rw [this, tupleIdx_decodeTuple]
          have hprev_ok : @BoundedFormula.Realize _ (Fin S.size) instS _ _
              (ctx.prevEnd k (by omega) (shift a ctx.D (by omega))) Empty.elim env := by
            cases k with
            | zero =>
              simp only [prevEnd_zero, memDel, hshP1]
              exact (hDel_exact pPrev).mpr (by simpa using hidxD _ hOff_lt)
            | succ k' =>
              have hpv := (ihPrev pPrev).mpr (hidxD _ hOff_lt)
              simp only [prevEnd_succ, realize_fExVec, BoundedFormula.realize_inf, memBP] at hpv ⊢
              obtain ⟨xs, hmx, hbp⟩ := hpv
              refine ⟨xs, ?_, ?_⟩
              · rw [hMaxV] at hmx ⊢
                have ha : fAppend pPrev xs ∘ (fun i ↦ Fin.natAdd ctx.D i) = xs :=
                  funext fun i ↦ fAppend_natAdd _ _ i
                have hb : fAppend env xs ∘ (fun i ↦ Fin.natAdd _ i) = xs :=
                  funext fun i ↦ fAppend_natAdd _ _ i
                rw [ha] at hmx; rwa [hb]
              · convert hbp using 1
                · funext i; simp [fAppend_natAdd]
                · funext i; simp only [Function.comp_apply, fAppend_castAdd]
                  exact congrFun hshP1 i
          have hiff := hst hminU hprev_ok
          rw [memBP, hSuccV, hshU, hshP1, hshP2, hidxD _ hOff_lt] at hiff
          have hsum_eq : S.size + ∑ j : Fin m with j.1 < k, S.size ^ sig.arity (eP.symm j) + 1 =
              predBlockOffset eP S.size r + 0 := by
            simp only [predBlockOffset_def, r]; omega
          rw [hsum_eq] at hiff
          exact ⟨hiff.1, hiff.2⟩
        | succ idx ih_idx =>
          intro hidx p
          have hidx' : idx < S.size ^ a := by omega
          have hlt_cur : predBlockOffset eP S.size r + idx < S.size ^ ctx.D := by
            have hsub : insert r (Finset.univ.filter fun j : Fin m ↦ j.1 < k) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset
              (f := fun j : Fin m ↦ S.size ^ sig.arity (eP.symm j)) hsub
            rw [Finset.sum_insert (by simp [r]), add_comm] at hsum
            have : encStructLen eP S.size < S.size ^ ctx.D := by omega
            simp only [encStructLen_def, predBlockOffset_def, r] at this ⊢
            dsimp only [a, r] at hidx' hsum ⊢; omega
          let u1 := decodeTuple S.size idx hidx'
          let u2 := decodeTuple S.size (idx + 1) hidx
          let p1 := encD (predBlockOffset eP S.size r + idx) hlt_cur
          let env : Fin (a + a + ctx.D + ctx.D) → Fin S.size :=
            fAppend (fAppend (fAppend (eS ∘ u1) (eS ∘ u2)) p1) p
          have hst := hB_step env
          simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hst
          have hshU1 : env ∘ shift 0 a (by omega) = eS ∘ u1 := funext fun i ↦ by
            simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
              show 0 + i.1 < a + a + ctx.D by omega, show 0 + i.1 < a + a by omega,
              show 0 + i.1 < a by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          have hshU2 : env ∘ shift a a (by omega) = eS ∘ u2 := funext fun i ↦ by
            simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
              show a + i.1 < a + a + ctx.D by omega, show a + i.1 < a + a by omega,
              show ¬ a + i.1 < a by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          have hshP1 : env ∘ shift (a + a) ctx.D (by omega) = p1 := funext fun i ↦ by
            simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
              show a + a + i.1 < a + a + ctx.D by omega, show ¬ a + a + i.1 < a + a by omega,
              ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          have hshP2 : env ∘ shift (a + a + ctx.D) ctx.D (by omega) = p := funext fun i ↦ by
            simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
              show ¬ a + a + ctx.D + i.1 < a + a + ctx.D by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          have hsuU : @BoundedFormula.Realize _ (Fin S.size) instS _ _
              (fSuccVec ctx.pLT ctx.hLT a (shift 0 a (by omega)) (shift a a (by omega)))
              Empty.elim env := by
            rw [hSuccV, hshU1, hshU2]
            have h1 : eS.symm ∘ eS ∘ u1 = u1 := funext fun i ↦ eS.symm_apply_apply _
            have h2 : eS.symm ∘ eS ∘ u2 = u2 := funext fun i ↦ eS.symm_apply_apply _
            rw [h1, h2, tupleIdx_decodeTuple, tupleIdx_decodeTuple]
          have hbp1 : pBP ctx S Rs r (eS ∘ u1) p1 := (ih_idx hidx' p1).mpr (hidxD _ hlt_cur)
          have hiff := hst hsuU (by rw [memBP, hshU1, hshP1]; exact hbp1)
          rw [memBP, hSuccV, hshU2, hshP1, hshP2, hidxD _ hlt_cur] at hiff
          rw [add_assoc] at hiff; exact ⟨hiff.1, hiff.2⟩
      have hBP_r_all : ∀ (u : Fin a → Fin S.size) (p : Fin ctx.D → Fin S.size),
          pBP ctx S Rs r (eS ∘ u) p ↔
            tupleIdx (eS.symm ∘ p) = predBlockOffset eP S.size r + tupleIdx u := by
        intro u p
        have h1 := hBlock_r (tupleIdx u) (tupleIdx_lt u) p
        rwa [decodeTuple_tupleIdx] at h1
      refine ⟨fun r' hr' u p ↦ ?_, fun p ↦ ?_⟩
      · by_cases heq : r'.1 = k
        · have hrEq : r' = r := Fin.ext heq; subst hrEq; exact hBP_r_all u p
        · exact ihBP r' (by omega) u p
      · simp only [prevEnd_succ, realize_fExVec, BoundedFormula.realize_inf, memBP]
        have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1) =
            insert r (Finset.univ.filter fun j : Fin m ↦ j.1 < k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r]; omega
        rw [hfilt, Finset.sum_insert (by simp [r])]
        have hpow_pos : 0 < S.size ^ a := Nat.pow_pos hSpos
        constructor
        · rintro ⟨xs, hmx, hbp⟩
          rw [hMaxV] at hmx
          have hxs : fAppend p xs ∘ (fun i ↦ Fin.natAdd ctx.D i) = xs :=
            funext fun i ↦ fAppend_natAdd _ _ i
          rw [hxs] at hmx
          have hbp' : pBP ctx S Rs r (eS ∘ (eS.symm ∘ xs)) p := by
            convert hbp using 1
            · funext i; simp [eS.apply_symm_apply]
            · funext i; simp
          have hval := (hBP_r_all (eS.symm ∘ xs) p).mp hbp'
          simp only [predBlockOffset_def, r] at hval; dsimp only [a, r] at hmx hpow_pos ⊢; omega
        · intro hp
          let uMax : Fin a → Fin S.size :=
            decodeTuple S.size (S.size ^ a - 1) (Nat.sub_lt hpow_pos Nat.one_pos)
          refine ⟨eS ∘ uMax, ?_, ?_⟩
          · rw [hMaxV]
            have : eS.symm ∘ fAppend p (eS ∘ uMax) ∘ (fun i ↦ Fin.natAdd ctx.D i) = uMax :=
              funext fun i ↦ by simp [fAppend_natAdd, eS.symm_apply_apply]
            rw [this, tupleIdx_decodeTuple]; dsimp only [a, r] at hpow_pos ⊢; omega
          · have hbp' : pBP ctx S Rs r (eS ∘ uMax) p := (hBP_r_all uMax p).mpr (by
              simp only [predBlockOffset_def, r, uMax, tupleIdx_decodeTuple]
              dsimp only [a, r] at hp hpow_pos ⊢; omega)
            convert hbp' using 1
            · funext i; simp
            · funext i; simp
  obtain ⟨hBP_exact, hLastEnd⟩ := hBlock_all m le_rfl
  -- 4. Witness endpoint pW
  rw [φWE_def] at hWE
  simp only [BoundedFormula.realize_inf] at hWE
  rcases hWE with ⟨⟨⟨hWE_ex, _⟩, hWE_ge⟩, hWE_notmax⟩
  rw [realize_fExVec0] at hWE_ex
  rw [realize_fAllVec0] at hWE_ge hWE_notmax
  obtain ⟨pW, hpW_raw⟩ := hWE_ex
  have hpW : pWE ctx S Rs pW := by rwa [memWE] at hpW_raw
  have hEncLen_pos : 0 < encStructLen eP S.size := by simp [encStructLen_def]
  have hLast_lt : encStructLen eP S.size - 1 < S.size ^ ctx.D := by omega
  have hwEnd_ge : encStructLen eP S.size - 1 ≤ tupleIdx (eS.symm ∘ pW) := by
    let pL := encD (encStructLen eP S.size - 1) hLast_lt
    have hge := hWE_ge (fAppend pL pW)
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_sup] at hge
    have h1 : fAppend pL pW ∘ shift 0 ctx.D (by omega) = pL := funext fun i ↦ by
      simp [shift_apply, fAppend_apply]
    have h2 : fAppend pL pW ∘ shift ctx.D ctx.D (by omega) = pW := funext fun i ↦ by
      simp only [Function.comp_apply, shift_apply, fAppend_apply,
        show ¬ ctx.D + i.1 < ctx.D by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have hpL : @BoundedFormula.Realize _ (Fin S.size) instS _ _
        (ctx.prevEnd m le_rfl (shift 0 ctx.D (by omega))) Empty.elim (fAppend pL pW) := by
      have hL := (hLastEnd pL).mpr (by
        have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < m) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ ↦ j.2
        rw [hidxD _ hLast_lt, hfilt]; simp only [encStructLen_def]; omega)
      cases m with
      | zero => rw [prevEnd_zero, memDel, h1]; exact (memDel ctx S Rs (fun i ↦ i) pL).mp hL
      | succ m' =>
        simp only [prevEnd_succ, realize_fExVec, BoundedFormula.realize_inf, memBP] at hL ⊢
        obtain ⟨xs, hmx, hbp⟩ := hL
        refine ⟨xs, ?_, ?_⟩
        · rw [hMaxV] at hmx ⊢
          have ha : fAppend pL xs ∘ (fun i ↦ Fin.natAdd ctx.D i) = xs :=
            funext fun i ↦ fAppend_natAdd _ _ i
          have hb : fAppend (fAppend pL pW) xs ∘ (fun i ↦ Fin.natAdd (ctx.D + ctx.D) i) = xs :=
            funext fun i ↦ fAppend_natAdd _ _ i
          rw [ha] at hmx; rwa [hb]
        · convert hbp using 1
          · funext i; simp [fAppend_natAdd]
          · funext i; simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun h1 i
    have hdisj := hge hpL (by rw [memWE, h2]; exact hpW)
    rcases hdisj with heq | hlt
    · have hp := (realize_fEqVec _ _ ctx.D _ _ _).mp heq; rw [h1, h2] at hp
      have := congrArg (fun q ↦ tupleIdx (eS.symm ∘ q)) hp
      rw [hidxD _ hLast_lt] at this; omega
    · rw [hLtV, h1, h2, hidxD _ hLast_lt] at hlt; omega
  have hwEnd_lt : tupleIdx (eS.symm ∘ pW) + 1 < S.size ^ ctx.D := by
    have hnm := hWE_notmax pW
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, memWE, hMaxV] at hnm
    have h1 : ¬ (tupleIdx (eS.symm ∘ pW) + 1 = S.size ^ ctx.D) := hnm hpW
    have h2 := tupleIdx_lt (eS.symm ∘ pW); omega
  exact ⟨hUP_exact, hDel_exact, fun r ↦ hBP_exact r r.2, hLastEnd, pW, hpW, hwEnd_ge, hwEnd_lt⟩

private lemma soundness_initRow (hS2 : 2 ≤ S.size)
    (eS : Fin S.size ≃ Fin S.size)
    (heS : ∀ x y : Fin S.size, (![x, y] ∘ Fin.cast ctx.hLT) ∈ Rs ctx.pLT ↔ eS.symm x < eS.symm y)
    (hUP_exact : ∀ (i : Fin S.size) (p : Fin ctx.D → Fin S.size),
      pUP ctx S Rs (eS i) p ↔ tupleIdx (eS.symm ∘ p) = i.1)
    (hDel_exact : ∀ p : Fin ctx.D → Fin S.size, pDel ctx S Rs p ↔ tupleIdx (eS.symm ∘ p) = S.size)
    (hBP_exact : ∀ (r : Fin m) (u : Fin (sig.arity (eP.symm r)) → Fin S.size)
      (p : Fin ctx.D → Fin S.size),
      pBP ctx S Rs r (eS ∘ u) p ↔
        tupleIdx (eS.symm ∘ p) = predBlockOffset eP S.size r + tupleIdx u)
    (hLastEnd : ∀ p : Fin ctx.D → Fin S.size,
      @BoundedFormula.Realize _ (Fin S.size)
        (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ ctx.D
        (ctx.prevEnd m le_rfl (fun i ↦ i)) Empty.elim p ↔
        tupleIdx (eS.symm ∘ p) =
          S.size + ∑ j : Fin m with j.1 < m, S.size ^ sig.arity (eP.symm j))
    (pW : Fin ctx.D → Fin S.size) (hpW : pWE ctx S Rs pW)
    (hwEnd_ge : encStructLen eP S.size - 1 ≤ tupleIdx (eS.symm ∘ pW))
    (hwEnd_lt : tupleIdx (eS.symm ∘ pW) + 1 < S.size ^ ctx.D)
    (hInit : @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ 0 ctx.φInit
      Empty.elim Fin.elim0) :
    let wEndIdx := tupleIdx (eS.symm ∘ pW)
    let wLen := wEndIdx + 1 - encStructLen eP S.size
    let hSpos : 0 < S.size := by omega
    let hpow_le : S.size ^ ctx.D < S.size ^ (ctx.D + 1) := by
      rw [pow_succ]; exact lt_mul_of_one_lt_right (Nat.pow_pos hSpos) (by omega)
    let w : List Bool := (List.finRange wLen).map fun d ↦
      @decide (pCell ctx S Rs ctx.k0 (some (ctx.symIn (.inr true)))
        (fun i ↦ eS (decodeTuple S.size 0 (Nat.pow_pos hSpos) i))
        (fun i ↦ eS (decodeTuple S.size (encStructLen eP S.size + d.1) (by omega) i)))
        (Classical.propDecidable _)
    let inp : List (ctx.Mtm.tm.Γ ctx.Mtm.tm.k₀) :=
      (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool) (S.permute eS, w)).map
        ctx.Mtm.inputAlphabet.symm
    pCtrl ctx S Rs (ctx.M.initMicro inp).1 (ctx.M.initMicro inp).2.1
      (fun i ↦ eS (decodeTuple S.size 0 (Nat.pow_pos hSpos) i)) ∧
    ∀ (k : Fin ctx.M.nK) (j : ℕ) (hj : j < S.size ^ (ctx.D + 1)),
      pCell ctx S Rs k (((ctx.M.initMicro inp).2.2 k)[j]?)
        (fun i ↦ eS (decodeTuple S.size 0 (Nat.pow_pos hSpos) i))
        (fun i ↦ eS (decodeTuple S.size j hj i)) := by
  intro wEndIdx wLen hSpos hpow_le w inp
  obtain ⟨hD_inp, _⟩ := ctx.hD_bounds S.size hS2
  let instS := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs
  obtain ⟨hMin, _, _⟩ :=
    realize_fOrd_helpers hSpos (fun P t ↦ S.rel P t = true) Rs ctx.pLT ctx.hLT eS heS
  have hVec :=
    realize_fVec_order hSpos (fun P t ↦ S.rel P t = true) Rs ctx.pLT ctx.hLT eS heS
  have hMinV {a n} (u : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u u env).1
  have hMaxV {a n} (u : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u u env).2.1
  have hLtV {a n} (u v : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u v env).2.2.1
  let S' := S.permute eS
  let encD (idx : ℕ) (h : idx < S.size ^ ctx.D) : Fin ctx.D → Fin S.size :=
    fun i ↦ eS (decodeTuple S.size idx h i)
  let encD1 (idx : ℕ) (h : idx < S.size ^ (ctx.D + 1)) : Fin (ctx.D + 1) → Fin S.size :=
    fun i ↦ eS (decodeTuple S.size idx h i)
  have hidxD (idx : ℕ) (h : idx < S.size ^ ctx.D) : tupleIdx (eS.symm ∘ encD idx h) = idx :=
    tupleIdx_encTuple eS idx h
  have hEncLen_pos : 0 < encStructLen eP S.size := by simp [encStructLen_def]
  have hLast_lt : encStructLen eP S.size - 1 < S.size ^ ctx.D := by omega
  have hinp_len : inp.length = wEndIdx + 1 := by
    have hw_len : w.length = wLen := by simp [w]
    simp only [inp, List.length_map, length_encodeProdList, length_encodeFinRelStruct,
      show (S.permute eS).size = S.size from rfl, id_eq, hw_len, wLen]
    omega
  rw [φInit_def] at hInit
  simp only [BoundedFormula.realize_inf] at hInit
  rcases hInit with ⟨hI_ctrl, hI_cells⟩
  rw [realize_fAllVec0] at hI_ctrl; rw [realize_fBigAnd] at hI_cells
  let t0 := encD 0 (Nat.pow_pos hSpos)
  have ht0_min : @BoundedFormula.Realize _ (Fin S.size) instS _ ctx.D
      (fMinVec ctx.pLT ctx.hLT ctx.D (fun i ↦ i)) Empty.elim t0 := by
    rw [hMinV]; exact hidxD 0 (Nat.pow_pos hSpos)
  refine ⟨by have h := hI_ctrl t0 ht0_min; rwa [memCtrl] at h, fun k j hj ↦ ?_⟩
  have hIk := hI_cells _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
  by_cases hk : k = ctx.k0
  · subst hk; simp only [↓reduceIte] at hIk
    rw [realize_fAllVec0] at hIk
    let jV := encD1 j hj
    let env := fAppend t0 jV
    have hshT : env ∘ shift 0 ctx.D (by omega) = t0 := funext fun i ↦ by
      simp [env, shift_apply, fAppend_apply]
    have hshJ : env ∘ shift ctx.D (ctx.D + 1) (by omega) = jV := funext fun i ↦ by
      simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
        show ¬ ctx.D + i.1 < ctx.D by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have hminT : @BoundedFormula.Realize _ (Fin S.size) instS _ _
        (fMinVec ctx.pLT ctx.hLT ctx.D (shift 0 ctx.D (by omega))) Empty.elim env := by
      rw [hMinV, hshT]; exact hidxD 0 (Nat.pow_pos hSpos)
    have hrow := hIk env hminT
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_imp] at hrow
    rcases hrow with ⟨hHi_none, hLo⟩
    have htop_eq : (eS.symm (jV (Fin.last ctx.D))).1 = j / S.size ^ ctx.D := by
      simp only [jV, encD1, eS.symm_apply_apply]; exact decodeTuple_last S.size ctx.D j hj
    by_cases hjD : j < S.size ^ ctx.D
    · have hjHi0 : @BoundedFormula.Realize _ (Fin S.size) instS _ _
          (fMin ctx.pLT ctx.hLT (shift ctx.D (ctx.D + 1) (by omega) (Fin.last ctx.D)))
          Empty.elim env := by
        rw [hMin]
        change (eS.symm ((env ∘ shift ctx.D (ctx.D + 1) (by omega)) (Fin.last ctx.D))).1 = 0
        rw [hshJ, htop_eq, Nat.div_eq_of_lt hjD]
      rcases hLo hjHi0 with ⟨⟨⟨⟨hI_up, hI_del⟩, hI_blks⟩, hI_wit⟩, hI_tail⟩
      have hshP : env ∘ (fun i : Fin ctx.D ↦
          shift ctx.D (ctx.D + 1) (by omega) i.castSucc) = encD j hjD := by
        funext i; change (env ∘ shift ctx.D (ctx.D + 1) (by omega)) i.castSucc = _
        rw [hshJ]; simp only [jV, encD1, encD]
        exact congrArg eS (decodeTuple_castSucc S.size ctx.D j hjD hj i)
      simp only [MicroCompiled.initMicro_def, k0_def, ↓reduceIte, List.getElem?_map, inp,
        encodeProdList_apply, List.getElem?_append]
      by_cases hj_sz : j < S.size
      · have h1 := hI_up (eS ⟨j, hj_sz⟩)
        have hup : pUP ctx S Rs (eS ⟨j, hj_sz⟩) (encD j hjD) :=
          (hUP_exact ⟨j, hj_sz⟩ (encD j hjD)).mpr (hidxD j hjD)
        rw [BoundedFormula.realize_imp, memUP, memCell] at h1
        have hp_snoc : Fin.snoc env (eS ⟨j, hj_sz⟩) ∘
            (fun i ↦ (shift ctx.D (ctx.D + 1) (by omega) i.castSucc).castSucc) = encD j hjD :=
          funext fun i ↦ by simpa [Fin.snoc_castSucc] using congrFun hshP i
        have ht_snoc : Fin.snoc env (eS ⟨j, hj_sz⟩) ∘
            (fun i ↦ (shift 0 ctx.D (by omega) i).castSucc) = t0 :=
          funext fun i ↦ by simpa [Fin.snoc_castSucc] using congrFun hshT i
        have hj_snoc : Fin.snoc env (eS ⟨j, hj_sz⟩) ∘
            (fun i ↦ (shift ctx.D (ctx.D + 1) (by omega) i).castSucc) = jV :=
          funext fun i ↦ by simpa [Fin.snoc_castSucc] using congrFun hshJ i
        rw [Fin.snoc_last, hp_snoc, ht_snoc, hj_snoc] at h1
        have hget : (encodeFinRelStruct eP (S.permute eS))[j]? = some true := by
          have hlt : j < (encodeFinRelStruct eP (S.permute eS)).length := by
            rw [length_encodeFinRelStruct, show (S.permute eS).size = S.size from rfl,
              encStructLen_def]
            omega
          rw [List.getElem?_eq_getElem hlt]
          have hg := (getD_encodeFinRelStruct_prefix eP (S.permute eS)).1 j hj_sz
          rw [List.getD_eq_getElem _ _ hlt] at hg; exact congrArg some hg
        rw [List.length_map, length_encodeFinRelStruct, show (S.permute eS).size = S.size from rfl]
        have hlt_enc : j < encStructLen eP S.size := by simp only [encStructLen_def]; omega
        simp only [hlt_enc, ↓reduceIte, hget, Option.map_some]
        exact h1 hup
      · by_cases hj_del : j = S.size
        · have hdel : pDel ctx S Rs (encD j hjD) :=
            (hDel_exact (encD j hjD)).mpr (by rw [hidxD j hjD, hj_del])
          rw [memDel, memCell, hshP, hshT, hshJ] at hI_del
          have hget : (encodeFinRelStruct eP (S.permute eS))[j]? = some false := by
            have hlt : j < (encodeFinRelStruct eP (S.permute eS)).length := by
              rw [length_encodeFinRelStruct, show (S.permute eS).size = S.size from rfl,
                encStructLen_def]
              omega
            rw [List.getElem?_eq_getElem hlt]
            have hg := (getD_encodeFinRelStruct_prefix eP (S.permute eS)).2
            rw [show (S.permute eS).size = S.size from rfl, ← hj_del,
              List.getD_eq_getElem _ _ hlt] at hg
            exact congrArg some hg
          rw [List.length_map, length_encodeFinRelStruct,
            show (S.permute eS).size = S.size from rfl]
          have hlt_enc : j < encStructLen eP S.size := by simp only [encStructLen_def]; omega
          simp only [hlt_enc, ↓reduceIte, hget, Option.map_some]
          exact hI_del hdel
        · by_cases hj_enc : j < encStructLen eP S.size
          · have hex_r : ∃ r : Fin m, predBlockOffset eP S.size r ≤ j ∧
                j < predBlockOffset eP S.size r + S.size ^ sig.arity (eP.symm r) := by
              have hgo : ∀ (t : ℕ) (ht : t ≤ m),
                  j < S.size + 1 + ∑ i : Fin m with i.1 < t, S.size ^ sig.arity (eP.symm i) →
                  ∃ r : Fin m, predBlockOffset eP S.size r ≤ j ∧
                    j < predBlockOffset eP S.size r + S.size ^ sig.arity (eP.symm r) := by
                intro t; induction t with
                | zero => intro _ hlt; simp at hlt; omega
                | succ t iht =>
                  intro ht hlt
                  have hfilt : (Finset.univ.filter fun i : Fin m ↦ i.1 < t + 1) =
                      insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin m ↦ i.1 < t) := by
                    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Fin.ext_iff]; omega
                  rw [hfilt, Finset.sum_insert (by simp)] at hlt
                  by_cases hlt' : j < S.size + 1 +
                      ∑ i : Fin m with i.1 < t, S.size ^ sig.arity (eP.symm i)
                  · exact iht (by omega) hlt'
                  · exact ⟨⟨t, ht⟩, by simp only [predBlockOffset_def]; omega,
                      by simp only [predBlockOffset_def]; omega⟩
              exact hgo m le_rfl (by
                have : (Finset.univ.filter fun i : Fin m ↦ i.1 < m) = Finset.univ :=
                  Finset.filter_true_of_mem fun i _ ↦ i.2
                rw [this]; exact hj_enc)
            obtain ⟨r, hr_lo, hr_hi⟩ := hex_r
            let u : Fin (sig.arity (eP.symm r)) → Fin S.size :=
              decodeTuple S.size (j - predBlockOffset eP S.size r) (by omega)
            rw [realize_fBigAnd] at hI_blks
            have hIr := hI_blks _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
            rw [realize_fAllVec] at hIr
            have hbp : pBP ctx S Rs r (eS ∘ u) (encD j hjD) :=
              (hBP_exact r u (encD j hjD)).mpr (by rw [hidxD j hjD, tupleIdx_decodeTuple]; omega)
            have hIr' := hIr (eS ∘ u)
            simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, memBP,
              memCell, realize_fPred, BoundedFormula.realize_not] at hIr'
            have hU1 : fAppend env (eS ∘ u) ∘ (fun i ↦ Fin.natAdd _ i) = eS ∘ u :=
              funext fun i ↦ fAppend_natAdd _ _ i
            have hP1 : fAppend env (eS ∘ u) ∘
                (fun i ↦ Fin.castAdd _ (shift ctx.D (ctx.D + 1) (by omega) i.castSucc)) =
                encD j hjD :=
              funext fun i ↦ by
                simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshP i
            have hT1 : fAppend env (eS ∘ u) ∘
                (fun i ↦ Fin.castAdd _ (shift 0 ctx.D (by omega) i)) = t0 :=
              funext fun i ↦ by
                simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshT i
            have hJ1 : fAppend env (eS ∘ u) ∘
                (fun i ↦ Fin.castAdd _ (shift ctx.D (ctx.D + 1) (by omega) i)) = jV :=
              funext fun i ↦ by
                simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshJ i
            simp only [hU1, hP1, hT1, hJ1] at hIr'
            have hpair := hIr' hbp
            have hget : (encodeFinRelStruct eP (S.permute eS))[j]? =
                some ((S.permute eS).rel (eP.symm r) u) := by
              have hlt : j < (encodeFinRelStruct eP (S.permute eS)).length := by
                rw [length_encodeFinRelStruct, show (S.permute eS).size = S.size from rfl]
                exact hj_enc
              rw [List.getElem?_eq_getElem hlt]
              have hg : (encodeFinRelStruct eP (S.permute eS)).getD
                  (predBlockOffset eP S.size r + tupleIdx u) false =
                  (S.permute eS).rel (eP.symm r) u :=
                getD_encodeFinRelStruct_pred eP (S.permute eS) r u
              rw [tupleIdx_decodeTuple, Nat.add_sub_of_le hr_lo,
                List.getD_eq_getElem _ _ hlt] at hg
              exact congrArg some hg
            rw [List.length_map, length_encodeFinRelStruct,
              show (S.permute eS).size = S.size from rfl]
            simp only [hj_enc, ↓reduceIte, hget, Option.map_some]
            cases hbv : (S.permute eS).rel (eP.symm r) u
            · exact hpair.2 (by simpa [FinRelStruct.permute_rel] using hbv)
            · exact hpair.1 (by simpa [FinRelStruct.permute_rel] using hbv)
          · by_cases hj_w : j ≤ wEndIdx
            · rw [realize_fAllVec] at hI_wit
              let pL := encD (encStructLen eP S.size - 1) hLast_lt
              have hshL : fAppend env (fAppend pL pW) ∘
                  (fun i ↦ Fin.natAdd _ (Fin.castAdd ctx.D i)) = pL :=
                funext fun i ↦ by simp only [Function.comp_apply, fAppend_natAdd, fAppend_castAdd]
              have hshW : fAppend env (fAppend pL pW) ∘
                  (fun i ↦ Fin.natAdd _ (Fin.natAdd ctx.D i)) = pW :=
                funext fun i ↦ by simp only [Function.comp_apply, fAppend_natAdd]
              have hshPW : fAppend env (fAppend pL pW) ∘ (fun i ↦ Fin.castAdd (ctx.D + ctx.D)
                  (shift ctx.D (ctx.D + 1) (by omega) i.castSucc)) = encD j hjD :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshP i
              have hshTW : fAppend env (fAppend pL pW) ∘ (fun i ↦ Fin.castAdd (ctx.D + ctx.D)
                  (shift 0 ctx.D (by omega) i)) = t0 :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshT i
              have hshJW : fAppend env (fAppend pL pW) ∘ (fun i ↦ Fin.castAdd (ctx.D + ctx.D)
                  (shift ctx.D (ctx.D + 1) (by omega) i)) = jV :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshJ i
              have hpL_ok : @BoundedFormula.Realize _ (Fin S.size) instS _ _
                  (ctx.prevEnd m le_rfl (fun i ↦ Fin.natAdd _ (Fin.castAdd ctx.D i)))
                  Empty.elim (fAppend env (fAppend pL pW)) := by
                have hL := (hLastEnd pL).mpr (by
                  have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < m) = Finset.univ :=
                    Finset.filter_true_of_mem fun j _ ↦ j.2
                  rw [hidxD _ hLast_lt, hfilt]; simp only [encStructLen_def]; omega)
                cases m with
                | zero =>
                  rw [prevEnd_zero, memDel, hshL]; exact (memDel ctx S Rs (fun i ↦ i) pL).mp hL
                | succ m' =>
                  simp only [prevEnd_succ, realize_fExVec, BoundedFormula.realize_inf,
                    memBP] at hL ⊢
                  obtain ⟨xs, hmx, hbp⟩ := hL
                  refine ⟨xs, ?_, ?_⟩
                  · rw [hMaxV] at hmx ⊢
                    have ha : fAppend pL xs ∘ (fun i ↦ Fin.natAdd ctx.D i) = xs :=
                      funext fun i ↦ fAppend_natAdd _ _ i
                    have hb : fAppend (fAppend env (fAppend pL pW)) xs ∘
                        (fun i ↦ Fin.natAdd _ i) = xs :=
                      funext fun i ↦ fAppend_natAdd _ _ i
                    rw [ha] at hmx; rwa [hb]
                  · convert hbp using 1
                    · funext i; simp [fAppend_natAdd]
                    · funext i; simp only [Function.comp_apply, fAppend_castAdd]
                      exact congrFun hshL i
              have hwStep := hI_wit (fAppend pL pW)
              simp only [BoundedFormula.realize_imp, BoundedFormula.realize_sup, memWE, memCell,
                realize_fEqVec, hLtV, hshL, hshW, hshPW, hshTW, hshJW, pL, hidxD _ hLast_lt,
                hidxD j hjD] at hwStep
              have hdisj := hwStep hpL_ok hpW (by omega) (by
                by_cases hje : j = wEndIdx
                · have htu : tupleIdx (eS.symm ∘ encD j hjD) = tupleIdx (eS.symm ∘ pW) := by
                    rw [hidxD j hjD, hje]
                  exact .inl (funext fun i ↦ eS.symm.injective
                    (congrFun (tupleIdx_injective htu) i))
                · exact .inr (by omega))
              rw [List.length_map, length_encodeFinRelStruct,
                show (S.permute eS).size = S.size from rfl]
              simp only [hj_enc, ↓reduceIte, id_eq]
              have hd_lt : j - encStructLen eP S.size < wLen := by simp only [wLen]; omega
              have hencD1_eq : ∀ {x y : ℕ} (hx : x < S.size ^ (ctx.D + 1))
                  (hy : y < S.size ^ (ctx.D + 1)), x = y → encD1 x hx = encD1 y hy := by
                rintro x _ hx hy rfl; rfl
              have hw_get : w[j - encStructLen eP S.size]? = some (@decide (pCell ctx S Rs ctx.k0
                  (some (ctx.symIn (.inr true))) t0 jV) (Classical.propDecidable _)) := by
                have hltw : j - encStructLen eP S.size < w.length := by simp [w, hd_lt]
                rw [List.getElem?_eq_getElem hltw]
                simp only [w, List.getElem_map]
                apply congrArg some
                apply decide_eq_decide.mpr
                have hval : ((List.finRange wLen)[j - encStructLen eP S.size]'(by
                    simpa using hd_lt)).1 = j - encStructLen eP S.size := by simp
                have hEq : (fun i ↦ eS (decodeTuple S.size
                    (encStructLen eP S.size + ((List.finRange wLen)[j - encStructLen eP S.size]'(by
                      simpa using hd_lt)).1)
                    (by omega) i)) = jV :=
                  hencD1_eq _ hj (by rw [hval]; exact Nat.add_sub_of_le (not_lt.mp hj_enc))
                rw [hEq]
              rw [hw_get]
              simp only [Option.map_some]
              by_cases ht : pCell ctx S Rs ctx.k0 (some (ctx.symIn (.inr true))) t0 jV
              · simp only [ht, decide_true]; exact ht
              · simp only [ht, decide_false]
                rcases hdisj with hF | hT
                · exact hF
                · exact absurd hT ht
            · rw [realize_fAllVec] at hI_tail
              have htail := hI_tail pW
              have hW1 : fAppend env pW ∘ (fun i ↦ Fin.natAdd _ i) = pW :=
                funext fun i ↦ fAppend_natAdd _ _ i
              have hP1 : fAppend env pW ∘ (fun i ↦ Fin.castAdd ctx.D
                  (shift ctx.D (ctx.D + 1) (by omega) i.castSucc)) = encD j hjD :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshP i
              have hT1 : fAppend env pW ∘ (fun i ↦ Fin.castAdd ctx.D
                  (shift 0 ctx.D (by omega) i)) = t0 :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshT i
              have hJ1 : fAppend env pW ∘ (fun i ↦ Fin.castAdd ctx.D
                  (shift ctx.D (ctx.D + 1) (by omega) i)) = jV :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hshJ i
              simp only [BoundedFormula.realize_imp, memWE, hLtV, memCell, hW1, hP1, hT1, hJ1,
                hidxD j hjD] at htail
              rw [List.length_map, length_encodeFinRelStruct,
                show (S.permute eS).size = S.size from rfl]
              simp only [hj_enc, ↓reduceIte, id_eq]
              have hw_len : w.length = wLen := by simp [w]
              rw [List.getElem?_eq_none (by rw [hw_len]; simp only [wLen]; omega)]
              simp only [Option.map_none]
              exact htail hpW (by omega)
    · have hnot0 : ¬ @BoundedFormula.Realize _ (Fin S.size) instS _ _
          (fMin ctx.pLT ctx.hLT (shift ctx.D (ctx.D + 1) (by omega) (Fin.last ctx.D)))
          Empty.elim env := by
        rw [hMin]
        change ¬ (eS.symm ((env ∘ shift ctx.D (ctx.D + 1) (by omega)) (Fin.last ctx.D))).1 = 0
        rw [hshJ, htop_eq]
        exact Nat.ne_of_gt (Nat.div_pos (not_lt.mp hjD) (Nat.pow_pos hSpos))
      have hcell := hHi_none hnot0
      rw [memCell, hshT, hshJ] at hcell
      simp only [MicroCompiled.initMicro_def, k0_def, ↓reduceIte]
      rw [List.getElem?_eq_none (by rw [List.length_map, hinp_len]; omega)]
      exact hcell
  · simp only [hk, ↓reduceIte] at hIk
    rw [realize_fAllVec0] at hIk
    let jV := encD1 j hj
    let env := fAppend t0 jV
    have hshT : env ∘ shift 0 ctx.D (by omega) = t0 := funext fun i ↦ by
      simp [env, shift_apply, fAppend_apply]
    have hshJ : env ∘ shift ctx.D (ctx.D + 1) (by omega) = jV := funext fun i ↦ by
      simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
        show ¬ ctx.D + i.1 < ctx.D by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have hcell := hIk env (by rw [hMinV, hshT]; exact hidxD 0 (Nat.pow_pos hSpos))
    rw [memCell, hshT, hshJ] at hcell
    simp only [MicroCompiled.initMicro_def, show k ≠ ctx.M.eK ctx.Mtm.tm.k₀ from hk, ↓reduceIte,
      List.getElem?_nil]
    exact hcell

private lemma soundness_stepInduction (hS2 : 2 ≤ S.size)
    (eS : Fin S.size ≃ Fin S.size)
    (heS : ∀ x y : Fin S.size, (![x, y] ∘ Fin.cast ctx.hLT) ∈ Rs ctx.pLT ↔ eS.symm x < eS.symm y)
    (inp : List (ctx.Mtm.tm.Γ ctx.Mtm.tm.k₀)) (hinp_lt : inp.length < S.size ^ ctx.D)
    (hInit_match :
      let hSpos : 0 < S.size := by omega
      pCtrl ctx S Rs (ctx.M.initMicro inp).1 (ctx.M.initMicro inp).2.1
        (fun i ↦ eS (decodeTuple S.size 0 (Nat.pow_pos hSpos) i)) ∧
      ∀ (k : Fin ctx.M.nK) (j : ℕ) (hj : j < S.size ^ (ctx.D + 1)),
        pCell ctx S Rs k (((ctx.M.initMicro inp).2.2 k)[j]?)
          (fun i ↦ eS (decodeTuple S.size 0 (Nat.pow_pos hSpos) i))
          (fun i ↦ eS (decodeTuple S.size j hj i)))
    (hStep : @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ 0 ctx.φStep
      Empty.elim Fin.elim0) :
    ∀ (t : ℕ) (ht : t < S.size ^ ctx.D),
      let cfg := (microStep ctx.M.prog)^[t] (ctx.M.initMicro inp)
      pCtrl ctx S Rs cfg.1 cfg.2.1 (fun i ↦ eS (decodeTuple S.size t ht i)) ∧
      ∀ (k : Fin ctx.M.nK) (j : ℕ) (hj : j < S.size ^ (ctx.D + 1)),
        pCell ctx S Rs k ((cfg.2.2 k)[j]?)
          (fun i ↦ eS (decodeTuple S.size t ht i)) (fun i ↦ eS (decodeTuple S.size j hj i)) := by
  have hSpos : 0 < S.size := by omega
  let instS := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs
  have hVec :=
    realize_fVec_order hSpos (fun P t ↦ S.rel P t = true) Rs ctx.pLT ctx.hLT eS heS
  have hMinV {a n} (u : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u u env).1
  have hMaxV {a n} (u : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u u env).2.1
  have hSuccV {a n} (u v : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u v env).2.2.2
  let encD (idx : ℕ) (h : idx < S.size ^ ctx.D) : Fin ctx.D → Fin S.size :=
    fun i ↦ eS (decodeTuple S.size idx h i)
  let encD1 (idx : ℕ) (h : idx < S.size ^ (ctx.D + 1)) : Fin (ctx.D + 1) → Fin S.size :=
    fun i ↦ eS (decodeTuple S.size idx h i)
  have hidxD (idx : ℕ) (h : idx < S.size ^ ctx.D) : tupleIdx (eS.symm ∘ encD idx h) = idx :=
    tupleIdx_encTuple eS idx h
  have hidxD1 (idx : ℕ) (h : idx < S.size ^ (ctx.D + 1)) :
      tupleIdx (eS.symm ∘ encD1 idx h) = idx := tupleIdx_encTuple eS idx h
  rw [φStep_def] at hStep
  rw [realize_fAllVec0] at hStep
  intro t; induction t with
  | zero => intro ht; exact hInit_match
  | succ t iht =>
    intro ht
    have ht' : t < S.size ^ ctx.D := by omega
    obtain ⟨ihC, ihS⟩ := iht ht'
    set cfg := (microStep ctx.M.prog)^[t] (ctx.M.initMicro inp)
    have hnxt_eq :
        (microStep ctx.M.prog)^[t + 1] (ctx.M.initMicro inp) = microStep ctx.M.prog cfg :=
      Function.iterate_succ_apply' (microStep ctx.M.prog) t (ctx.M.initMicro inp)
    rw [hnxt_eq]
    let t1V := encD t ht'; let t2V := encD (t + 1) ht
    let env := fAppend t1V t2V
    have hsh1 : env ∘ shift 0 ctx.D (by omega) = t1V := funext fun i ↦ by
      simp [env, shift_apply, fAppend_apply]
    have hsh2 : env ∘ shift ctx.D ctx.D (by omega) = t2V := funext fun i ↦ by
      simp only [Function.comp_apply, env, shift_apply, fAppend_apply,
        show ¬ ctx.D + i.1 < ctx.D by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have hStep' := hStep env (by rw [hSuccV, hsh1, hsh2, hidxD t ht', hidxD (t + 1) ht])
    rw [BoundedFormula.realize_inf] at hStep'
    obtain ⟨hStC, hStS⟩ := hStep'
    rw [realize_fBigAnd] at hStC hStS
    have hC_cv := hStC _ (List.mem_map.mpr
      ⟨(cfg.1, cfg.2.1), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    have hS_cv := hStS _ (List.mem_map.mpr
      ⟨(cfg.1, cfg.2.1), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    dsimp only at hC_cv hS_cv
    rw [realize_fBigAnd] at hS_cv
    have hlen_cfg (k : Fin ctx.M.nK) : (cfg.2.2 k).length < S.size ^ (ctx.D + 1) := by
      have h1 := length_iterate_microStep_le ctx.M.prog (ctx.M.initMicro inp) t k
      have h0 : ((ctx.M.initMicro inp).2.2 k).length ≤ S.size ^ ctx.D - 1 := by
        simp only [MicroCompiled.initMicro_def]
        split_ifs <;> simp only [List.length_map, List.length_nil] <;> omega
      have h2 : 2 * S.size ^ ctx.D ≤ S.size ^ (ctx.D + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ hS2
      dsimp only [cfg]; omega
    refine ⟨?_, fun k j hj ↦ ?_⟩
    · -- Control step
      rw [microStep_def]; dsimp only
      rcases hpc : cfg.1 with _ | pc
      · rw [hpc] at hC_cv ihC; dsimp at hC_cv
        rw [BoundedFormula.realize_imp, memCtrl, memCtrl, hsh1, hsh2] at hC_cv
        exact hC_cv ihC
      · rw [hpc] at hC_cv ihC; dsimp at hC_cv
        cases hop : ctx.M.prog pc with
        | peek k f next | pop k f next =>
          rw [hop] at hC_cv; dsimp at hC_cv; rw [realize_fAllVec] at hC_cv
          let j0 := encD1 0 (Nat.pow_pos hSpos)
          have hT1 : fAppend env j0 ∘ (fun i ↦ Fin.castAdd (ctx.D + 1)
              (shift 0 ctx.D (by omega) i)) = t1V :=
            funext fun i ↦ by
              simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh1 i
          have hT2 : fAppend env j0 ∘ (fun i ↦ Fin.castAdd (ctx.D + 1)
              (shift ctx.D ctx.D (by omega) i)) = t2V :=
            funext fun i ↦ by
              simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh2 i
          have hJ0 : fAppend env j0 ∘ (fun i ↦ Fin.natAdd _ i) = j0 :=
            funext fun i ↦ fAppend_natAdd _ _ i
          have hAllS := hC_cv j0 (by rw [hMinV, hJ0]; exact hidxD1 0 (Nat.pow_pos hSpos))
          rw [realize_fBigAnd] at hAllS
          let hSym := (cfg.2.2 k).head?
          have hS1 := hAllS _ (List.mem_map.mpr
            ⟨hSym, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
          simp only [BoundedFormula.realize_imp, memCtrl, memCell, hT1, hT2, hJ0] at hS1
          have hhead_eq : (cfg.2.2 k)[0]? = hSym := by dsimp only [hSym]; cases cfg.2.2 k <;> rfl
          have hrh : microReadHead ctx.M.prog (some pc) cfg.2.2 = hSym := by
            simp [microReadHead_def, hop, hSym]
          rw [hrh]
          exact hS1 ihC (hhead_eq ▸ ihS k 0 (Nat.pow_pos hSpos))
        | push _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
          rw [hop] at hC_cv; dsimp at hC_cv
          have hrh : microReadHead ctx.M.prog (some pc) cfg.2.2 = none := by
            simp [microReadHead_def, hop]
          rw [hrh]
          rw [BoundedFormula.realize_imp, memCtrl, memCtrl, hsh1, hsh2] at hC_cv
          exact hC_cv ihC
    · -- Stack step for stack k at position j
      rw [microStep_def]; dsimp only
      have hSk := hS_cv _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      let allSym : List (Option (Fin ctx.M.C)) := Finset.univ.toList
      have hcopy_use (hcp : @BoundedFormula.Realize _ (Fin S.size) instS _ (ctx.D + ctx.D)
          (fAllVec (ctx.D + 1) (fBigAnd (allSym.map fun os ↦
            ctx.rCtrl cfg.1 cfg.2.1 (fun i ↦ Fin.castAdd (ctx.D + 1)
              (shift 0 ctx.D (by omega) i)) ⟹
            ctx.rCell k os (fun i ↦ Fin.castAdd (ctx.D + 1) (shift 0 ctx.D (by omega) i))
              (fun i ↦ Fin.natAdd _ i) ⟹
            ctx.rCell k os (fun i ↦ Fin.castAdd (ctx.D + 1) (shift ctx.D ctx.D (by omega) i))
              (fun i ↦ Fin.natAdd _ i)))) Empty.elim env) :
          pCell ctx S Rs k ((cfg.2.2 k)[j]?) t2V (encD1 j hj) := by
        rw [realize_fAllVec] at hcp; have h1 := hcp (encD1 j hj); rw [realize_fBigAnd] at h1
        have h2 := h1 _ (List.mem_map.mpr
          ⟨(cfg.2.2 k)[j]?, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
        have hT1 : fAppend env (encD1 j hj) ∘ (fun i ↦ Fin.castAdd (ctx.D + 1)
            (shift 0 ctx.D (by omega) i)) = t1V :=
          funext fun i ↦ by
            simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh1 i
        have hT2 : fAppend env (encD1 j hj) ∘ (fun i ↦ Fin.castAdd (ctx.D + 1)
            (shift ctx.D ctx.D (by omega) i)) = t2V :=
          funext fun i ↦ by
            simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh2 i
        have hJ : fAppend env (encD1 j hj) ∘ (fun i ↦ Fin.natAdd _ i) = encD1 j hj :=
          funext fun i ↦ fAppend_natAdd _ _ i
        simp only [BoundedFormula.realize_imp, memCtrl, memCell, hT1, hT2, hJ] at h2
        exact h2 ihC (ihS k j hj)
      rcases hpc : cfg.1 with _ | pc
      · rw [hpc] at hSk hcopy_use ihC; dsimp at hSk
        simp only [microStepStk_def]; exact hcopy_use hSk
      · rw [hpc] at hSk hcopy_use ihC; dsimp at hSk
        cases hop : ctx.M.prog pc with
        | push k' f next =>
          rw [hop] at hSk; dsimp at hSk
          simp only [microStepStk_def, hop]
          by_cases hkk : k' = k
          · simp only [hkk, ↓reduceIte] at hSk ⊢
            rw [BoundedFormula.realize_inf] at hSk
            rcases hSk with ⟨hPush0, hPushS⟩
            cases j with
            | zero =>
              rw [realize_fAllVec] at hPush0
              have hP := hPush0 (encD1 0 hj)
              have hT1 : fAppend env (encD1 0 hj) ∘ (fun i ↦ Fin.castAdd (ctx.D + 1)
                  (shift 0 ctx.D (by omega) i)) = t1V :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh1 i
              have hT2 : fAppend env (encD1 0 hj) ∘ (fun i ↦ Fin.castAdd (ctx.D + 1)
                  (shift ctx.D ctx.D (by omega) i)) = t2V :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh2 i
              have hJ0 : fAppend env (encD1 0 hj) ∘ (fun i ↦ Fin.natAdd _ i) = encD1 0 hj :=
                funext fun i ↦ fAppend_natAdd _ _ i
              simp only [BoundedFormula.realize_imp, hMinV, memCtrl, memCell, hT1, hT2, hJ0,
                hidxD1 0 hj] at hP
              simp only [List.getElem?_cons_zero]
              exact hP trivial ihC
            | succ j' =>
              rw [realize_fAllVec] at hPushS
              have hj' : j' < S.size ^ (ctx.D + 1) := by omega
              have hJ1 : fAppend env (fAppend (encD1 j' hj') (encD1 (j' + 1) hj)) ∘
                  (fun i ↦ Fin.natAdd (ctx.D + ctx.D) (Fin.castAdd (ctx.D + 1) i)) =
                  encD1 j' hj' :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_natAdd, fAppend_castAdd]
              have hJ2 : fAppend env (fAppend (encD1 j' hj') (encD1 (j' + 1) hj)) ∘
                  (fun i ↦ Fin.natAdd (ctx.D + ctx.D) (Fin.natAdd (ctx.D + 1) i)) =
                  encD1 (j' + 1) hj :=
                funext fun i ↦ by simp only [Function.comp_apply, fAppend_natAdd]
              have hT1 : fAppend env (fAppend (encD1 j' hj') (encD1 (j' + 1) hj)) ∘
                  (fun i ↦ Fin.castAdd _ (shift 0 ctx.D (by omega) i)) = t1V :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh1 i
              have hT2 : fAppend env (fAppend (encD1 j' hj') (encD1 (j' + 1) hj)) ∘
                  (fun i ↦ Fin.castAdd _ (shift ctx.D ctx.D (by omega) i)) = t2V :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh2 i
              have hAll := hPushS (fAppend (encD1 j' hj') (encD1 (j' + 1) hj))
                (by rw [hSuccV, hJ1, hJ2, hidxD1 j' hj', hidxD1 (j' + 1) hj])
                (by rw [memCtrl, hT1]; exact ihC)
              rw [realize_fBigAnd] at hAll
              have hres := hAll _ (List.mem_map.mpr
                ⟨(cfg.2.2 k)[j']?, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
              simp only [BoundedFormula.realize_imp, memCell, hT1, hT2, hJ1, hJ2] at hres
              simp only [List.getElem?_cons_succ]
              exact hres (ihS k j' hj')
          · simp only [hkk, ↓reduceIte] at hSk ⊢; exact hcopy_use hSk
        | pop k' f next =>
          rw [hop] at hSk; dsimp at hSk
          simp only [microStepStk_def, hop]
          by_cases hkk : k' = k
          · simp only [hkk, ↓reduceIte] at hSk ⊢
            rw [BoundedFormula.realize_inf] at hSk
            rcases hSk with ⟨hPopS, hPopM⟩
            by_cases hj1 : j + 1 < S.size ^ (ctx.D + 1)
            · rw [realize_fAllVec] at hPopS
              have hJ1 : fAppend env (fAppend (encD1 j hj) (encD1 (j + 1) hj1)) ∘
                  (fun i ↦ Fin.natAdd (ctx.D + ctx.D) (Fin.castAdd (ctx.D + 1) i)) =
                  encD1 j hj :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_natAdd, fAppend_castAdd]
              have hJ2 : fAppend env (fAppend (encD1 j hj) (encD1 (j + 1) hj1)) ∘
                  (fun i ↦ Fin.natAdd (ctx.D + ctx.D) (Fin.natAdd (ctx.D + 1) i)) =
                  encD1 (j + 1) hj1 :=
                funext fun i ↦ by simp only [Function.comp_apply, fAppend_natAdd]
              have hT1 : fAppend env (fAppend (encD1 j hj) (encD1 (j + 1) hj1)) ∘
                  (fun i ↦ Fin.castAdd _ (shift 0 ctx.D (by omega) i)) = t1V :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh1 i
              have hT2 : fAppend env (fAppend (encD1 j hj) (encD1 (j + 1) hj1)) ∘
                  (fun i ↦ Fin.castAdd _ (shift ctx.D ctx.D (by omega) i)) = t2V :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh2 i
              have hAll := hPopS (fAppend (encD1 j hj) (encD1 (j + 1) hj1))
                (by rw [hSuccV, hJ1, hJ2, hidxD1 j hj, hidxD1 (j + 1) hj1])
                (by rw [memCtrl, hT1]; exact ihC)
              rw [realize_fBigAnd] at hAll
              have htail_eq : (cfg.2.2 k).tail[j]? = (cfg.2.2 k)[j + 1]? := by
                cases cfg.2.2 k <;> rfl
              rw [htail_eq]
              have hres := hAll _ (List.mem_map.mpr
                ⟨(cfg.2.2 k)[j + 1]?, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
              simp only [BoundedFormula.realize_imp, memCell, hT1, hT2, hJ1, hJ2] at hres
              exact hres (ihS k (j + 1) hj1)
            · rw [realize_fAllVec] at hPopM
              have hP := hPopM (encD1 j hj)
              have hT1 : fAppend env (encD1 j hj) ∘ (fun i ↦ Fin.castAdd (ctx.D + 1)
                  (shift 0 ctx.D (by omega) i)) = t1V :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh1 i
              have hT2 : fAppend env (encD1 j hj) ∘ (fun i ↦ Fin.castAdd (ctx.D + 1)
                  (shift ctx.D ctx.D (by omega) i)) = t2V :=
                funext fun i ↦ by
                  simp only [Function.comp_apply, fAppend_castAdd]; exact congrFun hsh2 i
              have hJ : fAppend env (encD1 j hj) ∘ (fun i ↦ Fin.natAdd _ i) = encD1 j hj :=
                funext fun i ↦ fAppend_natAdd _ _ i
              simp only [BoundedFormula.realize_imp, hMaxV, memCtrl, memCell, hT1, hT2, hJ,
                hidxD1 j hj] at hP
              have hnone : (cfg.2.2 k).tail[j]? = none := List.getElem?_eq_none (by
                have := hlen_cfg k; simp only [List.length_tail]; omega)
              rw [hnone]
              exact hP (by omega) ihC
          · simp only [hkk, ↓reduceIte] at hSk ⊢; exact hcopy_use hSk
        | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
          rw [hop] at hSk; dsimp at hSk
          simp only [microStepStk_def, hop]; exact hcopy_use hSk

end PrivateHelpers

/-- Soundness of Fagin's tableau sentence on structures of size `≥ 2`: if `S` models
`ctx.esoSentence`, then the existentially chosen linear order and tableau predicates extract a
valid witness bitstring `w` accepted by `ctx.Mtm` on the permuted structure `S'`, hence `S ∈ K`.
-/
theorem models_imp_mem {sig : RelSignature.{0}} {m : ℕ} {eP : sig.Pred ≃ Fin m}
    (ctx : FaginTableauCtx eP) (K : Set (FinRelStruct sig)) (hiso : IsIsoClosed K)
    (hK : ∀ S : FinRelStruct sig, S ∈ K ↔
      ∃ w : List Bool, w.length ≤ ctx.q.eval (encodeFinRelStruct eP S).length ∧
        ctx.V (S, w) = true)
    (S : FinRelStruct sig) (hS2 : 2 ≤ S.size)
    (hMod : ctx.esoSentence.Models S.toRelInstance) : S ∈ K := by
  have hSpos : 0 < S.size := by omega
  rw [esoSentence_def] at hMod
  rw [S.models_existsSO_iff] at hMod
  rcases hMod with ⟨Rs, hRs⟩
  let instS := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs
  simp only [BoundedFormula.realize_inf] at hRs
  rcases hRs with ⟨⟨⟨⟨⟨⟨⟨⟨hOrd, hUP⟩, hDel⟩, hBlocks⟩, hWE⟩, hFunc⟩, hInit⟩, hStep⟩, hAcc⟩
  rw [φOrd_def, realize_fStrictOrd] at hOrd
  obtain ⟨e, he_ord⟩ := strictOrder_rank_equiv
    (fun x y : Fin S.size ↦ (![x, y] ∘ Fin.cast ctx.hLT) ∈ Rs ctx.pLT)
    hOrd.1 hOrd.2.1 hOrd.2.2
  have hcardS : Fintype.card (Fin S.size) = S.size := Fintype.card_fin S.size
  let eS : Fin S.size ≃ Fin S.size := (finCongr hcardS).symm.trans e
  have heS : ∀ x y : Fin S.size,
      (![x, y] ∘ Fin.cast ctx.hLT) ∈ Rs ctx.pLT ↔ eS.symm x < eS.symm y := by
    intro x y
    have h1 := he_ord (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [h1]; simp only [eS, Equiv.symm_trans_apply, Equiv.symm_symm, Fin.lt_def,
      finCongr_apply, Fin.val_cast]
  have hVec :=
    realize_fVec_order hSpos (fun P t ↦ S.rel P t = true) Rs ctx.pLT ctx.hLT eS heS
  have hMinV {a n} (u : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u u env).1
  have hMaxV {a n} (u : Fin a → Fin n) (env : Fin n → Fin S.size) := (hVec a u u env).2.1
  let S' : FinRelStruct sig := S.permute eS
  have hSiso : S.toRelInstance.Isomorphic S'.toRelInstance :=
    S.toRelInstance_isomorphic_permute eS
  obtain ⟨hUP_ex, hDel_ex, hBP_ex, hLastEnd, pW, hpW, hwEnd_ge, hwEnd_lt⟩ :=
    soundness_inputLayout ctx S Rs hS2 eS heS hUP hDel hBlocks hWE
  have hInit_match :=
    soundness_initRow ctx S Rs hS2 eS heS hUP_ex hDel_ex hBP_ex hLastEnd pW hpW hwEnd_ge hwEnd_lt
      hInit
  let wEndIdx := tupleIdx (eS.symm ∘ pW)
  let wLen := wEndIdx + 1 - encStructLen eP S.size
  have hpow_le : S.size ^ ctx.D < S.size ^ (ctx.D + 1) := by
    rw [pow_succ]; exact lt_mul_of_one_lt_right (Nat.pow_pos hSpos) (by omega)
  let w : List Bool := (List.finRange wLen).map fun d ↦
    @decide (pCell ctx S Rs ctx.k0 (some (ctx.symIn (.inr true)))
      (fun i ↦ eS (decodeTuple S.size 0 (Nat.pow_pos hSpos) i))
      (fun i ↦ eS (decodeTuple S.size (encStructLen eP S.size + d.1) (by omega) i)))
      (Classical.propDecidable _)
  let inp : List (ctx.Mtm.tm.Γ ctx.Mtm.tm.k₀) :=
    (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool) (S', w)).map
      ctx.Mtm.inputAlphabet.symm
  have hinp_len : inp.length = wEndIdx + 1 := by
    simp only [inp, List.length_map, length_encodeProdList, length_encodeFinRelStruct,
      show S'.size = S.size from rfl, id_eq, w, List.length_finRange, wLen]; omega
  have hRun :=
    soundness_stepInduction ctx S Rs hS2 eS heS inp (by omega) hInit_match hStep
  -- Uniqueness of Ctrl and Cell
  rw [φFunc_def] at hFunc
  simp only [BoundedFormula.realize_inf] at hFunc
  rcases hFunc with ⟨⟨_, hCtrl_uniq⟩, hCell_all⟩
  rw [realize_fAllVec0] at hCtrl_uniq
  rw [realize_fBigAnd] at hCell_all
  have hCtrl_u : ∀ (t : Fin ctx.D → Fin S.size)
      (cv₁ cv₂ : Option (Fin ctx.M.nPC) × Fin ctx.M.nσ),
      pCtrl ctx S Rs cv₁.1 cv₁.2 t → pCtrl ctx S Rs cv₂.1 cv₂.2 t → cv₁ = cv₂ := by
    intro t cv₁ cv₂ h1 h2; by_contra hne
    have hu := hCtrl_uniq t; rw [realize_fBigAnd] at hu
    have hbad := hu _ (List.mem_flatMap.mpr ⟨cv₁, Finset.mem_toList.mpr (Finset.mem_univ _),
      List.mem_map.mpr ⟨cv₂, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
        by simp [Ne.symm hne]⟩, rfl⟩⟩)
    rw [BoundedFormula.realize_not, BoundedFormula.realize_inf, memCtrl, memCtrl] at hbad
    exact hbad ⟨h1, h2⟩
  have hCell_u : ∀ (k : Fin ctx.M.nK) (t : Fin ctx.D → Fin S.size)
      (j : Fin (ctx.D + 1) → Fin S.size) (os₁ os₂ : Option (Fin ctx.M.C)),
      pCell ctx S Rs k os₁ t j → pCell ctx S Rs k os₂ t j → os₁ = os₂ := by
    intro k t j os₁ os₂ h1 h2; by_contra hne
    have hk := hCell_all _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    rw [BoundedFormula.realize_inf] at hk
    have hk2 := hk.2; rw [realize_fAllVec0] at hk2
    have hu := hk2 (fAppend t j); rw [realize_fBigAnd] at hu
    have hbad := hu _ (List.mem_flatMap.mpr ⟨os₁, Finset.mem_toList.mpr (Finset.mem_univ _),
      List.mem_map.mpr ⟨os₂, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
        by simp [Ne.symm hne]⟩, rfl⟩⟩)
    rw [BoundedFormula.realize_not, BoundedFormula.realize_inf, memCell, memCell] at hbad
    have hshT : fAppend t j ∘ shift 0 ctx.D (by omega) = t := funext fun i ↦ by
      simp [shift_apply, fAppend_apply]
    have hshJ : fAppend t j ∘ shift ctx.D (ctx.D + 1) (by omega) = j := funext fun i ↦ by
      simp only [Function.comp_apply, shift_apply, fAppend_apply,
        show ¬ ctx.D + i.1 < ctx.D by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    rw [hshT, hshJ] at hbad
    exact hbad ⟨h1, h2⟩
  -- Final row acceptance
  let tMax := S.size ^ ctx.D - 1
  have htMax : tMax < S.size ^ ctx.D := Nat.sub_lt (Nat.pow_pos hSpos) Nat.one_pos
  obtain ⟨hFinC, hFinS⟩ := hRun tMax htMax
  rw [φAcc_def] at hAcc
  rw [realize_fAllVec0] at hAcc
  let tMV : Fin ctx.D → Fin S.size := fun i ↦ eS (decodeTuple S.size tMax htMax i)
  let j0V : Fin (ctx.D + 1) → Fin S.size := fun i ↦ eS (decodeTuple S.size 0 (Nat.pow_pos hSpos) i)
  let envA := fAppend tMV j0V
  have hshTA : envA ∘ shift 0 ctx.D (by omega) = tMV := funext fun i ↦ by
    simp [envA, shift_apply, fAppend_apply]
  have hshJA : envA ∘ shift ctx.D (ctx.D + 1) (by omega) = j0V := funext fun i ↦ by
    simp only [Function.comp_apply, envA, shift_apply, fAppend_apply,
      show ¬ ctx.D + i.1 < ctx.D by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp)
  have htMV_idx : tupleIdx (eS.symm ∘ tMV) = tMax := by
    have : eS.symm ∘ tMV = decodeTuple S.size tMax htMax := funext fun i ↦ eS.symm_apply_apply _
    rw [this, tupleIdx_decodeTuple]
  have hj0V_idx : tupleIdx (eS.symm ∘ j0V) = 0 := by
    have : eS.symm ∘ j0V = decodeTuple S.size 0 (Nat.pow_pos hSpos) :=
      funext fun i ↦ eS.symm_apply_apply _
    rw [this, tupleIdx_decodeTuple]
  have hA_res := hAcc envA
    (by rw [hMaxV, hshTA, htMV_idx]; exact Nat.sub_add_cancel (Nat.pow_pos hSpos))
    (by rw [hMinV, hshJA]; exact hj0V_idx)
  simp only [BoundedFormula.realize_inf] at hA_res
  rcases hA_res with ⟨hHalt_or, hAcc_or⟩
  rw [realize_fBigOr] at hHalt_or hAcc_or
  rcases hHalt_or with ⟨_, hvm, hvCtrl⟩
  rcases List.mem_map.mp hvm with ⟨vH, _, rfl⟩
  have hvEq := hCtrl_u tMV
    (((microStep ctx.M.prog)^[tMax] (ctx.M.initMicro inp)).1,
      ((microStep ctx.M.prog)^[tMax] (ctx.M.initMicro inp)).2.1)
    (none, vH) hFinC (by rwa [memCtrl, hshTA] at hvCtrl)
  have hHalt1 : ((microStep ctx.M.prog)^[tMax] (ctx.M.initMicro inp)).1 = none :=
    (Prod.ext_iff.mp hvEq).1
  rcases hAcc_or with ⟨_, hcm, hcCell⟩
  rcases List.mem_map.mp hcm with ⟨cAcc, hcFilt, rfl⟩
  have hcEv : ctx.M.ev ctx.Mtm.tm.k₁ cAcc = some (ctx.Mtm.outputAlphabet.symm true) := by
    simpa using (List.mem_filter.mp hcFilt).2
  have hcEq := hCell_u ctx.k1 tMV j0V _ (some cAcc) (hFinS ctx.k1 0 (Nat.pow_pos hSpos))
    (by rwa [memCell, hshTA, hshJA] at hcCell)
  have hHead1 : (((microStep ctx.M.prog)^[tMax] (ctx.M.initMicro inp)).2.2 ctx.k1).head?.bind
      (ctx.M.ev ctx.Mtm.tm.k₁) = some (ctx.Mtm.outputAlphabet.symm true) := by
    have hhd0 : (((microStep ctx.M.prog)^[tMax] (ctx.M.initMicro inp)).2.2 ctx.k1).head? =
        (((microStep ctx.M.prog)^[tMax] (ctx.M.initMicro inp)).2.2 ctx.k1)[0]? := by
      cases ((microStep ctx.M.prog)^[tMax] (ctx.M.initMicro inp)).2.2 ctx.k1 <;> rfl
    rw [hhd0, hcEq, Option.bind_some, hcEv]
  have hout := ctx.M.simulate_outputsInTime (ctx.Mtm.outputsFun (S', w))
  have hCfgEq := microCompiled_halt_unique ctx.M (ctx.M.initMicro inp) hHalt1 hout.1
  have hOutEq : some (ctx.Mtm.outputAlphabet.symm
      (decide (w.length ≤ ctx.q.eval (encodeFinRelStruct eP S').length) && ctx.V (S', w))) =
      some (ctx.Mtm.outputAlphabet.symm true) := by
    have h2 : (((microStep ctx.M.prog)^[ctx.M.maxDepth * ctx.Mtm.time.eval
        (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool) (S', w)).length]
        (ctx.M.initMicro inp)).2.2 ctx.k1).head?.bind (ctx.M.ev ctx.Mtm.tm.k₁) =
        (List.map ctx.Mtm.outputAlphabet.invFun (Computability.encodeBool
          (decide (w.length ≤ ctx.q.eval (encodeFinRelStruct eP S').length) &&
            ctx.V (S', w)))).head? := hout.2
    rw [← hCfgEq, hHead1] at h2
    simpa [Computability.encodeBool] using h2.symm
  have hV'true :
      (decide (w.length ≤ ctx.q.eval (encodeFinRelStruct eP S').length) && ctx.V (S', w)) = true :=
    ctx.Mtm.outputAlphabet.symm.injective (Option.some.inj hOutEq)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hV'true
  exact (hiso S S' hSiso).mpr ((hK S').mpr ⟨w, hV'true.1, hV'true.2⟩)

end FaginTableauCtx

end Logic.LindstromFaginJankov
