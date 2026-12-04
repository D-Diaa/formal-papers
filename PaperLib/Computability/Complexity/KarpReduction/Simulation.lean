module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Mathlib.Computability.RE

import PaperLib.Computability.Halting.Completeness
import Mathlib.Computability.Halting
import TauCeti.Computability.Primrec.Bitwise

import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Universal TM2 Simulation, $\mathrm{NP}$ Computability, and Halting-Set Separations

This module compiles any finite multi-stack Turing machine (`Turing.FinTM2`) into a primitive
recursive universal step function to prove that `Turing.TM2Computable` maps are
recursion-theoretically `Computable` (`Turing.TM2Computable.computable_of_encoding`,
`Turing.TM2Computable.computable`). It then establishes that every set in
`Computability.InNP encodingNatBool.encode` is decidable
(`Computability.InNP.computablePred_encodeNat`), shows that parity `{n : ℕ | Even n}` lies in
`Computability.InP` and `Computability.InNP`, and separates the diagonal halting set from both
`Computability.InNP` and `Computability.InP`, yielding explicit non-vacuity witnesses for both
classes.

## Main declarations

- `Turing.TM2Computable.computable_of_encoding`, `Turing.TM2Computable.computable`: universal
  multi-stack simulation proving that every `Turing.TM2Computable` function with computable
  encoding/decoding (in particular over binary natural-number encodings) is recursion-theoretically
  `Computable`.
- `Computability.InNP.computablePred_encodeNat`: bounded witness search proving every `InNP`
  predicate over binary natural-number encodings is `ComputablePred`.
- `Computability.inP_even_encodeNat`, `Computability.inNP_even_encodeNat`: explicit linear-time
  membership of `{n : ℕ | Even n}` in `InP` and `InNP`.
- `Computability.not_inNP_diagonalHalting_encodeNat`,
  `Computability.not_inP_diagonalHalting_encodeNat`, `Computability.exists_inP_and_not_inP`,
  `Computability.exists_inNP_and_not_inNP`: separation of the diagonal halting set from `InNP`
  and `InP` and non-vacuity witnesses for both complexity classes.
-/

public section

namespace Turing

open Computability StateTransition

private lemma primrec_fin_dom {n : ℕ} {β : Type*} [Primcodable β] (f : Fin n → β) :
    Primrec f :=
  Primrec.option_some_iff.mp
    ((Primrec.list_getElem?.comp (Primrec.const (List.ofFn f)) Primrec.fin_val).of_eq
      fun i ↦ by simp)

private lemma primrec_fin_dom_opt {m n : ℕ} {β : Type*} [Primcodable β]
    (f : Fin m → Option (Fin n) → β) : Primrec₂ f :=
  Primrec.fin_curry₁.mpr fun i ↦
    (Primrec.option_casesOn Primrec.id (Primrec.const (f i none))
      ((primrec_fin_dom fun j ↦ f i (some j)).comp Primrec.snd).to₂).of_eq
      fun o ↦ by cases o <;> rfl

private lemma primrec_update_fin {α β : Type*} [Primcodable α] [Primcodable β] {n : ℕ}
    (i : Fin n) {f : α → Fin n → β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ Function.update (f a) i (g a)) :=
  Primrec.fin_curry.mpr <| Primrec₂.swap <| Primrec.fin_curry₁.mpr fun j ↦ by
    by_cases h : j = i
    · exact h ▸ hg.of_eq fun a ↦ (Function.update_self j (g a) (f a)).symm
    · exact (Primrec.fin_app.comp hf (Primrec.const j)).of_eq fun a ↦ by simp [h]

private lemma primrec_fintype_dom {α β : Type*} [Primcodable α] [Primcodable β] [Finite α]
    (f : α → β) : Primrec f := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨e⟩ := Fintype.truncEquivFin α
  let tbl : List (α × β) := (List.finRange (Fintype.card α)).map fun i ↦ (e.symm i, f (e.symm i))
  have hp : PrimrecRel (fun (p : α × β) (a : α) ↦ p.1 = a) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hflt : Primrec (fun a : α ↦ ((tbl.filter fun p ↦ decide (p.1 = a)).head?).map Prod.snd) :=
    Primrec.option_map (Primrec.list_head?.comp
      (hp.listFilter.comp (Primrec.const tbl) Primrec.id)) (Primrec.snd.comp Primrec.snd).to₂
  refine Primrec.option_some_iff.mp (hflt.of_eq fun a ↦ ?_)
  have hmem : (a, f a) ∈ tbl := by
    simp only [tbl, List.mem_map, List.mem_finRange, true_and]; exact ⟨e a, by simp⟩
  rcases hfl : tbl.filter (fun p ↦ decide (p.1 = a)) with _ | ⟨⟨a', b'⟩, ps⟩
  · exfalso
    have h : (a, f a) ∈ tbl.filter (fun p ↦ decide (p.1 = a)) :=
      List.mem_filter.mpr ⟨hmem, by simp⟩
    rw [hfl] at h; cases h
  · have hmem' : (a', b') ∈ tbl.filter (fun p ↦ decide (p.1 = a)) := by simp [hfl]
    rcases List.mem_filter.mp hmem' with ⟨hpt, hpa⟩
    obtain rfl : a' = a := of_decide_eq_true hpa
    rcases List.mem_map.mp hpt with ⟨i, _, hi⟩
    injection hi with h1 h2
    rw [hfl, ← h2, h1]; rfl

private abbrev UniCfg (nK nΛ nσ C : ℕ) :=
  Option (Fin nΛ) × Fin nσ × (Fin nK → List (Fin C))

private def uniStepAux {nK nΛ nσ C : ℕ} :
    TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) →
      Fin nσ → (Fin nK → List (Fin C)) → UniCfg nK nΛ nσ C
  | .push k f q, v, S => uniStepAux q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => uniStepAux q (f v (S k).head?) S
  | .pop k f q, v, S => uniStepAux q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => uniStepAux q (a v) S
  | .branch c q₁ q₂, v, S => cond (c v) (uniStepAux q₁ v S) (uniStepAux q₂ v S)
  | .goto l, v, S => (some (l v), v, S)
  | .halt, v, S => (none, v, S)

private lemma primrec_uniStepAux {nK nΛ nσ C : ℕ}
    (q : TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : Primrec₂ (uniStepAux q) := by
  induction q with
  | push k f q ih =>
    exact ih.comp Primrec.fst (primrec_update_fin k Primrec.snd
      (Primrec.list_cons.comp ((primrec_fin_dom f).comp Primrec.fst)
        (Primrec.fin_app.comp Primrec.snd (Primrec.const k))))
  | peek k f q ih =>
    exact ih.comp ((primrec_fin_dom_opt f).comp Primrec.fst
      (Primrec.list_head?.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const k)))) Primrec.snd
  | pop k f q ih =>
    exact ih.comp ((primrec_fin_dom_opt f).comp Primrec.fst
      (Primrec.list_head?.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const k))))
      (primrec_update_fin k Primrec.snd
        (Primrec.list_tail.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const k))))
  | load a q ih => exact ih.comp ((primrec_fin_dom a).comp Primrec.fst) Primrec.snd
  | branch c q₁ q₂ ih₁ ih₂ => exact Primrec.cond ((primrec_fin_dom c).comp Primrec.fst) ih₁ ih₂
  | goto l =>
    exact Primrec.pair (Primrec.option_some.comp ((primrec_fin_dom l).comp Primrec.fst))
      (Primrec.pair Primrec.fst Primrec.snd)
  | halt => exact Primrec.pair (Primrec.const none) (Primrec.pair Primrec.fst Primrec.snd)

private def uniStep {nK nΛ nσ C : ℕ}
    (m : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) :
    UniCfg nK nΛ nσ C → Option (UniCfg nK nΛ nσ C)
  | (none, _, _) => none
  | (some l, v, S) => some (uniStepAux (m l) v S)

private lemma primrec_uniStep {nK nΛ nσ C : ℕ}
    (m : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : Primrec (uniStep m) := by
  have hm : Primrec₂ (fun (l : Fin nΛ) (p : Fin nσ × (Fin nK → List (Fin C))) ↦
      some (uniStepAux (m l) p.1 p.2)) :=
    Primrec.fin_curry₁.mpr fun l ↦ Primrec.option_some.comp (primrec_uniStepAux (m l))
  exact (Primrec.option_casesOn Primrec.fst (Primrec.const none)
    (hm.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).of_eq
    fun ⟨ol, _, _⟩ ↦ by cases ol <;> rfl

private def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushCount q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => stmtPushCount q₁ + stmtPushCount q₂
  | .goto _ | .halt => 0

private def stmtPushLookup {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (stmtPushCount q) → σ → Option (Γ k)
  | .push k' f q, i, s =>
    Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ stmtPushLookup k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => stmtPushLookup k q i s
  | .branch _ q₁ q₂, i, s =>
    Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ stmtPushLookup k q₁ j s) (fun j ↦ stmtPushLookup k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

private abbrev RawSym (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (stmtPushCount (tm.m l)) × tm.σ)

private instance instFintypeRawSym (tm : FinTM2) : Fintype (RawSym tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

private def evalRawSym (tm : FinTM2) (k : tm.K) : RawSym tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; stmtPushLookup k (tm.m l) idx s

private def compileStmtAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (stmtPushCount q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
  | .push k _ q, mkC =>
    .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (compileStmtAux eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtAux eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtAux eK eΛ eσ ev q mkC)
  | .load a q, mkC =>
    .load (fun sv ↦ eσ (a (eσ.symm sv))) (compileStmtAux eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC =>
    .branch (fun sv ↦ c (eσ.symm sv))
      (compileStmtAux eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (compileStmtAux eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
  | .halt, _ => .halt

private def decodeCfg {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) (u : UniCfg nK nΛ nσ C) : TM2.Cfg Γ Λ σ :=
  ⟨u.1.map eΛ.symm, eσ.symm u.2.1, fun k ↦ (u.2.2 (eK k)).filterMap (ev k)⟩

private lemma uniStepAux_sound {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (stmtPushCount q) × σ → Fin C)
    (hmk : ∀ (i : Fin (stmtPushCount q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = stmtPushLookup k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (uniStepAux (compileStmtAux eK eΛ eσ ev q mkC) v S).2.2 (eK k) →
      (ev k c).isSome) ∧
    decodeCfg eK eΛ eσ ev (uniStepAux (compileStmtAux eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [compileStmtAux, uniStepAux, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [stmtPushLookup] using hmk (Fin.last (stmtPushCount q)) (eσ.symm v) k
    have hS' : ∀ k' c,
        c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (stmtPushCount q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (stmtPushCount q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          stmtPushLookup k' q j s := fun j s k' ↦ by
      simpa [stmtPushLookup] using hmk j.castSucc s k'
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [compileStmtAux, uniStepAux, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    dsimp only [compileStmtAux, uniStepAux, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [htail]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [compileStmtAux, uniStepAux, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [compileStmtAux, uniStepAux, TM2.stepAux]
    cases hc : c (eσ.symm v)
    · dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.natAdd (stmtPushCount q₁) j) s k'
    · dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.castAdd (stmtPushCount q₂) j) s k'
  | goto _ | halt => exact ⟨hS, by simp [compileStmtAux, uniStepAux, TM2.stepAux, decodeCfg]⟩

/-- Every `TM2Computable` function between `Primcodable` types with a computable input encoding
`ea` and a computable left-inverse output decoder `dec` is recursion-theoretically `Computable`. -/
theorem TM2Computable.computable_of_encoding {α β αΓ βΓ : Type}
    [Primcodable α] [Primcodable β] [Primcodable αΓ] [Primcodable βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hea : _root_.Computable ea) {dec : List βΓ → β} (hdec : _root_.Computable dec)
    (hdec_eb : ∀ b, dec (eb b) = b) (hM : TM2Computable ea eb f) : _root_.Computable f := by
  classical
  let tm := hM.tm
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ hM.inputAlphabet
  obtain ⟨eK⟩ := Fintype.truncEquivFin tm.K
  obtain ⟨eΛ⟩ := Fintype.truncEquivFin tm.Λ
  obtain ⟨eσ⟩ := Fintype.truncEquivFin tm.σ
  obtain ⟨eC⟩ := Fintype.truncEquivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtAux eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let inSym : αΓ → Fin C := fun x ↦ eC (.inl (hM.inputAlphabet.symm x))
  let outSym : Fin C → Option βΓ := fun c ↦ (ev tm.k₁ c).map hM.outputAlphabet
  let initUni : List αΓ → UniCfg nK nΛ nσ C := fun w ↦
    (some (eΛ tm.main), eσ tm.initialState,
      Function.update (fun _ : Fin nK ↦ ([] : List (Fin C))) (eK tm.k₀) (w.map inSym))
  have hinit_prim : Primrec initUni :=
    Primrec.pair (Primrec.const (some (eΛ tm.main)))
      (Primrec.pair (Primrec.const (eσ tm.initialState))
        (primrec_update_fin (eK tm.k₀) (Primrec.const (fun _ : Fin nK ↦ ([] : List (Fin C))))
          (Primrec.list_map Primrec.id ((primrec_fintype_dom inSym).comp Primrec.snd).to₂)))
  let stepOrKeep : UniCfg nK nΛ nσ C → UniCfg nK nΛ nσ C := fun u ↦ (uniStep mUni u).getD u
  have hiter_prim : Primrec₂ (fun (w : List αΓ) (t : ℕ) ↦ stepOrKeep^[t] (initUni w)) :=
    Primrec.nat_iterate Primrec.snd (hinit_prim.comp Primrec.fst)
      ((Primrec.option_getD.comp (primrec_uniStep mUni) Primrec.id).comp Primrec.snd).to₂
  let extract : UniCfg nK nΛ nσ C → Option (List βΓ) := fun u ↦
    Option.casesOn u.1 (some ((u.2.2 (eK tm.k₁)).filterMap outSym)) fun _ ↦ none
  have hextract_prim : Primrec extract :=
    Primrec.option_casesOn Primrec.fst
      (Primrec.option_some.comp (Primrec.listFilterMap
        (Primrec.fin_app.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (eK tm.k₁)))
        ((primrec_fin_dom outSym).comp Primrec.snd).to₂))
      (Primrec.const none).to₂
  have hprobe : Computable₂ (fun (a : α) (t : ℕ) ↦ extract (stepOrKeep^[t] (initUni (ea a)))) :=
    hextract_prim.to_comp.comp (hiter_prim.to_comp.comp (hea.comp Computable.fst) Computable.snd)
  refine Partrec.of_eq ((Partrec.rfindOpt hprobe).map (hdec.comp Computable.snd).to₂) fun a ↦ ?_
  have hmono : ∀ {w : List βΓ} {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      w ∈ extract (stepOrKeep^[t₁] (initUni (ea a))) →
      w ∈ extract (stepOrKeep^[t₂] (initUni (ea a))) := by
    intro w t₁ t₂ hle hw
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
    induction d with
    | zero => simpa using hw
    | succ d ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply']
      rcases hu : stepOrKeep^[t₁ + d] (initUni (ea a)) with ⟨_ | l, v, S⟩
      · rw [hu] at ih; exact ih
      · rw [hu] at ih; cases ih
  have hsim : ∀ (t : ℕ) (u : UniCfg nK nΛ nσ C) (c : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (∀ k ch, ch ∈ u.2.2 (eK k) → (ev k ch).isSome) →
      decodeCfg eK eΛ eσ ev u = c →
      (flip bind (TM2.step tm.m))^[t] (some c) =
        some (haltList tm ((eb (f a)).map hM.outputAlphabet.invFun)) →
      extract (stepOrKeep^[t] u) = some (eb (f a)) := by
    intro t; induction t with
    | zero =>
      intro u c _ hdec h0
      obtain rfl : c = haltList tm ((eb (f a)).map hM.outputAlphabet.invFun) := Option.some.inj h0
      rcases u with ⟨_ | l, v, S⟩
      · dsimp only [Function.iterate_zero_apply, extract]
        have hstk : (S (eK tm.k₁)).filterMap (ev tm.k₁) =
            (eb (f a)).map hM.outputAlphabet.invFun := by
          simpa [decodeCfg, haltList] using
            congrArg (fun cfg : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ cfg.stk tm.k₁) hdec
        congr 1
        rw [show (S (eK tm.k₁)).filterMap outSym =
            ((S (eK tm.k₁)).filterMap (ev tm.k₁)).map hM.outputAlphabet by
          simp [outSym, List.map_filterMap], hstk]
        simp [Function.comp_def]
      · have hl := congrArg (fun cfg : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ cfg.l) hdec
        simp [decodeCfg, haltList] at hl
    | succ t ih =>
      intro u c hu hdec hst; subst hdec
      rcases u with ⟨_ | l, v, S⟩
      · rw [Function.iterate_succ_apply] at hst
        have hs0 : flip bind (TM2.step tm.m) (some (decodeCfg eK eΛ eσ ev (none, v, S))) = none :=
          rfl
        rw [hs0, iterate_bind_none] at hst; cases hst
      · have hmk : ∀ (i : Fin (stmtPushCount (tm.m (eΛ.symm l)))) (s : tm.σ) (k : tm.K),
            ev k ((fun p : Fin (stmtPushCount (tm.m (eΛ.symm l))) × tm.σ ↦
              eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) (i, s)) =
              stmtPushLookup k (tm.m (eΛ.symm l)) i s := fun i s k ↦ by simp [ev, evalRawSym]
        have ⟨hinv, hdec'⟩ := uniStepAux_sound eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hu
        have hs2 : TM2.step tm.m (decodeCfg eK eΛ eσ ev (some l, v, S)) =
            some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
              (fun k ↦ (S (eK k)).filterMap (ev k))) := rfl
        rw [iterate_bind_some_step _ t hs2] at hst; rw [Function.iterate_succ_apply]
        exact ih (uniStepAux (mUni l) v S) _ hinv hdec' hst
  have hinit_inv : ∀ k ch, ch ∈ (initUni (ea a)).2.2 (eK k) → (ev k ch).isSome := fun k ch hc ↦ by
    dsimp only [initUni] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [Function.update_self] at hc
      rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; simp [ev, inSym, evalRawSym]
    · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : decodeCfg eK eΛ eσ ev (initUni (ea a)) =
      initList tm ((ea a).map hM.inputAlphabet.invFun) := by
    refine cfg_ext (by simp [decodeCfg, initUni, initList])
      (by simp [decodeCfg, initUni, initList]) fun k ↦ ?_
    dsimp only [decodeCfg, initUni]
    by_cases hk : k = tm.k₀
    · subst hk
      rw [Function.update_self, List.filterMap_map]
      have hflt : (ea a).filterMap (ev tm.k₀ ∘ inSym) = (ea a).map hM.inputAlphabet.invFun := by
        have hpt : ∀ x, ev tm.k₀ (inSym x) = some (hM.inputAlphabet.invFun x) := fun x ↦ by
          simp [ev, inSym, evalRawSym]
        induction ea a with
        | nil => rfl
        | cons x xs ih =>
          rw [List.filterMap_cons_some (by simpa using hpt x), List.map_cons, ih]; rfl
      rw [hflt]; simp [initList]
    · rw [Function.update_of_ne (eK.injective.ne hk), List.filterMap_nil]
      simp [initList, hk]
  have hout := hM.outputsFun a
  have hex_at := hsim hout.steps (initUni (ea a)) _ hinit_inv hinit_dec
    (by exact hout.evals_in_steps)
  have hmem_rf : eb (f a) ∈ Nat.rfindOpt (fun t ↦ extract (stepOrKeep^[t] (initUni (ea a)))) :=
    (Nat.rfindOpt_mono hmono).mpr ⟨hout.steps, hex_at⟩
  rw [Part.eq_some_iff.mpr hmem_rf]; simp [hdec_eb]

private lemma encodePosNum_eq_bits (m : PosNum) : encodePosNum m = (m : ℕ).bits := by
  induction m with
  | one => rfl
  | bit0 m ih =>
    simp only [encodePosNum, ih, PosNum.cast_bit0, ← two_mul]
    exact (Nat.bit0_bits (m : ℕ) (Nat.ne_of_gt (PosNum.cast_pos m))).symm
  | bit1 m ih =>
    simp only [encodePosNum, ih, PosNum.cast_bit1, ← two_mul]
    exact (Nat.bit1_bits (m : ℕ)).symm

private lemma encodeNat_eq_bits (n : ℕ) : encodeNat n = n.bits := by
  cases n with
  | zero => rfl
  | succ n =>
    change encodeNum (Nat.succ n : Num) = (n + 1).bits
    cases h : (Nat.succ n : Num) with
    | zero => have := congrArg (fun x : Num ↦ (x : ℕ)) h; simp at this
    | pos m =>
      have hm : (m : ℕ) = n + 1 := by simpa using (congrArg (fun x : Num ↦ (x : ℕ)) h).symm
      simpa [encodeNum, hm] using encodePosNum_eq_bits m

private lemma natBitsAux_iterate : ∀ (t m : ℕ) (acc : List Bool), m ≤ t →
    ((fun p : ℕ × List Bool ↦ cond (p.1 == 0) p (p.1 / 2, p.1.bodd :: p.2))^[t] (m, acc)).2 =
      m.bits.reverse ++ acc
  | 0, m, acc, hm => by obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; rfl
  | t + 1, 0, acc, _ => by
    rw [Function.iterate_succ_apply]
    change ((fun p : ℕ × List Bool ↦ cond (p.1 == 0) p (p.1 / 2, p.1.bodd :: p.2))^[t]
      (0, acc)).2 = _
    simpa using natBitsAux_iterate t 0 acc (Nat.zero_le t)
  | t + 1, m + 1, acc, hm => by
    rw [Function.iterate_succ_apply]
    change ((fun p : ℕ × List Bool ↦ cond (p.1 == 0) p (p.1 / 2, p.1.bodd :: p.2))^[t]
      ((m + 1) / 2, (m + 1).bodd :: acc)).2 = _
    rw [natBitsAux_iterate t ((m + 1) / 2) ((m + 1).bodd :: acc) (by omega)]
    have hbit : m + 1 = Nat.bit (m + 1).bodd ((m + 1).div2) := (Nat.bit_bodd_div2 (m + 1)).symm
    have hbits : (m + 1).bits = (m + 1).bodd :: ((m + 1) / 2).bits := by
      conv_lhs => rw [hbit]
      rw [Nat.bits_append_bit _ _ fun h0 ↦ by
        have := congrArg (Nat.bit (m + 1).bodd) h0
        rw [← hbit] at this; cases hb : (m + 1).bodd <;> [ (rw [hb] at this; cases this); rfl ]]
      rfl
    rw [hbits, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma primrec_encodeNat : Primrec encodeNat := by
  have hstep : Primrec (fun p : ℕ × List Bool ↦
      cond (p.1 == 0) p (p.1 / 2, p.1.bodd :: p.2)) :=
    Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 0)) Primrec.id
      (Primrec.pair (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
        (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.fst) Primrec.snd))
  have hiter : Primrec (fun n : ℕ ↦
      ((fun p : ℕ × List Bool ↦ cond (p.1 == 0) p (p.1 / 2, p.1.bodd :: p.2))^[n]
        (n, [])).2.reverse) :=
    Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const []))
        (hstep.comp Primrec.snd)))
  exact hiter.of_eq fun n ↦ by
    rw [natBitsAux_iterate n n [] le_rfl, List.append_nil, List.reverse_reverse, encodeNat_eq_bits]

/-- Every `TM2Computable encodeNat encodeBool d` decision map on `ℕ` is recursion-theoretically
`Computable`. -/
theorem TM2Computable.computable {d : ℕ → Bool} (h : TM2Computable encodeNat encodeBool d) :
    _root_.Computable d :=
  h.computable_of_encoding primrec_encodeNat.to_comp Primrec.list_headI.to_comp (fun _ ↦ rfl)

private def evenProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool Bool
  | false =>
    .pop false (fun _ o ↦ !(o.getD false))
      (.push true id (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ true)) (.load (fun _ ↦ false) .halt))

private lemma decide_even_eq_not_headD_encodeNat (n : ℕ) :
    decide (Even n) = !((encodeNat n).head?.getD false) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, encodeNat_eq_bits, Nat.even_iff, Nat.mod_two_of_bodd,
    Nat.bodd_eq_bits_head]
  rcases n.bits with _ | ⟨_ | _, bs⟩ <;> simp

private noncomputable def evenNatComputableInPolyTime :
    TM2ComputableInPolyTime encodingNatBool.encode encodeBool (fun n ↦ decide (Even n)) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := evenProg }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 2
  outputsFun n := by
    let L := encodingNatBool.encode n
    have hL : L = encodeNat n := rfl
    have hclr : ∀ (u : List Bool) (res : Bool), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step evenProg))^[s]
          (some ⟨some true, false, fun | false => u | true => [res]⟩) =
          some ⟨none, false, fun | false => [] | true => [res]⟩ := fun u res ↦ by
      induction u with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
    have htot : ∃ s ≤ L.length + 2,
        (flip bind (TM2.step evenProg))^[s]
          (some ⟨some false, false, fun | false => L | true => []⟩) =
          some ⟨none, false, fun | false => [] | true => [decide (Even n)]⟩ := by
      rw [decide_even_eq_not_headD_encodeNat, ← hL]
      have h0 : TM2.step evenProg ⟨some false, false, fun | false => L | true => []⟩ =
          some ⟨some true, false, fun | false => L.tail | true => [!(L.head?.getD false)]⟩ :=
        congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
      rcases exists_iterate_step h0 (hclr L.tail (!(L.head?.getD false))) with ⟨s, hs, hev⟩
      exact ⟨s, hs.trans (by simp only [List.length_tail]; omega), hev⟩
    have hmap_in : List.map (Equiv.refl Bool).invFun (encodingNatBool.encode n) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (Even n))) =
        [decide (Even n)] := List.map_id _
    rw [hmap_in, hmap_out]
    refine outputsInTimeOfExists false true (fun _ ↦ Bool) Bool false Bool false evenProg
      L [decide (Even n)] ((Polynomial.X + Polynomial.C 2 : Polynomial ℕ).eval L.length)
      ⟨some false, false, fun | false => L | true => []⟩
      ⟨none, false, fun | false => [] | true => [decide (Even n)]⟩
      ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
      ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ ?_
    rcases htot with ⟨s, hs, hev⟩; exact ⟨s, hs.trans (by simp), hev⟩

end Turing

namespace Computability

open Turing

private def wordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

private def wordsUpTo (B : ℕ) : List (List Bool) :=
  (List.range (B + 1)).flatMap wordsOfLen

private lemma mem_wordsOfLen {n : ℕ} {w : List Bool} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b bs => cases b <;> simp [wordsOfLen, ih]

private lemma mem_wordsUpTo {B : ℕ} {w : List Bool} : w ∈ wordsUpTo B ↔ w.length ≤ B := by
  simp only [wordsUpTo, List.mem_flatMap, List.mem_range, mem_wordsOfLen]
  exact ⟨fun ⟨k, hk, hw⟩ ↦ by omega, fun hw ↦ ⟨w.length, by omega, rfl⟩⟩

private lemma primrec_wordsOfLen : Primrec wordsOfLen := by
  have hstep : Primrec (fun l : List (List Bool) ↦ l.map (false :: ·) ++ l.map (true :: ·)) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂)
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂)
  refine (Primrec.nat_iterate Primrec.id (Primrec.const [[]]) (hstep.comp Primrec.snd).to₂).of_eq ?_
  intro n; dsimp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun l : List (List Bool) ↦ l.map (false :: ·) ++ l.map (true :: ·))^[n + 1] [[]] = _
    rw [Function.iterate_succ_apply', wordsOfLen, ← ih]

private lemma primrec_wordsUpTo : Primrec wordsUpTo :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (primrec_wordsOfLen.comp Primrec.snd).to₂

private lemma computable_poly_eval (q : Polynomial ℕ) :
    _root_.Computable (fun n : ℕ ↦ q.eval n) := by
  induction q using Polynomial.induction_on with
  | C c => simpa using Computable.const c
  | add p₁ p₂ ih₁ ih₂ => simpa [Polynomial.eval_add] using Primrec.nat_add.to_comp.comp ih₁ ih₂
  | monomial n c ih =>
    simpa [pow_succ, ← mul_assoc] using Primrec.nat_mul.to_comp.comp ih Computable.id

private lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : _root_.Computable f) (hp : Computable₂ p) :
    _root_.Computable (fun a ↦ (f a).any (p a)) := by
  have hsnd₂ : _root_.Computable (fun s : α × (ℕ × (Bool × List β)) ↦ s.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep : Computable₂ (fun (a : α) (s : ℕ × (Bool × List β)) ↦
      (s.2.1 || (s.2.2.head?.map (p a)).getD false, s.2.2.tail)) :=
    Computable.pair
      (Primrec.or.to_comp.comp (Computable.fst.comp hsnd₂)
        (Primrec.option_getD.to_comp.comp
          (Computable.option_map (Primrec.list_head?.to_comp.comp (Computable.snd.comp hsnd₂))
            (hp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)
          (Computable.const false)))
      (Primrec.list_tail.to_comp.comp (Computable.snd.comp hsnd₂))
  have hrec := Computable.fst.comp
    (Computable.nat_rec (Primrec.list_length.to_comp.comp hf)
      (Computable.pair (Computable.const false) hf) hstep)
  refine hrec.of_eq fun a ↦ ?_
  have haux : ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ Bool × List β) (false, f a)
        (fun _ ih ↦ (ih.1 || (ih.2.head?.map (p a)).getD false, ih.2.tail)) n =
        (((f a).take n).any (p a), (f a).drop n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only; rw [ih]
      rcases hd : (f a).drop n with _ | ⟨x, xs⟩
      · have hlen : (f a).length ≤ n := List.drop_eq_nil_iff.mp hd
        have hlen1 : (f a).length ≤ n + 1 := hlen.trans (Nat.le_succ n)
        rw [List.take_of_length_le hlen, List.take_of_length_le hlen1,
          List.drop_eq_nil_iff.mpr hlen1]; simp
      · have hlt : n < (f a).length := by
          by_contra hge; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at hd; cases hd
        have htake : (f a).take (n + 1) = (f a).take n ++ [x] := by
          have h1 := congrArg (List.take (n + 1)) (List.take_append_drop n (f a)).symm
          rw [hd, List.take_append, List.length_take_of_le hlt.le,
            List.take_of_length_le (List.length_take_le n (f a) |>.trans (Nat.le_succ n)),
            Nat.add_sub_cancel_left] at h1
          exact h1
        have hdrop : (f a).drop (n + 1) = xs := by
          rw [← List.drop_drop, hd]; rfl
        simp [htake, hdrop]
  simp [haux (f a).length]

/-- Every set `L ∈ InNP encodingNatBool.encode` over binary natural-number encodings is a
decidable (`ComputablePred`) subset of `ℕ`. -/
theorem InNP.computablePred_encodeNat {L : Set ℕ} (hL : InNP encodingNatBool.encode L) :
    ComputablePred (· ∈ L) := by
  classical
  rcases inNP_iff.mp hL with ⟨q, V, hVP, hVL⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  have henc_pair : Primrec (encodeProdList encodingNatBool.encode (id : List Bool → List Bool)) :=
    (Primrec.list_append.comp
      (Primrec.list_map (Turing.primrec_encodeNat.comp Primrec.fst)
        (Primrec.sumInl.comp Primrec.snd).to₂)
      (Primrec.list_map Primrec.snd (Primrec.sumInr.comp Primrec.snd).to₂)).of_eq
      fun ⟨n, w⟩ ↦ by simp [encodingNatBool]
  have hV_comp : _root_.Computable V :=
    MV.toTM2ComputableInTime.toTM2Computable.computable_of_encoding
      henc_pair.to_comp Primrec.list_headI.to_comp (fun _ ↦ rfl)
  have hwords : _root_.Computable (fun n : ℕ ↦
      wordsUpTo (q.eval (encodingNatBool.encode n).length)) :=
    primrec_wordsUpTo.to_comp.comp
      ((computable_poly_eval q).comp
        (Primrec.list_length.to_comp.comp Turing.primrec_encodeNat.to_comp))
  have hany : _root_.Computable (fun n : ℕ ↦
      (wordsUpTo (q.eval (encodingNatBool.encode n).length)).any (fun w ↦ V (n, w))) :=
    computable_list_any hwords (hV_comp.comp (Computable.pair Computable.fst Computable.snd)).to₂
  refine ComputablePred.computable_iff.mpr ⟨_, hany, funext fun n ↦ propext ?_⟩
  rw [hVL n]; simp [List.any_eq_true, mem_wordsUpTo]

/-- Parity `{n : ℕ | Even n}` belongs to `InP encodingNatBool.encode`. -/
theorem inP_even_encodeNat : InP encodingNatBool.encode {n : ℕ | Even n} :=
  inP_iff.mpr ⟨fun n ↦ decide (Even n), fun _ ↦ by simp,
    computableInPolyTime_iff.mpr ⟨Turing.evenNatComputableInPolyTime⟩⟩

/-- Parity `{n : ℕ | Even n}` belongs to `InNP encodingNatBool.encode`. -/
theorem inNP_even_encodeNat : InNP encodingNatBool.encode {n : ℕ | Even n} :=
  inP_even_encodeNat.inNP

/-- The diagonal halting set `{e : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom}` lies
outside `InNP encodingNatBool.encode`. -/
theorem not_inNP_diagonalHalting_encodeNat :
    ¬ InNP encodingNatBool.encode
      {e : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom} := fun h ↦ by
  have hnot : ¬ ComputablePred
      (fun e : ℕ ↦ ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom) := by
    simpa only [Nat.Partrec.mem_diagonalHaltingSet] using
      Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
  exact hnot h.computablePred_encodeNat

/-- The diagonal halting set `{e : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom}` lies
outside `InP encodingNatBool.encode`. -/
theorem not_inP_diagonalHalting_encodeNat :
    ¬ InP encodingNatBool.encode
      {e : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom} :=
  fun h ↦ not_inNP_diagonalHalting_encodeNat h.inNP

/-- Non-vacuity witness for `InP encodingNatBool.encode`: both positive (`{n | Even n}`) and
negative (diagonal halting) subsets of `ℕ` exist. -/
theorem exists_inP_and_not_inP :
    (∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InP encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ InP encodingNatBool.encode K :=
  ⟨⟨{n : ℕ | Even n}, ⟨0, Even.zero⟩, fun h ↦ by
      have h1 : (1 : ℕ) ∈ ({n : ℕ | Even n} : Set ℕ) := h ▸ Set.mem_univ 1
      exact Nat.not_even_one h1,
    inP_even_encodeNat⟩,
   _, not_inP_diagonalHalting_encodeNat⟩

/-- Non-vacuity witness for `InNP encodingNatBool.encode`: both positive (`{n | Even n}`) and
negative (diagonal halting) subsets of `ℕ` exist. -/
theorem exists_inNP_and_not_inNP :
    (∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InNP encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ InNP encodingNatBool.encode K :=
  ⟨⟨{n : ℕ | Even n}, ⟨0, Even.zero⟩, fun h ↦ by
      have h1 : (1 : ℕ) ∈ ({n : ℕ | Even n} : Set ℕ) := h ▸ Set.mem_univ 1
      exact Nat.not_even_one h1,
    inNP_even_encodeNat⟩,
   _, not_inNP_diagonalHalting_encodeNat⟩

end Computability
