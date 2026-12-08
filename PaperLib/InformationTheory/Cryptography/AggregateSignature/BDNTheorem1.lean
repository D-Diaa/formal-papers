/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.AggregateSignature.BDNSecurity
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.IID.Marked
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# BDN multi-signatures are unforgeable under co-CDH ([BDN2018], Theorem 1)

The forger's winning probability is bounded by the acceptance probability of the forking program
of `BDNSecurity`: the game is the ideal simulation on uniform tapes (`BDN.game_eq_ideal`); with
probability at most `K / q` some `H₀` value is zero (`BDN.zero_h_le`); otherwise Coron's coins
mark `m*` and no signed message with probability at least `1 / (2.72 (Qs + 1))`
(`BDN.coron_le`), and then the reduction names a valid fork query (`BDN.named_of_good`).
The general forking lemma (`Cslib.OracleComp.le_add_sqrt_fork`) and the extraction of
`BDNSecurity` conclude.

## Main results

* `BDN.game_le_acc`, `BDN.game_le_accS`: the acceptance bound.
* `BDN.succProbability_bdnEufCmaGame_le_coCdh`: [BDN2018], Theorem 1,
  `Pr[forge] ≤ 2.72 (Qs + 1) ((Q₁ + 1) / q + √((Q₁ + 1) · coCdhSuccProb)) + K / q`
  with `K = Qs + Q₀ + Q₁ + 2`.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BDN2018], Theorem 1.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.AggregateSignature

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open OracleComp
open scoped ENNReal

namespace BDN

variable {P : PairingGroupFamily} {d : P.G₀.Desc}

/-! ### Invariants of simulated runs -/

/-- Rows of the `H₀` table are the tape entries at their positions, below the call count, at
distinct positions for distinct messages; the remaining tape is the unread suffix. -/
@[expose] def TapeInv (T : List (Entry P d)) (s : CoreState P d × List (Entry P d)) : Prop :=
  s.2 = T.drop s.1.count ∧
  (∀ x ∈ s.1.tab₀, x.2.2 < s.1.count ∧ x.2.1 = T.getD x.2.2 defaultEntry) ∧
  (∀ x ∈ s.1.tab₀, ∀ y ∈ s.1.tab₀, x.2.2 = y.2.2 → x.1 = y.1) ∧
  (s.1.tab₀.map Prod.fst).Nodup

theorem nodup_insert₀ {st : CoreState P d} {m : List Bool} {v : Entry P d}
    (h : (st.tab₀.map Prod.fst).Nodup) : ((insert₀ st m v).map Prod.fst).Nodup := by
  unfold insert₀
  split
  · exact h
  · rename_i hn
    refine List.nodup_cons.mpr ⟨fun hm => ?_, h⟩
    obtain ⟨⟨k, e⟩, hk, rfl⟩ := List.mem_map.mp hm
    have := List.lookup_eq_none_iff.mp hn _ hk
    simp at this

theorem lookup_of_mem_nodup {β : Type} {l : List (List Bool × β)} {k : List Bool} {v : β}
    (hl : (l.map Prod.fst).Nodup) (h : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases a with ⟨k', v'⟩
    obtain ⟨hk', hl'⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp h with h₁ | h₂
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      simp
    · have hne : k ≠ k' := by
        rintro rfl
        exact hk' (by simpa using List.mem_map_of_mem (f := Prod.fst) h₂)
      have hb : (k == k') = false := by simpa using hne
      simp only [List.lookup_cons, hb]
      exact ih hl' h₂

theorem tapeInv_step (pk : P.G₁.Carrier d) (T : List (Entry P d)) (q : BDNQuery P d)
    (s : CoreState P d × List (Entry P d)) (ans : List (Scalar P d)) (h : TapeInv T s) :
    TapeInv T (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2 := by
  obtain ⟨hrem, hrow, hinj, hnd⟩ := h
  have hhd : s.2.headD defaultEntry = T.getD s.1.count defaultEntry := by rw [hrem, headD_drop]
  have htl : s.2.tail = T.drop (s.1.count + 1) := by rw [hrem, tail_drop]
  have hins : ∀ m (st' : CoreState P d), st'.tab₀ = insert₀ s.1 m (s.2.headD defaultEntry) →
      st'.count = s.1.count + 1 → TapeInv T (st', s.2.tail) := by
    intro m st' h0 hc
    unfold TapeInv
    simp only [h0, hc]
    refine ⟨htl, fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
    · rcases mem_insert₀_iff hx with hx | rfl
      · exact ⟨Nat.lt_succ_of_lt (hrow x hx).1, (hrow x hx).2⟩
      · exact ⟨Nat.lt_succ_self _, hhd⟩
    · rcases mem_insert₀_iff hx with hx' | rfl <;> rcases mem_insert₀_iff hy with hy' | rfl
      · exact hinj x hx' y hy' hxy
      · exact absurd hxy (Nat.ne_of_lt (hrow x hx').1)
      · exact absurd hxy.symm (Nat.ne_of_lt (hrow y hy').1)
      · rfl
    · exact nodup_insert₀ hnd
  have hsame : ∀ st' : CoreState P d, st'.tab₀ = s.1.tab₀ → st'.count = s.1.count + 1 →
      TapeInv T (st', s.2.tail) := by
    intro st' h0 hc
    unfold TapeInv
    simp only [h0, hc]
    exact ⟨htl, fun x hx => ⟨Nat.lt_succ_of_lt (hrow x hx).1, (hrow x hx).2⟩, hinj, hnd⟩
  rw [runWithAnswers_hdl]
  rcases q with m | m | L
  · exact hins m _ rfl rfl
  · exact hins m _ rfl rfl
  · simp only [coreStep, StateT.run]
    split
    · exact hsame _ rfl rfl
    · split_ifs
      · rw [runWithAnswers_map_query]; exact hsame _ rfl rfl
      · exact hsame _ rfl rfl

theorem tapeInv_runAns {β : Type} (pk : P.G₁.Carrier d) (prog : OracleComp (BDNSpec P d) β)
    (T : List (Entry P d)) (ans : List (Scalar P d)) :
    TapeInv T (runAns pk prog (CoreState.init, T) ans).1.2 := by
  have h := runWithAnswers_run_interpret_invariant (0 : Scalar P d) (hdl pk) ans
    (fun s _ => TapeInv T s) (fun q s queries hs => tapeInv_step pk T q s _ hs) prog
    (CoreState.init, T) [] ⟨rfl, fun x hx => by simp [CoreState.init] at hx,
      fun x hx => by simp [CoreState.init] at hx, by simp [CoreState.init]⟩
  simpa using h

/-- A measure of the simulator state growing by at most `cost q` per call grows by at most the
cost bound of the program. -/
theorem measure_runAns {β : Type} (pk : P.G₁.Carrier d) (μ : CoreState P d → ℕ)
    (cost : BDNQuery P d → ℕ)
    (hstep : ∀ q s ans, μ (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2.1 ≤
      μ s.1 + cost q)
    {prog : OracleComp (BDNSpec P d) β} {n : ℕ} (h : IsCostBounded cost prog n) :
    ∀ s ans, μ (runAns pk prog s ans).1.2.1 ≤ μ s.1 + n := by
  induction h with
  | pure a n => intro s ans; exact Nat.le_add_right _ _
  | liftBind q cont n _ ih =>
    intro s ans
    rw [runAns_query_bind]
    dsimp only
    have h1 := ih (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.1
      (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2
      (ans.drop (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).2.length)
    have h2 := hstep q s ans
    omega

theorem count_step (pk : P.G₁.Carrier d) (q : BDNQuery P d) (s : CoreState P d × List (Entry P d))
    (ans : List (Scalar P d)) :
    (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2.1.count ≤ s.1.count + 1 := by
  rw [runWithAnswers_hdl]
  rcases q with m | m | L
  · exact le_rfl
  · exact le_rfl
  · simp only [coreStep, StateT.run]
    split
    · exact le_rfl
    · split_ifs
      · rw [runWithAnswers_map_query]
      · exact le_rfl

theorem signed_step (pk : P.G₁.Carrier d) (q : BDNQuery P d)
    (s : CoreState P d × List (Entry P d)) (ans : List (Scalar P d)) :
    (runWithAnswers (0 : Scalar P d) ((hdl pk q).run s) ans).1.2.1.signed.length ≤
      s.1.signed.length + signCost q := by
  rw [runWithAnswers_hdl]
  rcases q with m | m | L
  · simp [coreStep, StateT.run, signCost]
  · simp [coreStep, StateT.run, signCost]
  · simp only [coreStep, StateT.run, signCost]
    split
    · exact le_rfl
    · split_ifs
      · rw [runWithAnswers_map_query]; simp
      · exact le_rfl

/-- The verifier's calls are one `H₀` and one `H₁` call, and no signing call. -/
theorem bdnRun_bounds {A : BDNForger P d} {Qs Q₀ Q₁ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁)
    (pk : P.G₁.Carrier d) (c : A.Coins) :
    (bdnRun A pk c).IsQueryBounded (Qs + Q₀ + Q₁ + 2) ∧
      IsCostBounded signCost (bdnRun A pk c) Qs ∧
      IsCostBounded hash₁Cost (bdnRun A pk c) (Q₁ + 1) := by
  have htot : (A.forge pk c).IsQueryBounded (Qs + Q₀ + Q₁) :=
    (((hA pk c).1.add (hA pk c).2.1).add (hA pk c).2.2).of_le fun q => by
      rcases q with _ | _ | _ <;> simp [signCost, hash₀Cost, hash₁Cost]
  have hfin : ∀ (cost : BDNQuery P d → ℕ) (k : ℕ),
      (∀ out : List (P.G₁.Carrier d) × List Bool × P.G₀.Carrier d,
        cost (.inr (.inl out.2.1)) + cost (.inr (.inr out.1)) ≤ k) →
      ∀ out : List (P.G₁.Carrier d) × List Bool × P.G₀.Carrier d, IsCostBounded cost (do
        let h ← OracleComp.query (spec := BDNSpec P d) (.inr (.inl out.2.1))
        let w ← OracleComp.query (spec := BDNSpec P d) (.inr (.inr out.1))
        return (out, h, w)) k := fun cost k hk out =>
    ((IsCostBounded.query (cost := cost) (spec := BDNSpec P d) (.inr (.inl out.2.1))).bind
      fun _ => (IsCostBounded.query (cost := cost) (spec := BDNSpec P d)
        (.inr (.inr out.1))).bind fun _ => IsCostBounded.pure _ 0).mono (by have := hk out; omega)
  exact ⟨(htot.bind (hfin _ 2 fun _ => le_rfl)).mono (by omega),
    ((hA pk c).1.bind (hfin signCost 0 fun _ => by simp [signCost])).mono (by omega),
    (hA pk c).2.2.bind (hfin hash₁Cost 1 fun _ => by simp [hash₁Cost])⟩

/-! ### The reduction names a valid query whenever the ideal run wins with good coins -/

theorem forall₂_ofFn {α β : Type} {R : α → β → Prop} :
    ∀ {n : ℕ} (f : Fin n → α) (g : Fin n → β), (∀ i, R (f i) (g i)) →
      List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | n + 1, f, g, h => by
    simp only [List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (forall₂_ofFn _ _ fun i => h i.succ)

/-- The ideal `H₀` values and weights of a raw tape. -/
@[expose] def hwOf (v₀ : P.G₀.Carrier d) {K : ℕ} (x : Fin K → Raw P d) :
    Fin K → P.G₀.Carrier d × Wt P d :=
  fun t => (coronH v₀ (x t).1 (x t).2.1, (x t).2.2)

/-- The Coron coins of a raw tape, by position (`false` beyond the tape). -/
@[expose] def csN {K : ℕ} (x : Fin K → Raw P d) (i : ℕ) : Bool :=
  if h : i < K then (x ⟨i, h⟩).1 else false

/-- The ideal run wins, every signed message has an unmarked coin, and `H₀(m*)` is nonzero with
a marked coin. -/
@[expose] def Good (pk : P.G₁.Carrier d) (cs : ℕ → Bool) (out : RunOutput P d)
    (st : CoreState P d) : Prop :=
  Wins pk out st.signed ∧ (∀ m e i, (m, (e, i)) ∈ st.tab₀ → m ∈ st.signed → cs i = false) ∧
  ∃ e i, st.tab₀.lookup out.1.2.1 = some (e, i) ∧ cs i = true ∧ e.1 ≠ 0

theorem getD_progTape {K : ℕ} (u₀ v₀ : P.G₀.Carrier d) (x : Fin K → Raw P d) (i : ℕ) :
    ((List.ofFn fun t => progEntry u₀ v₀ (x t)).getD i defaultEntry).2.2.1 = csN x i ∧
    (csN x i = true → ((List.ofFn fun t => progEntry u₀ v₀ (x t)).getD i defaultEntry).1 =
      ((List.ofFn fun t => progEntry u₀ v₀ (x t)).getD i defaultEntry).2.2.2.2 • v₀) := by
  by_cases hi : i < K
  · rw [List.getD_ofFn_of_lt _ hi]
    simp only [csN, hi, dite_true, progEntry, coronH]
    exact ⟨by simp, fun h => by simp [h]⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]
    simp [csN, hi, defaultEntry]

theorem eRel_progEntry (α : Scalar P d) (v₀ : P.G₀.Carrier d) (x : Raw P d) :
    ERel (progEntry (α • P.G₀.generator d) v₀ x) (idealEntry α (coronH v₀ x.1 x.2.1) x.2.2) := by
  refine ⟨rfl, rfl, fun h => ?_, rfl⟩
  simp only [progEntry] at h
  simp [progEntry, idealEntry, coronH, h, smul_comm α]

/-- **The reduction names a valid query** on every raw tape and fork answers on which the ideal
run is `Good`. -/
theorem named_of_good (A : BDNForger P d) (α : Scalar P d) (v₀ : P.G₀.Carrier d) {K Q : ℕ}
    (c : A.Coins) (x : Fin K → Raw P d) (ans : List (Scalar P d))
    (hQ : (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d) v₀ (c, x)).IsQueryBounded
      Q)
    (hG : Good (α • P.G₁.generator d) (csN x)
      (runAns (α • P.G₁.generator d) (bdnRun A (α • P.G₁.generator d) c)
        (CoreState.init, idealTape α (hwOf v₀ x)) ans).1.1
      (runAns (α • P.G₁.generator d) (bdnRun A (α • P.G₁.generator d) c)
        (CoreState.init, idealTape α (hwOf v₀ x)) ans).1.2.1) :
    (validIndex Q (runWithAnswers (0 : Scalar P d)
      (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d) v₀ (c, x)) ans).2.length
      (runWithAnswers (0 : Scalar P d)
        (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d) v₀ (c, x)) ans).1.1).isSome
      := by
  set pk := α • P.G₁.generator d
  set tP := List.ofFn fun t => progEntry (α • P.G₀.generator d) v₀ (x t)
  have hlen := hQ.length_runWithAnswers_le (0 : Scalar P d) ans
  have hAg : Agree tP (CoreState.init, tP) (CoreState.init, idealTape α (hwOf v₀ x)) :=
    ⟨by simp [CoreState.init], forall₂_ofFn _ _ fun t => eRel_progEntry α v₀ (x t),
      rfl, rfl, rfl, rfl, rfl, rfl, List.Forall₂.nil⟩
  obtain ⟨hwin, hsig, eI, i, hlookI, hcs, hne⟩ := hG
  rcases run_agree pk (bdnRun A pk c) _ _ ans hAg with ⟨hout, hq, hAg'⟩ | ⟨m, e, j, hm, hs, hfl⟩
  swap
  · rw [(getD_progTape _ v₀ x j).1] at hfl
    rw [hsig m e j hm hs] at hfl
    cases hfl
  rw [runWithAnswers_forkProgram] at hlen ⊢
  simp only at hlen ⊢
  set R := runAns pk (bdnRun A pk c) (CoreState.init, tP) ans
  obtain ⟨-, -, h1, h2, h3, -, -, h6, hT⟩ := hAg'
  rw [← hout] at hlookI hwin
  rw [← h3] at hwin
  have hrel := lookup_rowRel hT R.1.1.1.2.1
  rw [hlookI] at hrel
  obtain ⟨eP, hlookP, hi, hE, hEt⟩ : ∃ eP, R.1.2.1.tab₀.lookup R.1.1.1.2.1 = some (eP, i) ∧
      True ∧ ERel eP eI ∧ eP = tP.getD i defaultEntry := by
    revert hrel
    cases hP : R.1.2.1.tab₀.lookup R.1.1.1.2.1 with
    | none => intro hrel; cases hrel
    | some a =>
      intro hrel
      cases hrel with
      | some hab =>
        obtain ⟨h1', h2', h3'⟩ := hab
        dsimp only at h1' h2'
        exact ⟨a.1, by rw [← h1'], trivial, h2', by rw [h3', h1']⟩
  have hr : eP.1 = eP.2.2.2.2 • v₀ := by rw [hEt]; exact (getD_progTape _ v₀ x i).2 hcs
  have hr0 : eP.2.2.2.2 ≠ 0 := by
    intro h0
    apply hne
    rw [← hE.1, hr, h0, zero_smul]
  obtain ⟨-, htab⟩ := runAns_bdnRun_final A pk c (CoreState.init, tP) ans
  obtain ⟨-, hlogI, htabI⟩ := logInv_runAns pk (bdnRun A pk c) tP ans
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp
    (htabI _ hwin.2.1 (by rw [htab]; rfl))
  obtain ⟨w, hqj, -⟩ := hlogI _ _ hj
  replace hqj : R.2[j]? = some (R.1.1.1.1, w) := hqj
  replace hj : R.1.2.1.log.lookup R.1.1.1.1 = some j := hj
  have hjlt : j < R.2.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hqj
    cases hqj
  have hfin : (finish pk v₀ (R.1.1, R.1.2.1)).1 = some j := by
    simp only [finish, hlookP, hj]
    split_ifs with hc
    · rfl
    · exact absurd ⟨hwin, h6, hr, hr0⟩ hc
  rw [hfin]
  simp [validIndex, hjlt, show j < Q by omega]

/-! ### Coron's coins -/

/-- Coins by position (`false` beyond the tape). -/
@[expose] def csF {K : ℕ} (cs : Fin K → Bool) (i : ℕ) : Bool :=
  if h : i < K then cs ⟨i, h⟩ else false

/-- **Coron's bound** ([BonehShoup2023], Lemma 13.6): on a winning ideal run with `H₀(m*) ≠ 0`,
independent coins of bias `1 / (Qs + 1)` mark `m*` and no signed message with probability at
least `1 / (2.72 (Qs + 1))`. -/
theorem coron_le (pk : P.G₁.Carrier d) {K Qs : ℕ} (coin : PMF Bool)
    (hcoin : (coin true).toReal = ((Qs : ℝ) + 1)⁻¹) (out : RunOutput P d)
    (s : CoreState P d × List (Entry P d)) (T : List (Entry P d)) (hinv : TapeInv T s)
    (hK : s.1.count ≤ K) (hQs : s.1.signed.length ≤ Qs) (hW : Wins pk out s.1.signed)
    {e : Entry P d} {i : ℕ} (hl : s.1.tab₀.lookup out.1.2.1 = some (e, i)) (hne : e.1 ≠ 0) :
    ENNReal.ofReal (1 / (2.72 * ((Qs : ℝ) + 1))) ≤
      (PMF.iid coin K).toOuterMeasure {cs | Good pk (csF cs) out s.1} := by
  obtain ⟨-, hrow, hinj, hnd⟩ := hinv
  have hiK : i < K := (hrow _ (mem_of_lookup hl)).1.trans_le hK
  let idx : List ℕ := s.1.signed.filterMap fun m => (s.1.tab₀.lookup m).map (·.2)
  let R : Finset (Fin K) := Finset.univ.filter fun j => j.val ∈ idx
  have hR : (R.card : ℝ) + 1 ≤ (Qs : ℝ) + 1 := by
    have h1 : R.card ≤ idx.toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val (fun j hj => by simpa [R] using hj)
        (fun a _ b _ h => Fin.ext h)
    have h2 : idx.toFinset.card ≤ Qs :=
      (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hQs)
    exact_mod_cast Nat.add_le_add_right (h1.trans h2) 1
  have hν : (⟨i, hiK⟩ : Fin K) ∉ R := by
    intro hmem
    simp only [R, idx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filterMap,
      Option.map_eq_some_iff] at hmem
    obtain ⟨m, hm, ⟨e', j⟩, hl', rfl⟩ := hmem
    have := hinj _ (mem_of_lookup hl') _ (mem_of_lookup hl) rfl
    exact hW.2.2.1 (this ▸ hm)
  have hsub : {v : Fin K → Bool | v ⟨i, hiK⟩ = true ∧ ∀ j ∈ R, v j = false} ⊆
      {cs | Good pk (csF cs) out s.1} := by
    rintro v ⟨hv, hR'⟩
    refine ⟨hW, fun m e' j hm hs => ?_, e, i, hl, by simp [csF, hiK, hv], hne⟩
    have hjK : j < K := (hrow _ hm).1.trans_le hK
    simp only [csF, hjK, dite_true]
    refine hR' ⟨j, hjK⟩ ?_
    simp only [R, idx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filterMap,
      Option.map_eq_some_iff]
    exact ⟨m, hs, (e', j), lookup_of_mem_nodup hnd hm, rfl⟩
  have hmark := Cslib.Probability.PMF.one_div_le_toOuterMeasure_iid_marked coin hcoin R hR hν
  calc ENNReal.ofReal (1 / (2.72 * ((Qs : ℝ) + 1)))
      ≤ ENNReal.ofReal ((PMF.iid coin K).toOuterMeasure
          {v | v ⟨i, hiK⟩ = true ∧ ∀ j ∈ R, v j = false}).toReal := ENNReal.ofReal_le_ofReal hmark
    _ = (PMF.iid coin K).toOuterMeasure {v | v ⟨i, hiK⟩ = true ∧ ∀ j ∈ R, v j = false} :=
        ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    _ ≤ _ := MeasureTheory.measure_mono hsub

/-! ### Reparametrizing the raw tape -/

theorem coronH_bijective {v₀ : P.G₀.Carrier d} (hv : v₀ ≠ 0) (c : Bool) :
    Function.Bijective (coronH v₀ c) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  cases c
  · have he : coronH v₀ false = fun r : Scalar P d => r • P.G₀.generator d :=
      funext fun r => by simp [coronH]
    rw [he]
    exact P.G₀.smul_generator_bijective d
  · have hfin : Finite (P.G₀.Carrier d) :=
      Nat.finite_of_card_ne_zero (by rw [P.G₀.card_carrier d]; exact (P.G₀.prime_order d).ne_zero)
    have hinj : Function.Injective fun r : Scalar P d => r • v₀ := smul_left_injective _ hv
    have he : coronH v₀ true = fun r : Scalar P d => r • v₀ := funext fun r => by simp [coronH]
    rw [he]
    exact hinj.bijective_of_nat_card_le (by rw [P.G₀.card_carrier, Nat.card_zmod])

variable [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]

theorem rawSrc_map {v₀ : P.G₀.Carrier d} (hv : v₀ ≠ 0) (coin : PMF Bool) :
    (rawSrc P d coin).map (fun x => (x.1, (coronH v₀ x.1 x.2.1, x.2.2))) =
      coin.bind fun c => (unifPair P d).map fun hw => (c, hw) := by
  simp only [rawSrc, unifPair, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun c => ?_)
  exact Cslib.Probability.PMF.uniformOfFintype_bind_bijective (coronH_bijective hv c)
    fun r => by simp [Function.comp_def]

/-- Drawing the raw tape is drawing the coins and, independently, uniform ideal `H₀` values and
weights (`v₀ ≠ 0`). -/
theorem raw_reparam {v₀ : P.G₀.Carrier d} (hv : v₀ ≠ 0) {K : ℕ} (coin : PMF Bool) {γ : Type}
    (G : (Fin K → Bool) → (Fin K → P.G₀.Carrier d × Wt P d) → PMF γ) :
    (PMF.iid (rawSrc P d coin) K).bind (fun x => G (fun t => (x t).1) (hwOf v₀ x)) =
      (PMF.iid coin K).bind fun cs => (PMF.iid (unifPair P d) K).bind (G cs) := by
  have h1 : (PMF.iid (rawSrc P d coin) K).bind (fun x => G (fun t => (x t).1) (hwOf v₀ x)) =
      (PMF.iid ((rawSrc P d coin).map fun x => (x.1, (coronH v₀ x.1 x.2.1, x.2.2))) K).bind
        fun y => G (fun t => (y t).1) (fun t => (y t).2) := by
    rw [PMF.iid_map, PMF.bind_map]; rfl
  rw [h1, rawSrc_map hv]
  have h2 : PMF.iid (coin.bind fun c => (unifPair P d).map fun hw => (c, hw)) K =
      (PMF.iid coin K).bind fun cs => (PMF.iid (unifPair P d) K).map fun v j => (cs j, v j) := by
    rw [← Cslib.Probability.PMF.piFin_const, ← Cslib.Probability.PMF.piFin_bind,
      ← Cslib.Probability.PMF.piFin_const]
    refine congrArg _ (funext fun cs => ?_)
    rw [Cslib.Probability.PMF.piFin_map, Cslib.Probability.PMF.piFin_const]
  rw [h2, PMF.bind_bind]
  refine congrArg _ (funext fun cs => ?_)
  rw [PMF.bind_map]
  rfl
/-! ### The acceptance probability of the forking program -/

/-- The ideal run on ideal tape `hw` and fork answers `h`. -/
abbrev runI (A : BDNForger P d) (α : Scalar P d) (c : A.Coins) {K Q : ℕ}
    (hw : Fin K → P.G₀.Carrier d × Wt P d) (h : Fin Q → Scalar P d) :=
  runAns (α • P.G₁.generator d) (bdnRun A (α • P.G₁.generator d) c)
    (CoreState.init, idealTape α hw) (List.ofFn h)

theorem game_eq_ideal (α : Scalar P d) (A : BDNForger P d) (c : A.Coins) {Qs Q₀ Q₁ : ℕ}
    (hA : A.CallBounded Qs Q₀ Q₁) :
    ((interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) c)).run ([], [], [])).map
        (fun res => decide (Wins (α • P.G₁.generator d) res.1 res.2.2.2)) =
      (PMF.iid (unifPair P d) (Qs + Q₀ + Q₁ + 2)).bind fun hw =>
        (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h =>
          decide (Wins (α • P.G₁.generator d) (runI A α c hw h).1.1
            (runI A α c hw h).1.2.1.signed) := by
  obtain ⟨hK, -, h₁⟩ := bdnRun_bounds hA (α • P.G₁.generator d) c
  rw [← ideal_eq_game α A c hK]
  refine congrArg _ (funext fun hw => ?_)
  rw [run_interpret_countingUniform_eq (0 : Scalar P d) _
    (IsCostBounded.run_interpret (fun q s => isCostBounded_coreStep _ q s) h₁ _), PMF.map_comp]
  rfl

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem acc_eq (A : BDNForger P d) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) {K Q₁ Qs Q₀ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁)
    (s : A.Coins × (Fin K → Raw P d)) :
    ((interpret cu (forkProgram A u₀ u₁ v₀ s)).run 0).bind
        (fun run => PMF.pure (validIndex (Q₁ + 1) run.2 (forkNamedPosition run)).isSome) =
      (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h =>
        (validIndex (Q₁ + 1) (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s)
          (List.ofFn h)).2.length (runWithAnswers (0 : Scalar P d) (forkProgram A u₀ u₁ v₀ s)
            (List.ofFn h)).1.1).isSome := by
  rw [run_interpret_countingUniform_eq (0 : Scalar P d) _
    (isQueryBounded_forkProgram hA u₀ u₁ v₀ s), PMF.bind_map]
  simp only [zero_add, Function.comp_def]
  rfl

theorem map_decide_true {α : Type} (p : PMF α) (S : α → Prop) [DecidablePred S] :
    (p.map fun z => decide (S z)) true = p.toOuterMeasure {z | S z} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext z
  simp

theorem mul_bind_apply_le {α β : Type} (c : ℝ≥0∞) (p : PMF α) (f g : α → PMF β) (y : β)
    (h : ∀ x, f x y ≤ c * g x y) : (p.bind f) y ≤ c * (p.bind g) y := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h x) zero_le

/-- Some ideal `H₀` value is zero with probability at most `K / q`. -/
theorem zero_h_le (K : ℕ) :
    ((PMF.iid (unifPair P d) K).map fun hw => decide (∃ t, (hw t).1 = 0)) true ≤
      (K : ℝ≥0∞) / (P.G₀.order d) := by
  rw [map_decide_true]
  have h := Cslib.Probability.PMF.toOuterMeasure_piFin_exists_le (fun _ : Fin K => unifPair P d)
    (fun _ => {p | p.1 = 0})
  rw [Cslib.Probability.PMF.piFin_const] at h
  refine h.trans (le_of_eq ?_)
  have h0 : (unifPair P d).toOuterMeasure {p | p.1 = 0} = ((P.G₀.order d : ℕ) : ℝ≥0∞)⁻¹ := by
    have hm : (unifPair P d).map Prod.fst = PMF.uniformOfFintype (P.G₀.Carrier d) := by
      simp only [unifPair, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hc : ∀ a : P.G₀.Carrier d,
          PMF.map (fun _ : Wt P d => a) (PMF.uniformOfFintype (Wt P d)) = PMF.pure a :=
        fun a => PMF.map_const _ _
      simp only [hc, PMF.bind_pure]
    rw [show {p : P.G₀.Carrier d × Wt P d | p.1 = 0} = Prod.fst ⁻¹' {0} from rfl,
      ← PMF.toOuterMeasure_map_apply, hm, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ← Nat.card_eq_fintype_card, P.G₀.card_carrier]
  simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv]

/-- **Acceptance bound** for fixed `α`, `β ≠ 0` and forger coins: the game's winning
probability is at most `2.72 (Qs + 1)` times the probability that the forking program validly
names a query, plus `K / q` for a zero `H₀` value. -/
theorem game_le_acc (A : BDNForger P d) {Qs Q₀ Q₁ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁)
    (coin : PMF Bool) (hcoin : (coin true).toReal = ((Qs : ℝ) + 1)⁻¹)
    (α β : Scalar P d) (hβ : β • P.G₀.generator d ≠ 0) (c : A.Coins) :
    (((interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) c)).run ([], [], [])).map
        (fun res => decide (Wins (α • P.G₁.generator d) res.1 res.2.2.2))) true ≤
      ENNReal.ofReal (2.72 * ((Qs : ℝ) + 1)) *
        ((PMF.iid (rawSrc P d coin) (Qs + Q₀ + Q₁ + 2)).bind fun x =>
          ((interpret cu (forkProgram A (α • P.G₀.generator d) (α • P.G₁.generator d)
            (β • P.G₀.generator d) (c, x))).run 0).bind fun run =>
              PMF.pure (validIndex (Q₁ + 1) run.2 (forkNamedPosition run)).isSome) true +
      ((Qs + Q₀ + Q₁ + 2 : ℕ) : ℝ≥0∞) / (P.G₀.order d) := by
  set pk := α • P.G₁.generator d
  set v₀ := β • P.G₀.generator d
  obtain ⟨hK, hS, -⟩ := bdnRun_bounds hA pk c
  set K := Qs + Q₀ + Q₁ + 2
  classical
  -- facts about ideal runs
  have hfacts : ∀ (hw : Fin K → P.G₀.Carrier d × Wt P d) (h : Fin (Q₁ + 1) → Scalar P d),
      TapeInv (idealTape α hw) (runI A α c hw h).1.2 ∧ (runI A α c hw h).1.2.1.count ≤ K ∧
      (runI A α c hw h).1.2.1.signed.length ≤ Qs := fun hw h =>
    ⟨tapeInv_runAns pk _ _ _,
      (measure_runAns pk (·.count) (fun _ => 1) (fun q s ans => count_step pk q s ans) hK
          (CoreState.init, idealTape α hw) (List.ofFn h)).trans_eq (by simp [CoreState.init]),
      (measure_runAns pk (·.signed.length) signCost (fun q s ans => signed_step pk q s ans) hS
          (CoreState.init, idealTape α hw) (List.ofFn h)).trans_eq (by simp [CoreState.init])⟩
  -- S2: zero `H₀` value or nonzero `H₀(m*)`
  set W' : (Fin K → P.G₀.Carrier d × Wt P d) → (Fin (Q₁ + 1) → Scalar P d) → Prop :=
    fun hw h => Wins pk (runI A α c hw h).1.1 (runI A α c hw h).1.2.1.signed ∧
      ∃ e i, (runI A α c hw h).1.2.1.tab₀.lookup (runI A α c hw h).1.1.1.2.1 = some (e, i) ∧
        e.1 ≠ 0
  have hS2 : ((PMF.iid (unifPair P d) K).bind fun hw =>
      (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h =>
        decide (Wins pk (runI A α c hw h).1.1 (runI A α c hw h).1.2.1.signed)) true ≤
      ((PMF.iid (unifPair P d) K).bind fun hw =>
        (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h => decide (W' hw h)) true +
      ((PMF.iid (unifPair P d) K).map fun hw => decide (∃ t, (hw t).1 = 0)) true := by
    rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_apply_le_add_on_support _ _ fun hw _ => ?_
    by_cases hz : ∃ t, (hw t).1 = 0
    · simp only [Function.comp_apply, hz, decide_true, PMF.pure_apply, ↓reduceIte]
      exact le_add_left (PMF.coe_le_one _ _)
    · simp only [Function.comp_apply, hz, decide_false, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, add_zero]
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun h _ => ?_
      by_cases hw' : Wins pk (runI A α c hw h).1.1 (runI A α c hw h).1.2.1.signed
      · have hW : W' hw h := by
          refine ⟨hw', ?_⟩
          obtain ⟨⟨e, i, hl, he⟩, -⟩ := runAns_bdnRun_final A pk c
            (CoreState.init, idealTape α hw) (List.ofFn h)
          refine ⟨e, i, hl, fun h0 => hz ?_⟩
          obtain ⟨-, hrow, -, -⟩ := (hfacts hw h).1
          have hiK : i < K := ((hrow _ (mem_of_lookup hl)).1).trans_le (hfacts hw h).2.1
          refine ⟨⟨i, hiK⟩, ?_⟩
          have he' : e = (idealTape α hw).getD i defaultEntry := (hrow _ (mem_of_lookup hl)).2
          rw [← h0, he', idealTape, List.getD_ofFn_of_lt _ hiK]
          rfl
        simp [hw', hW]
      · simp [hw']
  rw [game_eq_ideal α A c hA]
  refine hS2.trans (add_le_add ?_ (zero_h_le K))
  set c₀ := ENNReal.ofReal (2.72 * ((Qs : ℝ) + 1))
  set Gd : (Fin K → Bool) → (Fin K → P.G₀.Carrier d × Wt P d) → (Fin (Q₁ + 1) → Scalar P d) →
      Prop := fun cs hw h => Good pk (csF cs) (runI A α c hw h).1.1 (runI A α c hw h).1.2.1
  -- S3: Coron's coins
  have hS3 : ((PMF.iid (unifPair P d) K).bind fun hw =>
      (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h => decide (W' hw h)) true ≤
      c₀ * ((PMF.iid (unifPair P d) K).bind fun hw =>
        (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).bind fun h =>
          (PMF.iid coin K).map fun cs => decide (Gd cs hw h)) true := by
    refine mul_bind_apply_le c₀ _ _ _ true fun hw => ?_
    rw [← PMF.bind_pure_comp]
    refine mul_bind_apply_le c₀ _ _ _ true fun h => ?_
    by_cases hW : W' hw h
    · have hW0 := hW
      obtain ⟨hwin, e, i, hl, hne⟩ := hW
      obtain ⟨hinv, hcount, hsig⟩ := hfacts hw h
      have hcor := coron_le pk coin hcoin _ _ _ hinv hcount hsig hwin hl hne
      rw [map_decide_true]
      simp only [Function.comp_apply, PMF.pure_apply, decide_eq_true hW0, ↓reduceIte]
      calc (1 : ℝ≥0∞) = c₀ * ENNReal.ofReal (1 / (2.72 * ((Qs : ℝ) + 1))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            rw [mul_one_div_cancel (by positivity), ENNReal.ofReal_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hcor zero_le
    · simp [hW]
  refine hS3.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  -- S4: swap and reparametrize
  have hswap : ((PMF.iid (unifPair P d) K).bind fun hw =>
      (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).bind fun h =>
        (PMF.iid coin K).map fun cs => decide (Gd cs hw h)) =
      (PMF.iid coin K).bind fun cs => (PMF.iid (unifPair P d) K).bind fun hw =>
        (PMF.uniformOfFintype (Fin (Q₁ + 1) → Scalar P d)).map fun h => decide (Gd cs hw h) := by
    rw [PMF.bind_comm (PMF.iid coin K)]
    refine congrArg _ (funext fun hw => ?_)
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    rfl
  rw [hswap, ← raw_reparam hβ coin]
  -- S5: the reduction names a query whenever the ideal run is good
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  rw [acc_eq A _ _ _ hA (c, x), ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun h _ => ?_
  by_cases hG : Gd (fun t => (x t).1) (hwOf v₀ x) h
  · have hn := named_of_good A α v₀ c x (List.ofFn h)
      (isQueryBounded_forkProgram hA _ _ _ (c, x)) hG
    simp only [Function.comp_apply, decide_eq_true hG, PMF.pure_apply]
    rw [hn]
    simp
  · simp [hG]

/-! ### BDN '18 Theorem 1 -/

theorem bind_le_mul_add {α β : Type} (μ : PMF α) (f g : α → PMF β) (b b' : β) (c k : ℝ≥0∞)
    (h : ∀ a, f a b ≤ c * g a b' + k) : (μ.bind f) b ≤ c * (μ.bind g) b' + k := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  calc ∑' a, μ a * f a b ≤ ∑' a, (c * (μ a * g a b') + μ a * k) :=
        tsum_le_tsum fun a => by
          rw [mul_left_comm, ← mul_add]
          exact mul_le_mul_of_nonneg_left (h a) zero_le
    _ = _ := by
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] in
theorem progS_zero_acc (A : BDNForger P d) {K Q : ℕ} (α : Scalar P d) (c : A.Coins)
    (x : Fin K → Raw P d) :
    ((interpret cu (progS A (α, 0, c, x))).run 0).bind
      (fun run => PMF.pure (validIndex (Q + 1) run.2 (forkNamedPosition run)).isSome) =
      PMF.pure true := by
  simp only [progS, ↓reduceIte, interpret_map, interpret_query, cu, StateT.run_map,
    PMF.monad_map_eq_map, PMF.bind_map]
  change ((PMF.uniformOfFintype (Scalar P d)).map fun a => (a, 0 + 1)).bind _ = _
  simp [PMF.bind_map, Function.comp_def, PMF.bind_const, validIndex, forkNamedPosition]

/-- Coron's coin: marked with probability `1 / (Qs + 1)`. -/
@[expose] noncomputable def coronCoin (Qs : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0)

theorem coronCoin_true (Qs : ℕ) : (coronCoin Qs true).toReal = ((Qs : ℝ) + 1)⁻¹ := by
  rw [coronCoin, PMF.map_apply, tsum_eq_single ⟨0, Nat.succ_pos _⟩]
  · rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp only [decide_true, ↓reduceIte, ENNReal.toReal_inv]
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
  · intro i hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]

theorem game_le_accS (A : BDNForger P d) {Qs Q₀ Q₁ : ℕ} (hA : A.CallBounded Qs Q₀ Q₁) :
    bdnEufCmaGame P d A true ≤ ENNReal.ofReal (2.72 * ((Qs : ℝ) + 1)) *
      ((firstS P d A (Qs + Q₀ + Q₁ + 2) (coronCoin Qs)).bind fun s =>
        ((interpret cu (progS A s)).run 0).bind fun run =>
          PMF.pure (validIndex (Q₁ + 1) run.2 (forkNamedPosition run)).isSome) true +
      ((Qs + Q₀ + Q₁ + 2 : ℕ) : ℝ≥0∞) / (P.G₀.order d) := by
  have hc₀ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2.72 * ((Qs : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [(Nat.cast_nonneg Qs : (0 : ℝ) ≤ Qs)])
  unfold bdnEufCmaGame firstS firstIn
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine bind_le_mul_add _ _ _ true true _ _ fun α => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (Scalar P d)) (A.coins.bind _)]
  refine bind_le_mul_add _ _ _ true true _ _ fun β => ?_
  refine bind_le_mul_add _ _ _ true true _ _ fun c => ?_
  by_cases hβ : β = 0
  · subst hβ
    simp only [progS_zero_acc, PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one]
    exact le_add_right ((PMF.coe_le_one _ _).trans hc₀)
  · have hv : β • P.G₀.generator d ≠ 0 := fun h0 =>
      hβ (P.G₀.smul_generator_injective d (h0.trans (zero_smul _ _).symm))
    have key := game_le_acc A hA (coronCoin Qs) (coronCoin_true Qs) α β hv c
    simp only [progS, hβ, ↓reduceIte] at *
    exact key

/-- **BDN '18 Theorem 1** ([BDN2018], Theorem 1): BDN multi-signatures are existentially
unforgeable in the plain public-key model, in the random-oracle model, under co-CDH, for any
pairing group family. For a forger making at most `Qs` signing, `Q₀` `H₀` and `Q₁` `H₁` calls,
with `K = Qs + Q₀ + Q₁ + 2` calls in total, the forking co-CDH reduction
`bdnForkCoCDHReduction` succeeds with probability `coCdhSuccProb` such that
`Pr[forge] ≤ 2.72 (Qs + 1) ((Q₁ + 1) / q + √((Q₁ + 1) coCdhSuccProb)) + K / q`. -/
theorem succProbability_bdnEufCmaGame_le_coCdh (A : BDNForger P d) {Qs Q₀ Q₁ : ℕ}
    (hA : A.CallBounded Qs Q₀ Q₁) :
    (Game.succProbability (bdnEufCmaGame P d A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (((Q₁ + 1 : ℝ) / P.G₀.order d) +
        Real.sqrt ((Q₁ + 1 : ℝ) * Game.succProbability
          (bdnCoCdhGame P d A (Qs + Q₀ + Q₁ + 2) (Q₁ + 1) (coronCoin Qs)))) +
      ((Qs + Q₀ + Q₁ + 2 : ℝ) / P.G₀.order d) := by
  have hq : ∀ s : Scalar P d × Scalar P d × A.Coins × (Fin (Qs + Q₀ + Q₁ + 2) → Raw P d),
      (progS A s).IsQueryBounded (Q₁ + 1) := fun s => by
    unfold progS
    split_ifs
    · simp only [IsQueryBounded, isCostBounded_map_iff]
      exact (IsCostBounded.query _).mono (by omega)
    · exact isQueryBounded_forkProgram hA _ _ _ _
  have hfork := le_add_sqrt_fork (H := Scalar P d) (Query := ForkQuery P d)
    (firstS P d A (Qs + Q₀ + Q₁ + 2) (coronCoin Qs)) (progS A) (0 : Scalar P d) hq
  have hfrk := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (fork_le_bdnCoCdhGame A (Qs + Q₀ + Q₁ + 2) (Q₁ + 1) (coronCoin Qs))
  have hmain := game_le_accS A hA
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure] at hfork
  have hcard : (Fintype.card (Scalar P d) : ℝ) = P.G₀.order d := by simp [Scalar, ZMod.card]
  rw [hcard] at hfork
  set accS := ((firstS P d A (Qs + Q₀ + Q₁ + 2) (coronCoin Qs)).bind fun s =>
    ((interpret cu (progS A s)).run 0).bind fun run =>
      PMF.pure (validIndex (Q₁ + 1) run.2 (forkNamedPosition run)).isSome) true
  have hq0 : (0 : ℝ) < P.G₀.order d := by exact_mod_cast (P.G₀.prime_order d).pos
  have hmain' : (bdnEufCmaGame P d A true).toReal ≤
      2.72 * ((Qs : ℝ) + 1) * accS.toReal + (Qs + Q₀ + Q₁ + 2 : ℝ) / P.G₀.order d := by
    have hfin : ENNReal.ofReal (2.72 * ((Qs : ℝ) + 1)) * accS +
        ((Qs + Q₀ + Q₁ + 2 : ℕ) : ℝ≥0∞) / (P.G₀.order d) ≠ ⊤ := by
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (PMF.apply_ne_top _ _), ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_⟩
      exact_mod_cast (P.G₀.prime_order d).ne_zero
    have h := ENNReal.toReal_mono hfin hmain
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast
        (P.G₀.prime_order d).ne_zero)), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
    simp only [Nat.cast_add, Nat.cast_ofNat] at h
    exact h
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
  have hsq : Real.sqrt ((Q₁ + 1 : ℕ) * ((Forking.fork (firstS P d A (Qs + Q₀ + Q₁ + 2)
      (coronCoin Qs)) (forkingAlgorithm (H := Scalar P d) 0 (Q₁ + 1) (progS A))).map
        Option.isSome true).toReal) ≤ Real.sqrt ((Q₁ + 1 : ℝ) *
          (bdnCoCdhGame P d A (Qs + Q₀ + Q₁ + 2) (Q₁ + 1) (coronCoin Qs) true).toReal) := by
    apply Real.sqrt_le_sqrt
    push_cast
    exact mul_le_mul_of_nonneg_left hfrk (by positivity)
  have hacc : accS.toReal ≤ (Q₁ + 1 : ℝ) / P.G₀.order d + Real.sqrt ((Q₁ + 1 : ℝ) *
      (bdnCoCdhGame P d A (Qs + Q₀ + Q₁ + 2) (Q₁ + 1) (coronCoin Qs) true).toReal) := by
    refine (le_trans (le_of_eq ?_) hfork).trans ?_
    · rfl
    · push_cast at hsq ⊢
      linarith
  nlinarith [hmain', hacc, (Nat.cast_nonneg Qs : (0 : ℝ) ≤ Qs)]

end BDN

end PaperLib.InformationTheory.Cryptography.AggregateSignature
