module

public import PaperLib.Computability.InfiniteTime.DovetailingInit

/-!
# Dovetailing Round Evaluation, Limit Semantics, and Graph Uniformization for ITTMs

This module completes the transfinite correctness proof for the dovetailing $3$-tape Infinite-Time
Turing Machine `dovetailSearchITTM3 (M : ITTM3 C)` defined in
`PaperLib.Computability.InfiniteTime.Dovetailing`, building on the verified scratch
subroutines, copy-run locality lemmas, and Phase-0 initialization theorem in
`PaperLib.Computability.InfiniteTime.DovetailingInit`.

## Main declarations

- `dovetailSearchITTM3_evalPartFun_witness`: if some simulated copy `m` halts on
  `unaryTape (Nat.pair x m)`, then `dovetailSearchITTM3 M` halts on `unaryTape x` and outputs
  `unaryTape m` for some halting copy `m`.
- `dovetailSearchITTM3_evalPartFun_of_existsUnique`: when a unique `m` halts on
  `unaryTape (Nat.pair x m)`, `unaryTape m ∈ (dovetailSearchITTM3 M).evalPartFun (unaryTape x)`.
- `dovetailSearchITTM3_halts_iff`: exact halting equivalence
  `(dovetailSearchITTM3 M).Halts (unaryTape x) ↔ ∃ m : ℕ, M.Halts (unaryTape (Nat.pair x m))`.
- `IsITTMSemiDecidableRel.exists_nat`: unconditional closure of `IsITTMSemiDecidableRel` under
  existential number projection into `IsITTMSemiDecidableNat`.
- `isITTMComputableUnary_of_graph_mem_isITTMSemiDecidableRel`: unconditional type-$0$
  uniformization (Graph Theorem) showing that any total function `g : ℕ → ℕ` whose graph is
  ITTM-semi-decidable is ITTM-computable on unary tapes.
-/

@[expose] public section

section RoundSingleCopy

private lemma add_natCast_add_omega0 (α : Ordinal.{0}) (k : ℕ) :
    α + (k : Ordinal.{0}) + Ordinal.omega0 = α + Ordinal.omega0 := by
  rw [add_assoc, Ordinal.natCast_add_omega0]

private lemma track_ne_of_lt {t r : Fin 11} (ht : t.val < r.val) : t ≠ r :=
  fun h ↦ by subst h; omega

private def activeStateBit {C : ℕ} (qa : ITTMActiveState C) (i : ℕ) : Bool :=
  match qa with | .work j => decide (i = j.val) | .limit => false

private lemma run_probeLoop {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (m : ℕ)
    (qa : ITTMActiveState C) :
    ∀ (d k : ℕ) (hk : k < C), C - 1 - k = d →
      ∀ {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool},
      (dovetailSearchTCM M).Matches input α (.pair (.probeRead ⟨k, hk⟩) (.loadA false)) T F →
      T dtM = unaryTape m → T dtLim = unaryTape k → T dtIdx = unaryTape 0 →
      T dtA = unaryTape 0 → T dtB = unaryTape 0 →
      (∀ i : ℕ, T dtState (Nat.pair m i) = activeStateBit qa i) →
      (∀ j : Fin C, qa = .work j → k ≤ j.val) →
      DovetailScratchRun (dovetailSearchTCM M) input α (.pair (.headRead qa) (.loadA false)) T
        (Function.update T dtLim (unaryTape 0)) F := by
  have hclrIdx : ∀ {α q₁ q₂} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool} {k : ℕ},
      (dovetailSearchTCM M).Matches input α q₁ (Function.update T dtIdx (unaryTape (Nat.pair m k)))
        F → (dovetailSearchTCM M).prog q₁ = .dec dtIdx q₁ q₂ → T dtIdx = unaryTape 0 →
      DovetailScratchRun (dovetailSearchTCM M) input α q₂
        (Function.update T dtIdx (unaryTape (Nat.pair m k))) T F := by
    intro α q₁ q₂ T F k hM hpr hIdx
    have hci := dovetail_run_clear (dovetailSearchTCM M) input (r := dtIdx) (by decide)
      hpr (Nat.pair m k) hM (Function.update_self _ _ _)
    rwa [Function.update_idem, ← hIdx, Function.update_eq_self] at hci
  intro d; induction d with
  | zero =>
    intro k hk hd α T F hM hm hLim hIdx hA hB hSt hge
    have hnot : ¬ (k + 1 < C) := by omega
    refine (dovetail_run_pairSub M input (.probeRead ⟨k, hk⟩) hM hm hLim hIdx hA hB).trans
      fun _ hM₁ ↦ ?_
    have hrd := DovetailScratchRun.of_readBit hM₁ (by rfl) (Function.update_self _ _ _)
    cases qa with
    | limit =>
      rw [show Function.update T dtIdx (unaryTape (Nat.pair m k)) dtState (Nat.pair m k) = false
        by rw [Function.update_of_ne (by decide)]; exact hSt k] at hrd
      simp only [Bool.false_eq_true, ↓reduceIte] at hrd
      have hprog_m : (dovetailSearchTCM M).prog (.probeMissClrIdx ⟨k, hk⟩) =
          .dec dtIdx (.probeMissClrIdx ⟨k, hk⟩) .probeDoneClrLim := by
        change TCMInstr.dec dtIdx _ (if hj : k + 1 < C then _ else _) = _; rw [dite_eq_right hnot]
      exact hrd.trans fun _ hM₂ ↦ (hclrIdx hM₂ hprog_m hIdx).trans fun _ hM₃ ↦
        dovetail_run_clear (dovetailSearchTCM M) input (r := dtLim) (by decide) (by rfl) k hM₃ hLim
    | work j =>
      have hkj : k = j.val := by have := hge j rfl; have := j.isLt; omega
      rw [show Function.update T dtIdx (unaryTape (Nat.pair m k)) dtState (Nat.pair m k) = true
        by rw [Function.update_of_ne (by decide)]
           simpa only [activeStateBit, hkj, decide_true] using hSt k] at hrd
      simp only [↓reduceIte] at hrd
      exact hrd.trans fun _ hM₂ ↦ (hclrIdx hM₂ rfl hIdx).trans fun _ hM₃ ↦ by
        have hcl := dovetail_run_clear (dovetailSearchTCM M) input (r := dtLim) (by decide) (by rfl)
          k hM₃ hLim
        rwa [show (⟨k, hk⟩ : Fin C) = j from Fin.ext hkj] at hcl
  | succ d ih =>
    intro k hk hd α T F hM hm hLim hIdx hA hB hSt hge
    have hlt : k + 1 < C := by omega
    refine (dovetail_run_pairSub M input (.probeRead ⟨k, hk⟩) hM hm hLim hIdx hA hB).trans
      fun _ hM₁ ↦ ?_
    have hrd := DovetailScratchRun.of_readBit hM₁ (by rfl) (Function.update_self _ _ _)
    rw [show Function.update T dtIdx (unaryTape (Nat.pair m k)) dtState (Nat.pair m k) =
      activeStateBit qa k by rw [Function.update_of_ne (by decide)]; exact hSt k] at hrd
    by_cases hfound : activeStateBit qa k = true
    · rw [hfound] at hrd; simp only [↓reduceIte] at hrd
      have hqa : qa = .work ⟨k, hk⟩ := by
        cases qa with
        | limit => simp [activeStateBit] at hfound
        | work j =>
          simp only [activeStateBit, decide_eq_true_eq] at hfound
          exact congrArg ITTMActiveState.work (Fin.ext hfound.symm)
      exact hrd.trans fun _ hM₂ ↦ (hclrIdx hM₂ rfl hIdx).trans fun _ hM₃ ↦ by
        have hcl := dovetail_run_clear (dovetailSearchTCM M) input (r := dtLim) (by decide) (by rfl)
          k hM₃ hLim
        rwa [← hqa] at hcl
    · have hfalse : activeStateBit qa k = false := Bool.eq_false_iff.mpr hfound
      rw [hfalse] at hrd; simp only [Bool.false_eq_true, ↓reduceIte] at hrd
      have hprog_m : (dovetailSearchTCM M).prog (.probeMissClrIdx ⟨k, hk⟩) =
          .dec dtIdx (.probeMissClrIdx ⟨k, hk⟩) (.probeIncLim ⟨k + 1, hlt⟩) := by
        change TCMInstr.dec dtIdx _ (if hj : k + 1 < C then _ else _) = _; rw [dite_eq_left hlt]
      refine hrd.trans fun _ hM₂ ↦ (hclrIdx hM₂ hprog_m hIdx).trans fun _ hM₃ ↦
        (DovetailScratchRun.of_inc (r := dtLim) (by decide) hM₃ (by rfl) hLim).trans fun _ hM₄ ↦ ?_
      have hrec := ih (k + 1) hlt (by omega) hM₄
        (by rw [Function.update_of_ne (by decide), hm]) (Function.update_self _ _ _)
        (by rw [Function.update_of_ne (by decide), hIdx])
        (by rw [Function.update_of_ne (by decide), hA])
        (by rw [Function.update_of_ne (by decide), hB])
        (fun i ↦ by rw [Function.update_of_ne (by decide)]; exact hSt i)
        (fun j hj ↦ by
          have hkj : k ≠ j.val := by subst hj; simpa [activeStateBit] using hfalse
          have := hge j hj; omega)
      rwa [Function.update_idem] at hrec

private lemma run_headLoop {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (m : ℕ)
    (qa : ITTMActiveState C) :
    ∀ (d h k : ℕ), h = k + d →
      ∀ {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool},
      (dovetailSearchTCM M).Matches input α (.pair (.headRead qa) (.loadA false)) T F →
      T dtM = unaryTape m → T dtLim = unaryTape k → T dtIdx = unaryTape 0 →
      T dtA = unaryTape 0 → T dtB = unaryTape 0 →
      (∀ i : ℕ, T dtHead (Nat.pair m i) = unaryTape h i) →
      DovetailScratchRun (dovetailSearchTCM M) input α (.readIn qa) T
        (Function.update (Function.update T dtLim (unaryTape h)) dtIdx (unaryTape (Nat.pair m h))) F
  | 0, h, k, hhk, α, T, F, hM, hm, hLim, hIdx, hA, hB, hHd => by
    obtain rfl : h = k := by omega
    refine (dovetail_run_pairSub M input (.headRead qa) hM hm hLim hIdx hA hB).trans
      fun _ hM₁ ↦ ?_
    have hrd := DovetailScratchRun.of_readBit hM₁ (by rfl) (Function.update_self _ _ _)
    rw [show Function.update T dtIdx (unaryTape (Nat.pair m h)) dtHead (Nat.pair m h) = false by
      rw [Function.update_of_ne (by decide), hHd h, unaryTape_apply]
      exact decide_eq_false (by omega)] at hrd
    simp only [Bool.false_eq_true, ↓reduceIte] at hrd
    rwa [show Function.update T dtLim (unaryTape h) = T by rw [← hLim, Function.update_eq_self]]
  | d + 1, h, k, hhk, α, T, F, hM, hm, hLim, hIdx, hA, hB, hHd => by
    refine (dovetail_run_pairSub M input (.headRead qa) hM hm hLim hIdx hA hB).trans
      fun _ hM₁ ↦ ?_
    have hrd := DovetailScratchRun.of_readBit hM₁ (by rfl) (Function.update_self _ _ _)
    rw [show Function.update T dtIdx (unaryTape (Nat.pair m k)) dtHead (Nat.pair m k) = true by
      rw [Function.update_of_ne (by decide), hHd k, unaryTape_apply]
      exact decide_eq_true (by omega)] at hrd
    simp only [↓reduceIte] at hrd
    refine hrd.trans fun _ hM₂ ↦ ?_
    have hci := dovetail_run_clear (dovetailSearchTCM M) input (r := dtIdx) (by decide) (by rfl)
      (Nat.pair m k) hM₂ (Function.update_self _ _ _)
    rw [Function.update_idem, ← hIdx, Function.update_eq_self] at hci
    refine hci.trans fun _ hM₃ ↦
      (DovetailScratchRun.of_inc (r := dtLim) (by decide) hM₃ (by rfl) hLim).trans fun _ hM₄ ↦ ?_
    have hrec := run_headLoop M input m qa d h (k + 1) (by omega) hM₄
      (by rw [Function.update_of_ne (by decide), hm]) (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hIdx])
      (by rw [Function.update_of_ne (by decide), hA])
      (by rw [Function.update_of_ne (by decide), hB])
      (fun i ↦ by rw [Function.update_of_ne (by decide)]; exact hHd i)
    rwa [Function.update_idem] at hrec

private lemma pair_ne_of_snd_ne {m a b : ℕ} (h : a ≠ b) : Nat.pair m a ≠ Nat.pair m b :=
  fun heq ↦ h (by
    have := congrArg (fun k ↦ (Nat.unpair k).2) heq; simpa only [Nat.unpair_pair] using this)

private lemma run_readToExec {C : ℕ} (M : ITTM3 C) (x m : ℕ) (γ : Ordinal.{0})
    (qa : ITTMActiveState C) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool}
    (hM : (dovetailSearchTCM M).Matches (unaryTape x) α (dovetailRoundEntry C) T DovetailReadyFlags)
    (hm : T dtM = unaryTape m) (hLim : T dtLim = unaryTape 0) (hIdx : T dtIdx = unaryTape 0)
    (hA : T dtA = unaryTape 0) (hB : T dtB = unaryTape 0)
    (hmatch : DovetailCopyMatches M x m γ T)
    (hqa : (M.evalConfig (unaryTape (Nat.pair x m)) γ).state = qa.toState) :
    let c := M.evalConfig (unaryTape (Nat.pair x m)) γ
    DovetailScratchRun (dovetailSearchTCM M) (unaryTape x) α
      (.execTrans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)) T
      (Function.update (Function.update T dtLim (unaryTape c.head)) dtIdx
        (unaryTape (Nat.pair m c.head))) DovetailReadyFlags := by
  intro c
  have hst : ∀ i : ℕ, T dtState (Nat.pair m i) = activeStateBit qa i := fun i ↦ by
    have h1 := hmatch.2.2.2.2 i
    change T dtState (Nat.pair m i) =
      (match c.state with | .work j => decide (i = j.val) | _ => false) at h1
    rw [h1, hqa]; cases qa <;> rfl
  have hprobe : DovetailScratchRun (dovetailSearchTCM M) (unaryTape x) α
      (.pair (.headRead qa) (.loadA false)) T T DovetailReadyFlags ∨
      qa = .limit ∧ dovetailRoundEntry C = .pair (.headRead .limit) (.loadA false) := by
    by_cases hC : 0 < C
    · left
      rw [show dovetailRoundEntry C = .pair (.probeRead ⟨0, hC⟩) (.loadA false) from
        dite_eq_left hC] at hM
      have hr := run_probeLoop M (unaryTape x) m qa (C - 1) 0 hC (by omega) hM
        hm hLim hIdx hA hB hst (fun _ _ ↦ Nat.zero_le _)
      rwa [show Function.update T dtLim (unaryTape 0) = T by rw [← hLim, Function.update_eq_self]]
        at hr
    · right
      exact ⟨by cases qa with | limit => rfl | work j => exact absurd j.isLt (by omega),
        dite_eq_right hC⟩
  have hgoHead : ∀ {α'} (hM' : (dovetailSearchTCM M).Matches (unaryTape x) α'
      (.pair (.headRead qa) (.loadA false)) T DovetailReadyFlags),
      DovetailScratchRun (dovetailSearchTCM M) (unaryTape x) α'
        (.execTrans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)) T
        (Function.update (Function.update T dtLim (unaryTape c.head)) dtIdx
          (unaryTape (Nat.pair m c.head))) DovetailReadyFlags := fun hM' ↦ by
    refine (run_headLoop M (unaryTape x) m qa c.head c.head 0 (by omega) hM'
      hm hLim hIdx hA hB hmatch.2.2.2.1).trans fun _ hM₁ ↦ ?_
    let T₁ := Function.update (Function.update T dtLim (unaryTape c.head)) dtIdx
      (unaryTape (Nat.pair m c.head))
    have hread : ∀ {α' q} {t : Fin 11} {f : Bool → DovetailQ C} {b : Bool},
        (dovetailSearchTCM M).Matches (unaryTape x) α' q T₁ DovetailReadyFlags →
        (dovetailSearchTCM M).prog q = .readBit t dtIdx (f true) (f false) →
        t ≠ dtIdx → t ≠ dtLim → T t (Nat.pair m c.head) = b →
        DovetailScratchRun (dovetailSearchTCM M) (unaryTape x) α' (f b) T₁ T₁
          DovetailReadyFlags := by
      intro α' q t f b hMq hpr htI htL hTb
      have hr := DovetailScratchRun.of_readBit hMq hpr (Function.update_self _ _ _)
      have hval : T₁ t (Nat.pair m c.head) = b := by
        simp only [T₁, Function.update_of_ne htI, Function.update_of_ne htL, hTb]
      have hif : (if T₁ t (Nat.pair m c.head) = true then f true else f false) = f b := by
        rw [hval]; cases b <;> rfl
      rwa [hif] at hr
    refine (hread (f := DovetailQ.readScr qa) hM₁ rfl (by decide) (by decide)
      (hmatch.1 c.head)).trans fun _ hM₂ ↦ ?_
    refine (hread (f := DovetailQ.readOut qa (c.inputTape c.head)) hM₂ rfl (by decide) (by decide)
      (hmatch.2.1 c.head)).trans fun _ hM₃ ↦ ?_
    exact hread (f := DovetailQ.execTrans qa (c.inputTape c.head) (c.scratchTape c.head)) hM₃ rfl
      (by decide) (by decide) (hmatch.2.2.1 c.head)
  rcases hprobe with hpr | ⟨rfl, hent⟩
  · exact hpr.trans fun _ hM' ↦ hgoHead hM'
  · rw [hent] at hM; exact hgoHead hM

private def clearOldStateTrack {C : ℕ} (m : ℕ) (qa : ITTMActiveState C)
    (T : Fin 11 → ℕ → Bool) : Fin 11 → ℕ → Bool :=
  match qa with
  | .limit => T
  | .work j => Function.update T dtState (Function.update (T dtState) (Nat.pair m j.val) false)

private def setNewStateTrack {C : ℕ} (m : ℕ) (qa' : ITTMActiveState C)
    (T : Fin 11 → ℕ → Bool) : Fin 11 → ℕ → Bool :=
  match qa' with
  | .limit => T
  | .work j' => Function.update T dtState (Function.update (T dtState) (Nat.pair m j'.val) true)

private lemma clearOldStateTrack_of_ne {C : ℕ} (m : ℕ) (qa : ITTMActiveState C)
    (T : Fin 11 → ℕ → Bool) {t : Fin 11} (ht : t ≠ dtState) :
    clearOldStateTrack m qa T t = T t := by
  cases qa with | limit => rfl | work j => exact Function.update_of_ne ht _ _

private lemma setNewStateTrack_of_ne {C : ℕ} (m : ℕ) (qa' : ITTMActiveState C)
    (T : Fin 11 → ℕ → Bool) {t : Fin 11} (ht : t ≠ dtState) :
    setNewStateTrack m qa' T t = T t := by
  cases qa' with | limit => rfl | work j' => exact Function.update_of_ne ht _ _

private lemma run_afterClearOld {C : ℕ} (M : ITTM3 C) (x m : ℕ) (qa' : ITTMActiveState C)
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool}
    (hM : (dovetailSearchTCM M).Matches (unaryTape x) α (dovetailAfterClearOld qa') T
      DovetailReadyFlags)
    (hm : T dtM = unaryTape m) (hLim : T dtLim = unaryTape 0) (hIdx : T dtIdx = unaryTape 0)
    (hA : T dtA = unaryTape 0) (hB : T dtB = unaryTape 0) :
    DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α (dovetailRoundEntry C) T
      (Function.update (setNewStateTrack m qa' T) dtM (unaryTape (m + 1))) DovetailReadyFlags := by
  cases qa' with
  | limit =>
    exact (DovetailScratchRun.of_inc (r := dtM) (by decide) hM (by rfl) hm).toCopyRun m
  | work j' =>
    refine DovetailCopyRun.trans_left (dovetail_run_gotoLoadAndPair M (unaryTape x) j'
      .stateWriteTrue rfl hM hm hLim hIdx hA hB) fun _ hM₁ ↦ ?_
    let T_a := Function.update (Function.update T dtLim (unaryTape j'.val)) dtIdx
      (unaryTape (Nat.pair m j'.val))
    let T_b := Function.update T_a dtState (Function.update (T_a dtState) (Nat.pair m j'.val) true)
    have h3 := (DovetailCopyRun.of_writeCopy (t := dtState) (r := dtIdx) (m := m) (i := j'.val)
      (by decide) (by decide) hM₁ (by rfl) (Function.update_self _ _ _)).trans_scratch
      (q₂ := dovetailRoundEntry C)
      (T₂ := Function.update (Function.update (Function.update T_b dtIdx (unaryTape 0))
        dtLim (unaryTape 0)) dtM (unaryTape (m + 1)))
      (fun _ hM₂ ↦
        (dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtIdx) (by decide)
          (by rfl) (Nat.pair m j'.val) hM₂
          (by rw [Function.update_of_ne (by decide), Function.update_self])).trans fun _ hM₃ ↦
        (dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtLim) (by decide)
          (by rfl) j'.val hM₃ (by rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self])).trans fun _ hM₄ ↦
        DovetailScratchRun.of_inc (r := dtM) (by decide) hM₄ (by rfl)
          (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hm]))
      (fun t ht ↦ by
        rw [Function.update_of_ne (track_ne_of_lt (by change t.val < 6; omega)),
          Function.update_of_ne (track_ne_of_lt (by change t.val < 7; omega)),
          Function.update_of_ne (track_ne_of_lt (by change t.val < 8; omega))])
    have heq : Function.update (Function.update (Function.update T_b dtIdx (unaryTape 0))
        dtLim (unaryTape 0)) dtM (unaryTape (m + 1)) =
        Function.update (setNewStateTrack m (.work j') T) dtM (unaryTape (m + 1)) := by
      ext t p; by_cases hM' : t = dtM
      · subst hM'; simp only [Function.update_self]
      · rw [Function.update_of_ne hM', Function.update_of_ne hM']; by_cases hL' : t = dtLim
        · subst hL'; rw [Function.update_self, setNewStateTrack_of_ne _ _ _ (by decide), hLim]
        · rw [Function.update_of_ne hL']; by_cases hI' : t = dtIdx
          · subst hI'; rw [Function.update_self, setNewStateTrack_of_ne _ _ _ (by decide), hIdx]
          · rw [Function.update_of_ne hI']; dsimp only [T_b, T_a, setNewStateTrack]
            by_cases hS' : t = dtState
            · subst hS'; rw [Function.update_self, Function.update_self,
                Function.update_of_ne hI', Function.update_of_ne hL']
            · rw [Function.update_of_ne hS', Function.update_of_ne hS',
                Function.update_of_ne hI', Function.update_of_ne hL']
    rwa [heq] at h3

private lemma run_afterHead {C : ℕ} (M : ITTM3 C) (x m : ℕ) (qa qa' : ITTMActiveState C)
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool}
    (hM : (dovetailSearchTCM M).Matches (unaryTape x) α (dovetailAfterHead qa qa') T
      DovetailReadyFlags)
    (hm : T dtM = unaryTape m) (hLim : T dtLim = unaryTape 0) (hIdx : T dtIdx = unaryTape 0)
    (hA : T dtA = unaryTape 0) (hB : T dtB = unaryTape 0) :
    DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α (dovetailRoundEntry C) T
      (Function.update (setNewStateTrack m qa' (clearOldStateTrack m qa T)) dtM (unaryTape (m + 1)))
      DovetailReadyFlags := by
  cases qa with
  | limit => exact run_afterClearOld M x m qa' hM hm hLim hIdx hA hB
  | work j =>
    refine DovetailCopyRun.trans_left (dovetail_run_gotoLoadAndPair M (unaryTape x) j
      (.stateWriteFalse qa') rfl hM hm hLim hIdx hA hB) fun _ hM₁ ↦ ?_
    let T_a := Function.update (Function.update T dtLim (unaryTape j.val)) dtIdx
      (unaryTape (Nat.pair m j.val))
    let T_b := Function.update T_a dtState (Function.update (T_a dtState) (Nat.pair m j.val) false)
    have h23 := (DovetailCopyRun.of_writeCopy (t := dtState) (r := dtIdx) (m := m) (i := j.val)
      (by decide) (by decide) hM₁ (by rfl) (Function.update_self _ _ _)).trans_scratch
      (q₂ := dovetailAfterClearOld qa')
      (T₂ := Function.update (Function.update T_b dtIdx (unaryTape 0)) dtLim (unaryTape 0))
      (fun _ hM₂ ↦
        (dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtIdx) (by decide)
          (by rfl) (Nat.pair m j.val) hM₂
          (by rw [Function.update_of_ne (by decide), Function.update_self])).trans fun _ hM₃ ↦
        dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtLim) (by decide)
          (by rfl) j.val hM₃ (by rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]))
      (fun t ht ↦ by
        rw [Function.update_of_ne (track_ne_of_lt (by change t.val < 7; omega)),
          Function.update_of_ne (track_ne_of_lt (by change t.val < 8; omega))])
    let T_cl := clearOldStateTrack m (.work j) T
    have heq_cl : Function.update (Function.update T_b dtIdx (unaryTape 0)) dtLim (unaryTape 0) =
        T_cl := by
      ext t p; by_cases hL' : t = dtLim
      · subst hL'; rw [Function.update_self]; dsimp only [T_cl]
        rw [clearOldStateTrack_of_ne _ _ _ (by decide), hLim]
      · rw [Function.update_of_ne hL']; by_cases hI' : t = dtIdx
        · subst hI'; rw [Function.update_self]; dsimp only [T_cl]
          rw [clearOldStateTrack_of_ne _ _ _ (by decide), hIdx]
        · rw [Function.update_of_ne hI']; dsimp only [T_b, T_a, T_cl, clearOldStateTrack]
          by_cases hS' : t = dtState
          · subst hS'; rw [Function.update_self, Function.update_self,
              Function.update_of_ne hI', Function.update_of_ne hL']
          · rw [Function.update_of_ne hS', Function.update_of_ne hS',
              Function.update_of_ne hI', Function.update_of_ne hL']
    rw [heq_cl] at h23
    refine h23.trans (fun _ hM₄ ↦ run_afterClearOld M x m qa' hM₄
      (by dsimp only [T_cl]; rw [clearOldStateTrack_of_ne _ _ _ (by decide), hm])
      (by dsimp only [T_cl]; rw [clearOldStateTrack_of_ne _ _ _ (by decide), hLim])
      (by dsimp only [T_cl]; rw [clearOldStateTrack_of_ne _ _ _ (by decide), hIdx])
      (by dsimp only [T_cl]; rw [clearOldStateTrack_of_ne _ _ _ (by decide), hA])
      (by dsimp only [T_cl]; rw [clearOldStateTrack_of_ne _ _ _ (by decide), hB]))
      (fun t _ ht3 i ↦ Or.inl (by
        dsimp only [T_cl]
        rw [clearOldStateTrack_of_ne _ _ _ (track_ne_of_lt (by change t.val < 5; omega)),
          Function.update_of_ne (track_ne_of_lt (by change t.val < 8; omega)),
          Function.update_of_ne (track_ne_of_lt (by change t.val < 7; omega))]))

private def headUpdateTrack (m h : ℕ) (dir : HeadDir) (T : Fin 11 → ℕ → Bool) :
    Fin 11 → ℕ → Bool :=
  let Th := match dir with
    | .stay => T
    | .right => Function.update T dtHead (Function.update (T dtHead) (Nat.pair m h) true)
    | .left => match h with
      | 0 => T
      | h' + 1 => Function.update T dtHead (Function.update (T dtHead) (Nat.pair m h') false)
  Function.update (Function.update Th dtIdx (unaryTape 0)) dtLim (unaryTape 0)

private lemma headUpdateTrack_of_ne {m h : ℕ} {dir : HeadDir} {T : Fin 11 → ℕ → Bool}
    {t : Fin 11} (htH : t ≠ dtHead) (htL : t ≠ dtLim) (htI : t ≠ dtIdx) :
    headUpdateTrack m h dir T t = T t := by
  dsimp only [headUpdateTrack]; rw [Function.update_of_ne htL, Function.update_of_ne htI]
  cases dir with
  | stay => rfl
  | right => exact Function.update_of_ne htH _ _
  | left => cases h with | zero => rfl | succ h' => exact Function.update_of_ne htH _ _

private lemma headUpdateTrack_dtLim (m h : ℕ) (dir : HeadDir) (T : Fin 11 → ℕ → Bool) :
    headUpdateTrack m h dir T dtLim = unaryTape 0 := by
  dsimp only [headUpdateTrack]; exact Function.update_self _ _ _

private lemma headUpdateTrack_dtIdx (m h : ℕ) (dir : HeadDir) (T : Fin 11 → ℕ → Bool) :
    headUpdateTrack m h dir T dtIdx = unaryTape 0 := by
  dsimp only [headUpdateTrack]; rw [Function.update_of_ne (by decide), Function.update_self]

private lemma headUpdateTrack_dtHead {m h : ℕ} {dir : HeadDir} {T : Fin 11 → ℕ → Bool}
    (hHd : ∀ i : ℕ, T dtHead (Nat.pair m i) = unaryTape h i) (i : ℕ) :
    headUpdateTrack m h dir T dtHead (Nat.pair m i) = unaryTape (dir.move h) i := by
  dsimp only [headUpdateTrack]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  cases dir with
  | stay => exact hHd i
  | right =>
    dsimp only; rw [HeadDir.move_right, Function.update_self]
    by_cases hi : i = h
    · subst hi; simp [unaryTape_apply]
    · rw [Function.update_of_ne (pair_ne_of_snd_ne hi), hHd i, unaryTape_apply, unaryTape_apply]
      have : (i < h) ↔ (i < h + 1) := by omega
      simp [this]
  | left =>
    cases h with
    | zero => exact hHd i
    | succ h' =>
      change Function.update T dtHead (Function.update (T dtHead) (Nat.pair m h') false)
        dtHead (Nat.pair m i) = unaryTape h' i
      rw [Function.update_self]
      by_cases hi : i = h'
      · subst hi; simp [unaryTape_apply]
      · rw [Function.update_of_ne (pair_ne_of_snd_ne hi), hHd i, unaryTape_apply, unaryTape_apply]
        have : (i < h' + 1) ↔ (i < h') := by omega
        simp [this]

private lemma run_headUpdate {C : ℕ} (M : ITTM3 C) (x m h : ℕ) (qa qa' : ITTMActiveState C)
    (dir : HeadDir) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool}
    (hM : (dovetailSearchTCM M).Matches (unaryTape x) α
      (match dir with
        | .right => .headWriteTrue qa qa'
        | .stay => .postHeadClrIdx qa qa'
        | .left => .headLeftClrIdx qa qa') T DovetailReadyFlags)
    (hm : T dtM = unaryTape m) (hLim : T dtLim = unaryTape h)
    (hIdx : T dtIdx = unaryTape (Nat.pair m h))
    (hA : T dtA = unaryTape 0) (hB : T dtB = unaryTape 0) :
    DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α (dovetailAfterHead qa qa') T
      (headUpdateTrack m h dir T) DovetailReadyFlags := by
  cases dir with
  | stay =>
    refine ((dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtIdx) (by decide)
      (by rfl) (Nat.pair m h) hM hIdx).trans fun _ hM₁ ↦
      dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtLim) (by decide)
        (by rfl) h hM₁ (by rw [Function.update_of_ne (by decide), hLim])).toCopyRun m
  | right =>
    exact (DovetailCopyRun.of_writeCopy (t := dtHead) (r := dtIdx) (m := m) (i := h)
      (by decide) (by decide) hM (by rfl) hIdx).trans_scratch
      (fun _ hM₁ ↦
        (dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtIdx) (by decide)
          (by rfl) (Nat.pair m h) hM₁ (by simp [show dtIdx ≠ dtHead by decide, hIdx])).trans
        fun _ hM₂ ↦ dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtLim) (by decide)
          (by rfl) h hM₂ (by simp [show dtLim ≠ dtIdx by decide,
            show dtLim ≠ dtHead by decide, hLim]))
      (fun t ht ↦ by
        dsimp only [headUpdateTrack]
        rw [Function.update_of_ne (track_ne_of_lt (by change t.val < 7; omega)),
          Function.update_of_ne (track_ne_of_lt (by change t.val < 8; omega))])
  | left =>
    have hci := dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtIdx) (by decide)
      (by rfl) (Nat.pair m h) hM hIdx
    cases h with
    | zero =>
      have h12 := (hci.trans fun _ hM₁ ↦ DovetailScratchRun.of_dec_zero hM₁ (by rfl)
        (by rw [Function.update_of_ne (by decide), hLim]; rfl)).toCopyRun m
      have heq : Function.update T dtIdx (unaryTape 0) = headUpdateTrack m 0 .left T := by
        ext t p; by_cases hL : t = dtLim
        · subst hL; rw [headUpdateTrack_dtLim, Function.update_of_ne (by decide), hLim]
        · by_cases hI : t = dtIdx
          · subst hI; rw [headUpdateTrack_dtIdx, Function.update_self]
          · dsimp only [headUpdateTrack]; rw [Function.update_of_ne hL, Function.update_of_ne hI]
      rwa [heq] at h12
    | succ h' =>
      have h123 : DovetailScratchRun (dovetailSearchTCM M) (unaryTape x) α
          (.headWriteFalse qa qa') T
          (Function.update (Function.update T dtLim (unaryTape h')) dtIdx
            (unaryTape (Nat.pair m h'))) DovetailReadyFlags := by
        refine hci.trans fun _ hM₁ ↦
          (DovetailScratchRun.of_dec_pos (r := dtLim) (by decide) hM₁ (by rfl)
            (by rw [Function.update_of_ne (by decide), hLim])).trans fun _ hM₂ ↦ ?_
        have hp := dovetail_run_pairSub M (unaryTape x) (.headWriteFalse qa qa') (a := m) (b := h')
          hM₂
          (by change Function.update (Function.update T dtIdx (unaryTape 0)) dtLim (unaryTape h')
                dtM = unaryTape m
              rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hm])
          (Function.update_self _ _ _)
          (by rw [Function.update_of_ne (by decide), Function.update_self])
          (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hA])
          (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hB])
        have heq : Function.update (Function.update (Function.update T dtIdx (unaryTape 0)) dtLim
            (unaryTape h')) dtIdx (unaryTape (Nat.pair m h')) =
            Function.update (Function.update T dtLim (unaryTape h')) dtIdx
              (unaryTape (Nat.pair m h')) := by
          ext t; by_cases hI : t = dtIdx
          · subst hI; simp
          · by_cases hL : t = dtLim
            · subst hL; simp [show dtLim ≠ dtIdx by decide]
            · simp [hI, hL]
        rwa [heq] at hp
      let T_p := Function.update (Function.update T dtLim (unaryTape h')) dtIdx
        (unaryTape (Nat.pair m h'))
      let T_w := Function.update T_p dtHead (Function.update (T_p dtHead) (Nat.pair m h') false)
      have htot : DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α (dovetailAfterHead qa qa')
          T (Function.update (Function.update T_w dtIdx (unaryTape 0)) dtLim (unaryTape 0))
          DovetailReadyFlags :=
        DovetailCopyRun.trans_left h123 fun _ hM₃ ↦
          (DovetailCopyRun.of_writeCopy (t := dtHead) (r := dtIdx) (m := m) (i := h')
            (by decide) (by decide) hM₃ (by rfl) (Function.update_self _ _ _)).trans_scratch
          (fun _ hM₄ ↦
            (dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtIdx)
              (by decide) (by rfl) (Nat.pair m h') hM₄
              (by rw [Function.update_of_ne (by decide), Function.update_self])).trans
            fun _ hM₅ ↦ dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtLim)
              (by decide) (by rfl) h' hM₅ (by rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_self]))
          (fun t ht ↦ by
            rw [Function.update_of_ne (track_ne_of_lt (by change t.val < 7; omega)),
              Function.update_of_ne (track_ne_of_lt (by change t.val < 8; omega))])
      have heq : Function.update (Function.update T_w dtIdx (unaryTape 0)) dtLim (unaryTape 0) =
          headUpdateTrack m (h' + 1) .left T := by
        ext t p; by_cases hL : t = dtLim
        · subst hL; simp [headUpdateTrack]
        · by_cases hI : t = dtIdx
          · subst hI; simp [headUpdateTrack, show dtIdx ≠ dtLim by decide]
          · by_cases hH : t = dtHead
            · subst hH; simp [T_w, T_p, headUpdateTrack, hL, hI]
            · simp [T_w, T_p, headUpdateTrack, hL, hI, hH]
      rwa [heq] at htot

private def RoundInv {C : ℕ} (M : ITTM3 C) (x : ℕ) (γ : Ordinal.{0}) (m : ℕ)
    (T : Fin 11 → ℕ → Bool) : Prop :=
  T dtX = unaryTape x ∧
  (∀ m' < m, DovetailCopyMatches M x m' (γ + 1) T) ∧
  (∀ m', m ≤ m' → DovetailCopyMatches M x m' γ T) ∧
  T dtM = unaryTape m ∧ T dtLim = unaryTape 0 ∧ T dtIdx = unaryTape 0 ∧
  T dtA = unaryTape 0 ∧ T dtB = unaryTape 0

private lemma run_roundOneCopy_active {C : ℕ} (M : ITTM3 C) (x m : ℕ) (γ : Ordinal.{0})
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool}
    (hM : (dovetailSearchTCM M).Matches (unaryTape x) α (dovetailRoundEntry C) T DovetailReadyFlags)
    (hinv : RoundInv M x γ m T)
    (hno0 : (M.evalConfig (unaryTape (Nat.pair x m)) γ).state ≠ .halt)
    (hno1 : (M.evalConfig (unaryTape (Nat.pair x m)) (γ + 1)).state ≠ .halt) :
    ∃ T', DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α (dovetailRoundEntry C) T T'
      DovetailReadyFlags ∧ RoundInv M x γ (m + 1) T' := by
  rcases hinv with ⟨hX, hdone, htodo, hm, hLim, hIdx, hA, hB⟩
  have hmatch := htodo m le_rfl
  let c := M.evalConfig (unaryTape (Nat.pair x m)) γ
  have hex_qa : ∃ qa : ITTMActiveState C, c.state = qa.toState := by
    cases hs : c.state with
    | halt => exact absurd hs hno0 | limit => exact ⟨.limit, rfl⟩ | work j => exact ⟨.work j, rfl⟩
  obtain ⟨qa, hqa⟩ := hex_qa
  have hstep_eq : M.evalConfig (unaryTape (Nat.pair x m)) (γ + 1) =
      let res := M.trans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
      ⟨res.1, res.2.2.move c.head, Function.update c.inputTape c.head res.2.1.1,
        Function.update c.scratchTape c.head res.2.1.2.1,
        Function.update c.outputTape c.head res.2.1.2.2⟩ := by
    rw [M.evalConfig_add_one]; change M.step c = _
    rcases c with ⟨st, hd, inT, scrT, outT⟩; dsimp only at hqa; subst hqa
    cases qa with | limit => exact M.step_limit .. | work j => exact M.step_work j ..
  let res := M.trans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
  have hex_qa' : ∃ qa' : ITTMActiveState C, res.1 = qa'.toState := by
    cases hs : res.1 with
    | halt => exact absurd (by rw [hstep_eq]; exact hs) hno1
    | limit => exact ⟨.limit, rfl⟩ | work j' => exact ⟨.work j', rfl⟩
  obtain ⟨qa', hqa'⟩ := hex_qa'
  let T₁ := Function.update (Function.update T dtLim (unaryTape c.head)) dtIdx
    (unaryTape (Nat.pair m c.head))
  have hprog_ex : (dovetailSearchTCM M).prog
      (.execTrans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)) =
      .writeBit dtIn dtIdx res.2.1.1 (.writeScr qa qa' res.2.1.2.1 res.2.1.2.2 res.2.2) := by
    change (match res.1 with | .halt => _ | .limit => _ | .work _ => _) = _
    rw [hqa']; cases qa' <;> rfl
  let T_in := Function.update T₁ dtIn (Function.update (T₁ dtIn) (Nat.pair m c.head) res.2.1.1)
  let T_scr := Function.update T_in dtScr (Function.update (T_in dtScr) (Nat.pair m c.head)
    res.2.1.2.1)
  let T_out := Function.update T_scr dtOut (Function.update (T_scr dtOut) (Nat.pair m c.head)
    res.2.1.2.2)
  have hwr : DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α
      (match res.2.2 with
        | .right => .headWriteTrue qa qa'
        | .stay => .postHeadClrIdx qa qa'
        | .left => .headLeftClrIdx qa qa') T T_out DovetailReadyFlags := by
    refine DovetailCopyRun.trans_left (run_readToExec M x m γ qa hM hm hLim hIdx hA hB hmatch hqa)
      fun _ hM₁ ↦ ?_
    have hw12 := (DovetailCopyRun.of_writeCopy (t := dtIn) (r := dtIdx) (m := m) (i := c.head)
      (by decide) (by decide) hM₁ hprog_ex (Function.update_self _ _ _)).trans
      (fun _ hM₂ ↦ DovetailCopyRun.of_writeCopy (t := dtScr) (r := dtIdx) (m := m) (i := c.head)
        (by decide) (by decide) hM₂ (by rfl)
        (by rw [Function.update_of_ne (by decide), Function.update_self]))
      (fun t _ _ i ↦ (eq_or_ne t dtScr).elim
        (fun h ↦ by subst h; exact Or.inl (by rw [Function.update_of_ne (by decide)]))
        (fun h ↦ Or.inr (by rw [Function.update_of_ne h])))
    exact hw12.trans
      (fun _ hM₃ ↦ DovetailCopyRun.of_writeCopy (t := dtOut) (r := dtIdx) (m := m) (i := c.head)
        (by decide) (by decide) hM₃ (by rfl)
        (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_self]))
      (fun t _ _ i ↦ (eq_or_ne t dtOut).elim
        (fun h ↦ by subst h; exact Or.inl (by rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]))
        (fun h ↦ Or.inr (by dsimp only [T_out]; rw [Function.update_of_ne h])))
  have hTout_ne : ∀ t : Fin 11, t ≠ dtIn → t ≠ dtScr → t ≠ dtOut → T_out t = T₁ t :=
    fun t h1 h2 h3 ↦ by dsimp only [T_out, T_scr, T_in]; simp [h1, h2, h3]
  have hT1_ne : ∀ t : Fin 11, t ≠ dtLim → t ≠ dtIdx → T₁ t = T t :=
    fun t hL hI ↦ by dsimp only [T₁]; rw [Function.update_of_ne hI, Function.update_of_ne hL]
  let T_hd := headUpdateTrack m c.head res.2.2 T_out
  have hThd_ne : ∀ t : Fin 11, t ≠ dtHead → t ≠ dtLim → t ≠ dtIdx → T_hd t = T_out t :=
    fun _ h1 h2 h3 ↦ headUpdateTrack_of_ne h1 h2 h3
  let T_cl := clearOldStateTrack m qa T_hd
  let T_st := setNewStateTrack m qa' T_cl
  let T_fin := Function.update T_st dtM (unaryTape (m + 1))
  have hwr_hd : DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α (dovetailAfterHead qa qa')
      T T_hd DovetailReadyFlags :=
    hwr.trans
      (fun _ hM' ↦ run_headUpdate M x m c.head qa qa' res.2.2 hM'
        (by rw [hTout_ne dtM (by decide) (by decide) (by decide),
          hT1_ne dtM (by decide) (by decide), hm])
        (by rw [hTout_ne dtLim (by decide) (by decide) (by decide)]; dsimp only [T₁]
            rw [Function.update_of_ne (by decide), Function.update_self])
        (by rw [hTout_ne dtIdx (by decide) (by decide) (by decide)]
            exact Function.update_self _ _ _)
        (by rw [hTout_ne dtA (by decide) (by decide) (by decide),
          hT1_ne dtA (by decide) (by decide), hA])
        (by rw [hTout_ne dtB (by decide) (by decide) (by decide),
          hT1_ne dtB (by decide) (by decide), hB]))
      (fun t _ ht3 i ↦ Or.inr (congrFun (hThd_ne t
        (track_ne_of_lt (by change t.val < 4; omega))
        (track_ne_of_lt (by change t.val < 7; omega))
        (track_ne_of_lt (by change t.val < 8; omega))) _).symm)
  have hT_fin_ne : ∀ t : Fin 11, t ≠ dtM → t ≠ dtState → T_fin t = T_hd t := fun t htM htS ↦ by
    dsimp only [T_fin, T_st, T_cl]
    rw [Function.update_of_ne htM, setNewStateTrack_of_ne _ _ _ htS,
      clearOldStateTrack_of_ne _ _ _ htS]
  have hfin : DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α (dovetailRoundEntry C)
      T T_fin DovetailReadyFlags :=
    hwr_hd.trans (fun _ hM' ↦ run_afterHead M x m qa qa' hM'
      (by rw [hThd_ne dtM (by decide) (by decide) (by decide),
        hTout_ne dtM (by decide) (by decide) (by decide), hT1_ne dtM (by decide) (by decide), hm])
      (headUpdateTrack_dtLim ..) (headUpdateTrack_dtIdx ..)
      (by rw [hThd_ne dtA (by decide) (by decide) (by decide),
        hTout_ne dtA (by decide) (by decide) (by decide), hT1_ne dtA (by decide) (by decide), hA])
      (by rw [hThd_ne dtB (by decide) (by decide) (by decide),
        hTout_ne dtB (by decide) (by decide) (by decide), hT1_ne dtB (by decide) (by decide), hB]))
      (fun t _ ht3 i ↦ Or.inr (congrFun (hT_fin_ne t
        (track_ne_of_lt (by change t.val < 6; omega))
        (track_ne_of_lt (by change t.val < 5; omega))).symm _))
  have hag := hfin.agree
  have hupd_copy : ∀ {f g : ℕ → Bool} {b : Bool}, (∀ i, f (Nat.pair m i) = g i) →
      ∀ i, Function.update f (Nat.pair m c.head) b (Nat.pair m i) =
        Function.update g c.head b i := fun hfg i ↦ by
    by_cases hi : i = c.head
    · subst hi; simp
    · rw [Function.update_of_ne (pair_ne_of_snd_ne hi), Function.update_of_ne hi, hfg i]
  have hmatch_self : DovetailCopyMatches M x m (γ + 1) T_fin := by
    rw [dovetailCopyMatches_iff, hstep_eq]; dsimp only
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hT_fin_ne dtIn (by decide) (by decide),
        hThd_ne dtIn (by decide) (by decide) (by decide)]
      dsimp only [T_out, T_scr, T_in]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_self]
      exact hupd_copy (fun j ↦ by rw [hT1_ne dtIn (by decide) (by decide)]; exact hmatch.1 j) i
    · rw [hT_fin_ne dtScr (by decide) (by decide),
        hThd_ne dtScr (by decide) (by decide) (by decide)]
      dsimp only [T_out, T_scr, T_in]
      rw [Function.update_of_ne (by decide), Function.update_self]
      exact hupd_copy (fun j ↦ by
        rw [Function.update_of_ne (by decide), hT1_ne dtScr (by decide) (by decide)]
        exact hmatch.2.1 j) i
    · rw [hT_fin_ne dtOut (by decide) (by decide),
        hThd_ne dtOut (by decide) (by decide) (by decide)]
      dsimp only [T_out, T_scr, T_in]; rw [Function.update_self]
      exact hupd_copy (fun j ↦ by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          hT1_ne dtOut (by decide) (by decide)]
        exact hmatch.2.2.1 j) i
    · rw [hT_fin_ne dtHead (by decide) (by decide)]
      exact headUpdateTrack_dtHead (fun j ↦ by
        rw [hTout_ne dtHead (by decide) (by decide) (by decide),
          hT1_ne dtHead (by decide) (by decide)]
        exact hmatch.2.2.2.1 j) i
    · have hThd_st : ∀ i : ℕ, T_hd dtState (Nat.pair m i) = activeStateBit qa i := fun i ↦ by
        rw [hThd_ne dtState (by decide) (by decide) (by decide),
          hTout_ne dtState (by decide) (by decide) (by decide),
          hT1_ne dtState (by decide) (by decide)]
        have h1 := hmatch.2.2.2.2 i
        change T dtState (Nat.pair m i) =
          (match c.state with | .work j => decide (i = j.val) | _ => false) at h1
        rw [h1, hqa]; cases qa <;> rfl
      have hTcl_st : ∀ i : ℕ, T_cl dtState (Nat.pair m i) = false := fun i ↦ by
        dsimp only [T_cl, clearOldStateTrack]; cases qa with
        | limit => exact hThd_st i
        | work j =>
          dsimp only; rw [Function.update_self]
          by_cases hij : i = j.val
          · subst hij; simp
          · rw [Function.update_of_ne (pair_ne_of_snd_ne hij), hThd_st i]
            exact decide_eq_false hij
      have hres1 : (M.trans qa (c.inputTape c.head) (c.scratchTape c.head)
          (c.outputTape c.head)).1 = qa'.toState := hqa'
      rw [hres1]; dsimp only [T_fin]; rw [Function.update_of_ne (by decide)]
      dsimp only [T_st, setNewStateTrack]; cases qa' with
      | limit => exact hTcl_st i
      | work j' =>
        dsimp only; rw [Function.update_self]
        by_cases hij : i = j'.val
        · subst hij; simp
        · rw [Function.update_of_ne (pair_ne_of_snd_ne hij), hTcl_st i]
          exact (decide_eq_false hij).symm
  refine ⟨T_fin, hfin, hag.1.symm.trans hX, fun m' hm' ↦ ?_, fun m' hm' ↦
      dovetailCopyMatches_of_copyAgree (by omega) hag (htodo m' (by omega)),
    Function.update_self _ _ _,
    by rw [hT_fin_ne dtLim (by decide) (by decide)]; exact headUpdateTrack_dtLim ..,
    by rw [hT_fin_ne dtIdx (by decide) (by decide)]; exact headUpdateTrack_dtIdx ..,
    by rw [hT_fin_ne dtA (by decide) (by decide), hThd_ne dtA (by decide) (by decide) (by decide),
        hTout_ne dtA (by decide) (by decide) (by decide), hT1_ne dtA (by decide) (by decide), hA],
    by rw [hT_fin_ne dtB (by decide) (by decide), hThd_ne dtB (by decide) (by decide) (by decide),
        hTout_ne dtB (by decide) (by decide) (by decide), hT1_ne dtB (by decide) (by decide), hB]⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
  · exact dovetailCopyMatches_of_copyAgree (by omega) hag (hdone m' hlt)
  · exact hmatch_self

private lemma run_roundOneCopy_halts {C : ℕ} (M : ITTM3 C) (x m : ℕ) (γ : Ordinal.{0})
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool}
    (hM : (dovetailSearchTCM M).Matches (unaryTape x) α (dovetailRoundEntry C) T DovetailReadyFlags)
    (hinv : RoundInv M x γ m T)
    (hno0 : (M.evalConfig (unaryTape (Nat.pair x m)) γ).state ≠ .halt)
    (h1 : (M.evalConfig (unaryTape (Nat.pair x m)) (γ + 1)).state = .halt) :
    ∃ k : ℕ, 0 < k ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt) ∧
      ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) (α + (k : Ordinal.{0}))).state =
        .halt ∧
      ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) (α + (k : Ordinal.{0}))).outputTape =
        unaryTape m := by
  rcases hinv with ⟨_, _, htodo, hm, hLim, hIdx, hA, hB⟩
  let c := M.evalConfig (unaryTape (Nat.pair x m)) γ
  have hex_qa : ∃ qa : ITTMActiveState C, c.state = qa.toState := by
    cases hs : c.state with
    | halt => exact absurd hs hno0 | limit => exact ⟨.limit, rfl⟩ | work j => exact ⟨.work j, rfl⟩
  obtain ⟨qa, hqa⟩ := hex_qa
  have hres_halt : (M.trans qa (c.inputTape c.head) (c.scratchTape c.head)
      (c.outputTape c.head)).1 = .halt := by
    rw [M.evalConfig_add_one] at h1; change (M.step c).state = .halt at h1
    rcases c with ⟨st, hd, inT, scrT, outT⟩; dsimp only at hqa ⊢; subst hqa
    cases qa with | limit => simpa [M.step_limit] using h1 | work j => simpa [M.step_work] using h1
  obtain ⟨k₁, hk₁, hM₁, _, hseg₁⟩ :=
    run_readToExec M x m γ qa hM hm hLim hIdx hA hB (htodo m le_rfl) hqa
  have hprog_h : (dovetailSearchTCM M).prog
      (.execTrans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)) =
      .halt dtM := by
    change (match (M.trans qa _ _ _).1 with | .halt => _ | .limit => _ | .work _ => _) = _
    rw [hres_halt]
  obtain ⟨k₂, hk₂, hseg₂, hst₂, _, hout₂⟩ :=
    (dovetailSearchTCM M).step_halt (unaryTape x) hM₁ hprog_h
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hm])
  refine ⟨k₁ + k₂, by omega, fun β hle hlt ↦ ?_,
    by rwa [Nat.cast_add, ← add_assoc], by rwa [Nat.cast_add, ← add_assoc]⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  exact (lt_or_ge β (α + (k₁ : Ordinal.{0}))).elim
    (fun hl ↦ (hseg₁ β hle hl).1) (fun hg ↦ hseg₂ β hg hlt)

private lemma run_roundPrefix_to_halt {C : ℕ} (M : ITTM3 C) (x : ℕ) (γ : Ordinal.{0}) :
    ∀ (m : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches (unaryTape x) α (dovetailRoundEntry C) T DovetailReadyFlags →
      RoundInv M x γ 0 T →
      (∀ m' ≤ m, (M.evalConfig (unaryTape (Nat.pair x m')) γ).state ≠ .halt) →
      (∀ m' < m, (M.evalConfig (unaryTape (Nat.pair x m')) (γ + 1)).state ≠ .halt) →
      (M.evalConfig (unaryTape (Nat.pair x m)) (γ + 1)).state = .halt →
      ∃ k : ℕ, 0 < k ∧
        (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
          ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt) ∧
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) (α + (k : Ordinal.{0}))).state =
          .halt ∧
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x)
          (α + (k : Ordinal.{0}))).outputTape = unaryTape m := by
  have hrec : ∀ (m : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches (unaryTape x) α (dovetailRoundEntry C) T DovetailReadyFlags →
      RoundInv M x γ 0 T →
      (∀ m' < m, (M.evalConfig (unaryTape (Nat.pair x m')) γ).state ≠ .halt) →
      (∀ m' < m, (M.evalConfig (unaryTape (Nat.pair x m')) (γ + 1)).state ≠ .halt) →
      ∃ (k : ℕ) (T' : Fin 11 → ℕ → Bool),
        (dovetailSearchTCM M).Matches (unaryTape x) (α + (k : Ordinal.{0}))
          (dovetailRoundEntry C) T' DovetailReadyFlags ∧
        RoundInv M x γ m T' ∧
        ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
          ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt := by
    intro m; induction m with
    | zero =>
      intro α T hM hinv _ _
      exact ⟨0, T, by rwa [Nat.cast_zero, add_zero], hinv, fun β hle hlt ↦
        absurd (hle.trans_lt (by rwa [Nat.cast_zero, add_zero] at hlt)) (lt_irrefl _)⟩
    | succ m ih =>
      intro α T hM hinv h0 h1
      obtain ⟨k₁, T₁, hM₁, hinv₁, hseg₁⟩ := ih hM hinv
        (fun m' hm' ↦ h0 m' (Nat.lt_succ_of_lt hm')) (fun m' hm' ↦ h1 m' (Nat.lt_succ_of_lt hm'))
      obtain ⟨T₂, ⟨k₂, _, hM₂, _, hseg₂⟩, hinv₂⟩ :=
        run_roundOneCopy_active M x m γ hM₁ hinv₁
          (h0 m (Nat.lt_succ_self m)) (h1 m (Nat.lt_succ_self m))
      refine ⟨k₁ + k₂, T₂, by rwa [Nat.cast_add, ← add_assoc], hinv₂, fun β hle hlt ↦ ?_⟩
      rw [Nat.cast_add, ← add_assoc] at hlt
      exact (lt_or_ge β (α + (k₁ : Ordinal.{0}))).elim (hseg₁ β hle) (fun hg ↦ (hseg₂ β hg hlt).1)
  intro m α T hM hinv h0 h1 hh
  obtain ⟨k₁, T₁, hM₁, hinv₁, hseg₁⟩ := hrec m hM hinv
    (fun m' hm' ↦ h0 m' (Nat.le_of_lt hm')) h1
  obtain ⟨k₂, hk₂, hseg₂, hst₂, hout₂⟩ :=
    run_roundOneCopy_halts M x m γ hM₁ hinv₁ (h0 m le_rfl) hh
  refine ⟨k₁ + k₂, by omega, fun β hle hlt ↦ ?_,
    by rwa [Nat.cast_add, ← add_assoc], by rwa [Nat.cast_add, ← add_assoc]⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  exact (lt_or_ge β (α + (k₁ : Ordinal.{0}))).elim (hseg₁ β hle) (fun hg ↦ hseg₂ β hg hlt)

end RoundSingleCopy

section OrdinalStageTrajectory

private def dovetailL (γ : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.omega0 + Ordinal.omega0 * ((2 : Ordinal.{0}) * γ)

private def dovetailS (γ : Ordinal.{0}) : Ordinal.{0} :=
  dovetailL γ + Ordinal.omega0

private lemma dovetailS_zero : dovetailS 0 = Ordinal.omega0 + Ordinal.omega0 := by
  simp [dovetailS, dovetailL]

private lemma dovetailL_succ (γ : Ordinal.{0}) :
    dovetailL (γ + 1) = dovetailS γ + Ordinal.omega0 := by
  dsimp only [dovetailL, dovetailS]
  have h1 : (2 : Ordinal.{0}) * (γ + 1) = (2 : Ordinal.{0}) * γ + 2 := by rw [mul_add, mul_one]
  have h2 : Ordinal.omega0 * (2 : Ordinal.{0}) = Ordinal.omega0 + Ordinal.omega0 := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
  rw [h1, mul_add, h2, add_assoc, add_assoc]

private lemma dovetailL_isNormal : Order.IsNormal dovetailL :=
  (Ordinal.isNormal_add_right Ordinal.omega0).comp
    ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).comp
      (Ordinal.isNormal_mul_right (zero_lt_two : (0 : Ordinal.{0}) < 2)))

private lemma dovetailS_lt_dovetailL_of_lt {η γ : Ordinal.{0}} (h : η < γ) :
    dovetailS η < dovetailL γ :=
  (lt_add_of_pos_right _ Ordinal.omega0_pos).trans_le
    ((dovetailL_succ η).symm.le.trans (dovetailL_isNormal.monotone (Order.succ_le_of_lt h)))

private lemma natCast_pos_ord {d : ℕ} (hd : 0 < d) : (0 : Ordinal.{0}) < (d : Ordinal.{0}) := by
  exact_mod_cast hd

private lemma dovetail_decompose_L {lam β : Ordinal.{0}}
    (hge : dovetailL 1 ≤ β) (hlt : β < dovetailL lam) :
    ∃ η : Ordinal.{0}, 1 ≤ η ∧ η < lam ∧ dovetailL η ≤ β ∧ β < dovetailL (η + 1) := by
  have hex : Set.Nonempty {γ : Ordinal.{0} | β < dovetailL γ} := ⟨lam, hlt⟩
  let γ₀ := WellFounded.min (wellFounded_lt (α := Ordinal.{0})) _ hex
  have hγ₀_lt : β < dovetailL γ₀ := WellFounded.min_mem _ _ hex
  have hγ₀_min : ∀ η < γ₀, dovetailL η ≤ β := fun η hη ↦
    le_of_not_gt fun hc ↦ WellFounded.not_lt_min _ _ hc hη
  have hγ₀_le : γ₀ ≤ lam := le_of_not_gt fun hc ↦ WellFounded.not_lt_min _ _ hlt hc
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ₀ with h0 | ⟨η, hη_eq⟩ | hlim
  · rw [h0] at hγ₀_lt
    exact absurd (((dovetailL_isNormal.strictMono zero_lt_one).trans_le hge).trans hγ₀_lt)
      (lt_irrefl _)
  · rw [Order.succ_eq_add_one] at hη_eq; rw [← hη_eq] at hγ₀_lt hγ₀_min hγ₀_le
    have h1le : 1 ≤ η := by
      by_contra hlt1
      have hη0 : η = 0 := nonpos_iff_eq_zero.mp (Order.lt_succ_iff.mp (by
        simpa only [Order.succ_eq_add_one, zero_add] using lt_of_not_ge hlt1))
      subst hη0; rw [zero_add] at hγ₀_lt; exact absurd (hge.trans_lt hγ₀_lt) (lt_irrefl _)
    exact ⟨η, h1le, lt_of_lt_of_le (Order.lt_succ η) hγ₀_le, hγ₀_min η (Order.lt_succ η), hγ₀_lt⟩
  · obtain ⟨η, hη, hlt'⟩ := (dovetailL_isNormal.lt_iff_exists_lt hlim).mp hγ₀_lt
    exact absurd hlt' (not_lt.mpr (hγ₀_min η hη))

private def BaseBand {C : ℕ} (M : ITTM3 C) (x : ℕ) (withX : Prop) (β : Ordinal.{0}) : Prop :=
  let cfg := (dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β
  cfg.inputTape = tcmWallTape ∧ cfg.outputTape = unaryTape 0 ∧
  cfg.scratchTape 0 = false ∧ cfg.scratchTape (1 + dfInited.val) = true ∧
  (withX → ∀ i : ℕ, cfg.scratchTape (4 + 11 * i) = unaryTape x i)

private def TapesEqAt {C : ℕ} (M : ITTM3 C) (x : ℕ) (γ β : Ordinal.{0}) : Prop :=
  ∀ m i : ℕ,
    let c := M.evalConfig (unaryTape (Nat.pair x m)) γ
    let scr := ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
    scr (4 + 11 * Nat.pair m i + dtIn.val) = c.inputTape i ∧
    scr (4 + 11 * Nat.pair m i + dtScr.val) = c.scratchTape i ∧
    scr (4 + 11 * Nat.pair m i + dtOut.val) = c.outputTape i

private def TapesInPair {C : ℕ} (M : ITTM3 C) (x : ℕ) (η β : Ordinal.{0}) : Prop :=
  ∀ m i : ℕ,
    let c₀ := M.evalConfig (unaryTape (Nat.pair x m)) η
    let c₁ := M.evalConfig (unaryTape (Nat.pair x m)) (η + 1)
    let scr := ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
    (scr (4 + 11 * Nat.pair m i + dtIn.val) = c₀.inputTape i ∨
      scr (4 + 11 * Nat.pair m i + dtIn.val) = c₁.inputTape i) ∧
    (scr (4 + 11 * Nat.pair m i + dtScr.val) = c₀.scratchTape i ∨
      scr (4 + 11 * Nat.pair m i + dtScr.val) = c₁.scratchTape i) ∧
    (scr (4 + 11 * Nat.pair m i + dtOut.val) = c₀.outputTape i ∨
      scr (4 + 11 * Nat.pair m i + dtOut.val) = c₁.outputTape i)

private lemma tapesInPair_of_left {C : ℕ} {M : ITTM3 C} {x : ℕ} {η β : Ordinal.{0}}
    (h : TapesEqAt M x η β) : TapesInPair M x η β :=
  fun m i ↦ ⟨Or.inl (h m i).1, Or.inl (h m i).2.1, Or.inl (h m i).2.2⟩

private lemma tapesInPair_of_right {C : ℕ} {M : ITTM3 C} {x : ℕ} {η β : Ordinal.{0}}
    (h : TapesEqAt M x (η + 1) β) : TapesInPair M x η β :=
  fun m i ↦ ⟨Or.inr (h m i).1, Or.inr (h m i).2.1, Or.inr (h m i).2.2⟩

private lemma tcmEncodedTape_dtX (T : Fin 11 → ℕ → Bool) (F : Fin 3 → Bool) (i : ℕ) :
    tcmEncodedTape T F (4 + 11 * i) = T dtX i :=
  tcmEncodedTape_track T F dtX i

private lemma baseBand_tracks_of_eq_except {C : ℕ} {M : ITTM3 C} {x : ℕ} {β : Ordinal.{0}}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool} {jf : Fin 3}
    (hin : ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).inputTape = tcmWallTape)
    (hout : ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).outputTape = unaryTape 0)
    (hX : T dtX = unaryTape x) (hF0 : F dfInited = true) (hjf : jf ≠ dfInited)
    (hscr : ∀ p : ℕ, p ≠ 1 + jf.val →
      ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape p =
        tcmEncodedTape T F p) :
    BaseBand M x True β ∧
    ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ m i : ℕ,
      ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
        (4 + 11 * Nat.pair m i + t.val) = T t (Nat.pair m i) :=
  ⟨⟨hin, hout,
    by rw [hscr 0 (by omega), tcmEncodedTape_zero],
    by rw [hscr (1 + dfInited.val) (fun h ↦ hjf (Fin.ext (by omega))), tcmEncodedTape_flag, hF0],
    fun _ i ↦ by rw [hscr (4 + 11 * i) (by have := jf.isLt; omega), tcmEncodedTape_dtX, hX]⟩,
   fun t _ _ m i ↦ by
    rw [hscr (4 + 11 * Nat.pair m i + t.val) (by have := jf.isLt; omega), tcmEncodedTape_track]⟩

private def RoundBandInv {C : ℕ} (M : ITTM3 C) (x : ℕ) (η : Ordinal.{0}) : Prop :=
  (∃ β, dovetailS η ≤ β ∧ β < dovetailS (η + 1) ∧
    ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape (1 + dfMacro.val) =
      true) ∧
  TapesEqAt M x η (dovetailS η) ∧
  (∀ β, dovetailS η ≤ β → β < dovetailS (η + 1) →
    BaseBand M x (0 < η) β ∧ TapesInPair M x η β) ∧
  (∀ β, dovetailL (η + 1) ≤ β → β < dovetailS (η + 1) →
    BaseBand M x True β ∧ TapesEqAt M x (η + 1) β)

private def LimitBandInv {C : ℕ} (M : ITTM3 C) (x : ℕ) (lam : Ordinal.{0}) : Prop :=
  ∀ β, dovetailL lam ≤ β → β < dovetailS lam → BaseBand M x True β ∧ TapesEqAt M x lam β

private def StageState {C : ℕ} (M : ITTM3 C) (x : ℕ) (γ : Ordinal.{0}) : Prop :=
  ∃ (d : ℕ) (T : Fin 11 → ℕ → Bool),
    0 < d ∧
    (∀ β < dovetailS γ + (d : Ordinal.{0}),
      ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt) ∧
    (∀ β, dovetailS γ ≤ β → β < dovetailS γ + (d : Ordinal.{0}) →
      BaseBand M x (0 < γ) β ∧ TapesEqAt M x γ β) ∧
    (∀ η < γ, RoundBandInv M x η) ∧
    (∀ lam, Order.IsSuccLimit lam → lam ≤ γ → LimitBandInv M x lam) ∧
    (dovetailSearchTCM M).Matches (unaryTape x) (dovetailS γ + (d : Ordinal.{0}))
      (dovetailRoundEntry C) T DovetailReadyFlags ∧
    T dtX = unaryTape x ∧ (∀ m : ℕ, DovetailCopyMatches M x m γ T) ∧ DovetailScratchBlank T

private lemma post_sweep_to_roundEntry {C : ℕ} (M : ITTM3 C) (x : ℕ) {L : Ordinal.{0}} {k : ℕ}
    {q : DovetailQ C} {mask : Fin 11 → Bool} {T : Fin 11 → ℕ → Bool}
    (hM : (dovetailSearchTCM M).Matches (unaryTape x) (L + (k : Ordinal.{0})) q T
      (Function.update DovetailReadyFlags dfWiping true))
    (hprog : (dovetailSearchTCM M).prog q = .sweepClear mask)
    (hX : T dtX = unaryTape x)
    (hmask_low : ∀ t : Fin 11, t.val ≤ 3 → mask t = false)
    (hmask_hi : ∀ t : Fin 11, 6 ≤ t.val → mask t = true) :
    let T' : Fin 11 → ℕ → Bool := fun t i ↦ if mask t then false else T t i
    ∃ d : ℕ, 0 < d ∧
      (∀ β, L + (k : Ordinal.{0}) ≤ β → β < L + Ordinal.omega0 + (d : Ordinal.{0}) →
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
        BaseBand M x True β ∧
        ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ m i : ℕ,
          ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
            (4 + 11 * Nat.pair m i + t.val) = T t (Nat.pair m i)) ∧
      (dovetailSearchTCM M).Matches (unaryTape x) (L + Ordinal.omega0 + (d : Ordinal.{0}))
        (dovetailRoundEntry C) T' DovetailReadyFlags ∧
      DovetailScratchBlank T' := by
  intro T'
  have hsw := (dovetailSearchTCM M).step_sweepClear (unaryTape x) hM hprog
  have hsw_scr := step_sweepClear_scratchTape (dovetailSearchTCM M) (unaryTape x) hM hprog
  rw [add_natCast_add_omega0] at hsw hsw_scr
  obtain ⟨hM_d, hseg_d⟩ := (dovetailSearchTCM M).step_limDispatch (unaryTape x) hsw.2.2
  rw [show (dovetailSearchTCM M).limDispatch (Function.update DovetailReadyFlags dfWiping true) =
    .wipeDoneClearFlag from rfl] at hM_d
  obtain ⟨k_cl, hk_cl, hM_cl, hseg_cl⟩ :=
    (dovetailSearchTCM M).step_setFlag (unaryTape x) hM_d rfl
  have hfl_ready : Function.update (Function.update DovetailReadyFlags dfWiping true)
      dfWiping false = DovetailReadyFlags := funext fun j ↦ by
    match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  rw [hfl_ready, add_assoc, ← Nat.cast_add] at hM_cl
  have hT'_X : T' dtX = unaryTape x := by
    ext i; dsimp only [T']; rw [hmask_low dtX (by decide)]; exact congrFun hX i
  have hT'_low : ∀ (t : Fin 11), t.val ≤ 3 → ∀ p, T' t p = T t p := fun t ht p ↦ by
    dsimp only [T']; rw [hmask_low t ht]; rfl
  refine ⟨TCMMachine.limDispatchSteps 3 + k_cl, by omega, fun β hle hlt ↦ ?_, hM_cl, ?_⟩
  · rcases lt_or_ge β (L + Ordinal.omega0) with hl | hg
    · have ha := hsw.1 β hle hl; have hb := hsw_scr β hle hl
      exact ⟨ha.1, ⟨ha.2.1, ha.2.2, hb.1, hb.2.1 dfInited, fun _ i ↦
          (hb.2.2 dtX i (hmask_low dtX (by decide))).trans (congrFun hX i)⟩,
        fun t _ ht3 m i ↦ hb.2.2 t (Nat.pair m i) (hmask_low t ht3)⟩
    · rcases lt_or_ge β (L + Ordinal.omega0 +
        (TCMMachine.limDispatchSteps 3 : Ordinal.{0})) with hl2 | hg2
      · have hd := hseg_d β hg hl2
        have hb := baseBand_tracks_of_eq_except (T := T') (jf := dfWiping) hd.2.1 hd.2.2.2
          hT'_X rfl (by decide) (fun p _ ↦ congrFun hd.2.2.1 p)
        exact ⟨hd.1, hb.1, fun t h1 h3 m i ↦ (hb.2 t h1 h3 m i).trans (hT'_low t h3 _)⟩
      · rw [Nat.cast_add, ← add_assoc] at hlt
        have hc := hseg_cl β hg2 hlt
        have hb := baseBand_tracks_of_eq_except (T := T') (jf := dfWiping) hc.2.1 hc.2.2.1
          hT'_X rfl (by decide) hc.2.2.2.2
        exact ⟨hc.1, hb.1, fun t h1 h3 m i ↦ (hb.2 t h1 h3 m i).trans (hT'_low t h3 _)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · ext p; dsimp only [T']; rw [hmask_hi _ (by decide), unaryTape_zero]; rfl

private lemma stageState_zero {C : ℕ} (M : ITTM3 C) (x : ℕ) (hinit : M.initState ≠ .halt) :
    StageState M x 0 := by
  obtain ⟨d₀, T₀, hd₀, hno, hseg, hM₀, hX₀, hmatch₀, hblank₀⟩ :=
    dovetail_phase0_init_to_round0 M x hinit
  refine ⟨d₀, T₀, hd₀, by rwa [dovetailS_zero], fun β hle hlt ↦ ?_,
    fun η hη ↦ absurd hη (not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ η)),
    fun lam hlam hle ↦ absurd (hlam.pos.trans_le hle) (lt_irrefl _),
    by rwa [dovetailS_zero], hX₀, hmatch₀, hblank₀⟩
  rw [dovetailS_zero] at hle hlt; have hs := hseg β hle hlt
  exact ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun h0 ↦ absurd h0 (lt_irrefl _)⟩, fun m i ↦
    ⟨(hs.2.2.2.2 dtIn (by decide) (by decide) m i).trans ((hmatch₀ m).1 i),
     (hs.2.2.2.2 dtScr (by decide) (by decide) m i).trans ((hmatch₀ m).2.1 i),
     (hs.2.2.2.2 dtOut (by decide) (by decide) m i).trans ((hmatch₀ m).2.2.1 i)⟩⟩

private lemma stageState_succ {C : ℕ} (M : ITTM3 C) (x : ℕ) {γ : Ordinal.{0}}
    (hγ : StageState M x γ)
    (hno0 : ∀ m : ℕ, (M.evalConfig (unaryTape (Nat.pair x m)) γ).state ≠ .halt)
    (hno1 : ∀ m : ℕ, (M.evalConfig (unaryTape (Nat.pair x m)) (γ + 1)).state ≠ .halt) :
    StageState M x (γ + 1) := by
  obtain ⟨d, T, hd, hno_pre, hseg_pre, hRB, hLB, hM, hX, hmatch, hblank⟩ := hγ
  have hinv0 : RoundInv M x γ 0 T :=
    ⟨hX, fun _ hm ↦ absurd hm (Nat.not_lt_zero _), fun m' _ ↦ hmatch m',
      hblank.1, hblank.2.1, hblank.2.2.1, hblank.2.2.2.1, hblank.2.2.2.2⟩
  obtain ⟨Ts, T_lim, _, hP_all, hseg_om, hcfg_om, hX_lim, hC_lim⟩ :=
    dovetail_omegaCopyLoop (dovetailSearchTCM M) (unaryTape x) (dovetailS γ + (d : Ordinal.{0}))
      (dovetailRoundEntry C) DovetailReadyFlags (RoundInv M x γ) T hM hinv0
      (fun m _ _ hMs hInvs ↦ run_roundOneCopy_active M x m γ hMs hInvs (hno0 m) (hno1 m))
  have hL_eq : dovetailS γ + (d : Ordinal.{0}) + Ordinal.omega0 = dovetailL (γ + 1) := by
    rw [add_natCast_add_omega0, dovetailL_succ]
  rw [hL_eq] at hseg_om hcfg_om
  obtain ⟨hM_d1, hseg_d1⟩ := (dovetailSearchTCM M).step_limDispatch (unaryTape x) hcfg_om
  rw [show (dovetailSearchTCM M).limDispatch DovetailReadyFlags = .roundDoneFlashMacro from rfl]
    at hM_d1
  obtain ⟨k₁, hk₁, hM_fl, hfl_wit, hseg_fl⟩ :=
    (dovetailSearchTCM M).step_flashFlag (unaryTape x) hM_d1 rfl
  rw [show Function.update DovetailReadyFlags dfMacro false = DovetailReadyFlags from
    funext fun j ↦ by match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl] at hM_fl
  obtain ⟨k₂, hk₂, hM_sw, hseg_sw⟩ := (dovetailSearchTCM M).step_setFlag (unaryTape x) hM_fl rfl
  have hL_k : dovetailL (γ + 1) + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}) +
      (k₁ : Ordinal.{0}) + (k₂ : Ordinal.{0}) =
      dovetailL (γ + 1) + ((TCMMachine.limDispatchSteps 3 + k₁ + k₂ : ℕ) : Ordinal.{0}) :=
    by rw [add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add, add_assoc]
  rw [hL_k] at hM_sw
  obtain ⟨d', hd', hseg_post, hM_next, hblank_next⟩ :=
    post_sweep_to_roundEntry M x hM_sw rfl (hX_lim.trans hX)
      (fun t ht ↦ by rw [dtMaskScratch_def]; exact decide_eq_false (by omega))
      (fun t ht ↦ by rw [dtMaskScratch_def]; exact decide_eq_true ht)
  let T_next : Fin 11 → ℕ → Bool := fun t i ↦ if dtMaskScratch t then false else T_lim t i
  have hT_lim_copy : ∀ m : ℕ, DovetailCopyMatches M x m (γ + 1) T_lim := fun m ↦ by
    have hm1 := (hP_all (m + 1)).2.1 m (Nat.lt_succ_self m)
    rw [dovetailCopyMatches_iff] at hm1 ⊢
    exact ⟨fun i ↦ (hC_lim dtIn (by decide) (by decide) m i).trans (hm1.1 i),
      fun i ↦ (hC_lim dtScr (by decide) (by decide) m i).trans (hm1.2.1 i),
      fun i ↦ (hC_lim dtOut (by decide) (by decide) m i).trans (hm1.2.2.1 i),
      fun i ↦ (hC_lim dtHead (by decide) (by decide) m i).trans (hm1.2.2.2.1 i),
      fun i ↦ (hC_lim dtState (by decide) (by decide) m i).trans (hm1.2.2.2.2 i)⟩
  have hpost_band : ∀ β, dovetailL (γ + 1) ≤ β → β < dovetailS (γ + 1) + (d' : Ordinal.{0}) →
      ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
      BaseBand M x True β ∧ TapesEqAt M x (γ + 1) β := by
    intro β hle hlt
    have htr : ∀ (hscr : ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ m i : ℕ,
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
          (4 + 11 * Nat.pair m i + t.val) = T_lim t (Nat.pair m i)),
        TapesEqAt M x (γ + 1) β := fun hscr m i ↦
      ⟨(hscr dtIn (by decide) (by decide) m i).trans ((hT_lim_copy m).1 i),
       (hscr dtScr (by decide) (by decide) m i).trans ((hT_lim_copy m).2.1 i),
       (hscr dtOut (by decide) (by decide) m i).trans ((hT_lim_copy m).2.2.1 i)⟩
    rcases lt_or_ge β (dovetailL (γ + 1) + (TCMMachine.limDispatchSteps 3 : Ordinal.{0})) with
      hl1 | hg1
    · have h1 := hseg_d1 β hle hl1
      have hb := baseBand_tracks_of_eq_except (T := T_lim) (jf := dfMacro) h1.2.1 h1.2.2.2
        (hX_lim.trans hX) rfl (by decide) (fun p _ ↦ congrFun h1.2.2.1 p)
      exact ⟨h1.1, hb.1, htr hb.2⟩
    · rcases lt_or_ge β (dovetailL (γ + 1) + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}) +
        (k₁ : Ordinal.{0})) with hl2 | hg2
      · have h2 := hseg_fl β hg1 hl2
        have hb := baseBand_tracks_of_eq_except (T := T_lim) (jf := dfMacro) h2.2.1 h2.2.2.1
          (hX_lim.trans hX) rfl (by decide) h2.2.2.2
        exact ⟨h2.1, hb.1, htr hb.2⟩
      · rcases lt_or_ge β (dovetailL (γ + 1) +
          ((TCMMachine.limDispatchSteps 3 + k₁ + k₂ : ℕ) : Ordinal.{0})) with hl3 | hg3
        · rw [← hL_k] at hl3; have h3 := hseg_sw β hg2 hl3
          have hb := baseBand_tracks_of_eq_except (T := T_lim) (jf := dfWiping) h3.2.1 h3.2.2.1
            (hX_lim.trans hX) rfl (by decide) h3.2.2.2.2
          exact ⟨h3.1, hb.1, htr hb.2⟩
        · have h4 := hseg_post β hg3 hlt; exact ⟨h4.1, h4.2.1, htr h4.2.2⟩
  have hRB_γ : RoundBandInv M x γ := by
    refine ⟨?_, (hseg_pre (dovetailS γ) le_rfl (lt_add_of_pos_right _ (natCast_pos_ord hd))).2,
      fun β hle hlt ↦ ?_, fun β hle hlt ↦ ?_⟩
    · obtain ⟨β_fl, hfl_ge, hfl_lt, hfl_t⟩ := hfl_wit
      refine ⟨β_fl, (le_of_lt (dovetailS_lt_dovetailL_of_lt (Order.lt_succ γ))).trans
          ((le_add_of_nonneg_right (zero_le : (0 : Ordinal.{0}) ≤ _)).trans hfl_ge), ?_, hfl_t⟩
      calc β_fl < dovetailL (γ + 1) + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}) +
            (k₁ : Ordinal.{0}) := hfl_lt
        _ = dovetailL (γ + 1) + ((TCMMachine.limDispatchSteps 3 + k₁ : ℕ) : Ordinal.{0}) := by
            rw [add_assoc, ← Nat.cast_add]
        _ < dovetailL (γ + 1) + Ordinal.omega0 :=
            (Ordinal.isNormal_add_right _).strictMono (Ordinal.natCast_lt_omega0 _)
    · rcases lt_or_ge β (dovetailS γ + (d : Ordinal.{0})) with hl1 | hg1
      · have hs := hseg_pre β hle hl1; exact ⟨hs.1, tapesInPair_of_left hs.2⟩
      · rcases lt_or_ge β (dovetailL (γ + 1)) with hl2 | hg2
        · have hs := hseg_om β hg1 hl2
          refine ⟨⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1 dfInited,
            fun _ i ↦ (hs.2.2.2.2.2.1 i).trans (congrFun hX i)⟩, fun m i ↦ ?_⟩
          have hm1 := (hP_all (m + 1)).2.1 m (Nat.lt_succ_self m)
          exact ⟨(hs.2.2.2.2.2.2 dtIn (by decide) (by decide) m i).imp
              (fun h0 ↦ h0.trans ((hmatch m).1 i)) (fun h1 ↦ h1.trans (hm1.1 i)),
            (hs.2.2.2.2.2.2 dtScr (by decide) (by decide) m i).imp
              (fun h0 ↦ h0.trans ((hmatch m).2.1 i)) (fun h1 ↦ h1.trans (hm1.2.1 i)),
            (hs.2.2.2.2.2.2 dtOut (by decide) (by decide) m i).imp
              (fun h0 ↦ h0.trans ((hmatch m).2.2.1 i)) (fun h1 ↦ h1.trans (hm1.2.2.1 i))⟩
        · have hs := hpost_band β hg2 (hlt.trans (lt_add_of_pos_right _ (natCast_pos_ord hd')))
          exact ⟨⟨hs.2.1.1, hs.2.1.2.1, hs.2.1.2.2.1, hs.2.1.2.2.2.1,
            fun _ ↦ hs.2.1.2.2.2.2 trivial⟩, tapesInPair_of_right hs.2.2⟩
    · exact (hpost_band β hle (hlt.trans (lt_add_of_pos_right _ (natCast_pos_ord hd')))).2
  refine ⟨d', T_next, hd', fun β hlt ↦ ?_, fun β hle hlt ↦ ?_, fun η hη ↦ ?_,
    fun lam hlam hle ↦ hLB lam hlam ((lt_or_eq_of_le hle).elim Order.le_of_lt_succ fun heq ↦ by
      subst heq; exact absurd hlam (Order.not_isSuccLimit_succ γ)),
    hM_next, hX_lim.trans hX, fun m ↦ ?_, hblank_next⟩
  · rcases lt_or_ge β (dovetailS γ + (d : Ordinal.{0})) with hl1 | hg1
    · exact hno_pre β hl1
    · rcases lt_or_ge β (dovetailL (γ + 1)) with hl2 | hg2
      · exact (hseg_om β hg1 hl2).1
      · exact (hpost_band β hg2 hlt).1
  · have hs := hpost_band β ((le_of_lt (lt_add_of_pos_right _ Ordinal.omega0_pos)).trans hle) hlt
    exact ⟨⟨hs.2.1.1, hs.2.1.2.1, hs.2.1.2.2.1, hs.2.1.2.2.2.1, fun _ ↦ hs.2.1.2.2.2.2 trivial⟩,
      hs.2.2⟩
  · exact (lt_or_eq_of_le (Order.le_of_lt_succ hη)).elim (hRB η) fun heq ↦ heq ▸ hRB_γ
  · have hm1 := hT_lim_copy m; rw [dovetailCopyMatches_iff] at hm1 ⊢
    exact ⟨hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.1, hm1.2.2.2.2⟩

private lemma stageState_limit {C : ℕ} (M : ITTM3 C) (x : ℕ) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (hprev : ∀ γ < lam, StageState M x γ) :
    StageState M x lam := by
  have hRB_all : ∀ η < lam, RoundBandInv M x η := fun η hη ↦
    let ⟨_, _, _, _, _, hRB, _, _, _, _, _⟩ := hprev (η + 1) (hlam.succ_lt hη)
    hRB η (Order.lt_succ η)
  have hLB_all : ∀ μ, Order.IsSuccLimit μ → μ < lam → LimitBandInv M x μ := fun μ hμ hlt ↦
    let ⟨_, _, _, _, _, _, hLB, _, _, _, _⟩ := hprev μ hlt
    hLB μ hμ le_rfl
  have hno_lt : ∀ β < dovetailL lam,
      ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt := fun β hlt ↦ by
    obtain ⟨η, hη, hβ⟩ := (dovetailL_isNormal.lt_iff_exists_lt hlam).mp hlt
    obtain ⟨d, _, hd, hno, _, _, _, _, _, _, _⟩ := hprev η hη
    exact hno β (hβ.trans ((lt_add_of_pos_right _ Ordinal.omega0_pos).trans
      (lt_add_of_pos_right _ (natCast_pos_ord hd))))
  have htail : ∀ β, dovetailL 1 ≤ β → β < dovetailL lam →
      BaseBand M x True β ∧
      ∃ η : Ordinal.{0}, 1 ≤ η ∧ η < lam ∧ dovetailL η ≤ β ∧ β < dovetailL (η + 1) ∧
        TapesInPair M x η β := by
    intro β hge hlt
    obtain ⟨η, h1η, hηl, hLη, hLη1⟩ := dovetail_decompose_L hge hlt
    rcases lt_or_ge β (dovetailS η) with hlS | hgS
    · rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨η', hη'⟩ | hηlim
      · exact absurd h1η (not_le.mpr zero_lt_one)
      · rw [Order.succ_eq_add_one] at hη'; subst hη'
        have hb := (hRB_all η' ((Order.lt_succ η').trans hηl)).2.2.2 β hLη hlS
        exact ⟨hb.1, η' + 1, h1η, hηl, hLη, hLη1, tapesInPair_of_left hb.2⟩
      · have hlb := hLB_all η hηlim hηl β hLη hlS
        exact ⟨hlb.1, η, h1η, hηl, hLη, hLη1, tapesInPair_of_left hlb.2⟩
    · have ha := (hRB_all η hηl).2.2.1 β hgS (hLη1.trans (lt_add_of_pos_right _ Ordinal.omega0_pos))
      exact ⟨⟨ha.1.1, ha.1.2.1, ha.1.2.2.1, ha.1.2.2.2.1,
        fun _ ↦ ha.1.2.2.2.2 (zero_lt_one.trans_le h1η)⟩, η, h1η, hηl, hLη, hLη1, ha.2⟩
  have hL_lim : Order.IsSuccLimit (dovetailL lam) := dovetailL_isNormal.map_isSuccLimit hlam
  have hL1_lt : dovetailL 1 < dovetailL lam := dovetailL_isNormal.strictMono (by
    simpa only [Order.succ_eq_add_one, zero_add] using hlam.succ_lt hlam.pos)
  let cfgL := (dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) (dovetailL lam)
  have hL_in : cfgL.inputTape = tcmWallTape := funext fun p ↦
    (dovetailSearchTCM M).toITTM3.evalConfig_inputTape_of_isSuccLimit_of_eventually_eq
      (unaryTape x) hL_lim p ⟨dovetailL 1, hL1_lt, fun β h1 h2 ↦ congrFun (htail β h1 h2).1.1 p⟩
  have hL_out : cfgL.outputTape = unaryTape 0 := funext fun p ↦
    (dovetailSearchTCM M).toITTM3.evalConfig_outputTape_of_isSuccLimit_of_eventually_eq
      (unaryTape x) hL_lim p ⟨dovetailL 1, hL1_lt, fun β h1 h2 ↦ congrFun (htail β h1 h2).1.2.1 p⟩
  have hL_scr0 : cfgL.scratchTape 0 = false :=
    (dovetailSearchTCM M).toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq
      (unaryTape x) hL_lim 0 ⟨dovetailL 1, hL1_lt, fun β h1 h2 ↦ (htail β h1 h2).1.2.2.1⟩
  have hL_f0 : cfgL.scratchTape (1 + dfInited.val) = true :=
    (dovetailSearchTCM M).toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq
      (unaryTape x) hL_lim (1 + dfInited.val)
      ⟨dovetailL 1, hL1_lt, fun β h1 h2 ↦ (htail β h1 h2).1.2.2.2.1⟩
  have hL_f2 : cfgL.scratchTape (1 + dfMacro.val) = true := by
    have hne : Nonempty (Set.Iio (dovetailL lam)) := ⟨⟨0, hL_lim.pos⟩⟩
    rw [ITTM3.evalConfig_scratchTape_of_isSuccLimit _ _ hL_lim, bool_limsup_atTop_eq_true_iff]
    rintro ⟨α₀, hα₀⟩
    obtain ⟨η, hηl, hαη⟩ := (dovetailL_isNormal.lt_iff_exists_lt hlam).mp hα₀
    obtain ⟨β, hβge, hβlt, hβt⟩ := (hRB_all η hηl).1
    exact ⟨⟨β, hβlt.trans (dovetailS_lt_dovetailL_of_lt (hlam.succ_lt hηl))⟩,
      (le_of_lt (hαη.trans (lt_add_of_pos_right _ Ordinal.omega0_pos))).trans hβge, hβt⟩
  have hL_dtX : ∀ i : ℕ, cfgL.scratchTape (4 + 11 * i) = unaryTape x i := fun i ↦
    (dovetailSearchTCM M).toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq
      (unaryTape x) hL_lim (4 + 11 * i)
      ⟨dovetailL 1, hL1_lt, fun β h1 h2 ↦ (htail β h1 h2).1.2.2.2.2 trivial i⟩
  have hη_uniq : ∀ {β η₁ η₂ : Ordinal.{0}}, dovetailL η₁ ≤ β → β < dovetailL (η₁ + 1) →
      dovetailL η₂ ≤ β → β < dovetailL (η₂ + 1) → η₁ = η₂ := by
    intro β η₁ η₂ h1 h2 h3 h4
    rcases lt_trichotomy η₁ η₂ with hl | rfl | hg
    · exact absurd (h2.trans_le ((dovetailL_isNormal.monotone (Order.succ_le_of_lt hl)).trans h3))
        (lt_irrefl _)
    · rfl
    · exact absurd (h4.trans_le ((dovetailL_isNormal.monotone (Order.succ_le_of_lt hg)).trans h1))
        (lt_irrefl _)
  have hL_track : ∀ (m i : ℕ) (t : Fin 11) (proj : ITTM3Config (ITTMState C) → ℕ → Bool),
      (∀ η < lam, ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) (dovetailS η)).scratchTape
          (4 + 11 * Nat.pair m i + t.val) =
        proj (M.evalConfig (unaryTape (Nat.pair x m)) η) i) →
      (∀ β η, TapesInPair M x η β →
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
            (4 + 11 * Nat.pair m i + t.val) =
          proj (M.evalConfig (unaryTape (Nat.pair x m)) η) i ∨
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
            (4 + 11 * Nat.pair m i + t.val) =
          proj (M.evalConfig (unaryTape (Nat.pair x m)) (η + 1)) i) →
      cfgL.scratchTape (4 + 11 * Nat.pair m i + t.val) =
        Filter.limsup (fun ξ : Set.Iio lam ↦
          proj (M.evalConfig (unaryTape (Nat.pair x m)) ξ.1) i) Filter.atTop := by
    intro m i t proj hatS hband
    have hneL : Nonempty (Set.Iio (dovetailL lam)) := ⟨⟨0, hL_lim.pos⟩⟩
    have hnel : Nonempty (Set.Iio lam) := ⟨⟨0, hlam.pos⟩⟩
    rw [Bool.eq_iff_iff, ITTM3.evalConfig_scratchTape_of_isSuccLimit _ _ hL_lim,
      bool_limsup_atTop_eq_true_iff, bool_limsup_atTop_eq_true_iff]
    constructor
    · rintro hL ⟨η₀, hη₀⟩
      obtain ⟨⟨β, hβL⟩, hβge, hβt⟩ :=
        hL ⟨max (dovetailL 1) (dovetailL η₀), max_lt hL1_lt (dovetailL_isNormal.strictMono hη₀)⟩
      have hβ1 : dovetailL 1 ≤ β := (le_max_left _ _).trans hβge
      have hβη₀ : dovetailL η₀ ≤ β := (le_max_right _ _).trans hβge
      obtain ⟨η, _, hηl, hLη, hLη1⟩ := dovetail_decompose_L hβ1 hβL
      have hη₀_le : η₀ ≤ η := le_of_not_gt fun hlt ↦
        absurd (hLη1.trans_le ((dovetailL_isNormal.monotone (Order.succ_le_of_lt hlt)).trans hβη₀))
          (lt_irrefl _)
      obtain ⟨η', _, _, hLη', hLη1', hm⟩ := (htail β hβ1 hβL).2
      rw [hη_uniq hLη' hLη1' hLη hLη1] at hm
      rcases hband β η hm with h0 | h1
      · exact ⟨⟨η, hηl⟩, hη₀_le, h0.symm.trans hβt⟩
      · exact ⟨⟨η + 1, hlam.succ_lt hηl⟩,
          hη₀_le.trans (le_of_lt (Order.lt_succ η)), h1.symm.trans hβt⟩
    · rintro hl ⟨α₀, hα₀⟩
      obtain ⟨η₀, hη₀l, hαη₀⟩ := (dovetailL_isNormal.lt_iff_exists_lt hlam).mp hα₀
      obtain ⟨⟨ξ, hξl⟩, hξge, hξt⟩ := hl ⟨η₀, hη₀l⟩
      exact ⟨⟨dovetailS ξ, dovetailS_lt_dovetailL_of_lt hξl⟩,
        le_of_lt (hαη₀.trans_le ((dovetailL_isNormal.monotone hξge).trans
          (le_of_lt (lt_add_of_pos_right _ Ordinal.omega0_pos)))), (hatS ξ hξl).trans hξt⟩
  let T_raw : Fin 11 → ℕ → Bool := fun t i ↦ cfgL.scratchTape (4 + 11 * i + t.val)
  let F_raw : Fin 3 → Bool := fun j ↦ cfgL.scratchTape (1 + j.val)
  have hscr_eq : cfgL.scratchTape = tcmEncodedTape T_raw F_raw :=
    tcmEncodedTape_of_zero_false (N := 11) (f := 3) hL_scr0
  have hcfgL_eq : (dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) (dovetailL lam) =
      ⟨.limit, 0, tcmWallTape, tcmEncodedTape T_raw F_raw, unaryTape 0⟩ :=
    ITTM3Config.ext
      ((dovetailSearchTCM M).toITTM3.evalConfig_state_of_isSuccLimit (unaryTape x) hL_lim)
      ((dovetailSearchTCM M).toITTM3.evalConfig_head_of_isSuccLimit (unaryTape x) hL_lim)
      hL_in hscr_eq hL_out
  have hF_inited : F_raw dfInited = true := hL_f0
  have hF_macro : F_raw dfMacro = true := hL_f2
  have hT_raw_X : T_raw dtX = unaryTape x := funext hL_dtX
  have hT_raw_in : ∀ m i : ℕ, T_raw dtIn (Nat.pair m i) =
      (M.evalConfig (unaryTape (Nat.pair x m)) lam).inputTape i := fun m i ↦ by
    rw [M.evalConfig_inputTape_of_isSuccLimit _ hlam]
    exact hL_track m i dtIn (·.inputTape) (fun η hη ↦ ((hRB_all η hη).2.1 m i).1)
      fun _ _ hm ↦ (hm m i).1
  have hT_raw_scr : ∀ m i : ℕ, T_raw dtScr (Nat.pair m i) =
      (M.evalConfig (unaryTape (Nat.pair x m)) lam).scratchTape i := fun m i ↦ by
    rw [M.evalConfig_scratchTape_of_isSuccLimit _ hlam]
    exact hL_track m i dtScr (·.scratchTape) (fun η hη ↦ ((hRB_all η hη).2.1 m i).2.1)
      fun _ _ hm ↦ (hm m i).2.1
  have hT_raw_out : ∀ m i : ℕ, T_raw dtOut (Nat.pair m i) =
      (M.evalConfig (unaryTape (Nat.pair x m)) lam).outputTape i := fun m i ↦ by
    rw [M.evalConfig_outputTape_of_isSuccLimit _ hlam]
    exact hL_track m i dtOut (·.outputTape) (fun η hη ↦ ((hRB_all η hη).2.1 m i).2.2)
      fun _ _ hm ↦ (hm m i).2.2
  obtain ⟨hM_d1, hseg_d1⟩ := (dovetailSearchTCM M).step_limDispatch (unaryTape x) hcfgL_eq
  have hdisp1 : (dovetailSearchTCM M).limDispatch F_raw = .outerLimClearMacro := by
    change (if !F_raw dfInited then _ else if F_raw dfMacro then _ else _) = _
    simp [hF_inited, hF_macro]
  rw [hdisp1] at hM_d1
  obtain ⟨k₁, hk₁, hM_cm, hseg_cm⟩ := (dovetailSearchTCM M).step_setFlag (unaryTape x) hM_d1 rfl
  obtain ⟨k₂, hk₂, hM_sw, hseg_sw⟩ := (dovetailSearchTCM M).step_setFlag (unaryTape x) hM_cm rfl
  have hF_sw : Function.update (Function.update F_raw dfMacro false) dfWiping true =
      Function.update DovetailReadyFlags dfWiping true := funext fun j ↦ by
    match j with
    | ⟨0, _⟩ => exact hF_inited
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  have hL_k : dovetailL lam + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}) + (k₁ : Ordinal.{0}) +
      (k₂ : Ordinal.{0}) =
      dovetailL lam + ((TCMMachine.limDispatchSteps 3 + k₁ + k₂ : ℕ) : Ordinal.{0}) := by
    rw [add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add, add_assoc]
  rw [hF_sw, hL_k] at hM_sw
  obtain ⟨d', hd', hseg_post, hM_next, hblank_next⟩ :=
    post_sweep_to_roundEntry M x hM_sw rfl hT_raw_X
      (fun t ht ↦ by rw [dtMaskLimit_def]; exact decide_eq_false (by omega))
      (fun t ht ↦ by rw [dtMaskLimit_def]; exact decide_eq_true (by omega))
  let T_next : Fin 11 → ℕ → Bool := fun t i ↦ if dtMaskLimit t then false else T_raw t i
  have hpost_band : ∀ β, dovetailL lam ≤ β → β < dovetailS lam + (d' : Ordinal.{0}) →
      ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
      BaseBand M x True β ∧ TapesEqAt M x lam β := by
    intro β hle hlt
    have htr : ∀ (hscr : ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ m i : ℕ,
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
          (4 + 11 * Nat.pair m i + t.val) = T_raw t (Nat.pair m i)),
        TapesEqAt M x lam β := fun hscr m i ↦
      ⟨(hscr dtIn (by decide) (by decide) m i).trans (hT_raw_in m i),
       (hscr dtScr (by decide) (by decide) m i).trans (hT_raw_scr m i),
       (hscr dtOut (by decide) (by decide) m i).trans (hT_raw_out m i)⟩
    rcases lt_or_ge β (dovetailL lam + (TCMMachine.limDispatchSteps 3 : Ordinal.{0})) with hl1 | hg1
    · have h1 := hseg_d1 β hle hl1
      have hb := baseBand_tracks_of_eq_except (T := T_raw) (jf := dfMacro) h1.2.1 h1.2.2.2
        hT_raw_X hF_inited (by decide) (fun p _ ↦ congrFun h1.2.2.1 p)
      exact ⟨h1.1, hb.1, htr hb.2⟩
    · rcases lt_or_ge β (dovetailL lam + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}) +
        (k₁ : Ordinal.{0})) with hl2 | hg2
      · have h2 := hseg_cm β hg1 hl2
        have hb := baseBand_tracks_of_eq_except (T := T_raw) (jf := dfMacro) h2.2.1 h2.2.2.1
          hT_raw_X hF_inited (by decide) h2.2.2.2.2
        exact ⟨h2.1, hb.1, htr hb.2⟩
      · rcases lt_or_ge β (dovetailL lam +
          ((TCMMachine.limDispatchSteps 3 + k₁ + k₂ : ℕ) : Ordinal.{0})) with hl3 | hg3
        · rw [← hL_k] at hl3; have h3 := hseg_sw β hg2 hl3
          have hb := baseBand_tracks_of_eq_except (T := T_raw) (jf := dfWiping) h3.2.1 h3.2.2.1
            hT_raw_X (by rw [Function.update_of_ne (by decide)]; exact hF_inited) (by decide)
            h3.2.2.2.2
          exact ⟨h3.1, hb.1, htr hb.2⟩
        · have h4 := hseg_post β hg3 hlt; exact ⟨h4.1, h4.2.1, htr h4.2.2⟩
  refine ⟨d', T_next, hd', fun β hlt ↦ (lt_or_ge β (dovetailL lam)).elim (hno_lt β)
      (fun hg ↦ (hpost_band β hg hlt).1),
    fun β hle hlt ↦ ?_, hRB_all,
    fun μ hμ hle ↦ (lt_or_eq_of_le hle).elim (hLB_all μ hμ) fun heq ↦ heq ▸ fun β h1 h2 ↦
      (hpost_band β h1 (h2.trans (lt_add_of_pos_right _ (natCast_pos_ord hd')))).2,
    hM_next, hT_raw_X, fun m ↦ ?_, hblank_next⟩
  · have hs := hpost_band β ((le_of_lt (lt_add_of_pos_right _ Ordinal.omega0_pos)).trans hle) hlt
    exact ⟨⟨hs.2.1.1, hs.2.1.2.1, hs.2.1.2.2.1, hs.2.1.2.2.2.1, fun _ ↦ hs.2.1.2.2.2.2 trivial⟩,
      hs.2.2⟩
  · rw [dovetailCopyMatches_iff]
    exact ⟨hT_raw_in m, hT_raw_scr m, hT_raw_out m,
      fun i ↦ by rw [M.evalConfig_head_of_isSuccLimit _ hlam, unaryTape_zero]; rfl,
      fun i ↦ by rw [M.evalConfig_state_of_isSuccLimit _ hlam]; rfl⟩

private lemma stageState_of_no_halt {C : ℕ} (M : ITTM3 C) (x : ℕ) (γ : Ordinal.{0})
    (hno : ∀ ξ ≤ γ, ∀ m : ℕ, (M.evalConfig (unaryTape (Nat.pair x m)) ξ).state ≠ .halt) :
    StageState M x γ := by
  refine Ordinal.limitRecOn γ ?_ ?_ ?_ hno
  · intro h0
    apply stageState_zero M x
    have := h0 0 le_rfl 0; rwa [M.evalConfig_zero] at this
  · intro α ih hα1
    exact stageState_succ M x
      (ih (fun ξ hξ m ↦ hα1 ξ (hξ.trans (le_of_lt (Order.lt_succ α))) m))
      (fun m ↦ hα1 α (le_of_lt (Order.lt_succ α)) m) (fun m ↦ hα1 (α + 1) le_rfl m)
  · intro lam hlam ih hlam_no
    exact stageState_limit M x hlam fun γ hγ ↦
      ih γ hγ (fun ξ hξ m ↦ hlam_no ξ (hξ.trans (le_of_lt hγ)) m)

end OrdinalStageTrajectory

/-! ### Main Dovetailing Correctness, Projection Closure, and Graph Uniformization -/

/-- If `M` halts on `unaryTape (Nat.pair x m)` for some $m \in \mathbb{N}$, then
`dovetailSearchITTM3 M` halts on `unaryTape x` and outputs `unaryTape m` for some halting witness
$m \in \mathbb{N}$ (specifically, the least $m$ halting at the earliest halting ordinal stage). -/
theorem dovetailSearchITTM3_evalPartFun_witness {C : ℕ} (M : ITTM3 C) (x : ℕ)
    (hex : ∃ m : ℕ, M.Halts (unaryTape (Nat.pair x m))) :
    ∃ m : ℕ, M.Halts (unaryTape (Nat.pair x m)) ∧
      unaryTape m ∈ (dovetailSearchITTM3 M).evalPartFun (unaryTape x) := by
  classical
  by_cases hinit : M.initState = .halt
  · obtain ⟨t₀, _, hno_pre, hM0⟩ := (dovetailSearchTCM M).exists_nat_startup x
    have hinit_q : (dovetailSearchTCM M).init = .haltNow := by
      change (match M.initState with | .halt => _ | _ => _) = _; rw [hinit]
    rw [hinit_q] at hM0
    obtain ⟨k, _, hseg, hst, _, hout⟩ := (dovetailSearchTCM M).step_halt (unaryTape x) hM0 rfl
      (by rw [Function.update_of_ne (by decide)]; exact unaryTape_zero.symm)
    have hfirst : (dovetailSearchITTM3 M).FirstHaltsAt (unaryTape x)
        ((t₀ : Ordinal.{0}) + (k : Ordinal.{0})) :=
      ⟨hst, fun β hβ ↦ (lt_or_ge β (t₀ : Ordinal.{0})).elim (hno_pre β) (fun hg ↦ hseg β hg hβ)⟩
    refine ⟨0, ⟨0, by rw [M.evalConfig_zero]; exact hinit⟩, ?_⟩
    rw [ITTM3.mem_evalPartFun_iff]
    exact ⟨(t₀ : Ordinal.{0}) + (k : Ordinal.{0}), hfirst, hout⟩
  · let S : Set Ordinal.{0} := {γ : Ordinal.{0} |
        ∃ m : ℕ, (M.evalConfig (unaryTape (Nat.pair x m)) γ).state = .halt}
    have hex_ord : S.Nonempty := by obtain ⟨m, γ, hγ⟩ := hex; exact ⟨γ, m, hγ⟩
    let γ_star := WellFounded.min (wellFounded_lt (α := Ordinal.{0})) S hex_ord
    have hγ_mem : ∃ m : ℕ, (M.evalConfig (unaryTape (Nat.pair x m)) γ_star).state = .halt :=
      WellFounded.min_mem _ S hex_ord
    have hγ_min : ∀ ξ < γ_star, ∀ m : ℕ,
        (M.evalConfig (unaryTape (Nat.pair x m)) ξ).state ≠ .halt := fun ξ hξ m hc ↦
      WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{0})) S (⟨m, hc⟩ : ξ ∈ S) hξ
    rcases Ordinal.zero_or_succ_or_isSuccLimit γ_star with h0 | ⟨γ, hsucc⟩ | hlim
    · rw [h0] at hγ_mem; obtain ⟨m, hm⟩ := hγ_mem
      rw [M.evalConfig_zero] at hm; exact absurd hm hinit
    · rw [Order.succ_eq_add_one] at hsucc; rw [← hsucc] at hγ_mem hγ_min
      obtain ⟨d, T, _, hno_pre, _, _, _, hM, hX, hmatch, hblank⟩ := stageState_of_no_halt M x γ
        (fun ξ hξ m ↦ hγ_min ξ (lt_of_le_of_lt hξ (Order.lt_succ γ)) m)
      let m_star := Nat.find hγ_mem
      have hm_halt : (M.evalConfig (unaryTape (Nat.pair x m_star)) (γ + 1)).state = .halt :=
        Nat.find_spec hγ_mem
      have hinv0 : RoundInv M x γ 0 T :=
        ⟨hX, fun _ hm ↦ absurd hm (Nat.not_lt_zero _), fun m' _ ↦ hmatch m',
          hblank.1, hblank.2.1, hblank.2.2.1, hblank.2.2.2.1, hblank.2.2.2.2⟩
      obtain ⟨k, _, hseg, hst, hout⟩ :=
        run_roundPrefix_to_halt M x γ m_star hM hinv0
          (fun m' _ ↦ hγ_min γ (Order.lt_succ γ) m') (fun m' hm' ↦ Nat.find_min hγ_mem hm') hm_halt
      have hfirst : (dovetailSearchITTM3 M).FirstHaltsAt (unaryTape x)
          (dovetailS γ + (d : Ordinal.{0}) + (k : Ordinal.{0})) :=
        ⟨hst, fun β hβ ↦ (lt_or_ge β (dovetailS γ + (d : Ordinal.{0}))).elim
          (hno_pre β) (fun hg ↦ hseg β hg hβ)⟩
      refine ⟨m_star, ⟨γ + 1, hm_halt⟩, ?_⟩
      rw [ITTM3.mem_evalPartFun_iff]
      exact ⟨dovetailS γ + (d : Ordinal.{0}) + (k : Ordinal.{0}), hfirst, hout⟩
    · obtain ⟨m, hm⟩ := hγ_mem
      rw [M.evalConfig_state_of_isSuccLimit _ hlim] at hm; cases hm

/-- If there is a unique $m \in \mathbb{N}$ on which `M` halts at `unaryTape (Nat.pair x m)`, then
`dovetailSearchITTM3 M` halts on `unaryTape x` with output `unaryTape m`. -/
theorem dovetailSearchITTM3_evalPartFun_of_existsUnique {C : ℕ} (M : ITTM3 C) (x m : ℕ)
    (huniq : ∀ m' : ℕ, M.Halts (unaryTape (Nat.pair x m')) ↔ m' = m) :
    unaryTape m ∈ (dovetailSearchITTM3 M).evalPartFun (unaryTape x) := by
  obtain ⟨m', hm', hmem⟩ := dovetailSearchITTM3_evalPartFun_witness M x ⟨m, (huniq m).mpr rfl⟩
  rwa [(huniq m').mp hm'] at hmem

/-- Exact halting equivalence for `dovetailSearchITTM3`: it halts on `unaryTape x` if and only if
some copy $m \in \mathbb{N}$ halts on `unaryTape (Nat.pair x m)`. -/
theorem dovetailSearchITTM3_halts_iff {C : ℕ} (M : ITTM3 C) (x : ℕ) :
    (dovetailSearchITTM3 M).Halts (unaryTape x) ↔
      ∃ m : ℕ, M.Halts (unaryTape (Nat.pair x m)) := by
  constructor
  · intro ⟨β, hβ⟩
    by_contra hnone
    obtain ⟨d, _, hd, hno_pre, _, _, _, _, _, _, _⟩ :=
      stageState_of_no_halt M x β (fun ξ _ m hc ↦ hnone ⟨m, ξ, hc⟩)
    exact hno_pre β ((dovetailL_isNormal.strictMono.id_le β).trans_lt
      ((lt_add_of_pos_right _ Ordinal.omega0_pos).trans
        (lt_add_of_pos_right _ (natCast_pos_ord hd)))) hβ
  · intro hex
    obtain ⟨_, _, hmem⟩ := dovetailSearchITTM3_evalPartFun_witness M x hex
    obtain ⟨α, hfirst, _⟩ := (ITTM3.mem_evalPartFun_iff ..).mp hmem
    exact ⟨α, hfirst.1⟩

/-- Unconditional existential projection closure of ITTM-semi-decidable binary relations:
if $R \subseteq \mathbb{N} \times \mathbb{N}$ is ITTM-semi-decidable, then its existential
projection $\{x \in \mathbb{N} \mid \exists m \in \mathbb{N},\, (x, m) \in R\}$ is an
ITTM-semi-decidable subset of $\mathbb{N}$. -/
theorem IsITTMSemiDecidableRel.exists_nat {R : Set (ℕ × ℕ)} (hR : IsITTMSemiDecidableRel R) :
    IsITTMSemiDecidableNat {x : ℕ | ∃ m : ℕ, (x, m) ∈ R} := by
  obtain ⟨C, M, hM⟩ := (isITTMSemiDecidableRel_iff_exists_ittm3 R).mp hR
  refine ⟨dovetailStateCount C, dovetailSearchITTM3 M, fun x ↦ ?_⟩
  rw [Set.mem_ofPred_eq, dovetailSearchITTM3_halts_iff]
  exact exists_congr fun m ↦ hM (x, m)

/-- Unconditional type-$0$ ITTM Graph Theorem (uniformization): any total function
$g : \mathbb{N} \to \mathbb{N}$ whose graph belongs to `IsITTMSemiDecidableRel` is
ITTM-computable on unary tapes (`IsITTMComputableUnary g`). -/
theorem isITTMComputableUnary_of_graph_mem_isITTMSemiDecidableRel {g : ℕ → ℕ}
    (hg : IsITTMSemiDecidableRel (Function.graph g)) :
    IsITTMComputableUnary g := by
  obtain ⟨C, M, hM⟩ := (isITTMSemiDecidableRel_iff_exists_ittm3 (Function.graph g)).mp hg
  refine ⟨dovetailStateCount C, dovetailSearchITTM3 M, fun x ↦ ?_⟩
  exact dovetailSearchITTM3_evalPartFun_of_existsUnique M x (g x) fun m' ↦ by
    rw [← hM (x, m'), Function.mem_graph, eq_comm]

end
