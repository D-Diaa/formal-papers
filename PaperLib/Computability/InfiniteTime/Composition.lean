module

public import PaperLib.Computability.InfiniteTime.CounterProg
public import PaperLib.Computability.InfiniteTime.SimEngine
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic.FinCases

/-!
# Composition, Pairing, Boolean Closure, and Preimage Closure for 3-Tape ITTMs

This module establishes identity, sequential composition, input-preserving partial restriction,
Cantor pairing composition, parallel conjunction, parallel disjunction, and computable-preimage
closure for $3$-tape Infinite-Time Turing Machines (`ITTM3`) using the verified simulation engine
in `SimEngine.lean` and structured register programs in `CounterProg.lean`.

## Main declarations

- `idTCM`, `idITTM3`, `halts_idITTM3`, `unaryTape_mem_idITTM3_evalPartFun`: identity $3$-tape ITTM
  on unary tapes.
- `SeqTCMState`, `seqTCM`, `seqITTM3`, `seqHaltingITTM3`, `unaryTape_mem_seqITTM3_evalPartFun`,
  `halts_seqHaltingITTM3_iff`: $2$-phase sequential composition of `M₁ : ITTM3 C₁` followed by
  `M₂ : ITTM3 C₂` on `M₁`'s output tape in value-returning (`seqITTM3`) and halting
  (`seqHaltingITTM3`) modes.
- `KeepInputTCMState`, `keepInputTCM`, `keepInputITTM3`, `halts_keepInputITTM3_iff`,
  `unaryTape_mem_keepInputITTM3_evalPartFun`: input-preserving simulation returning `unaryTape x`
  iff `M.Halts (unaryTape x)`.
- `andITTM3`, `halts_andITTM3_iff`: sequential conjunction via
  `seqHaltingITTM3 (keepInputITTM3 M₁) M₂`.
- `ParOrTCMState`, `parOrTCM`, `parOrITTM3`, `halts_parOrITTM3_iff`: lockstep parallel disjunction
  halting on `unaryTape x` iff `M₁.Halts (unaryTape x) ∨ M₂.Halts (unaryTape x)`.
- `pairRegProg`, `pairTrackMap`, `PairTCMState`, `pairTCM`, `pairITTM3`,
  `unaryTape_mem_pairITTM3_evalPartFun`: $2$-phase pairing composition computing
  `unaryTape (Nat.pair y z)` whenever `M₁` outputs `unaryTape y` and `M₂` outputs `unaryTape z`
  on `unaryTape x`.
- `IsITTMComputableUnary.id`, `IsITTMComputableUnary.comp`, `IsITTMComputableUnary.comp_fun`,
  `IsITTMComputableUnary.natPair`: identity, composition, and Cantor-pairing closure of unary
  $3$-tape ITTM computability.
- `IsITTMSemiDecidableNat.inter`, `IsITTMSemiDecidableNat.union`,
  `IsITTMSemiDecidableNat.preimage_of_computableUnary`: closure of ITTM semi-decidable subsets of
  $\mathbb{N}$ under binary intersection, binary union, and computable unary preimages.
- `IsITTMSemiDecidableRel.inter`, `IsITTMSemiDecidableRel.union`,
  `IsITTMSemiDecidableRel.preimage_of_computableUnary`,
  `IsITTMSemiDecidableRel.preimage_of_computableCode`: closure of ITTM semi-decidable binary
  relations on $\mathbb{N} \times \mathbb{N}$ under intersection, union, and computable preimages.
-/

@[expose] public section

section SharedHelpers

private lemma tcm_flag_sweep_dispatch {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (input : ℕ → Bool) {δ : Ordinal.{0}} {qSet qSweep : Q} (qOut : Q)
    {j : Fin f} {v : Bool} {mask : Fin N → Bool} {tr : Fin N → ℕ → Bool}
    {fl fl' : Fin f → Bool}
    (hpre : ∀ β < δ, (T.toITTM3.evalConfig input β).state ≠ .halt)
    (hM : T.Matches input δ qSet tr fl) (hSet : T.prog qSet = .setFlag j v qSweep)
    (hSw : T.prog qSweep = .sweepClear mask) (hfl' : Function.update fl j v = fl')
    (hDisp : T.limDispatch fl' = qOut) :
    ∃ δ' : Ordinal.{0}, (∀ β < δ', (T.toITTM3.evalConfig input β).state ≠ .halt) ∧
      T.Matches input δ' qOut (fun t i ↦ if mask t then false else tr t i) fl' := by
  obtain ⟨k, _, hF, hsF⟩ := T.step_setFlag input hM hSet; rw [hfl'] at hF
  obtain ⟨hsSw, _, hSwLim⟩ := T.step_sweepClear input hF hSw
  obtain ⟨hD, hsD⟩ := T.step_limDispatch input hSwLim; rw [hDisp] at hD
  refine ⟨_, fun β hlt ↦ ?_, hD⟩
  rcases lt_or_ge β δ with h1 | h1
  · exact hpre β h1
  · rcases lt_or_ge β (δ + (k : Ordinal.{0})) with h2 | h2
    · exact (hsF β h1 h2).1
    · rcases lt_or_ge β (δ + (k : Ordinal.{0}) + Ordinal.omega0) with h3 | h3
      · exact (hsSw β h2 h3).1
      · exact (hsD β h3 hlt).1

end SharedHelpers

section IdentityAndSequentialComposition

/-- Identity Tape-Counter Machine: halts immediately on track `0` after unary startup. -/
def idTCM : TCMMachine 1 0 Unit where
  init := ()
  prog _ := .halt 0
  limDispatch _ := ()

/-- Definitional equality for `idTCM`. -/
lemma idTCM_def : idTCM = ⟨(), fun _ ↦ .halt 0, fun _ ↦ ()⟩ := rfl

/-- Compiled identity $3$-tape ITTM returning `unaryTape x` on every input `unaryTape x`. -/
noncomputable def idITTM3 : ITTM3 (tcmStateCount 1 0 Unit) := idTCM.toITTM3

/-- Definitional equality for `idITTM3`. -/
lemma idITTM3_def : idITTM3 = idTCM.toITTM3 := rfl

/-- `idITTM3` halts on every unary input tape `unaryTape x`. -/
theorem halts_idITTM3 (x : ℕ) : idITTM3.Halts (unaryTape x) := by
  obtain ⟨t₀, _, hpre, hM⟩ := idTCM.exists_nat_startup x
  exact (firstHaltsAt_of_tcm_halt idTCM (unaryTape x) (v := x) hpre hM rfl (by simp)).1

/-- `idITTM3` computes the identity on unary tapes:
`unaryTape x ∈ idITTM3.evalPartFun (unaryTape x)`. -/
theorem unaryTape_mem_idITTM3_evalPartFun (x : ℕ) :
    unaryTape x ∈ idITTM3.evalPartFun (unaryTape x) := by
  obtain ⟨t₀, _, hpre, hM⟩ := idTCM.exists_nat_startup x
  exact (firstHaltsAt_of_tcm_halt idTCM (unaryTape x) (v := x) hpre hM rfl (by simp)).2

/-- Finite control states for $2$-phase sequential composition `seqTCM` of `M₁ : ITTM3 C₁`
followed by `M₂ : ITTM3 C₂` on `M₁`'s output tape. -/
inductive SeqTCMState (C₁ C₂ : ℕ) : Type
  | sim1 (s : ITTMSimStepState C₁) | flash1 (q : ITTMActiveState C₁)
  | limClear1 | limSweep1 | switchTo2 | clearFor2 | enter2
  | sim2 (s : ITTMSimStepState C₂) | flash2 (q : ITTMActiveState C₂)
  | limClear2 | limSweep2 | doHalt

/-- Finite enumeration of `SeqTCMState C₁ C₂`. -/
noncomputable instance SeqTCMState.instFintype (C₁ C₂ : ℕ) :
    Fintype (SeqTCMState C₁ C₂) :=
  let g : SeqTCMState C₁ C₂ →
      (ITTMSimStepState C₁ ⊕ ITTMActiveState C₁) ⊕
      ((ITTMSimStepState C₂ ⊕ ITTMActiveState C₂) ⊕ Fin 8)
    | .sim1 s => .inl (.inl s) | .flash1 q => .inl (.inr q)
    | .sim2 s => .inr (.inl (.inl s)) | .flash2 q => .inr (.inl (.inr q))
    | .limClear1 => .inr (.inr 0) | .limSweep1 => .inr (.inr 1)
    | .switchTo2 => .inr (.inr 2) | .clearFor2 => .inr (.inr 3)
    | .enter2 => .inr (.inr 4) | .limClear2 => .inr (.inr 5)
    | .limSweep2 => .inr (.inr 6) | .doHalt => .inr (.inr 7)
  @Fintype.ofFinite _ (Finite.of_injective g (by intro a b h; cases a <;> cases b <;> simp_all [g]))

/-- `SeqTCMState C₁ C₂` is always nontrivial. -/
theorem SeqTCMState.nontrivial (C₁ C₂ : ℕ) : Nontrivial (SeqTCMState C₁ C₂) :=
  ⟨⟨.switchTo2, .doHalt, nofun⟩⟩

/-- $2$-phase sequential Tape-Counter Machine (`N = 5` tracks, `f = 3` flags) simulating `M₁` on
tracks `(0, 1, 2, 3)` and, upon halting, setting phase flag `1`, clearing all tracks except `2` via
an $\omega$-sweep, setting phase flag `2` in `.enter2`, and simulating `M₂` on tracks
`(2, 1, 4, 3)` before halting on track `rHalt`. -/
def seqTCM {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) (rHalt : Fin 5) :
    TCMMachine 5 3 (SeqTCMState C₁ C₂) where
  init := match activeInit? M₁ with | none => .switchTo2 | some q => .sim1 (.readIn q)
  prog
    | .sim1 s => ittmSimStepInstr M₁ 0 1 2 3 .sim1 .flash1 .switchTo2 s
    | .flash1 q => .flashFlag 0 (.sim1 (.readIn q))
    | .limClear1 => .setFlag 0 false .limSweep1
    | .limSweep1 => .sweepClear (fun t ↦ decide (t = (3 : Fin 5)))
    | .switchTo2 => .setFlag 1 true .clearFor2
    | .clearFor2 => .sweepClear (fun t ↦ decide (t ≠ (2 : Fin 5)))
    | .enter2 => .setFlag 2 true
        (match activeInit? M₂ with | none => .doHalt | some q => .sim2 (.readIn q))
    | .sim2 s => ittmSimStepInstr M₂ 2 1 4 3 .sim2 .flash2 .doHalt s
    | .flash2 q => .flashFlag 0 (.sim2 (.readIn q))
    | .limClear2 => .setFlag 0 false .limSweep2
    | .limSweep2 => .sweepClear (fun t ↦ decide (t = (3 : Fin 5)))
    | .doHalt => .halt rHalt
  limDispatch fl :=
    if fl 2 then if fl 0 then .limClear2 else .sim2 (.readIn .limit)
    else if fl 1 then .enter2
    else if fl 0 then .limClear1 else .sim1 (.readIn .limit)

/-- Initial state of `seqTCM`. -/
@[simp] lemma seqTCM_init {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂)
    (rHalt : Fin 5) :
    (seqTCM M₁ M₂ rHalt).init =
      match activeInit? M₁ with | none => .switchTo2 | some q => .sim1 (.readIn q) := rfl

/-- Limit-dispatch table of `seqTCM`. -/
@[simp] lemma seqTCM_limDispatch {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂)
    (rHalt : Fin 5) (fl : Fin 3 → Bool) :
    (seqTCM M₁ M₂ rHalt).limDispatch fl =
      (if fl 2 then if fl 0 then .limClear2 else .sim2 (.readIn .limit)
       else if fl 1 then .enter2
       else if fl 0 then .limClear1 else .sim1 (.readIn .limit)) := rfl

/-- Compiled sequential composition $3$-tape ITTM returning `M₂`'s unary output on `M₁`'s output
tape (unpacking track `4`). -/
noncomputable def seqITTM3 {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    ITTM3 (tcmStateCount 5 3 (SeqTCMState C₁ C₂)) := (seqTCM M₁ M₂ 4).toITTM3

/-- Definitional equality for `seqITTM3`. -/
lemma seqITTM3_def {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    seqITTM3 M₁ M₂ = (seqTCM M₁ M₂ 4).toITTM3 := rfl

/-- Compiled halting-mode sequential composition $3$-tape ITTM that unpacks the always-blank track
`0` upon completion of `M₂`, so halting requires no unary-output hypothesis on `M₂`. -/
noncomputable def seqHaltingITTM3 {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    ITTM3 (tcmStateCount 5 3 (SeqTCMState C₁ C₂)) := (seqTCM M₁ M₂ 0).toITTM3

/-- Definitional equality for `seqHaltingITTM3`. -/
lemma seqHaltingITTM3_def {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    seqHaltingITTM3 M₁ M₂ = (seqTCM M₁ M₂ 0).toITTM3 := rfl

private lemma seqTCM_exec {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) (rHalt : Fin 5)
    (x : ℕ) :
    let T := seqTCM M₁ M₂ rHalt
    (∀ α₁ α₂, M₁.FirstHaltsAt (unaryTape x) α₁ →
      M₂.FirstHaltsAt (M₁.evalConfig (unaryTape x) α₁).outputTape α₂ →
      ∃ δ : Ordinal.{0},
        (∀ β < δ, (T.toITTM3.evalConfig (unaryTape x) β).state ≠ .halt) ∧
        ∃ headH : ℕ → Bool, T.Matches (unaryTape x) δ .doHalt
          (simTracks 2 1 4 3 (fun _ _ ↦ false)
            (M₂.evalConfig (M₁.evalConfig (unaryTape x) α₁).outputTape α₂).inputTape
            (M₂.evalConfig (M₁.evalConfig (unaryTape x) α₁).outputTape α₂).scratchTape
            (M₂.evalConfig (M₁.evalConfig (unaryTape x) α₁).outputTape α₂).outputTape
            headH)
          (fun j ↦ decide (j = (1 : Fin 3) ∨ j = 2))) ∧
    (¬ M₁.Halts (unaryTape x) → ¬ T.toITTM3.Halts (unaryTape x)) ∧
    (∀ α₁, M₁.FirstHaltsAt (unaryTape x) α₁ →
      ¬ M₂.Halts (M₁.evalConfig (unaryTape x) α₁).outputTape →
      ¬ T.toITTM3.Halts (unaryTape x)) := by
  dsimp only; let T := seqTCM M₁ M₂ rHalt; let ux := unaryTape x
  let flP2 : Fin 3 → Bool := fun j ↦ decide (j = (1 : Fin 3) ∨ j = 2)
  obtain ⟨t₀, _, hpre₀, hM₀⟩ := T.exists_nat_startup x
  have hd1 : Distinct4 (0 : Fin 5) 1 2 3 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hd2 : Distinct4 (2 : Fin 5) 1 4 3 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have htr0 : Function.update (fun (_ : Fin 5) (_ : ℕ) ↦ false) 0 ux =
      simTracks 0 1 2 3 (fun _ _ ↦ false) ux (unaryTape 0) (unaryTape 0) (unaryTape 0) := by
    ext t i; fin_cases t <;> simp [simTracks_apply, unaryTape_zero]
  rw [htr0] at hM₀
  have hphase1 : (∀ α₁, M₁.FirstHaltsAt ux α₁ →
      ∃ δ₁ : Ordinal.{0}, (∀ β < δ₁, (T.toITTM3.evalConfig ux β).state ≠ .halt) ∧
        ∃ tr₁, T.Matches ux δ₁ .switchTo2 tr₁ (fun _ ↦ false) ∧
          tr₁ 2 = (M₁.evalConfig ux α₁).outputTape) ∧
      (¬ M₁.Halts ux → ¬ T.toITTM3.Halts ux) := by
    cases h1 : activeInit? M₁ with
    | none =>
      have hi1 := activeInit?_none h1
      have hTinit : T.init = .switchTo2 := by simp [T, h1]
      rw [hTinit] at hM₀
      refine ⟨fun α₁ hα₁ ↦ ?_, fun hnot ↦ False.elim (hnot ⟨0, by simp [hi1]⟩)⟩
      have h0 : M₁.FirstHaltsAt ux 0 := ⟨by simp [hi1], fun β hβ ↦ (not_lt_bot hβ).elim⟩
      rw [hα₁.unique h0]; exact ⟨t₀, hpre₀, _, hM₀, by simp [simTracks_out hd1]⟩
    | some qa₁ =>
      have hi1 := activeInit?_some h1
      have hTinit : T.init = .sim1 (.readIn qa₁) := by simp [T, h1]
      rw [hTinit] at hM₀
      obtain ⟨hH, hN⟩ := simPhase_run T ux M₁ ux hd1 0 .sim1 .flash1 .switchTo2 .limClear1
        .limSweep1 (fun _ _ ↦ false) (fun _ ↦ false) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
        (fun fl hf0 hbg ↦ by
          have h1f := hbg 1 (by decide); have h2f := hbg 2 (by decide); simp [T, hf0, h1f, h2f])
        (fun fl hf0 hbg ↦ by
          have h1f := hbg 1 (by decide); have h2f := hbg 2 (by decide); simp [T, hf0, h1f, h2f])
        hi1 hM₀
      refine ⟨fun α₁ hα₁ ↦ ?_, fun hnot ⟨β, hβ⟩ ↦ ?_⟩
      · obtain ⟨δ₁, _, hnh, _, hMd⟩ := hH α₁ hα₁
        refine ⟨δ₁, fun β hlt ↦ ?_, _, hMd, simTracks_out hd1 _ _ _ _ _⟩
        rcases lt_or_ge β (t₀ : Ordinal.{0}) with hl | hg
        · exact hpre₀ β hl
        · exact hnh β hg hlt
      · rcases lt_or_ge β (t₀ : Ordinal.{0}) with hl | hg
        · exact hpre₀ β hl hβ
        · exact hN hnot β hg hβ
  have htrans : ∀ {δ₁ tr₁} {out₁ : ℕ → Bool},
      (∀ β < δ₁, (T.toITTM3.evalConfig ux β).state ≠ .halt) →
      T.Matches ux δ₁ .switchTo2 tr₁ (fun _ ↦ false) → tr₁ 2 = out₁ →
      ∃ δ₂ : Ordinal.{0}, (∀ β < δ₂, (T.toITTM3.evalConfig ux β).state ≠ .halt) ∧
        T.Matches ux δ₂
          (match activeInit? M₂ with | none => .doHalt | some q => .sim2 (.readIn q))
          (simTracks 2 1 4 3 (fun _ _ ↦ false) out₁ (unaryTape 0) (unaryTape 0) (unaryTape 0))
          flP2 := by
    intro δ₁ tr₁ out₁ hpre₁ hM₁ hout₁
    obtain ⟨δm, hprem, hD⟩ := tcm_flag_sweep_dispatch T ux .enter2 hpre₁ hM₁ rfl rfl
      (fl' := fun j ↦ decide (j = (1 : Fin 3))) (by ext j; fin_cases j <;> rfl) (by simp [T])
    have htr2 : (fun t i ↦ if decide (t ≠ (2 : Fin 5)) then false else tr₁ t i) =
        simTracks 2 1 4 3 (fun _ _ ↦ false) out₁ (unaryTape 0) (unaryTape 0) (unaryTape 0) := by
      ext t i; fin_cases t <;> simp [simTracks_apply, unaryTape_zero, hout₁]
    rw [htr2] at hD
    obtain ⟨k2, _, hE, hsE⟩ := T.step_setFlag ux hD rfl
    have hfl2 : Function.update (fun j : Fin 3 ↦ decide (j = 1)) 2 true = flP2 := by
      ext j; fin_cases j <;> rfl
    rw [hfl2] at hE
    refine ⟨_, fun β hlt ↦ ?_, hE⟩
    rcases lt_or_ge β δm with h1 | h1
    · exact hprem β h1
    · exact (hsE β h1 hlt).1
  refine ⟨fun α₁ α₂ hα₁ hα₂ ↦ ?_, hphase1.2, fun α₁ hα₁ hnot₂ ↦ ?_⟩
  · obtain ⟨δ₁, hpre₁, tr₁, hM₁, hout₁⟩ := hphase1.1 α₁ hα₁
    obtain ⟨δ₂, hpre₂, hM₂⟩ := htrans hpre₁ hM₁ hout₁
    cases h2 : activeInit? M₂ with
    | none =>
      have hi2 := activeInit?_none h2; simp only [h2] at hM₂
      have h0 : M₂.FirstHaltsAt (M₁.evalConfig (unaryTape x) α₁).outputTape 0 :=
        ⟨by simp [hi2], fun β hβ ↦ (not_lt_bot hβ).elim⟩
      rw [hα₂.unique h0, ITTM3.evalConfig_zero]
      exact ⟨δ₂, hpre₂, unaryTape 0, hM₂⟩
    | some qa₂ =>
      have hi2 := activeInit?_some h2; simp only [h2] at hM₂
      obtain ⟨hH, _⟩ := simPhase_run T (unaryTape x) M₂
        (M₁.evalConfig (unaryTape x) α₁).outputTape hd2 0 .sim2 .flash2 .doHalt .limClear2
        .limSweep2 (fun _ _ ↦ false) flP2 rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
        (fun fl hf0 hbg ↦ by have h2t := hbg 2 (by decide); simp [T, hf0, h2t, flP2])
        (fun fl hf0 hbg ↦ by have h2t := hbg 2 (by decide); simp [T, hf0, h2t, flP2]) hi2 hM₂
      obtain ⟨δ₃, _, hnh, headH, hM₃⟩ := hH α₂ hα₂
      refine ⟨δ₃, fun β hlt ↦ ?_, headH, hM₃⟩
      rcases lt_or_ge β δ₂ with hl | hg
      · exact hpre₂ β hl
      · exact hnh β hg hlt
  · obtain ⟨δ₁, hpre₁, tr₁, hM₁, hout₁⟩ := hphase1.1 α₁ hα₁
    obtain ⟨δ₂, hpre₂, hM₂⟩ := htrans hpre₁ hM₁ hout₁
    cases h2 : activeInit? M₂ with
    | none => exact False.elim (hnot₂ ⟨0, by simp [activeInit?_none h2]⟩)
    | some qa₂ =>
      have hi2 := activeInit?_some h2; simp only [h2] at hM₂
      obtain ⟨_, hN⟩ := simPhase_run T (unaryTape x) M₂
        (M₁.evalConfig (unaryTape x) α₁).outputTape hd2 0 .sim2 .flash2 .doHalt .limClear2
        .limSweep2 (fun _ _ ↦ false) flP2 rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
        (fun fl hf0 hbg ↦ by have h2t := hbg 2 (by decide); simp [T, hf0, h2t, flP2])
        (fun fl hf0 hbg ↦ by have h2t := hbg 2 (by decide); simp [T, hf0, h2t, flP2]) hi2 hM₂
      rintro ⟨β, hβ⟩
      rcases lt_or_ge β δ₂ with hl | hg
      · exact hpre₂ β hl hβ
      · exact hN hnot₂ β hg hβ

/-- Sequential composition outputs `unaryTape z` on `unaryTape x` whenever `M₁` outputs `out₁`
on `unaryTape x` and `M₂` outputs `unaryTape z` on `out₁`. -/
theorem unaryTape_mem_seqITTM3_evalPartFun {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂)
    {x z : ℕ} {out₁ : ℕ → Bool} (h₁ : out₁ ∈ M₁.evalPartFun (unaryTape x))
    (h₂ : unaryTape z ∈ M₂.evalPartFun out₁) :
    unaryTape z ∈ (seqITTM3 M₁ M₂).evalPartFun (unaryTape x) := by
  rw [ITTM3.mem_evalPartFun_iff] at h₁ h₂
  obtain ⟨α₁, hα₁, rfl⟩ := h₁; obtain ⟨α₂, hα₂, hout₂⟩ := h₂
  obtain ⟨δ, hpre, _, hM⟩ := (seqTCM_exec M₁ M₂ 4 x).1 α₁ α₂ hα₁ hα₂
  have hd2 : Distinct4 (2 : Fin 5) 1 4 3 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact (firstHaltsAt_of_tcm_halt (seqTCM M₁ M₂ 4) (unaryTape x) hpre hM rfl
    (by rw [simTracks_out hd2, hout₂])).2

/-- Halting-mode sequential composition halts on `unaryTape x` iff `M₁` halts on `unaryTape x` at
some stage `α₁` and `M₂` halts on `M₁`'s output tape at `α₁`. -/
theorem halts_seqHaltingITTM3_iff {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂)
    (x : ℕ) :
    (seqHaltingITTM3 M₁ M₂).Halts (unaryTape x) ↔
      ∃ α₁ : Ordinal.{0}, M₁.FirstHaltsAt (unaryTape x) α₁ ∧
        M₂.Halts (M₁.evalConfig (unaryTape x) α₁).outputTape := by
  obtain ⟨hboth, hno1, hno2⟩ := seqTCM_exec M₁ M₂ 0 x
  refine ⟨fun hH ↦ ?_, fun ⟨α₁, hα₁, hH₂⟩ ↦ ?_⟩
  · have hH₁ : M₁.Halts (unaryTape x) := by by_contra h; exact hno1 h hH
    obtain ⟨α₁, hα₁⟩ := (M₁.exists_firstHaltsAt_iff_halts (unaryTape x)).mpr hH₁
    refine ⟨α₁, hα₁, ?_⟩; by_contra h; exact hno2 α₁ hα₁ h hH
  · obtain ⟨α₂, hα₂⟩ := (M₂.exists_firstHaltsAt_iff_halts _).mpr hH₂
    obtain ⟨δ, hpre, _, hM⟩ := hboth α₁ α₂ hα₁ hα₂
    exact (firstHaltsAt_of_tcm_halt (seqTCM M₁ M₂ 0) (unaryTape x) hpre hM rfl
      (by rw [simTracks_other _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
        unaryTape_zero])).1

end IdentityAndSequentialComposition

section InputPreservingAndConjunction

/-- Finite control states for the input-preserving simulator `keepInputTCM`. -/
inductive KeepInputTCMState (C : ℕ) : Type
  | copyRead | copyInc | sim (s : ITTMSimStepState C) | flash (q : ITTMActiveState C)
  | limClear | limSweep | doHalt

/-- Finite enumeration of `KeepInputTCMState C`. -/
noncomputable instance KeepInputTCMState.instFintype (C : ℕ) : Fintype (KeepInputTCMState C) :=
  let g : KeepInputTCMState C → (ITTMSimStepState C ⊕ ITTMActiveState C) ⊕ Fin 5
    | .sim s => .inl (.inl s) | .flash q => .inl (.inr q) | .copyRead => .inr 0
    | .copyInc => .inr 1 | .limClear => .inr 2 | .limSweep => .inr 3 | .doHalt => .inr 4
  @Fintype.ofFinite _ (Finite.of_injective g (by intro a b h; cases a <;> cases b <;> simp_all [g]))

/-- `KeepInputTCMState C` is always nontrivial. -/
theorem KeepInputTCMState.nontrivial (C : ℕ) : Nontrivial (KeepInputTCMState C) :=
  ⟨⟨.copyRead, .doHalt, nofun⟩⟩

/-- Input-preserving Tape-Counter Machine (`N = 5` tracks, `f = 1` flag): copies track `0`
(`unaryTape x`) onto track `1`, simulates `M` on tracks `(1, 2, 3, 4)` while preserving track `0`,
and unpacks track `0` upon halting. -/
def keepInputTCM {C : ℕ} (M : ITTM3 C) : TCMMachine 5 1 (KeepInputTCMState C) where
  init := .copyRead
  prog
    | .copyRead => .readBit 0 1 .copyInc
        (match activeInit? M with | none => .doHalt | some q => .sim (.readIn q))
    | .copyInc => .inc 1 .copyRead
    | .sim s => ittmSimStepInstr M 1 2 3 4 .sim .flash .doHalt s
    | .flash q => .flashFlag 0 (.sim (.readIn q))
    | .limClear => .setFlag 0 false .limSweep
    | .limSweep => .sweepClear (fun t ↦ decide (t = (4 : Fin 5)))
    | .doHalt => .halt 0
  limDispatch fl := if fl 0 then .limClear else .sim (.readIn .limit)

/-- Limit-dispatch table of `keepInputTCM`. -/
@[simp] lemma keepInputTCM_limDispatch {C : ℕ} (M : ITTM3 C) (fl : Fin 1 → Bool) :
    (keepInputTCM M).limDispatch fl = if fl 0 then .limClear else .sim (.readIn .limit) := rfl

/-- Compiled input-preserving $3$-tape ITTM returning `unaryTape x` iff `M.Halts (unaryTape x)`. -/
noncomputable def keepInputITTM3 {C : ℕ} (M : ITTM3 C) :
    ITTM3 (tcmStateCount 5 1 (KeepInputTCMState C)) := (keepInputTCM M).toITTM3

/-- Definitional equality for `keepInputITTM3`. -/
lemma keepInputITTM3_def {C : ℕ} (M : ITTM3 C) :
    keepInputITTM3 M = (keepInputTCM M).toITTM3 := rfl

private lemma keepInputTCM_spec {C : ℕ} (M : ITTM3 C) (x : ℕ) :
    (M.Halts (unaryTape x) →
      (keepInputITTM3 M).Halts (unaryTape x) ∧
      unaryTape x ∈ (keepInputITTM3 M).evalPartFun (unaryTape x)) ∧
    (¬ M.Halts (unaryTape x) → ¬ (keepInputITTM3 M).Halts (unaryTape x)) := by
  let T := keepInputTCM M; let ux := unaryTape x
  obtain ⟨t₀, _, hpre₀, hM₀⟩ := T.exists_nat_startup x
  obtain ⟨kc, _, hMc, hsc⟩ := readUnaryCopy_run T ux (src := 0) (dst := 1) (x := x)
    (by decide) rfl rfl hM₀ (by simp) (by simp [unaryTape_zero])
  have hpre₁ : ∀ β < (t₀ : Ordinal.{0}) + (kc : Ordinal.{0}),
      (T.toITTM3.evalConfig ux β).state ≠ .halt := fun β hlt ↦ by
    rcases lt_or_ge β (t₀ : Ordinal.{0}) with hl | hg
    · exact hpre₀ β hl
    · exact hsc β hg hlt
  let bg : Fin 5 → ℕ → Bool := Function.update (fun _ _ ↦ false) 0 ux
  have htr : Function.update (Function.update (fun (_ : Fin 5) (_ : ℕ) ↦ false) 0 ux) 1 ux =
      simTracks 1 2 3 4 bg ux (unaryTape 0) (unaryTape 0) (unaryTape 0) := by
    ext t i; fin_cases t <;> simp [simTracks_apply, bg, unaryTape_zero]
  rw [htr] at hMc
  have hd : Distinct4 (1 : Fin 5) 2 3 4 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  cases hinit : activeInit? M with
  | none =>
    have hi := activeInit?_none hinit; simp only [hinit] at hMc
    have hres := firstHaltsAt_of_tcm_halt T ux (v := x) hpre₁ hMc rfl
      (by rw [simTracks_other _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
          simp [bg, ux])
    exact ⟨fun _ ↦ hres, fun hnot ↦ False.elim (hnot ⟨0, by simp [hi]⟩)⟩
  | some qa =>
    have hi := activeInit?_some hinit; simp only [hinit] at hMc
    obtain ⟨hH, hN⟩ := simPhase_run T ux M ux hd 0 .sim .flash .doHalt
      .limClear .limSweep bg (fun _ ↦ false) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
      (fun fl hf0 _ ↦ by simp [T, hf0]) (fun fl hf0 _ ↦ by simp [T, hf0]) hi hMc
    refine ⟨fun hHM ↦ ?_, fun hnot ⟨β, hβ⟩ ↦ ?_⟩
    · obtain ⟨α, hα⟩ := (M.exists_firstHaltsAt_iff_halts ux).mpr hHM
      obtain ⟨δ, _, hnh, _, hMd⟩ := hH α hα
      refine firstHaltsAt_of_tcm_halt T ux (v := x) (fun β hlt ↦ ?_) hMd rfl
        (by rw [simTracks_other _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
            simp [bg, ux])
      rcases lt_or_ge β ((t₀ : Ordinal.{0}) + (kc : Ordinal.{0})) with hl | hg
      · exact hpre₁ β hl
      · exact hnh β hg hlt
    · rcases lt_or_ge β ((t₀ : Ordinal.{0}) + (kc : Ordinal.{0})) with hl | hg
      · exact hpre₁ β hl hβ
      · exact hN hnot β hg hβ

/-- `keepInputITTM3 M` halts on `unaryTape x` iff `M` halts on `unaryTape x`. -/
theorem halts_keepInputITTM3_iff {C : ℕ} (M : ITTM3 C) (x : ℕ) :
    (keepInputITTM3 M).Halts (unaryTape x) ↔ M.Halts (unaryTape x) :=
  ⟨fun h ↦ by by_contra hn; exact (keepInputTCM_spec M x).2 hn h,
   fun h ↦ ((keepInputTCM_spec M x).1 h).1⟩

/-- Whenever `M` halts on `unaryTape x`, `keepInputITTM3 M` outputs `unaryTape x`. -/
theorem unaryTape_mem_keepInputITTM3_evalPartFun {C : ℕ} (M : ITTM3 C) {x : ℕ}
    (h : M.Halts (unaryTape x)) :
    unaryTape x ∈ (keepInputITTM3 M).evalPartFun (unaryTape x) :=
  ((keepInputTCM_spec M x).1 h).2

/-- Sequential conjunction $3$-tape ITTM `seqHaltingITTM3 (keepInputITTM3 M₁) M₂`, halting on
`unaryTape x` iff both `M₁` and `M₂` halt on `unaryTape x`. -/
noncomputable def andITTM3 {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    ITTM3 (tcmStateCount 5 3 (SeqTCMState (tcmStateCount 5 1 (KeepInputTCMState C₁)) C₂)) :=
  seqHaltingITTM3 (keepInputITTM3 M₁) M₂

/-- Definitional equality for `andITTM3`. -/
lemma andITTM3_def {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    andITTM3 M₁ M₂ = seqHaltingITTM3 (keepInputITTM3 M₁) M₂ := rfl

/-- `andITTM3 M₁ M₂` halts on `unaryTape x` iff both `M₁` and `M₂` halt on `unaryTape x`. -/
theorem halts_andITTM3_iff {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂)
    (x : ℕ) :
    (andITTM3 M₁ M₂).Halts (unaryTape x) ↔
      M₁.Halts (unaryTape x) ∧ M₂.Halts (unaryTape x) := by
  rw [andITTM3_def, halts_seqHaltingITTM3_iff]
  refine ⟨fun ⟨α₁, hα₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hH₁ : M₁.Halts (unaryTape x) :=
      (halts_keepInputITTM3_iff M₁ x).mp
        (((keepInputITTM3 M₁).exists_firstHaltsAt_iff_halts _).mp ⟨α₁, hα₁⟩)
    have hmem := unaryTape_mem_keepInputITTM3_evalPartFun M₁ hH₁
    rw [(keepInputITTM3 M₁).evalPartFun_eq_some_of_firstHaltsAt hα₁, Part.mem_some_iff] at hmem
    exact ⟨hH₁, hmem ▸ h₂⟩
  · have hmem := unaryTape_mem_keepInputITTM3_evalPartFun M₁ h₁
    rw [ITTM3.mem_evalPartFun_iff] at hmem; obtain ⟨α₁, hα₁, hout⟩ := hmem
    exact ⟨α₁, hα₁, hout.symm ▸ h₂⟩

end InputPreservingAndConjunction

section ParallelDisjunction

/-- Finite control states for lockstep parallel disjunction `parOrTCM` of `M₁` and `M₂`. -/
inductive ParOrTCMState (C₁ C₂ : ℕ) : Type
  | copyRead | copyInc
  | sim1 (s : ITTMSimStepState C₁) (q2 : ITTMActiveState C₂)
  | sim2 (q1 : ITTMActiveState C₁) (s : ITTMSimStepState C₂)
  | flashBoth (q1 : ITTMActiveState C₁) (q2 : ITTMActiveState C₂)
  | limClear | limSweep | doHalt

/-- Finite enumeration of `ParOrTCMState C₁ C₂`. -/
noncomputable instance ParOrTCMState.instFintype (C₁ C₂ : ℕ) :
    Fintype (ParOrTCMState C₁ C₂) :=
  let g : ParOrTCMState C₁ C₂ →
      ((ITTMSimStepState C₁ × ITTMActiveState C₂) ⊕
       (ITTMActiveState C₁ × ITTMSimStepState C₂)) ⊕
      ((ITTMActiveState C₁ × ITTMActiveState C₂) ⊕ Fin 5)
    | .sim1 s q2 => .inl (.inl (s, q2)) | .sim2 q1 s => .inl (.inr (q1, s))
    | .flashBoth q1 q2 => .inr (.inl (q1, q2)) | .copyRead => .inr (.inr 0)
    | .copyInc => .inr (.inr 1) | .limClear => .inr (.inr 2)
    | .limSweep => .inr (.inr 3) | .doHalt => .inr (.inr 4)
  @Fintype.ofFinite _ (Finite.of_injective g (by intro a b h; cases a <;> cases b <;> simp_all [g]))

/-- `ParOrTCMState C₁ C₂` is always nontrivial. -/
theorem ParOrTCMState.nontrivial (C₁ C₂ : ℕ) : Nontrivial (ParOrTCMState C₁ C₂) :=
  ⟨⟨.copyRead, .doHalt, nofun⟩⟩

/-- Lockstep parallel disjunction Tape-Counter Machine (`N = 9` tracks, `f = 1` flag): copies track
`0` to track `4`, then advances `M₁` on tracks `(0, 1, 2, 3)` and `M₂` on tracks `(4, 5, 6, 7)`
in lockstep (halting on blank track `8` as soon as either halts). -/
def parOrTCM {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    TCMMachine 9 1 (ParOrTCMState C₁ C₂) where
  init := .copyRead
  prog
    | .copyRead => .readBit 0 4 .copyInc (match activeInit? M₁, activeInit? M₂ with
        | some q1, some q2 => .sim1 (.readIn q1) q2 | _, _ => .doHalt)
    | .copyInc => .inc 4 .copyRead
    | .sim1 s q2 => ittmSimStepInstr M₁ 0 1 2 3 (fun u ↦ .sim1 u q2)
        (fun q1' ↦ .sim2 q1' (.readIn q2)) .doHalt s
    | .sim2 q1 s => ittmSimStepInstr M₂ 4 5 6 7 (fun u ↦ .sim2 q1 u)
        (fun q2' ↦ .flashBoth q1 q2') .doHalt s
    | .flashBoth q1 q2 => .flashFlag 0 (.sim1 (.readIn q1) q2)
    | .limClear => .setFlag 0 false .limSweep
    | .limSweep => .sweepClear (fun t ↦ decide (t = (3 : Fin 9) ∨ t = 7))
    | .doHalt => .halt 8
  limDispatch fl := if fl 0 then .limClear else .sim1 (.readIn .limit) .limit

/-- Limit-dispatch table of `parOrTCM`. -/
@[simp] lemma parOrTCM_limDispatch {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂)
    (fl : Fin 1 → Bool) :
    (parOrTCM M₁ M₂).limDispatch fl =
      if fl 0 then .limClear else .sim1 (.readIn .limit) .limit := rfl

/-- Compiled lockstep parallel disjunction $3$-tape ITTM halting on `unaryTape x` iff
`M₁.Halts (unaryTape x) ∨ M₂.Halts (unaryTape x)`. -/
noncomputable def parOrITTM3 {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    ITTM3 (tcmStateCount 9 1 (ParOrTCMState C₁ C₂)) := (parOrTCM M₁ M₂).toITTM3

/-- Definitional equality for `parOrITTM3`. -/
lemma parOrITTM3_def {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    parOrITTM3 M₁ M₂ = (parOrTCM M₁ M₂).toITTM3 := rfl

private def parTracks (in1 scr1 out1 h1 in2 scr2 out2 h2 : ℕ → Bool) : Fin 9 → ℕ → Bool :=
  simTracks 0 1 2 3 (simTracks 4 5 6 7 (fun _ _ ↦ false) in2 scr2 out2 h2) in1 scr1 out1 h1

private lemma parTracks_swap (a b c d e f g h : ℕ → Bool) :
    parTracks a b c d e f g h =
      simTracks 4 5 6 7 (simTracks 0 1 2 3 (fun _ _ ↦ false) a b c d) e f g h := by
  ext t i; fin_cases t <;> rfl

/-- Lockstep parallel disjunction halts on `unaryTape x` iff either `M₁` or `M₂` halts on
`unaryTape x`. -/
theorem halts_parOrITTM3_iff {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂)
    (x : ℕ) :
    (parOrITTM3 M₁ M₂).Halts (unaryTape x) ↔
      M₁.Halts (unaryTape x) ∨ M₂.Halts (unaryTape x) := by
  let T := parOrTCM M₁ M₂; let ux := unaryTape x
  obtain ⟨t₀, _, hpre₀, hM₀⟩ := T.exists_nat_startup x
  obtain ⟨kc, _, hMc, hsc⟩ := readUnaryCopy_run T ux (src := 0) (dst := 4) (x := x) (by decide)
    rfl rfl hM₀ (by simp) (by simp [unaryTape_zero])
  let α₀ : Ordinal.{0} := (t₀ : Ordinal.{0}) + (kc : Ordinal.{0})
  have hpre₁ : ∀ β < α₀, (T.toITTM3.evalConfig ux β).state ≠ .halt := fun β hlt ↦ by
    rcases lt_or_ge β (t₀ : Ordinal.{0}) with hl | hg
    · exact hpre₀ β hl
    · exact hsc β hg hlt
  have htr0 : Function.update (Function.update (fun (_ : Fin 9) (_ : ℕ) ↦ false) 0 ux) 4 ux =
      parTracks ux (unaryTape 0) (unaryTape 0) (unaryTape 0)
        ux (unaryTape 0) (unaryTape 0) (unaryTape 0) := by
    ext t i; fin_cases t <;> simp [parTracks, simTracks_apply, unaryTape_zero]
  rw [htr0] at hMc
  have hd1 : Distinct4 (0 : Fin 9) 1 2 3 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hd2 : Distinct4 (4 : Fin 9) 5 6 7 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hhalt_at : ∀ {δ : Ordinal.{0}} {tr : Fin 9 → ℕ → Bool} {fl : Fin 1 → Bool},
      (∀ β < δ, (T.toITTM3.evalConfig ux β).state ≠ .halt) →
      T.Matches ux δ .doHalt tr fl → tr 8 = unaryTape 0 → T.toITTM3.Halts ux :=
    fun hpre hM h8 ↦ (firstHaltsAt_of_tcm_halt T ux hpre hM rfl h8).1
  cases h1 : activeInit? M₁ with
  | none =>
    simp only [h1] at hMc
    exact iff_of_true (hhalt_at hpre₁ hMc (by simp [parTracks, simTracks_apply, unaryTape_zero]))
      (Or.inl ⟨0, by simp [activeInit?_none h1]⟩)
  | some qa₁ =>
    cases h2 : activeInit? M₂ with
    | none =>
      simp only [h1, h2] at hMc
      exact iff_of_true (hhalt_at hpre₁ hMc
        (by simp [parTracks, simTracks_apply, unaryTape_zero]))
        (Or.inr ⟨0, by simp [activeInit?_none h2]⟩)
    | some qa₂ =>
      have hi1 := activeInit?_some h1; have hi2 := activeInit?_some h2
      simp only [h1, h2] at hMc
      let c1 (γ : Ordinal.{0}) := M₁.evalConfig ux γ
      let c2 (γ : Ordinal.{0}) := M₂.evalConfig ux γ
      let trOf (γ : Ordinal.{0}) := parTracks (c1 γ).inputTape (c1 γ).scratchTape
        (c1 γ).outputTape (unaryTape (c1 γ).head) (c2 γ).inputTape (c2 γ).scratchTape
        (c2 γ).outputTape (unaryTape (c2 γ).head)
      let ParReady (γ a : Ordinal.{0}) : Prop :=
        ∃ q1 q2, (c1 γ).state = q1.toState ∧ (c2 γ).state = q2.toState ∧
          T.Matches ux a (.sim1 (.readIn q1) q2) (trOf γ) (fun _ ↦ false)
      let ParConst (β : Ordinal.{0}) : Prop :=
        (T.toITTM3.evalConfig ux β).inputTape = tcmWallTape ∧
        (T.toITTM3.evalConfig ux β).outputTape = unaryTape 0 ∧
        (T.toITTM3.evalConfig ux β).scratchTape 0 = false ∧
        (∀ p, (T.toITTM3.evalConfig ux β).scratchTape (1 + 1 + 9 * p + 8) = false)
      let cell (β : Ordinal.{0}) (t : Fin 9) (p : ℕ) : Bool :=
        (T.toITTM3.evalConfig ux β).scratchTape (1 + 1 + 9 * p + t.val)
      let ParBracket (γ β : Ordinal.{0}) : Prop := ∀ p,
        (cell β 0 p = (c1 γ).inputTape p ∨ cell β 0 p = (c1 (γ + 1)).inputTape p) ∧
        (cell β 1 p = (c1 γ).scratchTape p ∨ cell β 1 p = (c1 (γ + 1)).scratchTape p) ∧
        (cell β 2 p = (c1 γ).outputTape p ∨ cell β 2 p = (c1 (γ + 1)).outputTape p) ∧
        (cell β 4 p = (c2 γ).inputTape p ∨ cell β 4 p = (c2 (γ + 1)).inputTape p) ∧
        (cell β 5 p = (c2 γ).scratchTape p ∨ cell β 5 p = (c2 (γ + 1)).scratchTape p) ∧
        (cell β 6 p = (c2 γ).outputTape p ∨ cell β 6 p = (c2 (γ + 1)).outputTape p)
      let ParSucc (γ a b : Ordinal.{0}) : Prop :=
        (∃ βf, a ≤ βf ∧ βf < b ∧ (T.toITTM3.evalConfig ux βf).scratchTape 1 = true) ∧
        (∀ β, a ≤ β → β < b → ParConst β) ∧
        (∀ β, a ≤ β → β < b → ParBracket γ β)
      let ParLim (L a b : Ordinal.{0}) : Prop :=
        (∀ β, a ≤ β → β < b → ParConst β) ∧
        (∀ β, a ≤ β → β < b → ∀ p,
          cell β 0 p = (c1 L).inputTape p ∧ cell β 1 p = (c1 L).scratchTape p ∧
          cell β 2 p = (c1 L).outputTape p ∧ cell β 4 p = (c2 L).inputTape p ∧
          cell β 5 p = (c2 L).scratchTape p ∧ cell β 6 p = (c2 L).outputTape p)
      have hStep1 : ∀ γ a q1 q2, (c1 γ).state = q1.toState → (c2 γ).state = q2.toState →
          T.Matches ux a (.sim1 (.readIn q1) q2) (trOf γ) (fun _ ↦ false) →
          ∃ k1 : ℕ, 0 < k1 ∧
            T.Matches ux (a + (k1 : Ordinal.{0}))
              (match (c1 (γ + 1)).state with
                | .halt => .doHalt | .limit => .sim2 .limit (.readIn q2)
                | .work i => .sim2 (.work i) (.readIn q2))
              (parTracks (c1 (γ + 1)).inputTape (c1 (γ + 1)).scratchTape (c1 (γ + 1)).outputTape
                (match (c1 (γ + 1)).state with
                  | .halt => unaryTape (c1 γ).head | .limit => unaryTape (c1 (γ + 1)).head
                  | .work _ => unaryTape (c1 (γ + 1)).head)
                (c2 γ).inputTape (c2 γ).scratchTape (c2 γ).outputTape (unaryTape (c2 γ).head))
              (fun _ ↦ false) ∧
            ∀ β, a ≤ β → β < a + (k1 : Ordinal.{0}) →
              (T.toITTM3.evalConfig ux β).state ≠ .halt ∧ ParConst β ∧ ParBracket γ β :=
        fun γ a q1 q2 hq1 _ hM ↦ by
        obtain ⟨k1, hk1, hM1, hS1⟩ := simStep_run T ux M₁ hd1 (fun u ↦ .sim1 u q2)
          (fun q1' ↦ .sim2 q1' (.readIn q2)) .doHalt (fun _ ↦ rfl) hM
        have hcfg : c1 (γ + 1) = M₁.step ⟨q1.toState, (c1 γ).head, (c1 γ).inputTape,
            (c1 γ).scratchTape, (c1 γ).outputTape⟩ := by
          dsimp only [c1]; rw [ITTM3.evalConfig_add_one]; congr 1
          exact ITTM3Config.ext hq1 rfl rfl rfl rfl
        rw [← hcfg] at hM1 hS1
        refine ⟨k1, hk1, hM1, fun β hlo hhi ↦ let g := hS1 β hlo hhi
          ⟨g.ne_halt, ⟨g.wall, g.out0, g.scr0, fun p ↦ by
            simpa [simTracks_apply] using
              g.bg_ok 8 (by decide) (by decide) (by decide) (by decide) p⟩,
           fun p ↦ ⟨g.tIn_ok p, g.tScr_ok p, g.tOut_ok p,
            Or.inl (by
              simpa [cell, simTracks_apply] using
                g.bg_ok 4 (by decide) (by decide) (by decide) (by decide) p),
            Or.inl (by
              simpa [cell, simTracks_apply] using
                g.bg_ok 5 (by decide) (by decide) (by decide) (by decide) p),
            Or.inl (by
              simpa [cell, simTracks_apply] using
                g.bg_ok 6 (by decide) (by decide) (by decide) (by decide) p)⟩⟩⟩
      have hStep2 : ∀ γ a1 q1' q2, (c2 γ).state = q2.toState →
          T.Matches ux a1 (.sim2 q1' (.readIn q2))
            (parTracks (c1 (γ + 1)).inputTape (c1 (γ + 1)).scratchTape (c1 (γ + 1)).outputTape
              (unaryTape (c1 (γ + 1)).head) (c2 γ).inputTape (c2 γ).scratchTape
              (c2 γ).outputTape (unaryTape (c2 γ).head)) (fun _ ↦ false) →
          ∃ k2 : ℕ, 0 < k2 ∧
            T.Matches ux (a1 + (k2 : Ordinal.{0}))
              (match (c2 (γ + 1)).state with
                | .halt => .doHalt | .limit => .flashBoth q1' .limit
                | .work i => .flashBoth q1' (.work i))
              (parTracks (c1 (γ + 1)).inputTape (c1 (γ + 1)).scratchTape (c1 (γ + 1)).outputTape
                (unaryTape (c1 (γ + 1)).head) (c2 (γ + 1)).inputTape (c2 (γ + 1)).scratchTape
                (c2 (γ + 1)).outputTape
                (match (c2 (γ + 1)).state with
                  | .halt => unaryTape (c2 γ).head | .limit => unaryTape (c2 (γ + 1)).head
                  | .work _ => unaryTape (c2 (γ + 1)).head))
              (fun _ ↦ false) ∧
            ∀ β, a1 ≤ β → β < a1 + (k2 : Ordinal.{0}) →
              (T.toITTM3.evalConfig ux β).state ≠ .halt ∧ ParConst β ∧ ParBracket γ β :=
        fun γ a1 q1' q2 hq2 hM1 ↦ by
        rw [parTracks_swap] at hM1
        obtain ⟨k2, hk2, hM2, hS2⟩ := simStep_run T ux M₂ hd2 (fun u ↦ .sim2 q1' u)
          (fun q2' ↦ .flashBoth q1' q2') .doHalt (fun _ ↦ rfl) hM1
        have hcfg : c2 (γ + 1) = M₂.step ⟨q2.toState, (c2 γ).head, (c2 γ).inputTape,
            (c2 γ).scratchTape, (c2 γ).outputTape⟩ := by
          dsimp only [c2]; rw [ITTM3.evalConfig_add_one]; congr 1
          exact ITTM3Config.ext hq2 rfl rfl rfl rfl
        rw [← hcfg, ← parTracks_swap] at hM2; rw [← hcfg] at hS2
        refine ⟨k2, hk2, hM2, fun β hlo hhi ↦ let g := hS2 β hlo hhi
          ⟨g.ne_halt, ⟨g.wall, g.out0, g.scr0, fun p ↦ by
            simpa [simTracks_apply] using
              g.bg_ok 8 (by decide) (by decide) (by decide) (by decide) p⟩,
           fun p ↦ ⟨Or.inr (by
              simpa [cell, simTracks_apply] using
                g.bg_ok 0 (by decide) (by decide) (by decide) (by decide) p),
            Or.inr (by
              simpa [cell, simTracks_apply] using
                g.bg_ok 1 (by decide) (by decide) (by decide) (by decide) p),
            Or.inr (by
              simpa [cell, simTracks_apply] using
                g.bg_ok 2 (by decide) (by decide) (by decide) (by decide) p),
            g.tIn_ok p, g.tScr_ok p, g.tOut_ok p⟩⟩⟩
      obtain ⟨τ, hmono, hτ0, hClock⟩ := simClock_run T ux α₀
        (fun γ ↦ (c1 γ).state ≠ .halt ∧ (c2 γ).state ≠ .halt) ParReady ParSucc ParLim
        (fun _ ↦ ⟨qa₁, qa₂, by simp [c1, hi1], by simp [c2, hi2],
          by simpa [trOf, c1, c2] using hMc⟩)
        (fun γ a _ hA1 ⟨q1, q2, hq1, hq2, hM⟩ ↦ by
          obtain ⟨k1, hk1, hM1, hS1⟩ := hStep1 γ a q1 q2 hq1 hq2 hM
          obtain ⟨q1', hq1'⟩ := active_of_state_ne_halt hA1.1
          obtain ⟨q2', hq2'⟩ := active_of_state_ne_halt hA1.2
          rw [hq1'] at hM1
          have hm1 : (match (motive := ITTMState C₁ → ParOrTCMState C₁ C₂) q1'.toState with
              | .halt => .doHalt | .limit => .sim2 .limit (.readIn q2)
              | .work i => .sim2 (.work i) (.readIn q2)) = .sim2 q1' (.readIn q2) := by
            cases q1' <;> rfl
          have hh1 : (match (motive := ITTMState C₁ → ℕ → Bool) q1'.toState with
              | .halt => unaryTape (c1 γ).head | .limit => unaryTape (c1 (γ + 1)).head
              | .work _ => unaryTape (c1 (γ + 1)).head) =
              unaryTape (c1 (γ + 1)).head := by cases q1' <;> rfl
          rw [hm1, hh1] at hM1
          obtain ⟨k2, hk2, hM2, hS2⟩ := hStep2 γ _ q1' q2 hq2 hM1
          rw [hq2'] at hM2
          have hm2 : (match (motive := ITTMState C₂ → ParOrTCMState C₁ C₂) q2'.toState with
              | .halt => .doHalt | .limit => .flashBoth q1' .limit
              | .work i => .flashBoth q1' (.work i)) = .flashBoth q1' q2' := by cases q2' <;> rfl
          have hh2 : (match (motive := ITTMState C₂ → ℕ → Bool) q2'.toState with
              | .halt => unaryTape (c2 γ).head | .limit => unaryTape (c2 (γ + 1)).head
              | .work _ => unaryTape (c2 (γ + 1)).head) =
              unaryTape (c2 (γ + 1)).head := by cases q2' <;> rfl
          rw [hm2, hh2] at hM2
          obtain ⟨k3, hk3, hM3, ⟨βf, hβf1, hβf2, hβf3⟩, hS3⟩ :=
            T.step_flashFlag ux hM2 rfl
          rw [show Function.update (fun _ : Fin 1 ↦ false) 0 false = fun _ ↦ false by
            ext j; fin_cases j; rfl] at hM3
          have hadd : a + ((k1 + k2 + k3 : ℕ) : Ordinal.{0}) =
              a + (k1 : Ordinal.{0}) + (k2 : Ordinal.{0}) + (k3 : Ordinal.{0}) := by
            simp only [Nat.cast_add, add_assoc]
          have hseg : ∀ β, a ≤ β → β < a + ((k1 + k2 + k3 : ℕ) : Ordinal.{0}) →
              (T.toITTM3.evalConfig ux β).state ≠ .halt ∧ ParConst β ∧ ParBracket γ β :=
            fun β hlo hhi ↦ by
            rw [hadd] at hhi
            rcases lt_or_ge β (a + (k1 : Ordinal.{0})) with hl1 | hg1
            · exact hS1 β hlo hl1
            · rcases lt_or_ge β (a + (k1 : Ordinal.{0}) + (k2 : Ordinal.{0})) with hl2 | hg2
              · exact hS2 β hg1 hl2
              · obtain ⟨hn, hw, ho, hscr⟩ := hS3 β hg2 hhi
                have hc : ∀ (t : Fin 9) p, cell β t p = trOf (γ + 1) t p := fun t p ↦ by
                  dsimp only [cell]; rw [hscr _ (by omega), tcmEncodedTape_track]
                exact ⟨hn, ⟨hw, ho, by rw [hscr 0 (by omega), tcmEncodedTape_zero],
                  fun p ↦ hc 8 p⟩, fun p ↦
                  ⟨Or.inr (hc 0 p), Or.inr (hc 1 p), Or.inr (hc 2 p),
                   Or.inr (hc 4 p), Or.inr (hc 5 p), Or.inr (hc 6 p)⟩⟩
          exact ⟨k1 + k2 + k3, by omega, ⟨q1', q2', hq1', hq2', by rwa [hadd]⟩,
            fun β h1 h2 ↦ (hseg β h1 h2).1,
            ⟨⟨βf, (le_self_add.trans le_self_add).trans hβf1, by rw [hadd]; exact hβf2,
              hβf3⟩, fun β h1 h2 ↦ (hseg β h1 h2).2.1,
             fun β h1 h2 ↦ (hseg β h1 h2).2.2⟩⟩)
        (fun L hL τ hmo _ _ _ hIH hLP ↦ by
          let S := ⨆ x : Set.Iio L, τ x.1
          have hSL : Order.IsSuccLimit S :=
            isSuccLimit_iSup_Iio hL τ (fun γ _ ↦ hmo (Order.lt_succ γ))
          have hτ0S : τ 0 < S := calc τ 0 < τ (0 + 1) := hmo (Order.lt_succ 0)
            _ = τ 1 := by rw [zero_add]
            _ ≤ S := Ordinal.le_iSup (fun x : Set.Iio L ↦ τ x.1)
              ⟨1, by simpa using hL.succ_lt hL.bot_lt⟩
          have hconst : ∀ δ, τ 0 ≤ δ → δ < S → ParConst δ := fun δ hlo hhi ↦
            forall_of_bracket hmo
              (fun γ hγ1 d h1 h2 ↦ (hIH γ ((Order.lt_succ γ).trans hγ1)).2.2.1 d h1 h2)
              (fun μ hμ hμL d h1 h2 ↦ (hLP μ hμ hμL).1 d h1 h2) hlo hhi
          let scrL := (T.toITTM3.evalConfig ux S).scratchTape
          have hscr0 : scrL 0 = false :=
            T.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq ux hSL 0
              ⟨τ 0, hτ0S, fun d h1 h2 ↦ (hconst d h1 h2).2.2.1⟩
          let flL : Fin 1 → Bool := fun j ↦ scrL (1 + j.val)
          let trL : Fin 9 → ℕ → Bool := fun t p ↦ scrL (1 + 1 + 9 * p + t.val)
          have hS_cfg : T.toITTM3.evalConfig ux S =
              ⟨.limit, 0, tcmWallTape, tcmEncodedTape trL flL, unaryTape 0⟩ :=
            ITTM3Config.ext (T.toITTM3.evalConfig_state_of_isSuccLimit ux hSL)
              (T.toITTM3.evalConfig_head_of_isSuccLimit ux hSL)
              (funext fun p ↦
                T.toITTM3.evalConfig_inputTape_of_isSuccLimit_of_eventually_eq ux hSL p
                  ⟨τ 0, hτ0S, fun d h1 h2 ↦ congrFun (hconst d h1 h2).1 p⟩)
              (eq_tcmEncodedTape_of_zero_false scrL hscr0)
              (funext fun p ↦
                T.toITTM3.evalConfig_outputTape_of_isSuccLimit_of_eventually_eq ux hSL p
                  ⟨τ 0, hτ0S, fun d h1 h2 ↦ congrFun (hconst d h1 h2).2.1 p⟩)
          have hflL_m : flL 0 = true := by
            have : Nonempty (Set.Iio S) := ⟨⟨0, hSL.bot_lt⟩⟩
            change (T.toITTM3.evalConfig ux S).scratchTape 1 = true
            rw [T.toITTM3.evalConfig_scratchTape_of_isSuccLimit ux hSL,
              bool_limsup_atTop_eq_true_iff]
            rintro ⟨b, hb⟩; obtain ⟨⟨γ, hγL⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp hb
            have hγ1 : γ + 1 < L := by simpa only [Order.succ_eq_add_one] using hL.succ_lt hγL
            obtain ⟨βf, h1, h2, h3⟩ := (hIH γ hγL).2.1
            exact ⟨⟨βf, h2.trans_le
              (Ordinal.le_iSup (fun x : Set.Iio L ↦ τ x.1) ⟨γ + 1, hγ1⟩)⟩,
              hlt.le.trans h1, h3⟩
          have htrL8 : trL 8 = fun _ ↦ false := funext fun p ↦
            T.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq ux hSL
              (1 + 1 + 9 * p + 8) ⟨τ 0, hτ0S, fun d h1 h2 ↦ (hconst d h1 h2).2.2.2 p⟩
          have hmkTr : ∀ (t : Fin 9) (tp : Ordinal.{0} → ℕ → Bool),
              (∀ p, tp L p = Filter.limsup (fun x : Set.Iio L ↦ tp x.1 p) Filter.atTop) →
              (∀ γ < L, ∀ p, trOf γ t p = tp γ p) →
              (∀ γ < L, ∀ d, τ γ ≤ d → d < τ (γ + 1) → ∀ p,
                cell d t p = tp γ p ∨ cell d t p = tp (γ + 1) p) →
              (∀ μ < L, Order.IsSuccLimit μ → ∀ d,
                (⨆ a : Set.Iio μ, τ a.1) ≤ d → d < τ μ →
                ∀ p, cell d t p = tp μ p) →
              trL t = tp L := fun t tp hLimEq hAt hS' hL' ↦ funext fun p ↦ by
            rw [hLimEq p]
            exact track_limsup_eq_of_bracket T ux hL hmo t tp p
              (fun γ hγ ↦ let ⟨_, _, _, _, hM⟩ := (hIH γ hγ).1
                by rw [hM.scratchTape_eq, tcmEncodedTape_track, hAt γ hγ p])
              (fun γ hγ d h1 h2 ↦ hS' γ hγ d h1 h2 p)
              (fun μ hμ hμL d h1 h2 ↦ hL' μ hμ hμL d h1 h2 p)
          have htrL0 := hmkTr 0 (fun γ ↦ (c1 γ).inputTape)
            (M₁.evalConfig_inputTape_of_isSuccLimit ux hL) (fun _ _ _ ↦ rfl)
            (fun γ hγ d h1 h2 p ↦ ((hIH γ hγ).2.2.2 d h1 h2 p).1)
            (fun μ hμ hμL d h1 h2 p ↦ ((hLP μ hμ hμL).2 d h1 h2 p).1)
          have htrL1 := hmkTr 1 (fun γ ↦ (c1 γ).scratchTape)
            (M₁.evalConfig_scratchTape_of_isSuccLimit ux hL) (fun _ _ _ ↦ rfl)
            (fun γ hγ d h1 h2 p ↦ ((hIH γ hγ).2.2.2 d h1 h2 p).2.1)
            (fun μ hμ hμL d h1 h2 p ↦ ((hLP μ hμ hμL).2 d h1 h2 p).2.1)
          have htrL2 := hmkTr 2 (fun γ ↦ (c1 γ).outputTape)
            (M₁.evalConfig_outputTape_of_isSuccLimit ux hL) (fun _ _ _ ↦ rfl)
            (fun γ hγ d h1 h2 p ↦ ((hIH γ hγ).2.2.2 d h1 h2 p).2.2.1)
            (fun μ hμ hμL d h1 h2 p ↦ ((hLP μ hμ hμL).2 d h1 h2 p).2.2.1)
          have htrL4 := hmkTr 4 (fun γ ↦ (c2 γ).inputTape)
            (M₂.evalConfig_inputTape_of_isSuccLimit ux hL) (fun _ _ _ ↦ rfl)
            (fun γ hγ d h1 h2 p ↦ ((hIH γ hγ).2.2.2 d h1 h2 p).2.2.2.1)
            (fun μ hμ hμL d h1 h2 p ↦ ((hLP μ hμ hμL).2 d h1 h2 p).2.2.2.1)
          have htrL5 := hmkTr 5 (fun γ ↦ (c2 γ).scratchTape)
            (M₂.evalConfig_scratchTape_of_isSuccLimit ux hL) (fun _ _ _ ↦ rfl)
            (fun γ hγ d h1 h2 p ↦ ((hIH γ hγ).2.2.2 d h1 h2 p).2.2.2.2.1)
            (fun μ hμ hμL d h1 h2 p ↦ ((hLP μ hμ hμL).2 d h1 h2 p).2.2.2.2.1)
          have htrL6 := hmkTr 6 (fun γ ↦ (c2 γ).outputTape)
            (M₂.evalConfig_outputTape_of_isSuccLimit ux hL) (fun _ _ _ ↦ rfl)
            (fun γ hγ d h1 h2 p ↦ ((hIH γ hγ).2.2.2 d h1 h2 p).2.2.2.2.2)
            (fun μ hμ hμL d h1 h2 p ↦ ((hLP μ hμ hμL).2 d h1 h2 p).2.2.2.2.2)
          obtain ⟨b, hSlt, hD2, hseg⟩ := limReset_run T ux 0
            (fun t ↦ decide (t = (3 : Fin 9) ∨ t = 7)) .limClear .limSweep
            (.sim1 (.readIn .limit) .limit) (fun _ ↦ false) rfl rfl rfl
            (fun fl hf _ ↦ by simp [T, hf]) (fun fl hf _ ↦ by simp [T, hf]) hS_cfg hflL_m
            (fun j hj ↦ absurd (Fin.ext (by omega)) hj)
          have htr_sw :
              (fun t i ↦ if decide (t = (3 : Fin 9) ∨ t = 7) then false else trL t i) =
              trOf L := by
            ext t i; fin_cases t <;>
              simp [trOf, parTracks, simTracks_apply, htrL0, htrL1, htrL2, htrL4, htrL5, htrL6,
                htrL8, c1, c2, M₁.evalConfig_head_of_isSuccLimit ux hL,
                M₂.evalConfig_head_of_isSuccLimit ux hL, unaryTape_zero]
          rw [htr_sw] at hD2
          exact ⟨b, hSlt, ⟨.limit, .limit, M₁.evalConfig_state_of_isSuccLimit ux hL,
              M₂.evalConfig_state_of_isSuccLimit ux hL, hD2⟩,
            fun β h1 h2 ↦ (hseg β h1 h2).1,
            ⟨fun β h1 h2 ↦ let g := hseg β h1 h2
              ⟨g.2.1, g.2.2.1, g.2.2.2.1,
                fun p ↦ (g.2.2.2.2.2 8 rfl p).trans (congrFun htrL8 p)⟩,
             fun β h1 h2 p ↦ let g := (hseg β h1 h2).2.2.2.2.2
              ⟨(g 0 rfl p).trans (congrFun htrL0 p), (g 1 rfl p).trans (congrFun htrL1 p),
               (g 2 rfl p).trans (congrFun htrL2 p), (g 4 rfl p).trans (congrFun htrL4 p),
               (g 5 rfl p).trans (congrFun htrL5 p), (g 6 rfl p).trans (congrFun htrL6 p)⟩⟩⟩)
      refine ⟨fun hH ↦ ?_, fun hOr ↦ ?_⟩
      · by_contra hNeither; push Not at hNeither
        have hA : ∀ γ, (c1 γ).state ≠ .halt ∧ (c2 γ).state ≠ .halt := fun γ ↦
          ⟨fun h ↦ hNeither.1 ⟨γ, h⟩, fun h ↦ hNeither.2 ⟨γ, h⟩⟩
        obtain ⟨β, hβ⟩ := hH
        rcases lt_or_ge β α₀ with hl | hg
        · exact hpre₁ β hl hβ
        · exact (hClock (β + 1) (fun γ _ ↦ hA γ)).2 β hg
            ((Order.lt_succ β).trans_le (hmono.id_le (β + 1))) hβ
      · have hex : ∃ α : Ordinal.{0}, (c1 α).state = .halt ∨ (c2 α).state = .halt :=
          hOr.elim (fun ⟨α, h⟩ ↦ ⟨α, Or.inl h⟩) (fun ⟨α, h⟩ ↦ ⟨α, Or.inr h⟩)
        obtain ⟨α, hα, hmin⟩ := ordinal_exists_first_iff.mpr hex
        induction α using Ordinal.limitRecOn with
        | zero =>
          rcases hα with h | h
          · dsimp only [c1] at h; rw [ITTM3.evalConfig_zero, ITTM3.initConfig_state, hi1] at h
            exact absurd h (ITTMActiveState.toState_ne_halt qa₁)
          · dsimp only [c2] at h; rw [ITTM3.evalConfig_zero, ITTM3.initConfig_state, hi2] at h
            exact absurd h (ITTMActiveState.toState_ne_halt qa₂)
        | add_one γ _ =>
          have hpreA : ∀ δ ≤ γ, (c1 δ).state ≠ .halt ∧ (c2 δ).state ≠ .halt :=
            fun δ hδ ↦ by
            have h := hmin δ (Order.lt_add_one_iff.mpr hδ); push Not at h; exact h
          obtain ⟨⟨q1, q2, hq1, hq2, hM⟩, hNH⟩ := hClock γ hpreA
          obtain ⟨k1, _, hM1, hS1⟩ := hStep1 γ (τ γ) q1 q2 hq1 hq2 hM
          have hpreT1 : ∀ β < τ γ + (k1 : Ordinal.{0}),
              (T.toITTM3.evalConfig ux β).state ≠ .halt := fun β hlt ↦ by
            rcases lt_or_ge β α₀ with h | h
            · exact hpre₁ β h
            · rcases lt_or_ge β (τ γ) with h' | h'
              · exact hNH β h h'
              · exact (hS1 β h' hlt).1
          by_cases hc1 : (c1 (γ + 1)).state = .halt
          · rw [hc1] at hM1
            exact hhalt_at hpreT1 hM1 (by simp [parTracks, simTracks_apply, unaryTape_zero])
          · have hc2 : (c2 (γ + 1)).state = .halt := hα.resolve_left hc1
            obtain ⟨q1', hq1'⟩ := active_of_state_ne_halt hc1; rw [hq1'] at hM1
            have hm1 :
                (match (motive := ITTMState C₁ → ParOrTCMState C₁ C₂) q1'.toState with
                  | .halt => .doHalt | .limit => .sim2 .limit (.readIn q2)
                  | .work i => .sim2 (.work i) (.readIn q2)) = .sim2 q1' (.readIn q2) := by
              cases q1' <;> rfl
            have hh1 : (match (motive := ITTMState C₁ → ℕ → Bool) q1'.toState with
                | .halt => unaryTape (c1 γ).head | .limit => unaryTape (c1 (γ + 1)).head
                | .work _ => unaryTape (c1 (γ + 1)).head) =
                unaryTape (c1 (γ + 1)).head := by cases q1' <;> rfl
            rw [hm1, hh1] at hM1
            obtain ⟨k2, _, hM2, hS2⟩ := hStep2 γ _ q1' q2 hq2 hM1
            rw [hc2] at hM2
            refine hhalt_at (fun β hlt ↦ ?_) hM2
              (by simp [parTracks, simTracks_apply, unaryTape_zero])
            rcases lt_or_ge β (τ γ + (k1 : Ordinal.{0})) with h | h
            · exact hpreT1 β h
            · exact (hS2 β h hlt).1
        | limit L hL _ =>
          rcases hα with h | h
          · rw [M₁.evalConfig_state_of_isSuccLimit ux hL] at h; cases h
          · rw [M₂.evalConfig_state_of_isSuccLimit ux hL] at h; cases h

end ParallelDisjunction

section CantorPairingComposition

/-- $5$-register valuation helper mapping `(a, b, c, d, e)` onto `Fin 5 → ℕ`. -/
private def vec5 (a b c d e : ℕ) : Fin 5 → ℕ
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

/-- $5$-register program computing Cantor pairing `Nat.pair a b` into register `2` from initial
registers `vec5 a b 0 0 0`. -/
def pairRegProg : RegProg 5 :=
  .seq (.whileDec 0 (.dec 1 (.inc 3) (.inc 4)))
    (.seq
      (.dec 1
        (.seq (.inc 0) (.seq (.whileDec 1 (.inc 0)) (.whileDec 3 (.seq (.inc 0) (.inc 2)))))
        (.seq (.whileDec 3 (.seq (.inc 0) (.seq (.inc 2) (.inc 2))))
          (.whileDec 4 (.seq (.inc 0) (.inc 2)))))
      (.seq (.whileDec 0 (.seq (.inc 1) (.inc 3)))
        (.whileDec 1 (.seq (.whileDec 3 (.seq (.inc 2) (.inc 4))) (.whileDec 4 (.inc 3))))))

/-- Definitional equality for `pairRegProg`. -/
lemma pairRegProg_def :
    pairRegProg =
      .seq (.whileDec 0 (.dec 1 (.inc 3) (.inc 4)))
        (.seq
          (.dec 1
            (.seq (.inc 0) (.seq (.whileDec 1 (.inc 0)) (.whileDec 3 (.seq (.inc 0) (.inc 2)))))
            (.seq (.whileDec 3 (.seq (.inc 0) (.seq (.inc 2) (.inc 2))))
              (.whileDec 4 (.seq (.inc 0) (.inc 2)))))
          (.seq (.whileDec 0 (.seq (.inc 1) (.inc 3)))
            (.whileDec 1
              (.seq (.whileDec 3 (.seq (.inc 2) (.inc 4))) (.whileDec 4 (.inc 3)))))) := rfl

private lemma eval_whileInc1 {src d : Fin 5} (hne : src ≠ d) :
    ∀ (k : ℕ) (r : Fin 5 → ℕ), r src = k →
      (RegProg.whileDec src (.inc d)).Eval r
        (Function.update (Function.update r src 0) d (r d + k))
  | 0, r, hr => by
    convert RegProg.Eval.whileZero (.inc d) hr using 1
    ext j; by_cases h1 : j = d
    · subst h1; simp
    · by_cases h2 : j = src <;> [ (subst h2; simp [h1, hr]); simp [h1, h2] ]
  | k + 1, r, hr => by
    let r1 := Function.update (Function.update r src k) d (r d + 1)
    refine RegProg.Eval.whilePos (regs₂ := r1) hr
      (by simp [r1, Function.update_of_ne hne.symm]) ?_
    convert eval_whileInc1 hne k r1 (by simp [r1, hne]) using 1
    ext j; by_cases h1 : j = d
    · subst h1; simp [r1]; omega
    · by_cases h2 : j = src <;> [ (subst h2; simp [r1, h1]); simp [r1, h1, h2] ]

private lemma eval_whileInc2 {src d1 d2 : Fin 5} (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) :
    ∀ (k : ℕ) (r : Fin 5 → ℕ), r src = k →
      (RegProg.whileDec src (.seq (.inc d1) (.inc d2))).Eval r
        (Function.update (Function.update (Function.update r src 0) d1 (r d1 + k)) d2 (r d2 + k))
  | 0, r, hr => by
    convert RegProg.Eval.whileZero (.seq (.inc d1) (.inc d2)) hr using 1
    ext j; by_cases ha : j = d2
    · subst ha; simp
    · by_cases hb : j = d1
      · subst hb; simp [ha]
      · by_cases hc : j = src <;> [ (subst hc; simp [ha, hb, hr]); simp [ha, hb, hc] ]
  | k + 1, r, hr => by
    let r1 := Function.update (Function.update r src k) d1 (r d1 + 1)
    let r2 := Function.update r1 d2 (r d2 + 1)
    refine RegProg.Eval.whilePos (regs₂ := r2) hr
      (RegProg.Eval.seq (regs₂ := r1) (by simp [r1, Function.update_of_ne h1.symm])
        (by simp [r2, r1, Function.update_of_ne h12.symm, Function.update_of_ne h2.symm])) ?_
    convert eval_whileInc2 h1 h2 h12 k r2 (by simp [r2, r1, h1, h2]) using 1
    ext j; by_cases ha : j = d2
    · subst ha; simp [r2]; omega
    · by_cases hb : j = d1
      · subst hb; simp [r2, r1, ha]; omega
      · by_cases hc : j = src <;> [ (subst hc; simp [r2, r1, ha, hb]); simp [r2, r1, ha, hb, hc] ]

private lemma eval_whileInc12 {src d1 d2 : Fin 5} (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) :
    ∀ (k : ℕ) (r : Fin 5 → ℕ), r src = k →
      (RegProg.whileDec src (.seq (.inc d1) (.seq (.inc d2) (.inc d2)))).Eval r
        (Function.update (Function.update (Function.update r src 0) d1 (r d1 + k)) d2
          (r d2 + 2 * k))
  | 0, r, hr => by
    convert RegProg.Eval.whileZero (.seq (.inc d1) (.seq (.inc d2) (.inc d2))) hr using 1
    ext j; by_cases ha : j = d2
    · subst ha; simp
    · by_cases hb : j = d1
      · subst hb; simp [ha]
      · by_cases hc : j = src <;> [ (subst hc; simp [ha, hb, hr]); simp [ha, hb, hc] ]
  | k + 1, r, hr => by
    let r1 := Function.update (Function.update r src k) d1 (r d1 + 1)
    let r2 := Function.update r1 d2 (r d2 + 1)
    let r3 := Function.update r2 d2 (r d2 + 2)
    refine RegProg.Eval.whilePos (regs₂ := r3) hr
      (RegProg.Eval.seq (regs₂ := r1) (by simp [r1, Function.update_of_ne h1.symm])
        (RegProg.Eval.seq (regs₂ := r2)
          (by simp [r2, r1, Function.update_of_ne h12.symm, Function.update_of_ne h2.symm])
          (by simp [r3, r2, Nat.add_assoc]))) ?_
    convert eval_whileInc12 h1 h2 h12 k r3 (by simp [r3, r2, r1, h1, h2]) using 1
    ext j; by_cases ha : j = d2
    · subst ha; simp [r3]; omega
    · by_cases hb : j = d1
      · subst hb; simp [r3, r2, r1, ha]; omega
      · by_cases hc : j = src <;>
          [ (subst hc; simp [r3, r2, r1, ha, hb]); simp [r3, r2, r1, ha, hb, hc] ]

private lemma eval_splitDiff : ∀ (a b m d : ℕ),
    (RegProg.whileDec (K := 5) 0 (.dec 1 (.inc 3) (.inc 4))).Eval (vec5 a b 0 m d)
      (vec5 0 (b - a) 0 (m + min a b) (d + (a - b)))
  | 0, b, m, d => by
    simpa [Nat.sub_zero, Nat.min_eq_left (Nat.zero_le b)] using
      RegProg.Eval.whileZero (r := (0 : Fin 5)) (.dec 1 (.inc 3) (.inc 4))
        (regs := vec5 0 b 0 m d) rfl
  | a + 1, 0, m, d => by
    have hstep : (RegProg.dec (K := 5) 1 (.inc 3) (.inc 4)).Eval (vec5 a 0 0 m d)
        (vec5 a 0 0 m (d + 1)) := RegProg.Eval.decZero (.inc 3) rfl (by
      convert RegProg.Eval.inc (K := 5) 4 (vec5 a 0 0 m d) using 1; ext j; fin_cases j <;> rfl)
    refine RegProg.Eval.whilePos (v := a) (regs₂ := vec5 a 0 0 m (d + 1)) rfl ?_ ?_
    · convert hstep using 2; ext j; fin_cases j <;> rfl
    · convert eval_splitDiff a 0 m (d + 1) using 1; ext j; fin_cases j <;> simp [vec5]; omega
  | a + 1, b + 1, m, d => by
    have hstep : (RegProg.dec (K := 5) 1 (.inc 3) (.inc 4)).Eval (vec5 a (b + 1) 0 m d)
        (vec5 a b 0 (m + 1) d) := RegProg.Eval.decPos (.inc 4) (v := b) rfl (by
      convert RegProg.Eval.inc (K := 5) 3 (vec5 a b 0 m d) using 1 <;> (ext j; fin_cases j <;> rfl))
    refine RegProg.Eval.whilePos (v := a) (regs₂ := vec5 a b 0 (m + 1) d) rfl ?_ ?_
    · convert hstep using 2; ext j; fin_cases j <;> rfl
    · convert eval_splitDiff a b (m + 1) d using 1; ext j; fin_cases j <;> simp [vec5]; omega

private lemma eval_addMul : ∀ (k acc n : ℕ),
    (RegProg.whileDec (K := 5) 1
      (.seq (.whileDec 3 (.seq (.inc 2) (.inc 4))) (.whileDec 4 (.inc 3)))).Eval
      (vec5 0 k acc n 0) (vec5 0 0 (acc + k * n) n 0)
  | 0, acc, n => by
    simpa using RegProg.Eval.whileZero (r := (1 : Fin 5))
      (.seq (.whileDec 3 (.seq (.inc 2) (.inc 4))) (.whileDec 4 (.inc 3)))
      (regs := vec5 0 0 acc n 0) rfl
  | k + 1, acc, n => by
    have h1 : (RegProg.whileDec (K := 5) 3 (.seq (.inc 2) (.inc 4))).Eval
        (vec5 0 k acc n 0) (vec5 0 k (acc + n) 0 n) := by
      convert eval_whileInc2 (src := 3) (d1 := 2) (d2 := 4) (by decide) (by decide) (by decide)
        n (vec5 0 k acc n 0) rfl using 1
      ext j; fin_cases j <;> simp [vec5]
    have h2 : (RegProg.whileDec (K := 5) 4 (.inc 3)).Eval
        (vec5 0 k (acc + n) 0 n) (vec5 0 k (acc + n) n 0) := by
      convert eval_whileInc1 (src := 4) (d := 3) (by decide) n (vec5 0 k (acc + n) 0 n) rfl using 1
      ext j; fin_cases j <;> simp [vec5]
    refine RegProg.Eval.whilePos (v := k) (regs₂ := vec5 0 k (acc + n) n 0) rfl ?_ ?_
    · convert RegProg.Eval.seq h1 h2 using 2; ext j; fin_cases j <;> rfl
    · convert eval_addMul k (acc + n) n using 1
      ext j; fin_cases j <;> simp [vec5, Nat.add_mul, Nat.add_assoc, Nat.add_comm]

/-- `pairRegProg` terminates from initial registers `(a, b, 0, 0, 0)` with `Nat.pair a b` in
register `2`. -/
theorem pairRegProg_eval (a b : ℕ) :
    ∃ regs' : Fin 5 → ℕ,
      pairRegProg.Eval (fun r ↦ match r with | 0 => a | 1 => b | _ => 0) regs' ∧
      regs' 2 = Nat.pair a b := by
  have hinit : (fun r : Fin 5 ↦ match r with | 0 => a | 1 => b | _ => 0) = vec5 a b 0 0 0 := by
    ext j; fin_cases j <;> rfl
  rw [hinit]; have hsplit := eval_splitDiff a b 0 0
  let pDec : RegProg 5 := .dec 1
    (.seq (.inc 0) (.seq (.whileDec 1 (.inc 0)) (.whileDec 3 (.seq (.inc 0) (.inc 2)))))
    (.seq (.whileDec 3 (.seq (.inc 0) (.seq (.inc 2) (.inc 2))))
      (.whileDec 4 (.seq (.inc 0) (.inc 2))))
  have hsq : ∀ (n acc : ℕ),
      (RegProg.seq (.whileDec (K := 5) 0 (.seq (.inc 1) (.inc 3)))
        (.whileDec 1 (.seq (.whileDec 3 (.seq (.inc 2) (.inc 4))) (.whileDec 4 (.inc 3))))).Eval
        (vec5 n 0 acc 0 0) (vec5 0 0 (acc + n * n) n 0) := fun n acc ↦ by
    have hm : (RegProg.whileDec (K := 5) 0 (.seq (.inc 1) (.inc 3))).Eval
        (vec5 n 0 acc 0 0) (vec5 0 n acc n 0) := by
      convert eval_whileInc2 (src := 0) (d1 := 1) (d2 := 3) (by decide) (by decide) (by decide)
        n (vec5 n 0 acc 0 0) rfl using 1; ext j; fin_cases j <;> simp [vec5]
    exact RegProg.Eval.seq hm (eval_addMul n acc n)
  by_cases hab : a < b
  · have hsub : b - a = (b - a - 1) + 1 := by omega
    have hsplit' : (RegProg.whileDec (K := 5) 0 (.dec 1 (.inc 3) (.inc 4))).Eval
        (vec5 a b 0 0 0) (vec5 0 (b - a) 0 a 0) := by
      convert hsplit using 1; ext j; fin_cases j <;> simp [vec5] <;> omega
    have hinc : (RegProg.inc (K := 5) 0).Eval (vec5 0 (b - a - 1) 0 a 0)
        (vec5 1 (b - a - 1) 0 a 0) := by
      convert RegProg.Eval.inc (K := 5) 0 (vec5 0 (b - a - 1) 0 a 0) using 1
      ext j; fin_cases j <;> rfl
    have hm1 : (RegProg.whileDec (K := 5) 1 (.inc 0)).Eval
        (vec5 1 (b - a - 1) 0 a 0) (vec5 (b - a) 0 0 a 0) := by
      convert eval_whileInc1 (src := 1) (d := 0) (by decide) (b - a - 1)
        (vec5 1 (b - a - 1) 0 a 0) rfl using 1; ext j; fin_cases j <;> simp [vec5]; omega
    have hm2 : (RegProg.whileDec (K := 5) 3 (.seq (.inc 0) (.inc 2))).Eval
        (vec5 (b - a) 0 0 a 0) (vec5 b 0 a 0 0) := by
      convert eval_whileInc2 (src := 3) (d1 := 0) (d2 := 2) (by decide) (by decide) (by decide)
        a (vec5 (b - a) 0 0 a 0) rfl using 1; ext j; fin_cases j <;> simp [vec5]; omega
    have hdec : pDec.Eval (vec5 0 (b - a) 0 a 0) (vec5 b 0 a 0 0) := by
      refine RegProg.Eval.decPos _ (v := b - a - 1) hsub ?_
      convert RegProg.Eval.seq hinc (RegProg.Eval.seq hm1 hm2) using 2; ext j; fin_cases j <;> rfl
    refine ⟨vec5 0 0 (a + b * b) b 0,
      RegProg.Eval.seq hsplit' (RegProg.Eval.seq hdec (hsq b a)), ?_⟩
    simp [vec5, Nat.pair, hab, Nat.add_comm]
  · have hsplit' : (RegProg.whileDec (K := 5) 0 (.dec 1 (.inc 3) (.inc 4))).Eval
        (vec5 a b 0 0 0) (vec5 0 0 0 b (a - b)) := by
      convert hsplit using 1; ext j; fin_cases j <;> simp [vec5] <;> omega
    have hm12 : (RegProg.whileDec (K := 5) 3 (.seq (.inc 0) (.seq (.inc 2) (.inc 2)))).Eval
        (vec5 0 0 0 b (a - b)) (vec5 b 0 (2 * b) 0 (a - b)) := by
      convert eval_whileInc12 (src := 3) (d1 := 0) (d2 := 2) (by decide) (by decide) (by decide)
        b (vec5 0 0 0 b (a - b)) rfl using 1; ext j; fin_cases j <;> simp [vec5]
    have hm2 : (RegProg.whileDec (K := 5) 4 (.seq (.inc 0) (.inc 2))).Eval
        (vec5 b 0 (2 * b) 0 (a - b)) (vec5 a 0 (a + b) 0 0) := by
      convert eval_whileInc2 (src := 4) (d1 := 0) (d2 := 2) (by decide) (by decide) (by decide)
        (a - b) (vec5 b 0 (2 * b) 0 (a - b)) rfl using 1
      ext j; fin_cases j <;> simp [vec5] <;> omega
    have hdec : pDec.Eval (vec5 0 0 0 b (a - b)) (vec5 a 0 (a + b) 0 0) :=
      RegProg.Eval.decZero _ rfl (RegProg.Eval.seq hm12 hm2)
    refine ⟨vec5 0 0 (a + b + a * a) a 0,
      RegProg.Eval.seq hsplit' (RegProg.Eval.seq hdec (hsq a (a + b))), ?_⟩
    simp only [vec5, Nat.pair, hab, ↓reduceIte]; omega

/-- Bijective track map embedding the $5$ registers of `pairRegProg` onto tracks `(3, 2, 0, 1, 4)`
so register `0` (`f x`) is track `3`, register `1` (`g x`) is track `2`, and the pairing output
register `2` lands on track `0`. -/
def pairTrackMap : Fin 5 → Fin 5
  | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 4

/-- Definitional equality for `pairTrackMap`. -/
lemma pairTrackMap_def (r : Fin 5) :
    pairTrackMap r = match r with | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 4 := rfl

private lemma pairTrackMap_injective : Function.Injective pairTrackMap := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [pairTrackMap_def]

/-- Finite control states for $2$-phase Cantor-pairing composition `pairTCM M₁ M₂`. -/
inductive PairTCMState (C₁ C₂ : ℕ) : Type
  | copyRead | copyInc
  | sim1 (s : ITTMSimStepState C₁) | flash1 (q : ITTMActiveState C₁)
  | limClear1 | limSweep1 | switchTo2 | clearFor2 | enter2
  | sim2 (s : ITTMSimStepState C₂) | flash2 (q : ITTMActiveState C₂)
  | limClear2 | limSweep2 | switchToPair | clearForPair
  | pair (s : pairRegProg.State) | doHalt

/-- Finite enumeration of `PairTCMState C₁ C₂`. -/
noncomputable instance PairTCMState.instFintype (C₁ C₂ : ℕ) :
    Fintype (PairTCMState C₁ C₂) :=
  let g : PairTCMState C₁ C₂ →
      (ITTMSimStepState C₁ ⊕ ITTMActiveState C₁) ⊕
      ((ITTMSimStepState C₂ ⊕ ITTMActiveState C₂) ⊕ (pairRegProg.State ⊕ Fin 12))
    | .sim1 s => .inl (.inl s) | .flash1 q => .inl (.inr q)
    | .sim2 s => .inr (.inl (.inl s)) | .flash2 q => .inr (.inl (.inr q))
    | .pair s => .inr (.inr (.inl s)) | .copyRead => .inr (.inr (.inr 0))
    | .copyInc => .inr (.inr (.inr 1)) | .limClear1 => .inr (.inr (.inr 2))
    | .limSweep1 => .inr (.inr (.inr 3)) | .switchTo2 => .inr (.inr (.inr 4))
    | .clearFor2 => .inr (.inr (.inr 5)) | .enter2 => .inr (.inr (.inr 6))
    | .limClear2 => .inr (.inr (.inr 7)) | .limSweep2 => .inr (.inr (.inr 8))
    | .switchToPair => .inr (.inr (.inr 9)) | .clearForPair => .inr (.inr (.inr 10))
    | .doHalt => .inr (.inr (.inr 11))
  @Fintype.ofFinite _ (Finite.of_injective g (by intro a b h; cases a <;> cases b <;> simp_all [g]))

/-- `PairTCMState C₁ C₂` is always nontrivial. -/
theorem PairTCMState.nontrivial (C₁ C₂ : ℕ) : Nontrivial (PairTCMState C₁ C₂) :=
  ⟨⟨.copyRead, .doHalt, nofun⟩⟩

/-- $2$-phase Cantor-pairing Tape-Counter Machine (`N = 5` tracks, `f = 3` flags): copies input
track `0` to track `1`, simulates `M₁` on `(1, 2, 3, 4)` preserving track `0`, sweeps `(1, 2, 4)`,
simulates `M₂` on `(0, 1, 2, 4)` preserving `M₁`'s output on track `3`, sweeps `(0, 1, 4)`, runs
`pairRegProg` on `(3, 2, 0, 1, 4)`, and halts on track `0`. -/
def pairTCM {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    TCMMachine 5 3 (PairTCMState C₁ C₂) where
  init := .copyRead
  prog
    | .copyRead => .readBit 0 1 .copyInc
        (match activeInit? M₁ with | none => .switchTo2 | some q => .sim1 (.readIn q))
    | .copyInc => .inc 1 .copyRead
    | .sim1 s => ittmSimStepInstr M₁ 1 2 3 4 .sim1 .flash1 .switchTo2 s
    | .flash1 q => .flashFlag 0 (.sim1 (.readIn q))
    | .limClear1 => .setFlag 0 false .limSweep1
    | .limSweep1 => .sweepClear (fun t ↦ decide (t = (4 : Fin 5)))
    | .switchTo2 => .setFlag 1 true .clearFor2
    | .clearFor2 => .sweepClear (fun t ↦ decide (t = (1 : Fin 5) ∨ t = 2 ∨ t = 4))
    | .enter2 => .setFlag 2 true
        (match activeInit? M₂ with | none => .switchToPair | some q => .sim2 (.readIn q))
    | .sim2 s => ittmSimStepInstr M₂ 0 1 2 4 .sim2 .flash2 .switchToPair s
    | .flash2 q => .flashFlag 0 (.sim2 (.readIn q))
    | .limClear2 => .setFlag 0 false .limSweep2
    | .limSweep2 => .sweepClear (fun t ↦ decide (t = (4 : Fin 5)))
    | .switchToPair => .setFlag 1 false .clearForPair
    | .clearForPair => .sweepClear (fun t ↦ decide (t = (0 : Fin 5) ∨ t = 1 ∨ t = 4))
    | .pair s => pairRegProg.compileInstr pairTrackMap .doHalt .pair s
    | .doHalt => .halt 0
  limDispatch fl :=
    if fl 2 then
      if fl 1 then if fl 0 then .limClear2 else .sim2 (.readIn .limit)
      else RegProg.entryTarget .doHalt pairRegProg .pair
    else if fl 1 then .enter2
    else if fl 0 then .limClear1 else .sim1 (.readIn .limit)

/-- Limit-dispatch table of `pairTCM`. -/
@[simp] lemma pairTCM_limDispatch {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂)
    (fl : Fin 3 → Bool) :
    (pairTCM M₁ M₂).limDispatch fl =
      (if fl 2 then
         if fl 1 then if fl 0 then .limClear2 else .sim2 (.readIn .limit)
         else RegProg.entryTarget .doHalt pairRegProg .pair
       else if fl 1 then .enter2
       else if fl 0 then .limClear1 else .sim1 (.readIn .limit)) := rfl

/-- Compiled Cantor-pairing $3$-tape ITTM outputting `unaryTape (Nat.pair y z)` on `unaryTape x`
whenever `M₁` outputs `unaryTape y` and `M₂` outputs `unaryTape z` on `unaryTape x`. -/
noncomputable def pairITTM3 {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    ITTM3 (tcmStateCount 5 3 (PairTCMState C₁ C₂)) := (pairTCM M₁ M₂).toITTM3

/-- Definitional equality for `pairITTM3`. -/
lemma pairITTM3_def {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁) (M₂ : ITTM3 C₂) :
    pairITTM3 M₁ M₂ = (pairTCM M₁ M₂).toITTM3 := rfl

/-- `pairITTM3 M₁ M₂` computes `unaryTape (Nat.pair y z)` on `unaryTape x` whenever
`unaryTape y ∈ M₁.evalPartFun (unaryTape x)` and
`unaryTape z ∈ M₂.evalPartFun (unaryTape x)`. -/
theorem unaryTape_mem_pairITTM3_evalPartFun {C₁ C₂ : ℕ} (M₁ : ITTM3 C₁)
    (M₂ : ITTM3 C₂) {x y z : ℕ} (h₁ : unaryTape y ∈ M₁.evalPartFun (unaryTape x))
    (h₂ : unaryTape z ∈ M₂.evalPartFun (unaryTape x)) :
    unaryTape (Nat.pair y z) ∈ (pairITTM3 M₁ M₂).evalPartFun (unaryTape x) := by
  rw [ITTM3.mem_evalPartFun_iff] at h₁ h₂
  obtain ⟨α₁, hα₁, hout₁⟩ := h₁; obtain ⟨α₂, hα₂, hout₂⟩ := h₂
  let T := pairTCM M₁ M₂; let ux := unaryTape x
  let flP2 : Fin 3 → Bool := fun j ↦ decide (j = (1 : Fin 3) ∨ j = 2)
  let bg1 : Fin 5 → ℕ → Bool := Function.update (fun _ _ ↦ false) 0 ux
  let bg2 : Fin 5 → ℕ → Bool := Function.update (fun _ _ ↦ false) 3 (unaryTape y)
  have hd1 : Distinct4 (1 : Fin 5) 2 3 4 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hd2 : Distinct4 (0 : Fin 5) 1 2 4 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨t₀, _, hpre₀, hM₀⟩ := T.exists_nat_startup x
  obtain ⟨kc, _, hMc, hsc⟩ := readUnaryCopy_run T ux (src := 0) (dst := 1) (x := x) (by decide)
    rfl rfl hM₀ (by simp) (by simp [unaryTape_zero])
  have hpre₁ : ∀ β < (t₀ : Ordinal.{0}) + (kc : Ordinal.{0}),
      (T.toITTM3.evalConfig ux β).state ≠ .halt := fun β hlt ↦ by
    rcases lt_or_ge β (t₀ : Ordinal.{0}) with hl | hg
    · exact hpre₀ β hl
    · exact hsc β hg hlt
  have htr0 : Function.update (Function.update (fun (_ : Fin 5) (_ : ℕ) ↦ false) 0 ux) 1 ux =
      simTracks 1 2 3 4 bg1 ux (unaryTape 0) (unaryTape 0) (unaryTape 0) := by
    ext t i; fin_cases t <;> simp [simTracks_apply, bg1, unaryTape_zero]
  rw [htr0] at hMc
  have hphase1 : ∃ δ₁ : Ordinal.{0},
      (∀ β < δ₁, (T.toITTM3.evalConfig ux β).state ≠ .halt) ∧
      ∃ tr₁, T.Matches ux δ₁ .switchTo2 tr₁ (fun _ ↦ false) ∧
        tr₁ 0 = ux ∧ tr₁ 3 = unaryTape y := by
    cases h1 : activeInit? M₁ with
    | none =>
      have hi1 := activeInit?_none h1; simp only [h1] at hMc
      have h0 : M₁.FirstHaltsAt ux 0 := ⟨by simp [hi1], fun β hβ ↦ (not_lt_bot hβ).elim⟩
      rw [hα₁.unique h0, ITTM3.evalConfig_zero, ITTM3.initConfig_outputTape] at hout₁
      exact ⟨_, hpre₁, _, hMc, by simp [simTracks_apply, bg1],
        by rw [simTracks_out hd1, hout₁]⟩
    | some qa₁ =>
      have hi1 := activeInit?_some h1; simp only [h1] at hMc
      obtain ⟨hH, _⟩ := simPhase_run T ux M₁ ux hd1 0 .sim1 .flash1 .switchTo2 .limClear1
        .limSweep1 bg1 (fun _ ↦ false) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
        (fun fl hf0 hbg ↦ by
          have h1f := hbg 1 (by decide); have h2f := hbg 2 (by decide); simp [T, hf0, h1f, h2f])
        (fun fl hf0 hbg ↦ by
          have h1f := hbg 1 (by decide); have h2f := hbg 2 (by decide); simp [T, hf0, h1f, h2f])
        hi1 hMc
      obtain ⟨δ₁, _, hnh, _, hMd⟩ := hH α₁ hα₁
      refine ⟨δ₁, fun β hlt ↦ ?_, _, hMd,
        by rw [simTracks_other _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
           simp [bg1],
        by rw [simTracks_out hd1, hout₁]⟩
      rcases lt_or_ge β ((t₀ : Ordinal.{0}) + (kc : Ordinal.{0})) with hl | hg
      · exact hpre₁ β hl
      · exact hnh β hg hlt
  obtain ⟨δ₁, hpre₂, tr₁, hM₁, htr₁0, htr₁3⟩ := hphase1
  obtain ⟨δm1, hprem1, hD1⟩ := tcm_flag_sweep_dispatch T ux .enter2 hpre₂ hM₁ rfl rfl
    (fl' := fun j ↦ decide (j = (1 : Fin 3))) (by ext j; fin_cases j <;> rfl) (by simp [T])
  have htr2 :
      (fun t i ↦ if decide (t = (1 : Fin 5) ∨ t = 2 ∨ t = 4) then false else tr₁ t i) =
      simTracks 0 1 2 4 bg2 ux (unaryTape 0) (unaryTape 0) (unaryTape 0) := by
    ext t i; fin_cases t <;> simp [simTracks_apply, bg2, unaryTape_zero, htr₁0, htr₁3]
  rw [htr2] at hD1
  obtain ⟨k2, _, hE2, hsE2⟩ := T.step_setFlag ux hD1 rfl
  have hfl2 : Function.update (fun j : Fin 3 ↦ decide (j = 1)) 2 true = flP2 := by
    ext j; fin_cases j <;> rfl
  rw [hfl2] at hE2
  let δ₂ := δm1 + (k2 : Ordinal.{0})
  have hpre₃ : ∀ β < δ₂, (T.toITTM3.evalConfig ux β).state ≠ .halt := fun β hlt ↦ by
    rcases lt_or_ge β δm1 with h1 | h1
    · exact hprem1 β h1
    · exact (hsE2 β h1 hlt).1
  have hphase2 : ∃ δ₃ : Ordinal.{0},
      (∀ β < δ₃, (T.toITTM3.evalConfig ux β).state ≠ .halt) ∧
      ∃ tr₂, T.Matches ux δ₃ .switchToPair tr₂ flP2 ∧
        tr₂ 3 = unaryTape y ∧ tr₂ 2 = unaryTape z := by
    cases h2 : activeInit? M₂ with
    | none =>
      have hi2 := activeInit?_none h2; simp only [h2] at hE2
      have h0 : M₂.FirstHaltsAt ux 0 := ⟨by simp [hi2], fun β hβ ↦ (not_lt_bot hβ).elim⟩
      rw [hα₂.unique h0, ITTM3.evalConfig_zero, ITTM3.initConfig_outputTape] at hout₂
      exact ⟨δ₂, hpre₃, _, hE2, by simp [simTracks_apply, bg2],
        by rw [simTracks_out hd2, hout₂]⟩
    | some qa₂ =>
      have hi2 := activeInit?_some h2; simp only [h2] at hE2
      obtain ⟨hH, _⟩ := simPhase_run T ux M₂ ux hd2 0 .sim2 .flash2 .switchToPair .limClear2
        .limSweep2 bg2 flP2 rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
        (fun fl hf0 hbg ↦ by
          have h1t := hbg 1 (by decide); have h2t := hbg 2 (by decide)
          simp [T, hf0, h1t, h2t, flP2])
        (fun fl hf0 hbg ↦ by
          have h1t := hbg 1 (by decide); have h2t := hbg 2 (by decide)
          simp [T, hf0, h1t, h2t, flP2]) hi2 hE2
      obtain ⟨δ₃, _, hnh, _, hMd⟩ := hH α₂ hα₂
      refine ⟨δ₃, fun β hlt ↦ ?_, _, hMd,
        by rw [simTracks_other _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
           simp [bg2],
        by rw [simTracks_out hd2, hout₂]⟩
      rcases lt_or_ge β δ₂ with hl | hg
      · exact hpre₃ β hl
      · exact hnh β hg hlt
  obtain ⟨δ₃, hpre₄, tr₂, hM₂, htr₂3, htr₂2⟩ := hphase2
  obtain ⟨δm2, hprem2, hD2⟩ := tcm_flag_sweep_dispatch T ux
    (RegProg.entryTarget .doHalt pairRegProg .pair) hpre₄ hM₂ rfl rfl
    (fl' := fun j ↦ decide (j = (2 : Fin 3))) (by ext j; fin_cases j <;> rfl) (by simp [T])
  obtain ⟨regs', heval, hreg2⟩ := pairRegProg_eval y z
  have htrP : ∀ r : Fin 5,
      (fun t i ↦ if decide (t = (0 : Fin 5) ∨ t = 1 ∨ t = 4) then false else tr₂ t i)
        (pairTrackMap r) = unaryTape (match r with | 0 => y | 1 => z | _ => 0) := by
    intro r; ext i; fin_cases r <;> simp [pairTrackMap_def, htr₂3, htr₂2]
  obtain ⟨kp, trP, hMP, htrP', _, hsegP⟩ :=
    T.run_regProg ux pairTrackMap_injective (fun _ ↦ rfl) hD2 htrP heval
  refine (firstHaltsAt_of_tcm_halt T ux (v := Nat.pair y z) (fun β hlt ↦ ?_) hMP rfl
    (by simpa [pairTrackMap_def, hreg2] using htrP' 2)).2
  rcases lt_or_ge β δm2 with h1 | h1
  · exact hprem2 β h1
  · exact (hsegP β h1 hlt).1

end CantorPairingComposition

section ClosureTheorems

/-- The identity function `id : ℕ → ℕ` is $3$-tape ITTM-computable on unary tapes. -/
theorem IsITTMComputableUnary.id : IsITTMComputableUnary (fun x : ℕ ↦ x) :=
  ⟨_, idITTM3, unaryTape_mem_idITTM3_evalPartFun⟩

/-- Closure of `IsITTMComputableUnary` under function composition `g ∘ f`. -/
theorem IsITTMComputableUnary.comp {f g : ℕ → ℕ}
    (hg : IsITTMComputableUnary g) (hf : IsITTMComputableUnary f) :
    IsITTMComputableUnary (g ∘ f) := by
  obtain ⟨C₁, M₁, hM₁⟩ := hf; obtain ⟨C₂, M₂, hM₂⟩ := hg
  exact ⟨_, seqITTM3 M₁ M₂,
    fun x ↦ unaryTape_mem_seqITTM3_evalPartFun M₁ M₂ (hM₁ x) (hM₂ (f x))⟩

/-- Pointwise composition form `fun x ↦ g (f x)` of `IsITTMComputableUnary.comp`. -/
theorem IsITTMComputableUnary.comp_fun {f g : ℕ → ℕ}
    (hg : IsITTMComputableUnary g) (hf : IsITTMComputableUnary f) :
    IsITTMComputableUnary (fun x ↦ g (f x)) :=
  hg.comp hf

/-- Closure of `IsITTMComputableUnary` under Cantor pairing `fun n ↦ Nat.pair (f n) (g n)`. -/
theorem IsITTMComputableUnary.natPair {f g : ℕ → ℕ}
    (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ Nat.pair (f n) (g n)) := by
  obtain ⟨C₁, M₁, hM₁⟩ := hf; obtain ⟨C₂, M₂, hM₂⟩ := hg
  exact ⟨_, pairITTM3 M₁ M₂,
    fun n ↦ unaryTape_mem_pairITTM3_evalPartFun M₁ M₂ (hM₁ n) (hM₂ n)⟩

/-- Closure of `IsITTMSemiDecidableNat` under binary intersection `A ∩ B`. -/
theorem IsITTMSemiDecidableNat.inter {A B : Set ℕ}
    (hA : IsITTMSemiDecidableNat A) (hB : IsITTMSemiDecidableNat B) :
    IsITTMSemiDecidableNat (A ∩ B) := by
  obtain ⟨C₁, M₁, hM₁⟩ := hA; obtain ⟨C₂, M₂, hM₂⟩ := hB
  exact ⟨_, andITTM3 M₁ M₂, fun x ↦ by
    rw [Set.mem_inter_iff, halts_andITTM3_iff, hM₁ x, hM₂ x]⟩

/-- Closure of `IsITTMSemiDecidableNat` under binary union `A ∪ B`. -/
theorem IsITTMSemiDecidableNat.union {A B : Set ℕ}
    (hA : IsITTMSemiDecidableNat A) (hB : IsITTMSemiDecidableNat B) :
    IsITTMSemiDecidableNat (A ∪ B) := by
  obtain ⟨C₁, M₁, hM₁⟩ := hA; obtain ⟨C₂, M₂, hM₂⟩ := hB
  exact ⟨_, parOrITTM3 M₁ M₂, fun x ↦ by
    rw [Set.mem_union, halts_parOrITTM3_iff, hM₁ x, hM₂ x]⟩

/-- Closure of `IsITTMSemiDecidableNat` under preimage along a $3$-tape ITTM-computable total unary
function `f : ℕ → ℕ`. -/
theorem IsITTMSemiDecidableNat.preimage_of_computableUnary {A : Set ℕ} {f : ℕ → ℕ}
    (hA : IsITTMSemiDecidableNat A) (hf : IsITTMComputableUnary f) :
    IsITTMSemiDecidableNat (f ⁻¹' A) := by
  obtain ⟨C₁, M₁, hM₁⟩ := hf; obtain ⟨C₂, M₂, hM₂⟩ := hA
  refine ⟨_, seqHaltingITTM3 M₁ M₂, fun x ↦ ?_⟩
  rw [Set.mem_preimage, hM₂ (f x), halts_seqHaltingITTM3_iff]
  have hmem := hM₁ x; rw [ITTM3.mem_evalPartFun_iff] at hmem
  obtain ⟨α₁, hα₁, hout₁⟩ := hmem
  exact ⟨fun hH ↦ ⟨α₁, hα₁, hout₁.symm ▸ hH⟩,
    fun ⟨α, hα, hH⟩ ↦ by rwa [hα.unique hα₁, hout₁] at hH⟩

/-- Closure of `IsITTMSemiDecidableRel` under binary intersection `R ∩ S`. -/
theorem IsITTMSemiDecidableRel.inter {R S : Set (ℕ × ℕ)}
    (hR : IsITTMSemiDecidableRel R) (hS : IsITTMSemiDecidableRel S) :
    IsITTMSemiDecidableRel (R ∩ S) :=
  IsITTMSemiDecidableNat.inter hR hS

/-- Closure of `IsITTMSemiDecidableRel` under binary union `R ∪ S`. -/
theorem IsITTMSemiDecidableRel.union {R S : Set (ℕ × ℕ)}
    (hR : IsITTMSemiDecidableRel R) (hS : IsITTMSemiDecidableRel S) :
    IsITTMSemiDecidableRel (R ∪ S) :=
  IsITTMSemiDecidableNat.union hR hS

/-- Pulling back an ITTM semi-decidable binary relation `R : Set (ℕ × ℕ)` along two unary
ITTM-computable functions `f, g : ℕ → ℕ` yields an ITTM semi-decidable subset of `ℕ`. -/
theorem IsITTMSemiDecidableRel.preimage_of_computableUnary {R : Set (ℕ × ℕ)}
    {f g : ℕ → ℕ} (hR : IsITTMSemiDecidableRel R) (hf : IsITTMComputableUnary f)
    (hg : IsITTMComputableUnary g) :
    IsITTMSemiDecidableNat ((fun x ↦ (f x, g x)) ⁻¹' R) := by
  have hpre := IsITTMSemiDecidableNat.preimage_of_computableUnary hR (hf.natPair hg)
  have heq : (fun n ↦ Nat.pair (f n) (g n)) ⁻¹' {k : ℕ | Nat.unpair k ∈ R} =
      (fun x ↦ (f x, g x)) ⁻¹' R := by
    ext x; simp [Nat.unpair_pair]
  rwa [heq] at hpre

/-- Pulling back an ITTM semi-decidable binary relation `R : Set (ℕ × ℕ)` along a map
`φ : ℕ × ℕ → ℕ × ℕ` whose Cantor-paired code is unary ITTM-computable yields an ITTM
semi-decidable binary relation `φ ⁻¹' R`. -/
theorem IsITTMSemiDecidableRel.preimage_of_computableCode {R : Set (ℕ × ℕ)}
    {φ : ℕ × ℕ → ℕ × ℕ} (hR : IsITTMSemiDecidableRel R)
    (hφ : IsITTMComputableUnary (fun k ↦ Nat.pair (φ (Nat.unpair k)).1 (φ (Nat.unpair k)).2)) :
    IsITTMSemiDecidableRel (φ ⁻¹' R) := by
  have hpre := IsITTMSemiDecidableNat.preimage_of_computableUnary hR hφ
  have heq : (fun k ↦ Nat.pair (φ (Nat.unpair k)).1 (φ (Nat.unpair k)).2) ⁻¹'
      {k : ℕ | Nat.unpair k ∈ R} = {k : ℕ | Nat.unpair k ∈ φ ⁻¹' R} := by
    ext k; simp [Nat.unpair_pair]
  rwa [heq] at hpre

end ClosureTheorems
