module

public import PaperLib.Computability.InfiniteTime.CounterMachine
import Mathlib.SetTheory.Ordinal.Family

/-!
# Transfinite 3-Tape ITTM Simulation Engine on Tape-Counter Machines

This module provides a reusable, glitch-free simulation engine for running arbitrary $3$-tape
Infinite-Time Turing Machines (`ITTM3 C`) inside a Tape-Counter Machine (`TCMMachine N f Q`) on
four pairwise distinct interleaved tracks, handling finite-step micro-transitions, unary-tape
copying, cofinal limit-flag flashing, $\omega$-sweep head resets, and transfinite ordinal clocks.

## Main declarations

- `eq_tcmEncodedTape_of_zero_false`, `isSuccLimit_iSup_Iio`, `track_limsup_eq_of_bracket`,
  `forall_of_bracket`, `active_of_state_ne_halt`: reusable ordinal-bracket, track-`limsup`, and
  active-state helpers for transfinite `TCMMachine` simulations.
- `activeInit?`, `activeInit?_def`, `activeInit?_eq_none_iff`, `activeInit?_eq_some_iff`,
  `activeInit?_none`, `activeInit?_some`: extracts `Option (ITTMActiveState C)` from `M.initState`.
- `firstHaltsAt_of_tcm_halt`, `Seg`, `Seg_def`, `Seg.trans`, `readUnaryCopy_run`: halting lift,
  composable finite-step execution segments, and unary-track copy loop for `TCMMachine`.
- `ITTMSimStepState`, `ittmSimStepInstr`, `Distinct4`, `simTracks`, `StepTapeInv`, `simStep_run`:
  reusable single-step `TCMMachine` micro-gadget simulating one active transition of an `ITTM3 C`
  on four pairwise distinct tracks without intermediate tape glitches.
- `limReset_run`, `simClock_run`, `simPhase_run`: limit-ordinal dispatch and head-reset gadget,
  general transfinite ordinal clock induction, and complete single-phase `ITTM3` simulation theorem
  preserving both first-halting configurations and non-halting divergence.
-/

@[expose] public section

section OrdinalAndTapeHelpers

/-- Any scratch tape with cell `0` equal to `false` equals the `tcmEncodedTape` of its interleaved
tracks and flags whenever `N > 0`. -/
lemma eq_tcmEncodedTape_of_zero_false {N f : ℕ} [NeZero N] (scr : ℕ → Bool)
    (h0 : scr 0 = false) :
    scr = tcmEncodedTape (fun (t : Fin N) (i : ℕ) ↦ scr (f + 1 + N * i + t.val))
      (fun (j : Fin f) ↦ scr (1 + j.val)) := by
  ext p; rw [tcmEncodedTape_def]; dsimp only
  have hN : 0 < N := NeZero.pos N
  by_cases hp0 : p = 0
  · subst hp0; simp [h0]
  · by_cases hpf : p - 1 < f
    · simp only [hp0, ↓reduceIte, hpf, ↓reduceDIte]; congr 1; omega
    · simp only [hp0, ↓reduceIte, hpf, ↓reduceDIte, hN]; congr 1
      have hdm := Nat.div_add_mod (p - (f + 1)) N; omega

private lemma tcm_track_addr_inj {N f : ℕ} {i₁ i₂ : ℕ} {t₁ t₂ : Fin N}
    (h : f + 1 + N * i₁ + t₁.val = f + 1 + N * i₂ + t₂.val) : i₁ = i₂ ∧ t₁ = t₂ := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) t₁.isLt
  have heq : N * i₁ + t₁.val = N * i₂ + t₂.val := by omega
  have hmod : t₁.val = t₂.val := by
    have h1 := congrArg (· % N) heq
    rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt t₁.isLt,
      Nat.mod_eq_of_lt t₂.isLt] at h1
  have hdiv : i₁ = i₂ := by
    have h2 := congrArg (· / N) heq
    rwa [Nat.mul_add_div hN, Nat.mul_add_div hN, Nat.div_eq_of_lt t₁.isLt,
      Nat.div_eq_of_lt t₂.isLt, Nat.add_zero, Nat.add_zero] at h2
  exact ⟨hdiv, Fin.ext hmod⟩

/-- The supremum `⨆ γ : Set.Iio L, τ γ.1` along a limit ordinal `L` is a limit ordinal whenever
`τ γ < τ (γ + 1)` for all `γ < L`. -/
lemma isSuccLimit_iSup_Iio {L : Ordinal.{0}} (hL : Order.IsSuccLimit L)
    (τ : Ordinal.{0} → Ordinal.{0}) (hinc : ∀ γ < L, τ γ < τ (γ + 1)) :
    Order.IsSuccLimit (⨆ γ : Set.Iio L, τ γ.1) := by
  rw [Ordinal.isSuccLimit_iff]
  have h1L : (1 : Ordinal.{0}) < L := by simpa using hL.succ_lt hL.bot_lt
  refine ⟨ne_of_gt ?_, fun b hb ↦ ?_⟩
  · calc (0 : Ordinal.{0}) ≤ τ 0 := bot_le
      _ < τ (0 + 1) := hinc 0 hL.bot_lt
      _ = τ 1 := by rw [zero_add]
      _ ≤ ⨆ γ : Set.Iio L, τ γ.1 := Ordinal.le_iSup (fun γ : Set.Iio L ↦ τ γ.1) ⟨1, h1L⟩
  · obtain ⟨⟨γ, hγL⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp hb.lt
    have hγ1 : γ + 1 < L := by simpa only [Order.succ_eq_add_one] using hL.succ_lt hγL
    exact hb.2 hlt ((hinc γ hγL).trans_le
      (Ordinal.le_iSup (fun x : Set.Iio L ↦ τ x.1) ⟨γ + 1, hγ1⟩))

private lemma strictMono_of_step_lt {τ : Ordinal.{0} → Ordinal.{0}}
    (hsucc : ∀ α, τ α < τ (α + 1))
    (hlim : ∀ L, Order.IsSuccLimit L → (⨆ γ : Set.Iio L, τ γ.1) < τ L) : StrictMono τ := by
  intro a b hab
  induction b using Ordinal.limitRecOn with
  | zero => exact absurd hab not_lt_bot
  | add_one c ih =>
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hab) with hlt | rfl
    · exact (ih hlt).trans (hsucc c)
    · exact hsucc a
  | limit L hL _ =>
    exact (Ordinal.le_iSup (fun γ : Set.Iio L ↦ τ γ.1) ⟨a, hab⟩).trans_lt (hlim L hL)

private lemma exists_bracket_of_lt_iSup {L : Ordinal.{0}} {τ : Ordinal.{0} → Ordinal.{0}}
    (hmono : StrictMono τ) {γ₀ δ : Ordinal.{0}}
    (hlo : τ γ₀ ≤ δ) (hhi : δ < ⨆ γ : Set.Iio L, τ γ.1) :
    (∃ γ, γ₀ ≤ γ ∧ γ + 1 < L ∧ τ γ ≤ δ ∧ δ < τ (γ + 1)) ∨
    (∃ μ, γ₀ < μ ∧ μ < L ∧ Order.IsSuccLimit μ ∧
      (⨆ a : Set.Iio μ, τ a.1) ≤ δ ∧ δ < τ μ) := by
  let A : Set Ordinal.{0} := {μ | δ < τ μ ∧ μ < L}
  have hne : A.Nonempty := by
    obtain ⟨⟨γ, hγL⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp hhi; exact ⟨γ, hlt, hγL⟩
  have hmem : sInf A ∈ A := csInf_mem hne
  have hle : ∀ γ < sInf A, τ γ ≤ δ := fun γ hγ ↦ by
    by_contra! hgt
    exact not_le_of_gt hγ (csInf_le (OrderBot.bddBelow A) ⟨hgt, hγ.trans hmem.2⟩)
  have hγ₀μ : γ₀ < sInf A := hmono.lt_iff_lt.mp (hlo.trans_lt hmem.1)
  have hstep : ∀ x : Ordinal.{0}, x ∈ A → (∀ γ < x, τ γ ≤ δ) → γ₀ < x →
      (∃ γ, γ₀ ≤ γ ∧ γ + 1 < L ∧ τ γ ≤ δ ∧ δ < τ (γ + 1)) ∨
      (∃ μ, γ₀ < μ ∧ μ < L ∧ Order.IsSuccLimit μ ∧
        (⨆ a : Set.Iio μ, τ a.1) ≤ δ ∧ δ < τ μ) := fun x ↦ by
    induction x using Ordinal.limitRecOn with
    | zero => intro _ _ hlt; exact absurd hlt not_lt_bot
    | add_one γ _ =>
      intro hm hl hlt
      exact Or.inl ⟨γ, Order.lt_add_one_iff.mp hlt, hm.2, hl γ (Order.lt_succ γ), hm.1⟩
    | limit μ hμL _ =>
      intro hm hl hlt
      exact Or.inr ⟨μ, hlt, hm.2, hμL, Ordinal.iSup_le fun a ↦ hl a.1 a.2, hm.1⟩
  exact hstep (sInf A) hmem hle hγ₀μ

private lemma cell_limsup_eq_of_bracket {L : Ordinal.{0}} (hL : Order.IsSuccLimit L)
    {τ : Ordinal.{0} → Ordinal.{0}} (hmono : StrictMono τ) {g h : Ordinal.{0} → Bool}
    (hAt : ∀ γ < L, g (τ γ) = h γ)
    (hSucc : ∀ γ < L, ∀ δ, τ γ ≤ δ → δ < τ (γ + 1) → g δ = h γ ∨ g δ = h (γ + 1))
    (hLim : ∀ μ < L, Order.IsSuccLimit μ →
      ∀ δ, (⨆ a : Set.Iio μ, τ a.1) ≤ δ → δ < τ μ → g δ = h μ) :
    Filter.limsup (fun x : Set.Iio (⨆ γ : Set.Iio L, τ γ.1) ↦ g x.1) Filter.atTop =
      Filter.limsup (fun x : Set.Iio L ↦ h x.1) Filter.atTop := by
  let S := ⨆ γ : Set.Iio L, τ γ.1
  have hSL : Order.IsSuccLimit S :=
    isSuccLimit_iSup_Iio hL τ (fun γ _ ↦ hmono (Order.lt_succ γ))
  have : Nonempty (Set.Iio S) := ⟨⟨0, hSL.bot_lt⟩⟩
  have : Nonempty (Set.Iio L) := ⟨⟨0, hL.bot_lt⟩⟩
  refine Bool.eq_iff_iff.mpr ?_
  rw [bool_limsup_atTop_eq_true_iff, bool_limsup_atTop_eq_true_iff]
  simp only [Subtype.forall, Subtype.exists, Set.mem_Iio, Subtype.mk_le_mk]
  refine ⟨fun hS γ₀ hγ₀L ↦ ?_, fun hL' b hbS ↦ ?_⟩
  · have hγ₀1 : γ₀ + 1 < L := by simpa only [Order.succ_eq_add_one] using hL.succ_lt hγ₀L
    have hτlt : τ γ₀ < S := (hmono (Order.lt_succ γ₀)).trans_le
      (Ordinal.le_iSup (fun x : Set.Iio L ↦ τ x.1) ⟨γ₀ + 1, hγ₀1⟩)
    obtain ⟨δ, hδS, hle, hgδ⟩ := hS (τ γ₀) hτlt
    rcases exists_bracket_of_lt_iSup hmono hle hδS with
      ⟨γ, hγ₀γ, hγ1L, hlo, hhi⟩ | ⟨μ, hγ₀μ, hμL, hμLim, hlo, hhi⟩
    · rcases hSucc γ ((Order.lt_succ γ).trans hγ1L) δ hlo hhi with heq | heq
      · exact ⟨γ, (Order.lt_succ γ).trans hγ1L, hγ₀γ, heq.symm.trans hgδ⟩
      · exact ⟨γ + 1, hγ1L, hγ₀γ.trans (Order.le_succ γ), heq.symm.trans hgδ⟩
    · exact ⟨μ, hμL, hγ₀μ.le, (hLim μ hμL hμLim δ hlo hhi).symm.trans hgδ⟩
  · obtain ⟨⟨γ₀, hγ₀L⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp hbS
    obtain ⟨γ, hγL, hγ₀γ, hγt⟩ := hL' γ₀ hγ₀L
    have hγ1 : γ + 1 < L := by simpa only [Order.succ_eq_add_one] using hL.succ_lt hγL
    have hτlt : τ γ < S := (hmono (Order.lt_succ γ)).trans_le
      (Ordinal.le_iSup (fun x : Set.Iio L ↦ τ x.1) ⟨γ + 1, hγ1⟩)
    exact ⟨τ γ, hτlt, hlt.le.trans (hmono.monotone hγ₀γ), (hAt γ hγL).trans hγt⟩

/-- Computes cell `p` of interleaved track `t` at the limit stage `⨆ x : Set.Iio L, τ x.1` as
`limsup` of `tape γ p` under glitch-free successor and limit-reset bracketing hypotheses. -/
lemma track_limsup_eq_of_bracket {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) {L : Ordinal.{0}} (hL : Order.IsSuccLimit L)
    {τ : Ordinal.{0} → Ordinal.{0}} (hmono : StrictMono τ) (t : Fin N)
    (tape : Ordinal.{0} → ℕ → Bool) (p : ℕ)
    (hAt : ∀ γ < L, (T.toITTM3.evalConfig origIn (τ γ)).scratchTape (f + 1 + N * p + t.val) =
      tape γ p)
    (hSucc : ∀ γ < L, ∀ δ, τ γ ≤ δ → δ < τ (γ + 1) →
      (T.toITTM3.evalConfig origIn δ).scratchTape (f + 1 + N * p + t.val) = tape γ p ∨
      (T.toITTM3.evalConfig origIn δ).scratchTape (f + 1 + N * p + t.val) = tape (γ + 1) p)
    (hLim : ∀ μ < L, Order.IsSuccLimit μ →
      ∀ δ, (⨆ a : Set.Iio μ, τ a.1) ≤ δ → δ < τ μ →
      (T.toITTM3.evalConfig origIn δ).scratchTape (f + 1 + N * p + t.val) = tape μ p) :
    (T.toITTM3.evalConfig origIn (⨆ x : Set.Iio L, τ x.1)).scratchTape (f + 1 + N * p + t.val) =
      Filter.limsup (fun x : Set.Iio L ↦ tape x.1 p) Filter.atTop := by
  have hSL : Order.IsSuccLimit (⨆ x : Set.Iio L, τ x.1) :=
    isSuccLimit_iSup_Iio hL τ (fun γ _ ↦ hmono (Order.lt_succ γ))
  rw [T.toITTM3.evalConfig_scratchTape_of_isSuccLimit origIn hSL]
  exact @cell_limsup_eq_of_bracket L hL τ hmono
    (fun d ↦ (T.toITTM3.evalConfig origIn d).scratchTape (f + 1 + N * p + t.val))
    (fun γ ↦ tape γ p) hAt hSucc hLim

/-- Transfers a predicate `P` to every `δ ∈ [τ 0, ⨆ γ < L, τ γ)` from successor-interval and
limit-reset-interval invariants along a strictly monotone clock `τ`. -/
lemma forall_of_bracket {L : Ordinal.{0}} {τ : Ordinal.{0} → Ordinal.{0}}
    (hmono : StrictMono τ) {P : Ordinal.{0} → Prop}
    (hSucc : ∀ γ, γ + 1 < L → ∀ δ, τ γ ≤ δ → δ < τ (γ + 1) → P δ)
    (hLim : ∀ μ < L, Order.IsSuccLimit μ →
      ∀ δ, (⨆ a : Set.Iio μ, τ a.1) ≤ δ → δ < τ μ → P δ)
    {δ : Ordinal.{0}} (hlo : τ 0 ≤ δ) (hhi : δ < ⨆ γ : Set.Iio L, τ γ.1) : P δ := by
  rcases exists_bracket_of_lt_iSup hmono hlo hhi with
    ⟨γ, _, hγ1L, h1, h2⟩ | ⟨μ, _, hμL, hμLim, h1, h2⟩
  · exact hSucc γ hγ1L δ h1 h2
  · exact hLim μ hμL hμLim δ h1 h2

/-- Every non-halting `ITTMState C` arises from an active state `qa : ITTMActiveState C`. -/
lemma active_of_state_ne_halt {C : ℕ} {q : ITTMState C} (hq : q ≠ .halt) :
    ∃ qa : ITTMActiveState C, q = qa.toState := by
  cases q with
  | halt => exact absurd rfl hq
  | limit => exact ⟨.limit, rfl⟩
  | work i => exact ⟨.work i, rfl⟩

/-- Extracts the initial active state of an `ITTM3 C`, returning `none` iff
`M.initState = .halt`. -/
def activeInit? {C : ℕ} (M : ITTM3 C) : Option (ITTMActiveState C) :=
  match M.initState with | .halt => none | .limit => some .limit | .work i => some (.work i)

/-- Definitional equality for `activeInit?`. -/
lemma activeInit?_def {C : ℕ} (M : ITTM3 C) :
    activeInit? M =
      match M.initState with
      | .halt => none | .limit => some .limit | .work i => some (.work i) := rfl

/-- `activeInit? M = none` iff `M.initState = .halt`. -/
@[simp] lemma activeInit?_eq_none_iff {C : ℕ} {M : ITTM3 C} :
    activeInit? M = none ↔ M.initState = .halt := by
  rw [activeInit?_def]; cases M.initState <;> simp

/-- `activeInit? M = some qa` iff `M.initState = qa.toState`. -/
@[simp] lemma activeInit?_eq_some_iff {C : ℕ} {M : ITTM3 C} {qa : ITTMActiveState C} :
    activeInit? M = some qa ↔ M.initState = qa.toState := by
  rw [activeInit?_def]
  cases M.initState <;> cases qa <;>
    simp [ITTMActiveState.toState_limit, ITTMActiveState.toState_work]

/-- If `activeInit? M = none`, then `M.initState = .halt`. -/
lemma activeInit?_none {C : ℕ} {M : ITTM3 C} (h : activeInit? M = none) :
    M.initState = .halt := activeInit?_eq_none_iff.mp h

/-- If `activeInit? M = some qa`, then `M.initState = qa.toState`. -/
lemma activeInit?_some {C : ℕ} {M : ITTM3 C} {qa : ITTMActiveState C}
    (h : activeInit? M = some qa) : M.initState = qa.toState := activeInit?_eq_some_iff.mp h

/-- If a compiled `TCMMachine` has not halted before stage `α` and matches a `.halt r` instruction
whose track `r` holds `unaryTape v`, then `T.toITTM3` halts and evaluates to `unaryTape v`. -/
lemma firstHaltsAt_of_tcm_halt {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q : Q} {r : Fin N} {v : ℕ} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hpre : ∀ β < α, (T.toITTM3.evalConfig input β).state ≠ .halt)
    (hM : T.Matches input α q tracks flags) (hprog : T.prog q = .halt r)
    (hr : tracks r = unaryTape v) :
    T.toITTM3.Halts input ∧ unaryTape v ∈ T.toITTM3.evalPartFun input := by
  obtain ⟨k, _, hnh, hst, _, hout⟩ := T.step_halt input hM hprog hr
  have hf : T.toITTM3.FirstHaltsAt input (α + (k : Ordinal.{0})) := by
    refine ⟨hst, fun β hβ ↦ ?_⟩
    rcases lt_or_ge β α with h1 | h1
    · exact hpre β h1
    · exact hnh β h1 hβ
  refine ⟨(T.toITTM3.exists_firstHaltsAt_iff_halts input).mp ⟨_, hf⟩, ?_⟩
  rw [T.toITTM3.evalPartFun_eq_some_of_firstHaltsAt hf, hout]; exact Part.mem_some _

/-- A positive finite-step execution segment of `T.toITTM3` starting at stage `α`, ending in ready
state `(q, tracks, flags)` at stage `α + k` (`k > 0`), and satisfying invariant `P` throughout
`[α, α + k)`. -/
def Seg {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q] (T : TCMMachine N f Q)
    (input : ℕ → Bool) (P : ITTM3Config (ITTMState (tcmStateCount N f Q)) → Prop)
    (α : Ordinal.{0}) (q : Q) (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) : Prop :=
  ∃ k : ℕ, 0 < k ∧ T.Matches input (α + (k : Ordinal.{0})) q tracks flags ∧
    ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) → P (T.toITTM3.evalConfig input β)

/-- Definitional equality for `Seg`. -/
lemma Seg_def {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q] (T : TCMMachine N f Q)
    (input : ℕ → Bool) (P : ITTM3Config (ITTMState (tcmStateCount N f Q)) → Prop)
    (α : Ordinal.{0}) (q : Q) (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) :
    Seg T input P α q tracks flags =
      ∃ k : ℕ, 0 < k ∧ T.Matches input (α + (k : Ordinal.{0})) q tracks flags ∧
        ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) → P (T.toITTM3.evalConfig input β) := rfl

/-- Sequential composition of two positive finite-step `Seg` execution segments sharing invariant
`P`. -/
lemma Seg.trans {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q] {T : TCMMachine N f Q}
    {input : ℕ → Bool} {P : ITTM3Config (ITTMState (tcmStateCount N f Q)) → Prop}
    {α : Ordinal.{0}} {q₁ q₂ : Q} {tr₁ tr₂ : Fin N → ℕ → Bool} {fl₁ fl₂ : Fin f → Bool}
    (h₁ : Seg T input P α q₁ tr₁ fl₁)
    (h₂ : ∀ α', T.Matches input α' q₁ tr₁ fl₁ → Seg T input P α' q₂ tr₂ fl₂) :
    Seg T input P α q₂ tr₂ fl₂ := by
  obtain ⟨k1, hk1, hm1, hs1⟩ := h₁
  obtain ⟨k2, hk2, hm2, hs2⟩ := h₂ _ hm1
  refine ⟨k1 + k2, by omega, by simpa only [Nat.cast_add, ← add_assoc] using hm2,
    fun β hle hlt ↦ ?_⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k1 : Ordinal.{0})) with hl | hg
  · exact hs1 β hle hl
  · exact hs2 β hg hlt

private lemma readUnaryCopy_loop {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (input : ℕ → Bool) {src dst : Fin N} (hsd : src ≠ dst)
    {qRead qInc qDone : Q} (hR : T.prog qRead = .readBit src dst qInc qDone)
    (hI : T.prog qInc = .inc dst qRead) :
    ∀ (d x k : ℕ), x = k + d → ∀ {α : Ordinal.{0}} {tracks : Fin N → ℕ → Bool}
      {flags : Fin f → Bool}, T.Matches input α qRead tracks flags →
      tracks src = unaryTape x → tracks dst = unaryTape k →
      Seg T input (fun c ↦ c.state ≠ .halt) α qDone
        (Function.update tracks dst (unaryTape x)) flags
  | 0, x, k, hx, α, tr, fl, hM, hsrc, hdst => by
    have hxk : x = k := by omega
    subst hxk
    obtain ⟨m, hm, hM', hs⟩ := T.step_readBit input hM hR hdst
    have hbit : tr src x = false := by rw [hsrc, unaryTape_apply]; exact decide_eq_false (by omega)
    rw [hbit] at hM'; simp only [Bool.false_eq_true, ↓reduceIte] at hM'
    have hup : Function.update tr dst (unaryTape x) = tr := by rw [← hdst, Function.update_eq_self]
    rw [hup]; exact ⟨m, hm, hM', fun β a b ↦ (hs β a b).1⟩
  | d + 1, x, k, hx, α, tr, fl, hM, hsrc, hdst => by
    have s1 : Seg T input (fun c ↦ c.state ≠ .halt) α qInc tr fl := by
      obtain ⟨m, hm, hM', hs⟩ := T.step_readBit input hM hR hdst
      have hbit : tr src k = true := by rw [hsrc, unaryTape_apply]; exact decide_eq_true (by omega)
      rw [hbit] at hM'; simp only [↓reduceIte] at hM'
      exact ⟨m, hm, hM', fun β a b ↦ (hs β a b).1⟩
    have s2 := s1.trans fun _ hM1 ↦
      let ⟨m, hm, hM', hs⟩ := T.step_inc input hM1 hI hdst
      ⟨m, hm, hM', fun β a b ↦ (hs β a b).1⟩
    have s3 := s2.trans fun _ hM2 ↦
      readUnaryCopy_loop T input hsd hR hI d x (k + 1) (by omega) hM2
        (by rw [Function.update_of_ne hsd, hsrc]) (Function.update_self _ _ _)
    rwa [Function.update_idem] at s3

/-- Copies `unaryTape x` from track `src` onto a blank track `dst` (`src ≠ dst`) via a two-state
`readBit`/`inc` loop without halting. -/
lemma readUnaryCopy_run {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (input : ℕ → Bool) {src dst : Fin N} (hsd : src ≠ dst)
    {qRead qInc qDone : Q} (hR : T.prog qRead = .readBit src dst qInc qDone)
    (hI : T.prog qInc = .inc dst qRead) {α : Ordinal.{0}} {tracks : Fin N → ℕ → Bool}
    {flags : Fin f → Bool} {x : ℕ} (hM : T.Matches input α qRead tracks flags)
    (hsrc : tracks src = unaryTape x) (hdst : tracks dst = unaryTape 0) :
    Seg T input (fun c ↦ c.state ≠ .halt) α qDone
      (Function.update tracks dst (unaryTape x)) flags :=
  readUnaryCopy_loop T input hsd hR hI x x 0 (Nat.zero_add x).symm hM hsrc hdst

end OrdinalAndTapeHelpers

section SimStepGadget

/-- Micro-states encoding one simulated step of an `ITTM3 C` inside a `TCMMachine`:
reading the three scanned cells, writing the three updated cells, and moving the head counter. -/
inductive ITTMSimStepState (C : ℕ) : Type
  | readIn (q : ITTMActiveState C)
  | readScr (q : ITTMActiveState C) (bIn : Bool)
  | readOut (q : ITTMActiveState C) (bIn bScr : Bool)
  | writeIn (q : ITTMActiveState C) (bIn bScr bOut : Bool)
  | writeScr (q : ITTMActiveState C) (bIn bScr bOut : Bool)
  | writeOut (q : ITTMActiveState C) (bIn bScr bOut : Bool)
  | moveHead (q' : ITTMActiveState C) (goRight : Bool)

/-- Finite enumeration of `ITTMSimStepState C`. -/
noncomputable instance ITTMSimStepState.instFintype (C : ℕ) : Fintype (ITTMSimStepState C) :=
  let g : ITTMSimStepState C → (ITTMActiveState C × Fin 7) × (Bool × Bool × Bool)
    | .readIn q => ((q, 0), (false, false, false))
    | .readScr q b1 => ((q, 1), (b1, false, false))
    | .readOut q b1 b2 => ((q, 2), (b1, b2, false))
    | .writeIn q b1 b2 b3 => ((q, 3), (b1, b2, b3))
    | .writeScr q b1 b2 b3 => ((q, 4), (b1, b2, b3))
    | .writeOut q b1 b2 b3 => ((q, 5), (b1, b2, b3))
    | .moveHead q' r => ((q', 6), (r, false, false))
  @Fintype.ofFinite _ (Finite.of_injective g (by intro a b h; cases a <;> cases b <;> simp_all [g]))

/-- `ITTMSimStepState C` is always nontrivial. -/
theorem ITTMSimStepState.nontrivial (C : ℕ) : Nontrivial (ITTMSimStepState C) :=
  ⟨⟨.readIn .limit, .readScr .limit false, nofun⟩⟩

/-- Compiled `TCMInstr` corresponding to each `ITTMSimStepState C`, executing one transition of
`M : ITTM3 C` on tracks `(tIn, tScr, tOut, tHead)`. On a halting transition control jumps to
`qHalt`; otherwise the head counter is updated and control jumps to `qNext q'`. -/
def ittmSimStepInstr {N f C : ℕ} {Q : Type} (M : ITTM3 C)
    (tIn tScr tOut tHead : Fin N) (emb : ITTMSimStepState C → Q)
    (qNext : ITTMActiveState C → Q) (qHalt : Q) :
    ITTMSimStepState C → TCMInstr N f Q
  | .readIn q => .readBit tIn tHead (emb (.readScr q true)) (emb (.readScr q false))
  | .readScr q b1 => .readBit tScr tHead (emb (.readOut q b1 true)) (emb (.readOut q b1 false))
  | .readOut q b1 b2 =>
    .readBit tOut tHead (emb (.writeIn q b1 b2 true)) (emb (.writeIn q b1 b2 false))
  | .writeIn q b1 b2 b3 =>
    .writeBit tIn tHead (M.trans q b1 b2 b3).2.1.1 (emb (.writeScr q b1 b2 b3))
  | .writeScr q b1 b2 b3 =>
    .writeBit tScr tHead (M.trans q b1 b2 b3).2.1.2.1 (emb (.writeOut q b1 b2 b3))
  | .writeOut q b1 b2 b3 =>
    let res := M.trans q b1 b2 b3
    let nxt : Q := match res.1 with
      | .halt => qHalt
      | .limit => match res.2.2 with
        | .stay => qNext .limit | .right => emb (.moveHead .limit true)
        | .left => emb (.moveHead .limit false)
      | .work i => match res.2.2 with
        | .stay => qNext (.work i) | .right => emb (.moveHead (.work i) true)
        | .left => emb (.moveHead (.work i) false)
    .writeBit tOut tHead res.2.1.2.2 nxt
  | .moveHead q' true => .inc tHead (qNext q')
  | .moveHead q' false => .dec tHead (qNext q') (qNext q')

/-- Definitional equality for `ittmSimStepInstr` on `.readIn`. -/
@[simp] lemma ittmSimStepInstr_readIn {N f C : ℕ} {Q : Type} (M : ITTM3 C)
    (tIn tScr tOut tHead : Fin N) (emb : ITTMSimStepState C → Q)
    (qNext : ITTMActiveState C → Q) (qHalt : Q) (q : ITTMActiveState C) :
    ittmSimStepInstr (f := f) M tIn tScr tOut tHead emb qNext qHalt (.readIn q) =
      .readBit tIn tHead (emb (.readScr q true)) (emb (.readScr q false)) := rfl

/-- Intermediate configuration invariant maintained during one simulated `ITTM3` transition on
tracks `(tIn, tScr, tOut, tHead)`: every simulated tape cell lies in `{old, new}`, and all flags
and background tracks remain constant. -/
structure StepTapeInv {N f : ℕ} (tIn tScr tOut tHead : Fin N)
    (bg : Fin N → ℕ → Bool) (flags : Fin f → Bool)
    (inOld scrOld outOld inNew scrNew outNew : ℕ → Bool)
    {M_n : ℕ} (c : ITTM3Config (ITTMState M_n)) : Prop where
  /-- The underlying `TCMMachine` has not halted. -/
  ne_halt : c.state ≠ .halt
  /-- The input tape remains the left-wall sentinel `tcmWallTape`. -/
  wall : c.inputTape = tcmWallTape
  /-- The output tape remains blank (`unaryTape 0`). -/
  out0 : c.outputTape = unaryTape 0
  /-- Scratch cell `0` remains `false`. -/
  scr0 : c.scratchTape 0 = false
  /-- All `f` global flags remain equal to `flags`. -/
  flags_ok : ∀ j : Fin f, c.scratchTape (1 + j.val) = flags j
  /-- Every cell of simulated input track `tIn` equals its old or new value. -/
  tIn_ok : ∀ p : ℕ, c.scratchTape (f + 1 + N * p + tIn.val) = inOld p ∨
    c.scratchTape (f + 1 + N * p + tIn.val) = inNew p
  /-- Every cell of simulated scratch track `tScr` equals its old or new value. -/
  tScr_ok : ∀ p : ℕ, c.scratchTape (f + 1 + N * p + tScr.val) = scrOld p ∨
    c.scratchTape (f + 1 + N * p + tScr.val) = scrNew p
  /-- Every cell of simulated output track `tOut` equals its old or new value. -/
  tOut_ok : ∀ p : ℕ, c.scratchTape (f + 1 + N * p + tOut.val) = outOld p ∨
    c.scratchTape (f + 1 + N * p + tOut.val) = outNew p
  /-- Every track distinct from `(tIn, tScr, tOut, tHead)` remains equal to `bg`. -/
  bg_ok : ∀ t : Fin N, t ≠ tIn → t ≠ tScr → t ≠ tOut → t ≠ tHead →
    ∀ p : ℕ, c.scratchTape (f + 1 + N * p + t.val) = bg t p

/-- Installs simulated input, scratch, output, and head tapes onto tracks
`(tIn, tScr, tOut, tHead)`, falling back to `bg` on all remaining tracks. -/
def simTracks {N : ℕ} (tIn tScr tOut tHead : Fin N) (bg : Fin N → ℕ → Bool)
    (inT scrT outT headT : ℕ → Bool) : Fin N → ℕ → Bool := fun t ↦
  if t = tIn then inT else if t = tScr then scrT else if t = tOut then outT
  else if t = tHead then headT else bg t

/-- Definitional equality for `simTracks`. -/
lemma simTracks_def {N : ℕ} (tIn tScr tOut tHead : Fin N) (bg : Fin N → ℕ → Bool)
    (inT scrT outT headT : ℕ → Bool) :
    simTracks tIn tScr tOut tHead bg inT scrT outT headT = fun t ↦
      if t = tIn then inT else if t = tScr then scrT else if t = tOut then outT
      else if t = tHead then headT else bg t := rfl

/-- Pointwise evaluation formula for `simTracks`. -/
lemma simTracks_apply {N : ℕ} (tIn tScr tOut tHead : Fin N) (bg : Fin N → ℕ → Bool)
    (inT scrT outT headT : ℕ → Bool) (t : Fin N) :
    simTracks tIn tScr tOut tHead bg inT scrT outT headT t =
      if t = tIn then inT else if t = tScr then scrT else if t = tOut then outT
      else if t = tHead then headT else bg t := rfl

/-- Witness that four track indices `(tIn, tScr, tOut, tHead)` in `Fin N` are pairwise distinct. -/
structure Distinct4 {N : ℕ} (tIn tScr tOut tHead : Fin N) : Prop where
  /-- `tIn ≠ tScr`. -/
  is : tIn ≠ tScr
  /-- `tIn ≠ tOut`. -/
  io : tIn ≠ tOut
  /-- `tIn ≠ tHead`. -/
  ih : tIn ≠ tHead
  /-- `tScr ≠ tOut`. -/
  so : tScr ≠ tOut
  /-- `tScr ≠ tHead`. -/
  sh : tScr ≠ tHead
  /-- `tOut ≠ tHead`. -/
  oh : tOut ≠ tHead

/-- Evaluating `simTracks` on the input track `tIn`. -/
@[simp] lemma simTracks_in {N : ℕ} {tIn tScr tOut tHead : Fin N} (bg : Fin N → ℕ → Bool)
    (a b c d : ℕ → Bool) : simTracks tIn tScr tOut tHead bg a b c d tIn = a := by
  simp [simTracks_apply]

/-- Evaluating `simTracks` on the scratch track `tScr` under `Distinct4`. -/
lemma simTracks_scr {N : ℕ} {tIn tScr tOut tHead : Fin N}
    (hd : Distinct4 tIn tScr tOut tHead) (bg : Fin N → ℕ → Bool) (a b c d : ℕ → Bool) :
    simTracks tIn tScr tOut tHead bg a b c d tScr = b := by
  simp [simTracks_apply, hd.is.symm]

/-- Evaluating `simTracks` on the output track `tOut` under `Distinct4`. -/
lemma simTracks_out {N : ℕ} {tIn tScr tOut tHead : Fin N}
    (hd : Distinct4 tIn tScr tOut tHead) (bg : Fin N → ℕ → Bool) (a b c d : ℕ → Bool) :
    simTracks tIn tScr tOut tHead bg a b c d tOut = c := by
  simp [simTracks_apply, hd.io.symm, hd.so.symm]

/-- Evaluating `simTracks` on the head track `tHead` under `Distinct4`. -/
lemma simTracks_head {N : ℕ} {tIn tScr tOut tHead : Fin N}
    (hd : Distinct4 tIn tScr tOut tHead) (bg : Fin N → ℕ → Bool) (a b c d : ℕ → Bool) :
    simTracks tIn tScr tOut tHead bg a b c d tHead = d := by
  simp [simTracks_apply, hd.ih.symm, hd.sh.symm, hd.oh.symm]

/-- Evaluating `simTracks` on any background track distinct from `(tIn, tScr, tOut, tHead)`. -/
lemma simTracks_other {N : ℕ} {tIn tScr tOut tHead : Fin N} (bg : Fin N → ℕ → Bool)
    (a b c d : ℕ → Bool) {t : Fin N} (h1 : t ≠ tIn) (h2 : t ≠ tScr) (h3 : t ≠ tOut)
    (h4 : t ≠ tHead) : simTracks tIn tScr tOut tHead bg a b c d t = bg t := by
  simp [simTracks_apply, h1, h2, h3, h4]

/-- Updating `simTracks` at track `tIn`. -/
lemma update_simTracks_in {N : ℕ} {tIn tScr tOut tHead : Fin N} (bg : Fin N → ℕ → Bool)
    (a b c d a' : ℕ → Bool) :
    Function.update (simTracks tIn tScr tOut tHead bg a b c d) tIn a' =
      simTracks tIn tScr tOut tHead bg a' b c d := by
  ext t p; by_cases h : t = tIn <;> simp [simTracks_apply, h]

/-- Updating `simTracks` at track `tScr` under `Distinct4`. -/
lemma update_simTracks_scr {N : ℕ} {tIn tScr tOut tHead : Fin N}
    (hd : Distinct4 tIn tScr tOut tHead) (bg : Fin N → ℕ → Bool) (a b c d b' : ℕ → Bool) :
    Function.update (simTracks tIn tScr tOut tHead bg a b c d) tScr b' =
      simTracks tIn tScr tOut tHead bg a b' c d := by
  ext t p; by_cases h : t = tScr
  · subst h; simp [simTracks_apply, hd.is.symm]
  · simp [simTracks_apply, h]

/-- Updating `simTracks` at track `tOut` under `Distinct4`. -/
lemma update_simTracks_out {N : ℕ} {tIn tScr tOut tHead : Fin N}
    (hd : Distinct4 tIn tScr tOut tHead) (bg : Fin N → ℕ → Bool) (a b c d c' : ℕ → Bool) :
    Function.update (simTracks tIn tScr tOut tHead bg a b c d) tOut c' =
      simTracks tIn tScr tOut tHead bg a b c' d := by
  ext t p; by_cases h : t = tOut
  · subst h; simp [simTracks_apply, hd.io.symm, hd.so.symm]
  · simp [simTracks_apply, h]

/-- Updating `simTracks` at track `tHead` under `Distinct4`. -/
lemma update_simTracks_head {N : ℕ} {tIn tScr tOut tHead : Fin N}
    (hd : Distinct4 tIn tScr tOut tHead) (bg : Fin N → ℕ → Bool) (a b c d d' : ℕ → Bool) :
    Function.update (simTracks tIn tScr tOut tHead bg a b c d) tHead d' =
      simTracks tIn tScr tOut tHead bg a b c d' := by
  ext t p; by_cases h : t = tHead
  · subst h; simp [simTracks_apply, hd.ih.symm, hd.sh.symm, hd.oh.symm]
  · simp [simTracks_apply, h]

private lemma stepTapeInv_of_eq {N f : ℕ} {tIn tScr tOut tHead : Fin N}
    {bg : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {inOld scrOld outOld inNew scrNew outNew : ℕ → Bool} {M_n : ℕ}
    {c : ITTM3Config (ITTMState M_n)} {tr : Fin N → ℕ → Bool}
    (hne : c.state ≠ .halt) (hin : c.inputTape = tcmWallTape)
    (hout : c.outputTape = unaryTape 0) (hscr : c.scratchTape = tcmEncodedTape tr flags)
    (hI : tr tIn = inOld ∨ tr tIn = inNew) (hS : tr tScr = scrOld ∨ tr tScr = scrNew)
    (hO : tr tOut = outOld ∨ tr tOut = outNew)
    (hbg : ∀ t : Fin N, t ≠ tIn → t ≠ tScr → t ≠ tOut → t ≠ tHead → tr t = bg t) :
    StepTapeInv tIn tScr tOut tHead bg flags inOld scrOld outOld inNew scrNew outNew c where
  ne_halt := hne; wall := hin; out0 := hout
  scr0 := by rw [hscr, tcmEncodedTape_zero]
  flags_ok j := by rw [hscr, tcmEncodedTape_flag]
  tIn_ok p := by rw [hscr, tcmEncodedTape_track]; rcases hI with h | h <;> simp [h]
  tScr_ok p := by rw [hscr, tcmEncodedTape_track]; rcases hS with h | h <;> simp [h]
  tOut_ok p := by rw [hscr, tcmEncodedTape_track]; rcases hO with h | h <;> simp [h]
  bg_ok t h1 h2 h3 h4 p := by rw [hscr, tcmEncodedTape_track, hbg t h1 h2 h3 h4]

private lemma stepTapeInv_of_local {N f : ℕ} {tIn tScr tOut tHead : Fin N}
    {bg : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {inOld scrOld outOld inNew scrNew outNew : ℕ → Bool} {M_n : ℕ}
    {c : ITTM3Config (ITTMState M_n)} {tr : Fin N → ℕ → Bool} {tMod : Fin N} {v : ℕ}
    (hne : c.state ≠ .halt) (hin : c.inputTape = tcmWallTape) (hout : c.outputTape = unaryTape 0)
    (hother : ∀ p ≠ f + 1 + N * v + tMod.val, c.scratchTape p = tcmEncodedTape tr flags p)
    (hI : tMod = tIn → c.scratchTape (f + 1 + N * v + tIn.val) = inOld v ∨
      c.scratchTape (f + 1 + N * v + tIn.val) = inNew v)
    (hS : tMod = tScr → c.scratchTape (f + 1 + N * v + tScr.val) = scrOld v ∨
      c.scratchTape (f + 1 + N * v + tScr.val) = scrNew v)
    (hO : tMod = tOut → c.scratchTape (f + 1 + N * v + tOut.val) = outOld v ∨
      c.scratchTape (f + 1 + N * v + tOut.val) = outNew v)
    (hI0 : tr tIn = inOld ∨ tr tIn = inNew) (hS0 : tr tScr = scrOld ∨ tr tScr = scrNew)
    (hO0 : tr tOut = outOld ∨ tr tOut = outNew)
    (htMod : tMod = tIn ∨ tMod = tScr ∨ tMod = tOut ∨ tMod = tHead)
    (hbg : ∀ t : Fin N, t ≠ tIn → t ≠ tScr → t ≠ tOut → t ≠ tHead → tr t = bg t) :
    StepTapeInv tIn tScr tOut tHead bg flags inOld scrOld outOld inNew scrNew outNew c where
  ne_halt := hne; wall := hin; out0 := hout
  scr0 := by rw [hother 0 (by omega), tcmEncodedTape_zero]
  flags_ok j := by rw [hother (1 + j.val) (by have := j.isLt; omega), tcmEncodedTape_flag]
  tIn_ok p := by
    by_cases heq : f + 1 + N * p + tIn.val = f + 1 + N * v + tMod.val
    · obtain ⟨rfl, htm⟩ := tcm_track_addr_inj heq; exact hI htm.symm
    · rw [hother _ heq, tcmEncodedTape_track]; rcases hI0 with h | h <;> simp [h]
  tScr_ok p := by
    by_cases heq : f + 1 + N * p + tScr.val = f + 1 + N * v + tMod.val
    · obtain ⟨rfl, htm⟩ := tcm_track_addr_inj heq; exact hS htm.symm
    · rw [hother _ heq, tcmEncodedTape_track]; rcases hS0 with h | h <;> simp [h]
  tOut_ok p := by
    by_cases heq : f + 1 + N * p + tOut.val = f + 1 + N * v + tMod.val
    · obtain ⟨rfl, htm⟩ := tcm_track_addr_inj heq; exact hO htm.symm
    · rw [hother _ heq, tcmEncodedTape_track]; rcases hO0 with h | h <;> simp [h]
  bg_ok t h1 h2 h3 h4 p := by
    have hne' : f + 1 + N * p + t.val ≠ f + 1 + N * v + tMod.val := fun heq ↦ by
      obtain ⟨_, htm⟩ := tcm_track_addr_inj heq
      subst htm; rcases htMod with rfl | rfl | rfl | rfl <;> contradiction
    rw [hother _ hne', tcmEncodedTape_track, hbg t h1 h2 h3 h4]

/-- Executes one complete active transition of `M : ITTM3 C` via the embedded `ittmSimStepInstr`
micro-gadget on four pairwise distinct tracks, maintaining `StepTapeInv` throughout the finite
segment. -/
theorem simStep_run {N f C : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (M : ITTM3 C)
    {tIn tScr tOut tHead : Fin N} (hd : Distinct4 tIn tScr tOut tHead)
    (emb : ITTMSimStepState C → Q) (qNext : ITTMActiveState C → Q) (qHalt : Q)
    (hEmb : ∀ s, T.prog (emb s) = ittmSimStepInstr M tIn tScr tOut tHead emb qNext qHalt s)
    {α : Ordinal.{0}} {bg : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {qa : ITTMActiveState C} {h : ℕ} {inT scrT outT : ℕ → Bool}
    (hM : T.Matches origIn α (emb (.readIn qa))
      (simTracks tIn tScr tOut tHead bg inT scrT outT (unaryTape h)) flags) :
    let c' := M.step ⟨qa.toState, h, inT, scrT, outT⟩
    let qEnd := match c'.state with
      | .halt => qHalt | .limit => qNext .limit | .work i => qNext (.work i)
    let headEnd := match c'.state with
      | .halt => unaryTape h | .limit => unaryTape c'.head | .work _ => unaryTape c'.head
    Seg T origIn
      (StepTapeInv tIn tScr tOut tHead bg flags inT scrT outT
        c'.inputTape c'.scratchTape c'.outputTape)
      α qEnd (simTracks tIn tScr tOut tHead bg
        c'.inputTape c'.scratchTape c'.outputTape headEnd) flags := by
  dsimp only
  let res := M.trans qa (inT h) (scrT h) (outT h)
  let inT' := Function.update inT h res.2.1.1
  let scrT' := Function.update scrT h res.2.1.2.1
  let outT' := Function.update outT h res.2.1.2.2
  let P := StepTapeInv tIn tScr tOut tHead bg flags inT scrT outT inT' scrT' outT'
    (M_n := tcmStateCount N f Q)
  have htr0 := simTracks_head hd bg inT scrT outT (unaryTape h)
  have hbg : ∀ (a b c d : ℕ → Bool) t, t ≠ tIn → t ≠ tScr → t ≠ tOut → t ≠ tHead →
      simTracks tIn tScr tOut tHead bg a b c d t = bg t :=
    fun _ _ _ _ _ h1 h2 h3 h4 ↦ simTracks_other _ _ _ _ _ h1 h2 h3 h4
  have mkRead : ∀ {γ : Ordinal.{0}} {q qT qF qRes : Q} {t : Fin N} {b : Bool},
      T.Matches origIn γ q (simTracks tIn tScr tOut tHead bg inT scrT outT (unaryTape h)) flags →
      T.prog q = .readBit t tHead qT qF →
      simTracks tIn tScr tOut tHead bg inT scrT outT (unaryTape h) t h = b →
      (if b then qT else qF) = qRes →
      Seg T origIn P γ qRes (simTracks tIn tScr tOut tHead bg inT scrT outT (unaryTape h)) flags :=
    fun hm0 hp ht hq ↦ by
      obtain ⟨k, hk, hm, hs⟩ := T.step_readBit origIn hm0 hp htr0; rw [ht, hq] at hm
      exact ⟨k, hk, hm, fun β a b ↦ let g := hs β a b
        stepTapeInv_of_eq g.1 g.2.1 g.2.2.2 g.2.2.1 (Or.inl (simTracks_in _ _ _ _ _))
          (Or.inl (simTracks_scr hd _ _ _ _ _)) (Or.inl (simTracks_out hd _ _ _ _ _)) (hbg _ _ _ _)⟩
  have s3 := (((mkRead (qRes := emb (.readScr qa (inT h))) hM (hEmb (.readIn qa))
    (congrFun (simTracks_in _ _ _ _ _) h) (by cases inT h <;> rfl)).trans fun _ hM1 ↦
    mkRead (qRes := emb (.readOut qa (inT h) (scrT h))) hM1 (hEmb (.readScr qa (inT h)))
      (congrFun (simTracks_scr hd _ _ _ _ _) h) (by cases scrT h <;> rfl)).trans fun _ hM2 ↦
    mkRead (qRes := emb (.writeIn qa (inT h) (scrT h) (outT h))) hM2
      (hEmb (.readOut qa (inT h) (scrT h))) (congrFun (simTracks_out hd _ _ _ _ _) h)
      (by cases outT h <;> rfl))
  have s6 := (((s3.trans fun _ hM3 ↦ by
    obtain ⟨k, hk, hm, hs⟩ := T.step_writeBit origIn hM3
      (hEmb (.writeIn qa (inT h) (scrT h) (outT h))) htr0
    rw [simTracks_in, update_simTracks_in] at hm
    exact ⟨k, hk, hm, fun β a b ↦ let g := hs β a b
      stepTapeInv_of_local g.1 g.2.1 g.2.2.1 g.2.2.2.2
        (fun _ ↦ g.2.2.2.1.imp (fun h' ↦ by rwa [simTracks_in] at h')
          (fun h' ↦ h'.trans (Function.update_self h res.2.1.1 inT).symm))
        (fun h' ↦ absurd h' hd.is) (fun h' ↦ absurd h' hd.io) (Or.inl (simTracks_in _ _ _ _ _))
        (Or.inl (simTracks_scr hd _ _ _ _ _)) (Or.inl (simTracks_out hd _ _ _ _ _)) (Or.inl rfl)
        (hbg _ _ _ _)⟩).trans fun _ hM4 ↦ by
    obtain ⟨k, hk, hm, hs⟩ := T.step_writeBit origIn hM4
      (hEmb (.writeScr qa (inT h) (scrT h) (outT h)))
      (simTracks_head hd bg inT' scrT outT (unaryTape h))
    rw [simTracks_scr hd, update_simTracks_scr hd] at hm
    exact ⟨k, hk, hm, fun β a b ↦ let g := hs β a b
      stepTapeInv_of_local g.1 g.2.1 g.2.2.1 g.2.2.2.2 (fun h' ↦ absurd h' hd.is.symm)
        (fun _ ↦ g.2.2.2.1.imp (fun h' ↦ by rwa [simTracks_scr hd] at h')
          (fun h' ↦ h'.trans (Function.update_self h res.2.1.2.1 scrT).symm))
        (fun h' ↦ absurd h' hd.so) (Or.inr (simTracks_in _ _ _ _ _))
        (Or.inl (simTracks_scr hd _ _ _ _ _)) (Or.inl (simTracks_out hd _ _ _ _ _))
        (Or.inr (Or.inl rfl)) (hbg _ _ _ _)⟩).trans fun _ hM5 ↦ by
    obtain ⟨k, hk, hm, hs⟩ := T.step_writeBit origIn hM5
      (hEmb (.writeOut qa (inT h) (scrT h) (outT h)))
      (simTracks_head hd bg inT' scrT' outT (unaryTape h))
    rw [simTracks_out hd, update_simTracks_out hd] at hm
    exact ⟨k, hk, hm, fun β a b ↦ let g := hs β a b
      stepTapeInv_of_local g.1 g.2.1 g.2.2.1 g.2.2.2.2 (fun h' ↦ absurd h' hd.io.symm)
        (fun h' ↦ absurd h' hd.so.symm)
        (fun _ ↦ g.2.2.2.1.imp (fun h' ↦ by rwa [simTracks_out hd] at h')
          (fun h' ↦ h'.trans (Function.update_self h res.2.1.2.2 outT).symm))
        (Or.inr (simTracks_in _ _ _ _ _)) (Or.inr (simTracks_scr hd _ _ _ _ _))
        (Or.inl (simTracks_out hd _ _ _ _ _)) (Or.inr (Or.inr (Or.inl rfl))) (hbg _ _ _ _)⟩)
  have hfinish : ∀ qa' : ITTMActiveState C, Seg T origIn P α
      (match res.2.2 with
        | .stay => qNext qa' | .right => emb (.moveHead qa' true)
        | .left => emb (.moveHead qa' false))
      (simTracks tIn tScr tOut tHead bg inT' scrT' outT' (unaryTape h)) flags →
      Seg T origIn P α (qNext qa')
        (simTracks tIn tScr tOut tHead bg inT' scrT' outT' (unaryTape (res.2.2.move h))) flags := by
    intro qa' sPre; cases hdir : res.2.2 with
    | stay => simpa only [hdir, HeadDir.move_stay] using sPre
    | right =>
      rw [hdir] at sPre; refine sPre.trans fun _ hMa ↦ ?_
      obtain ⟨k, hk, hm, hs⟩ := T.step_inc origIn hMa (hEmb (.moveHead qa' true))
        (simTracks_head hd bg inT' scrT' outT' (unaryTape h))
      rw [update_simTracks_head hd] at hm
      exact ⟨k, hk, by simpa [HeadDir.move_right] using hm, fun β a b ↦ let g := hs β a b
        stepTapeInv_of_local g.1 g.2.1 g.2.2.1 g.2.2.2 (fun h' ↦ absurd h' hd.ih.symm)
          (fun h' ↦ absurd h' hd.sh.symm) (fun h' ↦ absurd h' hd.oh.symm)
          (Or.inr (simTracks_in _ _ _ _ _)) (Or.inr (simTracks_scr hd _ _ _ _ _))
          (Or.inr (simTracks_out hd _ _ _ _ _)) (Or.inr (Or.inr (Or.inr rfl))) (hbg _ _ _ _)⟩
    | left =>
      rw [hdir] at sPre; refine sPre.trans fun _ hMa ↦ ?_; cases h with
      | zero =>
        obtain ⟨k, hk, hm, hs⟩ := T.step_dec_zero origIn hMa (hEmb (.moveHead qa' false))
          (by rw [simTracks_head hd]; rfl)
        exact ⟨k, hk, by simpa [HeadDir.move_left] using hm, fun β a b ↦ let g := hs β a b
          stepTapeInv_of_eq g.1 g.2.1 g.2.2.2 g.2.2.1 (Or.inr (simTracks_in _ _ _ _ _))
            (Or.inr (simTracks_scr hd _ _ _ _ _)) (Or.inr (simTracks_out hd _ _ _ _ _))
            (hbg _ _ _ _)⟩
      | succ v =>
        obtain ⟨k, hk, hm, hs⟩ := T.step_dec_pos origIn hMa (hEmb (.moveHead qa' false))
          (simTracks_head hd bg inT' scrT' outT' (unaryTape (v + 1)))
        rw [update_simTracks_head hd] at hm
        exact ⟨k, hk, by simpa [HeadDir.move_left] using hm, fun β a b ↦ let g := hs β a b
          stepTapeInv_of_local g.1 g.2.1 g.2.2.1 g.2.2.2 (fun h' ↦ absurd h' hd.ih.symm)
            (fun h' ↦ absurd h' hd.sh.symm) (fun h' ↦ absurd h' hd.oh.symm)
            (Or.inr (simTracks_in _ _ _ _ _)) (Or.inr (simTracks_scr hd _ _ _ _ _))
            (Or.inr (simTracks_out hd _ _ _ _ _)) (Or.inr (Or.inr (Or.inr rfl))) (hbg _ _ _ _)⟩
  rw [M.step_active qa h inT scrT outT]
  cases hst : (M.trans qa (inT h) (scrT h) (outT h)).1 with
  | halt => simpa only [hst] using s6
  | limit => exact hfinish .limit (by simpa only [hst] using s6)
  | work i => exact hfinish (.work i) (by simpa only [hst] using s6)

end SimStepGadget

section OrdinalSimulationEngine

private lemma step_micro_local {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {s : TCMMicroState N f Q} {h : ℕ} {inT scrT outT : ℕ → Bool}
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, h, inT, scrT, outT⟩) :
    M.toITTM3.evalConfig input (α + 1) =
      let res := tcmMicroTrans M (some s) (inT h) (scrT h) (outT h)
      ⟨TCMMachine.liftNextState res.1, res.2.2.move h, Function.update inT h res.2.1.1,
        Function.update scrT h res.2.1.2.1, Function.update outT h res.2.1.2.2⟩ := by
  rw [ITTM3.evalConfig_add_one, hc, tcmWork_def, ITTM3.step_work, TCMMachine.toITTM3_def]
  simp only [Equiv.symm_apply_apply]

private lemma liftNextState_some {N f : ℕ} {Q : Type} [Fintype Q] (s : TCMMicroState N f Q) :
    TCMMachine.liftNextState (some s) = tcmWork s := rfl

private lemma tcmGotoWalkR_of_eq_zero {N f : ℕ} {Q : Type} {m : ℕ} (hm : m ≤ f + N)
    (hz : m = 0) (tgt : TCMWalkTarget N Q) : tcmGotoWalkR m hm tgt = .act tgt := by
  subst hz; rfl

private lemma tcmGotoWalkR_of_eq_succ {N f : ℕ} {Q : Type} {m r : ℕ} (hm : m ≤ f + N)
    (hr : m = r + 1) (tgt : TCMWalkTarget N Q) :
    tcmGotoWalkR m hm tgt = .walkR ⟨r, by omega⟩ tgt := by
  subst hr; rfl

private lemma tcmMicroTrans_sweepStart {N f : ℕ} [NeZero N] {Q : Type} (M : TCMMachine N f Q)
    {q : Q} {mask : Fin N → Bool} (hprog : M.prog q = .sweepClear mask) (a b c : Bool) :
    tcmMicroTrans M (some (.at0 (.ready q))) a b c =
      (some (tcmGotoWalkR (f + 1) (by have := NeZero.pos N; omega)
        (.sweepStep q ⟨0, NeZero.pos N⟩)), (a, b, c), .stay) := by
  have hN : 0 < N := NeZero.pos N
  let stay := fun s : TCMMicroState N f Q ↦ (some s, (a, b, c), HeadDir.stay)
  change (match M.prog q with
    | .halt r => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.haltCheck r))
    | .inc r next => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.scanInc next))
    | .dec r qP qZ => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.checkDec qP qZ))
    | .readBit t r qT qF => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.scanRead r t qT qF))
    | .writeBit t r v q' => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.scanWrite r t v q'))
    | .readFlag j qT qF => stay (tcmGotoWalkR (1 + j.val) (by omega) (.branchScr qT qF))
    | .setFlag j v q' => stay (tcmGotoWalkR (1 + j.val) (by omega) (.writeScr v q'))
    | .flashFlag j q' => stay (tcmGotoWalkR (1 + j.val) (by omega) (.flashSet q'))
    | .sweepClear _ => stay (tcmGotoWalkR (f + 1) (by omega) (.sweepStep q ⟨0, hN⟩))) = _
  rw [hprog]

private lemma tcmMicroTrans_sweepStep {N f : ℕ} [NeZero N] {Q : Type} (M : TCMMachine N f Q)
    {q : Q} {mask : Fin N → Bool} (hprog : M.prog q = .sweepClear mask) (t : Fin N)
    (a b c : Bool) :
    tcmMicroTrans M (some (.act (.sweepStep q t))) a b c =
      (some (.act (.sweepStep q (tcmNextTrack t))),
        (a, if mask t then false else b, c), .right) := by
  change (some (TCMMicroState.act (.sweepStep q (tcmNextTrack t))),
    (a, if (match M.prog q with | .sweepClear m => m t | _ => false) then false else b, c),
    HeadDir.right) = _
  rw [hprog]

private lemma nextTrack_mod {N : ℕ} [NeZero N] (m : ℕ) :
    tcmNextTrack (⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩ : Fin N) =
      ⟨(m + 1) % N, Nat.mod_lt (m + 1) (NeZero.pos N)⟩ := by
  rw [tcmNextTrack_def]; have hN : 0 < N := NeZero.pos N
  have hlt : m % N < N := Nat.mod_lt m hN
  split_ifs with h <;> (dsimp at h; ext; dsimp)
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega), Nat.mod_eq_of_lt h]
  · rcases eq_or_ne N 1 with rfl | hne
    · exact (Nat.mod_one (m + 1)).symm
    · rw [Nat.add_mod, show m % N = N - 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < N),
        show N - 1 + 1 = N by omega, Nat.mod_self]

private lemma step_sweepClear_unmasked {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q : Q} {mask : Fin N → Bool} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .sweepClear mask)
    {β : Ordinal.{0}} (hle : α ≤ β) (hlt : β < α + Ordinal.omega0) :
    (M.toITTM3.evalConfig input β).scratchTape 0 = false ∧
    (∀ j : Fin f, (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = flags j) ∧
    (∀ t : Fin N, mask t = false → ∀ i : ℕ,
      (M.toITTM3.evalConfig input β).scratchTape (f + 1 + N * i + t.val) = tracks t i) := by
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp ((Ordinal.sub_lt_of_le hle).mpr hlt)
  have hβ : β = α + (k : Ordinal.{0}) := by rw [← hk, Ordinal.add_sub_cancel_of_le hle]
  subst hβ; have hN : 0 < N := NeZero.pos N
  let tgt : TCMWalkTarget N Q := .sweepStep q ⟨0, hN⟩
  have hwalk : ∀ m ≤ f + 1,
      M.toITTM3.evalConfig input (α + ((1 + m : ℕ) : Ordinal.{0})) =
        ⟨tcmWork (tcmGotoWalkR (f + 1 - m) (by omega) tgt), m, tcmWallTape,
          tcmEncodedTape tracks flags, unaryTape 0⟩ := by
    intro m; induction m with
    | zero =>
      intro _; rw [TCMMachine.matches_def, tcmReadyState_def] at hM
      rw [Nat.add_zero, Nat.cast_one, step_micro_local M input hM]; dsimp only
      rw [tcmMicroTrans_sweepStart M hprog, liftNextState_some, HeadDir.move_stay,
        Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]; rfl
    | succ m ih =>
      intro hm; have hprev := ih (by omega)
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Nat.cast_succ, ← add_assoc,
        step_micro_local M input hprev]; dsimp only
      obtain ⟨r, hr⟩ : ∃ r, f + 1 - m = r + 1 := ⟨f - m, by omega⟩
      have hgt := tcmGotoWalkR_of_eq_succ (f := f) (N := N) (m := f + 1 - m) (by omega) hr tgt
      have hstep : ∀ a b c, tcmMicroTrans M (some (.walkR ⟨r, by omega⟩ tgt)) a b c =
          (some (tcmGotoWalkR (f := f) r (by omega) tgt), (a, b, c), HeadDir.right) :=
        fun _ _ _ ↦ by cases r <;> rfl
      rw [hgt, hstep, liftNextState_some]
      refine ITTM3Config.ext ?_ (HeadDir.move_right m) (Function.update_eq_self _ _)
        (Function.update_eq_self _ _) (Function.update_eq_self _ _)
      have : r = f + 1 - (m + 1) := by omega
      subst this; rfl
  have hsweep : ∀ m : ℕ, ∃ scr : ℕ → Bool,
      M.toITTM3.evalConfig input (α + ((f + 2 + m : ℕ) : Ordinal.{0})) =
        ⟨tcmWork (.act (.sweepStep q ⟨m % N, Nat.mod_lt m hN⟩)), f + 1 + m,
          tcmWallTape, scr, unaryTape 0⟩ ∧
      scr 0 = false ∧ (∀ j : Fin f, scr (1 + j.val) = flags j) ∧
      (∀ t : Fin N, mask t = false → ∀ i : ℕ, scr (f + 1 + N * i + t.val) = tracks t i) := by
    intro m; induction m with
    | zero =>
      have hw := hwalk (f + 1) le_rfl
      rw [show 1 + (f + 1) = f + 2 + 0 by omega,
        tcmGotoWalkR_of_eq_zero (by omega) (by omega) tgt] at hw
      exact ⟨tcmEncodedTape tracks flags, by simpa [tgt] using hw, tcmEncodedTape_zero _ _,
        fun j ↦ tcmEncodedTape_flag _ _ j, fun t _ i ↦ tcmEncodedTape_track _ _ t i⟩
    | succ m ih =>
      obtain ⟨scr, hc, h0, hfl, htr⟩ := ih
      rw [show f + 2 + (m + 1) = (f + 2 + m) + 1 by omega, Nat.cast_succ, ← add_assoc,
        step_micro_local M input hc]; dsimp only
      let tm : Fin N := ⟨m % N, Nat.mod_lt m hN⟩
      rw [tcmMicroTrans_sweepStep M hprog tm, liftNextState_some]
      refine ⟨Function.update scr (f + 1 + m) (if mask tm then false else scr (f + 1 + m)),
        ITTM3Config.ext (congrArg tcmWork (congrArg TCMMicroState.act
          (congrArg (TCMWalkTarget.sweepStep q) (nextTrack_mod m))))
          (by dsimp only; rw [HeadDir.move_right]; omega)
          (Function.update_eq_self _ _) rfl (Function.update_eq_self _ _),
        by rw [Function.update_of_ne (by omega)]; exact h0,
        fun j ↦ by rw [Function.update_of_ne (by have := j.isLt; omega)]; exact hfl j,
        fun t hmt i ↦ ?_⟩
      by_cases heq : f + 1 + N * i + t.val = f + 1 + m
      · have hm_eq : m = N * i + t.val := by omega
        have htm : tm = t := by
          ext; change m % N = t.val; rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        rw [heq, Function.update_self, htm, hmt]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← heq]; exact htr t hmt i
      · rw [Function.update_of_ne heq]; exact htr t hmt i
  have hbase : tcmEncodedTape tracks flags 0 = false ∧
      (∀ j : Fin f, tcmEncodedTape tracks flags (1 + j.val) = flags j) ∧
      (∀ t : Fin N, mask t = false → ∀ i : ℕ,
        tcmEncodedTape tracks flags (f + 1 + N * i + t.val) = tracks t i) :=
    ⟨tcmEncodedTape_zero tracks flags, fun j ↦ tcmEncodedTape_flag tracks flags j,
      fun t _ i ↦ tcmEncodedTape_track tracks flags t i⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [Nat.cast_zero, add_zero, hM.scratchTape_eq]; exact hbase
  · by_cases hkw : k ≤ f + 1
    · have hw := hwalk (k - 1) (by omega)
      rw [show 1 + (k - 1) = k by omega] at hw; rw [hw]; exact hbase
    · obtain ⟨scr, hc, h0, hfl, htr⟩ := hsweep (k - (f + 2))
      rw [show f + 2 + (k - (f + 2)) = k by omega] at hc; rw [hc]; exact ⟨h0, hfl, htr⟩

/-- Executes a limit-ordinal reset sequence (`limDispatch` → clear macro flag `flMacro` →
`sweepClear mask` → `limDispatch` to `qResume`), keeping all unmasked tracks and background flags
constant throughout `[S, b)`. -/
theorem limReset_run {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (flMacro : Fin f) (mask : Fin N → Bool)
    (qLimClear qLimSweep qResume : Q) (bgFlags : Fin f → Bool) (hfl0 : bgFlags flMacro = false)
    (hLimClear : T.prog qLimClear = .setFlag flMacro false qLimSweep)
    (hLimSweep : T.prog qLimSweep = .sweepClear mask)
    (hDispT : ∀ fl : Fin f → Bool, fl flMacro = true → (∀ j ≠ flMacro, fl j = bgFlags j) →
      T.limDispatch fl = qLimClear)
    (hDispF : ∀ fl : Fin f → Bool, fl flMacro = false → (∀ j ≠ flMacro, fl j = bgFlags j) →
      T.limDispatch fl = qResume)
    {S : Ordinal.{0}} {trL : Fin N → ℕ → Bool} {flL : Fin f → Bool}
    (hS_cfg : T.toITTM3.evalConfig origIn S =
      ⟨.limit, 0, tcmWallTape, tcmEncodedTape trL flL, unaryTape 0⟩)
    (hflL_m : flL flMacro = true) (hflL_bg : ∀ j ≠ flMacro, flL j = bgFlags j) :
    ∃ b : Ordinal.{0}, S < b ∧
      T.Matches origIn b qResume (fun t i ↦ if mask t then false else trL t i) bgFlags ∧
      ∀ β, S ≤ β → β < b →
        (T.toITTM3.evalConfig origIn β).state ≠ .halt ∧
        (T.toITTM3.evalConfig origIn β).inputTape = tcmWallTape ∧
        (T.toITTM3.evalConfig origIn β).outputTape = unaryTape 0 ∧
        (T.toITTM3.evalConfig origIn β).scratchTape 0 = false ∧
        (∀ j ≠ flMacro, (T.toITTM3.evalConfig origIn β).scratchTape (1 + j.val) = bgFlags j) ∧
        (∀ t, mask t = false → ∀ p,
          (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + t.val) = trL t p) := by
  obtain ⟨hD1, hsD1⟩ := T.step_limDispatch origIn hS_cfg
  rw [hDispT flL hflL_m hflL_bg] at hD1
  obtain ⟨k1, _, hF1, hsF1⟩ := T.step_setFlag origIn hD1 hLimClear
  have hfl_eq : Function.update flL flMacro false = bgFlags := funext fun j ↦ by
    by_cases hj : j = flMacro
    · subst hj; simp [hfl0]
    · rw [Function.update_of_ne hj, hflL_bg j hj]
  rw [hfl_eq] at hF1
  let S₁ := S + (TCMMachine.limDispatchSteps f : Ordinal.{0}) + (k1 : Ordinal.{0})
  obtain ⟨hsSw, _, hSwLim⟩ := T.step_sweepClear origIn hF1 hLimSweep
  obtain ⟨hD2, hsD2⟩ := T.step_limDispatch origIn hSwLim
  rw [hDispF bgFlags hfl0 (fun _ _ ↦ rfl)] at hD2
  let b := S₁ + Ordinal.omega0 + (TCMMachine.limDispatchSteps f : Ordinal.{0})
  refine ⟨b, ((le_self_add.trans le_self_add : S ≤ S₁).trans_lt
    (lt_add_of_pos_right _ Ordinal.omega0_pos)).trans_le le_self_add, hD2, fun β hlo hhi ↦ ?_⟩
  rcases lt_or_ge β (S + (TCMMachine.limDispatchSteps f : Ordinal.{0})) with h1 | h1
  · have g := hsD1 β hlo h1
    exact ⟨g.1, g.2.1, g.2.2.2, by rw [g.2.2.1, tcmEncodedTape_zero],
      fun j hj ↦ by rw [g.2.2.1, tcmEncodedTape_flag, hflL_bg j hj],
      fun t _ p ↦ by rw [g.2.2.1, tcmEncodedTape_track]⟩
  · rcases lt_or_ge β S₁ with h2 | h2
    · have g := hsF1 β h1 h2; have ho := g.2.2.2.2
      exact ⟨g.1, g.2.1, g.2.2.1, by rw [ho 0 (by omega), tcmEncodedTape_zero],
        fun j hj ↦ by rw [ho _ (fun h ↦ hj (Fin.ext (by omega))), tcmEncodedTape_flag,
          hflL_bg j hj],
        fun t _ p ↦ by rw [ho _ (by have := flMacro.isLt; omega), tcmEncodedTape_track]⟩
    · rcases lt_or_ge β (S₁ + Ordinal.omega0) with h3 | h3
      · have g := hsSw β h2 h3
        obtain ⟨hu0, hufl, hutr⟩ := step_sweepClear_unmasked T origIn hF1 hLimSweep h2 h3
        exact ⟨g.1, g.2.1, g.2.2, hu0, fun j _ ↦ hufl j, hutr⟩
      · have g := hsD2 β h3 hhi
        exact ⟨g.1, g.2.1, g.2.2.2, by rw [g.2.2.1, tcmEncodedTape_zero],
          fun j _ ↦ by rw [g.2.2.1, tcmEncodedTape_flag],
          fun t hmt p ↦ by rw [g.2.2.1, tcmEncodedTape_track]; simp [hmt]⟩

/-- General transfinite ordinal-clock induction: constructs a strictly monotone simulation clock
`τ : Ordinal.{0} → Ordinal.{0}` with `τ 0 = α₀` maintaining `Ready α (τ α)` and non-halting on
`[α₀, τ α)` across every initial segment where `Active` holds. -/
theorem simClock_run {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (α₀ : Ordinal.{0})
    (Active : Ordinal.{0} → Prop) (Ready : Ordinal.{0} → Ordinal.{0} → Prop)
    (SuccInv : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop)
    (LimInv : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop)
    (h0 : Active 0 → Ready 0 α₀)
    (hSucc : ∀ γ a, Active γ → Active (γ + 1) → Ready γ a →
      ∃ k : ℕ, 0 < k ∧ Ready (γ + 1) (a + (k : Ordinal.{0})) ∧
        (∀ β, a ≤ β → β < a + (k : Ordinal.{0}) →
          (T.toITTM3.evalConfig origIn β).state ≠ .halt) ∧
        SuccInv γ a (a + (k : Ordinal.{0})))
    (hLim : ∀ L, Order.IsSuccLimit L → ∀ τ : Ordinal.{0} → Ordinal.{0},
      StrictMono τ → τ 0 = α₀ → (∀ γ < L, Active γ) → Active L →
      (∀ γ < L, Ready γ (τ γ) ∧ SuccInv γ (τ γ) (τ (γ + 1))) →
      (∀ μ < L, Order.IsSuccLimit μ → LimInv μ (⨆ x : Set.Iio μ, τ x.1) (τ μ)) →
      ∃ b : Ordinal.{0}, (⨆ x : Set.Iio L, τ x.1) < b ∧ Ready L b ∧
        (∀ β, (⨆ x : Set.Iio L, τ x.1) ≤ β → β < b →
          (T.toITTM3.evalConfig origIn β).state ≠ .halt) ∧
        LimInv L (⨆ x : Set.Iio L, τ x.1) b) :
    ∃ τ : Ordinal.{0} → Ordinal.{0}, StrictMono τ ∧ τ 0 = α₀ ∧
      ∀ α, (∀ γ ≤ α, Active γ) →
        Ready α (τ α) ∧
        (∀ β, α₀ ≤ β → β < τ α → (T.toITTM3.evalConfig origIn β).state ≠ .halt) := by
  classical
  let PS (γ t : Ordinal.{0}) (k : ℕ) := 0 < k ∧ Ready (γ + 1) (t + (k : Ordinal.{0})) ∧
    (∀ β, t ≤ β → β < t + (k : Ordinal.{0}) → (T.toITTM3.evalConfig origIn β).state ≠ .halt) ∧
    SuccInv γ t (t + (k : Ordinal.{0}))
  let PL (L S b : Ordinal.{0}) := S < b ∧ Ready L b ∧
    (∀ β, S ≤ β → β < b → (T.toITTM3.evalConfig origIn β).state ≠ .halt) ∧ LimInv L S b
  let τ : Ordinal.{0} → Ordinal.{0} := fun o ↦ Ordinal.limitRecOn o α₀
    (fun γ t ↦ if h : ∃ k, PS γ t k then t + (Nat.find h : Ordinal.{0}) else t + 1)
    (fun L _ ih ↦ let S := ⨆ x : Set.Iio L, ih x.1 x.2
      if h : ∃ b, PL L S b then Classical.choose h else S + 1)
  have hτ0 : τ 0 = α₀ := Ordinal.limitRecOn_zero _ _ _
  have hτS : ∀ γ, τ (γ + 1) =
      if h : ∃ k, PS γ (τ γ) k then τ γ + (Nat.find h : Ordinal.{0}) else τ γ + 1 := fun γ ↦
    Ordinal.limitRecOn_add_one γ _ _ _
  have hτL : ∀ L (hL : Order.IsSuccLimit L), τ L =
      let S := ⨆ x : Set.Iio L, τ x.1
      if h : ∃ b, PL L S b then Classical.choose h else S + 1 := fun L hL ↦
    Ordinal.limitRecOn_limit L _ _ _ hL
  have hmono : StrictMono τ := strictMono_of_step_lt
    (fun γ ↦ by rw [hτS]; split_ifs with h
                · exact lt_add_of_pos_right _ (by exact_mod_cast (Nat.find_spec h).1)
                · exact Order.lt_succ (τ γ))
    (fun L hL ↦ by rw [hτL L hL]; dsimp only; split_ifs with h
                   · exact (Classical.choose_spec h).1
                   · exact Order.lt_succ _)
  have hmain : ∀ α, (∀ γ ≤ α, Active γ) → Ready α (τ α) ∧
      (∀ β, α₀ ≤ β → β < τ α → (T.toITTM3.evalConfig origIn β).state ≠ .halt) ∧
      (∀ γ < α, SuccInv γ (τ γ) (τ (γ + 1))) ∧
      (∀ μ ≤ α, Order.IsSuccLimit μ → LimInv μ (⨆ x : Set.Iio μ, τ x.1) (τ μ)) := by
    intro α; induction α using Ordinal.limitRecOn with
    | zero =>
      intro hA
      exact ⟨hτ0 ▸ h0 (hA 0 le_rfl), fun β h1 h2 ↦ absurd (hτ0 ▸ h2) (not_lt_of_ge h1),
        fun γ hγ ↦ absurd hγ not_lt_bot,
        fun μ hμ hμL ↦ absurd (le_antisymm hμ bot_le ▸ hμL) (by simp [Ordinal.isSuccLimit_iff])⟩
    | add_one γ ih =>
      intro hA
      obtain ⟨hR, hNH, hS, hL⟩ := ih (fun δ hδ ↦ hA δ (hδ.trans (Order.le_succ γ)))
      have hex : ∃ k, PS γ (τ γ) k := hSucc γ (τ γ) (hA γ (Order.le_succ γ)) (hA (γ + 1) le_rfl) hR
      have hτ' : τ (γ + 1) = τ γ + (Nat.find hex : Ordinal.{0}) := by rw [hτS, dite_eq_left hex]
      obtain ⟨_, hR', hNH', hS'⟩ := Nat.find_spec hex; rw [← hτ'] at hR' hNH' hS'
      refine ⟨hR', fun β hlo hhi ↦ ?_, fun δ hδ ↦ ?_, fun μ hμ hμL ↦ ?_⟩
      · rcases lt_or_ge β (τ γ) with h1 | h1
        · exact hNH β hlo h1
        · exact hNH' β h1 hhi
      · rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hδ) with hlt | rfl
        · exact hS δ hlt
        · exact hS'
      · rcases lt_or_eq_of_le hμ with hlt | rfl
        · exact hL μ (Order.lt_add_one_iff.mp hlt) hμL
        · exact absurd hμL (Order.not_isSuccLimit_succ γ)
    | limit L hL ih =>
      intro hA
      have hIH : ∀ γ < L, Ready γ (τ γ) ∧ SuccInv γ (τ γ) (τ (γ + 1)) := fun γ hγ ↦ by
        have hγ1 : γ + 1 < L := by simpa only [Order.succ_eq_add_one] using hL.succ_lt hγ
        exact ⟨(ih γ hγ (fun δ hδ ↦ hA δ (hδ.trans hγ.le))).1,
          (ih (γ + 1) hγ1 (fun δ hδ ↦ hA δ (hδ.trans hγ1.le))).2.2.1 γ (Order.lt_succ γ)⟩
      have hLimPrev : ∀ μ < L, Order.IsSuccLimit μ →
          LimInv μ (⨆ x : Set.Iio μ, τ x.1) (τ μ) := fun μ hμ hμL ↦
        (ih μ hμ (fun δ hδ ↦ hA δ (hδ.trans hμ.le))).2.2.2 μ le_rfl hμL
      have hex : ∃ b, PL L (⨆ x : Set.Iio L, τ x.1) b :=
        hLim L hL τ hmono hτ0 (fun γ hγ ↦ hA γ hγ.le) (hA L le_rfl) hIH hLimPrev
      have hτ' : τ L = Classical.choose hex := by rw [hτL L hL]; exact dite_eq_left hex
      obtain ⟨_, hR', hNH', hL'⟩ := Classical.choose_spec hex; rw [← hτ'] at hR' hNH' hL'
      refine ⟨hR', fun β hlo hhi ↦ ?_, fun γ hγ ↦ (hIH γ hγ).2, fun μ hμ hμL ↦ ?_⟩
      · rcases lt_or_ge β (⨆ x : Set.Iio L, τ x.1) with h1 | h1
        · obtain ⟨⟨γ, hγL⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp h1
          exact (ih γ hγL (fun δ hδ ↦ hA δ (hδ.trans hγL.le))).2.1 β hlo hlt
        · exact hNH' β h1 hhi
      · rcases lt_or_eq_of_le hμ with hlt | rfl
        · exact hLimPrev μ hlt hμL
        · exact hL'
  exact ⟨τ, hmono, hτ0, fun α hA ↦ let h := hmain α hA; ⟨h.1, h.2.1⟩⟩

private def PhaseReady {N f C : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (M : ITTM3 C) (simIn : ℕ → Bool)
    (tIn tScr tOut tHead : Fin N) (emb : ITTMSimStepState C → Q)
    (bg : Fin N → ℕ → Bool) (bgFlags : Fin f → Bool) (γ a : Ordinal.{0}) : Prop :=
  ∃ qa : ITTMActiveState C, (M.evalConfig simIn γ).state = qa.toState ∧
    T.Matches origIn a (emb (.readIn qa))
      (simTracks tIn tScr tOut tHead bg (M.evalConfig simIn γ).inputTape
        (M.evalConfig simIn γ).scratchTape (M.evalConfig simIn γ).outputTape
        (unaryTape (M.evalConfig simIn γ).head)) bgFlags

private structure PhaseConst {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (tIn tScr tOut tHead : Fin N) (flMacro : Fin f)
    (bg : Fin N → ℕ → Bool) (bgFlags : Fin f → Bool) (β : Ordinal.{0}) : Prop where
  wall : (T.toITTM3.evalConfig origIn β).inputTape = tcmWallTape
  out0 : (T.toITTM3.evalConfig origIn β).outputTape = unaryTape 0
  scr0 : (T.toITTM3.evalConfig origIn β).scratchTape 0 = false
  flags : ∀ j ≠ flMacro, (T.toITTM3.evalConfig origIn β).scratchTape (1 + j.val) = bgFlags j
  bg_ok : ∀ t, t ≠ tIn → t ≠ tScr → t ≠ tOut → t ≠ tHead →
    ∀ p, (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + t.val) = bg t p

private structure PhaseSuccInv {N f C : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (M : ITTM3 C) (simIn : ℕ → Bool)
    (tIn tScr tOut tHead : Fin N) (flMacro : Fin f)
    (bg : Fin N → ℕ → Bool) (bgFlags : Fin f → Bool) (γ a b : Ordinal.{0}) : Prop where
  flashed : ∃ βf, a ≤ βf ∧ βf < b ∧
    (T.toITTM3.evalConfig origIn βf).scratchTape (1 + flMacro.val) = true
  const : ∀ β, a ≤ β → β < b → PhaseConst T origIn tIn tScr tOut tHead flMacro bg bgFlags β
  in_ok : ∀ β, a ≤ β → β < b → ∀ p,
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tIn.val) =
      (M.evalConfig simIn γ).inputTape p ∨
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tIn.val) =
      (M.evalConfig simIn (γ + 1)).inputTape p
  scr_ok : ∀ β, a ≤ β → β < b → ∀ p,
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tScr.val) =
      (M.evalConfig simIn γ).scratchTape p ∨
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tScr.val) =
      (M.evalConfig simIn (γ + 1)).scratchTape p
  out_ok : ∀ β, a ≤ β → β < b → ∀ p,
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tOut.val) =
      (M.evalConfig simIn γ).outputTape p ∨
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tOut.val) =
      (M.evalConfig simIn (γ + 1)).outputTape p

private structure PhaseLimInv {N f C : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (M : ITTM3 C) (simIn : ℕ → Bool)
    (tIn tScr tOut tHead : Fin N) (flMacro : Fin f)
    (bg : Fin N → ℕ → Bool) (bgFlags : Fin f → Bool) (L a b : Ordinal.{0}) : Prop where
  const : ∀ β, a ≤ β → β < b → PhaseConst T origIn tIn tScr tOut tHead flMacro bg bgFlags β
  in_ok : ∀ β, a ≤ β → β < b → ∀ p,
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tIn.val) =
      (M.evalConfig simIn L).inputTape p
  scr_ok : ∀ β, a ≤ β → β < b → ∀ p,
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tScr.val) =
      (M.evalConfig simIn L).scratchTape p
  out_ok : ∀ β, a ≤ β → β < b → ∀ p,
    (T.toITTM3.evalConfig origIn β).scratchTape (f + 1 + N * p + tOut.val) =
      (M.evalConfig simIn L).outputTape p

private lemma simPhase_hSucc {N f C : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (M : ITTM3 C) (simIn : ℕ → Bool)
    {tIn tScr tOut tHead : Fin N} (hd : Distinct4 tIn tScr tOut tHead) (flMacro : Fin f)
    (emb : ITTMSimStepState C → Q) (qFlash : ITTMActiveState C → Q) (qHalt : Q)
    (bg : Fin N → ℕ → Bool) (bgFlags : Fin f → Bool) (hfl0 : bgFlags flMacro = false)
    (hEmb : ∀ s, T.prog (emb s) = ittmSimStepInstr M tIn tScr tOut tHead emb qFlash qHalt s)
    (hFlash : ∀ qa, T.prog (qFlash qa) = .flashFlag flMacro (emb (.readIn qa)))
    (γ a : Ordinal.{0}) (hA1 : (M.evalConfig simIn (γ + 1)).state ≠ .halt)
    (hR : PhaseReady T origIn M simIn tIn tScr tOut tHead emb bg bgFlags γ a) :
    ∃ k : ℕ, 0 < k ∧
      PhaseReady T origIn M simIn tIn tScr tOut tHead emb bg bgFlags (γ + 1)
        (a + (k : Ordinal.{0})) ∧
      (∀ β, a ≤ β → β < a + (k : Ordinal.{0}) → (T.toITTM3.evalConfig origIn β).state ≠ .halt) ∧
      PhaseSuccInv T origIn M simIn tIn tScr tOut tHead flMacro bg bgFlags γ a
        (a + (k : Ordinal.{0})) := by
  obtain ⟨qa, hst, hM⟩ := hR
  obtain ⟨k1, hk1, hM1, hS1⟩ := simStep_run T origIn M hd emb qFlash qHalt hEmb hM
  have hcfg : M.evalConfig simIn (γ + 1) =
      M.step ⟨qa.toState, (M.evalConfig simIn γ).head, (M.evalConfig simIn γ).inputTape,
        (M.evalConfig simIn γ).scratchTape, (M.evalConfig simIn γ).outputTape⟩ := by
    rw [ITTM3.evalConfig_add_one]; congr 1; exact ITTM3Config.ext hst rfl rfl rfl rfl
  rw [← hcfg] at hM1 hS1
  obtain ⟨qa', hst'⟩ := active_of_state_ne_halt hA1; rw [hst'] at hM1
  have hqeq : (match (motive := ITTMState C → Q) qa'.toState with
      | .halt => qHalt | .limit => qFlash .limit | .work i => qFlash (.work i)) = qFlash qa' := by
    cases qa' <;> rfl
  have hheq : (match (motive := ITTMState C → ℕ → Bool) qa'.toState with
      | .halt => unaryTape (M.evalConfig simIn γ).head
      | .limit => unaryTape (M.evalConfig simIn (γ + 1)).head
      | .work _ => unaryTape (M.evalConfig simIn (γ + 1)).head) =
      unaryTape (M.evalConfig simIn (γ + 1)).head := by cases qa' <;> rfl
  rw [hqeq, hheq] at hM1
  obtain ⟨k2, hk2, hM2, ⟨βf, hβf1, hβf2, hβf3⟩, hS2⟩ := T.step_flashFlag origIn hM1 (hFlash qa')
  rw [show Function.update bgFlags flMacro false = bgFlags by rw [← hfl0, Function.update_eq_self]]
    at hM2
  refine ⟨k1 + k2, by omega, ⟨qa', hst', by simpa only [Nat.cast_add, ← add_assoc] using hM2⟩,
    fun β h1 h2 ↦ ?_,
    ⟨⟨βf, le_self_add.trans hβf1, by rw [Nat.cast_add, ← add_assoc]; exact hβf2, hβf3⟩,
      fun β h1 h2 ↦ ?_, fun β h1 h2 p ↦ ?_, fun β h1 h2 p ↦ ?_, fun β h1 h2 p ↦ ?_⟩⟩
  · rw [Nat.cast_add, ← add_assoc] at h2
    rcases lt_or_ge β (a + (k1 : Ordinal.{0})) with hl | hg
    · exact (hS1 β h1 hl).ne_halt
    · exact (hS2 β hg h2).1
  · rw [Nat.cast_add, ← add_assoc] at h2
    rcases lt_or_ge β (a + (k1 : Ordinal.{0})) with hl | hg
    · have g := hS1 β h1 hl; exact ⟨g.wall, g.out0, g.scr0, fun j _ ↦ g.flags_ok j, g.bg_ok⟩
    · have g := hS2 β hg h2
      exact ⟨g.2.1, g.2.2.1, by rw [g.2.2.2 0 (by omega), tcmEncodedTape_zero],
        fun j hj ↦ by rw [g.2.2.2 (1 + j.val) (fun h ↦ hj (Fin.ext (by omega))),
          tcmEncodedTape_flag],
        fun t a1 a2 a3 a4 p ↦ by rw [g.2.2.2 _ (by have := flMacro.isLt; omega),
          tcmEncodedTape_track, simTracks_other _ _ _ _ _ a1 a2 a3 a4]⟩
  · rw [Nat.cast_add, ← add_assoc] at h2
    rcases lt_or_ge β (a + (k1 : Ordinal.{0})) with hl | hg
    · exact (hS1 β h1 hl).tIn_ok p
    · exact Or.inr (by rw [(hS2 β hg h2).2.2.2 _ (by have := flMacro.isLt; omega),
        tcmEncodedTape_track, simTracks_in])
  · rw [Nat.cast_add, ← add_assoc] at h2
    rcases lt_or_ge β (a + (k1 : Ordinal.{0})) with hl | hg
    · exact (hS1 β h1 hl).tScr_ok p
    · exact Or.inr (by rw [(hS2 β hg h2).2.2.2 _ (by have := flMacro.isLt; omega),
        tcmEncodedTape_track, simTracks_scr hd])
  · rw [Nat.cast_add, ← add_assoc] at h2
    rcases lt_or_ge β (a + (k1 : Ordinal.{0})) with hl | hg
    · exact (hS1 β h1 hl).tOut_ok p
    · exact Or.inr (by rw [(hS2 β hg h2).2.2.2 _ (by have := flMacro.isLt; omega),
        tcmEncodedTape_track, simTracks_out hd])

private lemma simPhase_hLim {N f C : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (M : ITTM3 C) (simIn : ℕ → Bool)
    {tIn tScr tOut tHead : Fin N} (hd : Distinct4 tIn tScr tOut tHead) (flMacro : Fin f)
    (emb : ITTMSimStepState C → Q) (qLimClear qLimSweep : Q)
    (bg : Fin N → ℕ → Bool) (bgFlags : Fin f → Bool) (hfl0 : bgFlags flMacro = false)
    (hLimClear : T.prog qLimClear = .setFlag flMacro false qLimSweep)
    (hLimSweep : T.prog qLimSweep = .sweepClear (fun t ↦ decide (t = tHead)))
    (hDispT : ∀ fl : Fin f → Bool, fl flMacro = true → (∀ j ≠ flMacro, fl j = bgFlags j) →
      T.limDispatch fl = qLimClear)
    (hDispF : ∀ fl : Fin f → Bool, fl flMacro = false → (∀ j ≠ flMacro, fl j = bgFlags j) →
      T.limDispatch fl = emb (.readIn .limit))
    (L : Ordinal.{0}) (hL : Order.IsSuccLimit L) (τ : Ordinal.{0} → Ordinal.{0})
    (hmono : StrictMono τ)
    (hIH : ∀ γ < L, PhaseReady T origIn M simIn tIn tScr tOut tHead emb bg bgFlags γ (τ γ) ∧
      PhaseSuccInv T origIn M simIn tIn tScr tOut tHead flMacro bg bgFlags γ (τ γ) (τ (γ + 1)))
    (hLP : ∀ μ < L, Order.IsSuccLimit μ →
      PhaseLimInv T origIn M simIn tIn tScr tOut tHead flMacro bg bgFlags μ
        (⨆ x : Set.Iio μ, τ x.1) (τ μ)) :
    ∃ b : Ordinal.{0}, (⨆ x : Set.Iio L, τ x.1) < b ∧
      PhaseReady T origIn M simIn tIn tScr tOut tHead emb bg bgFlags L b ∧
      (∀ β, (⨆ x : Set.Iio L, τ x.1) ≤ β → β < b →
        (T.toITTM3.evalConfig origIn β).state ≠ .halt) ∧
      PhaseLimInv T origIn M simIn tIn tScr tOut tHead flMacro bg bgFlags L
        (⨆ x : Set.Iio L, τ x.1) b := by
  let S := ⨆ x : Set.Iio L, τ x.1
  have hSL : Order.IsSuccLimit S := isSuccLimit_iSup_Iio hL τ (fun γ _ ↦ hmono (Order.lt_succ γ))
  have hτ0S : τ 0 < S := calc τ 0 < τ (0 + 1) := hmono (Order.lt_succ 0)
    _ = τ 1 := by rw [zero_add]
    _ ≤ S := Ordinal.le_iSup (fun x : Set.Iio L ↦ τ x.1) ⟨1, by simpa using hL.succ_lt hL.bot_lt⟩
  have hconst : ∀ δ, τ 0 ≤ δ → δ < S →
      PhaseConst T origIn tIn tScr tOut tHead flMacro bg bgFlags δ := fun δ hlo hhi ↦
    forall_of_bracket hmono
      (fun γ hγ1 d h1 h2 ↦ (hIH γ ((Order.lt_succ γ).trans hγ1)).2.const d h1 h2)
      (fun μ hμ hμL d h1 h2 ↦ (hLP μ hμ hμL).const d h1 h2) hlo hhi
  let scrL := (T.toITTM3.evalConfig origIn S).scratchTape
  have hscr0 : scrL 0 = false := T.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq
    origIn hSL 0 ⟨τ 0, hτ0S, fun d h1 h2 ↦ (hconst d h1 h2).scr0⟩
  let flL : Fin f → Bool := fun j ↦ scrL (1 + j.val)
  let trL : Fin N → ℕ → Bool := fun t p ↦ scrL (f + 1 + N * p + t.val)
  have hS_cfg : T.toITTM3.evalConfig origIn S =
      ⟨.limit, 0, tcmWallTape, tcmEncodedTape trL flL, unaryTape 0⟩ :=
    ITTM3Config.ext (T.toITTM3.evalConfig_state_of_isSuccLimit origIn hSL)
      (T.toITTM3.evalConfig_head_of_isSuccLimit origIn hSL)
      (funext fun p ↦ T.toITTM3.evalConfig_inputTape_of_isSuccLimit_of_eventually_eq origIn hSL p
        ⟨τ 0, hτ0S, fun d h1 h2 ↦ congrFun (hconst d h1 h2).wall p⟩)
      (eq_tcmEncodedTape_of_zero_false scrL hscr0)
      (funext fun p ↦ T.toITTM3.evalConfig_outputTape_of_isSuccLimit_of_eventually_eq origIn hSL p
        ⟨τ 0, hτ0S, fun d h1 h2 ↦ congrFun (hconst d h1 h2).out0 p⟩)
  have hflL_bg : ∀ j ≠ flMacro, flL j = bgFlags j := fun j hj ↦
    T.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq origIn hSL (1 + j.val)
      ⟨τ 0, hτ0S, fun d h1 h2 ↦ (hconst d h1 h2).flags j hj⟩
  have hflL_m : flL flMacro = true := by
    have : Nonempty (Set.Iio S) := ⟨⟨0, hSL.bot_lt⟩⟩
    change (T.toITTM3.evalConfig origIn S).scratchTape (1 + flMacro.val) = true
    rw [T.toITTM3.evalConfig_scratchTape_of_isSuccLimit origIn hSL, bool_limsup_atTop_eq_true_iff]
    rintro ⟨b, hb⟩; obtain ⟨⟨γ, hγL⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp hb
    have hγ1 : γ + 1 < L := by simpa only [Order.succ_eq_add_one] using hL.succ_lt hγL
    obtain ⟨βf, h1, h2, h3⟩ := (hIH γ hγL).2.flashed
    exact ⟨⟨βf, h2.trans_le (Ordinal.le_iSup (fun x : Set.Iio L ↦ τ x.1) ⟨γ + 1, hγ1⟩)⟩,
      hlt.le.trans h1, h3⟩
  have htrL_in : trL tIn = (M.evalConfig simIn L).inputTape := funext fun p ↦ by
    rw [M.evalConfig_inputTape_of_isSuccLimit simIn hL p]
    exact track_limsup_eq_of_bracket T origIn hL hmono tIn
      (fun γ ↦ (M.evalConfig simIn γ).inputTape) p
      (fun γ hγ ↦ let ⟨_, _, hM⟩ := (hIH γ hγ).1
        by rw [hM.scratchTape_eq, tcmEncodedTape_track, simTracks_in])
      (fun γ hγ d h1 h2 ↦ (hIH γ hγ).2.in_ok d h1 h2 p)
      (fun μ hμ hμL d h1 h2 ↦ (hLP μ hμ hμL).in_ok d h1 h2 p)
  have htrL_scr : trL tScr = (M.evalConfig simIn L).scratchTape := funext fun p ↦ by
    rw [M.evalConfig_scratchTape_of_isSuccLimit simIn hL p]
    exact track_limsup_eq_of_bracket T origIn hL hmono tScr
      (fun γ ↦ (M.evalConfig simIn γ).scratchTape) p
      (fun γ hγ ↦ let ⟨_, _, hM⟩ := (hIH γ hγ).1
        by rw [hM.scratchTape_eq, tcmEncodedTape_track, simTracks_scr hd])
      (fun γ hγ d h1 h2 ↦ (hIH γ hγ).2.scr_ok d h1 h2 p)
      (fun μ hμ hμL d h1 h2 ↦ (hLP μ hμ hμL).scr_ok d h1 h2 p)
  have htrL_out : trL tOut = (M.evalConfig simIn L).outputTape := funext fun p ↦ by
    rw [M.evalConfig_outputTape_of_isSuccLimit simIn hL p]
    exact track_limsup_eq_of_bracket T origIn hL hmono tOut
      (fun γ ↦ (M.evalConfig simIn γ).outputTape) p
      (fun γ hγ ↦ let ⟨_, _, hM⟩ := (hIH γ hγ).1
        by rw [hM.scratchTape_eq, tcmEncodedTape_track, simTracks_out hd])
      (fun γ hγ d h1 h2 ↦ (hIH γ hγ).2.out_ok d h1 h2 p)
      (fun μ hμ hμL d h1 h2 ↦ (hLP μ hμ hμL).out_ok d h1 h2 p)
  have htrL_bg : ∀ t, t ≠ tIn → t ≠ tScr → t ≠ tOut → t ≠ tHead → trL t = bg t :=
    fun t a1 a2 a3 a4 ↦ funext fun p ↦
      T.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq origIn hSL
        (f + 1 + N * p + t.val) ⟨τ 0, hτ0S, fun d h1 h2 ↦ (hconst d h1 h2).bg_ok t a1 a2 a3 a4 p⟩
  obtain ⟨b, hSlt, hD2, hseg⟩ := limReset_run T origIn flMacro (fun t ↦ decide (t = tHead))
    qLimClear qLimSweep (emb (.readIn .limit)) bgFlags hfl0 hLimClear hLimSweep hDispT hDispF
    hS_cfg hflL_m hflL_bg
  have htr_sw : (fun t i ↦ if decide (t = tHead) then false else trL t i) =
      simTracks tIn tScr tOut tHead bg (M.evalConfig simIn L).inputTape
        (M.evalConfig simIn L).scratchTape (M.evalConfig simIn L).outputTape (unaryTape 0) := by
    ext t i; by_cases ht : t = tHead
    · subst ht; simp [simTracks_head hd, unaryTape_zero]
    · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : t = tIn
      · subst h1; simp [simTracks_in, htrL_in]
      · by_cases h2 : t = tScr
        · subst h2; simp [simTracks_scr hd, htrL_scr]
        · by_cases h3 : t = tOut
          · subst h3; simp [simTracks_out hd, htrL_out]
          · simp [simTracks_other _ _ _ _ _ h1 h2 h3 ht, htrL_bg t h1 h2 h3 ht]
  rw [htr_sw] at hD2
  exact ⟨b, hSlt, ⟨.limit, M.evalConfig_state_of_isSuccLimit simIn hL, by
      rw [M.evalConfig_head_of_isSuccLimit simIn hL]; exact hD2⟩,
    fun β h1 h2 ↦ (hseg β h1 h2).1,
    ⟨fun β h1 h2 ↦ let g := hseg β h1 h2
      ⟨g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, fun t a1 a2 a3 a4 p ↦ by
        rw [g.2.2.2.2.2 t (by simp [a4]) p, htrL_bg t a1 a2 a3 a4]⟩,
     fun β h1 h2 p ↦ by rw [(hseg β h1 h2).2.2.2.2.2 tIn (by simp [hd.ih]) p, htrL_in],
     fun β h1 h2 p ↦ by rw [(hseg β h1 h2).2.2.2.2.2 tScr (by simp [hd.sh]) p, htrL_scr],
     fun β h1 h2 p ↦ by rw [(hseg β h1 h2).2.2.2.2.2 tOut (by simp [hd.oh]) p, htrL_out]⟩⟩

/-- Complete single-phase simulation theorem for `M : ITTM3 C` inside `T : TCMMachine N f Q`:
if `M` first halts on `simIn` at stage `α`, then `T` reaches `qHalt` at some `δ ≥ α₀` without
halting on `[α₀, δ)` while preserving `M`'s halted tapes and all background tracks/flags; if `M`
does not halt on `simIn`, then `T` never halts at any `β ≥ α₀`. -/
theorem simPhase_run {N f C : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (T : TCMMachine N f Q) (origIn : ℕ → Bool) (M : ITTM3 C) (simIn : ℕ → Bool)
    {tIn tScr tOut tHead : Fin N} (hd : Distinct4 tIn tScr tOut tHead) (flMacro : Fin f)
    (emb : ITTMSimStepState C → Q) (qFlash : ITTMActiveState C → Q)
    (qHalt qLimClear qLimSweep : Q)
    (bg : Fin N → ℕ → Bool) (bgFlags : Fin f → Bool) (hfl0 : bgFlags flMacro = false)
    (hEmb : ∀ s, T.prog (emb s) = ittmSimStepInstr M tIn tScr tOut tHead emb qFlash qHalt s)
    (hFlash : ∀ qa, T.prog (qFlash qa) = .flashFlag flMacro (emb (.readIn qa)))
    (hLimClear : T.prog qLimClear = .setFlag flMacro false qLimSweep)
    (hLimSweep : T.prog qLimSweep = .sweepClear (fun t ↦ decide (t = tHead)))
    (hDispT : ∀ fl : Fin f → Bool, fl flMacro = true → (∀ j ≠ flMacro, fl j = bgFlags j) →
      T.limDispatch fl = qLimClear)
    (hDispF : ∀ fl : Fin f → Bool, fl flMacro = false → (∀ j ≠ flMacro, fl j = bgFlags j) →
      T.limDispatch fl = emb (.readIn .limit))
    {α₀ : Ordinal.{0}} {qa₀ : ITTMActiveState C} (hinit : M.initState = qa₀.toState)
    (hStart : T.Matches origIn α₀ (emb (.readIn qa₀))
      (simTracks tIn tScr tOut tHead bg simIn (unaryTape 0) (unaryTape 0) (unaryTape 0))
      bgFlags) :
    (∀ α, M.FirstHaltsAt simIn α →
      ∃ δ : Ordinal.{0}, α₀ ≤ δ ∧
        (∀ β, α₀ ≤ β → β < δ → (T.toITTM3.evalConfig origIn β).state ≠ .halt) ∧
        ∃ headH : ℕ → Bool, T.Matches origIn δ qHalt
          (simTracks tIn tScr tOut tHead bg (M.evalConfig simIn α).inputTape
            (M.evalConfig simIn α).scratchTape (M.evalConfig simIn α).outputTape headH)
          bgFlags) ∧
    (¬ M.Halts simIn → ∀ β, α₀ ≤ β → (T.toITTM3.evalConfig origIn β).state ≠ .halt) := by
  obtain ⟨τ, hmono, hτ0, hClock⟩ := simClock_run T origIn α₀
    (fun γ ↦ (M.evalConfig simIn γ).state ≠ .halt)
    (PhaseReady T origIn M simIn tIn tScr tOut tHead emb bg bgFlags)
    (PhaseSuccInv T origIn M simIn tIn tScr tOut tHead flMacro bg bgFlags)
    (PhaseLimInv T origIn M simIn tIn tScr tOut tHead flMacro bg bgFlags)
    (fun _ ↦ ⟨qa₀, by simp [hinit], by simpa using hStart⟩)
    (fun γ a _ hA1 hR ↦ simPhase_hSucc T origIn M simIn hd flMacro emb qFlash qHalt bg bgFlags
      hfl0 hEmb hFlash γ a hA1 hR)
    (fun L hL τ hmono _ _ _ hIH hLP ↦ simPhase_hLim T origIn M simIn hd flMacro emb qLimClear
      qLimSweep bg bgFlags hfl0 hLimClear hLimSweep hDispT hDispF L hL τ hmono hIH hLP)
  refine ⟨fun α hα ↦ ?_, fun hnot β hβ ↦ ?_⟩
  · induction α using Ordinal.limitRecOn with
    | zero =>
      exfalso; have hst := hα.1
      rw [ITTM3.evalConfig_zero, ITTM3.initConfig_state, hinit] at hst
      exact ITTMActiveState.toState_ne_halt qa₀ hst
    | add_one γ _ =>
      have hpre : ∀ δ ≤ γ, (M.evalConfig simIn δ).state ≠ .halt := fun δ hδ ↦
        hα.2 δ (Order.lt_add_one_iff.mpr hδ)
      obtain ⟨⟨qa, hst, hM⟩, hNH⟩ := hClock γ hpre
      obtain ⟨k, _, hMk, hSk⟩ := simStep_run T origIn M hd emb qFlash qHalt hEmb hM
      have hcfg : M.evalConfig simIn (γ + 1) =
          M.step ⟨qa.toState, (M.evalConfig simIn γ).head, (M.evalConfig simIn γ).inputTape,
            (M.evalConfig simIn γ).scratchTape, (M.evalConfig simIn γ).outputTape⟩ := by
        rw [ITTM3.evalConfig_add_one]; congr 1; exact ITTM3Config.ext hst rfl rfl rfl rfl
      rw [← hcfg, hα.1] at hMk
      have hle : α₀ ≤ τ γ + (k : Ordinal.{0}) :=
        (hτ0.symm.trans_le (hmono.monotone bot_le)).trans le_self_add
      refine ⟨τ γ + (k : Ordinal.{0}), hle, fun β hlo hhi ↦ ?_,
        unaryTape (M.evalConfig simIn γ).head, by simpa using hMk⟩
      rcases lt_or_ge β (τ γ) with h1 | h1
      · exact hNH β hlo h1
      · exact (hSk β h1 hhi).ne_halt
    | limit L hL _ =>
      exfalso; have hst := hα.1
      rw [M.evalConfig_state_of_isSuccLimit simIn hL] at hst; cases hst
  · have hA : ∀ γ, (M.evalConfig simIn γ).state ≠ .halt := fun γ h ↦
      hnot ((M.halts_iff simIn).mpr ⟨γ, h⟩)
    have hlt : β < τ (β + 1) := (Order.lt_succ β).trans_le (hmono.id_le (β + 1))
    exact (hClock (β + 1) (fun γ _ ↦ hA γ)).2 β hβ hlt

end OrdinalSimulationEngine
