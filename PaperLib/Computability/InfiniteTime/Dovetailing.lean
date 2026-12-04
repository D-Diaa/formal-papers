module

public import PaperLib.Computability.InfiniteTime.CounterMachine
public import PaperLib.Computability.InfiniteTime.PartialFunction
public import Mathlib.Basic.Rel

/-!
# Dovetailing Simultaneous Simulation, Existential Projection, and Graph Uniformization for ITTMs

This module constructs the dovetailing $3$-tape Infinite-Time Turing Machine
`dovetailSearchITTM3 (M : ITTM3 C)` via the Tape-Counter Machine layer
(`TCMMachine 11 3 (DovetailQ C)`), simulating `M` simultaneously on
`unaryTape (Nat.pair x m)` for all $m \in \mathbb{N}$ in parallel ordinal rounds and halting with
output `unaryTape m` for the least $m$ halting at the earliest halting ordinal stage.

## Main declarations

- `DovetailPairStep`, `DovetailPairRet`, `DovetailQ`: finite control state spaces for the
  $11$-track, $3$-flag dovetailing Tape-Counter Machine, with `Fintype` instances.
- `dtX`, `dtIn`, `dtScr`, `dtOut`, `dtHead`, `dtState`, `dtM`, `dtLim`, `dtIdx`, `dtA`, `dtB`,
  `dfInited`, `dfWiping`, `dfMacro`, `dtMaskScratch`, `dtMaskLimit`: canonical track indices,
  global flag indices, and `sweepClear` wipe masks.
- `dovetailSearchTCM`, `dovetailStateCount`, `dovetailSearchITTM3`: the dovetailing
  `TCMMachine 11 3 (DovetailQ C)`, its compiled state budget, and the compiled `ITTM3`.
- `dovetailSearchITTM3_evalPartFun_witness`, `dovetailSearchITTM3_evalPartFun_of_existsUnique`:
  if some copy $m$ halts, `dovetailSearchITTM3 M` halts on `unaryTape x` and outputs
  `unaryTape m` for some halting copy $m$ (specifically the unique $m$ when $\exists! m$).
- `dovetailSearchITTM3_halts_iff`: exact halting equivalence
  `(dovetailSearchITTM3 M).Halts (unaryTape x) ↔ ∃ m : ℕ, M.Halts (unaryTape (Nat.pair x m))`.
- `IsITTMSemiDecidableRel.exists_nat`: unconditional existential projection closure of
  `IsITTMSemiDecidableRel` into `IsITTMSemiDecidableNat`.
- `isITTMComputableUnary_of_graph_mem_isITTMSemiDecidableRel`: unconditional type-$0$
  uniformization (Graph Theorem) showing that any total $g : \mathbb{N} \to \mathbb{N}$ whose graph
  is ITTM-semi-decidable is ITTM-computable on unary tapes.
-/

@[expose] public section

section GenericTCMHelpers

/-- Any scratch tape with cell $0$ equal to `false` can be decoded as `tcmEncodedTape` for its
interleaved tracks and flags when `N > 0`. -/
lemma tcmEncodedTape_of_zero_false {N f : ℕ} [NeZero N] {scr : ℕ → Bool} (h0 : scr 0 = false) :
    scr = tcmEncodedTape (fun (t : Fin N) (i : ℕ) ↦ scr (f + 1 + N * i + t.val))
      (fun (j : Fin f) ↦ scr (1 + j.val)) := by
  ext p
  rw [tcmEncodedTape_def]
  dsimp only
  by_cases hp0 : p = 0
  · subst hp0; simpa using h0
  · simp only [hp0, ↓reduceIte]
    by_cases hpf : p - 1 < f
    · simp only [hpf, ↓reduceDIte]
      congr 1; omega
    · have hN : 0 < N := NeZero.pos N
      simp only [hpf, ↓reduceDIte, hN]
      congr 1
      have hdiv := Nat.div_add_mod (p - (f + 1)) N
      omega

private lemma step_micro_work' {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {s : TCMMicroState N f Q} {h : ℕ} {inT scrT outT : ℕ → Bool}
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, h, inT, scrT, outT⟩) :
    M.toITTM3.evalConfig input (α + 1) =
      let res := tcmMicroTrans M (some s) (inT h) (scrT h) (outT h)
      ⟨TCMMachine.liftNextState res.1, res.2.2.move h, Function.update inT h res.2.1.1,
        Function.update scrT h res.2.1.2.1, Function.update outT h res.2.1.2.2⟩ := by
  rw [ITTM3.evalConfig_add_one, hc, tcmWork_def, ITTM3.step_work, TCMMachine.toITTM3_def]
  simp only [Equiv.symm_apply_apply]

private lemma walkR_const {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (M : TCMMachine N f Q) (input : ℕ → Bool) (tgt : TCMWalkTarget N Q)
    {inT scrT outT : ℕ → Bool} :
    ∀ (m : ℕ) (hm : m ≤ f + N) {α : Ordinal.{0}} {h : ℕ},
      M.toITTM3.evalConfig input α = ⟨tcmWork (tcmGotoWalkR m hm tgt), h, inT, scrT, outT⟩ →
      (M.toITTM3.evalConfig input (α + (m : Ordinal.{0})) =
          ⟨tcmWork (.act tgt), h + m, inT, scrT, outT⟩) ∧
      (∀ k < m, (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).scratchTape = scrT)
  | 0, _, α, h, hc =>
      ⟨by rw [Nat.cast_zero, add_zero]; exact hc, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | k + 1, hm, α, h, hc => by
    have h1 : M.toITTM3.evalConfig input (α + 1) =
        ⟨tcmWork (tcmGotoWalkR k (by omega) tgt), h + 1, inT, scrT, outT⟩ := by
      rw [step_micro_work' M input hc]
      cases k with
      | zero =>
        simp [tcmGotoWalkR_zero, tcmGotoWalkR_succ, tcmMicroTrans_walkR,
          TCMMachine.liftNextState_some]
      | succ k' =>
        simp [tcmGotoWalkR_succ, tcmMicroTrans_walkR, TCMMachine.liftNextState_some]
    have ih := walkR_const M input tgt k (by omega) h1
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [show α + ((k + 1 : ℕ) : Ordinal.{0}) = (α + 1) + (k : Ordinal.{0}) by
        rw [add_assoc]; congr 1; norm_cast; omega]
      rw [ih.1, show h + 1 + k = h + (k + 1) by omega]
    · cases j with
      | zero => rw [Nat.cast_zero, add_zero, hc]
      | succ j' =>
        rw [show α + ((j' + 1 : ℕ) : Ordinal.{0}) = (α + 1) + (j' : Ordinal.{0}) by
          rw [add_assoc]; congr 1; norm_cast; omega]
        exact ih.2 j' (by omega)

private lemma tcmNextTrack_mod' {N : ℕ} [NeZero N] (m : ℕ) :
    tcmNextTrack (⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩ : Fin N) =
      ⟨(m + 1) % N, Nat.mod_lt (m + 1) (NeZero.pos N)⟩ := by
  rw [tcmNextTrack_def]
  have hN : 0 < N := NeZero.pos N
  have hlt : m % N < N := Nat.mod_lt m hN
  split_ifs with h
  · dsimp at h; ext; dsimp
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega), Nat.mod_eq_of_lt h]
  · dsimp at h; ext; dsimp
    rcases eq_or_ne N 1 with rfl | hne
    · exact (Nat.mod_one (m + 1)).symm
    · rw [Nat.add_mod, show m % N = N - 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < N),
        show N - 1 + 1 = N by omega, Nat.mod_self]

private lemma sweepLoop_scr {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}} {q : Q}
    {mask : Fin N → Bool} (hprog : M.prog q = .sweepClear mask) {scr₀ : ℕ → Bool}
    (hc : M.toITTM3.evalConfig input α =
      ⟨tcmWork (.act (.sweepStep q ⟨0, NeZero.pos N⟩)), f + 1, tcmWallTape, scr₀, unaryTape 0⟩) :
    ∀ m : ℕ, M.toITTM3.evalConfig input (α + (m : Ordinal.{0})) =
      ⟨tcmWork (.act (.sweepStep q ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩)), f + 1 + m,
        tcmWallTape, (fun p ↦ if f + 1 ≤ p ∧ p < f + 1 + m then
          if mask ⟨(p - (f + 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ then false else scr₀ p
          else scr₀ p), unaryTape 0⟩ := by
  intro m
  induction m with
  | zero =>
    rw [Nat.cast_zero, add_zero, hc]
    exact ITTM3Config.ext (by congr 1; congr 1; ext; simp) (by simp) rfl
      (funext fun p ↦ by simp) rfl
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, step_micro_work' M input ih]
    simp only [tcmMicroTrans_sweepStep_sweepClear M hprog, TCMMachine.liftNextState_some,
      HeadDir.move_right, Function.update_eq_self]
    refine ITTM3Config.ext (congrArg tcmWork (congrArg TCMMicroState.act
      (congrArg (TCMWalkTarget.sweepStep q) (tcmNextTrack_mod' (N := N) k))))
      (by dsimp; omega) rfl (funext fun p ↦ ?_) rfl
    dsimp only
    rcases eq_or_ne p (f + 1 + k) with rfl | hne
    · rw [Function.update_self]
      have hsub : f + 1 + k - (f + 1) = k := by omega
      split_ifs <;> first | rfl | omega | (simp only [hsub] at *; contradiction)
    · rw [Function.update_of_ne hne]
      simp only [show (f + 1 ≤ p ∧ p < f + 1 + k) ↔ (f + 1 ≤ p ∧ p < f + 1 + (k + 1)) by omega]

/-- Scratch-tape locality during `TCMInstr.sweepClear`: throughout `[α, α + ω)`, cell $0$ remains
`false`, every flag cell `1 + j` remains `flags j`, and every unmasked track cell
`f + 1 + N * i + t` remains `tracks t i`. -/
theorem step_sweepClear_scratchTape {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q : Q} {mask : Fin N → Bool} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .sweepClear mask) :
    ∀ β, α ≤ β → β < α + Ordinal.omega0 →
      (M.toITTM3.evalConfig input β).scratchTape 0 = false ∧
      (∀ j : Fin f, (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = flags j) ∧
      (∀ (t : Fin N) (i : ℕ), mask t = false →
        (M.toITTM3.evalConfig input β).scratchTape (f + 1 + N * i + t.val) = tracks t i) := by
  have hN : 0 < N := NeZero.pos N
  have h1 : M.toITTM3.evalConfig input (α + 1) =
      ⟨tcmWork (tcmGotoWalkR (f + 1) (by omega) (.sweepStep q ⟨0, hN⟩)),
        0, tcmWallTape, tcmEncodedTape tracks flags, unaryTape 0⟩ := by
    rw [TCMMachine.matches_def, tcmReadyState_def] at hM
    rw [step_micro_work' M input hM]
    simp [tcmMicroTrans_ready_sweepClear M hprog, TCMMachine.liftNextState_some, HeadDir.move_stay]
  have hw := walkR_const M input (.sweepStep q ⟨0, hN⟩) (f + 1) (by omega) h1
  rw [Nat.zero_add] at hw
  have hs := sweepLoop_scr M input hprog (α := α + ((f + 2 : ℕ) : Ordinal.{0})) (by
    rw [show α + ((f + 2 : ℕ) : Ordinal.{0}) = (α + 1) + ((f + 1 : ℕ) : Ordinal.{0}) by
      rw [add_assoc, show (1 : Ordinal.{0}) + ((f + 1 : ℕ) : Ordinal.{0}) =
        ((f + 2 : ℕ) : Ordinal.{0}) by norm_cast; omega]]
    exact hw.1)
  intro β hle hlt
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 ((Ordinal.sub_lt_of_le hle).mpr hlt)
  have hβ : β = α + (k : Ordinal.{0}) := by rw [← hk, Ordinal.add_sub_cancel_of_le hle]
  subst hβ
  have hconst : ∀ hscr : (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).scratchTape =
      tcmEncodedTape tracks flags,
      (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).scratchTape 0 = false ∧
      (∀ j : Fin f, (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).scratchTape (1 + j.val) =
        flags j) ∧
      (∀ (t : Fin N) (i : ℕ), mask t = false →
        (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).scratchTape (f + 1 + N * i + t.val) =
          tracks t i) := fun hscr ↦ by
    rw [hscr]; exact ⟨tcmEncodedTape_zero _ _, fun j ↦ tcmEncodedTape_flag _ _ j,
      fun t i _ ↦ tcmEncodedTape_track _ _ t i⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact hconst (by rw [Nat.cast_zero, add_zero]; exact hM.scratchTape_eq)
  · by_cases hkf : k < f + 2
    · refine hconst ?_
      rw [show α + (k : Ordinal.{0}) = (α + 1) + ((k - 1 : ℕ) : Ordinal.{0}) by
        rw [add_assoc]; congr 1; norm_cast; omega]
      exact hw.2 (k - 1) (by omega)
    · rw [show α + (k : Ordinal.{0}) =
        α + ((f + 2 : ℕ) : Ordinal.{0}) + ((k - (f + 2) : ℕ) : Ordinal.{0}) by
        rw [add_assoc, ← Nat.cast_add, show f + 2 + (k - (f + 2)) = k by omega]]
      rw [hs (k - (f + 2))]
      refine ⟨?_, fun j ↦ ?_, fun t i hmt ↦ ?_⟩
      · dsimp only; rw [ite_eq_right (fun h ↦ absurd h (by omega))]
        exact tcmEncodedTape_zero _ _
      · dsimp only; rw [ite_eq_right (fun h ↦ absurd h (by omega))]
        exact tcmEncodedTape_flag _ _ j
      · dsimp only
        have hmod : (f + 1 + N * i + t.val - (f + 1)) % N = t.val := by
          rw [show f + 1 + N * i + t.val - (f + 1) = N * i + t.val by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        split_ifs with h1 h2
        · exfalso
          have hfin : (⟨(f + 1 + N * i + t.val - (f + 1)) % N,
              Nat.mod_lt _ hN⟩ : Fin N) = t := Fin.ext hmod
          rw [hfin, hmt] at h2; exact Bool.false_ne_true h2
        · exact tcmEncodedTape_track _ _ t i
        · exact tcmEncodedTape_track _ _ t i

private lemma add_natCast_add_omega0 (α : Ordinal.{0}) (k : ℕ) :
    α + (k : Ordinal.{0}) + Ordinal.omega0 = α + Ordinal.omega0 := by
  rw [add_assoc, Ordinal.natCast_add_omega0]

private lemma omegaLoop_locate (seq : ℕ → ℕ) (h0 : seq 0 = 0)
    (hstep : ∀ m, seq m < seq (m + 1)) :
    (∀ m, m ≤ seq m) ∧ ∀ k : ℕ, ∃ m : ℕ, seq m ≤ k ∧ k < seq (m + 1) := by
  have hge : ∀ m, m ≤ seq m := by
    intro m; induction m with
    | zero => omega
    | succ m ih => have := hstep m; omega
  refine ⟨hge, fun k ↦ ?_⟩
  have hex : ∃ m, k < seq (m + 1) := ⟨k, by have := hge (k + 1); omega⟩
  classical
  let m := Nat.find hex
  have hm : k < seq (m + 1) := Nat.find_spec hex
  refine ⟨m, ?_, hm⟩
  by_cases hm0 : m = 0
  · rw [hm0, h0]; exact Nat.zero_le k
  · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hltm : m' < m := by rw [hm']; exact Nat.lt_succ_self m'
    rw [hm']; exact le_of_not_gt (Nat.find_min hex hltm)

end GenericTCMHelpers

section DovetailMachineDef

/-- Track $0$: persistent unary input `unaryTape x`, never modified after startup. -/
def dtX : Fin 11 := 0
/-- Track $1$: interleaved input tapes of simulated copies (`Nat.pair m i`). -/
def dtIn : Fin 11 := 1
/-- Track $2$: interleaved scratch tapes of simulated copies (`Nat.pair m i`). -/
def dtScr : Fin 11 := 2
/-- Track $3$: interleaved output tapes of simulated copies (`Nat.pair m i`). -/
def dtOut : Fin 11 := 3
/-- Track $4$: unary head encodings of simulated copies (cleared only at outer limits). -/
def dtHead : Fin 11 := 4
/-- Track $5$: one-hot active working-state encodings (cleared only at outer limits). -/
def dtState : Fin 11 := 5
/-- Track $6$: scratch unary register storing the current copy index $m$. -/
def dtM : Fin 11 := 6
/-- Track $7$: scratch unary register used for tape limit, state probe index, and head scan. -/
def dtLim : Fin 11 := 7
/-- Track $8$: scratch unary register storing the output of `Nat.pair`. -/
def dtIdx : Fin 11 := 8
/-- Track $9$: internal scratch register `A` for the pairing subroutine. -/
def dtA : Fin 11 := 9
/-- Track $10$: internal scratch register `B` for the pairing subroutine. -/
def dtB : Fin 11 := 10

/-- Flag $0$: `false` during initial setup (`init`), set to `true` permanently at $\omega$. -/
def dfInited : Fin 3 := 0
/-- Flag $1$: `true` while `sweepClear` is executing, `false` otherwise. -/
def dfWiping : Fin 3 := 1
/-- Flag $2$: flashed once at the end of every simulated ordinal round so its `limsup` is `true`
at every outer limit of rounds. -/
def dfMacro : Fin 3 := 2

/-- Wipe mask clearing only scratch registers `dtM, dtLim, dtIdx, dtA, dtB` ($6 \dots 10$). -/
def dtMaskScratch (t : Fin 11) : Bool := decide (6 ≤ t.val)
/-- Definitional equality for `dtMaskScratch`. -/
lemma dtMaskScratch_def (t : Fin 11) : dtMaskScratch t = decide (6 ≤ t.val) := rfl

/-- Wipe mask clearing `dtHead`, `dtState`, and all scratch registers (tracks $4 \dots 10$). -/
def dtMaskLimit (t : Fin 11) : Bool := decide (4 ≤ t.val)
/-- Definitional equality for `dtMaskLimit`. -/
lemma dtMaskLimit_def (t : Fin 11) : dtMaskLimit t = decide (4 ≤ t.val) := rfl

/-- Micro-steps of the non-destructive `Nat.pair` subroutine inside `dovetailSearchTCM`. -/
inductive DovetailPairStep : Type
  /-- Copy first argument into `dtA` (`false` = readBit, `true` = inc). -/
  | loadA (inc : Bool)
  /-- Copy second argument into `dtB` (`false` = readBit, `true` = inc). -/
  | loadB (inc : Bool)
  /-- Decrement `dtB` during comparison `a < b`. -/
  | cmpB
  /-- Decrement `dtA` during comparison `a < b`. -/
  | cmpA
  /-- Clear residual `dtA` after determining `¬ (a < b)`. -/
  | clrA
  /-- Clear residual `dtB` after determining `a < b`. -/
  | clrB
  /-- Copy second argument into `dtA` to compute `b * b` (`a < b`). -/
  | ltLoad (inc : Bool)
  /-- Decrement loop counter `dtA` while squaring `b`. -/
  | ltSqDec
  /-- Add `b` into `dtIdx` using `dtB` (4-step `addVal` micro-loop). -/
  | ltSqAdd (op : Fin 4)
  /-- Add `a` into `dtIdx` using `dtB` (4-step `addVal` micro-loop). -/
  | ltAddA (op : Fin 4)
  /-- Copy first argument into `dtA` to compute `a * a` (`¬ (a < b)`). -/
  | geLoad (inc : Bool)
  /-- Decrement loop counter `dtA` while squaring `a`. -/
  | geSqDec
  /-- Add `a` into `dtIdx` using `dtB`. -/
  | geSqAdd (op : Fin 4)
  /-- Add `a` into `dtIdx` using `dtB`. -/
  | geAddA (op : Fin 4)
  /-- Add `b` into `dtIdx` using `dtB`. -/
  | geAddB (op : Fin 4)
  deriving DecidableEq

/-- Finite enumeration of `DovetailPairStep`. -/
noncomputable instance DovetailPairStep.instFintype : Fintype DovetailPairStep := by
  let enc : DovetailPairStep → Fin 15 × Fin 4
    | .loadA b => (0, if b then 1 else 0) | .loadB b => (1, if b then 1 else 0)
    | .cmpB => (2, 0) | .cmpA => (3, 0) | .clrA => (4, 0) | .clrB => (5, 0)
    | .ltLoad b => (6, if b then 1 else 0) | .ltSqDec => (7, 0)
    | .ltSqAdd op => (8, op) | .ltAddA op => (9, op)
    | .geLoad b => (10, if b then 1 else 0) | .geSqDec => (11, 0)
    | .geSqAdd op => (12, op) | .geAddA op => (13, op) | .geAddB op => (14, op)
  let dec : Fin 15 × Fin 4 → Option DovetailPairStep
    | (0, 0) => some (.loadA false) | (0, 1) => some (.loadA true)
    | (1, 0) => some (.loadB false) | (1, 1) => some (.loadB true)
    | (2, 0) => some .cmpB | (3, 0) => some .cmpA | (4, 0) => some .clrA | (5, 0) => some .clrB
    | (6, 0) => some (.ltLoad false) | (6, 1) => some (.ltLoad true)
    | (7, 0) => some .ltSqDec | (8, op) => some (.ltSqAdd op) | (9, op) => some (.ltAddA op)
    | (10, 0) => some (.geLoad false) | (10, 1) => some (.geLoad true)
    | (11, 0) => some .geSqDec | (12, op) => some (.geSqAdd op)
    | (13, op) => some (.geAddA op) | (14, op) => some (.geAddB op)
    | _ => none
  have hinv : ∀ s, dec (enc s) = some s := by
    intro s; cases s <;> (try rename_i b; cases b) <;> rfl
  exact @Fintype.ofFinite _ (Finite.of_injective enc fun a b h ↦
    Option.some.inj (by rw [← hinv a, ← hinv b, h]))

/-- Return continuations for the `Nat.pair` subroutine in `dovetailSearchTCM`. -/
inductive DovetailPairRet (C : ℕ) : Type
  /-- Return to move `Nat.pair x m` from `dtIdx` to `dtLim` (uses `(dtX, dtM)`). -/
  | initMoveLim
  /-- Return to set `dtIn[Nat.pair m i] := true` during `init`. -/
  | initWriteIn
  /-- Return to set `dtState[Nat.pair m j] := true` during `init`. -/
  | initWriteState
  /-- Return to read `dtState[Nat.pair m j]` while probing state. -/
  | probeRead (j : Fin C)
  /-- Return to read `dtHead[Nat.pair m k]` while scanning head position. -/
  | headRead (qa : ITTMActiveState C)
  /-- Return to clear `dtHead[Nat.pair m (h - 1)] := false` on leftward head move. -/
  | headWriteFalse (qa qa' : ITTMActiveState C)
  /-- Return to clear old working state bit `dtState[Nat.pair m j] := false`. -/
  | stateWriteFalse (qa' : ITTMActiveState C)
  /-- Return to set new working state bit `dtState[Nat.pair m j'] := true`. -/
  | stateWriteTrue
  deriving DecidableEq

/-- Finite enumeration of `DovetailPairRet C`. -/
noncomputable instance DovetailPairRet.instFintype {C : ℕ} : Fintype (DovetailPairRet C) := by
  let enc : DovetailPairRet C →
      Fin 8 × Option (Fin C) × ITTMActiveState C × ITTMActiveState C
    | .initMoveLim => (0, none, .limit, .limit)
    | .initWriteIn => (1, none, .limit, .limit)
    | .initWriteState => (2, none, .limit, .limit)
    | .probeRead j => (3, some j, .limit, .limit)
    | .headRead qa => (4, none, qa, .limit)
    | .headWriteFalse qa qa' => (5, none, qa, qa')
    | .stateWriteFalse qa' => (6, none, qa', .limit)
    | .stateWriteTrue => (7, none, .limit, .limit)
  let dec : Fin 8 × Option (Fin C) × ITTMActiveState C × ITTMActiveState C →
      Option (DovetailPairRet C)
    | (0, _, _, _) => some .initMoveLim
    | (1, _, _, _) => some .initWriteIn
    | (2, _, _, _) => some .initWriteState
    | (3, some j, _, _) => some (.probeRead j)
    | (4, _, qa, _) => some (.headRead qa)
    | (5, _, qa, qa') => some (.headWriteFalse qa qa')
    | (6, _, qa', _) => some (.stateWriteFalse qa')
    | (7, _, _, _) => some .stateWriteTrue
    | _ => none
  have hinv : ∀ r, dec (enc r) = some r := by intro r; cases r <;> rfl
  exact @Fintype.ofFinite _ (Finite.of_injective enc fun a b h ↦
    Option.some.inj (by rw [← hinv a, ← hinv b, h]))

/-- Argument tracks `(ra, rb)` fed into the pairing subroutine for each `DovetailPairRet`. -/
def dovetailPairArgs {C : ℕ} : DovetailPairRet C → Fin 11 × Fin 11
  | .initMoveLim => (dtX, dtM)
  | _ => (dtM, dtLim)

/-- Finite control state space of the $11$-track, $3$-flag dovetailing Tape-Counter Machine
simulating an `ITTM3 C`. -/
inductive DovetailQ (C : ℕ) : Type
  | haltNow
  | initDoneSetInited | initDoneSetWiping
  | outerLimClearMacro | outerLimSetWiping
  | roundDoneFlashMacro | roundDoneSetWiping
  | wipeDoneClearFlag | sweepScratch | sweepLimit
  | initMoveDec | initMoveInc | initTapeDec
  | initWriteIn | initClearIdx | initWriteState | initClearStateIdx | initClearStateLim
  | initNextM
  | probeRead (j : Fin C) | probeFoundClrIdx (j : Fin C) | probeFoundClrLim (j : Fin C)
  | probeMissClrIdx (j : Fin C) | probeIncLim (j : Fin C) | probeDoneClrLim
  | headRead (qa : ITTMActiveState C) | headClrIdx (qa : ITTMActiveState C)
  | headInc (qa : ITTMActiveState C)
  | readIn (qa : ITTMActiveState C)
  | readScr (qa : ITTMActiveState C) (bIn : Bool)
  | readOut (qa : ITTMActiveState C) (bIn bScr : Bool)
  | execTrans (qa : ITTMActiveState C) (bIn bScr bOut : Bool)
  | writeScr (qa qa' : ITTMActiveState C) (ws wo : Bool) (dir : HeadDir)
  | writeOut (qa qa' : ITTMActiveState C) (wo : Bool) (dir : HeadDir)
  | headWriteTrue (qa qa' : ITTMActiveState C)
  | headLeftClrIdx (qa qa' : ITTMActiveState C)
  | headLeftDecLim (qa qa' : ITTMActiveState C)
  | headWriteFalse (qa qa' : ITTMActiveState C)
  | postHeadClrIdx (qa qa' : ITTMActiveState C)
  | postHeadClrLim (qa qa' : ITTMActiveState C)
  | stateWriteFalse (qa' : ITTMActiveState C)
  | stateFalseClrIdx (qa' : ITTMActiveState C)
  | stateFalseClrLim (qa' : ITTMActiveState C)
  | stateWriteTrue | stateTrueClrIdx | stateTrueClrLim
  | roundNextM
  | pair (ret : DovetailPairRet C) (step : DovetailPairStep)
  | loadConst (rem : Fin C) (ret : DovetailPairRet C)
  deriving DecidableEq

/-- Finite enumeration of `DovetailQ C`. -/
noncomputable instance DovetailQ.instFintype {C : ℕ} : Fintype (DovetailQ C) := by
  let P := Fin 49 × Option (Fin C) × ITTMActiveState C × ITTMActiveState C ×
    Bool × Bool × Bool × HeadDir × Option (DovetailPairRet C) × Option DovetailPairStep
  let d : Option (Fin C) × ITTMActiveState C × ITTMActiveState C × Bool × Bool × Bool ×
      HeadDir × Option (DovetailPairRet C) × Option DovetailPairStep :=
    (none, .limit, .limit, false, false, false, .stay, none, none)
  let enc : DovetailQ C → P
    | .haltNow => (0, d) | .initDoneSetInited => (1, d) | .initDoneSetWiping => (2, d)
    | .outerLimClearMacro => (3, d) | .outerLimSetWiping => (4, d)
    | .roundDoneFlashMacro => (5, d) | .roundDoneSetWiping => (6, d)
    | .wipeDoneClearFlag => (7, d) | .sweepScratch => (8, d) | .sweepLimit => (9, d)
    | .initMoveDec => (10, d) | .initMoveInc => (11, d) | .initTapeDec => (12, d)
    | .initWriteIn => (13, d) | .initClearIdx => (14, d) | .initWriteState => (15, d)
    | .initClearStateIdx => (16, d) | .initClearStateLim => (17, d) | .initNextM => (18, d)
    | .probeRead j => (19, some j, .limit, .limit, false, false, false, .stay, none, none)
    | .probeFoundClrIdx j => (20, some j, .limit, .limit, false, false, false, .stay, none, none)
    | .probeFoundClrLim j => (21, some j, .limit, .limit, false, false, false, .stay, none, none)
    | .probeMissClrIdx j => (22, some j, .limit, .limit, false, false, false, .stay, none, none)
    | .probeIncLim j => (23, some j, .limit, .limit, false, false, false, .stay, none, none)
    | .probeDoneClrLim => (24, d)
    | .headRead qa => (25, none, qa, .limit, false, false, false, .stay, none, none)
    | .headClrIdx qa => (26, none, qa, .limit, false, false, false, .stay, none, none)
    | .headInc qa => (27, none, qa, .limit, false, false, false, .stay, none, none)
    | .readIn qa => (28, none, qa, .limit, false, false, false, .stay, none, none)
    | .readScr qa b1 => (29, none, qa, .limit, b1, false, false, .stay, none, none)
    | .readOut qa b1 b2 => (30, none, qa, .limit, b1, b2, false, .stay, none, none)
    | .execTrans qa b1 b2 b3 => (31, none, qa, .limit, b1, b2, b3, .stay, none, none)
    | .writeScr qa qa' b1 b2 dir => (32, none, qa, qa', b1, b2, false, dir, none, none)
    | .writeOut qa qa' b1 dir => (33, none, qa, qa', b1, false, false, dir, none, none)
    | .headWriteTrue qa qa' => (34, none, qa, qa', false, false, false, .stay, none, none)
    | .headLeftClrIdx qa qa' => (35, none, qa, qa', false, false, false, .stay, none, none)
    | .headLeftDecLim qa qa' => (36, none, qa, qa', false, false, false, .stay, none, none)
    | .headWriteFalse qa qa' => (37, none, qa, qa', false, false, false, .stay, none, none)
    | .postHeadClrIdx qa qa' => (38, none, qa, qa', false, false, false, .stay, none, none)
    | .postHeadClrLim qa qa' => (39, none, qa, qa', false, false, false, .stay, none, none)
    | .stateWriteFalse qa' => (40, none, qa', .limit, false, false, false, .stay, none, none)
    | .stateFalseClrIdx qa' => (41, none, qa', .limit, false, false, false, .stay, none, none)
    | .stateFalseClrLim qa' => (42, none, qa', .limit, false, false, false, .stay, none, none)
    | .stateWriteTrue => (43, d) | .stateTrueClrIdx => (44, d) | .stateTrueClrLim => (45, d)
    | .roundNextM => (46, d)
    | .pair r s => (47, none, .limit, .limit, false, false, false, .stay, some r, some s)
    | .loadConst j r => (48, some j, .limit, .limit, false, false, false, .stay, some r, none)
  let dec : P → Option (DovetailQ C)
    | (0, _) => some .haltNow | (1, _) => some .initDoneSetInited
    | (2, _) => some .initDoneSetWiping | (3, _) => some .outerLimClearMacro
    | (4, _) => some .outerLimSetWiping | (5, _) => some .roundDoneFlashMacro
    | (6, _) => some .roundDoneSetWiping | (7, _) => some .wipeDoneClearFlag
    | (8, _) => some .sweepScratch | (9, _) => some .sweepLimit
    | (10, _) => some .initMoveDec | (11, _) => some .initMoveInc
    | (12, _) => some .initTapeDec | (13, _) => some .initWriteIn
    | (14, _) => some .initClearIdx | (15, _) => some .initWriteState
    | (16, _) => some .initClearStateIdx | (17, _) => some .initClearStateLim
    | (18, _) => some .initNextM
    | (19, some j, _) => some (.probeRead j)
    | (20, some j, _) => some (.probeFoundClrIdx j)
    | (21, some j, _) => some (.probeFoundClrLim j)
    | (22, some j, _) => some (.probeMissClrIdx j)
    | (23, some j, _) => some (.probeIncLim j)
    | (24, _) => some .probeDoneClrLim
    | (25, _, qa, _) => some (.headRead qa) | (26, _, qa, _) => some (.headClrIdx qa)
    | (27, _, qa, _) => some (.headInc qa) | (28, _, qa, _) => some (.readIn qa)
    | (29, _, qa, _, b1, _) => some (.readScr qa b1)
    | (30, _, qa, _, b1, b2, _) => some (.readOut qa b1 b2)
    | (31, _, qa, _, b1, b2, b3, _) => some (.execTrans qa b1 b2 b3)
    | (32, _, qa, qa', b1, b2, _, dir, _) => some (.writeScr qa qa' b1 b2 dir)
    | (33, _, qa, qa', b1, _, _, dir, _) => some (.writeOut qa qa' b1 dir)
    | (34, _, qa, qa', _) => some (.headWriteTrue qa qa')
    | (35, _, qa, qa', _) => some (.headLeftClrIdx qa qa')
    | (36, _, qa, qa', _) => some (.headLeftDecLim qa qa')
    | (37, _, qa, qa', _) => some (.headWriteFalse qa qa')
    | (38, _, qa, qa', _) => some (.postHeadClrIdx qa qa')
    | (39, _, qa, qa', _) => some (.postHeadClrLim qa qa')
    | (40, _, qa', _) => some (.stateWriteFalse qa')
    | (41, _, qa', _) => some (.stateFalseClrIdx qa')
    | (42, _, qa', _) => some (.stateFalseClrLim qa')
    | (43, _) => some .stateWriteTrue | (44, _) => some .stateTrueClrIdx
    | (45, _) => some .stateTrueClrLim | (46, _) => some .roundNextM
    | (47, _, _, _, _, _, _, _, some r, some s) => some (.pair r s)
    | (48, some j, _, _, _, _, _, _, some r, _) => some (.loadConst j r)
    | _ => none
  have hinv : ∀ q, dec (enc q) = some q := by intro q; cases q <;> rfl
  exact @Fintype.ofFinite _ (Finite.of_injective enc fun a b h ↦
    Option.some.inj (by rw [← hinv a, ← hinv b, h]))

/-- Entry control state for each simulated round of `dovetailSearchTCM`. -/
def dovetailRoundEntry (C : ℕ) : DovetailQ C :=
  if hC : 0 < C then .pair (.probeRead ⟨0, hC⟩) (.loadA false)
  else .pair (.headRead .limit) (.loadA false)

/-- Control state entered on return from the `Nat.pair` subroutine. -/
def dovetailPairRetState {C : ℕ} : DovetailPairRet C → DovetailQ C
  | .initMoveLim => .initMoveDec
  | .initWriteIn => .initWriteIn
  | .initWriteState => .initWriteState
  | .probeRead j => .probeRead j
  | .headRead qa => .headRead qa
  | .headWriteFalse qa qa' => .headWriteFalse qa qa'
  | .stateWriteFalse qa' => .stateWriteFalse qa'
  | .stateWriteTrue => .stateWriteTrue

/-- Loads constant `j.val` into `dtLim` (starting from `0`) and immediately calls `pair ret`. -/
def dovetailGotoLoadAndPair {C : ℕ} (j : Fin C) (ret : DovetailPairRet C) : DovetailQ C :=
  if hj : j.val = 0 then .pair ret (.loadA false)
  else .loadConst ⟨j.val - 1, by omega⟩ ret

/-- Control state entered after clearing the old working-state bit of copy `m`. -/
def dovetailAfterClearOld {C : ℕ} : ITTMActiveState C → DovetailQ C
  | .limit => .roundNextM
  | .work j' => dovetailGotoLoadAndPair j' .stateWriteTrue

@[simp] lemma dovetailAfterClearOld_limit {C : ℕ} :
    dovetailAfterClearOld (C := C) .limit = .roundNextM := rfl

@[simp] lemma dovetailAfterClearOld_work {C : ℕ} (j' : Fin C) :
    dovetailAfterClearOld (.work j') = dovetailGotoLoadAndPair j' .stateWriteTrue := rfl

/-- Control state entered after updating `dtHead` and clearing `dtIdx, dtLim`. -/
def dovetailAfterHead {C : ℕ} (qa qa' : ITTMActiveState C) : DovetailQ C :=
  match qa with
  | .limit => dovetailAfterClearOld qa'
  | .work j => dovetailGotoLoadAndPair j (.stateWriteFalse qa')

@[simp] lemma dovetailAfterHead_limit {C : ℕ} (qa' : ITTMActiveState C) :
    dovetailAfterHead .limit qa' = dovetailAfterClearOld qa' := rfl

@[simp] lemma dovetailAfterHead_work {C : ℕ} (j : Fin C) (qa' : ITTMActiveState C) :
    dovetailAfterHead (.work j) qa' = dovetailGotoLoadAndPair j (.stateWriteFalse qa') := rfl

/-- Instruction decoder for the 4-step `addVal` micro-loop adding `src` into `dtIdx` via `dtB`. -/
def dovetailAddInstr {Q : Type} (src : Fin 11) (mk : Fin 4 → Q) (next : Q) :
    Fin 4 → TCMInstr 11 3 Q
  | 0 => .readBit src dtB (mk 1) (mk 2)
  | 1 => .inc dtB (mk 0)
  | 2 => .dec dtB (mk 3) next
  | 3 => .inc dtIdx (mk 2)

/-- Instruction decoder for `DovetailPairStep` inside `dovetailSearchTCM`. -/
def dovetailPairProg {C : ℕ} (ret : DovetailPairRet C) :
    DovetailPairStep → TCMInstr 11 3 (DovetailQ C)
  | .loadA false => .readBit (dovetailPairArgs ret).1 dtA
      (.pair ret (.loadA true)) (.pair ret (.loadB false))
  | .loadA true => .inc dtA (.pair ret (.loadA false))
  | .loadB false => .readBit (dovetailPairArgs ret).2 dtB
      (.pair ret (.loadB true)) (.pair ret .cmpB)
  | .loadB true => .inc dtB (.pair ret (.loadB false))
  | .cmpB => .dec dtB (.pair ret .cmpA) (.pair ret .clrA)
  | .cmpA => .dec dtA (.pair ret .cmpB) (.pair ret .clrB)
  | .clrA => .dec dtA (.pair ret .clrA) (.pair ret (.geLoad false))
  | .clrB => .dec dtB (.pair ret .clrB) (.pair ret (.ltLoad false))
  | .ltLoad false => .readBit (dovetailPairArgs ret).2 dtA
      (.pair ret (.ltLoad true)) (.pair ret .ltSqDec)
  | .ltLoad true => .inc dtA (.pair ret (.ltLoad false))
  | .ltSqDec => .dec dtA (.pair ret (.ltSqAdd 0)) (.pair ret (.ltAddA 0))
  | .ltSqAdd op => dovetailAddInstr (dovetailPairArgs ret).2
      (fun k ↦ .pair ret (.ltSqAdd k)) (.pair ret .ltSqDec) op
  | .ltAddA op => dovetailAddInstr (dovetailPairArgs ret).1
      (fun k ↦ .pair ret (.ltAddA k)) (dovetailPairRetState ret) op
  | .geLoad false => .readBit (dovetailPairArgs ret).1 dtA
      (.pair ret (.geLoad true)) (.pair ret .geSqDec)
  | .geLoad true => .inc dtA (.pair ret (.geLoad false))
  | .geSqDec => .dec dtA (.pair ret (.geSqAdd 0)) (.pair ret (.geAddA 0))
  | .geSqAdd op => dovetailAddInstr (dovetailPairArgs ret).1
      (fun k ↦ .pair ret (.geSqAdd k)) (.pair ret .geSqDec) op
  | .geAddA op => dovetailAddInstr (dovetailPairArgs ret).1
      (fun k ↦ .pair ret (.geAddA k)) (.pair ret (.geAddB 0)) op
  | .geAddB op => dovetailAddInstr (dovetailPairArgs ret).2
      (fun k ↦ .pair ret (.geAddB k)) (dovetailPairRetState ret) op

/-- The $11$-track, $3$-flag dovetailing Tape-Counter Machine simulating an `ITTM3 C`
simultaneously on `unaryTape (Nat.pair x m)` for all $m \in \mathbb{N}$. -/
def dovetailSearchTCM {C : ℕ} (M : ITTM3 C) : TCMMachine 11 3 (DovetailQ C) where
  init := match M.initState with
    | .halt => .haltNow
    | _ => .pair .initMoveLim (.loadA false)
  prog q := match q with
    | .haltNow => .halt dtM
    | .initDoneSetInited => .setFlag dfInited true .initDoneSetWiping
    | .initDoneSetWiping => .setFlag dfWiping true .sweepScratch
    | .outerLimClearMacro => .setFlag dfMacro false .outerLimSetWiping
    | .outerLimSetWiping => .setFlag dfWiping true .sweepLimit
    | .roundDoneFlashMacro => .flashFlag dfMacro .roundDoneSetWiping
    | .roundDoneSetWiping => .setFlag dfWiping true .sweepScratch
    | .wipeDoneClearFlag => .setFlag dfWiping false (dovetailRoundEntry C)
    | .sweepScratch => .sweepClear dtMaskScratch
    | .sweepLimit => .sweepClear dtMaskLimit
    | .initMoveDec => .dec dtIdx .initMoveInc .initTapeDec
    | .initMoveInc => .inc dtLim .initMoveDec
    | .initTapeDec => .dec dtLim (.pair .initWriteIn (.loadA false))
        (match M.initState with
          | .work j => dovetailGotoLoadAndPair j .initWriteState
          | _ => .initNextM)
    | .initWriteIn => .writeBit dtIn dtIdx true .initClearIdx
    | .initClearIdx => .dec dtIdx .initClearIdx .initTapeDec
    | .initWriteState => .writeBit dtState dtIdx true .initClearStateIdx
    | .initClearStateIdx => .dec dtIdx .initClearStateIdx .initClearStateLim
    | .initClearStateLim => .dec dtLim .initClearStateLim .initNextM
    | .initNextM => .inc dtM (.pair .initMoveLim (.loadA false))
    | .probeRead j => .readBit dtState dtIdx (.probeFoundClrIdx j) (.probeMissClrIdx j)
    | .probeFoundClrIdx j => .dec dtIdx (.probeFoundClrIdx j) (.probeFoundClrLim j)
    | .probeFoundClrLim j =>
        .dec dtLim (.probeFoundClrLim j) (.pair (.headRead (.work j)) (.loadA false))
    | .probeMissClrIdx j => .dec dtIdx (.probeMissClrIdx j)
        (if hj : j.val + 1 < C then .probeIncLim ⟨j.val + 1, hj⟩ else .probeDoneClrLim)
    | .probeIncLim j => .inc dtLim (.pair (.probeRead j) (.loadA false))
    | .probeDoneClrLim => .dec dtLim .probeDoneClrLim (.pair (.headRead .limit) (.loadA false))
    | .headRead qa => .readBit dtHead dtIdx (.headClrIdx qa) (.readIn qa)
    | .headClrIdx qa => .dec dtIdx (.headClrIdx qa) (.headInc qa)
    | .headInc qa => .inc dtLim (.pair (.headRead qa) (.loadA false))
    | .readIn qa => .readBit dtIn dtIdx (.readScr qa true) (.readScr qa false)
    | .readScr qa bIn => .readBit dtScr dtIdx (.readOut qa bIn true) (.readOut qa bIn false)
    | .readOut qa bIn bScr =>
        .readBit dtOut dtIdx (.execTrans qa bIn bScr true) (.execTrans qa bIn bScr false)
    | .execTrans qa bIn bScr bOut =>
        let res := M.trans qa bIn bScr bOut
        match res.1 with
        | .halt => .halt dtM
        | .limit => .writeBit dtIn dtIdx res.2.1.1
            (.writeScr qa .limit res.2.1.2.1 res.2.1.2.2 res.2.2)
        | .work j' => .writeBit dtIn dtIdx res.2.1.1
            (.writeScr qa (.work j') res.2.1.2.1 res.2.1.2.2 res.2.2)
    | .writeScr qa qa' ws wo dir => .writeBit dtScr dtIdx ws (.writeOut qa qa' wo dir)
    | .writeOut qa qa' wo dir => .writeBit dtOut dtIdx wo
        (match dir with
          | .right => .headWriteTrue qa qa'
          | .stay => .postHeadClrIdx qa qa'
          | .left => .headLeftClrIdx qa qa')
    | .headWriteTrue qa qa' => .writeBit dtHead dtIdx true (.postHeadClrIdx qa qa')
    | .headLeftClrIdx qa qa' => .dec dtIdx (.headLeftClrIdx qa qa') (.headLeftDecLim qa qa')
    | .headLeftDecLim qa qa' =>
        .dec dtLim (.pair (.headWriteFalse qa qa') (.loadA false)) (dovetailAfterHead qa qa')
    | .headWriteFalse qa qa' => .writeBit dtHead dtIdx false (.postHeadClrIdx qa qa')
    | .postHeadClrIdx qa qa' => .dec dtIdx (.postHeadClrIdx qa qa') (.postHeadClrLim qa qa')
    | .postHeadClrLim qa qa' => .dec dtLim (.postHeadClrLim qa qa') (dovetailAfterHead qa qa')
    | .stateWriteFalse qa' => .writeBit dtState dtIdx false (.stateFalseClrIdx qa')
    | .stateFalseClrIdx qa' => .dec dtIdx (.stateFalseClrIdx qa') (.stateFalseClrLim qa')
    | .stateFalseClrLim qa' => .dec dtLim (.stateFalseClrLim qa') (dovetailAfterClearOld qa')
    | .stateWriteTrue => .writeBit dtState dtIdx true .stateTrueClrIdx
    | .stateTrueClrIdx => .dec dtIdx .stateTrueClrIdx .stateTrueClrLim
    | .stateTrueClrLim => .dec dtLim .stateTrueClrLim .roundNextM
    | .roundNextM => .inc dtM (dovetailRoundEntry C)
    | .pair ret step => dovetailPairProg ret step
    | .loadConst rem ret =>
        if h0 : rem.val = 0 then .inc dtLim (.pair ret (.loadA false))
        else .inc dtLim (.loadConst ⟨rem.val - 1, by omega⟩ ret)
  limDispatch flags :=
    if !flags dfInited then .initDoneSetInited
    else if flags dfMacro then .outerLimClearMacro
    else if flags dfWiping then .wipeDoneClearFlag
    else .roundDoneFlashMacro

/-- Working-state budget of `dovetailSearchITTM3 M` for any $M \in \mathrm{ITTM3}\, C$. -/
noncomputable def dovetailStateCount (C : ℕ) : ℕ := tcmStateCount 11 3 (DovetailQ C)
/-- Definitional equality for `dovetailStateCount`. -/
lemma dovetailStateCount_def (C : ℕ) :
    dovetailStateCount C = tcmStateCount 11 3 (DovetailQ C) := rfl

/-- Compiled $3$-tape ITTM performing parallel ordinal dovetailing search for `M : ITTM3 C` on
`unaryTape (Nat.pair x m)` over all $m \in \mathbb{N}$, halting with `unaryTape m` for the least
$m$ halting at the earliest halting ordinal stage. -/
noncomputable def dovetailSearchITTM3 {C : ℕ} (M : ITTM3 C) : ITTM3 (dovetailStateCount C) :=
  (dovetailSearchTCM M).toITTM3

/-- Definitional equality for `dovetailSearchITTM3`. -/
lemma dovetailSearchITTM3_def {C : ℕ} (M : ITTM3 C) :
    dovetailSearchITTM3 M = (dovetailSearchTCM M).toITTM3 := rfl

end DovetailMachineDef

section ScratchSubroutines

private def IsScratchCell (p : ℕ) : Prop := 4 ≤ p ∧ 6 ≤ (p - 4) % 11

private lemma not_isScratchCell_zero : ¬ IsScratchCell 0 := by
  intro h; unfold IsScratchCell at h; omega

private lemma not_isScratchCell_flag (j : Fin 3) : ¬ IsScratchCell (1 + j.val) := by
  intro h; unfold IsScratchCell at h; omega

private lemma not_isScratchCell_track {t : Fin 11} (ht : t.val < 6) (i : ℕ) :
    ¬ IsScratchCell (4 + 11 * i + t.val) := by
  intro h; unfold IsScratchCell at h
  have hmod : (4 + 11 * i + t.val - 4) % 11 = t.val := by
    rw [show 4 + 11 * i + t.val - 4 = 11 * i + t.val by omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  omega

private lemma isScratchCell_track {t : Fin 11} (ht : 6 ≤ t.val) (i : ℕ) :
    IsScratchCell (4 + 11 * i + t.val) := by
  refine ⟨by omega, ?_⟩
  rw [show 4 + 11 * i + t.val - 4 = 11 * i + t.val by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  exact ht

private lemma encoded_eq_of_nonScratch {T₁ T₂ : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h : ∀ t : Fin 11, t.val < 6 → T₁ t = T₂ t) {p : ℕ} (hp : ¬ IsScratchCell p) :
    tcmEncodedTape T₁ F p = tcmEncodedTape T₂ F p := by
  rw [tcmEncodedTape_def, tcmEncodedTape_def]; dsimp only
  split_ifs with h0 hf hN
  · rfl
  · rfl
  · have hlt : (p - 4) % 11 < 6 := by
      by_contra! hge; exact hp ⟨by omega, hge⟩
    exact congrFun (h ⟨(p - 4) % 11, Nat.mod_lt _ (by omega)⟩ hlt) _
  · rfl

private def ScratchRun {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    (α : Ordinal.{0}) (q' : Q) (T T' : Fin 11 → ℕ → Bool) (F : Fin 3 → Bool) : Prop :=
  ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) q' T' F ∧
    (∀ t : Fin 11, t.val < 6 → T' t = T t) ∧
    ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
      ∀ p, ¬ IsScratchCell p →
        (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape T F p

private lemma ScratchRun.trans {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q} {input : ℕ → Bool}
    {α : Ordinal.{0}} {q₁ q₂ : Q} {T₀ T₁ T₂ : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h₁ : ScratchRun M input α q₁ T₀ T₁ F)
    (h₂ : ∀ α', M.Matches input α' q₁ T₁ F → ScratchRun M input α' q₂ T₁ T₂ F) :
    ScratchRun M input α q₂ T₀ T₂ F := by
  obtain ⟨k₁, hk₁, hM₁, hag₁, hseg₁⟩ := h₁
  obtain ⟨k₂, hk₂, hM₂, hag₂, hseg₂⟩ := h₂ _ hM₁
  refine ⟨k₁ + k₂, by omega, by rwa [Nat.cast_add, ← add_assoc],
    fun t ht ↦ (hag₂ t ht).trans (hag₁ t ht), fun β hle hlt ↦ ?_⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · exact hseg₁ β hle hl
  · obtain ⟨hs, hi, ho, hscr⟩ := hseg₂ β hg hlt
    exact ⟨hs, hi, ho, fun p hp ↦ (hscr p hp).trans (encoded_eq_of_nonScratch hag₁ hp)⟩

private lemma ScratchRun.of_inc {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q} {input : ℕ → Bool}
    {α : Ordinal.{0}} {q next : Q} {r : Fin 11} (hr : 6 ≤ r.val) {v : ℕ}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .inc r next) (hv : T r = unaryTape v) :
    ScratchRun M input α next T (Function.update T r (unaryTape (v + 1))) F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_inc input hM hp hv
  refine ⟨k, hk, hM', fun t ht ↦ Function.update_of_ne (by intro h; subst h; omega) _ _,
    fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, ho, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hi, ho, fun p hp' ↦ hscr p ?_⟩
  intro heq; subst heq; exact hp' (isScratchCell_track hr v)

private lemma ScratchRun.of_dec_zero {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qP qZ : Q} {r : Fin 11}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .dec r qP qZ) (hv : T r 0 = false) :
    ScratchRun M input α qZ T T F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_dec_zero input hM hp hv
  refine ⟨k, hk, hM', fun _ _ ↦ rfl, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, hscr, ho⟩ := hseg β hle hlt
  exact ⟨hs, hi, ho, fun p _ ↦ congrFun hscr p⟩

private lemma ScratchRun.of_dec_pos {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qP qZ : Q} {r : Fin 11} (hr : 6 ≤ r.val) {v : ℕ}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .dec r qP qZ)
    (hv : T r = unaryTape (v + 1)) :
    ScratchRun M input α qP T (Function.update T r (unaryTape v)) F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_dec_pos input hM hp hv
  refine ⟨k, hk, hM', fun t ht ↦ Function.update_of_ne (by intro h; subst h; omega) _ _,
    fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, ho, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hi, ho, fun p hp' ↦ hscr p ?_⟩
  intro heq; subst heq; exact hp' (isScratchCell_track hr v)

private lemma ScratchRun.of_readBit {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qT qF : Q} {t r : Fin 11} {v : ℕ}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .readBit t r qT qF) (hv : T r = unaryTape v) :
    ScratchRun M input α (if T t v then qT else qF) T T F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_readBit input hM hp hv
  refine ⟨k, hk, hM', fun _ _ ↦ rfl, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, hscr, ho⟩ := hseg β hle hlt
  exact ⟨hs, hi, ho, fun p _ ↦ congrFun hscr p⟩

private lemma run_clear {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    {r : Fin 11} (hr : 6 ≤ r.val) {q next : Q} (hp : M.prog q = .dec r q next)
    {F : Fin 3 → Bool} :
    ∀ (v : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      M.Matches input α q T F → T r = unaryTape v →
      ScratchRun M input α next T (Function.update T r (unaryTape 0)) F
  | 0, α, T, hM, hv => by
    have heq : Function.update T r (unaryTape 0) = T := by rw [← hv, Function.update_eq_self]
    rw [heq]; exact ScratchRun.of_dec_zero hM hp (by rw [hv]; rfl)
  | v + 1, α, T, hM, hv => by
    have h1 := ScratchRun.of_dec_pos hr hM hp hv
    refine h1.trans fun _ hM' ↦ ?_
    have h2 := run_clear M input hr hp v hM' (Function.update_self r (unaryTape v) T)
    rwa [Function.update_idem] at h2

private lemma run_move {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    {src dst : Fin 11} (hs : 6 ≤ src.val) (hd : 6 ≤ dst.val) (hne : src ≠ dst)
    {qDec qInc next : Q} (hp1 : M.prog qDec = .dec src qInc next)
    (hp2 : M.prog qInc = .inc dst qDec) {F : Fin 3 → Bool} :
    ∀ (v w : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      M.Matches input α qDec T F → T src = unaryTape v → T dst = unaryTape w →
      ScratchRun M input α next T
        (Function.update (Function.update T src (unaryTape 0)) dst (unaryTape (w + v))) F
  | 0, w, α, T, hM, hv, hw => by
    have h1 : Function.update (Function.update T src (unaryTape 0)) dst
        (unaryTape (w + 0)) = T := by
      rw [Nat.add_zero, ← hv, Function.update_eq_self, ← hw, Function.update_eq_self]
    rw [h1]; exact ScratchRun.of_dec_zero hM hp1 (by rw [hv]; rfl)
  | v + 1, w, α, T, hM, hv, hw => by
    have h1 := ScratchRun.of_dec_pos hs hM hp1 hv
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := ScratchRun.of_inc hd hM₁ hp2 (by rw [Function.update_of_ne hne.symm, hw])
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := run_move M input hs hd hne hp1 hp2 v (w + 1) hM₂
      (by rw [Function.update_of_ne hne, Function.update_self])
      (by rw [Function.update_self])
    have heq : Function.update (Function.update (Function.update (Function.update T src
        (unaryTape v)) dst (unaryTape (w + 1))) src (unaryTape 0)) dst (unaryTape (w + 1 + v)) =
        Function.update (Function.update T src (unaryTape 0)) dst (unaryTape (w + (v + 1))) := by
      ext t i
      by_cases ht1 : t = dst
      · subst ht1; simp [show w + 1 + v = w + (v + 1) by omega]
      · by_cases ht2 : t = src
        · subst ht2; simp [ht1]
        · simp [ht1, ht2]
    rwa [heq] at h3

private lemma run_readUnary {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    {src dst : Fin 11} (hd : 6 ≤ dst.val) (hne : dst ≠ src)
    {qRead qInc next : Q} (hp1 : M.prog qRead = .readBit src dst qInc next)
    (hp2 : M.prog qInc = .inc dst qRead) {F : Fin 3 → Bool} :
    ∀ (d a k : ℕ), a = k + d → ∀ {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      M.Matches input α qRead T F → T src = unaryTape a → T dst = unaryTape k →
      ScratchRun M input α next T (Function.update T dst (unaryTape a)) F
  | 0, a, k, ha, α, T, hM, hsrc, hdst => by
    have hak : a = k := by omega
    subst hak
    have hbit : T src a = false := by rw [hsrc, unaryTape_apply]; exact decide_eq_false (by omega)
    have h1 := ScratchRun.of_readBit hM hp1 hdst
    rw [hbit] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have hup : Function.update T dst (unaryTape a) = T := by rw [← hdst, Function.update_eq_self]
    rwa [hup]
  | d + 1, a, k, ha, α, T, hM, hsrc, hdst => by
    have hbit : T src k = true := by rw [hsrc, unaryTape_apply]; exact decide_eq_true (by omega)
    have h1 := ScratchRun.of_readBit hM hp1 hdst
    rw [hbit] at h1; simp only [↓reduceIte] at h1
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := ScratchRun.of_inc hd hM₁ hp2 hdst
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := run_readUnary M input hd hne hp1 hp2 d a (k + 1) (by omega) hM₂
      (by rw [Function.update_of_ne hne.symm, hsrc]) (Function.update_self _ _ _)
    rwa [Function.update_idem] at h3

private lemma run_addVal {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    {src : Fin 11} (hneB : src ≠ dtB)
    {qOp : Fin 4 → Q} {next : Q}
    (hp0 : M.prog (qOp 0) = .readBit src dtB (qOp 1) (qOp 2))
    (hp1 : M.prog (qOp 1) = .inc dtB (qOp 0))
    (hp2 : M.prog (qOp 2) = .dec dtB (qOp 3) next)
    (hp3 : M.prog (qOp 3) = .inc dtIdx (qOp 2))
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool} {a w : ℕ}
    (hM : M.Matches input α (qOp 0) T F)
    (ha : T src = unaryTape a) (hw : T dtIdx = unaryTape w) (hb : T dtB = unaryTape 0) :
    ScratchRun M input α next T (Function.update T dtIdx (unaryTape (w + a))) F := by
  have h1 := run_readUnary M input (src := src) (dst := dtB) (by decide) hneB.symm hp0 hp1
    a a 0 (by omega) hM ha hb
  refine h1.trans fun _ hM₁ ↦ ?_
  have h2 := run_move M input (src := dtB) (dst := dtIdx) (by decide) (by decide) (by decide)
    hp2 hp3 a w hM₁ (Function.update_self _ _ _)
    (by rw [Function.update_of_ne (by decide), hw])
  have heq : Function.update (Function.update (Function.update T dtB (unaryTape a)) dtB
      (unaryTape 0)) dtIdx (unaryTape (w + a)) = Function.update T dtIdx (unaryTape (w + a)) := by
    rw [Function.update_idem, ← hb, Function.update_eq_self]
  rwa [heq] at h2

private lemma run_mul {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (ret : DovetailPairRet C)
    {src : Fin 11} (hneB : src ≠ dtB) (hneA : src ≠ dtA) (hneIdx : src ≠ dtIdx)
    {qDec : DovetailQ C} {qAdd : Fin 4 → DovetailQ C} {qDone : DovetailQ C}
    (hDec : (dovetailSearchTCM M).prog qDec = .dec dtA (qAdd 0) qDone)
    (hAdd : ∀ op, (dovetailSearchTCM M).prog (qAdd op) = dovetailAddInstr src qAdd qDec op)
    {F : Fin 3 → Bool} :
    ∀ (k a w : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches input α qDec T F →
      T src = unaryTape a → T dtA = unaryTape k → T dtB = unaryTape 0 → T dtIdx = unaryTape w →
      ScratchRun (dovetailSearchTCM M) input α qDone T
        (Function.update (Function.update T dtA (unaryTape 0)) dtIdx (unaryTape (w + k * a))) F
  | 0, a, w, α, T, hM, _, hA, _, hIdx => by
    have heq : Function.update (Function.update T dtA (unaryTape 0)) dtIdx
        (unaryTape (w + 0 * a)) = T := by
      rw [Nat.zero_mul, Nat.add_zero, ← hA, Function.update_eq_self, ← hIdx,
        Function.update_eq_self]
    rw [heq]; exact ScratchRun.of_dec_zero hM hDec (by rw [hA]; rfl)
  | k + 1, a, w, α, T, hM, hsrc, hA, hB, hIdx => by
    have h1 := ScratchRun.of_dec_pos (r := dtA) (by decide) hM hDec hA
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := run_addVal (dovetailSearchTCM M) input hneB (hAdd 0) (hAdd 1) (hAdd 2) (hAdd 3)
      hM₁ (by rw [Function.update_of_ne hneA, hsrc])
      (by rw [Function.update_of_ne (by decide), hIdx])
      (by rw [Function.update_of_ne (by decide), hB])
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := run_mul M input ret hneB hneA hneIdx hDec hAdd k a (w + a) hM₂
      (by rw [Function.update_of_ne hneIdx, Function.update_of_ne hneA, hsrc])
      (by rw [Function.update_of_ne (by decide), Function.update_self])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hB])
      (Function.update_self _ _ _)
    have heq : Function.update (Function.update (Function.update
        (Function.update T dtA (unaryTape k)) dtIdx (unaryTape (w + a)))
        dtA (unaryTape 0)) dtIdx (unaryTape (w + a + k * a)) =
        Function.update (Function.update T dtA (unaryTape 0)) dtIdx
          (unaryTape (w + (k + 1) * a)) := by
      ext t i
      by_cases ht1 : t = dtIdx
      · subst ht1; simp [Nat.add_mul, show w + a + k * a = w + (k * a + a) by omega]
      · by_cases ht2 : t = dtA
        · subst ht2; simp [ht1]
        · simp [ht1, ht2]
    rwa [heq] at h3

private lemma run_cmp {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (ret : DovetailPairRet C)
    {F : Fin 3 → Bool} :
    ∀ (b a : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches input α (.pair ret .cmpB) T F →
      T dtA = unaryTape a → T dtB = unaryTape b →
      ScratchRun (dovetailSearchTCM M) input α
        (if a < b then .pair ret (.ltLoad false) else .pair ret (.geLoad false)) T
        (Function.update (Function.update T dtA (unaryTape 0)) dtB (unaryTape 0)) F
  | 0, a, α, T, hM, hA, hB => by
    have hnot : ¬ (a < 0) := Nat.not_lt_zero a
    simp only [hnot, ↓reduceIte]
    have h1 := ScratchRun.of_dec_zero hM (by rfl) (by rw [hB]; rfl)
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := run_clear (dovetailSearchTCM M) input (r := dtA) (by decide) (by rfl) a hM₁ hA
    have heq : Function.update T dtA (unaryTape 0) =
        Function.update (Function.update T dtA (unaryTape 0)) dtB (unaryTape 0) := by
      rw [← hB]; ext t i; by_cases ht : t = dtB <;> simp [ht, show dtB ≠ dtA by decide]
    rwa [heq] at h2
  | b + 1, 0, α, T, hM, hA, hB => by
    simp only [Nat.succ_pos, ↓reduceIte]
    have h1 := ScratchRun.of_dec_pos (r := dtB) (by decide) hM (by rfl) hB
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := ScratchRun.of_dec_zero hM₁ (by rfl)
      (by rw [Function.update_of_ne (by decide), hA]; rfl)
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := run_clear (dovetailSearchTCM M) input (r := dtB) (by decide) (by rfl) b hM₂
      (Function.update_self _ _ _)
    have heq : Function.update (Function.update T dtB (unaryTape b)) dtB (unaryTape 0) =
        Function.update (Function.update T dtA (unaryTape 0)) dtB (unaryTape 0) := by
      rw [Function.update_idem, ← hA, Function.update_eq_self]
    rwa [heq] at h3
  | b + 1, a + 1, α, T, hM, hA, hB => by
    have h1 := ScratchRun.of_dec_pos (r := dtB) (by decide) hM (by rfl) hB
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := ScratchRun.of_dec_pos (r := dtA) (by decide) hM₁ (by rfl)
      (by rw [Function.update_of_ne (by decide), hA])
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := run_cmp M input ret b a hM₂ (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), Function.update_self])
    have heq : Function.update (Function.update (Function.update (Function.update T dtB
        (unaryTape b)) dtA (unaryTape a)) dtA (unaryTape 0)) dtB (unaryTape 0) =
        Function.update (Function.update T dtA (unaryTape 0)) dtB (unaryTape 0) := by
      ext t i
      by_cases ht1 : t = dtB
      · subst ht1; simp
      · by_cases ht2 : t = dtA
        · subst ht2; simp [ht1]
        · simp [ht1, ht2]
    rw [heq] at h3
    simpa only [Nat.add_lt_add_iff_right] using h3

private lemma pairArgs_lt8 {C : ℕ} (ret : DovetailPairRet C) :
    (dovetailPairArgs ret).1.val < 8 ∧ (dovetailPairArgs ret).2.val < 8 := by
  cases ret <;> exact ⟨by dsimp [dovetailPairArgs, dtX, dtM]; omega,
    by dsimp [dovetailPairArgs, dtM, dtLim]; omega⟩

private lemma run_pairSub {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (ret : DovetailPairRet C)
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool} {a b : ℕ}
    (hM : (dovetailSearchTCM M).Matches input α (.pair ret (.loadA false)) T F)
    (ha : T (dovetailPairArgs ret).1 = unaryTape a)
    (hb : T (dovetailPairArgs ret).2 = unaryTape b)
    (hIdx : T dtIdx = unaryTape 0) (hA : T dtA = unaryTape 0) (hB : T dtB = unaryTape 0) :
    ScratchRun (dovetailSearchTCM M) input α (dovetailPairRetState ret) T
      (Function.update T dtIdx (unaryTape (Nat.pair a b))) F := by
  have ⟨hra, hrb⟩ := pairArgs_lt8 ret
  have h1A : (dovetailPairArgs ret).1 ≠ dtA := fun h ↦ by
    have := congrArg Fin.val h; dsimp [dtA] at this; omega
  have h1B : (dovetailPairArgs ret).1 ≠ dtB := fun h ↦ by
    have := congrArg Fin.val h; dsimp [dtB] at this; omega
  have h1I : (dovetailPairArgs ret).1 ≠ dtIdx := fun h ↦ by
    have := congrArg Fin.val h; dsimp [dtIdx] at this; omega
  have h2A : (dovetailPairArgs ret).2 ≠ dtA := fun h ↦ by
    have := congrArg Fin.val h; dsimp [dtA] at this; omega
  have h2B : (dovetailPairArgs ret).2 ≠ dtB := fun h ↦ by
    have := congrArg Fin.val h; dsimp [dtB] at this; omega
  have h2I : (dovetailPairArgs ret).2 ≠ dtIdx := fun h ↦ by
    have := congrArg Fin.val h; dsimp [dtIdx] at this; omega
  have hloadA := run_readUnary (dovetailSearchTCM M) input (by decide) h1A.symm
    (qRead := .pair ret (.loadA false)) (qInc := .pair ret (.loadA true)) (by rfl) (by rfl)
    a a 0 (by omega) hM ha hA
  refine hloadA.trans fun _ hM₁ ↦ ?_
  have hloadB := run_readUnary (dovetailSearchTCM M) input (by decide) h2B.symm
    (qRead := .pair ret (.loadB false)) (qInc := .pair ret (.loadB true)) (by rfl) (by rfl)
    b b 0 (by omega) hM₁ (by rw [Function.update_of_ne h2A, hb])
    (by rw [Function.update_of_ne (by decide), hB])
  refine hloadB.trans fun _ hM₂ ↦ ?_
  have hcmp := run_cmp M input ret b a hM₂
    (by rw [Function.update_of_ne (by decide), Function.update_self])
    (Function.update_self _ _ _)
  have hreset : Function.update (Function.update (Function.update (Function.update T dtA
      (unaryTape a)) dtB (unaryTape b)) dtA (unaryTape 0)) dtB (unaryTape 0) = T := by
    ext t i
    by_cases ht1 : t = dtB
    · subst ht1; simp [hB]
    · by_cases ht2 : t = dtA
      · subst ht2; simp [ht1, hA]
      · simp [ht1, ht2]
  rw [hreset] at hcmp
  refine hcmp.trans fun _ hM₃ ↦ ?_
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at hM₃
    have hlt := run_readUnary (dovetailSearchTCM M) input (by decide) h2A.symm
      (qRead := .pair ret (.ltLoad false)) (qInc := .pair ret (.ltLoad true)) (by rfl) (by rfl)
      b b 0 (by omega) hM₃ hb hA
    refine hlt.trans fun _ hM₄ ↦ ?_
    have hmul := run_mul M input ret h2B h2A h2I (qDec := .pair ret .ltSqDec)
      (qAdd := fun k ↦ .pair ret (.ltSqAdd k)) (qDone := .pair ret (.ltAddA 0))
      (by rfl) (fun _ ↦ rfl) b b 0 hM₄ (by rw [Function.update_of_ne h2A, hb])
      (Function.update_self _ _ _) (by rw [Function.update_of_ne (by decide), hB])
      (by rw [Function.update_of_ne (by decide), hIdx])
    have heq1 : Function.update (Function.update (Function.update T dtA (unaryTape b)) dtA
        (unaryTape 0)) dtIdx (unaryTape (0 + b * b)) =
        Function.update T dtIdx (unaryTape (b * b)) := by
      rw [Nat.zero_add, Function.update_idem, ← hA, Function.update_eq_self]
    rw [heq1] at hmul
    refine hmul.trans fun _ hM₅ ↦ ?_
    have hadd := run_addVal (dovetailSearchTCM M) input h1B
      (qOp := fun k ↦ .pair ret (.ltAddA k)) (by rfl) (by rfl) (by rfl) (by rfl) hM₅
      (by rw [Function.update_of_ne h1I, ha]) (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hB])
    rw [Function.update_idem] at hadd
    simpa only [Nat.pair, hab, ↓reduceIte] using hadd
  · simp only [hab, ↓reduceIte] at hM₃
    have hge := run_readUnary (dovetailSearchTCM M) input (by decide) h1A.symm
      (qRead := .pair ret (.geLoad false)) (qInc := .pair ret (.geLoad true)) (by rfl) (by rfl)
      a a 0 (by omega) hM₃ ha hA
    refine hge.trans fun _ hM₄ ↦ ?_
    have hmul := run_mul M input ret h1B h1A h1I (qDec := .pair ret .geSqDec)
      (qAdd := fun k ↦ .pair ret (.geSqAdd k)) (qDone := .pair ret (.geAddA 0))
      (by rfl) (fun _ ↦ rfl) a a 0 hM₄ (by rw [Function.update_of_ne h1A, ha])
      (Function.update_self _ _ _) (by rw [Function.update_of_ne (by decide), hB])
      (by rw [Function.update_of_ne (by decide), hIdx])
    have heq1 : Function.update (Function.update (Function.update T dtA (unaryTape a)) dtA
        (unaryTape 0)) dtIdx (unaryTape (0 + a * a)) =
        Function.update T dtIdx (unaryTape (a * a)) := by
      rw [Nat.zero_add, Function.update_idem, ← hA, Function.update_eq_self]
    rw [heq1] at hmul
    refine hmul.trans fun _ hM₅ ↦ ?_
    have haddA := run_addVal (dovetailSearchTCM M) input h1B
      (qOp := fun k ↦ .pair ret (.geAddA k)) (by rfl) (by rfl) (by rfl) (by rfl) hM₅
      (by rw [Function.update_of_ne h1I, ha]) (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hB])
    rw [Function.update_idem] at haddA
    refine haddA.trans fun _ hM₆ ↦ ?_
    have haddB := run_addVal (dovetailSearchTCM M) input h2B
      (qOp := fun k ↦ .pair ret (.geAddB k)) (by rfl) (by rfl) (by rfl) (by rfl) hM₆
      (by rw [Function.update_of_ne h2I, hb]) (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hB])
    rw [Function.update_idem] at haddB
    simpa only [Nat.pair, hab, ↓reduceIte] using haddB

private lemma run_loadConst {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (ret : DovetailPairRet C)
    {F : Fin 3 → Bool} :
    ∀ (k : ℕ) (hk : k < C) (v : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches input α (.loadConst ⟨k, hk⟩ ret) T F →
      T dtLim = unaryTape v →
      ScratchRun (dovetailSearchTCM M) input α (.pair ret (.loadA false)) T
        (Function.update T dtLim (unaryTape (v + k + 1))) F
  | 0, hk, v, α, T, hM, hv => by
    have hp : (dovetailSearchTCM M).prog (.loadConst ⟨0, hk⟩ ret) =
        .inc dtLim (.pair ret (.loadA false)) := by simp [dovetailSearchTCM]
    simpa [Nat.add_zero] using ScratchRun.of_inc (by decide) hM hp hv
  | k + 1, hk, v, α, T, hM, hv => by
    have hp : (dovetailSearchTCM M).prog (.loadConst ⟨k + 1, hk⟩ ret) =
        .inc dtLim (.loadConst ⟨k, by omega⟩ ret) := by simp [dovetailSearchTCM]
    have h1 := ScratchRun.of_inc (by decide) hM hp hv
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := run_loadConst M input ret k (by omega) (v + 1) hM₁ (Function.update_self _ _ _)
    rw [Function.update_idem, show v + 1 + k + 1 = v + (k + 1) + 1 by omega] at h2
    exact h2

private lemma run_gotoLoadAndPair {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool)
    (j : Fin C) (ret : DovetailPairRet C) (hret : dovetailPairArgs ret = (dtM, dtLim))
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool} {m : ℕ}
    (hM : (dovetailSearchTCM M).Matches input α (dovetailGotoLoadAndPair j ret) T F)
    (hm : T dtM = unaryTape m) (hLim : T dtLim = unaryTape 0)
    (hIdx : T dtIdx = unaryTape 0) (hA : T dtA = unaryTape 0) (hB : T dtB = unaryTape 0) :
    ScratchRun (dovetailSearchTCM M) input α (dovetailPairRetState ret) T
      (Function.update (Function.update T dtLim (unaryTape j.val)) dtIdx
        (unaryTape (Nat.pair m j.val))) F := by
  unfold dovetailGotoLoadAndPair at hM
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte] at hM
    have h1 := run_pairSub M input ret (a := m) (b := j.val) hM
      (by rw [hret]; exact hm) (by rw [hret, hj]; exact hLim) hIdx hA hB
    have heq : Function.update T dtLim (unaryTape j.val) = T := by
      rw [hj, ← hLim, Function.update_eq_self]
    rwa [heq]
  · simp only [hj, ↓reduceDIte] at hM
    have h1 := run_loadConst M input ret (j.val - 1) (by omega) 0 hM hLim
    rw [show 0 + (j.val - 1) + 1 = j.val by omega] at h1
    refine h1.trans fun _ hM₁ ↦ ?_
    exact run_pairSub M input ret hM₁
      (by rw [hret]; rw [Function.update_of_ne (by decide), hm])
      (by rw [hret]; exact Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hIdx])
      (by rw [Function.update_of_ne (by decide), hA])
      (by rw [Function.update_of_ne (by decide), hB])

end ScratchSubroutines
