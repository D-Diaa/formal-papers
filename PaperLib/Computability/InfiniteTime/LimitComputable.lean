module

public import PaperLib.Computability.InfiniteTime.CounterProg

/-!
# Monotone $\omega$-Limit Computability for 3-Tape Infinite-Time Turing Machines

This module proves the **Monotone $\omega$-Limit Computability Theorem** for $3$-tape
Infinite-Time Turing Machines (`ITTM3`): any total function $G : \mathbb{N} \to \mathbb{N}$ that is
the attained supremum of a `RegProg`-computable sequence $g : \mathbb{N} \to \mathbb{N} \to
\mathbb{N}$ (meaning $\forall x\, t,\; g(x, t) \le G(x)$ and $\forall x,\; \exists t_0,\; G(x) \le
g(x, t_0)$, such as Radó's Busy Beaver $\Sigma(n)$ approximated by bounded-time halting scores) is
$3$-tape ITTM-computable on unary tapes (`IsITTMComputableUnary G`).

Given a register program `p : RegProg (K + 2)` and designated output register
`outReg : Fin (K + 2)`, we construct a zero-flag Tape-Counter Machine `monotoneLimitTCM p outReg`
over $K + 5$ interleaved binary tracks:
- Track $0$ (`mlX K`): persistent unary input $\widehat{x}$, never modified after startup.
- Track $1$ (`mlT K`): unary iteration counter $t = 0, 1, 2, \dots$, incremented each round.
- Track $2$ (`mlOut K`): monotone unary output track, initialized to $\widehat{0}$ and only ever
  updated by writing `true` to cells $i < g(x, t)$, never erasing any bit.
- Tracks $3 + r$ (`mlReg r` for `r : Fin (K + 2)`): scratch registers hosting the embedded
  execution of `p`.

In each finite round $t$, the machine non-destructively copies `mlX` into `mlReg 0` and `mlT` into
`mlReg 1`, runs `p`, monotonically ORs `mlReg outReg` onto `mlOut`, clears all $K + 2$ register
tracks back to $0$, and increments `mlT`. Because `mlOut` stabilizes to $\widehat{G(x)}$ after the
attaining round $t_0$ while `inputTape`, `outputTape`, and cell $0$ of `scratchTape` remain constant
after startup, the $\limsup$ configuration at stage $\omega$ carries $\widehat{G(x)}$ on `mlOut`,
and the zero-flag limit dispatcher immediately unpacks `mlOut` onto `outputTape` and halts at stage
$\omega + 1 + k$.

## Main declarations

- `mlX`, `mlT`, `mlOut`, `mlReg`: canonical track indices for the $(K + 5)$-track monotone-limit
  Tape-Counter Machine.
- `MonotoneLimitQ`: finite control state space for `monotoneLimitTCM p outReg`, with `Inhabited`,
  `Nontrivial`, and `Fintype` instances.
- `monotoneLimitTCM`, `monotoneLimitStateCount`, `monotoneLimitITTM3`: the zero-flag
  `TCMMachine (K + 5) 0 (MonotoneLimitQ p)`, its compiled micro-state count, and the resulting
  `ITTM3`.
- `monotoneLimitITTM3_firstHaltsAt`, `monotoneLimitITTM3_evalPartFun`: pointwise halting at
  $\omega + 1 + k$ and partial-function output evaluation $\widehat{y} \in
  (\mathrm{monotoneLimitITTM3}\, p\, \mathrm{outReg}).\mathrm{evalPartFun}(\widehat{x})$.
- `isITTMComputableUnary_of_regProg_monotone_limit`: Monotone $\omega$-Limit Computability Theorem
  establishing `IsITTMComputableUnary G` for any attained supremum $G$ of a `RegProg`-computable
  two-argument sequence $g$.
- `isITTMComputableUnary_id_via_monotoneLimit`: concrete non-vacuity witness instantiating the
  theorem on `RegProg.skip` to compute `id : ℕ → ℕ`.
-/

@[expose] public section

section MonotoneLimitMachineDef

/-- Track $0$: persistent unary input $\widehat{x}$, populated by startup and never modified. -/
def mlX (K : ℕ) : Fin (K + 5) := ⟨0, by omega⟩

/-- Track $1$: unary iteration counter $t = 0, 1, 2, \dots$. -/
def mlT (K : ℕ) : Fin (K + 5) := ⟨1, by omega⟩

/-- Track $2$: monotone unary output track accumulating $\sup_{s < t} g(x, s)$ via `true`-only
writes. -/
def mlOut (K : ℕ) : Fin (K + 5) := ⟨2, by omega⟩

/-- Track $3 + r$: embedded register `r : Fin (K + 2)` for the simulated `RegProg (K + 2)`. -/
def mlReg {K : ℕ} (r : Fin (K + 2)) : Fin (K + 5) := ⟨3 + r.val, by omega⟩

lemma mlX_def (K : ℕ) : mlX K = ⟨0, by omega⟩ := rfl

lemma mlT_def (K : ℕ) : mlT K = ⟨1, by omega⟩ := rfl

lemma mlOut_def (K : ℕ) : mlOut K = ⟨2, by omega⟩ := rfl

lemma mlReg_def {K : ℕ} (r : Fin (K + 2)) : mlReg r = ⟨3 + r.val, by omega⟩ := rfl

@[simp, grind =] lemma mlX_val (K : ℕ) : (mlX K).val = 0 := rfl

@[simp, grind =] lemma mlT_val (K : ℕ) : (mlT K).val = 1 := rfl

@[simp, grind =] lemma mlOut_val (K : ℕ) : (mlOut K).val = 2 := rfl

@[simp, grind =] lemma mlReg_val {K : ℕ} (r : Fin (K + 2)) : (mlReg r).val = 3 + r.val := rfl

/-- `mlReg` embeds `Fin (K + 2)` injectively into `Fin (K + 5)`. -/
theorem mlReg_injective (K : ℕ) : Function.Injective (mlReg (K := K)) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; simp only [mlReg_val] at this; omega)

@[simp] lemma mlReg_inj {K : ℕ} {r₁ r₂ : Fin (K + 2)} : mlReg r₁ = mlReg r₂ ↔ r₁ = r₂ :=
  (mlReg_injective K).eq_iff

@[simp] lemma mlX_ne_mlT (K : ℕ) : mlX K ≠ mlT K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

@[simp] lemma mlX_ne_mlOut (K : ℕ) : mlX K ≠ mlOut K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

@[simp] lemma mlT_ne_mlOut (K : ℕ) : mlT K ≠ mlOut K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

@[simp] lemma mlReg_ne_mlX {K : ℕ} (r : Fin (K + 2)) : mlReg r ≠ mlX K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

@[simp] lemma mlReg_ne_mlT {K : ℕ} (r : Fin (K + 2)) : mlReg r ≠ mlT K := fun h ↦ by
  have := congrArg Fin.val h; simp only [mlReg_val, mlT_val] at this; omega

@[simp] lemma mlReg_ne_mlOut {K : ℕ} (r : Fin (K + 2)) : mlReg r ≠ mlOut K := fun h ↦ by
  have := congrArg Fin.val h; simp only [mlReg_val, mlOut_val] at this; omega

/-- Finite control state space for the monotone $\omega$-limit Tape-Counter Machine
`monotoneLimitTCM p outReg`. -/
inductive MonotoneLimitQ {K : ℕ} (p : RegProg (K + 2)) : Type
  /-- Probe `mlX` at position `mlReg 0` while non-destructively copying $x$ into register $0$. -/
  | copyXRead : MonotoneLimitQ p
  /-- Increment `mlReg 0` during the copy of $x$. -/
  | copyXInc : MonotoneLimitQ p
  /-- Probe `mlT` at position `mlReg 1` while non-destructively copying $t$ into register $1$. -/
  | copyTRead : MonotoneLimitQ p
  /-- Increment `mlReg 1` during the copy of $t$. -/
  | copyTInc : MonotoneLimitQ p
  /-- Active instruction node inside the embedded register program `p`. -/
  | progState (s : p.State) : MonotoneLimitQ p
  /-- Decrement `mlReg outReg` while monotonically ORing its value onto `mlOut`. -/
  | writeOutDec : MonotoneLimitQ p
  /-- Write `true` to `mlOut` at index `mlReg outReg` and return to `writeOutDec`. -/
  | writeOutBit : MonotoneLimitQ p
  /-- Clear embedded register `mlReg r` back to $0$ before advancing to `r + 1` or `incT`. -/
  | clearReg (r : Fin (K + 2)) : MonotoneLimitQ p
  /-- Increment the iteration counter `mlT` and restart the loop at `copyXRead`. -/
  | incT : MonotoneLimitQ p
  /-- Limit-stage halting state unpacking `mlOut` onto `outputTape` and halting. -/
  | doHalt : MonotoneLimitQ p
  deriving DecidableEq

/-- Canonical `Inhabited` instance on `MonotoneLimitQ p`, defaulting to `doHalt`. -/
instance MonotoneLimitQ.instInhabited {K : ℕ} (p : RegProg (K + 2)) :
    Inhabited (MonotoneLimitQ p) := ⟨.doHalt⟩

/-- `MonotoneLimitQ p` is nontrivial since `copyXRead` and `doHalt` are distinct. -/
theorem MonotoneLimitQ.nontrivial {K : ℕ} (p : RegProg (K + 2)) :
    Nontrivial (MonotoneLimitQ p) := ⟨⟨.copyXRead, .doHalt, nofun⟩⟩

/-- Finite enumeration of `MonotoneLimitQ p` via `p.State ⊕ Fin (K + 2) ⊕ Fin 8`. -/
instance MonotoneLimitQ.instFintype {K : ℕ} (p : RegProg (K + 2)) :
    Fintype (MonotoneLimitQ p) :=
  Fintype.ofEquiv (p.State ⊕ Fin (K + 2) ⊕ Fin 8)
    { toFun := fun
        | .inl s => .progState s
        | .inr (.inl r) => .clearReg r
        | .inr (.inr 0) => .copyXRead
        | .inr (.inr 1) => .copyXInc
        | .inr (.inr 2) => .copyTRead
        | .inr (.inr 3) => .copyTInc
        | .inr (.inr 4) => .writeOutDec
        | .inr (.inr 5) => .writeOutBit
        | .inr (.inr 6) => .incT
        | .inr (.inr 7) => .doHalt
      invFun := fun
        | .progState s => .inl s
        | .clearReg r => .inr (.inl r)
        | .copyXRead => .inr (.inr 0)
        | .copyXInc => .inr (.inr 1)
        | .copyTRead => .inr (.inr 2)
        | .copyTInc => .inr (.inr 3)
        | .writeOutDec => .inr (.inr 4)
        | .writeOutBit => .inr (.inr 5)
        | .incT => .inr (.inr 6)
        | .doHalt => .inr (.inr 7)
      left_inv := by
        rintro (s | r | ⟨i, hi⟩)
        · rfl
        · rfl
        · match i, hi with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      right_inv := by
        rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl }

/-- Zero-flag $(K + 5)$-track Tape-Counter Machine computing the monotone $\omega$-limit of
`p : RegProg (K + 2)` (read from register `outReg`) over iterations $t = 0, 1, 2, \dots$, halting
immediately after stage $\omega$ with `mlOut` unpacked onto `outputTape`. -/
def monotoneLimitTCM {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2)) :
    TCMMachine (K + 5) 0 (MonotoneLimitQ p) where
  init := .copyXRead
  prog
    | .copyXRead => .readBit (mlX K) (mlReg ⟨0, by omega⟩) .copyXInc .copyTRead
    | .copyXInc => .inc (mlReg ⟨0, by omega⟩) .copyXRead
    | .copyTRead =>
        .readBit (mlT K) (mlReg ⟨1, by omega⟩) .copyTInc
          (RegProg.entryTarget .writeOutDec p MonotoneLimitQ.progState)
    | .copyTInc => .inc (mlReg ⟨1, by omega⟩) .copyTRead
    | .progState s => RegProg.compileInstr mlReg .writeOutDec p MonotoneLimitQ.progState s
    | .writeOutDec => .dec (mlReg outReg) .writeOutBit (.clearReg ⟨0, by omega⟩)
    | .writeOutBit => .writeBit (mlOut K) (mlReg outReg) true .writeOutDec
    | .clearReg r =>
        .dec (mlReg r) (.clearReg r)
          (if h : r.val + 1 < K + 2 then .clearReg ⟨r.val + 1, h⟩ else .incT)
    | .incT => .inc (mlT K) .copyXRead
    | .doHalt => .halt (mlOut K)
  limDispatch _ := .doHalt

lemma monotoneLimitTCM_def {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2)) :
    monotoneLimitTCM p outReg =
      { init := .copyXRead
        prog := fun
          | .copyXRead => .readBit (mlX K) (mlReg ⟨0, by omega⟩) .copyXInc .copyTRead
          | .copyXInc => .inc (mlReg ⟨0, by omega⟩) .copyXRead
          | .copyTRead =>
              .readBit (mlT K) (mlReg ⟨1, by omega⟩) .copyTInc
                (RegProg.entryTarget .writeOutDec p MonotoneLimitQ.progState)
          | .copyTInc => .inc (mlReg ⟨1, by omega⟩) .copyTRead
          | .progState s => RegProg.compileInstr mlReg .writeOutDec p MonotoneLimitQ.progState s
          | .writeOutDec => .dec (mlReg outReg) .writeOutBit (.clearReg ⟨0, by omega⟩)
          | .writeOutBit => .writeBit (mlOut K) (mlReg outReg) true .writeOutDec
          | .clearReg r =>
              .dec (mlReg r) (.clearReg r)
                (if h : r.val + 1 < K + 2 then .clearReg ⟨r.val + 1, h⟩ else .incT)
          | .incT => .inc (mlT K) .copyXRead
          | .doHalt => .halt (mlOut K)
        limDispatch := fun _ ↦ .doHalt } := rfl

@[simp, grind =] lemma monotoneLimitTCM_init {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) : (monotoneLimitTCM p outReg).init = .copyXRead := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_copyXRead {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog .copyXRead =
      .readBit (mlX K) (mlReg ⟨0, by omega⟩) .copyXInc .copyTRead := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_copyXInc {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog .copyXInc = .inc (mlReg ⟨0, by omega⟩) .copyXRead := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_copyTRead {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog .copyTRead =
      .readBit (mlT K) (mlReg ⟨1, by omega⟩) .copyTInc
        (RegProg.entryTarget .writeOutDec p MonotoneLimitQ.progState) := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_copyTInc {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog .copyTInc = .inc (mlReg ⟨1, by omega⟩) .copyTRead := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_progState {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) (s : p.State) :
    (monotoneLimitTCM p outReg).prog (.progState s) =
      RegProg.compileInstr mlReg .writeOutDec p MonotoneLimitQ.progState s := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_writeOutDec {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog .writeOutDec =
      .dec (mlReg outReg) .writeOutBit (.clearReg ⟨0, by omega⟩) := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_writeOutBit {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog .writeOutBit =
      .writeBit (mlOut K) (mlReg outReg) true .writeOutDec := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_clearReg {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) (r : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog (.clearReg r) =
      .dec (mlReg r) (.clearReg r)
        (if h : r.val + 1 < K + 2 then .clearReg ⟨r.val + 1, h⟩ else .incT) := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_incT {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog .incT = .inc (mlT K) .copyXRead := rfl

@[simp, grind =] lemma monotoneLimitTCM_prog_doHalt {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) :
    (monotoneLimitTCM p outReg).prog .doHalt = .halt (mlOut K) := rfl

@[simp, grind =] lemma monotoneLimitTCM_limDispatch {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) (flags : Fin 0 → Bool) :
    (monotoneLimitTCM p outReg).limDispatch flags = .doHalt := rfl

/-- `p` is canonically embedded in `monotoneLimitTCM p outReg` along `mlReg`, exit state
`.writeOutDec`, and `MonotoneLimitQ.progState`. -/
theorem embeddedIn_monotoneLimitTCM {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2)) :
    p.EmbeddedIn (monotoneLimitTCM p outReg) mlReg .writeOutDec MonotoneLimitQ.progState :=
  fun _ ↦ rfl

/-- Compiled working-state budget for `monotoneLimitITTM3 p outReg`. -/
noncomputable def monotoneLimitStateCount {K : ℕ} (p : RegProg (K + 2)) : ℕ :=
  tcmStateCount (K + 5) 0 (MonotoneLimitQ p)

lemma monotoneLimitStateCount_def {K : ℕ} (p : RegProg (K + 2)) :
    monotoneLimitStateCount p = tcmStateCount (K + 5) 0 (MonotoneLimitQ p) := rfl

/-- Compiled $3$-tape Infinite-Time Turing Machine computing the monotone $\omega$-limit of
`p : RegProg (K + 2)` from register `outReg`. -/
noncomputable def monotoneLimitITTM3 {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2)) :
    ITTM3 (monotoneLimitStateCount p) :=
  (monotoneLimitTCM p outReg).toITTM3

lemma monotoneLimitITTM3_def {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2)) :
    monotoneLimitITTM3 p outReg = (monotoneLimitTCM p outReg).toITTM3 := rfl

end MonotoneLimitMachineDef

section MonotoneLimitSemantics

private lemma add_natCast_assoc (α : Ordinal.{0}) (a b : ℕ) :
    α + (a : Ordinal.{0}) + (b : Ordinal.{0}) = α + ((a + b : ℕ) : Ordinal.{0}) := by
  rw [add_assoc, ← Nat.cast_add]

private lemma track_cell_ne_zero {N : ℕ} (t : Fin N) (i : ℕ) :
    0 ≠ 0 + 1 + N * i + t.val := by omega

private lemma track_cell_ne_of_ne {N : ℕ} {t₁ t₂ : Fin N} (hne : t₁ ≠ t₂) (i₁ i₂ : ℕ) :
    0 + 1 + N * i₁ + t₁.val ≠ 0 + 1 + N * i₂ + t₂.val := by
  intro heq
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) t₁.isLt
  have hmod : (N * i₁ + t₁.val) % N = (N * i₂ + t₂.val) % N := congrArg (· % N) (by omega)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t₁.isLt,
    Nat.mul_add_mod, Nat.mod_eq_of_lt t₂.isLt] at hmod
  exact hne (Fin.ext hmod)

private lemma track_cell_ne_of_ne_idx {N : ℕ} [NeZero N] (t : Fin N) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    0 + 1 + N * i₁ + t.val ≠ 0 + 1 + N * i₂ + t.val := by
  intro heq; have hN : 0 < N := NeZero.pos N
  have hmul : N * i₁ = N * i₂ := by omega
  exact hne (Nat.eq_of_mul_eq_mul_left hN hmul)

private lemma tcmEncodedTape_of_zero_false_zeroFlags {N : ℕ} [NeZero N] {scr : ℕ → Bool}
    (h0 : scr 0 = false) :
    scr = tcmEncodedTape (fun (t : Fin N) (i : ℕ) ↦ scr (0 + 1 + N * i + t.val))
      (fun _ : Fin 0 ↦ false) := by
  ext p; rw [tcmEncodedTape_def]; dsimp only
  by_cases hp0 : p = 0
  · subst hp0; simpa using h0
  · have hN : 0 < N := NeZero.pos N
    simp only [hp0, ↓reduceIte, Nat.not_lt_zero, ↓reduceDIte, hN]
    congr 1; have hdiv := Nat.div_add_mod (p - (0 + 1)) N; omega

/-- Segment invariant on `[α, α + k)` for `monotoneLimitTCM p outReg`: no halting, constant
`tcmWallTape` / `unaryTape 0` / cell `0 = false`, all `mlOut` bits `< m` stay `true`, and all
`mlOut` bits `≥ m'` stay `false`. -/
private def MonotoneSeg {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    (x m m' : ℕ) (α : Ordinal.{0}) (k : ℕ) : Prop :=
  ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
    let c := (monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β
    c.state ≠ .halt ∧
    c.inputTape = tcmWallTape ∧
    c.outputTape = unaryTape 0 ∧
    c.scratchTape 0 = false ∧
    (∀ i < m, c.scratchTape (0 + 1 + (K + 5) * i + (mlOut K).val) = true) ∧
    (∀ i, m' ≤ i → c.scratchTape (0 + 1 + (K + 5) * i + (mlOut K).val) = false)

private lemma monotoneSeg_zero {K : ℕ} {p : RegProg (K + 2)} {outReg : Fin (K + 2)}
    {x m m' : ℕ} {α : Ordinal.{0}} : MonotoneSeg p outReg x m m' α 0 :=
  fun _ hle hlt ↦ absurd (by simpa using hlt) (not_lt.mpr hle)

private lemma monotoneSeg_mono {K : ℕ} {p : RegProg (K + 2)} {outReg : Fin (K + 2)}
    {x m₁ m₂ m₁' m₂' : ℕ} {α : Ordinal.{0}} {k : ℕ}
    (hm : m₂ ≤ m₁) (hm' : m₁' ≤ m₂') (h : MonotoneSeg p outReg x m₁ m₁' α k) :
    MonotoneSeg p outReg x m₂ m₂' α k := fun β hle hlt ↦ by
  obtain ⟨hs, hin, ho, h0, hltm, hgem⟩ := h β hle hlt
  exact ⟨hs, hin, ho, h0, fun i hi ↦ hltm i (lt_of_lt_of_le hi hm),
    fun i hi ↦ hgem i (le_trans hm' hi)⟩

private lemma monotoneSeg_trans {K : ℕ} {p : RegProg (K + 2)} {outReg : Fin (K + 2)}
    {x m m' : ℕ} {α : Ordinal.{0}} {k₁ k₂ : ℕ}
    (h₁ : MonotoneSeg p outReg x m m' α k₁)
    (h₂ : MonotoneSeg p outReg x m m' (α + (k₁ : Ordinal.{0})) k₂) :
    MonotoneSeg p outReg x m m' α (k₁ + k₂) := fun β hle hlt ↦ by
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · exact h₁ β hle hl
  · exact h₂ β hg hlt

private lemma monotoneSeg_of_const {K : ℕ} {p : RegProg (K + 2)} {outReg : Fin (K + 2)}
    {x m m' : ℕ} {α : Ordinal.{0}} {k : ℕ} {tracks : Fin (K + 5) → ℕ → Bool}
    {flags : Fin 0 → Bool}
    (hlo : ∀ i < m, tracks (mlOut K) i = true)
    (hhi : ∀ i, m' ≤ i → tracks (mlOut K) i = false)
    (hseg : ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).inputTape = tcmWallTape ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).scratchTape =
        tcmEncodedTape tracks flags ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).outputTape = unaryTape 0) :
    MonotoneSeg p outReg x m m' α k := fun β hle hlt ↦ by
  obtain ⟨hs, hin, hscr, ho⟩ := hseg β hle hlt
  exact ⟨hs, hin, ho, by rw [hscr, tcmEncodedTape_zero],
    fun i hi ↦ by rw [hscr, tcmEncodedTape_track, hlo i hi],
    fun i hi ↦ by rw [hscr, tcmEncodedTape_track, hhi i hi]⟩

private lemma monotoneSeg_of_local_ne_out {K : ℕ} {p : RegProg (K + 2)} {outReg : Fin (K + 2)}
    {x m m' v : ℕ} {α : Ordinal.{0}} {k : ℕ} {r : Fin (K + 5)} (hr : r ≠ mlOut K)
    {tracks : Fin (K + 5) → ℕ → Bool} {flags : Fin 0 → Bool}
    (hlo : ∀ i < m, tracks (mlOut K) i = true)
    (hhi : ∀ i, m' ≤ i → tracks (mlOut K) i = false)
    (hseg : ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).inputTape = tcmWallTape ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).outputTape = unaryTape 0 ∧
      ∀ cell ≠ 0 + 1 + (K + 5) * v + r.val,
        ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).scratchTape cell =
          tcmEncodedTape tracks flags cell) :
    MonotoneSeg p outReg x m m' α k := fun β hle hlt ↦ by
  obtain ⟨hs, hin, ho, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hin, ho, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hscr 0 (track_cell_ne_zero r v), tcmEncodedTape_zero]
  · rw [hscr _ (track_cell_ne_of_ne hr.symm i v), tcmEncodedTape_track, hlo i hi]
  · rw [hscr _ (track_cell_ne_of_ne hr.symm i v), tcmEncodedTape_track, hhi i hi]

private lemma unaryTape_lo {m i : ℕ} (hi : i < m) : unaryTape m i = true := by
  rw [unaryTape_apply]; exact decide_eq_true hi

private lemma unaryTape_hi {m i : ℕ} (hi : m ≤ i) : unaryTape m i = false := by
  rw [unaryTape_apply]; exact decide_eq_false (Nat.not_lt.mpr hi)

private lemma monotoneSeg_of_const_unary {K : ℕ} {p : RegProg (K + 2)} {outReg : Fin (K + 2)}
    {x m : ℕ} {α : Ordinal.{0}} {k : ℕ} {tracks : Fin (K + 5) → ℕ → Bool}
    {flags : Fin 0 → Bool} (hout : tracks (mlOut K) = unaryTape m)
    (hseg : ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).inputTape = tcmWallTape ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).scratchTape =
        tcmEncodedTape tracks flags ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).outputTape = unaryTape 0) :
    MonotoneSeg p outReg x m m α k :=
  monotoneSeg_of_const (fun _ hi ↦ by rw [hout]; exact unaryTape_lo hi)
    (fun _ hi ↦ by rw [hout]; exact unaryTape_hi hi) hseg

private lemma monotoneSeg_of_local_unary {K : ℕ} {p : RegProg (K + 2)} {outReg : Fin (K + 2)}
    {x m v : ℕ} {α : Ordinal.{0}} {k : ℕ} {r : Fin (K + 5)} (hr : r ≠ mlOut K)
    {tracks : Fin (K + 5) → ℕ → Bool} {flags : Fin 0 → Bool}
    (hout : tracks (mlOut K) = unaryTape m)
    (hseg : ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).inputTape = tcmWallTape ∧
      ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).outputTape = unaryTape 0 ∧
      ∀ cell ≠ 0 + 1 + (K + 5) * v + r.val,
        ((monotoneLimitTCM p outReg).toITTM3.evalConfig (unaryTape x) β).scratchTape cell =
          tcmEncodedTape tracks flags cell) :
    MonotoneSeg p outReg x m m α k :=
  monotoneSeg_of_local_ne_out hr (fun _ hi ↦ by rw [hout]; exact unaryTape_lo hi)
    (fun _ hi ↦ by rw [hout]; exact unaryTape_hi hi) hseg

/-- Generic non-destructive copy loop from unary track `src` into unary track `dst` (`dst ≠ mlOut`,
`src ≠ dst`). -/
private lemma run_copy_loop {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    (x m : ℕ) {src dst : Fin (K + 5)} (hsd : src ≠ dst) (hdOut : dst ≠ mlOut K)
    {qRead qInc qDone : MonotoneLimitQ p}
    (hRead : (monotoneLimitTCM p outReg).prog qRead = .readBit src dst qInc qDone)
    (hInc : (monotoneLimitTCM p outReg).prog qInc = .inc dst qRead) :
    ∀ (d v val : ℕ), val - v = d → v ≤ val →
      ∀ {α : Ordinal.{0}} {tracks : Fin (K + 5) → ℕ → Bool} {flags : Fin 0 → Bool},
        (monotoneLimitTCM p outReg).Matches (unaryTape x) α qRead tracks flags →
        tracks src = unaryTape val → tracks dst = unaryTape v →
        tracks (mlOut K) = unaryTape m →
        ∃ k : ℕ, 0 < k ∧
          (monotoneLimitTCM p outReg).Matches (unaryTape x) (α + (k : Ordinal.{0})) qDone
            (Function.update tracks dst (unaryTape val)) flags ∧
          MonotoneSeg p outReg x m m α k
  | 0, v, val, hd, hle, α, tracks, flags, hM, hsrc, hdst, hout => by
    have hv : v = val := by omega
    subst hv
    have hbit : tracks src v = false := by rw [hsrc]; exact unaryTape_hi le_rfl
    obtain ⟨k, hk, hM', hseg⟩ :=
      (monotoneLimitTCM p outReg).step_readBit (unaryTape x) hM hRead hdst
    rw [hbit] at hM'; simp only [Bool.false_eq_true, ↓reduceIte] at hM'
    rw [show Function.update tracks dst (unaryTape v) = tracks by
      rw [← hdst, Function.update_eq_self]]
    exact ⟨k, hk, hM', monotoneSeg_of_const_unary hout hseg⟩
  | d + 1, v, val, hd, hle, α, tracks, flags, hM, hsrc, hdst, hout => by
    have hbit : tracks src v = true := by rw [hsrc]; exact unaryTape_lo (by omega)
    obtain ⟨k₁, hk₁, hM₁, hseg₁⟩ :=
      (monotoneLimitTCM p outReg).step_readBit (unaryTape x) hM hRead hdst
    rw [hbit] at hM₁; simp only [↓reduceIte] at hM₁
    obtain ⟨k₂, _, hM₂, hseg₂⟩ :=
      (monotoneLimitTCM p outReg).step_inc (unaryTape x) hM₁ hInc hdst
    rw [add_natCast_assoc] at hM₂
    have hsrc₂ : Function.update tracks dst (unaryTape (v + 1)) src = unaryTape val := by
      rw [Function.update_of_ne hsd, hsrc]
    have hout₂ : Function.update tracks dst (unaryTape (v + 1)) (mlOut K) = unaryTape m := by
      rw [Function.update_of_ne hdOut.symm, hout]
    obtain ⟨k₃, _, hM₃, hseg₃⟩ := run_copy_loop p outReg x m hsd hdOut hRead hInc d (v + 1) val
      (by omega) (by omega) hM₂ hsrc₂ (Function.update_self _ _ _) hout₂
    rw [Function.update_idem, add_natCast_assoc] at hM₃
    exact ⟨k₁ + k₂ + k₃, by omega, hM₃,
      monotoneSeg_trans (monotoneSeg_trans (monotoneSeg_of_const_unary hout hseg₁)
        (monotoneSeg_of_local_unary hdOut hout hseg₂)) hseg₃⟩

private lemma update_tracks_mlReg {K : ℕ} {tracks : Fin (K + 5) → ℕ → Bool}
    {regs : Fin (K + 2) → ℕ} (htr : ∀ s : Fin (K + 2), tracks (mlReg s) = unaryTape (regs s))
    (r : Fin (K + 2)) (v : ℕ) (s : Fin (K + 2)) :
    Function.update tracks (mlReg r) (unaryTape v) (mlReg s) =
      unaryTape (Function.update regs r v s) := by
  rcases eq_or_ne s r with rfl | hne <;> simp [*, htr s]

/-- Verified execution of an embedded `RegProg (K + 2)` inside `monotoneLimitTCM p outReg`,
preserving `mlX`, `mlT`, `mlOut`, and `MonotoneSeg` (including `scratchTape 0 = false`) at every
intermediate stage. -/
private lemma run_embedded_prog {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    (x m : ℕ) {q : RegProg (K + 2)} {exitQ : MonotoneLimitQ p} {ι : q.State → MonotoneLimitQ p}
    (hemb : q.EmbeddedIn (monotoneLimitTCM p outReg) mlReg exitQ ι)
    {α : Ordinal.{0}} {tracks : Fin (K + 5) → ℕ → Bool} {flags : Fin 0 → Bool}
    {regs regs' : Fin (K + 2) → ℕ}
    (hM : (monotoneLimitTCM p outReg).Matches (unaryTape x) α
      (RegProg.entryTarget exitQ q ι) tracks flags)
    (htr : ∀ r : Fin (K + 2), tracks (mlReg r) = unaryTape (regs r))
    (hout : tracks (mlOut K) = unaryTape m) (heval : q.Eval regs regs') :
    ∃ (k : ℕ) (tracks' : Fin (K + 5) → ℕ → Bool),
      (monotoneLimitTCM p outReg).Matches (unaryTape x) (α + (k : Ordinal.{0})) exitQ
        tracks' flags ∧
      (∀ r : Fin (K + 2), tracks' (mlReg r) = unaryTape (regs' r)) ∧
      tracks' (mlX K) = tracks (mlX K) ∧
      tracks' (mlT K) = tracks (mlT K) ∧
      tracks' (mlOut K) = tracks (mlOut K) ∧
      MonotoneSeg p outReg x m m α k := by
  induction heval generalizing exitQ α tracks with
  | skip _ =>
    exact ⟨0, tracks, by simpa using hM, htr, rfl, rfl, rfl, monotoneSeg_zero⟩
  | inc r regs =>
    obtain ⟨k, _, hM', hseg⟩ :=
      (monotoneLimitTCM p outReg).step_inc (unaryTape x) hM (hemb ()) (htr r)
    exact ⟨k, Function.update tracks (mlReg r) (unaryTape (regs r + 1)), hM',
      update_tracks_mlReg htr r (regs r + 1),
      Function.update_of_ne (mlReg_ne_mlX r).symm _ _,
      Function.update_of_ne (mlReg_ne_mlT r).symm _ _,
      Function.update_of_ne (mlReg_ne_mlOut r).symm _ _,
      monotoneSeg_of_local_unary (mlReg_ne_mlOut r) hout hseg⟩
  | @decPos r _ _ _ _ v hr _ ih =>
    obtain ⟨k₁, _, hM₁, hseg₁⟩ :=
      (monotoneLimitTCM p outReg).step_dec_pos (unaryTape x) hM (hemb (.inl ())) (by rw [htr r, hr])
    have hout₁ : Function.update tracks (mlReg r) (unaryTape v) (mlOut K) = unaryTape m := by
      rw [Function.update_of_ne (mlReg_ne_mlOut r).symm, hout]
    obtain ⟨k₂, tracks', hM₂, htr', hx', ht', ho', hseg₂⟩ :=
      ih (fun s ↦ hemb (.inr (.inl s))) hM₁ (update_tracks_mlReg htr r v) hout₁
    rw [add_natCast_assoc] at hM₂
    exact ⟨k₁ + k₂, tracks', hM₂, htr',
      hx'.trans (Function.update_of_ne (mlReg_ne_mlX r).symm _ _),
      ht'.trans (Function.update_of_ne (mlReg_ne_mlT r).symm _ _),
      ho'.trans (Function.update_of_ne (mlReg_ne_mlOut r).symm _ _),
      monotoneSeg_trans (monotoneSeg_of_local_unary (mlReg_ne_mlOut r) hout hseg₁) hseg₂⟩
  | @decZero r _ _ _ _ hr _ ih =>
    have hr0 : tracks (mlReg r) 0 = false := by rw [htr r, hr]; exact unaryTape_hi le_rfl
    obtain ⟨k₁, _, hM₁, hseg₁⟩ :=
      (monotoneLimitTCM p outReg).step_dec_zero (unaryTape x) hM (hemb (.inl ())) hr0
    obtain ⟨k₂, tracks', hM₂, htr', hx', ht', ho', hseg₂⟩ :=
      ih (fun s ↦ hemb (.inr (.inr s))) hM₁ htr hout
    rw [add_natCast_assoc] at hM₂
    exact ⟨k₁ + k₂, tracks', hM₂, htr', hx', ht', ho',
      monotoneSeg_trans (monotoneSeg_of_const_unary hout hseg₁) hseg₂⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨k₁, tracks₁, hM₁, htr₁, hx₁, ht₁, ho₁, hseg₁⟩ := ih₁ (fun s ↦ hemb (.inl s)) hM htr hout
    obtain ⟨k₂, tracks₂, hM₂, htr₂, hx₂, ht₂, ho₂, hseg₂⟩ :=
      ih₂ (fun s ↦ hemb (.inr s)) hM₁ htr₁ (ho₁.trans hout)
    rw [add_natCast_assoc] at hM₂
    exact ⟨k₁ + k₂, tracks₂, hM₂, htr₂, hx₂.trans hx₁, ht₂.trans ht₁, ho₂.trans ho₁,
      monotoneSeg_trans hseg₁ hseg₂⟩
  | @whileZero r _ _ hr =>
    have hr0 : tracks (mlReg r) 0 = false := by rw [htr r, hr]; exact unaryTape_hi le_rfl
    obtain ⟨k, _, hM', hseg⟩ :=
      (monotoneLimitTCM p outReg).step_dec_zero (unaryTape x) hM (hemb (.inl ())) hr0
    exact ⟨k, tracks, hM', htr, rfl, rfl, rfl, monotoneSeg_of_const_unary hout hseg⟩
  | @whilePos r _ _ _ _ v hr _ _ ihB ihL =>
    obtain ⟨k₁, _, hM₁, hseg₁⟩ :=
      (monotoneLimitTCM p outReg).step_dec_pos (unaryTape x) hM (hemb (.inl ())) (by rw [htr r, hr])
    have hout₁ : Function.update tracks (mlReg r) (unaryTape v) (mlOut K) = unaryTape m := by
      rw [Function.update_of_ne (mlReg_ne_mlOut r).symm, hout]
    obtain ⟨k₂, tracks₂, hM₂, htr₂, hx₂, ht₂, ho₂, hseg₂⟩ :=
      ihB (fun s ↦ hemb (.inr s)) hM₁ (update_tracks_mlReg htr r v) hout₁
    rw [add_natCast_assoc] at hM₂
    obtain ⟨k₃, tracks₃, hM₃, htr₃, hx₃, ht₃, ho₃, hseg₃⟩ :=
      ihL hemb hM₂ htr₂ (ho₂.trans hout₁)
    rw [add_natCast_assoc] at hM₃
    exact ⟨k₁ + k₂ + k₃, tracks₃, hM₃, htr₃,
      hx₃.trans (hx₂.trans (Function.update_of_ne (mlReg_ne_mlX r).symm _ _)),
      ht₃.trans (ht₂.trans (Function.update_of_ne (mlReg_ne_mlT r).symm _ _)),
      ho₃.trans (ho₂.trans (Function.update_of_ne (mlReg_ne_mlOut r).symm _ _)),
      monotoneSeg_trans (monotoneSeg_trans
        (monotoneSeg_of_local_unary (mlReg_ne_mlOut r) hout hseg₁) hseg₂) hseg₃⟩

/-- Phase (d): monotonically ORs `mlReg outReg` (`unaryTape v`, `v ≤ m'`) onto `mlOut` (`curOut`),
never erasing any bit of `mlOut` and preserving `MonotoneSeg p outReg x m m'`. -/
private lemma run_writeOut_loop {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    (x m m' : ℕ) :
    ∀ (v : ℕ), v ≤ m' →
      ∀ {α : Ordinal.{0}} {tracks : Fin (K + 5) → ℕ → Bool} {flags : Fin 0 → Bool},
        (monotoneLimitTCM p outReg).Matches (unaryTape x) α .writeOutDec tracks flags →
        tracks (mlReg outReg) = unaryTape v →
        (∀ i < m, tracks (mlOut K) i = true) →
        (∀ i, m' ≤ i → tracks (mlOut K) i = false) →
        ∃ k : ℕ, 0 < k ∧
          (monotoneLimitTCM p outReg).Matches (unaryTape x) (α + (k : Ordinal.{0}))
            (.clearReg ⟨0, by omega⟩)
            (Function.update (Function.update tracks (mlReg outReg) (unaryTape 0)) (mlOut K)
              (fun i ↦ tracks (mlOut K) i || decide (i < v))) flags ∧
          MonotoneSeg p outReg x m m' α k
  | 0, _, α, tracks, flags, hM, hreg, hlo, hhi => by
    have hr0 : tracks (mlReg outReg) 0 = false := by rw [hreg]; exact unaryTape_hi le_rfl
    obtain ⟨k, hk, hM', hseg⟩ :=
      (monotoneLimitTCM p outReg).step_dec_zero (unaryTape x) hM
        (monotoneLimitTCM_prog_writeOutDec p outReg) hr0
    have hupd : Function.update (Function.update tracks (mlReg outReg) (unaryTape 0)) (mlOut K)
        (fun i ↦ tracks (mlOut K) i || decide (i < 0)) = tracks := by
      ext t i
      rcases eq_or_ne t (mlOut K) with rfl | hneOut
      · simp
      · rw [Function.update_of_ne hneOut]
        rcases eq_or_ne t (mlReg outReg) with rfl | hneReg
        · rw [Function.update_self, hreg]
        · rw [Function.update_of_ne hneReg]
    rw [hupd]
    exact ⟨k, hk, hM', monotoneSeg_of_const hlo hhi hseg⟩
  | u + 1, hv, α, tracks, flags, hM, hreg, hlo, hhi => by
    obtain ⟨k₁, hk₁, hM₁, hseg₁⟩ :=
      (monotoneLimitTCM p outReg).step_dec_pos (unaryTape x) hM
        (monotoneLimitTCM_prog_writeOutDec p outReg) hreg
    set tracks₁ := Function.update tracks (mlReg outReg) (unaryTape u)
    have hreg₁ : tracks₁ (mlReg outReg) = unaryTape u := Function.update_self _ _ _
    have hout₁ : tracks₁ (mlOut K) = tracks (mlOut K) :=
      Function.update_of_ne (mlReg_ne_mlOut outReg).symm _ _
    obtain ⟨k₂, _, hM₂, hseg₂⟩ :=
      (monotoneLimitTCM p outReg).step_writeBit (unaryTape x) hM₁
        (monotoneLimitTCM_prog_writeOutBit p outReg) hreg₁
    rw [add_natCast_assoc] at hM₂
    set tracks₂ := Function.update tracks₁ (mlOut K) (Function.update (tracks₁ (mlOut K)) u true)
    have hreg₂ : tracks₂ (mlReg outReg) = unaryTape u := by
      dsimp only [tracks₂]; rw [Function.update_of_ne (mlReg_ne_mlOut outReg), hreg₁]
    have hlo₂ : ∀ i < m, tracks₂ (mlOut K) i = true := fun i hi ↦ by
      dsimp only [tracks₂]; rw [Function.update_self]
      rcases eq_or_ne i u with rfl | hne
      · simp
      · rw [Function.update_of_ne hne, hout₁]; exact hlo i hi
    have hhi₂ : ∀ i, m' ≤ i → tracks₂ (mlOut K) i = false := fun i hi ↦ by
      dsimp only [tracks₂]
      rw [Function.update_self, Function.update_of_ne (by omega : i ≠ u), hout₁]
      exact hhi i hi
    obtain ⟨k₃, _, hM₃, hseg₃⟩ :=
      run_writeOut_loop p outReg x m m' u (by omega) hM₂ hreg₂ hlo₂ hhi₂
    have hfinal :
        Function.update (Function.update tracks₂ (mlReg outReg) (unaryTape 0)) (mlOut K)
          (fun i ↦ tracks₂ (mlOut K) i || decide (i < u)) =
        Function.update (Function.update tracks (mlReg outReg) (unaryTape 0)) (mlOut K)
          (fun i ↦ tracks (mlOut K) i || decide (i < u + 1)) := by
      ext t i
      rcases eq_or_ne t (mlOut K) with rfl | hneOut
      · simp only [Function.update_self, tracks₂, hout₁]
        rcases eq_or_ne i u with rfl | hne
        · simp
        · rw [Function.update_of_ne hne]
          have hiff : (i < u) ↔ (i < u + 1) := by omega
          simp [hiff]
      · rw [Function.update_of_ne hneOut, Function.update_of_ne hneOut]
        rcases eq_or_ne t (mlReg outReg) with rfl | hneReg
        · simp
        · rw [Function.update_of_ne hneReg, Function.update_of_ne hneReg]
          simp [tracks₂, tracks₁, hneOut, hneReg]
    rw [hfinal, add_natCast_assoc] at hM₃
    have hs₁ : MonotoneSeg p outReg x m m' α k₁ :=
      monotoneSeg_of_local_ne_out (mlReg_ne_mlOut outReg) hlo hhi hseg₁
    have hs₂ : MonotoneSeg p outReg x m m' (α + (k₁ : Ordinal.{0})) k₂ := fun β hle hlt ↦ by
      obtain ⟨hs, hin, ho, hcell, hother⟩ := hseg₂ β hle hlt
      refine ⟨hs, hin, ho, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hother 0 (track_cell_ne_zero (mlOut K) u), tcmEncodedTape_zero]
      · rcases eq_or_ne i u with rfl | hne
        · rcases hcell with h1 | h2
          · rw [h1, hout₁]; exact hlo i hi
          · exact h2
        · rw [hother _ (track_cell_ne_of_ne_idx (mlOut K) hne), tcmEncodedTape_track, hout₁]
          exact hlo i hi
      · rw [hother _ (track_cell_ne_of_ne_idx (mlOut K) (by omega : i ≠ u)),
          tcmEncodedTape_track, hout₁]
        exact hhi i hi
    exact ⟨k₁ + k₂ + k₃, by omega, hM₃, monotoneSeg_trans (monotoneSeg_trans hs₁ hs₂) hseg₃⟩

/-- Clears a single embedded register track `mlReg r` down to `unaryTape 0`. -/
private lemma run_clear_reg {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    (x m : ℕ) (r : Fin (K + 2)) :
    ∀ (v : ℕ) {α : Ordinal.{0}} {tracks : Fin (K + 5) → ℕ → Bool} {flags : Fin 0 → Bool},
      (monotoneLimitTCM p outReg).Matches (unaryTape x) α (.clearReg r) tracks flags →
      tracks (mlReg r) = unaryTape v → tracks (mlOut K) = unaryTape m →
      ∃ k : ℕ, 0 < k ∧
        (monotoneLimitTCM p outReg).Matches (unaryTape x) (α + (k : Ordinal.{0}))
          (if h : r.val + 1 < K + 2 then .clearReg ⟨r.val + 1, h⟩ else .incT)
          (Function.update tracks (mlReg r) (unaryTape 0)) flags ∧
        MonotoneSeg p outReg x m m α k
  | 0, α, tracks, flags, hM, hreg, hout => by
    have hr0 : tracks (mlReg r) 0 = false := by rw [hreg]; exact unaryTape_hi le_rfl
    obtain ⟨k, hk, hM', hseg⟩ :=
      (monotoneLimitTCM p outReg).step_dec_zero (unaryTape x) hM
        (monotoneLimitTCM_prog_clearReg p outReg r) hr0
    rw [show Function.update tracks (mlReg r) (unaryTape 0) = tracks by
      rw [← hreg, Function.update_eq_self]]
    exact ⟨k, hk, hM', monotoneSeg_of_const_unary hout hseg⟩
  | u + 1, α, tracks, flags, hM, hreg, hout => by
    obtain ⟨k₁, hk₁, hM₁, hseg₁⟩ :=
      (monotoneLimitTCM p outReg).step_dec_pos (unaryTape x) hM
        (monotoneLimitTCM_prog_clearReg p outReg r) hreg
    have hout₁ : Function.update tracks (mlReg r) (unaryTape u) (mlOut K) = unaryTape m := by
      rw [Function.update_of_ne (mlReg_ne_mlOut r).symm, hout]
    obtain ⟨k₂, _, hM₂, hseg₂⟩ :=
      run_clear_reg p outReg x m r u hM₁ (Function.update_self _ _ _) hout₁
    rw [Function.update_idem, add_natCast_assoc] at hM₂
    exact ⟨k₁ + k₂, by omega, hM₂,
      monotoneSeg_trans (monotoneSeg_of_local_unary (mlReg_ne_mlOut r) hout hseg₁) hseg₂⟩

/-- Clears all embedded registers `mlReg s` with `r.val ≤ s.val` down to `unaryTape 0`, arriving at
`.incT`. -/
private lemma run_clear_all_regs {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    (x m : ℕ) :
    ∀ (d : ℕ) (r : Fin (K + 2)), K + 2 - r.val = d →
      ∀ {α : Ordinal.{0}} {tracks : Fin (K + 5) → ℕ → Bool} {flags : Fin 0 → Bool}
        {regs : Fin (K + 2) → ℕ},
        (monotoneLimitTCM p outReg).Matches (unaryTape x) α (.clearReg r) tracks flags →
        (∀ s : Fin (K + 2), tracks (mlReg s) = unaryTape (if s.val < r.val then 0 else regs s)) →
        tracks (mlOut K) = unaryTape m →
        ∃ (k : ℕ) (tracks' : Fin (K + 5) → ℕ → Bool),
          0 < k ∧
          (monotoneLimitTCM p outReg).Matches (unaryTape x) (α + (k : Ordinal.{0})) .incT
            tracks' flags ∧
          (∀ s : Fin (K + 2), tracks' (mlReg s) = unaryTape 0) ∧
          tracks' (mlX K) = tracks (mlX K) ∧
          tracks' (mlT K) = tracks (mlT K) ∧
          tracks' (mlOut K) = tracks (mlOut K) ∧
          MonotoneSeg p outReg x m m α k
  | 0, r, hd, _, _, _, _, _, _, _ => absurd hd (by have := r.isLt; omega)
  | 1, r, hd, α, tracks, flags, regs, hM, hregs, hout => by
    have hnot : ¬ (r.val + 1 < K + 2) := by omega
    have hreg : tracks (mlReg r) = unaryTape (regs r) := by simpa using hregs r
    obtain ⟨k, hk, hM', hseg⟩ := run_clear_reg p outReg x m r (regs r) hM hreg hout
    simp only [hnot, ↓reduceDIte] at hM'
    refine ⟨k, Function.update tracks (mlReg r) (unaryTape 0), hk, hM', fun s ↦ ?_,
      Function.update_of_ne (mlReg_ne_mlX r).symm _ _,
      Function.update_of_ne (mlReg_ne_mlT r).symm _ _,
      Function.update_of_ne (mlReg_ne_mlOut r).symm _ _, hseg⟩
    rcases eq_or_ne s r with rfl | hne
    · exact Function.update_self _ _ _
    · rw [Function.update_of_ne (fun heq ↦ hne (mlReg_injective K heq)), hregs s]
      have hlt : s.val < r.val := by
        have := s.isLt; have : s.val ≠ r.val := fun h ↦ hne (Fin.ext h); omega
      simp [hlt]
  | d + 2, r, hd, α, tracks, flags, regs, hM, hregs, hout => by
    have hlt : r.val + 1 < K + 2 := by omega
    have hreg : tracks (mlReg r) = unaryTape (regs r) := by simpa using hregs r
    obtain ⟨k₁, hk₁, hM₁, hseg₁⟩ := run_clear_reg p outReg x m r (regs r) hM hreg hout
    simp only [hlt, ↓reduceDIte] at hM₁
    let r' : Fin (K + 2) := ⟨r.val + 1, hlt⟩
    have hregs₁ : ∀ s : Fin (K + 2),
        Function.update tracks (mlReg r) (unaryTape 0) (mlReg s) =
          unaryTape (if s.val < r'.val then 0 else regs s) := fun s ↦ by
      rcases eq_or_ne s r with rfl | hne
      · simp [r']
      · rw [Function.update_of_ne (fun heq ↦ hne (mlReg_injective K heq)), hregs s]
        have hiff : (s.val < r.val) ↔ (s.val < r'.val) := by
          have : s.val ≠ r.val := fun h ↦ hne (Fin.ext h); dsimp [r']; omega
        simp [hiff]
    have hout₁ : Function.update tracks (mlReg r) (unaryTape 0) (mlOut K) = unaryTape m := by
      rw [Function.update_of_ne (mlReg_ne_mlOut r).symm, hout]
    obtain ⟨k₂, tracks₂, _, hM₂, hregs₂, hx₂, ht₂, ho₂, hseg₂⟩ :=
      run_clear_all_regs p outReg x m (d + 1) r' (by dsimp [r']; omega) hM₁ hregs₁ hout₁
    rw [add_natCast_assoc] at hM₂
    exact ⟨k₁ + k₂, tracks₂, by omega, hM₂, hregs₂,
      hx₂.trans (Function.update_of_ne (mlReg_ne_mlX r).symm _ _),
      ht₂.trans (Function.update_of_ne (mlReg_ne_mlT r).symm _ _),
      ho₂.trans (Function.update_of_ne (mlReg_ne_mlOut r).symm _ _),
      monotoneSeg_trans hseg₁ hseg₂⟩

/-- Canonical track configuration at the start of round `t`: `mlX = unaryTape x`,
`mlT = unaryTape t`, `mlOut = unaryTape m`, and all register tracks `mlReg r = unaryTape 0`. -/
private def iterTracks (K x t m : ℕ) : Fin (K + 5) → ℕ → Bool := fun track ↦
  if track.val = 0 then unaryTape x
  else if track.val = 1 then unaryTape t
  else if track.val = 2 then unaryTape m
  else unaryTape 0

private lemma iterTracks_mlX (K x t m : ℕ) : iterTracks K x t m (mlX K) = unaryTape x := rfl

private lemma iterTracks_mlT (K x t m : ℕ) : iterTracks K x t m (mlT K) = unaryTape t := rfl

private lemma iterTracks_mlOut (K x t m : ℕ) : iterTracks K x t m (mlOut K) = unaryTape m := rfl

private lemma iterTracks_mlReg {K : ℕ} (x t m : ℕ) (r : Fin (K + 2)) :
    iterTracks K x t m (mlReg r) = unaryTape 0 := by
  have h1 : 3 + r.val ≠ 1 := by omega
  have h2 : 3 + r.val ≠ 2 := by omega
  simp [iterTracks, h1, h2]

private lemma iterTracks_zero_eq_startup (K x : ℕ) :
    Function.update (fun (_ : Fin (K + 5)) (_ : ℕ) ↦ false) (0 : Fin (K + 5)) (unaryTape x) =
      iterTracks K x 0 0 := by
  ext track i
  by_cases h0 : track.val = 0
  · have htr : track = 0 := Fin.ext h0; subst htr; simp [iterTracks]
  · have hne : track ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
    rw [Function.update_of_ne hne]; simp [iterTracks, h0]

private lemma unaryTape_or_eq_max (m v : ℕ) :
    (fun i ↦ unaryTape m i || decide (i < v)) = unaryTape (max m v) := by
  ext i; simp only [unaryTape_apply]
  by_cases h1 : i < m <;> by_cases h2 : i < v <;> simp [h1, h2, lt_max_iff]

/-- Single complete round `t → t + 1` of `monotoneLimitTCM p outReg`: takes `d > 0` steps,
updates `mlT` to `t + 1` and `mlOut` to `max m v`, resets all registers to `0`, and maintains
`MonotoneSeg p outReg x m (max m v)`. -/
private lemma run_iteration {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    {x t m v : ℕ} {regs' : Fin (K + 2) → ℕ} {τ : ℕ}
    (hM : (monotoneLimitTCM p outReg).Matches (unaryTape x) (τ : Ordinal.{0}) .copyXRead
      (iterTracks K x t m) (fun _ ↦ false))
    (heval : p.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then t else 0) regs')
    (houtVal : regs' outReg = v) :
    ∃ d : ℕ, 0 < d ∧
      (monotoneLimitTCM p outReg).Matches (unaryTape x) ((τ + d : ℕ) : Ordinal.{0}) .copyXRead
        (iterTracks K x (t + 1) (max m v)) (fun _ ↦ false) ∧
      MonotoneSeg p outReg x m (max m v) (τ : Ordinal.{0}) d := by
  have hmle : m ≤ max m v := le_max_left m v
  have hvle : v ≤ max m v := le_max_right m v
  let r0 : Fin (K + 2) := ⟨0, by omega⟩
  let r1 : Fin (K + 2) := ⟨1, by omega⟩
  have hr01 : mlReg r0 ≠ mlReg r1 := fun h ↦ by
    have := congrArg Fin.val (mlReg_injective K h); simp [r0, r1] at this
  -- Phase (a): copy mlX into mlReg 0
  obtain ⟨k₁, hk₁, hM₁, hseg₁⟩ := run_copy_loop p outReg x m (mlReg_ne_mlX r0).symm
    (mlReg_ne_mlOut r0) (monotoneLimitTCM_prog_copyXRead p outReg)
    (monotoneLimitTCM_prog_copyXInc p outReg) x 0 x (by omega) (Nat.zero_le x)
    hM (iterTracks_mlX K x t m) (iterTracks_mlReg x t m r0) (iterTracks_mlOut K x t m)
  set tr₁ := Function.update (iterTracks K x t m) (mlReg r0) (unaryTape x)
  -- Phase (b): copy mlT into mlReg 1
  have ht₁ : tr₁ (mlT K) = unaryTape t := by
    dsimp only [tr₁]
    rw [Function.update_of_ne (mlReg_ne_mlT r0).symm]; exact iterTracks_mlT K x t m
  have hr1₁ : tr₁ (mlReg r1) = unaryTape 0 := by
    dsimp only [tr₁]; rw [Function.update_of_ne hr01.symm]; exact iterTracks_mlReg x t m r1
  have ho₁ : tr₁ (mlOut K) = unaryTape m := by
    dsimp only [tr₁]
    rw [Function.update_of_ne (mlReg_ne_mlOut r0).symm]; exact iterTracks_mlOut K x t m
  obtain ⟨k₂, _, hM₂, hseg₂⟩ := run_copy_loop p outReg x m (mlReg_ne_mlT r1).symm
    (mlReg_ne_mlOut r1) (monotoneLimitTCM_prog_copyTRead p outReg)
    (monotoneLimitTCM_prog_copyTInc p outReg) t 0 t (by omega) (Nat.zero_le t)
    hM₁ ht₁ hr1₁ ho₁
  rw [add_natCast_assoc] at hM₂
  set tr₂ := Function.update tr₁ (mlReg r1) (unaryTape t)
  -- Phase (c): execute embedded register program p
  have htr₂ : ∀ r : Fin (K + 2), tr₂ (mlReg r) =
      unaryTape (if r.val = 0 then x else if r.val = 1 then t else 0) := fun r ↦ by
    by_cases h0 : r.val = 0
    · have hr0 : r = r0 := Fin.ext h0; subst hr0
      dsimp only [tr₂, tr₁]; rw [Function.update_of_ne hr01, Function.update_self]; simp [r0]
    · by_cases h1 : r.val = 1
      · have hr1 : r = r1 := Fin.ext h1; subst hr1; simp [tr₂, r1]
      · have hne0 : mlReg r ≠ mlReg r0 := fun h ↦ h0 (congrArg Fin.val (mlReg_injective K h))
        have hne1 : mlReg r ≠ mlReg r1 := fun h ↦ h1 (congrArg Fin.val (mlReg_injective K h))
        simp [tr₂, tr₁, hne0, hne1, h0, h1, iterTracks_mlReg]
  have hx₂ : tr₂ (mlX K) = unaryTape x := by
    dsimp only [tr₂, tr₁]
    rw [Function.update_of_ne (mlReg_ne_mlX r1).symm,
      Function.update_of_ne (mlReg_ne_mlX r0).symm]; exact iterTracks_mlX K x t m
  have ht₂ : tr₂ (mlT K) = unaryTape t := by
    dsimp only [tr₂]; rw [Function.update_of_ne (mlReg_ne_mlT r1).symm]; exact ht₁
  have ho₂ : tr₂ (mlOut K) = unaryTape m := by
    dsimp only [tr₂]; rw [Function.update_of_ne (mlReg_ne_mlOut r1).symm]; exact ho₁
  obtain ⟨k₃, tr₃, hM₃, htr₃, hx₃, ht₃, ho₃, hseg₃⟩ := run_embedded_prog p outReg x m
    (embeddedIn_monotoneLimitTCM p outReg) hM₂ htr₂ ho₂ heval
  rw [add_natCast_assoc] at hM₃
  -- Phase (d): monotone-OR mlReg outReg onto mlOut
  obtain ⟨k₄, _, hM₄, hseg₄⟩ := run_writeOut_loop p outReg x m (max m v) v hvle hM₃
    (by rw [htr₃ outReg, houtVal])
    (fun i hi ↦ by rw [ho₃, ho₂]; exact unaryTape_lo hi)
    (fun i hi ↦ by rw [ho₃, ho₂]; exact unaryTape_hi (le_trans hmle hi))
  rw [add_natCast_assoc] at hM₄
  set tr₄ := Function.update (Function.update tr₃ (mlReg outReg) (unaryTape 0)) (mlOut K)
    (fun i ↦ tr₃ (mlOut K) i || decide (i < v))
  have ho₄ : tr₄ (mlOut K) = unaryTape (max m v) := by
    dsimp only [tr₄]; rw [Function.update_self, ho₃, ho₂]; exact unaryTape_or_eq_max m v
  -- Phase (e): clear all K + 2 register tracks
  have htr₄ : ∀ s : Fin (K + 2), tr₄ (mlReg s) =
      unaryTape (if s.val < r0.val then 0 else Function.update regs' outReg 0 s) := fun s ↦ by
    have hnot : ¬ (s.val < r0.val) := by dsimp [r0]; omega
    simp only [hnot, ↓reduceIte, tr₄, Function.update_of_ne (mlReg_ne_mlOut s)]
    rcases eq_or_ne s outReg with rfl | hne
    · simp
    · rw [Function.update_of_ne (fun h ↦ hne (mlReg_injective K h)),
        Function.update_of_ne hne, htr₃ s]
  obtain ⟨k₅, tr₅, _, hM₅, htr₅, hx₅, ht₅, ho₅, hseg₅⟩ :=
    run_clear_all_regs p outReg x (max m v) (K + 2) r0 rfl hM₄ htr₄ ho₄
  rw [add_natCast_assoc] at hM₅
  -- Phase (f): increment mlT and return to copyXRead
  have hx₄ : tr₄ (mlX K) = unaryTape x := by
    dsimp only [tr₄]
    rw [Function.update_of_ne (mlX_ne_mlOut K),
      Function.update_of_ne (mlReg_ne_mlX outReg).symm, hx₃, hx₂]
  have ht₄ : tr₄ (mlT K) = unaryTape t := by
    dsimp only [tr₄]
    rw [Function.update_of_ne (mlT_ne_mlOut K),
      Function.update_of_ne (mlReg_ne_mlT outReg).symm, ht₃, ht₂]
  obtain ⟨k₆, _, hM₆, hseg₆⟩ := (monotoneLimitTCM p outReg).step_inc (unaryTape x) hM₅
    (monotoneLimitTCM_prog_incT p outReg) (ht₅.trans ht₄)
  rw [add_natCast_assoc, ← Nat.cast_add] at hM₆
  have htr_end : Function.update tr₅ (mlT K) (unaryTape (t + 1)) =
      iterTracks K x (t + 1) (max m v) := by
    ext track i
    by_cases h0 : track.val = 0
    · have ht0 : track = mlX K := Fin.ext h0; subst ht0
      rw [Function.update_of_ne (mlX_ne_mlT K), hx₅, hx₄, iterTracks_mlX]
    · by_cases h1 : track.val = 1
      · have ht1 : track = mlT K := Fin.ext h1; subst ht1
        rw [Function.update_self, iterTracks_mlT]
      · by_cases h2 : track.val = 2
        · have ht2 : track = mlOut K := Fin.ext h2; subst ht2
          rw [Function.update_of_ne (mlT_ne_mlOut K).symm, ho₅, ho₄, iterTracks_mlOut]
        · let r : Fin (K + 2) := ⟨track.val - 3, by have := track.isLt; omega⟩
          have htrEq : track = mlReg r := Fin.ext (by dsimp [r, mlReg_val]; omega)
          rw [htrEq, Function.update_of_ne (mlReg_ne_mlT r), htr₅ r, iterTracks_mlReg]
  rw [htr_end] at hM₆
  have hs₁₂ := monotoneSeg_trans (monotoneSeg_mono le_rfl hmle hseg₁)
    (monotoneSeg_mono le_rfl hmle hseg₂)
  have hs₁₃ := monotoneSeg_trans hs₁₂ (monotoneSeg_mono le_rfl hmle hseg₃)
  have hs₁₄ := monotoneSeg_trans hs₁₃ hseg₄
  have hs₁₅ := monotoneSeg_trans hs₁₄ (monotoneSeg_mono hmle le_rfl hseg₅)
  have hs₁₆ := monotoneSeg_trans hs₁₅ (monotoneSeg_mono hmle le_rfl
    (monotoneSeg_of_local_unary (mlT_ne_mlOut K) (ho₅.trans ho₄) hseg₆))
  exact ⟨k₁ + k₂ + k₃ + k₄ + k₅ + k₆, by omega, hM₆, hs₁₆⟩

/-- Running prefix maximum of a sequence `a : ℕ → ℕ`. -/
private def prefixMax (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => max (prefixMax a t) (a t)

private lemma prefixMax_le {a : ℕ → ℕ} {y : ℕ} (hle : ∀ t, a t ≤ y) :
    ∀ t, prefixMax a t ≤ y
  | 0 => Nat.zero_le y
  | t + 1 => max_le (prefixMax_le hle t) (hle t)

private lemma prefixMax_mono (a : ℕ → ℕ) : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → prefixMax a t₁ ≤ prefixMax a t₂
  | t₁, t₂, h => by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_max_left _ _)

private lemma prefixMax_eq_of_ge {a : ℕ → ℕ} {y t₀ : ℕ}
    (hle : ∀ t, a t ≤ y) (hge : y ≤ a t₀) {t : ℕ} (ht : t₀ + 1 ≤ t) :
    prefixMax a t = y := by
  refine le_antisymm (prefixMax_le hle t) ?_
  exact le_trans hge (le_trans (le_max_right (prefixMax a t₀) (a t₀)) (prefixMax_mono a ht))

private lemma locate_in_strictMono_seq (τ : ℕ → ℕ) (hinc : ∀ t, τ t < τ (t + 1)) :
    ∀ n, τ 0 ≤ n → ∃ t, τ t ≤ n ∧ n < τ (t + 1) := by
  have hge : ∀ t, τ 0 + t ≤ τ t := by
    intro t; induction t with
    | zero => omega
    | succ t ih => have := hinc t; omega
  intro n hn
  have hex : ∃ t, n < τ (t + 1) := ⟨n, by have := hge (n + 1); omega⟩
  classical
  let t := Nat.find hex
  have ht : n < τ (t + 1) := Nat.find_spec hex
  refine ⟨t, ?_, ht⟩
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rwa [h0]
  · obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hlt' : t' < t := by rw [ht']; exact Nat.lt_succ_self t'
    rw [ht']; exact le_of_not_gt (Nat.find_min hex hlt')

/-- Builds the strictly increasing schedule `τ : ℕ → ℕ` of round start times for
`monotoneLimitTCM p outReg` starting from startup time `t₀`. -/
private lemma exists_iter_schedule {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    {x t₀ : ℕ} {a : ℕ → ℕ}
    (hM₀ : (monotoneLimitTCM p outReg).Matches (unaryTape x) (t₀ : Ordinal.{0}) .copyXRead
      (iterTracks K x 0 0) (fun _ ↦ false))
    (hp : ∀ t : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      p.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then t else 0) regs' ∧
        regs' outReg = a t) :
    ∃ τ : ℕ → ℕ,
      τ 0 = t₀ ∧
      (∀ t, τ t < τ (t + 1)) ∧
      (∀ t, MonotoneSeg p outReg x (prefixMax a t) (prefixMax a (t + 1))
        (τ t : Ordinal.{0}) (τ (t + 1) - τ t)) := by
  classical
  let State (t : ℕ) := { τ : ℕ //
    (monotoneLimitTCM p outReg).Matches (unaryTape x) (τ : Ordinal.{0}) .copyXRead
      (iterTracks K x t (prefixMax a t)) (fun _ ↦ false) }
  let step : ∀ (t : ℕ) (st : State t),
      { s : State (t + 1) //
        ∃ d : ℕ, 0 < d ∧ s.1 = st.1 + d ∧
          MonotoneSeg p outReg x (prefixMax a t) (prefixMax a (t + 1))
            (st.1 : Ordinal.{0}) d } := fun t st ↦
    let hspec := Classical.choose_spec (hp t)
    let hrun := run_iteration p outReg st.2 hspec.1 hspec.2
    let d := Classical.choose hrun
    let hd := Classical.choose_spec hrun
    ⟨⟨st.1 + d, hd.2.1⟩, d, hd.1, rfl, hd.2.2⟩
  let seq : (t : ℕ) → State t := Nat.rec ⟨t₀, hM₀⟩ (fun t st ↦ (step t st).1)
  refine ⟨fun t ↦ (seq t).1, rfl, fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨d, hd, hEq, _⟩ := (step t (seq t)).2
    change (seq t).1 < (step t (seq t)).1.1; omega
  · obtain ⟨d, _, hEq, hseg⟩ := (step t (seq t)).2
    have hsub : (step t (seq t)).1.1 - (seq t).1 = d := by omega
    change MonotoneSeg p outReg x (prefixMax a t) (prefixMax a (t + 1))
      ((seq t).1 : Ordinal.{0}) ((step t (seq t)).1.1 - (seq t).1)
    rwa [hsub]

/-- **Pointwise first-halting theorem for `monotoneLimitITTM3`**: if for fixed `x : ℕ`, every
iteration `t : ℕ` evaluates `p` to `a t` in `outReg`, with `∀ t, a t ≤ y` and `∃ t₀, y ≤ a t₀`,
then `monotoneLimitITTM3 p outReg` on `unaryTape x` first halts at `ω + 1 + k` for some `k > 0`
with `outputTape = unaryTape y` and `head = 0`. -/
theorem monotoneLimitITTM3_firstHaltsAt {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    {x y : ℕ} {a : ℕ → ℕ}
    (hp : ∀ t : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      p.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then t else 0) regs' ∧
        regs' outReg = a t)
    (hle : ∀ t : ℕ, a t ≤ y) (hge : ∃ t₀ : ℕ, y ≤ a t₀) :
    ∃ k : ℕ, 0 < k ∧
      (monotoneLimitITTM3 p outReg).FirstHaltsAt (unaryTape x)
        (Ordinal.omega0 + 1 + (k : Ordinal.{0})) ∧
      ((monotoneLimitITTM3 p outReg).evalConfig (unaryTape x)
        (Ordinal.omega0 + 1 + (k : Ordinal.{0}))).outputTape = unaryTape y ∧
      ((monotoneLimitITTM3 p outReg).evalConfig (unaryTape x)
        (Ordinal.omega0 + 1 + (k : Ordinal.{0}))).head = 0 := by
  let M := monotoneLimitTCM p outReg
  obtain ⟨t₀, _, hpre₀, hM₀⟩ := M.exists_nat_startup x
  rw [monotoneLimitTCM_init, iterTracks_zero_eq_startup] at hM₀
  obtain ⟨τ, hτ0, hτinc, hτseg⟩ := exists_iter_schedule p outReg hM₀ hp
  obtain ⟨t₁, ht₁⟩ := hge
  have hmono : ∀ {a b : ℕ}, a ≤ b → τ a ≤ τ b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (hτinc _))
  -- Behavior at every stage β ∈ [t₀, ω)
  have hge_t₀ : ∀ β, (t₀ : Ordinal.{0}) ≤ β → β < Ordinal.omega0 →
      (M.toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
      (M.toITTM3.evalConfig (unaryTape x) β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig (unaryTape x) β).outputTape = unaryTape 0 ∧
      (M.toITTM3.evalConfig (unaryTape x) β).scratchTape 0 = false := by
    intro β hleβ hltβ
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hltβ
    have hn : τ 0 ≤ n := by rw [hτ0]; exact Nat.cast_le.mp hleβ
    obtain ⟨t, htl, htr⟩ := locate_in_strictMono_seq τ hτinc n hn
    have hlt' :
        (n : Ordinal.{0}) < (τ t : Ordinal.{0}) + ((τ (t + 1) - τ t : ℕ) : Ordinal.{0}) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt (hτinc t))]; exact Nat.cast_lt.mpr htr
    obtain ⟨hs, hin, ho, h0, _, _⟩ := hτseg t n (Nat.cast_le.mpr htl) hlt'
    exact ⟨hs, hin, ho, h0⟩
  -- Non-halting at every finite stage β < ω
  have hlt_ω : ∀ β < Ordinal.omega0, (M.toITTM3.evalConfig (unaryTape x) β).state ≠ .halt := by
    intro β hβ
    rcases lt_or_ge β (t₀ : Ordinal.{0}) with h1 | h2
    · exact hpre₀ β h1
    · exact (hge_t₀ β h2 hβ).1
  -- Stabilization of mlOut at every stage β ∈ [τ (t₁ + 1), ω)
  have hstab : ∀ β, (τ (t₁ + 1) : Ordinal.{0}) ≤ β → β < Ordinal.omega0 →
      ∀ i : ℕ, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape
        (0 + 1 + (K + 5) * i + (mlOut K).val) = unaryTape y i := by
    intro β hleβ hltβ i
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hltβ
    have hn₁ : τ (t₁ + 1) ≤ n := Nat.cast_le.mp hleβ
    have hn₀ : τ 0 ≤ n := le_trans (hmono (Nat.zero_le _)) hn₁
    obtain ⟨t, htl, htr⟩ := locate_in_strictMono_seq τ hτinc n hn₀
    have htge : t₁ + 1 ≤ t := by
      by_contra hlt
      have hle' : t + 1 ≤ t₁ + 1 := by omega
      have := le_trans (hmono hle') hn₁
      omega
    have hlt' :
        (n : Ordinal.{0}) < (τ t : Ordinal.{0}) + ((τ (t + 1) - τ t : ℕ) : Ordinal.{0}) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt (hτinc t))]; exact Nat.cast_lt.mpr htr
    obtain ⟨_, _, _, _, hlo, hhi⟩ := hτseg t n (Nat.cast_le.mpr htl) hlt'
    have hpm1 : prefixMax a t = y := prefixMax_eq_of_ge hle ht₁ htge
    have hpm2 : prefixMax a (t + 1) = y := prefixMax_eq_of_ge hle ht₁ (by omega)
    rw [hpm1] at hlo; rw [hpm2] at hhi
    by_cases hi : i < y
    · rw [hlo i hi, unaryTape_lo hi]
    · rw [hhi i (Nat.not_lt.mp hi), unaryTape_hi (Nat.not_lt.mp hi)]
  -- Limit configuration at ω
  have hL : Order.IsSuccLimit Ordinal.omega0 := Ordinal.isSuccLimit_omega0
  have hInω : (M.toITTM3.evalConfig (unaryTape x) Ordinal.omega0).inputTape = tcmWallTape :=
    funext fun cell ↦ M.toITTM3.evalConfig_inputTape_of_isSuccLimit_of_eventually_eq
      (unaryTape x) hL cell ⟨t₀, Ordinal.natCast_lt_omega0 t₀,
        fun β h1 h2 ↦ congrFun (hge_t₀ β h1 h2).2.1 cell⟩
  have hOutω : (M.toITTM3.evalConfig (unaryTape x) Ordinal.omega0).outputTape = unaryTape 0 :=
    funext fun cell ↦ M.toITTM3.evalConfig_outputTape_of_isSuccLimit_of_eventually_eq
      (unaryTape x) hL cell ⟨t₀, Ordinal.natCast_lt_omega0 t₀,
        fun β h1 h2 ↦ congrFun (hge_t₀ β h1 h2).2.2.1 cell⟩
  have hScr0ω : (M.toITTM3.evalConfig (unaryTape x) Ordinal.omega0).scratchTape 0 = false :=
    M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq (unaryTape x) hL 0
      ⟨t₀, Ordinal.natCast_lt_omega0 t₀, fun β h1 h2 ↦ (hge_t₀ β h1 h2).2.2.2⟩
  let limTracks : Fin (K + 5) → ℕ → Bool := fun track i ↦
    (M.toITTM3.evalConfig (unaryTape x) Ordinal.omega0).scratchTape
      (0 + 1 + (K + 5) * i + track.val)
  have hScrω : (M.toITTM3.evalConfig (unaryTape x) Ordinal.omega0).scratchTape =
      tcmEncodedTape limTracks (fun _ ↦ false) :=
    tcmEncodedTape_of_zero_false_zeroFlags hScr0ω
  have hLimOut : limTracks (mlOut K) = unaryTape y := funext fun i ↦
    M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq (unaryTape x) hL
      (0 + 1 + (K + 5) * i + (mlOut K).val)
      ⟨τ (t₁ + 1), Ordinal.natCast_lt_omega0 _, fun β h1 h2 ↦ hstab β h1 h2 i⟩
  have hcfgω : M.toITTM3.evalConfig (unaryTape x) Ordinal.omega0 =
      ⟨.limit, 0, tcmWallTape, tcmEncodedTape limTracks (fun _ ↦ false), unaryTape 0⟩ :=
    ITTM3Config.ext (M.toITTM3.evalConfig_state_of_isSuccLimit (unaryTape x) hL)
      (M.toITTM3.evalConfig_head_of_isSuccLimit (unaryTape x) hL) hInω hScrω hOutω
  -- Limit dispatch at ω → ω + 1, then halt unpacking mlOut
  obtain ⟨hMω1, hsegω1⟩ := M.step_limDispatch (unaryTape x) hcfgω
  have hsteps0 : ((TCMMachine.limDispatchSteps 0 : ℕ) : Ordinal.{0}) = 1 := by
    rw [TCMMachine.limDispatchSteps_def]; simp
  rw [hsteps0, monotoneLimitTCM_limDispatch] at hMω1
  rw [hsteps0] at hsegω1
  obtain ⟨k, hk, hsegH, hhalt, hhead, hout⟩ :=
    M.step_halt (unaryTape x) hMω1 (monotoneLimitTCM_prog_doHalt p outReg) hLimOut
  refine ⟨k, hk, ⟨hhalt, fun β hβ ↦ ?_⟩, hout, hhead⟩
  rcases lt_or_ge β Ordinal.omega0 with h1 | h2
  · exact hlt_ω β h1
  · rcases lt_or_ge β (Ordinal.omega0 + 1) with h3 | h4
    · exact (hsegω1 β h2 h3).1
    · exact hsegH β h4 hβ

/-- **Partial-function output theorem for `monotoneLimitITTM3`**: if for fixed `x : ℕ`, `p`
computes a sequence `a : ℕ → ℕ` in register `outReg` with `∀ t, a t ≤ y` and `∃ t₀, y ≤ a t₀`,
then `unaryTape y ∈ (monotoneLimitITTM3 p outReg).evalPartFun (unaryTape x)`. -/
theorem monotoneLimitITTM3_evalPartFun {K : ℕ} (p : RegProg (K + 2)) (outReg : Fin (K + 2))
    {x y : ℕ} {a : ℕ → ℕ}
    (hp : ∀ t : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      p.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then t else 0) regs' ∧
        regs' outReg = a t)
    (hle : ∀ t : ℕ, a t ≤ y) (hge : ∃ t₀ : ℕ, y ≤ a t₀) :
    unaryTape y ∈ (monotoneLimitITTM3 p outReg).evalPartFun (unaryTape x) := by
  obtain ⟨k, _, hfirst, hout, _⟩ := monotoneLimitITTM3_firstHaltsAt p outReg hp hle hge
  exact (ITTM3.mem_evalPartFun_iff _ _ _).mpr ⟨Ordinal.omega0 + 1 + (k : Ordinal.{0}), hfirst, hout⟩

/-- **Monotone $\omega$-Limit Computability Theorem for $3$-tape ITTMs**: any total function
`G : ℕ → ℕ` that is the attained supremum (`∀ x t, g x t ≤ G x` and `∀ x, ∃ t₀, G x ≤ g x t₀`) of
a `RegProg`-computable sequence `g : ℕ → ℕ → ℕ` is $3$-tape ITTM-computable on unary tapes
(`IsITTMComputableUnary G`). -/
theorem isITTMComputableUnary_of_regProg_monotone_limit {K : ℕ} (p : RegProg (K + 2))
    (outReg : Fin (K + 2)) {g : ℕ → ℕ → ℕ} {G : ℕ → ℕ}
    (hg : ∀ x t : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      p.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then t else 0) regs' ∧
        regs' outReg = g x t)
    (hle : ∀ x t : ℕ, g x t ≤ G x) (hge : ∀ x : ℕ, ∃ t₀ : ℕ, G x ≤ g x t₀) :
    IsITTMComputableUnary G :=
  ⟨monotoneLimitStateCount p, monotoneLimitITTM3 p outReg,
    fun x ↦ monotoneLimitITTM3_evalPartFun p outReg (hg x) (hle x) (hge x)⟩

/-- Positive non-vacuity witness for `isITTMComputableUnary_of_regProg_monotone_limit`:
instantiating with `RegProg.skip : RegProg 2` and output register `0` computes `id : ℕ → ℕ`. -/
theorem isITTMComputableUnary_id_via_monotoneLimit : IsITTMComputableUnary id :=
  isITTMComputableUnary_of_regProg_monotone_limit (K := 0) RegProg.skip (0 : Fin 2)
    (g := fun x _ ↦ x) (G := id)
    (fun x t ↦ ⟨fun r ↦ if r.val = 0 then x else if r.val = 1 then t else 0,
      RegProg.Eval.skip _, rfl⟩)
    (fun _ _ ↦ le_rfl) (fun _ ↦ ⟨0, le_rfl⟩)

end MonotoneLimitSemantics
