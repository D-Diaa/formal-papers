module

public import PaperLib.Computability.InfiniteTime.CounterProg
public import TauCeti.SetTheory.Descriptive.Tree

import PaperLib.Computability.InfiniteTime.Dovetailing

/-!
# Transfinite Leaf-Pruning Tape-Counter Machine Definitions and Helpers

This module defines the $(K + 6)$-track, $4$-flag Tape-Counter Machine `treeWellFoundedTCM` and its
compiled $3$-tape Infinite-Time Turing Machine `treeWellFoundedITTM3` for monotone transfinite
leaf-pruning on `RegProg`-computable families of descriptive trees `T : ℕ → Descriptive.tree ℕ`,
together with the abstract transfinite leaf-pruning recursion (`twDelAt`) and finite-segment frame
combinators (`TWRun`, `RoundTrace`, `omegaLoop_exists`) used in
`PaperLib.Computability.InfiniteTime.TreeWellFounded`.

## Main declarations

- `twX`, `twDel`, `twHasChild`, `twU`, `twReg`, `tfInited`, `tfWiping`, `tfMarkDone`, `tfMacro`,
  `twMaskRound`, `twMaskMark`: canonical track indices (`Fin (K + 6)`), global flag indices
  (`Fin 4`), and `sweepClear` wipe masks for transfinite leaf-pruning.
- `TreeWFQ`, `TreeWFQ.instFintype`, `twRoundEntry`, `twClearRegsExit`: finite control state space
  and entry/exit resolvers.
- `treeWellFoundedTCM`, `treeWellFoundedStateCount`, `treeWellFoundedITTM3`: the leaf-pruning
  Tape-Counter Machine, its working-state budget, and compiled `ITTM3`.
- `twHasChildBool`, `twDelAt`: abstract transfinite leaf-pruning bitsets indexed by `Ordinal.{0}`,
  together with `exists_twDelAt_root_eq_true_of_isWellFounded` and
  `twDelAt_root_eq_false_of_not_isWellFounded`.
- `TWRun`, `twSetRegs`, `twRoundTracks`, `twMarkTracks`, `twFlags`, `RoundTrace`: finite-segment
  and monotone round-trace combinators for the operational soundness proof.
-/

@[expose] public section

section MachineDef

/-- Track $0$: persistent unary input $x$, never modified after startup. -/
def twX (K : ℕ) : Fin (K + 6) := ⟨0, by omega⟩

/-- Definitional equality for `twX`. -/
lemma twX_def (K : ℕ) : twX K = ⟨0, by omega⟩ := rfl

/-- Underlying index of `twX`. -/
@[simp] lemma twX_val (K : ℕ) : (twX K).val = 0 := rfl

/-- Track $1$: monotone deleted-node bitset; only ever written `true`, never cleared. -/
def twDel (K : ℕ) : Fin (K + 6) := ⟨1, by omega⟩

/-- Definitional equality for `twDel`. -/
lemma twDel_def (K : ℕ) : twDel K = ⟨1, by omega⟩ := rfl

/-- Underlying index of `twDel`. -/
@[simp] lemma twDel_val (K : ℕ) : (twDel K).val = 1 := rfl

/-- Track $2$: per-round `hasChild` bitset; written `true` during Mark, cleared between rounds. -/
def twHasChild (K : ℕ) : Fin (K + 6) := ⟨2, by omega⟩

/-- Definitional equality for `twHasChild`. -/
lemma twHasChild_def (K : ℕ) : twHasChild K = ⟨2, by omega⟩ := rfl

/-- Underlying index of `twHasChild`. -/
@[simp] lemma twHasChild_val (K : ℕ) : (twHasChild K).val = 2 := rfl

/-- Track $3$: unary loop counter $u$ (also holds `rootCode` transiently at round start). -/
def twU (K : ℕ) : Fin (K + 6) := ⟨3, by omega⟩

/-- Definitional equality for `twU`. -/
lemma twU_def (K : ℕ) : twU K = ⟨3, by omega⟩ := rfl

/-- Underlying index of `twU`. -/
@[simp] lemma twU_val (K : ℕ) : (twU K).val = 3 := rfl

/-- Tracks $4, \dots, K + 5$: the $K + 2$ registers of the embedded `RegProg (K + 2)` programs. -/
def twReg (K : ℕ) (r : Fin (K + 2)) : Fin (K + 6) := ⟨4 + r.val, by omega⟩

/-- Definitional equality for `twReg`. -/
lemma twReg_def (K : ℕ) (r : Fin (K + 2)) : twReg K r = ⟨4 + r.val, by omega⟩ := rfl

/-- Underlying index of `twReg`. -/
@[simp] lemma twReg_val (K : ℕ) (r : Fin (K + 2)) : (twReg K r).val = 4 + r.val := rfl

/-- `twReg K` is injective. -/
lemma twReg_injective (K : ℕ) : Function.Injective (twReg K) := by
  intro r₁ r₂ h; ext; have := congrArg Fin.val h; simp only [twReg_val] at this; omega

/-- Equality of two `twReg` tracks reduces to equality of register indices. -/
@[simp] lemma twReg_inj (K : ℕ) {r₁ r₂ : Fin (K + 2)} :
    twReg K r₁ = twReg K r₂ ↔ r₁ = r₂ := (twReg_injective K).eq_iff

/-- `twX` and `twDel` are distinct tracks. -/
@[simp] lemma twX_ne_twDel (K : ℕ) : twX K ≠ twDel K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

/-- `twDel` and `twX` are distinct tracks. -/
@[simp] lemma twDel_ne_twX (K : ℕ) : twDel K ≠ twX K := (twX_ne_twDel K).symm

/-- `twX` and `twHasChild` are distinct tracks. -/
@[simp] lemma twX_ne_twHasChild (K : ℕ) : twX K ≠ twHasChild K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

/-- `twHasChild` and `twX` are distinct tracks. -/
@[simp] lemma twHasChild_ne_twX (K : ℕ) : twHasChild K ≠ twX K := (twX_ne_twHasChild K).symm

/-- `twDel` and `twHasChild` are distinct tracks. -/
@[simp] lemma twDel_ne_twHasChild (K : ℕ) : twDel K ≠ twHasChild K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

/-- `twHasChild` and `twDel` are distinct tracks. -/
@[simp] lemma twHasChild_ne_twDel (K : ℕ) : twHasChild K ≠ twDel K := (twDel_ne_twHasChild K).symm

/-- `twX` and `twU` are distinct tracks. -/
@[simp] lemma twX_ne_twU (K : ℕ) : twX K ≠ twU K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

/-- `twU` and `twX` are distinct tracks. -/
@[simp] lemma twU_ne_twX (K : ℕ) : twU K ≠ twX K := (twX_ne_twU K).symm

/-- `twDel` and `twU` are distinct tracks. -/
@[simp] lemma twDel_ne_twU (K : ℕ) : twDel K ≠ twU K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

/-- `twU` and `twDel` are distinct tracks. -/
@[simp] lemma twU_ne_twDel (K : ℕ) : twU K ≠ twDel K := (twDel_ne_twU K).symm

/-- `twHasChild` and `twU` are distinct tracks. -/
@[simp] lemma twHasChild_ne_twU (K : ℕ) : twHasChild K ≠ twU K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

/-- `twU` and `twHasChild` are distinct tracks. -/
@[simp] lemma twU_ne_twHasChild (K : ℕ) : twU K ≠ twHasChild K := (twHasChild_ne_twU K).symm

/-- Every register track is distinct from `twX`. -/
@[simp] lemma twReg_ne_twX (K : ℕ) (r : Fin (K + 2)) : twReg K r ≠ twX K := fun h ↦ by
  have := congrArg Fin.val h; simp at this

/-- `twX` is distinct from every register track. -/
@[simp] lemma twX_ne_twReg (K : ℕ) (r : Fin (K + 2)) : twX K ≠ twReg K r := (twReg_ne_twX K r).symm

/-- Every register track is distinct from `twDel`. -/
@[simp] lemma twReg_ne_twDel (K : ℕ) (r : Fin (K + 2)) : twReg K r ≠ twDel K := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

/-- `twDel` is distinct from every register track. -/
@[simp] lemma twDel_ne_twReg (K : ℕ) (r : Fin (K + 2)) : twDel K ≠ twReg K r :=
  (twReg_ne_twDel K r).symm

/-- Every register track is distinct from `twHasChild`. -/
@[simp] lemma twReg_ne_twHasChild (K : ℕ) (r : Fin (K + 2)) : twReg K r ≠ twHasChild K := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

/-- `twHasChild` is distinct from every register track. -/
@[simp] lemma twHasChild_ne_twReg (K : ℕ) (r : Fin (K + 2)) : twHasChild K ≠ twReg K r :=
  (twReg_ne_twHasChild K r).symm

/-- Every register track is distinct from `twU`. -/
@[simp] lemma twReg_ne_twU (K : ℕ) (r : Fin (K + 2)) : twReg K r ≠ twU K := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

/-- `twU` is distinct from every register track. -/
@[simp] lemma twU_ne_twReg (K : ℕ) (r : Fin (K + 2)) : twU K ≠ twReg K r := (twReg_ne_twU K r).symm

/-- Flag $0$: `false` during initialization, set `true` permanently at $\omega$. -/
def tfInited : Fin 4 := 0

/-- Definitional equality for `tfInited`. -/
lemma tfInited_def : tfInited = 0 := rfl

/-- Flag $1$: `true` during `sweepClear`, reset to `false` immediately after. -/
def tfWiping : Fin 4 := 1

/-- Definitional equality for `tfWiping`. -/
lemma tfWiping_def : tfWiping = 1 := rfl

/-- Flag $2$: `false` during Round Start and Mark Pass; `true` during Prune Pass. -/
def tfMarkDone : Fin 4 := 2

/-- Definitional equality for `tfMarkDone`. -/
lemma tfMarkDone_def : tfMarkDone = 2 := rfl

/-- Flag $3$: flashed once at the end of every Prune Pass so its `limsup` is `true` at every
outer limit of rounds. -/
def tfMacro : Fin 4 := 3

/-- Definitional equality for `tfMacro`. -/
lemma tfMacro_def : tfMacro = 3 := rfl

/-- Wipe mask clearing `twHasChild`, `twU`, and all `twReg` tracks (tracks $\ge 2$) while
preserving `twX` and the monotone `twDel` track. -/
def twMaskRound (K : ℕ) (t : Fin (K + 6)) : Bool := decide (2 ≤ t.val)

/-- Definitional equality for `twMaskRound`. -/
lemma twMaskRound_def (K : ℕ) (t : Fin (K + 6)) : twMaskRound K t = decide (2 ≤ t.val) := rfl

/-- `twMaskRound` preserves `twX`. -/
@[simp] lemma twMaskRound_twX (K : ℕ) : twMaskRound K (twX K) = false := rfl

/-- `twMaskRound` preserves `twDel`. -/
@[simp] lemma twMaskRound_twDel (K : ℕ) : twMaskRound K (twDel K) = false := rfl

/-- Wipe mask clearing `twU` and all `twReg` tracks (tracks $\ge 3$) while preserving `twX`,
`twDel`, and `twHasChild`. -/
def twMaskMark (K : ℕ) (t : Fin (K + 6)) : Bool := decide (3 ≤ t.val)

/-- Definitional equality for `twMaskMark`. -/
lemma twMaskMark_def (K : ℕ) (t : Fin (K + 6)) : twMaskMark K t = decide (3 ≤ t.val) := rfl

/-- `twMaskMark` preserves `twX`. -/
@[simp] lemma twMaskMark_twX (K : ℕ) : twMaskMark K (twX K) = false := rfl

/-- `twMaskMark` preserves `twDel`. -/
@[simp] lemma twMaskMark_twDel (K : ℕ) : twMaskMark K (twDel K) = false := rfl

/-- `twMaskMark` preserves `twHasChild`. -/
@[simp] lemma twMaskMark_twHasChild (K : ℕ) : twMaskMark K (twHasChild K) = false := rfl

/-- Finite control state space of the $(K + 6)$-track, $4$-flag transfinite leaf-pruning
Tape-Counter Machine parameterized by `rootCode` and register programs `pInTree`, `pIsNonEmpty`,
and `pParent`. -/
inductive TreeWFQ (K rootCode : ℕ) (pInTree pIsNonEmpty pParent : RegProg (K + 2)) : Type
  | initCopyX (inc : Bool)
  | initCopyU (inc : Bool)
  | inTreeProg (s : pInTree.State)
  | initTestInTree
  | initMarkDel
  | initNextU
  | initDoneSetInited
  | initDoneSetWiping
  | outerLimClearMacro
  | outerLimClearMark
  | outerLimSetWiping
  | markDoneSetFlag
  | markDoneSetWiping
  | pruneDoneFlashMacro
  | pruneDoneClearMark
  | pruneDoneSetWiping
  | wipeDoneClearFlag
  | wipeDoneBranch
  | sweepRound
  | sweepMark
  | loadRoot (rem : Fin rootCode)
  | checkRoot
  | doHalt
  | clearRootU
  | markReadDel
  | markCopyU1 (inc : Bool)
  | nonEmptyProg (s : pIsNonEmpty.State)
  | markTestNonEmpty
  | markCopyU2 (inc : Bool)
  | parentProg (s : pParent.State)
  | markWriteHasChild
  | markNextU
  | clearRegs (mode : Fin 3) (r : Fin (K + 2))
  | pruneReadDel
  | pruneCheckChild
  | pruneMarkDel
  | pruneNextP
  deriving DecidableEq

/-- Canonical `Inhabited` instance on `TreeWFQ`, defaulting to `doHalt`. -/
instance TreeWFQ.instInhabited {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)} :
    Inhabited (TreeWFQ K rootCode pInTree pIsNonEmpty pParent) := ⟨.doHalt⟩

/-- `TreeWFQ` is always nontrivial since `doHalt` and `checkRoot` are distinct. -/
theorem TreeWFQ.nontrivial {K rootCode : ℕ}
    (pInTree pIsNonEmpty pParent : RegProg (K + 2)) :
    Nontrivial (TreeWFQ K rootCode pInTree pIsNonEmpty pParent) :=
  ⟨⟨.doHalt, .checkRoot, nofun⟩⟩

/-- Finite enumeration of `TreeWFQ K rootCode pInTree pIsNonEmpty pParent`. -/
noncomputable instance TreeWFQ.instFintype {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)} :
    Fintype (TreeWFQ K rootCode pInTree pIsNonEmpty pParent) := by
  let P := pInTree.State ⊕ pIsNonEmpty.State ⊕ pParent.State ⊕
    (Fin 3 × Fin (K + 2)) ⊕ Fin rootCode ⊕ Fin 36
  let c (n : Fin 36) : P := .inr (.inr (.inr (.inr (.inr n))))
  let enc : TreeWFQ K rootCode pInTree pIsNonEmpty pParent → P
    | .inTreeProg s => .inl s
    | .nonEmptyProg s => .inr (.inl s)
    | .parentProg s => .inr (.inr (.inl s))
    | .clearRegs m r => .inr (.inr (.inr (.inl (m, r))))
    | .loadRoot rem => .inr (.inr (.inr (.inr (.inl rem))))
    | .initCopyX false => c 0 | .initCopyX true => c 1
    | .initCopyU false => c 2 | .initCopyU true => c 3
    | .initTestInTree => c 4 | .initMarkDel => c 5 | .initNextU => c 6
    | .initDoneSetInited => c 7 | .initDoneSetWiping => c 8
    | .outerLimClearMacro => c 9 | .outerLimClearMark => c 10 | .outerLimSetWiping => c 11
    | .markDoneSetFlag => c 12 | .markDoneSetWiping => c 13
    | .pruneDoneFlashMacro => c 14 | .pruneDoneClearMark => c 15 | .pruneDoneSetWiping => c 16
    | .wipeDoneClearFlag => c 17 | .wipeDoneBranch => c 18
    | .sweepRound => c 19 | .sweepMark => c 20
    | .checkRoot => c 21 | .doHalt => c 22 | .clearRootU => c 23
    | .markReadDel => c 24 | .markCopyU1 false => c 25 | .markCopyU1 true => c 26
    | .markTestNonEmpty => c 27 | .markCopyU2 false => c 28 | .markCopyU2 true => c 29
    | .markWriteHasChild => c 30 | .markNextU => c 31
    | .pruneReadDel => c 32 | .pruneCheckChild => c 33
    | .pruneMarkDel => c 34 | .pruneNextP => c 35
  let dec : P → TreeWFQ K rootCode pInTree pIsNonEmpty pParent
    | .inl s => .inTreeProg s
    | .inr (.inl s) => .nonEmptyProg s
    | .inr (.inr (.inl s)) => .parentProg s
    | .inr (.inr (.inr (.inl (m, r)))) => .clearRegs m r
    | .inr (.inr (.inr (.inr (.inl rem)))) => .loadRoot rem
    | .inr (.inr (.inr (.inr (.inr n)))) => match n with
      | 0 => .initCopyX false | 1 => .initCopyX true
      | 2 => .initCopyU false | 3 => .initCopyU true
      | 4 => .initTestInTree | 5 => .initMarkDel | 6 => .initNextU
      | 7 => .initDoneSetInited | 8 => .initDoneSetWiping
      | 9 => .outerLimClearMacro | 10 => .outerLimClearMark | 11 => .outerLimSetWiping
      | 12 => .markDoneSetFlag | 13 => .markDoneSetWiping
      | 14 => .pruneDoneFlashMacro | 15 => .pruneDoneClearMark | 16 => .pruneDoneSetWiping
      | 17 => .wipeDoneClearFlag | 18 => .wipeDoneBranch
      | 19 => .sweepRound | 20 => .sweepMark
      | 21 => .checkRoot | 22 => .doHalt | 23 => .clearRootU
      | 24 => .markReadDel | 25 => .markCopyU1 false | 26 => .markCopyU1 true
      | 27 => .markTestNonEmpty | 28 => .markCopyU2 false | 29 => .markCopyU2 true
      | 30 => .markWriteHasChild | 31 => .markNextU
      | 32 => .pruneReadDel | 33 => .pruneCheckChild
      | 34 => .pruneMarkDel | _ => .pruneNextP
  have hinv : ∀ q, dec (enc q) = q := by
    intro q; cases q <;> (try rename_i b; cases b) <;> rfl
  exact @Fintype.ofFinite _ (Finite.of_injective enc fun a b h ↦ by rw [← hinv a, ← hinv b, h])

/-- Entry control state for the start of each pruning round: loads `rootCode` into `twU` and
checks whether `twDel[rootCode]` is already `true`. -/
def twRoundEntry {K : ℕ} (rootCode : ℕ) {pInTree pIsNonEmpty pParent : RegProg (K + 2)} :
    TreeWFQ K rootCode pInTree pIsNonEmpty pParent :=
  if h : rootCode = 0 then .checkRoot else .loadRoot ⟨rootCode - 1, by omega⟩

/-- Definitional equality for `twRoundEntry`. -/
lemma twRoundEntry_def {K : ℕ} (rootCode : ℕ) {pInTree pIsNonEmpty pParent : RegProg (K + 2)} :
    twRoundEntry (pInTree := pInTree) (pIsNonEmpty := pIsNonEmpty) (pParent := pParent) rootCode =
      if h : rootCode = 0 then .checkRoot else .loadRoot ⟨rootCode - 1, by omega⟩ := rfl

/-- Return continuation after clearing all $K + 2$ working registers (`clearRegs`). -/
def twClearRegsExit {K rootCode : ℕ} {pInTree pIsNonEmpty pParent : RegProg (K + 2)} :
    Fin 3 → TreeWFQ K rootCode pInTree pIsNonEmpty pParent
  | 0 => .initNextU
  | 1 => .markCopyU2 false
  | 2 => .markNextU

/-- Definitional equality for `twClearRegsExit`. -/
lemma twClearRegsExit_def {K rootCode : ℕ} {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    (mode : Fin 3) :
    twClearRegsExit (K := K) (rootCode := rootCode) (pInTree := pInTree)
      (pIsNonEmpty := pIsNonEmpty) (pParent := pParent) mode =
      match mode with | 0 => .initNextU | 1 => .markCopyU2 false | 2 => .markNextU := rfl

/-- The $(K + 6)$-track, $4$-flag transfinite leaf-pruning Tape-Counter Machine deciding
well-foundedness of a `RegProg`-computable family of descriptive trees. -/
def treeWellFoundedTCM {K : ℕ} (rootCode : ℕ)
    (pInTree pIsNonEmpty pParent : RegProg (K + 2))
    (outInTree outNonEmpty outParent : Fin (K + 2)) :
    TCMMachine (K + 6) 4 (TreeWFQ K rootCode pInTree pIsNonEmpty pParent) where
  init := .initCopyX false
  prog q := match q with
    | .initCopyX false => .readBit (twX K) (twReg K ⟨0, by omega⟩)
        (.initCopyX true) (.initCopyU false)
    | .initCopyX true => .inc (twReg K ⟨0, by omega⟩) (.initCopyX false)
    | .initCopyU false => .readBit (twU K) (twReg K ⟨1, by omega⟩) (.initCopyU true)
        (RegProg.entryTarget .initTestInTree pInTree TreeWFQ.inTreeProg)
    | .initCopyU true => .inc (twReg K ⟨1, by omega⟩) (.initCopyU false)
    | .inTreeProg s => RegProg.compileInstr (twReg K) .initTestInTree pInTree TreeWFQ.inTreeProg s
    | .initTestInTree => .dec (twReg K outInTree) (.clearRegs 0 ⟨0, by omega⟩) .initMarkDel
    | .initMarkDel => .writeBit (twDel K) (twU K) true (.clearRegs 0 ⟨0, by omega⟩)
    | .initNextU => .inc (twU K) (.initCopyX false)
    | .initDoneSetInited => .setFlag tfInited true .initDoneSetWiping
    | .initDoneSetWiping => .setFlag tfWiping true .sweepRound
    | .outerLimClearMacro => .setFlag tfMacro false .outerLimClearMark
    | .outerLimClearMark => .setFlag tfMarkDone false .outerLimSetWiping
    | .outerLimSetWiping => .setFlag tfWiping true .sweepRound
    | .markDoneSetFlag => .setFlag tfMarkDone true .markDoneSetWiping
    | .markDoneSetWiping => .setFlag tfWiping true .sweepMark
    | .pruneDoneFlashMacro => .flashFlag tfMacro .pruneDoneClearMark
    | .pruneDoneClearMark => .setFlag tfMarkDone false .pruneDoneSetWiping
    | .pruneDoneSetWiping => .setFlag tfWiping true .sweepRound
    | .wipeDoneClearFlag => .setFlag tfWiping false .wipeDoneBranch
    | .wipeDoneBranch => .readFlag tfMarkDone .pruneReadDel (twRoundEntry rootCode)
    | .sweepRound => .sweepClear (twMaskRound K)
    | .sweepMark => .sweepClear (twMaskMark K)
    | .loadRoot rem =>
        if h0 : rem.val = 0 then .inc (twU K) .checkRoot
        else .inc (twU K) (.loadRoot ⟨rem.val - 1, by omega⟩)
    | .checkRoot => .readBit (twDel K) (twU K) .doHalt .clearRootU
    | .doHalt => .halt (twX K)
    | .clearRootU => .dec (twU K) .clearRootU .markReadDel
    | .markReadDel => .readBit (twDel K) (twU K) .markNextU (.markCopyU1 false)
    | .markCopyU1 false => .readBit (twU K) (twReg K ⟨0, by omega⟩) (.markCopyU1 true)
        (RegProg.entryTarget .markTestNonEmpty pIsNonEmpty TreeWFQ.nonEmptyProg)
    | .markCopyU1 true => .inc (twReg K ⟨0, by omega⟩) (.markCopyU1 false)
    | .nonEmptyProg s =>
        RegProg.compileInstr (twReg K) .markTestNonEmpty pIsNonEmpty TreeWFQ.nonEmptyProg s
    | .markTestNonEmpty =>
        .dec (twReg K outNonEmpty) (.clearRegs 1 ⟨0, by omega⟩) (.clearRegs 2 ⟨0, by omega⟩)
    | .markCopyU2 false => .readBit (twU K) (twReg K ⟨0, by omega⟩) (.markCopyU2 true)
        (RegProg.entryTarget .markWriteHasChild pParent TreeWFQ.parentProg)
    | .markCopyU2 true => .inc (twReg K ⟨0, by omega⟩) (.markCopyU2 false)
    | .parentProg s =>
        RegProg.compileInstr (twReg K) .markWriteHasChild pParent TreeWFQ.parentProg s
    | .markWriteHasChild =>
        .writeBit (twHasChild K) (twReg K outParent) true (.clearRegs 2 ⟨0, by omega⟩)
    | .markNextU => .inc (twU K) .markReadDel
    | .clearRegs mode r =>
        .dec (twReg K r) (.clearRegs mode r)
          (if hr : r.val + 1 < K + 2 then .clearRegs mode ⟨r.val + 1, hr⟩
           else twClearRegsExit mode)
    | .pruneReadDel => .readBit (twDel K) (twU K) .pruneNextP .pruneCheckChild
    | .pruneCheckChild => .readBit (twHasChild K) (twU K) .pruneNextP .pruneMarkDel
    | .pruneMarkDel => .writeBit (twDel K) (twU K) true .pruneNextP
    | .pruneNextP => .inc (twU K) .pruneReadDel
  limDispatch flags :=
    if !flags tfInited then .initDoneSetInited
    else if flags tfMacro then .outerLimClearMacro
    else if flags tfWiping then .wipeDoneClearFlag
    else if !flags tfMarkDone then .markDoneSetFlag
    else .pruneDoneFlashMacro

/-- Working-state budget of `treeWellFoundedITTM3`. -/
noncomputable def treeWellFoundedStateCount {K : ℕ} (rootCode : ℕ)
    (pInTree pIsNonEmpty pParent : RegProg (K + 2)) : ℕ :=
  tcmStateCount (K + 6) 4 (TreeWFQ K rootCode pInTree pIsNonEmpty pParent)

/-- Definitional equality for `treeWellFoundedStateCount`. -/
lemma treeWellFoundedStateCount_def {K : ℕ} (rootCode : ℕ)
    (pInTree pIsNonEmpty pParent : RegProg (K + 2)) :
    treeWellFoundedStateCount rootCode pInTree pIsNonEmpty pParent =
      tcmStateCount (K + 6) 4 (TreeWFQ K rootCode pInTree pIsNonEmpty pParent) := rfl

/-- Compiled $3$-tape Infinite-Time Turing Machine performing monotone transfinite leaf-pruning on
a `RegProg`-computable family of descriptive trees. -/
noncomputable def treeWellFoundedITTM3 {K : ℕ} (rootCode : ℕ)
    (pInTree pIsNonEmpty pParent : RegProg (K + 2))
    (outInTree outNonEmpty outParent : Fin (K + 2)) :
    ITTM3 (treeWellFoundedStateCount rootCode pInTree pIsNonEmpty pParent) :=
  (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent).toITTM3

/-- Definitional equality for `treeWellFoundedITTM3`. -/
lemma treeWellFoundedITTM3_def {K : ℕ} (rootCode : ℕ)
    (pInTree pIsNonEmpty pParent : RegProg (K + 2))
    (outInTree outNonEmpty outParent : Fin (K + 2)) :
    treeWellFoundedITTM3 rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent =
      (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
        outInTree outNonEmpty outParent).toITTM3 := rfl

end MachineDef

section AbstractPruning

/-- Boolean indicator recording whether node code `p` has at least one undeleted child in `T`
with respect to deleted-node bitset `d` and coding `code`. -/
noncomputable def twHasChildBool (T : Descriptive.tree ℕ) (code : List ℕ → ℕ)
    (d : ℕ → Bool) (p : ℕ) : Bool :=
  @decide (∃ (s : List ℕ) (a : ℕ), s ++ [a] ∈ T ∧ code s = p ∧ d (code (s ++ [a])) = false)
    (Classical.propDecidable _)

/-- Transfinite leaf-pruning deleted-node bitset `twDelAt T code α : ℕ → Bool` at ordinal round `α`:
at `0` every non-tree code is deleted; at `α + 1` leaves (undeleted nodes with no undeleted child)
are deleted; at limit ordinals the deleted set is the monotone union of earlier rounds. -/
noncomputable def twDelAt (T : Descriptive.tree ℕ) (code : List ℕ → ℕ) :
    Ordinal.{0} → ℕ → Bool :=
  fun α ↦ Ordinal.limitRecOn α
    (fun u ↦ @decide (¬ ∃ s ∈ T, code s = u) (Classical.propDecidable _))
    (fun _ d p ↦ d p || !twHasChildBool T code d p)
    (fun lam _ ih u ↦ @decide (∃ β : Set.Iio lam, ih β.1 β.2 u = true)
      (Classical.propDecidable _))

/-- Characterization of `twHasChildBool T code d p = true`. -/
lemma twHasChildBool_eq_true_iff (T : Descriptive.tree ℕ) (code : List ℕ → ℕ)
    (d : ℕ → Bool) (p : ℕ) :
    twHasChildBool T code d p = true ↔
      ∃ (s : List ℕ) (a : ℕ), s ++ [a] ∈ T ∧ code s = p ∧ d (code (s ++ [a])) = false := by
  simp [twHasChildBool]

/-- Characterization of `twDelAt` at round `0`. -/
lemma twDelAt_zero (T : Descriptive.tree ℕ) (code : List ℕ → ℕ) (u : ℕ) :
    twDelAt T code 0 u = true ↔ ¬ ∃ s ∈ T, code s = u := by
  simp [twDelAt]

/-- One-round pruning equation for `twDelAt` at successor ordinals. -/
lemma twDelAt_succ (T : Descriptive.tree ℕ) (code : List ℕ → ℕ) (α : Ordinal.{0}) (p : ℕ) :
    twDelAt T code (α + 1) p =
      (twDelAt T code α p || !twHasChildBool T code (twDelAt T code α) p) := by
  simp [twDelAt]

/-- Union characterization of `twDelAt` at limit ordinals. -/
lemma twDelAt_limit (T : Descriptive.tree ℕ) (code : List ℕ → ℕ) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (u : ℕ) :
    twDelAt T code lam u = true ↔ ∃ β < lam, twDelAt T code β u = true := by
  simp [twDelAt, Ordinal.limitRecOn_limit _ _ _ _ hlam]

/-- Monotonicity of `twDelAt`: a code deleted at `α` stays deleted at every `β ≥ α`. -/
lemma twDelAt_mono (T : Descriptive.tree ℕ) (code : List ℕ → ℕ) {α β : Ordinal.{0}}
    (hab : α ≤ β) {u : ℕ} (hu : twDelAt T code α u = true) :
    twDelAt T code β u = true := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp hab] at hu; exact hu
  | add_one β ih =>
    rcases lt_or_eq_of_le hab with hlt | rfl
    · rw [twDelAt_succ, ih (Order.le_of_lt_add_one hlt)]; rfl
    · exact hu
  | limit lam hlam _ =>
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact (twDelAt_limit T code hlam u).mpr ⟨α, hlt, hu⟩
    · exact hu

/-- Boolean-order monotonicity of `twDelAt`. -/
lemma twDelAt_le_mono (T : Descriptive.tree ℕ) (code : List ℕ → ℕ) {α β : Ordinal.{0}}
    (hab : α ≤ β) (u : ℕ) : twDelAt T code α u ≤ twDelAt T code β u := by
  cases h : twDelAt T code α u
  · exact Bool.false_le _
  · rw [twDelAt_mono T code hab h]

/-- Any code undeleted at round `α` must encode a node of `T`. -/
lemma exists_mem_of_twDelAt_eq_false {T : Descriptive.tree ℕ} {code : List ℕ → ℕ}
    {α : Ordinal.{0}} {u : ℕ} (hu : twDelAt T code α u = false) :
    ∃ s ∈ T, code s = u := by
  by_contra hnot
  have h0 : twDelAt T code 0 u = true := (twDelAt_zero T code u).mpr hnot
  have hα : twDelAt T code α u = true := twDelAt_mono T code zero_le h0
  rw [hα] at hu; exact Bool.false_ne_true hu.symm

/-- If every child of `s` in `T` is deleted at `α`, then `code s` is deleted at `α + 1`. -/
lemma twDelAt_succ_code_of_forall_children {T : Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (hcode : Function.Injective code) {α : Ordinal.{0}} {s : List ℕ}
    (hall : ∀ a : ℕ, s ++ [a] ∈ T → twDelAt T code α (code (s ++ [a])) = true) :
    twDelAt T code (α + 1) (code s) = true := by
  rw [twDelAt_succ]
  have hno : twHasChildBool T code (twDelAt T code α) (code s) = false := by
    rw [Bool.eq_false_iff]; intro ht
    obtain ⟨s', a, hmem, hcs, hdf⟩ := (twHasChildBool_eq_true_iff T code _ _).mp ht
    obtain rfl : s' = s := hcode hcs
    rw [hall a hmem] at hdf; exact Bool.false_ne_true hdf.symm
  rw [hno]; simp

/-- If `T` is well-founded, transfinite leaf-pruning deletes `code []` at some ordinal `α`. -/
theorem exists_twDelAt_root_eq_true_of_isWellFounded {T : Descriptive.tree ℕ}
    {code : List ℕ → ℕ} (hcode : Function.Injective code)
    (hwf : Descriptive.Tree.IsWellFounded T) :
    ∃ α : Ordinal.{0}, twDelAt T code α (code []) = true := by
  by_cases hnil : ([] : List ℕ) ∈ T
  · have hnode : ∀ v : T, ∃ α : Ordinal.{0}, twDelAt T code α (code v.1) = true := by
      intro v
      induction v using WellFounded.induction (Descriptive.Tree.isWellFounded_iff.mp hwf) with
      | h v ih =>
        classical
        let f : ℕ → Ordinal.{0} := fun a ↦
          if ha : v.1 ++ [a] ∈ T then
            (ih ⟨v.1 ++ [a], ha⟩ (Descriptive.Tree.childRel_iff.mpr ⟨a, rfl⟩)).choose
          else 0
        refine ⟨(⨆ a : ℕ, f a) + 1, twDelAt_succ_code_of_forall_children hcode fun a ha ↦ ?_⟩
        have hspec : twDelAt T code (f a) (code (v.1 ++ [a])) = true := by
          simp only [f, ha, ↓reduceDIte]
          exact (ih ⟨v.1 ++ [a], ha⟩ (Descriptive.Tree.childRel_iff.mpr ⟨a, rfl⟩)).choose_spec
        exact twDelAt_mono T code (Ordinal.le_iSup f a) hspec
    exact hnode ⟨[], hnil⟩
  · refine ⟨0, (twDelAt_zero T code (code [])).mpr fun ⟨s, hs, hcs⟩ ↦ ?_⟩
    exact hnil (hcode hcs ▸ hs)

/-- If `T` is ill-founded, `code []` remains undeleted at every ordinal `α`. -/
theorem twDelAt_root_eq_false_of_not_isWellFounded {T : Descriptive.tree ℕ}
    {code : List ℕ → ℕ} (hnwf : ¬ Descriptive.Tree.IsWellFounded T) :
    ∀ α : Ordinal.{0}, twDelAt T code α (code []) = false := by
  obtain ⟨f, hf⟩ := Descriptive.Tree.not_isWellFounded_iff.mp hnwf
  have hall : ∀ α : Ordinal.{0}, ∀ n : ℕ,
      twDelAt T code α (code (List.ofFn (fun i : Fin n ↦ f i))) = false := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro n; rw [Bool.eq_false_iff, ne_eq, twDelAt_zero]; exact fun h ↦ h ⟨_, hf n, rfl⟩
    | add_one α ih =>
      intro n; rw [twDelAt_succ, ih n]
      have hhc : twHasChildBool T code (twDelAt T code α)
          (code (List.ofFn (fun i : Fin n ↦ f i))) = true := by
        rw [twHasChildBool_eq_true_iff]
        have hcat : List.ofFn (fun i : Fin n ↦ f i) ++ [f n] =
            List.ofFn (fun i : Fin (n + 1) ↦ f i) := by
          rw [List.ofFn_succ', List.concat_eq_append]; simp
        refine ⟨List.ofFn (fun i : Fin n ↦ f i), f n, hcat ▸ hf (n + 1), rfl, hcat ▸ ih (n + 1)⟩
      rw [hhc]; rfl
    | limit lam hlam ih =>
      intro n; rw [Bool.eq_false_iff, ne_eq, twDelAt_limit T code hlam]
      rintro ⟨β, hβ, htrue⟩
      rw [ih β hβ n] at htrue; exact Bool.false_ne_true htrue
  intro α; simpa only [List.ofFn_zero] using hall α 0

end AbstractPruning

section SafeRunHelpers

private lemma track_cell_ne_of_ne_track {K : ℕ} {t₁ t₂ : Fin (K + 6)} (hne : t₁ ≠ t₂)
    (i₁ i₂ : ℕ) : 5 + (K + 6) * i₁ + t₁.val ≠ 5 + (K + 6) * i₂ + t₂.val := by
  intro h
  have hmod : ((K + 6) * i₁ + t₁.val) % (K + 6) = ((K + 6) * i₂ + t₂.val) % (K + 6) :=
    congrArg (· % (K + 6)) (by omega)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t₁.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt t₂.isLt] at hmod
  exact hne (Fin.ext hmod)

private lemma track_cell_ne_of_ne_idx {K : ℕ} (t : Fin (K + 6)) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    5 + (K + 6) * i₁ + t.val ≠ 5 + (K + 6) * i₂ + t.val := by
  intro h
  have hmul : (K + 6) * i₁ = (K + 6) * i₂ := by omega
  exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < K + 6) hmul)

private lemma flag_cell_ne_track_tw {K : ℕ} (j : Fin 4) (t : Fin (K + 6)) (i : ℕ) :
    1 + j.val ≠ 5 + (K + 6) * i + t.val := by omega

private lemma zero_ne_track_tw {K : ℕ} (t : Fin (K + 6)) (i : ℕ) :
    0 ≠ 5 + (K + 6) * i + t.val := by omega

private lemma zero_ne_flag_tw (j : Fin 4) : 0 ≠ 1 + j.val := by omega

/-- Finite execution segment of a $(K + 6)$-track, $4$-flag `TCMMachine` that does not halt,
preserves cell `0`, all $4$ flags, and tracks $0, 1, 2$ (`twX`, `twDel`, `twHasChild`) throughout,
and lands in matching state `q'` with tracks `T'` and flags `F`. -/
def TWRun {K : ℕ} {Q : Type} [Fintype Q] (M : TCMMachine (K + 6) 4 Q)
    (input : ℕ → Bool) (α : Ordinal.{0}) (q' : Q)
    (T T' : Fin (K + 6) → ℕ → Bool) (F : Fin 4 → Bool) : Prop :=
  ∃ k : ℕ, M.Matches input (α + (k : Ordinal.{0})) q' T' F ∧
    (∀ t : Fin (K + 6), t.val < 3 → T' t = T t) ∧
    ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
      (M.toITTM3.evalConfig input β).scratchTape 0 = false ∧
      (∀ j : Fin 4, (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = F j) ∧
      (∀ t : Fin (K + 6), t.val < 3 → ∀ i : ℕ,
        (M.toITTM3.evalConfig input β).scratchTape (5 + (K + 6) * i + t.val) = T t i)

/-- Sequential composition of two `TWRun` segments. -/
lemma TWRun.trans {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q₁ q₂ : Q} {T₀ T₁ T₂ : Fin (K + 6) → ℕ → Bool}
    {F : Fin 4 → Bool} (h₁ : TWRun M input α q₁ T₀ T₁ F)
    (h₂ : ∀ α', M.Matches input α' q₁ T₁ F → TWRun M input α' q₂ T₁ T₂ F) :
    TWRun M input α q₂ T₀ T₂ F := by
  obtain ⟨k₁, hM₁, hag₁, hseg₁⟩ := h₁
  obtain ⟨k₂, hM₂, hag₂, hseg₂⟩ := h₂ _ hM₁
  refine ⟨k₁ + k₂, by rwa [Nat.cast_add, ← add_assoc],
    fun t ht ↦ (hag₂ t ht).trans (hag₁ t ht), fun β hle hlt ↦ ?_⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · exact hseg₁ β hle hl
  · obtain ⟨hs, hi, ho, h0, hfl, htr⟩ := hseg₂ β hg hlt
    exact ⟨hs, hi, ho, h0, hfl, fun t ht i ↦ (htr t ht i).trans (congrFun (hag₁ t ht) i)⟩

/-- Lift a single `.inc` instruction on a track with index $\ge 3$ into `TWRun`. -/
lemma TWRun.of_inc {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q next : Q} {r : Fin (K + 6)} (hr : 3 ≤ r.val)
    {v : ℕ} {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .inc r next) (hv : T r = unaryTape v) :
    TWRun M input α next T (Function.update T r (unaryTape (v + 1))) F := by
  obtain ⟨k, _, hM', hseg⟩ := M.step_inc input hM hp hv
  refine ⟨k, hM', fun t ht ↦ Function.update_of_ne (fun h ↦ by subst h; omega) _ _,
    fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, ho, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hi, ho, ?_, fun j ↦ ?_, fun t ht i ↦ ?_⟩
  · rw [hscr _ (zero_ne_track_tw r v), tcmEncodedTape_zero]
  · rw [hscr _ (flag_cell_ne_track_tw j r v), tcmEncodedTape_flag]
  · rw [hscr _ (track_cell_ne_of_ne_track (fun h ↦ by subst h; omega) i v), tcmEncodedTape_track]

/-- Lift a zero-branch `.dec` instruction into `TWRun`. -/
lemma TWRun.of_dec_zero {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qP qZ : Q} {r : Fin (K + 6)}
    {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .dec r qP qZ) (hv : T r 0 = false) :
    TWRun M input α qZ T T F := by
  obtain ⟨k, _, hM', hseg⟩ := M.step_dec_zero input hM hp hv
  refine ⟨k, hM', fun _ _ ↦ rfl, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, hscr, ho⟩ := hseg β hle hlt
  exact ⟨hs, hi, ho, by rw [hscr, tcmEncodedTape_zero],
    fun j ↦ by rw [hscr, tcmEncodedTape_flag], fun t _ i ↦ by rw [hscr, tcmEncodedTape_track]⟩

/-- Lift a positive-branch `.dec` instruction on a track with index $\ge 3$ into `TWRun`. -/
lemma TWRun.of_dec_pos {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qP qZ : Q} {r : Fin (K + 6)} (hr : 3 ≤ r.val)
    {v : ℕ} {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .dec r qP qZ)
    (hv : T r = unaryTape (v + 1)) :
    TWRun M input α qP T (Function.update T r (unaryTape v)) F := by
  obtain ⟨k, _, hM', hseg⟩ := M.step_dec_pos input hM hp hv
  refine ⟨k, hM', fun t ht ↦ Function.update_of_ne (fun h ↦ by subst h; omega) _ _,
    fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, ho, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hi, ho, ?_, fun j ↦ ?_, fun t ht i ↦ ?_⟩
  · rw [hscr _ (zero_ne_track_tw r v), tcmEncodedTape_zero]
  · rw [hscr _ (flag_cell_ne_track_tw j r v), tcmEncodedTape_flag]
  · rw [hscr _ (track_cell_ne_of_ne_track (fun h ↦ by subst h; omega) i v), tcmEncodedTape_track]

/-- Lift a `.readBit` instruction into `TWRun`. -/
lemma TWRun.of_readBit {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qT qF : Q} {t r : Fin (K + 6)} {v : ℕ}
    {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .readBit t r qT qF) (hv : T r = unaryTape v) :
    TWRun M input α (if T t v then qT else qF) T T F := by
  obtain ⟨k, _, hM', hseg⟩ := M.step_readBit input hM hp hv
  refine ⟨k, hM', fun _ _ ↦ rfl, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, hscr, ho⟩ := hseg β hle hlt
  exact ⟨hs, hi, ho, by rw [hscr, tcmEncodedTape_zero],
    fun j ↦ by rw [hscr, tcmEncodedTape_flag], fun t' _ i ↦ by rw [hscr, tcmEncodedTape_track]⟩

/-- Zero-step reflexive `TWRun`. -/
lemma TWRun.refl {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q : Q} {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    (hM : M.Matches input α q T F) : TWRun M input α q T T F :=
  ⟨0, by simpa using hM, fun _ _ ↦ rfl,
    fun _ hle hlt ↦ absurd (by simpa using hlt) (not_lt.mpr hle)⟩

/-- Overwrite the $K + 2$ register tracks `twReg K r` of `T` with unary encodings of `regs r`,
leaving tracks $0, 1, 2, 3$ untouched. -/
def twSetRegs {K : ℕ} (T : Fin (K + 6) → ℕ → Bool) (regs : Fin (K + 2) → ℕ) :
    Fin (K + 6) → ℕ → Bool :=
  fun t ↦ if h : 4 ≤ t.val then unaryTape (regs ⟨t.val - 4, by omega⟩) else T t

/-- Evaluating `twSetRegs` on a register track recovers `unaryTape (regs r)`. -/
@[simp] lemma twSetRegs_reg {K : ℕ} (T : Fin (K + 6) → ℕ → Bool) (regs : Fin (K + 2) → ℕ)
    (r : Fin (K + 2)) : twSetRegs T regs (twReg K r) = unaryTape (regs r) := by
  have h : 4 ≤ (twReg K r).val := by simp
  simp only [twSetRegs, h, ↓reduceDIte]
  congr 1; congr 1; ext; simp

/-- `twSetRegs` leaves tracks $0, 1, 2, 3$ unchanged. -/
lemma twSetRegs_of_lt4 {K : ℕ} (T : Fin (K + 6) → ℕ → Bool) (regs : Fin (K + 2) → ℕ)
    {t : Fin (K + 6)} (ht : t.val < 4) : twSetRegs T regs t = T t := by
  have h : ¬ 4 ≤ t.val := by omega
  simp only [twSetRegs, h, ↓reduceDIte]

/-- `twSetRegs` preserves `twX`. -/
@[simp] lemma twSetRegs_twX {K : ℕ} (T : Fin (K + 6) → ℕ → Bool) (regs : Fin (K + 2) → ℕ) :
    twSetRegs T regs (twX K) = T (twX K) := twSetRegs_of_lt4 T regs (by simp)

/-- `twSetRegs` preserves `twDel`. -/
@[simp] lemma twSetRegs_twDel {K : ℕ} (T : Fin (K + 6) → ℕ → Bool) (regs : Fin (K + 2) → ℕ) :
    twSetRegs T regs (twDel K) = T (twDel K) := twSetRegs_of_lt4 T regs (by simp)

/-- `twSetRegs` preserves `twHasChild`. -/
@[simp] lemma twSetRegs_twHasChild {K : ℕ} (T : Fin (K + 6) → ℕ → Bool) (regs : Fin (K + 2) → ℕ) :
    twSetRegs T regs (twHasChild K) = T (twHasChild K) := twSetRegs_of_lt4 T regs (by simp)

/-- `twSetRegs` preserves `twU`. -/
@[simp] lemma twSetRegs_twU {K : ℕ} (T : Fin (K + 6) → ℕ → Bool) (regs : Fin (K + 2) → ℕ) :
    twSetRegs T regs (twU K) = T (twU K) := twSetRegs_of_lt4 T regs (by simp)

/-- If `T` already holds `regs`, then `twSetRegs T regs = T`. -/
lemma twSetRegs_eq_self {K : ℕ} {T : Fin (K + 6) → ℕ → Bool} {regs : Fin (K + 2) → ℕ}
    (htr : ∀ r : Fin (K + 2), T (twReg K r) = unaryTape (regs r)) :
    twSetRegs T regs = T := by
  ext t i
  by_cases h : 4 ≤ t.val
  · simp only [twSetRegs, h, ↓reduceDIte]
    have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
    conv_rhs => rw [ht, htr]
  · simp only [twSetRegs, h, ↓reduceDIte]

/-- Updating a single register track equals `twSetRegs` with an updated register map. -/
lemma update_reg_eq_twSetRegs {K : ℕ} {T : Fin (K + 6) → ℕ → Bool}
    {regs : Fin (K + 2) → ℕ} (htr : ∀ r : Fin (K + 2), T (twReg K r) = unaryTape (regs r))
    (r : Fin (K + 2)) (v : ℕ) :
    Function.update T (twReg K r) (unaryTape v) =
      twSetRegs T (Function.update regs r v) := by
  ext t i
  by_cases h : 4 ≤ t.val
  · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
    rw [ht, twSetRegs_reg]
    rcases eq_or_ne (⟨t.val - 4, by omega⟩ : Fin (K + 2)) r with heq | hne
    · rw [heq, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne ((twReg_injective K).ne hne), Function.update_of_ne hne, htr]
  · rw [twSetRegs_of_lt4 T _ (by omega)]
    rw [Function.update_of_ne (fun heq ↦ by subst heq; simp at h)]

/-- Consecutive `twSetRegs` applications overwrite the first register map. -/
@[simp] lemma twSetRegs_idem {K : ℕ} (T : Fin (K + 6) → ℕ → Bool)
    (regs₁ regs₂ : Fin (K + 2) → ℕ) :
    twSetRegs (twSetRegs T regs₁) regs₂ = twSetRegs T regs₂ := by
  ext t i; by_cases h : 4 ≤ t.val <;> simp [twSetRegs, h]

/-- Execute any embedded `RegProg (K + 2)` inside `TWRun`, preserving cell `0`, all $4$ flags,
and tracks $0, 1, 2$ throughout. -/
lemma run_regProg_safe {K : ℕ} {Q : Type} [Fintype Q] (M : TCMMachine (K + 6) 4 Q)
    (input : ℕ → Bool) {p : RegProg (K + 2)} {exitQ : Q} {ι : p.State → Q}
    (hemb : p.EmbeddedIn M (twReg K) exitQ ι) {α : Ordinal.{0}}
    {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool} {regs regs' : Fin (K + 2) → ℕ}
    (hM : M.Matches input α (RegProg.entryTarget exitQ p ι) T F)
    (htr : ∀ r : Fin (K + 2), T (twReg K r) = unaryTape (regs r)) (heval : p.Eval regs regs') :
    TWRun M input α exitQ T (twSetRegs T regs') F := by
  induction heval generalizing exitQ α T with
  | skip _ => rw [twSetRegs_eq_self htr]; exact TWRun.refl hM
  | inc r regs =>
    rw [← update_reg_eq_twSetRegs htr r (regs r + 1)]
    exact TWRun.of_inc (by simp; omega) hM (hemb ()) (htr r)
  | @decPos r _ _ _ _ v hr _ ih =>
    have h1 := TWRun.of_dec_pos (by simp; omega) hM (hemb (.inl ())) (by rw [htr r, hr])
    rw [update_reg_eq_twSetRegs htr r v] at h1
    refine h1.trans fun _ hM' ↦ ?_
    have h2 := ih (fun s ↦ hemb (.inr (.inl s))) hM' (twSetRegs_reg T _)
    rwa [twSetRegs_idem] at h2
  | @decZero r _ _ _ _ hr _ ih =>
    have hr0 : T (twReg K r) 0 = false := by rw [htr r, hr, unaryTape_apply]; decide
    exact (TWRun.of_dec_zero hM (hemb (.inl ())) hr0).trans fun _ hM' ↦
      ih (fun s ↦ hemb (.inr (.inr s))) hM' htr
  | seq _ _ ih₁ ih₂ =>
    refine (ih₁ (fun s ↦ hemb (.inl s)) hM htr).trans fun _ hM' ↦ ?_
    have h2 := ih₂ (fun s ↦ hemb (.inr s)) hM' (twSetRegs_reg T _)
    rwa [twSetRegs_idem] at h2
  | @whileZero r _ _ hr =>
    have hr0 : T (twReg K r) 0 = false := by rw [htr r, hr, unaryTape_apply]; decide
    rw [twSetRegs_eq_self htr]
    exact TWRun.of_dec_zero hM (hemb (.inl ())) hr0
  | @whilePos r _ _ _ _ v hr _ _ ihB ihL =>
    have h1 := TWRun.of_dec_pos (by simp; omega) hM (hemb (.inl ())) (by rw [htr r, hr])
    rw [update_reg_eq_twSetRegs htr r v] at h1
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := ihB (fun s ↦ hemb (.inr s)) hM₁ (twSetRegs_reg T _)
    rw [twSetRegs_idem] at h2
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := ihL hemb hM₂ (twSetRegs_reg T _)
    rwa [twSetRegs_idem] at h3

/-- Unary copy loop copying `src` into `dst` (with `dst.val ≥ 3` and `dst ≠ src`) within `TWRun`. -/
lemma run_copyUnary {K : ℕ} {Q : Type} [Fintype Q] (M : TCMMachine (K + 6) 4 Q)
    (input : ℕ → Bool) {src dst : Fin (K + 6)} (hd : 3 ≤ dst.val) (hne : dst ≠ src)
    {qRead qInc next : Q} (hp1 : M.prog qRead = .readBit src dst qInc next)
    (hp2 : M.prog qInc = .inc dst qRead) {F : Fin 4 → Bool} :
    ∀ (d a k : ℕ), a = k + d → ∀ {α : Ordinal.{0}} {T : Fin (K + 6) → ℕ → Bool},
      M.Matches input α qRead T F → T src = unaryTape a → T dst = unaryTape k →
      TWRun M input α next T (Function.update T dst (unaryTape a)) F
  | 0, a, k, ha, α, T, hM, hsrc, hdst => by
    obtain rfl : a = k := by omega
    have hbit : T src a = false := by rw [hsrc, unaryTape_apply]; exact decide_eq_false (by omega)
    have h1 := TWRun.of_readBit hM hp1 hdst
    rw [hbit] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have hup : Function.update T dst (unaryTape a) = T := by rw [← hdst, Function.update_eq_self]
    rwa [hup]
  | d + 1, a, k, ha, α, T, hM, hsrc, hdst => by
    have hbit : T src k = true := by rw [hsrc, unaryTape_apply]; exact decide_eq_true (by omega)
    have h1 := TWRun.of_readBit hM hp1 hdst
    rw [hbit] at h1; simp only [↓reduceIte] at h1
    refine h1.trans fun _ hM₁ ↦ ?_
    refine (TWRun.of_inc hd hM₁ hp2 hdst).trans fun _ hM₂ ↦ ?_
    have h3 := run_copyUnary M input hd hne hp1 hp2 d a (k + 1) (by omega) hM₂
      (by rw [Function.update_of_ne hne.symm, hsrc]) (Function.update_self _ _ _)
    rwa [Function.update_idem] at h3

/-- Unary decrement-to-zero loop on a track `r` with `r.val ≥ 3` within `TWRun`. -/
lemma run_clear {K : ℕ} {Q : Type} [Fintype Q] (M : TCMMachine (K + 6) 4 Q)
    (input : ℕ → Bool) {r : Fin (K + 6)} (hr : 3 ≤ r.val) {q next : Q}
    (hp : M.prog q = .dec r q next) {F : Fin 4 → Bool} :
    ∀ (v : ℕ) {α : Ordinal.{0}} {T : Fin (K + 6) → ℕ → Bool},
      M.Matches input α q T F → T r = unaryTape v →
      TWRun M input α next T (Function.update T r (unaryTape 0)) F
  | 0, α, T, hM, hv => by
    have heq : Function.update T r (unaryTape 0) = T := by rw [← hv, Function.update_eq_self]
    rw [heq]; exact TWRun.of_dec_zero hM hp (by rw [hv]; rfl)
  | v + 1, α, T, hM, hv => by
    refine (TWRun.of_dec_pos hr hM hp hv).trans fun _ hM' ↦ ?_
    have h2 := run_clear M input hr hp v hM' (Function.update_self r (unaryTape v) T)
    rwa [Function.update_idem] at h2

private lemma run_clearRegs_aux {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    (input : ℕ → Bool) (mode : Fin 3) {F : Fin 4 → Bool} :
    ∀ (m idx : ℕ) (hidx : idx < K + 2), K + 1 - idx = m →
      ∀ {α : Ordinal.{0}} {T : Fin (K + 6) → ℕ → Bool} {regs : Fin (K + 2) → ℕ},
        (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
          outInTree outNonEmpty outParent).Matches input α (.clearRegs mode ⟨idx, hidx⟩) T F →
        (∀ r : Fin (K + 2), T (twReg K r) = unaryTape (regs r)) →
        (∀ r : Fin (K + 2), r.val < idx → regs r = 0) →
        TWRun (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
          outInTree outNonEmpty outParent) input α (twClearRegsExit mode) T
          (twSetRegs T (fun _ ↦ 0)) F
  | 0, idx, hidx, hm, α, T, regs, hM, htr, hlow => by
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    have hnot : ¬ (idx + 1 < K + 2) := by omega
    have hp : M.prog (.clearRegs mode ⟨idx, hidx⟩) =
        .dec (twReg K ⟨idx, hidx⟩) (.clearRegs mode ⟨idx, hidx⟩) (twClearRegsExit mode) := by
      dsimp [M, treeWellFoundedTCM]; rw [dite_eq_right (fun h ↦ absurd h hnot)]
    have h1 := run_clear M input (by simp; omega) hp (regs ⟨idx, hidx⟩) hM (htr _)
    have heq : Function.update T (twReg K ⟨idx, hidx⟩) (unaryTape 0) =
        twSetRegs T (fun _ ↦ 0) := by
      rw [update_reg_eq_twSetRegs htr]
      congr 1; ext r
      rcases eq_or_ne r ⟨idx, hidx⟩ with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]
        exact hlow r (by have : r.val ≠ idx := fun h ↦ hne (Fin.ext h); have := r.isLt; omega)
    rwa [heq] at h1
  | m + 1, idx, hidx, hm, α, T, regs, hM, htr, hlow => by
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    have hlt : idx + 1 < K + 2 := by omega
    have hp : M.prog (.clearRegs mode ⟨idx, hidx⟩) =
        .dec (twReg K ⟨idx, hidx⟩) (.clearRegs mode ⟨idx, hidx⟩)
          (.clearRegs mode ⟨idx + 1, hlt⟩) := by
      dsimp [M, treeWellFoundedTCM]; simp only [hlt, ↓reduceDIte]
    have h1 := run_clear M input (by simp; omega) hp (regs ⟨idx, hidx⟩) hM (htr _)
    rw [update_reg_eq_twSetRegs htr] at h1
    refine h1.trans fun _ hM' ↦ ?_
    have h2 := run_clearRegs_aux (pInTree := pInTree) (pIsNonEmpty := pIsNonEmpty)
      (pParent := pParent) (outInTree := outInTree) (outNonEmpty := outNonEmpty)
      (outParent := outParent) input mode m (idx + 1) hlt (by omega) hM' (twSetRegs_reg T _)
      (fun r hr ↦ by
        rcases eq_or_ne r ⟨idx, hidx⟩ with rfl | hne
        · simp
        · rw [Function.update_of_ne hne]
          exact hlow r (by have : r.val ≠ idx := fun h ↦ hne (Fin.ext h); omega))
    rwa [twSetRegs_idem] at h2

/-- Clear all $K + 2$ register tracks `twReg K r` to `unaryTape 0` and jump to
`twClearRegsExit mode`. -/
lemma run_clearRegs {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    (input : ℕ → Bool) (mode : Fin 3) {α : Ordinal.{0}}
    {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool} {regs : Fin (K + 2) → ℕ}
    (hM : (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
      outInTree outNonEmpty outParent).Matches input α (.clearRegs mode ⟨0, by omega⟩) T F)
    (htr : ∀ r : Fin (K + 2), T (twReg K r) = unaryTape (regs r)) :
    TWRun (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
      outInTree outNonEmpty outParent) input α (twClearRegsExit mode) T
      (twSetRegs T (fun _ ↦ 0)) F :=
  run_clearRegs_aux input mode (K + 1) 0 (by omega) (by omega) hM htr
    (fun r hr ↦ absurd hr (Nat.not_lt_zero _))

private lemma run_loadRoot_aux {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    (input : ℕ → Bool) {F : Fin 4 → Bool} :
    ∀ (k : ℕ) (hk : k < rootCode) (v : ℕ) {α : Ordinal.{0}} {T : Fin (K + 6) → ℕ → Bool},
      (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
        outInTree outNonEmpty outParent).Matches input α (.loadRoot ⟨k, hk⟩) T F →
      T (twU K) = unaryTape v →
      TWRun (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
        outInTree outNonEmpty outParent) input α .checkRoot T
        (Function.update T (twU K) (unaryTape (v + k + 1))) F
  | 0, hk, v, α, T, hM, hv => by
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    have hp : M.prog (.loadRoot ⟨0, hk⟩) = .inc (twU K) .checkRoot := by
      simp [M, treeWellFoundedTCM]
    simpa [Nat.add_zero] using TWRun.of_inc (by simp) hM hp hv
  | k + 1, hk, v, α, T, hM, hv => by
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    have hp : M.prog (.loadRoot ⟨k + 1, hk⟩) = .inc (twU K) (.loadRoot ⟨k, by omega⟩) := by
      simp [M, treeWellFoundedTCM]
    refine (TWRun.of_inc (by simp) hM hp hv).trans fun _ hM₁ ↦ ?_
    have h2 := run_loadRoot_aux (pInTree := pInTree) (pIsNonEmpty := pIsNonEmpty)
      (pParent := pParent) (outInTree := outInTree) (outNonEmpty := outNonEmpty)
      (outParent := outParent) input k (by omega) (v + 1) hM₁ (Function.update_self _ _ _)
    rw [Function.update_idem, show v + 1 + k + 1 = v + (k + 1) + 1 by omega] at h2
    exact h2

/-- Load `rootCode` into track `twU` from `0` and enter `.checkRoot`. -/
lemma run_loadRoot {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    (input : ℕ → Bool) {α : Ordinal.{0}} {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    (hM : (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
      outInTree outNonEmpty outParent).Matches input α (twRoundEntry rootCode) T F)
    (hu : T (twU K) = unaryTape 0) :
    TWRun (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
      outInTree outNonEmpty outParent) input α .checkRoot T
      (Function.update T (twU K) (unaryTape rootCode)) F := by
  rw [twRoundEntry_def] at hM
  by_cases hr : rootCode = 0
  · simp only [hr, ↓reduceDIte] at hM
    have heq : Function.update T (twU K) (unaryTape rootCode) = T := by
      rw [hr, ← hu, Function.update_eq_self]
    rw [heq]; exact TWRun.refl hM
  · simp only [hr, ↓reduceDIte] at hM
    have h1 := run_loadRoot_aux input (rootCode - 1) (by omega) 0 hM hu
    rwa [show 0 + (rootCode - 1) + 1 = rootCode by omega] at h1

/-- Strictly increasing `ℕ`-indexed step schedule partitions `ℕ` into `[seq m, seq (m + 1))`. -/
lemma omegaLoop_locate (seq : ℕ → ℕ) (h0 : seq 0 = 0)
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

/-- Construct a strictly increasing `ω`-loop schedule from a single-iteration progress lemma. -/
lemma omegaLoop_exists {P : ℕ → Ordinal.{0} → Prop}
    {Q : ℕ → Ordinal.{0} → Ordinal.{0} → Prop} {a : Ordinal.{0}} (h0 : P 0 a)
    (hstep : ∀ m α, P m α → ∃ k : ℕ, 0 < k ∧ P (m + 1) (α + (k : Ordinal.{0})) ∧
      Q m α (α + (k : Ordinal.{0}))) :
    ∃ seq : ℕ → ℕ, seq 0 = 0 ∧ (∀ m, seq m < seq (m + 1)) ∧
      (∀ m, P m (a + (seq m : Ordinal.{0}))) ∧
      ∀ m, Q m (a + (seq m : Ordinal.{0})) (a + (seq (m + 1) : Ordinal.{0})) := by
  classical
  let build : (m : ℕ) → {n : ℕ // P m (a + (n : Ordinal.{0}))} :=
    Nat.rec ⟨0, by simpa using h0⟩ fun m ih ↦
      let h := hstep m (a + (ih.1 : Ordinal.{0})) ih.2
      ⟨ih.1 + h.choose, by rw [Nat.cast_add, ← add_assoc]; exact h.choose_spec.2.1⟩
  refine ⟨fun m ↦ (build m).1, rfl, fun m ↦ ?_, fun m ↦ (build m).2, fun m ↦ ?_⟩
  · have h := (hstep m (a + ((build m).1 : Ordinal.{0})) (build m).2).choose_spec.1
    change (build m).1 < (build m).1 + _; omega
  · have h := (hstep m (a + ((build m).1 : Ordinal.{0})) (build m).2).choose_spec.2.2
    change Q m (a + ((build m).1 : Ordinal.{0})) (a + (((build m).1 + _ : ℕ) : Ordinal.{0}))
    rwa [Nat.cast_add, ← add_assoc]

/-- Every ordinal `β ∈ [a, a + ω)` lies in `[a + seq m, a + seq (m + 1))` for some `m : ℕ`. -/
lemma omegaLoop_cover {a : Ordinal.{0}} {seq : ℕ → ℕ} (h0 : seq 0 = 0)
    (hstep : ∀ m, seq m < seq (m + 1)) {β : Ordinal.{0}} (hle : a ≤ β)
    (hlt : β < a + Ordinal.omega0) :
    ∃ m : ℕ, a + (seq m : Ordinal.{0}) ≤ β ∧ β < a + (seq (m + 1) : Ordinal.{0}) := by
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 ((Ordinal.sub_lt_of_le hle).mpr hlt)
  have hβ : β = a + (k : Ordinal.{0}) := by rw [← hk, Ordinal.add_sub_cancel_of_le hle]
  subst hβ
  obtain ⟨m, hm1, hm2⟩ := (omegaLoop_locate seq h0 hstep).2 k
  exact ⟨m, (add_le_add_iff_left a).mpr (Nat.cast_le.mpr hm1),
    (add_lt_add_iff_left a).mpr (Nat.cast_lt.mpr hm2)⟩

/-- Append a final `.inc` step onto a `TWRun`, guaranteeing positive step count `0 < k`. -/
lemma TWRun.trans_inc {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q₁ next : Q} {r : Fin (K + 6)} (hr : 3 ≤ r.val)
    {v : ℕ} {T₀ T₁ : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    (h₁ : TWRun M input α q₁ T₀ T₁ F) (hp : M.prog q₁ = .inc r next) (hv : T₁ r = unaryTape v) :
    ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) next
        (Function.update T₁ r (unaryTape (v + 1))) F ∧
      ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        (M.toITTM3.evalConfig input β).scratchTape 0 = false ∧
        (∀ j : Fin 4, (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = F j) ∧
        (∀ t : Fin (K + 6), t.val < 3 → ∀ i : ℕ,
          (M.toITTM3.evalConfig input β).scratchTape (5 + (K + 6) * i + t.val) = T₀ t i) := by
  obtain ⟨k₁, hM₁, hag₁, hseg₁⟩ := h₁
  obtain ⟨k₂, hk₂, hM₂, hseg₂⟩ := M.step_inc input hM₁ hp hv
  refine ⟨k₁ + k₂, by omega, by rwa [Nat.cast_add, ← add_assoc], fun β hle hlt ↦ ?_⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · exact hseg₁ β hle hl
  · obtain ⟨hs, hi, ho, hscr⟩ := hseg₂ β hg hlt
    refine ⟨hs, hi, ho, by rw [hscr _ (zero_ne_track_tw r v), tcmEncodedTape_zero],
      fun j ↦ by rw [hscr _ (flag_cell_ne_track_tw j r v), tcmEncodedTape_flag],
      fun t ht i ↦ by
        rw [hscr _ (track_cell_ne_of_ne_track (fun h ↦ by subst h; omega) i v),
          tcmEncodedTape_track, hag₁ t ht]⟩

/-- Compose a `TWRun`, a monotone `.writeBit t r true`, a post-write `TWRun`, and a final
`.inc (twU K)`, exposing exact cell preservation and monotonicity of cell `(t, v)`. -/
lemma TWRun.trans_writeBit_inc {K : ℕ} {Q : Type} [Fintype Q]
    {M : TCMMachine (K + 6) 4 Q} {input : ℕ → Bool} {α : Ordinal.{0}} {q₁ q₂ q₃ next : Q}
    {t r : Fin (K + 6)} {v u : ℕ} {T₀ T₁ T₂ : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    (h₁ : TWRun M input α q₁ T₀ T₁ F) (hpw : M.prog q₁ = .writeBit t r true q₂)
    (hvr : T₁ r = unaryTape v)
    (h₂ : ∀ α', M.Matches input α' q₂ (Function.update T₁ t (Function.update (T₁ t) v true)) F →
      TWRun M input α' q₃ (Function.update T₁ t (Function.update (T₁ t) v true)) T₂ F)
    (hpi : M.prog q₃ = .inc (twU K) next) (hu : T₂ (twU K) = unaryTape u) :
    ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) next
        (Function.update T₂ (twU K) (unaryTape (u + 1))) F ∧
      ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        (M.toITTM3.evalConfig input β).scratchTape 0 = false ∧
        (∀ j : Fin 4, (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = F j) ∧
        (∀ t' : Fin (K + 6), t'.val < 3 → t' ≠ t → ∀ i : ℕ,
          (M.toITTM3.evalConfig input β).scratchTape (5 + (K + 6) * i + t'.val) = T₀ t' i) ∧
        (t.val < 3 → ∀ i : ℕ, i ≠ v →
          (M.toITTM3.evalConfig input β).scratchTape (5 + (K + 6) * i + t.val) = T₀ t i) ∧
        (t.val < 3 → T₀ t v ≤ (M.toITTM3.evalConfig input β).scratchTape
          (5 + (K + 6) * v + t.val)) := by
  obtain ⟨k₁, hM₁, hag₁, hseg₁⟩ := h₁
  obtain ⟨k₂, _, hM₂, hseg₂⟩ := M.step_writeBit input hM₁ hpw hvr
  obtain ⟨k₃, hk₃, hM₃, hseg₃⟩ := (h₂ _ hM₂).trans_inc (by simp) hpi hu
  refine ⟨k₁ + k₂ + k₃, by omega, by simpa only [Nat.cast_add, add_assoc] using hM₃,
    fun β hle hlt ↦ ?_⟩
  simp only [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl₁ | hg₁
  · obtain ⟨hs, hi, ho, h0, hfl, htr⟩ := hseg₁ β hle hl₁
    exact ⟨hs, hi, ho, h0, hfl, fun t' ht' _ i ↦ htr t' ht' i,
      fun ht i _ ↦ htr t ht i, fun ht ↦ by rw [htr t ht v]⟩
  · rcases lt_or_ge β (α + (k₁ : Ordinal.{0}) + (k₂ : Ordinal.{0})) with hl₂ | hg₂
    · obtain ⟨hs, hi, ho, hcell, hscr⟩ := hseg₂ β hg₁ hl₂
      refine ⟨hs, hi, ho, by rw [hscr _ (zero_ne_track_tw t v), tcmEncodedTape_zero],
        fun j ↦ by rw [hscr _ (flag_cell_ne_track_tw j t v), tcmEncodedTape_flag],
        fun t' ht' hne i ↦ by
          rw [hscr _ (track_cell_ne_of_ne_track hne i v), tcmEncodedTape_track, hag₁ t' ht'],
        fun ht i hne ↦ by
          rw [hscr _ (track_cell_ne_of_ne_idx t hne), tcmEncodedTape_track, hag₁ t ht],
        fun ht ↦ ?_⟩
      rcases hcell with hcell | hcell <;> rw [hcell]
      · rw [hag₁ t ht]
      · exact Bool.le_true _
    · obtain ⟨hs, hi, ho, h0, hfl, htr⟩ := hseg₃ β hg₂ hlt
      exact ⟨hs, hi, ho, h0, hfl,
        fun t' ht' hne i ↦ by rw [htr t' ht' i, Function.update_of_ne hne, hag₁ t' ht'],
        fun ht i hne ↦ by
          rw [htr t ht i, Function.update_self, Function.update_of_ne hne, hag₁ t ht],
        fun ht ↦ by
          rw [htr t ht v, Function.update_self, Function.update_self]; exact Bool.le_true _⟩

/-- Clean track assignment at round boundaries: `twX = unaryTape x`, `twDel = d`, all other
tracks zeroed. -/
def twRoundTracks (K x : ℕ) (d : ℕ → Bool) : Fin (K + 6) → ℕ → Bool :=
  fun t ↦ if t.val = 0 then unaryTape x else if t.val = 1 then d else fun _ ↦ false

/-- `twRoundTracks` on `twX`. -/
@[simp] lemma twRoundTracks_twX (K x : ℕ) (d : ℕ → Bool) :
    twRoundTracks K x d (twX K) = unaryTape x := rfl

/-- `twRoundTracks` on `twDel`. -/
@[simp] lemma twRoundTracks_twDel (K x : ℕ) (d : ℕ → Bool) :
    twRoundTracks K x d (twDel K) = d := rfl

/-- `twRoundTracks` on `twHasChild`. -/
@[simp] lemma twRoundTracks_twHasChild (K x : ℕ) (d : ℕ → Bool) :
    twRoundTracks K x d (twHasChild K) = fun _ ↦ false := rfl

/-- `twRoundTracks` on `twU`. -/
@[simp] lemma twRoundTracks_twU (K x : ℕ) (d : ℕ → Bool) :
    twRoundTracks K x d (twU K) = fun _ ↦ false := rfl

/-- `twRoundTracks` on register tracks. -/
@[simp] lemma twRoundTracks_twReg (K x : ℕ) (d : ℕ → Bool) (r : Fin (K + 2)) :
    twRoundTracks K x d (twReg K r) = fun _ ↦ false := by
  dsimp [twRoundTracks, twReg]; split_ifs <;> first | rfl | omega

/-- Clean track assignment between Mark and Prune passes: `twX = unaryTape x`, `twDel = d`,
`twHasChild = hc`, all other tracks zeroed. -/
def twMarkTracks (K x : ℕ) (d hc : ℕ → Bool) : Fin (K + 6) → ℕ → Bool :=
  fun t ↦ if t.val = 0 then unaryTape x else if t.val = 1 then d
    else if t.val = 2 then hc else fun _ ↦ false

/-- `twMarkTracks` on `twX`. -/
@[simp] lemma twMarkTracks_twX (K x : ℕ) (d hc : ℕ → Bool) :
    twMarkTracks K x d hc (twX K) = unaryTape x := rfl

/-- `twMarkTracks` on `twDel`. -/
@[simp] lemma twMarkTracks_twDel (K x : ℕ) (d hc : ℕ → Bool) :
    twMarkTracks K x d hc (twDel K) = d := rfl

/-- `twMarkTracks` on `twHasChild`. -/
@[simp] lemma twMarkTracks_twHasChild (K x : ℕ) (d hc : ℕ → Bool) :
    twMarkTracks K x d hc (twHasChild K) = hc := rfl

/-- `twMarkTracks` on `twU`. -/
@[simp] lemma twMarkTracks_twU (K x : ℕ) (d hc : ℕ → Bool) :
    twMarkTracks K x d hc (twU K) = fun _ ↦ false := rfl

/-- `twMarkTracks` on register tracks. -/
@[simp] lemma twMarkTracks_twReg (K x : ℕ) (d hc : ℕ → Bool) (r : Fin (K + 2)) :
    twMarkTracks K x d hc (twReg K r) = fun _ ↦ false := by
  dsimp [twMarkTracks, twReg]; split_ifs <;> first | rfl | omega

/-- Explicit $4$-flag tuple constructor for `treeWellFoundedTCM`. -/
def twFlags (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3

/-- Value of `twFlags` at `tfInited`. -/
@[simp] lemma twFlags_tfInited (b0 b1 b2 b3 : Bool) : twFlags b0 b1 b2 b3 tfInited = b0 := rfl

/-- Value of `twFlags` at `tfWiping`. -/
@[simp] lemma twFlags_tfWiping (b0 b1 b2 b3 : Bool) : twFlags b0 b1 b2 b3 tfWiping = b1 := rfl

/-- Value of `twFlags` at `tfMarkDone`. -/
@[simp] lemma twFlags_tfMarkDone (b0 b1 b2 b3 : Bool) : twFlags b0 b1 b2 b3 tfMarkDone = b2 := rfl

/-- Value of `twFlags` at `tfMacro`. -/
@[simp] lemma twFlags_tfMacro (b0 b1 b2 b3 : Bool) : twFlags b0 b1 b2 b3 tfMacro = b3 := rfl

/-- Monotone trace invariant on `[a, b)`: the machine does not halt, maintains `tcmWallTape`,
`unaryTape 0` output, `scratchTape 0 = false`, `tfInited = true`, `twX = unaryTape x`, and keeps
every bit `twDel[u]` sandwiched between `dLo u` and `dHi u`. -/
def RoundTrace {K : ℕ} {Q : Type} [Fintype Q] (M : TCMMachine (K + 6) 4 Q)
    (input : ℕ → Bool) (a b : Ordinal.{0}) (x : ℕ) (dLo dHi : ℕ → Bool) : Prop :=
  ∀ γ, a ≤ γ → γ < b →
    (M.toITTM3.evalConfig input γ).state ≠ .halt ∧
    (M.toITTM3.evalConfig input γ).inputTape = tcmWallTape ∧
    (M.toITTM3.evalConfig input γ).outputTape = unaryTape 0 ∧
    (M.toITTM3.evalConfig input γ).scratchTape 0 = false ∧
    (M.toITTM3.evalConfig input γ).scratchTape (1 + tfInited.val) = true ∧
    (∀ i : ℕ, (M.toITTM3.evalConfig input γ).scratchTape (5 + (K + 6) * i + 0) =
      unaryTape x i) ∧
    (∀ u : ℕ, dLo u ≤ (M.toITTM3.evalConfig input γ).scratchTape
        (5 + (K + 6) * u + 1) ∧
      (M.toITTM3.evalConfig input γ).scratchTape (5 + (K + 6) * u + 1) ≤ dHi u)

/-- Concatenate adjacent `RoundTrace` intervals. -/
lemma RoundTrace.trans {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {a b c : Ordinal.{0}} {x : ℕ} {dLo dHi : ℕ → Bool}
    (h1 : RoundTrace M input a b x dLo dHi) (h2 : RoundTrace M input b c x dLo dHi) :
    RoundTrace M input a c x dLo dHi := fun γ hle hlt ↦
  (lt_or_ge γ b).elim (h1 γ hle) (fun hgb ↦ h2 γ hgb hlt)

/-- Widen the monotone bounds `[dLo, dHi]` of a `RoundTrace`. -/
lemma RoundTrace.mono {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {a b : Ordinal.{0}} {x : ℕ} {dLo dHi dLo' dHi' : ℕ → Bool}
    (hLo : ∀ u, dLo' u ≤ dLo u) (hHi : ∀ u, dHi u ≤ dHi' u)
    (h : RoundTrace M input a b x dLo dHi) : RoundTrace M input a b x dLo' dHi' :=
  fun γ hle hlt ↦ by
    obtain ⟨hs, hi, ho, h0, hfi, hx, hd⟩ := h γ hle hlt
    exact ⟨hs, hi, ho, h0, hfi, hx, fun u ↦ ⟨(hLo u).trans (hd u).1, (hd u).2.trans (hHi u)⟩⟩

/-- Build a `RoundTrace` from a segment with constant encoded scratch tape. -/
lemma RoundTrace.of_const {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {a b : Ordinal.{0}} {x : ℕ} {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool}
    {d : ℕ → Bool} (hfi : F tfInited = true) (hx : T (twX K) = unaryTape x) (hd : T (twDel K) = d)
    (hseg : ∀ β, a ≤ β → β < b →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).scratchTape = tcmEncodedTape T F ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0) :
    RoundTrace M input a b x d d := fun γ hle hlt ↦ by
  obtain ⟨hs, hi, hscr, ho⟩ := hseg γ hle hlt
  refine ⟨hs, hi, ho, by rw [hscr, tcmEncodedTape_zero],
    by rw [hscr, tcmEncodedTape_flag, hfi],
    fun i ↦ by simpa only [twX_val] using (by rw [hscr, tcmEncodedTape_track, hx] :
      (M.toITTM3.evalConfig input γ).scratchTape (5 + (K + 6) * i + (twX K).val) = unaryTape x i),
    fun u ↦ by
      have h : (M.toITTM3.evalConfig input γ).scratchTape (5 + (K + 6) * u + (twDel K).val) = d u :=
        by rw [hscr, tcmEncodedTape_track, hd]
      simp only [twDel_val] at h; rw [h]; exact ⟨le_rfl, le_rfl⟩⟩

/-- Build a `RoundTrace` from a segment modifying at most one non-`tfInited` flag cell. -/
lemma RoundTrace.of_flagMod {K : ℕ} {Q : Type} [Fintype Q] {M : TCMMachine (K + 6) 4 Q}
    {input : ℕ → Bool} {a b : Ordinal.{0}} {x : ℕ} {j : Fin 4} (hj : j ≠ tfInited)
    {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool} {d : ℕ → Bool}
    (hfi : F tfInited = true) (hx : T (twX K) = unaryTape x) (hd : T (twDel K) = d)
    (hseg : ∀ β, a ≤ β → β < b →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
      ∀ p ≠ 1 + j.val, (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape T F p) :
    RoundTrace M input a b x d d := fun γ hle hlt ↦ by
  obtain ⟨hs, hi, ho, hscr⟩ := hseg γ hle hlt
  have hne : 1 + tfInited.val ≠ 1 + j.val := fun h ↦ hj (Fin.ext (by omega))
  refine ⟨hs, hi, ho, by rw [hscr _ (zero_ne_flag_tw j), tcmEncodedTape_zero],
    by rw [hscr _ hne, tcmEncodedTape_flag, hfi],
    fun i ↦ by
      have h := hscr _ (flag_cell_ne_track_tw j (twX K) i).symm
      rw [tcmEncodedTape_track, hx] at h; simpa only [twX_val] using h,
    fun u ↦ by
      have h := hscr _ (flag_cell_ne_track_tw j (twDel K) u).symm
      rw [tcmEncodedTape_track, hd] at h; simp only [twDel_val] at h
      rw [h]; exact ⟨le_rfl, le_rfl⟩⟩

/-- Build a `RoundTrace` from a `.sweepClear` step whose mask preserves `twX` and `twDel`. -/
lemma RoundTrace.of_sweep {K : ℕ} {Q : Type} [Fintype Q] (M : TCMMachine (K + 6) 4 Q)
    (input : ℕ → Bool) {a : Ordinal.{0}} {q : Q} {mask : Fin (K + 6) → Bool}
    {T : Fin (K + 6) → ℕ → Bool} {F : Fin 4 → Bool} {x : ℕ} {d : ℕ → Bool}
    (hM : M.Matches input a q T F) (hp : M.prog q = .sweepClear mask)
    (hmx : mask (twX K) = false) (hmd : mask (twDel K) = false)
    (hfi : F tfInited = true) (hx : T (twX K) = unaryTape x) (hd : T (twDel K) = d) :
    RoundTrace M input a (a + Ordinal.omega0) x d d := by
  have h1 := (M.step_sweepClear input hM hp).1
  have h2 := step_sweepClear_scratchTape M input hM hp
  intro γ hle hlt
  obtain ⟨hs, hi, ho⟩ := h1 γ hle hlt
  obtain ⟨h0, hfl, htr⟩ := h2 γ hle hlt
  exact ⟨hs, hi, ho, h0, by rw [hfl tfInited, hfi],
    fun i ↦ by have h := htr (twX K) i hmx; rw [hx] at h; simpa only [twX_val] using h,
    fun u ↦ by
      have h := htr (twDel K) u hmd; rw [hd] at h; simp only [twDel_val] at h
      rw [h]; exact ⟨le_rfl, le_rfl⟩⟩

/-- Match register tracks against the two-argument input convention `(x, u, 0, ...)`. -/
lemma tw_inTreeRegs_eq {K : ℕ} {T : Fin (K + 6) → ℕ → Bool} {x u : ℕ}
    (hr0 : T (twReg K ⟨0, by omega⟩) = unaryTape x)
    (hr1 : T (twReg K ⟨1, by omega⟩) = unaryTape u)
    (hrest : ∀ r : Fin (K + 2), 2 ≤ r.val → T (twReg K r) = unaryTape 0) (r : Fin (K + 2)) :
    T (twReg K r) = unaryTape (if r.val = 0 then x else if r.val = 1 then u else 0) := by
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceIte]
    have : r = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hr0]
  · by_cases h1 : r.val = 1
    · have hr : r = ⟨1, by omega⟩ := Fin.ext h1
      simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]; rw [hr, hr1]
    · simp only [h0, h1, ↓reduceIte]; exact hrest r (by omega)

/-- Match register tracks against the one-argument input convention `(u, 0, ...)`. -/
lemma tw_initRegs_eq {K : ℕ} {T : Fin (K + 6) → ℕ → Bool} {u : ℕ}
    (hr0 : T (twReg K ⟨0, by omega⟩) = unaryTape u)
    (hrest : ∀ r : Fin (K + 2), 1 ≤ r.val → T (twReg K r) = unaryTape 0) (r : Fin (K + 2)) :
    T (twReg K r) = unaryTape (if r.val = 0 then u else 0) := by
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceIte]
    have : r = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hr0]
  · simp only [h0, ↓reduceIte]; exact hrest r (by omega)

end SafeRunHelpers
