module

public import PaperLib.Computability.InfiniteTime.StatePadding
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unary-Doubling Track Simulation for $3$-Tape Infinite-Time Turing Machines

This module constructs an explicit $3$-tape Infinite-Time Turing Machine
(`doubleAndSimulateITTM3`) that, given any $M : \mathrm{ITTM3}\, C$ and any $n \in \mathbb{N}$,
prepares the interleaved unary encoding of $n$ from `unaryTape 0` using only
$\lfloor n / 2 \rfloor$ unary counter states plus a fixed overhead `doubleSimOverhead C`
$= 21 C + 56$ independent of $n$, simulates $M$ on `unaryTape n` via a glitch-free
$5$-micro-step $2$-cell track encoding ($\Phi(\alpha) = t_0 + 5 \alpha$), wipes the output tape
in $\omega$ steps, and unpacks $M$'s unary output incremented by $1$.

## Main declarations

- `DoubleSimFixedState`, `DoubleSimFixedState.equivFin`, `DoubleSimFixedState.card`,
  `DoubleSimFixedState.nontrivial`: the $23$ fixed control states shared across Phases 1, 3a, 3b.
- `doubleSimOverhead`, `doubleSimOverhead_def`: explicit overhead `21 * C + 56` independent of `n`.
- `DoubleSimAuxState`, `DoubleSimAuxState.equivFin`, `DoubleSimAuxState.card`,
  `DoubleSimAuxState.nontrivial`: auxiliary working states of cardinality `doubleSimOverhead C`.
- `doubleSimStateEquiv`, `doubleSimStateEquiv_def`: computable equivalence
  `Fin (n / 2) ⊕ DoubleSimAuxState C ≃ Fin (n / 2 + doubleSimOverhead C)`.
- `doubleSimTrans`: working-state transition table for `doubleAndSimulateITTM3`.
- `doubleAndSimulateITTM3`: explicit $3$-tape ITTM in `ITTM3 (n / 2 + doubleSimOverhead C)`.
- `unaryTape_succ_mem_doubleAndSimulateITTM3_evalPartFun`: main correctness theorem showing
  `unaryTape (k + 1) ∈ (doubleAndSimulateITTM3 M n).evalPartFun (unaryTape 0)` whenever
  `unaryTape k ∈ M.evalPartFun (unaryTape n)`.
- `div_two_add_doubleSimOverhead_le`, `exists_ittm3_evalPartFun_unaryTape_succ`:
  state-budget corollary for all $n \ge 2 \cdot \mathrm{doubleSimOverhead}(C)$ via `ITTM3.castLE`.
-/

public section

section StateSpace

/-- The $23$ fixed control states independent of both $n$ and $C$: $12$ states for Phase 1 unary
doubling, $2$ states for Phase 3a $\omega$-wipe, and $9$ states for Phase 3b unary unpacking. -/
inductive DoubleSimFixedState : Type
  /-- Phase 1 start: mark wall cell $0$ on input tape and branch on $n / 2 > 0$. -/ | start
  /-- Phase 1 rewind from cell $n / 2 - 1$ back to wall cell $0$. -/ | rewindInit
  /-- Phase 1 remainder: write cell $1$ of output tape iff $n \bmod 2 = 1$. -/ | setRem
  /-- Phase 1 doubling loop test at head $1$ on scratch tape. -/ | dblCheck
  /-- Phase 1 scan right for first blank on scratch tape. -/ | dblScanScr
  /-- Phase 1 erase rightmost mark on scratch tape. -/ | dblEraseScr
  /-- Phase 1 rewind to wall cell $0$ before scanning odd output cells. -/ | dblRew1
  /-- Phase 1 scan odd output cells to find first blank and mark it. -/ | dblScanOdd
  /-- Phase 1 skip over even output cell while scanning odd cells. -/ | dblStepEven
  /-- Phase 1 step across even cell between first and second odd marks. -/ | dblStepWrite
  /-- Phase 1 write second odd output mark and head left. -/ | dblWriteSecond
  /-- Phase 1 rewind to wall cell $0$ before next doubling iteration. -/ | dblRew2
  /-- Phase 3a rewind to cell $0$, set `scr 0 := true` and `out 0 := false`. -/ | rewindToWipe
  /-- Phase 3a $\omega$-sweep clearing `outputTape` rightward forever. -/ | wipeOut
  /-- Phase 3b step from cell $1$ to cell $2$ to check unpack loop. -/ | unpStart
  /-- Phase 3b check `scr 2`: halt if false, else unpack one mark. -/ | unpCheck
  /-- Phase 3b step from odd cell to next even scratch cell. -/ | unpStepOdd
  /-- Phase 3b scan even scratch cells for first blank. -/ | unpScanEven
  /-- Phase 3b step left from odd cell to rightmost marked even cell. -/ | unpBackOdd
  /-- Phase 3b erase rightmost marked even scratch cell. -/ | unpEraseEven
  /-- Phase 3b rewind to wall cell $0$ before appending to output tape. -/ | unpRew1
  /-- Phase 3b scan output tape rightward and append one `true` bit. -/ | unpScanOut
  /-- Phase 3b rewind to wall cell $0$ before next unpack iteration. -/ | unpRew2
  deriving DecidableEq, Repr, Inhabited

namespace DoubleSimFixedState

/-- Explicit computable equivalence between `DoubleSimFixedState` and `Fin 23`. -/
def equivFin : DoubleSimFixedState ≃ Fin 23 where
  toFun
    | .start => ⟨0, by decide⟩ | .rewindInit => ⟨1, by decide⟩ | .setRem => ⟨2, by decide⟩
    | .dblCheck => ⟨3, by decide⟩ | .dblScanScr => ⟨4, by decide⟩ | .dblEraseScr => ⟨5, by decide⟩
    | .dblRew1 => ⟨6, by decide⟩ | .dblScanOdd => ⟨7, by decide⟩ | .dblStepEven => ⟨8, by decide⟩
    | .dblStepWrite => ⟨9, by decide⟩ | .dblWriteSecond => ⟨10, by decide⟩
    | .dblRew2 => ⟨11, by decide⟩ | .rewindToWipe => ⟨12, by decide⟩ | .wipeOut => ⟨13, by decide⟩
    | .unpStart => ⟨14, by decide⟩ | .unpCheck => ⟨15, by decide⟩ | .unpStepOdd => ⟨16, by decide⟩
    | .unpScanEven => ⟨17, by decide⟩ | .unpBackOdd => ⟨18, by decide⟩
    | .unpEraseEven => ⟨19, by decide⟩ | .unpRew1 => ⟨20, by decide⟩
    | .unpScanOut => ⟨21, by decide⟩ | .unpRew2 => ⟨22, by decide⟩
  invFun i :=
    match i.1 with
    | 0 => .start | 1 => .rewindInit | 2 => .setRem | 3 => .dblCheck | 4 => .dblScanScr
    | 5 => .dblEraseScr | 6 => .dblRew1 | 7 => .dblScanOdd | 8 => .dblStepEven
    | 9 => .dblStepWrite | 10 => .dblWriteSecond | 11 => .dblRew2 | 12 => .rewindToWipe
    | 13 => .wipeOut | 14 => .unpStart | 15 => .unpCheck | 16 => .unpStepOdd
    | 17 => .unpScanEven | 18 => .unpBackOdd | 19 => .unpEraseEven | 20 => .unpRew1
    | 21 => .unpScanOut | _ => .unpRew2
  left_inv s := by cases s <;> rfl
  right_inv i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
    | 20 | 21 | 22 => rfl
    | k + 23 => omega

/-- Finite enumeration of `DoubleSimFixedState`. -/
instance instFintype : Fintype DoubleSimFixedState := Fintype.ofEquiv (Fin 23) equivFin.symm

/-- There are exactly $23$ fixed control states in `DoubleSimFixedState`. -/
@[simp] theorem card : Fintype.card DoubleSimFixedState = 23 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

/-- `DoubleSimFixedState` is nontrivial since `start` and `wipeOut` are distinct. -/
theorem nontrivial : Nontrivial DoubleSimFixedState := ⟨⟨.start, .wipeOut, nofun⟩⟩

end DoubleSimFixedState

/-- Fixed working-state overhead $21 C + 56$ of `doubleAndSimulateITTM3`, independent of $n$. -/
@[expose] def doubleSimOverhead (C : ℕ) : ℕ := 21 * C + 56

/-- Definitional equality for `doubleSimOverhead`. -/
lemma doubleSimOverhead_def (C : ℕ) : doubleSimOverhead C = 21 * C + 56 := rfl

/-- Auxiliary working states of `doubleAndSimulateITTM3` outside `Fin (n / 2)`. -/
inductive DoubleSimAuxState (C : ℕ) : Type
  /-- One of the $23$ fixed control states shared across Phases 1, 3a, and 3b. -/
  | fixed : DoubleSimFixedState → DoubleSimAuxState C
  /-- Start of a $5$-micro-step cycle simulating active state `q` at head `2 * h + 1`. -/
  | ready : ITTMActiveState C → DoubleSimAuxState C
  /-- Micro-step 1: read encoded input and scratch bits at `2 * h + 1`. -/
  | readA : ITTMActiveState C → DoubleSimAuxState C
  /-- Micro-step 2: read encoded output bit at `2 * h + 2`, buffering input and scratch bits. -/
  | readB : ITTMActiveState C → Bool → Bool → DoubleSimAuxState C
  /-- Micro-step 3: write updated input/scratch bits at `2 * h + 1` and branch on next state. -/
  | writeA : ITTMState C → Bool → Bool → HeadDir → DoubleSimAuxState C
  /-- Micro-step 4: finish moving head by `2` cells (clamping at wall $0$) into `ready q'`. -/
  | move : HeadDir → ITTMActiveState C → DoubleSimAuxState C
  deriving DecidableEq, Repr

namespace DoubleSimAuxState

/-- Canonical `Inhabited` instance on `DoubleSimAuxState C`. -/
instance instInhabited {C : ℕ} : Inhabited (DoubleSimAuxState C) := ⟨.fixed .start⟩

/-- Explicit computable equivalence `DoubleSimAuxState C ≃ Fin (doubleSimOverhead C)`. -/
def equivFin (C : ℕ) : DoubleSimAuxState C ≃ Fin (doubleSimOverhead C) :=
  let eBool : Bool ≃ Fin 2 :=
    ⟨fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩, fun i ↦ decide (i.1 = 1),
     fun b ↦ by cases b <;> rfl,
     fun i ↦ by rcases i with ⟨_ | _ | k, hi⟩ <;> [rfl; rfl; omega]⟩
  let eDir : HeadDir ≃ Fin 3 :=
    ⟨fun | .left => ⟨0, by decide⟩ | .stay => ⟨1, by decide⟩ | .right => ⟨2, by decide⟩,
     fun i ↦ match i.1 with | 0 => .left | 1 => .stay | _ => .right,
     fun d ↦ by cases d <;> rfl,
     fun i ↦ by rcases i with ⟨_ | _ | _ | k, hi⟩ <;> [rfl; rfl; rfl; omega]⟩
  let eAct : ITTMActiveState C ≃ Fin (C + 1) :=
    ⟨fun | .limit => ⟨C, Nat.lt_succ_self C⟩ | .work i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
     fun i ↦ if h : i.1 < C then .work ⟨i.1, h⟩ else .limit,
     fun q ↦ by cases q with | limit => simp | work i => simp [i.2],
     fun i ↦ by by_cases h : i.1 < C; · simp [h]
                · ext; simp [h]; omega⟩
  let eSt : ITTMState C ≃ Fin (C + 2) :=
    ⟨fun | .halt => ⟨C, by omega⟩ | .limit => ⟨C + 1, by omega⟩ | .work i => ⟨i.1, by omega⟩,
     fun i ↦ if h : i.1 < C then .work ⟨i.1, h⟩ else if i.1 = C then .halt else .limit,
     fun q ↦ by cases q with | halt => simp | limit => simp | work i => simp [i.2],
     fun i ↦ by
       by_cases h : i.1 < C
       · simp [h]
       · by_cases hc : i.1 = C
         · ext; simp [hc]
         · ext; simp [h, hc]; omega⟩
  let eSum : DoubleSimAuxState C ≃
      DoubleSimFixedState ⊕ (ITTMActiveState C ⊕ (ITTMActiveState C ⊕
        (((Bool × Bool) × ITTMActiveState C) ⊕
          ((((Bool × Bool) × HeadDir) × ITTMState C) ⊕ (HeadDir × ITTMActiveState C))))) :=
    ⟨fun
      | .fixed f => Sum.inl f | .ready q => Sum.inr (Sum.inl q)
      | .readA q => Sum.inr (Sum.inr (Sum.inl q))
      | .readB q b₁ b₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inl ((b₁, b₂), q))))
      | .writeA q b₁ b₂ d => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (((b₁, b₂), d), q)))))
      | .move d q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, q))))),
     fun
      | Sum.inl f => .fixed f | Sum.inr (Sum.inl q) => .ready q
      | Sum.inr (Sum.inr (Sum.inl q)) => .readA q
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ((b₁, b₂), q)))) => .readB q b₁ b₂
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (((b₁, b₂), d), q))))) => .writeA q b₁ b₂ d
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, q))))) => .move d q,
     fun s ↦ by cases s <;> rfl,
     fun s ↦ by rcases s with f | q | q | ⟨⟨b₁, b₂⟩, q⟩ | ⟨⟨⟨b₁, b₂⟩, d⟩, q⟩ | ⟨d, q⟩ <;> rfl⟩
  let eBB : Bool × Bool ≃ Fin (2 * 2) := (Equiv.prodCongr eBool eBool).trans finProdFinEquiv
  let eReadB := (Equiv.prodCongr eBB eAct).trans finProdFinEquiv
  let eWriteA := (Equiv.prodCongr ((Equiv.prodCongr eBB eDir).trans finProdFinEquiv) eSt).trans
    finProdFinEquiv
  let eMove := (Equiv.prodCongr eDir eAct).trans finProdFinEquiv
  let e5 := (Equiv.sumCongr eWriteA eMove).trans finSumFinEquiv
  let e4 := (Equiv.sumCongr eReadB e5).trans finSumFinEquiv
  let e3 := (Equiv.sumCongr eAct e4).trans finSumFinEquiv
  let e2 := (Equiv.sumCongr eAct e3).trans finSumFinEquiv
  let e1 := (Equiv.sumCongr DoubleSimFixedState.equivFin e2).trans finSumFinEquiv
  (eSum.trans e1).trans (finCongr (by rw [doubleSimOverhead_def]; omega))

/-- Finite enumeration of `DoubleSimAuxState C`. -/
instance instFintype {C : ℕ} : Fintype (DoubleSimAuxState C) :=
  Fintype.ofEquiv (Fin (doubleSimOverhead C)) (equivFin C).symm

/-- `DoubleSimAuxState C` has cardinality `doubleSimOverhead C`. -/
@[simp] theorem card (C : ℕ) : Fintype.card (DoubleSimAuxState C) = doubleSimOverhead C := by
  rw [Fintype.card_congr (equivFin C), Fintype.card_fin]

/-- For every $C \in \mathbb{N}$, `DoubleSimAuxState C` is nontrivial. -/
theorem nontrivial (C : ℕ) : Nontrivial (DoubleSimAuxState C) :=
  ⟨⟨.fixed .start, .fixed .wipeOut, nofun⟩⟩

end DoubleSimAuxState

/-- Computable equivalence `Fin (n / 2) ⊕ DoubleSimAuxState C ≃ Fin (n / 2 + doubleSimOverhead C)`.
-/
@[expose] def doubleSimStateEquiv (C n : ℕ) :
    Fin (n / 2) ⊕ DoubleSimAuxState C ≃ Fin (n / 2 + doubleSimOverhead C) :=
  (Equiv.sumCongr (Equiv.refl _) (DoubleSimAuxState.equivFin C)).trans finSumFinEquiv

/-- Definitional equality for `doubleSimStateEquiv`. -/
lemma doubleSimStateEquiv_def (C n : ℕ) :
    doubleSimStateEquiv C n =
      (Equiv.sumCongr (Equiv.refl _) (DoubleSimAuxState.equivFin C)).trans finSumFinEquiv := rfl

end StateSpace

section MachineDefinition

/-- Working-state transition table for `doubleAndSimulateITTM3 M n`, indexed directly by
`Fin (n / 2) ⊕ DoubleSimAuxState C` prior to transport along `doubleSimStateEquiv C n`. -/
def doubleSimTrans {C : ℕ} (M : ITTM3 C) (n : ℕ) (s : Fin (n / 2) ⊕ DoubleSimAuxState C)
    (bIn bScr bOut : Bool) :
    ITTMState (n / 2 + doubleSimOverhead C) × (Bool × Bool × Bool) × HeadDir :=
  let stQ (j : Fin (n / 2)) := ITTMState.work (doubleSimStateEquiv C n (Sum.inl j))
  let stA (a : DoubleSimAuxState C) := ITTMState.work (doubleSimStateEquiv C n (Sum.inr a))
  let stF (f : DoubleSimFixedState) := stA (.fixed f)
  match s with
  | Sum.inl j =>
    if hj : j.1 + 1 < n / 2 then (stQ ⟨j.1 + 1, hj⟩, (bIn, true, bOut), .right)
    else (stF .rewindInit, (bIn, true, bOut), .left)
  | Sum.inr (.fixed .start) =>
    if hq : 0 < n / 2 then (stQ ⟨0, hq⟩, (true, bScr, bOut), .right)
    else (stF .setRem, (true, bScr, bOut), .right)
  | Sum.inr (.fixed .rewindInit) =>
    if bIn then (stF .setRem, (bIn, bScr, bOut), .right)
    else (stF .rewindInit, (bIn, bScr, bOut), .left)
  | Sum.inr (.fixed .setRem) =>
    if n % 2 = 1 then (stF .dblCheck, (bIn, bScr, true), .stay)
    else (stF .dblCheck, (bIn, bScr, bOut), .stay)
  | Sum.inr (.fixed .dblCheck) =>
    if bScr then (stF .dblScanScr, (bIn, bScr, bOut), .right)
    else (match M.initState with
      | .halt => stF .rewindToWipe
      | .limit => stA (.ready .limit)
      | .work i => stA (.ready (.work i)), (bIn, bScr, bOut), .stay)
  | Sum.inr (.fixed .dblScanScr) =>
    if bScr then (stF .dblScanScr, (bIn, bScr, bOut), .right)
    else (stF .dblEraseScr, (bIn, bScr, bOut), .left)
  | Sum.inr (.fixed .dblEraseScr) => (stF .dblRew1, (bIn, false, bOut), .left)
  | Sum.inr (.fixed .dblRew1) =>
    if bIn then (stF .dblScanOdd, (bIn, bScr, bOut), .right)
    else (stF .dblRew1, (bIn, bScr, bOut), .left)
  | Sum.inr (.fixed .dblScanOdd) =>
    if bOut then (stF .dblStepEven, (bIn, bScr, bOut), .right)
    else (stF .dblStepWrite, (bIn, bScr, true), .right)
  | Sum.inr (.fixed .dblStepEven) => (stF .dblScanOdd, (bIn, bScr, bOut), .right)
  | Sum.inr (.fixed .dblStepWrite) => (stF .dblWriteSecond, (bIn, bScr, bOut), .right)
  | Sum.inr (.fixed .dblWriteSecond) => (stF .dblRew2, (bIn, bScr, true), .left)
  | Sum.inr (.fixed .dblRew2) =>
    if bIn then (stF .dblCheck, (bIn, bScr, bOut), .right)
    else (stF .dblRew2, (bIn, bScr, bOut), .left)
  | Sum.inr (.fixed .rewindToWipe) =>
    if bIn then (stF .wipeOut, (true, true, false), .right)
    else (stF .rewindToWipe, (bIn, bScr, bOut), .left)
  | Sum.inr (.fixed .wipeOut) => (stF .wipeOut, (bIn, bScr, false), .right)
  | Sum.inr (.fixed .unpStart) => (stF .unpCheck, (bIn, bScr, bOut), .right)
  | Sum.inr (.fixed .unpCheck) =>
    if bScr then (stF .unpStepOdd, (bIn, bScr, bOut), .right)
    else (.halt, (bIn, bScr, bOut), .stay)
  | Sum.inr (.fixed .unpStepOdd) => (stF .unpScanEven, (bIn, bScr, bOut), .right)
  | Sum.inr (.fixed .unpScanEven) =>
    if bScr then (stF .unpStepOdd, (bIn, bScr, bOut), .right)
    else (stF .unpBackOdd, (bIn, bScr, bOut), .left)
  | Sum.inr (.fixed .unpBackOdd) => (stF .unpEraseEven, (bIn, bScr, bOut), .left)
  | Sum.inr (.fixed .unpEraseEven) => (stF .unpRew1, (bIn, false, bOut), .left)
  | Sum.inr (.fixed .unpRew1) =>
    if bIn then (stF .unpScanOut, (bIn, bScr, bOut), .right)
    else (stF .unpRew1, (bIn, bScr, bOut), .left)
  | Sum.inr (.fixed .unpScanOut) =>
    if bOut then (stF .unpScanOut, (bIn, bScr, bOut), .right)
    else (stF .unpRew2, (bIn, bScr, true), .left)
  | Sum.inr (.fixed .unpRew2) =>
    if bIn then (stF .unpStart, (bIn, bScr, bOut), .right)
    else (stF .unpRew2, (bIn, bScr, bOut), .left)
  | Sum.inr (.ready qa) => (stA (.readA qa), (bIn, bScr, bOut), .stay)
  | Sum.inr (.readA qa) => (stA (.readB qa bOut bScr), (bIn, bScr, bOut), .right)
  | Sum.inr (.readB qa mIn mScr) =>
    let res := M.trans qa mIn mScr bScr
    (stA (.writeA res.1 res.2.1.1 res.2.1.2.1 res.2.2), (bIn, res.2.1.2.2, bOut), .left)
  | Sum.inr (.writeA q' wi ws d) =>
    match q' with
    | .halt => (stF .rewindToWipe, (bIn, ws, wi), .stay)
    | .limit => (stA (.move d .limit), (bIn, ws, wi), d)
    | .work i => (stA (.move d (.work i)), (bIn, ws, wi), d)
  | Sum.inr (.move d qa') =>
    let dir : HeadDir := match d with
      | .right => .right | .stay => .stay | .left => if bIn then .right else .left
    (stA (.ready qa'), (bIn, bScr, bOut), dir)

/-- Explicit $3$-tape ITTM in `ITTM3 (n / 2 + doubleSimOverhead C)` that prepares `unaryTape n` on
the odd output track from `unaryTape 0`, simulates `M` on `unaryTape n` via $5$-micro-step ordinal
simulation, wipes the output tape in $\omega$ steps, and unpacks `M`'s unary output plus $1$. -/
@[expose] def doubleAndSimulateITTM3 {C : ℕ} (M : ITTM3 C) (n : ℕ) :
    ITTM3 (n / 2 + doubleSimOverhead C) where
  initState := .work (doubleSimStateEquiv C n (Sum.inr (.fixed .start)))
  trans q bIn bScr bOut :=
    match q with
    | .limit =>
      if bScr then
        (.work (doubleSimStateEquiv C n (Sum.inr (.fixed .unpStart))), (bIn, true, true), .right)
      else
        (.work (doubleSimStateEquiv C n (Sum.inr (.readA .limit))), (bIn, bScr, bOut), .right)
    | .work i => doubleSimTrans M n ((doubleSimStateEquiv C n).symm i) bIn bScr bOut

/-- Definitional equality for `doubleAndSimulateITTM3`. -/
lemma doubleAndSimulateITTM3_def {C : ℕ} (M : ITTM3 C) (n : ℕ) :
    doubleAndSimulateITTM3 M n =
      { initState := .work (doubleSimStateEquiv C n (Sum.inr (.fixed .start)))
        trans := fun q bIn bScr bOut ↦
          match q with
          | .limit =>
            if bScr then
              (.work (doubleSimStateEquiv C n (Sum.inr (.fixed .unpStart))),
                (bIn, true, true), .right)
            else
              (.work (doubleSimStateEquiv C n (Sum.inr (.readA .limit))),
                (bIn, bScr, bOut), .right)
          | .work i => doubleSimTrans M n ((doubleSimStateEquiv C n).symm i) bIn bScr bOut } :=
  rfl

/-- The initial state of `doubleAndSimulateITTM3 M n` is `DoubleSimFixedState.start`. -/
@[simp, grind =] lemma doubleAndSimulateITTM3_initState {C : ℕ} (M : ITTM3 C) (n : ℕ) :
    (doubleAndSimulateITTM3 M n).initState =
      .work (doubleSimStateEquiv C n (Sum.inr (.fixed .start))) := rfl

/-- Limit-state transition of `doubleAndSimulateITTM3 M n`. -/
@[simp, grind =] lemma doubleAndSimulateITTM3_trans_limit {C : ℕ} (M : ITTM3 C) (n : ℕ)
    (bIn bScr bOut : Bool) :
    (doubleAndSimulateITTM3 M n).trans .limit bIn bScr bOut =
      if bScr then
        (.work (doubleSimStateEquiv C n (Sum.inr (.fixed .unpStart))), (bIn, true, true), .right)
      else
        (.work (doubleSimStateEquiv C n (Sum.inr (.readA .limit))), (bIn, bScr, bOut), .right) :=
  rfl

/-- Working-state transition of `doubleAndSimulateITTM3 M n`. -/
@[simp] lemma doubleAndSimulateITTM3_trans_work {C : ℕ} (M : ITTM3 C) (n : ℕ)
    (i : Fin (n / 2 + doubleSimOverhead C)) (bIn bScr bOut : Bool) :
    (doubleAndSimulateITTM3 M n).trans (.work i) bIn bScr bOut =
      doubleSimTrans M n ((doubleSimStateEquiv C n).symm i) bIn bScr bOut := rfl

end MachineDefinition

section TapeEncodingsAndHelpers

private abbrev stWork {C n : ℕ} (s : Fin (n / 2) ⊕ DoubleSimAuxState C) :
    ITTMState (n / 2 + doubleSimOverhead C) := .work (doubleSimStateEquiv C n s)

private abbrev stQ {C n : ℕ} (j : Fin (n / 2)) := @stWork C n (Sum.inl j)

private abbrev stAux {C n : ℕ} (a : DoubleSimAuxState C) := @stWork C n (Sum.inr a)

private abbrev stFix {C n : ℕ} (f : DoubleSimFixedState) := @stAux C n (.fixed f)

private def wallTape : ℕ → Bool := fun p ↦ decide (p = 0)

private def scrPrefixTape (m : ℕ) : ℕ → Bool := fun p ↦ decide (1 ≤ p ∧ p ≤ m)

private def oddUnaryTape (a : ℕ) : ℕ → Bool := fun p ↦ decide (p % 2 = 1 ∧ p / 2 < a)

private def encScratchTape (scrT outT : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | p + 1 => if p % 2 = 0 then scrT (p / 2) else outT (p / 2)

private def encOutputTape (inT : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | p + 1 => if p % 2 = 0 then inT (p / 2) else false

private lemma update_blank_zero_true : Function.update (unaryTape 0) 0 true = wallTape := by
  ext p; cases p <;> simp [wallTape]

private lemma scrPrefixTape_zero : scrPrefixTape 0 = unaryTape 0 := by
  ext p; simp [scrPrefixTape]; omega

private lemma update_scrPrefixTape_true (m : ℕ) :
    Function.update (scrPrefixTape m) (m + 1) true = scrPrefixTape (m + 1) := by
  ext p; rcases eq_or_ne p (m + 1) with rfl | hne
  · simp [scrPrefixTape]
  · rw [Function.update_of_ne hne, scrPrefixTape, scrPrefixTape, decide_eq_decide]; omega

private lemma update_scrPrefixTape_false (m : ℕ) :
    Function.update (scrPrefixTape (m + 1)) (m + 1) false = scrPrefixTape m := by
  ext p; rcases eq_or_ne p (m + 1) with rfl | hne
  · simp [scrPrefixTape]
  · rw [Function.update_of_ne hne, scrPrefixTape, scrPrefixTape, decide_eq_decide]; omega

private lemma oddUnaryTape_zero : oddUnaryTape 0 = unaryTape 0 := by ext p; simp [oddUnaryTape]

private lemma oddUnaryTape_odd (a i : ℕ) : oddUnaryTape a (2 * i + 1) = decide (i < a) := by
  simp [oddUnaryTape, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]

private lemma update_oddUnaryTape_true (a : ℕ) :
    Function.update (oddUnaryTape a) (2 * a + 1) true = oddUnaryTape (a + 1) := by
  ext p; rcases eq_or_ne p (2 * a + 1) with rfl | hne
  · simp [oddUnaryTape_odd]
  · rw [Function.update_of_ne hne, oddUnaryTape, oddUnaryTape, decide_eq_decide]; omega

private lemma encScratchTape_odd (scrT outT : ℕ → Bool) (i : ℕ) :
    encScratchTape scrT outT (2 * i + 1) = scrT i := by
  dsimp [encScratchTape]; simp [show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega]

private lemma encScratchTape_even (scrT outT : ℕ → Bool) (i : ℕ) :
    encScratchTape scrT outT (2 * i + 2) = outT i := by
  dsimp [encScratchTape]; simp [show (2 * i + 1) / 2 = i by omega]

private lemma encScratchTape_blank :
    encScratchTape (unaryTape 0) (unaryTape 0) = unaryTape 0 := by
  ext p
  cases p with
  | zero => rfl
  | succ k => by_cases hk : k % 2 = 0 <;> simp [encScratchTape, hk]

private lemma update_encScratchTape_odd (scrT outT : ℕ → Bool) (h : ℕ) (b : Bool) :
    Function.update (encScratchTape scrT outT) (2 * h + 1) b =
      encScratchTape (Function.update scrT h b) outT := by
  ext p; cases p with | zero => simp [encScratchTape] | succ k =>
    by_cases heq : k + 1 = 2 * h + 1
    · have hk : k = 2 * h := by omega
      subst hk; rw [Function.update_self, encScratchTape_odd, Function.update_self]
    · rw [Function.update_of_ne heq]
      by_cases hp : k % 2 = 0
      · simp [encScratchTape, hp, Function.update_of_ne (show k / 2 ≠ h by omega)]
      · simp [encScratchTape, hp]

private lemma update_encScratchTape_even (scrT outT : ℕ → Bool) (h : ℕ) (b : Bool) :
    Function.update (encScratchTape scrT outT) (2 * h + 2) b =
      encScratchTape scrT (Function.update outT h b) := by
  ext p; cases p with | zero => simp [encScratchTape] | succ k =>
    by_cases heq : k + 1 = 2 * h + 2
    · have hk : k = 2 * h + 1 := by omega
      subst hk; rw [Function.update_self, encScratchTape_even, Function.update_self]
    · rw [Function.update_of_ne heq]
      by_cases hp : k % 2 = 0
      · simp [encScratchTape, hp]
      · simp [encScratchTape, hp, Function.update_of_ne (show k / 2 ≠ h by omega)]

private lemma encOutputTape_odd (inT : ℕ → Bool) (i : ℕ) :
    encOutputTape inT (2 * i + 1) = inT i := by
  dsimp [encOutputTape]; simp [show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega]

private lemma encOutputTape_unary (a : ℕ) : encOutputTape (unaryTape a) = oddUnaryTape a := by
  ext p; cases p with | zero => simp [encOutputTape, oddUnaryTape] | succ k =>
    by_cases hp : k % 2 = 0
    · simp [encOutputTape, oddUnaryTape, hp, show (k + 1) % 2 = 1 by omega,
        show (k + 1) / 2 = k / 2 by omega]
    · simp [encOutputTape, oddUnaryTape, hp, show (k + 1) % 2 ≠ 1 by omega]

private lemma update_encOutputTape_odd (inT : ℕ → Bool) (h : ℕ) (b : Bool) :
    Function.update (encOutputTape inT) (2 * h + 1) b =
      encOutputTape (Function.update inT h b) := by
  ext p; cases p with | zero => simp [encOutputTape] | succ k =>
    by_cases heq : k + 1 = 2 * h + 1
    · have hk : k = 2 * h := by omega
      subst hk; rw [Function.update_self, encOutputTape_odd, Function.update_self]
    · rw [Function.update_of_ne heq]
      by_cases hp : k % 2 = 0
      · simp [encOutputTape, hp, Function.update_of_ne (show k / 2 ≠ h by omega)]
      · simp [encOutputTape, hp]

end TapeEncodingsAndHelpers

section OrdinalAndRunHelpers

private lemma exists_nat_lt_of_lt_natCast {k : ℕ} {β : Ordinal.{0}}
    (hβ : β < (k : Ordinal.{0})) : ∃ j < k, β = (j : Ordinal.{0}) := by
  obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 k))
  exact ⟨j, Nat.cast_lt.1 hβ, rfl⟩

private lemma evalConfig_add_natCast {m : ℕ} (N : ITTM3 m) (input : ℕ → Bool)
    (α : Ordinal.{0}) (k : ℕ) :
    N.evalConfig input (α + (k : Ordinal.{0})) = (N.step^[k]) (N.evalConfig input α) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, N.evalConfig_add_one, ih,
      Function.iterate_succ_apply']

private def NonHaltRun {m : ℕ} (N : ITTM3 m) (c c' : ITTM3Config (ITTMState m)) (t : ℕ) : Prop :=
  (N.step^[t]) c = c' ∧ ∀ j < t, ((N.step^[j]) c).state ≠ .halt

private lemma NonHaltRun.refl {m : ℕ} (N : ITTM3 m) (c : ITTM3Config (ITTMState m)) :
    NonHaltRun N c c 0 := ⟨rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩

private lemma NonHaltRun.single {m : ℕ} {N : ITTM3 m} {c c' : ITTM3Config (ITTMState m)}
    (hc : c.state ≠ .halt) (hs : N.step c = c') : NonHaltRun N c c' 1 := by
  refine ⟨by simpa using hs, fun j hj ↦ ?_⟩
  have : j = 0 := by omega
  subst this; exact hc

private lemma NonHaltRun.trans {m : ℕ} {N : ITTM3 m} {c₁ c₂ c₃ : ITTM3Config (ITTMState m)}
    {t₁ t₂ : ℕ} (h₁ : NonHaltRun N c₁ c₂ t₁) (h₂ : NonHaltRun N c₂ c₃ t₂) :
    NonHaltRun N c₁ c₃ (t₁ + t₂) := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h₁.1, h₂.1], fun j hj ↦ ?_⟩
  by_cases hlt : j < t₁
  · exact h₁.2 j hlt
  · rw [show j = (j - t₁) + t₁ by omega, Function.iterate_add_apply, h₁.1]
    exact h₂.2 (j - t₁) (by omega)

private lemma NonHaltRun.evalConfig_add {m : ℕ} {N : ITTM3 m} {input : ℕ → Bool}
    {α : Ordinal.{0}} {c c' : ITTM3Config (ITTMState m)} {t : ℕ}
    (hα : N.evalConfig input α = c) (hrun : NonHaltRun N c c' t) :
    N.evalConfig input (α + (t : Ordinal.{0})) = c' ∧
      ∀ β, α ≤ β → β < α + (t : Ordinal.{0}) → (N.evalConfig input β).state ≠ .halt := by
  refine ⟨by rw [evalConfig_add_natCast, hα, hrun.1], fun β hle hlt ↦ ?_⟩
  obtain ⟨j, hjt, hj⟩ := exists_nat_lt_of_lt_natCast ((Ordinal.sub_lt_of_le hle).2 hlt)
  rw [show β = α + (j : Ordinal.{0}) by rw [← hj, Ordinal.add_sub_cancel_of_le hle],
    evalConfig_add_natCast, hα]
  exact hrun.2 j hjt

private lemma step_work_sim {C : ℕ} (M : ITTM3 C) (n : ℕ)
    (s : Fin (n / 2) ⊕ DoubleSimAuxState C) (h : ℕ) (inT scrT outT : ℕ → Bool) :
    (doubleAndSimulateITTM3 M n).step ⟨stWork s, h, inT, scrT, outT⟩ =
      ⟨(doubleSimTrans M n s (inT h) (scrT h) (outT h)).1,
        (doubleSimTrans M n s (inT h) (scrT h) (outT h)).2.2.move h,
        Function.update inT h (doubleSimTrans M n s (inT h) (scrT h) (outT h)).2.1.1,
        Function.update scrT h (doubleSimTrans M n s (inT h) (scrT h) (outT h)).2.1.2.1,
        Function.update outT h (doubleSimTrans M n s (inT h) (scrT h) (outT h)).2.1.2.2⟩ := by
  rw [ITTM3.step_work, doubleAndSimulateITTM3_trans_work, Equiv.symm_apply_apply]

private lemma run_work {C : ℕ} (M : ITTM3 C) (n : ℕ) {s : Fin (n / 2) ⊕ DoubleSimAuxState C}
    (q' : ITTMState (n / 2 + doubleSimOverhead C)) {h h' : ℕ}
    {inT scrT outT inT' scrT' outT' : ℕ → Bool} (wi ws wo : Bool) (d : HeadDir)
    (ht : doubleSimTrans M n s (inT h) (scrT h) (outT h) = (q', (wi, ws, wo), d))
    (hd : d.move h = h') (hi : Function.update inT h wi = inT')
    (hs : Function.update scrT h ws = scrT') (ho : Function.update outT h wo = outT') :
    NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stWork s, h, inT, scrT, outT⟩ ⟨q', h', inT', scrT', outT'⟩ 1 := by
  refine NonHaltRun.single (by nofun) ?_
  rw [step_work_sim, ht]; dsimp only; rw [hd, hi, hs, ho]

private lemma run_echo {C : ℕ} (M : ITTM3 C) (n : ℕ) {s : Fin (n / 2) ⊕ DoubleSimAuxState C}
    (q' : ITTMState (n / 2 + doubleSimOverhead C)) {h h' : ℕ} {inT scrT outT : ℕ → Bool}
    (d : HeadDir)
    (ht : doubleSimTrans M n s (inT h) (scrT h) (outT h) = (q', (inT h, scrT h, outT h), d))
    (hd : d.move h = h') :
    NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stWork s, h, inT, scrT, outT⟩ ⟨q', h', inT, scrT, outT⟩ 1 :=
  run_work M n q' (inT h) (scrT h) (outT h) d ht hd
    (Function.update_eq_self _ _) (Function.update_eq_self _ _) (Function.update_eq_self _ _)

private lemma rewind_run {C : ℕ} (M : ITTM3 C) (n : ℕ)
    (s : DoubleSimFixedState) (next : ITTMState (n / 2 + doubleSimOverhead C))
    (hT : ∀ bS bO, doubleSimTrans M n (Sum.inr (.fixed s)) true bS bO =
      (next, (true, bS, bO), .right))
    (hF : ∀ bS bO, doubleSimTrans M n (Sum.inr (.fixed s)) false bS bO =
      (stFix s, (false, bS, bO), .left))
    (p : ℕ) (scrT outT : ℕ → Bool) :
    NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix s, p, wallTape, scrT, outT⟩ ⟨next, 1, wallTape, scrT, outT⟩ (p + 1) := by
  induction p with
  | zero => exact run_echo M n next .right (by rw [show wallTape 0 = true from rfl, hT]) rfl
  | succ p ih =>
    have h1 := run_echo M n (s := Sum.inr (.fixed s)) (stFix s) (h := p + 1) (h' := p)
      (inT := wallTape) (scrT := scrT) (outT := outT) .left
      (by rw [show wallTape (p + 1) = false from rfl, hF]) rfl
    simpa [Nat.add_comm] using h1.trans ih

private lemma zero_lt_five_ord : (0 : Ordinal.{0}) < 5 := by exact_mod_cast (by decide : 0 < 5)

private lemma bool_limsup_scale_five (t₀ : Ordinal.{0}) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (f g : Ordinal.{0} → Bool)
    (h0 : ∀ β < lam, g (t₀ + 5 * β) = f β)
    (hmid : ∀ β < lam, ∀ j : ℕ, j < 5 →
      g (t₀ + 5 * β + (j : Ordinal.{0})) = f β ∨
      g (t₀ + 5 * β + (j : Ordinal.{0})) = f (β + 1)) :
    Filter.limsup (fun α : Set.Iio (t₀ + 5 * lam) ↦ g α.1) Filter.atTop =
      Filter.limsup (fun β : Set.Iio lam ↦ f β.1) Filter.atTop := by
  have h5lam : Order.IsSuccLimit (5 * lam) := Ordinal.isSuccLimit_mul_right zero_lt_five_ord hlam
  rw [bool_limsup_atTop_ordinal_add t₀ h5lam g]
  have : Nonempty (Set.Iio lam) := ⟨⟨0, hlam.bot_lt⟩⟩
  have : Nonempty (Set.Iio (5 * lam)) := ⟨⟨0, h5lam.bot_lt⟩⟩
  apply Bool.eq_iff_iff.mpr
  rw [bool_limsup_atTop_eq_true_iff, bool_limsup_atTop_eq_true_iff]
  simp only [Subtype.forall, Subtype.exists, Set.mem_Iio, Subtype.mk_le_mk]
  constructor
  · intro h β hβ
    obtain ⟨η, hηlt, hηge, hgη⟩ :=
      h (5 * β) ((Ordinal.isNormal_mul_right zero_lt_five_ord).strictMono hβ)
    obtain ⟨q, hqlam, r, hr5, rfl⟩ := Ordinal.lt_mul_iff.mp hηlt
    obtain ⟨j, hj5, rfl⟩ := exists_nat_lt_of_lt_natCast (k := 5) (by simpa using hr5)
    have hβq : β ≤ q := by
      by_contra hnot
      have hlt1 : 5 * q + (j : Ordinal.{0}) < 5 * (q + 1) := by
        rw [mul_add_one]; exact (add_lt_add_iff_left (5 * q)).2 (by exact_mod_cast hj5)
      exact not_lt_of_ge hηge (hlt1.trans_le
        ((Ordinal.isNormal_mul_right zero_lt_five_ord).monotone
          (Order.add_one_le_of_lt (lt_of_not_ge hnot))))
    rw [← add_assoc] at hgη
    rcases hmid q hqlam j hj5 with hfq | hfqs
    · exact ⟨q, hqlam, hβq, by rw [← hfq, hgη]⟩
    · exact ⟨q + 1, hlam.succ_lt hqlam, hβq.trans (Order.le_succ q), by rw [← hfqs, hgη]⟩
  · intro h η hη
    obtain ⟨q, hqlam, r, hr5, rfl⟩ := Ordinal.lt_mul_iff.mp hη
    obtain ⟨a, halam, hqa, hfa⟩ := h (q + 1) (hlam.succ_lt hqlam)
    have hle1 : 5 * q + r < 5 * (q + 1) := by
      rw [mul_add_one]; exact (add_lt_add_iff_left (5 * q)).2 hr5
    exact ⟨5 * a, (Ordinal.isNormal_mul_right zero_lt_five_ord).strictMono halam,
      (hle1.trans_le ((Ordinal.isNormal_mul_right zero_lt_five_ord).monotone hqa)).le,
      by rw [h0 a halam, hfa]⟩

private lemma bool_limsup_const_of_isSuccLimit {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (b : Bool) (g : Ordinal.{0} → Bool) (h : ∀ β < α, g β = b) :
    Filter.limsup (fun β : Set.Iio α ↦ g β.1) Filter.atTop = b := by
  have : Nonempty (Set.Iio α) := ⟨⟨0, hα.bot_lt⟩⟩
  exact bool_limsup_eq_of_eventually_eq (Filter.Eventually.of_forall fun β ↦ h β.1 β.2)

private lemma bool_limsup_scale_five_const (t₀ : Ordinal.{0}) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (b : Bool) (g : Ordinal.{0} → Bool)
    (h0 : ∀ β < lam, g (t₀ + 5 * β) = b)
    (hmid : ∀ β < lam, ∀ j : ℕ, j < 5 → g (t₀ + 5 * β + (j : Ordinal.{0})) = b) :
    Filter.limsup (fun α : Set.Iio (t₀ + 5 * lam) ↦ g α.1) Filter.atTop = b := by
  rw [bool_limsup_scale_five t₀ hlam (fun _ ↦ b) g h0 (fun β hβ j hj ↦ Or.inl (hmid β hβ j hj))]
  exact bool_limsup_const_of_isSuccLimit hlam b (fun _ ↦ b) (fun _ _ ↦ rfl)

end OrdinalAndRunHelpers

section Phase1Doubling

private lemma writeQ_run {C : ℕ} (M : ITTM3 C) (n : ℕ) :
    ∀ k : ℕ, (hk : k < n / 2) →
      ∃ t : ℕ, NonHaltRun (doubleAndSimulateITTM3 M n)
        ⟨stQ ⟨k, hk⟩, k + 1, wallTape, scrPrefixTape k, unaryTape 0⟩
        ⟨stFix .rewindInit, n / 2 - 1, wallTape, scrPrefixTape (n / 2), unaryTape 0⟩ t := by
  intro k hk; induction d : n / 2 - 1 - k generalizing k with
  | zero =>
    have hkeq : k + 1 = n / 2 := by omega
    exact ⟨1, run_work M n (stFix .rewindInit) (wallTape (k + 1)) true (unaryTape 0 (k + 1)) .left
      (by simp [doubleSimTrans, show ¬ (k + 1 < n / 2) by omega])
      (by simp [HeadDir.move_left]; omega)
      (Function.update_eq_self _ _) (by rw [update_scrPrefixTape_true, hkeq])
      (Function.update_eq_self _ _)⟩
  | succ d ih =>
    have hlt : k + 1 < n / 2 := by omega
    have h1 : NonHaltRun (doubleAndSimulateITTM3 M n)
        ⟨stQ ⟨k, hk⟩, k + 1, wallTape, scrPrefixTape k, unaryTape 0⟩
        ⟨stQ ⟨k + 1, hlt⟩, k + 2, wallTape, scrPrefixTape (k + 1), unaryTape 0⟩ 1 :=
      run_work M n (stQ ⟨k + 1, hlt⟩) (wallTape (k + 1)) true (unaryTape 0 (k + 1)) .right
        (by simp [doubleSimTrans, hlt]) rfl
        (Function.update_eq_self _ _) (update_scrPrefixTape_true k) (Function.update_eq_self _ _)
    obtain ⟨t, ht⟩ := ih (k + 1) hlt (by omega)
    exact ⟨1 + t, h1.trans ht⟩

private lemma dblScanScr_run {C : ℕ} (M : ITTM3 C) (n m a : ℕ) :
    ∀ j : ℕ, j ≤ m →
      ∃ t : ℕ, NonHaltRun (doubleAndSimulateITTM3 M n)
        ⟨stFix .dblScanScr, j + 2, wallTape, scrPrefixTape (m + 1), oddUnaryTape a⟩
        ⟨stFix .dblEraseScr, m + 1, wallTape, scrPrefixTape (m + 1), oddUnaryTape a⟩ t := by
  intro j hj; induction d : m - j generalizing j with
  | zero =>
    have hjm : j = m := by omega
    subst j
    have hsc : scrPrefixTape (m + 1) (m + 2) = false := by simp [scrPrefixTape]
    exact ⟨1, run_echo M n (stFix .dblEraseScr) .left (by simp [doubleSimTrans, hsc]) rfl⟩
  | succ d ih =>
    have hsc : scrPrefixTape (m + 1) (j + 2) = true := by simp [scrPrefixTape]; omega
    have h1 := run_echo M n (s := Sum.inr (.fixed .dblScanScr)) (stFix .dblScanScr) (h := j + 2)
      (h' := j + 3) (inT := wallTape) (scrT := scrPrefixTape (m + 1)) (outT := oddUnaryTape a)
      .right (by simp [doubleSimTrans, hsc]) rfl
    obtain ⟨t, ht⟩ := ih (j + 1) (by omega) (by omega)
    exact ⟨1 + t, h1.trans ht⟩

private lemma dblScanOdd_run {C : ℕ} (M : ITTM3 C) (n m a : ℕ) :
    ∀ j : ℕ, j ≤ a →
      ∃ t : ℕ, NonHaltRun (doubleAndSimulateITTM3 M n)
        ⟨stFix .dblScanOdd, 2 * j + 1, wallTape, scrPrefixTape m, oddUnaryTape a⟩
        ⟨stFix .dblStepWrite, 2 * a + 2, wallTape, scrPrefixTape m, oddUnaryTape (a + 1)⟩ t := by
  intro j hj; induction d : a - j generalizing j with
  | zero =>
    have hja : j = a := by omega
    subst j
    have ho : oddUnaryTape a (2 * a + 1) = false := by simp [oddUnaryTape_odd]
    exact ⟨1, run_work M n (stFix .dblStepWrite) (wallTape (2 * a + 1))
      (scrPrefixTape m (2 * a + 1)) true .right (by simp [doubleSimTrans, ho]) rfl
      (Function.update_eq_self _ _) (Function.update_eq_self _ _) (update_oddUnaryTape_true a)⟩
  | succ d ih =>
    have ho : oddUnaryTape a (2 * j + 1) = true := by simp [oddUnaryTape_odd]; omega
    have h1 := run_echo M n (s := Sum.inr (.fixed .dblScanOdd)) (stFix .dblStepEven)
      (h := 2 * j + 1) (h' := 2 * j + 2) (inT := wallTape) (scrT := scrPrefixTape m)
      (outT := oddUnaryTape a) .right (by simp [doubleSimTrans, ho]) rfl
    have h2 := run_echo M n (s := Sum.inr (.fixed .dblStepEven)) (stFix .dblScanOdd)
      (h := 2 * j + 2) (h' := 2 * (j + 1) + 1) (inT := wallTape) (scrT := scrPrefixTape m)
      (outT := oddUnaryTape a) .right rfl (by simp [HeadDir.move_right]; omega)
    obtain ⟨t, ht⟩ := ih (j + 1) (by omega) (by omega)
    exact ⟨_, (h1.trans h2).trans ht⟩

private lemma dblLoop_round {C : ℕ} (M : ITTM3 C) (n m a : ℕ) :
    ∃ t : ℕ, NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix .dblCheck, 1, wallTape, scrPrefixTape (m + 1), oddUnaryTape a⟩
      ⟨stFix .dblCheck, 1, wallTape, scrPrefixTape m, oddUnaryTape (a + 2)⟩ t := by
  have hsc : scrPrefixTape (m + 1) 1 = true := by simp [scrPrefixTape]
  have hchk := run_echo M n (s := Sum.inr (.fixed .dblCheck)) (stFix .dblScanScr) (h := 1)
    (h' := 2) (inT := wallTape) (scrT := scrPrefixTape (m + 1)) (outT := oddUnaryTape a)
    .right (by simp [doubleSimTrans, hsc]) rfl
  obtain ⟨_, hscan⟩ := dblScanScr_run M n m a 0 (Nat.zero_le m)
  have herase : NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix .dblEraseScr, m + 1, wallTape, scrPrefixTape (m + 1), oddUnaryTape a⟩
      ⟨stFix .dblRew1, m, wallTape, scrPrefixTape m, oddUnaryTape a⟩ 1 :=
    run_work M n (stFix .dblRew1) (wallTape (m + 1)) false (oddUnaryTape a (m + 1)) .left
      rfl rfl (Function.update_eq_self _ _) (update_scrPrefixTape_false m)
      (Function.update_eq_self _ _)
  have hrew1 := rewind_run M n .dblRew1 (stFix .dblScanOdd)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) m (scrPrefixTape m) (oddUnaryTape a)
  obtain ⟨_, hodd⟩ := dblScanOdd_run M n m a 0 (Nat.zero_le a)
  have hstepW := run_echo M n (s := Sum.inr (.fixed .dblStepWrite)) (stFix .dblWriteSecond)
    (h := 2 * a + 2) (h' := 2 * (a + 1) + 1) (inT := wallTape) (scrT := scrPrefixTape m)
    (outT := oddUnaryTape (a + 1)) .right rfl (by simp [HeadDir.move_right]; omega)
  have hw2 : NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix .dblWriteSecond, 2 * (a + 1) + 1, wallTape, scrPrefixTape m, oddUnaryTape (a + 1)⟩
      ⟨stFix .dblRew2, 2 * a + 2, wallTape, scrPrefixTape m, oddUnaryTape (a + 2)⟩ 1 :=
    run_work M n (stFix .dblRew2) (wallTape (2 * (a + 1) + 1)) (scrPrefixTape m (2 * (a + 1) + 1))
      true .left rfl (by simp [HeadDir.move_left]; omega) (Function.update_eq_self _ _)
      (Function.update_eq_self _ _) (update_oddUnaryTape_true (a + 1))
  have hrew2 := rewind_run M n .dblRew2 (stFix .dblCheck)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (2 * a + 2) (scrPrefixTape m) (oddUnaryTape (a + 2))
  exact ⟨_, ((((((hchk.trans hscan).trans herase).trans hrew1).trans hodd).trans hstepW).trans
    hw2).trans hrew2⟩

private lemma dblLoop_run {C : ℕ} (M : ITTM3 C) (n : ℕ) :
    ∀ m a : ℕ, ∃ t : ℕ, NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix .dblCheck, 1, wallTape, scrPrefixTape m, oddUnaryTape a⟩
      ⟨stFix .dblCheck, 1, wallTape, scrPrefixTape 0, oddUnaryTape (a + 2 * m)⟩ t := by
  intro m; induction m with
  | zero => intro a; exact ⟨0, by simpa using NonHaltRun.refl (doubleAndSimulateITTM3 M n) _⟩
  | succ m ih =>
    intro a; obtain ⟨_, h₁⟩ := dblLoop_round M n m a; obtain ⟨_, h₂⟩ := ih (a + 2)
    exact ⟨_, by simpa [show a + 2 + 2 * m = a + 2 * (m + 1) by omega] using h₁.trans h₂⟩

private lemma phase1_complete {C : ℕ} (M : ITTM3 C) (n : ℕ) :
    ∃ t₀ : ℕ,
      let next : ITTMState (n / 2 + doubleSimOverhead C) := match M.initState with
        | .halt => stFix .rewindToWipe
        | .limit => stAux (.ready .limit)
        | .work i => stAux (.ready (.work i))
      NonHaltRun (doubleAndSimulateITTM3 M n)
        ((doubleAndSimulateITTM3 M n).initConfig (unaryTape 0))
        ⟨next, 1, wallTape, encScratchTape (unaryTape 0) (unaryTape 0),
          encOutputTape (unaryTape n)⟩ t₀ := by
  have htoSetRem : ∃ t₁ : ℕ, NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix .start, 0, unaryTape 0, unaryTape 0, unaryTape 0⟩
      ⟨stFix .setRem, 1, wallTape, scrPrefixTape (n / 2), unaryTape 0⟩ t₁ := by
    by_cases hq : 0 < n / 2
    · have hstart : NonHaltRun (doubleAndSimulateITTM3 M n)
          ⟨stFix .start, 0, unaryTape 0, unaryTape 0, unaryTape 0⟩
          ⟨stQ ⟨0, hq⟩, 1, wallTape, scrPrefixTape 0, unaryTape 0⟩ 1 :=
        run_work M n (stQ ⟨0, hq⟩) true (unaryTape 0 0) (unaryTape 0 0) .right
          (by simp [doubleSimTrans, hq]) rfl update_blank_zero_true
          (by rw [Function.update_eq_self, scrPrefixTape_zero]) (Function.update_eq_self _ _)
      obtain ⟨_, hW⟩ := writeQ_run M n 0 hq
      have hrew := rewind_run M n .rewindInit (stFix .setRem)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (n / 2 - 1) (scrPrefixTape (n / 2)) (unaryTape 0)
      exact ⟨_, (hstart.trans hW).trans hrew⟩
    · have hqz : n / 2 = 0 := by omega
      exact ⟨1, run_work M n (stFix .setRem) true (unaryTape 0 0) (unaryTape 0 0) .right
        (by simp [doubleSimTrans, hq]) rfl update_blank_zero_true
        (by rw [Function.update_eq_self, hqz, scrPrefixTape_zero]) (Function.update_eq_self _ _)⟩
  obtain ⟨_, h₁⟩ := htoSetRem
  have hrem : NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix .setRem, 1, wallTape, scrPrefixTape (n / 2), unaryTape 0⟩
      ⟨stFix .dblCheck, 1, wallTape, scrPrefixTape (n / 2), oddUnaryTape (n % 2)⟩ 1 := by
    by_cases hr : n % 2 = 1
    · exact run_work M n (stFix .dblCheck) (wallTape 1) (scrPrefixTape (n / 2) 1) true .stay
        (by simp [doubleSimTrans, hr]) rfl (Function.update_eq_self _ _)
        (Function.update_eq_self _ _)
        (by rw [← oddUnaryTape_zero, hr]; exact update_oddUnaryTape_true 0)
    · have hr0 : n % 2 = 0 := by omega
      exact run_work M n (stFix .dblCheck) (wallTape 1) (scrPrefixTape (n / 2) 1)
        (unaryTape 0 1) .stay (by simp [doubleSimTrans, hr]) rfl (Function.update_eq_self _ _)
        (Function.update_eq_self _ _) (by rw [Function.update_eq_self, hr0, oddUnaryTape_zero])
  obtain ⟨_, h₂⟩ := dblLoop_run M n (n / 2) (n % 2)
  rw [show n % 2 + 2 * (n / 2) = n by omega] at h₂
  have hsc0 : scrPrefixTape 0 1 = false := by simp [scrPrefixTape]
  let next : ITTMState (n / 2 + doubleSimOverhead C) := match M.initState with
    | .halt => stFix .rewindToWipe
    | .limit => stAux (.ready .limit)
    | .work i => stAux (.ready (.work i))
  have hdone : NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix .dblCheck, 1, wallTape, scrPrefixTape 0, oddUnaryTape n⟩
      ⟨next, 1, wallTape, encScratchTape (unaryTape 0) (unaryTape 0),
        encOutputTape (unaryTape n)⟩ 1 :=
    run_work M n next (wallTape 1) (scrPrefixTape 0 1) (oddUnaryTape n 1) .stay
      (by simp [doubleSimTrans, hsc0, next]) rfl (Function.update_eq_self _ _)
      (by rw [Function.update_eq_self, scrPrefixTape_zero, encScratchTape_blank])
      (by rw [Function.update_eq_self, encOutputTape_unary])
  exact ⟨_, ((h₁.trans hrem).trans h₂).trans hdone⟩

end Phase1Doubling

section Phase2Simulation

private def SimMatch {C : ℕ} (M : ITTM3 C) (n t₀ : ℕ) (γ : Ordinal.{0}) : Prop :=
  let c := M.evalConfig (unaryTape n) γ
  let nc := (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) ((t₀ : Ordinal.{0}) + 5 * γ)
  nc.inputTape = wallTape ∧
  nc.scratchTape = encScratchTape c.scratchTape c.outputTape ∧
  nc.outputTape = encOutputTape c.inputTape ∧
  (Order.IsSuccLimit γ → nc.state = .limit ∧ nc.head = 0) ∧
  (¬ Order.IsSuccLimit γ → ∃ qa : ITTMActiveState C,
    c.state = qa.toState ∧ nc.state = stAux (.ready qa) ∧ nc.head = 2 * c.head + 1)

private lemma active_state_of_ne_halt {C : ℕ} {q : ITTMState C} (hq : q ≠ .halt) :
    ∃ qa : ITTMActiveState C, q = qa.toState := by
  cases q with
  | halt => exact (hq rfl).elim
  | limit => exact ⟨.limit, rfl⟩
  | work i => exact ⟨.work i, rfl⟩

/-- Pure single-step configuration lemmas for the $5$-micro-step cycle on an arbitrary `c`. -/
private lemma step_readA_sim {C : ℕ} (M : ITTM3 C) (n : ℕ) (qa : ITTMActiveState C)
    (c : ITTM3Config (ITTMState C)) :
    (doubleAndSimulateITTM3 M n).step
        ⟨stAux (.readA qa), 2 * c.head + 1, wallTape,
          encScratchTape c.scratchTape c.outputTape, encOutputTape c.inputTape⟩ =
      ⟨stAux (.readB qa (c.inputTape c.head) (c.scratchTape c.head)), 2 * c.head + 2, wallTape,
        encScratchTape c.scratchTape c.outputTape, encOutputTape c.inputTape⟩ := by
  rw [step_work_sim]; dsimp [doubleSimTrans]
  rw [encOutputTape_odd, encScratchTape_odd, Function.update_eq_self]
  exact ITTM3Config.ext rfl rfl rfl
    (Function.update_eq_self_iff.mpr (encScratchTape_odd _ _ _).symm)
    (Function.update_eq_self_iff.mpr (encOutputTape_odd _ _).symm)

private lemma step_readB_sim {C : ℕ} (M : ITTM3 C) (n : ℕ) (qa : ITTMActiveState C)
    (c : ITTM3Config (ITTMState C)) (hcs : c.state = qa.toState) :
    let res := M.trans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
    (doubleAndSimulateITTM3 M n).step
        ⟨stAux (.readB qa (c.inputTape c.head) (c.scratchTape c.head)), 2 * c.head + 2, wallTape,
          encScratchTape c.scratchTape c.outputTape, encOutputTape c.inputTape⟩ =
      ⟨stAux (.writeA res.1 res.2.1.1 res.2.1.2.1 res.2.2), 2 * c.head + 1, wallTape,
        encScratchTape c.scratchTape (M.step c).outputTape, encOutputTape c.inputTape⟩ := by
  have hmc : M.step c = M.step ⟨qa.toState, c.head, c.inputTape, c.scratchTape, c.outputTape⟩ :=
    congrArg M.step (ITTM3Config.ext hcs rfl rfl rfl rfl)
  rw [step_work_sim]; dsimp [doubleSimTrans]
  rw [hmc, ITTM3.step_active, encScratchTape_even, Function.update_eq_self,
    Function.update_eq_self, update_encScratchTape_even]

private lemma step_writeA_sim {C : ℕ} (M : ITTM3 C) (n : ℕ) (qa : ITTMActiveState C)
    (c : ITTM3Config (ITTMState C)) (hcs : c.state = qa.toState) :
    let res := M.trans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
    (doubleAndSimulateITTM3 M n).step
        ⟨stAux (.writeA res.1 res.2.1.1 res.2.1.2.1 res.2.2), 2 * c.head + 1, wallTape,
          encScratchTape c.scratchTape (M.step c).outputTape, encOutputTape c.inputTape⟩ =
      match res.1 with
      | .halt => ⟨stFix .rewindToWipe, 2 * c.head + 1, wallTape,
          encScratchTape (M.step c).scratchTape (M.step c).outputTape,
          encOutputTape (M.step c).inputTape⟩
      | .limit => ⟨stAux (.move res.2.2 .limit), res.2.2.move (2 * c.head + 1), wallTape,
          encScratchTape (M.step c).scratchTape (M.step c).outputTape,
          encOutputTape (M.step c).inputTape⟩
      | .work i => ⟨stAux (.move res.2.2 (.work i)), res.2.2.move (2 * c.head + 1), wallTape,
          encScratchTape (M.step c).scratchTape (M.step c).outputTape,
          encOutputTape (M.step c).inputTape⟩ := by
  dsimp only
  have hmc : M.step c = M.step ⟨qa.toState, c.head, c.inputTape, c.scratchTape, c.outputTape⟩ :=
    congrArg M.step (ITTM3Config.ext hcs rfl rfl rfl rfl)
  rw [step_work_sim, hmc, ITTM3.step_active]
  cases (M.trans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)).1 <;>
    simp only [doubleSimTrans, HeadDir.move_stay, Function.update_eq_self,
      update_encScratchTape_odd, update_encOutputTape_odd]

private lemma step_move_sim {C : ℕ} (M : ITTM3 C) (n : ℕ) (d : HeadDir) (qa' : ITTMActiveState C)
    (h : ℕ) (scrT outT : ℕ → Bool) :
    (doubleAndSimulateITTM3 M n).step ⟨stAux (.move d qa'), d.move (2 * h + 1), wallTape, scrT,
        outT⟩ =
      ⟨stAux (.ready qa'), 2 * d.move h + 1, wallTape, scrT, outT⟩ := by
  rw [step_work_sim]; dsimp [doubleSimTrans]
  rw [Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
  congr 1
  cases d with
  | right => simp [HeadDir.move_right]; omega
  | stay => simp [HeadDir.move_stay]
  | left =>
    cases h with
    | zero => simp [HeadDir.move_left, HeadDir.move_right, wallTape]
    | succ k =>
      have hmv : HeadDir.left.move (2 * (k + 1) + 1) = (2 * k + 1) + 1 := by
        simp [HeadDir.move_left]; omega
      rw [hmv, show wallTape ((2 * k + 1) + 1) = false from rfl]
      simp [HeadDir.move_left]

private lemma phase2_micro1 {C : ℕ} (M : ITTM3 C) (n t₀ : ℕ) {γ : Ordinal.{0}}
    (hm : SimMatch M n t₀ γ) :
    let c := M.evalConfig (unaryTape n) γ
    ∃ qa : ITTMActiveState C, c.state = qa.toState ∧
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)
        ((t₀ : Ordinal.{0}) + 5 * γ)).state ≠ .halt ∧
      (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) ((t₀ : Ordinal.{0}) + 5 * γ + 1) =
        ⟨stAux (.readA qa), 2 * c.head + 1, wallTape,
          encScratchTape c.scratchTape c.outputTape, encOutputTape c.inputTape⟩ := by
  let c := M.evalConfig (unaryTape n) γ
  rcases hm with ⟨hin, hscr, hout, hlimP, hnlimP⟩
  by_cases hlim : Order.IsSuccLimit γ
  · rcases hlimP hlim with ⟨hns, hnh⟩
    refine ⟨.limit, M.evalConfig_state_of_isSuccLimit _ hlim, by rw [hns]; nofun, ?_⟩
    have hcfg : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) ((t₀ : Ordinal.{0}) + 5 * γ) =
        ⟨.limit, 0, wallTape, encScratchTape c.scratchTape c.outputTape,
          encOutputTape c.inputTape⟩ := ITTM3Config.ext hns hnh hin hscr hout
    rw [(doubleAndSimulateITTM3 M n).evalConfig_add_one, hcfg, ITTM3.step_limit,
      doubleAndSimulateITTM3_trans_limit, M.evalConfig_head_of_isSuccLimit _ hlim]
    have hsc0 : encScratchTape c.scratchTape c.outputTape 0 = false := rfl
    simp [c, hsc0, HeadDir.move_right]
  · rcases hnlimP hlim with ⟨qa, hcs, hns, hnh⟩
    refine ⟨qa, hcs, by rw [hns]; nofun, ?_⟩
    have hcfg : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) ((t₀ : Ordinal.{0}) + 5 * γ) =
        ⟨stAux (.ready qa), 2 * c.head + 1, wallTape,
          encScratchTape c.scratchTape c.outputTape, encOutputTape c.inputTape⟩ :=
      ITTM3Config.ext hns hnh hin hscr hout
    rw [(doubleAndSimulateITTM3 M n).evalConfig_add_one, hcfg, step_work_sim]
    simp [c, doubleSimTrans, HeadDir.move_stay]

private lemma phase2_four_steps {C : ℕ} (M : ITTM3 C) (n t₀ : ℕ) {γ : Ordinal.{0}}
    (hm : SimMatch M n t₀ γ) :
    let c := M.evalConfig (unaryTape n) γ
    let c' := M.evalConfig (unaryTape n) (γ + 1)
    let α : Ordinal.{0} := (t₀ : Ordinal.{0}) + 5 * γ
    (∃ qa : ITTMActiveState C, c.state = qa.toState ∧
      let res := M.trans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
      c'.state = res.1 ∧ c'.head = res.2.2.move c.head ∧
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (α + 1) =
        ⟨stAux (.readA qa), 2 * c.head + 1, wallTape,
          encScratchTape c.scratchTape c.outputTape, encOutputTape c.inputTape⟩) ∧
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (α + 2) =
        ⟨stAux (.readB qa (c.inputTape c.head) (c.scratchTape c.head)), 2 * c.head + 2, wallTape,
          encScratchTape c.scratchTape c.outputTape, encOutputTape c.inputTape⟩) ∧
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (α + 3) =
        ⟨stAux (.writeA res.1 res.2.1.1 res.2.1.2.1 res.2.2), 2 * c.head + 1, wallTape,
          encScratchTape c.scratchTape c'.outputTape, encOutputTape c.inputTape⟩) ∧
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (α + 4) =
        match res.1 with
        | .halt => ⟨stFix .rewindToWipe, 2 * c.head + 1, wallTape,
            encScratchTape c'.scratchTape c'.outputTape, encOutputTape c'.inputTape⟩
        | .limit => ⟨stAux (.move res.2.2 .limit), res.2.2.move (2 * c.head + 1), wallTape,
            encScratchTape c'.scratchTape c'.outputTape, encOutputTape c'.inputTape⟩
        | .work i => ⟨stAux (.move res.2.2 (.work i)), res.2.2.move (2 * c.head + 1), wallTape,
            encScratchTape c'.scratchTape c'.outputTape, encOutputTape c'.inputTape⟩)) ∧
    (∀ j : ℕ, j < 4 →
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (α + (j : Ordinal.{0}))).state ≠
        .halt) := by
  dsimp only
  let c := M.evalConfig (unaryTape n) γ
  obtain ⟨qa, hcs, hne0, h1⟩ := phase2_micro1 M n t₀ hm
  have hcstep : M.evalConfig (unaryTape n) (γ + 1) = M.step c := M.evalConfig_add_one _ _
  have hcact : M.step c = M.step ⟨qa.toState, c.head, c.inputTape, c.scratchTape, c.outputTape⟩ :=
    congrArg M.step (ITTM3Config.ext hcs rfl rfl rfl rfl)
  let res := M.trans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
  have hst : (M.evalConfig (unaryTape n) (γ + 1)).state = res.1 := by
    rw [hcstep, hcact, ITTM3.step_active]
  have hhd : (M.evalConfig (unaryTape n) (γ + 1)).head = res.2.2.move c.head := by
    rw [hcstep, hcact, ITTM3.step_active]
  have ha2 : (t₀ : Ordinal.{0}) + 5 * γ + 2 = ((t₀ : Ordinal.{0}) + 5 * γ + 1) + 1 := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by exact_mod_cast rfl, ← add_assoc]
  have ha3 : (t₀ : Ordinal.{0}) + 5 * γ + 3 = ((t₀ : Ordinal.{0}) + 5 * γ + 2) + 1 := by
    rw [show (3 : Ordinal.{0}) = 2 + 1 by exact_mod_cast rfl, ← add_assoc]
  have ha4 : (t₀ : Ordinal.{0}) + 5 * γ + 4 = ((t₀ : Ordinal.{0}) + 5 * γ + 3) + 1 := by
    rw [show (4 : Ordinal.{0}) = 3 + 1 by exact_mod_cast rfl, ← add_assoc]
  have h2 := ((congrArg ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)) ha2).trans
    ((doubleAndSimulateITTM3 M n).evalConfig_add_one _ _)).trans
    ((congrArg (doubleAndSimulateITTM3 M n).step h1).trans (step_readA_sim M n qa _))
  have h3 := ((congrArg ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)) ha3).trans
    ((doubleAndSimulateITTM3 M n).evalConfig_add_one _ _)).trans
    ((congrArg (doubleAndSimulateITTM3 M n).step h2).trans (step_readB_sim M n qa _ hcs))
  have h4 := ((congrArg ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)) ha4).trans
    ((doubleAndSimulateITTM3 M n).evalConfig_add_one _ _)).trans
    ((congrArg (doubleAndSimulateITTM3 M n).step h3).trans (step_writeA_sim M n qa _ hcs))
  rw [← hcstep] at h3 h4
  refine ⟨⟨qa, hcs, hst, hhd, h1, h2, h3, h4⟩, fun j hj ↦ ?_⟩
  match j with
  | 0 => simpa using hne0
  | 1 => rw [Nat.cast_one, h1]; nofun
  | 2 => rw [Nat.cast_ofNat, h2]; nofun
  | 3 => rw [Nat.cast_ofNat, h3]; nofun
  | j + 4 => omega

private lemma phase2_five_steps {C : ℕ} (M : ITTM3 C) (n t₀ : ℕ) {γ : Ordinal.{0}}
    (hm : SimMatch M n t₀ γ) (hne : (M.evalConfig (unaryTape n) (γ + 1)).state ≠ .halt) :
    SimMatch M n t₀ (γ + 1) ∧
    (∀ j : ℕ, j < 5 →
      let nc := (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)
        ((t₀ : Ordinal.{0}) + 5 * γ + (j : Ordinal.{0}))
      let c := M.evalConfig (unaryTape n) γ
      let c' := M.evalConfig (unaryTape n) (γ + 1)
      nc.state ≠ .halt ∧ nc.inputTape = wallTape ∧
      (nc.scratchTape = encScratchTape c.scratchTape c.outputTape ∨
       nc.scratchTape = encScratchTape c.scratchTape c'.outputTape ∨
       nc.scratchTape = encScratchTape c'.scratchTape c'.outputTape) ∧
      (nc.outputTape = encOutputTape c.inputTape ∨
       nc.outputTape = encOutputTape c'.inputTape)) := by
  obtain ⟨⟨qa, _, hst, hhd, h1, h2, h3, h4⟩, hne4⟩ := phase2_four_steps M n t₀ hm
  let c := M.evalConfig (unaryTape n) γ
  let c' := M.evalConfig (unaryTape n) (γ + 1)
  let res := M.trans qa (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
  obtain ⟨qa', hqa'⟩ := active_state_of_ne_halt (show res.1 ≠ .halt by rw [← hst]; exact hne)
  rw [hqa'] at h4
  have h4' : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)
      ((t₀ : Ordinal.{0}) + 5 * γ + 4) =
      ⟨stAux (.move res.2.2 qa'), res.2.2.move (2 * c.head + 1), wallTape,
        encScratchTape c'.scratchTape c'.outputTape, encOutputTape c'.inputTape⟩ := by
    cases qa' <;> exact h4
  have h5 : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)
      ((t₀ : Ordinal.{0}) + 5 * (γ + 1)) =
      ⟨stAux (.ready qa'), 2 * c'.head + 1, wallTape,
        encScratchTape c'.scratchTape c'.outputTape, encOutputTape c'.inputTape⟩ := by
    rw [show (t₀ : Ordinal.{0}) + 5 * (γ + 1) = ((t₀ : Ordinal.{0}) + 5 * γ + 4) + 1 by
      rw [mul_add_one, add_assoc, add_assoc, show (5 : Ordinal.{0}) = 4 + 1 by exact_mod_cast rfl]]
    rw [(doubleAndSimulateITTM3 M n).evalConfig_add_one, h4', hhd]
    exact step_move_sim M n res.2.2 qa' _ _ _
  refine ⟨⟨by rw [h5], by rw [h5], by rw [h5],
    fun hlim ↦ (Order.not_isSuccLimit_succ γ hlim).elim,
    fun _ ↦ ⟨qa', by rw [hst, hqa'], by rw [h5], by rw [h5]⟩⟩, fun j hj ↦ ?_⟩
  match j with
  | 0 => simp only [Nat.cast_zero, add_zero]
         exact ⟨by simpa using hne4 0 (by omega), hm.1, Or.inl hm.2.1, Or.inl hm.2.2.1⟩
  | 1 => rw [Nat.cast_one, h1]; exact ⟨by nofun, rfl, Or.inl rfl, Or.inl rfl⟩
  | 2 => rw [Nat.cast_ofNat, h2]; exact ⟨by nofun, rfl, Or.inl rfl, Or.inl rfl⟩
  | 3 => rw [Nat.cast_ofNat, h3]; exact ⟨by nofun, rfl, Or.inr (Or.inl rfl), Or.inl rfl⟩
  | 4 => rw [Nat.cast_ofNat, h4']; exact ⟨by nofun, rfl, Or.inr (Or.inr rfl), Or.inr rfl⟩
  | j + 5 => omega

private lemma phase2_simMatch_le {C : ℕ} (M : ITTM3 C) (n t₀ : ℕ) {β : Ordinal.{0}}
    (h0 : SimMatch M n t₀ 0)
    (hno : ∀ η ≤ β, (M.evalConfig (unaryTape n) η).state ≠ .halt) :
    ∀ γ ≤ β, SimMatch M n t₀ γ := by
  intro γ; induction γ using Ordinal.limitRecOn with
  | zero => intro _; exact h0
  | add_one γ ih =>
    intro hle
    exact (phase2_five_steps M n t₀ (ih ((Order.le_succ γ).trans hle)) (hno (γ + 1) hle)).1
  | limit lam hlam ih =>
    intro hle
    have hlimN : Order.IsSuccLimit ((t₀ : Ordinal.{0}) + 5 * lam) :=
      Ordinal.isSuccLimit_add (t₀ : Ordinal.{0})
        (Ordinal.isSuccLimit_mul_right zero_lt_five_ord hlam)
    have hsub : ∀ η < lam, ∀ j : ℕ, j < 5 →
        let nc := (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)
          ((t₀ : Ordinal.{0}) + 5 * η + (j : Ordinal.{0}))
        let c := M.evalConfig (unaryTape n) η
        let c' := M.evalConfig (unaryTape n) (η + 1)
        nc.inputTape = wallTape ∧
        (nc.scratchTape = encScratchTape c.scratchTape c.outputTape ∨
         nc.scratchTape = encScratchTape c.scratchTape c'.outputTape ∨
         nc.scratchTape = encScratchTape c'.scratchTape c'.outputTape) ∧
        (nc.outputTape = encOutputTape c.inputTape ∨
         nc.outputTape = encOutputTape c'.inputTape) := fun η hη j hj ↦ by
      have hst := (phase2_five_steps M n t₀ (ih η hη (hη.le.trans hle))
        (hno (η + 1) ((hlam.succ_lt hη).le.trans hle))).2 j hj
      exact ⟨hst.2.1, hst.2.2.1, hst.2.2.2⟩
    refine ⟨?_, ?_, ?_,
      fun _ ↦ ⟨(doubleAndSimulateITTM3 M n).evalConfig_state_of_isSuccLimit _ hlimN,
        (doubleAndSimulateITTM3 M n).evalConfig_head_of_isSuccLimit _ hlimN⟩,
      fun hn ↦ (hn hlam).elim⟩
    · ext p
      rw [(doubleAndSimulateITTM3 M n).evalConfig_inputTape_of_isSuccLimit (unaryTape 0) hlimN p]
      exact bool_limsup_scale_five_const (t₀ : Ordinal.{0}) hlam (wallTape p)
        (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).inputTape p)
        (fun η hη ↦ congrFun (ih η hη (hη.le.trans hle)).1 p)
        (fun η hη j hj ↦ congrFun (hsub η hη j hj).1 p)
    · ext p
      rw [(doubleAndSimulateITTM3 M n).evalConfig_scratchTape_of_isSuccLimit (unaryTape 0) hlimN p]
      cases p with
      | zero =>
        exact bool_limsup_scale_five_const (t₀ : Ordinal.{0}) hlam false
          (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).scratchTape 0)
          (fun η hη ↦ by rw [(ih η hη (hη.le.trans hle)).2.1]; rfl)
          (fun η hη j hj ↦ by rcases (hsub η hη j hj).2.1 with h | h | h <;> (rw [h]; rfl))
      | succ k =>
        by_cases hk : k % 2 = 0
        · simp only [encScratchTape, hk, ↓reduceIte]
          rw [M.evalConfig_scratchTape_of_isSuccLimit (unaryTape n) hlam (k / 2)]
          exact bool_limsup_scale_five (t₀ : Ordinal.{0}) hlam
            (fun β ↦ (M.evalConfig (unaryTape n) β).scratchTape (k / 2))
            (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).scratchTape (k + 1))
            (fun η hη ↦ by rw [(ih η hη (hη.le.trans hle)).2.1]; simp [encScratchTape, hk])
            (fun η hη j hj ↦ by
              rcases (hsub η hη j hj).2.1 with h | h | h
              · exact Or.inl (by rw [h]; simp [encScratchTape, hk])
              · exact Or.inl (by rw [h]; simp [encScratchTape, hk])
              · exact Or.inr (by rw [h]; simp [encScratchTape, hk]))
        · simp only [encScratchTape, hk, ↓reduceIte]
          rw [M.evalConfig_outputTape_of_isSuccLimit (unaryTape n) hlam (k / 2)]
          exact bool_limsup_scale_five (t₀ : Ordinal.{0}) hlam
            (fun β ↦ (M.evalConfig (unaryTape n) β).outputTape (k / 2))
            (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).scratchTape (k + 1))
            (fun η hη ↦ by rw [(ih η hη (hη.le.trans hle)).2.1]; simp [encScratchTape, hk])
            (fun η hη j hj ↦ by
              rcases (hsub η hη j hj).2.1 with h | h | h
              · exact Or.inl (by rw [h]; simp [encScratchTape, hk])
              · exact Or.inr (by rw [h]; simp [encScratchTape, hk])
              · exact Or.inr (by rw [h]; simp [encScratchTape, hk]))
    · ext p
      rw [(doubleAndSimulateITTM3 M n).evalConfig_outputTape_of_isSuccLimit (unaryTape 0) hlimN p]
      cases p with
      | zero =>
        exact bool_limsup_scale_five_const (t₀ : Ordinal.{0}) hlam false
          (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).outputTape 0)
          (fun η hη ↦ by rw [(ih η hη (hη.le.trans hle)).2.2.1]; rfl)
          (fun η hη j hj ↦ by rcases (hsub η hη j hj).2.2 with h | h <;> (rw [h]; rfl))
      | succ k =>
        by_cases hk : k % 2 = 0
        · simp only [encOutputTape, hk, ↓reduceIte]
          rw [M.evalConfig_inputTape_of_isSuccLimit (unaryTape n) hlam (k / 2)]
          exact bool_limsup_scale_five (t₀ : Ordinal.{0}) hlam
            (fun β ↦ (M.evalConfig (unaryTape n) β).inputTape (k / 2))
            (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).outputTape (k + 1))
            (fun η hη ↦ by rw [(ih η hη (hη.le.trans hle)).2.2.1]; simp [encOutputTape, hk])
            (fun η hη j hj ↦ by
              rcases (hsub η hη j hj).2.2 with h | h
              · exact Or.inl (by rw [h]; simp [encOutputTape, hk])
              · exact Or.inr (by rw [h]; simp [encOutputTape, hk]))
        · simp only [encOutputTape, hk, ↓reduceIte]
          exact bool_limsup_scale_five_const (t₀ : Ordinal.{0}) hlam false
            (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).outputTape (k + 1))
            (fun η hη ↦ by rw [(ih η hη (hη.le.trans hle)).2.2.1]; simp [encOutputTape, hk])
            (fun η hη j hj ↦ by
              rcases (hsub η hη j hj).2.2 with h | h <;> (rw [h]; simp [encOutputTape, hk]))

private lemma phase2_nonhalt_before {C : ℕ} (M : ITTM3 C) (n t₀ : ℕ) {β : Ordinal.{0}}
    (hmatch : ∀ γ ≤ β, SimMatch M n t₀ γ)
    (hno : ∀ η ≤ β, (M.evalConfig (unaryTape n) η).state ≠ .halt)
    {ξ : Ordinal.{0}} (hlo : (t₀ : Ordinal.{0}) ≤ ξ)
    (hhi : ξ < (t₀ : Ordinal.{0}) + 5 * β) :
    ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) ξ).state ≠ .halt := by
  obtain ⟨γ, hγβ, r, hr5, hr⟩ := Ordinal.lt_mul_iff.mp ((Ordinal.sub_lt_of_le hlo).2 hhi)
  obtain ⟨j, hj5, rfl⟩ := exists_nat_lt_of_lt_natCast (k := 5) (by simpa using hr5)
  rw [show ξ = (t₀ : Ordinal.{0}) + 5 * γ + (j : Ordinal.{0}) by
    rw [add_assoc, ← hr, Ordinal.add_sub_cancel_of_le hlo]]
  exact ((phase2_five_steps M n t₀ (hmatch γ hγβ.le)
    (hno (γ + 1) (Order.add_one_le_of_lt hγβ))).2 j hj5).1

end Phase2Simulation

section Phase3WipeAndUnpack

private lemma rewindToWipe_run {C : ℕ} (M : ITTM3 C) (n p : ℕ) (scrT outT : ℕ → Bool) :
    NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨stFix .rewindToWipe, p, wallTape, scrT, outT⟩
      ⟨stFix .wipeOut, 1, wallTape, Function.update scrT 0 true,
        Function.update outT 0 false⟩ (p + 1) := by
  induction p with
  | zero =>
    exact run_work M n (stFix .wipeOut) true true false .right
      (by rw [show wallTape 0 = true from rfl]; rfl) rfl
      (Function.update_eq_self_iff.mpr rfl) rfl rfl
  | succ p ih =>
    have h1 := run_echo M n (s := Sum.inr (.fixed .rewindToWipe)) (stFix .rewindToWipe)
      (h := p + 1) (h' := p) (inT := wallTape) (scrT := scrT) (outT := outT) .left
      (by rw [show wallTape (p + 1) = false from rfl]; rfl) rfl
    simpa [Nat.add_comm] using h1.trans ih

private lemma wipeOut_step_iterate {C : ℕ} (M : ITTM3 C) (n : ℕ) (scrT outT₀ : ℕ → Bool)
    (hout0 : outT₀ 0 = false) (m : ℕ) :
    ((doubleAndSimulateITTM3 M n).step^[m]) ⟨stFix .wipeOut, 1, wallTape, scrT, outT₀⟩ =
      ⟨stFix .wipeOut, m + 1, wallTape, scrT,
        fun i ↦ if i < m + 1 then false else outT₀ i⟩ := by
  induction m with
  | zero =>
    ext i <;> try rfl
    cases i with | zero => simp [hout0] | succ _ => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, step_work_sim]; dsimp [doubleSimTrans]
    rw [Function.update_eq_self, Function.update_eq_self]
    refine ITTM3Config.ext rfl rfl rfl rfl ?_
    ext i; dsimp only; by_cases hi : i = m + 1
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      by_cases hlt : i < m + 1
      · simp [hlt, show i < m + 1 + 1 by omega]
      · simp [hlt, show ¬ i < m + 1 + 1 by omega]

private lemma phase3a_omega_wipe {C : ℕ} (M : ITTM3 C) (n p k : ℕ) {δ : Ordinal.{0}}
    (scrT outT : ℕ → Bool)
    (hδ : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) δ =
      ⟨stFix .rewindToWipe, p, wallTape, scrT, outT⟩)
    (hscr_even : ∀ i : ℕ, scrT (2 * i + 2) = unaryTape k i) :
    let δ' : Ordinal.{0} := δ + ((p + 1 : ℕ) : Ordinal.{0})
    let γ : Ordinal.{0} := δ' + Ordinal.omega0
    (∀ β, δ ≤ β → β < γ →
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) β).state ≠ .halt) ∧
    ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) γ =
      ⟨.limit, 0, wallTape, Function.update scrT 0 true, unaryTape 0⟩) ∧
    (Function.update scrT 0 true 0 = true) ∧
    (∀ i : ℕ, Function.update scrT 0 true (2 * i + 2) = unaryTape k i) := by
  dsimp only
  set δ' : Ordinal.{0} := δ + ((p + 1 : ℕ) : Ordinal.{0})
  set scr1 : ℕ → Bool := Function.update scrT 0 true
  set out1 : ℕ → Bool := Function.update outT 0 false
  obtain ⟨hδ', hne_rew⟩ := (rewindToWipe_run M n p scrT outT).evalConfig_add hδ
  have hwipe : ∀ m : ℕ,
      (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (δ' + (m : Ordinal.{0})) =
        ⟨stFix .wipeOut, m + 1, wallTape, scr1,
          fun i ↦ if i < m + 1 then false else out1 i⟩ := fun m ↦ by
    rw [evalConfig_add_natCast, hδ']
    exact wipeOut_step_iterate M n scr1 out1 (Function.update_self 0 false outT) m
  have hlimγ : Order.IsSuccLimit (δ' + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add δ' Ordinal.isSuccLimit_omega0
  have hne : ∀ β, δ ≤ β → β < δ' + Ordinal.omega0 →
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) β).state ≠ .halt := by
    intro β hlo hhi
    by_cases hlt : β < δ'
    · exact hne_rew β hlo hlt
    · have hge : δ' ≤ β := le_of_not_gt hlt
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 ((Ordinal.sub_lt_of_le hge).2 hhi)
      rw [show β = δ' + (m : Ordinal.{0}) by rw [← hm, Ordinal.add_sub_cancel_of_le hge], hwipe m]
      nofun
  have hcfgγ : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (δ' + Ordinal.omega0) =
      ⟨.limit, 0, wallTape, scr1, unaryTape 0⟩ := by
    ext i
    · exact (doubleAndSimulateITTM3 M n).evalConfig_state_of_isSuccLimit (unaryTape 0) hlimγ
    · exact (doubleAndSimulateITTM3 M n).evalConfig_head_of_isSuccLimit (unaryTape 0) hlimγ
    · rw [(doubleAndSimulateITTM3 M n).evalConfig_inputTape_of_isSuccLimit (unaryTape 0) hlimγ i]
      rw [bool_limsup_atTop_ordinal_add δ' Ordinal.isSuccLimit_omega0
        (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).inputTape i)]
      exact bool_limsup_const_of_isSuccLimit Ordinal.isSuccLimit_omega0 (wallTape i)
        (fun β ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (δ' + β)).inputTape i)
        fun β hβ ↦ by obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hβ; rw [hwipe m]
    · rw [(doubleAndSimulateITTM3 M n).evalConfig_scratchTape_of_isSuccLimit (unaryTape 0) hlimγ i]
      rw [bool_limsup_atTop_ordinal_add δ' Ordinal.isSuccLimit_omega0
        (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).scratchTape i)]
      exact bool_limsup_const_of_isSuccLimit Ordinal.isSuccLimit_omega0 (scr1 i)
        (fun β ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (δ' + β)).scratchTape i)
        fun β hβ ↦ by obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hβ; rw [hwipe m]
    · rw [(doubleAndSimulateITTM3 M n).evalConfig_outputTape_of_isSuccLimit (unaryTape 0) hlimγ i]
      rw [bool_limsup_atTop_ordinal_add δ' Ordinal.isSuccLimit_omega0
        (fun α ↦ ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) α).outputTape i)]
      have : Nonempty (Set.Iio Ordinal.omega0) := ⟨⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩⟩
      change Filter.limsup _ Filter.atTop = unaryTape 0 i
      rw [show unaryTape 0 i = false by simp, bool_limsup_atTop_eq_false_iff]
      refine ⟨⟨(i : Ordinal.{0}), Ordinal.natCast_lt_omega0 i⟩, fun a ha ↦ ?_⟩
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 a.2
      have him : i ≤ m := Nat.cast_le.1 (hm ▸ ha : (i : Ordinal.{0}) ≤ (m : Ordinal.{0}))
      rw [hm, hwipe m]; simp [show i < m + 1 by omega]
  refine ⟨hne, hcfgγ, Function.update_self 0 true scrT, fun i ↦ ?_⟩
  change Function.update scrT 0 true (2 * i + 2) = unaryTape k i
  rw [Function.update_of_ne (by omega : 2 * i + 2 ≠ 0), hscr_even i]

private lemma unpScanEven_run {C : ℕ} (M : ITTM3 C) (n m : ℕ)
    (scrT outT : ℕ → Bool) (hscr : ∀ i, scrT (2 * i + 2) = unaryTape (m + 1) i) :
    ∀ j : ℕ, j ≤ m →
      ∃ t : ℕ, NonHaltRun (doubleAndSimulateITTM3 M n)
        ⟨stFix .unpStepOdd, 2 * j + 3, wallTape, scrT, outT⟩
        ⟨stFix .unpBackOdd, 2 * m + 3, wallTape, scrT, outT⟩ t := by
  intro j hj; induction d : m - j generalizing j with
  | zero =>
    have hjm : j = m := by omega
    subst j
    have h1 := run_echo M n (s := Sum.inr (.fixed .unpStepOdd)) (stFix .unpScanEven)
      (h := 2 * m + 3) (h' := 2 * (m + 1) + 2) (inT := wallTape) (scrT := scrT) (outT := outT)
      .right rfl (by simp [HeadDir.move_right]; omega)
    have hs : scrT (2 * (m + 1) + 2) = false := by rw [hscr]; simp
    have h2 := run_echo M n (s := Sum.inr (.fixed .unpScanEven)) (stFix .unpBackOdd)
      (h := 2 * (m + 1) + 2) (h' := 2 * m + 3) (inT := wallTape) (scrT := scrT) (outT := outT)
      .left (by simp [doubleSimTrans, hs]) (by simp [HeadDir.move_left]; omega)
    exact ⟨_, h1.trans h2⟩
  | succ d ih =>
    have hlt : j + 1 < m + 1 := by omega
    have h1 := run_echo M n (s := Sum.inr (.fixed .unpStepOdd)) (stFix .unpScanEven)
      (h := 2 * j + 3) (h' := 2 * (j + 1) + 2) (inT := wallTape) (scrT := scrT) (outT := outT)
      .right rfl (by simp [HeadDir.move_right]; omega)
    have hs : scrT (2 * (j + 1) + 2) = true := by rw [hscr]; simp [hlt]
    have h2 := run_echo M n (s := Sum.inr (.fixed .unpScanEven)) (stFix .unpStepOdd)
      (h := 2 * (j + 1) + 2) (h' := 2 * (j + 1) + 3) (inT := wallTape) (scrT := scrT)
      (outT := outT) .right (by simp [doubleSimTrans, hs]) rfl
    obtain ⟨_, ht⟩ := ih (j + 1) (by omega) (by omega)
    exact ⟨_, (h1.trans h2).trans ht⟩

private lemma unpScanOut_run {C : ℕ} (M : ITTM3 C) (n a : ℕ) (scrT : ℕ → Bool) :
    ∀ p : ℕ, 1 ≤ p → p ≤ a + 1 →
      ∃ t : ℕ, NonHaltRun (doubleAndSimulateITTM3 M n)
        ⟨stFix .unpScanOut, p, wallTape, scrT, unaryTape (a + 1)⟩
        ⟨stFix .unpRew2, a, wallTape, scrT, unaryTape (a + 2)⟩ t := by
  intro p hp1 hpa; induction d : a + 1 - p generalizing p with
  | zero =>
    have hpeq : p = a + 1 := by omega
    subst p
    exact ⟨1, run_work M n (stFix .unpRew2) (wallTape (a + 1)) (scrT (a + 1)) true .left
      (by simp [doubleSimTrans]) rfl (Function.update_eq_self _ _)
      (Function.update_eq_self _ _) (update_unaryTape_self (a + 1))⟩
  | succ d ih =>
    have hpa' : p ≤ a := by omega
    have h1 := run_echo M n (s := Sum.inr (.fixed .unpScanOut)) (stFix .unpScanOut) (h := p)
      (h' := p + 1) (inT := wallTape) (scrT := scrT) (outT := unaryTape (a + 1)) .right
      (by simp [doubleSimTrans, hpa']) rfl
    obtain ⟨_, ht⟩ := ih (p + 1) (by omega) (by omega) (by omega)
    exact ⟨_, h1.trans ht⟩

private lemma unpLoop_run {C : ℕ} (M : ITTM3 C) (n : ℕ) :
    ∀ m a : ℕ, ∀ scrT : ℕ → Bool,
      (∀ i, scrT (2 * i + 2) = unaryTape m i) →
      ∃ (t : ℕ) (scrT' : ℕ → Bool),
        NonHaltRun (doubleAndSimulateITTM3 M n)
          ⟨stFix .unpCheck, 2, wallTape, scrT, unaryTape (a + 1)⟩
          ⟨.halt, 2, wallTape, scrT', unaryTape (a + m + 1)⟩ t := by
  intro m; induction m with
  | zero =>
    intro a scrT hscr
    have hs : scrT 2 = false := by simpa using hscr 0
    exact ⟨1, scrT, run_echo M n .halt .stay (by simp [doubleSimTrans, hs]) rfl⟩
  | succ m ih =>
    intro a scrT hscr
    have hs : scrT 2 = true := by simpa using hscr 0
    have hchk := run_echo M n (s := Sum.inr (.fixed .unpCheck)) (stFix .unpStepOdd) (h := 2)
      (h' := 3) (inT := wallTape) (scrT := scrT) (outT := unaryTape (a + 1)) .right
      (by simp [doubleSimTrans, hs]) rfl
    obtain ⟨_, hscan⟩ := unpScanEven_run M n m scrT (unaryTape (a + 1)) hscr 0 (Nat.zero_le m)
    have hback := run_echo M n (s := Sum.inr (.fixed .unpBackOdd)) (stFix .unpEraseEven)
      (h := 2 * m + 3) (h' := 2 * m + 2) (inT := wallTape) (scrT := scrT)
      (outT := unaryTape (a + 1)) .left rfl rfl
    set scr1 : ℕ → Bool := Function.update scrT (2 * m + 2) false
    have herase : NonHaltRun (doubleAndSimulateITTM3 M n)
        ⟨stFix .unpEraseEven, 2 * m + 2, wallTape, scrT, unaryTape (a + 1)⟩
        ⟨stFix .unpRew1, 2 * m + 1, wallTape, scr1, unaryTape (a + 1)⟩ 1 :=
      run_work M n (stFix .unpRew1) (wallTape (2 * m + 2)) false (unaryTape (a + 1) (2 * m + 2))
        .left rfl rfl (Function.update_eq_self _ _) rfl (Function.update_eq_self _ _)
    have hscr1 : ∀ i, scr1 (2 * i + 2) = unaryTape m i := by
      intro i; dsimp only [scr1]
      rcases eq_or_ne i m with rfl | hne
      · simp
      · rw [Function.update_of_ne (by omega : 2 * i + 2 ≠ 2 * m + 2), hscr i]
        simp only [unaryTape_apply, decide_eq_decide]; omega
    have hrew1 := rewind_run M n .unpRew1 (stFix .unpScanOut)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (2 * m + 1) scr1 (unaryTape (a + 1))
    obtain ⟨_, hout⟩ := unpScanOut_run M n a scr1 1 (by omega) (by omega)
    have hrew2 := rewind_run M n .unpRew2 (stFix .unpStart)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) a scr1 (unaryTape (a + 2))
    have hstart := run_echo M n (s := Sum.inr (.fixed .unpStart)) (stFix .unpCheck) (h := 1)
      (h' := 2) (inT := wallTape) (scrT := scr1) (outT := unaryTape (a + 2)) .right rfl rfl
    obtain ⟨_, scrF, hrest⟩ := ih (a + 1) scr1 hscr1
    have hcat := ((((((hchk.trans hscan).trans hback).trans herase).trans hrew1).trans
      hout).trans hrew2).trans (hstart.trans hrest)
    exact ⟨_, scrF, by simpa [show a + 1 + m + 1 = a + (m + 1) + 1 by omega] using hcat⟩

private lemma phase3_run {C : ℕ} (M : ITTM3 C) (n p k : ℕ) {δ : Ordinal.{0}}
    (scrT outT : ℕ → Bool)
    (hδ : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) δ =
      ⟨stFix .rewindToWipe, p, wallTape, scrT, outT⟩)
    (hscr_even : ∀ i : ℕ, scrT (2 * i + 2) = unaryTape k i)
    (hprev : ∀ β < δ, ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) β).state ≠ .halt) :
    unaryTape (k + 1) ∈ (doubleAndSimulateITTM3 M n).evalPartFun (unaryTape 0) := by
  obtain ⟨hne3a, hcfgγ, hscr0, hscr_even'⟩ := phase3a_omega_wipe M n p k scrT outT hδ hscr_even
  set γ : Ordinal.{0} := δ + ((p + 1 : ℕ) : Ordinal.{0}) + Ordinal.omega0
  set scr1 : ℕ → Bool := Function.update scrT 0 true
  have hlimStep : NonHaltRun (doubleAndSimulateITTM3 M n)
      ⟨.limit, 0, wallTape, scr1, unaryTape 0⟩
      ⟨stFix .unpStart, 1, wallTape, scr1, unaryTape 1⟩ 1 := by
    refine NonHaltRun.single (by nofun) ?_
    rw [ITTM3.step_limit, doubleAndSimulateITTM3_trans_limit]
    simp only [hscr0, ↓reduceIte]
    exact ITTM3Config.ext rfl rfl (Function.update_eq_self _ _)
      (Function.update_eq_self_iff.mpr hscr0) (update_unaryTape_self 0)
  have hstart := run_echo M n (s := Sum.inr (.fixed .unpStart)) (stFix .unpCheck) (h := 1)
    (h' := 2) (inT := wallTape) (scrT := scr1) (outT := unaryTape 1) .right rfl rfl
  obtain ⟨tLoop, _, hloop⟩ := unpLoop_run M n k 0 scr1 hscr_even'
  obtain ⟨hfinal, hne3b⟩ := ((hlimStep.trans hstart).trans hloop).evalConfig_add hcfgγ
  rw [ITTM3.mem_evalPartFun_iff]
  refine ⟨γ + ((1 + 1 + tLoop : ℕ) : Ordinal.{0}), ?_, by rw [hfinal]; simp⟩
  rw [ITTM3.firstHaltsAt_iff]
  refine ⟨by rw [hfinal], fun β hβ ↦ ?_⟩
  by_cases hlt1 : β < δ
  · exact hprev β hlt1
  · by_cases hlt2 : β < γ
    · exact hne3a β (le_of_not_gt hlt1) hlt2
    · exact hne3b β (le_of_not_gt hlt2) hβ

end Phase3WipeAndUnpack

section MainTheorems

/-- **Main Track Simulation Theorem**: for any $C$-work-state $3$-tape ITTM `M : ITTM3 C` and any
$n, k \in \mathbb{N}$, if `M` halts on `unaryTape n` with output `unaryTape k`, then the explicit
$(n / 2 + \mathrm{doubleSimOverhead}(C))$-work-state machine `doubleAndSimulateITTM3 M n` halts on
the blank tape `unaryTape 0` with output `unaryTape (k + 1)`. -/
theorem unaryTape_succ_mem_doubleAndSimulateITTM3_evalPartFun
    {C : ℕ} (M : ITTM3 C) (n k : ℕ)
    (hk : unaryTape k ∈ M.evalPartFun (unaryTape n)) :
    unaryTape (k + 1) ∈ (doubleAndSimulateITTM3 M n).evalPartFun (unaryTape 0) := by
  rw [ITTM3.mem_evalPartFun_iff] at hk
  obtain ⟨α, ⟨hhaltα, hnoα⟩, hout⟩ := hk
  obtain ⟨t₀, ht₀⟩ := phase1_complete M n
  obtain ⟨ht0eq, hne_p1⟩ :=
    ht₀.evalConfig_add ((doubleAndSimulateITTM3 M n).evalConfig_zero (unaryTape 0))
  rw [zero_add] at ht0eq
  have hne_lt_t0 : ∀ β < (t₀ : Ordinal.{0}),
      ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) β).state ≠ .halt :=
    fun β hβ ↦ hne_p1 β bot_le (by simpa using hβ)
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlimα
  · have hinit : M.initState = .halt := by simpa using hhaltα
    have hk0 : k = 0 := unaryTape_injective (hout.symm.trans (by simp [ITTM3.evalConfig_zero]))
    subst hk0
    exact phase3_run M n 1 0 _ _ (by simpa [hinit] using ht0eq)
      (fun i ↦ by rw [encScratchTape_even]) hne_lt_t0
  · rw [Order.succ_eq_add_one] at hhaltα hnoα hout
    have hnoβ : ∀ η ≤ β, (M.evalConfig (unaryTape n) η).state ≠ .halt :=
      fun η hη ↦ hnoα η (Order.lt_succ_of_le hη)
    have hinit_ne : M.initState ≠ .halt := by simpa [ITTM3.evalConfig_zero] using hnoβ 0 bot_le
    obtain ⟨qa₀, hqa₀⟩ := active_state_of_ne_halt hinit_ne
    have ht0_ready : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) (t₀ : Ordinal.{0}) =
        ⟨stAux (.ready qa₀), 1, wallTape,
          encScratchTape (unaryTape 0) (unaryTape 0), encOutputTape (unaryTape n)⟩ := by
      rw [hqa₀] at ht0eq; cases qa₀ <;> exact ht0eq
    have hmatch0 : SimMatch M n t₀ 0 := by
      have ht0' : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)
          ((t₀ : Ordinal.{0}) + 5 * 0) =
          ⟨stAux (.ready qa₀), 1, wallTape,
            encScratchTape (unaryTape 0) (unaryTape 0), encOutputTape (unaryTape n)⟩ := by
        rw [mul_zero, add_zero]; exact ht0_ready
      dsimp only [SimMatch]
      exact ⟨by rw [ht0'], by rw [ht0']; simp [ITTM3.evalConfig_zero],
        by rw [ht0']; simp [ITTM3.evalConfig_zero],
        fun h ↦ (Order.not_isSuccLimit_bot h).elim, fun _ ↦
          ⟨qa₀, by simp [ITTM3.evalConfig_zero, hqa₀], by rw [ht0'],
            by rw [ht0']; simp [ITTM3.evalConfig_zero]⟩⟩
    have hmatch_le := phase2_simMatch_le M n t₀ hmatch0 hnoβ
    obtain ⟨⟨qa, _, hst, _, _, _, _, h4⟩, hne4⟩ := phase2_four_steps M n t₀ (hmatch_le β le_rfl)
    have hres1 : (M.trans qa _ _ _).1 = .halt := hst.symm.trans hhaltα
    have h4halt : (doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0)
        ((t₀ : Ordinal.{0}) + 5 * β + 4) =
        ⟨stFix .rewindToWipe, 2 * (M.evalConfig (unaryTape n) β).head + 1, wallTape,
          encScratchTape (M.evalConfig (unaryTape n) (β + 1)).scratchTape
            (M.evalConfig (unaryTape n) (β + 1)).outputTape,
          encOutputTape (M.evalConfig (unaryTape n) (β + 1)).inputTape⟩ := by
      rw [hres1] at h4; exact h4
    have hprev : ∀ ξ < (t₀ : Ordinal.{0}) + 5 * β + 4,
        ((doubleAndSimulateITTM3 M n).evalConfig (unaryTape 0) ξ).state ≠ .halt := by
      intro ξ hξ
      by_cases h1 : ξ < (t₀ : Ordinal.{0})
      · exact hne_lt_t0 ξ h1
      · by_cases h2 : ξ < (t₀ : Ordinal.{0}) + 5 * β
        · exact phase2_nonhalt_before M n t₀ hmatch_le hnoβ (le_of_not_gt h1) h2
        · have hge : (t₀ : Ordinal.{0}) + 5 * β ≤ ξ := le_of_not_gt h2
          obtain ⟨j, hj4, hj⟩ := exists_nat_lt_of_lt_natCast (k := 4)
            (by simpa using (Ordinal.sub_lt_of_le hge).2 hξ)
          rw [show ξ = (t₀ : Ordinal.{0}) + 5 * β + (j : Ordinal.{0}) by
            rw [← hj, Ordinal.add_sub_cancel_of_le hge]]
          exact hne4 j hj4
    exact phase3_run M n (2 * (M.evalConfig (unaryTape n) β).head + 1) k _ _ h4halt
      (fun i ↦ by rw [encScratchTape_even, hout]) hprev
  · exfalso
    have hlim_st := M.evalConfig_state_of_isSuccLimit (unaryTape n) hlimα
    rw [hhaltα] at hlim_st; exact absurd hlim_st (by nofun)

/-- Arithmetic threshold bound: for every $n \ge 2 \cdot \mathrm{doubleSimOverhead}(C)$,
$\lfloor n / 2 \rfloor + \mathrm{doubleSimOverhead}(C) \le n$. -/
theorem div_two_add_doubleSimOverhead_le {C n : ℕ} (hn : 2 * doubleSimOverhead C ≤ n) :
    n / 2 + doubleSimOverhead C ≤ n := by omega

/-- State-budget corollary via `ITTM3.castLE`: for any $C$-work-state $3$-tape ITTM `M : ITTM3 C`
and any $n \ge 2 \cdot \mathrm{doubleSimOverhead}(C)$, there exists an $n$-work-state $3$-tape ITTM
`N : ITTM3 n` such that `unaryTape (k + 1) ∈ N.evalPartFun (unaryTape 0)` whenever
`unaryTape k ∈ M.evalPartFun (unaryTape n)`. -/
theorem exists_ittm3_evalPartFun_unaryTape_succ
    {C : ℕ} (M : ITTM3 C) {n : ℕ} (hn : 2 * doubleSimOverhead C ≤ n) :
    ∃ N : ITTM3 n, ∀ k : ℕ,
      unaryTape k ∈ M.evalPartFun (unaryTape n) →
      unaryTape (k + 1) ∈ N.evalPartFun (unaryTape 0) := by
  refine ⟨(doubleAndSimulateITTM3 M n).castLE (div_two_add_doubleSimOverhead_le hn), fun k hk ↦ ?_⟩
  rw [ITTM3.evalPartFun_castLE]
  exact unaryTape_succ_mem_doubleAndSimulateITTM3_evalPartFun M n k hk

end MainTheorems

end
