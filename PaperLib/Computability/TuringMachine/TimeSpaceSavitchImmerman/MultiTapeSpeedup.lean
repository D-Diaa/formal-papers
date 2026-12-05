module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeTime
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hartmanis–Stearns Multi-Tape Linear Time Speedup

Formalization under standard Lean axioms of the Hartmanis–Stearns linear time speedup theorem
(`exists_multiTapeTM_time_compress`) compressing any deterministic `k`-work-tape Turing machine
by any integer factor `B ≥ 1` into a deterministic `(k + 1)`-work-tape machine running in
`2 * x.length + 7 * (T / B) + 12` steps.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exists_multiTapeTM_time_compress`: deterministic
  multi-tape linear time compression theorem.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

private lemma reachesWithin_map {α : Type u} {β : Type v} {R : α → α → Prop}
    {S : β → β → Prop} (f : α → β) (hf : ∀ x y, R x y → S (f x) (f y))
    {N : ℕ} {x y : α} (h : Relation.ReachesWithin R N x y) :
    Relation.ReachesWithin S N (f x) (f y) := by
  rcases Relation.reachesWithin_iff.mp h with ⟨m, hm, hex⟩
  refine Relation.reachesWithin_iff.mpr ⟨m, hm, ?_⟩
  clear hm h
  induction m generalizing y with
  | zero =>
    rw [(Relation.reachesExact_zero _ _ _).mp hex]
    exact (Relation.reachesExact_zero _ _ _).mpr rfl
  | succ m ih =>
    rcases (Relation.reachesExact_succ_right _ _ _ _).mp hex with ⟨z, hz, hs⟩
    exact (Relation.reachesExact_succ_right _ _ _ _).mpr ⟨f z, ih hz, hf z y hs⟩

private lemma acceptsInTime_mono {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {T₁ T₂ : ℕ} {x : List αΓ} (h : M.AcceptsInTime T₁ x) (hT : T₁ ≤ T₂) :
    M.AcceptsInTime T₂ x :=
  let ⟨c, hr, hc⟩ := h
  ⟨c, hr.mono hT (fun _ _ ↦ id), hc⟩

private lemma rejectsInTime_mono {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {T₁ T₂ : ℕ} {x : List αΓ} (h : M.RejectsInTime T₁ x) (hT : T₁ ≤ T₂) :
    M.RejectsInTime T₂ x :=
  let ⟨c, hr, hc⟩ := h
  ⟨c, hr.mono hT (fun _ _ ↦ id), hc⟩

private lemma accepts_of_acceptsInTime {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {T : ℕ} {x : List αΓ} (h : M.AcceptsInTime T x) : M.Accepts x :=
  let ⟨c, hr, hc⟩ := h
  ⟨c, Relation.ReachesWithin.reflTransGen hr, hc⟩

private lemma rejects_of_rejectsInTime {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {T : ℕ} {x : List αΓ} (h : M.RejectsInTime T x) : M.Rejects x :=
  let ⟨c, hr, hc⟩ := h
  ⟨c, Relation.ReachesWithin.reflTransGen hr, hc⟩


private instance instFintypeHeadMoveSpeed : Fintype HeadMove :=
  Fintype.ofEquiv (Fin 3)
    ⟨fun i ↦ match i.val with | 0 => .left | 1 => .stay | _ => .right,
     fun d ↦ match d with | .left => ⟨0, by omega⟩ | .stay => ⟨1, by omega⟩ | .right => ⟨2,
       by omega⟩,
     fun i ↦ by fin_cases i <;> rfl,
     fun d ↦ by cases d <;> rfl⟩

private def speedDiv (B : ℕ) (p : ℤ) : ℤ := p / (B : ℤ)

private def speedMod (B : ℕ) (hB : 0 < B) (p : ℤ) : Fin B :=
  ⟨(p % (B : ℤ)).toNat, by
    have := Int.emod_nonneg p (by omega : (B : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos p (by omega : (0 : ℤ) < B); omega⟩

private lemma speedCoord_eq {B : ℕ} (hB : 0 < B) (p : ℤ) :
    (B : ℤ) * speedDiv B p + ((speedMod B hB p).1 : ℤ) = p := by
  dsimp only [speedDiv, speedMod]
  have := Int.emod_nonneg p (by omega : (B : ℤ) ≠ 0)
  have := Int.mul_ediv_add_emod p (B : ℤ); omega

private lemma speed_div_mod_unique {B : ℕ} (hB : 0 < B) (q : ℤ) (r : Fin B) :
    speedDiv B ((B : ℤ) * q + (r.1 : ℤ)) = q ∧ speedMod B hB ((B : ℤ) * q + (r.1 : ℤ)) = r := by
  have hBz : (0 : ℤ) < B := by omega
  have hr0 : (0 : ℤ) ≤ r.1 := Int.natCast_nonneg r.1
  have hrlt : (r.1 : ℤ) < B := Int.ofNat_lt.mpr r.isLt
  have hsum : (B : ℤ) * q + (r.1 : ℤ) = (r.1 : ℤ) + (B : ℤ) * q := by ring
  exact ⟨by dsimp only [speedDiv]; rw [hsum, Int.add_mul_ediv_left _ _ hBz.ne',
      Int.ediv_eq_zero_of_lt hr0 hrlt, zero_add],
    Fin.ext (by dsimp only [speedMod]; rw [hsum, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hr0 hrlt, Int.toNat_natCast])⟩

private abbrev SpeedInCell := Option Bool × Bool × Bool

private abbrev SpeedInBlock (B : ℕ) := Fin B → Option SpeedInCell

private abbrev SpeedWorkBlock (Γ : Type) (B : ℕ) := Fin B → Option Γ

private def speedEncIn (input : List Bool) (p : ℤ) : Option SpeedInCell :=
  if p = (input.length : ℤ) then some (none, decide (input.length = 0), true)
  else if h : 0 ≤ p ∧ p < (input.length : ℤ) then
    some (some (input[p.toNat]'(by omega)), decide (p = 0), false)
  else none

private noncomputable def normInBlock {B : ℕ} (tbl : SpeedInBlock B) : Option (SpeedInBlock B) :=
  let _ := Classical.propDecidable; if ∃ off : Fin B, (tbl off).isSome then some tbl else none

private noncomputable def normWorkBlock {Γ : Type} {B : ℕ} (tbl : SpeedWorkBlock Γ B) :
    Option (SpeedWorkBlock Γ B) :=
  let _ := Classical.propDecidable; if ∃ off : Fin B, (tbl off).isSome then some tbl else none

private noncomputable def encInBlock (B : ℕ) (input : List Bool) (b : ℤ) :
    Option (SpeedInBlock B) := normInBlock fun off ↦ speedEncIn input ((B : ℤ) * b + (off.1 : ℤ))

private noncomputable def encWorkBlock {Γ : Type} (B : ℕ) (f : ℤ → Option Γ) (b : ℤ) :
    Option (SpeedWorkBlock Γ B) := normWorkBlock fun off ↦ f ((B : ℤ) * b + (off.1 : ℤ))

private def read3In {B : ℕ} (in3 : Fin 3 → Option (SpeedInBlock B)) (z : ℤ) :
    Option SpeedInCell :=
  if h0 : 0 ≤ z ∧ z < (B : ℤ) then (in3 0).bind fun tbl ↦ tbl ⟨z.toNat, by omega⟩
  else if h1 : (B : ℤ) ≤ z ∧ z < (2 * B : ℤ) then
    (in3 1).bind fun tbl ↦ tbl ⟨(z - B).toNat, by omega⟩
  else if h2 : (2 * B : ℤ) ≤ z ∧ z < (3 * B : ℤ) then
    (in3 2).bind fun tbl ↦ tbl ⟨(z - 2 * B).toNat, by omega⟩
  else none

private def read3Work {Γ : Type} {B : ℕ} (w3 : Fin 3 → Option (SpeedWorkBlock Γ B)) (z : ℤ) :
    Option Γ :=
  if h0 : 0 ≤ z ∧ z < (B : ℤ) then (w3 0).bind fun tbl ↦ tbl ⟨z.toNat, by omega⟩
  else if h1 : (B : ℤ) ≤ z ∧ z < (2 * B : ℤ) then
    (w3 1).bind fun tbl ↦ tbl ⟨(z - B).toNat, by omega⟩
  else if h2 : (2 * B : ℤ) ≤ z ∧ z < (3 * B : ℤ) then
    (w3 2).bind fun tbl ↦ tbl ⟨(z - 2 * B).toNat, by omega⟩
  else none

private noncomputable def extract3Work {Γ : Type} {B : ℕ} (f : ℤ → Option Γ) :
    Fin 3 → Option (SpeedWorkBlock Γ B)
  | 0 => normWorkBlock fun off ↦ f (off.1 : ℤ)
  | 1 => normWorkBlock fun off ↦ f ((B : ℤ) + off.1)
  | _ => normWorkBlock fun off ↦ f ((2 * B : ℤ) + off.1)

private inductive SpeedQ (Q : Type) (k B : ℕ) (Γ : Type) : Type
  | copyIn (off : Fin B) (buf : SpeedInBlock B) (isZero : Bool)
  | rewindIn
  | sim (phase : Fin 7) (q : Q) (inOff : Fin B) (wOff : Fin k → Fin B)
      (dInB : HeadMove) (dWB : Fin k → HeadMove)
      (in3 : Fin 3 → Option (SpeedInBlock B)) (w3 : Fin k → Fin 3 → Option (SpeedWorkBlock Γ B))
  | halt (acc : Bool)

private instance instFintypeSpeedQ (Q : Type) (k B : ℕ) (Γ : Type)
    [Fintype Q] [Fintype Γ] : Fintype (SpeedQ Q k B Γ) :=
  let T₁ := Fin B × SpeedInBlock B × Bool
  let T₂ := Unit
  let T₃ := Fin 7 × Q × Fin B × (Fin k → Fin B) × HeadMove × (Fin k → HeadMove) ×
    (Fin 3 → Option (SpeedInBlock B)) × (Fin k → Fin 3 → Option (SpeedWorkBlock Γ B))
  let T₄ := Bool
  Fintype.ofEquiv (T₁ ⊕ T₂ ⊕ T₃ ⊕ T₄)
    ⟨fun x ↦ match x with
       | .inl (off, buf, z) => .copyIn off buf z
       | .inr (.inl ()) => .rewindIn
       | .inr (.inr (.inl (ph, q, io, wo, dI, dW, i3, w3))) =>
           .sim ph q io wo dI dW i3 w3
       | .inr (.inr (.inr b)) => .halt b,
     fun x ↦ match x with
       | .copyIn off buf z => .inl (off, buf, z)
       | .rewindIn => .inr (.inl ())
       | .sim ph q io wo dI dW i3 w3 => .inr (.inr (.inl (ph, q, io, wo, dI, dW, i3, w3)))
       | .halt b => .inr (.inr (.inr b)),
     fun x ↦ by
       rcases x with ⟨_, _, _⟩ | (⟨⟩ | (⟨_, _, _, _, _, _, _, _⟩ | _)) <;> rfl,
     fun x ↦ by cases x <;> rfl⟩

private def speedBatchStep {k : ℕ} {Q Γ : Type}
    (accSet rejSet : Set Q) [DecidablePred (· ∈ accSet)] [DecidablePred (· ∈ rejSet)]
    (δ : Q → Option Bool → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    (inWin : ℤ → Option SpeedInCell)
    (st : Q × ℤ × (Fin k → ℤ) × (Fin k → ℤ → Option Γ)) :
    Q × ℤ × (Fin k → ℤ) × (Fin k → ℤ → Option Γ) :=
  let (q, inP, wP, wF) := st
  if q ∈ accSet ∨ q ∈ rejSet then st
  else
    let cell := inWin inP
    let a : Option Bool := cell.bind Prod.fst
    let atStart : Bool := (cell.map fun c ↦ c.2.1).getD false
    let atEnd : Bool := (cell.map fun c ↦ c.2.2).getD false
    let r := δ q a (fun i ↦ wF i (wP i))
    let inP' : ℤ := match r.2.2.1 with
      | .left => if atStart then inP else inP - 1
      | .stay => inP
      | .right => if atEnd then inP else inP + 1
    (r.1, inP', fun i ↦ wP i + (r.2.2.2 i).toInt,
      fun i ↦ Function.update (wF i) (wP i) (r.2.1 i))

private lemma speedEncIn_at_nonneg (input : List Bool) (p : ℕ) (hp : p ≤ input.length) :
    let cell := speedEncIn input (p : ℤ)
    cell.bind Prod.fst = input[p]? ∧
    (cell.map fun c ↦ c.2.1).getD false = decide (p = 0) ∧
    (cell.map fun c ↦ c.2.2).getD false = decide (p = input.length) := by
  dsimp only [speedEncIn]
  by_cases hlen : (p : ℤ) = (input.length : ℤ)
  · have hpeq : p = input.length := by omega
    subst hpeq
    simp
  · have hlt : p < input.length := by omega
    have hcond : 0 ≤ (p : ℤ) ∧ (p : ℤ) < (input.length : ℤ) := by omega
    simp only [hlen, ↓reduceIte, hcond, Int.toNat_natCast, List.getElem?_eq_getElem hlt]
    simp [show p ≠ input.length from hlt.ne]

private def speedBlockMove (B : ℕ) (hB : 0 < B) (z : ℤ) : HeadMove × Fin B :=
  if _h0 : z < (B : ℤ) then
    (.left, ⟨min (B - 1) z.toNat, by omega⟩)
  else if _h1 : z < (2 * B : ℤ) then
    (.stay, ⟨min (B - 1) (z - B).toNat, by omega⟩)
  else
    (.right, ⟨min (B - 1) (z - 2 * B).toNat, by omega⟩)

private lemma speedBlockMove_spec {B : ℕ} (hB : 0 < B) {b : ℤ} {z : ℤ}
    (hz0 : 0 ≤ z) (hz3 : z < (3 * B : ℤ)) :
    let bm := speedBlockMove B hB z
    (B : ℤ) * (b + bm.1.toInt) + (bm.2.1 : ℤ) = (B : ℤ) * b - (B : ℤ) + z := by
  dsimp only [speedBlockMove]
  split_ifs with h0 h1
  · simp only [HeadMove.toInt_left, Nat.cast_min]
    have hmul : (B : ℤ) * (b + -1) = (B : ℤ) * b - (B : ℤ) := by ring
    omega
  · simp only [HeadMove.toInt_stay, Nat.cast_min]
    have hmul : (B : ℤ) * (b + 0) = (B : ℤ) * b := by ring
    omega
  · simp only [HeadMove.toInt_right, Nat.cast_min]
    have hmul : (B : ℤ) * (b + 1) = (B : ℤ) * b + (B : ℤ) := by ring
    omega

private lemma speedBatchStep_halt {k : ℕ} {Q Γ : Type}
    (accSet rejSet : Set Q) [DecidablePred (· ∈ accSet)] [DecidablePred (· ∈ rejSet)]
    (δ : Q → Option Bool → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    (inWin : ℤ → Option SpeedInCell)
    (t : ℕ) (st : Q × ℤ × (Fin k → ℤ) × (Fin k → ℤ → Option Γ))
    (hh : st.1 ∈ accSet ∨ st.1 ∈ rejSet) :
    (speedBatchStep accSet rejSet δ inWin)^[t] st = st := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases st with ⟨q, inP, wP, wF⟩
    simp only [speedBatchStep, hh, ↓reduceIte]

private noncomputable def speedDetStep {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (accSet rejSet : Set Q) (hdisj : Disjoint accSet rejSet)
    (δ : Q → Option Bool → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    (input : List Bool)
    (c : (MultiTapeTM.ofDet Q q₀ accSet rejSet hdisj δ).Cfg input) :
    (MultiTapeTM.ofDet Q q₀ accSet rejSet hdisj δ).Cfg input :=
  let _ : Decidable (c.q ∈ accSet ∨ c.q ∈ rejSet) := Classical.propDecidable _
  if c.q ∈ accSet ∨ c.q ∈ rejSet then c
  else
    let r := δ c.q (input[c.inPos]?) (fun i ↦ c.work i (c.workPos i))
    ⟨r.1, r.2.2.1.moveNat c.inPos input.length, HeadMove.moveNat_le c.inPos_le _,
      fun i ↦ Function.update (c.work i) (c.workPos i) (r.2.1 i),
      fun i ↦ c.workPos i + (r.2.2.2 i).toInt⟩

private lemma speedDetStep_halt {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q] {q₀ : Q}
    {accSet rejSet : Set Q} {hdisj : Disjoint accSet rejSet}
    {δ : Q → Option Bool → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)}
    {input : List Bool} (t : ℕ)
    (c : (MultiTapeTM.ofDet Q q₀ accSet rejSet hdisj δ).Cfg input)
    (hh : c.q ∈ accSet ∨ c.q ∈ rejSet) :
    (speedDetStep q₀ accSet rejSet hdisj δ input)^[t] c = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only [speedDetStep]
    rw [ite_eq_left hh]

private lemma speedDetStep_eq {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (accSet rejSet : Set Q) (hdisj : Disjoint accSet rejSet)
    (δ : Q → Option Bool → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    (input : List Bool) (c : (MultiTapeTM.ofDet Q q₀ accSet rejSet hdisj δ).Cfg input)
    (q : Q) (hq : q = c.q) (hnh : ¬ (c.q ∈ accSet ∨ c.q ∈ rejSet)) :
    let r := δ q (input[c.inPos]?) (fun i ↦ c.work i (c.workPos i))
    speedDetStep q₀ accSet rejSet hdisj δ input c =
      ⟨r.1, r.2.2.1.moveNat c.inPos input.length, HeadMove.moveNat_le c.inPos_le _,
        fun i ↦ Function.update (c.work i) (c.workPos i) (r.2.1 i),
        fun i ↦ c.workPos i + (r.2.2.2 i).toInt⟩ := by
  dsimp only [speedDetStep]
  rw [ite_eq_right hnh]
  have hδ : δ (c.q : Q) (input[c.inPos]?) (fun i ↦ c.work i (c.workPos i)) =
      δ q (input[c.inPos]?) (fun i ↦ c.work i (c.workPos i)) :=
    congrArg (fun x ↦ δ x _ _) hq.symm
  apply MultiTapeTM.Cfg.ext
  · exact congrArg Prod.fst hδ
  · exact congrArg (fun p ↦ p.2.2.1.moveNat c.inPos input.length) hδ
  · funext i z; exact congrArg (fun p ↦ Function.update (c.work i) (c.workPos i) (p.2.1 i) z) hδ
  · funext i; exact congrArg (fun p ↦ c.workPos i + (p.2.2.2 i).toInt) hδ

private lemma speedDetStep_reachesWithin_iff {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (accSet rejSet : Set Q) (hdisj : Disjoint accSet rejSet)
    (δ : Q → Option Bool → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    (input : List Bool) (T : ℕ) (qSet : Set Q) (hqSub : qSet = accSet ∨ qSet = rejSet) :
    let M := MultiTapeTM.ofDet Q q₀ accSet rejSet hdisj δ
    (∃ c, Relation.ReachesWithin (M.Step input) T (M.initCfg input) c ∧ c.q ∈ qSet) ↔
      ((speedDetStep q₀ accSet rejSet hdisj δ input)^[T] (M.initCfg input)).q ∈ qSet := by
  classical
  intro M
  have hstep_iff : ∀ c₁ c₂ : M.Cfg input,
      M.Step input c₁ c₂ ↔ c₁.q ∉ accSet ∧ c₁.q ∉ rejSet ∧
        speedDetStep q₀ accSet rejSet hdisj δ input c₁ = c₂ := by
    intro c₁ c₂
    constructor
    · rintro ⟨hna, hnr, w', dIn, dW, htr, hin, hpos, hwork⟩
      refine ⟨hna, hnr, ?_⟩
      dsimp only [speedDetStep]
      rw [ite_eq_right (fun h ↦ h.elim hna hnr)]
      have htr' : δ c₁.q input[c₁.inPos]? (fun i ↦ c₁.work i (c₁.workPos i)) =
          (c₂.q, w', dIn, dW) := htr
      apply MultiTapeTM.Cfg.ext
      · exact congrArg Prod.fst htr'
      · exact (congrArg (fun p ↦ p.2.2.1.moveNat c₁.inPos input.length) htr').trans hin.symm
      · funext i j
        exact (congrArg (fun p ↦ Function.update (c₁.work i) (c₁.workPos i) (p.2.1 i) j)
          htr').trans (congrFun (hwork i) j).symm
      · funext i
        exact (congrArg (fun p ↦ c₁.workPos i + (p.2.2.2 i).toInt) htr').trans (hpos i).symm
    · rintro ⟨hna, hnr, rfl⟩
      dsimp only [speedDetStep]
      rw [ite_eq_right (fun h ↦ h.elim hna hnr)]
      exact ⟨hna, hnr, _, _, _, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  constructor
  · rintro ⟨c, hr, hc⟩
    rcases Relation.reachesWithin_iff.mp hr with ⟨m, hm, hex⟩
    have heq : (speedDetStep q₀ accSet rejSet hdisj δ input)^[m] (M.initCfg input) = c := by
      clear hc hm hr
      induction m generalizing c with
      | zero => exact (Relation.reachesExact_zero _ _ _).mp hex
      | succ m ih =>
        rcases (Relation.reachesExact_succ_right _ _ _ _).mp hex with ⟨z, hz, hs⟩
        rw [Function.iterate_succ_apply', ih z hz, ((hstep_iff z c).mp hs).2.2]
    have hsplit : (speedDetStep q₀ accSet rejSet hdisj δ input)^[T] (M.initCfg input) =
        (speedDetStep q₀ accSet rejSet hdisj δ input)^[T - m] c := by
      conv_lhs => rw [← show (T - m) + m = T by omega, Function.iterate_add_apply, heq]
    have hhc : c.q ∈ accSet ∨ c.q ∈ rejSet := hqSub.elim (fun h ↦ Or.inl (h ▸ hc))
      (fun h ↦ Or.inr (h ▸ hc))
    rw [hsplit, speedDetStep_halt (T - m) c hhc]; exact hc
  · intro hq
    have hreach : ∀ m : ℕ,
        ((speedDetStep q₀ accSet rejSet hdisj δ input)^[m] (M.initCfg input)).q ∈ qSet →
        ∃ t ≤ m, Relation.ReachesExact (M.Step input) t (M.initCfg input)
          ((speedDetStep q₀ accSet rejSet hdisj δ input)^[t] (M.initCfg input)) ∧
          ((speedDetStep q₀ accSet rejSet hdisj δ input)^[t] (M.initCfg input)).q ∈ qSet := by
      intro m hm
      induction m with
      | zero => exact ⟨0, le_rfl, (Relation.reachesExact_zero _ _ _).mpr rfl, hm⟩
      | succ m ih =>
        by_cases hprev :
            ((speedDetStep q₀ accSet rejSet hdisj δ input)^[m] (M.initCfg input)).q ∈ qSet
        · rcases ih hprev with ⟨t, ht, hre, hqt⟩; exact ⟨t, by omega, hre, hqt⟩
        · have hle : ∀ t ≤ m,
              ((speedDetStep q₀ accSet rejSet hdisj δ input)^[t] (M.initCfg input)).q ∉ accSet ∧
              ((speedDetStep q₀ accSet rejSet hdisj δ input)^[t] (M.initCfg input)).q ∉ rejSet := by
            intro t ht; by_contra hbad
            have hor :
                ((speedDetStep q₀ accSet rejSet hdisj δ input)^[t] (M.initCfg input)).q ∈ accSet ∨
                ((speedDetStep q₀ accSet rejSet hdisj δ input)^[t] (M.initCfg input)).q ∈
                  rejSet := by
              tauto
            have hfix : (speedDetStep q₀ accSet rejSet hdisj δ input)^[m] (M.initCfg input) =
                (speedDetStep q₀ accSet rejSet hdisj δ input)^[t] (M.initCfg input) := by
              rw [← show (m - t) + t = m by omega, Function.iterate_add_apply,
                speedDetStep_halt (m - t) _ hor]
            have hfix1 :
                (speedDetStep q₀ accSet rejSet hdisj δ input)^[m + 1] (M.initCfg input) =
                (speedDetStep q₀ accSet rejSet hdisj δ input)^[t] (M.initCfg input) := by
              have hs1 := speedDetStep_halt (q₀ := q₀) (hdisj := hdisj) (δ := δ) (input := input)
                1 _ hor
              rw [Function.iterate_one] at hs1
              rw [Function.iterate_succ_apply', hfix, hs1]
            rcases hqSub with rfl | rfl
            · rcases hor with ha | hr
              · exact hprev (hfix ▸ ha)
              · exact Set.disjoint_right.mp hdisj hr (hfix1 ▸ hm)
            · rcases hor with ha | hr
              · exact Set.disjoint_left.mp hdisj ha (hfix1 ▸ hm)
              · exact hprev (hfix ▸ hr)
          have hnm := hle m le_rfl
          have hre_all : ∀ k : ℕ,
              (∀ t < k, ((speedDetStep q₀ accSet rejSet hdisj δ input)^[t]
                (M.initCfg input)).q ∉ accSet ∧
                ((speedDetStep q₀ accSet rejSet hdisj δ input)^[t]
                (M.initCfg input)).q ∉ rejSet) →
              Relation.ReachesExact (M.Step input) k (M.initCfg input)
                ((speedDetStep q₀ accSet rejSet hdisj δ input)^[k] (M.initCfg input)) := by
            intro k; induction k with
            | zero => intro _; exact (Relation.reachesExact_zero _ _ _).mpr rfl
            | succ k' ihk =>
              intro hnh
              have hnk := hnh k' (Nat.lt_succ_self k')
              refine (Relation.reachesExact_succ_right _ _ _ _).mpr
                ⟨_, ihk (fun t ht ↦ hnh t (by omega)), (hstep_iff _ _).mpr ⟨hnk.1, hnk.2, ?_⟩⟩
              rw [Function.iterate_succ_apply']
          have hre_m := hre_all m (fun t ht ↦ hle t (Nat.le_of_lt ht))
          refine ⟨m + 1, le_rfl, (Relation.reachesExact_succ_right _ _ _ _).mpr
            ⟨_, hre_m, (hstep_iff _ _).mpr ⟨hnm.1, hnm.2,
              (Function.iterate_succ_apply' _ _ _).symm⟩⟩,
            hm⟩
    rcases hreach T hq with ⟨t, ht, hre, hqt⟩
    exact ⟨_, Relation.reachesWithin_iff.mpr ⟨t, ht, hre⟩, hqt⟩

/-- **Hartmanis–Stearns Linear Time Speedup (`MultiTapeTM`)**: for any deterministic `k`-tape
machine `M` over a finite alphabet `Γ` and any compression block size `B ≥ 1`, there exists a
deterministic `(k + 1)`-tape machine `M'` simulating `T` steps of `M` in at most
`2 * x.length + 7 * (T / B) + 12` steps. -/
theorem exists_multiTapeTM_time_compress {k : ℕ} {Γ : Type} [Finite Γ]
    (M : MultiTapeTM k Bool Γ) (hdet : M.IsDeterministic) (B : ℕ) (hB : 1 ≤ B) :
    ∃ (Γ' : Type) (_ : Finite Γ') (M' : MultiTapeTM (k + 1) Bool Γ'),
      M'.IsDeterministic ∧
      ∀ (T : ℕ) (x : List Bool),
        (M.AcceptsInTime T x → M'.AcceptsInTime (2 * x.length + 7 * (T / B) + 12) x) ∧
        (M.RejectsInTime T x → M'.RejectsInTime (2 * x.length + 7 * (T / B) + 12) x) := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  have hB0 : 0 < B := hB
  let δM : M.Q → Option Bool → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove) := fun q a w ↦
    if h : ∃ q' w' dIn dW, M.trans q a w q' w' dIn dW then
      let q' := h.choose; let h1 := h.choose_spec
      let w' := h1.choose; let h2 := h1.choose_spec
      (q', w', h2.choose, h2.choose_spec.choose)
    else (q, w, .stay, fun _ ↦ .stay)
  have hδM : ∀ q a w q' w' dIn dW, M.trans q a w q' w' dIn dW → δM q a w = (q', w', dIn, dW) := by
    intro q a w q' w' dIn dW htr
    have hex : ∃ q' w' dIn dW, M.trans q a w q' w' dIn dW := ⟨q', w', dIn, dW, htr⟩
    simp only [δM, hex, ↓reduceDIte]
    have htr' := hex.choose_spec.choose_spec.choose_spec.choose_spec
    rcases hdet _ _ _ _ _ _ _ _ _ _ _ htr' htr with ⟨rfl, rfl, rfl, rfl⟩; rfl
  let Γ' := SpeedInBlock B ⊕ SpeedWorkBlock Γ B
  let Q' := SpeedQ M.Q k B Γ
  let defIn3 : Fin 3 → Option (SpeedInBlock B) := fun _ ↦ none
  let defW3 : Fin k → Fin 3 → Option (SpeedWorkBlock Γ B) := fun _ _ ↦ none
  let unpackIn : Option Γ' → Option (SpeedInBlock B) := fun o ↦
    o.bind (Sum.elim some (fun _ ↦ none))
  let unpackW : Option Γ' → Option (SpeedWorkBlock Γ B) := fun o ↦
    o.bind (Sum.elim (fun _ ↦ none) some)
  let δ' : Q' → Option Bool → (Fin (k + 1) → Option Γ') →
      Q' × (Fin (k + 1) → Option Γ') × HeadMove × (Fin (k + 1) → HeadMove) := fun q a w ↦
    match q with
    | .copyIn off buf isZero =>
      match a with
      | some b =>
        let buf' := Function.update buf off (some (some b, isZero, false))
        if h : off.1 + 1 < B then
          (.copyIn ⟨off.1 + 1, h⟩ buf' false, w, .right, fun _ ↦ .stay)
        else
          (.copyIn ⟨0, hB0⟩ (fun _ ↦ none) false,
           Function.update w 0 ((normInBlock buf').map Sum.inl),
           .right, Fin.cases .right fun _ ↦ .stay)
      | none =>
        let buf' := Function.update buf off (some (none, isZero, true))
        (.rewindIn, Function.update w 0 ((normInBlock buf').map Sum.inl),
         .stay, fun _ ↦ .stay)
    | .rewindIn =>
      let atZero : Bool := match unpackIn (w 0) with
        | some tbl => match tbl ⟨0, hB0⟩ with | some (_, true, _) => true | _ => false
        | none => false
      if atZero then
        (if M.q₀ ∈ M.accept then .halt true
         else if M.q₀ ∈ M.reject then .halt false
         else .sim 0 M.q₀ ⟨0, hB0⟩ (fun _ ↦ ⟨0, hB0⟩) .stay (fun _ ↦ .stay) defIn3 defW3,
         w, .stay, fun _ ↦ .stay)
      else
        (.rewindIn, w, .stay, Fin.cases .left fun _ ↦ .stay)
    | .sim ph qm inOff wOff dInB dWB in3 w3 =>
      match ph.val with
      | 0 => (.sim 1 qm inOff wOff dInB dWB in3 w3, w, .stay, fun _ ↦ .left)
      | 1 =>
        let in3' := Function.update in3 0 (unpackIn (w 0))
        let w3' := fun i ↦ Function.update (w3 i) 0 (unpackW (w i.succ))
        (.sim 2 qm inOff wOff dInB dWB in3' w3', w, .stay, fun _ ↦ .right)
      | 2 =>
        let in3' := Function.update in3 1 (unpackIn (w 0))
        let w3' := fun i ↦ Function.update (w3 i) 1 (unpackW (w i.succ))
        (.sim 3 qm inOff wOff dInB dWB in3' w3', w, .stay, fun _ ↦ .right)
      | 3 =>
        let in3F := Function.update in3 2 (unpackIn (w 0))
        let w3F := fun i ↦ Function.update (w3 i) 2 (unpackW (w i.succ))
        let inWin := read3In in3F
        let wWin : Fin k → ℤ → Option Γ := fun i ↦ read3Work (w3F i)
        let st₀ := (qm, (B : ℤ) + (inOff.1 : ℤ), fun i ↦ (B : ℤ) + ((wOff i).1 : ℤ), wWin)
        let stB := (speedBatchStep M.accept M.reject δM inWin)^[B] st₀
        if stB.1 ∈ M.accept then
          (.halt true, w, .stay, fun _ ↦ .stay)
        else if stB.1 ∈ M.reject then
          (.halt false, w, .stay, fun _ ↦ .stay)
        else
          let in3Out := in3F
          let w3Out := fun i ↦ extract3Work (stB.2.2.2 i)
          let bmIn := speedBlockMove B hB0 stB.2.1
          let bmW := fun i ↦ speedBlockMove B hB0 (stB.2.2.1 i)
          (.sim 4 stB.1 bmIn.2 (fun i ↦ (bmW i).2) bmIn.1 (fun i ↦ (bmW i).1) in3Out w3Out,
           Fin.cases ((in3Out 2).map Sum.inl) (fun i ↦ (w3Out i 2).map Sum.inr),
           .stay, fun _ ↦ .left)
      | 4 =>
        (.sim 5 qm inOff wOff dInB dWB in3 w3,
         Fin.cases ((in3 1).map Sum.inl) (fun i ↦ (w3 i 1).map Sum.inr),
         .stay, fun _ ↦ .left)
      | 5 =>
        (.sim 6 qm inOff wOff dInB dWB in3 w3,
         Fin.cases ((in3 0).map Sum.inl) (fun i ↦ (w3 i 0).map Sum.inr),
         .stay, fun _ ↦ .right)
      | _ =>
        (.sim 0 qm inOff wOff .stay (fun _ ↦ .stay) defIn3 defW3, w, .stay, Fin.cases dInB dWB)
    | .halt b => (.halt b, w, .stay, fun _ ↦ .stay)
  let _ := M.qFin; let _ := M.qDec; let _ := Classical.decEq Q'
  let q₀' : Q' := .copyIn ⟨0, hB0⟩ (fun _ ↦ none) true
  let acc' : Set Q' := {.halt true}
  let rej' : Set Q' := {.halt false}
  have hdisj' : Disjoint acc' rej' := by
    simp only [acc', rej', Set.disjoint_singleton]
    intro h; cases h
  let M' : MultiTapeTM (k + 1) Bool Γ' := MultiTapeTM.ofDet Q' q₀' acc' rej' hdisj' δ'
  refine ⟨Γ', inferInstance, M', MultiTapeTM.isDeterministic_ofDet _ _ _ _ _ _, fun T x ↦ ?_⟩
  let MBase := MultiTapeTM.ofDet M.Q M.q₀ M.accept M.reject M.disjoint_accept_reject δM
  have hbase_eq : ∀ q a w q' w' dIn dW, M.trans q a w q' w' dIn dW →
      MBase.trans q a w q' w' dIn dW := hδM
  let step' := speedDetStep q₀' acc' rej' hdisj' δ' x
  have hcopy_spec : ∃ tCopy ≤ x.length + 1,
      let c := step'^[tCopy] (M'.initCfg x)
      c.q = .rewindIn ∧ c.workPos 0 = (speedDiv B (x.length : ℤ)) ∧
      (∀ i : Fin k, c.workPos i.succ = 0 ∧ c.work i.succ = fun _ ↦ none) ∧
      (∀ b : ℤ, c.work 0 b = (encInBlock B x b).map Sum.inl) := by
    have hinv : ∀ (m : ℕ), m ≤ x.length →
        let c := step'^[m] (M'.initCfg x)
        let off := speedMod B hB0 (m : ℤ)
        let blk := speedDiv B (m : ℤ)
        c.q = .copyIn off
          (fun j ↦ if (j.1 : ℤ) < (off.1 : ℤ) then speedEncIn x ((B : ℤ) * blk + (j.1 : ℤ))
            else none)
          (decide (m = 0)) ∧
        c.inPos = m ∧ c.workPos 0 = blk ∧
        (∀ i : Fin k, c.workPos i.succ = 0 ∧ c.work i.succ = fun _ ↦ none) ∧
        (∀ b : ℤ, c.work 0 b =
          if b < blk ∧ 0 ≤ b then (encInBlock B x b).map Sum.inl else none) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨?_, rfl, ?_, fun i ↦ ⟨rfl, rfl⟩, fun b ↦ ?_⟩
        · have hmod0 : speedMod B hB0 ((0 : ℕ) : ℤ) = ⟨0, hB0⟩ :=
            Fin.ext (by simp [speedMod])
          have hdiv0 : speedDiv B ((0 : ℕ) : ℤ) = 0 := by simp [speedDiv]
          rw [hmod0, hdiv0]
          exact congrArg (fun f ↦ SpeedQ.copyIn ⟨0, hB0⟩ f true) (funext fun j ↦ by simp)
        · simp [speedDiv]
        · have hdiv0 : speedDiv B ((0 : ℕ) : ℤ) = 0 := by simp [speedDiv]
          rw [hdiv0]
          simp [show ¬ (b < 0 ∧ 0 ≤ b) by omega]
      | succ m ih =>
        rcases ih (by omega) with ⟨hqm, hinm, hwp0, hwpi, hw0⟩
        have hltm : m < x.length := hm
        have hstepm : step'^[m + 1] (M'.initCfg x) = step' (step'^[m] (M'.initCfg x)) :=
          Function.iterate_succ_apply' _ _ _
        set c := step'^[m] (M'.initCfg x)
        have hnh : ¬ (c.q ∈ acc' ∨ c.q ∈ rej') := by
          rw [hqm]; rintro (h | h) <;> cases h
        rw [hstepm]; dsimp only [step', speedDetStep]
        rw [ite_eq_right hnh]; dsimp only; rw [hqm, hinm]
        simp only [List.getElem?_eq_getElem hltm, δ']
        set off := speedMod B hB0 (m : ℤ)
        set blk := speedDiv B (m : ℤ)
        have hcoord : (B : ℤ) * blk + (off.1 : ℤ) = (m : ℤ) := speedCoord_eq hB0 (m : ℤ)
        have hm1_eq : (m + 1 : ℤ) = (B : ℤ) * blk + ((off.1 + 1 : ℕ) : ℤ) := by
          push_cast; linarith
        have hcell : speedEncIn x ((B : ℤ) * blk + (off.1 : ℤ)) =
            some (some (x[m]'hltm), decide (m = 0), false) := by
          rw [hcoord]
          dsimp only [speedEncIn]
          have hne : (m : ℤ) ≠ (x.length : ℤ) := by omega
          have hbd : 0 ≤ (m : ℤ) ∧ (m : ℤ) < (x.length : ℤ) := by omega
          simp [hne, hbd]
        by_cases hoff_lt : off.1 + 1 < B
        · have hdm : speedDiv B ((m + 1 : ℕ) : ℤ) = blk ∧
              speedMod B hB0 ((m + 1 : ℕ) : ℤ) = ⟨off.1 + 1, hoff_lt⟩ := by
            have harg : (B : ℤ) * blk + ((⟨off.1 + 1, hoff_lt⟩ : Fin B).1 : ℤ) =
              ((m + 1 : ℕ) : ℤ) := by
              dsimp only; push_cast; linarith
            rw [← harg]; exact speed_div_mod_unique hB0 blk ⟨off.1 + 1, hoff_lt⟩
          simp only [hoff_lt, ↓reduceDIte, HeadMove.moveNat_right,
            HeadMove.toInt_stay, add_zero, Function.update_eq_self]
          refine ⟨?_, ?_, ?_, fun i ↦ ?_, fun b ↦ ?_⟩
          · rw [hdm.1, hdm.2]; congr 1
            · funext j; dsimp only
              by_cases hj : j = off
              · subst hj; rw [Function.update_self, ite_eq_left_iff.mpr (by omega), hcell]
              · rw [Function.update_of_ne hj]
                by_cases hjlt : (j.1 : ℤ) < (off.1 : ℤ) + 1
                · have hjlt' : (j.1 : ℤ) < (off.1 : ℤ) := by
                    have := Fin.val_ne_of_ne hj; omega
                  simp [hjlt, hjlt']
                · have hjge : ¬ (j.1 : ℤ) < (off.1 : ℤ) := by omega
                  simp [hjlt, hjge]
          · exact min_eq_right hm
          · rw [hdm.1, hwp0]
          · exact ⟨(hwpi i).1, (hwpi i).2⟩
          · rw [hdm.1, hw0 b]
        · have hoff_eq : off.1 + 1 = B := by have := off.isLt; omega
          have hm1_eq' : ((m + 1 : ℕ) : ℤ) = (B : ℤ) * (blk + 1) + ((⟨0, hB0⟩ : Fin B).1 : ℤ) := by
            dsimp only; push_cast; linarith
          have hdm := speed_div_mod_unique hB0 (blk + 1) ⟨0, hB0⟩
          rw [← hm1_eq'] at hdm
          simp only [hoff_lt, ↓reduceDIte, HeadMove.moveNat_right]
          refine ⟨?_, ?_, ?_, fun i ↦ ?_, fun b ↦ ?_⟩
          · rw [hdm.1, hdm.2]
            exact congrArg (fun f ↦ SpeedQ.copyIn ⟨0, hB0⟩ f false) (funext fun j ↦ by simp)
          · exact min_eq_right hm
          · rw [hdm.1, hwp0]; simp
          · refine ⟨?_, ?_⟩
            · simp [Fin.cases_succ, (hwpi i).1]
            · simp [(hwpi i).2]
          · rw [hdm.1]
            by_cases hbeq : b = blk
            · subst hbeq
              rw [hwp0, Function.update_self, Function.update_self]
              have hb0 : 0 ≤ blk := by
                dsimp only [blk, speedDiv]; exact Int.ediv_nonneg (by omega) (by omega)
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨lt_add_one blk, hb0⟩ h)]
              congr 1; dsimp only [encInBlock]; congr 1; funext j
              by_cases hj : j = off
              · subst hj; rw [Function.update_self, hcell]
              · rw [Function.update_of_ne hj]
                have hjlt : (j.1 : ℤ) < (off.1 : ℤ) := by
                  have := j.isLt; have := Fin.val_ne_of_ne hj; omega
                simp [hjlt]
            · rw [Function.update_self, Function.update_of_ne (by rw [hwp0]; exact hbeq),
                hw0 b]
              have hiff : (b < blk + 1 ∧ 0 ≤ b) ↔ (b < blk ∧ 0 ≤ b) := by omega
              simp [hiff]
    rcases hinv x.length le_rfl with ⟨hqx, hinx, hwp0, hwpi, hw0⟩
    set c := step'^[x.length] (M'.initCfg x)
    have hnh : ¬ (c.q ∈ acc' ∨ c.q ∈ rej') := by rw [hqx]; rintro (h | h) <;> cases h
    have hstep_c : (step' c).q = .rewindIn ∧ (step' c).workPos 0 = speedDiv B (x.length : ℤ) ∧
        (∀ i : Fin k, (step' c).workPos i.succ = 0 ∧ (step' c).work i.succ = fun _ ↦ none) ∧
        (∀ b : ℤ, (step' c).work 0 b = (encInBlock B x b).map Sum.inl) := by
      dsimp only [step', speedDetStep]
      rw [ite_eq_right hnh]; dsimp only; rw [hqx, hinx,
        List.getElem?_eq_none le_rfl]; dsimp only [δ']
      refine ⟨rfl, by simpa using hwp0,
        fun i ↦ ⟨by simpa using (hwpi i).1, by simp [(hwpi i).2]⟩, fun b ↦ ?_⟩
      set off := speedMod B hB0 (x.length : ℤ); set blk := speedDiv B (x.length : ℤ)
      have hcoord : (B : ℤ) * blk + (off.1 : ℤ) = (x.length : ℤ) := speedCoord_eq hB0 (x.length : ℤ)
      have hcell : speedEncIn x ((B : ℤ) * blk + (off.1 : ℤ)) =
          some (none, decide (x.length = 0), true) := by rw [hcoord]; simp [speedEncIn]
      rw [Function.update_self]
      by_cases hbeq : b = blk
      · subst hbeq; rw [hwp0, Function.update_self]
        congr 1; dsimp only [encInBlock]; congr 1; funext j
        by_cases hj : j = off
        · subst hj; rw [Function.update_self, hcell]
        · rw [Function.update_of_ne hj]
          by_cases hjlt : (j.1 : ℤ) < (off.1 : ℤ)
          · simp [hjlt]
          · simp only [hjlt, ↓reduceIte]; rw [eq_comm]
            have hge : (x.length : ℤ) < (B : ℤ) * blk + (j.1 : ℤ) := by
              have := Fin.val_ne_of_ne hj; omega
            dsimp only [speedEncIn]; split_ifs with h1 h2 <;> first | omega | rfl
      · rw [Function.update_of_ne (by rw [hwp0]; exact hbeq), hw0 b]
        have hblk0 : 0 ≤ blk := Int.ediv_nonneg (by omega) (by omega)
        by_cases hb0 : 0 ≤ b
        · by_cases hlt : b < blk
          · simp [hb0, hlt]
          · have hgt : blk < b := by omega
            rw [ite_eq_right_iff.mpr (by omega), eq_comm, Option.map_eq_none_iff]
            dsimp only [encInBlock, normInBlock]; split_ifs with hex
            · exfalso; rcases hex with ⟨j, hj⟩
              have h1 : (x.length : ℤ) < (B : ℤ) * b + (j.1 : ℤ) := by
                have := off.isLt; have := j.isLt; nlinarith
              dsimp only [speedEncIn] at hj; split_ifs at hj with h1' h2' <;> simp at hj <;> omega
            · rfl
        · rw [ite_eq_right_iff.mpr (by omega), eq_comm, Option.map_eq_none_iff]
          dsimp only [encInBlock, normInBlock]; split_ifs with hex
          · exfalso; rcases hex with ⟨j, hj⟩
            have h1 : (B : ℤ) * b + (j.1 : ℤ) < 0 := by have := j.isLt; nlinarith
            dsimp only [speedEncIn] at hj; split_ifs at hj with h1' h2' <;> simp at hj <;> omega
          · rfl
    exact ⟨x.length + 1, by omega, by simpa [Function.iterate_succ_apply'] using hstep_c⟩
  rcases hcopy_spec with ⟨tCopy, htCopy, hcopy_q, hcopy_wp, hcopy_wpi, hcopy_w⟩
  set cCopy := step'^[tCopy] (M'.initCfg x)
  have hrew_spec : ∃ tRew ≤ x.length + 1,
      let c := step'^[tRew] cCopy
      c.q = (if M.q₀ ∈ M.accept then .halt true
        else if M.q₀ ∈ M.reject then .halt false
        else .sim 0 M.q₀ ⟨0, hB0⟩ (fun _ ↦ ⟨0, hB0⟩) .stay (fun _ ↦ .stay) defIn3 defW3) ∧
      c.workPos 0 = 0 ∧
      (∀ i : Fin k, c.workPos i.succ = 0 ∧ c.work i.succ = fun _ ↦ none) ∧
      (∀ b : ℤ, c.work 0 b = (encInBlock B x b).map Sum.inl) := by
    have hblk_nonneg : 0 ≤ speedDiv B (x.length : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hblk_le : speedDiv B (x.length : ℤ) ≤ (x.length : ℤ) :=
      Int.ediv_le_self (B : ℤ) (Int.natCast_nonneg x.length)
    have hwalk : ∀ (d : ℕ) (hd : (d : ℤ) ≤ speedDiv B (x.length : ℤ)),
        let c := step'^[d] cCopy
        c.q = .rewindIn ∧ c.workPos 0 = speedDiv B (x.length : ℤ) - d ∧
        (∀ i : Fin k, c.workPos i.succ = 0 ∧ c.work i.succ = fun _ ↦ none) ∧
        (∀ b : ℤ, c.work 0 b = (encInBlock B x b).map Sum.inl) := by
      intro d hd; induction d with
      | zero => exact ⟨hcopy_q, by simpa using hcopy_wp, hcopy_wpi, hcopy_w⟩
      | succ d ih =>
        rcases ih (by omega) with ⟨hqd, hwpd, hwpid, hw0d⟩
        set cd := step'^[d] cCopy
        have hpos_pos : 0 < cd.workPos 0 := by omega
        have hnh : ¬ (cd.q ∈ acc' ∨ cd.q ∈ rej') := by rw [hqd]; rintro (h | h) <;> cases h
        have htest : (match unpackIn (cd.work 0 (cd.workPos 0)) with
            | some tbl => match tbl ⟨0, hB0⟩ with | some (_, true, _) => true | _ => false
            | none => false) = false := by
          rw [hw0d (cd.workPos 0)]; dsimp only [unpackIn, encInBlock, normInBlock]
          split_ifs with hex
          · simp only [Option.map_some, Option.bind_some, Sum.elim_inl]; dsimp only [speedEncIn]
            split_ifs with hlen
            · have hxne : x.length ≠ 0 := by nlinarith
              simp [hxne]
            · simp [show B ≠ 0 by omega, show cd.workPos 0 ≠ 0 by omega]
            · rfl
          · rfl
        have hstep_cd : (step' cd).q = .rewindIn ∧
            (step' cd).workPos 0 = speedDiv B (x.length : ℤ) - ↑(d + 1) ∧
            (∀ i : Fin k, (step' cd).workPos i.succ = 0 ∧ (step' cd).work i.succ = fun _ ↦ none) ∧
            (∀ b : ℤ, (step' cd).work 0 b = (encInBlock B x b).map Sum.inl) := by
          dsimp only [step', speedDetStep]
          rw [ite_eq_right hnh]; dsimp only; rw [hqd]; dsimp only [δ']; rw [htest]
          refine ⟨rfl, by simp [HeadMove.toInt_left]; omega,
            fun i ↦ ⟨by simp [Fin.cases_succ, (hwpid i).1],
              by simp [Function.update_eq_self, (hwpid i).2]⟩,
            fun b ↦ by simp [Function.update_eq_self, hw0d b]⟩
        simpa [Function.iterate_succ_apply'] using hstep_cd
    set nBlk := (speedDiv B (x.length : ℤ)).toNat
    have hnBlk : (nBlk : ℤ) = speedDiv B (x.length : ℤ) := Int.toNat_of_nonneg hblk_nonneg
    rcases hwalk nBlk (by omega) with ⟨hqr, hwpr, hwpir, hw0r⟩
    have hwp0 : (step'^[nBlk] cCopy).workPos 0 = 0 := by omega
    set cr := step'^[nBlk] cCopy
    have hnh : ¬ (cr.q ∈ acc' ∨ cr.q ∈ rej') := by rw [hqr]; rintro (h | h) <;> cases h
    have htest : (match unpackIn (cr.work 0 (cr.workPos 0)) with
        | some tbl => match tbl ⟨0, hB0⟩ with | some (_, true, _) => true | _ => false
        | none => false) = true := by
      rw [hw0r, hwp0]; dsimp only [unpackIn, encInBlock, normInBlock]
      have h0some : (speedEncIn x ((B : ℤ) * 0 + ((⟨0, hB0⟩ : Fin B).1 : ℤ))).isSome = true := by
        dsimp only [speedEncIn]; split_ifs <;> simp; omega
      split_ifs with hex
      · simp only [Option.map_some, Option.bind_some, Sum.elim_inl]; dsimp only [speedEncIn]
        by_cases hx0 : x.length = 0
        · simp [hx0]
        · have h1 : (0 : ℤ) ≠ (x.length : ℤ) := by omega
          have hpos : 0 < x.length := by omega
          simp [h1, hpos]
      · exact absurd ⟨⟨0, hB0⟩, h0some⟩ hex
    have hstep_cr : (step' cr).q = (if M.q₀ ∈ M.accept then .halt true
          else if M.q₀ ∈ M.reject then .halt false
          else .sim 0 M.q₀ ⟨0, hB0⟩ (fun _ ↦ ⟨0, hB0⟩) .stay (fun _ ↦ .stay) defIn3 defW3) ∧
        (step' cr).workPos 0 = 0 ∧
        (∀ i : Fin k, (step' cr).workPos i.succ = 0 ∧ (step' cr).work i.succ = fun _ ↦ none) ∧
        (∀ b : ℤ, (step' cr).work 0 b = (encInBlock B x b).map Sum.inl) := by
      dsimp only [step', speedDetStep]
      rw [ite_eq_right hnh]; dsimp only; rw [hqr]; dsimp only [δ']; rw [htest]
      refine ⟨rfl, by simpa using hwp0,
        fun i ↦ ⟨by simpa using (hwpir i).1, by simp [Function.update_eq_self, (hwpir i).2]⟩,
        fun b ↦ by simp [Function.update_eq_self, hw0r b]⟩
    exact ⟨nBlk + 1, by omega, by simpa [Function.iterate_succ_apply'] using hstep_cr⟩
  rcases hrew_spec with ⟨tRew, htRew, hrew_q, hrew_wp, hrew_wpi, hrew_w⟩
  let c₀ : M'.Cfg x := step'^[tRew] cCopy
  let baseSim := speedDetStep M.q₀ M.accept M.reject M.disjoint_accept_reject δM x
  let GoodSim (m : ℕ) (c : M'.Cfg x) : Prop :=
    let cm := baseSim^[m] (MBase.initCfg x)
    if cm.q ∈ M.accept then c.q = .halt true
    else if cm.q ∈ M.reject then c.q = .halt false
    else
      c.q = .sim 0 cm.q (speedMod B hB0 (cm.inPos : ℤ))
        (fun i ↦ speedMod B hB0 (cm.workPos i)) .stay (fun _ ↦ .stay) defIn3 defW3 ∧
      c.workPos 0 = speedDiv B (cm.inPos : ℤ) ∧
      (∀ i : Fin k, c.workPos i.succ = speedDiv B (cm.workPos i)) ∧
      (∀ b : ℤ, c.work 0 b = (encInBlock B x b).map Sum.inl) ∧
      (∀ i : Fin k, ∀ b : ℤ, c.work i.succ b = (encWorkBlock B (cm.work i) b).map Sum.inr)
  have hsim_step : ∀ (j : ℕ) (c : M'.Cfg x), GoodSim (j * B) c →
      GoodSim ((j + 1) * B) (step'^[7] c) := by
    intro j c hj
    set cm := baseSim^[j * B] (MBase.initCfg x)
    by_cases ha : cm.q ∈ M.accept
    · have hcm1 : (baseSim^[((j + 1) * B)] (MBase.initCfg x)) = cm := by
        rw [show (j + 1) * B = B + j * B by ring, Function.iterate_add_apply,
          speedDetStep_halt B cm (Or.inl ha)]
      have hcq : c.q = .halt true := by simpa [GoodSim, cm, ha] using hj
      have hhalt : c.q ∈ acc' ∨ c.q ∈ rej' := Or.inl hcq
      have h7 : step'^[7] c = c := speedDetStep_halt 7 c hhalt
      simpa [GoodSim, hcm1, ha, h7] using hcq
    · by_cases hr : cm.q ∈ M.reject
      · have hcm1 : (baseSim^[((j + 1) * B)] (MBase.initCfg x)) = cm := by
          rw [show (j + 1) * B = B + j * B by ring, Function.iterate_add_apply,
            speedDetStep_halt B cm (Or.inr hr)]
        have hcq : c.q = .halt false := by simpa [GoodSim, cm, ha, hr] using hj
        have hhalt : c.q ∈ acc' ∨ c.q ∈ rej' := Or.inr hcq
        have h7 : step'^[7] c = c := speedDetStep_halt 7 c hhalt
        simpa [GoodSim, hcm1, ha, hr, h7] using hcq
      · dsimp only [GoodSim, cm] at hj
        rw [ite_eq_right ha, ite_eq_right hr] at hj
        rcases hj with ⟨hcq, hcw0, hcwi, hw0, hwi⟩
        set inBlk := speedDiv B (cm.inPos : ℤ)
        set inOff := speedMod B hB0 (cm.inPos : ℤ)
        set wBlk : Fin k → ℤ := fun i ↦ speedDiv B (cm.workPos i)
        set wOff : Fin k → Fin B := fun i ↦ speedMod B hB0 (cm.workPos i)
        have step_nh : ∀ cfg : M'.Cfg x, ¬ (∃ b, cfg.q = .halt b) →
            ¬ (cfg.q ∈ acc' ∨ cfg.q ∈ rej') := by
          rintro cfg hne (h1 | h2)
          · exact hne ⟨true, h1⟩
          · exact hne ⟨false, h2⟩
        have step_eq : ∀ (cfg : M'.Cfg x) (q' : Q') (w' : Fin (k + 1) → Option Γ')
            (dIn : HeadMove) (dW : Fin (k + 1) → HeadMove),
            ¬ (∃ b, cfg.q = .halt b) →
            δ' cfg.q x[cfg.inPos]? (fun i ↦ cfg.work i (cfg.workPos i)) = (q', w', dIn, dW) →
            (step' cfg).q = q' ∧
            (∀ j, (step' cfg).work j = Function.update (cfg.work j) (cfg.workPos j) (w' j)) ∧
            (∀ j, (step' cfg).workPos j = cfg.workPos j + (dW j).toInt) := by
          intro cfg q' w' dIn dW hnh hδ
          dsimp only [step', speedDetStep]
          rw [ite_eq_right (step_nh cfg hnh)]; dsimp only; rw [hδ]
          exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
        let c1 := step' c
        have hc1_step := step_eq c
          (.sim 1 cm.q inOff wOff .stay (fun _ ↦ .stay) defIn3 defW3)
          (fun i ↦ c.work i (c.workPos i)) .stay (fun _ ↦ .left)
          (by rw [hcq]; rintro ⟨_, h⟩; cases h)
          (by rw [hcq]; dsimp only [δ']; rfl)
        have hc1 : c1.q = .sim 1 cm.q inOff wOff .stay (fun _ ↦ .stay) defIn3 defW3 ∧
            c1.work = c.work ∧ c1.workPos 0 = inBlk - 1 ∧
            ∀ i : Fin k, c1.workPos i.succ = wBlk i - 1 :=
          ⟨hc1_step.1, funext fun j ↦ by rw [hc1_step.2.1 j, Function.update_eq_self],
            by rw [hc1_step.2.2 0, hcw0]; simp [HeadMove.toInt_left]; ring,
            fun i ↦ by
              rw [hc1_step.2.2 i.succ, hcwi i]; simp [HeadMove.toInt_left]; dsimp only [wBlk, cm]
              ring⟩
        let c2 := step' c1
        let in3_1 := Function.update defIn3 0 (encInBlock B x (inBlk - 1))
        let w3_1 : Fin k → Fin 3 → Option (SpeedWorkBlock Γ B) := fun i ↦
          Function.update (defW3 i) 0 (encWorkBlock B (cm.work i) (wBlk i - 1))
        have hc2_step := step_eq c1
          (.sim 2 cm.q inOff wOff .stay (fun _ ↦ .stay) in3_1 w3_1)
          (fun i ↦ c1.work i (c1.workPos i)) .stay (fun _ ↦ .right)
          (by rw [hc1.1]; rintro ⟨_, h⟩; cases h)
          (by
            rw [hc1.1]; dsimp only [δ']
            have h1val : ((1 : Fin 7) : ℕ) = 1 := rfl; simp only [h1val]
            have h0 : unpackIn (c1.work 0 (c1.workPos 0)) = encInBlock B x (inBlk - 1) := by
              rw [hc1.2.1, hc1.2.2.1, hw0]; cases encInBlock B x (inBlk - 1) <;> rfl
            have hi : ∀ i : Fin k, unpackW (c1.work i.succ (c1.workPos i.succ)) =
                encWorkBlock B (cm.work i) (wBlk i - 1) := fun i ↦ by
              rw [hc1.2.1, hc1.2.2.2 i, hwi]; cases encWorkBlock B (cm.work i) (wBlk i - 1) <;> rfl
            simp [in3_1, w3_1, h0, hi])
        have hc2 : c2.q = .sim 2 cm.q inOff wOff .stay (fun _ ↦ .stay) in3_1 w3_1 ∧
            c2.work = c.work ∧ c2.workPos 0 = inBlk ∧
            ∀ i : Fin k, c2.workPos i.succ = wBlk i :=
          ⟨hc2_step.1, funext fun j ↦ by rw [hc2_step.2.1 j, Function.update_eq_self, hc1.2.1],
            by rw [hc2_step.2.2 0, hc1.2.2.1]; simp [HeadMove.toInt_right],
            fun i ↦ by rw [hc2_step.2.2 i.succ, hc1.2.2.2 i]; simp [HeadMove.toInt_right]⟩
        let c3 := step' c2
        let in3_2 := Function.update in3_1 1 (encInBlock B x inBlk)
        let w3_2 : Fin k → Fin 3 → Option (SpeedWorkBlock Γ B) := fun i ↦
          Function.update (w3_1 i) 1 (encWorkBlock B (cm.work i) (wBlk i))
        have hc3_step := step_eq c2
          (.sim 3 cm.q inOff wOff .stay (fun _ ↦ .stay) in3_2 w3_2)
          (fun i ↦ c2.work i (c2.workPos i)) .stay (fun _ ↦ .right)
          (by rw [hc2.1]; rintro ⟨_, h⟩; cases h)
          (by
            rw [hc2.1]; dsimp only [δ']
            have h2val : ((2 : Fin 7) : ℕ) = 2 := rfl; simp only [h2val]
            have h0 : unpackIn (c2.work 0 (c2.workPos 0)) = encInBlock B x inBlk := by
              rw [hc2.2.1, hc2.2.2.1, hw0]; cases encInBlock B x inBlk <;> rfl
            have hi : ∀ i : Fin k, unpackW (c2.work i.succ (c2.workPos i.succ)) =
                encWorkBlock B (cm.work i) (wBlk i) := fun i ↦ by
              rw [hc2.2.1, hc2.2.2.2 i, hwi]; cases encWorkBlock B (cm.work i) (wBlk i) <;> rfl
            simp [in3_2, w3_2, h0, hi])
        have hc3 : c3.q = .sim 3 cm.q inOff wOff .stay (fun _ ↦ .stay) in3_2 w3_2 ∧
            c3.work = c.work ∧ c3.workPos 0 = inBlk + 1 ∧
            ∀ i : Fin k, c3.workPos i.succ = wBlk i + 1 :=
          ⟨hc3_step.1, funext fun j ↦ by rw [hc3_step.2.1 j, Function.update_eq_self, hc2.2.1],
            by rw [hc3_step.2.2 0, hc2.2.2.1]; simp [HeadMove.toInt_right],
            fun i ↦ by rw [hc3_step.2.2 i.succ, hc2.2.2.2 i]; simp [HeadMove.toInt_right]⟩
        let in3F := Function.update in3_2 2 (encInBlock B x (inBlk + 1))
        let w3F : Fin k → Fin 3 → Option (SpeedWorkBlock Γ B) := fun i ↦
          Function.update (w3_2 i) 2 (encWorkBlock B (cm.work i) (wBlk i + 1))
        let inWin := read3In in3F
        let wWin : Fin k → ℤ → Option Γ := fun i ↦ read3Work (w3F i)
        have hinWin_eq : ∀ z : ℤ, 0 ≤ z → z < (3 * B : ℤ) →
            inWin z = speedEncIn x ((B : ℤ) * (inBlk - 1) + z) := by
          intro z hz0 hz3
          dsimp only [inWin, read3In]
          have hbind_enc : ∀ (blk : ℤ) (off : Fin B),
              ((encInBlock B x blk).bind fun tbl ↦ tbl off) =
                speedEncIn x ((B : ℤ) * blk + (off.1 : ℤ)) := fun blk off ↦ by
            dsimp only [encInBlock, normInBlock]
            split_ifs with hex
            · rfl
            · cases hsp : speedEncIn x ((B : ℤ) * blk + (off.1 : ℤ)) with
              | none => rfl
              | some _ => exact absurd ⟨off, by simp [hsp]⟩ hex
          split_ifs with h0 h1 h2
          · rw [show in3F 0 = encInBlock B x (inBlk - 1) by simp [in3F, in3_2, in3_1], hbind_enc]
            congr 1; rw [Int.toNat_of_nonneg h0.1]
          · rw [show in3F 1 = encInBlock B x inBlk by simp [in3F, in3_2], hbind_enc]
            congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring
          · rw [show in3F 2 = encInBlock B x (inBlk + 1) by simp [in3F], hbind_enc]
            congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring
          · omega
        have hwWin_eq : ∀ (i : Fin k) (z : ℤ), 0 ≤ z → z < (3 * B : ℤ) →
            wWin i z = cm.work i ((B : ℤ) * (wBlk i - 1) + z) := by
          intro i z hz0 hz3
          dsimp only [wWin, read3Work]
          have hbind_enc : ∀ (blk : ℤ) (off : Fin B),
              ((encWorkBlock B (cm.work i) blk).bind fun tbl ↦ tbl off) =
                cm.work i ((B : ℤ) * blk + (off.1 : ℤ)) := fun blk off ↦ by
            dsimp only [encWorkBlock, normWorkBlock]
            split_ifs with hex
            · rfl
            · cases hsp : cm.work i ((B : ℤ) * blk + (off.1 : ℤ)) with
              | none => rfl
              | some _ => exact absurd ⟨off, by simp [hsp]⟩ hex
          split_ifs with h0 h1 h2
          · rw [show w3F i 0 = encWorkBlock B (cm.work i) (wBlk i - 1) by simp [w3F, w3_2, w3_1],
              hbind_enc]; congr 1; rw [Int.toNat_of_nonneg h0.1]
          · rw [show w3F i 1 = encWorkBlock B (cm.work i) (wBlk i) by simp [w3F, w3_2], hbind_enc]
            congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring
          · rw [show w3F i 2 = encWorkBlock B (cm.work i) (wBlk i + 1) by simp [w3F], hbind_enc]
            congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring
          · omega
        have hbatch : ∀ t : ℕ, t ≤ B →
            let st := (speedBatchStep M.accept M.reject δM inWin)^[t]
              (cm.q, (B : ℤ) + (inOff.1 : ℤ), fun i ↦ (B : ℤ) + ((wOff i).1 : ℤ), wWin)
            let cmt := baseSim^[t] cm
            st.1 = cmt.q ∧
            (B : ℤ) * (inBlk - 1) + st.2.1 = (cmt.inPos : ℤ) ∧
            (∀ i : Fin k, (B : ℤ) * (wBlk i - 1) + st.2.2.1 i = cmt.workPos i) ∧
            ((B : ℤ) - t ≤ st.2.1 ∧ st.2.1 < (2 * B : ℤ) + t) ∧
            (∀ i : Fin k, (B : ℤ) - t ≤ st.2.2.1 i ∧ st.2.2.1 i < (2 * B : ℤ) + t) ∧
            (∀ i : Fin k, ∀ z : ℤ, 0 ≤ z → z < (3 * B : ℤ) →
              st.2.2.2 i z = cmt.work i ((B : ℤ) * (wBlk i - 1) + z)) := by
          intro t ht; induction t with
          | zero =>
            simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero, add_zero]
            refine ⟨rfl, ?_, fun i ↦ ?_, ⟨by omega, by have := inOff.isLt; omega⟩,
              fun i ↦ ⟨by omega, by have := (wOff i).isLt; omega⟩,
              fun i z hz0 hz3 ↦ hwWin_eq i z hz0 hz3⟩
            · have hsc := speedCoord_eq hB0 (cm.inPos : ℤ); dsimp only [inBlk, inOff] at *; linarith
            · have hsc := speedCoord_eq hB0 (cm.workPos i); dsimp only [wBlk, wOff] at *; linarith
          | succ t iht =>
            rcases iht (by omega) with ⟨hq_t, hin_t, hwp_t, hbd_in, hbd_w, hw_t⟩
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            set stt := (speedBatchStep M.accept M.reject δM inWin)^[t] _
            set cmt := baseSim^[t] cm
            by_cases hht : cmt.q ∈ M.accept ∨ cmt.q ∈ M.reject
            · have hht' : stt.1 ∈ M.accept ∨ stt.1 ∈ M.reject := hq_t ▸ hht
              dsimp only [speedBatchStep, baseSim, speedDetStep]
              rw [ite_eq_left hht', ite_eq_left hht]
              refine ⟨hq_t, hin_t, hwp_t, ⟨by omega, by omega⟩,
                fun i ↦ ⟨by have := (hbd_w i).1; omega, by have := (hbd_w i).2; omega⟩, hw_t⟩
            · have hht' : ¬ (stt.1 ∈ M.accept ∨ stt.1 ∈ M.reject) := by rwa [hq_t]
              dsimp only [speedBatchStep, baseSim]
              rw [ite_eq_right hht',
                speedDetStep_eq M.q₀ M.accept M.reject M.disjoint_accept_reject δM x cmt stt.1
                  hq_t hht]
              have hcell_eq := hinWin_eq stt.2.1 (by have := hbd_in.1; omega)
                (by have := hbd_in.2; omega)
              rw [hin_t] at hcell_eq
              have hsp := speedEncIn_at_nonneg x cmt.inPos cmt.inPos_le
              rw [← hcell_eq] at hsp
              have hsym_w : (fun i ↦ stt.2.2.2 i (stt.2.2.1 i)) =
                  fun i ↦ cmt.work i (cmt.workPos i) := funext fun i ↦ by
                rw [hw_t i _ (by have := (hbd_w i).1; omega) (by have := (hbd_w i).2; omega),
                  hwp_t i]
              rw [hsp.1, hsym_w]
              set res := δM stt.1 (x[cmt.inPos]?) (fun i ↦ cmt.work i (cmt.workPos i))
              refine ⟨rfl, ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i z hz0 hz3 ↦ ?_⟩
              · rw [hsp.2.1, hsp.2.2]
                cases res.2.2.1
                · simp only [HeadMove.moveNat_left]
                  by_cases hc0 : cmt.inPos = 0
                  · simp only [hc0, decide_true, ↓reduceIte, Nat.zero_sub, Nat.cast_zero]
                    rw [hin_t, hc0, Nat.cast_zero]
                  · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte]
                    have hsub : ((cmt.inPos - 1 : ℕ) : ℤ) = (cmt.inPos : ℤ) - 1 := by omega
                    linarith
                · simp only [HeadMove.moveNat_stay]; exact hin_t
                · simp only [HeadMove.moveNat_right]
                  by_cases hcl : cmt.inPos = x.length
                  · simp only [hcl, decide_true, ↓reduceIte, min_eq_left (Nat.le_succ _)]
                    rw [hin_t, hcl]
                  · have hlt : cmt.inPos < x.length := lt_of_le_of_ne cmt.inPos_le hcl
                    simp only [hcl, decide_false, Bool.false_eq_true, ↓reduceIte,
                      min_eq_right (by omega : cmt.inPos + 1 ≤ x.length)]
                    push_cast; linarith
              · dsimp only; linarith [hwp_t i]
              · have ⟨hin1, hin2⟩ := hbd_in
                cases res.2.2.1 <;> dsimp only
                · split_ifs <;> constructor <;> (push_cast; linarith)
                · constructor <;> (push_cast; linarith)
                · split_ifs <;> constructor <;> (push_cast; linarith)
              · have ⟨hw1, hw2⟩ := hbd_w i
                change (B : ℤ) - ↑(t + 1) ≤ stt.2.2.1 i + _ ∧ stt.2.2.1 i + _ < 2 * B + ↑(t + 1)
                cases res.2.2.2 i <;>
                  simp only [HeadMove.toInt_left, HeadMove.toInt_stay, HeadMove.toInt_right] <;>
                  constructor <;> omega
              · by_cases h1 : z = stt.2.2.1 i
                · subst h1; simp only [Function.update_apply, hwp_t i, ↓reduceIte]
                · have h2 : (B : ℤ) * (wBlk i - 1) + z ≠ cmt.workPos i := fun heq ↦
                    h1 (Int.add_left_cancel (heq.trans (hwp_t i).symm))
                  simp only [Function.update_apply, h1, h2, ↓reduceIte]
                  exact hw_t i z hz0 hz3
        rcases hbatch B le_rfl with ⟨hqB, hinB, hwpB, hbdInB, hbdWB, hwB⟩
        set stB := (speedBatchStep M.accept M.reject δM inWin)^[B] _
        set cmB := baseSim^[B] cm
        have hcmB_eq : cmB = baseSim^[((j + 1) * B)] (MBase.initCfg x) := by
          dsimp only [cmB, cm]
          rw [← Function.iterate_add_apply, show B + j * B = (j + 1) * B by ring]
        have hc3_unp0 : unpackIn (c3.work 0 (c3.workPos 0)) = encInBlock B x (inBlk + 1) := by
          rw [hc3.2.1, hc3.2.2.1, hw0]; cases encInBlock B x (inBlk + 1) <;> rfl
        have hc3_unpW : ∀ i : Fin k, unpackW (c3.work i.succ (c3.workPos i.succ)) =
            encWorkBlock B (cm.work i) (wBlk i + 1) := fun i ↦ by
          rw [hc3.2.1, hc3.2.2.2 i, hwi]; cases encWorkBlock B (cm.work i) (wBlk i + 1) <;> rfl
        have hc3_δ : δ' c3.q x[c3.inPos]? (fun i ↦ c3.work i (c3.workPos i)) =
            if stB.1 ∈ M.accept then
              (.halt true, fun i ↦ c3.work i (c3.workPos i), .stay, fun _ ↦ .stay)
            else if stB.1 ∈ M.reject then
              (.halt false, fun i ↦ c3.work i (c3.workPos i), .stay, fun _ ↦ .stay)
            else
              let w3Out := fun i ↦ extract3Work (stB.2.2.2 i)
              let bmIn := speedBlockMove B hB0 stB.2.1
              let bmW := fun i ↦ speedBlockMove B hB0 (stB.2.2.1 i)
              (.sim 4 stB.1 bmIn.2 (fun i ↦ (bmW i).2) bmIn.1 (fun i ↦ (bmW i).1)
                 in3F w3Out,
               Fin.cases ((in3F 2).map Sum.inl) (fun i ↦ (w3Out i 2).map Sum.inr),
               .stay, fun _ ↦ .left) := by
          rw [hc3.1]; dsimp only [δ']
          have h3val : ((3 : Fin 7) : ℕ) = 3 := rfl
          have hin3F_eq : Function.update in3_2 2 (unpackIn (c3.work 0 (c3.workPos 0))) = in3F :=
            by rw [hc3_unp0]
          simp only [h3val, hin3F_eq, hc3_unpW]; rfl
        have hc3_nh : ¬ (∃ b, c3.q = .halt b) := by rw [hc3.1]; rintro ⟨_, h⟩; cases h
        have h7_eq : step'^[7] c = step'^[3] (step' c3) := by
          change step'^[3 + 4] c = step'^[3] (step' (step' (step' (step' c))))
          rw [Function.iterate_add_apply]; rfl
        by_cases haB : stB.1 ∈ M.accept
        · have hc4 : (step' c3).q = .halt true :=
            (step_eq c3 _ _ _ _ hc3_nh (by rw [hc3_δ, ite_eq_left haB])).1
          have hfin : (step'^[7] c).q = .halt true := by
            rw [h7_eq, speedDetStep_halt (q₀ := q₀') (hdisj := hdisj') 3 _ (Or.inl hc4), hc4]
          dsimp only [GoodSim]; rw [← hcmB_eq, ite_eq_left (hqB ▸ haB)]; exact hfin
        · by_cases hrB : stB.1 ∈ M.reject
          · have hc4 : (step' c3).q = .halt false :=
              (step_eq c3 _ _ _ _ hc3_nh (by rw [hc3_δ, ite_eq_right haB, ite_eq_left hrB])).1
            have hfin : (step'^[7] c).q = .halt false := by
              rw [h7_eq, speedDetStep_halt (q₀ := q₀') (hdisj := hdisj') 3 _ (Or.inr hc4), hc4]
            have hcmBr : cmB.q ∈ M.reject := hqB ▸ hrB
            have hcmBna : cmB.q ∉ M.accept := Set.disjoint_right.mp M.disjoint_accept_reject hcmBr
            dsimp only [GoodSim]; rw [← hcmB_eq, ite_eq_right hcmBna, ite_eq_left hcmBr]; exact hfin
          · let w3Out := fun i ↦ extract3Work (B := B) (stB.2.2.2 i)
            let bmIn := speedBlockMove B hB0 stB.2.1
            let bmW := fun i ↦ speedBlockMove B hB0 (stB.2.2.1 i)
            set c4 := step' c3
            have hc4_step := step_eq c3
              (.sim 4 stB.1 bmIn.2 (fun i ↦ (bmW i).2) bmIn.1 (fun i ↦ (bmW i).1) in3F w3Out)
              (Fin.cases ((in3F 2).map Sum.inl) (fun i ↦ (w3Out i 2).map Sum.inr))
              .stay (fun _ ↦ .left) hc3_nh
              (by rw [hc3_δ, ite_eq_right haB, ite_eq_right hrB])
            have hc4_w0 : c4.work 0 = c.work 0 := by
              rw [hc4_step.2.1 0, Fin.cases_zero, hc3.2.1, hc3.2.2.1,
                show (in3F 2).map Sum.inl = c.work 0 (inBlk + 1) from by
                  change (encInBlock B x (inBlk + 1)).map Sum.inl = _; rw [hw0]]
              exact Function.update_eq_self _ _
            have hc4_p0 : c4.workPos 0 = inBlk := by rw [hc4_step.2.2 0, hc3.2.2.1]; simp
            have hc4_pi : ∀ i, c4.workPos i.succ = wBlk i := fun i ↦ by
              rw [hc4_step.2.2 i.succ, hc3.2.2.2 i]; simp
            have hc4_wi : ∀ i, c4.work i.succ =
                Function.update (c.work i.succ) (wBlk i + 1) ((w3Out i 2).map Sum.inr) := fun i ↦ by
              rw [hc4_step.2.1 i.succ, Fin.cases_succ, hc3.2.1, hc3.2.2.2 i]
            let c5 := step' c4
            have hc5_step := step_eq c4
              (.sim 5 stB.1 bmIn.2 (fun i ↦ (bmW i).2) bmIn.1 (fun i ↦ (bmW i).1) in3F w3Out)
              (Fin.cases ((in3F 1).map Sum.inl) (fun i ↦ (w3Out i 1).map Sum.inr))
              .stay (fun _ ↦ .left) (by rw [hc4_step.1]; rintro ⟨_, h⟩; cases h)
              (by
                rw [hc4_step.1]; dsimp only [δ']; have h4 : ((4 : Fin 7) : ℕ) = 4 := rfl
                simp only [h4])
            have hc5_w0 : c5.work 0 = c.work 0 := by
              rw [hc5_step.2.1 0, Fin.cases_zero, hc4_w0, hc4_p0,
                show (in3F 1).map Sum.inl = c.work 0 inBlk from by
                  change (encInBlock B x inBlk).map Sum.inl = _; rw [hw0]]
              exact Function.update_eq_self _ _
            have hc5_p0 : c5.workPos 0 = inBlk - 1 := by rw [hc5_step.2.2 0, hc4_p0]; simp; ring
            have hc5_pi : ∀ i, c5.workPos i.succ = wBlk i - 1 := fun i ↦ by
              rw [hc5_step.2.2 i.succ, hc4_pi i]; simp; ring
            have hc5_wi : ∀ i, c5.work i.succ =
                Function.update (c4.work i.succ) (wBlk i) ((w3Out i 1).map Sum.inr) := fun i ↦ by
              rw [hc5_step.2.1 i.succ, Fin.cases_succ, hc4_pi i]
            let c6 := step' c5
            have hc6_step := step_eq c5
              (.sim 6 stB.1 bmIn.2 (fun i ↦ (bmW i).2) bmIn.1 (fun i ↦ (bmW i).1) in3F w3Out)
              (Fin.cases ((in3F 0).map Sum.inl) (fun i ↦ (w3Out i 0).map Sum.inr))
              .stay (fun _ ↦ .right) (by rw [hc5_step.1]; rintro ⟨_, h⟩; cases h)
              (by
                rw [hc5_step.1]; dsimp only [δ']; have h5 : ((5 : Fin 7) : ℕ) = 5 := rfl
                simp only [h5])
            have hc6_w0 : c6.work 0 = c.work 0 := by
              rw [hc6_step.2.1 0, Fin.cases_zero, hc5_w0, hc5_p0,
                show (in3F 0).map Sum.inl = c.work 0 (inBlk - 1) from by
                  change (encInBlock B x (inBlk - 1)).map Sum.inl = _; rw [hw0]]
              exact Function.update_eq_self _ _
            have hc6_p0 : c6.workPos 0 = inBlk := by rw [hc6_step.2.2 0, hc5_p0]; simp
            have hc6_pi : ∀ i, c6.workPos i.succ = wBlk i := fun i ↦ by
              rw [hc6_step.2.2 i.succ, hc5_pi i]; simp
            have hc6_wi : ∀ i, c6.work i.succ =
                Function.update (c5.work i.succ) (wBlk i - 1) ((w3Out i 0).map Sum.inr) :=
              fun i ↦ by rw [hc6_step.2.1 i.succ, Fin.cases_succ, hc5_pi i]
            let c7 := step' c6
            have hc7_step := step_eq c6
              (.sim 0 stB.1 bmIn.2 (fun i ↦ (bmW i).2) .stay (fun _ ↦ .stay) defIn3 defW3)
              (fun i ↦ c6.work i (c6.workPos i)) .stay (Fin.cases bmIn.1 (fun i ↦ (bmW i).1))
              (by rw [hc6_step.1]; rintro ⟨_, h⟩; cases h)
              (by
                rw [hc6_step.1]; dsimp only [δ']; have h6 : ((6 : Fin 7) : ℕ) = 6 := rfl
                simp only [h6])
            have hc7_eq : step'^[7] c = c7 := by rw [h7_eq]; rfl
            have hc7_w : c7.work = c6.work :=
              funext fun i ↦ by rw [hc7_step.2.1 i, Function.update_eq_self]
            have hc7_p0 : c7.workPos 0 = inBlk + bmIn.1.toInt := by
              rw [hc7_step.2.2 0, hc6_p0, Fin.cases_zero]
            have hc7_pi : ∀ i, c7.workPos i.succ = wBlk i + (bmW i).1.toInt := fun i ↦ by
              rw [hc7_step.2.2 i.succ, hc6_pi i, Fin.cases_succ]
            have hin_dm : speedDiv B (cmB.inPos : ℤ) = inBlk + bmIn.1.toInt ∧
                speedMod B hB0 (cmB.inPos : ℤ) = bmIn.2 := by
              have hsp := speedBlockMove_spec hB0 (b := inBlk) (z := stB.2.1)
                (by have := hbdInB.1; omega) (by have := hbdInB.2; omega)
              have hdm := speed_div_mod_unique hB0 (inBlk + bmIn.1.toInt) bmIn.2
              rwa [show (B : ℤ) * (inBlk + bmIn.1.toInt) + (bmIn.2.1 : ℤ) = cmB.inPos by
                linarith only [hsp, hinB]] at hdm
            have hw_dm : ∀ i, speedDiv B (cmB.workPos i) = wBlk i + (bmW i).1.toInt ∧
                speedMod B hB0 (cmB.workPos i) = (bmW i).2 := fun i ↦ by
              have hsp := speedBlockMove_spec hB0 (b := wBlk i) (z := stB.2.2.1 i)
                (by have := (hbdWB i).1; omega) (by have := (hbdWB i).2; omega)
              have hdm := speed_div_mod_unique hB0 (wBlk i + (bmW i).1.toInt) (bmW i).2
              rwa [show (B : ℤ) * (wBlk i + (bmW i).1.toInt) + ((bmW i).2.1 : ℤ) =
                cmB.workPos i by linarith only [hsp, hwpB i]] at hdm
            have hw_unchanged : ∀ (t : ℕ) (i : Fin k) (p : ℤ), t ≤ B →
                (p < (B : ℤ) * (wBlk i - 1) ∨ (B : ℤ) * (wBlk i + 2) ≤ p) →
                (baseSim^[t] cm).work i p = cm.work i p := by
              intro t i p ht hp; induction t with
              | zero => rfl
              | succ t ih =>
                rw [Function.iterate_succ_apply']
                set ct := baseSim^[t] cm
                have hpt := (hbatch t (by omega)).2.2.1 i
                have hbdt := (hbatch t (by omega)).2.2.2.2.1 i
                have htB : (t : ℤ) ≤ B := by exact_mod_cast (by omega : t ≤ B)
                have h3 : (B : ℤ) * (wBlk i + 2) = (B : ℤ) * (wBlk i - 1) + 3 * B := by ring
                have hp_in : (B : ℤ) * (wBlk i - 1) ≤ ct.workPos i ∧
                    ct.workPos i < (B : ℤ) * (wBlk i + 2) :=
                  ⟨by linarith only [hpt, hbdt.1, htB], by linarith only [hpt, hbdt.2, htB, h3]⟩
                have hne : p ≠ ct.workPos i := by rcases hp with hp | hp <;> omega
                dsimp only [baseSim, speedDetStep]
                split_ifs with hh
                · exact ih (by omega)
                · dsimp only; rw [Function.update_of_ne hne]; exact ih (by omega)
            have hcmBna : cmB.q ∉ M.accept := by rw [← hqB]; exact haB
            have hcmBnr : cmB.q ∉ M.reject := by rw [← hqB]; exact hrB
            rw [hc7_eq]; dsimp only [GoodSim]; rw [← hcmB_eq, ite_eq_right hcmBna,
              ite_eq_right hcmBnr]
            refine ⟨?_, ?_, fun i ↦ ?_, fun b ↦ ?_, fun i b ↦ ?_⟩
            · rw [hc7_step.1, hqB, hin_dm.2]; congr 1; funext i; exact (hw_dm i).2.symm
            · rw [hc7_p0, hin_dm.1]
            · rw [hc7_pi i, (hw_dm i).1]
            · rw [hc7_w, hc6_w0, hw0 b]
            · rw [hc7_w, hc6_wi i, hc5_wi i, hc4_wi i]
              by_cases hb0 : b = wBlk i - 1
              · subst hb0; rw [Function.update_self]; congr 1
                change normWorkBlock (fun off ↦ stB.2.2.2 i (off.1 : ℤ)) =
                  normWorkBlock (fun off ↦ cmB.work i ((B : ℤ) * (wBlk i - 1) + off.1))
                congr 1; funext off
                exact hwB i (off.1 : ℤ) (by omega) (by have := off.isLt; omega)
              · rw [Function.update_of_ne hb0]
                by_cases hb1 : b = wBlk i
                · subst hb1; rw [Function.update_self]; congr 1
                  change normWorkBlock (fun off ↦ stB.2.2.2 i ((B : ℤ) + off.1)) =
                    normWorkBlock (fun off ↦ cmB.work i ((B : ℤ) * wBlk i + off.1))
                  congr 1; funext off
                  rw [hwB i ((B : ℤ) + off.1) (by omega) (by have := off.isLt; omega)]
                  congr 1; ring
                · rw [Function.update_of_ne hb1]
                  by_cases hb2 : b = wBlk i + 1
                  · subst hb2; rw [Function.update_self]; congr 1
                    change normWorkBlock (fun off ↦ stB.2.2.2 i ((2 * B : ℤ) + off.1)) =
                      normWorkBlock (fun off ↦ cmB.work i ((B : ℤ) * (wBlk i + 1) + off.1))
                    congr 1; funext off
                    rw [hwB i ((2 * B : ℤ) + off.1) (by omega) (by have := off.isLt; omega)]
                    congr 1; ring
                  · rw [Function.update_of_ne hb2, hwi i b]; congr 1; dsimp only [encWorkBlock]
                    congr 1; funext off
                    have hp_out : (B : ℤ) * b + (off.1 : ℤ) < (B : ℤ) * (wBlk i - 1) ∨
                        (B : ℤ) * (wBlk i + 2) ≤ (B : ℤ) * b + (off.1 : ℤ) := by
                      have hBpos : (0 : ℤ) < B := by exact_mod_cast hB0
                      have hlt : (off.1 : ℤ) < B := by exact_mod_cast off.isLt
                      by_cases hbl : b < wBlk i - 1
                      · left; have : b + 1 ≤ wBlk i - 1 := by omega
                        nlinarith only [hBpos, hlt, this]
                      · right; have hbg : wBlk i + 2 ≤ b := by omega
                        have : (0 : ℤ) ≤ off.1 := Int.natCast_nonneg _
                        nlinarith only [hBpos, hbg, this]
                    exact (hw_unchanged B i _ le_rfl hp_out).symm
  have hgood0 : GoodSim (0 * B) c₀ := by
    have hcm0 : baseSim^[0 * B] (MBase.initCfg x) = MBase.initCfg x := by simp
    have hrew_q' : (c₀.q : Q') =
        if M.q₀ ∈ M.accept then SpeedQ.halt true else if M.q₀ ∈ M.reject then SpeedQ.halt false
        else SpeedQ.sim 0 M.q₀ ⟨0, hB0⟩ (fun _ ↦ ⟨0, hB0⟩) .stay (fun _ ↦ .stay) defIn3 defW3 :=
      hrew_q
    dsimp only [GoodSim]; rw [hcm0]
    by_cases ha0 : M.q₀ ∈ M.accept
    · rw [ite_eq_left (show (MBase.initCfg x).q ∈ M.accept from ha0)]
      exact hrew_q'.trans (ite_eq_left ha0)
    · by_cases hr0 : M.q₀ ∈ M.reject
      · rw [ite_eq_right (show (MBase.initCfg x).q ∉ M.accept from ha0),
          ite_eq_left (show (MBase.initCfg x).q ∈ M.reject from hr0)]
        exact hrew_q'.trans (by rw [ite_eq_right ha0, ite_eq_left hr0])
      · rw [ite_eq_right (show (MBase.initCfg x).q ∉ M.accept from ha0),
          ite_eq_right (show (MBase.initCfg x).q ∉ M.reject from hr0)]
        have hdiv0 : speedDiv B 0 = 0 := by simp [speedDiv]
        have hmod0 : speedMod B hB0 0 = ⟨0, hB0⟩ := Fin.ext (by simp [speedMod])
        have hwork0 : ∀ (i : Fin k) (b : ℤ),
            (encWorkBlock B (fun _ : ℤ ↦ (none : Option Γ)) b).map
              (Sum.inr : SpeedWorkBlock Γ B → Γ') = none := fun _ _ ↦ by
          dsimp only [encWorkBlock, normWorkBlock]; simp
        refine ⟨hrew_q'.trans (by rw [ite_eq_right ha0, ite_eq_right hr0]; simp [hmod0]; rfl),
          by simpa [hdiv0] using hrew_wp, fun i ↦ by simpa [hdiv0] using (hrew_wpi i).1,
          fun b ↦ hrew_w b, fun i b ↦ by
            rw [show (MBase.initCfg x).work i = fun _ ↦ none from rfl, (hrew_wpi i).2, hwork0 i b]⟩
  have hgood_all : ∀ j : ℕ, GoodSim (j * B) (step'^[7 * j] c₀) := fun j ↦ by
    induction j with
    | zero => simpa using hgood0
    | succ j ih =>
      rw [show 7 * (j + 1) = 7 + 7 * j by ring, Function.iterate_add_apply]; exact hsim_step j _ ih
  let J := T / B + 1
  have hTJ : T ≤ J * B := by have := Nat.lt_div_mul_add hB0 (a := T); dsimp only [J]; nlinarith
  let tTot := tCopy + tRew + 7 * J
  have htTot_le : tTot ≤ 2 * x.length + 7 * (T / B) + 12 := by dsimp only [tTot, J]; omega
  have hcf_eq : step'^[tTot] (M'.initCfg x) = step'^[7 * J] c₀ := by
    dsimp only [tTot, c₀]
    rw [show tCopy + tRew + 7 * J = 7 * J + (tRew + tCopy) by ring,
      Function.iterate_add_apply, Function.iterate_add_apply]
  have hgoodJ := hgood_all J; rw [← hcf_eq] at hgoodJ
  let toBase : M.Cfg x → MBase.Cfg x := fun c ↦ ⟨c.q, c.inPos, c.inPos_le, c.work, c.workPos⟩
  have hbase_step : ∀ a b, M.Step x a b → MBase.Step x (toBase a) (toBase b) :=
    fun _ _ ⟨hna, hnr, w', dIn, dW, htr, hin, hp, hw⟩ ↦
      ⟨hna, hnr, w', dIn, dW, hbase_eq _ _ _ _ _ _ _ htr, hin, hp, hw⟩
  have hbase_acc : M.AcceptsInTime T x → MBase.AcceptsInTime T x :=
    fun ⟨c, hr, hc⟩ ↦ ⟨toBase c, reachesWithin_map toBase hbase_step hr, hc⟩
  have hbase_rej : M.RejectsInTime T x → MBase.RejectsInTime T x :=
    fun ⟨c, hr, hc⟩ ↦ ⟨toBase c, reachesWithin_map toBase hbase_step hr, hc⟩
  constructor
  · intro hacc
    have hb := (speedDetStep_reachesWithin_iff M.q₀ M.accept M.reject M.disjoint_accept_reject δM x
      T M.accept (Or.inl rfl)).mp (hbase_acc hacc)
    have hbJ : (baseSim^[J * B] (MBase.initCfg x)).q ∈ M.accept := by
      rw [← show (J * B - T) + T = J * B by omega, Function.iterate_add_apply,
        speedDetStep_halt (J * B - T) _ (Or.inl hb)]; exact hb
    dsimp only [GoodSim] at hgoodJ; rw [ite_eq_left hbJ] at hgoodJ
    exact acceptsInTime_mono ((speedDetStep_reachesWithin_iff q₀' acc' rej' hdisj' δ' x tTot acc'
      (Or.inl rfl)).mpr hgoodJ) htTot_le
  · intro hrej
    have hb := (speedDetStep_reachesWithin_iff M.q₀ M.accept M.reject M.disjoint_accept_reject δM x
      T M.reject (Or.inr rfl)).mp (hbase_rej hrej)
    have hbJ : (baseSim^[J * B] (MBase.initCfg x)).q ∈ M.reject := by
      rw [← show (J * B - T) + T = J * B by omega, Function.iterate_add_apply,
        speedDetStep_halt (J * B - T) _ (Or.inr hb)]; exact hb
    have hnaJ : (baseSim^[J * B] (MBase.initCfg x)).q ∉ M.accept :=
      Set.disjoint_right.mp M.disjoint_accept_reject hbJ
    dsimp only [GoodSim] at hgoodJ; rw [ite_eq_right hnaJ, ite_eq_left hbJ] at hgoodJ
    exact rejectsInTime_mono ((speedDetStep_reachesWithin_iff q₀' acc' rej' hdisj' δ' x tTot rej'
      (Or.inr rfl)).mpr hgoodJ) htTot_le

/-- Concrete non-vacuity witness exercising `InMultiTapeDTIME`, closure properties, and
linear time compression on a deterministic single-tape machine. -/
private theorem witness_multiTapeSpeedup :
    let L : Set (List Bool) := {x | x.head? = some true}
    InMultiTapeDTIME id (fun n ↦ 2 * n + 4) L ∧
    (∃ (Γ' : Type) (_ : Finite Γ') (M' : MultiTapeTM 2 Bool Γ'),
      M'.IsDeterministic ∧
      ∀ x : List Bool,
        (x ∈ L → M'.AcceptsInTime (2 * x.length + 12) x) ∧
        (x ∉ L → M'.RejectsInTime (2 * x.length + 12) x)) := by
  intro L
  let M : MultiTapeTM 1 Bool Unit :=
    MultiTapeTM.ofDet (Fin 3) 0 {1} {2} (by simp [Fin.ext_iff])
      fun q a _ ↦
        if q = 0 then
          match a with
          | some true => (1, fun _ ↦ none, .stay, fun _ ↦ .stay)
          | _ => (2, fun _ ↦ none, .stay, fun _ ↦ .stay)
        else (q, fun _ ↦ none, .stay, fun _ ↦ .stay)
  have hdet : M.IsDeterministic := MultiTapeTM.isDeterministic_ofDet _ _ _ _ _ _
  have hM : ∀ x : List Bool,
      (x ∈ L → M.AcceptsInTime 1 x) ∧ (x ∉ L → M.RejectsInTime 1 x) := by
    intro x
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have mkRun : ∀ (q' : M.Q), M.trans M.q₀ x[0]? (fun _ ↦ none) q' (fun _ ↦ none) .stay
        (fun _ ↦ .stay) →
        ∃ c : M.Cfg x, Relation.ReachesWithin (M.Step x) 1 (M.initCfg x) c ∧ c.q = q' :=
      fun q' htr ↦ ⟨⟨q', 0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩,
        Relation.reachesWithin_iff.mpr ⟨1, le_rfl, (Relation.reachesExact_one _ _ _).mpr
          ⟨h01, h02, fun _ ↦ none, .stay, fun _ ↦ .stay, htr, by simp, fun _ ↦ by simp,
            fun _ ↦ by simp [Function.update_eq_self]⟩⟩, rfl⟩
    cases x with
    | nil => exact ⟨fun h ↦ by simp [L] at h, fun _ ↦ mkRun (2 : Fin 3) (by simp [M])⟩
    | cons b bs => cases b with
      | false => exact ⟨fun h ↦ by simp [L] at h, fun _ ↦ mkRun (2 : Fin 3) (by simp [M])⟩
      | true => exact ⟨fun _ ↦ mkRun (1 : Fin 3) (by simp [M]), fun h ↦ absurd (by simp [L]) h⟩
  refine ⟨⟨1, Unit, inferInstance, M, hdet, fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ L
    · have ha := acceptsInTime_mono ((hM x).1 hx) (by omega : 1 ≤ 2 * x.length + 4)
      exact ⟨Or.inl ha, ⟨fun _ ↦ ha, fun _ ↦ hx⟩⟩
    · have hr := rejectsInTime_mono ((hM x).2 hx) (by omega : 1 ≤ 2 * x.length + 4)
      exact ⟨Or.inr hr, ⟨fun h ↦ absurd h hx, fun ha ↦ False.elim (hdet.not_accepts_and_rejects
        ⟨accepts_of_acceptsInTime ha, rejects_of_rejectsInTime hr⟩)⟩⟩
  · rcases exists_multiTapeTM_time_compress M hdet 2 (by omega) with ⟨Γ', hfin', M', hdet', hcomp⟩
    refine ⟨Γ', hfin', M', hdet', fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · simpa using (hcomp 1 x).1 ((hM x).1 hx)
    · simpa using (hcomp 1 x).2 ((hM x).2 hx)

end PaperLib.Computability.SchaeferHolantKernel
