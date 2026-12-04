module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import PaperLib.Computability.Complexity.Enumeration

import CslibFrontier.Computability.WordRAM.Allocation
import PaperLib.Computability.Complexity.LogWidthTuring

/-!
# Even/Odd Memory Staging and Framed Output Formatting for Backtrack Search

Provides functional memory models (`writeEvenList`, `writeContigList`), parameterized binary word
emitters (`emitEvenWord`, `emitContigWord`, `emitFramedNatEven`, `emitFramedNatContig`), and
structured `Cslib.WordRAM.Code .arithmetic` routines (`saveOrigInput`, `stageOrigOnEven`,
`stageExtOnEven`, `formatLeafOut`, `clearLeafOut`) managing odd-cell persistence, even-cell
subroutine input staging, and contiguous framed list output for iterative Backtrack Search on an
Enumeration RAM under standard Lean axioms.

## Main definitions

* `PaperLib.Complexity.writeEvenList`, `PaperLib.Complexity.writeContigList`: functional memory
  models for writing word lists to consecutive even addresses `2 * (p + 1 + i)` or contiguous
  addresses `base + p + i`.
* `PaperLib.Complexity.emitEvenWord`, `PaperLib.Complexity.emitContigWord`,
  `PaperLib.Complexity.emitFramedNatEven`, `PaperLib.Complexity.emitFramedNatContig`: framed binary
  word emitters parameterized over an arbitrary register bank `Fin r`.
* `PaperLib.Complexity.saveOrigInput`, `PaperLib.Complexity.stageOrigOnEven`,
  `PaperLib.Complexity.stageExtOnEven`, `PaperLib.Complexity.formatLeafOut`,
  `PaperLib.Complexity.clearLeafOut`: structured staging and output-formatting programs
  parameterized over caller registers in `Fin r`.

## Main results

* `PaperLib.Complexity.execWithin_emitEvenWord`, `PaperLib.Complexity.execWithin_emitContigWord`,
  `PaperLib.Complexity.execWithin_emitFramedNatEven`,
  `PaperLib.Complexity.execWithin_emitFramedNatContig`: exact step bounds, register preservation,
  and functional memory postconditions for the parameterized emitters.
* `PaperLib.Complexity.execWithin_saveOrigInput`: saves initial input words into odd memory cells
  and clears all even memory cells.
* `PaperLib.Complexity.execWithin_stageOrigOnEven`,
  `PaperLib.Complexity.execWithin_stageExtOnEven`: stages `words` or
  `frame orig ++ encList encNat pref` as `Data.init` on even memory cells without modifying odd
  memory cells.
* `PaperLib.Complexity.execWithin_formatLeafOut`, `PaperLib.Complexity.execWithin_clearLeafOut`:
  formats `(encList encNat u).map Bool.toNat` into a contiguous slice and clears that slice back to
  `0`.

## References

* S. A. Cook and R. A. Reckhow, *Time bounded random access machines*, Journal of Computer and
  System Sciences **7**(4) (1973), 354–375, `doi:10.1016/S0022-0000(73)80029-7`.
* R. C. Read and R. E. Tarjan, *Bounds on backtrack algorithms for listing cycles, paths, and
  spanning trees*, Networks **5**(3) (1975), 237–252, `doi:10.1002/net.1975.5.3.237`.

## Tags

word RAM, memory staging, framed encoding, backtrack search, enumeration complexity
-/

public section

namespace PaperLib.Complexity

open Cslib.WordRAM
open Turing.MultiTapeTM

/-! ### 1. Functional Memory Write Models -/

private theorem encList_append_eq {α : Type*} (e : α ↪ List Bool) (l₁ l₂ : List α) :
    encList e (l₁ ++ l₂) = encList e l₁ ++ encList e l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [encList_cons, ih, List.append_assoc]

/-- Write `bs` into consecutive positive even addresses `2 * (p + 1), 2 * (p + 2), …`. -/
def writeEvenList : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ
  | mem, _, [], a => mem a
  | mem, p, b :: bs, a => writeEvenList (Function.update mem (2 * (p + 1)) b) (p + 1) bs a

@[simp]
theorem writeEvenList_nil (mem : ℕ → ℕ) (p : ℕ) :
    writeEvenList mem p [] = mem := by
  rfl

@[simp]
theorem writeEvenList_odd (mem : ℕ → ℕ) :
    ∀ p (bs : List ℕ) k, writeEvenList mem p bs (2 * k + 1) = mem (2 * k + 1)
  | _, [], _ => rfl
  | p, _ :: bs, k => by
    rw [writeEvenList, writeEvenList_odd _ (p + 1) bs k, Function.update_of_ne (by omega)]

theorem writeEvenList_before (mem : ℕ → ℕ) :
    ∀ p (bs : List ℕ) k, k ≤ p → writeEvenList mem p bs (2 * k) = mem (2 * k)
  | _, [], _, _ => rfl
  | p, _ :: bs, k, hk => by
    rw [writeEvenList, writeEvenList_before _ (p + 1) bs k (by omega),
      Function.update_of_ne (by omega)]

theorem writeEvenList_after (mem : ℕ → ℕ) :
    ∀ p (bs : List ℕ) k, p + bs.length < k → writeEvenList mem p bs (2 * k) = mem (2 * k)
  | _, [], _, _ => rfl
  | p, _ :: bs, k, hk => by
    simp only [List.length_cons] at hk
    rw [writeEvenList, writeEvenList_after _ (p + 1) bs k (by omega),
      Function.update_of_ne (by omega)]

theorem writeEvenList_at (mem : ℕ → ℕ) :
    ∀ p (bs : List ℕ) i (hi : i < bs.length),
      writeEvenList mem p bs (2 * (p + 1 + i)) = bs[i]
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | p, _ :: bs, 0, _ => by
    rw [writeEvenList, Nat.add_zero, writeEvenList_before _ (p + 1) bs (p + 1) le_rfl]
    simp
  | p, _ :: bs, i + 1, hi => by
    rw [writeEvenList, show p + 1 + (i + 1) = (p + 1) + 1 + i by omega]
    exact writeEvenList_at _ (p + 1) bs i (by simpa using hi)

theorem writeEvenList_append (mem : ℕ → ℕ) :
    ∀ p (l₁ l₂ : List ℕ),
      writeEvenList mem p (l₁ ++ l₂) = writeEvenList (writeEvenList mem p l₁) (p + l₁.length) l₂
  | p, [], l₂ => by simp
  | p, _ :: l₁, l₂ => by
    simp only [List.cons_append, writeEvenList, List.length_cons,
      writeEvenList_append _ (p + 1) l₁ l₂, show p + (l₁.length + 1) = p + 1 + l₁.length by omega]

/-- Write `bs` into contiguous addresses `base + p, base + p + 1, …`. -/
def writeContigList : (ℕ → ℕ) → ℕ → ℕ → List ℕ → ℕ → ℕ
  | mem, _, _, [], a => mem a
  | mem, base, p, b :: bs, a =>
    writeContigList (Function.update mem (base + p) b) base (p + 1) bs a

@[simp]
theorem writeContigList_nil (mem : ℕ → ℕ) (base p : ℕ) :
    writeContigList mem base p [] = mem := by
  rfl

theorem writeContigList_lt_base (mem : ℕ → ℕ) (base : ℕ) :
    ∀ p (bs : List ℕ) a, a < base + p → writeContigList mem base p bs a = mem a
  | _, [], _, _ => rfl
  | p, _ :: bs, a, ha => by
    rw [writeContigList, writeContigList_lt_base _ base (p + 1) bs a (by omega),
      Function.update_of_ne (by omega)]

theorem writeContigList_ge_end (mem : ℕ → ℕ) (base : ℕ) :
    ∀ p (bs : List ℕ) a, base + p + bs.length ≤ a → writeContigList mem base p bs a = mem a
  | _, [], _, _ => rfl
  | p, _ :: bs, a, ha => by
    simp only [List.length_cons] at ha
    rw [writeContigList, writeContigList_ge_end _ base (p + 1) bs a (by omega),
      Function.update_of_ne (by omega)]

theorem writeContigList_at (mem : ℕ → ℕ) (base : ℕ) :
    ∀ p (bs : List ℕ) i (hi : i < bs.length),
      writeContigList mem base p bs (base + p + i) = bs[i]
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | p, _ :: bs, 0, _ => by
    rw [Nat.add_zero, writeContigList, writeContigList_lt_base _ base (p + 1) bs (base + p)
      (by omega)]
    simp
  | p, _ :: bs, i + 1, hi => by
    rw [writeContigList, show base + p + (i + 1) = base + (p + 1) + i by omega]
    exact writeContigList_at _ base (p + 1) bs i (by simpa using hi)

theorem writeContigList_append (mem : ℕ → ℕ) (base : ℕ) :
    ∀ p (l₁ l₂ : List ℕ),
      writeContigList mem base p (l₁ ++ l₂) =
        writeContigList (writeContigList mem base p l₁) base (p + l₁.length) l₂
  | p, [], l₂ => by simp
  | p, _ :: l₁, l₂ => by
    simp only [List.cons_append, writeContigList, List.length_cons,
      writeContigList_append _ base (p + 1) l₁ l₂,
      show p + (l₁.length + 1) = p + 1 + l₁.length by omega]

/-! ### 2. Framed Binary Word Emitters -/

private theorem list_ne {α : Type*} {l : List α} (hnd : l.Nodup) (a b : α) (i j : ℕ)
    (hij : i ≠ j := by decide) (hi : i < l.length := by simp)
    (hj : j < l.length := by simp) (ha : l[i]'hi = a := by rfl)
    (hb : l[j]'hj = b := by rfl) : a ≠ b := by
  subst ha hb; exact fun h ↦ hij (hnd.getElem_inj_iff.mp h)

private theorem upd_ne {α β : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup) (a b : α)
    (i j : ℕ) (hij : i ≠ j := by decide) (hi : i < l.length := by simp)
    (hj : j < l.length := by simp) (ha : l[i]'hi = a := by rfl)
    (hb : l[j]'hj = b := by rfl) {f : α → β} {v : β} :
    Function.update f b v a = f a :=
  Function.update_of_ne (list_ne hnd a b i j hij hi hj ha hb) v f

private theorem flatMap_frame_len (bs : List Bool) :
    ((bs.flatMap fun b ↦ [true, b]).map Bool.toNat).length = 2 * bs.length := by
  have h := length_frame bs
  simp only [frame, List.length_append, List.length_singleton] at h
  rw [List.length_map]; omega

private theorem decide_mod_two_toNat (v : ℕ) : (decide (v % 2 = 1)).toNat = v % 2 := by
  have := Nat.mod_lt v (by decide : 0 < 2)
  rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with hm | hm <;> simp [hm]

/-- Emit one word in `bReg` at even address `2 * (regs ptr + 1)` and increment `ptr`. -/
def emitEvenWord {r : ℕ} (one ptr scr bReg : Fin r) : Code .arithmetic r :=
  .seq (arithAdd scr ptr one) <|
  .seq (arithAdd scr scr scr) <|
  .seq (arithStore scr bReg) <|
  arithAdd ptr ptr one

/-- `emitEvenWord` is randomization-free. -/
theorem isRandFree_emitEvenWord {r : ℕ} (one ptr scr bReg : Fin r) :
    (emitEvenWord one ptr scr bReg).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Execute `emitEvenWord` in `4` instructions, writing `x.regs bReg` to `2 * (x.regs ptr + 1)`,
incrementing `ptr`, and preserving all registers other than `ptr` and `scr`. -/
theorem execWithin_emitEvenWord {r w : ℕ} {one ptr scr bReg : Fin r}
    (h_ptr_scr : ptr ≠ scr) (h_one_scr : one ≠ scr) (hb_scr : bReg ≠ scr)
    {x : Data r} (ho : x.regs one = 1) (hfit : Fits w (2 * (x.regs ptr + 1))) :
    ∃ y, ExecWithin w (emitEvenWord one ptr scr bReg) x y 4 ∧
      y.regs ptr = x.regs ptr + 1 ∧
      (∀ reg, reg ≠ ptr → reg ≠ scr → y.regs reg = x.regs reg) ∧
      y.mem = Function.update x.mem (2 * (x.regs ptr + 1)) (x.regs bReg) := by
  set p := x.regs ptr
  have hf1 : Fits w (p + x.regs one) := by rw [ho]; exact hfit.of_le (by omega)
  let x₁ := x.set scr (p + x.regs one)
  have hf2 : Fits w (x₁.regs scr + x₁.regs scr) := by
    simp only [x₁, Data.set_regs, Function.update_self, ho]; exact hfit.of_le (by omega)
  let x₂ := x₁.set scr (x₁.regs scr + x₁.regs scr)
  let x₃ := x₂.write (x₂.regs scr) (x₂.regs bReg)
  have hx₃_ptr : x₃.regs ptr = p := by simp [x₃, x₂, x₁, p, Function.update_of_ne h_ptr_scr]
  have hx₃_o : x₃.regs one = 1 := by simp [x₃, x₂, x₁, ho, Function.update_of_ne h_one_scr]
  have hf3 : Fits w (x₃.regs ptr + x₃.regs one) := by
    rw [hx₃_ptr, hx₃_o]; exact hfit.of_le (by omega)
  let x₄ := x₃.set ptr (x₃.regs ptr + x₃.regs one)
  refine ⟨x₄, (execWithin_arithAdd hf1).seq <|
    (execWithin_arithAdd hf2).seq <| ExecWithin.store.seq (execWithin_arithAdd hf3),
    by simp [x₄, hx₃_ptr, hx₃_o], ?_, ?_⟩
  · intro reg hrp hrs
    simp [x₄, x₃, x₂, x₁, Function.update_of_ne hrp, Function.update_of_ne hrs]
  · simp [x₄, x₃, x₂, x₁, Function.update_of_ne hb_scr, ho, ← two_mul]

/-- Emit one word in `bReg` at contiguous address `regs outPtr + regs ptr` and increment `ptr`. -/
def emitContigWord {r : ℕ} (one outPtr ptr scr bReg : Fin r) : Code .arithmetic r :=
  .seq (arithAdd scr outPtr ptr) <|
  .seq (arithStore scr bReg) <|
  arithAdd ptr ptr one

/-- `emitContigWord` is randomization-free. -/
theorem isRandFree_emitContigWord {r : ℕ} (one outPtr ptr scr bReg : Fin r) :
    (emitContigWord one outPtr ptr scr bReg).IsRandFree :=
  ⟨trivial, trivial, trivial⟩

/-- Execute `emitContigWord` in `3` instructions, writing `x.regs bReg` to
`x.regs outPtr + x.regs ptr`, incrementing `ptr`, and preserving registers other than `ptr` and
`scr`. -/
theorem execWithin_emitContigWord {r w : ℕ} {one outPtr ptr scr bReg : Fin r}
    (h_ptr_scr : ptr ≠ scr) (h_one_scr : one ≠ scr) (hb_scr : bReg ≠ scr)
    {x : Data r} (ho : x.regs one = 1)
    (hfit1 : Fits w (x.regs outPtr + x.regs ptr)) (hfit2 : Fits w (x.regs ptr + 1)) :
    ∃ y, ExecWithin w (emitContigWord one outPtr ptr scr bReg) x y 3 ∧
      y.regs ptr = x.regs ptr + 1 ∧
      (∀ reg, reg ≠ ptr → reg ≠ scr → y.regs reg = x.regs reg) ∧
      y.mem = Function.update x.mem (x.regs outPtr + x.regs ptr) (x.regs bReg) := by
  let x₁ := x.set scr (x.regs outPtr + x.regs ptr)
  let x₂ := x₁.write (x₁.regs scr) (x₁.regs bReg)
  have hx₂_ptr : x₂.regs ptr = x.regs ptr := by simp [x₂, x₁, Function.update_of_ne h_ptr_scr]
  have hx₂_o : x₂.regs one = 1 := by simp [x₂, x₁, ho, Function.update_of_ne h_one_scr]
  have hf2 : Fits w (x₂.regs ptr + x₂.regs one) := by rw [hx₂_ptr, hx₂_o]; exact hfit2
  let x₃ := x₂.set ptr (x₂.regs ptr + x₂.regs one)
  refine ⟨x₃, (execWithin_arithAdd hfit1).seq (ExecWithin.store.seq (execWithin_arithAdd hf2)),
    by simp [x₃, hx₂_ptr, hx₂_o], ?_, ?_⟩
  · intro reg hrp hrs
    simp [x₃, x₂, x₁, Function.update_of_ne hrp, Function.update_of_ne hrs]
  · simp [x₃, x₂, x₁, Function.update_of_ne hb_scr]

/-- Emit `(frame (regs val).bits).map Bool.toNat` at even cells starting from `regs ptr`. -/
def emitFramedNatEven {r : ℕ} (zero one two ptr val rem scr : Fin r) : Code .arithmetic r :=
  .seq
    (.loop (.lt zero val)
      (.seq (arithMod rem val two) <|
       .seq (arithDiv val val two) <|
       .seq (emitEvenWord one ptr scr one) (emitEvenWord one ptr scr rem)))
    (emitEvenWord one ptr scr zero)

/-- `emitFramedNatEven` is randomization-free. -/
theorem isRandFree_emitFramedNatEven {r : ℕ} (zero one two ptr val rem scr : Fin r) :
    (emitFramedNatEven zero one two ptr val rem scr).IsRandFree :=
  ⟨⟨trivial, trivial, isRandFree_emitEvenWord one ptr scr one,
    isRandFree_emitEvenWord one ptr scr rem⟩,
    isRandFree_emitEvenWord one ptr scr zero⟩

/-- Emit `(frame (regs val).bits).map Bool.toNat` contiguously at `regs outPtr + regs ptr`. -/
def emitFramedNatContig {r : ℕ} (zero one two outPtr ptr val rem scr : Fin r) :
    Code .arithmetic r :=
  .seq
    (.loop (.lt zero val)
      (.seq (arithMod rem val two) <|
       .seq (arithDiv val val two) <|
       .seq (emitContigWord one outPtr ptr scr one) (emitContigWord one outPtr ptr scr rem)))
    (emitContigWord one outPtr ptr scr zero)

/-- `emitFramedNatContig` is randomization-free. -/
theorem isRandFree_emitFramedNatContig {r : ℕ} (zero one two outPtr ptr val rem scr : Fin r) :
    (emitFramedNatContig zero one two outPtr ptr val rem scr).IsRandFree :=
  ⟨⟨trivial, trivial, isRandFree_emitContigWord one outPtr ptr scr one,
    isRandFree_emitContigWord one outPtr ptr scr rem⟩,
    isRandFree_emitContigWord one outPtr ptr scr zero⟩

/-- Execute `emitFramedNatEven` in `12 * v.bits.length + 6` instructions, advancing `ptr` by
`2 * v.bits.length + 1`, preserving registers other than `ptr`, `val`, `rem`, and `scr`, and
appending `(frame v.bits).map Bool.toNat` on consecutive even cells via `writeEvenList`. -/
theorem execWithin_emitFramedNatEven {r w : ℕ} {zero one two ptr val rem scr : Fin r}
    (hnd : [zero, one, two, ptr, val, rem, scr].Nodup) :
    ∀ (v : ℕ) {x : Data r},
      x.regs val = v → x.regs zero = 0 → x.regs one = 1 → x.regs two = 2 →
      Fits w v → Fits w (2 * (x.regs ptr + (2 * v.bits.length + 1))) →
      ∃ y, ExecWithin w (emitFramedNatEven zero one two ptr val rem scr) x y
        (12 * v.bits.length + 6) ∧
        y.regs ptr = x.regs ptr + (2 * v.bits.length + 1) ∧
        (∀ reg, reg ≠ ptr → reg ≠ val → reg ≠ rem → reg ≠ scr → y.regs reg = x.regs reg) ∧
        y.mem = writeEvenList x.mem (x.regs ptr) ((frame v.bits).map Bool.toNat) := by
  have hloop_aux :
      ∀ (v : ℕ) {x : Data r},
        x.regs val = v → x.regs zero = 0 → x.regs one = 1 → x.regs two = 2 →
        Fits w v → Fits w (2 * (x.regs ptr + (2 * v.bits.length + 1))) →
        ∃ y, ExecWithin w
          (.loop (.lt zero val)
            (.seq (arithMod rem val two) <|
             .seq (arithDiv val val two) <|
             .seq (emitEvenWord one ptr scr one) (emitEvenWord one ptr scr rem)))
          x y (12 * v.bits.length + 2) ∧
          y.regs zero = 0 ∧ y.regs one = 1 ∧
          y.regs ptr = x.regs ptr + 2 * v.bits.length ∧
          (∀ reg, reg ≠ ptr → reg ≠ val → reg ≠ rem → reg ≠ scr → y.regs reg = x.regs reg) ∧
          y.mem = writeEvenList x.mem (x.regs ptr)
            ((v.bits.flatMap fun b ↦ [true, b]).map Bool.toNat) := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro x hv hz ho htwo hfv hfit_p
      rcases Nat.eq_zero_or_pos v with rfl | hv_pos
      · have hncond : ¬(Cond.lt zero val).Holds x := by simp [hz, hv]
        exact ⟨x, (ExecWithin.loop_exit hncond).mono (by simp), hz, ho,
          by simp, fun _ _ _ _ _ ↦ rfl, by simp⟩
      · have hcond : (Cond.lt zero val).Holds x := by simp [hz, hv, hv_pos]
        have hf_mod : Fits w (x.regs val % x.regs two) := by
          rw [hv, htwo]; exact hfv.of_le (Nat.mod_le v 2)
        let x₁ := x.set rem (x.regs val % x.regs two)
        have hx₁_val : x₁.regs val = v := by simp [x₁, upd_ne hnd val rem 4 5, hv]
        have hx₁_two : x₁.regs two = 2 := by simp [x₁, upd_ne hnd two rem 2 5, htwo]
        have hf_div : Fits w (x₁.regs val / x₁.regs two) := by
          rw [hx₁_val, hx₁_two]; exact hfv.of_le (Nat.div_le_self v 2)
        let x₂ := x₁.set val (x₁.regs val / x₁.regs two)
        have hbits_eq := bits_eq_cons_of_pos hv_pos
        have hblen : v.bits.length = (v / 2).bits.length + 1 := by rw [hbits_eq]; simp
        have hx₂_ptr : x₂.regs ptr = x.regs ptr := by
          simp [x₂, x₁, upd_ne hnd ptr val 3 4, upd_ne hnd ptr rem 3 5]
        have hx₂_o : x₂.regs one = 1 := by
          simp [x₂, x₁, upd_ne hnd one val 1 4, upd_ne hnd one rem 1 5, ho]
        obtain ⟨x₃, he₃, hx₃_ptr, hx₃_pres, hx₃_mem⟩ :=
          execWithin_emitEvenWord (list_ne hnd ptr scr 3 6) (list_ne hnd one scr 1 6)
            (list_ne hnd one scr 1 6) hx₂_o (by rw [hx₂_ptr]; exact hfit_p.of_le (by omega))
        have hx₃_o : x₃.regs one = 1 :=
          (hx₃_pres one (list_ne hnd one ptr 1 3) (list_ne hnd one scr 1 6)).trans hx₂_o
        obtain ⟨x₄, he₄, hx₄_ptr, hx₄_pres, hx₄_mem⟩ :=
          execWithin_emitEvenWord (list_ne hnd ptr scr 3 6) (list_ne hnd one scr 1 6)
            (list_ne hnd rem scr 5 6) hx₃_o
            (by rw [hx₃_ptr, hx₂_ptr]; exact hfit_p.of_le (by omega))
        have hx₄_val : x₄.regs val = v / 2 := by
          rw [hx₄_pres val (list_ne hnd val ptr 4 3) (list_ne hnd val scr 4 6),
            hx₃_pres val (list_ne hnd val ptr 4 3) (list_ne hnd val scr 4 6)]
          simp [x₂, hx₁_val, hx₁_two]
        have hx₄_z : x₄.regs zero = 0 := by
          rw [hx₄_pres zero (list_ne hnd zero ptr 0 3) (list_ne hnd zero scr 0 6),
            hx₃_pres zero (list_ne hnd zero ptr 0 3) (list_ne hnd zero scr 0 6)]
          simp [x₂, x₁, upd_ne hnd zero val 0 4, upd_ne hnd zero rem 0 5, hz]
        have hx₄_o : x₄.regs one = 1 :=
          (hx₄_pres one (list_ne hnd one ptr 1 3) (list_ne hnd one scr 1 6)).trans hx₃_o
        have hx₄_two : x₄.regs two = 2 := by
          rw [hx₄_pres two (list_ne hnd two ptr 2 3) (list_ne hnd two scr 2 6),
            hx₃_pres two (list_ne hnd two ptr 2 3) (list_ne hnd two scr 2 6)]
          simp [x₂, upd_ne hnd two val 2 4, hx₁_two]
        have hx₄_ptr_eq : x₄.regs ptr = x.regs ptr + 2 := by rw [hx₄_ptr, hx₃_ptr, hx₂_ptr]
        obtain ⟨y, hey, hy_z, hy_o, hy_ptr, hy_pres, hy_mem⟩ :=
          ih (v / 2) (Nat.div_lt_self hv_pos (by decide)) hx₄_val hx₄_z hx₄_o hx₄_two
            (hfv.of_le (Nat.div_le_self v 2))
            (by rw [hx₄_ptr_eq]; rw [hblen] at hfit_p; exact hfit_p.of_le (by omega))
        have hbody := (execWithin_arithMod hf_mod).seq <|
          (execWithin_arithDiv hf_div).seq <| he₃.seq he₄
        refine ⟨y, (ExecWithin.loop_iter hcond hbody hey).mono (by rw [hblen]; omega),
          hy_z, hy_o, by rw [hy_ptr, hx₄_ptr_eq, hblen]; omega, ?_, ?_⟩
        · intro reg hrp hrv hrr hrs
          rw [hy_pres reg hrp hrv hrr hrs, hx₄_pres reg hrp hrs, hx₃_pres reg hrp hrs]
          simp [x₂, x₁, Function.update_of_ne hrv, Function.update_of_ne hrr]
        · have hx₃_rem : x₃.regs rem = v % 2 := by
            rw [hx₃_pres rem (list_ne hnd rem ptr 5 3) (list_ne hnd rem scr 5 6)]
            simp [x₂, x₁, upd_ne hnd rem val 5 4, hv, htwo]
          rw [hy_mem, hx₄_ptr_eq, hx₄_mem, hx₃_ptr, hx₃_rem, hx₃_mem, hx₂_ptr, hx₂_o,
            hbits_eq, List.flatMap_cons, List.map_append, List.map_cons, List.map_cons,
            List.map_nil, Bool.toNat_true, decide_mod_two_toNat]
          simp [writeEvenList, x₂, x₁]
  intro v x hv hz ho htwo hfv hfit_p
  obtain ⟨y₁, hy₁, hy₁_z, hy₁_o, hy₁_ptr, hy₁_pres, hy₁_mem⟩ :=
    hloop_aux v hv hz ho htwo hfv hfit_p
  obtain ⟨y, hy₂, hy_ptr, hy_pres, hy_mem⟩ :=
    execWithin_emitEvenWord (list_ne hnd ptr scr 3 6) (list_ne hnd one scr 1 6)
      (list_ne hnd zero scr 0 6) hy₁_o (by rw [hy₁_ptr]; exact hfit_p)
  refine ⟨y, hy₁.seq hy₂, by rw [hy_ptr, hy₁_ptr]; omega,
    fun reg hrp hrv hrr hrs ↦ (hy_pres reg hrp hrs).trans (hy₁_pres reg hrp hrv hrr hrs), ?_⟩
  rw [hy_mem, hy₁_z, hy₁_ptr, hy₁_mem, frame, List.map_append, writeEvenList_append,
    flatMap_frame_len]
  simp [writeEvenList]

/-- Execute `emitFramedNatContig` in `10 * v.bits.length + 5` instructions, advancing `ptr` by
`2 * v.bits.length + 1`, preserving registers other than `ptr`, `val`, `rem`, and `scr`, and
appending `(frame v.bits).map Bool.toNat` contiguously at `outPtr` via `writeContigList`. -/
theorem execWithin_emitFramedNatContig {r w : ℕ} {zero one two outPtr ptr val rem scr : Fin r}
    (hnd : [zero, one, two, outPtr, ptr, val, rem, scr].Nodup) :
    ∀ (v : ℕ) {x : Data r},
      x.regs val = v → x.regs zero = 0 → x.regs one = 1 → x.regs two = 2 →
      Fits w v → Fits w (x.regs outPtr + x.regs ptr + (2 * v.bits.length + 1)) →
      ∃ y, ExecWithin w (emitFramedNatContig zero one two outPtr ptr val rem scr) x y
        (10 * v.bits.length + 5) ∧
        y.regs ptr = x.regs ptr + (2 * v.bits.length + 1) ∧
        (∀ reg, reg ≠ ptr → reg ≠ val → reg ≠ rem → reg ≠ scr → y.regs reg = x.regs reg) ∧
        y.mem = writeContigList x.mem (x.regs outPtr) (x.regs ptr)
          ((frame v.bits).map Bool.toNat) := by
  have hloop_aux :
      ∀ (v : ℕ) {x : Data r},
        x.regs val = v → x.regs zero = 0 → x.regs one = 1 → x.regs two = 2 →
        Fits w v → Fits w (x.regs outPtr + x.regs ptr + (2 * v.bits.length + 1)) →
        ∃ y, ExecWithin w
          (.loop (.lt zero val)
            (.seq (arithMod rem val two) <|
             .seq (arithDiv val val two) <|
             .seq (emitContigWord one outPtr ptr scr one)
               (emitContigWord one outPtr ptr scr rem)))
          x y (10 * v.bits.length + 2) ∧
          y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs outPtr = x.regs outPtr ∧
          y.regs ptr = x.regs ptr + 2 * v.bits.length ∧
          (∀ reg, reg ≠ ptr → reg ≠ val → reg ≠ rem → reg ≠ scr → y.regs reg = x.regs reg) ∧
          y.mem = writeContigList x.mem (x.regs outPtr) (x.regs ptr)
            ((v.bits.flatMap fun b ↦ [true, b]).map Bool.toNat) := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro x hv hz ho htwo hfv hfit_p
      rcases Nat.eq_zero_or_pos v with rfl | hv_pos
      · have hncond : ¬(Cond.lt zero val).Holds x := by simp [hz, hv]
        exact ⟨x, (ExecWithin.loop_exit hncond).mono (by simp), hz, ho, rfl,
          by simp, fun _ _ _ _ _ ↦ rfl, by simp⟩
      · have hcond : (Cond.lt zero val).Holds x := by simp [hz, hv, hv_pos]
        have hf_mod : Fits w (x.regs val % x.regs two) := by
          rw [hv, htwo]; exact hfv.of_le (Nat.mod_le v 2)
        let x₁ := x.set rem (x.regs val % x.regs two)
        have hx₁_val : x₁.regs val = v := by simp [x₁, upd_ne hnd val rem 5 6, hv]
        have hx₁_two : x₁.regs two = 2 := by simp [x₁, upd_ne hnd two rem 2 6, htwo]
        have hf_div : Fits w (x₁.regs val / x₁.regs two) := by
          rw [hx₁_val, hx₁_two]; exact hfv.of_le (Nat.div_le_self v 2)
        let x₂ := x₁.set val (x₁.regs val / x₁.regs two)
        have hbits_eq := bits_eq_cons_of_pos hv_pos
        have hblen : v.bits.length = (v / 2).bits.length + 1 := by rw [hbits_eq]; simp
        have hx₂_outptr : x₂.regs outPtr = x.regs outPtr := by
          simp [x₂, x₁, upd_ne hnd outPtr val 3 5, upd_ne hnd outPtr rem 3 6]
        have hx₂_ptr : x₂.regs ptr = x.regs ptr := by
          simp [x₂, x₁, upd_ne hnd ptr val 4 5, upd_ne hnd ptr rem 4 6]
        have hx₂_o : x₂.regs one = 1 := by
          simp [x₂, x₁, upd_ne hnd one val 1 5, upd_ne hnd one rem 1 6, ho]
        obtain ⟨x₃, he₃, hx₃_ptr, hx₃_pres, hx₃_mem⟩ :=
          execWithin_emitContigWord (list_ne hnd ptr scr 4 7) (list_ne hnd one scr 1 7)
            (list_ne hnd one scr 1 7) hx₂_o
            (by rw [hx₂_outptr, hx₂_ptr]; exact hfit_p.of_le (by omega))
            (by rw [hx₂_ptr]; exact hfit_p.of_le (by omega))
        have hx₃_o : x₃.regs one = 1 :=
          (hx₃_pres one (list_ne hnd one ptr 1 4) (list_ne hnd one scr 1 7)).trans hx₂_o
        have hx₃_outptr : x₃.regs outPtr = x.regs outPtr :=
          (hx₃_pres outPtr (list_ne hnd outPtr ptr 3 4)
            (list_ne hnd outPtr scr 3 7)).trans hx₂_outptr
        obtain ⟨x₄, he₄, hx₄_ptr, hx₄_pres, hx₄_mem⟩ :=
          execWithin_emitContigWord (list_ne hnd ptr scr 4 7) (list_ne hnd one scr 1 7)
            (list_ne hnd rem scr 6 7) hx₃_o
            (by rw [hx₃_outptr, hx₃_ptr, hx₂_ptr]; exact hfit_p.of_le (by omega))
            (by rw [hx₃_ptr, hx₂_ptr]; exact hfit_p.of_le (by omega))
        have hx₄_val : x₄.regs val = v / 2 := by
          rw [hx₄_pres val (list_ne hnd val ptr 5 4) (list_ne hnd val scr 5 7),
            hx₃_pres val (list_ne hnd val ptr 5 4) (list_ne hnd val scr 5 7)]
          simp [x₂, hx₁_val, hx₁_two]
        have hx₄_z : x₄.regs zero = 0 := by
          rw [hx₄_pres zero (list_ne hnd zero ptr 0 4) (list_ne hnd zero scr 0 7),
            hx₃_pres zero (list_ne hnd zero ptr 0 4) (list_ne hnd zero scr 0 7)]
          simp [x₂, x₁, upd_ne hnd zero val 0 5, upd_ne hnd zero rem 0 6, hz]
        have hx₄_o : x₄.regs one = 1 :=
          (hx₄_pres one (list_ne hnd one ptr 1 4) (list_ne hnd one scr 1 7)).trans hx₃_o
        have hx₄_two : x₄.regs two = 2 := by
          rw [hx₄_pres two (list_ne hnd two ptr 2 4) (list_ne hnd two scr 2 7),
            hx₃_pres two (list_ne hnd two ptr 2 4) (list_ne hnd two scr 2 7)]
          simp [x₂, upd_ne hnd two val 2 5, hx₁_two]
        have hx₄_outptr : x₄.regs outPtr = x.regs outPtr :=
          (hx₄_pres outPtr (list_ne hnd outPtr ptr 3 4)
            (list_ne hnd outPtr scr 3 7)).trans hx₃_outptr
        have hx₄_ptr_eq : x₄.regs ptr = x.regs ptr + 2 := by rw [hx₄_ptr, hx₃_ptr, hx₂_ptr]
        obtain ⟨y, hey, hy_z, hy_o, hy_outptr, hy_ptr, hy_pres, hy_mem⟩ :=
          ih (v / 2) (Nat.div_lt_self hv_pos (by decide)) hx₄_val hx₄_z hx₄_o hx₄_two
            (hfv.of_le (Nat.div_le_self v 2))
            (by rw [hx₄_outptr, hx₄_ptr_eq]; rw [hblen] at hfit_p; exact hfit_p.of_le (by omega))
        have hbody := (execWithin_arithMod hf_mod).seq <|
          (execWithin_arithDiv hf_div).seq <| he₃.seq he₄
        refine ⟨y, (ExecWithin.loop_iter hcond hbody hey).mono (by rw [hblen]; omega),
          hy_z, hy_o, hy_outptr.trans hx₄_outptr, by rw [hy_ptr, hx₄_ptr_eq, hblen]; omega, ?_, ?_⟩
        · intro reg hrp hrv hrr hrs
          rw [hy_pres reg hrp hrv hrr hrs, hx₄_pres reg hrp hrs, hx₃_pres reg hrp hrs]
          simp [x₂, x₁, Function.update_of_ne hrv, Function.update_of_ne hrr]
        · have hx₃_rem : x₃.regs rem = v % 2 := by
            rw [hx₃_pres rem (list_ne hnd rem ptr 6 4) (list_ne hnd rem scr 6 7)]
            simp [x₂, x₁, upd_ne hnd rem val 6 5, hv, htwo]
          rw [hy_mem, hx₄_outptr, hx₄_ptr_eq, hx₄_mem, hx₃_outptr, hx₃_ptr, hx₃_rem, hx₃_mem,
            hx₂_outptr, hx₂_ptr, hx₂_o, hbits_eq, List.flatMap_cons, List.map_append,
            List.map_cons, List.map_cons, List.map_nil, Bool.toNat_true, decide_mod_two_toNat]
          simp [writeContigList, x₂, x₁, Nat.add_assoc]
  intro v x hv hz ho htwo hfv hfit_p
  obtain ⟨y₁, hy₁, hy₁_z, hy₁_o, hy₁_outptr, hy₁_ptr, hy₁_pres, hy₁_mem⟩ :=
    hloop_aux v hv hz ho htwo hfv hfit_p
  obtain ⟨y, hy₂, hy_ptr, hy_pres, hy_mem⟩ :=
    execWithin_emitContigWord (list_ne hnd ptr scr 4 7) (list_ne hnd one scr 1 7)
      (list_ne hnd zero scr 0 7) hy₁_o
      (by rw [hy₁_outptr, hy₁_ptr]; exact hfit_p.of_le (by omega))
      (by rw [hy₁_ptr]; exact hfit_p.of_le (by omega))
  refine ⟨y, hy₁.seq hy₂, by rw [hy_ptr, hy₁_ptr]; omega,
    fun reg hrp hrv hrr hrs ↦ (hy_pres reg hrp hrs).trans (hy₁_pres reg hrp hrv hrr hrs), ?_⟩
  rw [hy_mem, hy₁_z, hy₁_outptr, hy₁_ptr, hy₁_mem, frame, List.map_append,
    writeContigList_append, flatMap_frame_len]
  simp [writeContigList]

/-! ### 3. Input Saving, Subroutine Input Staging, and Leaf Formatting -/

private def clearEvenAux {r : ℕ} (zero one stop idx scr : Fin r) : Code .arithmetic r :=
  .seq (arithConst idx 0) <|
  .loop (.lt idx stop) <|
    .seq (arithAdd scr idx idx) <|
    .seq (arithStore scr zero) <|
    arithAdd idx idx one

private theorem isRandFree_clearEvenAux {r : ℕ} (zero one stop idx scr : Fin r) :
    (clearEvenAux zero one stop idx scr).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial⟩

private theorem execWithin_clearEvenAux {r w : ℕ} {zero one stop idx scr : Fin r}
    (hnd : [zero, one, stop, idx, scr].Nodup)
    {x : Data r} (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hfit : Fits w (2 * x.regs stop)) :
    ∃ y, ExecWithin w (clearEvenAux zero one stop idx scr) x y (5 * x.regs stop + 3) ∧
      (∀ reg, reg ≠ idx → reg ≠ scr → y.regs reg = x.regs reg) ∧
      (∀ k < x.regs stop, y.mem (2 * k) = 0) ∧
      (∀ k, x.regs stop ≤ k → y.mem (2 * k) = x.mem (2 * k)) ∧
      (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1)) := by
  set B := x.regs stop
  have hfitB : Fits w B := hfit.of_le (by omega)
  let Inv : Data r → Prop := fun y ↦
    y.regs idx ≤ B ∧ (∀ reg, reg ≠ idx → reg ≠ scr → y.regs reg = x.regs reg) ∧
    (∀ k < y.regs idx, y.mem (2 * k) = 0) ∧
    (∀ k, y.regs idx ≤ k → y.mem (2 * k) = x.mem (2 * k)) ∧
    (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1))
  let x₀ := x.set idx 0
  have hInv0 : Inv x₀ := ⟨by simp [x₀], fun _ hri _ ↦ by simp [x₀, Function.update_of_ne hri],
    fun _ hk ↦ by simp [x₀] at hk, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨y, hloop, ⟨_, hy_pres, hy_lo, hy_hi, hy_odd⟩, hncond⟩ :=
    ExecWithin.loop_invariant (cond := .lt idx stop) Inv (fun y ↦ B - y.regs idx) (T := 3)
      (fun y ⟨hy_le, hy_pres, hy_lo, hy_hi, hy_odd⟩ hcond ↦ by
        have hy_stop : y.regs stop = B :=
          hy_pres stop (list_ne hnd stop idx 2 3) (list_ne hnd stop scr 2 4)
        have hi_lt : y.regs idx < B := by simpa [hy_stop] using hcond
        set i := y.regs idx
        have hy_z : y.regs zero = 0 :=
          (hy_pres zero (list_ne hnd zero idx 0 3) (list_ne hnd zero scr 0 4)).trans hz
        have hy_o : y.regs one = 1 :=
          (hy_pres one (list_ne hnd one idx 1 3) (list_ne hnd one scr 1 4)).trans ho
        have hf1 : Fits w (i + i) := hfit.of_le (by omega)
        let u₁ := y.set scr (i + i); let u₂ := u₁.write (u₁.regs scr) (u₁.regs zero)
        have hu₂_idx : u₂.regs idx = i := by simp [u₂, u₁, i, upd_ne hnd idx scr 3 4]
        have hu₂_o : u₂.regs one = 1 := by simp [u₂, u₁, hy_o, upd_ne hnd one scr 1 4]
        have hf2 : Fits w (u₂.regs idx + u₂.regs one) := by
          rw [hu₂_idx, hu₂_o]; exact hfitB.of_le (by omega)
        let u₃ := u₂.set idx (u₂.regs idx + u₂.regs one)
        have hmem_u₃ : u₃.mem = Function.update y.mem (2 * i) 0 := by
          simp [u₃, u₂, u₁, upd_ne hnd zero scr 0 4, hy_z, ← two_mul]
        refine ⟨u₃, (execWithin_arithAdd hf1).seq (ExecWithin.store.seq (execWithin_arithAdd hf2)),
          ⟨by simp [u₃, hu₂_idx, hu₂_o]; omega, ?_, ?_, ?_, ?_⟩,
          by simp [u₃, hu₂_idx, hu₂_o]; omega⟩
        · intro reg hri hrs
          simp [u₃, u₂, u₁, Function.update_of_ne hri, Function.update_of_ne hrs,
            hy_pres reg hri hrs]
        · intro k hk
          simp only [u₃, hu₂_idx, hu₂_o, Data.set_regs, Function.update_self] at hk
          rw [hmem_u₃]; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
          · simp
          · rw [Function.update_of_ne (by omega)]; exact hy_lo k hlt
        · intro k hk; simp only [u₃, hu₂_idx, hu₂_o, Data.set_regs, Function.update_self] at hk
          rw [hmem_u₃, Function.update_of_ne (by omega)]; exact hy_hi k (by omega)
        · intro k; rw [hmem_u₃, Function.update_of_ne (by omega)]; exact hy_odd k)
      hInv0
  have hy_stop : y.regs stop = B :=
    hy_pres stop (list_ne hnd stop idx 2 3) (list_ne hnd stop scr 2 4)
  have hy_eq : y.regs idx = B := by simp [hy_stop] at hncond; omega
  refine ⟨y, ((ExecWithin.const (fits_zero w)).seq hloop).mono (by simp [x₀]; omega),
    hy_pres, fun k hk ↦ hy_lo k (hy_eq ▸ hk), fun k hk ↦ hy_hi k (hy_eq ▸ hk), hy_odd⟩

/-- Save initial input (`L₀ = *0` words at `1 .. L₀`) backwards into odd cells `2 * (i + 1) + 1`,
then zero even cells `0 .. 2 * L₀`. -/
def saveOrigInput {r : ℕ} (zero one two lenReg idx ptr val scr : Fin r) : Code .arithmetic r :=
  .seq (arithConst zero 0) <|
  .seq (arithConst one 1) <|
  .seq (arithConst two 2) <|
  .seq (arithLoad lenReg zero) <|
  .seq (arithCopy idx lenReg) <|
  .seq
    (.loop (.lt zero idx)
      (.seq (arithLoad val idx) <|
       .seq (arithAdd scr idx idx) <|
       .seq (arithAdd scr scr one) <|
       .seq (arithStore scr val) <|
       arithSub idx idx one)) <|
  .seq (arithAdd ptr lenReg one) <|
  clearEvenAux zero one ptr idx scr

/-- `saveOrigInput` is randomization-free. -/
theorem isRandFree_saveOrigInput {r : ℕ} (zero one two lenReg idx ptr val scr : Fin r) :
    (saveOrigInput zero one two lenReg idx ptr val scr).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩,
    trivial, isRandFree_clearEvenAux zero one ptr idx scr⟩

/-- Execute `saveOrigInput` on `Data.init words` in `12 * words.length + 20` instructions,
initializing constants `0, 1, 2` and `lenReg = words.length`, copying `words` to odd addresses
`2 * (i + 1) + 1`, and zeroing all higher odd cells and all even addresses. -/
theorem execWithin_saveOrigInput {r w : ℕ} {zero one two lenReg idx ptr val scr : Fin r}
    (hnd : [zero, one, two, lenReg, idx, ptr, val, scr].Nodup) (words : List ℕ)
    (hfit : Fits w (2 * (words.length + 1) + 1)) :
    ∃ y, ExecWithin w (saveOrigInput zero one two lenReg idx ptr val scr) (Data.init words) y
      (12 * words.length + 20) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs lenReg = words.length ∧
      (∀ i (hi : i < words.length), y.mem (2 * (i + 1) + 1) = words[i]) ∧
      (∀ j, words.length < j → y.mem (2 * j + 1) = 0) ∧
      (∀ k, y.mem (2 * k) = 0) := by
  set L₀ := words.length; let x₀ : Data r := Data.init words
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf2 : Fits w 2 := hfit.of_le (by omega)
  let x₁ := x₀.set zero 0; let x₂ := x₁.set one 1; let x₃ := x₂.set two 2
  let x₄ := x₃.set lenReg (x₃.mem (x₃.regs zero)); let x₅ := x₄.set idx (x₄.regs lenReg)
  have hx₃_z : x₃.regs zero = 0 := by
    simp [x₃, x₂, x₁, upd_ne hnd zero two 0 2, upd_ne hnd zero one 0 1]
  have hx₄_L0 : x₄.regs lenReg = L₀ := by simp [x₄, hx₃_z, x₃, x₂, x₁, x₀, L₀]
  have hx₅_L0 : x₅.regs lenReg = L₀ := by simp [x₅, upd_ne hnd lenReg idx 3 4, hx₄_L0]
  have hx₅_idx : x₅.regs idx = L₀ := by simp [x₅, hx₄_L0]
  have hx₅_z : x₅.regs zero = 0 := by
    simp [x₅, x₄, upd_ne hnd zero idx 0 4, upd_ne hnd zero lenReg 0 3, hx₃_z]
  have hx₅_o : x₅.regs one = 1 := by
    simp [x₅, x₄, x₃, x₂, upd_ne hnd one idx 1 4, upd_ne hnd one lenReg 1 3,
      upd_ne hnd one two 1 2]
  have hx₅_two : x₅.regs two = 2 := by
    simp [x₅, x₄, x₃, upd_ne hnd two idx 2 4, upd_ne hnd two lenReg 2 3]
  let Inv : Data r → Prop := fun y ↦
    y.regs idx ≤ L₀ ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs lenReg = L₀ ∧
    (∀ i, y.regs idx < i → i ≤ L₀ → y.mem (2 * i + 1) = words.getD (i - 1) 0) ∧
    (∀ a, (∀ i, y.regs idx < i → i ≤ L₀ → a ≠ 2 * i + 1) → y.mem a = x₀.mem a)
  have hInv5 : Inv x₅ := ⟨by simp [hx₅_idx], hx₅_z, hx₅_o, hx₅_two, hx₅_L0,
    fun i h1 _ ↦ by simp [hx₅_idx] at h1; omega, fun _ _ ↦ rfl⟩
  obtain ⟨x₆, hloop, ⟨_, hx₆_z, hx₆_o, hx₆_two, hx₆_L0, hx₆_saved, hx₆_rest⟩, hncond⟩ :=
    ExecWithin.loop_invariant (cond := .lt zero idx) Inv (fun y ↦ y.regs idx) (T := 5)
      (fun y ⟨hy_le, hy_z, hy_o, hy_two, hy_L0, hy_saved, hy_rest⟩ hcond ↦ by
        set i := y.regs idx
        have hpos : 0 < i := by simpa [hy_z] using hcond
        have hread : y.mem i = words.getD (i - 1) 0 := by
          rw [hy_rest i (fun j hj _ ↦ by omega)]
          simp only [x₀]; conv_lhs => rw [show i = (i - 1) + 1 by omega]; rw [Data.init_mem_succ]
        let u₁ := y.set val (y.mem i)
        have hu₁_idx : u₁.regs idx = i := by simp [u₁, upd_ne hnd idx val 4 6, i]
        have hf_a1 : Fits w (u₁.regs idx + u₁.regs idx) := by
          rw [hu₁_idx]; exact hfit.of_le (by omega)
        let u₂ := u₁.set scr (u₁.regs idx + u₁.regs idx)
        have hu₂_scr : u₂.regs scr = 2 * i := by simp [u₂, hu₁_idx, ← two_mul]
        have hu₂_o : u₂.regs one = 1 := by
          simp [u₂, u₁, upd_ne hnd one scr 1 7, upd_ne hnd one val 1 6, hy_o]
        have hf_a2 : Fits w (u₂.regs scr + u₂.regs one) := by
          rw [hu₂_scr, hu₂_o]; exact hfit.of_le (by omega)
        let u₃ := u₂.set scr (u₂.regs scr + u₂.regs one)
        let u₄ := u₃.write (u₃.regs scr) (u₃.regs val)
        have hu₄_idx : u₄.regs idx = i := by simp [u₄, u₃, u₂, upd_ne hnd idx scr 4 7, hu₁_idx]
        have hu₄_o : u₄.regs one = 1 := by simp [u₄, u₃, upd_ne hnd one scr 1 7, hu₂_o]
        have hf_sub : Fits w (u₄.regs idx - u₄.regs one) := by
          rw [hu₄_idx, hu₄_o]; exact hfit.of_le (by omega)
        let u₅ := u₄.set idx (u₄.regs idx - u₄.regs one)
        have hu₅_mem : u₅.mem = Function.update y.mem (2 * i + 1) (words.getD (i - 1) 0) := by
          have hu₂_val : u₂.regs val = words.getD (i - 1) 0 := by
            simp [u₂, u₁, upd_ne hnd val scr 6 7, hread]
          simp [u₅, u₄, u₃, hu₂_scr, hu₂_o, upd_ne hnd val scr 6 7, hu₂_val]; rfl
        refine ⟨u₅, ExecWithin.load.seq <| (execWithin_arithAdd hf_a1).seq <|
          (execWithin_arithAdd hf_a2).seq <| ExecWithin.store.seq (execWithin_arithSub hf_sub),
          ⟨by simp [u₅, hu₄_idx, hu₄_o]; omega,
           by simp [u₅, u₄, u₃, u₂, u₁, upd_ne hnd zero idx 0 4, upd_ne hnd zero scr 0 7,
             upd_ne hnd zero val 0 6, hy_z],
           by simp [u₅, upd_ne hnd one idx 1 4, hu₄_o],
           by simp [u₅, u₄, u₃, u₂, u₁, upd_ne hnd two idx 2 4, upd_ne hnd two scr 2 7,
             upd_ne hnd two val 2 6, hy_two],
           by simp [u₅, u₄, u₃, u₂, u₁, upd_ne hnd lenReg idx 3 4, upd_ne hnd lenReg scr 3 7,
             upd_ne hnd lenReg val 3 6, hy_L0], ?_, ?_⟩, by simp [u₅, hu₄_idx, hu₄_o]; omega⟩
        · intro j hj1 hj2
          simp only [u₅, hu₄_idx, hu₄_o, Data.set_regs, Function.update_self] at hj1
          rw [hu₅_mem]; by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne (by omega)]; exact hy_saved j (by omega) hj2
        · intro a ha; simp only [u₅, hu₄_idx, hu₄_o, Data.set_regs, Function.update_self] at ha
          rw [hu₅_mem, Function.update_of_ne (ha i (by omega) hy_le)]
          exact hy_rest a fun j hj1 hj2 ↦ ha j (by omega) hj2)
      hInv5
  have hx₆_idx0 : x₆.regs idx = 0 := by simp [hx₆_z] at hncond; omega
  have hf_ptr : Fits w (x₆.regs lenReg + x₆.regs one) := by
    rw [hx₆_L0, hx₆_o]; exact hfit.of_le (by omega)
  let x₇ := x₆.set ptr (x₆.regs lenReg + x₆.regs one)
  have hx₇_ptr : x₇.regs ptr = L₀ + 1 := by simp [x₇, hx₆_L0, hx₆_o]
  have hnd_clr : [zero, one, ptr, idx, scr].Nodup := by
    simp [List.nodup_cons, list_ne hnd zero one 0 1, list_ne hnd zero ptr 0 5,
      list_ne hnd zero idx 0 4, list_ne hnd zero scr 0 7, list_ne hnd one ptr 1 5,
      list_ne hnd one idx 1 4, list_ne hnd one scr 1 7, list_ne hnd ptr idx 5 4,
      list_ne hnd ptr scr 5 7, list_ne hnd idx scr 4 7]
  obtain ⟨y, hey, hy_pres, hy_even_lo, hy_even_hi, hy_odd⟩ :=
    execWithin_clearEvenAux hnd_clr (x := x₇)
      (by simp [x₇, upd_ne hnd zero ptr 0 5, hx₆_z])
      (by simp [x₇, upd_ne hnd one ptr 1 5, hx₆_o]) (by rw [hx₇_ptr]; exact hfit.of_le (by omega))
  have hsetup := (ExecWithin.const (fits_zero w)).seq <| (ExecWithin.const hf1).seq <|
    (ExecWithin.const hf2).seq <| ExecWithin.load.seq <| ExecWithin.copy.seq <|
    hloop.seq <| (execWithin_arithAdd hf_ptr).seq hey
  refine ⟨y, hsetup.mono (by rw [hx₅_idx, hx₇_ptr]; omega),
    (hy_pres zero (list_ne hnd zero idx 0 4) (list_ne hnd zero scr 0 7)).trans
      (by simp [x₇, upd_ne hnd zero ptr 0 5, hx₆_z]),
    (hy_pres one (list_ne hnd one idx 1 4) (list_ne hnd one scr 1 7)).trans
      (by simp [x₇, upd_ne hnd one ptr 1 5, hx₆_o]),
    (hy_pres two (list_ne hnd two idx 2 4) (list_ne hnd two scr 2 7)).trans
      (by simp [x₇, upd_ne hnd two ptr 2 5, hx₆_two]),
    (hy_pres lenReg (list_ne hnd lenReg idx 3 4) (list_ne hnd lenReg scr 3 7)).trans
      (by simp [x₇, upd_ne hnd lenReg ptr 3 5, hx₆_L0, L₀]), ?_, ?_, ?_⟩
  · intro i hi; rw [hy_odd (i + 1)]; simp only [x₇, Data.set_mem]
    rw [hx₆_saved (i + 1) (by omega) (by omega), Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · intro j hj; rw [hy_odd j]; simp only [x₇, Data.set_mem]
    rw [hx₆_rest (2 * j + 1) (fun i _ h2 heq ↦ by omega)]
    simp only [x₀]; rw [show 2 * j + 1 = (2 * j) + 1 by omega, Data.init_mem_succ,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · intro k; by_cases hk : k < L₀ + 1
    · exact hy_even_lo k (by rw [hx₇_ptr]; exact hk)
    · rw [hy_even_hi k (by rw [hx₇_ptr]; omega)]
      simp only [x₇, Data.set_mem]; rw [hx₆_rest (2 * k) (fun i _ _ heq ↦ by omega)]
      simp only [x₀]; rw [show 2 * k = (2 * k - 1) + 1 by omega, Data.init_mem_succ,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- Copy saved `words` (`L₀ = regs lenReg` words at `2 * (i + 1) + 1`) to even addresses
`0, 2, …, 2 * L₀`. -/
def stageOrigOnEven {r : ℕ} (zero one lenReg idx val rem scr : Fin r) : Code .arithmetic r :=
  .seq (arithStore zero lenReg) <|
  .seq (arithConst idx 0) <|
  .loop (.lt idx lenReg)
    (.seq (arithAdd scr idx one) <|
     .seq (arithAdd scr scr scr) <|
     .seq (arithAdd rem scr one) <|
     .seq (arithLoad val rem) <|
     .seq (arithStore scr val) <|
     arithAdd idx idx one)

/-- `stageOrigOnEven` is randomization-free. -/
theorem isRandFree_stageOrigOnEven {r : ℕ} (zero one lenReg idx val rem scr : Fin r) :
    (stageOrigOnEven zero one lenReg idx val rem scr).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Execute `stageOrigOnEven` in `8 * words.length + 4` instructions, staging `words` as
`Data.init words` on even memory cells while preserving odd memory cells and registers other than
`idx`, `scr`, `rem`, and `val`. -/
theorem execWithin_stageOrigOnEven {r w : ℕ} {zero one lenReg idx val rem scr : Fin r}
    (hnd : [zero, one, lenReg, idx, val, rem, scr].Nodup) (words : List ℕ)
    {x : Data r} (hz : x.regs zero = 0) (ho : x.regs one = 1) (hL0 : x.regs lenReg = words.length)
    (hwords : ∀ i (hi : i < words.length), x.mem (2 * (i + 1) + 1) = words[i])
    (heven : ∀ k, x.mem (2 * k) = 0) (hfit : Fits w (2 * (words.length + 1) + 1)) :
    ∃ y, ExecWithin w (stageOrigOnEven zero one lenReg idx val rem scr) x y
      (8 * words.length + 4) ∧
      (∀ reg, reg ≠ idx → reg ≠ scr → reg ≠ rem → reg ≠ val → y.regs reg = x.regs reg) ∧
      (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1)) ∧
      (∀ d : ℕ, ∀ k, y.mem (2 * k) = (Data.init words : Data d).mem k) := by
  set L₀ := words.length; let x₁ := x.write (x.regs zero) (x.regs lenReg); let x₂ := x₁.set idx 0
  let Inv : Data r → Prop := fun y ↦
    y.regs idx ≤ L₀ ∧
    (∀ reg, reg ≠ idx → reg ≠ scr → reg ≠ rem → reg ≠ val → y.regs reg = x.regs reg) ∧
    (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1)) ∧ y.mem 0 = L₀ ∧
    (∀ j, j < y.regs idx → y.mem (2 * (j + 1)) = words.getD j 0) ∧
    (∀ k, y.regs idx < k → y.mem (2 * k) = 0)
  have hx₂_mem : x₂.mem = Function.update x.mem 0 L₀ := by simp [x₂, x₁, hz, hL0]
  have hInv2 : Inv x₂ := ⟨by simp [x₂],
    fun reg hri _ _ _ ↦ by simp [x₂, x₁, Function.update_of_ne hri],
    fun k ↦ by rw [hx₂_mem, Function.update_of_ne (by omega)],
    by rw [hx₂_mem]; simp, fun _ hj ↦ by simp [x₂] at hj,
    fun k hk ↦ by simp [x₂] at hk; rw [hx₂_mem, Function.update_of_ne (by omega), heven k]⟩
  obtain ⟨y, hloop, ⟨_, hy_pres, hy_odd, hy_m0, hy_lo, hy_hi⟩, hncond⟩ :=
    ExecWithin.loop_invariant (cond := .lt idx lenReg) Inv (fun y ↦ L₀ - y.regs idx) (T := 6)
      (fun y ⟨hy_le, hy_pres, hy_odd, hy_m0, hy_lo, hy_hi⟩ hcond ↦ by
        have hy_L0 : y.regs lenReg = L₀ :=
          (hy_pres lenReg (list_ne hnd lenReg idx 2 3) (list_ne hnd lenReg scr 2 6)
            (list_ne hnd lenReg rem 2 5) (list_ne hnd lenReg val 2 4)).trans hL0
        have hy_o : y.regs one = 1 :=
          (hy_pres one (list_ne hnd one idx 1 3) (list_ne hnd one scr 1 6)
            (list_ne hnd one rem 1 5) (list_ne hnd one val 1 4)).trans ho
        set i := y.regs idx
        have hi : i < L₀ := by simpa [hy_L0] using hcond
        have hf1 : Fits w (i + y.regs one) := by rw [hy_o]; exact hfit.of_le (by omega)
        let u₁ := y.set scr (i + y.regs one)
        have hu₁_scr : u₁.regs scr = i + 1 := by simp [u₁, hy_o]
        have hf2 : Fits w (u₁.regs scr + u₁.regs scr) := by
          rw [hu₁_scr]; exact hfit.of_le (by omega)
        let u₂ := u₁.set scr (u₁.regs scr + u₁.regs scr)
        have hu₂_scr : u₂.regs scr = 2 * (i + 1) := by simp [u₂, hu₁_scr, ← two_mul]
        have hu₂_o : u₂.regs one = 1 := by simp [u₂, u₁, upd_ne hnd one scr 1 6, hy_o]
        have hf3 : Fits w (u₂.regs scr + u₂.regs one) := by
          rw [hu₂_scr, hu₂_o]; exact hfit.of_le (by omega)
        let u₃ := u₂.set rem (u₂.regs scr + u₂.regs one)
        let u₄ := u₃.set val (u₃.mem (u₃.regs rem)); let u₅ := u₄.write (u₄.regs scr) (u₄.regs val)
        have hu₅_idx : u₅.regs idx = i := by
          simp [u₅, u₄, u₃, u₂, u₁, upd_ne hnd idx val 3 4, upd_ne hnd idx rem 3 5,
            upd_ne hnd idx scr 3 6, i]
        have hu₅_o : u₅.regs one = 1 := by
          simp [u₅, u₄, u₃, upd_ne hnd one val 1 4, upd_ne hnd one rem 1 5, hu₂_o]
        have hf4 : Fits w (u₅.regs idx + u₅.regs one) := by
          rw [hu₅_idx, hu₅_o]; exact hfit.of_le (by omega)
        let u₆ := u₅.set idx (u₅.regs idx + u₅.regs one)
        have hu₆_idx : u₆.regs idx = i + 1 := by simp [u₆, hu₅_idx, hu₅_o]
        have hu₆_mem : u₆.mem = Function.update y.mem (2 * (i + 1)) words[i] := by
          have hu₂_m : u₂.mem (2 * (i + 1) + 1) = words[i] := by
            change y.mem _ = _; rw [hy_odd (i + 1), hwords i hi]
          simp [u₆, u₅, u₄, u₃, upd_ne hnd scr val 6 4, upd_ne hnd scr rem 6 5,
            hu₂_scr, hu₂_o, hu₂_m]; rfl
        refine ⟨u₆, (execWithin_arithAdd hf1).seq <| (execWithin_arithAdd hf2).seq <|
          (execWithin_arithAdd hf3).seq <| ExecWithin.load.seq <|
          ExecWithin.store.seq (execWithin_arithAdd hf4),
          ⟨by rw [hu₆_idx]; omega, ?_, ?_, ?_, ?_, ?_⟩, by rw [hu₆_idx]; omega⟩
        · intro reg hri hrs hrr hrv
          simp [u₆, u₅, u₄, u₃, u₂, u₁, Function.update_of_ne hri, Function.update_of_ne hrs,
            Function.update_of_ne hrr, Function.update_of_ne hrv, hy_pres reg hri hrs hrr hrv]
        · intro k; rw [hu₆_mem, Function.update_of_ne (by omega)]; exact hy_odd k
        · rw [hu₆_mem, Function.update_of_ne (by omega)]; exact hy_m0
        · intro j hj; rw [hu₆_idx] at hj; rw [hu₆_mem]
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          · rw [Function.update_of_ne (by omega)]; exact hy_lo j hlt
        · intro k hk; rw [hu₆_idx] at hk; rw [hu₆_mem, Function.update_of_ne (by omega)]
          exact hy_hi k (by omega))
      hInv2
  have hy_L0 : y.regs lenReg = L₀ :=
    (hy_pres lenReg (list_ne hnd lenReg idx 2 3) (list_ne hnd lenReg scr 2 6)
      (list_ne hnd lenReg rem 2 5) (list_ne hnd lenReg val 2 4)).trans hL0
  have hy_idx_eq : y.regs idx = L₀ := by simp [hy_L0] at hncond; omega
  refine ⟨y, (ExecWithin.store.seq ((ExecWithin.const (fits_zero w)).seq hloop)).mono
    (by simp [x₂]; omega), hy_pres, hy_odd, ?_⟩
  intro d k; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa [L₀] using hy_m0
  · by_cases hk_le : k ≤ L₀
    · have h1 := hy_lo (k - 1) (by omega); rw [show k - 1 + 1 = k by omega] at h1; rw [h1]
      conv_rhs => rw [show k = (k - 1) + 1 by omega]; rw [Data.init_mem_succ]
    · rw [hy_hi k (by omega), show k = (k - 1) + 1 by omega, Data.init_mem_succ,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

private theorem execWithin_loadOddAt {r w : ℕ} {origLen two idx one scr val : Fin r}
    (h_idx_scr : idx ≠ scr) (h_one_scr : one ≠ scr) {z : Data r} {L₀ j v : ℕ}
    (hL0 : z.regs origLen = L₀) (htwo : z.regs two = 2) (hj : z.regs idx = j)
    (ho : z.regs one = 1) (hmem : z.mem (2 * (L₀ + 2 + j) + 1) = v)
    (hfit : Fits w (2 * (L₀ + 2 + j) + 1)) :
    ∃ x, x.regs val = v ∧
      (∀ reg, reg ≠ scr → reg ≠ val → x.regs reg = z.regs reg) ∧
      x.mem = z.mem ∧
      ∀ {rest : Code .arithmetic r} {y : Data r} {T : ℕ},
        ExecWithin w rest x y T →
        ExecWithin w
          (.seq (arithAdd scr origLen two) <| .seq (arithAdd scr scr idx) <|
           .seq (arithAdd scr scr scr) <| .seq (arithAdd scr scr one) <|
           .seq (arithLoad val scr) rest) z y (5 + T) := by
  have hf1 : Fits w (z.regs origLen + z.regs two) := by rw [hL0, htwo]; exact hfit.of_le (by omega)
  let v₁ := z.set scr (z.regs origLen + z.regs two)
  have hv₁_scr : v₁.regs scr = L₀ + 2 := by simp [v₁, hL0, htwo]
  have hv₁_idx : v₁.regs idx = j := by simp [v₁, Function.update_of_ne h_idx_scr, hj]
  have hf2 : Fits w (v₁.regs scr + v₁.regs idx) := by
    rw [hv₁_scr, hv₁_idx]; exact hfit.of_le (by omega)
  let v₂ := v₁.set scr (v₁.regs scr + v₁.regs idx)
  have hv₂_scr : v₂.regs scr = L₀ + 2 + j := by simp [v₂, hv₁_scr, hv₁_idx]
  have hf3 : Fits w (v₂.regs scr + v₂.regs scr) := by rw [hv₂_scr]; exact hfit.of_le (by omega)
  let v₃ := v₂.set scr (v₂.regs scr + v₂.regs scr)
  have hv₃_scr : v₃.regs scr = 2 * (L₀ + 2 + j) := by simp [v₃, hv₂_scr, ← two_mul]
  have hv₃_o : v₃.regs one = 1 := by simp [v₃, v₂, v₁, Function.update_of_ne h_one_scr, ho]
  have hf4 : Fits w (v₃.regs scr + v₃.regs one) := by
    rw [hv₃_scr, hv₃_o]; exact hfit.of_le (by omega)
  let v₄ := v₃.set scr (v₃.regs scr + v₃.regs one)
  let v₅ := v₄.set val (v₄.mem (v₄.regs scr))
  have hv₅_val : v₅.regs val = v := by
    have hv₄_scr : v₄.regs scr = 2 * (L₀ + 2 + j) + 1 := by simp [v₄, hv₃_scr, hv₃_o]
    have hv₄_mem : v₄.mem = z.mem := rfl
    simp only [v₅, Data.set_regs, Function.update_self, hv₄_scr, hv₄_mem, hmem]
  refine ⟨v₅, hv₅_val,
    fun reg hrs hrv ↦ by
      simp [v₅, v₄, v₃, v₂, v₁, Function.update_of_ne hrv, Function.update_of_ne hrs],
    rfl, fun {rest y T} hrest ↦ by
      have h := (execWithin_arithAdd hf1).seq <| (execWithin_arithAdd hf2).seq <|
        (execWithin_arithAdd hf3).seq <| (execWithin_arithAdd hf4).seq <|
          ExecWithin.load.seq hrest
      rwa [show 1 + (1 + (1 + (1 + (1 + T)))) = 5 + T by omega] at h⟩

/-- Stage `(frame orig ++ encList encNat pref).map Bool.toNat` onto even addresses
`0, 2, …, 2 * subLen`. -/
def stageExtOnEven {r : ℕ} (zero one two origLen prefLen idx ptr val rem scr : Fin r) :
    Code .arithmetic r :=
  .seq (arithConst ptr 0) <|
  .seq (arithConst idx 0) <|
  .seq
    (.loop (.lt idx origLen)
      (.seq (emitEvenWord one ptr scr one) <|
       .seq (arithAdd scr idx one) <|
       .seq (arithAdd scr scr scr) <|
       .seq (arithAdd scr scr one) <|
       .seq (arithLoad val scr) <|
       .seq (emitEvenWord one ptr scr val) <|
       arithAdd idx idx one)) <|
  .seq (emitEvenWord one ptr scr zero) <|
  .seq (arithConst idx 0) <|
  .seq
    (.loop (.lt idx prefLen)
      (.seq (arithAdd scr origLen two) <|
       .seq (arithAdd scr scr idx) <|
       .seq (arithAdd scr scr scr) <|
       .seq (arithAdd scr scr one) <|
       .seq (arithLoad val scr) <|
       .seq (emitFramedNatEven zero one two ptr val rem scr) <|
       arithAdd idx idx one)) <|
  arithStore zero ptr

/-- `stageExtOnEven` is randomization-free. -/
theorem isRandFree_stageExtOnEven {r : ℕ}
    (zero one two origLen prefLen idx ptr val rem scr : Fin r) :
    (stageExtOnEven zero one two origLen prefLen idx ptr val rem scr).IsRandFree :=
  ⟨trivial, trivial,
    ⟨isRandFree_emitEvenWord one ptr scr one, trivial, trivial, trivial, trivial,
      isRandFree_emitEvenWord one ptr scr val, trivial⟩,
    isRandFree_emitEvenWord one ptr scr zero, trivial,
    ⟨trivial, trivial, trivial, trivial, trivial,
      isRandFree_emitFramedNatEven zero one two ptr val rem scr, trivial⟩,
    trivial⟩

/-- Execute `stageExtOnEven` in `16 * orig.length + pref.length * (12 * d + 22) + 20`
instructions, staging `(frame orig ++ encList encNat pref).map Bool.toNat` as `Data.init` on even
memory cells while preserving odd memory cells and registers other than `ptr`, `idx`, `scr`, `val`,
and `rem`. -/
theorem execWithin_stageExtOnEven {r w : ℕ}
    {zero one two origLen prefLen idx ptr val rem scr : Fin r}
    (hnd : [zero, one, two, origLen, prefLen, idx, ptr, val, rem, scr].Nodup)
    (orig : List Bool) (pref : List ℕ) {d : ℕ} (hpref_d : ∀ v ∈ pref, v ≤ d)
    {x : Data r} (hz : x.regs zero = 0) (ho : x.regs one = 1) (htwo : x.regs two = 2)
    (hL0 : x.regs origLen = orig.length) (hpref_len : x.regs prefLen = pref.length)
    (horig : ∀ i (hi : i < orig.length), x.mem (2 * (i + 1) + 1) = orig[i].toNat)
    (hpref_mem : ∀ j (hj : j < pref.length), x.mem (2 * (orig.length + 2 + j) + 1) = pref[j])
    (heven : ∀ k, x.mem (2 * k) = 0) (hfit_d : Fits w d)
    (hfit_addr : Fits w (2 * (2 * orig.length + 2 + pref.length * (2 * d + 1) + pref.length))) :
    let subBits := frame orig ++ encList encNat pref
    ∃ y, ExecWithin w (stageExtOnEven zero one two origLen prefLen idx ptr val rem scr) x y
      (16 * orig.length + pref.length * (12 * d + 22) + 20) ∧
      (∀ reg, reg ≠ ptr → reg ≠ idx → reg ≠ scr → reg ≠ val → reg ≠ rem → y.regs reg = x.regs reg) ∧
      (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1)) ∧
      (∀ r_sub : ℕ, ∀ k, y.mem (2 * k) =
        (Data.init (subBits.map Bool.toNat) : Data r_sub).mem k) := by
  intro subBits
  set L₀ := orig.length
  let x₀ := (x.set ptr 0).set idx 0
  let Inv1 : Data r → Prop := fun y ↦
    y.regs idx ≤ L₀ ∧ y.regs ptr = 2 * y.regs idx ∧
    (∀ reg, reg ≠ ptr → reg ≠ idx → reg ≠ scr → reg ≠ val → y.regs reg = x.regs reg) ∧
    y.mem = writeEvenList x.mem 0
      (((orig.take (y.regs idx)).flatMap fun b ↦ [true, b]).map Bool.toNat)
  have hInv1_0 : Inv1 x₀ := ⟨by simp [x₀],
    by simp [x₀, upd_ne hnd ptr idx 6 5],
    fun reg hrp hri _ _ ↦ by simp [x₀, Function.update_of_ne hrp, Function.update_of_ne hri],
    by simp [x₀]⟩
  obtain ⟨y₁, hloop1, ⟨_, hy₁_ptr, hy₁_pres, hy₁_mem⟩, hncond1⟩ :=
    ExecWithin.loop_invariant (cond := .lt idx origLen) Inv1 (fun y ↦ L₀ - y.regs idx) (T := 13)
      (fun y ⟨hy_le, hy_ptr, hy_pres, hy_mem⟩ hcond ↦ by
        have hy_L0 : y.regs origLen = L₀ :=
          (hy_pres origLen (list_ne hnd origLen ptr 3 6) (list_ne hnd origLen idx 3 5)
            (list_ne hnd origLen scr 3 9) (list_ne hnd origLen val 3 7)).trans hL0
        have hy_o : y.regs one = 1 :=
          (hy_pres one (list_ne hnd one ptr 1 6) (list_ne hnd one idx 1 5)
            (list_ne hnd one scr 1 9) (list_ne hnd one val 1 7)).trans ho
        set i := y.regs idx
        have hi : i < L₀ := by simpa [hy_L0] using hcond
        obtain ⟨w₁, he₁, hw₁_ptr, hw₁_pres, hw₁_mem⟩ :=
          execWithin_emitEvenWord (list_ne hnd ptr scr 6 9) (list_ne hnd one scr 1 9)
            (list_ne hnd one scr 1 9) hy_o (by rw [hy_ptr]; exact hfit_addr.of_le (by omega))
        have hw₁_idx : w₁.regs idx = i :=
          hw₁_pres idx (list_ne hnd idx ptr 5 6) (list_ne hnd idx scr 5 9)
        have hw₁_o : w₁.regs one = 1 :=
          (hw₁_pres one (list_ne hnd one ptr 1 6) (list_ne hnd one scr 1 9)).trans hy_o
        have hf_a1 : Fits w (w₁.regs idx + w₁.regs one) := by
          rw [hw₁_idx, hw₁_o]; exact hfit_addr.of_le (by omega)
        let w₂ := w₁.set scr (w₁.regs idx + w₁.regs one)
        have hw₂_scr : w₂.regs scr = i + 1 := by simp [w₂, hw₁_idx, hw₁_o]
        have hf_a2 : Fits w (w₂.regs scr + w₂.regs scr) := by
          rw [hw₂_scr]; exact hfit_addr.of_le (by omega)
        let w₃ := w₂.set scr (w₂.regs scr + w₂.regs scr)
        have hw₃_scr : w₃.regs scr = 2 * (i + 1) := by simp [w₃, hw₂_scr, ← two_mul]
        have hw₃_o : w₃.regs one = 1 := by simp [w₃, w₂, upd_ne hnd one scr 1 9, hw₁_o]
        have hf_a3 : Fits w (w₃.regs scr + w₃.regs one) := by
          rw [hw₃_scr, hw₃_o]; exact hfit_addr.of_le (by omega)
        let w₄ := w₃.set scr (w₃.regs scr + w₃.regs one)
        let w₅ := w₄.set val (w₄.mem (w₄.regs scr))
        have hw₅_val : w₅.regs val = orig[i].toNat := by
          have hw₄_scr : w₄.regs scr = 2 * (i + 1) + 1 := by simp [w₄, hw₃_scr, hw₃_o]
          have hw₄_mem : w₄.mem = Function.update y.mem (2 * (2 * i + 1)) 1 := by
            simp [w₄, w₃, w₂, hw₁_mem, hy_ptr, hy_o]
          simp only [w₅, Data.set_regs, Function.update_self, hw₄_scr, hw₄_mem]
          rw [Function.update_of_ne (by omega), hy_mem, writeEvenList_odd, horig i hi]
        have hw₅_o : w₅.regs one = 1 := by
          simp [w₅, w₄, upd_ne hnd one val 1 7, upd_ne hnd one scr 1 9, hw₃_o]
        have hw₅_ptr : w₅.regs ptr = 2 * i + 1 := by
          simp [w₅, w₄, w₃, w₂, upd_ne hnd ptr val 6 7, upd_ne hnd ptr scr 6 9, hw₁_ptr, hy_ptr]
        obtain ⟨w₆, he₆, hw₆_ptr, hw₆_pres, hw₆_mem⟩ :=
          execWithin_emitEvenWord (list_ne hnd ptr scr 6 9) (list_ne hnd one scr 1 9)
            (list_ne hnd val scr 7 9) hw₅_o (by rw [hw₅_ptr]; exact hfit_addr.of_le (by omega))
        have hw₆_idx : w₆.regs idx = i := by
          rw [hw₆_pres idx (list_ne hnd idx ptr 5 6) (list_ne hnd idx scr 5 9)]
          simp [w₅, w₄, w₃, w₂, upd_ne hnd idx val 5 7, upd_ne hnd idx scr 5 9, hw₁_idx]
        have hw₆_o : w₆.regs one = 1 :=
          (hw₆_pres one (list_ne hnd one ptr 1 6) (list_ne hnd one scr 1 9)).trans hw₅_o
        have hf_inc : Fits w (w₆.regs idx + w₆.regs one) := by
          rw [hw₆_idx, hw₆_o]; exact hfit_addr.of_le (by omega)
        let w₇ := w₆.set idx (w₆.regs idx + w₆.regs one)
        have hw₇_idx : w₇.regs idx = i + 1 := by simp [w₇, hw₆_idx, hw₆_o]
        refine ⟨w₇, he₁.seq <| (execWithin_arithAdd hf_a1).seq <|
          (execWithin_arithAdd hf_a2).seq <| (execWithin_arithAdd hf_a3).seq <|
          ExecWithin.load.seq <| he₆.seq (execWithin_arithAdd hf_inc),
          ⟨by rw [hw₇_idx]; omega,
           by simp [w₇, upd_ne hnd ptr idx 6 5, hw₆_ptr, hw₅_ptr]; omega, ?_, ?_⟩,
          by rw [hw₇_idx]; omega⟩
        · intro reg hrp hri hrs hrv
          simp [w₇, Function.update_of_ne hri, hw₆_pres reg hrp hrs, w₅, w₄, w₃, w₂,
            Function.update_of_ne hrv, Function.update_of_ne hrs, hw₁_pres reg hrp hrs,
            hy_pres reg hrp hri hrs hrv]
        · have htake_succ : orig.take (i + 1) = orig.take i ++ [orig[i]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
          rw [hw₇_idx, htake_succ, List.flatMap_append, List.map_append, writeEvenList_append,
            Nat.zero_add, flatMap_frame_len, List.length_take_of_le hi.le]
          rw [show w₇.mem = w₆.mem from rfl, hw₆_mem, hw₅_ptr, hw₅_val,
            show w₅.mem = w₁.mem from rfl, hw₁_mem, hy_ptr, hy_o, hy_mem]
          simp [writeEvenList, Nat.add_assoc])
      hInv1_0
  have hy₁_L0 : y₁.regs origLen = L₀ :=
    (hy₁_pres origLen (list_ne hnd origLen ptr 3 6) (list_ne hnd origLen idx 3 5)
      (list_ne hnd origLen scr 3 9) (list_ne hnd origLen val 3 7)).trans hL0
  have hy₁_idx_eq : y₁.regs idx = L₀ := by simp [hy₁_L0] at hncond1; omega
  have hy₁_o : y₁.regs one = 1 :=
    (hy₁_pres one (list_ne hnd one ptr 1 6) (list_ne hnd one idx 1 5)
      (list_ne hnd one scr 1 9) (list_ne hnd one val 1 7)).trans ho
  have hy₁_z : y₁.regs zero = 0 :=
    (hy₁_pres zero (list_ne hnd zero ptr 0 6) (list_ne hnd zero idx 0 5)
      (list_ne hnd zero scr 0 9) (list_ne hnd zero val 0 7)).trans hz
  obtain ⟨y₂, he_delim, hy₂_ptr, hy₂_pres, hy₂_mem⟩ :=
    execWithin_emitEvenWord (list_ne hnd ptr scr 6 9) (list_ne hnd one scr 1 9)
      (list_ne hnd zero scr 0 9) hy₁_o
      (by rw [hy₁_ptr, hy₁_idx_eq]; exact hfit_addr.of_le (by omega))
  have hy₂_mem_eq : y₂.mem = writeEvenList x.mem 0 ((frame orig).map Bool.toNat) := by
    rw [hy₂_mem, hy₁_z, hy₁_ptr, hy₁_idx_eq, hy₁_mem, hy₁_idx_eq, List.take_length,
      frame, List.map_append, writeEvenList_append, Nat.zero_add, flatMap_frame_len]
    simp [writeEvenList, L₀]
  let y₃ := y₂.set idx 0
  let Inv2 : Data r → Prop := fun z ↦
    z.regs idx ≤ pref.length ∧
    z.regs ptr = (2 * L₀ + 1) + (encList encNat (pref.take (z.regs idx))).length ∧
    (∀ reg, reg ≠ ptr → reg ≠ idx → reg ≠ scr → reg ≠ val → reg ≠ rem → z.regs reg = x.regs reg) ∧
    z.mem = writeEvenList x.mem 0
      ((frame orig ++ encList encNat (pref.take (z.regs idx))).map Bool.toNat)
  have hInv2_0 : Inv2 y₃ := ⟨by simp [y₃],
    by simp [y₃, upd_ne hnd ptr idx 6 5, hy₂_ptr, hy₁_ptr, hy₁_idx_eq],
    fun reg hrp hri hrs hrv _ ↦ by
      simp [y₃, Function.update_of_ne hri, hy₂_pres reg hrp hrs, hy₁_pres reg hrp hri hrs hrv],
    by simp [y₃, hy₂_mem_eq]⟩
  have hnd_emit : [zero, one, two, ptr, val, rem, scr].Nodup :=
    hnd.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.refl _)))))))
  obtain ⟨y₄, hloop2, ⟨_, hy₄_ptr, hy₄_pres, hy₄_mem⟩, hncond2⟩ :=
    ExecWithin.loop_invariant (cond := .lt idx prefLen) Inv2
      (fun z ↦ pref.length - z.regs idx) (T := 12 * d + 12)
      (fun z ⟨hz_le, hz_ptr, hz_pres, hz_mem⟩ hcond ↦ by
        have hz_q : z.regs prefLen = pref.length :=
          (hz_pres prefLen (list_ne hnd prefLen ptr 4 6) (list_ne hnd prefLen idx 4 5)
            (list_ne hnd prefLen scr 4 9) (list_ne hnd prefLen val 4 7)
            (list_ne hnd prefLen rem 4 8)).trans hpref_len
        have hz_L0 : z.regs origLen = L₀ :=
          (hz_pres origLen (list_ne hnd origLen ptr 3 6) (list_ne hnd origLen idx 3 5)
            (list_ne hnd origLen scr 3 9) (list_ne hnd origLen val 3 7)
            (list_ne hnd origLen rem 3 8)).trans hL0
        have hz_z : z.regs zero = 0 :=
          (hz_pres zero (list_ne hnd zero ptr 0 6) (list_ne hnd zero idx 0 5)
            (list_ne hnd zero scr 0 9) (list_ne hnd zero val 0 7)
            (list_ne hnd zero rem 0 8)).trans hz
        have hz_o : z.regs one = 1 :=
          (hz_pres one (list_ne hnd one ptr 1 6) (list_ne hnd one idx 1 5)
            (list_ne hnd one scr 1 9) (list_ne hnd one val 1 7)
            (list_ne hnd one rem 1 8)).trans ho
        have hz_two : z.regs two = 2 :=
          (hz_pres two (list_ne hnd two ptr 2 6) (list_ne hnd two idx 2 5)
            (list_ne hnd two scr 2 9) (list_ne hnd two val 2 7)
            (list_ne hnd two rem 2 8)).trans htwo
        set j := z.regs idx
        have hj : j < pref.length := by simpa [hz_q] using hcond
        have hpj_le : pref[j] ≤ d := hpref_d pref[j] (List.getElem_mem hj)
        have hpj_bits : pref[j].bits.length ≤ d := (bits_length_le_self pref[j]).trans hpj_le
        have hlen_prefix : (encList encNat (pref.take j)).length ≤ j * (2 * d + 1) := by
          have h1 := length_encList_encNat_le (u := pref.take j) (d := d)
            fun v hv ↦ hpref_d v (List.mem_of_mem_take hv)
          rwa [List.length_take_of_le hj.le] at h1
        obtain ⟨v₅, hv₅_val, hv₅_pres, hv₅_mem, hwrap⟩ :=
          execWithin_loadOddAt (list_ne hnd idx scr 5 9) (list_ne hnd one scr 1 9)
            hz_L0 hz_two rfl hz_o (by rw [hz_mem, writeEvenList_odd, hpref_mem j hj])
            (hfit_addr.of_le (by omega))
        have hv₅_ptr : v₅.regs ptr = (2 * L₀ + 1) + (encList encNat (pref.take j)).length :=
          (hv₅_pres ptr (list_ne hnd ptr scr 6 9) (list_ne hnd ptr val 6 7)).trans hz_ptr
        obtain ⟨v₆, he_fr, hv₆_ptr, hv₆_pres, hv₆_mem⟩ :=
          execWithin_emitFramedNatEven hnd_emit pref[j] hv₅_val
            ((hv₅_pres zero (list_ne hnd zero scr 0 9) (list_ne hnd zero val 0 7)).trans hz_z)
            ((hv₅_pres one (list_ne hnd one scr 1 9) (list_ne hnd one val 1 7)).trans hz_o)
            ((hv₅_pres two (list_ne hnd two scr 2 9) (list_ne hnd two val 2 7)).trans hz_two)
            (hfit_d.of_le hpj_le)
            (by
              rw [hv₅_ptr]; refine hfit_addr.of_le ?_
              have : (j + 1) * (2 * d + 1) ≤ pref.length * (2 * d + 1) :=
                Nat.mul_le_mul_right _ hj
              rw [Nat.succ_mul] at this; omega)
        have hv₆_idx : v₆.regs idx = j :=
          (hv₆_pres idx (list_ne hnd idx ptr 5 6) (list_ne hnd idx val 5 7)
            (list_ne hnd idx rem 5 8) (list_ne hnd idx scr 5 9)).trans
            (hv₅_pres idx (list_ne hnd idx scr 5 9) (list_ne hnd idx val 5 7))
        have hv₆_o : v₆.regs one = 1 :=
          (hv₆_pres one (list_ne hnd one ptr 1 6) (list_ne hnd one val 1 7)
            (list_ne hnd one rem 1 8) (list_ne hnd one scr 1 9)).trans
            ((hv₅_pres one (list_ne hnd one scr 1 9) (list_ne hnd one val 1 7)).trans hz_o)
        have hf_inc : Fits w (v₆.regs idx + v₆.regs one) := by
          rw [hv₆_idx, hv₆_o]; exact hfit_addr.of_le (by omega)
        let v₇ := v₆.set idx (v₆.regs idx + v₆.regs one)
        have hv₇_idx : v₇.regs idx = j + 1 := by simp [v₇, hv₆_idx, hv₆_o]
        have htake_u : pref.take (j + 1) = pref.take j ++ [pref[j]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
        refine ⟨v₇, (hwrap (he_fr.seq (execWithin_arithAdd hf_inc))).mono (by omega),
          ⟨by rw [hv₇_idx]; omega, ?_, ?_, ?_⟩, by rw [hv₇_idx]; omega⟩
        · rw [hv₇_idx, htake_u, encList_append_eq, encList_cons, encList_nil, List.append_nil,
            List.length_append, length_frame, encNat_apply]
          simp [v₇, upd_ne hnd ptr idx 6 5, hv₆_ptr, hv₅_ptr, Nat.add_assoc]
        · intro reg hrp hri hrs hrv hrr
          simp only [v₇, Data.set_regs, Function.update_of_ne hri]
          rw [hv₆_pres reg hrp hrv hrr hrs, hv₅_pres reg hrs hrv,
            hz_pres reg hrp hri hrs hrv hrr]
        · have hlen_pre2 :
              ((frame orig ++ encList encNat (pref.take j)).map Bool.toNat).length =
                (2 * L₀ + 1) + (encList encNat (pref.take j)).length := by simp [L₀]
          rw [hv₇_idx, htake_u, encList_append_eq, encList_cons, encList_nil, List.append_nil,
            encNat_apply, ← List.append_assoc, List.map_append, writeEvenList_append,
            Nat.zero_add, hlen_pre2]
          rw [show v₇.mem = v₆.mem from rfl, hv₆_mem, hv₅_ptr, hv₅_mem, hz_mem])
      hInv2_0
  have hy₄_q : y₄.regs prefLen = pref.length :=
    (hy₄_pres prefLen (list_ne hnd prefLen ptr 4 6) (list_ne hnd prefLen idx 4 5)
      (list_ne hnd prefLen scr 4 9) (list_ne hnd prefLen val 4 7)
      (list_ne hnd prefLen rem 4 8)).trans hpref_len
  have hy₄_idx_eq : y₄.regs idx = pref.length := by simp [hy₄_q] at hncond2; omega
  have hy₄_z : y₄.regs zero = 0 :=
    (hy₄_pres zero (list_ne hnd zero ptr 0 6) (list_ne hnd zero idx 0 5)
      (list_ne hnd zero scr 0 9) (list_ne hnd zero val 0 7)
      (list_ne hnd zero rem 0 8)).trans hz
  let y₅ := y₄.write (y₄.regs zero) (y₄.regs ptr)
  have hx₀_idx : x₀.regs idx = 0 := by simp [x₀]
  have hy₃_idx : y₃.regs idx = 0 := by simp [y₃]
  have hsub_len : subBits.length = (2 * L₀ + 1) + (encList encNat pref).length := by
    simp [subBits, L₀]
  refine ⟨y₅, ((ExecWithin.const (fits_zero w)).seq <| (ExecWithin.const (fits_zero w)).seq <|
    hloop1.seq <| he_delim.seq <| (ExecWithin.const (fits_zero w)).seq <|
    hloop2.seq ExecWithin.store).mono (by
      rw [hx₀_idx, hy₃_idx]; simp only [Nat.sub_zero]
      have := Nat.mul_le_mul_left pref.length (show 12 * d + 12 + 2 ≤ 12 * d + 22 by omega)
      omega),
    fun reg hrp hri hrs hrv hrr ↦ hy₄_pres reg hrp hri hrs hrv hrr, ?_, ?_⟩
  · intro k; simp only [y₅, Data.write_mem, hy₄_z]
    rw [Function.update_of_ne (by omega), hy₄_mem, writeEvenList_odd]
  · intro r_sub k
    simp only [y₅, Data.write_mem, hy₄_z, hy₄_ptr, hy₄_idx_eq, List.take_length, ← hsub_len]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rw [Function.update_of_ne (by omega), hy₄_mem, hy₄_idx_eq, List.take_length]
      by_cases hk_le : k ≤ subBits.length
      · have h1 := writeEvenList_at x.mem 0 (subBits.map Bool.toNat) (k - 1) (by simp; omega)
        rw [show 0 + 1 + (k - 1) = k by omega] at h1; rw [h1]
        conv_rhs => rw [show k = (k - 1) + 1 by omega]
        rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
      · rw [writeEvenList_after x.mem 0 (subBits.map Bool.toNat) k (by simp; omega),
          heven k, show k = (k - 1) + 1 by omega, Data.init_mem_succ,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rfl

/-- Format solution `u` of length `regs vecLen` into `[outPtr .. outPtr + outLen)`. -/
def formatLeafOut {r : ℕ}
    (zero one two origLen vecLen outPtr outLen idx ptr val rem scr : Fin r) :
    Code .arithmetic r :=
  .seq (arithConst ptr 0) <|
  .seq (arithConst idx 0) <|
  .seq
    (.loop (.lt idx vecLen)
      (.seq (arithAdd scr origLen two) <|
       .seq (arithAdd scr scr idx) <|
       .seq (arithAdd scr scr scr) <|
       .seq (arithAdd scr scr one) <|
       .seq (arithLoad val scr) <|
       .seq (emitFramedNatContig zero one two outPtr ptr val rem scr) <|
       arithAdd idx idx one)) <|
  arithCopy outLen ptr

/-- `formatLeafOut` is randomization-free. -/
theorem isRandFree_formatLeafOut {r : ℕ}
    (zero one two origLen vecLen outPtr outLen idx ptr val rem scr : Fin r) :
    (formatLeafOut zero one two origLen vecLen outPtr outLen idx ptr val rem scr).IsRandFree :=
  ⟨trivial, trivial,
    ⟨trivial, trivial, trivial, trivial, trivial,
      isRandFree_emitFramedNatContig zero one two outPtr ptr val rem scr, trivial⟩,
    trivial⟩

/-- Execute `formatLeafOut` in `u.length * (10 * d + 18) + 9` instructions, storing
`(encList encNat u).length` in `outLen`, writing `(encList encNat u).map Bool.toNat` contiguously
into `[outPtr .. outPtr + outLen)`, and preserving all memory outside that slice and registers
other than `outLen`, `ptr`, `idx`, `scr`, `val`, and `rem`. -/
theorem execWithin_formatLeafOut {r w : ℕ}
    {zero one two origLen vecLen outPtr outLen idx ptr val rem scr : Fin r}
    (hnd : [zero, one, two, origLen, vecLen, outPtr, outLen, idx, ptr, val, rem, scr].Nodup)
    (u : List ℕ) {L₀ d : ℕ} (hu_d : ∀ v ∈ u, v ≤ d) {x : Data r}
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (htwo : x.regs two = 2)
    (hL0 : x.regs origLen = L₀) (hN : x.regs vecLen = u.length)
    (hout_ge : 2 * (L₀ + u.length + 3) ≤ x.regs outPtr)
    (hu_mem : ∀ j (hj : j < u.length), x.mem (2 * (L₀ + 2 + j) + 1) = u[j])
    (hfit_d : Fits w d) (hfit_end : Fits w (x.regs outPtr + u.length * (2 * d + 1) + 2)) :
    ∃ y, ExecWithin w
      (formatLeafOut zero one two origLen vecLen outPtr outLen idx ptr val rem scr) x y
      (u.length * (10 * d + 18) + 9) ∧
      y.regs outLen = (encList encNat u).length ∧
      (∀ reg, reg ≠ outLen → reg ≠ ptr → reg ≠ idx →
        reg ≠ scr → reg ≠ val → reg ≠ rem → y.regs reg = x.regs reg) ∧
      readSlice y.mem (y.regs outPtr) (y.regs outLen) = (encList encNat u).map Bool.toNat ∧
      (∀ a, a < x.regs outPtr ∨ x.regs outPtr + (encList encNat u).length ≤ a →
        y.mem a = x.mem a) := by
  set n := u.length
  set outBase := x.regs outPtr
  let x₀ := (x.set ptr 0).set idx 0
  let Inv : Data r → Prop := fun z ↦
    z.regs idx ≤ n ∧ z.regs ptr = (encList encNat (u.take (z.regs idx))).length ∧
    (∀ reg, reg ≠ ptr → reg ≠ idx → reg ≠ scr → reg ≠ val → reg ≠ rem → z.regs reg = x.regs reg) ∧
    z.mem = writeContigList x.mem outBase 0 ((encList encNat (u.take (z.regs idx))).map Bool.toNat)
  have hInv0 : Inv x₀ := ⟨by simp [x₀], by simp [x₀, upd_ne hnd ptr idx 8 7],
    fun reg hrp hri _ _ _ ↦ by simp [x₀, Function.update_of_ne hrp, Function.update_of_ne hri],
    by simp [x₀]⟩
  have hnd_emit : [zero, one, two, outPtr, ptr, val, rem, scr].Nodup :=
    hnd.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.cons_cons _
      (.cons _ (.cons _ (.refl _)))))))))
  obtain ⟨y₁, hloop, ⟨_, hy₁_ptr, hy₁_pres, hy₁_mem⟩, hncond⟩ :=
    ExecWithin.loop_invariant (cond := .lt idx vecLen) Inv (fun z ↦ n - z.regs idx)
      (T := 10 * d + 11)
      (fun z ⟨hz_le, hz_ptr, hz_pres, hz_mem⟩ hcond ↦ by
        have hz_N : z.regs vecLen = n :=
          (hz_pres vecLen (list_ne hnd vecLen ptr 4 8) (list_ne hnd vecLen idx 4 7)
            (list_ne hnd vecLen scr 4 11) (list_ne hnd vecLen val 4 9)
            (list_ne hnd vecLen rem 4 10)).trans hN
        have hz_L0 : z.regs origLen = L₀ :=
          (hz_pres origLen (list_ne hnd origLen ptr 3 8) (list_ne hnd origLen idx 3 7)
            (list_ne hnd origLen scr 3 11) (list_ne hnd origLen val 3 9)
            (list_ne hnd origLen rem 3 10)).trans hL0
        have hz_z : z.regs zero = 0 :=
          (hz_pres zero (list_ne hnd zero ptr 0 8) (list_ne hnd zero idx 0 7)
            (list_ne hnd zero scr 0 11) (list_ne hnd zero val 0 9)
            (list_ne hnd zero rem 0 10)).trans hz
        have hz_o : z.regs one = 1 :=
          (hz_pres one (list_ne hnd one ptr 1 8) (list_ne hnd one idx 1 7)
            (list_ne hnd one scr 1 11) (list_ne hnd one val 1 9)
            (list_ne hnd one rem 1 10)).trans ho
        have hz_two : z.regs two = 2 :=
          (hz_pres two (list_ne hnd two ptr 2 8) (list_ne hnd two idx 2 7)
            (list_ne hnd two scr 2 11) (list_ne hnd two val 2 9)
            (list_ne hnd two rem 2 10)).trans htwo
        have hz_out : z.regs outPtr = outBase :=
          hz_pres outPtr (list_ne hnd outPtr ptr 5 8) (list_ne hnd outPtr idx 5 7)
            (list_ne hnd outPtr scr 5 11) (list_ne hnd outPtr val 5 9)
            (list_ne hnd outPtr rem 5 10)
        set j := z.regs idx
        have hj : j < n := by simpa [hz_N] using hcond
        have huj_le : u[j] ≤ d := hu_d u[j] (List.getElem_mem hj)
        have huj_bits : u[j].bits.length ≤ d := (bits_length_le_self u[j]).trans huj_le
        have hlen_prefix : (encList encNat (u.take j)).length ≤ j * (2 * d + 1) := by
          have h1 := length_encList_encNat_le (u := u.take j) (d := d)
            fun v hv ↦ hu_d v (List.mem_of_mem_take hv)
          rwa [List.length_take_of_le hj.le] at h1
        obtain ⟨v₅, hv₅_val, hv₅_pres, hv₅_mem, hwrap⟩ :=
          execWithin_loadOddAt (list_ne hnd idx scr 7 11) (list_ne hnd one scr 1 11)
            hz_L0 hz_two rfl hz_o
            (by rw [hz_mem, writeContigList_lt_base x.mem outBase 0 _ _ (by omega), hu_mem j hj])
            (hfit_end.of_le (by omega))
        have hv₅_ptr : v₅.regs ptr = (encList encNat (u.take j)).length :=
          (hv₅_pres ptr (list_ne hnd ptr scr 8 11) (list_ne hnd ptr val 8 9)).trans hz_ptr
        have hv₅_out : v₅.regs outPtr = outBase :=
          (hv₅_pres outPtr (list_ne hnd outPtr scr 5 11) (list_ne hnd outPtr val 5 9)).trans hz_out
        obtain ⟨v₆, he_fr, hv₆_ptr, hv₆_pres, hv₆_mem⟩ :=
          execWithin_emitFramedNatContig hnd_emit u[j] hv₅_val
            ((hv₅_pres zero (list_ne hnd zero scr 0 11) (list_ne hnd zero val 0 9)).trans hz_z)
            ((hv₅_pres one (list_ne hnd one scr 1 11) (list_ne hnd one val 1 9)).trans hz_o)
            ((hv₅_pres two (list_ne hnd two scr 2 11) (list_ne hnd two val 2 9)).trans hz_two)
            (hfit_d.of_le huj_le)
            (by
              rw [hv₅_out, hv₅_ptr]; refine hfit_end.of_le ?_
              have : (j + 1) * (2 * d + 1) ≤ n * (2 * d + 1) := Nat.mul_le_mul_right _ hj
              rw [Nat.succ_mul] at this; omega)
        have hv₆_idx : v₆.regs idx = j :=
          (hv₆_pres idx (list_ne hnd idx ptr 7 8) (list_ne hnd idx val 7 9)
            (list_ne hnd idx rem 7 10) (list_ne hnd idx scr 7 11)).trans
            (hv₅_pres idx (list_ne hnd idx scr 7 11) (list_ne hnd idx val 7 9))
        have hv₆_o : v₆.regs one = 1 :=
          (hv₆_pres one (list_ne hnd one ptr 1 8) (list_ne hnd one val 1 9)
            (list_ne hnd one rem 1 10) (list_ne hnd one scr 1 11)).trans
            ((hv₅_pres one (list_ne hnd one scr 1 11) (list_ne hnd one val 1 9)).trans hz_o)
        have hf_inc : Fits w (v₆.regs idx + v₆.regs one) := by
          rw [hv₆_idx, hv₆_o]; exact hfit_end.of_le (by omega)
        let v₇ := v₆.set idx (v₆.regs idx + v₆.regs one)
        have hv₇_idx : v₇.regs idx = j + 1 := by simp [v₇, hv₆_idx, hv₆_o]
        have htake_u : u.take (j + 1) = u.take j ++ [u[j]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
        refine ⟨v₇, (hwrap (he_fr.seq (execWithin_arithAdd hf_inc))).mono (by omega),
          ⟨by rw [hv₇_idx]; omega, ?_, ?_, ?_⟩, by rw [hv₇_idx]; omega⟩
        · rw [hv₇_idx, htake_u, encList_append_eq, encList_cons, encList_nil, List.append_nil,
            List.length_append, length_frame, encNat_apply]
          simp [v₇, upd_ne hnd ptr idx 8 7, hv₆_ptr, hv₅_ptr]
        · intro reg hrp hri hrs hrv hrr
          simp only [v₇, Data.set_regs, Function.update_of_ne hri]
          rw [hv₆_pres reg hrp hrv hrr hrs, hv₅_pres reg hrs hrv,
            hz_pres reg hrp hri hrs hrv hrr]
        · rw [hv₇_idx, htake_u, encList_append_eq, encList_cons, encList_nil, List.append_nil,
            encNat_apply, List.map_append, writeContigList_append, Nat.zero_add, List.length_map]
          rw [show v₇.mem = v₆.mem from rfl, hv₆_mem, hv₅_out, hv₅_ptr, hv₅_mem, hz_mem])
      hInv0
  have hy₁_N : y₁.regs vecLen = n :=
    (hy₁_pres vecLen (list_ne hnd vecLen ptr 4 8) (list_ne hnd vecLen idx 4 7)
      (list_ne hnd vecLen scr 4 11) (list_ne hnd vecLen val 4 9)
      (list_ne hnd vecLen rem 4 10)).trans hN
  have hy₁_idx_eq : y₁.regs idx = n := by simp [hy₁_N] at hncond; omega
  let y₂ := y₁.set outLen (y₁.regs ptr)
  have hx₀_idx : x₀.regs idx = 0 := by simp [x₀]
  have hy₂_outptr : y₂.regs outPtr = outBase := by
    simp [y₂, outBase, upd_ne hnd outPtr outLen 5 6,
      hy₁_pres outPtr (list_ne hnd outPtr ptr 5 8) (list_ne hnd outPtr idx 5 7)
        (list_ne hnd outPtr scr 5 11) (list_ne hnd outPtr val 5 9)
        (list_ne hnd outPtr rem 5 10)]
  have hy₂_outlen : y₂.regs outLen = (encList encNat u).length := by
    simp [y₂, hy₁_ptr, hy₁_idx_eq, n, List.take_length]
  refine ⟨y₂, ((ExecWithin.const (fits_zero w)).seq <| (ExecWithin.const (fits_zero w)).seq <|
    hloop.seq ExecWithin.copy).mono (by
      rw [hx₀_idx]; simp only [Nat.sub_zero]
      have := Nat.mul_le_mul_left n (show 10 * d + 11 + 2 ≤ 10 * d + 18 by omega)
      omega),
    hy₂_outlen, ?_, ?_, ?_⟩
  · intro reg hrl hrp hri hrs hrv hrr
    simp [y₂, Function.update_of_ne hrl, hy₁_pres reg hrp hri hrs hrv hrr]
  · rw [hy₂_outptr, hy₂_outlen]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [getElem_readSlice _ _ _ _ (by simpa using hi)]
    simp only [y₂, Data.set_mem, hy₁_mem, hy₁_idx_eq, n, List.take_length]
    have h1 := writeContigList_at x.mem outBase 0 ((encList encNat u).map Bool.toNat) i
      (by simpa using hi)
    simpa using h1
  · intro a ha
    simp only [y₂, Data.set_mem, hy₁_mem, hy₁_idx_eq, n, List.take_length]
    rcases ha with hlt | hge
    · exact writeContigList_lt_base x.mem outBase 0 _ a (by omega)
    · exact writeContigList_ge_end x.mem outBase 0 _ a (by simp; omega)

/-- Clear `[outPtr .. outPtr + outLen)` back to `0`. -/
def clearLeafOut {r : ℕ} (zero one outPtr outLen idx ptr : Fin r) : Code .arithmetic r :=
  .seq (arithCopy idx outPtr) <|
  .seq (arithAdd ptr outPtr outLen) <|
  .loop (.lt idx ptr)
    (.seq (arithStore idx zero) (arithAdd idx idx one))

/-- `clearLeafOut` is randomization-free. -/
theorem isRandFree_clearLeafOut {r : ℕ} (zero one outPtr outLen idx ptr : Fin r) :
    (clearLeafOut zero one outPtr outLen idx ptr).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Execute `clearLeafOut` in `4 * x.regs outLen + 4` instructions, zeroing `[outPtr .. outPtr +
outLen)` while preserving all memory outside that slice and all registers other than `idx` and
`ptr`. -/
theorem execWithin_clearLeafOut {r w : ℕ} {zero one outPtr outLen idx ptr : Fin r}
    (hnd : [zero, one, outPtr, outLen, idx, ptr].Nodup) {x : Data r}
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hfit : Fits w (x.regs outPtr + x.regs outLen)) :
    ∃ y, ExecWithin w (clearLeafOut zero one outPtr outLen idx ptr) x y (4 * x.regs outLen + 4) ∧
      (∀ reg, reg ≠ idx → reg ≠ ptr → y.regs reg = x.regs reg) ∧
      (∀ a, x.regs outPtr ≤ a → a < x.regs outPtr + x.regs outLen → y.mem a = 0) ∧
      (∀ a, a < x.regs outPtr ∨ x.regs outPtr + x.regs outLen ≤ a → y.mem a = x.mem a) := by
  set base := x.regs outPtr
  set len := x.regs outLen
  let x₁ := x.set idx base
  have hx₁_out : x₁.regs outPtr = base := by simp [x₁, upd_ne hnd outPtr idx 2 4, base]
  have hx₁_len : x₁.regs outLen = len := by simp [x₁, upd_ne hnd outLen idx 3 4, len]
  have hf_end : Fits w (x₁.regs outPtr + x₁.regs outLen) := by rw [hx₁_out, hx₁_len]; exact hfit
  let x₂ := x₁.set ptr (x₁.regs outPtr + x₁.regs outLen)
  let xs : ℕ → Data r := fun i ↦ ⟨Function.update x₂.regs idx (base + i), clear x.mem base i⟩
  have hbody (i : ℕ) (hi : i < len) :
      ExecWithin w (.seq (arithStore idx zero) (arithAdd idx idx one)) (xs i) (xs (i + 1)) 2 := by
    have hz_i : (xs i).regs zero = 0 := by
      simp [xs, x₂, x₁, upd_ne hnd zero idx 0 4, upd_ne hnd zero ptr 0 5, hz]
    have ho_i : (xs i).regs one = 1 := by
      simp [xs, x₂, x₁, upd_ne hnd one idx 1 4, upd_ne hnd one ptr 1 5, ho]
    have hidx_i : (xs i).regs idx = base + i := by simp [xs]
    let u₁ := (xs i).write ((xs i).regs idx) ((xs i).regs zero)
    have hf_inc : Fits w (u₁.regs idx + u₁.regs one) := by
      simp only [u₁, Data.write_regs, hidx_i, ho_i]; exact hfit.of_le (by omega)
    have hex := ExecWithin.store.seq (execWithin_arithAdd (d := idx) hf_inc)
    have heq : u₁.set idx (u₁.regs idx + u₁.regs one) = xs (i + 1) := by
      ext a
      · simp only [Data.set_regs, u₁, Data.write_regs, hidx_i, ho_i]
        simp [xs, Nat.add_assoc]
      · simp only [Data.set_mem, u₁, Data.write_mem, hidx_i, hz_i]
        simp [xs, clear_succ]
    rwa [heq] at hex
  have hloop := ExecWithin.loop (cond := .lt idx ptr) xs len 2
    (fun i hi ↦ by simp [xs, x₂, upd_ne hnd ptr idx 5 4, hx₁_out, hx₁_len]; omega)
    (by simp [xs, x₂, upd_ne hnd ptr idx 5 4, hx₁_out, hx₁_len])
    hbody
  have hxs0 : xs 0 = x₂ := by
    ext a
    · by_cases ha : a = idx
      · rw [ha]; simp [xs, x₂, upd_ne hnd idx ptr 4 5, x₁, base]
      · simp [xs, Function.update_of_ne ha]
    · simp [xs, x₂, x₁]
  rw [hxs0] at hloop
  refine ⟨xs len, (ExecWithin.copy.seq ((execWithin_arithAdd hf_end).seq hloop)).mono (by omega),
    fun reg hri hrp ↦ by simp [xs, x₂, x₁, Function.update_of_ne hri, Function.update_of_ne hrp],
    fun a ha1 ha2 ↦ clear_of_owns ⟨ha1, ha2⟩,
    fun a ha ↦ clear_of_not_owns (by simp [Block.Owns, base, len]; omega)⟩

-- Private non-vacuity check: `writeEvenList` writes `[7, 9]` at even cells `2` and `4`.
private example :
    writeEvenList (fun _ ↦ 0) 0 [7, 9] 2 = 7 ∧ writeEvenList (fun _ ↦ 0) 0 [7, 9] 4 = 9 := by
  decide

end PaperLib.Complexity
