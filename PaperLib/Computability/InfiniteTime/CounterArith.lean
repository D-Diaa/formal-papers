module

public import PaperLib.Computability.InfiniteTime.CounterProg

/-!
# Structured Register-Program Arithmetic Subroutines and Clean Computation API

This module builds a verified library of arithmetic subroutines over structured finite-register
programs (`RegProg K`) and defines the clean partial-function computation predicate
`RegProg.ComputesClean` (input and output in register `0`, with all auxiliary registers starting
and ending at `0`), preparing for full `Nat.Partrec.Code` compilation and classical-to-ITTM
computability bridges.

## Main declarations

- Basic arithmetic subroutines (`namespace RegProg`):
  `zeroReg`, `addConst`, `setReg`, `moveAdd`, `moveReg`, `subMove`, `isZero`, `copyAdd`,
  `copyReg`, `subSat`, `swapReg`, each with exact `RegProg.Eval` evaluation lemmas.
- Compound arithmetic and pairing subroutines (`namespace RegProg`):
  `ltReg`, `mulReg`, `sqReg`, `natPairReg`, `sqrtReg`, `natUnpairReg`, each preserving its inputs,
  zeroing all scratch registers, and preserving every untouched register.
- Clean partial-function computation (`namespace RegProg`):
  `ComputesClean`, `computesClean_def`, `computesClean_iff`, `ComputesClean.dom_iff`,
  `ComputesClean.eval_lift_iff`, `ComputesClean.eval_seq_lift_iff`, `ComputesClean.castLE`,
  `eval_seq_iff_of_left`, base constructors (`ComputesClean.zero`, `ComputesClean.succ`,
  `ComputesClean.left`, `ComputesClean.right`, `ComputesClean.comp`), ITTM bridges
  (`ComputesClean.isITTMComputableUnary`, `ComputesClean.isITTMSemiDecidableNat`), and positive /
  negative witnesses (`exists_computesClean`, `exists_not_computesClean`).
-/

@[expose] public section

namespace RegProg

section BasicArith

variable {K : ℕ}

/-- Sets register `r` to `0`, leaving all other registers unchanged. -/
def zeroReg (r : Fin K) : RegProg K := .whileDec r .skip

lemma zeroReg_def (r : Fin K) : zeroReg r = .whileDec r .skip := rfl

/-- Evaluation of `zeroReg r`: clears `r` to `0` and preserves all other registers. -/
theorem eval_zeroReg (r : Fin K) (regs : Fin K → ℕ) :
    (zeroReg r).Eval regs (Function.update regs r 0) := by
  generalize hn : regs r = n
  induction n generalizing regs with
  | zero =>
    have heq : Function.update regs r 0 = regs := by rw [← hn, Function.update_eq_self]
    rw [heq]; exact Eval.whileZero .skip hn
  | succ n ih =>
    refine Eval.whilePos hn (Eval.skip _) ?_
    have h := ih (Function.update regs r n) (by simp)
    rwa [Function.update_idem] at h

/-- Adds a constant `n : ℕ` to register `r`, leaving all other registers unchanged. -/
def addConst (r : Fin K) : ℕ → RegProg K
  | 0 => .skip
  | n + 1 => .seq (addConst r n) (.inc r)

lemma addConst_def (r : Fin K) (n : ℕ) :
    addConst r n = match n with | 0 => .skip | k + 1 => .seq (addConst r k) (.inc r) := by
  cases n <;> rfl

@[simp, grind =] lemma addConst_zero (r : Fin K) : addConst r 0 = .skip := rfl

@[simp, grind =] lemma addConst_succ (r : Fin K) (n : ℕ) :
    addConst r (n + 1) = .seq (addConst r n) (.inc r) := rfl

/-- Evaluation of `addConst r n`: adds `n` to register `r` and preserves all other registers. -/
theorem eval_addConst (r : Fin K) (n : ℕ) (regs : Fin K → ℕ) :
    (addConst r n).Eval regs (Function.update regs r (regs r + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Eval.seq ih ?_
    have h := Eval.inc r (Function.update regs r (regs r + n))
    rwa [Function.update_self, Function.update_idem, Nat.add_assoc] at h

/-- Sets register `r` to the constant `n : ℕ`, leaving all other registers unchanged. -/
def setReg (r : Fin K) (n : ℕ) : RegProg K := .seq (zeroReg r) (addConst r n)

lemma setReg_def (r : Fin K) (n : ℕ) : setReg r n = .seq (zeroReg r) (addConst r n) := rfl

/-- Evaluation of `setReg r n`: assigns `n` to register `r` and preserves all other registers. -/
theorem eval_setReg (r : Fin K) (n : ℕ) (regs : Fin K → ℕ) :
    (setReg r n).Eval regs (Function.update regs r n) := by
  refine Eval.seq (eval_zeroReg r regs) ?_
  have h := eval_addConst r n (Function.update regs r 0)
  rwa [Function.update_self, Nat.zero_add, Function.update_idem] at h

/-- Destructively adds register `src` into register `dst`, zeroing `src` (for `src ≠ dst`). -/
def moveAdd (src dst : Fin K) : RegProg K := .whileDec src (.inc dst)

lemma moveAdd_def (src dst : Fin K) : moveAdd src dst = .whileDec src (.inc dst) := rfl

/-- Evaluation of `moveAdd src dst` for `src ≠ dst`: adds `regs src` into `dst` and zeros `src`. -/
theorem eval_moveAdd {src dst : Fin K} (hne : src ≠ dst) (regs : Fin K → ℕ) :
    (moveAdd src dst).Eval regs
      (Function.update (Function.update regs src 0) dst (regs dst + regs src)) := by
  generalize hn : regs src = n
  induction n generalizing regs with
  | zero =>
    have heq : Function.update (Function.update regs src 0) dst (regs dst + 0) = regs := by
      ext r; rcases eq_or_ne r dst with rfl | h1
      · simp
      · rcases eq_or_ne r src with rfl | h2
        · simp [h1, hn]
        · simp [h1, h2]
    rw [heq]; exact Eval.whileZero _ hn
  | succ n ih =>
    let m1 := Function.update (Function.update regs src n) dst (regs dst + 1)
    have hstep : (RegProg.inc dst).Eval (Function.update regs src n) m1 := by
      simp [m1, Function.update_of_ne hne.symm]
    refine Eval.whilePos hn hstep ?_
    have hrec := ih m1 (by simp [m1, hne])
    have heq : Function.update (Function.update m1 src 0) dst (m1 dst + n) =
        Function.update (Function.update regs src 0) dst (regs dst + (n + 1)) := by
      ext r; rcases eq_or_ne r dst with rfl | h1
      · simp [m1, Nat.add_assoc, Nat.add_comm 1 n]
      · rcases eq_or_ne r src with rfl | h2
        · simp [h1]
        · simp [m1, h1, h2]
    rwa [heq] at hrec

/-- Destructively moves register `src` into `dst`, overwriting `dst` and zeroing `src`. -/
def moveReg (src dst : Fin K) : RegProg K := .seq (zeroReg dst) (moveAdd src dst)

lemma moveReg_def (src dst : Fin K) : moveReg src dst = .seq (zeroReg dst) (moveAdd src dst) := rfl

/-- Evaluation of `moveReg src dst` for `src ≠ dst`: sets `dst := regs src` and `src := 0`. -/
theorem eval_moveReg {src dst : Fin K} (hne : src ≠ dst) (regs : Fin K → ℕ) :
    (moveReg src dst).Eval regs (Function.update (Function.update regs src 0) dst (regs src)) := by
  refine Eval.seq (eval_zeroReg dst regs) ?_
  have h := eval_moveAdd hne (Function.update regs dst 0)
  have heq : Function.update (Function.update (Function.update regs dst 0) src 0) dst
      (Function.update regs dst 0 dst + Function.update regs dst 0 src) =
      Function.update (Function.update regs src 0) dst (regs src) := by
    ext r; rcases eq_or_ne r dst with rfl | h1
    · simp [hne]
    · rcases eq_or_ne r src with rfl | h2
      · simp [h1]
      · simp [h1, h2]
  rwa [heq] at h

/-- Destructively subtracts `b` from `a` (saturating at `0`), zeroing `b` (for `a ≠ b`). -/
def subMove (a b : Fin K) : RegProg K := .whileDec b (.dec a .skip .skip)

lemma subMove_def (a b : Fin K) : subMove a b = .whileDec b (.dec a .skip .skip) := rfl

/-- Evaluation of `subMove a b` for `a ≠ b`: sets `a := regs a - regs b` and `b := 0`. -/
theorem eval_subMove {a b : Fin K} (hne : a ≠ b) (regs : Fin K → ℕ) :
    (subMove a b).Eval regs (Function.update (Function.update regs b 0) a (regs a - regs b)) := by
  generalize hn : regs b = n
  induction n generalizing regs with
  | zero =>
    have heq : Function.update (Function.update regs b 0) a (regs a - 0) = regs := by
      ext r; rcases eq_or_ne r a with rfl | h1
      · simp
      · rcases eq_or_ne r b with rfl | h2
        · simp [h1, hn]
        · simp [h1, h2]
    rw [heq]; exact Eval.whileZero _ hn
  | succ n ih =>
    let m1 := Function.update (Function.update regs b n) a (regs a - 1)
    have hbody : (RegProg.dec a .skip .skip).Eval (Function.update regs b n) m1 := by
      cases ha : regs a with
      | zero =>
        have h0 : Function.update regs b n a = 0 := by rw [Function.update_of_ne hne, ha]
        have heq : m1 = Function.update regs b n := by
          simp only [m1, ha, Nat.zero_sub]; rw [← h0, Function.update_eq_self]
        rw [heq]; exact Eval.decZero .skip h0 (Eval.skip _)
      | succ m =>
        have h1 : Function.update regs b n a = m + 1 := by rw [Function.update_of_ne hne, ha]
        simpa [m1, ha] using Eval.decPos .skip h1 (Eval.skip _)
    refine Eval.whilePos hn hbody ?_
    have hrec := ih m1 (by simp [m1, hne.symm])
    have heq : Function.update (Function.update m1 b 0) a (m1 a - n) =
        Function.update (Function.update regs b 0) a (regs a - (n + 1)) := by
      ext r; rcases eq_or_ne r a with rfl | h1
      · simp [m1, Nat.sub_sub, Nat.add_comm 1 n]
      · rcases eq_or_ne r b with rfl | h2
        · simp [h1]
        · simp [m1, h1, h2]
    rwa [heq] at hrec

/-- Tests whether register `r` is `0`, writing `1` into `dst` if `regs r = 0` and `0` otherwise,
while preserving `r` and all other registers (for `r ≠ dst`). -/
def isZero (r dst : Fin K) : RegProg K := .seq (zeroReg dst) (.dec r (.inc r) (.inc dst))

lemma isZero_def (r dst : Fin K) :
    isZero r dst = .seq (zeroReg dst) (.dec r (.inc r) (.inc dst)) := rfl

/-- Evaluation of `isZero r dst` for `r ≠ dst`: sets `dst := if regs r = 0 then 1 else 0` and
preserves `r` and every other register. -/
theorem eval_isZero {r dst : Fin K} (hne : r ≠ dst) (regs : Fin K → ℕ) :
    (isZero r dst).Eval regs (Function.update regs dst (if regs r = 0 then 1 else 0)) := by
  refine Eval.seq (eval_zeroReg dst regs) ?_
  cases hr : regs r with
  | zero =>
    have h0 : Function.update regs dst 0 r = 0 := by rw [Function.update_of_ne hne, hr]
    simpa [Function.update_idem] using Eval.decZero (.inc r) h0 (Eval.inc dst _)
  | succ v =>
    have h1 : Function.update regs dst 0 r = v + 1 := by rw [Function.update_of_ne hne, hr]
    have hinc := Eval.inc r (Function.update (Function.update regs dst 0) r v)
    rw [ite_eq_right (Nat.succ_ne_zero v)]
    refine Eval.decPos (.inc dst) h1 ?_
    have heq : Function.update (Function.update (Function.update regs dst 0) r v) r
        (Function.update (Function.update regs dst 0) r v r + 1) =
        Function.update regs dst 0 := by
      ext t; rcases eq_or_ne t r with rfl | h2
      · simp [hne, hr]
      · rcases eq_or_ne t dst with rfl | h3
        · simp [h2]
        · simp [h2, h3]
    rwa [heq] at hinc

/-- Non-destructively adds `src` into `dst` using scratch register `tmp`, preserving `src` and
leaving `tmp = 0`. -/
def copyAdd (src dst tmp : Fin K) : RegProg K :=
  seqList [zeroReg tmp, .whileDec src (.seq (.inc dst) (.inc tmp)), moveAdd tmp src]

lemma copyAdd_def (src dst tmp : Fin K) :
    copyAdd src dst tmp =
      seqList [zeroReg tmp, .whileDec src (.seq (.inc dst) (.inc tmp)), moveAdd tmp src] := rfl

private theorem eval_copyAdd_loop {src dst tmp : Fin K} (hnd : [src, dst, tmp].Nodup)
    (regs : Fin K → ℕ) :
    (RegProg.whileDec src (.seq (.inc dst) (.inc tmp))).Eval regs
      (Function.update (Function.update (Function.update regs src 0)
        dst (regs dst + regs src)) tmp (regs tmp + regs src)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hsd, hst⟩, hdt, _⟩ := hnd
  generalize hn : regs src = n
  induction n generalizing regs with
  | zero =>
    have heq : Function.update (Function.update (Function.update regs src 0)
        dst (regs dst + 0)) tmp (regs tmp + 0) = regs := by
      ext r; rcases eq_or_ne r tmp with rfl | h1
      · simp
      · rcases eq_or_ne r dst with rfl | h2
        · simp [h1]
        · rcases eq_or_ne r src with rfl | h3
          · simp [h1, h2, hn]
          · simp [h1, h2, h3]
    rw [heq]; exact Eval.whileZero _ hn
  | succ n ih =>
    let m1 := Function.update (Function.update regs src n) dst
      (Function.update regs src n dst + 1)
    let m2 := Function.update m1 tmp (m1 tmp + 1)
    refine Eval.whilePos hn (Eval.seq (Eval.inc dst _) (Eval.inc tmp m1)) ?_
    have hrec := ih m2 (by simp [m2, m1, hsd, hst])
    have heq : Function.update (Function.update (Function.update m2 src 0)
        dst (m2 dst + n)) tmp (m2 tmp + n) =
        Function.update (Function.update (Function.update regs src 0)
        dst (regs dst + (n + 1))) tmp (regs tmp + (n + 1)) := by
      ext r; rcases eq_or_ne r tmp with rfl | ht
      · simp [m2, m1, hst.symm, hdt.symm, Nat.add_assoc, Nat.add_comm 1 n]
      · rcases eq_or_ne r dst with rfl | hd
        · simp [m2, m1, hsd.symm, ht, Nat.add_assoc, Nat.add_comm 1 n]
        · rcases eq_or_ne r src with rfl | hs
          · simp [ht, hd]
          · simp [m2, m1, ht, hd, hs]
    rwa [heq] at hrec

/-- Evaluation of `copyAdd src dst tmp` for pairwise distinct `src, dst, tmp`: adds `regs src`
into `dst`, preserves `src` and all other registers, and leaves `tmp = 0`. -/
theorem eval_copyAdd {src dst tmp : Fin K} (hnd : [src, dst, tmp].Nodup) (regs : Fin K → ℕ) :
    (copyAdd src dst tmp).Eval regs
      (Function.update (Function.update regs dst (regs dst + regs src)) tmp 0) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd'
  obtain ⟨⟨hsd, hst⟩, hdt, _⟩ := hnd'
  let m1 := Function.update regs tmp 0
  let m2 := Function.update (Function.update (Function.update m1 src 0)
    dst (m1 dst + m1 src)) tmp (m1 tmp + m1 src)
  let m3 := Function.update (Function.update m2 tmp 0) src (m2 src + m2 tmp)
  have heq : m3 = Function.update (Function.update regs dst (regs dst + regs src)) tmp 0 := by
    ext r; rcases eq_or_ne r tmp with rfl | ht
    · simp [m3, hst.symm]
    · rcases eq_or_ne r dst with rfl | hd
      · simp [m3, m2, m1, hsd.symm, hdt, hst]
      · rcases eq_or_ne r src with rfl | hs
        · simp [m3, m2, m1, ht, hd]
        · simp [m3, m2, m1, ht, hd, hs]
  rw [← heq]
  exact Eval.seq (eval_zeroReg tmp regs)
    (Eval.seq (eval_copyAdd_loop hnd m1) (Eval.seq (eval_moveAdd hst.symm m2) (Eval.skip m3)))

/-- Copies register `src` into `dst` using scratch `tmp`, preserving `src` and leaving `tmp = 0`. -/
def copyReg (src dst tmp : Fin K) : RegProg K := .seq (zeroReg dst) (copyAdd src dst tmp)

lemma copyReg_def (src dst tmp : Fin K) :
    copyReg src dst tmp = .seq (zeroReg dst) (copyAdd src dst tmp) := rfl

/-- Evaluation of `copyReg src dst tmp` for pairwise distinct `src, dst, tmp`: sets
`dst := regs src`, leaves `tmp = 0`, and preserves `src` and all other registers. -/
theorem eval_copyReg {src dst tmp : Fin K} (hnd : [src, dst, tmp].Nodup) (regs : Fin K → ℕ) :
    (copyReg src dst tmp).Eval regs
      (Function.update (Function.update regs dst (regs src)) tmp 0) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd'
  obtain ⟨⟨hsd, _⟩, _, _⟩ := hnd'
  refine Eval.seq (eval_zeroReg dst regs) ?_
  have h := eval_copyAdd hnd (Function.update regs dst 0)
  have heq : Function.update (Function.update (Function.update regs dst 0) dst
      (Function.update regs dst 0 dst + Function.update regs dst 0 src)) tmp 0 =
      Function.update (Function.update regs dst (regs src)) tmp 0 := by
    ext r; rcases eq_or_ne r tmp with rfl | ht
    · simp
    · rcases eq_or_ne r dst with rfl | hd
      · simp [ht, hsd]
      · simp [ht, hd]
  rwa [heq] at h

/-- Non-destructively subtracts `b` from `a` (saturating at `0`) using scratch `tmp`, preserving
`b` and leaving `tmp = 0`. -/
def subSat (a b tmp : Fin K) : RegProg K :=
  seqList [zeroReg tmp, .whileDec b (.seq (.dec a .skip .skip) (.inc tmp)), moveAdd tmp b]

lemma subSat_def (a b tmp : Fin K) :
    subSat a b tmp =
      seqList [zeroReg tmp, .whileDec b (.seq (.dec a .skip .skip) (.inc tmp)), moveAdd tmp b] :=
  rfl

private theorem eval_subSat_loop {a b tmp : Fin K} (hnd : [a, b, tmp].Nodup)
    (regs : Fin K → ℕ) :
    (RegProg.whileDec b (.seq (.dec a .skip .skip) (.inc tmp))).Eval regs
      (Function.update (Function.update (Function.update regs b 0)
        a (regs a - regs b)) tmp (regs tmp + regs b)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hab, hat⟩, hbt, _⟩ := hnd
  generalize hn : regs b = n
  induction n generalizing regs with
  | zero =>
    have heq : Function.update (Function.update (Function.update regs b 0)
        a (regs a - 0)) tmp (regs tmp + 0) = regs := by
      ext r; rcases eq_or_ne r tmp with rfl | h1
      · simp
      · rcases eq_or_ne r a with rfl | h2
        · simp [h1]
        · rcases eq_or_ne r b with rfl | h3
          · simp [h1, h2, hn]
          · simp [h1, h2, h3]
    rw [heq]; exact Eval.whileZero _ hn
  | succ n ih =>
    let m1 := Function.update (Function.update regs b n) a (regs a - 1)
    have hdec : (RegProg.dec a .skip .skip).Eval (Function.update regs b n) m1 := by
      cases ha : regs a with
      | zero =>
        have h0 : Function.update regs b n a = 0 := by rw [Function.update_of_ne hab, ha]
        have heq : m1 = Function.update regs b n := by
          simp only [m1, ha, Nat.zero_sub]; rw [← h0, Function.update_eq_self]
        rw [heq]; exact Eval.decZero .skip h0 (Eval.skip _)
      | succ m =>
        have h1 : Function.update regs b n a = m + 1 := by rw [Function.update_of_ne hab, ha]
        simpa [m1, ha] using Eval.decPos .skip h1 (Eval.skip _)
    let m2 := Function.update m1 tmp (m1 tmp + 1)
    refine Eval.whilePos hn (Eval.seq hdec (Eval.inc tmp m1)) ?_
    have hrec := ih m2 (by simp [m2, m1, hab.symm, hbt])
    have heq : Function.update (Function.update (Function.update m2 b 0)
        a (m2 a - n)) tmp (m2 tmp + n) =
        Function.update (Function.update (Function.update regs b 0)
        a (regs a - (n + 1))) tmp (regs tmp + (n + 1)) := by
      ext r; rcases eq_or_ne r tmp with rfl | ht
      · simp [m2, m1, hat.symm, hbt.symm, Nat.add_assoc, Nat.add_comm 1 n]
      · rcases eq_or_ne r a with rfl | ha
        · simp [m2, m1, ht, Nat.sub_sub, Nat.add_comm 1 n]
        · rcases eq_or_ne r b with rfl | hb
          · simp [ht, ha]
          · simp [m2, m1, ht, ha, hb]
    rwa [heq] at hrec

/-- Evaluation of `subSat a b tmp` for pairwise distinct `a, b, tmp`: sets `a := regs a - regs b`,
preserves `b` and all other registers, and leaves `tmp = 0`. -/
theorem eval_subSat {a b tmp : Fin K} (hnd : [a, b, tmp].Nodup) (regs : Fin K → ℕ) :
    (subSat a b tmp).Eval regs (Function.update (Function.update regs a (regs a - regs b)) tmp 0) :=
  by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd'
  obtain ⟨⟨hab, hat⟩, hbt, _⟩ := hnd'
  let m1 := Function.update regs tmp 0
  let m2 := Function.update (Function.update (Function.update m1 b 0)
    a (m1 a - m1 b)) tmp (m1 tmp + m1 b)
  let m3 := Function.update (Function.update m2 tmp 0) b (m2 b + m2 tmp)
  have heq : m3 = Function.update (Function.update regs a (regs a - regs b)) tmp 0 := by
    ext r; rcases eq_or_ne r tmp with rfl | ht
    · simp [m3, hbt.symm]
    · rcases eq_or_ne r a with rfl | ha
      · simp [m3, m2, m1, hab, hat, hbt]
      · rcases eq_or_ne r b with rfl | hb
        · simp [m3, m2, m1, ht, ha]
        · simp [m3, m2, m1, ht, ha, hb]
  rw [← heq]
  exact Eval.seq (eval_zeroReg tmp regs)
    (Eval.seq (eval_subSat_loop hnd m1) (Eval.seq (eval_moveAdd hbt.symm m2) (Eval.skip m3)))

/-- Swaps registers `a` and `b` using scratch `tmp`, leaving `tmp = 0`. -/
def swapReg (a b tmp : Fin K) : RegProg K := seqList [moveReg a tmp, moveReg b a, moveReg tmp b]

lemma swapReg_def (a b tmp : Fin K) :
    swapReg a b tmp = seqList [moveReg a tmp, moveReg b a, moveReg tmp b] := rfl

/-- Evaluation of `swapReg a b tmp` for pairwise distinct `a, b, tmp`: swaps `a` and `b`, leaves
`tmp = 0`, and preserves all other registers. -/
theorem eval_swapReg {a b tmp : Fin K} (hnd : [a, b, tmp].Nodup) (regs : Fin K → ℕ) :
    (swapReg a b tmp).Eval regs
      (Function.update (Function.update (Function.update regs a (regs b)) b (regs a)) tmp 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hab, hat⟩, hbt, _⟩ := hnd
  let m1 := Function.update (Function.update regs a 0) tmp (regs a)
  let m2 := Function.update (Function.update m1 b 0) a (m1 b)
  let m3 := Function.update (Function.update m2 tmp 0) b (m2 tmp)
  have heq : m3 = Function.update (Function.update
      (Function.update regs a (regs b)) b (regs a)) tmp 0 := by
    ext r; rcases eq_or_ne r tmp with rfl | ht
    · simp [m3, hbt.symm]
    · rcases eq_or_ne r b with rfl | hb
      · simp [m3, m2, m1, ht, ht.symm, hab.symm, hat.symm]
      · rcases eq_or_ne r a with rfl | ha
        · simp [m3, m2, m1, ht, hb, hb.symm, hbt]
        · simp [m3, m2, m1, ht, hb, ha]
  rw [← heq]
  exact Eval.seq (eval_moveReg hat regs)
    (Eval.seq (eval_moveReg hab.symm m1) (Eval.seq (eval_moveReg hbt.symm m2) (Eval.skip m3)))

end BasicArith

section CompoundArith

variable {K : ℕ}

/-- Strict comparison `dst := if a < b then 1 else 0` using scratch registers `t₁, t₂`,
preserving `a` and `b` and leaving `t₁ = t₂ = 0`. -/
def ltReg (a b dst t₁ t₂ : Fin K) : RegProg K :=
  seqList [copyReg a t₁ t₂, .inc t₁, subSat t₁ b t₂, isZero t₁ dst, zeroReg t₁]

lemma ltReg_def (a b dst t₁ t₂ : Fin K) :
    ltReg a b dst t₁ t₂ =
      seqList [copyReg a t₁ t₂, .inc t₁, subSat t₁ b t₂, isZero t₁ dst, zeroReg t₁] := rfl

/-- Evaluation of `ltReg a b dst t₁ t₂`: writes `1` into `dst` iff `regs a < regs b` (else `0`),
zeros `t₁, t₂`, and preserves `a, b` and all remaining registers. -/
theorem eval_ltReg {a b dst t₁ t₂ : Fin K} (hnd : [a, b, dst, t₁, t₂].Nodup) (regs : Fin K → ℕ) :
    ∃ regs' : Fin K → ℕ, (ltReg a b dst t₁ t₂).Eval regs regs' ∧
      regs' dst = (if regs a < regs b then 1 else 0) ∧
      regs' t₁ = 0 ∧ regs' t₂ = 0 ∧
      ∀ r : Fin K, r ≠ dst → r ≠ t₁ → r ≠ t₂ → regs' r = regs r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨_, _, hat1, hat2⟩, ⟨_, hbt1, hbt2⟩, ⟨hdt1, hdt2⟩, ht12, _⟩ := hnd
  let m1 := Function.update (Function.update regs t₁ (regs a)) t₂ 0
  let m2 := Function.update m1 t₁ (m1 t₁ + 1)
  let m3 := Function.update (Function.update m2 t₁ (m2 t₁ - m2 b)) t₂ 0
  let m4 := Function.update m3 dst (if m3 t₁ = 0 then 1 else 0)
  have h1 := eval_copyReg (src := a) (dst := t₁) (tmp := t₂) (by simp [hat1, hat2, ht12]) regs
  have h2 := Eval.inc t₁ m1
  have h3 := eval_subSat (a := t₁) (b := b) (tmp := t₂) (by simp [hbt1.symm, ht12, hbt2]) m2
  have h4 := eval_isZero (r := t₁) (dst := dst) hdt1.symm m3
  have h5 := eval_zeroReg t₁ m4
  refine ⟨Function.update m4 t₁ 0,
    Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4 (Eval.seq h5 (Eval.skip _))))),
    ?_, ?_, ?_, fun r hrd hrt1 hrt2 ↦ ?_⟩
  · have hm3_t1 : m3 t₁ = regs a + 1 - regs b := by simp [m3, m2, m1, ht12, hbt1, hbt2]
    have hlt : (regs a + 1 - regs b = 0) ↔ regs a < regs b := by omega
    simp [m4, hdt1, hm3_t1, hlt]
  · simp
  · simp [m4, m3, ht12.symm, hdt2.symm]
  · simp [m4, m3, m2, m1, hrd, hrt1, hrt2]

/-- Multiplication `dst := a * b` using scratch registers `t₁, t₂`, preserving `a` and `b` and
leaving `t₁ = t₂ = 0`. -/
def mulReg (a b dst t₁ t₂ : Fin K) : RegProg K :=
  seqList [zeroReg dst, zeroReg t₁, zeroReg t₂,
    .whileDec a (.seq (copyAdd b dst t₂) (.inc t₁)), moveAdd t₁ a]

lemma mulReg_def (a b dst t₁ t₂ : Fin K) :
    mulReg a b dst t₁ t₂ =
      seqList [zeroReg dst, zeroReg t₁, zeroReg t₂,
        .whileDec a (.seq (copyAdd b dst t₂) (.inc t₁)), moveAdd t₁ a] := rfl

private theorem eval_mulReg_loop {a b dst t₁ t₂ : Fin K} (hnd : [a, b, dst, t₁, t₂].Nodup)
    (regs : Fin K → ℕ) (ht₂ : regs t₂ = 0) :
    ∃ regs' : Fin K → ℕ,
      (RegProg.whileDec a (.seq (copyAdd b dst t₂) (.inc t₁))).Eval regs regs' ∧
      regs' a = 0 ∧ regs' dst = regs dst + regs a * regs b ∧
      regs' t₁ = regs t₁ + regs a ∧ regs' t₂ = 0 ∧
      ∀ r : Fin K, r ≠ a → r ≠ dst → r ≠ t₁ → r ≠ t₂ → regs' r = regs r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hab, had, hat1, hat2⟩, ⟨hbd, hbt1, hbt2⟩, ⟨hdt1, hdt2⟩, ht12, _⟩ := hnd
  generalize hn : regs a = n
  induction n generalizing regs with
  | zero => exact ⟨regs, Eval.whileZero _ hn, hn, by simp, by simp, ht₂, fun _ _ _ _ _ ↦ rfl⟩
  | succ n ih =>
    let m0 := Function.update regs a n
    let m1 := Function.update (Function.update m0 dst (m0 dst + m0 b)) t₂ 0
    let m2 := Function.update m1 t₁ (m1 t₁ + 1)
    have hc := eval_copyAdd (src := b) (dst := dst) (tmp := t₂) (by simp [hbd, hbt2, hdt2]) m0
    have hi := Eval.inc t₁ m1
    obtain ⟨regs', hloop, ha', hd', ht1', ht2', hfr⟩ := ih m2 (by simp [m2, m1, ht12.symm])
      (by simp [m2, m1, m0, hat1, hat2, had])
    refine ⟨regs', Eval.whilePos hn (Eval.seq hc hi) hloop, ha', ?_, ?_, ht2',
      fun r hra hrd hrt1 hrt2 ↦ ?_⟩
    · have hm2_d : m2 dst = regs dst + regs b := by
        simp [m2, m1, m0, hdt1, hdt2, had.symm, hab.symm]
      have hm2_b : m2 b = regs b := by simp [m2, m1, m0, hbt1, hbt2, hbd, hab.symm]
      rw [hd', hm2_d, hm2_b, Nat.succ_mul]; omega
    · rw [ht1']; simp [m2, m1, m0, ht12, hdt1.symm, hat1.symm]; omega
    · rw [hfr r hra hrd hrt1 hrt2]; simp [m2, m1, m0, hra, hrd, hrt1, hrt2]

/-- Evaluation of `mulReg a b dst t₁ t₂`: sets `dst := regs a * regs b`, zeros `t₁, t₂`, and
preserves `a, b` and all remaining registers. -/
theorem eval_mulReg {a b dst t₁ t₂ : Fin K} (hnd : [a, b, dst, t₁, t₂].Nodup) (regs : Fin K → ℕ) :
    ∃ regs' : Fin K → ℕ, (mulReg a b dst t₁ t₂).Eval regs regs' ∧
      regs' dst = regs a * regs b ∧ regs' t₁ = 0 ∧ regs' t₂ = 0 ∧
      ∀ r : Fin K, r ≠ dst → r ≠ t₁ → r ≠ t₂ → regs' r = regs r := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd'
  obtain ⟨⟨_, had, hat1, hat2⟩, ⟨hbd, hbt1, hbt2⟩, ⟨hdt1, hdt2⟩, ht12, _⟩ := hnd'
  let m1 := Function.update regs dst 0
  let m2 := Function.update m1 t₁ 0
  let m3 := Function.update m2 t₂ 0
  obtain ⟨mid, hloop, ha', hd', ht1', ht2', hfr⟩ := eval_mulReg_loop hnd m3 (by simp [m3])
  have h4 := eval_moveAdd hat1.symm mid
  refine ⟨_, Eval.seq (eval_zeroReg dst regs) (Eval.seq (eval_zeroReg t₁ m1)
    (Eval.seq (eval_zeroReg t₂ m2) (Eval.seq hloop (Eval.seq h4 (Eval.skip _))))),
    ?_, ?_, ?_, fun r hrd hrt1 hrt2 ↦ ?_⟩
  · have hm3_d : m3 dst = 0 := by simp [m3, m2, m1, hdt2, hdt1]
    have hm3_a : m3 a = regs a := by simp [m3, m2, m1, hat2, hat1, had]
    have hm3_b : m3 b = regs b := by simp [m3, m2, m1, hbt2, hbt1, hbd]
    simp [had.symm, hdt1, hd', hm3_d, hm3_a, hm3_b]
  · simp [hat1.symm]
  · simp [hat2.symm, ht12.symm, ht2']
  · rcases eq_or_ne r a with rfl | hra
    · have hm3_t1 : m3 t₁ = 0 := by simp [m3, m2, ht12]
      have hm3_r : m3 r = regs r := by simp [m3, m2, m1, hrt2, hrt1, hrd]
      simp [ha', ht1', hm3_t1, hm3_r]
    · simp [m3, m2, m1, hra, hrt1, hfr r hra hrd hrt1 hrt2, hrd, hrt2]

/-- Squaring `dst := x * x` using scratch registers `t₁, t₂, t₃`, preserving `x` and leaving
`t₁ = t₂ = t₃ = 0`. -/
def sqReg (x dst t₁ t₂ t₃ : Fin K) : RegProg K :=
  seqList [copyReg x t₃ t₁, mulReg x t₃ dst t₁ t₂, zeroReg t₃]

lemma sqReg_def (x dst t₁ t₂ t₃ : Fin K) :
    sqReg x dst t₁ t₂ t₃ = seqList [copyReg x t₃ t₁, mulReg x t₃ dst t₁ t₂, zeroReg t₃] := rfl

/-- Evaluation of `sqReg x dst t₁ t₂ t₃`: sets `dst := regs x * regs x`, zeros `t₁, t₂, t₃`, and
preserves `x` and all remaining registers. -/
theorem eval_sqReg {x dst t₁ t₂ t₃ : Fin K} (hnd : [x, dst, t₁, t₂, t₃].Nodup)
    (regs : Fin K → ℕ) :
    ∃ regs' : Fin K → ℕ, (sqReg x dst t₁ t₂ t₃).Eval regs regs' ∧
      regs' dst = regs x * regs x ∧ regs' t₁ = 0 ∧ regs' t₂ = 0 ∧ regs' t₃ = 0 ∧
      ∀ r : Fin K, r ≠ dst → r ≠ t₁ → r ≠ t₂ → r ≠ t₃ → regs' r = regs r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hxd, hxt1, hxt2, hxt3⟩, ⟨hdt1, hdt2, hdt3⟩, ⟨ht12, ht13⟩, ht23, _⟩ := hnd
  let m1 := Function.update (Function.update regs t₃ (regs x)) t₁ 0
  have h1 := eval_copyReg (src := x) (dst := t₃) (tmp := t₁) (by simp [hxt3, hxt1, ht13.symm]) regs
  obtain ⟨mid, h2, hd', ht1', ht2', hfr⟩ := eval_mulReg (a := x) (b := t₃) (dst := dst)
    (t₁ := t₁) (t₂ := t₂) (by simp [hxt3, hxd, hxt1, hxt2, hdt3.symm, ht13.symm, ht23.symm,
      hdt1, hdt2, ht12]) m1
  have h3 := eval_zeroReg t₃ mid
  refine ⟨Function.update mid t₃ 0, Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.skip _))),
    ?_, ?_, ?_, ?_, fun r hrd hrt1 hrt2 hrt3 ↦ ?_⟩
  · simp [m1, hdt3, hd', hxt1, hxt3, ht13.symm]
  · simp [ht13, ht1']
  · simp [ht23, ht2']
  · simp
  · simp [m1, hrt3, hfr r hrd hrt1 hrt2, hrt1]

/-- Cantor pairing `dst := Nat.pair a b` using scratch registers `t₁, t₂, t₃`, preserving `a, b`
and leaving `t₁ = t₂ = t₃ = 0`. -/
def natPairReg (a b dst t₁ t₂ t₃ : Fin K) : RegProg K :=
  .seq (ltReg a b t₃ t₁ t₂)
    (.dec t₃
      (seqList [sqReg b dst t₁ t₂ t₃, copyAdd a dst t₁])
      (seqList [sqReg a dst t₁ t₂ t₃, copyAdd a dst t₁, copyAdd b dst t₁]))

lemma natPairReg_def (a b dst t₁ t₂ t₃ : Fin K) :
    natPairReg a b dst t₁ t₂ t₃ =
      .seq (ltReg a b t₃ t₁ t₂)
        (.dec t₃
          (seqList [sqReg b dst t₁ t₂ t₃, copyAdd a dst t₁])
          (seqList [sqReg a dst t₁ t₂ t₃, copyAdd a dst t₁, copyAdd b dst t₁])) := rfl

/-- Evaluation of `natPairReg a b dst t₁ t₂ t₃`: sets `dst := Nat.pair (regs a) (regs b)`, zeros
`t₁, t₂, t₃`, and preserves `a, b` and all remaining registers. -/
theorem eval_natPairReg {a b dst t₁ t₂ t₃ : Fin K} (hnd : [a, b, dst, t₁, t₂, t₃].Nodup)
    (regs : Fin K → ℕ) :
    ∃ regs' : Fin K → ℕ, (natPairReg a b dst t₁ t₂ t₃).Eval regs regs' ∧
      regs' dst = Nat.pair (regs a) (regs b) ∧
      regs' t₁ = 0 ∧ regs' t₂ = 0 ∧ regs' t₃ = 0 ∧
      ∀ r : Fin K, r ≠ dst → r ≠ t₁ → r ≠ t₂ → r ≠ t₃ → regs' r = regs r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hab, had, hat1, hat2, hat3⟩, ⟨hbd, hbt1, hbt2, hbt3⟩,
    ⟨hdt1, hdt2, hdt3⟩, ⟨ht12, ht13⟩, ht23, _⟩ := hnd
  obtain ⟨m1, hlt, ht3, _, _, hfr1⟩ := eval_ltReg (a := a) (b := b) (dst := t₃)
    (t₁ := t₁) (t₂ := t₂) (by simp [hab, hat3, hat1, hat2, hbt3, hbt1, hbt2,
      ht13.symm, ht23.symm, ht12]) regs
  by_cases hcmp : regs a < regs b
  · rw [ite_eq_left hcmp] at ht3
    obtain ⟨m2, hsq, hd2, _, ht2', ht3', hfr2⟩ := eval_sqReg (x := b) (dst := dst) (t₁ := t₁)
      (t₂ := t₂) (t₃ := t₃) (by simp [hbd, hbt1, hbt2, hbt3, hdt1, hdt2, hdt3, ht12, ht13, ht23])
      (Function.update m1 t₃ 0)
    have hca := eval_copyAdd (src := a) (dst := dst) (tmp := t₁) (by simp [had, hat1, hdt1]) m2
    refine ⟨_, Eval.seq hlt (Eval.decPos _ ht3 (Eval.seq hsq (Eval.seq hca (Eval.skip _)))),
      ?_, ?_, ?_, ?_, fun r hrd hrt1 hrt2 hrt3 ↦ ?_⟩
    · rw [Nat.pair, ite_eq_left hcmp]
      simp [hdt1, hd2, hfr2 a had hat1 hat2 hat3, hbt3, hat3,
        hfr1 a hat3 hat1 hat2, hfr1 b hbt3 hbt1 hbt2]
    · simp
    · simp [ht12.symm, hdt2.symm, ht2']
    · simp [ht13.symm, hdt3.symm, ht3']
    · simp [hrt1, hrd, hfr2 r hrd hrt1 hrt2 hrt3, hrt3, hfr1 r hrt3 hrt1 hrt2]
  · rw [ite_eq_right hcmp] at ht3
    obtain ⟨m2, hsq, hd2, _, ht2', ht3', hfr2⟩ := eval_sqReg (x := a) (dst := dst) (t₁ := t₁)
      (t₂ := t₂) (t₃ := t₃) (by simp [had, hat1, hat2, hat3, hdt1, hdt2, hdt3, ht12, ht13, ht23])
      m1
    have hca1 := eval_copyAdd (src := a) (dst := dst) (tmp := t₁) (by simp [had, hat1, hdt1]) m2
    let m3 := Function.update (Function.update m2 dst (m2 dst + m2 a)) t₁ 0
    have hca2 := eval_copyAdd (src := b) (dst := dst) (tmp := t₁) (by simp [hbd, hbt1, hdt1]) m3
    refine ⟨_, Eval.seq hlt (Eval.decZero _ ht3
      (Eval.seq hsq (Eval.seq hca1 (Eval.seq hca2 (Eval.skip _))))),
      ?_, ?_, ?_, ?_, fun r hrd hrt1 hrt2 hrt3 ↦ ?_⟩
    · rw [Nat.pair, ite_eq_right hcmp]
      simp [m3, hdt1, hd2, hfr2 a had hat1 hat2 hat3, hfr2 b hbd hbt1 hbt2 hbt3,
        hfr1 a hat3 hat1 hat2, hfr1 b hbt3 hbt1 hbt2, hbd, hbt1]
    · simp
    · simp [m3, ht12.symm, hdt2.symm, ht2']
    · simp [m3, ht13.symm, hdt3.symm, ht3']
    · simp [m3, hrt1, hrd, hfr2 r hrd hrt1 hrt2 hrt3, hfr1 r hrt3 hrt1 hrt2]

/-- Integer square root `dst := Nat.sqrt n` using scratch registers `flag, t₁, t₂, t₃`,
preserving `n` and leaving `flag = t₁ = t₂ = t₃ = 0`. -/
def sqrtReg (n dst flag t₁ t₂ t₃ : Fin K) : RegProg K :=
  seqList [zeroReg dst, setReg flag 1,
    .whileDec flag (seqList [
      .inc dst,
      sqReg dst t₁ t₂ t₃ flag,
      ltReg n t₁ t₂ t₃ flag,
      zeroReg t₁,
      .dec t₂ (.dec dst .skip .skip) (.inc flag)])]

lemma sqrtReg_def (n dst flag t₁ t₂ t₃ : Fin K) :
    sqrtReg n dst flag t₁ t₂ t₃ =
      seqList [zeroReg dst, setReg flag 1,
        .whileDec flag (seqList [
          .inc dst,
          sqReg dst t₁ t₂ t₃ flag,
          ltReg n t₁ t₂ t₃ flag,
          zeroReg t₁,
          .dec t₂ (.dec dst .skip .skip) (.inc flag)])] := rfl

private theorem eval_sqrtReg_loop {n dst flag t₁ t₂ t₃ : Fin K}
    (hnd : [n, dst, flag, t₁, t₂, t₃].Nodup) (regs : Fin K → ℕ)
    (hfl : regs flag = 1) (hle : regs dst * regs dst ≤ regs n) :
    ∃ regs' : Fin K → ℕ,
      (RegProg.whileDec flag (seqList [
        .inc dst, sqReg dst t₁ t₂ t₃ flag, ltReg n t₁ t₂ t₃ flag, zeroReg t₁,
        .dec t₂ (.dec dst .skip .skip) (.inc flag)])).Eval regs regs' ∧
      regs' dst = Nat.sqrt (regs n) ∧
      regs' flag = 0 ∧ regs' t₁ = 0 ∧ regs' t₂ = 0 ∧ regs' t₃ = 0 ∧
      ∀ r : Fin K, r ≠ dst → r ≠ flag → r ≠ t₁ → r ≠ t₂ → r ≠ t₃ → regs' r = regs r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hndst, hnfl, hnt1, hnt2, hnt3⟩, ⟨hdfl, hdt1, hdt2, hdt3⟩,
    ⟨hflt1, hflt2, hflt3⟩, ⟨ht12, ht13⟩, ht23, _⟩ := hnd
  generalize hk : regs n + 1 - regs dst = k
  induction k generalizing regs with
  | zero =>
    have hsq : regs dst ≤ regs dst * regs dst := Nat.le_mul_self _
    omega
  | succ k ih =>
    let s := regs dst
    let m0 := Function.update regs flag 0
    let m1 := Function.update m0 dst (m0 dst + 1)
    have hinc := Eval.inc dst m0
    have hm1_dst : m1 dst = s + 1 := by simp [m1, m0, hdfl, s]
    have hm1_n : m1 n = regs n := by simp [m1, m0, hndst, hnfl]
    obtain ⟨m2, hsq, hm2_t1, _, _, _, hfr2⟩ := eval_sqReg (x := dst) (dst := t₁)
      (t₁ := t₂) (t₂ := t₃) (t₃ := flag)
      (by simp [hdt1, hdt2, hdt3, hdfl, ht12, ht13, hflt1.symm, ht23, hflt2.symm, hflt3.symm]) m1
    obtain ⟨m3, hlt, hm3_t2, hm3_t3, hm3_fl, hfr3⟩ := eval_ltReg (a := n) (b := t₁) (dst := t₂)
      (t₁ := t₃) (t₂ := flag)
      (by simp [hnt1, hnt2, hnt3, hnfl, ht12, ht13, hflt1.symm, ht23, hflt2.symm, hflt3.symm]) m2
    have hz1 := eval_zeroReg t₁ m3
    let m4 := Function.update m3 t₁ 0
    have hm2_n : m2 n = regs n := by rw [hfr2 n hnt1 hnt2 hnt3 hnfl, hm1_n]
    have hm4_t2 : m4 t₂ = (if regs n < (s + 1) * (s + 1) then 1 else 0) := by
      simp [m4, ht12.symm, hm3_t2, hm2_n, hm2_t1, hm1_dst]
    have hm4_dst : m4 dst = s + 1 := by
      simp [m4, hdt1, hfr3 dst hdt2 hdt3 hdfl, hfr2 dst hdt1 hdt2 hdt3 hdfl, hm1_dst]
    have hm4_fl : m4 flag = 0 := by simp [m4, hflt1, hm3_fl]
    have hm4_t3 : m4 t₃ = 0 := by simp [m4, ht13.symm, hm3_t3]
    by_cases hcmp : regs n < (s + 1) * (s + 1)
    · rw [ite_eq_left hcmp] at hm4_t2
      have hdec_dst := Eval.decPos .skip (r := dst) (regs := Function.update m4 t₂ 0) (v := s)
        (by simp [hdt2, hm4_dst]) (Eval.skip _)
      have hdec := Eval.decPos (.inc flag) hm4_t2 hdec_dst
      let m5 := Function.update (Function.update m4 t₂ 0) dst s
      refine ⟨m5, Eval.whilePos hfl (Eval.seq hinc (Eval.seq hsq (Eval.seq hlt
        (Eval.seq hz1 (Eval.seq hdec (Eval.skip _))))))
        (Eval.whileZero _ (by simp [hdfl.symm, hflt2, hm4_fl])),
        ?_, ?_, ?_, ?_, ?_, fun r hrd hrfl hrt1 hrt2 hrt3 ↦ ?_⟩
      · simp [m5, Nat.eq_sqrt.mpr ⟨hle, hcmp⟩, s]
      · simp [m5, hdfl.symm, hflt2, hm4_fl]
      · simp [m5, hdt1.symm, ht12, m4]
      · simp [m5, hdt2.symm]
      · simp [m5, hdt3.symm, ht23.symm, hm4_t3]
      · simp [m5, hrd, hrt2, m4, hrt1, hfr3 r hrt2 hrt3 hrfl, hfr2 r hrt1 hrt2 hrt3 hrfl,
          m1, m0, hrfl]
    · rw [ite_eq_right hcmp] at hm4_t2
      have hdec := Eval.decZero (.dec dst .skip .skip) hm4_t2 (Eval.inc flag m4)
      let m5 := Function.update m4 flag (m4 flag + 1)
      have hm5_n : m5 n = regs n := by
        simp [m5, hnfl, m4, hnt1, hfr3 n hnt2 hnt3 hnfl, hm2_n]
      have hm5_dst : m5 dst = s + 1 := by simp [m5, hdfl, hm4_dst]
      have hle' : m5 dst * m5 dst ≤ m5 n := by rw [hm5_dst, hm5_n]; omega
      have hbound : s + 1 ≤ regs n := by
        have : s + 1 ≤ (s + 1) * (s + 1) := Nat.le_mul_self _
        omega
      obtain ⟨regs', hloop, hd', hfl', ht1', ht2', ht3', hfr⟩ := ih m5
        (by simp [m5, hm4_fl]) hle' (by rw [hm5_n, hm5_dst]; omega)
      refine ⟨regs', Eval.whilePos hfl (Eval.seq hinc (Eval.seq hsq (Eval.seq hlt
        (Eval.seq hz1 (Eval.seq hdec (Eval.skip _)))))) hloop,
        by rwa [hm5_n] at hd', hfl', ht1', ht2', ht3', fun r hrd hrfl hrt1 hrt2 hrt3 ↦ ?_⟩
      rw [hfr r hrd hrfl hrt1 hrt2 hrt3]
      simp [m5, hrfl, m4, hrt1, hfr3 r hrt2 hrt3 hrfl, hfr2 r hrt1 hrt2 hrt3 hrfl, m1, m0, hrd]

/-- Evaluation of `sqrtReg n dst flag t₁ t₂ t₃`: sets `dst := Nat.sqrt (regs n)`, zeros
`flag, t₁, t₂, t₃`, and preserves `n` and all remaining registers. -/
theorem eval_sqrtReg {n dst flag t₁ t₂ t₃ : Fin K} (hnd : [n, dst, flag, t₁, t₂, t₃].Nodup)
    (regs : Fin K → ℕ) :
    ∃ regs' : Fin K → ℕ, (sqrtReg n dst flag t₁ t₂ t₃).Eval regs regs' ∧
      regs' dst = Nat.sqrt (regs n) ∧
      regs' flag = 0 ∧ regs' t₁ = 0 ∧ regs' t₂ = 0 ∧ regs' t₃ = 0 ∧
      ∀ r : Fin K, r ≠ dst → r ≠ flag → r ≠ t₁ → r ≠ t₂ → r ≠ t₃ → regs' r = regs r := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd'
  obtain ⟨⟨hndst, hnfl, _, _, _⟩, ⟨hdfl, _, _, _⟩, _, _, _, _⟩ := hnd'
  let m1 := Function.update regs dst 0
  let m2 := Function.update m1 flag 1
  obtain ⟨regs', hloop, hd', hfl', ht1', ht2', ht3', hfr⟩ :=
    eval_sqrtReg_loop hnd m2 (by simp [m2]) (by simp [m2, m1, hdfl])
  refine ⟨regs', Eval.seq (eval_zeroReg dst regs) (Eval.seq (eval_setReg flag 1 m1)
    (Eval.seq hloop (Eval.skip _))), ?_, hfl', ht1', ht2', ht3',
    fun r hrd hrfl hrt1 hrt2 hrt3 ↦ ?_⟩
  · simpa [m2, m1, hnfl, hndst] using hd'
  · rw [hfr r hrd hrfl hrt1 hrt2 hrt3]; simp [m2, m1, hrd, hrfl]

/-- Cantor unpairing `(out₁, out₂) := Nat.unpair n` using scratch registers `t₁, t₂, t₃, t₄`,
preserving `n` and leaving `t₁ = t₂ = t₃ = t₄ = 0`. -/
def natUnpairReg (n out₁ out₂ t₁ t₂ t₃ t₄ : Fin K) : RegProg K :=
  seqList [
    sqrtReg n out₂ t₁ t₂ t₃ t₄,
    sqReg out₂ t₁ t₂ t₃ t₄,
    copyReg n out₁ t₂,
    subMove out₁ t₁,
    ltReg out₁ out₂ t₁ t₂ t₃,
    .dec t₁ .skip (seqList [subSat out₁ out₂ t₂, swapReg out₁ out₂ t₂])]

lemma natUnpairReg_def (n out₁ out₂ t₁ t₂ t₃ t₄ : Fin K) :
    natUnpairReg n out₁ out₂ t₁ t₂ t₃ t₄ =
      seqList [
        sqrtReg n out₂ t₁ t₂ t₃ t₄,
        sqReg out₂ t₁ t₂ t₃ t₄,
        copyReg n out₁ t₂,
        subMove out₁ t₁,
        ltReg out₁ out₂ t₁ t₂ t₃,
        .dec t₁ .skip (seqList [subSat out₁ out₂ t₂, swapReg out₁ out₂ t₂])] := rfl

/-- Evaluation of `natUnpairReg n out₁ out₂ t₁ t₂ t₃ t₄`: writes `(Nat.unpair (regs n)).1` into
`out₁` and `(Nat.unpair (regs n)).2` into `out₂`, zeros `t₁, t₂, t₃, t₄`, and preserves `n` and
all remaining registers. -/
theorem eval_natUnpairReg {n out₁ out₂ t₁ t₂ t₃ t₄ : Fin K}
    (hnd : [n, out₁, out₂, t₁, t₂, t₃, t₄].Nodup) (regs : Fin K → ℕ) :
    ∃ regs' : Fin K → ℕ, (natUnpairReg n out₁ out₂ t₁ t₂ t₃ t₄).Eval regs regs' ∧
      regs' out₁ = (Nat.unpair (regs n)).1 ∧ regs' out₂ = (Nat.unpair (regs n)).2 ∧
      regs' t₁ = 0 ∧ regs' t₂ = 0 ∧ regs' t₃ = 0 ∧ regs' t₄ = 0 ∧
      ∀ r : Fin K, r ≠ out₁ → r ≠ out₂ → r ≠ t₁ → r ≠ t₂ → r ≠ t₃ → r ≠ t₄ →
        regs' r = regs r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hno1, hno2, hnt1, hnt2, hnt3, hnt4⟩, ⟨ho12, ho1t1, ho1t2, ho1t3, ho1t4⟩,
    ⟨ho2t1, ho2t2, ho2t3, ho2t4⟩, ⟨ht12, ht13, ht14⟩, ⟨ht23, ht24⟩, ht34, _⟩ := hnd
  obtain ⟨m1, h1, hm1_o2, _, _, _, _, hfr1⟩ := eval_sqrtReg (n := n) (dst := out₂)
    (flag := t₁) (t₁ := t₂) (t₂ := t₃) (t₃ := t₄)
    (by simp [hno2, hnt1, hnt2, hnt3, hnt4, ho2t1, ho2t2, ho2t3, ho2t4,
      ht12, ht13, ht14, ht23, ht24, ht34]) regs
  obtain ⟨m2, h2, hm2_t1, _, _, hm2_t4, hfr2⟩ := eval_sqReg (x := out₂) (dst := t₁)
    (t₁ := t₂) (t₂ := t₃) (t₃ := t₄)
    (by simp [ho2t1, ho2t2, ho2t3, ho2t4, ht12, ht13, ht14, ht23, ht24, ht34]) m1
  have h3 := eval_copyReg (src := n) (dst := out₁) (tmp := t₂)
    (by simp [hno1, hnt2, ho1t2]) m2
  let m3 := Function.update (Function.update m2 out₁ (m2 n)) t₂ 0
  have h4 := eval_subMove (a := out₁) (b := t₁) ho1t1 m3
  let m4 := Function.update (Function.update m3 t₁ 0) out₁ (m3 out₁ - m3 t₁)
  obtain ⟨m5, h5, hm5_t1, hm5_t2, hm5_t3, hfr5⟩ := eval_ltReg (a := out₁) (b := out₂)
    (dst := t₁) (t₁ := t₂) (t₂ := t₃)
    (by simp [ho12, ho1t1, ho1t2, ho1t3, ho2t1, ho2t2, ho2t3, ht12, ht13, ht23]) m4
  have hm4_o1 : m4 out₁ = regs n - Nat.sqrt (regs n) * Nat.sqrt (regs n) := by
    simp [m4, m3, ho1t1.symm, ho1t2, ht12, hfr2 n hnt1 hnt2 hnt3 hnt4,
      hfr1 n hno2 hnt1 hnt2 hnt3 hnt4, hm2_t1, hm1_o2]
  have hm4_o2 : m4 out₂ = Nat.sqrt (regs n) := by
    simp [m4, m3, ho12.symm, ho2t1, ho2t2, hfr2 out₂ ho2t1 ho2t2 ho2t3 ho2t4, hm1_o2]
  have hm5_o1 : m5 out₁ = regs n - Nat.sqrt (regs n) * Nat.sqrt (regs n) := by
    rw [hfr5 out₁ ho1t1 ho1t2 ho1t3, hm4_o1]
  have hm5_o2 : m5 out₂ = Nat.sqrt (regs n) := by
    rw [hfr5 out₂ ho2t1 ho2t2 ho2t3, hm4_o2]
  have hm5_t4 : m5 t₄ = 0 := by
    rw [hfr5 t₄ ht14.symm ht24.symm ht34.symm]
    simp [m4, m3, ho1t4.symm, ht14.symm, ht24.symm, hm2_t4]
  by_cases hcmp : regs n - Nat.sqrt (regs n) * Nat.sqrt (regs n) < Nat.sqrt (regs n)
  · have ht1_eq : m5 t₁ = 1 := by rw [hm5_t1, hm4_o1, hm4_o2, ite_eq_left hcmp]
    have h6 := Eval.decPos (seqList [subSat out₁ out₂ t₂, swapReg out₁ out₂ t₂]) ht1_eq
      (Eval.skip _)
    refine ⟨Function.update m5 t₁ 0,
      Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4 (Eval.seq h5
        (Eval.seq h6 (Eval.skip _)))))),
      ?_, ?_, ?_, ?_, ?_, ?_, fun r hro1 hro2 hrt1 hrt2 hrt3 hrt4 ↦ ?_⟩
    · simp [ho1t1, hm5_o1, Nat.unpair, hcmp]
    · simp [ho2t1, hm5_o2, Nat.unpair, hcmp]
    · simp
    · simp [ht12.symm, hm5_t2]
    · simp [ht13.symm, hm5_t3]
    · simp [ht14.symm, hm5_t4]
    · simp [hrt1, hfr5 r hrt1 hrt2 hrt3, m4, m3, hro1, hrt2,
        hfr2 r hrt1 hrt2 hrt3 hrt4, hfr1 r hro2 hrt1 hrt2 hrt3 hrt4]
  · have ht1_eq : m5 t₁ = 0 := by rw [hm5_t1, hm4_o1, hm4_o2, ite_eq_right hcmp]
    let m6 := Function.update (Function.update m5 out₁ (m5 out₁ - m5 out₂)) t₂ 0
    have hsub := eval_subSat (a := out₁) (b := out₂) (tmp := t₂) (by simp [ho12, ho1t2, ho2t2]) m5
    have hswp := eval_swapReg (a := out₁) (b := out₂) (tmp := t₂) (by simp [ho12, ho1t2, ho2t2]) m6
    have h6 := Eval.decZero .skip ht1_eq (Eval.seq hsub (Eval.seq hswp (Eval.skip _)))
    refine ⟨_,
      Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4 (Eval.seq h5
        (Eval.seq h6 (Eval.skip _)))))),
      ?_, ?_, ?_, ?_, ?_, ?_, fun r hro1 hro2 hrt1 hrt2 hrt3 hrt4 ↦ ?_⟩
    · simp [m6, ho1t2, ho12, ho12.symm, ho2t2, hm5_o2, Nat.unpair, hcmp]
    · simp [m6, ho2t2, ho1t2, hm5_o1, hm5_o2, Nat.unpair, hcmp]
    · simp [m6, ht12, ho2t1.symm, ho1t1.symm, ht1_eq]
    · simp
    · simp [m6, ht23.symm, ho2t3.symm, ho1t3.symm, hm5_t3]
    · simp [m6, ht24.symm, ho2t4.symm, ho1t4.symm, hm5_t4]
    · simp [m6, hrt2, hro2, hro1, hfr5 r hrt1 hrt2 hrt3, m4, m3, hrt1,
        hfr2 r hrt1 hrt2 hrt3 hrt4, hfr1 r hro2 hrt1 hrt2 hrt3 hrt4]

end CompoundArith

section CleanComputation

/-- Deterministic-prefix elimination for sequential composition: whenever `p₁.Eval regs mid`,
`(.seq p₁ p₂).Eval regs regs'` is equivalent to `p₂.Eval mid regs'`. -/
theorem eval_seq_iff_of_left {K : ℕ} {p₁ p₂ : RegProg K} {regs mid regs' : Fin K → ℕ}
    (h₁ : p₁.Eval regs mid) :
    (RegProg.seq p₁ p₂).Eval regs regs' ↔ p₂.Eval mid regs' :=
  ⟨fun h ↦ by obtain ⟨_, hm₁, hm₂⟩ := eval_seq_iff.mp h; rwa [hm₁.unique h₁] at hm₂,
    fun h₂ ↦ Eval.seq h₁ h₂⟩

/-- A register program `p : RegProg K` (`K > 0`) *cleanly computes* a partial function
`f : ℕ →. ℕ` if, starting from `initRegs K x`, `p` terminates at `regs'` iff `regs' = initRegs K y`
for some `y ∈ f x`. In particular, `p` halts on `initRegs K x` iff `(f x).Dom`, writes the output
into register `0`, and restores every auxiliary register `r ≠ 0` to `0`. -/
def ComputesClean {K : ℕ} (p : RegProg K) (f : ℕ →. ℕ) : Prop :=
  ∀ (x : ℕ) (regs' : Fin K → ℕ),
    p.Eval (initRegs K x) regs' ↔ ∃ y : ℕ, y ∈ f x ∧ regs' = initRegs K y

lemma computesClean_def {K : ℕ} (p : RegProg K) (f : ℕ →. ℕ) :
    p.ComputesClean f =
      (∀ (x : ℕ) (regs' : Fin K → ℕ),
        p.Eval (initRegs K x) regs' ↔ ∃ y : ℕ, y ∈ f x ∧ regs' = initRegs K y) := rfl

lemma computesClean_iff {K : ℕ} (p : RegProg K) (f : ℕ →. ℕ) :
    p.ComputesClean f ↔
      ∀ (x : ℕ) (regs' : Fin K → ℕ),
        p.Eval (initRegs K x) regs' ↔ ∃ y : ℕ, y ∈ f x ∧ regs' = initRegs K y := Iff.rfl

/-- Domain characterization for `ComputesClean`: `p` terminates from `initRegs K x` iff
`x` lies in the domain of `f`. -/
theorem ComputesClean.dom_iff {K : ℕ} {p : RegProg K} {f : ℕ →. ℕ}
    (hp : p.ComputesClean f) (x : ℕ) :
    (∃ regs' : Fin K → ℕ, p.Eval (initRegs K x) regs') ↔ (f x).Dom := by
  refine ⟨fun ⟨regs', h⟩ ↦ ?_, fun hdom ↦ ?_⟩
  · obtain ⟨y, hy, _⟩ := (hp x regs').mp h
    exact Part.dom_iff_mem.mpr ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    exact ⟨initRegs K y, (hp x (initRegs K y)).mpr ⟨y, hy, rfl⟩⟩

/-- Exact evaluation characterization when lifting a clean register program `p : RegProg K` along
any injective register map `φ : Fin K → Fin M`: provided the lifted auxiliary registers
`φ i` (`i ≠ 0`) are initially `0`, `p.lift φ` halts iff `(f (mRegs (φ 0))).Dom`, writes the
output into `φ 0`, preserves every register outside `Set.range φ`, and restores every `φ i`
(`i ≠ 0`) to `0`. -/
theorem ComputesClean.eval_lift_iff {K M : ℕ} [NeZero K] {p : RegProg K} {f : ℕ →. ℕ}
    (hp : p.ComputesClean f) {φ : Fin K → Fin M} (hφ : Function.Injective φ)
    {mRegs mRegs' : Fin M → ℕ} (haux : ∀ i : Fin K, i ≠ 0 → mRegs (φ i) = 0) :
    (p.lift φ).Eval mRegs mRegs' ↔
      ∃ y : ℕ, y ∈ f (mRegs (φ 0)) ∧ mRegs' = Function.update mRegs (φ 0) y := by
  have hcomp : mRegs ∘ φ = initRegs K (mRegs (φ 0)) := by
    ext i; rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [hi, haux i hi]
  refine ⟨fun h ↦ ?_, fun ⟨y, hy, hupd⟩ ↦ ?_⟩
  · have h' := h.of_lift_injective hφ
    rw [hcomp] at h'
    obtain ⟨y, hy, hregs⟩ := (hp (mRegs (φ 0)) (mRegs' ∘ φ)).mp h'
    refine ⟨y, hy, ?_⟩
    ext t
    by_cases ht : t ∈ Set.range φ
    · obtain ⟨i, rfl⟩ := ht
      have hi : mRegs' (φ i) = initRegs K y i := congrFun hregs i
      rcases eq_or_ne i 0 with rfl | hne
      · simpa using hi
      · rw [hi, initRegs_of_ne_zero y hne, Function.update_of_ne (hφ.ne hne), haux i hne]
    · have hnot : t ∉ (p.lift φ).regs := by
        rw [regs_lift, Finset.mem_image]; rintro ⟨i, _, rfl⟩; exact ht ⟨i, rfl⟩
      rw [h.eq_of_notMem_regs hnot, Function.update_of_ne (fun heq ↦ ht ⟨0, heq.symm⟩)]
  · have hev := (hp (mRegs (φ 0)) (initRegs K y)).mpr ⟨y, hy, rfl⟩
    obtain ⟨mRegs'', hevM, hmap, hout⟩ := hev.lift_of_injective hφ mRegs
      (fun i ↦ congrFun hcomp i)
    have heq : mRegs'' = mRegs' := by
      rw [hupd]; ext t
      by_cases ht : t ∈ Set.range φ
      · obtain ⟨i, rfl⟩ := ht
        rcases eq_or_ne i 0 with rfl | hne
        · simpa using hmap 0
        · rw [hmap i, initRegs_of_ne_zero y hne, Function.update_of_ne (hφ.ne hne), haux i hne]
      · rw [hout t ht, Function.update_of_ne (fun heq ↦ ht ⟨0, heq.symm⟩)]
    rwa [← heq]

/-- Sequential-composition elimination for a lifted clean subprogram `p.lift φ` followed by `p₂`. -/
theorem ComputesClean.eval_seq_lift_iff {K M : ℕ} [NeZero K] {p : RegProg K} {f : ℕ →. ℕ}
    (hp : p.ComputesClean f) {φ : Fin K → Fin M} (hφ : Function.Injective φ)
    {p₂ : RegProg M} {mRegs regs' : Fin M → ℕ}
    (haux : ∀ i : Fin K, i ≠ 0 → mRegs (φ i) = 0) :
    (RegProg.seq (p.lift φ) p₂).Eval mRegs regs' ↔
      ∃ y ∈ f (mRegs (φ 0)), p₂.Eval (Function.update mRegs (φ 0) y) regs' := by
  rw [eval_seq_iff]
  refine ⟨fun ⟨_, h₁, h₂⟩ ↦ ?_, fun ⟨y, hy, h₂⟩ ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (hp.eval_lift_iff hφ haux).mp h₁; exact ⟨y, hy, h₂⟩
  · exact ⟨_, (hp.eval_lift_iff hφ haux).mpr ⟨y, hy, rfl⟩, h₂⟩

/-- Monotonicity of `ComputesClean` under register-count padding `Fin.castLE`. -/
theorem ComputesClean.castLE {K M : ℕ} [NeZero K] [NeZero M] (hKM : K ≤ M)
    {p : RegProg K} {f : ℕ →. ℕ} (hp : p.ComputesClean f) :
    (p.lift (Fin.castLE hKM)).ComputesClean f := by
  intro x regs'
  have haux : ∀ i : Fin K, i ≠ 0 → initRegs M x (Fin.castLE hKM i) = 0 := fun i hi ↦
    initRegs_of_ne_zero x (fun h0 ↦ hi (Fin.ext (by
      have hv := congrArg Fin.val h0; simpa using hv)))
  rw [hp.eval_lift_iff (Fin.castLE_injective hKM) haux]
  have h0 : Fin.castLE hKM (0 : Fin K) = (0 : Fin M) := Fin.ext rfl
  rw [h0, initRegs_zero]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  have hupd : Function.update (initRegs M x) 0 y = initRegs M y := by
    ext r; rcases eq_or_ne r 0 with rfl | hr
    · simp
    · simp [hr]
  rw [hupd]

/-- `zeroReg 0 : RegProg 1` cleanly computes the constant zero function `fun _ ↦ 0`. -/
theorem ComputesClean.zero :
    (zeroReg (0 : Fin 1)).ComputesClean (PFun.lift fun _ ↦ 0) := by
  intro x regs'
  have h0 : (zeroReg (0 : Fin 1)).Eval (initRegs 1 x) (initRegs 1 0) := by
    have heq : Function.update (initRegs 1 x) (0 : Fin 1) 0 = initRegs 1 0 := by
      ext r; cases r with | mk v hv => obtain rfl : v = 0 := (by omega); simp
    rw [← heq]; exact eval_zeroReg (0 : Fin 1) (initRegs 1 x)
  refine ⟨fun h ↦ ⟨0, Part.mem_some 0, h.unique h0⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have hy0 : y = 0 := Part.mem_some_iff.mp hy
  rwa [hy0]

/-- `RegProg.inc 0 : RegProg 1` cleanly computes `Nat.succ`. -/
theorem ComputesClean.succ :
    (RegProg.inc (0 : Fin 1)).ComputesClean (PFun.lift Nat.succ) := by
  intro x regs'
  have h0 : (RegProg.inc (0 : Fin 1)).Eval (initRegs 1 x) (initRegs 1 (x + 1)) := by
    have heq : Function.update (initRegs 1 x) (0 : Fin 1) (initRegs 1 x 0 + 1) =
        initRegs 1 (x + 1) := by
      ext r; cases r with | mk v hv => obtain rfl : v = 0 := (by omega); simp
    rw [← heq]; exact Eval.inc (0 : Fin 1) (initRegs 1 x)
  refine ⟨fun h ↦ ⟨x + 1, Part.mem_some (x + 1), h.unique h0⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have hy1 : y = x + 1 := Part.mem_some_iff.mp hy
  rwa [hy1]

/-- Clean $7$-register program computing the left Cantor projection `fun n ↦ (Nat.unpair n).1`. -/
theorem ComputesClean.left :
    (seqList [natUnpairReg (0 : Fin 7) 1 2 3 4 5 6, moveReg 1 0, zeroReg 2]).ComputesClean
      (PFun.lift fun n ↦ (Nat.unpair n).1) := by
  intro x regs'
  obtain ⟨m1, h1, hm1_1, _, hm1_3, hm1_4, hm1_5, hm1_6, _⟩ := eval_natUnpairReg
    (n := (0 : Fin 7)) (out₁ := 1) (out₂ := 2) (t₁ := 3) (t₂ := 4) (t₃ := 5) (t₄ := 6)
    (by decide) (initRegs 7 x)
  have h2 := eval_moveReg (src := (1 : Fin 7)) (dst := 0) (by decide) m1
  let m2 := Function.update (Function.update m1 1 0) 0 (m1 1)
  have h3 := eval_zeroReg (2 : Fin 7) m2
  have heq : Function.update m2 2 0 = initRegs 7 x.unpair.1 := by
    ext r; cases r with | mk v hv =>
      match v with
      | 0 => simp [m2, hm1_1] | 1 => simp [m2] | 2 => simp
      | 3 => simp [m2, hm1_3] | 4 => simp [m2, hm1_4]
      | 5 => simp [m2, hm1_5] | 6 => simp [m2, hm1_6] | _ + 7 => omega
  have htot : (seqList [natUnpairReg (0 : Fin 7) 1 2 3 4 5 6, moveReg 1 0, zeroReg 2]).Eval
      (initRegs 7 x) (initRegs 7 x.unpair.1) := by
    rw [← heq]; exact Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.skip _)))
  refine ⟨fun h ↦ ⟨x.unpair.1, Part.mem_some _, h.unique htot⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have hy1 : y = x.unpair.1 := Part.mem_some_iff.mp hy
  rwa [hy1]

/-- Clean $7$-register program computing the right Cantor projection `fun n ↦ (Nat.unpair n).2`. -/
theorem ComputesClean.right :
    (seqList [natUnpairReg (0 : Fin 7) 1 2 3 4 5 6, moveReg 2 0, zeroReg 1]).ComputesClean
      (PFun.lift fun n ↦ (Nat.unpair n).2) := by
  intro x regs'
  obtain ⟨m1, h1, _, hm1_2, hm1_3, hm1_4, hm1_5, hm1_6, _⟩ := eval_natUnpairReg
    (n := (0 : Fin 7)) (out₁ := 1) (out₂ := 2) (t₁ := 3) (t₂ := 4) (t₃ := 5) (t₄ := 6)
    (by decide) (initRegs 7 x)
  have h2 := eval_moveReg (src := (2 : Fin 7)) (dst := 0) (by decide) m1
  let m2 := Function.update (Function.update m1 2 0) 0 (m1 2)
  have h3 := eval_zeroReg (1 : Fin 7) m2
  have heq : Function.update m2 1 0 = initRegs 7 x.unpair.2 := by
    ext r; cases r with | mk v hv =>
      match v with
      | 0 => simp [m2, hm1_2] | 1 => simp | 2 => simp [m2]
      | 3 => simp [m2, hm1_3] | 4 => simp [m2, hm1_4]
      | 5 => simp [m2, hm1_5] | 6 => simp [m2, hm1_6] | _ + 7 => omega
  have htot : (seqList [natUnpairReg (0 : Fin 7) 1 2 3 4 5 6, moveReg 2 0, zeroReg 1]).Eval
      (initRegs 7 x) (initRegs 7 x.unpair.2) := by
    rw [← heq]; exact Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.skip _)))
  refine ⟨fun h ↦ ⟨x.unpair.2, Part.mem_some _, h.unique htot⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have hy2 : y = x.unpair.2 := Part.mem_some_iff.mp hy
  rwa [hy2]

/-- Clean sequential composition: if `pg` cleanly computes `g` and `pf` cleanly computes `f`, then
their padded sequential composition cleanly computes `fun x ↦ Part.bind (g x) f`. -/
theorem ComputesClean.comp {Kf Kg : ℕ} [NeZero Kf] [NeZero Kg]
    {pf : RegProg Kf} {pg : RegProg Kg} {f g : ℕ →. ℕ}
    (hf : pf.ComputesClean f) (hg : pg.ComputesClean g) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K), p.ComputesClean (fun x ↦ Part.bind (g x) f) := by
  let K := max Kf Kg
  have hK : NeZero K := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne Kf))
    (le_max_left Kf Kg))⟩
  have hf' := hf.castLE (le_max_left Kf Kg)
  have hg' := hg.castLE (le_max_right Kf Kg)
  refine ⟨K, hK, .seq (pg.lift (Fin.castLE (le_max_right Kf Kg)))
    (pf.lift (Fin.castLE (le_max_left Kf Kg))), fun x regs' ↦ ?_⟩
  rw [eval_seq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨mid, h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := (hg' x mid).mp h1
    obtain ⟨y, hy, rfl⟩ := (hf' z regs').mp h2
    exact ⟨y, Part.mem_bind_iff.mpr ⟨z, hz, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hy'⟩ := Part.mem_bind_iff.mp hy
    exact ⟨initRegs K z, (hg' x _).mpr ⟨z, hz, rfl⟩, (hf' z _).mpr ⟨y, hy', rfl⟩⟩

/-- Every total function `g : ℕ → ℕ` cleanly computed by a `RegProg K` (`K > 0`) is $3$-tape
ITTM-computable on unary tapes (`IsITTMComputableUnary g`). -/
theorem ComputesClean.isITTMComputableUnary {K : ℕ} [NeZero K] {p : RegProg K} {g : ℕ → ℕ}
    (hp : p.ComputesClean (PFun.lift g)) : IsITTMComputableUnary g :=
  p.isITTMComputableUnary_of_eval 0 fun x ↦
    ⟨initRegs K (g x), (hp x (initRegs K (g x))).mpr ⟨g x, Part.mem_some (g x), rfl⟩,
      initRegs_zero (g x)⟩

/-- Every subset `A : Set ℕ` equal to the domain of a partial function cleanly computed by a
`RegProg K` (`K > 0`) is ITTM-semi-decidable (`IsITTMSemiDecidableNat A`). -/
theorem ComputesClean.isITTMSemiDecidableNat {K : ℕ} [NeZero K] {p : RegProg K} {f : ℕ →. ℕ}
    (hp : p.ComputesClean f) {A : Set ℕ} (hA : ∀ x : ℕ, x ∈ A ↔ (f x).Dom) :
    IsITTMSemiDecidableNat A :=
  p.isITTMSemiDecidableNat_of_eval 0 fun x ↦ (hA x).trans (hp.dom_iff x).symm

/-- Positive witness for `RegProg.ComputesClean`: `RegProg.inc 0` cleanly computes `Nat.succ`. -/
theorem exists_computesClean :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K), p.ComputesClean (PFun.lift Nat.succ) :=
  ⟨1, inferInstance, .inc (0 : Fin 1), ComputesClean.succ⟩

/-- Negative witness for `RegProg.ComputesClean`: `RegProg.skip` does not cleanly compute
`Nat.succ`. -/
theorem exists_not_computesClean :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K), ¬ p.ComputesClean (PFun.lift Nat.succ) := by
  refine ⟨1, inferInstance, .skip, fun h ↦ ?_⟩
  obtain ⟨y, hy, hreg⟩ := (h 0 (initRegs 1 0)).mp (Eval.skip _)
  have h1 : y = 1 := Part.mem_some_iff.mp hy
  have h0 : (0 : ℕ) = y := by simpa using congrFun hreg (0 : Fin 1)
  omega

end CleanComputation

end RegProg
