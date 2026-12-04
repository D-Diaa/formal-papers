module

public import PaperLib.Computability.InfiniteTime.CounterArith
public import Mathlib.Computability.Partrec
public import TauCeti.Computability.RE

/-!
# Register-Program and 3-Tape ITTM Computability of Classical Computable Functions

This module completes the compilation of all classical partial recursive functions (`Nat.Partrec`)
into structured finite-register programs (`RegProg K`) via the clean computation contract
`RegProg.ComputesClean` from `PaperLib.Computability.InfiniteTime.CounterArith`, and derives the
resulting register-program and $3$-tape Infinite-Time Turing Machine (`ITTM3`) computability and
semi-decidability bridges for `Nat.Primrec`, `Nat.Partrec`, `Primrec`, `Computable`, `Primrec₂`,
`Computable₂`, `ComputablePred`, and `REPred` on `ℕ` and `ℕ × ℕ`.

## Main declarations

- `initRegs2`, `initRegs2_def`, `initRegs2_apply`, `initRegs2_zero`, `initRegs2_one`,
  `initRegs2_of_ge_two`: canonical two-input initial counter valuation placing `(x, y)` in
  registers `0` and `1` and `0` elsewhere.
- `RegProg.ComputesClean.pair`, `RegProg.ComputesClean.prec`, `RegProg.ComputesClean.rfind`:
  closure of `RegProg.ComputesClean` under Cantor pairing, primitive recursion, and unbounded
  minimization, completing the closure of `ComputesClean` under all constructors of `Nat.Partrec`.
- `exists_regProg_computesClean_of_natPartrec`, `exists_regProg_of_natPartrec`,
  `exists_regProg_of_natPrimrec`, `exists_regProg_of_primrec`, `exists_regProg_of_computable`,
  `exists_regProg_two_of_primrec₂`, `exists_regProg_two_of_computable₂`: compilation of unary
  and binary classical recursive functions into `RegProg`.
- `isITTMComputableUnary_of_primrec`, `isITTMComputableUnary_of_computable`,
  `isITTMSemiDecidableNat_of_computablePred`, `isITTMSemiDecidableNat_of_rePred`,
  `isITTMSemiDecidableRel_of_rePred`, `isITTMSemiDecidableRel_of_computablePred`: classical
  computability and semi-decidability bridges into $3$-tape ITTMs.
-/

@[expose] public section

section TwoInputInitRegs

/-- Canonical two-input counter valuation placing `x` in register `0`, `y` in register `1`, and `0`
in every remaining register `r` with `r.val ≥ 2`. -/
def initRegs2 (K : ℕ) (x y : ℕ) : Fin K → ℕ :=
  fun r ↦ if r.val = 0 then x else if r.val = 1 then y else 0

lemma initRegs2_def (K : ℕ) (x y : ℕ) :
    initRegs2 K x y = fun r ↦ if r.val = 0 then x else if r.val = 1 then y else 0 := rfl

lemma initRegs2_apply (K : ℕ) (x y : ℕ) (r : Fin K) :
    initRegs2 K x y r = if r.val = 0 then x else if r.val = 1 then y else 0 := rfl

@[simp, grind =] lemma initRegs2_zero {K : ℕ} [NeZero K] (x y : ℕ) :
    initRegs2 K x y 0 = x := rfl

@[simp, grind =] lemma initRegs2_one {K : ℕ} (x y : ℕ) :
    initRegs2 (K + 2) x y 1 = y := rfl

@[simp, grind =] lemma initRegs2_of_ge_two {K : ℕ} (x y : ℕ) {r : Fin K} (hr : 2 ≤ r.val) :
    initRegs2 K x y r = 0 := by
  have h0 : r.val ≠ 0 := by omega
  have h1 : r.val ≠ 1 := by omega
  simp [initRegs2, h0, h1]

end TwoInputInitRegs

namespace RegProg

section CleanClosureHelpers

/-- Embeds a `K`-register clean subroutine into a `(F + S)`-register frame (with `K ≤ S`),
mapping register `0` to `Fin.castAdd S slot` and every auxiliary register `i ≠ 0` into the
dedicated scratch bank `Fin.natAdd F _`. -/
private def shiftAt (F S : ℕ) (slot : Fin F) {K : ℕ} (hK : K ≤ S) (i : Fin K) : Fin (F + S) :=
  if i.val = 0 then Fin.castAdd S slot
  else Fin.natAdd F ⟨i.val, lt_of_lt_of_le i.isLt hK⟩

private lemma shiftAt_zero {F S K : ℕ} [NeZero K] (slot : Fin F) (hK : K ≤ S) :
    shiftAt F S slot hK 0 = Fin.castAdd S slot := by
  simp [shiftAt]

private lemma shiftAt_of_ne_zero {F S K : ℕ} [NeZero K] (slot : Fin F) (hK : K ≤ S)
    {i : Fin K} (hi : i ≠ 0) :
    shiftAt F S slot hK i = Fin.natAdd F ⟨i.val, lt_of_lt_of_le i.isLt hK⟩ := by
  have hv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  simp [shiftAt, hv]

private lemma shiftAt_injective {F S K : ℕ} (slot : Fin F) (hK : K ≤ S) :
    Function.Injective (shiftAt F S slot hK) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · simp only [shiftAt, hi, hj, ↓reduceIte, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  · simp only [shiftAt, hi, hj, ↓reduceIte, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  · simp only [shiftAt, hi, hj, ↓reduceIte, Fin.val_natAdd, Nat.add_left_cancel_iff] at hv
    exact Fin.ext hv

private lemma shiftAt_aux_zero {F S K : ℕ} [NeZero K] (slot : Fin F) (hK : K ≤ S)
    {regs : Fin (F + S) → ℕ} (hS : ∀ j : Fin S, regs (Fin.natAdd F j) = 0) :
    ∀ i : Fin K, i ≠ 0 → regs (shiftAt F S slot hK i) = 0 := fun i hi ↦ by
  rw [shiftAt_of_ne_zero slot hK hi]; exact hS _

private lemma eq_initRegs_add {F S : ℕ} [NeZero F] (y : ℕ) {regs : Fin (F + S) → ℕ}
    (hF : ∀ r : Fin F, regs (Fin.castAdd S r) = if r.val = 0 then y else 0)
    (hS : ∀ j : Fin S, regs (Fin.natAdd F j) = 0) :
    regs = initRegs (F + S) y := by
  ext t
  refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) t
  · simpa [initRegs_apply] using hF r
  · have hpos : F + j.val ≠ 0 := by have := Nat.pos_of_ne_zero (NeZero.ne F); omega
    rw [hS j, initRegs_apply, Fin.val_natAdd, ite_eq_right hpos]

private lemma castAdd_ne_natAdd {F S : ℕ} (r : Fin F) (j : Fin S) :
    Fin.castAdd S r ≠ Fin.natAdd F j := fun h ↦ by
  have hv := congrArg Fin.val h; simp at hv; omega

private lemma mem_pair_seq_iff (p q : Part ℕ) (y : ℕ) :
    y ∈ (Nat.pair <$> p <*> q) ↔ ∃ a ∈ p, ∃ b ∈ q, Nat.pair a b = y := by
  change y ∈ Part.bind (Part.map Nat.pair p) (fun h ↦ Part.map h q) ↔ _
  rw [Part.mem_bind_iff]
  constructor
  · rintro ⟨h, hh, hy⟩
    obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff _).mp hh
    obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hy
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Nat.pair a, Part.mem_map Nat.pair ha, Part.mem_map (Nat.pair a) hb⟩

end CleanClosureHelpers

section CleanPair

/-- Clean Cantor pairing: if `pf` cleanly computes `f` and `pg` cleanly computes `g`, then there is
a clean register program computing `fun n ↦ Nat.pair <$> f n <*> g n`. -/
theorem ComputesClean.pair {Kf Kg : ℕ} [NeZero Kf] [NeZero Kg]
    {pf : RegProg Kf} {pg : RegProg Kg} {f g : ℕ →. ℕ}
    (hf : pf.ComputesClean f) (hg : pg.ComputesClean g) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K),
      p.ComputesClean (fun n ↦ Nat.pair <$> f n <*> g n) := by
  let S := max Kf Kg
  let r0 : Fin (6 + S) := Fin.castAdd S 0
  let r1 : Fin (6 + S) := Fin.castAdd S 1
  let r2 : Fin (6 + S) := Fin.castAdd S 2
  let r3 : Fin (6 + S) := Fin.castAdd S 3
  let r4 : Fin (6 + S) := Fin.castAdd S 4
  let r5 : Fin (6 + S) := Fin.castAdd S 5
  let φf := shiftAt 6 S (1 : Fin 6) (le_max_left Kf Kg)
  let φg := shiftAt 6 S (2 : Fin 6) (le_max_right Kf Kg)
  let prog : RegProg (6 + S) :=
    seqList [copyReg r0 r1 r3, copyReg r0 r2 r3, pf.lift φf, pg.lift φg,
      natPairReg r1 r2 r0 r3 r4 r5, zeroReg r1, zeroReg r2]
  have hNe : NeZero (6 + S) := ⟨by omega⟩
  refine ⟨6 + S, hNe, prog, fun x regs' ↦ ?_⟩
  have hnd013 : [r0, r1, r3].Nodup := by simp [r0, r1, r3, Fin.ext_iff]
  have hnd023 : [r0, r2, r3].Nodup := by simp [r0, r2, r3, Fin.ext_iff]
  have hndPair : [r1, r2, r0, r3, r4, r5].Nodup := by
    simp [r0, r1, r2, r3, r4, r5, Fin.ext_iff]
  have h1 := eval_copyReg hnd013 (initRegs (6 + S) x)
  let m1 := Function.update (Function.update (initRegs (6 + S) x) r1 (initRegs (6 + S) x r0)) r3 0
  have h2 := eval_copyReg hnd023 m1
  let m2 := Function.update (Function.update m1 r2 (m1 r0)) r3 0
  have hm2_1 : m2 r1 = x := by simp [m2, m1, r0, r1, r2, r3, Fin.ext_iff, initRegs_apply]
  have hm2_2 : m2 r2 = x := by simp [m2, m1, r0, r1, r2, r3, Fin.ext_iff, initRegs_apply]
  have hm2_S : ∀ j : Fin S, m2 (Fin.natAdd 6 j) = 0 := fun j ↦ by
    dsimp only [m2, m1]
    rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
      Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
      Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
      Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
      initRegs_apply, Fin.val_natAdd, ite_eq_right (by omega)]
  change (seqList [copyReg r0 r1 r3, copyReg r0 r2 r3, pf.lift φf, pg.lift φg,
    natPairReg r1 r2 r0 r3 r4 r5, zeroReg r1, zeroReg r2]).Eval (initRegs (6 + S) x) regs' ↔ _
  simp only [seqList_cons, seqList_nil]
  rw [eval_seq_iff_of_left h1, eval_seq_iff_of_left h2]
  change (RegProg.seq (pf.lift φf) _).Eval m2 regs' ↔ _
  rw [hf.eval_seq_lift_iff (shiftAt_injective _ _) (shiftAt_aux_zero _ _ hm2_S),
    shiftAt_zero, hm2_1]
  have hstep : ∀ a : ℕ,
      (RegProg.seq (pg.lift φg)
        (RegProg.seq (natPairReg r1 r2 r0 r3 r4 r5)
          (RegProg.seq (zeroReg r1) (RegProg.seq (zeroReg r2) .skip)))).Eval
        (Function.update m2 r1 a) regs' ↔
      ∃ b ∈ g x, regs' = initRegs (6 + S) (Nat.pair a b) := by
    intro a
    let m3 := Function.update m2 r1 a
    have hm3_S : ∀ j : Fin S, m3 (Fin.natAdd 6 j) = 0 := fun j ↦ by
      dsimp only [m3]
      rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm, hm2_S j]
    have hm3_2 : m3 r2 = x := by
      dsimp only [m3]
      rw [Function.update_of_ne (by simp [r1, r2, Fin.ext_iff]), hm2_2]
    change (RegProg.seq (pg.lift φg) _).Eval m3 regs' ↔ _
    rw [hg.eval_seq_lift_iff (shiftAt_injective _ _) (shiftAt_aux_zero _ _ hm3_S),
      shiftAt_zero, hm3_2]
    refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
    let m4 := Function.update m3 r2 b
    obtain ⟨m5, hp5, hm5_0, hm5_3, hm5_4, hm5_5, hfr5⟩ := eval_natPairReg hndPair m4
    have h6 := eval_zeroReg r1 m5
    let m6 := Function.update m5 r1 0
    have h7 := eval_zeroReg r2 m6
    rw [eval_seq_iff_of_left hp5, eval_seq_iff_of_left h6, eval_seq_iff_of_left h7, eval_skip_iff]
    have hfin : Function.update m6 r2 0 = initRegs (6 + S) (Nat.pair a b) := by
      refine eq_initRegs_add (Nat.pair a b) (fun r ↦ ?_) (fun j ↦ ?_)
      · cases r with
        | mk v hv =>
          match v with
          | 0 =>
            have hm4_1 : m4 r1 = a := by simp [m4, m3, r1, r2, Fin.ext_iff]
            have hm4_2 : m4 r2 = b := Function.update_self _ _ _
            simpa [m6, r0, r1, r2, Fin.ext_iff, hm4_1, hm4_2] using hm5_0
          | 1 => simp [m6, r1, r2, Fin.ext_iff]
          | 2 => simp [r2]
          | 3 => simpa [m6, r1, r2, r3, Fin.ext_iff] using hm5_3
          | 4 => simpa [m6, r1, r2, r4, Fin.ext_iff] using hm5_4
          | 5 => simpa [m6, r1, r2, r5, Fin.ext_iff] using hm5_5
          | _ + 6 => omega
      · dsimp only [m6]
        rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
          Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
          hfr5 _ (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm
            (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm]
        dsimp only [m4]
        rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm, hm3_S j]
    rw [hfin, eq_comm]
  constructor
  · rintro ⟨a, ha, hev⟩
    obtain ⟨b, hb, rfl⟩ := (hstep a).mp hev
    exact ⟨Nat.pair a b, (mem_pair_seq_iff (f x) (g x) _).mpr ⟨a, ha, b, hb, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_pair_seq_iff (f x) (g x) y).mp hy
    exact ⟨a, ha, (hstep a).mpr ⟨b, hb, rfl⟩⟩

end CleanPair

section CleanPrec

/-- Tail-recursive form of partial primitive recursion starting at step `y` with accumulator `v`
and `rem` remaining iterations. -/
private def tailRec (g : ℕ →. ℕ) (a : ℕ) : ℕ → ℕ → ℕ → Part ℕ
  | 0, _, v => Part.some v
  | rem + 1, y, v => Part.bind (g (Nat.pair a (Nat.pair y v))) (tailRec g a rem (y + 1))

private lemma tailRec_succ_right (g : ℕ →. ℕ) (a : ℕ) :
    ∀ (n y v : ℕ),
      tailRec g a (n + 1) y v =
        Part.bind (tailRec g a n y v) (fun i ↦ g (Nat.pair a (Nat.pair (y + n) i)))
  | 0, y, v => by simp [tailRec]
  | n + 1, y, v => by
    ext z
    change z ∈ Part.bind (g (Nat.pair a (Nat.pair y v))) (tailRec g a (n + 1) (y + 1)) ↔
      z ∈ Part.bind (Part.bind (g (Nat.pair a (Nat.pair y v))) (tailRec g a n (y + 1)))
        (fun i ↦ g (Nat.pair a (Nat.pair (y + (n + 1)) i)))
    simp only [Part.mem_bind_iff]
    constructor
    · rintro ⟨w, hw, hz⟩
      rw [tailRec_succ_right g a n (y + 1) w, Part.mem_bind_iff] at hz
      obtain ⟨i, hi, hzi⟩ := hz
      exact ⟨i, ⟨w, hw, hi⟩, by rwa [show y + (n + 1) = y + 1 + n by omega]⟩
    · rintro ⟨i, ⟨w, hw, hi⟩, hz⟩
      refine ⟨w, hw, ?_⟩
      rw [tailRec_succ_right g a n (y + 1) w, Part.mem_bind_iff]
      exact ⟨i, hi, by rwa [show y + 1 + n = y + (n + 1) by omega]⟩

private lemma bind_tailRec_eq_natRec (f g : ℕ →. ℕ) (a : ℕ) :
    ∀ n : ℕ,
      Part.bind (f a) (tailRec g a n 0) =
        Nat.rec (motive := fun _ ↦ Part ℕ) (f a)
          (fun y IH ↦ do let i ← IH; g (Nat.pair a (Nat.pair y i))) n
  | 0 => by simp [tailRec]
  | n + 1 => by
    have ih := bind_tailRec_eq_natRec f g a n
    ext z
    change z ∈ Part.bind (f a) (tailRec g a (n + 1) 0) ↔
      z ∈ Part.bind (Nat.rec (motive := fun _ ↦ Part ℕ) (f a)
        (fun y IH ↦ do let i ← IH; g (Nat.pair a (Nat.pair y i))) n)
        (fun i ↦ g (Nat.pair a (Nat.pair n i)))
    rw [← ih]
    simp only [Part.mem_bind_iff]
    constructor
    · rintro ⟨v, hv, hz⟩
      rw [tailRec_succ_right g a n 0 v, Nat.zero_add, Part.mem_bind_iff] at hz
      obtain ⟨i, hi, hzi⟩ := hz
      exact ⟨i, ⟨v, hv, hi⟩, hzi⟩
    · rintro ⟨i, ⟨v, hv, hvi⟩, hzi⟩
      refine ⟨v, hv, ?_⟩
      rw [tailRec_succ_right g a n 0 v, Nat.zero_add, Part.mem_bind_iff]
      exact ⟨i, hvi, hzi⟩

/-- Canonical register state during the primitive-recursion loop in `Fin (8 + S)`:
`r0 = v`, `r1 = a`, `r2 = rem`, `r3 = y`, and all other registers `0`. -/
private def precState (S : ℕ) (a rem y v : ℕ) : Fin (8 + S) → ℕ :=
  fun r ↦
    if r.val = 0 then v else if r.val = 1 then a
    else if r.val = 2 then rem else if r.val = 3 then y else 0

private lemma precState_natAdd (S a rem y v : ℕ) (j : Fin S) :
    precState S a rem y v (Fin.natAdd 8 j) = 0 := by
  simp only [precState, Fin.val_natAdd]; split_ifs <;> omega

private lemma precState_eq_of_regs {S : ℕ} {a rem y v : ℕ} {regs : Fin (8 + S) → ℕ}
    (h0 : regs (Fin.castAdd S 0) = v) (h1 : regs (Fin.castAdd S 1) = a)
    (h2 : regs (Fin.castAdd S 2) = rem) (h3 : regs (Fin.castAdd S 3) = y)
    (h4 : regs (Fin.castAdd S 4) = 0) (h5 : regs (Fin.castAdd S 5) = 0)
    (h6 : regs (Fin.castAdd S 6) = 0) (h7 : regs (Fin.castAdd S 7) = 0)
    (hS : ∀ j : Fin S, regs (Fin.natAdd 8 j) = 0) :
    regs = precState S a rem y v := by
  ext t
  refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) t
  · cases r with
    | mk k hk =>
      match k with
      | 0 => simpa [precState] using h0 | 1 => simpa [precState] using h1
      | 2 => simpa [precState] using h2 | 3 => simpa [precState] using h3
      | 4 => simpa [precState] using h4 | 5 => simpa [precState] using h5
      | 6 => simpa [precState] using h6 | 7 => simpa [precState] using h7
      | _ + 8 => omega
  · rw [hS j, precState_natAdd]

/-- Clean primitive recursion: if `pf` cleanly computes `f` and `pg` cleanly computes `g`, then
there is a clean register program computing the partial primitive recursion of `f` and `g`. -/
theorem ComputesClean.prec {Kf Kg : ℕ} [NeZero Kf] [NeZero Kg]
    {pf : RegProg Kf} {pg : RegProg Kg} {f g : ℕ →. ℕ}
    (hf : pf.ComputesClean f) (hg : pg.ComputesClean g) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K),
      p.ComputesClean (Nat.unpaired fun a n ↦
        n.rec (f a) fun y IH ↦ do let i ← IH; g (Nat.pair a (Nat.pair y i))) := by
  let S := max Kf Kg
  let r0 : Fin (8 + S) := Fin.castAdd S 0
  let r1 : Fin (8 + S) := Fin.castAdd S 1
  let r2 : Fin (8 + S) := Fin.castAdd S 2
  let r3 : Fin (8 + S) := Fin.castAdd S 3
  let r4 : Fin (8 + S) := Fin.castAdd S 4
  let r5 : Fin (8 + S) := Fin.castAdd S 5
  let r6 : Fin (8 + S) := Fin.castAdd S 6
  let r7 : Fin (8 + S) := Fin.castAdd S 7
  let φf := shiftAt 8 S (0 : Fin 8) (le_max_left Kf Kg)
  let φg := shiftAt 8 S (0 : Fin 8) (le_max_right Kf Kg)
  let body : RegProg (8 + S) :=
    seqList [natPairReg r3 r0 r4 r5 r6 r7, natPairReg r1 r4 r0 r5 r6 r7,
      zeroReg r4, pg.lift φg, .inc r3]
  let prog : RegProg (8 + S) :=
    seqList [natUnpairReg r0 r1 r2 r4 r5 r6 r7, copyReg r1 r0 r4, pf.lift φf,
      .whileDec r2 body, zeroReg r1, zeroReg r3]
  have hNe : NeZero (8 + S) := ⟨by omega⟩
  have hndUnp : [r0, r1, r2, r4, r5, r6, r7].Nodup := by
    simp [r0, r1, r2, r4, r5, r6, r7, Fin.ext_iff]
  have hndCp : [r1, r0, r4].Nodup := by simp [r0, r1, r4, Fin.ext_iff]
  have hndP1 : [r3, r0, r4, r5, r6, r7].Nodup := by
    simp [r0, r3, r4, r5, r6, r7, Fin.ext_iff]
  have hndP2 : [r1, r4, r0, r5, r6, r7].Nodup := by
    simp [r0, r1, r4, r5, r6, r7, Fin.ext_iff]
  have hbody : ∀ a rem y v regs',
      body.Eval (precState S a rem y v) regs' ↔
        ∃ v' ∈ g (Nat.pair a (Nat.pair y v)), regs' = precState S a rem (y + 1) v' := by
    intro a rem y v regs'
    let st := precState S a rem y v
    obtain ⟨m1, hp1, hm1_4, _, _, _, hfr1⟩ := eval_natPairReg hndP1 st
    obtain ⟨m2, hp2, hm2_0, hm2_5, hm2_6, hm2_7, hfr2⟩ := eval_natPairReg hndP2 m1
    have h3 := eval_zeroReg r4 m2
    let m3 := Function.update m2 r4 0
    have hm1_1 : m1 r1 = a := by
      rw [hfr1 r1 (by simp [r1, r4, Fin.ext_iff]) (by simp [r1, r5, Fin.ext_iff])
        (by simp [r1, r6, Fin.ext_iff]) (by simp [r1, r7, Fin.ext_iff])]
      simp [st, precState, r1]
    have hm1_2 : m1 r2 = rem := by
      rw [hfr1 r2 (by simp [r2, r4, Fin.ext_iff]) (by simp [r2, r5, Fin.ext_iff])
        (by simp [r2, r6, Fin.ext_iff]) (by simp [r2, r7, Fin.ext_iff])]
      simp [st, precState, r2]
    have hm1_3 : m1 r3 = y := by
      rw [hfr1 r3 (by simp [r3, r4, Fin.ext_iff]) (by simp [r3, r5, Fin.ext_iff])
        (by simp [r3, r6, Fin.ext_iff]) (by simp [r3, r7, Fin.ext_iff])]
      simp [st, precState, r3]
    have hm1_4' : m1 r4 = Nat.pair y v := by simpa [st, precState, r0, r3] using hm1_4
    have hm3_0 : m3 r0 = Nat.pair a (Nat.pair y v) := by
      dsimp only [m3]
      rw [Function.update_of_ne (by simp [r0, r4, Fin.ext_iff]), hm2_0, hm1_1, hm1_4']
    have hm3_S : ∀ j : Fin S, m3 (Fin.natAdd 8 j) = 0 := fun j ↦ by
      dsimp only [m3]
      rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
        hfr2 _ (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm
          (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm,
        hfr1 _ (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm
          (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm]
      exact precState_natAdd S a rem y v j
    change (seqList [natPairReg r3 r0 r4 r5 r6 r7, natPairReg r1 r4 r0 r5 r6 r7,
      zeroReg r4, pg.lift φg, .inc r3]).Eval st regs' ↔ _
    simp only [seqList_cons, seqList_nil]
    rw [eval_seq_iff_of_left hp1, eval_seq_iff_of_left hp2, eval_seq_iff_of_left h3]
    change (RegProg.seq (pg.lift φg) _).Eval m3 regs' ↔ _
    rw [hg.eval_seq_lift_iff (shiftAt_injective _ _) (shiftAt_aux_zero _ _ hm3_S),
      shiftAt_zero, hm3_0]
    refine exists_congr fun v' ↦ and_congr_right fun _ ↦ ?_
    let m4 := Function.update m3 r0 v'
    rw [eval_seq_iff_of_left (Eval.inc r3 m4), eval_skip_iff]
    have hfin : Function.update m4 r3 (m4 r3 + 1) = precState S a rem (y + 1) v' := by
      refine precState_eq_of_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun j ↦ ?_
      · simp [m4, r0, r3, Fin.ext_iff]
      · dsimp only [m4, m3]
        rw [Function.update_of_ne (by simp [r3, Fin.ext_iff]),
          Function.update_of_ne (by simp [r0, Fin.ext_iff]),
          Function.update_of_ne (by simp [r4, Fin.ext_iff]),
          hfr2 r1 (by simp [r1, r0, Fin.ext_iff]) (by simp [r1, r5, Fin.ext_iff])
            (by simp [r1, r6, Fin.ext_iff]) (by simp [r1, r7, Fin.ext_iff]), hm1_1]
      · dsimp only [m4, m3]
        rw [Function.update_of_ne (by simp [r3, Fin.ext_iff]),
          Function.update_of_ne (by simp [r0, Fin.ext_iff]),
          Function.update_of_ne (by simp [r4, Fin.ext_iff]),
          hfr2 r2 (by simp [r2, r0, Fin.ext_iff]) (by simp [r2, r5, Fin.ext_iff])
            (by simp [r2, r6, Fin.ext_iff]) (by simp [r2, r7, Fin.ext_iff]), hm1_2]
      · dsimp only [m4, m3]
        rw [Function.update_self, Function.update_of_ne (by simp [r3, r0, Fin.ext_iff]),
          Function.update_of_ne (by simp [r3, r4, Fin.ext_iff]),
          hfr2 r3 (by simp [r3, r0, Fin.ext_iff]) (by simp [r3, r5, Fin.ext_iff])
            (by simp [r3, r6, Fin.ext_iff]) (by simp [r3, r7, Fin.ext_iff]), hm1_3]
      · simp [m4, m3, r0, r3, r4, Fin.ext_iff]
      · simp [m4, m3, r0, r3, r4, r5, Fin.ext_iff, hm2_5]
      · simp [m4, m3, r0, r3, r4, r6, Fin.ext_iff, hm2_6]
      · simp [m4, m3, r0, r3, r4, r7, Fin.ext_iff, hm2_7]
      · dsimp only [m4]
        rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
          Function.update_of_ne (castAdd_ne_natAdd _ _).symm, hm3_S j]
    rw [hfin, eq_comm]
  have hloop : ∀ a rem y v regs',
      (RegProg.whileDec r2 body).Eval (precState S a rem y v) regs' ↔
        ∃ z ∈ tailRec g a rem y v, regs' = precState S a 0 (y + rem) z := by
    intro a rem
    induction rem with
    | zero =>
      intro y v regs'
      rw [eval_whileDec_iff]
      have hz : precState S a 0 y v r2 = 0 := by simp [precState, r2]
      simp [hz, tailRec, eq_comm]
    | succ rem ih =>
      intro y v regs'
      rw [eval_whileDec_iff]
      have hpos : precState S a (rem + 1) y v r2 = rem + 1 := by simp [precState, r2]
      have hupd : Function.update (precState S a (rem + 1) y v) r2 rem =
          precState S a rem y v := by
        refine precState_eq_of_regs ?_ ?_ (by simp [r2]) ?_ ?_ ?_ ?_ ?_
          (fun j ↦ by rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm, precState_natAdd])
        all_goals simp [precState, r2, Fin.ext_iff]
      simp only [hpos, Nat.succ_ne_zero, false_and, false_or, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨_, mid, rfl, hb, hrest⟩
        rw [hupd] at hb
        obtain ⟨v', hv', rfl⟩ := (hbody a rem y v mid).mp hb
        obtain ⟨z, hz, rfl⟩ := (ih (y + 1) v' regs').mp hrest
        refine ⟨z, Part.mem_bind_iff.mpr ⟨v', hv', hz⟩, ?_⟩
        rw [show y + 1 + rem = y + (rem + 1) by omega]
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨v', hv', hz'⟩ := Part.mem_bind_iff.mp hz
        refine ⟨rem, precState S a rem (y + 1) v', rfl, ?_, ?_⟩
        · rw [hupd]; exact (hbody a rem y v _).mpr ⟨v', hv', rfl⟩
        · rw [show y + (rem + 1) = y + 1 + rem by omega]
          exact (ih (y + 1) v' _).mpr ⟨z, hz', rfl⟩
  refine ⟨8 + S, hNe, prog, fun x regs' ↦ ?_⟩
  let a := x.unpair.1
  let n := x.unpair.2
  obtain ⟨m1, hu1, hm1_1, hm1_2, _, hm1_5, hm1_6, hm1_7, hfr1⟩ :=
    eval_natUnpairReg hndUnp (initRegs (8 + S) x)
  have hcp := eval_copyReg hndCp m1
  have hm2_eq : Function.update (Function.update m1 r0 (m1 r1)) r4 0 = precState S a n 0 a := by
    refine precState_eq_of_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun j ↦ ?_
    · rw [Function.update_of_ne (by simp [r4, Fin.ext_iff]), Function.update_self]
      simpa [a, r0, initRegs_apply] using hm1_1
    · rw [Function.update_of_ne (by simp [r4, Fin.ext_iff]),
        Function.update_of_ne (by simp [r0, Fin.ext_iff])]
      simpa [a, r0, initRegs_apply] using hm1_1
    · rw [Function.update_of_ne (by simp [r4, Fin.ext_iff]),
        Function.update_of_ne (by simp [r0, Fin.ext_iff])]
      simpa [n, r0, initRegs_apply] using hm1_2
    · rw [Function.update_of_ne (by simp [r4, Fin.ext_iff]),
        Function.update_of_ne (by simp [r0, Fin.ext_iff]),
        hfr1 r3 (by simp [r3, r1, Fin.ext_iff]) (by simp [r3, r2, Fin.ext_iff])
          (by simp [r3, r4, Fin.ext_iff]) (by simp [r3, r5, Fin.ext_iff])
          (by simp [r3, r6, Fin.ext_iff]) (by simp [r3, r7, Fin.ext_iff])]
      simp [r3, initRegs_apply]
    · simp [r4]
    · simpa [r0, r4, r5, Fin.ext_iff] using hm1_5
    · simpa [r0, r4, r6, Fin.ext_iff] using hm1_6
    · simpa [r0, r4, r7, Fin.ext_iff] using hm1_7
    · rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
        Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
        hfr1 _ (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm
          (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm
          (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm]
      simp [initRegs_apply]
  have hclr_eq : ∀ z : ℕ,
      Function.update (Function.update (precState S a 0 (0 + n) z) r1 0) r3 0 =
        initRegs (8 + S) z := fun z ↦ by
    refine eq_initRegs_add z (fun r ↦ ?_) (fun j ↦ ?_)
    · cases r with
      | mk k hk =>
        match k with
        | 1 => simp [r1, r3, Fin.ext_iff]
        | 3 => simp [r3]
        | 0 | 2 | 4 | 5 | 6 | 7 => simp [precState, r1, r3, Fin.ext_iff]
        | _ + 8 => omega
    · rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
        Function.update_of_ne (castAdd_ne_natAdd _ _).symm, precState_natAdd]
  change (seqList [natUnpairReg r0 r1 r2 r4 r5 r6 r7, copyReg r1 r0 r4, pf.lift φf,
    .whileDec r2 body, zeroReg r1, zeroReg r3]).Eval (initRegs (8 + S) x) regs' ↔ _
  simp only [seqList_cons, seqList_nil]
  rw [eval_seq_iff_of_left hu1, eval_seq_iff_of_left hcp, hm2_eq]
  rw [hf.eval_seq_lift_iff (shiftAt_injective _ _)
    (shiftAt_aux_zero _ _ (precState_natAdd S a n 0 a)), shiftAt_zero]
  have hst0 : precState S a n 0 a r0 = a := by simp [precState, r0]
  rw [hst0]
  have htail : ∀ v₀ : ℕ,
      (RegProg.seq (.whileDec r2 body)
        (RegProg.seq (zeroReg r1) (RegProg.seq (zeroReg r3) .skip))).Eval
        (Function.update (precState S a n 0 a) r0 v₀) regs' ↔
      ∃ z ∈ tailRec g a n 0 v₀, regs' = initRegs (8 + S) z := by
    intro v₀
    have hupd0 : Function.update (precState S a n 0 a) r0 v₀ = precState S a n 0 v₀ := by
      refine precState_eq_of_regs (by simp [r0]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (fun j ↦ by rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm, precState_natAdd])
      all_goals simp [precState, r0, Fin.ext_iff]
    rw [hupd0, eval_seq_iff]
    constructor
    · rintro ⟨mid, hwl, hclr⟩
      obtain ⟨z, hz, rfl⟩ := (hloop a n 0 v₀ mid).mp hwl
      have hclr1 := eval_zeroReg r1 (precState S a 0 (0 + n) z)
      have hclr2 := eval_zeroReg r3 (Function.update (precState S a 0 (0 + n) z) r1 0)
      rw [eval_seq_iff_of_left hclr1, eval_seq_iff_of_left hclr2, eval_skip_iff] at hclr
      exact ⟨z, hz, hclr.trans (hclr_eq z)⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨precState S a 0 (0 + n) z, (hloop a n 0 v₀ _).mpr ⟨z, hz, rfl⟩, ?_⟩
      have hclr1 := eval_zeroReg r1 (precState S a 0 (0 + n) z)
      have hclr2 := eval_zeroReg r3 (Function.update (precState S a 0 (0 + n) z) r1 0)
      rw [eval_seq_iff_of_left hclr1, eval_seq_iff_of_left hclr2, eval_skip_iff]
      exact (hclr_eq z).symm
  rw [Nat.unpaired, ← bind_tailRec_eq_natRec f g a n]
  constructor
  · rintro ⟨v₀, hv₀, hev⟩
    obtain ⟨z, hz, rfl⟩ := (htail v₀).mp hev
    exact ⟨z, Part.mem_bind_iff.mpr ⟨v₀, hv₀, hz⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨v₀, hv₀, hzv⟩ := Part.mem_bind_iff.mp hz
    exact ⟨v₀, hv₀, (htail v₀).mpr ⟨z, hzv, rfl⟩⟩

end CleanPrec

section CleanRfind

/-- Canonical register state during the unbounded-minimization loop in `Fin (7 + S)`:
`r0 = a`, `r1 = n`, `r2 = flag`, and all other registers `0`. -/
private def rfindState (S : ℕ) (a n flag : ℕ) : Fin (7 + S) → ℕ :=
  fun r ↦ if r.val = 0 then a else if r.val = 1 then n else if r.val = 2 then flag else 0

private lemma rfindState_natAdd (S a n flag : ℕ) (j : Fin S) :
    rfindState S a n flag (Fin.natAdd 7 j) = 0 := by
  simp only [rfindState, Fin.val_natAdd]; split_ifs <;> omega

private lemma rfindState_eq_of_regs {S : ℕ} {a n flag : ℕ} {regs : Fin (7 + S) → ℕ}
    (h0 : regs (Fin.castAdd S 0) = a) (h1 : regs (Fin.castAdd S 1) = n)
    (h2 : regs (Fin.castAdd S 2) = flag) (h3 : regs (Fin.castAdd S 3) = 0)
    (h4 : regs (Fin.castAdd S 4) = 0) (h5 : regs (Fin.castAdd S 5) = 0)
    (h6 : regs (Fin.castAdd S 6) = 0)
    (hS : ∀ j : Fin S, regs (Fin.natAdd 7 j) = 0) :
    regs = rfindState S a n flag := by
  ext t
  refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) t
  · cases r with
    | mk k hk =>
      match k with
      | 0 => simpa [rfindState] using h0 | 1 => simpa [rfindState] using h1
      | 2 => simpa [rfindState] using h2 | 3 => simpa [rfindState] using h3
      | 4 => simpa [rfindState] using h4 | 5 => simpa [rfindState] using h5
      | 6 => simpa [rfindState] using h6 | _ + 7 => omega
  · rw [hS j, rfindState_natAdd]

private lemma mem_rfind_zero_iff (f : ℕ →. ℕ) (a k : ℕ) :
    k ∈ Nat.rfind (fun n ↦ (fun m ↦ decide (m = 0)) <$> f (Nat.pair a n)) ↔
      0 ∈ f (Nat.pair a k) ∧ ∀ j < k, ∃ m : ℕ, m ≠ 0 ∧ m ∈ f (Nat.pair a j) := by
  rw [Nat.mem_rfind (p := fun n ↦ (fun m ↦ decide (m = 0)) <$> f (Nat.pair a n))]
  constructor
  · rintro ⟨hk, hlt⟩
    rw [Part.map_eq_map, Part.mem_map_iff] at hk
    obtain ⟨m, hm, hdec⟩ := hk
    have hm0 : m = 0 := of_decide_eq_true hdec
    refine ⟨hm0 ▸ hm, fun j hj ↦ ?_⟩
    have hfj := hlt hj
    rw [Part.map_eq_map, Part.mem_map_iff] at hfj
    obtain ⟨m', hm', hdec'⟩ := hfj
    exact ⟨m', of_decide_eq_false hdec', hm'⟩
  · rintro ⟨hk, hlt⟩
    refine ⟨?_, fun {j} hj ↦ ?_⟩
    · rw [Part.map_eq_map, Part.mem_map_iff]; exact ⟨0, hk, by decide⟩
    · obtain ⟨m, hmne, hm⟩ := hlt j hj
      rw [Part.map_eq_map, Part.mem_map_iff]; exact ⟨m, hm, decide_eq_false hmne⟩

/-- Clean unbounded minimization: if `pf` cleanly computes `f`, then there is a clean register
program computing `fun a ↦ Nat.rfind fun n ↦ (fun m ↦ m = 0) <$> f (Nat.pair a n)`. -/
theorem ComputesClean.rfind {Kf : ℕ} [NeZero Kf] {pf : RegProg Kf} {f : ℕ →. ℕ}
    (hf : pf.ComputesClean f) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K),
      p.ComputesClean (fun a ↦ Nat.rfind fun n ↦ (fun m ↦ m = 0) <$> f (Nat.pair a n)) := by
  let r0 : Fin (7 + Kf) := Fin.castAdd Kf 0
  let r1 : Fin (7 + Kf) := Fin.castAdd Kf 1
  let r2 : Fin (7 + Kf) := Fin.castAdd Kf 2
  let r3 : Fin (7 + Kf) := Fin.castAdd Kf 3
  let r4 : Fin (7 + Kf) := Fin.castAdd Kf 4
  let r5 : Fin (7 + Kf) := Fin.castAdd Kf 5
  let r6 : Fin (7 + Kf) := Fin.castAdd Kf 6
  let φ := shiftAt 7 Kf (3 : Fin 7) le_rfl
  let body : RegProg (7 + Kf) :=
    seqList [natPairReg r0 r1 r3 r4 r5 r6, pf.lift φ,
      .dec r3 (seqList [zeroReg r3, .inc r1, .inc r2]) .skip]
  let prog : RegProg (7 + Kf) := seqList [.inc r2, .whileDec r2 body, moveReg r1 r0]
  have hNe : NeZero (7 + Kf) := ⟨by omega⟩
  have hndPair : [r0, r1, r3, r4, r5, r6].Nodup := by
    simp [r0, r1, r3, r4, r5, r6, Fin.ext_iff]
  have hbody : ∀ a n regs',
      body.Eval (rfindState Kf a n 0) regs' ↔
        ∃ m ∈ f (Nat.pair a n),
          regs' = if m = 0 then rfindState Kf a n 0 else rfindState Kf a (n + 1) 1 := by
    intro a n regs'
    let st := rfindState Kf a n 0
    obtain ⟨m1, hp1, hm1_3, hm1_4, hm1_5, hm1_6, hfr1⟩ := eval_natPairReg hndPair st
    have hm1_0 : m1 r0 = a := by
      rw [hfr1 r0 (by simp [r0, r3, Fin.ext_iff]) (by simp [r0, r4, Fin.ext_iff])
        (by simp [r0, r5, Fin.ext_iff]) (by simp [r0, r6, Fin.ext_iff])]
      simp [st, rfindState, r0]
    have hm1_1 : m1 r1 = n := by
      rw [hfr1 r1 (by simp [r1, r3, Fin.ext_iff]) (by simp [r1, r4, Fin.ext_iff])
        (by simp [r1, r5, Fin.ext_iff]) (by simp [r1, r6, Fin.ext_iff])]
      simp [st, rfindState, r1]
    have hm1_2 : m1 r2 = 0 := by
      rw [hfr1 r2 (by simp [r2, r3, Fin.ext_iff]) (by simp [r2, r4, Fin.ext_iff])
        (by simp [r2, r5, Fin.ext_iff]) (by simp [r2, r6, Fin.ext_iff])]
      simp [st, rfindState, r2]
    have hm1_3' : m1 r3 = Nat.pair a n := by simpa [st, rfindState, r0, r1] using hm1_3
    have hm1_S : ∀ j : Fin Kf, m1 (Fin.natAdd 7 j) = 0 := fun j ↦ by
      rw [hfr1 _ (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm
        (castAdd_ne_natAdd _ _).symm (castAdd_ne_natAdd _ _).symm]
      exact rfindState_natAdd Kf a n 0 j
    change (seqList [natPairReg r0 r1 r3 r4 r5 r6, pf.lift φ,
      .dec r3 (seqList [zeroReg r3, .inc r1, .inc r2]) .skip]).Eval st regs' ↔ _
    simp only [seqList_cons, seqList_nil]
    rw [eval_seq_iff_of_left hp1]
    rw [hf.eval_seq_lift_iff (shiftAt_injective _ _) (shiftAt_aux_zero _ _ hm1_S),
      shiftAt_zero, hm1_3']
    refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
    let m2 := Function.update m1 r3 m
    cases m with
    | zero =>
      have hm2_eq : m2 = rfindState Kf a n 0 := by
        refine rfindState_eq_of_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun j ↦ ?_
        · simpa [m2, r0, r3, Fin.ext_iff] using hm1_0
        · simpa [m2, r1, r3, Fin.ext_iff] using hm1_1
        · simpa [m2, r2, r3, Fin.ext_iff] using hm1_2
        · simp [m2, r3]
        · simpa [m2, r3, r4, Fin.ext_iff] using hm1_4
        · simpa [m2, r3, r5, Fin.ext_iff] using hm1_5
        · simpa [m2, r3, r6, Fin.ext_iff] using hm1_6
        · dsimp only [m2]
          rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm, hm1_S j]
      have hdec : (RegProg.dec r3 (seqList [zeroReg r3, .inc r1, .inc r2]) .skip).Eval m2 m2 :=
        Eval.decZero _ (by simp [m2]) (Eval.skip _)
      change (RegProg.seq (RegProg.dec r3 (seqList [zeroReg r3, .inc r1, .inc r2]) .skip)
        .skip).Eval m2 regs' ↔ _
      rw [eval_seq_iff_of_left hdec, eval_skip_iff, hm2_eq]
      simp
    | succ m' =>
      let m3 := Function.update m2 r3 m'
      have hclr := eval_zeroReg r3 m3
      let m4 := Function.update m3 r3 0
      have hinc1 := Eval.inc r1 m4
      let m5 := Function.update m4 r1 (m4 r1 + 1)
      have hinc2 := Eval.inc r2 m5
      let m6 := Function.update m5 r2 (m5 r2 + 1)
      have hdec : (RegProg.dec r3 (seqList [zeroReg r3, .inc r1, .inc r2]) .skip).Eval m2 m6 :=
        Eval.decPos .skip (by simp [m2])
          (Eval.seq hclr (Eval.seq hinc1 (Eval.seq hinc2 (Eval.skip _))))
      have hm6_eq : m6 = rfindState Kf a (n + 1) 1 := by
        refine rfindState_eq_of_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun j ↦ ?_
        · simpa [m6, m5, m4, m3, m2, r0, r1, r2, r3, Fin.ext_iff] using hm1_0
        · simp [m6, m5, m4, m3, m2, r1, r2, r3, Fin.ext_iff, hm1_1]
        · simp [m6, m5, m4, m3, m2, r1, r2, r3, Fin.ext_iff, hm1_2]
        · simp [m6, m5, m4, r1, r2, r3, Fin.ext_iff]
        · simpa [m6, m5, m4, m3, m2, r1, r2, r3, r4, Fin.ext_iff] using hm1_4
        · simpa [m6, m5, m4, m3, m2, r1, r2, r3, r5, Fin.ext_iff] using hm1_5
        · simpa [m6, m5, m4, m3, m2, r1, r2, r3, r6, Fin.ext_iff] using hm1_6
        · dsimp only [m6, m5, m4, m3, m2]
          rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
            Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
            Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
            Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
            Function.update_of_ne (castAdd_ne_natAdd _ _).symm, hm1_S j]
      change (RegProg.seq (RegProg.dec r3 (seqList [zeroReg r3, .inc r1, .inc r2]) .skip)
        .skip).Eval m2 regs' ↔ _
      rw [eval_seq_iff_of_left hdec, eval_skip_iff, hm6_eq]
      simp [eq_comm]
  have hdec2 : ∀ a n, Function.update (rfindState Kf a n 1) r2 0 = rfindState Kf a n 0 := by
    intro a n
    refine rfindState_eq_of_regs ?_ ?_ (by simp [r2]) ?_ ?_ ?_ ?_
      (fun j ↦ by rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm, rfindState_natAdd])
    all_goals simp [rfindState, r2, Fin.ext_iff]
  have hloop_fwd : ∀ {q : RegProg (7 + Kf)} {st regs' : Fin (7 + Kf) → ℕ},
      q.Eval st regs' → q = .whileDec r2 body →
      ∀ a n, st = rfindState Kf a n 1 →
        ∃ k : ℕ, n ≤ k ∧ 0 ∈ f (Nat.pair a k) ∧
          (∀ j : ℕ, n ≤ j → j < k → ∃ m : ℕ, m ≠ 0 ∧ m ∈ f (Nat.pair a j)) ∧
          regs' = rfindState Kf a k 0 := by
    intro q st regs' hev
    induction hev with
    | skip _ | inc _ _ | decZero _ _ _ _ | decPos _ _ _ _ | seq _ _ _ _ =>
      intro hq; cases hq
    | whileZero _ hz =>
      intro hq a n hst; cases hq
      have h1 : rfindState Kf a n 1 r2 = 1 := by simp [rfindState, r2]
      rw [hst, h1] at hz; omega
    | whilePos hpos hb hrest _ ih_rest =>
      intro hq a n hst; cases hq; subst hst
      have h1 : rfindState Kf a n 1 r2 = 1 := by simp [rfindState, r2]
      rw [h1] at hpos; obtain rfl : 0 = _ := Nat.succ.inj hpos
      rw [hdec2 a n] at hb
      obtain ⟨m, hm, rfl⟩ := (hbody a n _).mp hb
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0, eval_whileDec_iff] at hrest
        have hz : rfindState Kf a n 0 r2 = 0 := by simp [rfindState, r2]
        simp only [hz, true_and, Nat.zero_ne_add_one, false_and, exists_false, or_false] at hrest
        exact ⟨n, le_rfl, hm0 ▸ hm, fun j h1 h2 ↦ by omega, hrest⟩
      · obtain ⟨k, hnk, hk0, hlt, hreg⟩ := ih_rest rfl a (n + 1) (ite_eq_right hm0)
        refine ⟨k, by omega, hk0, fun j hnj hjk ↦ ?_, hreg⟩
        rcases eq_or_lt_of_le hnj with rfl | hgt
        · exact ⟨m, hm0, hm⟩
        · exact hlt j hgt hjk
  have hloop_bwd : ∀ a d n k : ℕ, k - n = d → n ≤ k →
      0 ∈ f (Nat.pair a k) →
      (∀ j : ℕ, n ≤ j → j < k → ∃ m : ℕ, m ≠ 0 ∧ m ∈ f (Nat.pair a j)) →
      (RegProg.whileDec r2 body).Eval (rfindState Kf a n 1) (rfindState Kf a k 0) := by
    intro a d
    induction d with
    | zero =>
      intro n k hd hnk hk0 _
      obtain rfl : n = k := by omega
      have hpos : rfindState Kf a n 1 r2 = 0 + 1 := by simp [rfindState, r2]
      refine Eval.whilePos hpos ?_ (Eval.whileZero _ (by simp [rfindState, r2]))
      rw [hdec2 a n]; exact (hbody a n _).mpr ⟨0, hk0, by simp⟩
    | succ d ih =>
      intro n k hd hnk hk0 hlt
      obtain ⟨m, hm0, hm⟩ := hlt n le_rfl (by omega)
      have hpos : rfindState Kf a n 1 r2 = 0 + 1 := by simp [rfindState, r2]
      refine Eval.whilePos hpos ?_
        (ih (n + 1) k (by omega) (by omega) hk0 (fun j h1 h2 ↦ hlt j (by omega) h2))
      rw [hdec2 a n]; exact (hbody a n _).mpr ⟨m, hm, by simp [hm0]⟩
  refine ⟨7 + Kf, hNe, prog, fun a regs' ↦ ?_⟩
  have hinc2 := Eval.inc r2 (initRegs (7 + Kf) a)
  have hinit : Function.update (initRegs (7 + Kf) a) r2 (initRegs (7 + Kf) a r2 + 1) =
      rfindState Kf a 0 1 := by
    refine rfindState_eq_of_regs (by simp [r2, Fin.ext_iff, initRegs_apply]) ?_
      (by simp [r2, initRegs_apply]) ?_ ?_ ?_ ?_
      (fun j ↦ by rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm]; simp [initRegs_apply])
    all_goals simp [r2, Fin.ext_iff]
  have hmv : ∀ k : ℕ, (moveReg r1 r0).Eval (rfindState Kf a k 0) (initRegs (7 + Kf) k) := by
    intro k
    have h := eval_moveReg (by simp [r0, r1, Fin.ext_iff] : r1 ≠ r0) (rfindState Kf a k 0)
    have heq : Function.update (Function.update (rfindState Kf a k 0) r1 0) r0
        (rfindState Kf a k 0 r1) = initRegs (7 + Kf) k := by
      refine eq_initRegs_add k (fun r ↦ ?_) (fun j ↦ ?_)
      · cases r with
        | mk v hv =>
          match v with
          | 0 => simp [rfindState, r0, r1]
          | 1 => simp [r0, r1, Fin.ext_iff]
          | 2 | 3 | 4 | 5 | 6 => simp [rfindState, r0, r1, Fin.ext_iff]
          | _ + 7 => omega
      · rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm,
          Function.update_of_ne (castAdd_ne_natAdd _ _).symm, rfindState_natAdd]
    rwa [heq] at h
  change (seqList [.inc r2, .whileDec r2 body, moveReg r1 r0]).Eval
    (initRegs (7 + Kf) a) regs' ↔ _
  simp only [seqList_cons, seqList_nil]
  rw [eval_seq_iff_of_left hinc2, hinit, eval_seq_iff]
  constructor
  · rintro ⟨mid, hwl, hpost⟩
    obtain ⟨k, _, hk0, hlt, rfl⟩ := hloop_fwd hwl rfl a 0 rfl
    rw [eval_seq_iff_of_left (hmv k), eval_skip_iff] at hpost
    exact ⟨k, (mem_rfind_zero_iff f a k).mpr
      ⟨hk0, fun j hj ↦ hlt j (Nat.zero_le j) hj⟩, hpost⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hk0, hlt⟩ := (mem_rfind_zero_iff f a k).mp hk
    refine ⟨rfindState Kf a k 0,
      hloop_bwd a k 0 k (Nat.sub_zero k) (Nat.zero_le k) hk0 (fun j _ hj ↦ hlt j hj), ?_⟩
    exact Eval.seq (hmv k) (Eval.skip _)

end CleanRfind

end RegProg

section ClassicalToRegProgAndITTM

/-- Every partial recursive function `f : ℕ →. ℕ` (`Nat.Partrec f`) is cleanly computed by a
structured register program `p : RegProg K` (`K > 0`). -/
theorem exists_regProg_computesClean_of_natPartrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K), p.ComputesClean f := by
  induction hf with
  | zero => exact ⟨1, inferInstance, RegProg.zeroReg 0, RegProg.ComputesClean.zero⟩
  | succ => exact ⟨1, inferInstance, RegProg.inc 0, RegProg.ComputesClean.succ⟩
  | left => exact ⟨7, inferInstance, _, RegProg.ComputesClean.left⟩
  | right => exact ⟨7, inferInstance, _, RegProg.ComputesClean.right⟩
  | pair _ _ ihf ihg =>
    obtain ⟨_, _, _, hpf⟩ := ihf; obtain ⟨_, _, _, hpg⟩ := ihg; exact hpf.pair hpg
  | comp _ _ ihf ihg =>
    obtain ⟨_, _, _, hpf⟩ := ihf; obtain ⟨_, _, _, hpg⟩ := ihg; exact hpf.comp hpg
  | prec _ _ ihf ihg =>
    obtain ⟨_, _, _, hpf⟩ := ihf; obtain ⟨_, _, _, hpg⟩ := ihg; exact hpf.prec hpg
  | rfind _ ihf =>
    obtain ⟨_, _, _, hpf⟩ := ihf; exact hpf.rfind

/-- Every partial recursive function `f : ℕ →. ℕ` (`Nat.Partrec f`) is computed by a
structured register program `p : RegProg K` (`K > 0`) on `initRegs K x` with designated output
register `outReg`. -/
theorem exists_regProg_of_natPartrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K) (outReg : Fin K),
      (∀ x : ℕ, (f x).Dom ↔ ∃ regs' : Fin K → ℕ, p.Eval (initRegs K x) regs') ∧
      (∀ x y : ℕ, y ∈ f x → ∃ regs' : Fin K → ℕ, p.Eval (initRegs K x) regs' ∧
        regs' outReg = y) := by
  obtain ⟨K, hK, p, hp⟩ := exists_regProg_computesClean_of_natPartrec hf
  refine ⟨K, hK, p, 0, fun x ↦ (hp.dom_iff x).symm, fun x y hy ↦ ?_⟩
  exact ⟨initRegs K y, (hp x (initRegs K y)).mpr ⟨y, hy, rfl⟩, initRegs_zero y⟩

/-- Every primitive recursive function `f : ℕ → ℕ` (`Nat.Primrec f`) is computed by a
structured register program `p : RegProg K` (`K > 0`) on `initRegs K x` with designated output
register `outReg`. -/
theorem exists_regProg_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K) (outReg : Fin K),
      ∀ x : ℕ, ∃ regs' : Fin K → ℕ,
        p.Eval (initRegs K x) regs' ∧ regs' outReg = f x := by
  obtain ⟨K, hK, p, outReg, _, hval⟩ := exists_regProg_of_natPartrec (Nat.Partrec.of_primrec hf)
  exact ⟨K, hK, p, outReg, fun x ↦ hval x (f x) (Part.mem_some (f x))⟩

/-- Every total computable function `f : ℕ → ℕ` (`Computable f`) is computed by a structured
register program `p : RegProg K` (`K > 0`) on `initRegs K x` with designated output register
`outReg`. -/
theorem exists_regProg_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K) (outReg : Fin K),
      ∀ x : ℕ, ∃ regs' : Fin K → ℕ,
        p.Eval (initRegs K x) regs' ∧ regs' outReg = f x := by
  obtain ⟨K, hK, p, outReg, _, hval⟩ :=
    exists_regProg_of_natPartrec (Partrec.nat_iff.mp hf.partrec)
  exact ⟨K, hK, p, outReg, fun x ↦ hval x (f x) (Part.mem_some (f x))⟩

/-- Every Mathlib primitive recursive function `f : ℕ → ℕ` (`Primrec f`) is computed by a
structured register program `p : RegProg K` (`K > 0`) on `initRegs K x` with designated output
register `outReg`. -/
theorem exists_regProg_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ (K : ℕ) (_ : NeZero K) (p : RegProg K) (outReg : Fin K),
      ∀ x : ℕ, ∃ regs' : Fin K → ℕ, p.Eval (initRegs K x) regs' ∧ regs' outReg = f x :=
  exists_regProg_of_computable hf.to_comp

/-- Every binary total computable function `f : ℕ → ℕ → ℕ` (`Computable₂ f`) is computed
by a structured register program `p : RegProg (K + 2)` starting from `initRegs2 (K + 2) x y`. -/
theorem exists_regProg_two_of_computable₂ {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ (K : ℕ) (p : RegProg (K + 2)) (outReg : Fin (K + 2)),
      ∀ x y : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
        p.Eval (initRegs2 (K + 2) x y) regs' ∧ regs' outReg = f x y := by
  have hg : Computable (fun n : ℕ ↦ f (Nat.unpair n).1 (Nat.unpair n).2) :=
    Computable.comp hf Computable.unpair
  obtain ⟨Kg, hKg, pg, hpg⟩ :=
    exists_regProg_computesClean_of_natPartrec (Partrec.nat_iff.mp hg.partrec)
  let M := Kg + 4
  let r0 : Fin (M + 2) := ⟨0, by omega⟩
  let r1 : Fin (M + 2) := ⟨1, by omega⟩
  let r2 : Fin (M + 2) := ⟨2, by omega⟩
  let r3 : Fin (M + 2) := ⟨3, by omega⟩
  let r4 : Fin (M + 2) := ⟨4, by omega⟩
  let r5 : Fin (M + 2) := ⟨5, by omega⟩
  let φ : Fin Kg → Fin (M + 2) := fun i ↦ if i.val = 0 then r2 else ⟨i.val + 5, by omega⟩
  have hφ : Function.Injective φ := by
    intro i j hij
    have hv := congrArg Fin.val hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · simp only [φ, r2, hi, hj, ↓reduceIte] at hv; omega
    · simp only [φ, r2, hi, hj, ↓reduceIte] at hv; omega
    · simp only [φ, r2, hi, hj, ↓reduceIte] at hv; exact Fin.ext (by omega)
  have hnd : [r0, r1, r2, r3, r4, r5].Nodup := by
    simp [r0, r1, r2, r3, r4, r5, Fin.ext_iff]
  refine ⟨M, RegProg.seq (RegProg.natPairReg r0 r1 r2 r3 r4 r5) (pg.lift φ),
    r2, fun x y ↦ ?_⟩
  obtain ⟨m1, hp1, hm1_2, _, _, _, hfr1⟩ :=
    RegProg.eval_natPairReg hnd (initRegs2 (M + 2) x y)
  have haux : ∀ i : Fin Kg, i ≠ 0 → m1 (φ i) = 0 := by
    intro i hi
    have hv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    have hφi : φ i = ⟨i.val + 5, by omega⟩ := ite_eq_right hv
    rw [hφi, hfr1 _
      (fun h ↦ by have := congrArg Fin.val h; dsimp [r2] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [r3] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [r4] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [r5] at this; omega)]
    exact initRegs2_of_ge_two x y (by dsimp; omega)
  have hφ0 : φ 0 = r2 := by simp [φ]
  have hm1_2' : m1 (φ 0) = Nat.pair x y := by
    rw [hφ0, hm1_2]; simp [r0, r1, initRegs2_apply]
  have hev2 : (pg.lift φ).Eval m1 (Function.update m1 r2 (f x y)) := by
    rw [hpg.eval_lift_iff hφ haux, hm1_2', hφ0]
    exact ⟨f x y, by simp [Nat.unpair_pair], rfl⟩
  exact ⟨Function.update m1 r2 (f x y), RegProg.Eval.seq hp1 hev2, Function.update_self _ _ _⟩

/-- Every binary primitive recursive function `f : ℕ → ℕ → ℕ` (`Primrec₂ f`) is computed
by a structured register program `p : RegProg (K + 2)` starting from `initRegs2 (K + 2) x y`. -/
theorem exists_regProg_two_of_primrec₂ {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ (K : ℕ) (p : RegProg (K + 2)) (outReg : Fin (K + 2)),
      ∀ x y : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
        p.Eval (initRegs2 (K + 2) x y) regs' ∧ regs' outReg = f x y :=
  exists_regProg_two_of_computable₂ hf.to_comp

/-- Every classical total computable function `f : ℕ → ℕ` is $3$-tape ITTM-computable on unary
tapes (`IsITTMComputableUnary f`). -/
theorem isITTMComputableUnary_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    IsITTMComputableUnary f := by
  obtain ⟨K, hK, p, hp⟩ :=
    exists_regProg_computesClean_of_natPartrec (Partrec.nat_iff.mp hf.partrec)
  exact hp.isITTMComputableUnary

/-- Every primitive recursive function `f : ℕ → ℕ` is $3$-tape ITTM-computable on unary tapes
(`IsITTMComputableUnary f`). -/
theorem isITTMComputableUnary_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    IsITTMComputableUnary f :=
  isITTMComputableUnary_of_computable hf.to_comp

/-- Every recursively enumerable set `A : Set ℕ` (`REPred (· ∈ A)`) is $3$-tape
ITTM-semi-decidable (`IsITTMSemiDecidableNat A`). -/
theorem isITTMSemiDecidableNat_of_rePred {A : Set ℕ} (hA : REPred (· ∈ A)) :
    IsITTMSemiDecidableNat A := by
  have hf : Partrec
      (fun x : ℕ ↦ (Part.assert (x ∈ A) fun _ ↦ Part.some ()).map fun _ ↦ (0 : ℕ)) :=
    hA.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨K, hK, p, hp⟩ :=
    exists_regProg_computesClean_of_natPartrec (Partrec.nat_iff.mp hf)
  refine hp.isITTMSemiDecidableNat fun x ↦ ?_
  simp [Part.dom_iff_mem]

/-- Every computable set `A : Set ℕ` (`ComputablePred (· ∈ A)`) is $3$-tape ITTM-semi-decidable
(`IsITTMSemiDecidableNat A`). -/
theorem isITTMSemiDecidableNat_of_computablePred {A : Set ℕ} (hA : ComputablePred (· ∈ A)) :
    IsITTMSemiDecidableNat A :=
  isITTMSemiDecidableNat_of_rePred hA.to_re

/-- Every recursively enumerable binary relation `R : Set (ℕ × ℕ)` (`REPred (· ∈ R)`) is
$3$-tape ITTM-semi-decidable (`IsITTMSemiDecidableRel R`). -/
theorem isITTMSemiDecidableRel_of_rePred {R : Set (ℕ × ℕ)} (hR : REPred (· ∈ R)) :
    IsITTMSemiDecidableRel R := by
  rw [isITTMSemiDecidableRel_iff]
  exact isITTMSemiDecidableNat_of_rePred (Partrec.comp hR Computable.unpair)

/-- Every computable binary relation `R : Set (ℕ × ℕ)` (`ComputablePred (· ∈ R)`) is
$3$-tape ITTM-semi-decidable (`IsITTMSemiDecidableRel R`). -/
theorem isITTMSemiDecidableRel_of_computablePred {R : Set (ℕ × ℕ)}
    (hR : ComputablePred (· ∈ R)) : IsITTMSemiDecidableRel R :=
  isITTMSemiDecidableRel_of_rePred hR.to_re

end ClassicalToRegProgAndITTM
