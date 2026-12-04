module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified Binary Counter, Zero-Test, and Copy Subroutines in `RegProg`

Formalization under standard Lean axioms of high-level `RegProg` subroutines built on
`BinaryTapePrimitives`: unbounded binary increment (`incBin`), decrement-or-zero (`decOrZeroBin`),
bounded fenced increment (`incFencedBin`), zero-testing (`isZeroBin`), and two-tape copying
(`copyBin`) with exact amortized step bounds and frame preservation.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.incBin`,
  `PaperLib.Computability.SchaeferHolantKernel.decOrZeroBin`,
  `PaperLib.Computability.SchaeferHolantKernel.incFencedBin`: binary counter programs.
- `PaperLib.Computability.SchaeferHolantKernel.isZeroBin`,
  `PaperLib.Computability.SchaeferHolantKernel.copyBin`: binary zero-test and two-tape copy
  programs.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_incBin`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_decOrZeroBin`: amortized `4 * onesCount`/
  `4 * zerosCount` counter step bounds.
- `PaperLib.Computability.SchaeferHolantKernel.exec_incFencedBin`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_isZeroBin`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_copyBin`: fenced increment, zero-test, and
  copy execution theorems.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 4, ISBN 978-0-521-42426-4.
- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning (2012),
  Ch. 9, ISBN 978-1-133-18779-0.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

private lemma exec_stepLeftSetOk_walkBackSep {k : ℕ} (i : Fin k) {input : List Bool}
    {r : SimReg} {s : TapeState k Bool SimSym input} {bound d : ℕ} (b : Bool)
    (v : List Bool) (hb1 : 1 ≤ bound) (hs : s.UsesSpace bound)
    (hp : s.workPos i = (d : ℤ)) (hw : s.work i = encodeBits v)
    (hdv : d ≤ v.length) (hdb : d ≤ bound) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (RegProg.seq (.actOne i fun r sym ↦ ({ r with ok := b }, sym, .left))
        (walkBackSep i)).Exec input (r, s) ({ r with ok := b }, s') steps bound ∧
      steps ≤ 2 * d + 2 ∧ HasBinAt s' i v ∧ OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have hact1 := RegProg.Exec.actOne i
    (fun (r : SimReg) (sym : Option SimSym) ↦ ({ r with ok := b }, sym, HeadMove.left))
    (r := r) hs
    (by have : (d : ℤ) ≤ bound := by exact_mod_cast hdb
        have : (1 : ℤ) ≤ bound := by exact_mod_cast hb1
        rw [hp, HeadMove.toInt_left, abs_le]; constructor <;> omega)
    (Or.inr (hs i).1)
  dsimp only at hact1
  set s₂ :=
    (⟨s.inPos, s.inPos_le,
      Function.update s.work i
        (Function.update (s.work i) (s.workPos i) (s.work i (s.workPos i))),
      Function.update s.workPos i (s.workPos i + HeadMove.left.toInt)⟩ :
      TapeState k Bool SimSym input)
  have hs₂p : s₂.workPos i = (d : ℤ) - 1 := by
    simp only [s₂, Function.update_self, hp, HeadMove.toInt_left]; ring
  have hs₂w : s₂.work i = encodeBits v := by
    simp only [s₂, Function.update_self, Function.update_eq_self, hw]
  rcases exec_walkBackSep i hb1 hact1.2.1 (encodeBits v) hs₂w encodeBits_sep (d := d)
      hs₂p (fun n hn ↦ by rw [encodeBits_nat (lt_of_lt_of_le hn hdv)]; simp)
      (by omega) with ⟨s₃, st₃, he₃, hst₃, hs₃p, hs₃w, hmod₃, hsp₃⟩
  exact ⟨s₃, 1 + st₃, hact1.1.seq he₃, by omega, ⟨hs₃p, hs₃w⟩, hact1.2.2.trans hmod₃, hsp₃⟩

/-- Increment the LSB-first binary number on tape `i` (`HasBinAt s i v ↦ HasBinAt s' i (incBits v)`)
in `≤ 4 * trailingOnes v + 7` steps and space `max 1 (incBits v).length`. -/
@[expose] def incBin {k : ℕ} (i : Fin k) : RegProg SimReg k Bool SimSym :=
  .seq (.actOne i fun r sym ↦ (r, sym, .right))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w i = some (.bit true)))
        (.actOne i fun r _ ↦ (r, some (.bit false), .right)))
      (.seq (.actOne i fun r _ ↦ (r, some (.bit true), .stay))
        (walkBackSep i)))

/-- Correctness and amortized step bound for `incBin`. -/
theorem exec_incBin {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} {v : List Bool}
    (hb : max 1 (incBits v).length ≤ bound) (hs : s.UsesSpace bound) (hv : HasBinAt s i v) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (incBin i).Exec input (r, s) (r, s') steps bound ∧
      steps ≤ 4 * trailingOnes v + 7 ∧
      steps + 4 * onesCount (incBits v) ≤ 4 * onesCount v + 11 ∧
      HasBinAt s' i (incBits v) ∧ OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := le_trans (le_max_left _ _) hb
  have hbi : (incBits v).length ≤ bound := le_trans (le_max_right _ _) hb
  have hto_le : trailingOnes v ≤ v.length := trailingOnes_le_length v
  have hto_bd : trailingOnes v ≤ bound := by
    rw [incBits_length_eq] at hbi
    split_ifs at hbi <;> omega
  rcases stepRightFromSep i hb1 hs hv.1 hv.2 with ⟨s₀, hact0, hs₀_p, hs₀_w, hmod₀, hsp₀⟩
  have hf_bit : ∀ d : ℕ, d < trailingOnes v → encodeBits v (d : ℤ) = some (.bit true) := by
    intro d hd
    rw [encodeBits_nat (lt_of_lt_of_le hd hto_le), getD_lt_trailingOnes hd]
  have hf_end : encodeBits v (trailingOnes v : ℤ) ≠ some (.bit true) := by
    by_cases hlt : trailingOnes v < v.length
    · rw [encodeBits_nat hlt, getD_trailingOnes_false hlt]; simp
    · rw [encodeBits_ge_len (by omega)]; simp
  rcases exec_flipTruePrefix i v (encodeBits v) hsp₀ hs₀_p hs₀_w hf_bit hf_end hto_bd with
    ⟨s₁, st₁, he₁, hst₁, hs₁p, hs₁w, hmod₁, hsp₁⟩
  have hact1 := RegProg.Exec.actOne i
    (fun (r : SimReg) (_ : Option SimSym) ↦ (r, some (.bit true), HeadMove.stay))
    (r := r) hsp₁
    (by rw [hs₁p, HeadMove.toInt_stay, add_zero, abs_of_nonneg (by omega)]; exact_mod_cast hto_bd)
    (Or.inr (by rw [hs₁p, abs_of_nonneg (by omega)]; exact_mod_cast hto_bd))
  dsimp only at hact1
  set s₂ :=
    (⟨s₁.inPos, s₁.inPos_le,
      Function.update s₁.work i (Function.update (s₁.work i) (s₁.workPos i) (some (.bit true))),
      Function.update s₁.workPos i (s₁.workPos i + HeadMove.stay.toInt)⟩ :
      TapeState k Bool SimSym input)
  have hs₂p : s₂.workPos i = (trailingOnes v : ℤ) := by
    simp [s₂, Function.update_self, hs₁p, HeadMove.toInt_stay]
  have hs₂w : s₂.work i = encodeBits (incBits v) := by
    simp only [s₂, Function.update_self, hs₁w, hs₁p]
    funext j
    have hlt_len : ∀ d : ℕ, d < v.length → d < (incBits v).length := fun d hd ↦ by
      rw [incBits_length_eq]; split_ifs <;> omega
    by_cases hjto : j = (trailingOnes v : ℤ)
    · subst hjto; rw [Function.update_self]
      have hjinc : trailingOnes v < (incBits v).length := by
        rw [incBits_length_eq]; split_ifs <;> omega
      rw [encodeBits_nat hjinc, incBits_getD v hjinc]; simp
    · rw [Function.update_of_ne hjto]
      by_cases hjneg : j = -1
      · subst hjneg; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), encodeBits_sep, encodeBits_sep]
      · by_cases hpre : 0 ≤ j ∧ j < (trailingOnes v : ℤ)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpre h)]
          have hjinc : j.toNat < (incBits v).length := hlt_len j.toNat (by omega)
          have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hpre.1
          rw [← hj_eq, encodeBits_nat hjinc, incBits_getD v hjinc]
          simp [show j.toNat < trailingOnes v by omega]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpre)]
          by_cases hlt0 : j < -1
          · rw [encodeBits_lt_neg_one hlt0, encodeBits_lt_neg_one hlt0]
          · have hj0 : 0 ≤ j := by omega
            have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
            by_cases hrest : j.toNat < v.length
            · have hjinc : j.toNat < (incBits v).length := hlt_len j.toNat hrest
              rw [← hj_eq, encodeBits_nat hrest, encodeBits_nat hjinc, incBits_getD v hjinc]
              have hnt1 : ¬ j.toNat < trailingOnes v := by omega
              have hnt2 : j.toNat ≠ trailingOnes v := by omega
              simp [hnt1, hnt2]
            · have hge_v : (v.length : ℤ) ≤ j := by omega
              have hge_inc : ((incBits v).length : ℤ) ≤ j := by
                rw [incBits_length_eq]; split_ifs <;> omega
              rw [encodeBits_ge_len hge_v, encodeBits_ge_len hge_inc]
  rcases exec_walkBackSep i hb1 hact1.2.1 (encodeBits (incBits v)) hs₂w encodeBits_sep
      (d := trailingOnes v + 1) (by rw [hs₂p]; omega)
      (fun n hn ↦ by
        by_cases h1 : (n : ℤ) = -1
        · omega
        · by_cases h2 : 0 ≤ (n : ℤ) ∧ (n : ℤ) < ((incBits v).length : ℤ)
          · rw [encodeBits_nat (by omega)]; simp
          · rw [encodeBits_def]; simp [h1])
      (by omega) with ⟨s₃, st₃, he₃, hst₃, hs₃p, hs₃w, hmod₃, hsp₃⟩
  have hones := onesCount_incBits_add_trailingOnes v
  refine ⟨s₃, 1 + (st₁ + (1 + st₃)), hact0.seq (he₁.seq (hact1.1.seq he₃)), by omega, by omega,
    ⟨hs₃p, hs₃w⟩, hmod₀.trans (hmod₁.trans (hact1.2.2.trans hmod₃)), hsp₃⟩

/-- Decrement positive binary number `v` on tape `i` setting `r.ok := true`, or leave zero `v`
unchanged setting `r.ok := false`. -/
@[expose] def decOrZeroBin {k : ℕ} (i : Fin k) : RegProg SimReg k Bool SimSym :=
  .seq (.actOne i fun r sym ↦ (r, sym, .right))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w i = some (.bit false)))
        (.actOne i fun r sym ↦ (r, sym, .right)))
      (.ite (fun _ _ w ↦ decide (w i = some (.bit true)))
        (.seq (.actOne i fun r _ ↦ ({ r with ok := true }, some (.bit false), .left))
          (.whileLoop (fun _ _ w ↦ decide (w i ≠ some .sep))
            (.actOne i fun r _ ↦ (r, some (.bit true), .left))))
        (.seq (.actOne i fun r sym ↦ ({ r with ok := false }, sym, .left))
          (walkBackSep i))))

private def decWalkTape (v : List Bool) (m : ℕ) (j : ℤ) : Option SimSym :=
  if j = -1 then some .sep
  else if 0 ≤ j ∧ j < (m : ℤ) then some (.bit false)
  else if (m : ℤ) ≤ j ∧ j < (trailingZeros v : ℤ) then some (.bit true)
  else if j = (trailingZeros v : ℤ) then some (.bit false)
  else if (trailingZeros v : ℤ) < j ∧ j < (v.length : ℤ) then some (.bit (v.getD j.toNat false))
  else none

private lemma decWalkTape_zero {v : List Bool} (hv : 0 < bitsVal v) :
    decWalkTape v 0 = encodeBits (decBits v) := by
  have htz : trailingZeros v < v.length := by
    have := trailingZeros_le_length v
    by_contra hge
    have := (trailingZeros_eq_len_iff v).mp (by omega)
    omega
  funext j; rw [encodeBits_def]; dsimp only [decWalkTape]
  rw [length_decBits]
  by_cases h1 : j = -1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    have h0 : ¬ (0 ≤ j ∧ j < (0 : ℤ)) := by omega
    simp only [h0, Nat.cast_zero, ↓reduceIte]
    by_cases hmid : 0 ≤ j ∧ j < (trailingZeros v : ℤ)
    · have hj : 0 ≤ j ∧ j < (v.length : ℤ) := by omega
      simp only [hmid, hj, and_self, ↓reduceIte]
      congr 2
      have hlt' : j.toNat < trailingZeros v := by omega
      rw [decBits_getD hv (by omega)]; simp [hlt']
    · simp only [hmid, ↓reduceIte]
      by_cases htzj : j = (trailingZeros v : ℤ)
      · subst htzj
        have hj : 0 ≤ (trailingZeros v : ℤ) ∧ (trailingZeros v : ℤ) < (v.length : ℤ) := by
          omega
        simp only [↓reduceIte, hj, and_self, Int.toNat_natCast]
        congr 2
        rw [decBits_getD hv htz]
        simp
      · simp only [htzj, ↓reduceIte]
        by_cases htail : (trailingZeros v : ℤ) < j ∧ j < (v.length : ℤ)
        · have hj : 0 ≤ j ∧ j < (v.length : ℤ) := by omega
          simp only [htail, hj, and_self, ↓reduceIte]
          congr 2
          rw [decBits_getD hv (by omega)]
          simp [show ¬ j.toNat < trailingZeros v by omega,
            show j.toNat ≠ trailingZeros v by omega]
        · have hnout : ¬ (0 ≤ j ∧ j < (v.length : ℤ)) := by omega
          simp [htail, hnout]

private lemma update_decWalkTape {v : List Bool} {m' : ℕ} (hm : m' < trailingZeros v)
    (_htz : trailingZeros v < v.length) :
    Function.update (decWalkTape v (m' + 1)) (m' : ℤ) (some (.bit true)) = decWalkTape v m' := by
  funext j
  by_cases hjm : j = (m' : ℤ)
  · subst hjm
    rw [Function.update_self]; dsimp only [decWalkTape]
    have h1 : (m' : ℤ) ≠ -1 := by omega
    have h3 : (m' : ℤ) ≤ (m' : ℤ) ∧ (m' : ℤ) < (trailingZeros v : ℤ) := by omega
    simp [h1, h3]
  · rw [Function.update_of_ne hjm]; dsimp only [decWalkTape]
    by_cases h1 : j = -1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 0 ≤ j ∧ j < (m' : ℤ)
      · have h2' : 0 ≤ j ∧ j < (m' : ℤ) + 1 := by omega
        simp [h2, h2']
      · have h2' : ¬ (0 ≤ j ∧ j < (m' : ℤ) + 1) := by omega
        by_cases h3 : (m' : ℤ) ≤ j ∧ j < (trailingZeros v : ℤ)
        · have h3' : (m' : ℤ) + 1 ≤ j ∧ j < (trailingZeros v : ℤ) := by omega
          simp [h2, h2', h3, h3']
        · have h3' : ¬ ((m' : ℤ) + 1 ≤ j ∧ j < (trailingZeros v : ℤ)) := by omega
          simp [h2, h2', h3, h3']

/-- Correctness and amortized step bound for `decOrZeroBin`. -/
theorem exec_decOrZeroBin {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} {v : List Bool}
    (hb : max 1 v.length ≤ bound) (hs : s.UsesSpace bound) (hv : HasBinAt s i v) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (decOrZeroBin i).Exec input (r, s)
        ({ r with ok := decide (0 < bitsVal v) }, s') steps bound ∧
      steps ≤ (if 0 < bitsVal v then 4 * trailingZeros v + 7 else 4 * v.length + 7) ∧
      (0 < bitsVal v → steps + 4 * zerosCount (decBits v) ≤ 4 * zerosCount v + 11) ∧
      HasBinAt s' i (if 0 < bitsVal v then decBits v else v) ∧
      OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := le_trans (le_max_left _ _) hb
  have hbv : v.length ≤ bound := le_trans (le_max_right _ _) hb
  have htz_le : trailingZeros v ≤ v.length := trailingZeros_le_length v
  rcases stepRightFromSep i hb1 hs hv.1 hv.2 with ⟨s₀, hact0, hs₀_p, hs₀_w, hmod₀, hsp₀⟩
  rcases exec_walkRightFalse i v hsp₀ hs₀_p hs₀_w hbv with
    ⟨s₁, st₁, he₁, hst₁, hs₁p, hs₁w, hmod₁, hsp₁⟩
  by_cases hpos : 0 < bitsVal v
  · have htz : trailingZeros v < v.length := by
      by_contra hge
      have := (trailingZeros_eq_len_iff v).mp (by omega)
      omega
    have hcond : decide (s₁.work i (s₁.workPos i) = some (.bit true)) = true := by
      rw [hs₁p, hs₁w, encodeBits_nat htz, getD_trailingZeros_true hpos]; simp
    have hact1 := RegProg.Exec.actOne i
      (fun (r : SimReg) (_ : Option SimSym) ↦
        ({ r with ok := true }, some (.bit false), HeadMove.left))
      (r := r) hsp₁
      (by have : (trailingZeros v : ℤ) ≤ bound := by exact_mod_cast le_trans htz_le hbv
          have : (1 : ℤ) ≤ bound := by exact_mod_cast hb1
          rw [hs₁p, HeadMove.toInt_left, abs_le]; constructor <;> omega)
      (Or.inr (hsp₁ i).1)
    dsimp only at hact1
    set s₂ :=
      (⟨s₁.inPos, s₁.inPos_le,
        Function.update s₁.work i
          (Function.update (s₁.work i) (s₁.workPos i) (some (.bit false))),
        Function.update s₁.workPos i (s₁.workPos i + HeadMove.left.toInt)⟩ :
        TapeState k Bool SimSym input)
    have hs₂p : s₂.workPos i = (trailingZeros v : ℤ) - 1 := by
      simp only [s₂, Function.update_self, hs₁p, HeadMove.toInt_left]; ring
    have hs₂w : s₂.work i = decWalkTape v (trailingZeros v) := by
      simp only [s₂, Function.update_self, hs₁w, hs₁p]
      funext j
      by_cases hjt : j = (trailingZeros v : ℤ)
      · subst hjt; rw [Function.update_self]; dsimp only [decWalkTape]
        have h1 : (trailingZeros v : ℤ) ≠ -1 := by omega
        simp [h1]
      · rw [Function.update_of_ne hjt, encodeBits_def]; dsimp only [decWalkTape]
        by_cases h1 : j = -1
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases hpre : 0 ≤ j ∧ j < (trailingZeros v : ℤ)
          · have hj : 0 ≤ j ∧ j < (v.length : ℤ) := by omega
            simp only [hpre, hj, and_self, ↓reduceIte]
            congr 2; exact getD_lt_trailingZeros (by omega)
          · have hnot : ¬ ((trailingZeros v : ℤ) ≤ j ∧ j < (trailingZeros v : ℤ)) := by omega
            by_cases htail : (trailingZeros v : ℤ) < j ∧ j < (v.length : ℤ)
            · have hj : 0 ≤ j ∧ j < (v.length : ℤ) := by omega
              have hj_ge : ¬ j < (trailingZeros v : ℤ) := by omega
              simp [hjt, hj_ge, htail, hj]
            · have hj : ¬ (0 ≤ j ∧ j < (v.length : ℤ)) := by omega
              simp [hjt, hpre, hnot, htail, hj]
    let cond2 : RegTapeTest SimReg k Bool SimSym := fun _ _ w ↦ decide (w i ≠ some .sep)
    let body2 : RegProg SimReg k Bool SimSym := .actOne i fun r _ ↦ (r, some (.bit true), .left)
    let rT : SimReg := { r with ok := true }
    let Inv2 : RegState SimReg k Bool SimSym input → Prop := fun rs ↦
      ∃ m : ℕ, m ≤ trailingZeros v ∧ rs.2.workPos i = (m : ℤ) - 1 ∧
        rs.2.work i = decWalkTape v m ∧ OnlyModifies i s₂ rs.2 ∧ rs.1 = rT ∧
        rs.2.UsesSpace bound
    let Φ2 : RegState SimReg k Bool SimSym input → ℕ :=
      fun rs ↦ 2 * (rs.2.workPos i + 1).toNat
    have hstep2 : ∀ rs, Inv2 rs →
        cond2 rs.1 (input[rs.2.inPos]?) (fun j ↦ rs.2.work j (rs.2.workPos j)) = true →
        ∃ rs' steps, body2.Exec input rs rs' steps bound ∧ Inv2 rs' ∧
          steps + 1 + Φ2 rs' ≤ Φ2 rs := by
      rintro ⟨r', s'⟩ ⟨m, hm, hmpos, hmw, hmod, hreq, hsp⟩ hcond2
      dsimp only at hmpos hmw hmod hreq hsp
      cases m with
      | zero =>
        have hc : s'.work i (s'.workPos i) ≠ some .sep := by simpa [cond2] using hcond2
        simp only [Nat.cast_zero, zero_sub] at hmpos
        rw [hmpos, hmw] at hc; dsimp only [decWalkTape] at hc; exact absurd rfl hc
      | succ m' =>
        have hpos2 : |s'.workPos i + HeadMove.left.toInt| ≤ (bound : ℤ) := by
          have h1 : (m' : ℤ) ≤ bound := by exact_mod_cast le_trans (by omega) hbv
          have hb1' : (1 : ℤ) ≤ bound := by exact_mod_cast hb1
          rw [hmpos, HeadMove.toInt_left, abs_le]; constructor <;> omega
        have hact2 := RegProg.Exec.actOne i
          (fun (r : SimReg) (_ : Option SimSym) ↦ (r, some (.bit true), HeadMove.left))
          (r := r') hsp hpos2 (Or.inr (hsp i).1)
        dsimp only at hact2
        refine ⟨_, 1, hact2.1, ⟨m', by omega, ?_, ?_, hmod.trans hact2.2.2, hreq, hact2.2.1⟩, ?_⟩
        · simp only [Function.update_self, HeadMove.toInt_left, hmpos]; omega
        · dsimp only; rw [Function.update_self, hmw, hmpos]
          convert update_decWalkTape (m' := m') (by omega) htz using 2; omega
        · simp only [Φ2, Function.update_self, HeadMove.toInt_left, hmpos]; omega
    rcases RegProg.Exec.while_potential Inv2 Φ2 (fun _ ⟨_, _, _, _, _, _, hsp⟩ ↦ hsp) hstep2
        (2 * trailingZeros v) (rT, s₂) (by simp [Φ2, hs₂p])
        ⟨trailingZeros v, le_rfl, hs₂p, hs₂w, OnlyModifies.refl i s₂, rfl, hact1.2.1⟩ with
      ⟨⟨r_end, s_end⟩, st₂, he₂, ⟨m, hm, hmpos, hmw, hmod₂, hr_eq, hsp_end⟩, hfalse2, hst₂⟩
    dsimp only at hmpos hmw hmod₂ hr_eq hsp_end
    have hm0 : m = 0 := by
      by_contra hne
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hc : s_end.work i (s_end.workPos i) ≠ some .sep := by
        rw [hmpos, hmw]; dsimp only [decWalkTape]; simp
      dsimp only [cond2] at hfalse2
      simp only [decide_eq_false_iff_not, ne_eq, not_not] at hfalse2
      exact hc hfalse2
    subst hm0; subst hr_eq
    have he_ite := RegProg.Exec.ite_true (cond := fun _ _ w ↦ decide (w i = some (.bit true)))
      (p₂ := (RegProg.actOne i fun r sym ↦ ({ r with ok := false }, sym, .left)).seq
        (walkBackSep i))
      hsp₁ hcond (hact1.1.seq he₂)
    have hzeros := zerosCount_decBits_add_trailingZeros hpos
    have hst₂' : st₂ ≤ 2 * trailingZeros v + 1 := by simpa [Φ2, hs₂p] using hst₂
    have hs_end_w : s_end.work i = encodeBits (decBits v) := by rw [hmw, decWalkTape_zero hpos]
    have hr_ok : ({ r with ok := decide (0 < bitsVal v) } : SimReg) = rT := by simp [rT, hpos]
    rw [hr_ok]
    refine ⟨s_end, 1 + (st₁ + (1 + st₂ + 1)), hact0.seq (he₁.seq he_ite),
      ?_, ?_, ?_, hmod₀.trans (hmod₁.trans (hact1.2.2.trans hmod₂)), hsp_end⟩
    · simp only [hpos, ↓reduceIte]; omega
    · intro _; omega
    · simp only [hpos, ↓reduceIte]; exact ⟨by rw [hmpos]; rfl, hs_end_w⟩
  · have hzeq : bitsVal v = 0 := by omega
    have htz_eq : trailingZeros v = v.length := (trailingZeros_eq_len_iff v).mpr hzeq
    have hcond : decide (s₁.work i (s₁.workPos i) = some (.bit true)) = false := by
      rw [hs₁p, hs₁w, htz_eq, encodeBits_ge_len le_rfl]; simp
    rcases exec_stepLeftSetOk_walkBackSep i (r := r) false v hb1 hsp₁ (by rw [hs₁p, htz_eq]) hs₁w
        le_rfl hbv with ⟨s₃, st₃, he₃, hst₃, hs₃b, hmod₃, hsp₃⟩
    have he_ite := RegProg.Exec.ite_false (cond := fun _ _ w ↦ decide (w i = some (.bit true)))
      (p₁ := (RegProg.actOne i fun r _ ↦ ({ r with ok := true }, some (.bit false), .left)).seq
        (.whileLoop (fun _ _ w ↦ decide (w i ≠ some .sep))
          (RegProg.actOne i fun r _ ↦ (r, some (.bit true), .left))))
      hsp₁ hcond he₃
    have hr_ok : ({ r with ok := decide (0 < bitsVal v) } : SimReg) = { r with ok := false } := by
      simp [hpos]
    rw [hr_ok]
    refine ⟨s₃, 1 + (st₁ + (st₃ + 1)), hact0.seq (he₁.seq he_ite), ?_, fun h ↦ absurd h hpos, ?_,
      hmod₀.trans (hmod₁.trans hmod₃), hsp₃⟩
    · simp only [hpos, ↓reduceIte]; omega
    · simp only [hpos, ↓reduceIte]; exact hs₃b

/-- Bounded fenced increment on `HasFencedBinAt s i v`: increments within `[0, v.length)` setting
`r.ok := true`, or resets to zeros and sets `r.ok := false` on overflow
(`bitsVal v + 1 = 2 ^ v.length`). -/
@[expose] def incFencedBin {k : ℕ} (i : Fin k) : RegProg SimReg k Bool SimSym :=
  .seq (.actOne i fun r sym ↦ (r, sym, .right))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w i = some (.bit true)))
        (.actOne i fun r _ ↦ (r, some (.bit false), .right)))
      (.seq (.ite (fun _ _ w ↦ decide (w i = some (.bit false)))
          (.actOne i fun r _ ↦ ({ r with ok := true }, some (.bit true), .stay))
          (.actOne i fun r sym ↦ ({ r with ok := false }, sym, .left)))
        (walkBackSep i)))

/-- Correctness of `incFencedBin`. -/
theorem exec_incFencedBin {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} {v : List Bool}
    (hb : v.length + 1 ≤ bound) (hs : s.UsesSpace bound) (hv : HasFencedBinAt s i v) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (incFencedBin i).Exec input (r, s)
        ({ r with ok := decide (bitsVal v + 1 < 2 ^ v.length) }, s') steps bound ∧
      steps ≤ 4 * v.length + 8 ∧
      HasFencedBinAt s' i (incFencedBits v) ∧ OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  have hto_le : trailingOnes v ≤ v.length := trailingOnes_le_length v
  rcases stepRightFromSep i hb1 hs hv.1 hv.2 with ⟨s₀, hact0, hs₀_p, hs₀_w, hmod₀, hsp₀⟩
  have hf_bit : ∀ d : ℕ, d < trailingOnes v → encodeFencedBits v (d : ℤ) = some (.bit true) :=
    fun d hd ↦ by rw [encodeFencedBits_nat (lt_of_lt_of_le hd hto_le), getD_lt_trailingOnes hd]
  have hf_end : encodeFencedBits v (trailingOnes v : ℤ) ≠ some (.bit true) := by
    by_cases hlt : trailingOnes v < v.length
    · rw [encodeFencedBits_nat hlt, getD_trailingOnes_false hlt]; simp
    · have hveq : trailingOnes v = v.length := by omega
      rw [hveq, encodeFencedBits_sep_right]; simp
  rcases exec_flipTruePrefix i v (encodeFencedBits v) hsp₀ hs₀_p hs₀_w hf_bit hf_end
      (by omega) with ⟨s₁, st₁, he₁, hst₁, hs₁p, hs₁w, hmod₁, hsp₁⟩
  by_cases hlt : trailingOnes v < v.length
  · have hsucc : bitsVal v + 1 < 2 ^ v.length := (trailingOnes_lt_iff_succ_lt v).mp hlt
    have hne_len : trailingOnes v ≠ v.length := by omega
    have hcond : decide (s₁.work i (s₁.workPos i) = some (.bit false)) = true := by
      rw [hs₁p, hs₁w]
      have hn : ¬ (0 ≤ (trailingOnes v : ℤ) ∧ (trailingOnes v : ℤ) < (trailingOnes v : ℤ)) := by
        omega
      simp only [hn, ↓reduceIte, encodeFencedBits_nat hlt, getD_trailingOnes_false hlt]; simp
    have hact1 := RegProg.Exec.actOne i
      (fun (r : SimReg) (_ : Option SimSym) ↦
        ({ r with ok := true }, some (.bit true), HeadMove.stay))
      (r := r) hsp₁
      (by rw [hs₁p, HeadMove.toInt_stay, add_zero, abs_of_nonneg (by omega)]
          exact_mod_cast (by omega : trailingOnes v ≤ bound))
      (Or.inr (hsp₁ i).1)
    dsimp only at hact1
    set s₂ :=
      (⟨s₁.inPos, s₁.inPos_le,
        Function.update s₁.work i
          (Function.update (s₁.work i) (s₁.workPos i) (some (.bit true))),
        Function.update s₁.workPos i (s₁.workPos i + HeadMove.stay.toInt)⟩ :
        TapeState k Bool SimSym input)
    have hs₂p : s₂.workPos i = (trailingOnes v : ℤ) := by
      simp [s₂, Function.update_self, hs₁p, HeadMove.toInt_stay]
    have hs₂w : s₂.work i = encodeFencedBits (incFencedBits v) := by
      have hinc : incFencedBits v = incBits v := by simp [incFencedBits_def, hsucc]
      rw [hinc]; simp only [s₂, Function.update_self, hs₁w, hs₁p]
      funext j; simp only [encodeFencedBits_def, incBits_length_eq, hne_len, ↓reduceIte]
      by_cases hjto : j = (trailingOnes v : ℤ)
      · subst hjto
        rw [Function.update_self]
        have h11 : (trailingOnes v : ℤ) ≠ -1 := by omega
        have h12 : (trailingOnes v : ℤ) ≠ (v.length : ℤ) := by omega
        have h2 : 0 ≤ (trailingOnes v : ℤ) ∧ (trailingOnes v : ℤ) < (v.length : ℤ) := by omega
        simp only [↓reduceIte, h11, h12, or_self, h2, Int.toNat_natCast]
        congr 2
        rw [incBits_getD v (by rw [incBits_length_eq]; simp [hne_len, hlt])]
        simp
      · rw [Function.update_of_ne hjto]
        by_cases h1 : j = -1 ∨ j = (v.length : ℤ)
        · have hnot : ¬ (0 ≤ j ∧ j < (trailingOnes v : ℤ)) := by
            rcases h1 with h1 | h1 <;> omega
          simp [h1, hnot]
        · simp only [h1, ↓reduceIte]
          by_cases hpre : 0 ≤ j ∧ j < (trailingOnes v : ℤ)
          · have hj : 0 ≤ j ∧ j < (v.length : ℤ) := by omega
            simp only [hpre, hj, and_self, ↓reduceIte]
            congr 2
            rw [incBits_getD v (by rw [incBits_length_eq]; simp [hne_len]; omega)]
            simp [show j.toNat < trailingOnes v by omega]
          · simp only [hpre, ↓reduceIte]
            by_cases hj : 0 ≤ j ∧ j < (v.length : ℤ)
            · simp only [hj, and_self, ↓reduceIte]
              congr 2
              rw [incBits_getD v (by rw [incBits_length_eq]; simp [hne_len]; omega)]
              simp [show ¬ j.toNat < trailingOnes v by omega,
                show j.toNat ≠ trailingOnes v by omega]
            · simp [hj]
    rcases exec_walkBackSep i hb1 hact1.2.1 (encodeFencedBits (incFencedBits v)) hs₂w
        encodeFencedBits_sep_left (d := trailingOnes v + 1) (by rw [hs₂p]; omega)
        (fun n hn ↦ by
          have hnl : n < (incFencedBits v).length := by rw [length_incFencedBits]; omega
          rw [encodeFencedBits_nat hnl]; simp)
        (by omega) with ⟨s₃, st₃, he₃, hst₃, hs₃p, hs₃w, hmod₃, hsp₃⟩
    have he_ite := RegProg.Exec.ite_true (cond := fun _ _ w ↦ decide (w i = some (.bit false)))
      (p₂ := .actOne i fun r sym ↦ ({ r with ok := false }, sym, .left))
      hsp₁ hcond hact1.1
    have hr_ok : ({ r with ok := decide (bitsVal v + 1 < 2 ^ v.length) } : SimReg) =
        { r with ok := true } := by simp [hsucc]
    rw [hr_ok]
    refine ⟨s₃, 1 + (st₁ + ((1 + 1) + st₃)), hact0.seq (he₁.seq (he_ite.seq he₃)), by omega,
      ⟨hs₃p, hs₃w⟩, hmod₀.trans (hmod₁.trans (hact1.2.2.trans hmod₃)), hsp₃⟩
  · have htoeq : trailingOnes v = v.length := by omega
    have hnsucc : ¬ bitsVal v + 1 < 2 ^ v.length := by
      intro h; exact hlt ((trailingOnes_lt_iff_succ_lt v).mpr h)
    have hcond : decide (s₁.work i (s₁.workPos i) = some (.bit false)) = false := by
      rw [hs₁p, hs₁w, htoeq]
      simp [encodeFencedBits_sep_right]
    have hact1 := RegProg.Exec.actOne i
      (fun (r : SimReg) (sym : Option SimSym) ↦ ({ r with ok := false }, sym, HeadMove.left))
      (r := r) hsp₁
      (by rw [hs₁p, htoeq, HeadMove.toInt_left, abs_le]; constructor <;> omega)
      (Or.inr (hsp₁ i).1)
    dsimp only at hact1
    set s₂ :=
      (⟨s₁.inPos, s₁.inPos_le,
        Function.update s₁.work i
          (Function.update (s₁.work i) (s₁.workPos i) (s₁.work i (s₁.workPos i))),
        Function.update s₁.workPos i (s₁.workPos i + HeadMove.left.toInt)⟩ :
        TapeState k Bool SimSym input)
    have hs₂p : s₂.workPos i = (v.length : ℤ) - 1 := by
      simp [s₂, Function.update_self, hs₁p, htoeq, HeadMove.toInt_left]; omega
    have hs₂w : s₂.work i = encodeFencedBits (incFencedBits v) := by
      have hinc : incFencedBits v = List.replicate v.length false := by
        simp [incFencedBits_def, hnsucc]
      rw [hinc]; simp only [s₂, Function.update_self, Function.update_eq_self, hs₁w, htoeq]
      funext j; simp only [encodeFencedBits_def, List.length_replicate]
      by_cases h1 : j = -1 ∨ j = (v.length : ℤ)
      · have hn : ¬ (0 ≤ j ∧ j < (v.length : ℤ)) := by rcases h1 with h1 | h1 <;> omega
        simp [h1, hn]
      · simp only [h1, ↓reduceIte]
        by_cases hj : 0 ≤ j ∧ j < (v.length : ℤ)
        · simp [hj, List.getD_eq_getElem?_getD]
        · simp [hj]
    rcases exec_walkBackSep i hb1 hact1.2.1 (encodeFencedBits (incFencedBits v)) hs₂w
        encodeFencedBits_sep_left (d := v.length) hs₂p
        (fun n hn ↦ by
          have hnl : n < (incFencedBits v).length := by rw [length_incFencedBits]; exact hn
          rw [encodeFencedBits_nat hnl]; simp)
        (by omega) with ⟨s₃, st₃, he₃, hst₃, hs₃p, hs₃w, hmod₃, hsp₃⟩
    have he_ite := RegProg.Exec.ite_false (cond := fun _ _ w ↦ decide (w i = some (.bit false)))
      (p₁ := .actOne i fun r _ ↦ ({ r with ok := true }, some (.bit true), .stay))
      hsp₁ hcond hact1.1
    have hr_ok : ({ r with ok := decide (bitsVal v + 1 < 2 ^ v.length) } : SimReg) =
        { r with ok := false } := by simp [hnsucc]
    rw [hr_ok]
    refine ⟨s₃, 1 + (st₁ + ((1 + 1) + st₃)), hact0.seq (he₁.seq (he_ite.seq he₃)), by omega,
      ⟨hs₃p, hs₃w⟩, hmod₀.trans (hmod₁.trans (hact1.2.2.trans hmod₃)), hsp₃⟩

private lemma exec_isZeroBin_walk {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s₁ : TapeState k Bool SimSym input} {bound d : ℕ} (b : Bool) (v : List Bool)
    (hb1 : 1 ≤ bound) (hsp₁ : s₁.UsesSpace bound) (hp : s₁.workPos i = (d : ℤ))
    (hw : s₁.work i = encodeBits v) (hdv : d ≤ v.length) (hdb : d ≤ bound)
    (hcond : decide (s₁.work i (s₁.workPos i) = none) = b) :
    ∃ s₃ : TapeState k Bool SimSym input, ∃ st₃ : ℕ,
      ((RegProg.ite (fun _ _ w ↦ decide (w i = none))
          (.actOne i fun r sym ↦ ({ r with ok := true }, sym, .left))
          (.actOne i fun r sym ↦ ({ r with ok := false }, sym, .left))).seq
        (walkBackSep i)).Exec input (r, s₁) ({ r with ok := b }, s₃) ((1 + 1) + st₃) bound ∧
      st₃ ≤ 2 * d + 1 ∧ HasBinAt s₃ i v ∧ OnlyModifies i s₁ s₃ ∧ s₃.UsesSpace bound := by
  have hact1 := RegProg.Exec.actOne i
    (fun (r : SimReg) (sym : Option SimSym) ↦ ({ r with ok := b }, sym, HeadMove.left))
    (r := r) hsp₁
    (by have : (d : ℤ) ≤ bound := by exact_mod_cast hdb
        have : (1 : ℤ) ≤ bound := by exact_mod_cast hb1
        rw [hp, HeadMove.toInt_left, abs_le]; constructor <;> omega)
    (Or.inr (hsp₁ i).1)
  dsimp only at hact1
  set s₂ :=
    (⟨s₁.inPos, s₁.inPos_le,
      Function.update s₁.work i
        (Function.update (s₁.work i) (s₁.workPos i) (s₁.work i (s₁.workPos i))),
      Function.update s₁.workPos i (s₁.workPos i + HeadMove.left.toInt)⟩ :
      TapeState k Bool SimSym input)
  have hs₂p : s₂.workPos i = (d : ℤ) - 1 := by
    simp [s₂, Function.update_self, hp, HeadMove.toInt_left]; omega
  have hs₂w : s₂.work i = encodeBits v := by
    simp only [s₂, Function.update_self, Function.update_eq_self, hw]
  rcases exec_walkBackSep i (r := { r with ok :=
    b }) hb1 hact1.2.1 (encodeBits v) hs₂w encodeBits_sep
      (d := d) hs₂p (fun n hn ↦ by rw [encodeBits_nat (lt_of_lt_of_le hn hdv)]; simp)
      (by omega) with ⟨s₃, st₃, he₃, hst₃, hs₃p, hs₃w, hmod₃, hsp₃⟩
  by_cases hb : b = true
  · subst hb
    have he_ite := RegProg.Exec.ite_true (cond := fun _ _ w ↦ decide (w i = none))
      (p₂ := .actOne i fun r sym ↦ ({ r with ok := false }, sym, .left))
      hsp₁ hcond hact1.1
    exact ⟨s₃, st₃, he_ite.seq he₃, hst₃, ⟨hs₃p, hs₃w⟩, hact1.2.2.trans hmod₃, hsp₃⟩
  · have hbf : b = false := Bool.eq_false_iff.mpr hb
    subst hbf
    have he_ite := RegProg.Exec.ite_false (cond := fun _ _ w ↦ decide (w i = none))
      (p₁ := .actOne i fun r sym ↦ ({ r with ok := true }, sym, .left))
      hsp₁ hcond hact1.1
    exact ⟨s₃, st₃, he_ite.seq he₃, hst₃, ⟨hs₃p, hs₃w⟩, hact1.2.2.trans hmod₃, hsp₃⟩

/-- Test whether the binary number on tape `i` equals zero (`r.ok := decide (bitsVal v = 0)`),
leaving tape `i` unchanged. -/
@[expose] def isZeroBin {k : ℕ} (i : Fin k) : RegProg SimReg k Bool SimSym :=
  .seq (.actOne i fun r sym ↦ (r, sym, .right))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w i = some (.bit false)))
        (.actOne i fun r sym ↦ (r, sym, .right)))
      (.seq (.ite (fun _ _ w ↦ decide (w i = none))
          (.actOne i fun r sym ↦ ({ r with ok := true }, sym, .left))
          (.actOne i fun r sym ↦ ({ r with ok := false }, sym, .left)))
        (walkBackSep i)))

/-- Correctness of `isZeroBin`. -/
theorem exec_isZeroBin {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} {v : List Bool}
    (hb : max 1 v.length ≤ bound) (hs : s.UsesSpace bound) (hv : HasBinAt s i v) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (isZeroBin i).Exec input (r, s) ({ r with ok := decide (bitsVal v = 0) }, s') steps bound ∧
      steps ≤ 4 * v.length + 7 ∧ HasBinAt s' i v ∧ OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := le_trans (le_max_left _ _) hb
  have hbv : v.length ≤ bound := le_trans (le_max_right _ _) hb
  have htz_le : trailingZeros v ≤ v.length := trailingZeros_le_length v
  rcases stepRightFromSep i hb1 hs hv.1 hv.2 with ⟨s₀, hact0, hs₀_p, hs₀_w, hmod₀, hsp₀⟩
  rcases exec_walkRightFalse i v hsp₀ hs₀_p hs₀_w hbv with
    ⟨s₁, st₁, he₁, hst₁, hs₁p, hs₁w, hmod₁, hsp₁⟩
  by_cases hzeq : bitsVal v = 0
  · have htz : trailingZeros v = v.length := (trailingZeros_eq_len_iff v).mpr hzeq
    have hcond : decide (s₁.work i (s₁.workPos i) = none) = true := by
      rw [hs₁p, hs₁w, htz, encodeBits_ge_len le_rfl]; simp
    rcases exec_isZeroBin_walk i true v hb1 hsp₁ (by rw [hs₁p, htz]) hs₁w le_rfl hbv hcond with
      ⟨s₃, st₃, he₃, hst₃, hs₃b, hmod₃, hsp₃⟩
    have hr_ok : ({ r with ok := decide (bitsVal v = 0) } : SimReg) = { r with ok := true } := by
      simp [hzeq]
    rw [hr_ok]
    exact ⟨s₃, 1 + (st₁ + ((1 + 1) + st₃)), hact0.seq (he₁.seq he₃), by omega, hs₃b,
      hmod₀.trans (hmod₁.trans hmod₃), hsp₃⟩
  · have hpos : 0 < bitsVal v := Nat.pos_of_ne_zero hzeq
    have htz : trailingZeros v < v.length := by
      by_contra hge
      exact hzeq ((trailingZeros_eq_len_iff v).mp (by omega))
    have hcond : decide (s₁.work i (s₁.workPos i) = none) = false := by
      rw [hs₁p, hs₁w, encodeBits_nat htz, getD_trailingZeros_true hpos]; simp
    rcases exec_isZeroBin_walk i false v hb1 hsp₁ hs₁p hs₁w htz_le (le_trans htz_le hbv)
        hcond with ⟨s₃, st₃, he₃, hst₃, hs₃b, hmod₃, hsp₃⟩
    have hr_ok : ({ r with ok := decide (bitsVal v = 0) } : SimReg) = { r with ok := false } := by
      simp [hzeq]
    rw [hr_ok]
    exact ⟨s₃, 1 + (st₁ + ((1 + 1) + st₃)), hact0.seq (he₁.seq he₃), by omega, hs₃b,
      hmod₀.trans (hmod₁.trans hmod₃), hsp₃⟩

/-- Copy binary bitlist from `src` onto clean tape `dst` (`src ≠ dst`). -/
@[expose] def copyBin {k : ℕ} (src dst : Fin k) : RegProg SimReg k Bool SimSym :=
  .seq (.act fun r _ w ↦ (r, w, .stay, fun j ↦ if j = src ∨ j = dst then .right else .stay))
    (.seq (.whileLoop (fun _ _ w ↦ (w src).isSome)
        (.act fun r _ w ↦ (r, Function.update w dst (w src), .stay,
          fun j ↦ if j = src ∨ j = dst then .right else .stay)))
      (.seq (walkBackSep src) (walkBackSep dst)))

private def copyPrefix (u : List Bool) (m : ℕ) (j : ℤ) : Option SimSym :=
  if j = -1 then some .sep
  else if 0 ≤ j ∧ j < (m : ℤ) then some (.bit (u.getD j.toNat false))
  else none

private lemma copyPrefix_zero (u : List Bool) : copyPrefix u 0 = encodeBits [] := by
  funext j; rw [encodeBits_def]; dsimp only [copyPrefix]; simp only [List.length_nil]
  split_ifs <;> first | rfl | omega

private lemma copyPrefix_len (u : List Bool) : copyPrefix u u.length = encodeBits u := by
  funext j; rw [encodeBits_def]; rfl

/-- Correctness of `copyBin`. -/
theorem exec_copyBin {k : ℕ} (src dst : Fin k) (hne : src ≠ dst) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} {u : List Bool}
    (hb : max 1 u.length ≤ bound) (hs : s.UsesSpace bound)
    (hsrc : HasBinAt s src u) (hdst : HasBinAt s dst []) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (copyBin src dst).Exec input (r, s) (r, s') steps bound ∧
      steps ≤ 6 * u.length + 8 ∧
      HasBinAt s' src u ∧ HasBinAt s' dst u ∧ OnlyModifies₂ src dst s s' ∧ s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := le_trans (le_max_left _ _) hb
  have hbu : u.length ≤ bound := le_trans (le_max_right _ _) hb
  let f₀ : RegTapeAction SimReg k Bool SimSym := fun r _ w ↦
    (r, w, .stay, fun j ↦ if j = src ∨ j = dst then .right else .stay)
  let s₀ := s.apply (f₀.toTapeAction r)
  have hs₀_sp : s₀.UsesSpace bound := fun j ↦ by
    by_cases hj : j = src ∨ j = dst
    · refine ⟨?_, fun p hp ↦ ?_⟩
      · rcases hj with rfl | rfl
        · simp [s₀, f₀, hsrc.1, HeadMove.toInt_right]
        · simp [s₀, f₀, hdst.1, HeadMove.toInt_right]
      · simp only [s₀, TapeState.apply_work, f₀, RegTapeAction.toTapeAction_apply,
          Function.update_eq_self]
        exact (hs j).2 p hp
    · refine ⟨?_, ?_⟩
      · simpa [s₀, f₀, hj, HeadMove.toInt_stay] using (hs j).1
      · intro p hp
        simpa [s₀, f₀, Function.update_eq_self] using (hs j).2 p hp
  have he₀ : (RegProg.act f₀).Exec input (r, s) (r, s₀) 1 bound :=
    RegProg.Exec.act hs hs₀_sp
  have hs₀_mod : OnlyModifies₂ src dst s s₀ := ⟨by
    simp [s₀, TapeState.apply_inPos, f₀, HeadMove.moveNat_stay],
    fun j hj1 hj2 ↦ ⟨by funext p; simp [s₀, f₀, Function.update_eq_self],
      by simp [s₀, f₀, hj1, hj2, HeadMove.toInt_stay]⟩⟩
  have hs₀_p1 : s₀.workPos src = 0 := by simp [s₀, f₀, hsrc.1, HeadMove.toInt_right]
  have hs₀_p2 : s₀.workPos dst = 0 := by simp [s₀, f₀, hdst.1, HeadMove.toInt_right]
  have hs₀_w1 : s₀.work src = encodeBits u := by
    funext p; simp [s₀, f₀, Function.update_eq_self, hsrc.2]
  have hs₀_w2 : s₀.work dst = copyPrefix u 0 := by
    funext p; simp [s₀, f₀, Function.update_eq_self, hdst.2, copyPrefix_zero]
  let cond : RegTapeTest SimReg k Bool SimSym := fun _ _ w ↦ (w src).isSome
  let fLoop : RegTapeAction SimReg k Bool SimSym := fun r _ w ↦
    (r, Function.update w dst (w src), .stay, fun j ↦ if j = src ∨ j = dst then .right else .stay)
  let Inv : RegState SimReg k Bool SimSym input → Prop := fun rs ↦
    ∃ m : ℕ, m ≤ u.length ∧ rs.2.workPos src = (m : ℤ) ∧ rs.2.workPos dst = (m : ℤ) ∧
      rs.2.work src = encodeBits u ∧ rs.2.work dst = copyPrefix u m ∧
      OnlyModifies₂ src dst s₀ rs.2 ∧ rs.1 = r ∧ rs.2.UsesSpace bound
  let Φ : RegState SimReg k Bool SimSym input → ℕ :=
    fun rs ↦ 2 * (u.length - (rs.2.workPos src).toNat)
  have hstep : ∀ rs, Inv rs →
      cond rs.1 (input[rs.2.inPos]?) (fun j ↦ rs.2.work j (rs.2.workPos j)) = true →
      ∃ rs' steps, (RegProg.act fLoop).Exec input rs rs' steps bound ∧ Inv rs' ∧
        steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r', s'⟩ ⟨m, hm, hm1, hm2, hwu, hwc, hmod, hreq, hsp⟩ hcond
    dsimp only at hm1 hm2 hwu hwc hmod hreq hsp
    have hmlt : m < u.length := by
      by_contra hge
      have hc : (s'.work src (s'.workPos src)).isSome = true := hcond
      rw [hm1, hwu, encodeBits_ge_len (by omega)] at hc; cases hc
    let s'' := s'.apply (fLoop.toTapeAction r')
    have hs''_sp : s''.UsesSpace bound := fun j ↦ by
      by_cases hj1 : j = src
      · subst hj1
        refine ⟨?_, fun p hp ↦ ?_⟩
        · have h1 : (m : ℤ) < u.length := by exact_mod_cast hmlt
          have h2 : (u.length : ℤ) ≤ bound := by exact_mod_cast hbu
          simp only [s'', TapeState.apply_workPos, fLoop, RegTapeAction.toTapeAction_apply,
            ↓reduceIte, true_or, hm1, HeadMove.toInt_right, abs_le]
          constructor <;> omega
        · simp only [s'', TapeState.apply_work, fLoop, RegTapeAction.toTapeAction_apply]
          rw [Function.update_of_ne hne, Function.update_eq_self]
          exact (hsp j).2 p hp
      · by_cases hj2 : j = dst
        · subst hj2
          refine ⟨?_, fun p hp ↦ ?_⟩
          · have h1 : (m : ℤ) < u.length := by exact_mod_cast hmlt
            have h2 : (u.length : ℤ) ≤ bound := by exact_mod_cast hbu
            simp only [s'', TapeState.apply_workPos, fLoop, RegTapeAction.toTapeAction_apply,
              ↓reduceIte, or_true, hm2, HeadMove.toInt_right, abs_le]
            constructor <;> omega
          · simp only [s'', TapeState.apply_work, fLoop, RegTapeAction.toTapeAction_apply,
              Function.update_self]
            by_cases hpm : p = s'.workPos j
            · subst hpm; have := (hsp j).1; omega
            · rw [Function.update_of_ne hpm]; exact (hsp j).2 p hp
        · refine ⟨?_, fun p hp ↦ ?_⟩
          · simp only [s'', TapeState.apply_workPos, fLoop, RegTapeAction.toTapeAction_apply,
              hj1, hj2, or_self, ↓reduceIte, HeadMove.toInt_stay, add_zero]
            exact (hsp j).1
          · simp only [s'', TapeState.apply_work, fLoop, RegTapeAction.toTapeAction_apply]
            rw [Function.update_of_ne hj2, Function.update_eq_self]
            exact (hsp j).2 p hp
    refine ⟨(r', s''), 1, ?_, ⟨m + 1, by omega, ?_, ?_, ?_, ?_, ?_, hreq, hs''_sp⟩, ?_⟩
    · have ha := RegProg.Exec.act (f := fLoop) hsp hs''_sp
      exact hreq ▸ ha
    · simp [s'', fLoop, hm1, HeadMove.toInt_right]
    · simp [s'', fLoop, hm2, HeadMove.toInt_right]
    · funext p
      simp only [s'', TapeState.apply_work, fLoop, RegTapeAction.toTapeAction_apply]
      rw [Function.update_of_ne hne, Function.update_eq_self, hwu]
    · funext p
      simp only [s'', TapeState.apply_work, fLoop, RegTapeAction.toTapeAction_apply,
        Function.update_self]
      rw [hwc, hm2, hm1, hwu, encodeBits_nat hmlt]
      by_cases hpm : p = (m : ℤ)
      · subst hpm; rw [Function.update_self]; dsimp only [copyPrefix]
        simp [show ¬ ((m : ℤ) = -1) by omega,
          show 0 ≤ (m : ℤ) ∧ (m : ℤ) < (m : ℤ) + 1 by omega, Int.toNat_natCast]
      · rw [Function.update_of_ne hpm]; dsimp only [copyPrefix]
        by_cases h1 : p = -1
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : 0 ≤ p ∧ p < (m : ℤ)
          · have h2' : 0 ≤ p ∧ p < (m : ℤ) + 1 := by omega
            simp [h2, h2']
          · have h2' : ¬ (0 ≤ p ∧ p < (m : ℤ) + 1) := by omega
            simp [h2, h2']
    · exact hmod.trans ⟨by simp [s'', fLoop, HeadMove.moveNat_stay],
        fun j hj1 hj2 ↦ ⟨by
          funext p; simp [s'', fLoop, Function.update_of_ne hj2, Function.update_eq_self],
          by simp [s'', fLoop, hj1, hj2, HeadMove.toInt_stay]⟩⟩
    · simp only [Φ, s'', TapeState.apply_workPos, fLoop, RegTapeAction.toTapeAction_apply,
        ↓reduceIte, true_or, hm1, HeadMove.toInt_right]
      omega
  rcases RegProg.Exec.while_potential Inv Φ (fun _ ⟨_, _, _, _, _, _, _, _, hsp⟩ ↦ hsp) hstep
      (2 * u.length) (r, s₀) (by simp [Φ, hs₀_p1])
      ⟨0, Nat.zero_le _, hs₀_p1, hs₀_p2, hs₀_w1, hs₀_w2, OnlyModifies₂.refl _ _ s₀, rfl,
        hs₀_sp⟩ with
    ⟨⟨r₁, s₁⟩, st₁, he₁, ⟨m, hm, hm1, hm2, hwu1, hwc1, hmod₁, hr₁, hsp₁⟩, hfalse, hst₁⟩
  dsimp only at hm1 hm2 hwu1 hwc1 hmod₁ hr₁ hsp₁
  have hmeq : m = u.length := by
    by_contra hne'
    have hmlt : m < u.length := by omega
    have hsome : cond r₁ (input[s₁.inPos]?) (fun j ↦ s₁.work j (s₁.workPos j)) = true := by
      dsimp only [cond]; rw [hm1, hwu1, encodeBits_nat hmlt]; rfl
    rw [hsome] at hfalse; cases hfalse
  subst hmeq; subst hr₁
  have hwc_eq : s₁.work dst = encodeBits u := by rw [hwc1, copyPrefix_len]
  rcases exec_walkBackSep src hb1 hsp₁ (encodeBits u) hwu1 encodeBits_sep (d := u.length + 1)
      (by rw [hm1]; omega) (fun n hn ↦ by
        by_cases h1 : (n : ℤ) = -1
        · omega
        · by_cases h2 : n < u.length
          · rw [encodeBits_nat h2]; simp
          · rw [encodeBits_ge_len (by omega)]; simp)
      (by omega) with ⟨s₂, st₂, he₂, hst₂, hs₂p, hs₂w, hmod₂, hsp₂⟩
  have hs₂_dst_p : s₂.workPos dst = (u.length : ℤ) := by rw [(hmod₂.2 dst hne.symm).2, hm2]
  have hs₂_dst_w : s₂.work dst = encodeBits u := by rw [(hmod₂.2 dst hne.symm).1, hwc_eq]
  rcases exec_walkBackSep dst hb1 hsp₂ (encodeBits u) hs₂_dst_w encodeBits_sep (d := u.length + 1)
      (by rw [hs₂_dst_p]; omega) (fun n hn ↦ by
        by_cases h1 : (n : ℤ) = -1
        · omega
        · by_cases h2 : n < u.length
          · rw [encodeBits_nat h2]; simp
          · rw [encodeBits_ge_len (by omega)]; simp)
      (by omega) with ⟨s₃, st₃, he₃, hst₃, hs₃p, hs₃w, hmod₃, hsp₃⟩
  have hs₃_src_p : s₃.workPos src = -1 := by rw [(hmod₃.2 src hne).2, hs₂p]
  have hs₃_src_w : s₃.work src = encodeBits u := by rw [(hmod₃.2 src hne).1, hs₂w]
  have hst₁' : st₁ ≤ 2 * u.length + 1 := by simpa [Φ, hs₀_p1] using hst₁
  refine ⟨s₃, 1 + (st₁ + (st₂ + st₃)), he₀.seq (he₁.seq (he₂.seq he₃)), ?_,
    ⟨hs₃_src_p, hs₃_src_w⟩, ⟨hs₃p, hs₃w⟩,
    hs₀_mod.trans (hmod₁.trans (hmod₂.onlyModifies₂_left.trans hmod₃.onlyModifies₂_right)), hsp₃⟩
  omega

@[simp] lemma incBin_entry {k : ℕ} (i : Fin k) :
    (incBin i).entry = some (.inl ()) := rfl

@[simp] lemma decOrZeroBin_entry {k : ℕ} (i : Fin k) :
    (decOrZeroBin i).entry = some (.inl ()) := rfl

@[simp] lemma incFencedBin_entry {k : ℕ} (i : Fin k) :
    (incFencedBin i).entry = some (.inl ()) := rfl

@[simp] lemma isZeroBin_entry {k : ℕ} (i : Fin k) :
    (isZeroBin i).entry = some (.inl ()) := rfl

@[simp] lemma copyBin_entry {k : ℕ} (src dst : Fin k) :
    (copyBin src dst).entry = some (.inl ()) := rfl

/-- Concrete non-vacuity witness exercising `incBin`, `copyBin`, `decOrZeroBin`, `isZeroBin`,
`clearBin`, and `incFencedBin` on 2 tapes. -/
private theorem witness_binaryTapeSubroutines :
    let input : List Bool := [true, false]
    let r₀ := SimReg.init
    let s₀ : TapeState 2 Bool SimSym input := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
    (∃ s₁ : TapeState 2 Bool SimSym input, ∃ st : ℕ,
      (RegProg.seq (initSepBin 0)
        (.seq (initSepBin 1)
          (.seq (incBin 0)
            (.seq (incBin 0)
              (.seq (copyBin 0 1)
                (.seq (decOrZeroBin 1)
                  (.seq (isZeroBin 1) (clearBin 1)))))))).Exec input (r₀, s₀)
        ({ r₀ with ok := false }, s₁) st 3 ∧
      HasBinAt s₁ 0 [false, true] ∧ HasBinAt s₁ 1 []) ∧
    (∃ s₂ s₃ : TapeState 2 Bool SimSym input, ∃ st₂ : ℕ,
      HasFencedBinAt s₂ 0 [false, false] ∧
      (incFencedBin 0).Exec input (r₀, s₂) ({ r₀ with ok := true }, s₃) st₂ 3 ∧
      HasFencedBinAt s₃ 0 [true, false]) := by
  intro input r₀ s₀
  refine ⟨?_, ?_⟩
  · have hs₀ : s₀.UsesSpace 3 := fun _ ↦ ⟨by simp [s₀], fun _ _ ↦ rfl⟩
    rcases exec_initSepBin (k := 2) 0 (r := r₀) (by omega) hs₀ rfl rfl with
      ⟨s1, he1, h10, hm1, hs1⟩
    have h1_1p : s1.workPos 1 = 0 := (hm1.2 1 (by decide)).2
    have h1_1w : s1.work 1 = fun _ ↦ none := (hm1.2 1 (by decide)).1
    rcases exec_initSepBin (k := 2) 1 (r := r₀) (by omega) hs1 h1_1p h1_1w with
      ⟨s2, he2, h21, hm2, hs2⟩
    have h20 : HasBinAt s2 0 [] := ⟨(hm2.2 0 (by decide)).2.trans h10.1,
      (hm2.2 0 (by decide)).1.trans h10.2⟩
    rcases exec_incBin 0 (r := r₀) (by decide) hs2 h20 with
      ⟨s3, st3, he3, _, _, h30, hm3, hs3⟩
    have h31 : HasBinAt s3 1 [] := ⟨(hm3.2 1 (by decide)).2.trans h21.1,
      (hm3.2 1 (by decide)).1.trans h21.2⟩
    rcases exec_incBin 0 (r := r₀) (by decide) hs3 h30 with
      ⟨s4, st4, he4, _, _, h40, hm4, hs4⟩
    have h41 : HasBinAt s4 1 [] := ⟨(hm4.2 1 (by decide)).2.trans h31.1,
      (hm4.2 1 (by decide)).1.trans h31.2⟩
    rcases exec_copyBin (0 : Fin 2) 1 (by decide) (by decide) hs4 h40 h41 with
      ⟨s5, st5, he5, _, h50, h51, hm5, hs5⟩
    rcases exec_decOrZeroBin 1 (r := r₀) (by decide) hs5 h51 with
      ⟨s6, st6, he6, _, _, h61, hm6, hs6⟩
    have h61' : HasBinAt s6 1 [true, false] := by simpa using h61
    have hr6 : ({ r₀ with ok := decide (0 < bitsVal (incBits (incBits []))) } : SimReg) =
        { r₀ with ok := true } := by simp
    rw [hr6] at he6
    rcases exec_isZeroBin 1 (r := { r₀ with ok := true }) (by decide) hs6 h61' with
      ⟨s7, st7, he7, _, h71, hm7, hs7⟩
    have hr7 : ({ { r₀ with ok := true } with ok := decide (bitsVal [true, false] = 0) } :
        SimReg) = { r₀ with ok := false } := by simp
    rw [hr7] at he7
    rcases exec_clearBin 1 (r := { r₀ with ok := false }) (by decide) hs7 h71 with
      ⟨s8, st8, he8, _, h81, hm8, _⟩
    have h80 : HasBinAt s8 0 [false, true] := by
      have hp : s8.workPos 0 = -1 := (hm8.2 0 (by decide)).2.trans
        ((hm7.2 0 (by decide)).2.trans ((hm6.2 0 (by decide)).2.trans h50.1))
      have hw : s8.work 0 = encodeBits [false, true] := by
        simpa using (hm8.2 0 (by decide)).1.trans
          ((hm7.2 0 (by decide)).1.trans ((hm6.2 0 (by decide)).1.trans h50.2))
      exact ⟨hp, hw⟩
    refine ⟨s8, _, he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq he8)))))),
      h80, h81⟩
  · let s₂ : TapeState 2 Bool SimSym input :=
      ⟨0, Nat.zero_le _, fun j ↦ if j = 0 then encodeFencedBits [false, false] else fun _ ↦ none,
        fun j ↦ if j = 0 then -1 else 0⟩
    have hs₂ : s₂.UsesSpace 3 := fun j ↦ by
      fin_cases j
      · have hfb := hasFencedBinAt_space (s := s₂) (i := 0) (v := [false, false]) ⟨rfl, rfl⟩
        exact ⟨hfb.1.trans (by simp), fun x hx ↦ hfb.2 x (lt_of_le_of_lt (by simp) hx)⟩
      · exact ⟨by simp [s₂], fun _ _ ↦ rfl⟩
    rcases exec_incFencedBin 0 (r := r₀) (by decide) hs₂ ⟨rfl, rfl⟩ with
      ⟨s₃, st₂, he₂, _, h30, _, _⟩
    have h30' : HasFencedBinAt s₃ 0 [true, false] := by
      rw [incFencedBits_def] at h30; simpa using h30
    have hr' : ({ r₀ with ok := decide (bitsVal [false, false] + 1 < 2 ^ ([false, false] :
        List Bool).length) } : SimReg) = { r₀ with ok := true } := by simp
    rw [hr'] at he₂
    exact ⟨s₂, s₃, st₂, ⟨rfl, rfl⟩, he₂, h30'⟩

end PaperLib.Computability.SchaeferHolantKernel
