module

public import PaperLib.Computability.Complexity.SmallSpaceFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Space Bit-State Iteration and Logarithmic-Space List Accessors

Generic simultaneous polynomial-time and small-space bit-state iteration combinators, together with
logarithmic-space random-access indexing into framed encoded lists (`encList`) and bounded
binary-to-unary decoding, proved under standard Lean axioms.

## Main definitions

This module introduces no new public carrier types; all theorems are formulated on
`Turing.MultiTapeTM.ComputableInTimeAndSpace`, `Turing.MultiTapeTM.ComputableInLogSpace`,
`Turing.MultiTapeTM.encList`, `Turing.MultiTapeTM.encBits`, `Turing.MultiTapeTM.encNat`, and
`Turing.MultiTapeTM.encUnary`.

## Main results

* `PaperLib.Computability.computableInTimeAndSpace_iterate_bits`,
  `PaperLib.Computability.computableInTimeAndSpace_iterate_logSpace_step`: polynomial-time,
  small-space bit-state iteration with logarithmic-space round, memory, and initialization bounds.
* `PaperLib.Computability.computableInLogSpace_dropFrame`,
  `PaperLib.Computability.computableInLogSpace_tailBits`,
  `PaperLib.Computability.computableInLogSpace_isEmptyBits`,
  `PaperLib.Computability.computableInLogSpace_bitsGetD`: logarithmic-space bit-word primitives.
* `PaperLib.Computability.computableInLogSpace_listGetD`: logarithmic-space random-access indexing
  `fun (l, i) ↦ l.getD i d` into any framed list encoding `encList enc`.
* `PaperLib.Computability.computableInLogSpace_binaryToUnary_of_lt`: logarithmic-space decoding
  from binary (`encNat`) to unary (`encUnary`) below a unary logarithmic-space upper bound.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Chapter 4 (`ISBN 978-0-521-42426-4`).
* M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning, 2013,
  Chapter 8 (`ISBN 978-1-133-18779-0`).
-/

public section

noncomputable section

namespace PaperLib.Computability

open Cslib Turing Turing.MultiTapeTM

/-! ### 1. Generic Small-Space Bit-State Iteration Combinators -/

private lemma natLog2_mono_sl {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)

private lemma exists_log_poly_bound_sl (p : Polynomial ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      (encNat (p.eval n + 1)).length ≤ C * (Nat.log2 n + 1) ∧
      Nat.log2 (p.eval n + 1) + 1 ≤ C * (Nat.log2 n + 1) := by
  have hpb : PolyBounded (fun n : ℕ ↦ n) (fun n ↦ p.eval n + 2) :=
    PolyBounded.of_polynomiallyBounded id
      ((poly_polynomiallyBounded p).add (PolynomiallyBounded.const 2))
  obtain ⟨T, hT, hle⟩ := hpb
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.mp hT
  refine ⟨Nat.size A + 2 * D + 2, by omega, fun n ↦ ?_⟩
  have hm : p.eval n + 2 ≤ A * (n + 1) ^ D := (hle n).trans (hAD n)
  have h1 : (encNat (p.eval n + 2)).length ≤
      (Nat.size A + 2 * D + 1) * (Nat.log2 n + 1) :=
    length_encNat_le_of_le_mul_pow hm
  have h2 : (Nat.size A + 2 * D + 1) * (Nat.log2 n + 1) ≤
      (Nat.size A + 2 * D + 2) * (Nat.log2 n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hle1 : (encNat (p.eval n + 1)).length ≤ (encNat (p.eval n + 2)).length :=
    length_encNat_mono (by omega)
  exact ⟨(hle1.trans h1).trans h2,
    ((log2_succ_le_length_encNat (p.eval n + 1)).trans h1).trans h2⟩

/-- **Polynomial-time, small-space bit-state iteration**: iterates a small-space step function
`step : List Bool × α → List Bool` for `rounds a` rounds starting from `initMem a`, where
`rounds`, `memBound`, and `initMem` are computable in logarithmic space and every intermediate
state has length at most `memBound a` and step space at most `sMax a`. -/
theorem computableInTimeAndSpace_iterate_bits {α : Type} {encA : α ↪ List Bool}
    {initMem : α → List Bool} {step : List Bool × α → List Bool}
    {rounds memBound : α → ℕ} {pStep : Polynomial ℕ}
    {sStep : List Bool × α → ℕ} {sMax : α → ℕ}
    (hrounds : ComputableInLogSpace rounds encA encUnary)
    (hmemBound : ComputableInLogSpace memBound encA encUnary)
    (hinit : ComputableInLogSpace initMem encA encBits)
    (hstep : ComputableInTimeAndSpace step (encPair encBits encA) encBits
      (fun p ↦ pStep.eval (encPair encBits encA p).length) sStep)
    (hinit_len : ∀ a, (initMem a).length ≤ memBound a)
    (htraj_len : ∀ a, ∀ k < rounds a,
      (step ((fun m ↦ step (m, a))^[k] (initMem a), a)).length ≤ memBound a)
    (htraj_space : ∀ a, ∀ k < rounds a,
      sStep ((fun m ↦ step (m, a))^[k] (initMem a), a) ≤ sMax a) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun a ↦ (fun m ↦ step (m, a))^[rounds a] (initMem a)) encA encBits
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (memBound a + sMax a + Nat.log2 (encA a).length + 1)) := by
  obtain ⟨k_s, Q_s, hfin_s, tm_s, htm_s⟩ := hstep
  let sStep' (p : List Bool × α) : ℕ :=
    min (sStep p) (k_s * pStep.eval (encPair encBits encA p).length + k_s)
  have hstep' : ComputableInTimeAndSpace step (encPair encBits encA) encBits
      (fun p ↦ pStep.eval (encPair encBits encA p).length) sStep' :=
    ⟨k_s, Q_s, hfin_s, tm_s, fun p ↦
      ⟨(htm_s p).1, (htm_s p).2.1, fun path ↦
        le_min ((htm_s p).2.2 path) ((htm_s p).space_linear.2.2 path)⟩⟩
  obtain ⟨pR, hpR⟩ := exists_poly_length_of_logSpace hrounds
  obtain ⟨pM, hpM⟩ := exists_poly_length_of_logSpace hmemBound
  let inLenBound (a : α) : ℕ := memBound a * 2 + 1 + (encA a).length
  let tBound (a : α) : ℕ := pStep.eval (inLenBound a)
  have hinLen_log : ComputableInLogSpace inLenBound encA encUnary :=
    ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryAdd
        (ComputableInLogSpace.unaryMulConst 2 hmemBound)
        (ComputableInLogSpace.const 1))
      (ComputableInLogSpace.bitsLength.comp
        ((ComputableInLogSpace.id (encIn := encA)).encoding_comp))
  have htB_log : ComputableInLogSpace tBound encA encUnary :=
    computableInLogSpace_polyEval hinLen_log pStep
  obtain ⟨pR_inO, hR_inO⟩ := computableInO_encNat_of_logSpace hrounds
  obtain ⟨pM_inO, hM_inO⟩ := computableInO_encNat_of_logSpace hmemBound
  obtain ⟨pT_inO, hT_inO⟩ := computableInO_encNat_of_logSpace htB_log
  obtain ⟨pInit, cInit, hInit_ts⟩ := computableInTimeAndSpace_of_logSpace hinit
  have hInit_inO : ComputableInO initMem encA encBits
      (fun a ↦ pInit.eval (encA a).length)
      (fun a ↦ cInit * (Nat.log2 (encA a).length + 1) + memBound a) :=
    ComputableInO.of_bounds hInit_ts 2
      (fun _ ↦ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun _ ↦ Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun a ↦ by dsimp only [encBits_apply]; have := hinit_len a; omega)
  let pInitAll : Polynomial ℕ := pR_inO + pM_inO + pT_inO + pInit + Polynomial.C 1
  let SAll (a : α) : ℕ := (cInit + 1) * (Nat.log2 (encA a).length + 1) + memBound a
  have hR_u : ComputableInO rounds encA encNat
      (fun a ↦ pInitAll.eval (encA a).length) SAll :=
    hR_inO.mono_le (fun a ↦ by simp only [pInitAll, Polynomial.eval_add]; omega)
      (fun a ↦ by
        have : Nat.log2 (encA a).length + 1 ≤ (cInit + 1) * (Nat.log2 (encA a).length + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        dsimp only [SAll]; omega)
  have hM_u : ComputableInO memBound encA encNat
      (fun a ↦ pInitAll.eval (encA a).length) SAll :=
    hM_inO.mono_le (fun a ↦ by simp only [pInitAll, Polynomial.eval_add]; omega)
      (fun a ↦ by
        have : Nat.log2 (encA a).length + 1 ≤ (cInit + 1) * (Nat.log2 (encA a).length + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        dsimp only [SAll]; omega)
  have hT_u : ComputableInO tBound encA encNat
      (fun a ↦ pInitAll.eval (encA a).length) SAll :=
    hT_inO.mono_le (fun a ↦ by simp only [pInitAll, Polynomial.eval_add]; omega)
      (fun a ↦ by
        have : Nat.log2 (encA a).length + 1 ≤ (cInit + 1) * (Nat.log2 (encA a).length + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        dsimp only [SAll]; omega)
  have hI_u : ComputableInO initMem encA encBits
      (fun a ↦ pInitAll.eval (encA a).length) SAll :=
    hInit_inO.mono_le (fun a ↦ by simp only [pInitAll, Polynomial.eval_add]; omega)
      (fun a ↦ by
        have := Nat.mul_le_mul_right (Nat.log2 (encA a).length + 1)
          (show cInit ≤ cInit + 1 by omega)
        dsimp only [SAll]; omega)
  have htraj_len_all : ∀ a k, k ≤ rounds a →
      ((fun m ↦ step (m, a))^[k] (initMem a)).length ≤ memBound a := by
    intro a k hk
    cases k with
    | zero => exact hinit_len a
    | succ k' =>
      rw [Function.iterate_succ_apply']
      exact htraj_len a k' hk
  let pIn : Polynomial ℕ := Polynomial.C 2 * pM + Polynomial.X + Polynomial.C 1
  let pT : Polynomial ℕ := pStep.comp pIn
  let pS : Polynomial ℕ := Polynomial.C k_s * pT + Polynomial.C k_s
  let sMaxCap (a : α) : ℕ := min (sMax a) (pS.eval (encA a).length)
  obtain ⟨cIter, hIter⟩ := computableInTimeAndSpace_iterateWithInput (sMax := sMaxCap)
    hR_u hT_u hM_u hI_u hstep'
    (fun a k hk ↦ by
      have hlen := htraj_len_all a k hk.le
      refine poly_eval_mono ?_ pStep
      rw [length_encPair, encBits_apply]
      dsimp only [inLenBound]; omega)
    hinit_len htraj_len
    (fun a k hk ↦ by
      refine le_min ((min_le_left _ _).trans (htraj_space a k hk)) ?_
      refine (min_le_right _ _).trans ?_
      have hlen := htraj_len_all a k hk.le
      have hm_le : memBound a ≤ pM.eval (encA a).length := by
        simpa [encUnary_apply] using hpM a
      have hpair_le :
          (encPair encBits encA ((fun m ↦ step (m, a))^[k] (initMem a), a)).length ≤
            pIn.eval (encA a).length := by
        rw [length_encPair, encBits_apply]
        simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
      have hpe := poly_eval_mono hpair_le pStep
      simp only [pS, pT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_C]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left k_s hpe) k_s)
  obtain ⟨C_R, _, hCR⟩ := exists_log_poly_bound_sl pR
  obtain ⟨C_M, _, hCM⟩ := exists_log_poly_bound_sl pM
  obtain ⟨C_T, _, hCT⟩ := exists_log_poly_bound_sl pT
  let lbEnv (n : ℕ) : ℕ :=
    (cInit + 1) * (n + 1) + pM.eval n + pS.eval n + pM.eval n +
      C_R * (n + 1) + C_T * (n + 1) + C_M * (n + 1) + (n + 2) + 1
  let tEnv (n : ℕ) : ℕ :=
    cIter * (pInitAll.eval n + (pR.eval n * (pT.eval n + 1) + 2) * (n + 1) * (lbEnv n) ^ 4)
  have hpb_t : PolynomiallyBounded tEnv := by
    have hl1 : PolynomiallyBounded (fun n ↦ n + 1) :=
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
    have hl2 : PolynomiallyBounded (fun n ↦ n + 2) :=
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 2)
    have hpb_lb : PolynomiallyBounded lbEnv :=
      (((((((((PolynomiallyBounded.const (cInit + 1)).mul hl1).add
        (poly_polynomiallyBounded pM)).add (poly_polynomiallyBounded pS)).add
        (poly_polynomiallyBounded pM)).add ((PolynomiallyBounded.const C_R).mul hl1)).add
        ((PolynomiallyBounded.const C_T).mul hl1)).add
        ((PolynomiallyBounded.const C_M).mul hl1)).add hl2).add
        (PolynomiallyBounded.const 1)
    exact (PolynomiallyBounded.const cIter).mul
      ((poly_polynomiallyBounded pInitAll).add
        (((((poly_polynomiallyBounded pR).mul
          ((poly_polynomiallyBounded pT).add (PolynomiallyBounded.const 1))).add
          (PolynomiallyBounded.const 2)).mul hl1).mul (hpb_lb.pow 4)))
  obtain ⟨pFinal, hpFinal⟩ := exists_poly_of_polyBounded
    (PolyBounded.of_polynomiallyBounded (fun a : α ↦ (encA a).length) hpb_t)
  refine ⟨pFinal, cIter * (cInit + C_R + C_T + C_M + 8),
    hIter.mono (fun a ↦ ?_) (fun a ↦ ?_)⟩
  · refine le_trans ?_ (hpFinal a)
    set n := (encA a).length
    have hr_le : rounds a ≤ pR.eval n := by simpa [encUnary_apply] using hpR a
    have hm_le : memBound a ≤ pM.eval n := by simpa [encUnary_apply] using hpM a
    have ht_le : tBound a ≤ pT.eval n := by
      dsimp only [tBound, pT]
      rw [Polynomial.eval_comp]
      refine poly_eval_mono ?_ pStep
      simp only [inLenBound, pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      dsimp only [n] at hm_le ⊢; omega
    have hlog_n : Nat.log2 n ≤ n := Nat.log2_le_self n
    have he_r : (encNat (rounds a + 1)).length ≤ C_R * (n + 1) :=
      (length_encNat_mono (Nat.add_le_add_right hr_le 1)).trans
        ((hCR n).1.trans (Nat.mul_le_mul_left C_R (by omega)))
    have he_t : (encNat (tBound a + 1)).length ≤ C_T * (n + 1) :=
      (length_encNat_mono (Nat.add_le_add_right ht_le 1)).trans
        ((hCT n).1.trans (Nat.mul_le_mul_left C_T (by omega)))
    have he_m : (encNat (memBound a + 1)).length ≤ C_M * (n + 1) :=
      (length_encNat_mono (Nat.add_le_add_right hm_le 1)).trans
        ((hCM n).1.trans (Nat.mul_le_mul_left C_M (by omega)))
    have he_n : (encNat (n + 1)).length ≤ n + 2 :=
      (length_encNat_le_log2 (le_refl (n + 1))).trans
        (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have hS_le : SAll a ≤ (cInit + 1) * (n + 1) + pM.eval n := by
      have := Nat.mul_le_mul_left (cInit + 1) (show Nat.log2 n + 1 ≤ n + 1 by omega)
      dsimp only [SAll, n] at *; omega
    have hsCap : sMaxCap a ≤ pS.eval n := min_le_right _ _
    have hlb : SAll a + sMaxCap a + memBound a + (encNat (rounds a + 1)).length +
        (encNat (tBound a + 1)).length + (encNat (memBound a + 1)).length +
        (encNat (n + 1)).length + 1 ≤ lbEnv n := by
      dsimp only [lbEnv]; omega
    dsimp only [tEnv]
    gcongr
  · set n := (encA a).length
    set L := Nat.log2 n + 1
    set U := memBound a + sMax a + Nat.log2 n + 1
    have hLU : L ≤ U := by dsimp only [L, U]; omega
    have hr_le : rounds a ≤ pR.eval n := by simpa [encUnary_apply] using hpR a
    have hm_le : memBound a ≤ pM.eval n := by simpa [encUnary_apply] using hpM a
    have ht_le : tBound a ≤ pT.eval n := by
      dsimp only [tBound, pT]
      rw [Polynomial.eval_comp]
      refine poly_eval_mono ?_ pStep
      simp only [inLenBound, pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      dsimp only [n] at hm_le ⊢; omega
    have he_r := ((length_encNat_mono (Nat.add_le_add_right hr_le 1)).trans (hCR n).1).trans
      (Nat.mul_le_mul_left C_R hLU)
    have he_t := ((length_encNat_mono (Nat.add_le_add_right ht_le 1)).trans (hCT n).1).trans
      (Nat.mul_le_mul_left C_T hLU)
    have he_m := ((length_encNat_mono (Nat.add_le_add_right hm_le 1)).trans (hCM n).1).trans
      (Nat.mul_le_mul_left C_M hLU)
    have he_n : (encNat (n + 1)).length ≤ 2 * L := by
      have h1 := length_encNat_le_log2_add_two (j := n + 1) (N := n) (le_refl _)
      dsimp only [L]; omega
    have hsCap : sMaxCap a ≤ sMax a := min_le_left _ _
    have hci : (cInit + 1) * L ≤ (cInit + 1) * U := Nat.mul_le_mul_left _ hLU
    have hdist : (cInit + C_R + C_T + C_M + 8) * U =
        (cInit + 1) * U + C_R * U + C_T * U + C_M * U + 7 * U := by ring
    exact (Nat.mul_le_mul_left cIter (by dsimp only [SAll, L, U, n] at *; omega)).trans_eq
      (Nat.mul_assoc _ _ _).symm

/-- Specialized bit-state iteration where the single-step transition is itself logarithmic-space. -/
theorem computableInTimeAndSpace_iterate_logSpace_step {α : Type} {encA : α ↪ List Bool}
    {initMem : α → List Bool} {step : List Bool × α → List Bool}
    {rounds memBound : α → ℕ}
    (hrounds : ComputableInLogSpace rounds encA encUnary)
    (hmemBound : ComputableInLogSpace memBound encA encUnary)
    (hinit : ComputableInLogSpace initMem encA encBits)
    (hstep : ComputableInLogSpace step (encPair encBits encA) encBits)
    (hinit_len : ∀ a, (initMem a).length ≤ memBound a)
    (htraj_len : ∀ a, ∀ k < rounds a,
      (step ((fun m ↦ step (m, a))^[k] (initMem a), a)).length ≤ memBound a) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun a ↦ (fun m ↦ step (m, a))^[rounds a] (initMem a)) encA encBits
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (memBound a + Nat.log2 (encA a).length + 1)) := by
  obtain ⟨pStep, cStep, hStep_ts⟩ := computableInTimeAndSpace_of_logSpace hstep
  obtain ⟨pM, hpM⟩ := exists_poly_length_of_logSpace hmemBound
  let pIn : Polynomial ℕ := Polynomial.C 2 * pM + Polynomial.X + Polynomial.C 2
  obtain ⟨C_In, _, hCIn⟩ := exists_log_poly_bound_sl pIn
  have htraj_all : ∀ a k, k ≤ rounds a →
      ((fun m ↦ step (m, a))^[k] (initMem a)).length ≤ memBound a := by
    intro a k hk
    cases k with
    | zero => exact hinit_len a
    | succ k' => rw [Function.iterate_succ_apply']; exact htraj_len a k' hk
  obtain ⟨pTime, cIter, hIter⟩ := computableInTimeAndSpace_iterate_bits
    (sMax := fun a ↦ cStep * C_In * (Nat.log2 (encA a).length + 1))
    hrounds hmemBound hinit hStep_ts hinit_len htraj_len
    (fun a k hk ↦ by
      have hlen := htraj_all a k hk.le
      have hm_le : memBound a ≤ pM.eval (encA a).length := by
        simpa [encUnary_apply] using hpM a
      have hpair : (encPair encBits encA ((fun m ↦ step (m, a))^[k] (initMem a), a)).length ≤
          pIn.eval (encA a).length + 1 := by
        rw [length_encPair, encBits_apply]
        simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]; omega
      have hlog := (Nat.add_le_add_right (natLog2_mono_sl hpair) 1).trans (hCIn (encA a).length).2
      exact (Nat.mul_le_mul_left cStep hlog).trans_eq (Nat.mul_assoc _ _ _).symm)
  refine ⟨pTime, cIter * (cStep * C_In + 1), hIter.mono (fun _ ↦ le_rfl) fun a ↦ ?_⟩
  set U := memBound a + Nat.log2 (encA a).length + 1
  have h1 : (cStep * C_In) * (Nat.log2 (encA a).length + 1) ≤ (cStep * C_In) * U :=
    Nat.mul_le_mul_left _ (by dsimp only [U]; omega)
  have hdist : (cStep * C_In + 1) * U = (cStep * C_In) * U + U := by ring
  exact (Nat.mul_le_mul_left cIter (by dsimp only [U] at *; omega)).trans_eq
    (Nat.mul_assoc _ _ _).symm

/-! ### 2. Logarithmic-Space Bit-Word Helpers, List Indexing, and Bounded Binary Decoding -/

/-- Dropping the leading framed prefix in logarithmic space. -/
theorem computableInLogSpace_dropFrame :
    ComputableInLogSpace dropFrame encBits encBits :=
  ComputableInLogSpace.of_dropFrame fun _ ↦ rfl

/-- Taking the tail of a bit word in logarithmic space. -/
theorem computableInLogSpace_tailBits :
    ComputableInLogSpace (List.tail : List Bool → List Bool) encBits encBits :=
  ComputableInLogSpace.of_tail fun _ ↦ rfl

/-- Emptiness test on bit words in logarithmic space. -/
theorem computableInLogSpace_isEmptyBits :
    ComputableInLogSpace (List.isEmpty : List Bool → Bool) encBits encBool :=
  ComputableInLogSpace.of_isEmpty fun _ ↦ rfl

/-- Random-access bit lookup `(w a).getD (idx a) false` in logarithmic space for unary `idx`. -/
theorem computableInLogSpace_bitsGetD {α : Type} {encA : α ↪ List Bool}
    {w : α → List Bool} {idx : α → ℕ}
    (hw : ComputableInLogSpace w encA encBits)
    (hidx : ComputableInLogSpace idx encA encUnary) :
    ComputableInLogSpace (fun a ↦ (w a).getD (idx a) false) encA encBool := by
  refine ((ComputableInLogSpace.optionGetD false).comp
    (computableInLogSpace_bitsGetElem?.comp
      (ComputableInLogSpace.pair hw (ComputableInLogSpace.unaryToBinary hidx)))).congr_fun
    fun a ↦ ?_
  simp [List.getD_eq_getElem?_getD]

private def frameEndMaskTransducer : Transducer Bool Bool where
  q₀ := true
  step q b :=
    if q then
      if b then (false, [false]) else (true, [true])
    else (true, [false])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private def frameEndMask (w : List Bool) : List Bool :=
  frameEndMaskTransducer.run true w

private lemma frameEndMask_frame_append (u rest : List Bool) :
    frameEndMask (frame u ++ rest) =
      List.replicate (2 * u.length) false ++ true :: frameEndMask rest := by
  induction u with
  | nil =>
    change frameEndMaskTransducer.run true (false :: rest) =
      true :: frameEndMaskTransducer.run true rest
    rw [Transducer.run_cons]
    rfl
  | cons b u ih =>
    change frameEndMaskTransducer.run true (true :: b :: (frame u ++ rest)) = _
    rw [Transducer.run_cons]
    change false :: frameEndMaskTransducer.run false (b :: (frame u ++ rest)) = _
    rw [Transducer.run_cons]
    change false :: false :: frameEndMask (frame u ++ rest) = _
    rw [ih]
    simp [List.length_cons, Nat.mul_add, List.replicate_succ]

private lemma computableInLogSpace_frameEndMask :
    ComputableInLogSpace frameEndMask encBits encBits :=
  frameEndMaskTransducer.computableInLogSpace fun _ ↦ rfl

private def frameIndex (w : List Bool) (p : ℕ) : ℕ :=
  (List.range p).countP fun j ↦ (frameEndMask w).getD j false

private lemma frameIndex_frame_append_lt (u rest : List Bool) {p : ℕ}
    (hp : p < (frame u).length) :
    frameIndex (frame u ++ rest) p = 0 := by
  rw [length_frame] at hp
  dsimp only [frameIndex]
  rw [frameEndMask_frame_append, List.countP_eq_zero]
  intro j hj
  rw [List.mem_range] at hj
  have hj' : j < 2 * u.length := by omega
  have hget : (List.replicate (2 * u.length) false ++ true :: frameEndMask rest).getD j false =
      false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj']),
      List.getElem?_replicate]
    simp [hj']
  rw [hget]
  simp

private lemma frameIndex_frame_append_add (u rest : List Bool) (q : ℕ) :
    frameIndex (frame u ++ rest) ((frame u).length + q) = 1 + frameIndex rest q := by
  set m := (frame u).length
  have hm : m = 2 * u.length + 1 := length_frame u
  dsimp only [frameIndex]
  rw [List.range_add, List.countP_append, frameEndMask_frame_append]
  have hfirst : (List.range m).countP
      (fun j ↦ (List.replicate (2 * u.length) false ++ true :: frameEndMask rest).getD j false) =
      1 := by
    rw [hm, List.range_succ, List.countP_append, List.countP_singleton]
    have h0 : (List.range (2 * u.length)).countP
        (fun j ↦ (List.replicate (2 * u.length) false ++ true :: frameEndMask rest).getD j false) =
        0 := by
      rw [List.countP_eq_zero]
      intro j hj
      rw [List.mem_range] at hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]),
        List.getElem?_replicate]
      simp [hj]
    have hlast : (List.replicate (2 * u.length) false ++ true :: frameEndMask rest).getD
        (2 * u.length) false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    rw [h0, hlast]; rfl
  have hsecond : ((List.range q).map (m + ·)).countP
      (fun j ↦ (List.replicate (2 * u.length) false ++ true :: frameEndMask rest).getD j false) =
      (List.range q).countP (fun j ↦ (frameEndMask rest).getD j false) := by
    rw [List.countP_map]
    refine List.countP_congr fun j _ ↦ ?_
    dsimp only [Function.comp_apply]
    have heq : List.replicate (2 * u.length) false ++ true :: frameEndMask rest =
        (List.replicate (2 * u.length) false ++ [true]) ++ frameEndMask rest := by simp
    rw [heq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hm])]
    have hsub : m + j - (List.replicate (2 * u.length) false ++ [true]).length = j := by
      simp [hm]
    rw [hsub, ← List.getD_eq_getElem?_getD]
  rw [hfirst, hsecond]

/-- Bit-level extraction of the `i`-th framed entry (still framed) from a concatenated stream of
framed bit words. -/
def extractFrameBits (w : List Bool) (i : ℕ) : List Bool :=
  ((List.range w.length).map fun p ↦
    if frameIndex w p = i then [w.getD p false] else []).flatten

private lemma extractFrameBits_frame_append_zero (u rest : List Bool) :
    extractFrameBits (frame u ++ rest) 0 = frame u := by
  set m := (frame u).length
  dsimp only [extractFrameBits]
  rw [List.length_append, List.range_add, List.map_append, List.flatten_append]
  have h1 : ((List.range m).map fun p ↦
      if frameIndex (frame u ++ rest) p = 0 then [(frame u ++ rest).getD p false] else []).flatten =
      frame u := by
    have hmap : ((List.range m).map fun p ↦
        if frameIndex (frame u ++ rest) p = 0 then [(frame u ++ rest).getD p false] else []) =
        (List.range m).map fun p ↦ [(frame u).getD p false] := by
      refine List.map_congr_left fun p hp ↦ ?_
      rw [List.mem_range] at hp
      rw [frameIndex_frame_append_lt u rest hp]
      simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hp]
    rw [hmap]
    have hmap1 : ∀ (xs : List Bool), (xs.map fun b ↦ [b]).flatten = xs := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simp [ih]
    have heq : (List.range m).map (fun p ↦ (frame u).getD p false) = frame u := by
      refine List.ext_getElem (by simp [m]) fun j hj1 hj2 ↦ ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    have hcomp : ((List.range m).map fun p ↦ [(frame u).getD p false]) =
        ((List.range m).map fun p ↦ (frame u).getD p false).map fun b ↦ [b] := by
      rw [List.map_map]; rfl
    rw [hcomp, heq, hmap1]
  have h2 : (((List.range rest.length).map (m + ·)).map fun p ↦
      if frameIndex (frame u ++ rest) p = 0 then [(frame u ++ rest).getD p false] else []).flatten =
      [] := by
    rw [List.flatten_eq_nil_iff]
    intro xs hxs
    rw [List.mem_map] at hxs
    obtain ⟨p, hp, rfl⟩ := hxs
    rw [List.mem_map] at hp
    obtain ⟨q, _, rfl⟩ := hp
    rw [frameIndex_frame_append_add]
    simp
  rw [h1, h2, List.append_nil]

private lemma extractFrameBits_frame_append_succ (u rest : List Bool) (i : ℕ) :
    extractFrameBits (frame u ++ rest) (i + 1) = extractFrameBits rest i := by
  set m := (frame u).length
  dsimp only [extractFrameBits]
  rw [List.length_append, List.range_add, List.map_append, List.flatten_append]
  have h1 : ((List.range m).map fun p ↦
      if frameIndex (frame u ++ rest) p = i + 1 then
        [(frame u ++ rest).getD p false] else []).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro xs hxs
    rw [List.mem_map] at hxs
    obtain ⟨p, hp, rfl⟩ := hxs
    rw [List.mem_range] at hp
    rw [frameIndex_frame_append_lt u rest hp]
    simp
  have h2 : (((List.range rest.length).map (m + ·)).map fun p ↦
      if frameIndex (frame u ++ rest) p = i + 1 then
        [(frame u ++ rest).getD p false] else []).flatten =
      ((List.range rest.length).map fun q ↦
        if frameIndex rest q = i then [rest.getD q false] else []).flatten := by
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    dsimp only [Function.comp_apply, m]
    simp only [frameIndex_frame_append_add,
      show (1 + frameIndex rest q = i + 1) ↔ frameIndex rest q = i by omega,
      List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right (frame u).length q),
      Nat.add_sub_cancel_left]
  rw [h1, h2, List.nil_append]

/-- Extracting the `i`-th framed entry from `encList enc l` recovers `frame (enc l[i])`. -/
theorem extractFrameBits_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    ∀ (i : ℕ) (hi : i < l.length),
      extractFrameBits (encList enc l) i = frame (enc l[i]) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    rw [encList_cons]
    cases i with
    | zero => exact extractFrameBits_frame_append_zero (enc x) (encList enc xs)
    | succ i' =>
      rw [extractFrameBits_frame_append_succ]
      exact ih i' (by simpa using hi)

/-- **Logarithmic-space random-access indexing into framed lists (`encList`)**:
given an encoded list `l : List α` and unary index `i : ℕ`, `l.getD i d` is computable in
logarithmic space. -/
theorem computableInLogSpace_listGetD {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInLogSpace (fun p : List α × ℕ ↦ p.1.getD p.2 d)
      (encPair (encList enc) encUnary) enc := by
  let encP := encPair (encList enc) encUnary
  have hl : ComputableInLogSpace (fun p : List α × ℕ ↦ p.1) encP (encList enc) :=
    ComputableInLogSpace.fst (encList enc) encUnary
  have hi : ComputableInLogSpace (fun p : List α × ℕ ↦ p.2) encP encUnary :=
    ComputableInLogSpace.snd (encList enc) encUnary
  have hw : ComputableInLogSpace (fun p : List α × ℕ ↦ encList enc p.1) encP encBits :=
    hl.encoding_comp
  have hwLen : ComputableInLogSpace (fun p : List α × ℕ ↦ (encList enc p.1).length) encP encUnary :=
    ComputableInLogSpace.bitsLength.comp hw
  have hmask : ComputableInLogSpace (fun p : List α × ℕ ↦ frameEndMask (encList enc p.1))
      encP encBits :=
    computableInLogSpace_frameEndMask.comp hw
  have hidx : ComputableInLogSpace
      (fun q : (List α × ℕ) × ℕ ↦ frameIndex (encList enc q.1.1) q.2)
      (encPair encP encUnary) encUnary :=
    computableInLogSpace_countP_range (ComputableInLogSpace.snd encP encUnary)
      (computableInLogSpace_bitsGetD
        ((hmask.comp (ComputableInLogSpace.fst encP encUnary)).comp
          (ComputableInLogSpace.fst (encPair encP encUnary) encUnary))
        (ComputableInLogSpace.snd (encPair encP encUnary) encUnary))
  have hpiece : ComputableInLogSpace
      (fun q : (List α × ℕ) × ℕ ↦
        if decide (frameIndex (encList enc q.1.1) q.2 = q.1.2) then
          [(encList enc q.1.1).getD q.2 false]
        else [])
      (encPair encP encUnary) encBits :=
    ComputableInLogSpace.ite
      (ComputableInLogSpace.unaryEq hidx (hi.comp (ComputableInLogSpace.fst encP encUnary)))
      ((computableInLogSpace_bitsGetD (hw.comp (ComputableInLogSpace.fst encP encUnary))
        (ComputableInLogSpace.snd encP encUnary)).encoding_comp)
      (ComputableInLogSpace.const [])
  have hextract : ComputableInLogSpace
      (fun p : List α × ℕ ↦ unframe (extractFrameBits (encList enc p.1) p.2)) encP encBits := by
    refine (ComputableInLogSpace.unframe.comp
      (computableInLogSpace_flatMapBits_range hwLen hpiece)).congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply, extractFrameBits]
    congr 2
    refine List.map_congr_left fun k _ ↦ ?_
    simp
  have hlt : ComputableInLogSpace (fun p : List α × ℕ ↦ decide (p.2 < p.1.length)) encP encBool :=
    ComputableInLogSpace.unaryLt hi (ComputableInLogSpace.listLength.comp hl)
  have hbits : ComputableInLogSpace
      (fun p : List α × ℕ ↦
        if decide (p.2 < p.1.length) then unframe (extractFrameBits (encList enc p.1) p.2)
        else enc d) encP encBits :=
    ComputableInLogSpace.ite hlt hextract (ComputableInLogSpace.const (enc d))
  refine hbits.congr fun ⟨l, i⟩ ↦ ?_
  change enc (l.getD i d) = _
  by_cases hi' : i < l.length
  · simp only [hi', decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
    rw [extractFrameBits_encList enc l i hi', unframe_frame]
    rfl
  · simp [hi', List.getD_eq_getElem?_getD]

/-- **Logarithmic-space bounded binary-to-unary decoding**: if `f : α → ℕ` is computable in
logarithmic space with binary output (`encNat`) and satisfies `f a < bound a` for a unary
logarithmic-space upper bound `bound : α → ℕ`, then `f` is also computable in logarithmic space
with unary output (`encUnary`). -/
theorem computableInLogSpace_binaryToUnary_of_lt {α : Type} {encA : α ↪ List Bool}
    {f bound : α → ℕ}
    (hf : ComputableInLogSpace f encA encNat)
    (hbound : ComputableInLogSpace bound encA encUnary)
    (hlt : ∀ a, f a < bound a) :
    ComputableInLogSpace f encA encUnary := by
  have hpred : ComputableInLogSpace
      (fun p : α × ℕ ↦ decide (encNat p.2 = encNat (f p.1)))
      (encPair encA encUnary) encBool :=
    computableInLogSpace_bitsEq.comp
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.snd encA encUnary)).encoding_comp)
        ((hf.comp (ComputableInLogSpace.fst encA encUnary)).encoding_comp))
  have hfilt := computableInLogSpace_filter_range hbound hpred
  refine ((ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp hfilt).congr_fun fun a ↦ ?_
  have hmem : (List.range (bound a)).filter (fun j ↦ decide (encNat j = encNat (f a))) = [f a] := by
    have hsplit : List.range (bound a) = List.range (f a) ++ f a ::
        (List.range (bound a - f a - 1)).map (f a + 1 + ·) := by
      have ha := hlt a
      conv_lhs => rw [show bound a = f a + (1 + (bound a - f a - 1)) by omega, List.range_add]
      rw [List.range_add, List.map_append, List.range_one, List.map_singleton, Nat.add_zero,
        List.singleton_append, List.map_map]
      congr 2
      refine List.map_congr_left fun j _ ↦ by dsimp only [Function.comp_apply]; omega
    rw [hsplit, List.filter_append, List.filter_cons]
    have h1 : (List.range (f a)).filter (fun j ↦ decide (encNat j = encNat (f a))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      rw [List.mem_range] at hj
      simp only [decide_eq_true_eq, encNat.injective.eq_iff]
      omega
    have h2 : ((List.range (bound a - f a - 1)).map (f a + 1 + ·)).filter
        (fun j ↦ decide (encNat j = encNat (f a))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      rw [List.mem_map] at hj
      obtain ⟨k, _, rfl⟩ := hj
      simp only [decide_eq_true_eq, encNat.injective.eq_iff]
      omega
    rw [h1, h2]
    simp
  dsimp only [Function.comp_apply]
  rw [hmem]
  rfl

/-- Number of completed framed entries in a bit word `w`. -/
def numFrames (w : List Bool) : ℕ :=
  (List.range w.length).countP fun j ↦ (frameEndMask w).getD j false

/-- An empty bit word contains zero completed frames. -/
@[simp] theorem numFrames_nil : numFrames [] = 0 := by rfl

/-- On `encList enc l`, `numFrames` equals `l.length`. -/
@[simp] theorem numFrames_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    numFrames (encList enc l) = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change frameIndex (frame (enc x) ++ encList enc xs) ((frame (enc x) ++ encList enc xs).length) =
      xs.length + 1
    rw [List.length_append, frameIndex_frame_append_add]
    have hih : frameIndex (encList enc xs) (encList enc xs).length = xs.length := ih
    omega

/-- Counting framed entries in a bit word is computable in logarithmic space (unary output). -/
theorem computableInLogSpace_numFrames :
    ComputableInLogSpace numFrames encBits encUnary :=
  computableInLogSpace_countP_range ComputableInLogSpace.bitsLength
    (computableInLogSpace_bitsGetD
      (computableInLogSpace_frameEndMask.comp (ComputableInLogSpace.fst encBits encUnary))
      (ComputableInLogSpace.snd encBits encUnary))

/-- Extracting and unframing the `i`-th framed entry from a bit word in logarithmic space. -/
theorem computableInLogSpace_unframeExtractFrameBits :
    ComputableInLogSpace (fun p : List Bool × ℕ ↦ unframe (extractFrameBits p.1 p.2))
      (encPair encBits encUnary) encBits := by
  let encP := encPair encBits encUnary
  have hw := ComputableInLogSpace.fst encBits encUnary
  have hi := ComputableInLogSpace.snd encBits encUnary
  have hwLen := ComputableInLogSpace.bitsLength.comp hw
  have hmask := computableInLogSpace_frameEndMask.comp hw
  have hidx : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ ↦ frameIndex q.1.1 q.2)
      (encPair encP encUnary) encUnary :=
    computableInLogSpace_countP_range (ComputableInLogSpace.snd encP encUnary)
      (computableInLogSpace_bitsGetD
        ((hmask.comp (ComputableInLogSpace.fst encP encUnary)).comp
          (ComputableInLogSpace.fst (encPair encP encUnary) encUnary))
        (ComputableInLogSpace.snd (encPair encP encUnary) encUnary))
  have hpiece : ComputableInLogSpace
      (fun q : (List Bool × ℕ) × ℕ ↦
        if decide (frameIndex q.1.1 q.2 = q.1.2) then [q.1.1.getD q.2 false] else [])
      (encPair encP encUnary) encBits :=
    ComputableInLogSpace.ite
      (ComputableInLogSpace.unaryEq hidx (hi.comp (ComputableInLogSpace.fst encP encUnary)))
      ((computableInLogSpace_bitsGetD (hw.comp (ComputableInLogSpace.fst encP encUnary))
        (ComputableInLogSpace.snd encP encUnary)).encoding_comp)
      (ComputableInLogSpace.const [])
  refine (ComputableInLogSpace.unframe.comp
    (computableInLogSpace_flatMapBits_range hwLen hpiece)).congr_fun fun p ↦ ?_
  dsimp only [Function.comp_apply, extractFrameBits]
  congr 2
  refine List.map_congr_left fun k _ ↦ ?_
  simp

/-- Bounded binary-to-unary decoding of a bit word below unary bound `B`. -/
def decodeNatLt (B : ℕ) (bits : List Bool) : ℕ :=
  ((List.range B).filter fun j ↦ decide (encNat j = bits)).headD 0

/-- Decoding `encNat n` with `n < B` recovers `n`. -/
theorem decodeNatLt_encNat {B n : ℕ} (h : n < B) : decodeNatLt B (encNat n) = n := by
  dsimp only [decodeNatLt]
  have hsplit : List.range B = List.range n ++ n :: (List.range (B - n - 1)).map (n + 1 + ·) := by
    conv_lhs => rw [show B = n + (1 + (B - n - 1)) by omega, List.range_add]
    rw [List.range_add, List.map_append, List.range_one, List.map_singleton, Nat.add_zero,
      List.singleton_append, List.map_map]
    congr 2
    refine List.map_congr_left fun j _ ↦ by dsimp only [Function.comp_apply]; omega
  rw [hsplit, List.filter_append, List.filter_cons]
  have h1 : (List.range n).filter (fun j ↦ decide (encNat j = encNat n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj; rw [List.mem_range] at hj
    simp only [decide_eq_true_eq, encNat.injective.eq_iff]; omega
  have h2 : ((List.range (B - n - 1)).map (n + 1 + ·)).filter
      (fun j ↦ decide (encNat j = encNat n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj; rw [List.mem_map] at hj; obtain ⟨k, _, rfl⟩ := hj
    simp only [decide_eq_true_eq, encNat.injective.eq_iff]; omega
  rw [h1, h2]
  simp

/-- Bounded binary-to-unary decoding `fun (B, bits) ↦ decodeNatLt B bits` is logarithmic-space. -/
theorem computableInLogSpace_decodeNatLt :
    ComputableInLogSpace (fun p : ℕ × List Bool ↦ decodeNatLt p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  let encP := encPair encUnary encBits
  have hB := ComputableInLogSpace.fst encUnary encBits
  have hbits := ComputableInLogSpace.snd encUnary encBits
  have hpred : ComputableInLogSpace
      (fun q : (ℕ × List Bool) × ℕ ↦ decide (encNat q.2 = q.1.2))
      (encPair encP encUnary) encBool :=
    computableInLogSpace_bitsEq.comp
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.snd encP encUnary)).encoding_comp)
        (hbits.comp (ComputableInLogSpace.fst encP encUnary)))
  exact (ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp
    (computableInLogSpace_filter_range hB hpred)

end PaperLib.Computability
