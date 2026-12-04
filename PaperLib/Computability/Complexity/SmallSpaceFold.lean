module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Computability.Complexity.LogSpaceRange
public import PaperLib.Computability.Complexity.SmallSpaceIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Space Bounded-Range Folds, Quantification, Counting, and Filtering

Simultaneous polynomial-time and small-space composition and fold combinators over a polynomially
bounded unary range `List.range (r a)` with read-only input `a`, built on top of
`PaperLib.Computability.computableInTimeAndSpace_iterateWithInput` and proved under standard Lean
axioms.

## Main definitions

This module introduces no new public carrier types; all theorems are stated directly on
`Turing.MultiTapeTM.ComputableInTimeAndSpace`, `Turing.MultiTapeTM.ComputableInLogSpace`, and
`Turing.MultiTapeTM.ComputableInO`.

## Main results

* `PaperLib.Computability.computableInTimeAndSpace_of_logSpace`,
  `PaperLib.Computability.exists_poly_length_of_logSpace`,
  `PaperLib.Computability.computableInLogSpace_polyEval`,
  `PaperLib.Computability.computableInO_encNat_of_logSpace`,
  `PaperLib.Computability.computableInTimeAndSpace_comp_logSpace`: polynomial-time, binary-encoding,
  and small-space composition bridges for logarithmic-space functions.
* `PaperLib.Computability.computableInTimeAndSpace_foldRange`: general small-space `List.foldl`
  over `List.range (r a)` with constant initial accumulator and read-only input.
* `PaperLib.Computability.computableInTimeAndSpace_all_range`,
  `PaperLib.Computability.computableInTimeAndSpace_any_range`: small-space universal and
  existential quantification over `List.range (r a)`.
* `PaperLib.Computability.computableInTimeAndSpace_countP_range`: small-space binary-output
  counting over `List.range (r a)`.
* `PaperLib.Computability.computableInTimeAndSpace_filter_range`: small-space filtering over
  `List.range (r a)` into `encList encNat`.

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

/-! ### 1. Polynomial and Logarithmic-Space Bridge Lemmas -/

/-- Monotonicity of `Polynomial.eval` on `ℕ`. -/
theorem poly_eval_mono {a b : ℕ} (hab : a ≤ b) (p : Polynomial ℕ) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

/-- Every `Polynomial ℕ` defines a `PolynomiallyBounded` function on `ℕ`. -/
theorem poly_polynomiallyBounded (p : Polynomial ℕ) :
    PolynomiallyBounded (fun n ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simpa [Polynomial.eval_add] using hp₁.add hp₂
  | monomial k c =>
    simpa [Polynomial.eval_monomial] using
      (PolynomiallyBounded.const c).mul (PolynomiallyBounded.id.pow k)

/-- Every `PolyBounded` function is bounded by a `Polynomial ℕ` in the size parameter. -/
theorem exists_poly_of_polyBounded {α : Type} {size f : α → ℕ}
    (h : PolyBounded size f) :
    ∃ p : Polynomial ℕ, ∀ a, f a ≤ p.eval (size a) := by
  obtain ⟨T, hT, hle⟩ := h
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hT
  refine ⟨Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ d, fun a ↦ ?_⟩
  refine (hle a).trans ?_
  simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add] using hcd (size a)

/-- Every `ComputableInLogSpace` function is realized by a single `ComputableInTimeAndSpace`
machine running in explicit polynomial time and logarithmic space. -/
theorem computableInTimeAndSpace_of_logSpace {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInLogSpace f encA encB) :
    ∃ (p : Polynomial ℕ) (c : ℕ),
      ComputableInTimeAndSpace f encA encB
        (fun a ↦ p.eval (encA a).length)
        (fun a ↦ c * (Nat.log2 (encA a).length + 1)) := by
  obtain ⟨t, c, ht, hcomp⟩ := hf.exists_polyBounded_time
  obtain ⟨p, hp⟩ := exists_poly_of_polyBounded ht
  exact ⟨p, c, hcomp.mono hp fun _ ↦ le_rfl⟩

/-- Every `ComputableInLogSpace` function has a `Polynomial ℕ` bound on its output length. -/
theorem exists_poly_length_of_logSpace {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInLogSpace f encA encB) :
    ∃ p : Polynomial ℕ, ∀ a, (encB (f a)).length ≤ p.eval (encA a).length :=
  exists_poly_of_polyBounded hf.polyBounded_length

/-- Evaluating any `p : Polynomial ℕ` on a logarithmic-space unary function is computable in
logarithmic space with unary output. -/
theorem computableInLogSpace_polyEval {α : Type} {encA : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInLogSpace f encA encUnary) (p : Polynomial ℕ) :
    ComputableInLogSpace (fun a ↦ p.eval (f a)) encA encUnary := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    refine (ComputableInLogSpace.unaryAdd hp₁ hp₂).congr_fun fun a ↦ ?_
    simp [Polynomial.eval_add]
  | monomial k c =>
    refine (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const c)
      (ComputableInLogSpace.unaryPowConst k hf)).congr_fun fun a ↦ ?_
    simp [Polynomial.eval_monomial]

/-- Upgrade a `ComputableInLogSpace` unary function (`encUnary`) into a `ComputableInO` binary
function (`encNat`) running in polynomial time and logarithmic space `Nat.log2 |encA a| + 1`. -/
theorem computableInO_encNat_of_logSpace {α : Type} {encA : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInLogSpace f encA encUnary) :
    ∃ p : Polynomial ℕ,
      ComputableInO f encA encNat
        (fun a ↦ p.eval (encA a).length)
        (fun a ↦ Nat.log2 (encA a).length + 1) := by
  have hbin : ComputableInLogSpace f encA encNat := ComputableInLogSpace.unaryToBinary hf
  obtain ⟨pT, cS, hcomp⟩ := computableInTimeAndSpace_of_logSpace hbin
  obtain ⟨T_u, hTu, hlen_u⟩ := hf.polyBounded_length
  obtain ⟨A, d, hAd⟩ := polynomiallyBounded_iff_le.mp hTu
  let K : ℕ := cS + 2 * (A + d + 2) + 2
  refine ⟨pT, ComputableInO.of_bounds hcomp K
    (fun _ ↦ (Nat.le_add_right _ 1).trans (Nat.le_mul_of_pos_left _ (by dsimp [K]; omega)))
    (fun a ↦ by
      have h1 : cS ≤ K := by dsimp [K]; omega
      calc cS * (Nat.log2 (encA a).length + 1)
          ≤ K * (Nat.log2 (encA a).length + 1) := Nat.mul_le_mul_right _ h1
        _ ≤ K * (Nat.log2 (encA a).length + 1 + 1) := Nat.mul_le_mul_left K (by omega))
    (fun a ↦ ?_)⟩
  have hfa : f a ≤ A * ((encA a).length + 1) ^ d := by
    have h1 : (encUnary (f a)).length ≤ T_u (encA a).length := hlen_u a
    rw [encUnary_apply, List.length_replicate] at h1
    exact h1.trans (hAd (encA a).length)
  have hpow_le : f a ≤ ((encA a).length + 2) ^ (A + d) := by
    have hA_le : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    have h2_le : 2 ≤ (encA a).length + 2 := by omega
    have hA_pow : A ≤ ((encA a).length + 2) ^ A :=
      hA_le.trans (Nat.pow_le_pow_left h2_le A)
    have hd_pow : ((encA a).length + 1) ^ d ≤ ((encA a).length + 2) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    calc f a ≤ A * ((encA a).length + 1) ^ d := hfa
      _ ≤ ((encA a).length + 2) ^ A * ((encA a).length + 2) ^ d :=
          Nat.mul_le_mul hA_pow hd_pow
      _ = ((encA a).length + 2) ^ (A + d) := (pow_add _ A d).symm
  have henc := length_encNat_le_of_le_pow_add_two hpow_le
  have hK_ge : A + d + 1 ≤ K := by dsimp [K]; omega
  exact henc.trans (Nat.mul_le_mul_right (Nat.log2 (encA a).length + 2) hK_ge)

private lemma natLog2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private lemma length_encNat_succ_le_two_log (L : ℕ) :
    (encNat (L + 1)).length ≤ 2 * (Nat.log2 L + 1) := by
  have h1 := length_encNat_le_log2 (le_refl (L + 1))
  have h2 : Nat.log2 (L + 1) ≤ Nat.log2 L + 1 := by
    rcases eq_or_ne L 0 with h0 | hne
    · simp [h0]
    · have hlt : L + 1 < 2 ^ (Nat.log2 L + 2) := by
        have := Nat.lt_log2_self (n := L)
        calc L + 1 ≤ 2 * L := by omega
          _ < 2 * 2 ^ (Nat.log2 L + 1) := by omega
          _ = 2 ^ (Nat.log2 L + 2) := by ring
      exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hlt)
  omega

private lemma exists_log_poly_bound (P : Polynomial ℕ) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧
      ∀ n : ℕ, (encNat (P.eval n + 1)).length ≤ C_P * (Nat.log2 n + 1) ∧
        Nat.log2 (P.eval n + 1) ≤ C_P * (Nat.log2 n + 1) := by
  have hp : PolynomiallyBounded (fun n ↦ P.eval n + 1) :=
    (poly_polynomiallyBounded P).add (PolynomiallyBounded.const 1)
  obtain ⟨A, d, hAd⟩ := polynomiallyBounded_iff_le.mp hp
  refine ⟨2 * (A + d + 2), by omega, fun n ↦ ?_⟩
  have hpow : P.eval n + 1 ≤ (n + 2) ^ (A + d) := by
    have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    have h2 : 2 ≤ n + 2 := by omega
    calc P.eval n + 1 ≤ A * (n + 1) ^ d := hAd n
      _ ≤ (n + 2) ^ A * (n + 2) ^ d :=
          Nat.mul_le_mul (hA.trans (Nat.pow_le_pow_left h2 A)) (Nat.pow_le_pow_left (by omega) d)
      _ = (n + 2) ^ (A + d) := (pow_add _ A d).symm
  have he := length_encNat_le_of_le_pow_add_two hpow
  have hl : Nat.log2 (P.eval n + 1) ≤ (encNat (P.eval n + 1)).length := by
    have hm := log2_succ_le_length_encNat (P.eval n)
    have hstep : Nat.log2 (P.eval n + 1) ≤ Nat.log2 (P.eval n) + 1 := by
      rcases eq_or_ne (P.eval n) 0 with hz | hnz
      · simp [hz]
      · have hlt2 : P.eval n < 2 ^ (Nat.log2 (P.eval n) + 1) := Nat.lt_log2_self
        have hlt3 : P.eval n + 1 < 2 ^ (Nat.log2 (P.eval n) + 2) := by
          calc P.eval n + 1 ≤ 2 * P.eval n := by omega
            _ < 2 * 2 ^ (Nat.log2 (P.eval n) + 1) := by omega
            _ = 2 ^ (Nat.log2 (P.eval n) + 2) := by ring
        exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hlt3)
    exact hstep.trans hm
  have hbound : (A + d + 1) * (Nat.log2 n + 2) ≤ (2 * (A + d + 2)) * (Nat.log2 n + 1) := by
    have hlog2 : Nat.log2 n + 2 ≤ 2 * (Nat.log2 n + 1) := by omega
    calc (A + d + 1) * (Nat.log2 n + 2)
        ≤ (A + d + 2) * (2 * (Nat.log2 n + 1)) := Nat.mul_le_mul (by omega) hlog2
      _ = (2 * (A + d + 2)) * (Nat.log2 n + 1) := by ring
  exact ⟨he.trans hbound, hl.trans (he.trans hbound)⟩

/-- **Composition of a polynomial-time, small-space function with a logarithmic-space argument
builder**: if `f : α → β` is computable in logarithmic space and `g : β → γ` is computable in
polynomial time `pG(|encB b|)` and space `sg b`, then `g ∘ f` is computable in polynomial time and
space `O(sg (f a) + log₂ |encA a| + 1)`. -/
theorem computableInTimeAndSpace_comp_logSpace {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : β → γ} {pG : Polynomial ℕ} {sg : β → ℕ}
    (hf : ComputableInLogSpace f encA encB)
    (hg : ComputableInTimeAndSpace g encB encC (fun b ↦ pG.eval (encB b).length) sg) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace (g ∘ f) encA encC
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (sg (f a) + Nat.log2 (encA a).length + 1)) := by
  obtain ⟨pF, cF, hF⟩ := computableInTimeAndSpace_of_logSpace hf
  obtain ⟨pFLen, hFLen⟩ := exists_poly_length_of_logSpace hf
  obtain ⟨k_g, Q_g, hfin_g, tm_g, htm_g⟩ := hg
  let sg' (b : β) : ℕ := min (sg b) (k_g * pG.eval (encB b).length + k_g)
  have hg' : ComputableInTimeAndSpace g encB encC (fun b ↦ pG.eval (encB b).length) sg' :=
    ⟨k_g, Q_g, hfin_g, tm_g, fun b ↦
      ⟨(htm_g b).1, (htm_g b).2.1, fun path ↦
        le_min ((htm_g b).2.2 path) ((htm_g b).space_linear.2.2 path)⟩⟩
  obtain ⟨cComp, hComp⟩ := hF.comp_space hg'
  obtain ⟨C_FL, _, hCFL⟩ := exists_log_poly_bound pFLen
  let pSG : Polynomial ℕ := Polynomial.C k_g * pG.comp pFLen + Polynomial.C (k_g + 4)
  let pTot : Polynomial ℕ :=
    Polynomial.C cComp *
      ((pG.comp pFLen + Polynomial.C 1) * (pF + Polynomial.C 1) *
        (Polynomial.X + Polynomial.C 1) ^ 2 *
        (Polynomial.C (cF + 4) * (Polynomial.X + Polynomial.C 1) + pSG + pFLen +
          Polynomial.C 4) ^ 3)
  refine ⟨pTot, (cComp + 1) * (cF + C_FL + 6), hComp.mono (fun a ↦ ?_) (fun a ↦ ?_)⟩
  · set L := (encA a).length
    have hfl : (encB (f a)).length ≤ pFLen.eval L := hFLen a
    have hgp := poly_eval_mono hfl pG
    have hsg_le : sg' (f a) ≤ pSG.eval L := by
      refine (min_le_right _ _).trans ?_
      simp only [pSG, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_C]
      have hmul := Nat.mul_le_mul_left k_g hgp
      omega
    have hlogL : Nat.log2 L + 1 ≤ L + 1 := Nat.add_le_add_right (Nat.log2_le_self L) 1
    have heL : (encNat (L + 1)).length ≤ L + 2 :=
      (length_encNat_le_log2 (le_refl (L + 1))).trans
        (Nat.add_le_add_right (Nat.log2_le_self (L + 1)) 1)
    have heB : (encNat ((encB (f a)).length + 1)).length ≤ pFLen.eval L + 2 :=
      (length_encNat_le_log2 (Nat.add_le_add_right hfl 1)).trans
        (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have hbase : cF * (Nat.log2 L + 1) + sg' (f a) + (encNat (L + 1)).length +
        (encNat ((encB (f a)).length + 1)).length + 1 ≤
        (cF + 4) * (L + 1) + pSG.eval L + pFLen.eval L + 4 := by
      have := Nat.mul_le_mul_left cF hlogL
      have : (cF + 4) * (L + 1) = cF * (L + 1) + 4 * (L + 1) := by ring
      omega
    dsimp only [pTot]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
    gcongr
  · set L := (encA a).length
    set U := sg (f a) + Nat.log2 L + 1
    have hLU : Nat.log2 L + 1 ≤ U := by dsimp [U]; omega
    have hsg_U : sg' (f a) ≤ U := (min_le_left _ _).trans (by dsimp [U]; omega)
    have heL := length_encNat_succ_le_two_log L
    have heB : (encNat ((encB (f a)).length + 1)).length ≤ C_FL * (Nat.log2 L + 1) :=
      (length_encNat_mono (Nat.add_le_add_right (hFLen a) 1)).trans (hCFL L).1
    have hinner : cF * (Nat.log2 L + 1) + sg' (f a) + (encNat (L + 1)).length +
        (encNat ((encB (f a)).length + 1)).length + 1 ≤ (cF + C_FL + 6) * U := by
      have h1 := Nat.mul_le_mul_left cF hLU
      have h2 := Nat.mul_le_mul_left C_FL hLU
      have : (cF + C_FL + 6) * U = cF * U + C_FL * U + 6 * U := by ring
      omega
    exact (Nat.mul_le_mul (Nat.le_succ cComp) hinner).trans_eq (Nat.mul_assoc _ _ _).symm

/-! ### 2. Zero-Space Framing Transducers -/

private def unframeHead : List Bool → List Bool
  | true :: b :: rest => b :: unframeHead rest
  | _ => []

private def afterFrameTail : List Bool → List Bool
  | true :: _ :: rest => afterFrameTail rest
  | false :: rest => rest
  | _ => []

private lemma unframeHead_frame_append (u v : List Bool) :
    unframeHead (frame u ++ v) = u := by
  induction u with
  | nil => rfl
  | cons b u ih => exact congrArg (b :: ·) ih

private lemma afterFrameTail_frame_append (u v : List Bool) :
    afterFrameTail (frame u ++ v) = v := by
  induction u with
  | nil => rfl
  | cons _ u ih => exact ih

private inductive FoldUnframeSt where
  | marker | bit | done
  deriving DecidableEq

private instance : Finite FoldUnframeSt :=
  Finite.of_surjective (fun i : Fin 3 ↦ [FoldUnframeSt.marker, .bit, .done][i]) fun q ↦ by
    cases q; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private def unframeHeadT : Transducer Bool FoldUnframeSt where
  q₀ := .marker
  step
    | .marker, true => (.bit, [])
    | .marker, false => (.done, [])
    | .bit, b => (.marker, [b])
    | .done, _ => (.done, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma unframeHeadT_run : ∀ w : List Bool,
    unframeHeadT.run .marker w = unframeHead w
  | [] => rfl
  | true :: [] => rfl
  | true :: b :: rest => by
      have hs1 : unframeHeadT.step .marker true = (.bit, []) := rfl
      have hs2 : unframeHeadT.step .bit b = (.marker, [b]) := rfl
      rw [Transducer.run_cons, hs1, List.nil_append, Transducer.run_cons, hs2,
        List.singleton_append, unframeHeadT_run rest]
      rfl
  | false :: rest => by
      have hdone : ∀ l, unframeHeadT.run .done l = [] := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a l ih =>
          have hs : unframeHeadT.step .done a = (.done, []) := rfl
          rw [Transducer.run_cons, hs, List.nil_append, ih]
      have hs : unframeHeadT.step .marker false = (.done, []) := rfl
      rw [Transducer.run_cons, hs, List.nil_append, hdone]
      rfl

private lemma computableInLogSpace_unframeHead :
    ComputableInLogSpace unframeHead encBits encBits :=
  unframeHeadT.computableInLogSpace fun w ↦ (unframeHeadT_run w).symm

private def afterFrameTailT : Transducer Bool FoldUnframeSt where
  q₀ := .marker
  step
    | .marker, true => (.bit, [])
    | .marker, false => (.done, [])
    | .bit, _ => (.marker, [])
    | .done, b => (.done, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma afterFrameTailT_run : ∀ w : List Bool,
    afterFrameTailT.run .marker w = afterFrameTail w
  | [] => rfl
  | true :: [] => rfl
  | true :: b :: rest => by
      have hs1 : afterFrameTailT.step .marker true = (.bit, []) := rfl
      have hs2 : afterFrameTailT.step .bit b = (.marker, []) := rfl
      rw [Transducer.run_cons, hs1, List.nil_append, Transducer.run_cons, hs2,
        List.nil_append, afterFrameTailT_run rest]
      rfl
  | false :: rest => by
      have hdone : ∀ l, afterFrameTailT.run .done l = l := fun l ↦ by
        induction l with
        | nil => rfl
        | cons x l ih =>
          have hs : afterFrameTailT.step .done x = (.done, [x]) := rfl
          rw [Transducer.run_cons, hs, List.singleton_append, ih]
      have hs : afterFrameTailT.step .marker false = (.done, []) := rfl
      rw [Transducer.run_cons, hs, List.nil_append, hdone]
      rfl

private lemma computableInLogSpace_afterFrameTail :
    ComputableInLogSpace afterFrameTail encBits encBits :=
  afterFrameTailT.computableInLogSpace fun w ↦ (afterFrameTailT_run w).symm

private lemma filter_range_encNat_eq_singleton {n k : ℕ} (hk : k < n) :
    ((List.range n).filter fun j ↦ decide (encNat j = encNat k)) = [k] := by
  have hiff : (fun j ↦ decide (encNat j = encNat k)) = (fun j ↦ decide (j = k)) := by
    funext j
    rw [decide_eq_decide]
    exact encNat.injective.eq_iff
  rw [hiff]
  have haux : ∀ (l : List ℕ), l.Nodup → k ∈ l →
      (l.filter fun j ↦ decide (j = k)) = [k] := by
    intro l hnd hm
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with rfl | hm_xs
      · rw [List.filter_cons, decide_eq_true rfl]
        simp only [↓reduceIte]
        congr 1
        rw [List.filter_eq_nil_iff]
        intro y hy hyk
        exact hx_not ((of_decide_eq_true hyk) ▸ hy)
      · rw [List.filter_cons, decide_eq_false (fun (hxk : x = k) ↦ hx_not (hxk ▸ hm_xs))]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hnd_xs hm_xs
  exact haux (List.range n) List.nodup_range (List.mem_range.mpr hk)

/-! ### 3. General Small-Space Range Fold Combinator -/

/-- **Simultaneous polynomial-time and small-space fold over `List.range (r a)` with read-only
input**: given a logarithmic-space unary range `r : α → ℕ`, a constant initial accumulator
`initAcc : List Bool`, a logarithmic-space unary accumulator length bound `accBound : α → ℕ`, and
a polynomial-time, small-space step function `fStep : (List Bool × α) × ℕ → List Bool`, computes
`(List.range (r a)).foldl (fun acc i ↦ fStep ((acc, a), i)) initAcc` in polynomial time and
work-tape space `O(accBound a + sMax a + log₂ |encA a| + 1)` without copying `encA a`. -/
theorem computableInTimeAndSpace_foldRange {α : Type} {encA : α ↪ List Bool}
    {r accBound : α → ℕ} {initAcc : List Bool}
    {fStep : (List Bool × α) × ℕ → List Bool}
    {pF : Polynomial ℕ} {sF : (List Bool × α) × ℕ → ℕ} {sMax : α → ℕ}
    (hr : ComputableInLogSpace r encA encUnary)
    (haccBound : ComputableInLogSpace accBound encA encUnary)
    (hf : ComputableInTimeAndSpace fStep (encPair (encPair encBits encA) encUnary) encBits
      (fun q ↦ pF.eval (encPair (encPair encBits encA) encUnary q).length) sF)
    (hinit_len : ∀ a, initAcc.length ≤ accBound a)
    (htraj_len : ∀ a, ∀ k < r a,
      (fStep (((List.range k).foldl (fun acc i ↦ fStep ((acc, a), i)) initAcc, a), k)).length ≤
        accBound a)
    (htraj_space : ∀ a, ∀ k < r a,
      sF (((List.range k).foldl (fun acc i ↦ fStep ((acc, a), i)) initAcc, a), k) ≤ sMax a) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun a ↦ (List.range (r a)).foldl (fun acc i ↦ fStep ((acc, a), i)) initAcc)
        encA encBits
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (accBound a + sMax a + Nat.log2 (encA a).length + 1)) := by
  obtain ⟨k_f, Q_f, hfin_f, tm_f, htm_f⟩ := hf
  let encQ := encPair (encPair encBits encA) encUnary
  let sF' (q : (List Bool × α) × ℕ) : ℕ := min (sF q) (k_f * pF.eval (encQ q).length + k_f)
  have hf' : ComputableInTimeAndSpace fStep encQ encBits (fun q ↦ pF.eval (encQ q).length) sF' :=
    ⟨k_f, Q_f, hfin_f, tm_f, fun q ↦
      ⟨(htm_f q).1, (htm_f q).2.1, fun path ↦
        le_min ((htm_f q).2.2 path) ((htm_f q).space_linear.2.2 path)⟩⟩
  let findIdx : List Bool × α → ℕ := fun p ↦
    ((List.range (r p.2)).filter fun j ↦ decide (encNat j = afterFrameTail p.1)).headD 0
  have hfindIdx : ComputableInLogSpace findIdx (encPair encBits encA) encUnary := by
    have hp := ComputableInLogSpace.fst (encPair encBits encA) encUnary
    have hj := ComputableInLogSpace.snd (encPair encBits encA) encUnary
    have haf := computableInLogSpace_afterFrameTail.comp
      ((ComputableInLogSpace.fst encBits encA).comp hp)
    have hcmp := computableInLogSpace_bitsEq.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.unaryToBinary hj) haf)
    exact (ComputableInLogSpace.listHeadD 0).comp
      (computableInLogSpace_filter_range (hr.comp (ComputableInLogSpace.snd encBits encA)) hcmp)
  let getArg : List Bool × α → (List Bool × α) × ℕ := fun p ↦
    ((unframeHead p.1, p.2), findIdx p)
  have hgetArg_log : ComputableInLogSpace getArg (encPair encBits encA) encQ :=
    ComputableInLogSpace.pair
      (ComputableInLogSpace.pair
        (computableInLogSpace_unframeHead.comp (ComputableInLogSpace.fst encBits encA))
        (ComputableInLogSpace.snd encBits encA))
      hfindIdx
  let getNextIdxBits : List Bool × α → List Bool := fun p ↦ encNat (findIdx p + 1)
  have hgetNext_log : ComputableInLogSpace getNextIdxBits (encPair encBits encA) encBits :=
    (ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryAdd hfindIdx (ComputableInLogSpace.const 1))).encoding_comp
  obtain ⟨pFComp, cFComp, hfComp⟩ := computableInTimeAndSpace_comp_logSpace hgetArg_log hf'
  obtain ⟨pArgLen, hArgLen⟩ := exists_poly_length_of_logSpace hgetArg_log
  obtain ⟨pNext, cNext, hgetNext⟩ := computableInTimeAndSpace_of_logSpace hgetNext_log
  obtain ⟨pR_poly, hpR_poly⟩ := exists_poly_length_of_logSpace hr
  obtain ⟨pAcc_poly, hpAcc_poly⟩ := exists_poly_length_of_logSpace haccBound
  have hfind_le : ∀ p : List Bool × α, findIdx p ≤ r p.2 := by
    intro p
    dsimp only [findIdx]
    cases h : ((List.range (r p.2)).filter fun j ↦ decide (encNat j = afterFrameTail p.1)) with
    | nil => simp
    | cons x xs =>
      have hx : x ∈ (List.range (r p.2)).filter fun j ↦
          decide (encNat j = afterFrameTail p.1) := by rw [h]; simp
      simp only [List.headD_cons]
      exact (List.mem_range.mp (List.mem_filter.mp hx).1).le
  have hnext_len : ∀ p : List Bool × α,
      (getNextIdxBits p).length ≤ Nat.log2 (pR_poly.eval (encA p.2).length + 1) + 2 := by
    intro p
    dsimp only [getNextIdxBits]
    have hr_le : r p.2 ≤ pR_poly.eval (encA p.2).length := by
      simpa [encUnary_apply] using hpR_poly p.2
    have h1 := length_encNat_le_log2
      (show findIdx p + 1 ≤ pR_poly.eval (encA p.2).length + 1 by have := hfind_le p; omega)
    omega
  let stepFn : List Bool × α → List Bool := fun p ↦
    encPair encBits encNat (fStep (getArg p), findIdx p + 1)
  have hstepComp : ∃ cStp : ℕ, ComputableInTimeAndSpace stepFn (encPair encBits encA) encBits
      (fun p ↦ cStp * (pFComp.eval (encPair encBits encA p).length + (fStep (getArg p)).length +
        pNext.eval (encPair encBits encA p).length + 4))
      (fun p ↦ cStp * (sF' (getArg p) + (fStep (getArg p)).length +
        Nat.log2 (encPair encBits encA p).length +
        Nat.log2 (pR_poly.eval (encA p.2).length + 1) + 4)) := by
    have hF_inO : ComputableInO (fStep ∘ getArg) (encPair encBits encA) encBits
        (fun p ↦ pFComp.eval (encPair encBits encA p).length + (fStep (getArg p)).length + 1)
        (fun p ↦ cFComp * (sF' (getArg p) + Nat.log2 (encPair encBits encA p).length + 1) +
          (fStep (getArg p)).length + 1) :=
      ComputableInO.of_bounds hfComp 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
        (fun _ ↦ by simp [encBits_apply]; omega)
    have hfr_lin : ComputableInO frame encBits encBits
        (fun w ↦ (encBits w).length) (fun w ↦ (encBits w).length) :=
      ComputableInO.of_linear (.of_frame (f := frame) fun _ ↦ rfl)
    have hL_inO := hfr_lin.comp_linear hF_inO
    have hR_inO : ComputableInO getNextIdxBits (encPair encBits encA) encBits
        (fun p ↦ pNext.eval (encPair encBits encA p).length)
        (fun p ↦ cNext * (Nat.log2 (encPair encBits encA p).length + 1) +
          Nat.log2 (pR_poly.eval (encA p.2).length + 1) + 2) :=
      ComputableInO.of_bounds hgetNext 2
        (fun _ ↦ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_left _ (by decide)))
        (fun _ ↦ Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by decide)))
        (fun p ↦ by have := hnext_len p; dsimp [encBits_apply]; omega)
    obtain ⟨cA, htmA, _⟩ := (ComputableInO.append (encOut := encBits) hL_inO hR_inO
      (g := stepFn) fun p ↦ by simp [stepFn, getNextIdxBits, encPair_apply, encBits_apply])
    let K : ℕ := (cA + 1) * (cFComp + cNext + 4)
    refine ⟨K, htmA.mono (fun p ↦ ?_) (fun p ↦ ?_)⟩
    · dsimp only [Function.comp_apply, K]
      have hK_ge : cA + 1 ≤ (cA + 1) * (cFComp + cNext + 4) := Nat.le_mul_of_pos_right _ (by omega)
      exact (Nat.mul_le_mul (Nat.le_succ cA) (by omega)).trans (Nat.mul_le_mul_right _ hK_ge)
    · dsimp only [Function.comp_apply, K]
      set U := sF' (getArg p) + (fStep (getArg p)).length +
        Nat.log2 (encPair encBits encA p).length + Nat.log2 (pR_poly.eval (encA p.2).length + 1) + 4
      have h1 : cFComp * (sF' (getArg p) + Nat.log2 (encPair encBits encA p).length + 1) ≤
          cFComp * U := Nat.mul_le_mul_left cFComp (by dsimp [U]; omega)
      have h2 : cNext * (Nat.log2 (encPair encBits encA p).length + 1) ≤ cNext * U :=
        Nat.mul_le_mul_left cNext (by dsimp [U]; omega)
      have h3 : (fStep (getArg p)).length + 1 +
          (Nat.log2 (pR_poly.eval (encA p.2).length + 1) + 2) + 1 ≤ 2 * U := by dsimp [U]; omega
      have h4 : (cFComp + cNext + 4) * U = cFComp * U + cNext * U + 4 * U := by ring
      exact (Nat.mul_le_mul (Nat.le_succ cA) (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm
  obtain ⟨cStp, hstep⟩ := hstepComp
  let accAt (a : α) (k : ℕ) : List Bool :=
    (List.range k).foldl (fun acc i ↦ fStep ((acc, a), i)) initAcc
  let initMem : α → List Bool := fun _ ↦ encPair encBits encNat (initAcc, 0)
  have htraj_eq : ∀ (a : α) (k : ℕ), k ≤ r a →
      (fun m ↦ stepFn (m, a))^[k] (initMem a) = encPair encBits encNat (accAt a k, k) := by
    intro a k hk
    induction k with
    | zero => simp [initMem, accAt]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
      set prev := encPair encBits encNat (accAt a k, k)
      have hacc_eq : unframeHead prev = accAt a k := by
        dsimp [prev]; rw [unframeHead_frame_append]
      have hidx_eq : findIdx (prev, a) = k := by
        dsimp only [findIdx]
        have haf : afterFrameTail prev = encNat k := by
          dsimp [prev]; rw [afterFrameTail_frame_append]
        rw [haf, filter_range_encNat_eq_singleton (Nat.lt_of_succ_le hk)]; rfl
      have harg_eq : getArg (prev, a) = ((accAt a k, a), k) := by simp [getArg, hacc_eq, hidx_eq]
      have hacc_succ : accAt a (k + 1) = fStep ((accAt a k, a), k) := by
        simp [accAt, List.range_succ]
      simp [stepFn, harg_eq, hidx_eq, hacc_succ]
  obtain ⟨pRounds, hrounds_inO⟩ := computableInO_encNat_of_logSpace hr
  let memB : α → ℕ := fun a ↦
    2 * accBound a + 1 + (encNat (pR_poly.eval (encA a).length + 1)).length + 4
  have hmemB_u : ComputableInLogSpace memB encA encUnary := by
    have hp1 := ComputableInLogSpace.unaryAdd
      (computableInLogSpace_polyEval
        (ComputableInLogSpace.bitsLength.comp
          ((ComputableInLogSpace.id (encIn := encA)).encoding_comp))
        pR_poly)
      (ComputableInLogSpace.const 1)
    have hbinLen := ComputableInLogSpace.bitsLength.comp
      ((ComputableInLogSpace.unaryToBinary hp1).encoding_comp)
    have h2acc := ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 2) haccBound)
      (ComputableInLogSpace.const 1)
    exact ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryAdd h2acc hbinLen)
      (ComputableInLogSpace.const 4)
  obtain ⟨pMemB, hmemB_inO⟩ := computableInO_encNat_of_logSpace hmemB_u
  have haccAt_len : ∀ a, ∀ k ≤ r a, (accAt a k).length ≤ accBound a := by
    intro a k hk
    cases k with
    | zero => exact hinit_len a
    | succ k =>
      have hsucc : accAt a (k + 1) = fStep ((accAt a k, a), k) := by
        simp [accAt, List.range_succ]
      rw [hsucc]; exact htraj_len a k (Nat.lt_of_succ_le hk)
  have hmem_len_le : ∀ a, ∀ k ≤ r a,
      (encPair encBits encNat (accAt a k, k)).length ≤ memB a := by
    intro a k hk
    have hr_le : r a ≤ pR_poly.eval (encA a).length := by simpa [encUnary_apply] using hpR_poly a
    have hk_enc := length_encNat_mono (show k ≤ pR_poly.eval (encA a).length + 1 by omega)
    have ha_len := haccAt_len a k hk
    simp only [length_encPair, encBits_apply, memB]; omega
  let pInLen : Polynomial ℕ :=
    Polynomial.C 4 * pAcc_poly + Polynomial.C 2 * pR_poly + Polynomial.X + Polynomial.C 20
  have hpInLen : ∀ a, ∀ m : List Bool, m.length ≤ memB a →
      (encPair encBits encA (m, a)).length ≤ pInLen.eval (encA a).length := by
    intro a m hm
    have hacc_le : accBound a ≤ pAcc_poly.eval (encA a).length := by
      simpa [encUnary_apply] using hpAcc_poly a
    have h1 : (encNat (pR_poly.eval (encA a).length + 1)).length ≤
        pR_poly.eval (encA a).length + 2 := by
      have := length_encNat_le_log2 (le_refl (pR_poly.eval (encA a).length + 1))
      have := Nat.log2_le_self (pR_poly.eval (encA a).length + 1); omega
    simp only [pInLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, length_encPair, encBits_apply]
    dsimp only [memB] at hm; omega
  let pQLen : Polynomial ℕ := pArgLen.comp pInLen
  let pSf : Polynomial ℕ := Polynomial.C k_f * pF.comp pQLen + Polynomial.C k_f
  let pStep : Polynomial ℕ :=
    Polynomial.C cStp * (pFComp.comp pInLen + pAcc_poly + pNext.comp pInLen + Polynomial.C 4)
  have htBound_u : ComputableInLogSpace (fun a ↦ pStep.eval (encA a).length) encA encUnary :=
    computableInLogSpace_polyEval
      (ComputableInLogSpace.bitsLength.comp
        ((ComputableInLogSpace.id (encIn := encA)).encoding_comp))
      pStep
  obtain ⟨pTB, htBound_inO⟩ := computableInO_encNat_of_logSpace htBound_u
  have hinit_inO : ComputableInO initMem encA encBits (fun a ↦ (encA a).length) (fun _ ↦ 0) :=
    ComputableInO.constZero (encIn := encA) (encMid := encBits)
      (encPair encBits encNat (initAcc, 0))
  let pInitAll : Polynomial ℕ := pRounds + pTB + pMemB + Polynomial.X + Polynomial.C 2
  let SInitAll : α → ℕ := fun a ↦ Nat.log2 (encA a).length + 1
  have hrounds_u : ComputableInO r encA encNat (fun a ↦ pInitAll.eval (encA a).length) SInitAll :=
    hrounds_inO.mono_le (fun a ↦ by simp [pInitAll]; omega) (fun _ ↦ le_rfl)
  have htB_u : ComputableInO (fun a ↦ pStep.eval (encA a).length) encA encNat
      (fun a ↦ pInitAll.eval (encA a).length) SInitAll :=
    htBound_inO.mono_le (fun a ↦ by simp [pInitAll]; omega) (fun _ ↦ le_rfl)
  have hmB_u : ComputableInO memB encA encNat (fun a ↦ pInitAll.eval (encA a).length) SInitAll :=
    hmemB_inO.mono_le (fun a ↦ by simp [pInitAll]; omega) (fun _ ↦ le_rfl)
  have hinit_u : ComputableInO initMem encA encBits
      (fun a ↦ pInitAll.eval (encA a).length) SInitAll :=
    hinit_inO.mono_le (fun a ↦ by simp [pInitAll]; omega) (fun _ ↦ Nat.zero_le _)
  obtain ⟨C_R, _, hCR⟩ := exists_log_poly_bound pR_poly
  obtain ⟨C_In, _, hCIn⟩ := exists_log_poly_bound pInLen
  obtain ⟨C_Stp, _, hCStp⟩ := exists_log_poly_bound pStep
  let sMaxCap (a : α) : ℕ := min (sMax a) (pSf.eval (encA a).length)
  let sMaxFn : α → ℕ := fun a ↦
    cStp * (sMaxCap a + accBound a + (C_R + C_In + 8) * (Nat.log2 (encA a).length + 1))
  obtain ⟨cIter, hIter⟩ := computableInTimeAndSpace_iterateWithInput (sMax := sMaxFn)
    hrounds_u htB_u hmB_u hinit_u hstep
    (fun a k hk ↦ by
      rw [htraj_eq a k hk.le]
      set m_k := encPair encBits encNat (accAt a k, k)
      have harg_k : getArg (m_k, a) = ((accAt a k, a), k) := by
        have hu : unframeHead m_k = accAt a k := by
          dsimp [m_k]; rw [unframeHead_frame_append]
        have hi : findIdx (m_k, a) = k := by
          have haf : afterFrameTail m_k = encNat k := by
            dsimp [m_k]; rw [afterFrameTail_frame_append]
          dsimp only [findIdx]; rw [haf, filter_range_encNat_eq_singleton hk]; rfl
        simp [getArg, hu, hi]
      have hin_le := hpInLen a m_k (hmem_len_le a k hk.le)
      have hfl_le : (fStep (getArg (m_k, a))).length ≤ pAcc_poly.eval (encA a).length := by
        rw [harg_k]
        exact (htraj_len a k hk).trans (by simpa [encUnary_apply] using hpAcc_poly a)
      have hp1 := poly_eval_mono hin_le pFComp
      have hp2 := poly_eval_mono hin_le pNext
      simp only [pStep, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_comp,
        Polynomial.eval_C]
      exact Nat.mul_le_mul_left cStp (by omega))
    (fun a ↦ hmem_len_le a 0 (Nat.zero_le _))
    (fun a k hk ↦ by
      have h1 := htraj_eq a (k + 1) hk
      rw [Function.iterate_succ_apply'] at h1
      rw [h1]; exact hmem_len_le a (k + 1) hk)
    (fun a k hk ↦ by
      rw [htraj_eq a k hk.le]
      set m_k := encPair encBits encNat (accAt a k, k)
      have harg_k : getArg (m_k, a) = ((accAt a k, a), k) := by
        have hu : unframeHead m_k = accAt a k := by
          dsimp [m_k]; rw [unframeHead_frame_append]
        have hi : findIdx (m_k, a) = k := by
          have haf : afterFrameTail m_k = encNat k := by
            dsimp [m_k]; rw [afterFrameTail_frame_append]
          dsimp only [findIdx]; rw [haf, filter_range_encNat_eq_singleton hk]; rfl
        simp [getArg, hu, hi]
      have hin_le := hpInLen a m_k (hmem_len_le a k hk.le)
      have hq_len : (encQ (getArg (m_k, a))).length ≤ pQLen.eval (encA a).length := by
        dsimp only [pQLen]; rw [Polynomial.eval_comp]
        exact (hArgLen (m_k, a)).trans (poly_eval_mono hin_le pArgLen)
      have hsf_k : sF' (getArg (m_k, a)) ≤ sMaxCap a := by
        refine le_min ((min_le_left _ _).trans (harg_k ▸ htraj_space a k hk)) ?_
        refine (min_le_right _ _).trans ?_
        simp only [pSf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_C]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left k_f (poly_eval_mono hq_len pF)) k_f
      have hfl_k : (fStep (getArg (m_k, a))).length ≤ accBound a := harg_k ▸ htraj_len a k hk
      have hlog_in := (natLog2_mono (hin_le.trans (Nat.le_succ _))).trans (hCIn (encA a).length).2
      have hlog_r := (hCR (encA a).length).2
      dsimp only [sMaxFn]
      refine Nat.mul_le_mul_left cStp ?_
      have : (C_R + C_In + 8) * (Nat.log2 (encA a).length + 1) =
          C_R * (Nat.log2 (encA a).length + 1) + C_In * (Nat.log2 (encA a).length + 1) +
          8 * (Nat.log2 (encA a).length + 1) := by ring
      omega)
  obtain ⟨pFin, cFin, hUnf⟩ := computableInTimeAndSpace_of_logSpace computableInLogSpace_unframeHead
  obtain ⟨cComp, hFinalComp⟩ := hIter.comp_space hUnf
  have hfn_eq : (unframeHead ∘ fun a ↦ (fun m ↦ stepFn (m, a))^[r a] (initMem a)) =
      (fun a ↦ accAt a (r a)) := by
    funext a
    dsimp only [Function.comp_apply]
    rw [htraj_eq a (r a) le_rfl, encPair_apply, unframeHead_frame_append, encBits_apply]
  let sMaxEnv (n : ℕ) : ℕ :=
    cStp * (pSf.eval n + pAcc_poly.eval n + (C_R + C_In + 8) * (n + 1))
  let memBEnv (n : ℕ) : ℕ := 2 * pAcc_poly.eval n + C_R * (n + 1) + 12
  let lbEnv (n : ℕ) : ℕ :=
    (n + 1) + sMaxEnv n + memBEnv n + C_R * (n + 1) + C_Stp * (n + 1) +
      (memBEnv n + 2) + (n + 2) + 4
  let tIterEnv (n : ℕ) : ℕ :=
    cIter * (pInitAll.eval n + (pR_poly.eval n * (pStep.eval n + 1) + 2) * (n + 1) *
      (lbEnv n) ^ 4)
  let tFinalEnv (n : ℕ) : ℕ :=
    cComp * ((pFin.eval (memBEnv n) + 1) * (tIterEnv n + 1) * (n + 1) ^ 2 *
      (cIter * lbEnv n + cFin * (memBEnv n + 1) + (n + 2) + (memBEnv n + 2) + 2) ^ 3)
  have hpb_env : PolynomiallyBounded tFinalEnv := by
    have hl1 : PolynomiallyBounded (fun n ↦ n + 1) :=
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
    have hl2 : PolynomiallyBounded (fun n ↦ n + 2) :=
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 2)
    have hpb_sMax : PolynomiallyBounded sMaxEnv :=
      (PolynomiallyBounded.const cStp).mul
        (((poly_polynomiallyBounded pSf).add (poly_polynomiallyBounded pAcc_poly)).add
          ((PolynomiallyBounded.const _).mul hl1))
    have hpb_memB : PolynomiallyBounded memBEnv :=
      (((PolynomiallyBounded.const 2).mul (poly_polynomiallyBounded pAcc_poly)).add
        ((PolynomiallyBounded.const C_R).mul hl1)).add (PolynomiallyBounded.const 12)
    have hpb_lb : PolynomiallyBounded lbEnv :=
      ((((((hl1.add hpb_sMax).add hpb_memB).add ((PolynomiallyBounded.const C_R).mul hl1)).add
        ((PolynomiallyBounded.const C_Stp).mul hl1)).add
        (hpb_memB.add (PolynomiallyBounded.const 2))).add hl2).add (PolynomiallyBounded.const 4)
    have hpb_tIter : PolynomiallyBounded tIterEnv :=
      (PolynomiallyBounded.const cIter).mul
        ((poly_polynomiallyBounded pInitAll).add
          (((((poly_polynomiallyBounded pR_poly).mul
            ((poly_polynomiallyBounded pStep).add (PolynomiallyBounded.const 1))).add
            (PolynomiallyBounded.const 2)).mul hl1).mul (hpb_lb.pow 4)))
    have hpb_sp : PolynomiallyBounded (fun n ↦
        cIter * lbEnv n + cFin * (memBEnv n + 1) + (n + 2) + (memBEnv n + 2) + 2) :=
      (((((PolynomiallyBounded.const cIter).mul hpb_lb).add
        ((PolynomiallyBounded.const cFin).mul (hpb_memB.add (PolynomiallyBounded.const 1)))).add
        hl2).add (hpb_memB.add (PolynomiallyBounded.const 2))).add (PolynomiallyBounded.const 2)
    exact (PolynomiallyBounded.const cComp).mul
      (((((poly_polynomiallyBounded pFin).comp hpb_memB |>.add (PolynomiallyBounded.const 1)).mul
        (hpb_tIter.add (PolynomiallyBounded.const 1))).mul (hl1.pow 2)).mul (hpb_sp.pow 3))
  obtain ⟨pFinal, hpFinal⟩ := exists_poly_of_polyBounded
    (PolyBounded.of_polynomiallyBounded (fun a : α ↦ (encA a).length) hpb_env)
  obtain ⟨C_MB, _, hCMB⟩ := exists_log_poly_bound
    (Polynomial.C 2 * pAcc_poly + Polynomial.C C_R * (Polynomial.X + Polynomial.C 1) +
      Polynomial.C 12)
  set cSp : ℕ :=
    (cComp + 1) * ((cIter + 1) * (cStp * (C_R + C_In + 12) + 2 * C_R + C_Stp + C_MB + 20) +
      cFin * C_MB + C_MB + 12)
  have hcomp_eq : ComputableInTimeAndSpace (fun a ↦ accAt a (r a)) encA encBits _ _ :=
    hfn_eq ▸ hFinalComp
  refine ⟨pFinal, cSp, hcomp_eq.mono (fun a ↦ ?_) (fun a ↦ ?_)⟩
  · refine le_trans ?_ (hpFinal a)
    set n := (encA a).length
    have hr_le : r a ≤ pR_poly.eval n := by simpa [encUnary_apply] using hpR_poly a
    have hacc_le : accBound a ≤ pAcc_poly.eval n := by simpa [encUnary_apply] using hpAcc_poly a
    have hlog_n : Nat.log2 n ≤ n := Nat.log2_le_self n
    have hmemB_le : memB a ≤ memBEnv n := by
      have h1 := (hCR n).1
      have : C_R * (Nat.log2 n + 1) ≤ C_R * (n + 1) := Nat.mul_le_mul_left C_R (by omega)
      dsimp only [memB, memBEnv, n] at *; omega
    have hfinal_len : ((fun m ↦ stepFn (m, a))^[r a] (initMem a)).length ≤ memBEnv n := by
      rw [htraj_eq a (r a) le_rfl]; exact (hmem_len_le a (r a) le_rfl).trans hmemB_le
    have hsMax_le : sMaxFn a ≤ sMaxEnv n := by
      dsimp only [sMaxFn, sMaxEnv, sMaxCap]
      have := min_le_right (sMax a) (pSf.eval n)
      have := Nat.mul_le_mul_left (C_R + C_In + 8) (show Nat.log2 n + 1 ≤ n + 1 by omega)
      exact Nat.mul_le_mul_left cStp (by dsimp only [n] at *; omega)
    have he_r : (encNat (r a + 1)).length ≤ C_R * (n + 1) :=
      (length_encNat_mono (Nat.add_le_add_right hr_le 1)).trans
        ((hCR n).1.trans (Nat.mul_le_mul_left C_R (by omega)))
    have he_st : (encNat (pStep.eval n + 1)).length ≤ C_Stp * (n + 1) :=
      (hCStp n).1.trans (Nat.mul_le_mul_left C_Stp (by omega))
    have he_mb : (encNat (memB a + 1)).length ≤ memBEnv n + 2 :=
      (length_encNat_le_log2 (Nat.add_le_add_right hmemB_le 1)).trans
        (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have he_n : (encNat (n + 1)).length ≤ n + 2 :=
      (length_encNat_le_log2 (le_refl (n + 1))).trans
        (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have he_out : (encNat (((fun m ↦ stepFn (m, a))^[r a] (initMem a)).length + 1)).length ≤
        memBEnv n + 2 :=
      (length_encNat_le_log2 (Nat.add_le_add_right hfinal_len 1)).trans
        (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have hlb_le : SInitAll a + sMaxFn a + memB a + (encNat (r a + 1)).length +
        (encNat (pStep.eval n + 1)).length + (encNat (memB a + 1)).length +
        (encNat (n + 1)).length + 1 ≤ lbEnv n := by dsimp only [SInitAll, lbEnv, n] at *; omega
    have hlog_out : Nat.log2 ((fun m ↦ stepFn (m, a))^[r a] (initMem a)).length + 1 ≤
        memBEnv n + 1 := by
      have := Nat.log2_le_self ((fun m ↦ stepFn (m, a))^[r a] (initMem a)).length; omega
    dsimp only [Function.comp_apply, encBits_apply, tFinalEnv, tIterEnv]
    have hpFin_le := poly_eval_mono hfinal_len pFin
    have hiter_t : cIter * (pInitAll.eval n + (r a * (pStep.eval n + 1) + 2) * (n + 1) *
        (SInitAll a + sMaxFn a + memB a + (encNat (r a + 1)).length +
          (encNat (pStep.eval n + 1)).length + (encNat (memB a + 1)).length +
          (encNat (n + 1)).length + 1) ^ 4) ≤
        cIter * (pInitAll.eval n + (pR_poly.eval n * (pStep.eval n + 1) + 2) * (n + 1) *
          (lbEnv n) ^ 4) := by gcongr
    have hsp_le : cIter * (SInitAll a + sMaxFn a + memB a + (encNat (r a + 1)).length +
        (encNat (pStep.eval n + 1)).length + (encNat (memB a + 1)).length +
        (encNat (n + 1)).length + 1) +
        cFin * (Nat.log2 ((fun m ↦ stepFn (m, a))^[r a] (initMem a)).length + 1) +
        (encNat (n + 1)).length +
        (encNat (((fun m ↦ stepFn (m, a))^[r a] (initMem a)).length + 1)).length + 1 ≤
        cIter * lbEnv n + cFin * (memBEnv n + 1) + (n + 2) + (memBEnv n + 2) + 2 := by
      have := Nat.mul_le_mul_left cIter hlb_le
      have := Nat.mul_le_mul_left cFin hlog_out; omega
    gcongr
  · set n := (encA a).length
    set L := Nat.log2 n + 1
    set U := accBound a + sMax a + Nat.log2 n + 1
    have hLU : L ≤ U := by dsimp [L, U]; omega
    have hr_le : r a ≤ pR_poly.eval n := by simpa [encUnary_apply] using hpR_poly a
    have hacc_le : accBound a ≤ pAcc_poly.eval n := by simpa [encUnary_apply] using hpAcc_poly a
    have hmb_poly : memB a ≤ (Polynomial.C 2 * pAcc_poly +
        Polynomial.C C_R * (Polynomial.X + Polynomial.C 1) + Polynomial.C 12).eval n := by
      have h1 := (hCR n).1
      have h2 := Nat.mul_le_mul_left C_R (Nat.add_le_add_right (Nat.log2_le_self n) 1)
      simp only [memB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      dsimp only [n] at *; omega
    have hfinal_len : ((fun m ↦ stepFn (m, a))^[r a] (initMem a)).length ≤ memB a := by
      rw [htraj_eq a (r a) le_rfl]; exact hmem_len_le a (r a) le_rfl
    have he_r := (length_encNat_mono (Nat.add_le_add_right hr_le 1)).trans (hCR n).1
    have he_st := (hCStp n).1
    have he_mb := (length_encNat_mono (Nat.add_le_add_right hmb_poly 1)).trans (hCMB n).1
    have he_out := (length_encNat_mono (Nat.add_le_add_right hfinal_len 1)).trans he_mb
    have hlog_out := (log2_succ_le_length_encNat _).trans he_out
    have he_n := length_encNat_succ_le_two_log n
    have hmemB_U : memB a ≤ (C_R + 7) * U := by
      have := (hCR n).1
      have := Nat.mul_le_mul_left C_R hLU
      have : (C_R + 7) * U = C_R * U + 7 * U := by ring
      dsimp only [memB, L, U, n] at *; omega
    have hsMax_U : sMaxFn a ≤ (cStp * (C_R + C_In + 10)) * U := by
      dsimp only [sMaxFn, sMaxCap]
      have := min_le_left (sMax a) (pSf.eval n)
      have := Nat.mul_le_mul_left (C_R + C_In + 8) hLU
      have : (C_R + C_In + 10) * U = (C_R + C_In + 8) * U + 2 * U := by ring
      exact (Nat.mul_le_mul_left cStp (by dsimp only [L, U, n] at *; omega)).trans_eq
        (Nat.mul_assoc _ _ _).symm
    have hlb_U : SInitAll a + sMaxFn a + memB a + (encNat (r a + 1)).length +
        (encNat (pStep.eval n + 1)).length + (encNat (memB a + 1)).length +
        (encNat (n + 1)).length + 1 ≤
        (cStp * (C_R + C_In + 12) + 2 * C_R + C_Stp + C_MB + 20) * U := by
      have := Nat.mul_le_mul_left C_R hLU
      have := Nat.mul_le_mul_left C_Stp hLU
      have := Nat.mul_le_mul_left C_MB hLU
      have := Nat.mul_le_mul_right U (Nat.mul_le_mul_left cStp (show C_R + C_In + 10 ≤
        C_R + C_In + 12 by omega))
      have : (cStp * (C_R + C_In + 12) + 2 * C_R + C_Stp + C_MB + 20) * U =
          (cStp * (C_R + C_In + 12)) * U + C_R * U + C_R * U + C_Stp * U + C_MB * U +
          20 * U := by ring
      have : (C_R + 7) * U = C_R * U + 7 * U := by ring
      dsimp only [SInitAll, L, U, n] at *; omega
    have hiter_U := (Nat.mul_le_mul (Nat.le_succ cIter) hlb_U).trans_eq (Nat.mul_assoc _ _ _).symm
    have hfin_U := (Nat.mul_le_mul_left cFin
      (hlog_out.trans (Nat.mul_le_mul_left C_MB hLU))).trans_eq (Nat.mul_assoc _ _ _).symm
    have he_out_U := he_out.trans (Nat.mul_le_mul_left C_MB hLU)
    set KA := (cIter + 1) * (cStp * (C_R + C_In + 12) + 2 * C_R + C_Stp + C_MB + 20)
    have hdist : (KA + cFin * C_MB + C_MB + 12) * U =
        KA * U + (cFin * C_MB) * U + C_MB * U + 12 * U := by ring
    dsimp only [Function.comp_apply, encBits_apply, cSp]
    exact (Nat.mul_le_mul (Nat.le_succ cComp) (by dsimp only [L, U, KA, n] at *; omega)).trans_eq
      (Nat.mul_assoc _ _ _).symm

/-! ### 4. Small-Space Universal/Existential Quantification, Counting, and Filtering -/

private lemma computableInO_liftRangePred {α : Type} {encA : α ↪ List Bool}
    {g : α × ℕ → Bool} {pG : Polynomial ℕ} {sg : α × ℕ → ℕ}
    (hg : ComputableInTimeAndSpace g (encPair encA encUnary) encBool
      (fun p ↦ pG.eval (encPair encA encUnary p).length) sg) :
    ∃ (pGComp : Polynomial ℕ) (cGComp : ℕ),
      ComputableInO (fun q : (List Bool × α) × ℕ ↦ g (q.1.2, q.2))
        (encPair (encPair encBits encA) encUnary) encBool
        (fun q ↦ pGComp.eval (encPair (encPair encBits encA) encUnary q).length)
        (fun q ↦ cGComp * (sg (q.1.2, q.2) +
          Nat.log2 (encPair (encPair encBits encA) encUnary q).length + 1)) := by
  let encQ := encPair (encPair encBits encA) encUnary
  let projAI : (List Bool × α) × ℕ → α × ℕ := fun q ↦ (q.1.2, q.2)
  have hproj_log : ComputableInLogSpace projAI encQ (encPair encA encUnary) :=
    ComputableInLogSpace.pair
      ((ComputableInLogSpace.snd encBits encA).comp
        (ComputableInLogSpace.fst (encPair encBits encA) encUnary))
      (ComputableInLogSpace.snd (encPair encBits encA) encUnary)
  obtain ⟨pGComp, cGComp, hGComp⟩ := computableInTimeAndSpace_comp_logSpace hproj_log hg
  exact ⟨pGComp, cGComp, ComputableInO.of_bounds hGComp 2 (fun _ ↦ by dsimp only [encQ]; omega)
    (fun _ ↦ by dsimp only [encQ, projAI]; omega) (fun _ ↦ by simp [encBool_apply]; omega)⟩

/-- **Small-space universal quantification over `List.range (r a)`**. -/
theorem computableInTimeAndSpace_all_range {α : Type} {encA : α ↪ List Bool}
    {r : α → ℕ} {g : α × ℕ → Bool} {pG : Polynomial ℕ} {sg : α × ℕ → ℕ} {sMax : α → ℕ}
    (hr : ComputableInLogSpace r encA encUnary)
    (hg : ComputableInTimeAndSpace g (encPair encA encUnary) encBool
      (fun p ↦ pG.eval (encPair encA encUnary p).length) sg)
    (hsg : ∀ a, ∀ i < r a, sg (a, i) ≤ sMax a) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun a ↦ (List.range (r a)).all fun i ↦ g (a, i)) encA encBool
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (sMax a + Nat.log2 (encA a).length + 1)) := by
  let encQ := encPair (encPair encBits encA) encUnary
  obtain ⟨pGComp, cGComp, h2⟩ := computableInO_liftRangePred hg
  have hhead_log : ComputableInLogSpace (fun q : (List Bool × α) × ℕ ↦ q.1.1.headD false)
      encQ encBool :=
    (ComputableInLogSpace.bitsHeadD false).comp
      ((ComputableInLogSpace.fst encBits encA).comp
        (ComputableInLogSpace.fst (encPair encBits encA) encUnary))
  obtain ⟨pHd, cHd, hHd⟩ := computableInTimeAndSpace_of_logSpace hhead_log
  let fStep : (List Bool × α) × ℕ → List Bool := fun q ↦ [q.1.1.headD false && g (q.1.2, q.2)]
  have h1 : ComputableInO (fun q : (List Bool × α) × ℕ ↦ q.1.1.headD false) encQ encBool
      (fun q ↦ pHd.eval (encQ q).length) (fun q ↦ cHd * (Nat.log2 (encQ q).length + 1)) :=
    ComputableInO.of_bounds hHd 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  have hand : ComputableInO (fun b : Bool × Bool ↦ [b.1 && b.2])
      (encPair encBool encBool) encBits
      (fun b ↦ (encPair encBool encBool b).length) (fun b ↦ (encPair encBool encBool b).length) :=
    (ComputableInDegree.of_finite (encIn := encPair encBool encBool) (encMid := encBits)
      fun b : Bool × Bool ↦ [b.1 && b.2]).inO_one
  obtain ⟨cN, htmN, _⟩ := (hand.comp_linear (h1.prod h2)).of_enc_eq (g := fStep) fun _ ↦ rfl
  set cS := (cN + 1) * (cHd + cGComp + 2)
  have hstep : ComputableInTimeAndSpace fStep encQ encBits
      (fun q ↦ (Polynomial.C (cN + 1) * (pHd + pGComp + Polynomial.C 4)).eval (encQ q).length)
      (fun q ↦ cS * (sg (q.1.2, q.2) + Nat.log2 (encQ q).length + 1)) :=
    htmN.mono (fun q ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      exact Nat.mul_le_mul (Nat.le_succ cN) (by dsimp only [encQ]; omega)) fun q ↦ by
      set U := sg (q.1.2, q.2) + Nat.log2 (encQ q).length + 1
      have h1 := Nat.mul_le_mul_left cHd (show Nat.log2 (encQ q).length + 1 ≤ U by dsimp [U]; omega)
      have : (cHd + cGComp + 2) * U = cHd * U + cGComp * U + 2 * U := by ring
      dsimp only [Function.comp_apply, cS]
      exact (Nat.mul_le_mul (Nat.le_succ cN) (by dsimp only [U, encQ] at *; omega)).trans_eq
        (Nat.mul_assoc _ _ _).symm
  obtain ⟨pR_poly, hpR_poly⟩ := exists_poly_length_of_logSpace hr
  obtain ⟨C_Q, _, hCQ⟩ := exists_log_poly_bound
    (Polynomial.C 2 * Polynomial.X + pR_poly + Polynomial.C 12)
  have hfold_eq : ∀ (a : α) (k : ℕ),
      (List.range k).foldl (fun acc i ↦ fStep ((acc, a), i)) [true] =
        [(List.range k).all fun i ↦ g (a, i)] := by
    intro a k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp [fStep]
  obtain ⟨pFold, cFold, hFold⟩ := computableInTimeAndSpace_foldRange
    (accBound := fun _ ↦ 1) (initAcc := [true])
    (sMax := fun a ↦ cS * (sMax a + C_Q * (Nat.log2 (encA a).length + 1) + 2))
    hr (ComputableInLogSpace.const 1) hstep (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (fun a k hk ↦ by
      rw [hfold_eq a k]
      refine Nat.mul_le_mul_left cS ?_
      have hsg_k := hsg a k hk
      have hr_le : r a ≤ pR_poly.eval (encA a).length := by simpa [encUnary_apply] using hpR_poly a
      have hq_le : (encQ (([(List.range k).all fun i ↦ g (a, i)], a), k)).length ≤
          (Polynomial.C 2 * Polynomial.X + pR_poly + Polynomial.C 12).eval (encA a).length := by
        simp only [encQ, length_encPair, encBits_apply, List.length_singleton, encUnary_apply,
          List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]; omega
      have hlog_q := (natLog2_mono (hq_le.trans (Nat.le_succ _))).trans (hCQ (encA a).length).2
      dsimp only [encQ] at hlog_q ⊢
      omega)
  have hres : ComputableInTimeAndSpace (fun a ↦ (List.range (r a)).all fun i ↦ g (a, i))
      encA encBool (fun a ↦ pFold.eval (encA a).length)
      (fun a ↦ cFold * (1 + cS * (sMax a + C_Q * (Nat.log2 (encA a).length + 1) + 2) +
        Nat.log2 (encA a).length + 1)) := by
    obtain ⟨k_m, Q_m, hfin_m, tm_m, htm_m⟩ := hFold
    refine ⟨k_m, Q_m, hfin_m, tm_m, fun a ↦ ?_⟩
    have h := htm_m a; dsimp only at h; rw [hfold_eq a (r a)] at h; exact h
  refine ⟨pFold, cFold * (cS * (C_Q + 3) + 3), hres.mono (fun _ ↦ le_rfl) fun a ↦ ?_⟩
  set U := sMax a + Nat.log2 (encA a).length + 1
  have hLU : Nat.log2 (encA a).length + 1 ≤ U := by dsimp [U]; omega
  have h1 : sMax a + C_Q * (Nat.log2 (encA a).length + 1) + 2 ≤ (C_Q + 3) * U := by
    have := Nat.mul_le_mul_left C_Q hLU
    have : (C_Q + 3) * U = C_Q * U + 3 * U := by ring
    dsimp [U] at *; omega
  have h2 : 1 + cS * (sMax a + C_Q * (Nat.log2 (encA a).length + 1) + 2) +
      Nat.log2 (encA a).length + 1 ≤ (cS * (C_Q + 3) + 3) * U := by
    have := (Nat.mul_le_mul_left cS h1).trans_eq (Nat.mul_assoc _ _ _).symm
    have : (cS * (C_Q + 3) + 3) * U = (cS * (C_Q + 3)) * U + 3 * U := by ring
    dsimp [U] at *; omega
  exact (Nat.mul_le_mul_left cFold h2).trans_eq (Nat.mul_assoc _ _ _).symm

/-- **Small-space existential quantification over `List.range (r a)`**. -/
theorem computableInTimeAndSpace_any_range {α : Type} {encA : α ↪ List Bool}
    {r : α → ℕ} {g : α × ℕ → Bool} {pG : Polynomial ℕ} {sg : α × ℕ → ℕ} {sMax : α → ℕ}
    (hr : ComputableInLogSpace r encA encUnary)
    (hg : ComputableInTimeAndSpace g (encPair encA encUnary) encBool
      (fun p ↦ pG.eval (encPair encA encUnary p).length) sg)
    (hsg : ∀ a, ∀ i < r a, sg (a, i) ≤ sMax a) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun a ↦ (List.range (r a)).any fun i ↦ g (a, i)) encA encBool
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (sMax a + Nat.log2 (encA a).length + 1)) := by
  have hnot_lin : ComputableInO Bool.not encBool encBool
      (fun b ↦ (encBool b).length) (fun b ↦ (encBool b).length) :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool) Bool.not).inO_one
  have hg_inO : ComputableInO g (encPair encA encUnary) encBool
      (fun p ↦ pG.eval (encPair encA encUnary p).length) sg :=
    ComputableInO.of_bounds hg 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  obtain ⟨cN1, hnotG, _⟩ := hnot_lin.comp_linear hg_inO
  have hnotG' : ComputableInTimeAndSpace (fun p ↦ !g p) (encPair encA encUnary) encBool
      (fun p ↦ (Polynomial.C cN1 * (pG + Polynomial.C 1)).eval (encPair encA encUnary p).length)
      (fun p ↦ cN1 * (sg p + 1)) :=
    hnotG.mono (fun p ↦ by simp) (fun _ ↦ le_rfl)
  obtain ⟨pAll, cAll, hAll⟩ := computableInTimeAndSpace_all_range
    (sMax := fun a ↦ cN1 * (sMax a + 1)) hr hnotG'
    (fun a i hi ↦ Nat.mul_le_mul_left cN1 (Nat.add_le_add_right (hsg a i hi) 1))
  have hAll_inO : ComputableInO (fun a ↦ (List.range (r a)).all fun i ↦ !g (a, i)) encA encBool
      (fun a ↦ pAll.eval (encA a).length)
      (fun a ↦ cAll * (cN1 * (sMax a + 1) + Nat.log2 (encA a).length + 1)) :=
    ComputableInO.of_bounds hAll 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by simp [encBool_apply]; omega)
  obtain ⟨cN2, hRes, _⟩ := (hnot_lin.comp_linear hAll_inO).of_enc_eq
    (g := fun a ↦ (List.range (r a)).any fun i ↦ g (a, i)) fun a ↦ by
      congr 1; simp [List.all_eq_not_any_not]
  refine ⟨Polynomial.C cN2 * (pAll + Polynomial.C 1), cN2 * (cAll * (2 * cN1 + 1) + 1),
    hRes.mono (fun a ↦ by simp) fun a ↦ ?_⟩
  set U := sMax a + Nat.log2 (encA a).length + 1
  have h1 : cN1 * (sMax a + 1) + Nat.log2 (encA a).length + 1 ≤ (2 * cN1 + 1) * U := by
    have := Nat.mul_le_mul_left cN1 (show sMax a + 1 ≤ 2 * U by dsimp [U]; omega)
    have : (2 * cN1 + 1) * U = cN1 * (2 * U) + U := by ring
    dsimp [U] at *; omega
  have h2 : cAll * (cN1 * (sMax a + 1) + Nat.log2 (encA a).length + 1) + 1 ≤
      (cAll * (2 * cN1 + 1) + 1) * U := by
    have := (Nat.mul_le_mul_left cAll h1).trans_eq (Nat.mul_assoc _ _ _).symm
    have : (cAll * (2 * cN1 + 1) + 1) * U = (cAll * (2 * cN1 + 1)) * U + U := by ring
    dsimp [U] at *; omega
  exact (Nat.mul_le_mul_left cN2 h2).trans_eq (Nat.mul_assoc _ _ _).symm

/-- **Small-space binary-output counting over `List.range (r a)`**. -/
theorem computableInTimeAndSpace_countP_range {α : Type} {encA : α ↪ List Bool}
    {r : α → ℕ} {g : α × ℕ → Bool} {pG : Polynomial ℕ} {sg : α × ℕ → ℕ} {sMax : α → ℕ}
    (hr : ComputableInLogSpace r encA encUnary)
    (hg : ComputableInTimeAndSpace g (encPair encA encUnary) encBool
      (fun p ↦ pG.eval (encPair encA encUnary p).length) sg)
    (hsg : ∀ a, ∀ i < r a, sg (a, i) ≤ sMax a) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun a ↦ (List.range (r a)).countP fun i ↦ g (a, i)) encA encNat
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (sMax a + Nat.log2 (encA a).length + 1)) := by
  let encQ := encPair (encPair encBits encA) encUnary
  obtain ⟨pGComp, cGComp, hcond⟩ := computableInO_liftRangePred hg
  let decCnt : (List Bool × α) × ℕ → ℕ := fun q ↦
    ((List.range (r q.1.2 + 1)).filter fun j ↦ decide (encNat j = q.1.1)).headD 0
  have hdecCnt : ComputableInLogSpace decCnt encQ encUnary := by
    have hq := ComputableInLogSpace.fst encQ encUnary
    have hj := ComputableInLogSpace.snd encQ encUnary
    have hacc := ((ComputableInLogSpace.fst encBits encA).comp
      (ComputableInLogSpace.fst (encPair encBits encA) encUnary)).comp hq
    have hcmp := computableInLogSpace_bitsEq.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.unaryToBinary hj) hacc)
    have hr1 := ComputableInLogSpace.unaryAdd
      (hr.comp ((ComputableInLogSpace.snd encBits encA).comp
        (ComputableInLogSpace.fst (encPair encBits encA) encUnary)))
      (ComputableInLogSpace.const 1)
    exact (ComputableInLogSpace.listHeadD 0).comp (computableInLogSpace_filter_range hr1 hcmp)
  let succCntBits : (List Bool × α) × ℕ → List Bool := fun q ↦ encNat (decCnt q + 1)
  have hsucc_log : ComputableInLogSpace succCntBits encQ encBits :=
    (ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryAdd hdecCnt (ComputableInLogSpace.const 1))).encoding_comp
  have hkeep_log : ComputableInLogSpace (fun q : (List Bool × α) × ℕ ↦ q.1.1) encQ encBits :=
    (ComputableInLogSpace.fst encBits encA).comp
      (ComputableInLogSpace.fst (encPair encBits encA) encUnary)
  obtain ⟨pInc, cInc, hInc⟩ := computableInTimeAndSpace_of_logSpace hsucc_log
  obtain ⟨pKeep, cKeep, hKeep⟩ := computableInTimeAndSpace_of_logSpace hkeep_log
  obtain ⟨pR_poly, hpR_poly⟩ := exists_poly_length_of_logSpace hr
  obtain ⟨C_R, _, hCR⟩ := exists_log_poly_bound pR_poly
  have hdec_le : ∀ q : (List Bool × α) × ℕ, decCnt q ≤ r q.1.2 := by
    intro q; dsimp only [decCnt]
    cases h : ((List.range (r q.1.2 + 1)).filter fun j ↦ decide (encNat j = q.1.1)) with
    | nil => simp
    | cons x xs =>
      have hx : x ∈ (List.range (r q.1.2 + 1)).filter fun j ↦ decide (encNat j = q.1.1) := by
        rw [h]; simp
      simp only [List.headD_cons]
      exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hx).1)
  let fStep : (List Bool × α) × ℕ → List Bool := fun q ↦
    if g (q.1.2, q.2) then succCntBits q else q.1.1
  have hthen : ComputableInO succCntBits encQ encBits (fun q ↦ pInc.eval (encQ q).length)
      (fun q ↦ cInc * (Nat.log2 (encQ q).length + 1) +
        (encNat (pR_poly.eval (encA q.1.2).length + 1)).length) :=
    ComputableInO.of_bounds hInc 2
      (fun _ ↦ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun _ ↦ Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun q ↦ by
        have hr_le : r q.1.2 ≤ pR_poly.eval (encA q.1.2).length := by
          simpa [encUnary_apply] using hpR_poly q.1.2
        have h1 := length_encNat_mono (show decCnt q + 1 ≤ pR_poly.eval (encA q.1.2).length + 1 by
          have := hdec_le q; omega)
        change (encNat (decCnt q + 1)).length ≤ _
        omega)
  have helse : ComputableInO (fun q : (List Bool × α) × ℕ ↦ q.1.1) encQ encBits
      (fun q ↦ pKeep.eval (encQ q).length)
      (fun q ↦ cKeep * (Nat.log2 (encQ q).length + 1) + q.1.1.length) :=
    ComputableInO.of_bounds hKeep 2
      (fun _ ↦ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun _ ↦ Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun _ ↦ by dsimp [encBits_apply]; omega)
  obtain ⟨cI, htmI, _⟩ := (hcond.ite hthen helse).of_enc_eq (g := fStep) fun _ ↦ rfl
  set cS := (cI + 1) * (cGComp + cInc + cKeep + C_R + 4)
  have hstep : ComputableInTimeAndSpace fStep encQ encBits
      (fun q ↦ (Polynomial.C (cI + 1) * (pGComp + pInc + pKeep + Polynomial.C 4)).eval
        (encQ q).length)
      (fun q ↦ cS * (sg (q.1.2, q.2) + q.1.1.length + Nat.log2 (encQ q).length + 1)) :=
    htmI.mono
      (fun q ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
        split_ifs <;> exact Nat.mul_le_mul (Nat.le_succ cI) (by dsimp only [encQ]; omega))
      (fun q ↦ by
        set L := (encQ q).length
        set U := sg (q.1.2, q.2) + q.1.1.length + Nat.log2 L + 1
        have hLU : Nat.log2 L + 1 ≤ U := by dsimp [U]; omega
        have ha_le : (encA q.1.2).length ≤ L := by simp only [L, encQ, length_encPair]; omega
        have heR : (encNat (pR_poly.eval (encA q.1.2).length + 1)).length ≤ C_R * U :=
          ((hCR (encA q.1.2).length).1.trans
            (Nat.mul_le_mul_left C_R (Nat.add_le_add_right (natLog2_mono ha_le) 1))).trans
            (Nat.mul_le_mul_left C_R hLU)
        have h1 := Nat.mul_le_mul_left cGComp (show sg (q.1.2, q.2) + Nat.log2 L + 1 ≤ U by
          dsimp [U]; omega)
        have h2 := Nat.mul_le_mul_left cInc hLU
        have h3 := Nat.mul_le_mul_left cKeep hLU
        have hdist : (cGComp + cInc + cKeep + C_R + 4) * U =
            cGComp * U + cInc * U + cKeep * U + C_R * U + 4 * U := by ring
        dsimp only [Function.comp_apply, cS]
        split_ifs
        · exact (Nat.mul_le_mul (Nat.le_succ cI) (by dsimp only [L, U, encQ] at *; omega)).trans_eq
            (Nat.mul_assoc _ _ _).symm
        · exact (Nat.mul_le_mul (Nat.le_succ cI) (by dsimp only [L, U, encQ] at *; omega)).trans_eq
            (Nat.mul_assoc _ _ _).symm)
  have hfold_eq : ∀ (a : α) (k : ℕ), k ≤ r a →
      (List.range k).foldl (fun acc i ↦ fStep ((acc, a), i)) (encNat 0) =
        encNat ((List.range k).countP fun i ↦ g (a, i)) := by
    intro a k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk), List.countP_append, List.countP_singleton]
      set cnt := (List.range k).countP fun i ↦ g (a, i)
      have hcnt_lt : cnt < r a + 1 := by
        have h1 : cnt ≤ (List.range k).length := List.countP_le_length
        rw [List.length_range] at h1; omega
      have hdec : decCnt ((encNat cnt, a), k) = cnt := by
        dsimp only [decCnt]; rw [filter_range_encNat_eq_singleton hcnt_lt]; rfl
      dsimp only [fStep, succCntBits]; rw [hdec]; cases g (a, k) <;> simp
  let accB (a : α) : ℕ := (encNat (r a + 1)).length + 1
  have haccB_log : ComputableInLogSpace accB encA encUnary :=
    ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.bitsLength.comp
        ((ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.unaryAdd hr (ComputableInLogSpace.const 1))).encoding_comp))
      (ComputableInLogSpace.const 1)
  obtain ⟨C_Q, _, hCQ⟩ := exists_log_poly_bound
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 5 * pR_poly + Polynomial.C 16)
  obtain ⟨pFold, cFold, hFold⟩ := computableInTimeAndSpace_foldRange
    (accBound := accB) (initAcc := encNat 0)
    (sMax := fun a ↦ cS * (sMax a + (C_R + C_Q + 2) * (Nat.log2 (encA a).length + 1) + 2))
    hr haccB_log hstep (fun _ ↦ by simp [accB, encNat_apply])
    (fun a k hk ↦ by
      rw [hfold_eq a k hk.le]
      have hsucc : fStep ((encNat ((List.range k).countP fun i ↦ g (a, i)), a), k) =
          encNat ((List.range (k + 1)).countP fun i ↦ g (a, i)) := by
        have h1 := hfold_eq a (k + 1) hk
        conv_lhs at h1 =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            hfold_eq a k hk.le]
        exact h1
      rw [hsucc]
      have hle : ((List.range (k + 1)).countP fun i ↦ g (a, i)) ≤ r a + 1 := by
        have h1 : ((List.range (k + 1)).countP fun i ↦ g (a, i)) ≤ (List.range (k + 1)).length :=
          List.countP_le_length
        rw [List.length_range] at h1; omega
      exact (length_encNat_mono hle).trans (Nat.le_succ _))
    (fun a k hk ↦ by
      rw [hfold_eq a k hk.le]
      refine Nat.mul_le_mul_left cS ?_
      have hsg_k := hsg a k hk
      have hr_le : r a ≤ pR_poly.eval (encA a).length := by simpa [encUnary_apply] using hpR_poly a
      have hcnt_le : ((List.range k).countP fun i ↦ g (a, i)) ≤
          pR_poly.eval (encA a).length + 1 := by
        have h1 : ((List.range k).countP fun i ↦ g (a, i)) ≤ (List.range k).length :=
          List.countP_le_length
        rw [List.length_range] at h1; omega
      have hcnt_len := (length_encNat_mono hcnt_le).trans (hCR (encA a).length).1
      have hcnt_poly : (encNat ((List.range k).countP fun i ↦ g (a, i))).length ≤
          pR_poly.eval (encA a).length + 2 :=
        (length_encNat_le_log2 hcnt_le).trans (Nat.add_le_add_right (Nat.log2_le_self _) 1)
      have hq_le : (encQ ((encNat ((List.range k).countP fun i ↦ g (a, i)), a), k)).length ≤
          (Polynomial.C 2 * Polynomial.X + Polynomial.C 5 * pR_poly + Polynomial.C 16).eval
            (encA a).length := by
        simp only [encQ, length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hlog_q := (natLog2_mono (hq_le.trans (Nat.le_succ _))).trans (hCQ (encA a).length).2
      dsimp only [encQ] at hlog_q ⊢
      have : (C_R + C_Q + 2) * (Nat.log2 (encA a).length + 1) =
          C_R * (Nat.log2 (encA a).length + 1) + C_Q * (Nat.log2 (encA a).length + 1) +
          2 * (Nat.log2 (encA a).length + 1) := by ring
      omega)
  have hres : ComputableInTimeAndSpace
      (fun a ↦ (List.range (r a)).countP fun i ↦ g (a, i)) encA encNat
      (fun a ↦ pFold.eval (encA a).length)
      (fun a ↦ cFold * (accB a +
        cS * (sMax a + (C_R + C_Q + 2) * (Nat.log2 (encA a).length + 1) + 2) +
        Nat.log2 (encA a).length + 1)) := by
    obtain ⟨k_m, Q_m, hfin_m, tm_m, htm_m⟩ := hFold
    refine ⟨k_m, Q_m, hfin_m, tm_m, fun a ↦ ?_⟩
    have h := htm_m a; dsimp only at h; rw [hfold_eq a (r a) le_rfl] at h; exact h
  refine ⟨pFold, cFold * (C_R + cS * (C_R + C_Q + 5) + 4),
    hres.mono (fun _ ↦ le_rfl) fun a ↦ ?_⟩
  set U := sMax a + Nat.log2 (encA a).length + 1
  have hLU : Nat.log2 (encA a).length + 1 ≤ U := by dsimp [U]; omega
  have hr_le : r a ≤ pR_poly.eval (encA a).length := by simpa [encUnary_apply] using hpR_poly a
  have haccB_le : accB a ≤ C_R * U + U := by
    have := (length_encNat_mono (Nat.add_le_add_right hr_le 1)).trans (hCR (encA a).length).1
    have := Nat.mul_le_mul_left C_R hLU
    dsimp [accB, U] at *; omega
  have h1 : sMax a + (C_R + C_Q + 2) * (Nat.log2 (encA a).length + 1) + 2 ≤
      (C_R + C_Q + 5) * U := by
    have := Nat.mul_le_mul_left (C_R + C_Q + 2) hLU
    have : (C_R + C_Q + 5) * U = (C_R + C_Q + 2) * U + 3 * U := by ring
    dsimp [U] at *; omega
  have h2 : accB a + cS * (sMax a + (C_R + C_Q + 2) * (Nat.log2 (encA a).length + 1) + 2) +
      Nat.log2 (encA a).length + 1 ≤ (C_R + cS * (C_R + C_Q + 5) + 4) * U := by
    have := (Nat.mul_le_mul_left cS h1).trans_eq (Nat.mul_assoc _ _ _).symm
    have : (C_R + cS * (C_R + C_Q + 5) + 4) * U =
        C_R * U + (cS * (C_R + C_Q + 5)) * U + 4 * U := by ring
    dsimp [U] at *; omega
  exact (Nat.mul_le_mul_left cFold h2).trans_eq (Nat.mul_assoc _ _ _).symm

/-- **Small-space filtering over `List.range (r a)` into `encList encNat`**. -/
theorem computableInTimeAndSpace_filter_range {α : Type} {encA : α ↪ List Bool}
    {r outBound : α → ℕ} {g : α × ℕ → Bool} {pG : Polynomial ℕ} {sg : α × ℕ → ℕ} {sMax : α → ℕ}
    (hr : ComputableInLogSpace r encA encUnary)
    (houtBound : ComputableInLogSpace outBound encA encUnary)
    (hg : ComputableInTimeAndSpace g (encPair encA encUnary) encBool
      (fun p ↦ pG.eval (encPair encA encUnary p).length) sg)
    (hsg : ∀ a, ∀ i < r a, sg (a, i) ≤ sMax a)
    (hout : ∀ a, (encList encNat ((List.range (r a)).filter fun i ↦ g (a, i))).length ≤
      outBound a) :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun a ↦ (List.range (r a)).filter fun i ↦ g (a, i)) encA (encList encNat)
        (fun a ↦ pTime.eval (encA a).length)
        (fun a ↦ cSpace * (outBound a + sMax a + Nat.log2 (encA a).length + 1)) := by
  let encQ := encPair (encPair encBits encA) encUnary
  obtain ⟨pGComp, cGComp, hcond⟩ := computableInO_liftRangePred hg
  let appBits : (List Bool × α) × ℕ → List Bool := fun q ↦ q.1.1 ++ frame (encNat q.2)
  have happ_log : ComputableInLogSpace appBits encQ encBits :=
    ComputableInLogSpace.bitsAppend
      ((ComputableInLogSpace.fst encBits encA).comp
        (ComputableInLogSpace.fst (encPair encBits encA) encUnary))
      (ComputableInLogSpace.frame.comp
        ((ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.snd (encPair encBits encA) encUnary)).encoding_comp))
  have hkeep_log : ComputableInLogSpace (fun q : (List Bool × α) × ℕ ↦ q.1.1) encQ encBits :=
    (ComputableInLogSpace.fst encBits encA).comp
      (ComputableInLogSpace.fst (encPair encBits encA) encUnary)
  obtain ⟨pApp, cApp, hApp⟩ := computableInTimeAndSpace_of_logSpace happ_log
  obtain ⟨pKeep, cKeep, hKeep⟩ := computableInTimeAndSpace_of_logSpace hkeep_log
  let fStep : (List Bool × α) × ℕ → List Bool := fun q ↦
    if g (q.1.2, q.2) then appBits q else q.1.1
  have hthen : ComputableInO appBits encQ encBits (fun q ↦ pApp.eval (encQ q).length)
      (fun q ↦ cApp * (Nat.log2 (encQ q).length + 1) +
        q.1.1.length + 2 * (encNat q.2).length + 2) :=
    ComputableInO.of_bounds hApp 2
      (fun _ ↦ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun _ ↦ Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun q ↦ by dsimp [appBits, encBits_apply]; rw [List.length_append, length_frame]; omega)
  have helse : ComputableInO (fun q : (List Bool × α) × ℕ ↦ q.1.1) encQ encBits
      (fun q ↦ pKeep.eval (encQ q).length)
      (fun q ↦ cKeep * (Nat.log2 (encQ q).length + 1) + q.1.1.length) :=
    ComputableInO.of_bounds hKeep 2
      (fun _ ↦ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun _ ↦ Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by decide)))
      (fun _ ↦ by dsimp [encBits_apply]; omega)
  obtain ⟨cI, htmI, _⟩ := (hcond.ite hthen helse).of_enc_eq (g := fStep) fun _ ↦ rfl
  set cS := (cI + 1) * (cGComp + cApp + cKeep + 6)
  have hstep : ComputableInTimeAndSpace fStep encQ encBits
      (fun q ↦ (Polynomial.C (cI + 1) * (pGComp + pApp + pKeep + Polynomial.C 4)).eval
        (encQ q).length)
      (fun q ↦ cS * (sg (q.1.2, q.2) + q.1.1.length + Nat.log2 (encQ q).length + 1)) :=
    htmI.mono
      (fun q ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
        split_ifs <;> exact Nat.mul_le_mul (Nat.le_succ cI) (by dsimp only [encQ]; omega))
      (fun q ↦ by
        set L := (encQ q).length
        set U := sg (q.1.2, q.2) + q.1.1.length + Nat.log2 L + 1
        have hLU : Nat.log2 L + 1 ≤ U := by dsimp [U]; omega
        have hq2_le : q.2 ≤ L := by
          simp only [L, encQ, length_encPair, encUnary_apply, List.length_replicate]; omega
        have heq2 : (encNat q.2).length ≤ Nat.log2 L + 1 := length_encNat_le_log2 hq2_le
        have h1 := Nat.mul_le_mul_left cGComp (show sg (q.1.2, q.2) + Nat.log2 L + 1 ≤ U by
          dsimp [U]; omega)
        have h2 := Nat.mul_le_mul_left cApp hLU
        have h3 := Nat.mul_le_mul_left cKeep hLU
        have hdist : (cGComp + cApp + cKeep + 6) * U =
            cGComp * U + cApp * U + cKeep * U + 6 * U := by ring
        dsimp only [Function.comp_apply, cS]
        split_ifs
        · exact (Nat.mul_le_mul (Nat.le_succ cI) (by dsimp only [L, U, encQ] at *; omega)).trans_eq
            (Nat.mul_assoc _ _ _).symm
        · exact (Nat.mul_le_mul (Nat.le_succ cI) (by dsimp only [L, U, encQ] at *; omega)).trans_eq
            (Nat.mul_assoc _ _ _).symm)
  have hfold_eq : ∀ (a : α) (k : ℕ),
      (List.range k).foldl (fun acc i ↦ fStep ((acc, a), i)) [] =
        encList encNat ((List.range k).filter fun i ↦ g (a, i)) := by
    intro a k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        List.filter_append, List.filter_cons, List.filter_nil]
      dsimp only [fStep, appBits]
      cases g (a, k)
      · simp
      · simp [encList_append, encList_cons, encList_nil]
  have hprefix_len : ∀ (a : α) {k : ℕ}, k ≤ r a →
      (encList encNat ((List.range k).filter fun i ↦ g (a, i))).length ≤ outBound a := by
    intro a k hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hfull := hout a
    rw [hd, List.range_add, List.filter_append, encList_append, List.length_append] at hfull
    omega
  obtain ⟨pR_poly, hpR_poly⟩ := exists_poly_length_of_logSpace hr
  obtain ⟨pOut_poly, hpOut_poly⟩ := exists_poly_length_of_logSpace houtBound
  obtain ⟨C_Q, _, hCQ⟩ := exists_log_poly_bound
    (Polynomial.C 4 * pOut_poly + Polynomial.C 2 * Polynomial.X + pR_poly + Polynomial.C 16)
  obtain ⟨pFold, cFold, hFold⟩ := computableInTimeAndSpace_foldRange
    (accBound := outBound) (initAcc := [])
    (sMax := fun a ↦ cS * (sMax a + outBound a + C_Q * (Nat.log2 (encA a).length + 1) + 2))
    hr houtBound hstep (fun _ ↦ Nat.zero_le _)
    (fun a k hk ↦ by
      rw [hfold_eq a k]
      have hsucc : fStep ((encList encNat ((List.range k).filter fun i ↦ g (a, i)), a), k) =
          encList encNat ((List.range (k + 1)).filter fun i ↦ g (a, i)) := by
        have h1 := hfold_eq a (k + 1)
        conv_lhs at h1 =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold_eq a k]
        exact h1
      rw [hsucc]; exact hprefix_len a hk)
    (fun a k hk ↦ by
      rw [hfold_eq a k]
      refine Nat.mul_le_mul_left cS ?_
      have hsg_k := hsg a k hk
      have hlen_k := hprefix_len a hk.le
      have hout_le : outBound a ≤ pOut_poly.eval (encA a).length := by
        simpa [encUnary_apply] using hpOut_poly a
      have hr_le : r a ≤ pR_poly.eval (encA a).length := by simpa [encUnary_apply] using hpR_poly a
      have hq_le : (encQ ((encList encNat ((List.range k).filter fun i ↦ g (a, i)), a), k)).length ≤
          (Polynomial.C 4 * pOut_poly + Polynomial.C 2 * Polynomial.X + pR_poly +
            Polynomial.C 16).eval (encA a).length := by
        simp only [encQ, length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
      have hlog_q := (natLog2_mono (hq_le.trans (Nat.le_succ _))).trans (hCQ (encA a).length).2
      dsimp only [encQ] at hlog_q ⊢
      omega)
  have hres : ComputableInTimeAndSpace
      (fun a ↦ (List.range (r a)).filter fun i ↦ g (a, i)) encA (encList encNat)
      (fun a ↦ pFold.eval (encA a).length)
      (fun a ↦ cFold * (outBound a +
        cS * (sMax a + outBound a + C_Q * (Nat.log2 (encA a).length + 1) + 2) +
        Nat.log2 (encA a).length + 1)) := by
    obtain ⟨k_m, Q_m, hfin_m, tm_m, htm_m⟩ := hFold
    refine ⟨k_m, Q_m, hfin_m, tm_m, fun a ↦ ?_⟩
    have h := htm_m a; dsimp only at h; rw [hfold_eq a (r a)] at h; exact h
  refine ⟨pFold, cFold * (cS * (C_Q + 4) + 3), hres.mono (fun _ ↦ le_rfl) fun a ↦ ?_⟩
  set U := outBound a + sMax a + Nat.log2 (encA a).length + 1
  have hLU : Nat.log2 (encA a).length + 1 ≤ U := by dsimp [U]; omega
  have h1 : sMax a + outBound a + C_Q * (Nat.log2 (encA a).length + 1) + 2 ≤ (C_Q + 4) * U := by
    have := Nat.mul_le_mul_left C_Q hLU
    have : (C_Q + 4) * U = C_Q * U + 4 * U := by ring
    dsimp [U] at *; omega
  have h2 : outBound a + cS * (sMax a + outBound a + C_Q * (Nat.log2 (encA a).length + 1) + 2) +
      Nat.log2 (encA a).length + 1 ≤ (cS * (C_Q + 4) + 3) * U := by
    have := (Nat.mul_le_mul_left cS h1).trans_eq (Nat.mul_assoc _ _ _).symm
    have : (cS * (C_Q + 4) + 3) * U = (cS * (C_Q + 4)) * U + 3 * U := by ring
    dsimp [U] at *; omega
  exact (Nat.mul_le_mul_left cFold h2).trans_eq (Nat.mul_assoc _ _ _).symm

end PaperLib.Computability
