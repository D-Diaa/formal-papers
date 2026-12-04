module

public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import PaperLib.Combinatorics.BooleanFunction.FourierGrowth

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Read-Once Branching Program Computability and Small-Width Coin Bounds

This module defines unordered width-`w` read-once branching program computability in sign semantics
(`PaperLib.BooleanCircuit.ComputableByReadOnceBP`) on top of upstream
`Cslib.BranchingPrograms.ReadOnceProgram`, establishes closure properties under output negation,
input XOR translation, partial-assignment restriction, and width monotonicity, and proves exact
coin-distinguishing and level-`1` Fourier bounds for small widths `w ∈ {0, 1, 2}` under standard
Lean axioms.

## Main definitions

* `PaperLib.BooleanCircuit.ComputableByReadOnceBP`: computability of `f : (Fin n → Bool) → ℝ` in
  `±1` sign semantics (`Cslib.BitString.signVal`) by a width-`w` `ReadOnceProgram` up to an input
  coordinate permutation `Equiv.Perm (Fin n)`.

## Main results

* `PaperLib.BooleanCircuit.ComputableByReadOnceBP.neg`,
  `PaperLib.BooleanCircuit.ComputableByReadOnceBP.comp_add`,
  `PaperLib.BooleanCircuit.ComputableByReadOnceBP.comp_fill`,
  `PaperLib.BooleanCircuit.ComputableByReadOnceBP.mono`: closure under output negation, input XOR
  translation, partial-assignment restriction, and width monotonicity.
* `PaperLib.BooleanCircuit.computableByReadOnceBP_const`,
  `PaperLib.BooleanCircuit.computableByReadOnceBP_dictator`,
  `PaperLib.BooleanCircuit.computableByReadOnceBP_parity`,
  `PaperLib.BooleanCircuit.computableByReadOnceBP_andAll`: explicit ROBP constructions for
  constants, dictators, full parity, and conjunction.
* `PaperLib.BooleanCircuit.not_computableByReadOnceBP_zero`,
  `PaperLib.BooleanCircuit.biasedExpect_eq_expect_of_computableByReadOnceBP_one`,
  `PaperLib.BooleanCircuit.levelOneNorm_eq_zero_of_computableByReadOnceBP_one`: width-`0` emptiness
  and width-`1` triviality.
* `PaperLib.BooleanCircuit.readOnceBP_coin_bound_two`,
  `PaperLib.BooleanCircuit.levelOneNorm_le_two_of_computableByReadOnceBP_two`: sharp unconditional
  `2 |ε|` coin bound and `levelL1Norm 1 f ≤ 2` bound for width-`2` read-once branching programs.

## References

* S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7(1–3),
  2012, Section 8.2 (doi:10.1561/0400000010).
* J. Brody and E. Verbin, *The Coin Problem and Pseudorandomness for Branching Programs*, Proc.
  51st IEEE Symposium on Foundations of Computer Science (FOCS 2010), pp. 30–39
  (doi:10.1109/FOCS.2010.10).
* C.-H. Lee, E. Pyne, and S. Vadhan, *Fourier Growth of Regular Branching Programs*, APPROX/RANDOM
  2022, LIPIcs 245, Art. 2 (doi:10.4230/LIPIcs.APPROX/RANDOM.2022.2).
-/

public section

namespace PaperLib.BooleanCircuit

open Cslib Cslib.BitString Cslib.BranchingPrograms Finset PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Unordered Width-`w` Read-Once Branching Program Computability and Closures -/

section CarrierAndClosures

variable {n w : ℕ} {f : (Fin n → Bool) → ℝ}

/-- A function `f : (Fin n → Bool) → ℝ` is computable in sign semantics by a width-`w` read-once
branching program if there exist an input variable ordering `π : Equiv.Perm (Fin n)` and a program
`P : ReadOnceProgram n (Fin w) Bool` such that `signVal (P.eval (x ∘ π)) = f x` for all `x`. -/
@[expose]
def ComputableByReadOnceBP (w : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (P : ReadOnceProgram n (Fin w) Bool),
    ∀ x : Fin n → Bool, signVal (P.eval (x ∘ π)) = f x

/-- Every function satisfying `ComputableByReadOnceBP w f` takes values in `{1, -1}`. -/
theorem ComputableByReadOnceBP.eq_one_or_neg_one (hf : ComputableByReadOnceBP w f)
    (x : Fin n → Bool) : f x = 1 ∨ f x = -1 := by
  obtain ⟨π, P, hP⟩ := hf
  rw [← hP x]
  cases P.eval (x ∘ π) <;> simp

/-- Every function satisfying `ComputableByReadOnceBP w f` has unit pointwise absolute value. -/
theorem ComputableByReadOnceBP.abs_eq_one (hf : ComputableByReadOnceBP w f) (x : Fin n → Bool) :
    |f x| = 1 := by
  obtain ⟨π, P, hP⟩ := hf
  rw [← hP x, abs_signVal]

/-- Negative sharpness witness: no function taking a value outside `{-1, 1}` is computable by any
read-once branching program. -/
theorem not_computableByReadOnceBP_of_exists_abs_ne_one (w : ℕ) {f : (Fin n → Bool) → ℝ}
    (hf : ∃ x, |f x| ≠ 1) : ¬ ComputableByReadOnceBP w f := by
  rintro hcomp
  obtain ⟨x, hx⟩ := hf
  exact hx (hcomp.abs_eq_one x)

/-- Closure of `ComputableByReadOnceBP w` under output negation `-f`. -/
theorem ComputableByReadOnceBP.neg (hf : ComputableByReadOnceBP w f) :
    ComputableByReadOnceBP w (-f) := by
  obtain ⟨π, P, hP⟩ := hf
  refine ⟨π, ⟨P.start, P.step, fun q ↦ !(P.accept q)⟩, fun x ↦ ?_⟩
  simp [ReadOnceProgram.eval, ReadOnceProgram.finalState, signVal_not, ← hP x]

/-- Closure of `ComputableByReadOnceBP w` under input XOR translation `x ↦ f (x + σ)`. -/
theorem ComputableByReadOnceBP.comp_add (hf : ComputableByReadOnceBP w f) (σ : Fin n → Bool) :
    ComputableByReadOnceBP w (fun x ↦ f (x + σ)) := by
  obtain ⟨π, P, hP⟩ := hf
  let P' : ReadOnceProgram n (Fin w) Bool :=
    ⟨P.start, fun i s b ↦ P.step i s (b ^^ σ (π i)), P.accept⟩
  refine ⟨π, P', fun x ↦ ?_⟩
  have hstate : P'.finalState (x ∘ π) = P.finalState ((x + σ) ∘ π) := by
    simp only [P', ReadOnceProgram.finalState, Function.comp_apply, Pi.add_apply, Bool.add_eq_xor]
  rw [ReadOnceProgram.eval, hstate]
  exact hP (x + σ)

/-- Closure of `ComputableByReadOnceBP w` under partial-assignment restriction `f ∘ ρ.fill`. -/
theorem ComputableByReadOnceBP.comp_fill (hf : ComputableByReadOnceBP w f)
    (ρ : PartialAssignment (Fin n)) : ComputableByReadOnceBP w (f ∘ ρ.fill) := by
  obtain ⟨π, P, hP⟩ := hf
  let P' : ReadOnceProgram n (Fin w) Bool :=
    ⟨P.start, fun i s b ↦ P.step i s ((ρ (π i)).getD b), P.accept⟩
  refine ⟨π, P', fun x ↦ ?_⟩
  have hstate : P'.finalState (x ∘ π) = P.finalState ((ρ.fill x) ∘ π) := by
    simp only [P', ReadOnceProgram.finalState, PartialAssignment.fill, Function.comp_apply]
  rw [Function.comp_apply, ReadOnceProgram.eval, hstate]
  exact hP (ρ.fill x)

/-- Width monotonicity: `w₁ ≤ w₂` lifts `ComputableByReadOnceBP w₁ f` to `w₂`. -/
theorem ComputableByReadOnceBP.mono {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (hf : ComputableByReadOnceBP w₁ f) :
    ComputableByReadOnceBP w₂ f := by
  obtain ⟨π, P, hP⟩ := hf
  let step' : Fin n → Fin w₂ → Bool → Fin w₂ := fun i q b ↦
    if h : q.val < w₁ then Fin.castLE hw (P.step i ⟨q.val, h⟩ b) else q
  let P' : ReadOnceProgram n (Fin w₂) Bool :=
    ⟨Fin.castLE hw P.start, step', fun q ↦ if h : q.val < w₁ then P.accept ⟨q.val, h⟩ else false⟩
  refine ⟨π, P', fun x ↦ ?_⟩
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      Fin.foldl k (fun q (j : Fin k) ↦ P'.step (j.castLE hk) q (x (π (j.castLE hk)))) P'.start =
        Fin.castLE hw (Fin.foldl k
          (fun q (j : Fin k) ↦ P.step (j.castLE hk) q (x (π (j.castLE hk)))) P.start) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hprev := ih hk'
      have hcongr1 :
          Fin.foldl k (fun q (j : Fin k) ↦
              P'.step (j.castSucc.castLE hk) q (x (π (j.castSucc.castLE hk)))) P'.start =
            Fin.foldl k (fun q (j : Fin k) ↦
              P'.step (j.castLE hk') q (x (π (j.castLE hk')))) P'.start := rfl
      have hcongr2 :
          Fin.foldl k (fun q (j : Fin k) ↦
              P.step (j.castSucc.castLE hk) q (x (π (j.castSucc.castLE hk)))) P.start =
            Fin.foldl k (fun q (j : Fin k) ↦
              P.step (j.castLE hk') q (x (π (j.castLE hk')))) P.start := rfl
      rw [hcongr1, hcongr2, hprev]
      set q₀ := Fin.foldl k (fun q (j : Fin k) ↦
        P.step (j.castLE hk') q (x (π (j.castLE hk')))) P.start
      simp [P', step', q₀.isLt]
  have hfinal : P'.finalState (x ∘ π) = Fin.castLE hw (P.finalState (x ∘ π)) := by
    simpa [ReadOnceProgram.finalState] using hfold n le_rfl
  have hlt : (Fin.castLE hw (P.finalState (x ∘ π))).val < w₁ := (P.finalState (x ∘ π)).isLt
  rw [ReadOnceProgram.eval, hfinal]
  dsimp only [P']
  rw [dite_eq_left hlt]
  exact hP x

/-- Every constant `±1` function `fun _ ↦ signVal b` is width-`1` ROBP-computable. -/
theorem computableByReadOnceBP_const (n : ℕ) (b : Bool) :
    ComputableByReadOnceBP 1 (fun _ : Fin n → Bool ↦ signVal b) :=
  ⟨Equiv.refl _, ⟨0, fun _ _ _ ↦ 0, fun _ ↦ b⟩, fun _ ↦ rfl⟩

/-- Every coordinate sign dictator `x ↦ signVal (x i₀)` is width-`2` ROBP-computable. -/
theorem computableByReadOnceBP_dictator {n : ℕ} (i₀ : Fin n) :
    ComputableByReadOnceBP 2 (fun x : Fin n → Bool ↦ signVal (x i₀)) := by
  let P : ReadOnceProgram n (Fin 2) Bool :=
    ⟨0, fun i q b ↦ if i = i₀ then (if b then 1 else 0) else q, fun q ↦ q == 1⟩
  refine ⟨Equiv.refl _, P, fun x ↦ ?_⟩
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      Fin.foldl k (fun q (j : Fin k) ↦ P.step (j.castLE hk) q (x (j.castLE hk))) P.start =
        if i₀.val < k then (if x i₀ then 1 else 0) else 0 := by
    intro k hk
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hprev :
          Fin.foldl k (fun q (j : Fin k) ↦
              P.step (j.castSucc.castLE hk) q (x (j.castSucc.castLE hk))) P.start =
            if i₀.val < k then (if x i₀ then 1 else 0) else 0 := ih hk'
      rw [hprev]
      by_cases heq : (⟨k, hk⟩ : Fin n) = i₀
      · have hval : i₀.val = k := congrArg Fin.val heq.symm
        simp [P, Fin.last, heq, hval]
      · have hval_ne : k ≠ i₀.val := fun h ↦ heq (Fin.ext h)
        have hlt_iff : i₀.val < k + 1 ↔ i₀.val < k := by omega
        simp [P, Fin.last, heq, hlt_iff]
  have hfinal : P.finalState x = if x i₀ then 1 else 0 := by
    simpa [ReadOnceProgram.finalState, i₀.isLt] using hfold n le_rfl
  change signVal (P.accept (P.finalState x)) = signVal (x i₀)
  rw [hfinal]
  cases x i₀ <;> rfl

/-- Full parity `chi ℝ univ` on `Fin n → Bool` is width-`2` ROBP-computable. -/
theorem computableByReadOnceBP_parity (n : ℕ) :
    ComputableByReadOnceBP 2 (chi ℝ (univ : Finset (Fin n))) := by
  let P : ReadOnceProgram n (Fin 2) Bool :=
    ⟨0, fun _ q b ↦ if b then 1 - q else q, fun q ↦ q == 1⟩
  have hstep : ∀ (i : Fin n) (q : Fin 2) (b : Bool),
      signVal (P.accept (P.step i q b)) = signVal (P.accept q) * signVal b := by
    intro _ q b
    fin_cases q <;> cases b <;> simp [P]
  refine ⟨Equiv.refl _, P, fun x ↦ ?_⟩
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      signVal (P.accept (Fin.foldl k
        (fun q (j : Fin k) ↦ P.step (j.castLE hk) q (x (j.castLE hk))) P.start)) =
      ∏ j : Fin k, signVal (x (j.castLE hk)) := by
    intro k hk
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.prod_univ_castSucc]
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hprev := ih hk'
      let q₀ := Fin.foldl k
        (fun q (j : Fin k) ↦ P.step (j.castLE hk') q (x (j.castLE hk'))) P.start
      have hq : Fin.foldl k
          (fun q (j : Fin k) ↦ P.step (j.castSucc.castLE hk) q (x (j.castSucc.castLE hk))) P.start =
          q₀ := rfl
      have hprod_eq : (∏ i : Fin k, signVal (x (Fin.castLE hk i.castSucc))) =
          ∏ j : Fin k, signVal (x (Fin.castLE hk' j)) := rfl
      rw [hq, hprod_eq, ← hprev]
      exact hstep _ q₀ _
  simpa [ReadOnceProgram.eval, ReadOnceProgram.finalState, chi_eq_prod_signVal] using
    hfold n le_rfl

/-- All-bits conjunction `x ↦ signVal (decide (∀ i, x i = true))` is width-`2` ROBP-computable. -/
theorem computableByReadOnceBP_andAll (n : ℕ) :
    ComputableByReadOnceBP 2 (fun x : Fin n → Bool ↦ signVal (decide (∀ i, x i = true))) := by
  let P : ReadOnceProgram n (Fin 2) Bool :=
    ⟨0, fun _ q b ↦ if q = 0 ∧ b = true then 0 else 1, fun q ↦ q == 0⟩
  have hstep : ∀ (i : Fin n) (q : Fin 2) (b : Bool),
      (P.step i q b = 0) ↔ (q = 0 ∧ b = true) := by
    intro _ q b
    fin_cases q <;> cases b <;> simp [P]
  refine ⟨Equiv.refl _, P, fun x ↦ ?_⟩
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      (Fin.foldl k (fun q (j : Fin k) ↦ P.step (j.castLE hk) q (x (j.castLE hk))) P.start = 0) ↔
        ∀ j : Fin k, x (j.castLE hk) = true := by
    intro k hk
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.forall_fin_succ']
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      let q₀ := Fin.foldl k
        (fun q (j : Fin k) ↦ P.step (j.castLE hk') q (x (j.castLE hk'))) P.start
      have hq : Fin.foldl k
          (fun q (j : Fin k) ↦ P.step (j.castSucc.castLE hk) q (x (j.castSucc.castLE hk))) P.start =
          q₀ := rfl
      rw [hq, hstep]
      have hprev : (q₀ = 0) ↔ ∀ j : Fin k, x (j.castSucc.castLE hk) = true := ih hk'
      rw [hprev]
  have hfinal := hfold n le_rfl
  change signVal (P.accept (P.finalState x)) = signVal (decide (∀ i, x i = true))
  congr 1
  dsimp only [ReadOnceProgram.finalState, P]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact hfinal

end CarrierAndClosures

/-! ### Small-Width Coin and Level-`1` Fourier Bounds (`w = 0, 1, 2`) -/

section SmallWidthBounds

/-- Width-`0` emptiness: no function is computable by a width-`0` read-once branching program. -/
theorem not_computableByReadOnceBP_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ¬ ComputableByReadOnceBP 0 f := by
  rintro ⟨_, P, _⟩
  exact Fin.elim0 P.start

/-- Width-`1` coin base case: every width-`1` ROBP-computable function is constant and has zero
coin-distinguishing advantage at every bias `ε : ℝ`. -/
theorem biasedExpect_eq_expect_of_computableByReadOnceBP_one {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ComputableByReadOnceBP 1 f) (ε : ℝ) :
    biasedExpect ε f = 𝔼 x, f x := by
  obtain ⟨π, P, hP⟩ := hf
  have hconst : f = fun _ ↦ signVal (P.accept 0) := funext fun x ↦ by
    rw [← hP x, ReadOnceProgram.eval, Subsingleton.elim (P.finalState (x ∘ π)) 0]
  rw [hconst, biasedExpect_const, expect_const univ_nonempty]

/-- Width-`1` level-`1` base case: every width-`1` ROBP-computable function satisfies
`levelL1Norm 1 f = 0`. -/
theorem levelOneNorm_eq_zero_of_computableByReadOnceBP_one {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ComputableByReadOnceBP 1 f) : levelL1Norm 1 f = 0 := by
  have hsign := hf.eq_one_or_neg_one
  obtain ⟨π, P, hP⟩ := hf
  have hconst : f = fun _ ↦ signVal (P.accept 0) := funext fun x ↦ by
    rw [← hP x, ReadOnceProgram.eval, Subsingleton.elim (P.finalState (x ∘ π)) 0]
  refine le_antisymm ?_ (levelL1Norm_nonneg 1 f)
  refine (levelOneNorm_le_totalInfluence_of_eq_one_or_neg_one hsign).trans ?_
  rw [hconst, totalInfluence_const]

private lemma biasedExpect_mul_coord_of_update_inv {n : ℕ} (ε : ℝ) (i₀ : Fin n)
    {g : (Fin n → Bool) → ℝ} (hg : ∀ x, g (Function.update x i₀ (!x i₀)) = g x)
    (h : Bool → ℝ) :
    biasedExpect ε (fun x ↦ g x * h (x i₀)) =
      (((1 + ε) / 2) * h false + ((1 - ε) / 2) * h true) * biasedExpect ε g := by
  set c : ℝ := ((1 + ε) / 2) * h false + ((1 - ε) / 2) * h true
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x ↦ Function.update x i₀ (!x i₀), fun x ↦ Function.update x i₀ (!x i₀),
      fun x ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj],
      fun x ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj]⟩
  let wrest : (Fin n → Bool) → ℝ :=
    fun x ↦ ∏ j ∈ univ.erase i₀, (1 + ε * signVal (x j)) / 2
  have hwfactor : ∀ x : Fin n → Bool,
      biasedCoinWeight ε x = ((1 + ε * signVal (x i₀)) / 2) * wrest x := fun x ↦ by
    rw [biasedCoinWeight_eq_prod]
    exact (mul_prod_erase univ _ (mem_univ i₀)).symm
  have hwrest_flip : ∀ x : Fin n → Bool, wrest (flip x) = wrest x := fun x ↦
    prod_congr rfl fun j hj ↦ by simp [flip, (mem_erase.mp hj).1]
  have hpair : ∀ x : Fin n → Bool,
      biasedCoinWeight ε x * (g x * h (x i₀)) +
        biasedCoinWeight ε (flip x) * (g (flip x) * h (flip x i₀)) =
      c * (biasedCoinWeight ε x * g x + biasedCoinWeight ε (flip x) * g (flip x)) := fun x ↦ by
    have hg_flip : g (flip x) = g x := hg x
    have hflip_at : flip x i₀ = !x i₀ := by simp [flip]
    rw [hwfactor x, hwfactor (flip x), hwrest_flip x, hg_flip, hflip_at]
    cases x i₀ <;> norm_num [c, signVal] <;> ring
  have hsumL := flip.sum_comp (fun x ↦ biasedCoinWeight ε x * (g x * h (x i₀)))
  have hsumR := flip.sum_comp (fun x ↦ biasedCoinWeight ε x * g x)
  have h2 := sum_congr (s₁ := univ) (s₂ := univ) rfl fun x _ ↦ hpair x
  simp only [sum_add_distrib, ← mul_sum] at h2
  rw [hsumL, hsumR, mul_add] at h2
  rw [biasedExpect_eq_sum, biasedExpect_eq_sum]
  linarith [h2]

private def prefixState {n w : ℕ} (π : Equiv.Perm (Fin n)) (P : ReadOnceProgram n (Fin w) Bool)
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) : Fin w :=
  Fin.foldl k (fun q (j : Fin k) ↦ P.step (j.castLE hk) q (x (π (j.castLE hk)))) P.start

private lemma prefixState_succ {n w : ℕ} (π : Equiv.Perm (Fin n))
    (P : ReadOnceProgram n (Fin w) Bool) (x : Fin n → Bool) {m : ℕ} (hm : m + 1 ≤ n) :
    prefixState π P x (m + 1) hm =
      P.step ⟨m, hm⟩ (prefixState π P x m (Nat.le_of_succ_le hm)) (x (π ⟨m, hm⟩)) := by
  rw [prefixState, Fin.foldl_succ_last]
  rfl

private lemma prefixState_update_ge {n w : ℕ} (π : Equiv.Perm (Fin n))
    (P : ReadOnceProgram n (Fin w) Bool) (x : Fin n → Bool) {k m : ℕ} (hk : k ≤ m) (hm : m < n)
    (b : Bool) :
    prefixState π P (Function.update x (π ⟨m, hm⟩) b) k (hk.trans hm.le) =
      prefixState π P x k (hk.trans hm.le) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hjm : j < m := Nat.lt_of_succ_le hk
    have hne : π ⟨j, hjm.trans hm⟩ ≠ π ⟨m, hm⟩ := fun heq ↦ by
      have hval : j = m := congrArg Fin.val (π.injective heq)
      omega
    rw [prefixState_succ, prefixState_succ, ih hjm.le, Function.update_of_ne hne]

private def stepZeroInd (a b : Fin 2) (bit : Bool) : ℝ :=
  if (if bit then b else a) = 0 then 1 else 0

private lemma width_two_markov_step {p q ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (hd : |p - q| ≤ ε) (a0 b0 a1 b1 : Fin 2) :
    |((((1 + ε) / 2) * stepZeroInd a0 b0 false + ((1 - ε) / 2) * stepZeroInd a0 b0 true) * p +
      (((1 + ε) / 2) * stepZeroInd a1 b1 false + ((1 - ε) / 2) * stepZeroInd a1 b1 true) *
        (1 - p)) -
      (((stepZeroInd a0 b0 false + stepZeroInd a0 b0 true) / 2) * q +
        ((stepZeroInd a1 b1 false + stepZeroInd a1 b1 true) / 2) * (1 - q))| ≤ ε := by
  have hd' := abs_le.mp hd
  have hmul0 : 0 ≤ ε * p := mul_nonneg hε0 hp0
  have hmul1 : ε * p ≤ ε := mul_le_of_le_one_right hε0 hp1
  rw [abs_le]
  fin_cases a0 <;> fin_cases b0 <;> fin_cases a1 <;> fin_cases b1 <;>
    norm_num [stepZeroInd] <;> (try constructor) <;> linarith

private lemma width_two_state_zero_diff_le {n : ℕ} (π : Equiv.Perm (Fin n))
    (P : ReadOnceProgram n (Fin 2) Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ)
    (hk : k ≤ n) :
    |biasedExpect ε (fun x ↦ if prefixState π P x k hk = 0 then (1 : ℝ) else 0) -
      biasedExpect 0 (fun x ↦ if prefixState π P x k hk = 0 then (1 : ℝ) else 0)| ≤ ε := by
  induction k with
  | zero =>
    have hconst : (fun x : Fin n → Bool ↦ if prefixState π P x 0 hk = 0 then (1 : ℝ) else 0) =
        fun _ ↦ if P.start = 0 then 1 else 0 := funext fun _ ↦ rfl
    rw [hconst, biasedExpect_const, biasedExpect_const, sub_self, abs_zero]
    exact hε0
  | succ m ih =>
    have hm : m < n := hk
    let ind : (Fin n → Bool) → ℝ := fun x ↦ if prefixState π P x m hm.le = 0 then 1 else 0
    have hεabs : |ε| ≤ 1 := abs_le.mpr ⟨by linarith, hε1⟩
    have hp0 : 0 ≤ biasedExpect ε ind :=
      biasedExpect_nonneg hεabs fun x ↦ by dsimp [ind]; split_ifs <;> norm_num
    have hp1 : biasedExpect ε ind ≤ 1 :=
      (biasedExpect_mono hεabs (g := fun _ ↦ 1) fun x ↦ by
        dsimp [ind]; split_ifs <;> norm_num).trans_eq (biasedExpect_const ε 1)
    let a0 := P.step ⟨m, hm⟩ 0 false
    let b0 := P.step ⟨m, hm⟩ 0 true
    let a1 := P.step ⟨m, hm⟩ 1 false
    let b1 := P.step ⟨m, hm⟩ 1 true
    let c0 : Bool → ℝ := stepZeroInd a0 b0
    let c1 : Bool → ℝ := stepZeroInd a1 b1
    have hpt : ∀ x : Fin n → Bool,
        (if prefixState π P x (m + 1) hk = 0 then (1 : ℝ) else 0) =
          ind x * c0 (x (π ⟨m, hm⟩)) + (1 - ind x) * c1 (x (π ⟨m, hm⟩)) := fun x ↦ by
      rw [prefixState_succ]
      rcases Fin.exists_fin_two.mp ⟨prefixState π P x m hm.le, rfl⟩ with hq | hq
      · have hi : ind x = 1 := ite_eq_left hq
        rw [hi, hq]
        cases x (π ⟨m, hm⟩) <;> simp [c0, stepZeroInd, a0, b0]
      · have hi : ind x = 0 := ite_eq_right (by rw [hq]; decide)
        rw [hi, hq]
        cases x (π ⟨m, hm⟩) <;> simp [c1, stepZeroInd, a1, b1]
    have hinv0 : ∀ x : Fin n → Bool,
        ind (Function.update x (π ⟨m, hm⟩) (!x (π ⟨m, hm⟩))) = ind x := fun x ↦ by
      dsimp [ind]
      rw [prefixState_update_ge π P x le_rfl hm]
    have hinv1 : ∀ x : Fin n → Bool,
        1 - ind (Function.update x (π ⟨m, hm⟩) (!x (π ⟨m, hm⟩))) = 1 - ind x :=
      fun x ↦ by rw [hinv0 x]
    have hexp : ∀ δ : ℝ,
        biasedExpect δ (fun x ↦ if prefixState π P x (m + 1) hk = 0 then (1 : ℝ) else 0) =
          (((1 + δ) / 2) * c0 false + ((1 - δ) / 2) * c0 true) * biasedExpect δ ind +
            (((1 + δ) / 2) * c1 false + ((1 - δ) / 2) * c1 true) * (1 - biasedExpect δ ind) :=
      fun δ ↦ by
        rw [biasedExpect_congr hpt, biasedExpect_add,
          biasedExpect_mul_coord_of_update_inv δ (π ⟨m, hm⟩) hinv0 c0,
          biasedExpect_mul_coord_of_update_inv δ (π ⟨m, hm⟩) hinv1 c1,
          biasedExpect_sub, biasedExpect_const]
    rw [hexp ε, hexp 0]
    have h0simp : (((1 + (0 : ℝ)) / 2) * c0 false + ((1 - (0 : ℝ)) / 2) * c0 true) =
        (c0 false + c0 true) / 2 ∧
        (((1 + (0 : ℝ)) / 2) * c1 false + ((1 - (0 : ℝ)) / 2) * c1 true) =
        (c1 false + c1 true) / 2 := ⟨by ring, by ring⟩
    rw [h0simp.1, h0simp.2]
    exact width_two_markov_step hp0 hp1 hε0 (ih hm.le) a0 b0 a1 b1

/-- **Width-`2` ROBP coin theorem**: for every `f : (Fin n → Bool) → ℝ` satisfying
`ComputableByReadOnceBP 2 f` and every `|ε| ≤ 1`, `|biasedExpect ε f - 𝔼 x, f x| ≤ 2 * |ε|`. -/
theorem readOnceBP_coin_bound_two {n : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hε : |ε| ≤ 1) (hf : ComputableByReadOnceBP 2 f) :
    |biasedExpect ε f - 𝔼 x, f x| ≤ 2 * |ε| := by
  have hnonneg : ∀ {δ : ℝ} {g : (Fin n → Bool) → ℝ}, 0 ≤ δ → δ ≤ 1 →
      ComputableByReadOnceBP 2 g → |biasedExpect δ g - 𝔼 x, g x| ≤ 2 * δ := by
    intro δ g hδ0 hδ1 ⟨π, P, hP⟩
    let ind : (Fin n → Bool) → ℝ := fun x ↦ if prefixState π P x n le_rfl = 0 then 1 else 0
    have hfinal_eq : ∀ x : Fin n → Bool, P.finalState (x ∘ π) = prefixState π P x n le_rfl :=
      fun _ ↦ rfl
    have hpt : ∀ x : Fin n → Bool,
        g x = (signVal (P.accept 0) - signVal (P.accept 1)) * ind x + signVal (P.accept 1) :=
      fun x ↦ by
        rw [← hP x, ReadOnceProgram.eval, hfinal_eq x]
        rcases Fin.exists_fin_two.mp ⟨prefixState π P x n le_rfl, rfl⟩ with hq | hq
        · rw [hq, show ind x = 1 from ite_eq_left hq]
          ring
        · rw [hq, show ind x = 0 from ite_eq_right (by rw [hq]; decide)]
          ring
    let dacc := signVal (P.accept 0) - signVal (P.accept 1)
    have hexp : ∀ η : ℝ, biasedExpect η g = dacc * biasedExpect η ind + signVal (P.accept 1) :=
      fun η ↦ by
        rw [biasedExpect_congr hpt, biasedExpect_add, biasedExpect_mul_left, biasedExpect_const]
    rw [← biasedExpect_zero g, hexp δ, hexp 0,
      show dacc * biasedExpect δ ind + signVal (P.accept 1) -
        (dacc * biasedExpect 0 ind + signVal (P.accept 1)) =
        dacc * (biasedExpect δ ind - biasedExpect 0 ind) by ring,
      abs_mul]
    have habs_acc : |dacc| ≤ 2 := by
      dsimp only [dacc]
      cases P.accept 0 <;> cases P.accept 1 <;> norm_num
    exact mul_le_mul habs_acc (width_two_state_zero_diff_le π P hδ0 hδ1 n le_rfl) (abs_nonneg _)
      zero_le_two
  by_cases hε0 : 0 ≤ ε
  · rw [abs_of_nonneg hε0]
    exact hnonneg hε0 (abs_le.mp hε).2 hf
  · rw [abs_of_neg (lt_of_not_ge hε0), ← neg_neg ε,
      biasedExpect_neg_eq_comp_not (-ε) f, neg_neg,
      ← expect_comp_add (fun _ ↦ true) f]
    exact hnonneg (by linarith) (by linarith [(abs_le.mp hε).1]) (hf.comp_add (fun _ ↦ true))

private lemma pow_le_sq_of_two_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    ε ^ k ≤ ε ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hε0 _) hε1).trans (ih (Nat.le_add_right 2 t))

/-- **Width-`2` ROBP level-`1` Fourier bound**: every `f : (Fin n → Bool) → ℝ` satisfying
`ComputableByReadOnceBP 2 f` satisfies `levelL1Norm 1 f ≤ 2`. -/
theorem levelOneNorm_le_two_of_computableByReadOnceBP_two {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ComputableByReadOnceBP 2 f) : levelL1Norm 1 f ≤ 2 := by
  obtain ⟨σ, hσ⟩ := exists_add_fourierCoeff_singleton_eq_abs f
  let g := fun x : Fin n → Bool ↦ f (x + σ)
  have hg : ComputableByReadOnceBP 2 g := hf.comp_add σ
  have hcoeff_le : ∀ S : Finset (Fin n), |fourierCoeff g S| ≤ 1 :=
    abs_fourierCoeff_le_one_of_abs_le_one fun x ↦ (hg.abs_eq_one x).le
  have hl1 : ∑ S : Finset (Fin n) with #S = 1, fourierCoeff g S = levelL1Norm 1 f := by
    rw [levelOneNorm_eq_sum_singleton]
    symm
    refine sum_nbij (fun i : Fin n ↦ ({i} : Finset (Fin n))) (fun i _ ↦ by simp)
      (fun _ _ _ _ hij ↦ singleton_injective hij) (fun S hS ↦ ?_) (fun i _ ↦ (hσ i).symm)
    obtain ⟨i, hi⟩ := card_eq_one.mp (mem_filter.mp hS).2
    exact ⟨i, mem_univ i, hi.symm⟩
  have heps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → levelL1Norm 1 f ≤ 2 + ε * (2 : ℝ) ^ n :=
    fun ε hε0 hε1 ↦ by
      have hcoin := readOnceBP_coin_bound_two (abs_le.mpr ⟨by linarith, hε1⟩) hg
      rw [abs_of_nonneg hε0.le] at hcoin
      have hexp := biasedExpect_sub_expect ε g
      have hsplit : univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅) =
          univ.filter (fun S : Finset (Fin n) ↦ #S = 1) ∪
            univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ #S) := by
        ext S
        simp only [mem_union, mem_filter, mem_univ, true_and, ← nonempty_iff_ne_empty, ← card_pos]
        omega
      have hdisj : Disjoint (univ.filter (fun S : Finset (Fin n) ↦ #S = 1))
          (univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ #S)) := by
        rw [disjoint_filter]
        intro _ _ h1 h2
        omega
      rw [hsplit, sum_union hdisj] at hexp
      have hdeg1 : (∑ S : Finset (Fin n) with #S = 1, fourierCoeff g S * ε ^ #S) =
          ε * levelL1Norm 1 f := by
        have hc : ∀ S ∈ univ.filter (fun S : Finset (Fin n) ↦ #S = 1),
            fourierCoeff g S * ε ^ #S = ε * fourierCoeff g S := fun S hS ↦ by
          rw [(mem_filter.mp hS).2, pow_one, mul_comm]
        rw [sum_congr rfl hc, ← mul_sum, hl1]
      have hdeg2 : |∑ S : Finset (Fin n) with 2 ≤ #S, fourierCoeff g S * ε ^ #S| ≤
          ε ^ 2 * (2 : ℝ) ^ n := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ S ∈ univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ #S),
            |fourierCoeff g S * ε ^ #S| ≤ ε ^ 2 := fun S hS ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hε0.le _)]
          exact (mul_le_mul (hcoeff_le S)
            (pow_le_sq_of_two_le hε0.le hε1 (mem_filter.mp hS).2)
            (pow_nonneg hε0.le _) zero_le_one).trans_eq (one_mul _)
        refine (sum_le_sum hterm).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
        have hcard : (#(univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ #S)) : ℝ) ≤
            (#(univ : Finset (Finset (Fin n))) : ℝ) := by
          exact_mod_cast card_le_card (subset_univ _)
        refine hcard.trans_eq ?_
        rw [card_univ, Fintype.card_finset, Fintype.card_fin]
        norm_cast
      rw [hdeg1] at hexp
      have h1 := le_abs_self (biasedExpect ε g - 𝔼 x, g x)
      have h2 := neg_abs_le (∑ S : Finset (Fin n) with 2 ≤ #S, fourierCoeff g S * ε ^ #S)
      exact le_of_mul_le_mul_left
        (by linarith : ε * levelL1Norm 1 f ≤ ε * (2 + ε * (2 : ℝ) ^ n)) hε0
  by_contra! hgt
  let δ := levelL1Norm 1 f - 2
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let ε := min (1 : ℝ) (δ / (2 * (2 : ℝ) ^ n))
  have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hε2 : ε * (2 : ℝ) ^ n ≤ δ / 2 := by
    calc ε * (2 : ℝ) ^ n ≤ (δ / (2 * (2 : ℝ) ^ n)) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le
      _ = δ / 2 := by field_simp [hpow.ne']
  linarith [heps ε hε0 (min_le_left _ _)]

-- Non-vacuity and sharpness check: dictator on `Fin 2 → Bool` is width-2 ROBP-computable, not
-- width-1
example :
    ComputableByReadOnceBP 2 (fun x : Fin 2 → Bool ↦ signVal (x 0)) ∧
      ¬ ComputableByReadOnceBP 1 (fun x : Fin 2 → Bool ↦ signVal (x 0)) := by
  refine ⟨computableByReadOnceBP_dictator 0, fun h1 ↦ ?_⟩
  have h0 := levelOneNorm_eq_zero_of_computableByReadOnceBP_one h1
  have heq : (fun x : Fin 2 → Bool ↦ signVal (x 0)) = chi ℝ ({0} : Finset (Fin 2)) :=
    funext fun x ↦ (chi_singleton 0 x).symm
  rw [heq, levelL1Norm_chi] at h0
  norm_num at h0

end SmallWidthBounds

end PaperLib.BooleanCircuit
