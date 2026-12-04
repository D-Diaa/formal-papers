/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.LatticeCubes
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Discrete Forward Differences and Discrete Riesz Kernel Bounds on `ℤ^n`

Discrete multi-index forward differences, discrete Riesz kernels `K_l(m) = m_l / |m|^(n+1)` on
`ℤ^n` (`Fin n → ℤ`), and higher-order discrete difference decay bounds via smooth Euclidean
scaling, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteFwdDiffStep`,
  `PaperLib.BozaCarroDiscreteHardy.discreteFwdDiff`:
  single-coordinate and multi-index discrete forward difference operators on `ℤ^n`.
* `PaperLib.BozaCarroDiscreteHardy.discreteRieszKernel`,
  `PaperLib.BozaCarroDiscreteHardy.euclidRieszKernel`:
  discrete Riesz kernel `K_l` on `ℤ^n` and homogeneous Euclidean Riesz kernel on `ℝ^n`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.norm_discreteFwdDiff_comp_intCast_le_of_bound`,
  `PaperLib.BozaCarroDiscreteHardy.norm_discreteFwdDiff_comp_intCast_le`: mean-value comparison
  bounds
  for multi-index differences of `C^k` functions.
* `PaperLib.BozaCarroDiscreteHardy.exists_norm_iteratedFDeriv_euclidRieszKernel_le`: homogeneous
  derivative decay for `euclidRieszKernel`.
* `PaperLib.BozaCarroDiscreteHardy.exists_norm_discreteFwdDiff_discreteRieszKernel_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_norm_discreteFwdDiff_discreteRieszKernel_all_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_norm_discreteRieszKernel_step_le`: higher-order and
  first-order
  difference decay estimates for `discreteRieszKernel`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Discrete Multi-Index Forward Differences -/
section ForwardDifferences

private def genFwdDiffStep {V : Type*} [Add V] {n : ℕ} (e : Fin n → V) (l : Fin n)
    (f : V → ℂ) (x : V) : ℂ := f (x + e l) - f x

private lemma genFwdDiffStep_comm {V : Type*} [AddCommSemigroup V] {n : ℕ} (e : Fin n → V)
    (l₁ l₂ : Fin n) (f : V → ℂ) :
    genFwdDiffStep e l₁ (genFwdDiffStep e l₂ f) = genFwdDiffStep e l₂ (genFwdDiffStep e l₁ f) := by
  ext x; simp only [genFwdDiffStep, add_assoc]; rw [add_comm (e l₁) (e l₂)]; ring

private lemma iterate_genFwdDiffStep_comm {V : Type*} [AddCommSemigroup V] {n : ℕ} (e : Fin n → V)
    (i l : Fin n) : ∀ (k : ℕ) (f : V → ℂ), (genFwdDiffStep e i)^[k] (genFwdDiffStep e l f) =
      genFwdDiffStep e l ((genFwdDiffStep e i)^[k] f)
  | 0, _ => rfl
  | k + 1, f => by
    rw [Function.iterate_succ_apply, genFwdDiffStep_comm, iterate_genFwdDiffStep_comm e i l k,
      ← Function.iterate_succ_apply]

private def genFwdDiff {V : Type*} [Add V] {n : ℕ} (e : Fin n → V) (α : Fin n → ℕ)
    (f : V → ℂ) : V → ℂ := (List.finRange n).foldr (fun l g ↦ (genFwdDiffStep e l)^[α l] g) f

private lemma genFwdDiff_zero {V : Type*} [Add V] {n : ℕ} (e : Fin n → V) (f : V → ℂ) :
    genFwdDiff e 0 f = f := by
  unfold genFwdDiff; induction (List.finRange n) with | nil => rfl | cons _ _ _ => simp

private lemma multiIdx_eq_zero {n : ℕ} {α : Fin n → ℕ} (hα : (∑ i, α i) = 0) : α = 0 :=
  funext fun i ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα.le)

private lemma split_multiIdx_pos {n k : ℕ} {α : Fin n → ℕ} (hα : (∑ i, α i) = k + 1) :
    ∃ (l : Fin n) (α' : Fin n → ℕ), 0 < α l ∧ α = α' + Pi.single l 1 ∧ (∑ i, α' i) = k := by
  obtain ⟨l, hl⟩ : ∃ l : Fin n, 0 < α l := by
    by_contra h; push Not at h
    have : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i); omega
  let α' : Fin n → ℕ := fun i ↦ if i = l then α i - 1 else α i
  have hα_eq : α = α' + Pi.single l 1 := by
    ext i; by_cases hi : i = l
    · subst hi; simp only [α', ↓reduceIte, Pi.add_apply, Pi.single_eq_same]; omega
    · simp [α', hi]
  have hs : ∑ i : Fin n, (Pi.single l 1 : Fin n → ℕ) i = 1 := by
    rw [Finset.sum_eq_single l] <;> simp +contextual
  have h1 := congrArg (fun f : Fin n → ℕ ↦ ∑ i, f i) hα_eq
  simp only [Pi.add_apply, Finset.sum_add_distrib, hs] at h1
  exact ⟨l, α', hl, hα_eq, by omega⟩

private lemma foldr_genFwdDiffStep_comm {V : Type*} [AddCommSemigroup V] {n : ℕ} (e : Fin n → V)
    (l : Fin n) : ∀ (L : List (Fin n)) (α : Fin n → ℕ) (f : V → ℂ),
      L.foldr (fun i g ↦ (genFwdDiffStep e i)^[α i] g) (genFwdDiffStep e l f) =
        genFwdDiffStep e l (L.foldr (fun i g ↦ (genFwdDiffStep e i)^[α i] g) f)
  | [], _, _ => rfl
  | i :: L, α, f => by
    simp only [List.foldr_cons]; rw [foldr_genFwdDiffStep_comm e l L α f]
    exact iterate_genFwdDiffStep_comm e i l (α i) _

private lemma foldr_genFwdDiffStep_add_single {V : Type*} [AddCommSemigroup V] {n : ℕ}
    (e : Fin n → V) (l : Fin n) : ∀ (L : List (Fin n)), L.Nodup → l ∈ L →
      ∀ (α : Fin n → ℕ) (f : V → ℂ),
        L.foldr (fun i g ↦ (genFwdDiffStep e i)^[(α + (Pi.single l 1 : Fin n → ℕ)) i] g) f =
          genFwdDiffStep e l (L.foldr (fun i g ↦ (genFwdDiffStep e i)^[α i] g) f)
  | [], _, hl, _, _ => by simp at hl
  | i :: L, hnd, hl, α, f => by
    rcases List.nodup_cons.mp hnd with ⟨hiL, hndL⟩; simp only [List.foldr_cons]
    by_cases hil : i = l
    · subst hil
      have hL : ∀ j ∈ L, (α + (Pi.single i 1 : Fin n → ℕ)) j = α j := fun j hj ↦
        by simp [Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact hiL hj)]
      have hfold : L.foldr (fun j g ↦ (genFwdDiffStep e j)^[(α + (Pi.single i 1 : Fin n → ℕ)) j]
          g) f = L.foldr (fun j g ↦ (genFwdDiffStep e j)^[α j] g) f := by
        clear hiL hnd hndL hl; induction L with | nil => rfl | cons j L' ih =>
          simp only [List.foldr_cons]
          rw [hL j List.mem_cons_self, ih fun k hk ↦ hL k (List.mem_cons_of_mem j hk)]
      rw [hfold]; simp only [Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
    · have hlL := (List.mem_cons.mp hl).resolve_left (Ne.symm hil)
      rw [show (α + (Pi.single l 1 : Fin n → ℕ)) i = α i by simp [Pi.single_eq_of_ne hil],
        foldr_genFwdDiffStep_add_single e l L hndL hlL α f]
      exact foldr_genFwdDiffStep_comm e l [i] α _

private lemma genFwdDiff_add_single {V : Type*} [AddCommSemigroup V] {n : ℕ} (e : Fin n → V)
    (α : Fin n → ℕ) (l : Fin n) (f : V → ℂ) :
    genFwdDiff e (α + Pi.single l 1) f = genFwdDiffStep e l (genFwdDiff e α f) :=
  foldr_genFwdDiffStep_add_single e l (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange l) α f

private lemma foldr_genFwdDiffStep_map {V : Type*} [Add V] {n : ℕ} (e : Fin n → V)
    (T : (V → ℂ) → (V → ℂ)) (hT : ∀ l g, genFwdDiffStep e l (T g) = T (genFwdDiffStep e l g)) :
    ∀ (L : List (Fin n)) (α : Fin n → ℕ) (f : V → ℂ),
      L.foldr (fun l g ↦ (genFwdDiffStep e l)^[α l] g) (T f) =
        T (L.foldr (fun l g ↦ (genFwdDiffStep e l)^[α l] g) f)
  | [], _, _ => rfl
  | l :: L, α, f => by
    simp only [List.foldr_cons]; rw [foldr_genFwdDiffStep_map e T hT L α f]
    induction (α l) with
    | zero => rfl | succ k ih => simp only [Function.iterate_succ_apply', ih, hT]

/-- Single-coordinate discrete forward difference `(Δ_l f)(j) = f(j + e_l) - f(j)` on `ℤ^n`. -/
@[expose] def discreteFwdDiffStep {n : ℕ} (l : Fin n) (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) : ℂ :=
  f (j + Pi.single l 1) - f j

/-- Definitional unfolding of `discreteFwdDiffStep`. -/
theorem discreteFwdDiffStep_def {n : ℕ} (l : Fin n) (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteFwdDiffStep l f j = f (j + Pi.single l 1) - f j := rfl

/-- The single-coordinate forward difference of the zero function is zero. -/
@[simp] theorem discreteFwdDiffStep_zero {n : ℕ} (l : Fin n) :
    discreteFwdDiffStep l (0 : (Fin n → ℤ) → ℂ) = 0 := by ext j; simp [discreteFwdDiffStep_def]

/-- Additivity of `discreteFwdDiffStep` in the function argument. -/
@[simp] theorem discreteFwdDiffStep_add {n : ℕ} (l : Fin n) (f g : (Fin n → ℤ) → ℂ) :
    discreteFwdDiffStep l (f + g) = discreteFwdDiffStep l f + discreteFwdDiffStep l g := by
  ext j; simp only [discreteFwdDiffStep_def, Pi.add_apply]; ring

/-- Scalar equivariance of `discreteFwdDiffStep`. -/
@[simp] theorem discreteFwdDiffStep_smul {n : ℕ} (l : Fin n) (c : ℂ) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiffStep l (c • f) = c • discreteFwdDiffStep l f := by
  ext j; simp only [discreteFwdDiffStep_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Negation equivariance of `discreteFwdDiffStep`. -/
@[simp] theorem discreteFwdDiffStep_neg {n : ℕ} (l : Fin n) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiffStep l (-f) = -discreteFwdDiffStep l f := by
  ext j; simp only [discreteFwdDiffStep_def, Pi.neg_apply]; ring

/-- Subtraction linearity of `discreteFwdDiffStep`. -/
@[simp] theorem discreteFwdDiffStep_sub {n : ℕ} (l : Fin n) (f g : (Fin n → ℤ) → ℂ) :
    discreteFwdDiffStep l (f - g) = discreteFwdDiffStep l f - discreteFwdDiffStep l g := by
  ext j; simp only [discreteFwdDiffStep_def, Pi.sub_apply]; ring

/-- Commutativity of single-coordinate forward differences `Δ_{l₁}` and `Δ_{l₂}`. -/
theorem discreteFwdDiffStep_comm {n : ℕ} (l₁ l₂ : Fin n) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiffStep l₁ (discreteFwdDiffStep l₂ f) =
      discreteFwdDiffStep l₂ (discreteFwdDiffStep l₁ f) :=
  genFwdDiffStep_comm (fun i ↦ Pi.single i (1 : ℤ)) l₁ l₂ f

/-- Multi-index discrete forward difference `Δ^α f` on `ℤ^n`, iterating `discreteFwdDiffStep l`
`α l` times across all coordinates `l : Fin n`. -/
@[expose] def discreteFwdDiff {n : ℕ} (α : Fin n → ℕ) (f : (Fin n → ℤ) → ℂ) : (Fin n → ℤ) → ℂ :=
  (List.finRange n).foldr (fun l g ↦ (discreteFwdDiffStep l)^[α l] g) f

/-- Definitional unfolding of `discreteFwdDiff`. -/
theorem discreteFwdDiff_def {n : ℕ} (α : Fin n → ℕ) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff α f =
      (List.finRange n).foldr (fun l g ↦ (discreteFwdDiffStep l)^[α l] g) f := rfl

/-- Zero multi-index forward difference acts as the identity. -/
@[simp] theorem discreteFwdDiff_zero {n : ℕ} (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff (0 : Fin n → ℕ) f = f := genFwdDiff_zero (fun l ↦ Pi.single l (1 : ℤ)) f

/-- Incrementing `α` at `l` composes `discreteFwdDiffStep l` with `discreteFwdDiff α`. -/
theorem discreteFwdDiff_add_single {n : ℕ} (α : Fin n → ℕ) (l : Fin n) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff (α + Pi.single l 1) f = discreteFwdDiffStep l (discreteFwdDiff α f) :=
  genFwdDiff_add_single (fun i ↦ Pi.single i (1 : ℤ)) α l f

/-- Unit multi-index forward difference `Δ^{e_l}` reduces to `discreteFwdDiffStep l`. -/
@[simp] theorem discreteFwdDiff_single_one {n : ℕ} (l : Fin n) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff (Pi.single l 1) f = discreteFwdDiffStep l f := by
  simpa using discreteFwdDiff_add_single 0 l f

/-- Recurrence for iterated single-coordinate forward differences in the order `k`. -/
theorem discreteFwdDiff_single_succ {n : ℕ} (l : Fin n) (k : ℕ) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff (Pi.single l (k + 1)) f =
      discreteFwdDiffStep l (discreteFwdDiff (Pi.single l k) f) := by
  rw [show (Pi.single l (k + 1) : Fin n → ℕ) = Pi.single l k + Pi.single l 1 by
    ext i; by_cases hi : i = l <;> simp [hi], discreteFwdDiff_add_single]

/-- Incrementing `α l` via `Function.update` composes `discreteFwdDiffStep l`. -/
theorem discreteFwdDiff_update_succ {n : ℕ} (α : Fin n → ℕ) (l : Fin n) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff (Function.update α l (α l + 1)) f =
      discreteFwdDiffStep l (discreteFwdDiff α f) := by
  rw [show Function.update α l (α l + 1) = α + Pi.single l 1 by
    ext i; by_cases hi : i = l <;> simp [hi], discreteFwdDiff_add_single]

/-- Semigroup composition law `Δ^{α + β} f = Δ^α (Δ^β f)` for forward differences. -/
theorem discreteFwdDiff_add {n : ℕ} (α β : Fin n → ℕ) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff (α + β) f = discreteFwdDiff α (discreteFwdDiff β f) := by
  suffices h : ∀ k : ℕ, ∀ α β : Fin n → ℕ, (∑ i, α i) = k →
      discreteFwdDiff (α + β) f = discreteFwdDiff α (discreteFwdDiff β f) from
    h (∑ i, α i) α β rfl
  intro k; induction k with
  | zero => intro α β hα; rw [multiIdx_eq_zero hα]; simp
  | succ k ih =>
    intro α β hα; obtain ⟨l, α', _, hα_eq, hα'_sum⟩ := split_multiIdx_pos hα
    rw [hα_eq, add_right_comm, discreteFwdDiff_add_single, discreteFwdDiff_add_single,
      ih α' β hα'_sum]

/-- Commutativity of multi-index forward differences `Δ^α` and `Δ^β`. -/
theorem discreteFwdDiff_comm {n : ℕ} (α β : Fin n → ℕ) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff α (discreteFwdDiff β f) = discreteFwdDiff β (discreteFwdDiff α f) := by
  rw [← discreteFwdDiff_add, add_comm, discreteFwdDiff_add]

/-- Multi-index forward differences vanish on the zero function. -/
@[simp] theorem discreteFwdDiff_zero_fun {n : ℕ} (α : Fin n → ℕ) :
    discreteFwdDiff α (0 : (Fin n → ℤ) → ℂ) = 0 :=
  foldr_genFwdDiffStep_map (fun i ↦ Pi.single i (1 : ℤ)) (fun _ ↦ 0)
    (fun _ _ ↦ by ext x; simp [genFwdDiffStep]) (List.finRange n) α 0

/-- Additivity of `discreteFwdDiff α` in the function argument. -/
@[simp] theorem discreteFwdDiff_add_fun {n : ℕ} (α : Fin n → ℕ) (f g : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff α (f + g) = discreteFwdDiff α f + discreteFwdDiff α g := by
  unfold discreteFwdDiff; induction (List.finRange n) with
  | nil => rfl
  | cons l L ih =>
    simp only [List.foldr_cons]; rw [ih]; clear ih; induction (α l) with
    | zero => rfl
    | succ k ihk => simp only [Function.iterate_succ_apply', ihk, discreteFwdDiffStep_add]

/-- Scalar equivariance of `discreteFwdDiff α`. -/
@[simp] theorem discreteFwdDiff_smul_fun {n : ℕ} (α : Fin n → ℕ) (c : ℂ) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff α (c • f) = c • discreteFwdDiff α f :=
  foldr_genFwdDiffStep_map (fun i ↦ Pi.single i (1 : ℤ)) (c • ·)
    (fun l g ↦ by ext x; simp [genFwdDiffStep, smul_eq_mul]; ring) (List.finRange n) α f

/-- Negation equivariance of `discreteFwdDiff α`. -/
@[simp] theorem discreteFwdDiff_neg_fun {n : ℕ} (α : Fin n → ℕ) (f : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff α (-f) = -discreteFwdDiff α f := by
  simpa using discreteFwdDiff_smul_fun α (-1 : ℂ) f

/-- Subtraction linearity of `discreteFwdDiff α`. -/
@[simp] theorem discreteFwdDiff_sub_fun {n : ℕ} (α : Fin n → ℕ) (f g : (Fin n → ℤ) → ℂ) :
    discreteFwdDiff α (f - g) = discreteFwdDiff α f - discreteFwdDiff α g := by
  rw [sub_eq_add_neg, discreteFwdDiff_add_fun, discreteFwdDiff_neg_fun, ← sub_eq_add_neg]

/-- Translation equivariance of `discreteFwdDiff α` on `ℤ^n`. -/
theorem discreteFwdDiff_translate {n : ℕ} (α : Fin n → ℕ) (f : (Fin n → ℤ) → ℂ) (v : Fin n → ℤ) :
    discreteFwdDiff α (fun j ↦ f (j + v)) = fun j ↦ discreteFwdDiff α f (j + v) :=
  foldr_genFwdDiffStep_map (fun i ↦ Pi.single i (1 : ℤ)) (fun g x ↦ g (x + v))
    (fun l g ↦ by ext x; simp [genFwdDiffStep, add_right_comm]) (List.finRange n) α f

private lemma intBox_step {n : ℕ} {m j : Fin n → ℤ} {α α' : Fin n → ℕ} {l : Fin n}
    (hα : α = α' + Pi.single l 1) :
    ((∀ i, (m + (Pi.single l 1 : Fin n → ℤ)) i ≤ j i ∧
      j i ≤ (m + (Pi.single l 1 : Fin n → ℤ)) i + α' i) → ∀ i, m i ≤ j i ∧ j i ≤ m i + α i) ∧
    ((∀ i, m i ≤ j i ∧ j i ≤ m i + α' i) → ∀ i, m i ≤ j i ∧ j i ≤ m i + α i) := by
  refine ⟨fun hj i ↦ ?_, fun hj i ↦ ?_⟩ <;>
    (have hi := hj i; have hαi := congrFun hα i; rcases eq_or_ne i l with rfl | hil)
  · simp only [Pi.add_apply, Pi.single_eq_same] at hi hαi; omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hil, add_zero] at hi hαi; omega
  · simp only [Pi.add_apply, Pi.single_eq_same] at hαi; omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hil, add_zero] at hαi; omega

/-- Box locality: `Δ^α f m` depends only on values of `f` in `∏ i, [m i, m i + α i]`. -/
theorem discreteFwdDiff_congr_box {n : ℕ} {α : Fin n → ℕ} {f g : (Fin n → ℤ) → ℂ}
    {m : Fin n → ℤ} (hfg : ∀ j : Fin n → ℤ, (∀ i, m i ≤ j i ∧ j i ≤ m i + α i) → f j = g j) :
    discreteFwdDiff α f m = discreteFwdDiff α g m := by
  suffices h : ∀ k : ℕ, ∀ (α : Fin n → ℕ) (m : Fin n → ℤ), (∑ i, α i) = k →
      (∀ j, (∀ i, m i ≤ j i ∧ j i ≤ m i + α i) → f j = g j) →
      discreteFwdDiff α f m = discreteFwdDiff α g m from h (∑ i, α i) α m rfl hfg
  intro k; induction k with
  | zero => intro α m hα hbox; rw [multiIdx_eq_zero hα]; simpa using hbox m fun _ ↦ ⟨le_rfl,
    by simp⟩
  | succ k ih =>
    intro α m hα hbox; obtain ⟨l, α', _, hα_eq, hα'_sum⟩ := split_multiIdx_pos hα
    rw [hα_eq, discreteFwdDiff_add_single, discreteFwdDiff_add_single, discreteFwdDiffStep_def,
      discreteFwdDiffStep_def, ih α' (m + Pi.single l 1) hα'_sum
      (fun j hj ↦ hbox j ((intBox_step hα_eq).1 hj)),
      ih α' m hα'_sum (fun j hj ↦ hbox j ((intBox_step hα_eq).2 hj))]

/-- Elementary triangle-inequality bound `‖Δ^α f m‖ ≤ 2^|α| * C` from a uniform box bound. -/
theorem norm_discreteFwdDiff_le_two_pow_mul {n : ℕ} {α : Fin n → ℕ} {f : (Fin n → ℤ) → ℂ}
    {m : Fin n → ℤ} {C : ℝ}
    (hf : ∀ j : Fin n → ℤ, (∀ i, m i ≤ j i ∧ j i ≤ m i + α i) → ‖f j‖ ≤ C) :
    ‖discreteFwdDiff α f m‖ ≤ 2 ^ (∑ i, α i) * C := by
  suffices h : ∀ k : ℕ, ∀ (α : Fin n → ℕ) (m : Fin n → ℤ), (∑ i, α i) = k →
      (∀ j, (∀ i, m i ≤ j i ∧ j i ≤ m i + α i) → ‖f j‖ ≤ C) →
      ‖discreteFwdDiff α f m‖ ≤ 2 ^ k * C from h (∑ i, α i) α m rfl hf
  intro k; induction k with
  | zero => intro α m hα hbox; rw [multiIdx_eq_zero hα]; simpa using hbox m fun _ ↦ ⟨le_rfl,
    by simp⟩
  | succ k ih =>
    intro α m hα hbox; obtain ⟨l, α', _, hα_eq, hα'_sum⟩ := split_multiIdx_pos hα
    have h1 := ih α' (m + Pi.single l 1) hα'_sum fun j hj ↦ hbox j ((intBox_step hα_eq).1 hj)
    have h0 := ih α' m hα'_sum fun j hj ↦ hbox j ((intBox_step hα_eq).2 hj)
    rw [hα_eq, discreteFwdDiff_add_single, discreteFwdDiffStep_def]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h0).trans_eq (by rw [pow_succ']; ring))

private def realBox {n : ℕ} (x : Fin n → ℝ) (α : Fin n → ℕ) : Set (Fin n → ℝ) :=
  {y | ∀ i, x i ≤ y i ∧ y i ≤ x i + (α i : ℝ)}

private lemma realBox_step {n : ℕ} {x : Fin n → ℝ} {α α' : Fin n → ℕ} {l : Fin n}
    (hα : α = α' + Pi.single l 1) :
    realBox (x + Pi.single l 1) α' ⊆ realBox x α ∧ realBox x α' ⊆ realBox x α := by
  refine ⟨fun y hy i ↦ ?_, fun y hy i ↦ ?_⟩ <;>
    (have hi := hy i; have hαi := congrFun hα i; rcases eq_or_ne i l with rfl | hil)
  · simp only [Pi.add_apply, Pi.single_eq_same] at hi hαi; push_cast [hαi]
    exact ⟨by linarith, by linarith⟩
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hil, add_zero] at hi hαi; rw [hαi]; exact hi
  · simp only [Pi.add_apply, Pi.single_eq_same] at hαi; push_cast [hαi]; exact ⟨hi.1, by linarith⟩
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hil, add_zero] at hαi; rw [hαi]; exact hi

private lemma genFwdDiff_comp_intCast {n : ℕ} (α : Fin n → ℕ) (g : (Fin n → ℝ) → ℂ)
    (m : Fin n → ℤ) : discreteFwdDiff α (fun j ↦ g (fun i ↦ (j i : ℝ))) m =
      genFwdDiff (fun l ↦ Pi.single l (1 : ℝ)) α g (fun i ↦ (m i : ℝ)) := by
  suffices h : ∀ k : ℕ, ∀ (α : Fin n → ℕ) (m : Fin n → ℤ), (∑ i, α i) = k →
      discreteFwdDiff α (fun j ↦ g (fun i ↦ (j i : ℝ))) m =
        genFwdDiff (fun l ↦ Pi.single l (1 : ℝ)) α g (fun i ↦ (m i : ℝ)) from
    h (∑ i, α i) α m rfl
  intro k; induction k with
  | zero => intro α m hα; rw [multiIdx_eq_zero hα]; simp [genFwdDiff_zero]
  | succ k ih =>
    intro α m hα; obtain ⟨l, α', _, hα_eq, hα'_sum⟩ := split_multiIdx_pos hα
    have hcast : (fun i ↦ ((m + (Pi.single l 1 : Fin n → ℤ)) i : ℝ)) =
        (fun i ↦ (m i : ℝ)) + Pi.single l (1 : ℝ) := by ext i; by_cases hi : i = l <;> simp [hi]
    rw [hα_eq, discreteFwdDiff_add_single, genFwdDiff_add_single, discreteFwdDiffStep_def,
      genFwdDiffStep, ih α' (m + Pi.single l 1) hα'_sum, ih α' m hα'_sum, hcast]

private lemma hasDerivAt_genFwdDiff {n : ℕ} (F F' : ℝ → (Fin n → ℝ) → ℂ) (t : ℝ) :
    ∀ (k : ℕ) (β : Fin n → ℕ) (z : Fin n → ℝ), (∑ i, β i) = k →
      (∀ y ∈ realBox z β, HasDerivAt (fun s ↦ F s y) (F' t y) t) →
      HasDerivAt (fun s ↦ genFwdDiff (fun l ↦ Pi.single l (1 : ℝ)) β (F s) z)
        (genFwdDiff (fun l ↦ Pi.single l (1 : ℝ)) β (F' t) z) t
  | 0, β, z, hβ, hF => by
    rw [multiIdx_eq_zero hβ]; simpa [genFwdDiff_zero] using hF z fun _ ↦ ⟨le_rfl, by simp⟩
  | k + 1, β, z, hβ, hF => by
    obtain ⟨r, β', _, hβ_eq, hβ'_sum⟩ := split_multiIdx_pos hβ
    have h1 := hasDerivAt_genFwdDiff F F' t k β' (z + Pi.single r 1) hβ'_sum fun y hy ↦
      hF y ((realBox_step hβ_eq).1 hy)
    have h0 := hasDerivAt_genFwdDiff F F' t k β' z hβ'_sum fun y hy ↦
      hF y ((realBox_step hβ_eq).2 hy)
    simp_rw [hβ_eq, genFwdDiff_add_single, genFwdDiffStep]; exact h1.sub h0

private lemma norm_iteratedFDeriv_fderiv_apply_le {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {g : (Fin n → ℝ) → ℂ} (hg : ContDiffOn ℝ (k + 1) g U)
    {z : Fin n → ℝ} (hz : z ∈ U) (l : Fin n) :
    ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y (Pi.single l (1 : ℝ))) z‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) g z‖ := by
  let L : ((Fin n → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ))
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
    simpa [L, Pi.norm_single] using φ.le_opNorm (Pi.single l (1 : ℝ))
  have heq : Set.EqOn (fun y ↦ fderiv ℝ g y (Pi.single l (1 : ℝ)))
      (L ∘ fderivWithin ℝ g U) U := fun y hy ↦ by simp [L, fderivWithin_of_isOpen hU hy]
  rw [← iteratedFDerivWithin_of_isOpen k hU hz, iteratedFDerivWithin_congr heq hz,
    L.iteratedFDerivWithin_comp_left ((hg.fderivWithin hU.uniqueDiffOn (m := k)
      (by norm_cast)) z hz) hU.uniqueDiffOn hz le_rfl]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le L _).trans ?_
  rw [norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hz,
    iteratedFDerivWithin_of_isOpen (k + 1) hU hz]
  exact mul_le_of_le_one_left (norm_nonneg _) hL_norm

private lemma norm_genFwdDiff_le_of_contDiffOn {n : ℕ} :
    ∀ (k : ℕ) (α : Fin n → ℕ), (∑ i, α i) = k →
      ∀ {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℂ} {x : Fin n → ℝ} {B : ℝ},
        IsOpen U → ContDiffOn ℝ k g U → realBox x α ⊆ U →
        (∀ y ∈ realBox x α, ‖iteratedFDeriv ℝ k g y‖ ≤ B) →
        ‖genFwdDiff (fun l ↦ Pi.single l (1 : ℝ)) α g x‖ ≤ B
  | 0, α, hα, U, g, x, B, _, _, _, hB => by
    rw [multiIdx_eq_zero hα]; simpa [genFwdDiff_zero] using hB x fun _ ↦ ⟨le_rfl, by simp⟩
  | k + 1, α, hα, U, g, x, B, hU, hg, hbox, hB => by
    obtain ⟨l, α', _, hα_eq, hα'_sum⟩ := split_multiIdx_pos hα
    let e : Fin n → (Fin n → ℝ) := fun i ↦ Pi.single i 1
    have hseg : ∀ y ∈ realBox x α', ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • e l ∈ realBox x α :=
      fun y hy t ht i ↦ by
      have hi := hy i; have hαi := congrFun hα_eq i; rcases ht with ⟨ht0, ht1⟩
      rcases eq_or_ne i l with rfl | hil
      · simp only [e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hαi ⊢
        push_cast [hαi]; exact ⟨by linarith, by linarith⟩
      · simp only [e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hil, smul_eq_mul, mul_zero,
          add_zero] at hαi ⊢; rw [hαi]; exact hi
    let H : ℝ → ℂ := fun s ↦ genFwdDiff e α' (fun y ↦ g (y + s • e l)) x
    let H' : ℝ → ℂ := fun s ↦ genFwdDiff e α' (fun y ↦ fderiv ℝ g (y + s • e l) (e l)) x
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s := fun s hs ↦
      (hasDerivAt_genFwdDiff (fun t y ↦ g (y + t • e l))
        (fun t y ↦ fderiv ℝ g (y + t • e l) (e l)) s k α' x hα'_sum fun y hy ↦
        ((hg.contDiffAt (hU.mem_nhds (hbox (hseg y hy s hs)))).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt s
          (by simpa using ((hasDerivAt_id s).smul_const (e l)).const_add y)).hasDerivWithinAt
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H' s‖ ≤ B := fun s hs ↦ by
      let v := s • e l; let Ut := (fun y ↦ y + v) ⁻¹' U
      have hbox_t : realBox x α' ⊆ Ut := fun y hy ↦ hbox (hseg y hy s hs)
      have hFt_cd : ContDiffOn ℝ k (fun y ↦ fderiv ℝ g (y + v) (e l)) Ut := by
        let L : ((Fin n → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (e l)
        refine (L.contDiff.comp_contDiffOn ((hg.fderivWithin hU.uniqueDiffOn (m := k)
          (by norm_cast)).comp (contDiffOn_id.add contDiffOn_const) fun _ hy ↦ hy)).congr
          fun y hy ↦ ?_
        change fderiv ℝ g (y + v) (e l) = fderivWithin ℝ g U (y + v) (e l)
        rw [fderivWithin_of_isOpen hU hy]
      refine norm_genFwdDiff_le_of_contDiffOn k α' hα'_sum
        (hU.preimage (continuous_id.add continuous_const)) hFt_cd hbox_t fun y hy ↦ ?_
      rw [iteratedFDeriv_comp_add_right (f := fun w ↦ fderiv ℝ g w (e l)) k v y]
      exact (norm_iteratedFDeriv_fderiv_apply_le hU hg (hbox_t hy) l).trans
        (hB (y + v) (hseg y hy s hs))
    have htrans : genFwdDiff e α' (fun y ↦ g (y + e l)) x = genFwdDiff e α' g (x + e l) :=
      congrFun (foldr_genFwdDiffStep_map e (fun h y ↦ h (y + e l))
        (fun i h ↦ by ext y; simp [genFwdDiffStep, add_right_comm]) (List.finRange n) α' g) x
    rw [show genFwdDiff e α g x = H 1 - H 0 by
      dsimp only [H]; rw [hα_eq, genFwdDiff_add_single, genFwdDiffStep,
        show (fun y ↦ g (y + (1 : ℝ) • e l)) = fun y ↦ g (y + e l) by ext; simp, htrans, zero_smul,
        show (fun y ↦ g (y + 0)) = g by ext; simp]]
    simpa using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Bound version of `norm_discreteFwdDiff_comp_intCast_le`: if `‖iteratedFDeriv ℝ k g y‖ ≤ B`
on `m + [0, k]^n`, then `‖Δ^α (g ∘ Int.cast) m‖ ≤ B`. -/
theorem norm_discreteFwdDiff_comp_intCast_le_of_bound {n k : ℕ} {α : Fin n → ℕ}
    (hα : (∑ i, α i) = k) {U : Set (Fin n → ℝ)} (hU : IsOpen U) {g : (Fin n → ℝ) → ℂ}
    (hg : ContDiffOn ℝ k g U) (m : Fin n → ℤ) {B : ℝ}
    (hbox : {y : Fin n → ℝ | ∀ i, (m i : ℝ) ≤ y i ∧ y i ≤ (m i : ℝ) + k} ⊆ U)
    (hB : ∀ y ∈ {y : Fin n → ℝ | ∀ i, (m i : ℝ) ≤ y i ∧ y i ≤ (m i : ℝ) + k},
      ‖iteratedFDeriv ℝ k g y‖ ≤ B) :
    ‖discreteFwdDiff α (fun j ↦ g (fun i ↦ (j i : ℝ))) m‖ ≤ B := by
  have hα_sub : realBox (fun i ↦ (m i : ℝ)) α ⊆
      {y : Fin n → ℝ | ∀ i, (m i : ℝ) ≤ y i ∧ y i ≤ (m i : ℝ) + k} := fun _ hy i ↦
    ⟨(hy i).1, (hy i).2.trans (add_le_add_right (Nat.cast_le.mpr (by
      have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega)) _)⟩
  rw [genFwdDiff_comp_intCast]
  exact norm_genFwdDiff_le_of_contDiffOn k α hα hU hg (hα_sub.trans hbox)
    fun y hy ↦ hB y (hα_sub hy)

/-- Continuous-to-discrete multi-index forward difference bound via the Mean Value Theorem:
if `g : (Fin n → ℝ) → ℂ` is `C^k` on an open set `U` containing `m + [0, k]^n`, then for
`∑ i, α i = k`, `‖Δ^α (g ∘ Int.cast) m‖` is bounded by `sup_{y ∈ m + [0, k]^n} ‖D^k g y‖`. -/
theorem norm_discreteFwdDiff_comp_intCast_le {n k : ℕ} {α : Fin n → ℕ} (hα : (∑ i, α i) = k)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {g : (Fin n → ℝ) → ℂ} (hg : ContDiffOn ℝ k g U)
    (m : Fin n → ℤ) (hbox : {y : Fin n → ℝ | ∀ i, (m i : ℝ) ≤ y i ∧ y i ≤ (m i : ℝ) + k} ⊆ U) :
    ‖discreteFwdDiff α (fun j ↦ g (fun i ↦ (j i : ℝ))) m‖ ≤ sSup ((fun y ↦
      ‖iteratedFDeriv ℝ k g y‖) '' {y : Fin n → ℝ | ∀ i, (m i : ℝ) ≤ y i ∧
        y i ≤ (m i : ℝ) + k}) := by
  let box : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ i, (m i : ℝ) ≤ y i ∧ y i ≤ (m i : ℝ) + k}
  have hbox_eq : box = Set.univ.pi fun i ↦ Set.Icc (m i : ℝ) ((m i : ℝ) + k) := by
    rw [Set.ext_iff]; intro y; simp only [box, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  have hcont : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ k g y‖) box :=
    ((hg.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).mono hbox |>.congr fun y hy ↦
      (iteratedFDerivWithin_of_isOpen k hU (hbox hy)).symm).norm
  have hbdd := ((hbox_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc).image_of_continuousOn
    hcont).bddAbove
  exact norm_discreteFwdDiff_comp_intCast_le_of_bound hα hU hg m hbox fun y hy ↦
    le_csSup hbdd ⟨y, hy, rfl⟩

end ForwardDifferences

/-! ### 2. Discrete Riesz Kernel and Higher-Order Difference Decay -/
section RieszKernel

/-- Discrete Riesz kernel `K_l(m) = m_l / |m|^(n + 1)` on `ℤ^n` (`0` at `m = 0`). -/
@[expose] noncomputable def discreteRieszKernel (n : ℕ) (l : Fin n) (m : Fin n → ℤ) : ℂ :=
  if m = 0 then 0 else (((m l : ℝ) / discreteLatticeNorm m ^ (n + 1) : ℝ) : ℂ)

/-- Definitional unfolding of `discreteRieszKernel`. -/
theorem discreteRieszKernel_def (n : ℕ) (l : Fin n) (m : Fin n → ℤ) :
    discreteRieszKernel n l m =
      if m = 0 then 0 else (((m l : ℝ) / discreteLatticeNorm m ^ (n + 1) : ℝ) : ℂ) := rfl

/-- The discrete Riesz kernel vanishes at the origin. -/
@[simp] theorem discreteRieszKernel_zero (n : ℕ) (l : Fin n) :
    discreteRieszKernel n l 0 = 0 := by simp [discreteRieszKernel_def]

/-- Oddness of the discrete Riesz kernel: `K_l(-m) = -K_l(m)`. -/
@[simp] theorem discreteRieszKernel_neg (n : ℕ) (l : Fin n) (m : Fin n → ℤ) :
    discreteRieszKernel n l (-m) = -discreteRieszKernel n l m := by
  by_cases hm : m = 0; · subst hm; simp
  · simp only [discreteRieszKernel_def, hm, neg_ne_zero.mpr hm, ↓reduceIte, Pi.neg_apply,
      Int.cast_neg, discreteLatticeNorm_neg, neg_div, Complex.ofReal_neg]

/-- Pointwise decay `‖K_l(m)‖ ≤ |m|^{-n}` for nonzero `m : Fin n → ℤ`. -/
theorem norm_discreteRieszKernel_le {n : ℕ} (l : Fin n) {m : Fin n → ℤ} (hm : m ≠ 0) :
    ‖discreteRieszKernel n l m‖ ≤ discreteLatticeNorm m ^ (-(n : ℝ)) := by
  have hpos := discreteLatticeNorm_pos_iff.mpr hm
  simp only [discreteRieszKernel_def, hm, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_pow, abs_of_pos hpos]
  exact (div_le_div_of_nonneg_right (abs_coord_le_discreteLatticeNorm m l)
    (by positivity)).trans_eq (by rw [pow_succ', div_mul_cancel_left₀ hpos.ne',
      ← Real.rpow_natCast, ← Real.rpow_neg hpos.le])

/-- Uniform bound `‖K_l(m)‖ ≤ 1` on `ℤ^n`. -/
theorem norm_discreteRieszKernel_le_one (n : ℕ) (l : Fin n) (m : Fin n → ℤ) :
    ‖discreteRieszKernel n l m‖ ≤ 1 := by
  by_cases hm : m = 0; · subst hm; simp
  · exact (norm_discreteRieszKernel_le l hm).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_discreteLatticeNorm_of_ne_zero hm) (by simp))

/-- Smooth homogeneous Euclidean Riesz kernel `x_l * (∑ i, x_i^2)^(-(n + 1)/2)` on `ℝ^n`. -/
@[expose] noncomputable def euclidRieszKernel (n : ℕ) (l : Fin n) (x : Fin n → ℝ) : ℝ :=
  x l * (∑ i, (x i) ^ 2) ^ (-((n + 1 : ℝ) / 2))

/-- Definitional unfolding of `euclidRieszKernel`. -/
theorem euclidRieszKernel_def (n : ℕ) (l : Fin n) (x : Fin n → ℝ) :
    euclidRieszKernel n l x = x l * (∑ i, (x i) ^ 2) ^ (-((n + 1 : ℝ) / 2)) := rfl

private lemma sum_sq_pos_iff {n : ℕ} (x : Fin n → ℝ) : 0 < ∑ i : Fin n, (x i) ^ 2 ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  refine ⟨fun ⟨_, hne⟩ hx ↦ hne (by subst hx; simp), fun hx ↦
    ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun h0 ↦ hx (funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)))⟩⟩

/-- Positive homogeneity of `euclidRieszKernel` of degree `-n`. -/
theorem euclidRieszKernel_smul {n : ℕ} (l : Fin n) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    euclidRieszKernel n l (t • x) = t ^ (-(n : ℝ)) * euclidRieszKernel n l x := by
  have hsum : ∑ i : Fin n, (t • x) i ^ 2 = t ^ 2 * ∑ i : Fin n, (x i) ^ 2 := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [euclidRieszKernel_def, euclidRieszKernel_def, Pi.smul_apply, smul_eq_mul, hsum,
    Real.mul_rpow (sq_nonneg t) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Real.rpow_natCast t 2,
    ← Real.rpow_mul ht.le, show ((2 : ℕ) : ℝ) * -((n + 1 : ℝ) / 2) = -((n : ℝ) + 1) by
      norm_num; ring]
  have hpow : t * t ^ (-((n : ℝ) + 1)) = t ^ (-(n : ℝ)) := by
    conv_lhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [show t * x l * (t ^ (-((n : ℝ) + 1)) * (∑ i, (x i) ^ 2) ^ (-((n + 1 : ℝ) / 2))) =
      (t * t ^ (-((n : ℝ) + 1))) * (x l * (∑ i, (x i) ^ 2) ^ (-((n + 1 : ℝ) / 2))) by ring, hpow]

/-- Smoothness of `euclidRieszKernel n l` on `ℝ^n \ {0}`. -/
theorem contDiffOn_euclidRieszKernel (n : ℕ) (l : Fin n) :
    ContDiffOn ℝ ⊤ (euclidRieszKernel n l) {x : Fin n → ℝ | x ≠ 0} :=
  (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l).contDiffOn.mul
    ((ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).pow 2).contDiffOn
      |>.rpow_const_of_ne fun x hx ↦ ((sum_sq_pos_iff x).mpr hx).ne')

/-- Coincidence of `euclidRieszKernel` and `discreteRieszKernel` on nonzero lattice points. -/
theorem euclidRieszKernel_intCast {n : ℕ} (l : Fin n) {m : Fin n → ℤ} (hm : m ≠ 0) :
    (euclidRieszKernel n l (fun i ↦ (m i : ℝ)) : ℂ) = discreteRieszKernel n l m := by
  have hpos := discreteLatticeNorm_pos_iff.mpr hm
  have hrpow : (discreteLatticeNorm m ^ 2) ^ (-((n + 1 : ℝ) / 2)) =
      (discreteLatticeNorm m ^ (n + 1))⁻¹ := by
    rw [← Real.rpow_natCast (discreteLatticeNorm m) 2, ← Real.rpow_mul hpos.le,
      show ((2 : ℕ) : ℝ) * -((n + 1 : ℝ) / 2) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [euclidRieszKernel_def, show ∑ i : Fin n, (m i : ℝ) ^ 2 = discreteLatticeNorm m ^ 2 by
    rw [discreteLatticeNorm_sq, PaperLib.Lattice.cast_latticeNormSq], hrpow,
    discreteRieszKernel_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), div_eq_mul_inv]

private lemma iteratedFDeriv_euclidRieszKernel_smul {n k : ℕ} (l : Fin n) {t : ℝ} (ht : 0 < t)
    {u : Fin n → ℝ} (hu : u ≠ 0) : iteratedFDeriv ℝ k (euclidRieszKernel n l) (t • u) =
      t ^ (-(n : ℝ) - k) • iteratedFDeriv ℝ k (euclidRieszKernel n l) u := by
  let U : Set (Fin n → ℝ) := {x | x ≠ 0}
  let T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := t • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hcd := (contDiffOn_euclidRieszKernel n l).of_le (le_top : (k : ℕ∞ω) ≤ ⊤)
  have hTU : T ⁻¹' U = U := by ext x; simp [U, T, ht.ne']
  have htu : T u ∈ U := by simpa [T, U, ht.ne'] using hu
  have htu' : t • u ∈ {x : Fin n → ℝ | x ≠ 0} := htu
  have hcomp := T.iteratedFDerivWithin_comp_right (x := u) hcd isOpen_ne.uniqueDiffOn
    (by rw [hTU]; exact isOpen_ne.uniqueDiffOn) htu le_rfl
  rw [hTU] at hcomp
  have hcongr : Set.EqOn (euclidRieszKernel n l ∘ T)
      ((t ^ (-(n : ℝ))) • euclidRieszKernel n l) U := fun x _ ↦ euclidRieszKernel_smul l ht x
  have hleft : iteratedFDerivWithin ℝ k (euclidRieszKernel n l ∘ T) U u =
      t ^ (-(n : ℝ)) • iteratedFDeriv ℝ k (euclidRieszKernel n l) u := by
    rw [iteratedFDerivWithin_congr hcongr hu, iteratedFDerivWithin_const_smul_apply
      (a := t ^ (-(n : ℝ))) (hcd u hu) isOpen_ne.uniqueDiffOn hu,
      iteratedFDerivWithin_of_isOpen k isOpen_ne hu]
  have hright : ((iteratedFDerivWithin ℝ k (euclidRieszKernel n l) U
      (T u)).compContinuousLinearMap (fun _ ↦ T)) =
      t ^ k • iteratedFDeriv ℝ k (euclidRieszKernel n l) (t • u) := by
    ext v; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, T,
      ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul]
    rw [show U = {x : Fin n → ℝ | x ≠ 0} from rfl, iteratedFDerivWithin_of_isOpen k isOpen_ne htu']
    simpa [smul_eq_mul] using
      (iteratedFDeriv ℝ k (euclidRieszKernel n l) (t • u)).map_smul_univ (fun _ ↦ t) v
  have heq := hleft.symm.trans (hcomp.trans hright)
  rw [← one_smul ℝ (iteratedFDeriv ℝ k (euclidRieszKernel n l) (t • u)),
    ← inv_mul_cancel₀ (pow_pos ht k).ne', ← smul_smul, ← heq, smul_smul,
    ← Real.rpow_natCast t k, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 2; ring

/-- Homogeneous derivative decay `‖D^k K̃_l(x)‖ ≤ C |x|^{-n - k}` on `ℝ^n \ {0}`. -/
theorem exists_norm_iteratedFDeriv_euclidRieszKernel_le (n k : ℕ) (l : Fin n) :
    ∃ C ≥ (0 : ℝ), ∀ x : Fin n → ℝ, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (euclidRieszKernel n l) x‖ ≤
        C * (√(∑ i, (x i) ^ 2)) ^ (-(n : ℝ) - k) := by
  let S : Set (Fin n → ℝ) := {x | ∑ i, (x i) ^ 2 = 1}
  have hSU : S ⊆ {x | x ≠ 0} := fun x hx h0 ↦ by
    have : ∑ i : Fin n, (x i) ^ 2 = 0 := by subst h0; simp
    linarith [hx.symm]
  have hS_bdd : S ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
    have hsq : (x i) ^ 2 ≤ 1 ^ 2 := by
      have := Finset.single_le_sum (f := fun j ↦ (x j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
      change ∑ j, (x j) ^ 2 = 1 at hx; linarith
    simpa [Real.norm_eq_abs] using abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
  obtain ⟨C, hC0, hC⟩ := ((contDiffOn_euclidRieszKernel n l).of_le le_top)
    |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_ne
      ((isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
        (isClosed_eq (by fun_prop) continuous_const) hS_bdd) hSU
  refine ⟨C, hC0, fun x hx ↦ ?_⟩
  let r : ℝ := √(∑ i, (x i) ^ 2)
  have hr_sq : r ^ 2 = ∑ i, (x i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ((sum_sq_pos_iff x).mpr hx)
  have hu_mem : r⁻¹ • x ∈ S := by
    change ∑ i, (r⁻¹ • x) i ^ 2 = 1
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hr_sq]
    field_simp [hr_pos.ne']
  have hdrv := iteratedFDeriv_euclidRieszKernel_smul (k := k) l hr_pos (hSU hu_mem)
  rw [show r • (r⁻¹ • x) = x by simp [smul_smul, hr_pos.ne']] at hdrv
  rw [hdrv, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC k le_rfl _ hu_mem) (Real.rpow_nonneg hr_pos.le _)

/-- Higher-order discrete difference decay `‖Δ^α K_l(m)‖ ≤ C |m|^{-n - (s + 1)}` outside a
radius proportional to `(s + 2) √n`. -/
theorem exists_norm_discreteFwdDiff_discreteRieszKernel_le (n s : ℕ) (hn : 1 ≤ n) (l : Fin n) :
    ∃ C > (0 : ℝ), ∀ (α : Fin n → ℕ), (∑ i, α i) = s + 1 → ∀ m : Fin n → ℤ,
      2 * (s + 2 : ℝ) * √(n : ℝ) ≤ discreteLatticeNorm m →
        ‖discreteFwdDiff α (discreteRieszKernel n l) m‖ ≤
          C * discreteLatticeNorm m ^ (-(n : ℝ) - (s + 1 : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_iteratedFDeriv_euclidRieszKernel_le n (s + 1) l
  let C : ℝ := max C₀ 1 * 2 ^ ((n : ℝ) + (s + 1 : ℝ))
  refine ⟨C, by positivity, fun α hα m hm ↦ ?_⟩
  let box : Set (Fin n → ℝ) := {y | ∀ i, (m i : ℝ) ≤ y i ∧ y i ≤ (m i : ℝ) + ((s + 1 : ℕ) : ℝ)}
  have hsqn : 1 ≤ √(n : ℝ) := by simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hs2 : (2 : ℝ) ≤ (s + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ s + 2)
  have hm_pos : 0 < discreteLatticeNorm m := by nlinarith
  have hbox_norm : ∀ y ∈ box, (1 / 2 : ℝ) * discreteLatticeNorm m ≤ √(∑ i, (y i) ^ 2) := by
    intro y hy; let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    let mE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (m i : ℝ)
    have hyE : ‖yE‖ = √(∑ i, (y i) ^ 2) := by rw [EuclideanSpace.norm_eq]; simp [yE]
    have hmE : ‖mE‖ = discreteLatticeNorm m := by
      rw [EuclideanSpace.norm_eq, discreteLatticeNorm_def, PaperLib.Lattice.cast_latticeNormSq]
      simp [mE]
    have hvE : ‖yE - mE‖ ≤ (s + 2 : ℝ) * √(n : ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity); rw [EuclideanSpace.norm_sq_eq]
      have hsum_le : ∑ i : Fin n, ‖(yE - mE) i‖ ^ 2 ≤ ∑ _i : Fin n, (s + 2 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hi := hy i
          have hvi : |y i - (m i : ℝ)| ≤ (s + 2 : ℝ) :=
            abs_le.mpr ⟨by linarith, by push_cast at hi; linarith⟩
          simpa [yE, mE, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hvi 2
      exact hsum_le.trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]; ring)
    have htri : ‖mE‖ ≤ ‖yE‖ + ‖yE - mE‖ :=
      (congrArg norm (sub_sub_cancel yE mE).symm).trans_le (norm_sub_le yE (yE - mE))
    linarith
  have hbox_U : box ⊆ {y : Fin n → ℝ | y ≠ 0} := fun y hy h0 ↦ by
    have := hbox_norm y hy; rw [h0] at this; simp at this; linarith
  have hj_ne : ∀ j : Fin n → ℤ, (∀ i, m i ≤ j i ∧ j i ≤ m i + α i) → j ≠ 0 :=
    fun j hj h0 ↦ hbox_U (a := fun i ↦ (j i : ℝ)) (fun i ↦ by
      have hi := hj i
      have hαi : α i ≤ s + 1 :=
        hα ▸ Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hαr : (α i : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hαi
      have hj1 : (m i : ℝ) ≤ (j i : ℝ) := by exact_mod_cast hi.1
      have hj2 : (j i : ℝ) ≤ (m i : ℝ) + (α i : ℝ) := by exact_mod_cast hi.2
      exact ⟨hj1, by linarith⟩) (funext fun i ↦ by simp [h0])
  rw [discreteFwdDiff_congr_box fun j hj ↦ (euclidRieszKernel_intCast l (hj_ne j hj)).symm]
  let gC : (Fin n → ℝ) → ℂ := fun y ↦ (euclidRieszKernel n l y : ℂ)
  refine norm_discreteFwdDiff_comp_intCast_le_of_bound hα isOpen_ne
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_euclidRieszKernel n l).of_le le_top))
    m hbox_U fun y hy ↦ ?_
  have hy_ne : y ≠ 0 := hbox_U hy
  have hnorm_eq : ‖iteratedFDeriv ℝ (s + 1) gC y‖ =
      ‖iteratedFDeriv ℝ (s + 1) (euclidRieszKernel n l) y‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (((contDiffOn_euclidRieszKernel n l).of_le le_top).contDiffAt (isOpen_ne.mem_nhds hy_ne))
      le_rfl
  have hexp_np : -(n : ℝ) - (s + 1 : ℕ) ≤ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; push_cast; linarith
  have hhalf : ((1 / 2 : ℝ) * discreteLatticeNorm m) ^ (-(n : ℝ) - (s + 1 : ℕ)) =
      2 ^ ((n : ℝ) + (s + 1 : ℝ)) * discreteLatticeNorm m ^ (-(n : ℝ) - (s + 1 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hm_pos.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; push_cast; ring_nf
  change ‖iteratedFDeriv ℝ (s + 1) gC y‖ ≤ _
  rw [hnorm_eq]
  refine (hC₀ y hy_ne).trans ((mul_le_mul (le_max_left C₀ 1)
    (Real.rpow_le_rpow_of_nonpos (by positivity) (hbox_norm y hy) hexp_np)
    (by positivity) (by positivity)).trans_eq ?_)
  rw [hhalf]; ring

/-- Global higher-order discrete difference decay
`‖Δ^α K_l(m)‖ ≤ C (1 + |m|)^{-n - (s + 1)}` on `ℤ^n`. -/
theorem exists_norm_discreteFwdDiff_discreteRieszKernel_all_le (n s : ℕ) (hn : 1 ≤ n)
    (l : Fin n) : ∃ C > (0 : ℝ), ∀ (α : Fin n → ℕ), (∑ i, α i) = s + 1 → ∀ m : Fin n → ℤ,
      ‖discreteFwdDiff α (discreteRieszKernel n l) m‖ ≤
        C * (1 + discreteLatticeNorm m) ^ (-(n : ℝ) - (s + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbig⟩ := exists_norm_discreteFwdDiff_discreteRieszKernel_le n s hn l
  let R : ℝ := 2 * (s + 2 : ℝ) * √(n : ℝ)
  let C : ℝ := max (C₁ * 2 ^ ((n : ℝ) + (s + 1 : ℝ)))
    (2 ^ (s + 1) * (1 + R) ^ ((n : ℝ) + (s + 1 : ℝ)))
  refine ⟨C, by positivity, fun α hα m ↦ ?_⟩
  have h1m_pos : 0 < 1 + discreteLatticeNorm m := by linarith [discreteLatticeNorm_nonneg m]
  have hexp : -(n : ℝ) - (s + 1 : ℝ) ≤ 0 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  by_cases hm : R ≤ discreteLatticeNorm m
  · have hsqn : 1 ≤ √(n : ℝ) := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    have hs2 : (2 : ℝ) ≤ (s + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ s + 2)
    have hm_ge1 : 1 ≤ discreteLatticeNorm m := by dsimp only [R] at hm; nlinarith
    have h1 := Real.rpow_le_rpow_of_nonpos h1m_pos
      (by linarith : 1 + discreteLatticeNorm m ≤ 2 * discreteLatticeNorm m) hexp
    have h2 : (2 * discreteLatticeNorm m) ^ (-(n : ℝ) - (s + 1 : ℝ)) =
        (2 ^ ((n : ℝ) + (s + 1 : ℝ)))⁻¹ * discreteLatticeNorm m ^ (-(n : ℝ) - (s + 1 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), ← Real.rpow_neg (by norm_num)]; congr 2; ring
    have hrpow : discreteLatticeNorm m ^ (-(n : ℝ) - (s + 1 : ℝ)) ≤
        2 ^ ((n : ℝ) + (s + 1 : ℝ)) * (1 + discreteLatticeNorm m) ^ (-(n : ℝ) - (s + 1 : ℝ)) := by
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤
        (2 : ℝ) ^ ((n : ℝ) + (s + 1 : ℝ)))
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    refine (hbig α hα m hm).trans ((mul_le_mul_of_nonneg_left hrpow hC₁.le).trans ?_)
    rw [← mul_assoc]; gcongr; exact le_max_left _ _
  · push Not at hm
    have h2pow := norm_discreteFwdDiff_le_two_pow_mul (α := α) (f := discreteRieszKernel n l)
      (m := m) (C := 1) fun j _ ↦ norm_discreteRieszKernel_le_one n l j
    rw [hα, mul_one] at h2pow
    have hpow_le : (1 + R) ^ (-((n : ℝ) + (s + 1 : ℝ))) ≤
        (1 + discreteLatticeNorm m) ^ (-(n : ℝ) - (s + 1 : ℝ)) := by
      convert Real.rpow_le_rpow_of_nonpos h1m_pos (by linarith : 1 + discreteLatticeNorm m ≤ 1 + R)
        (by linarith : -((n : ℝ) + (s + 1 : ℝ)) ≤ 0) using 2; ring
    have h1 : (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (s + 1) * ((1 + R) ^ ((n : ℝ) + (s + 1 : ℝ)) *
        (1 + R) ^ (-((n : ℝ) + (s + 1 : ℝ)))) := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
    refine h2pow.trans (h1 ▸ ?_)
    rw [← mul_assoc]; exact mul_le_mul (le_max_right _ _) hpow_le (by positivity) (by positivity)

/-- First-order discrete difference decay
`‖K_l(m + e_r) - K_l(m)‖ ≤ C (1 + |m|)^{-n - 1}` on `ℤ^n`. -/
theorem exists_norm_discreteRieszKernel_step_le (n : ℕ) (hn : 1 ≤ n) (l : Fin n) :
    ∃ C > (0 : ℝ), ∀ (r : Fin n) (m : Fin n → ℤ),
      ‖discreteRieszKernel n l (m + Pi.single r 1) - discreteRieszKernel n l m‖ ≤
        C * (1 + discreteLatticeNorm m) ^ (-(n : ℝ) - 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_discreteFwdDiff_discreteRieszKernel_all_le n 0 hn l
  refine ⟨C, hC, fun r m ↦ ?_⟩
  have hsum : ∑ i : Fin n, (Pi.single r 1 : Fin n → ℕ) i = 0 + 1 := by
    rw [Finset.sum_eq_single r] <;> simp +contextual
  simpa [discreteFwdDiff_single_one, discreteFwdDiffStep_def] using hbd (Pi.single r 1) hsum m

-- Non-vacuity and separation witness for `discreteRieszKernel` and `discreteFwdDiffStep`.
example :
    let m : Fin 2 → ℤ := Pi.single 0 1
    discreteRieszKernel 2 0 m = 1 ∧
    discreteRieszKernel 2 0 m ≠ 0 ∧
    discreteRieszKernel 2 0 (-m) = -1 ∧
    discreteRieszKernel 2 1 m = 0 ∧
    ‖discreteRieszKernel 2 0 m‖ ≤ 1 ∧
    discreteFwdDiffStep 0 (discreteRieszKernel 2 0) 0 = 1 := by
  intro m
  have hm0 : m ≠ 0 := fun h ↦ by simpa [m] using congrFun h 0
  have hnorm : discreteLatticeNorm m = 1 := by
    rw [discreteLatticeNorm_def, PaperLib.Lattice.cast_latticeNormSq]
    simp [m]
  have hk0 : discreteRieszKernel 2 0 m = 1 := by
    simp [discreteRieszKernel_def, hm0, hnorm, m]
  have hk_neg : discreteRieszKernel 2 0 (-m) = -1 := by
    rw [discreteRieszKernel_neg, hk0]
  have hk1 : discreteRieszKernel 2 1 m = 0 := by
    simp [discreteRieszKernel_def, hm0, m]
  have hstep : discreteFwdDiffStep 0 (discreteRieszKernel 2 0) 0 = 1 := by
    simp [discreteFwdDiffStep_def, m, hk0]
  exact ⟨hk0, by rw [hk0]; exact one_ne_zero, hk_neg, hk1, norm_discreteRieszKernel_le_one 2 0 m,
    hstep⟩

end RieszKernel

end PaperLib.BozaCarroDiscreteHardy
