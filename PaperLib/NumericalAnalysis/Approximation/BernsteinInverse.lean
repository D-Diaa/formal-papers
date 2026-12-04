/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Topology.MetricSpace.Holder

/-!
# Dyadic Bernstein Inverse Theorem and Cusp Non-Approximability

This module develops an abstract framework for graded approximation families
`S : ℕ → Set (ℝ → ℝ)` on `[-1, 1]` satisfying a Bernstein-type interior derivative inequality
`|deriv r x| ≤ C_B * n * M / √(1 - x ^ 2)` on `(-1, 1)`, proves the classical dyadic Bernstein
inverse theorem yielding interior Hölder regularity on compact subintervals `[a, b] ⊂ (-1, 1)` from
algebraic uniform approximation rates `O(n ^ (-s))`, and deduces non-approximability of cusps
`|x - x₀| ^ η` at rates `O(n ^ (-s))` with `s > η`. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.NumericalAnalysis.Approximation.BernsteinApproxFamily`: graded families closed under
  differences and satisfying the interior Bernstein derivative bound on `(-1, 1)`.

## Main results

* `PaperLib.NumericalAnalysis.Approximation.bernsteinApproxFamily_iff`,
  `PaperLib.NumericalAnalysis.Approximation.BernsteinApproxFamily.mono_const`,
  `PaperLib.NumericalAnalysis.Approximation.BernsteinApproxFamily.neg_mem`,
  `PaperLib.NumericalAnalysis.Approximation.BernsteinApproxFamily.add_mem`,
  `PaperLib.NumericalAnalysis.Approximation.BernsteinApproxFamily.differentiableAt`,
  `PaperLib.NumericalAnalysis.Approximation.BernsteinApproxFamily.deriv_le`,
  `PaperLib.NumericalAnalysis.Approximation.BernsteinApproxFamily.const_nonneg`,
  `PaperLib.NumericalAnalysis.Approximation.BernsteinApproxFamily.continuousOn_Ioo`: structural API
  for Bernstein approximation families.
* `PaperLib.NumericalAnalysis.Approximation.bernsteinApproxFamily_const`,
  `PaperLib.NumericalAnalysis.Approximation.bernsteinApproxFamily_affine`,
  `PaperLib.NumericalAnalysis.Approximation.not_bernsteinApproxFamily_univ`: examples and a
  non-example of Bernstein approximation families.
* `PaperLib.NumericalAnalysis.Approximation.bernsteinInverse_holderOn_of_bdd`,
  `PaperLib.NumericalAnalysis.Approximation.bernsteinInverse_holderOn_lt_of_bdd`,
  `PaperLib.NumericalAnalysis.Approximation.bernsteinInverse_holderOn`,
  `PaperLib.NumericalAnalysis.Approximation.bernsteinInverse_holderOn_lt`,
  `PaperLib.NumericalAnalysis.Approximation.bernsteinInverse_holderOnWith_of_bdd`,
  `PaperLib.NumericalAnalysis.Approximation.bernsteinInverse_holderOnWith_lt_of_bdd`,
  `PaperLib.NumericalAnalysis.Approximation.bernsteinInverse_holderOnWith`,
  `PaperLib.NumericalAnalysis.Approximation.bernsteinInverse_holderOnWith_lt`: dyadic Bernstein
  inverse theorems on compact subintervals `Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1`.
* `PaperLib.NumericalAnalysis.Approximation.not_holderOn_of_lower_cusp`,
  `PaperLib.NumericalAnalysis.Approximation.cusp_not_holderOn_of_lt`,
  `PaperLib.NumericalAnalysis.Approximation.signedCusp_not_holderOn_of_lt`,
  `PaperLib.NumericalAnalysis.Approximation.cusp_not_bernsteinApprox_rate`,
  `PaperLib.NumericalAnalysis.Approximation.signedCusp_not_bernsteinApprox_rate`: cusp
  non-approximability results.

## References

* S. N. Bernstein, *Sur l'ordre de la meilleure approximation des fonctions continues par des
  polynômes de degré donné* (1912), Mémoires de l'Académie Royale de Belgique, Classe des
  Sciences 4, Chapter I.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation* (1993), Grundlehren der
  mathematischen Wissenschaften 303, Springer-Verlag, Berlin, Chapters 7--8.
* L. N. Trefethen, *Approximation Theory and Approximation Practice* (2013), Society for Industrial
  and Applied Mathematics (SIAM), Philadelphia, PA, Chapters 6--7, ISBN 978-1-61197-239-9.

## Tags

Bernstein inverse theorem, dyadic approximation, Holder continuity, cusp non-approximability
-/

public section

namespace PaperLib.NumericalAnalysis.Approximation

open Real Set
open scoped NNReal Topology

/-! ### 1. Bernstein-Approximable Families -/

section Family

/-- A graded family `S : ℕ → Set (ℝ → ℝ)` satisfies a Bernstein-type derivative inequality with
constant `C_B` if each level contains `0`, `S` is closed under subtraction into the sum level, and
every `r ∈ S n` bounded by `M` on `[-1, 1]` is differentiable on `(-1, 1)` with
`|deriv r x| ≤ C_B * n * M / √(1 - x ^ 2)`. -/
structure BernsteinApproxFamily (S : ℕ → Set (ℝ → ℝ)) (C_B : ℝ) : Prop where
  /-- Every level `S n` contains the identically zero function. -/
  zero_mem : ∀ n : ℕ, (fun _ : ℝ ↦ (0 : ℝ)) ∈ S n
  /-- Differences of members at levels `n` and `m` belong to level `n + m`. -/
  sub_mem : ∀ {n m : ℕ} {r₁ r₂ : ℝ → ℝ}, r₁ ∈ S n → r₂ ∈ S m →
    (fun x ↦ r₁ x - r₂ x) ∈ S (n + m)
  /-- Uniform bounds on `[-1, 1]` imply interior differentiability and the Bernstein derivative
  bound on `(-1, 1)`. -/
  diff_and_deriv_le : ∀ {n : ℕ} {r : ℝ → ℝ} {M x : ℝ}, r ∈ S n →
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, |r t| ≤ M) → x ∈ Set.Ioo (-1 : ℝ) 1 →
    DifferentiableAt ℝ r x ∧
      |deriv r x| ≤ C_B * (n : ℝ) * M / Real.sqrt (1 - x ^ 2)

/-- Equational characterization of `BernsteinApproxFamily`. -/
theorem bernsteinApproxFamily_iff {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ} :
    BernsteinApproxFamily S C_B ↔
      (∀ n : ℕ, (fun _ : ℝ ↦ (0 : ℝ)) ∈ S n) ∧
        (∀ {n m : ℕ} {r₁ r₂ : ℝ → ℝ}, r₁ ∈ S n → r₂ ∈ S m →
          (fun x ↦ r₁ x - r₂ x) ∈ S (n + m)) ∧
        (∀ {n : ℕ} {r : ℝ → ℝ} {M x : ℝ}, r ∈ S n →
          (∀ t ∈ Set.Icc (-1 : ℝ) 1, |r t| ≤ M) → x ∈ Set.Ioo (-1 : ℝ) 1 →
          DifferentiableAt ℝ r x ∧
            |deriv r x| ≤ C_B * (n : ℝ) * M / Real.sqrt (1 - x ^ 2)) :=
  ⟨fun h ↦ ⟨h.zero_mem, fun h₁ h₂ ↦ h.sub_mem h₁ h₂,
    fun hr hM hx ↦ h.diff_and_deriv_le hr hM hx⟩, fun ⟨h0, hsub, hdiff⟩ ↦ ⟨h0, hsub, hdiff⟩⟩

/-- Monotonicity of `BernsteinApproxFamily` in the Bernstein constant `C_B`. -/
theorem BernsteinApproxFamily.mono_const {S : ℕ → Set (ℝ → ℝ)} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (hS : BernsteinApproxFamily S C₁) : BernsteinApproxFamily S C₂ := by
  refine ⟨hS.zero_mem, fun h₁ h₂ ↦ hS.sub_mem h₁ h₂, fun {n r M x} hr hM hx ↦ ?_⟩
  obtain ⟨hd, hderiv⟩ := hS.diff_and_deriv_le hr hM hx
  refine ⟨hd, hderiv.trans ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)) hM0)
    (Real.sqrt_nonneg _)

/-- Negation closure in `BernsteinApproxFamily`. -/
theorem BernsteinApproxFamily.neg_mem {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {n : ℕ} {r : ℝ → ℝ} (hr : r ∈ S n) :
    (fun x ↦ -r x) ∈ S n := by
  simpa only [Nat.zero_add, zero_sub] using hS.sub_mem (hS.zero_mem 0) hr

/-- Addition closure into the sum level for `BernsteinApproxFamily`. -/
theorem BernsteinApproxFamily.add_mem {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {n m : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : r₁ ∈ S n) (hr₂ : r₂ ∈ S m) : (fun x ↦ r₁ x + r₂ x) ∈ S (n + m) := by
  simpa only [sub_neg_eq_add] using hS.sub_mem hr₁ (hS.neg_mem hr₂)

/-- Interior differentiability on `(-1, 1)` for members of a `BernsteinApproxFamily`. -/
theorem BernsteinApproxFamily.differentiableAt {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {n : ℕ} {r : ℝ → ℝ} {M x : ℝ} (hr : r ∈ S n)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |r t| ≤ M) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ r x :=
  (hS.diff_and_deriv_le hr hM hx).1

/-- Interior Bernstein derivative bound on `(-1, 1)` for members of a `BernsteinApproxFamily`. -/
theorem BernsteinApproxFamily.deriv_le {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {n : ℕ} {r : ℝ → ℝ} {M x : ℝ} (hr : r ∈ S n)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |r t| ≤ M) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |deriv r x| ≤ C_B * (n : ℝ) * M / Real.sqrt (1 - x ^ 2) :=
  (hS.diff_and_deriv_le hr hM hx).2

/-- The Bernstein constant of any `BernsteinApproxFamily` is nonnegative. -/
theorem BernsteinApproxFamily.const_nonneg {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) : 0 ≤ C_B := by
  have h := hS.deriv_le (n := 1) (M := 1) (x := 0) (hS.zero_mem 1)
    (fun _ _ ↦ by norm_num) (by norm_num)
  rw [deriv_const'] at h
  simpa using h

/-- Interior continuity on `(-1, 1)` for bounded members of a `BernsteinApproxFamily`. -/
theorem BernsteinApproxFamily.continuousOn_Ioo {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {n : ℕ} {r : ℝ → ℝ} {M : ℝ} (hr : r ∈ S n)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |r t| ≤ M) :
    ContinuousOn r (Set.Ioo (-1 : ℝ) 1) :=
  fun x hx ↦ (hS.differentiableAt (x := x) hr hM hx).continuousAt.continuousWithinAt

/-- Constant functions form a `BernsteinApproxFamily` for every `C_B ≥ 0`. -/
theorem bernsteinApproxFamily_const {C_B : ℝ} (hC : 0 ≤ C_B) :
    BernsteinApproxFamily (fun _ : ℕ ↦ {r : ℝ → ℝ | ∃ c : ℝ, r = fun _ ↦ c}) C_B := by
  refine ⟨fun _ ↦ ⟨0, rfl⟩, ?_, ?_⟩
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ - c₂, rfl⟩
  · rintro n _ M x ⟨c, rfl⟩ hM _
    refine ⟨differentiableAt_const c, ?_⟩
    rw [deriv_const', abs_zero]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num))
    exact div_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n)) hM0) (Real.sqrt_nonneg _)

/-- Constants at level `0` and affine functions at positive levels form a
`BernsteinApproxFamily` with `C_B = 1`. -/
theorem bernsteinApproxFamily_affine :
    BernsteinApproxFamily
      (fun n : ℕ ↦ if n = 0 then {r : ℝ → ℝ | ∃ b : ℝ, r = fun _ ↦ b}
        else {r : ℝ → ℝ | ∃ a b : ℝ, r = fun x ↦ a * x + b}) 1 := by
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · cases n with
    | zero => exact ⟨0, rfl⟩
    | succ n => exact ⟨0, 0, by ext x; simp⟩
  · intro n m r₁ r₂ hr₁ hr₂
    cases n with
    | zero =>
      cases m with
      | zero =>
        rcases hr₁ with ⟨b₁, rfl⟩
        rcases hr₂ with ⟨b₂, rfl⟩
        exact ⟨b₁ - b₂, rfl⟩
      | succ m =>
        simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, ↓reduceIte,
          Set.mem_ofPred_eq] at hr₁ hr₂ ⊢
        rcases hr₁ with ⟨b₁, rfl⟩
        rcases hr₂ with ⟨a₂, b₂, rfl⟩
        exact ⟨-a₂, b₁ - b₂, by ext x; ring⟩
    | succ n =>
      cases m with
      | zero =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero, Set.mem_ofPred_eq] at hr₁ hr₂ ⊢
        rcases hr₁ with ⟨a₁, b₁, rfl⟩
        rcases hr₂ with ⟨b₂, rfl⟩
        exact ⟨a₁, b₁ - b₂, by ext x; ring⟩
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff,
          Set.mem_ofPred_eq] at hr₁ hr₂ ⊢
        rcases hr₁ with ⟨a₁, b₁, rfl⟩
        rcases hr₂ with ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ - a₂, b₁ - b₂, by ext x; ring⟩
  · intro n r M x hr hM hx
    cases n with
    | zero =>
      rcases hr with ⟨b, rfl⟩
      refine ⟨differentiableAt_const b, ?_⟩
      rw [deriv_const']
      simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hr
      rcases hr with ⟨a, b, rfl⟩
      have hd : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const b
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      have h1 : |a * 1 + b| ≤ M := hM 1 (by norm_num)
      have hm1 : |a * (-1) + b| ≤ M := hM (-1) (by norm_num)
      have haM : |a| ≤ M := by
        have h2a : |2 * a| ≤ 2 * M := by
          calc |2 * a| = |(a * 1 + b) - (a * (-1) + b)| := by ring_nf
            _ ≤ |a * 1 + b| + |a * (-1) + b| := abs_sub _ _
            _ ≤ M + M := add_le_add h1 hm1
            _ = 2 * M := by ring
        linarith [show |2 * a| = 2 * |a| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
      have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x_pos
      have hsq_le : Real.sqrt (1 - x ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hM0 : 0 ≤ M := (abs_nonneg a).trans haM
      rw [le_div_iff₀ hsq_pos]
      calc |a| * Real.sqrt (1 - x ^ 2) ≤ M * 1 := mul_le_mul haM hsq_le (Real.sqrt_nonneg _) hM0
        _ = 1 * 1 * M := by ring
        _ ≤ 1 * ((n + 1 : ℕ) : ℝ) * M := by gcongr

/-- Negative witness: `Set.univ` fails `BernsteinApproxFamily` for every constant `C_B`, since
`fun x ↦ |x|` is not differentiable at `0 ∈ (-1, 1)`. -/
theorem not_bernsteinApproxFamily_univ (C_B : ℝ) :
    ¬ BernsteinApproxFamily (fun _ : ℕ ↦ Set.univ) C_B := by
  intro hS
  have hd : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 :=
    hS.differentiableAt (n := 1) (M := 1) (Set.mem_univ _)
      (fun t ht ↦ by simpa only [abs_abs] using abs_le.mpr ⟨ht.1, ht.2⟩) (by norm_num)
  exact not_differentiableAt_abs_zero hd

end Family

/-! ### 2. Dyadic Bernstein Inverse Theorem -/

section DyadicInverse

private lemma abs_sub_le_of_interval_bernstein {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {a b : ℝ} (ha : -1 < a) (hb : b < 1)
    {n : ℕ} {r : ℝ → ℝ} {M : ℝ} (hr : r ∈ S n) (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |r t| ≤ M)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |r x - r y| ≤
      (max C_B 0 / Real.sqrt (1 - (max |a| |b|) ^ 2)) * (n : ℝ) * M * |x - y| := by
  have hab : a ≤ b := hx.1.trans hx.2
  let m : ℝ := max |a| |b|
  have hma : |a| ≤ m := le_max_left _ _
  have hmb : |b| ≤ m := le_max_right _ _
  have hm_lt : m < 1 :=
    max_lt (abs_lt.mpr ⟨ha, lt_of_le_of_lt hab hb⟩) (abs_lt.mpr ⟨lt_of_lt_of_le ha hab, hb⟩)
  have hm_nonneg : 0 ≤ m := (abs_nonneg a).trans hma
  have h1m_pos : 0 < 1 - m ^ 2 := by nlinarith
  have hδ_pos : 0 < Real.sqrt (1 - m ^ 2) := Real.sqrt_pos.mpr h1m_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num))
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ r t :=
    fun t ht ↦ hS.differentiableAt hr hM (hIcc_sub ht)
  have hbound : ∀ t ∈ Set.Icc a b,
      ‖deriv r t‖ ≤ (max C_B 0 / Real.sqrt (1 - m ^ 2)) * (n : ℝ) * M := by
    intro t ht
    rw [Real.norm_eq_abs]
    have ht_abs : |t| ≤ m := abs_le.mpr
      ⟨(abs_le.mp hma).1.trans ht.1, ht.2.trans (abs_le.mp hmb).2⟩
    have ht_sq : t ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs t, ← sq_abs m, abs_of_nonneg hm_nonneg]
      exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
    have hsq_ge : Real.sqrt (1 - m ^ 2) ≤ Real.sqrt (1 - t ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hderiv_t := hS.deriv_le hr hM (hIcc_sub ht)
    have hC_le : C_B * (n : ℝ) * M / Real.sqrt (1 - t ^ 2) ≤
        max C_B 0 * (n : ℝ) * M / Real.sqrt (1 - t ^ 2) := by
      gcongr
      exact le_max_left C_B 0
    refine hderiv_t.trans (hC_le.trans ?_)
    have hnum_nonneg : 0 ≤ max C_B 0 * (n : ℝ) * M :=
      mul_nonneg (mul_nonneg (le_max_right C_B 0) (Nat.cast_nonneg n)) hM0
    calc max C_B 0 * (n : ℝ) * M / Real.sqrt (1 - t ^ 2)
        ≤ max C_B 0 * (n : ℝ) * M / Real.sqrt (1 - m ^ 2) :=
          div_le_div_of_nonneg_left hnum_nonneg hδ_pos hsq_ge
      _ = (max C_B 0 / Real.sqrt (1 - m ^ 2)) * (n : ℝ) * M := by ring
  simpa only [Real.norm_eq_abs, abs_sub_comm] using
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hbound hy hx

private lemma abs_sub_rpow_le_two_mul_rpow {x y α β : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hα : 0 < α) (hαβ : α ≤ β) (hβ_sub : β - α ≤ 1) :
    |x - y| ^ β ≤ 2 * |x - y| ^ α := by
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, abs_zero]
    have hβ : 0 < β := hα.trans_le hαβ
    rw [Real.zero_rpow hβ.ne', Real.zero_rpow hα.ne', mul_zero]
  · have hd_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hd_le_two : |x - y| ≤ 2 := by
      have hsub := abs_sub x y
      linarith [abs_le.mpr hx, abs_le.mpr hy]
    have hdiff_le : |x - y| ^ (β - α) ≤ 2 := by
      have h_pow : |x - y| ^ (β - α) ≤ (2 : ℝ) ^ (β - α) :=
        Real.rpow_le_rpow hd_pos.le hd_le_two (sub_nonneg.mpr hαβ)
      have h2_pow : (2 : ℝ) ^ (β - α) ≤ 2 := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ_sub
      exact h_pow.trans h2_pow
    calc |x - y| ^ β = |x - y| ^ (β - α) * |x - y| ^ α := by
          rw [← Real.rpow_add hd_pos]; ring_nf
      _ ≤ 2 * |x - y| ^ α := mul_le_mul_of_nonneg_right hdiff_le (by positivity)

private lemma natCast_two_pow_rpow_neg (s : ℝ) (k : ℕ) :
    (((2 ^ k : ℕ) : ℝ) ^ (-s)) = ((2 : ℝ) ^ (s * k))⁻¹ := by
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [hcast, Real.rpow_neg (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
    ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) s]

/-- **Dyadic Bernstein inverse theorem** (bounded version, sharp order `s`): if `f : ℝ → ℝ` is
bounded on `[-1, 1]` and approximated uniformly on `[-1, 1]` by a `BernsteinApproxFamily S C_B`
at rate `C * n ^ (-s)` (`0 < s < 1`), then `f` is `s`-Hölder continuous on every compact
subinterval `Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1`. -/
theorem bernsteinInverse_holderOn_of_bdd {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {f : ℝ → ℝ} {a b C M₀ s : ℝ}
    (ha : -1 < a) (hb : b < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t| ≤ M₀)
    (happrox : ∀ n : ℕ, 0 < n →
      ∃ r ∈ S n, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - r t| ≤ C * (n : ℝ) ^ (-s)) :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y| ^ s := by
  -- Step 1: Extract nonnegativity of constants, the dyadic summation factor `D`, and a dyadic
  -- approximant sequence `(r_fn k)`.
  have hC : 0 ≤ C := by
    obtain ⟨r, _, hr⟩ := happrox 1 one_pos
    have hr0 := hr 0 (by norm_num)
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at hr0
    exact (abs_nonneg _).trans hr0
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hbound 0 (by norm_num))
  obtain ⟨D, hD0, hD⟩ := TauCeti.exists_tsum_le_mul_rpow_of_rpow_mul_le hs0 hs1
  let B : ℝ := max C_B 0 / Real.sqrt (1 - (max |a| |b|) ^ 2)
  let K : ℝ := 2 * B * (M₀ + C) + D * (4 * C + 6 * B * C)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun x hx y hy ↦ ?_⟩
  have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨(ha.trans_le hx.1).le, (hx.2.trans_lt hb).le⟩
  have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨(ha.trans_le hy.1).le, (hy.2.trans_lt hb).le⟩
  choose r_fn hr_mem hr_err using
    fun k : ℕ ↦ happrox (2 ^ k) (pow_pos (by norm_num) k)
  let u : ℕ → ℝ → ℝ := fun k t ↦ r_fn (k + 1) t - r_fn k t
  have hu_mem : ∀ k : ℕ, u k ∈ S (2 ^ (k + 1) + 2 ^ k) :=
    fun k ↦ hS.sub_mem (hr_mem (k + 1)) (hr_mem k)
  -- Step 2: Bound `r_fn 0` and the dyadic increments `u k` uniformly on `[-1, 1]` and in
  -- Lipschitz seminorm on `[a, b]`.
  have hr0_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |r_fn 0 t| ≤ M₀ + C := by
    intro t ht
    have h0 := hr_err 0 t ht
    simp only [pow_zero, Nat.cast_one, Real.one_rpow, mul_one] at h0
    calc |r_fn 0 t| = |(r_fn 0 t - f t) + f t| := by ring_nf
      _ ≤ |r_fn 0 t - f t| + |f t| := abs_add_le _ _
      _ = |f t - r_fn 0 t| + |f t| := by rw [abs_sub_comm]
      _ ≤ C + M₀ := add_le_add h0 (hbound t ht)
      _ = M₀ + C := add_comm C M₀
  have hu_bound : ∀ k : ℕ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |u k t| ≤ 2 * C * ((2 : ℝ) ^ (s * k))⁻¹ := by
    intro k t ht
    have hk := hr_err k t ht
    have hk1 := hr_err (k + 1) t ht
    have hpow_le : (((2 ^ (k + 1) : ℕ) : ℝ) ^ (-s)) ≤ (((2 ^ k : ℕ) : ℝ) ^ (-s)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
        (neg_nonpos.mpr hs0.le)
    calc |u k t| = |(r_fn (k + 1) t - f t) + (f t - r_fn k t)| := by dsimp [u]; ring_nf
      _ ≤ |r_fn (k + 1) t - f t| + |f t - r_fn k t| := abs_add_le _ _
      _ = |f t - r_fn (k + 1) t| + |f t - r_fn k t| := by rw [abs_sub_comm]
      _ ≤ C * (((2 ^ (k + 1) : ℕ) : ℝ) ^ (-s)) + C * (((2 ^ k : ℕ) : ℝ) ^ (-s)) :=
        add_le_add hk1 hk
      _ ≤ C * (((2 ^ k : ℕ) : ℝ) ^ (-s)) + C * (((2 ^ k : ℕ) : ℝ) ^ (-s)) := by gcongr
      _ = 2 * C * ((2 : ℝ) ^ (s * k))⁻¹ := by rw [natCast_two_pow_rpow_neg]; ring
  have hr0_lip : |r_fn 0 x - r_fn 0 y| ≤ 2 * B * (M₀ + C) * |x - y| ^ s := by
    have hbase : |r_fn 0 x - r_fn 0 y| ≤ B * (M₀ + C) * |x - y| := by
      simpa [B] using abs_sub_le_of_interval_bernstein hS ha hb (hr_mem 0) hr0_bound hx hy
    have hpow : |x - y| ≤ 2 * |x - y| ^ s := by
      simpa [Real.rpow_one] using
        abs_sub_rpow_le_two_mul_rpow hx_Icc hy_Icc hs0 hs1.le (by linarith)
    calc |r_fn 0 x - r_fn 0 y| ≤ B * (M₀ + C) * |x - y| := hbase
      _ ≤ B * (M₀ + C) * (2 * |x - y| ^ s) := by gcongr
      _ = 2 * B * (M₀ + C) * |x - y| ^ s := by ring
  have hu_unif : ∀ k : ℕ, (2 : ℝ) ^ (s * k) * |u k x - u k y| ≤ 4 * C := by
    intro k
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s * k) := by positivity
    have hdiff : |u k x - u k y| ≤ 4 * C * ((2 : ℝ) ^ (s * k))⁻¹ := by
      calc |u k x - u k y| ≤ |u k x| + |u k y| := abs_sub _ _
        _ ≤ 2 * C * ((2 : ℝ) ^ (s * k))⁻¹ + 2 * C * ((2 : ℝ) ^ (s * k))⁻¹ :=
          add_le_add (hu_bound k x hx_Icc) (hu_bound k y hy_Icc)
        _ = 4 * C * ((2 : ℝ) ^ (s * k))⁻¹ := by ring
    calc (2 : ℝ) ^ (s * k) * |u k x - u k y|
        ≤ (2 : ℝ) ^ (s * k) * (4 * C * ((2 : ℝ) ^ (s * k))⁻¹) := by gcongr
      _ = 4 * C := by rw [mul_left_comm, mul_inv_cancel₀ h2pos.ne', mul_one]
  have hu_lip : ∀ k : ℕ, (2 : ℝ) ^ (s * k) * |u k x - u k y| ≤ (6 * B * C) * 2 ^ k * |x - y| := by
    intro k
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s * k) := by positivity
    have hdeg : ((2 ^ (k + 1) + 2 ^ k : ℕ) : ℝ) = 3 * (2 : ℝ) ^ k := by push_cast; ring
    have hbern : |u k x - u k y| ≤
        6 * B * C * (2 : ℝ) ^ k * ((2 : ℝ) ^ (s * k))⁻¹ * |x - y| := by
      refine (abs_sub_le_of_interval_bernstein hS ha hb (hu_mem k) (hu_bound k) hx hy).trans_eq ?_
      dsimp [B]
      rw [hdeg]
      ring
    calc (2 : ℝ) ^ (s * k) * |u k x - u k y|
        ≤ (2 : ℝ) ^ (s * k) * (6 * B * C * (2 : ℝ) ^ k * ((2 : ℝ) ^ (s * k))⁻¹ * |x - y|) := by
          gcongr
      _ = (6 * B * C) * 2 ^ k * |x - y| * ((2 : ℝ) ^ (s * k) * ((2 : ℝ) ^ (s * k))⁻¹) := by
          ring
      _ = (6 * B * C) * 2 ^ k * |x - y| := by rw [mul_inv_cancel₀ h2pos.ne', mul_one]
  -- Step 3: Apply the TauCeti dyadic summation estimate to `|u k x - u k y|` and let `N → ∞`.
  obtain ⟨hg_sum, hg_tsum⟩ := hD (fun k ↦ |u k x - u k y|) (by positivity) (by positivity)
    (abs_nonneg _) (fun _ ↦ abs_nonneg _) hu_unif hu_lip
  have hN_bound : ∀ N : ℕ,
      |f x - f y| ≤ K * |x - y| ^ s + 2 * C * (((2 : ℝ) ^ s)⁻¹) ^ N := by
    intro N
    have htele : r_fn N x - r_fn N y =
        (r_fn 0 x - r_fn 0 y) + ∑ k ∈ Finset.range N, (u k x - u k y) := by
      have hsum : ∑ k ∈ Finset.range N, (u k x - u k y) =
          (r_fn N x - r_fn 0 x) - (r_fn N y - r_fn 0 y) := by
        dsimp [u]
        rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ r_fn k x) N,
          Finset.sum_range_sub (fun k ↦ r_fn k y) N]
      rw [hsum]; ring
    have hrN_diff : |r_fn N x - r_fn N y| ≤ K * |x - y| ^ s := by
      calc |r_fn N x - r_fn N y|
          ≤ |r_fn 0 x - r_fn 0 y| + |∑ k ∈ Finset.range N, (u k x - u k y)| := by
            rw [htele]; exact abs_add_le _ _
        _ ≤ |r_fn 0 x - r_fn 0 y| + ∑ k ∈ Finset.range N, |u k x - u k y| :=
            add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ 2 * B * (M₀ + C) * |x - y| ^ s + ∑' k, |u k x - u k y| :=
            add_le_add hr0_lip (hg_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ abs_nonneg _)
        _ ≤ 2 * B * (M₀ + C) * |x - y| ^ s + D * (4 * C + 6 * B * C) * |x - y| ^ s :=
            add_le_add le_rfl hg_tsum
        _ = K * |x - y| ^ s := by dsimp [K]; ring
    have hpow_eq : (((2 ^ N : ℕ) : ℝ) ^ (-s)) = (((2 : ℝ) ^ s)⁻¹) ^ N := by
      rw [natCast_two_pow_rpow_neg, Real.rpow_mul_natCast zero_le_two, inv_pow]
    have hfx : |f x - r_fn N x| ≤ C * (((2 : ℝ) ^ s)⁻¹) ^ N := by
      simpa only [hpow_eq] using hr_err N x hx_Icc
    have hfy : |r_fn N y - f y| ≤ C * (((2 : ℝ) ^ s)⁻¹) ^ N := by
      rw [abs_sub_comm]
      simpa only [hpow_eq] using hr_err N y hy_Icc
    calc |f x - f y|
        = |(f x - r_fn N x) + ((r_fn N x - r_fn N y) + (r_fn N y - f y))| := by ring_nf
      _ ≤ |f x - r_fn N x| + (|r_fn N x - r_fn N y| + |r_fn N y - f y|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ C * (((2 : ℝ) ^ s)⁻¹) ^ N + (K * |x - y| ^ s + C * (((2 : ℝ) ^ s)⁻¹) ^ N) :=
        add_le_add hfx (add_le_add hrN_diff hfy)
      _ = K * |x - y| ^ s + 2 * C * (((2 : ℝ) ^ s)⁻¹) ^ N := by ring
  have hq_lt : ((2 : ℝ) ^ s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hs0)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ K * |x - y| ^ s + 2 * C * (((2 : ℝ) ^ s)⁻¹) ^ N)
      Filter.atTop (𝓝 (K * |x - y| ^ s)) := by
    have ht0 : Filter.Tendsto (fun N : ℕ ↦ (((2 : ℝ) ^ s)⁻¹) ^ N) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul ht0)
  exact ge_of_tendsto' hlim hN_bound

/-- **Dyadic Bernstein inverse theorem** (bounded version, subcritical order `s' < s`): under
approximation rate `C * n ^ (-s)` (`0 < s < 1`), `f` is `s'`-Hölder continuous on every compact
subinterval `Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1` for every `0 < s' < s`. -/
theorem bernsteinInverse_holderOn_lt_of_bdd {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {f : ℝ → ℝ} {a b C M₀ s s' : ℝ}
    (ha : -1 < a) (hb : b < 1) (hs0 : 0 < s) (hs1 : s < 1) (hs'0 : 0 < s') (hs' : s' < s)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t| ≤ M₀)
    (happrox : ∀ n : ℕ, 0 < n →
      ∃ r ∈ S n, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - r t| ≤ C * (n : ℝ) ^ (-s)) :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y| ^ s' := by
  obtain ⟨K, hK0, hK⟩ :=
    bernsteinInverse_holderOn_of_bdd hS ha hb hs0 hs1 hbound happrox
  refine ⟨2 * K, by linarith, fun x hx y hy ↦ ?_⟩
  have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨(ha.trans_le hx.1).le, (hx.2.trans_lt hb).le⟩
  have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨(ha.trans_le hy.1).le, (hy.2.trans_lt hb).le⟩
  have hpow : |x - y| ^ s ≤ 2 * |x - y| ^ s' :=
    abs_sub_rpow_le_two_mul_rpow hx_Icc hy_Icc hs'0 hs'.le (by linarith)
  calc |f x - f y| ≤ K * |x - y| ^ s := hK x hx y hy
    _ ≤ K * (2 * |x - y| ^ s') := mul_le_mul_of_nonneg_left hpow hK0
    _ = 2 * K * |x - y| ^ s' := by ring

private lemma bounded_of_continuousOn_Icc {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    ∃ M₀ : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t| ≤ M₀ := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hf.abs
  exact ⟨M₀, fun t ht ↦ hM₀ ⟨t, ht, rfl⟩⟩

/-- **Dyadic Bernstein inverse theorem** (continuous version, order `s`): if `f` is continuous on
`[-1, 1]` and approximated uniformly on `[-1, 1]` by a `BernsteinApproxFamily S C_B` at rate
`C * n ^ (-s)` (`0 < s < 1`), then `f` is `s`-Hölder continuous on every compact subinterval
`Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1`. -/
theorem bernsteinInverse_holderOn {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {f : ℝ → ℝ} {a b C s : ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (ha : -1 < a) (hb : b < 1)
    (hs0 : 0 < s) (hs1 : s < 1)
    (happrox : ∀ n : ℕ, 0 < n →
      ∃ r ∈ S n, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - r t| ≤ C * (n : ℝ) ^ (-s)) :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y| ^ s := by
  obtain ⟨M₀, hM₀⟩ := bounded_of_continuousOn_Icc hf
  exact bernsteinInverse_holderOn_of_bdd hS ha hb hs0 hs1 hM₀ happrox

/-- **Dyadic Bernstein inverse theorem** (continuous version, subcritical order `s' < s`): if `f`
is continuous on `[-1, 1]` and approximated uniformly on `[-1, 1]` by a `BernsteinApproxFamily`
at rate `C * n ^ (-s)` (`0 < s < 1`), then `f` is `s'`-Hölder continuous on every compact
subinterval `Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1` for every `0 < s' < s`. -/
theorem bernsteinInverse_holderOn_lt {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {f : ℝ → ℝ} {a b C s s' : ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (ha : -1 < a) (hb : b < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (hs'0 : 0 < s') (hs' : s' < s)
    (happrox : ∀ n : ℕ, 0 < n →
      ∃ r ∈ S n, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - r t| ≤ C * (n : ℝ) ^ (-s)) :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y| ^ s' := by
  obtain ⟨M₀, hM₀⟩ := bounded_of_continuousOn_Icc hf
  exact bernsteinInverse_holderOn_lt_of_bdd hS ha hb hs0 hs1 hs'0 hs' hM₀ happrox

/-- `HolderOnWith` formulation of the dyadic Bernstein inverse theorem at order `s`. -/
theorem bernsteinInverse_holderOnWith {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {f : ℝ → ℝ} {a b C s : ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (ha : -1 < a) (hb : b < 1)
    (hs0 : 0 < s) (hs1 : s < 1)
    (happrox : ∀ n : ℕ, 0 < n →
      ∃ r ∈ S n, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - r t| ≤ C * (n : ℝ) ^ (-s)) :
    ∃ K : ℝ≥0, HolderOnWith K ⟨s, hs0.le⟩ f (Set.Icc a b) := by
  obtain ⟨K, hK0, hK⟩ := bernsteinInverse_holderOn hS hf ha hb hs0 hs1 happrox
  exact ⟨⟨K, hK0⟩, HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact hK x hx y hy⟩

/-- `HolderOnWith` formulation of the dyadic Bernstein inverse theorem for every `0 < s' < s`. -/
theorem bernsteinInverse_holderOnWith_lt {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {f : ℝ → ℝ} {a b C s s' : ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (ha : -1 < a) (hb : b < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (hs'0 : 0 < s') (hs' : s' < s)
    (happrox : ∀ n : ℕ, 0 < n →
      ∃ r ∈ S n, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - r t| ≤ C * (n : ℝ) ^ (-s)) :
    ∃ K : ℝ≥0, HolderOnWith K ⟨s', hs'0.le⟩ f (Set.Icc a b) := by
  obtain ⟨K, hK0, hK⟩ := bernsteinInverse_holderOn_lt hS hf ha hb hs0 hs1 hs'0 hs' happrox
  exact ⟨⟨K, hK0⟩, HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact hK x hx y hy⟩

end DyadicInverse

/-! ### 3. Cusp Non-Approximability -/

section CuspLowerBound

/-- Any function exhibiting a one-sided lower cusp `c₀ * h ^ η ≤ |g (x₀ + h) - g x₀|` for small
`h > 0` fails to be `s'`-Hölder on `[a, b]` whenever `a ≤ x₀ < b` and `η < s'`. -/
theorem not_holderOn_of_lower_cusp {g : ℝ → ℝ} {a b x₀ η s' c₀ δ₀ : ℝ}
    (hax : a ≤ x₀) (hxb : x₀ < b) (hs' : η < s') (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀)
    (hcusp : ∀ h : ℝ, 0 < h → h < δ₀ → c₀ * h ^ η ≤ |g (x₀ + h) - g x₀|) :
    ¬ ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ K * |x - y| ^ s' := by
  rintro ⟨K, hK0, hK⟩
  have hdiff_pos : 0 < s' - η := sub_pos.mpr hs'
  let h : ℝ := min ((b - x₀) / 2) (min (δ₀ / 2) ((c₀ / (2 * (K + 1))) ^ (1 / (s' - η))))
  have h_pos : 0 < h :=
    lt_min (half_pos (sub_pos.mpr hxb))
      (lt_min (half_pos hδ₀) (Real.rpow_pos_of_pos (by positivity) _))
  have h_xb : h < b - x₀ := by
    have h_half : h ≤ (b - x₀) / 2 := min_le_left _ _
    linarith [sub_pos.mpr hxb]
  have h_δ : h < δ₀ := by
    have h_half : h ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h_pow_le : h ^ (s' - η) ≤ c₀ / (2 * (K + 1)) := by
    have h_min : h ≤ (c₀ / (2 * (K + 1))) ^ (1 / (s' - η)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h_rpow : h ^ (s' - η) ≤ ((c₀ / (2 * (K + 1))) ^ (1 / (s' - η))) ^ (s' - η) :=
      Real.rpow_le_rpow h_pos.le h_min hdiff_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one] at h_rpow
  have hK_lt : K * h ^ (s' - η) < c₀ := by
    have hK_le : K * h ^ (s' - η) ≤ K * (c₀ / (2 * (K + 1))) :=
      mul_le_mul_of_nonneg_left h_pow_le hK0
    have hK_strict : K * (c₀ / (2 * (K + 1))) < (K + 1) * (c₀ / (2 * (K + 1))) :=
      mul_lt_mul_of_pos_right (lt_add_one K) (by positivity)
    have hK_half : (K + 1) * (c₀ / (2 * (K + 1))) = c₀ / 2 := by
      have hK1 : K + 1 ≠ 0 := by linarith
      field_simp [hK1]
    linarith
  have hx₀_mem : x₀ ∈ Set.Icc a b := ⟨hax, hxb.le⟩
  have hx_mem : x₀ + h ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have h_upper : |g (x₀ + h) - g x₀| ≤ K * h ^ s' := by
    simpa [abs_of_pos h_pos] using hK (x₀ + h) hx_mem x₀ hx₀_mem
  have h_lower : c₀ * h ^ η ≤ |g (x₀ + h) - g x₀| := hcusp h h_pos h_δ
  have hpow : h ^ s' = h ^ (s' - η) * h ^ η := by
    rw [← Real.rpow_add h_pos]; ring_nf
  have hstrict : K * h ^ s' < c₀ * h ^ η := by
    rw [hpow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hK_lt (Real.rpow_pos_of_pos h_pos η)
  linarith

/-- The cusp `x ↦ |x - x₀| ^ η` is not `s'`-Hölder on `[a, b]` when `a ≤ x₀ < b` and `η < s'`. -/
theorem cusp_not_holderOn_of_lt {a b x₀ η s' : ℝ}
    (hax : a ≤ x₀) (hxb : x₀ < b) (hη : 0 < η) (hs' : η < s') :
    ¬ ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |(|x - x₀| ^ η - |y - x₀| ^ η)| ≤ K * |x - y| ^ s' := by
  refine not_holderOn_of_lower_cusp hax hxb hs' zero_lt_one zero_lt_one fun h hh _ ↦ ?_
  simp [abs_of_pos hh, Real.zero_rpow hη.ne', abs_of_pos (Real.rpow_pos_of_pos hh η)]

/-- The signed cusp `x ↦ Real.sign (x - x₀) * |x - x₀| ^ η` is not `s'`-Hölder on `[a, b]` when
`a ≤ x₀ < b` and `η < s'`. -/
theorem signedCusp_not_holderOn_of_lt {a b x₀ η s' : ℝ}
    (hax : a ≤ x₀) (hxb : x₀ < b) (hη : 0 < η) (hs' : η < s') :
    ¬ ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |(Real.sign (x - x₀) * |x - x₀| ^ η - Real.sign (y - x₀) * |y - x₀| ^ η)| ≤
        K * |x - y| ^ s' := by
  refine not_holderOn_of_lower_cusp hax hxb hs' zero_lt_one zero_lt_one fun h hh _ ↦ ?_
  simp [Real.sign_of_pos hh, abs_of_pos hh, Real.zero_rpow hη.ne',
    abs_of_pos (Real.rpow_pos_of_pos hh η)]

/-- **Cusp non-approximability**: for any `BernsteinApproxFamily S C_B`, `x₀ ∈ (-1, 1)`, `0 < η`,
and `η < s < 1`, the cusp `x ↦ |x - x₀| ^ η` cannot be approximated on `[-1, 1]` by `S n` at
rate `C * n ^ (-s)`. -/
theorem cusp_not_bernsteinApprox_rate {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {x₀ η s C : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (hη : 0 < η) (hηs : η < s) (hs1 : s < 1) :
    ¬ ∀ n : ℕ, 0 < n → ∃ r ∈ S n, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(|t - x₀| ^ η - r t)| ≤ C * (n : ℝ) ^ (-s) := by
  intro happrox
  let b : ℝ := (x₀ + 1) / 2
  have hxb : x₀ < b := by dsimp [b]; linarith [hx₀.2]
  have hb1 : b < 1 := by dsimp [b]; linarith [hx₀.2]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ |t - x₀| ^ η) (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_id.sub continuous_const).abs.rpow_const
      (fun _ ↦ Or.inr hη.le)).continuousOn
  obtain ⟨K, hK0, hK⟩ := bernsteinInverse_holderOn hS hf_cont hx₀.1 hb1 (hη.trans hηs) hs1 happrox
  exact cusp_not_holderOn_of_lt le_rfl hxb hη hηs ⟨K, hK0, hK⟩

/-- **Signed cusp non-approximability**: for any `BernsteinApproxFamily S C_B`, `x₀ ∈ (-1, 1)`,
`0 < η`, and `η < s < 1`, the odd cusp `x ↦ Real.sign (x - x₀) * |x - x₀| ^ η` cannot be
approximated on `[-1, 1]` by `S n` at rate `C * n ^ (-s)`. -/
theorem signedCusp_not_bernsteinApprox_rate {S : ℕ → Set (ℝ → ℝ)} {C_B : ℝ}
    (hS : BernsteinApproxFamily S C_B) {x₀ η s C : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (hη : 0 < η) (hηs : η < s) (hs1 : s < 1) :
    ¬ ∀ n : ℕ, 0 < n → ∃ r ∈ S n, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(Real.sign (t - x₀) * |t - x₀| ^ η - r t)| ≤ C * (n : ℝ) ^ (-s) := by
  intro happrox
  let b : ℝ := (x₀ + 1) / 2
  have hxb : x₀ < b := by dsimp [b]; linarith [hx₀.2]
  have hb1 : b < 1 := by dsimp [b]; linarith [hx₀.2]
  have hf_bdd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Real.sign (t - x₀) * |t - x₀| ^ η| ≤ 2 ^ η := by
    intro t ht
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) η)]
    have hsign : |Real.sign (t - x₀)| ≤ 1 := by
      rcases Real.sign_apply_eq (t - x₀) with h | h | h <;> simp [h]
    have hpow : |t - x₀| ^ η ≤ 2 ^ η :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by have := abs_sub t x₀; linarith [abs_le.mpr ht, abs_lt.mpr hx₀]) hη.le
    calc |Real.sign (t - x₀)| * |t - x₀| ^ η ≤ 1 * 2 ^ η :=
          mul_le_mul hsign hpow (Real.rpow_nonneg (abs_nonneg _) η) zero_le_one
      _ = 2 ^ η := one_mul _
  obtain ⟨K, hK0, hK⟩ := bernsteinInverse_holderOn_of_bdd hS hx₀.1 hb1 (hη.trans hηs) hs1
    hf_bdd happrox
  exact signedCusp_not_holderOn_of_lt le_rfl hxb hη hηs ⟨K, hK0, hK⟩

-- Non-vacuity witnesses for `bernsteinInverse_holderOn_of_bdd` and `cusp_not_bernsteinApprox_rate`
-- on the nontrivial affine Bernstein family (`C_B = 1 > 0`).
example :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |x - y| ≤ K * |x - y| ^ (1 / 2 : ℝ) :=
  bernsteinInverse_holderOn_of_bdd bernsteinApproxFamily_affine (f := fun x ↦ x)
    (a := -1 / 2) (b := 1 / 2) (C := 0) (M₀ := 1) (s := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ abs_le.mpr ⟨ht.1, ht.2⟩)
    fun n hn ↦ ⟨fun x ↦ x, by
      simp only [Nat.ne_of_gt hn, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨1, 0, by ext x; ring⟩,
      fun t _ ↦ by simp⟩

example (C : ℝ) :
    ¬ ∀ n : ℕ, 0 < n →
      ∃ r ∈ (if n = 0 then {r : ℝ → ℝ | ∃ b : ℝ, r = fun _ ↦ b}
        else {r : ℝ → ℝ | ∃ a b : ℝ, r = fun x ↦ a * x + b}),
        ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          |(|t| ^ (1 / 2 : ℝ) - r t)| ≤ C * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  simpa only [sub_zero] using
    cusp_not_bernsteinApprox_rate bernsteinApproxFamily_affine (x₀ := 0) (η := 1 / 2)
      (s := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CuspLowerBound

end PaperLib.NumericalAnalysis.Approximation
