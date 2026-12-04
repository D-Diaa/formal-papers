/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pointwise Higher Differentiability and Iterated Leibniz–Quotient Calculus

Inductive pointwise `n`-th order differentiability `IteratedDifferentiableAt` and global `n`-th
order differentiability `IteratedDifferentiable` for functions `f : 𝕜 → F` over a nontrivially
normed field `𝕜`, together with neighborhood propagation, iterated-derivative characterizations,
algebraic and `C^n`-outer composition closure, pointwise binary and multinomial Leibniz rules,
Xenophontos's (2007) recursive formulas for `n`-th derivatives of quotients and reciprocals, and
strict separation witnesses from `ContDiffAt ℝ 1` at `0 ∈ ℝ`.

## Main declarations

* `IteratedDifferentiableAt`, `IteratedDifferentiable`, `iteratedDifferentiableAt_def`,
  `iteratedDifferentiableAt_zero`, `iteratedDifferentiableAt_one`,
  `iteratedDifferentiableAt_succ_succ`, `iteratedDifferentiable_def`,
  `iteratedDifferentiable_iff`.
* `IteratedDifferentiableAt.of_le`, `IteratedDifferentiableAt.differentiableAt`,
  `IteratedDifferentiableAt.continuousAt`, `IteratedDifferentiableAt.eventually`,
  `IteratedDifferentiableAt.iteratedDeriv`,
  `IteratedDifferentiableAt.differentiableAt_iteratedDeriv`,
  `IteratedDifferentiableAt.eventually_differentiableAt_iteratedDeriv`,
  `iteratedDifferentiableAt_iff_iteratedDeriv`,
  `iteratedDifferentiable_iff_differentiable_iteratedDeriv`,
  `ContDiffAt.iteratedDifferentiableAt`, `ContDiff.iteratedDifferentiable`.
* `IteratedDifferentiableAt.congr_of_eventuallyEq`,
  `Filter.EventuallyEq.iteratedDifferentiableAt_iff`, `iteratedDifferentiableAt_const`,
  `iteratedDifferentiableAt_id`, `IteratedDifferentiableAt.const_smul`,
  `IteratedDifferentiableAt.add`, `IteratedDifferentiableAt.neg`, `IteratedDifferentiableAt.sub`,
  `IteratedDifferentiableAt.mul`, `IteratedDifferentiableAt.finset_prod`,
  `IteratedDifferentiableAt.pow`, `ContDiffAt.comp_iteratedDifferentiableAt`,
  `IteratedDifferentiableAt.inv`, `IteratedDifferentiableAt.div`,
  `IteratedDifferentiableAt.zpow`.
* `iteratedDeriv_add_of_iteratedDifferentiableAt`,
  `iteratedDeriv_sub_of_iteratedDifferentiableAt`,
  `iteratedDeriv_mul_of_iteratedDifferentiableAt`,
  `iteratedDeriv_finset_prod_of_iteratedDifferentiableAt`,
  `iteratedDeriv_div_eq_recurrence`, `iteratedDeriv_inv_eq_recurrence`,
  `iteratedDeriv_inv_eq_recurrence_Icc`.
* `Real.sqMulSinInv`, `Real.iteratedDifferentiableAt_one_sqMulSinInv_zero`,
  `Real.not_contDiffAt_one_sqMulSinInv_zero`,
  `Real.iteratedDifferentiableAt_inv_add_sqMulSinInv`.
* `PaperLib.norm_iteratedDeriv_finset_prod_le_poly`.
-/

public section

open Filter Set
open scoped Topology ContDiff

/-! ### 1. Core definitions, monotonicity, characterizations, and `ContDiff` bridges -/

section Core

/-- Pointwise `n`-th order differentiability of `f : 𝕜 → F` at `x : 𝕜`: unconditionally `True` at
order `0`, `DifferentiableAt 𝕜 f x` at order `1`, and at order `n + 2` differentiability of `f` on
a neighborhood of `x` together with `(n + 1)`-st order differentiability of `deriv f` at `x`. -/
def IteratedDifferentiableAt (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] : ℕ → (𝕜 → F) → 𝕜 → Prop
  | 0, _, _ => True
  | 1, f, x => DifferentiableAt 𝕜 f x
  | n + 2, f, x =>
      (∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) ∧ IteratedDifferentiableAt 𝕜 (n + 1) (deriv f) x

/-- Global `n`-th order differentiability of `f : 𝕜 → F` at every point of `𝕜`. -/
def IteratedDifferentiable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ) (f : 𝕜 → F) : Prop :=
  ∀ x, IteratedDifferentiableAt 𝕜 n f x

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem iteratedDifferentiableAt_def {n : ℕ} {f : 𝕜 → F} {x : 𝕜} :
    IteratedDifferentiableAt 𝕜 n f x ↔
      match n with
      | 0 => True
      | 1 => DifferentiableAt 𝕜 f x
      | m + 2 =>
          (∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) ∧
            IteratedDifferentiableAt 𝕜 (m + 1) (deriv f) x := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp]
theorem iteratedDifferentiableAt_zero (f : 𝕜 → F) (x : 𝕜) :
    IteratedDifferentiableAt 𝕜 0 f x := by
  trivial

@[grind =]
theorem iteratedDifferentiableAt_zero_iff (f : 𝕜 → F) (x : 𝕜) :
    IteratedDifferentiableAt 𝕜 0 f x ↔ True := by
  simp

@[simp, grind =]
theorem iteratedDifferentiableAt_one {f : 𝕜 → F} {x : 𝕜} :
    IteratedDifferentiableAt 𝕜 1 f x ↔ DifferentiableAt 𝕜 f x := by
  rfl

theorem iteratedDifferentiableAt_succ_succ {n : ℕ} {f : 𝕜 → F} {x : 𝕜} :
    IteratedDifferentiableAt 𝕜 (n + 2) f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) ∧ IteratedDifferentiableAt 𝕜 (n + 1) (deriv f) x := by
  rfl

theorem iteratedDifferentiable_def {n : ℕ} {f : 𝕜 → F} :
    IteratedDifferentiable 𝕜 n f ↔ ∀ x, IteratedDifferentiableAt 𝕜 n f x := by
  rfl

@[simp, grind =]
theorem iteratedDifferentiable_iff {n : ℕ} {f : 𝕜 → F} :
    IteratedDifferentiable 𝕜 n f ↔ ∀ x, IteratedDifferentiableAt 𝕜 n f x := by
  rfl

/-- Pointwise differentiability extracted from `IteratedDifferentiableAt 𝕜 n f x` when `1 ≤ n`. -/
theorem IteratedDifferentiableAt.differentiableAt {n : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (h : IteratedDifferentiableAt 𝕜 n f x) (hn : 1 ≤ n) :
    DifferentiableAt 𝕜 f x := by
  match n with
  | 0 => omega
  | 1 => exact h
  | m + 2 => exact h.1.self_of_nhds

/-- Pointwise continuity extracted from `IteratedDifferentiableAt 𝕜 n f x` when `1 ≤ n`. -/
theorem IteratedDifferentiableAt.continuousAt {n : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (h : IteratedDifferentiableAt 𝕜 n f x) (hn : 1 ≤ n) :
    ContinuousAt f x :=
  (h.differentiableAt hn).continuousAt

private lemma IteratedDifferentiableAt.of_succ {n : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (h : IteratedDifferentiableAt 𝕜 (n + 1) f x) :
    IteratedDifferentiableAt 𝕜 n f x := by
  induction n generalizing f with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact h.1.self_of_nhds
    | succ r => exact ⟨h.1, ih h.2⟩

/-- Monotonicity of `IteratedDifferentiableAt` in the differentiability order `m ≤ n`. -/
theorem IteratedDifferentiableAt.of_le {m n : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (h : IteratedDifferentiableAt 𝕜 n f x) (hmn : m ≤ n) :
    IteratedDifferentiableAt 𝕜 m f x := by
  induction n generalizing m f with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    trivial
  | succ k ih =>
    rcases Nat.of_le_succ hmn with hmk | rfl
    · exact ih h.of_succ hmk
    · exact h

/-- Neighborhood propagation: `(n + 1)`-st order pointwise differentiability at `x` implies `n`-th
order pointwise differentiability on a neighborhood of `x`. -/
theorem IteratedDifferentiableAt.eventually {n : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (h : IteratedDifferentiableAt 𝕜 (n + 1) f x) :
    ∀ᶠ y in 𝓝 x, IteratedDifferentiableAt 𝕜 n f y := by
  induction n generalizing f x with
  | zero => exact Eventually.of_forall fun _ ↦ by simp
  | succ m ih =>
    cases m with
    | zero => exact h.1
    | succ r =>
      filter_upwards [h.1.eventually_nhds, ih h.2] with y hy₁ hy₂
      exact ⟨hy₁, hy₂⟩

/-- Order shift for iterated derivatives: if `f` is `n` times differentiable at `x`, then
`iteratedDeriv k f` is `n - k` times differentiable at `x`. -/
nonrec theorem IteratedDifferentiableAt.iteratedDeriv {n : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (h : IteratedDifferentiableAt 𝕜 n f x) (k : ℕ) :
    IteratedDifferentiableAt 𝕜 (n - k) (_root_.iteratedDeriv k f) x := by
  induction k generalizing n f with
  | zero => simpa using h
  | succ k ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [Nat.succ_sub_succ_eq_sub, iteratedDeriv_succ']
      exact ih h.2

/-- If `f` is `n` times differentiable at `x` and `k < n`, then `iteratedDeriv k f` is
differentiable at `x`. -/
theorem IteratedDifferentiableAt.differentiableAt_iteratedDeriv {n k : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (h : IteratedDifferentiableAt 𝕜 n f x) (hk : k < n) :
    DifferentiableAt 𝕜 (_root_.iteratedDeriv k f) x :=
  (h.iteratedDeriv k).differentiableAt (by omega)

/-- If `f` is `n` times differentiable at `x` and `k + 1 < n`, then `iteratedDeriv k f` is
differentiable on a neighborhood of `x`. -/
theorem IteratedDifferentiableAt.eventually_differentiableAt_iteratedDeriv {n k : ℕ}
    {f : 𝕜 → F} {x : 𝕜} (h : IteratedDifferentiableAt 𝕜 n f x) (hk : k + 1 < n) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (_root_.iteratedDeriv k f) y :=
  (iteratedDifferentiableAt_succ_succ.mp ((h.iteratedDeriv k).of_le (m := 2) (by omega))).1

/-- Characterization of `IteratedDifferentiableAt 𝕜 n f x` in terms of neighborhood
differentiability of `iteratedDeriv k f` for `k + 1 < n` and pointwise differentiability of
`iteratedDeriv k f` at `x` for `k < n`. -/
theorem iteratedDifferentiableAt_iff_iteratedDeriv {n : ℕ} {f : 𝕜 → F} {x : 𝕜} :
    IteratedDifferentiableAt 𝕜 n f x ↔
      (∀ k, k + 1 < n → ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (iteratedDeriv k f) y) ∧
        (∀ k < n, DifferentiableAt 𝕜 (iteratedDeriv k f) x) := by
  refine ⟨fun h ↦ ⟨fun k hk ↦ h.eventually_differentiableAt_iteratedDeriv hk,
    fun k hk ↦ h.differentiableAt_iteratedDeriv hk⟩, ?_⟩
  induction n generalizing f with
  | zero => intro _; trivial
  | succ m ih =>
    cases m with
    | zero =>
      rintro ⟨_, hpt⟩
      simpa using hpt 0 Nat.zero_lt_one
    | succ r =>
      rintro ⟨hnhd, hpt⟩
      refine ⟨by simpa using hnhd 0 (by omega), ih ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
      · simpa only [← iteratedDeriv_succ'] using hnhd (k + 1) (by omega)
      · simpa only [← iteratedDeriv_succ'] using hpt (k + 1) (by omega)

/-- Global `n`-th order differentiability on `𝕜` is equivalent to global differentiability of
`iteratedDeriv k f` for every `k < n`. -/
theorem iteratedDifferentiable_iff_differentiable_iteratedDeriv {n : ℕ} {f : 𝕜 → F} :
    IteratedDifferentiable 𝕜 n f ↔ ∀ k < n, Differentiable 𝕜 (iteratedDeriv k f) := by
  refine ⟨fun h k hk x ↦ (h x).differentiableAt_iteratedDeriv hk, fun h x ↦ ?_⟩
  rw [iteratedDifferentiableAt_iff_iteratedDeriv]
  exact ⟨fun k hk ↦ Eventually.of_forall fun y ↦ h k (by omega) y, fun k hk ↦ h k hk x⟩

/-- Pointwise `C^n` regularity at `x` implies `n`-th order pointwise differentiability at `x`. -/
theorem ContDiffAt.iteratedDifferentiableAt {n : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (h : ContDiffAt 𝕜 n f x) :
    IteratedDifferentiableAt 𝕜 n f x := by
  induction n generalizing f with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact h.differentiableAt (by simp)
    | succ r =>
      refine ⟨(h.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp), ?_⟩
      exact ih (h.derivWithin (m := (r + 1 : ℕ)) (by norm_cast))

/-- Global `C^n` regularity on `𝕜` implies global `n`-th order differentiability on `𝕜`. -/
theorem ContDiff.iteratedDifferentiable {n : ℕ} {f : 𝕜 → F} (h : ContDiff 𝕜 n f) :
    IteratedDifferentiable 𝕜 n f :=
  fun _ ↦ h.contDiffAt.iteratedDifferentiableAt

end Core

/-! ### 2. Germ invariance, algebraic closure, and smooth-outer composition -/

section Closure

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Germ invariance of `IteratedDifferentiableAt` under equality on a neighborhood of `x`. -/
nonrec theorem IteratedDifferentiableAt.congr_of_eventuallyEq {n : ℕ} {f g : 𝕜 → F} {x : 𝕜}
    (h : IteratedDifferentiableAt 𝕜 n f x) (hfg : g =ᶠ[𝓝 x] f) :
    IteratedDifferentiableAt 𝕜 n g x := by
  induction n generalizing f g with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact DifferentiableAt.congr_of_eventuallyEq h hfg
    | succ r =>
      refine ⟨?_, ih h.2 hfg.deriv⟩
      filter_upwards [h.1, hfg.eventually_nhds] with y hy hgy
      exact hy.congr_of_eventuallyEq hgy

/-- Two maps agreeing on a neighborhood of `x` have equivalent `n`-th order differentiability at
`x`. -/
theorem Filter.EventuallyEq.iteratedDifferentiableAt_iff {n : ℕ} {f g : 𝕜 → F} {x : 𝕜}
    (hfg : f =ᶠ[𝓝 x] g) :
    IteratedDifferentiableAt 𝕜 n f x ↔ IteratedDifferentiableAt 𝕜 n g x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hfg.symm, fun h ↦ h.congr_of_eventuallyEq hfg⟩

/-- Every constant map is `n` times differentiable at `x`. -/
theorem iteratedDifferentiableAt_const {n : ℕ} {x : 𝕜} (c : F) :
    IteratedDifferentiableAt 𝕜 n (fun _ ↦ c) x :=
  (contDiffAt_const (c := c)).iteratedDifferentiableAt

/-- The scalar identity map on `𝕜` is `n` times differentiable at `x`. -/
theorem iteratedDifferentiableAt_id {n : ℕ} {x : 𝕜} :
    IteratedDifferentiableAt 𝕜 n (fun y : 𝕜 ↦ y) x :=
  contDiffAt_id.iteratedDifferentiableAt

/-- Closure of `IteratedDifferentiableAt` under continuous `𝕜`-commuting scalar multiplication. -/
nonrec theorem IteratedDifferentiableAt.const_smul
    {R : Type*} [Monoid R] [DistribMulAction R F] [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F]
    {n : ℕ} {f : 𝕜 → F} {x : 𝕜} (h : IteratedDifferentiableAt 𝕜 n f x) (c : R) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ c • f y) x := by
  induction n generalizing f with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact DifferentiableAt.const_smul h c
    | succ r =>
      refine ⟨h.1.mono fun y hy ↦ hy.const_smul c, (ih h.2).congr_of_eventuallyEq ?_⟩
      exact h.1.mono fun y hy ↦ deriv_const_smul c hy

/-- Closure of `IteratedDifferentiableAt` under pointwise addition. -/
nonrec theorem IteratedDifferentiableAt.add {n : ℕ} {f g : 𝕜 → F} {x : 𝕜}
    (hf : IteratedDifferentiableAt 𝕜 n f x) (hg : IteratedDifferentiableAt 𝕜 n g x) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ f y + g y) x := by
  induction n generalizing f g with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact DifferentiableAt.add hf hg
    | succ r =>
      refine ⟨?_, (ih hf.2 hg.2).congr_of_eventuallyEq ?_⟩
      · filter_upwards [hf.1, hg.1] with y hyf hyg using hyf.add hyg
      · filter_upwards [hf.1, hg.1] with y hyf hyg using deriv_add hyf hyg

/-- Closure of `IteratedDifferentiableAt` under pointwise negation. -/
nonrec theorem IteratedDifferentiableAt.neg {n : ℕ} {f : 𝕜 → F} {x : 𝕜}
    (hf : IteratedDifferentiableAt 𝕜 n f x) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ -f y) x := by
  induction n generalizing f with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact DifferentiableAt.neg hf
    | succ r =>
      refine ⟨hf.1.mono fun y hy ↦ hy.neg, (ih hf.2).congr_of_eventuallyEq ?_⟩
      exact Eventually.of_forall fun y ↦ deriv.neg

/-- Closure of `IteratedDifferentiableAt` under pointwise subtraction. -/
theorem IteratedDifferentiableAt.sub {n : ℕ} {f g : 𝕜 → F} {x : 𝕜}
    (hf : IteratedDifferentiableAt 𝕜 n f x) (hg : IteratedDifferentiableAt 𝕜 n g x) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `IteratedDifferentiableAt` under pointwise multiplication in a normed `𝕜`-algebra. -/
nonrec theorem IteratedDifferentiableAt.mul {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    {n : ℕ} {u v : 𝕜 → R} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ u y * v y) x := by
  induction n generalizing u v with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact DifferentiableAt.mul hu hv
    | succ r =>
      have hderiv :
          deriv (fun y ↦ u y * v y) =ᶠ[𝓝 x] fun y ↦ deriv u y * v y + u y * deriv v y := by
        filter_upwards [hu.1, hv.1] with y hyu hyv using deriv_fun_mul hyu hyv
      refine ⟨?_, ((ih hu.2 (hv.of_le (by omega))).add
        (ih (hu.of_le (by omega)) hv.2)).congr_of_eventuallyEq hderiv⟩
      filter_upwards [hu.1, hv.1] with y hyu hyv using hyu.mul hyv

/-- Closure of `IteratedDifferentiableAt` under finite products of scalar maps `𝕜 → 𝕜`. -/
theorem IteratedDifferentiableAt.finset_prod {ι : Type*} {s : Finset ι} {u : ι → 𝕜 → 𝕜}
    {n : ℕ} {x : 𝕜} (hu : ∀ i ∈ s, IteratedDifferentiableAt 𝕜 n (u i) x) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ ∏ i ∈ s, u i y) x := by
  induction s using Finset.cons_induction with
  | empty => simpa using iteratedDifferentiableAt_const (𝕜 := 𝕜) (n := n) (x := x) (1 : 𝕜)
  | cons a t hat ih =>
    simp only [Finset.prod_cons]
    exact (hu a (Finset.mem_cons_self a t)).mul
      (ih fun i hi ↦ hu i (Finset.mem_cons_of_mem hi))

/-- Closure of `IteratedDifferentiableAt` under natural-number powers `f y ^ m`. -/
theorem IteratedDifferentiableAt.pow {n : ℕ} {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : IteratedDifferentiableAt 𝕜 n f x) (m : ℕ) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ f y ^ m) x := by
  induction m with
  | zero => simpa using iteratedDifferentiableAt_const (𝕜 := 𝕜) (n := n) (x := x) (1 : 𝕜)
  | succ m ih =>
    simpa only [pow_succ] using ih.mul hf

/-- Chain rule for `IteratedDifferentiableAt` with a `C^n` outer scalar function `g` at `f x`. -/
theorem ContDiffAt.comp_iteratedDifferentiableAt {n : ℕ} {g f : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 n g (f x)) (hf : IteratedDifferentiableAt 𝕜 n f x) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ g (f y)) x := by
  induction n generalizing g f with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact (hg.differentiableAt one_ne_zero).comp x hf
    | succ r =>
      have hg_ev : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 (r + 2 : ℕ) g (f y) :=
        (hf.continuousAt (by omega)).eventually (hg.eventually (by simp))
      have hcomp_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (fun z ↦ g (f z)) y := by
        filter_upwards [hg_ev, hf.1] with y hyg hyf
        exact (hyg.differentiableAt (by simp)).comp y hyf
      have hcomp_deriv :
          deriv (fun z ↦ g (f z)) =ᶠ[𝓝 x] fun y ↦ deriv g (f y) * deriv f y := by
        filter_upwards [hg_ev, hf.1] with y hyg hyf
        exact deriv_comp y (hyg.differentiableAt (by simp)) hyf
      have hg' : ContDiffAt 𝕜 (r + 1 : ℕ) (deriv g) (f x) :=
        hg.derivWithin (m := (r + 1 : ℕ)) (by norm_cast)
      exact ⟨hcomp_diff,
        ((ih hg' (hf.of_le (by omega))).mul hf.2).congr_of_eventuallyEq hcomp_deriv⟩

/-- Closure of `IteratedDifferentiableAt` under pointwise reciprocals `(v y)⁻¹` when `v x ≠ 0`. -/
theorem IteratedDifferentiableAt.inv {n : ℕ} {v : 𝕜 → 𝕜} {x : 𝕜}
    (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ (v y)⁻¹) x :=
  (contDiffAt_inv 𝕜 hvx).comp_iteratedDifferentiableAt hv

/-- Closure of `IteratedDifferentiableAt` under pointwise quotients `u y / v y` when `v x ≠ 0`. -/
theorem IteratedDifferentiableAt.div {n : ℕ} {u v : 𝕜 → 𝕜} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x)
    (hvx : v x ≠ 0) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ u y / v y) x := by
  simpa only [div_eq_mul_inv] using hu.mul (hv.inv hvx)

/-- Closure of `IteratedDifferentiableAt` under integer powers `v y ^ m` (`m : ℤ`) when
`v x ≠ 0`. -/
theorem IteratedDifferentiableAt.zpow {n : ℕ} {v : 𝕜 → 𝕜} {x : 𝕜} {m : ℤ}
    (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    IteratedDifferentiableAt 𝕜 n (fun y ↦ v y ^ m) x := by
  cases m with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hv.pow k
  | negSucc k =>
    simpa only [zpow_negSucc] using (hv.pow (k + 1)).inv (pow_ne_zero (k + 1) hvx)

end Closure

/-! ### 3. Pointwise iterated Leibniz rules and Xenophontos's quotient/reciprocal recurrences -/

section LeibnizAndQuotient

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise additivity of `iteratedDeriv n` under `IteratedDifferentiableAt`. -/
theorem iteratedDeriv_add_of_iteratedDifferentiableAt {n : ℕ} {f g : 𝕜 → F} {x : 𝕜}
    (hf : IteratedDifferentiableAt 𝕜 n f x) (hg : IteratedDifferentiableAt 𝕜 n g x) :
    iteratedDeriv n (fun y ↦ f y + g y) x = iteratedDeriv n f x + iteratedDeriv n g x := by
  induction n generalizing f g with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, iteratedDeriv_one]
      exact deriv_add hf hg
    | succ r =>
      have hderiv : deriv (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ deriv f y + deriv g y := by
        filter_upwards [hf.1, hg.1] with y hyf hyg using deriv_add hyf hyg
      rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq (r + 1), ih hf.2 hg.2,
        ← iteratedDeriv_succ', ← iteratedDeriv_succ']

/-- Pointwise linearity under subtraction for `iteratedDeriv n` under
`IteratedDifferentiableAt`. -/
theorem iteratedDeriv_sub_of_iteratedDifferentiableAt {n : ℕ} {f g : 𝕜 → F} {x : 𝕜}
    (hf : IteratedDifferentiableAt 𝕜 n f x) (hg : IteratedDifferentiableAt 𝕜 n g x) :
    iteratedDeriv n (fun y ↦ f y - g y) x = iteratedDeriv n f x - iteratedDeriv n g x := by
  simp only [sub_eq_add_neg]
  rw [iteratedDeriv_add_of_iteratedDifferentiableAt hf hg.neg, iteratedDeriv_fun_neg]

/-- Pointwise `n`-th order binary Leibniz rule under `IteratedDifferentiableAt`. -/
theorem iteratedDeriv_mul_of_iteratedDifferentiableAt {n : ℕ} {u v : 𝕜 → 𝕜} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x) :
    iteratedDeriv n (fun y ↦ u y * v y) x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : 𝕜) * iteratedDeriv k u x * iteratedDeriv (n - k) v x := by
  induction n generalizing u v with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, tsub_self,
        iteratedDeriv_zero, iteratedDeriv_one]
      rw [deriv_fun_mul (iteratedDifferentiableAt_one.mp hu) (iteratedDifferentiableAt_one.mp hv)]
      ring
    | succ r =>
      let p := r + 1
      have hderiv :
          deriv (fun y ↦ u y * v y) =ᶠ[𝓝 x] fun y ↦ deriv u y * v y + u y * deriv v y := by
        filter_upwards [hu.1, hv.1] with y hyu hyv using deriv_fun_mul hyu hyv
      have hp_u : IteratedDifferentiableAt 𝕜 p u x := hu.of_le (by omega)
      have hp_v : IteratedDifferentiableAt 𝕜 p v x := hv.of_le (by omega)
      rw [show r + 1 + 1 = p + 1 from rfl, iteratedDeriv_succ', hderiv.iteratedDeriv_eq p,
        iteratedDeriv_add_of_iteratedDifferentiableAt (hu.2.mul hp_v) (hp_u.mul hv.2),
        ih hu.2 hp_v, ih hp_u hv.2]
      have hs₁ :
          ∑ k ∈ Finset.range (p + 1),
              (p.choose k : 𝕜) * iteratedDeriv k (deriv u) x * iteratedDeriv (p - k) v x =
            (∑ k ∈ Finset.range p,
              (p.choose k : 𝕜) * iteratedDeriv (k + 1) u x * iteratedDeriv (p - k) v x) +
              iteratedDeriv (p + 1) u x * iteratedDeriv 0 v x := by
        simp_rw [← iteratedDeriv_succ']
        rw [Finset.sum_range_succ]
        simp
      have hs₂ :
          ∑ k ∈ Finset.range (p + 1),
              (p.choose k : 𝕜) * iteratedDeriv k u x * iteratedDeriv (p - k) (deriv v) x =
            (∑ k ∈ Finset.range p,
              (p.choose (k + 1) : 𝕜) * iteratedDeriv (k + 1) u x * iteratedDeriv (p - k) v x) +
              iteratedDeriv 0 u x * iteratedDeriv (p + 1) v x := by
        simp_rw [← iteratedDeriv_succ']
        rw [Finset.sum_range_succ']
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hlt : k < p := Finset.mem_range.mp hk
          rw [show p - (k + 1) + 1 = p - k by omega]
        · simp
      have hrhs :
          ∑ k ∈ Finset.range (p + 1 + 1),
              ((p + 1).choose k : 𝕜) * iteratedDeriv k u x * iteratedDeriv (p + 1 - k) v x =
            (∑ k ∈ Finset.range p,
              ((p + 1).choose (k + 1) : 𝕜) * iteratedDeriv (k + 1) u x *
                iteratedDeriv (p - k) v x) +
              iteratedDeriv 0 u x * iteratedDeriv (p + 1) v x +
              iteratedDeriv (p + 1) u x * iteratedDeriv 0 v x := by
        rw [Finset.sum_range_succ (n := p + 1), Finset.sum_range_succ' (n := p)]
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_self,
          Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have hcomb :
          ∑ k ∈ Finset.range p,
              (((p + 1).choose (k + 1) : 𝕜) * iteratedDeriv (k + 1) u x *
                iteratedDeriv (p - k) v x) =
            (∑ k ∈ Finset.range p,
              (p.choose k : 𝕜) * iteratedDeriv (k + 1) u x * iteratedDeriv (p - k) v x) +
            ∑ k ∈ Finset.range p,
              (p.choose (k + 1) : 𝕜) * iteratedDeriv (k + 1) u x * iteratedDeriv (p - k) v x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hs₁, hs₂, hrhs, hcomb]
      ring

/-- Pointwise `n`-th order multinomial Leibniz rule for finite products under
`IteratedDifferentiableAt`. -/
theorem iteratedDeriv_finset_prod_of_iteratedDifferentiableAt {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {u : ι → 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hu : ∀ i ∈ s, IteratedDifferentiableAt 𝕜 n (u i) x) :
    iteratedDeriv n (fun y ↦ ∏ i ∈ s, u i y) x =
      ∑ l ∈ s.piAntidiag n,
        (Nat.multinomial s l : 𝕜) * ∏ i ∈ s, iteratedDeriv (l i) (u i) x := by
  induction s using Finset.cons_induction generalizing n with
  | empty =>
    simp only [Finset.prod_empty, Finset.piAntidiag_empty]
    split_ifs with hn
    · subst hn; simp
    · simp [iteratedDeriv_const, hn]
  | cons a t hat ih =>
    have hua : IteratedDifferentiableAt 𝕜 n (u a) x := hu a (Finset.mem_cons_self a t)
    have hut : ∀ i ∈ t, IteratedDifferentiableAt 𝕜 n (u i) x :=
      fun i hi ↦ hu i (Finset.mem_cons_of_mem hi)
    have hprod_t : IteratedDifferentiableAt 𝕜 n (fun y ↦ ∏ i ∈ t, u i y) x :=
      IteratedDifferentiableAt.finset_prod hut
    simp_rw [Finset.prod_cons]
    rw [iteratedDeriv_mul_of_iteratedDifferentiableAt hua hprod_t,
      Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    simp only [Finset.sum_map, addRightEmbedding_apply, Nat.multinomial_cons, Nat.cast_mul]
    have hstep : ∀ p : ℕ × ℕ, p ∈ Finset.antidiagonal n →
        ∑ g ∈ t.piAntidiag p.2,
            (((g + fun j ↦ if j = a then p.1 else 0) a +
              ∑ i ∈ t, (g + fun j ↦ if j = a then p.1 else 0) i).choose
              ((g + fun j ↦ if j = a then p.1 else 0) a) : 𝕜) *
            (Nat.multinomial t (g + fun j ↦ if j = a then p.1 else 0) : 𝕜) *
            (iteratedDeriv ((g + fun j ↦ if j = a then p.1 else 0) a) (u a) x *
              ∏ i ∈ t, iteratedDeriv ((g + fun j ↦ if j = a then p.1 else 0) i) (u i) x) =
          (n.choose p.1 : 𝕜) * iteratedDeriv p.1 (u a) x *
            ∑ g ∈ t.piAntidiag p.2,
              (Nat.multinomial t g : 𝕜) * ∏ i ∈ t, iteratedDeriv (g i) (u i) x := by
      intro p hp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      obtain ⟨hg_sum, hg_supp⟩ := Finset.mem_piAntidiag.mp hg
      have hga : g a = 0 := not_imp_comm.mp (hg_supp a) hat
      have h_on_t : ∀ i ∈ t, (g + fun j ↦ if j = a then p.1 else 0) i = g i := by
        intro i hi
        simp [ne_of_mem_of_not_mem hi hat]
      have h_sum_t : ∑ i ∈ t, (g + fun j ↦ if j = a then p.1 else 0) i = p.2 :=
        (Finset.sum_congr rfl h_on_t).trans hg_sum
      have h_at_a : (g + fun j ↦ if j = a then p.1 else 0) a = p.1 := by simp [hga]
      have h_mult : Nat.multinomial t (g + fun j ↦ if j = a then p.1 else 0) =
          Nat.multinomial t g := Nat.multinomial_congr h_on_t
      have h_prod :
          ∏ i ∈ t, iteratedDeriv ((g + fun j ↦ if j = a then p.1 else 0) i) (u i) x =
            ∏ i ∈ t, iteratedDeriv (g i) (u i) x :=
        Finset.prod_congr rfl fun i hi ↦ by rw [h_on_t i hi]
      rw [h_at_a, h_sum_t, Finset.mem_antidiagonal.mp hp, h_mult, h_prod]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih fun i hi ↦ (hut i hi).of_le (Nat.sub_le n k)]
    rfl

/-- Xenophontos's (2007) recursive formula for the `n`-th iterated derivative of a quotient
`u / v` at `x` over a characteristic-zero nontrivially normed field `𝕜`, assuming only
`IteratedDifferentiableAt 𝕜 n` at `x` and `v x ≠ 0`. -/
theorem iteratedDeriv_div_eq_recurrence [CharZero 𝕜] {u v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x)
    (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ u y / v y) x =
      (iteratedDeriv n u x -
        (n.factorial : 𝕜) *
          ∑ j ∈ Finset.range n,
            (iteratedDeriv (n - j) v x / ((n - j).factorial : 𝕜)) *
              (iteratedDeriv j (fun y ↦ u y / v y) x / (j.factorial : 𝕜))) / v x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sub_zero]
  · have hv_ne : ∀ᶠ y in 𝓝 x, v y ≠ 0 :=
      (hv.continuousAt hn).eventually_ne hvx
    have hmul_eq : (fun y ↦ (u y / v y) * v y) =ᶠ[𝓝 x] u :=
      hv_ne.mono fun y hy ↦ div_mul_cancel₀ (u y) hy
    have hq : IteratedDifferentiableAt 𝕜 n (fun y ↦ u y / v y) x := hu.div hv hvx
    have hleib : iteratedDeriv n u x =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * iteratedDeriv j (fun y ↦ u y / v y) x *
            iteratedDeriv (n - j) v x := by
      rw [← hmul_eq.iteratedDeriv_eq n]
      exact iteratedDeriv_mul_of_iteratedDifferentiableAt hq hv
    rw [Finset.sum_range_succ] at hleib
    simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, iteratedDeriv_zero] at hleib
    have hsum_eq :
        ∑ j ∈ Finset.range n,
            (n.choose j : 𝕜) * iteratedDeriv j (fun y ↦ u y / v y) x *
              iteratedDeriv (n - j) v x =
          (n.factorial : 𝕜) *
            ∑ j ∈ Finset.range n,
              (iteratedDeriv (n - j) v x / ((n - j).factorial : 𝕜)) *
                (iteratedDeriv j (fun y ↦ u y / v y) x / (j.factorial : 𝕜)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ n := Nat.le_of_lt (Finset.mem_range.mp hj)
      have hj_ne : (j.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hnj_ne : ((n - j).factorial : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
      have hchoose :
          (n.choose j : 𝕜) * (j.factorial : 𝕜) * ((n - j).factorial : 𝕜) = (n.factorial : 𝕜) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      field_simp [hj_ne, hnj_ne]
      linear_combination iteratedDeriv j (fun y ↦ u y / v y) x *
        iteratedDeriv (n - j) v x * hchoose
    rw [hsum_eq] at hleib
    rw [eq_div_iff hvx]
    linear_combination hleib.symm

/-- Xenophontos's `0`-indexed recursive formula for the `n`-th iterated derivative (`1 ≤ n`) of a
reciprocal `y ↦ (v y)⁻¹` at `x` when `v x ≠ 0`. -/
theorem iteratedDeriv_inv_eq_recurrence [CharZero 𝕜] {v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hn : 1 ≤ n) (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ (v y)⁻¹) x =
      -((n.factorial : 𝕜) / v x) *
        ∑ j ∈ Finset.range n,
          (iteratedDeriv (n - j) v x / ((n - j).factorial : 𝕜)) *
            (iteratedDeriv j (fun y ↦ (v y)⁻¹) x / (j.factorial : 𝕜)) := by
  have hdiv := iteratedDeriv_div_eq_recurrence
    (iteratedDifferentiableAt_const (𝕜 := 𝕜) (n := n) (x := x) (1 : 𝕜)) hv hvx
  simp only [one_div] at hdiv
  have hc : iteratedDeriv n (fun _ : 𝕜 ↦ (1 : 𝕜)) x = 0 := by
    rw [iteratedDeriv_const]
    simp [Nat.ne_of_gt hn]
  rw [hdiv, hc]
  ring

/-- Xenophontos's `1`-indexed recursive formula (`Finset.Icc 1 n`) for the `n`-th iterated
derivative (`1 ≤ n`) of a reciprocal `y ↦ (v y)⁻¹` at `x` when `v x ≠ 0`. -/
theorem iteratedDeriv_inv_eq_recurrence_Icc [CharZero 𝕜] {v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hn : 1 ≤ n) (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ (v y)⁻¹) x =
      -((n.factorial : 𝕜) / v x) *
        ∑ j ∈ Finset.Icc 1 n,
          (iteratedDeriv (n + 1 - j) v x / ((n + 1 - j).factorial : 𝕜)) *
            (iteratedDeriv (j - 1) (fun y ↦ (v y)⁻¹) x / ((j - 1).factorial : 𝕜)) := by
  rw [iteratedDeriv_inv_eq_recurrence hn hv hvx]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp

end LeibnizAndQuotient

/-! ### 4. Strict separation of `IteratedDifferentiableAt` from `ContDiffAt` on `ℝ` -/

namespace Real

/-- Classical oscillatory test function `x ↦ x ^ 2 * sin (1 / x)` (evaluating to `0` at `x = 0`
under totalized division `1 / 0 = 0`), which is pointwise differentiable at `0` without being
`C^1` at `0`. -/
noncomputable def sqMulSinInv (x : ℝ) : ℝ :=
  x ^ 2 * Real.sin (1 / x)

theorem sqMulSinInv_def (x : ℝ) : sqMulSinInv x = x ^ 2 * Real.sin (1 / x) := by
  rfl

@[simp, grind =]
theorem sqMulSinInv_apply (x : ℝ) : sqMulSinInv x = x ^ 2 * Real.sin (1 / x) := by
  rfl

private lemma hasDerivAt_sqMulSinInv_zero : HasDerivAt sqMulSinInv 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ t * Real.sin (1 / t)) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) (by simpa using continuous_abs.tendsto (0 : ℝ))
    calc
      ‖t * Real.sin (1 / t)‖ = |t| * |Real.sin (1 / t)| := by
        rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |t| * 1 := by gcongr; exact Real.abs_sin_le_one (1 / t)
      _ = |t| := mul_one |t|
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := mem_compl_singleton_iff.mp ht
  simp only [sqMulSinInv_apply, zero_add, zero_pow two_ne_zero, zero_mul, sub_zero, smul_eq_mul]
  field_simp [ht0]

private lemma hasDerivAt_sqMulSinInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sqMulSinInv (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (1 / t)) (Real.cos (1 / x) * -(x ^ 2)⁻¹) x :=
    (Real.hasDerivAt_sin (1 / x)).comp x hinv
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  refine (hpow.mul hsin).congr_deriv ?_
  field_simp [hx]
  ring

/-- `Real.sqMulSinInv` is `1` time pointwise differentiable at `0`. -/
theorem iteratedDifferentiableAt_one_sqMulSinInv_zero :
    IteratedDifferentiableAt ℝ 1 sqMulSinInv 0 :=
  hasDerivAt_sqMulSinInv_zero.differentiableAt

/-- `Real.sqMulSinInv` is not `C^1` at `0`, strictly separating `IteratedDifferentiableAt ℝ 1` from
`ContDiffAt ℝ 1`. -/
theorem not_contDiffAt_one_sqMulSinInv_zero :
    ¬ ContDiffAt ℝ 1 sqMulSinInv 0 := by
  intro hcd
  have hcont : ContinuousAt (deriv sqMulSinInv) 0 :=
    (hcd.derivWithin (m := (0 : ℕ)) le_rfl).continuousAt
  have hd0 : deriv sqMulSinInv 0 = 0 := hasDerivAt_sqMulSinInv_zero.deriv
  let seq : ℕ → ℝ := fun k ↦ (2 * Real.pi * ((k : ℝ) + 1))⁻¹
  have hseq_pos : ∀ k : ℕ, 0 < seq k := by
    intro k
    positivity
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) := by
    have htop : Tendsto (fun k : ℕ ↦ 2 * Real.pi * ((k : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_inv_atTop_zero.comp htop
  have hderiv_seq : ∀ k : ℕ, deriv sqMulSinInv (seq k) = -1 := by
    intro k
    have hne : seq k ≠ 0 := (hseq_pos k).ne'
    rw [(hasDerivAt_sqMulSinInv_of_ne_zero hne).deriv]
    have harg : 1 / seq k = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [seq, one_div, inv_inv, Nat.cast_add, Nat.cast_one]
      ring
    have hsin0 : Real.sin (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 (k + 1)
    rw [harg, hsin0, Real.cos_nat_mul_two_pi]
    ring
  have hlim_zero : Tendsto (fun k : ℕ ↦ deriv sqMulSinInv (seq k)) atTop (𝓝 0) :=
    hd0 ▸ hcont.tendsto.comp hseq_tendsto
  have hlim_neg_one : Tendsto (fun k : ℕ ↦ deriv sqMulSinInv (seq k)) atTop (𝓝 (-1)) := by
    simpa only [hderiv_seq] using (tendsto_const_nhds (x := (-1 : ℝ)))
  have habs : (-1 : ℝ) = 0 := tendsto_nhds_unique hlim_neg_one hlim_zero
  norm_num at habs

/-- The reciprocal `x ↦ (2 + Real.sqMulSinInv x)⁻¹` is `1` time pointwise differentiable at `0`
(demonstrating reciprocal closure beyond `C^1`) yet is not `C^1` at `0`. -/
theorem iteratedDifferentiableAt_inv_add_sqMulSinInv :
    IteratedDifferentiableAt ℝ 1 (fun x ↦ (2 + sqMulSinInv x)⁻¹) 0 ∧
      ¬ ContDiffAt ℝ 1 (fun x ↦ (2 + sqMulSinInv x)⁻¹) 0 := by
  refine ⟨?_, ?_⟩
  · refine ((iteratedDifferentiableAt_const (2 : ℝ)).add
      iteratedDifferentiableAt_one_sqMulSinInv_zero).inv ?_
    simp
  · intro hcd
    have hpsi0 : (2 + sqMulSinInv 0)⁻¹ ≠ (0 : ℝ) := by simp
    have hinv_cd : ContDiffAt ℝ 1 (fun x ↦ ((2 + sqMulSinInv x)⁻¹)⁻¹ - 2) 0 :=
      (hcd.inv hpsi0).sub contDiffAt_const
    have hcont_add : ContinuousAt (fun x ↦ 2 + sqMulSinInv x) 0 :=
      continuousAt_const.add (iteratedDifferentiableAt_one_sqMulSinInv_zero.continuousAt le_rfl)
    have hne_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), 2 + sqMulSinInv x ≠ 0 :=
      hcont_add.eventually_ne (by simp)
    have heq : sqMulSinInv =ᶠ[𝓝 (0 : ℝ)] fun x ↦ ((2 + sqMulSinInv x)⁻¹)⁻¹ - 2 := by
      filter_upwards [hne_nhds] with x _
      rw [inv_inv]
      ring
    exact not_contDiffAt_one_sqMulSinInv_zero (hinv_cd.congr_of_eventuallyEq heq)

end Real

/-! ### 5. Polynomial-in-cardinality higher-derivative bounds for finite products -/

namespace PaperLib

/-- Polynomial-in-cardinality higher-derivative bound for finite products of `1`-bounded maps:
if `‖χ r t‖ ≤ 1` and `‖iteratedDeriv j (χ r) t‖ ≤ C_χ * A ^ j` for `1 ≤ j ≤ d` with `1 ≤ C_χ`
and `0 ≤ A`, then
`‖iteratedDeriv d (fun u ↦ ∏ r ∈ s, χ r u) t‖ ≤ ((s.card : ℝ) * C_χ) ^ d * A ^ d`. -/
theorem norm_iteratedDeriv_finset_prod_le_poly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} (s : Finset ι) {χ : ι → 𝕜 → 𝕜} {t : 𝕜} {C_χ A : ℝ}
    (hCχ : 1 ≤ C_χ) (hA : 0 ≤ A) :
    ∀ (d : ℕ),
      (∀ r ∈ s, IteratedDifferentiableAt 𝕜 d (χ r) t) →
      (∀ r ∈ s, ‖χ r t‖ ≤ 1) →
      (∀ r ∈ s, ∀ j ≤ d, j ≠ 0 → ‖iteratedDeriv j (χ r) t‖ ≤ C_χ * A ^ j) →
      ‖iteratedDeriv d (fun u ↦ ∏ r ∈ s, χ r u) t‖ ≤ ((s.card : ℝ) * C_χ) ^ d * A ^ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d _ _ _
    cases d with
    | zero =>
      simp
    | succ d =>
      simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte, norm_zero,
        zero_pow (Nat.succ_ne_zero d), le_refl]
  | insert a s ha ih =>
    intro d hdiff h0 hpos
    have hdiff_a : IteratedDifferentiableAt 𝕜 d (χ a) t :=
      hdiff a (Finset.mem_insert_self a s)
    have hdiff_s : ∀ r ∈ s, IteratedDifferentiableAt 𝕜 d (χ r) t :=
      fun r hr ↦ hdiff r (Finset.mem_insert_of_mem hr)
    have h0_a : ‖χ a t‖ ≤ 1 := h0 a (Finset.mem_insert_self a s)
    have h0_s : ∀ r ∈ s, ‖χ r t‖ ≤ 1 := fun r hr ↦ h0 r (Finset.mem_insert_of_mem hr)
    have hpos_a : ∀ j ≤ d, j ≠ 0 → ‖iteratedDeriv j (χ a) t‖ ≤ C_χ * A ^ j :=
      hpos a (Finset.mem_insert_self a s)
    have hpos_s : ∀ r ∈ s, ∀ j ≤ d, j ≠ 0 → ‖iteratedDeriv j (χ r) t‖ ≤ C_χ * A ^ j :=
      fun r hr ↦ hpos r (Finset.mem_insert_of_mem hr)
    have hprod_eq : (fun u ↦ ∏ r ∈ insert a s, χ r u) = fun u ↦ χ a u * ∏ r ∈ s, χ r u := by
      ext u
      exact Finset.prod_insert ha
    have hdiff_prod : IteratedDifferentiableAt 𝕜 d (fun u ↦ ∏ r ∈ s, χ r u) t :=
      IteratedDifferentiableAt.finset_prod hdiff_s
    rw [hprod_eq, iteratedDeriv_mul_of_iteratedDifferentiableAt hdiff_a hdiff_prod]
    have hterm : ∀ b ∈ Finset.range (d + 1),
        ‖(d.choose b : 𝕜) * iteratedDeriv b (χ a) t *
            iteratedDeriv (d - b) (fun u ↦ ∏ r ∈ s, χ r u) t‖ ≤
          C_χ ^ b * ((s.card : ℝ) * C_χ) ^ (d - b) * (d.choose b : ℝ) * A ^ d := by
      intro b hb
      have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have ha_b : ‖iteratedDeriv b (χ a) t‖ ≤ C_χ ^ b * A ^ b := by
        rcases eq_or_ne b 0 with rfl | hb0
        · simpa only [iteratedDeriv_zero, pow_zero, mul_one] using h0_a
        · calc
            ‖iteratedDeriv b (χ a) t‖ ≤ C_χ * A ^ b := hpos_a b hbd hb0
            _ ≤ C_χ ^ b * A ^ b := by
              have hpow : C_χ ≤ C_χ ^ b := by
                simpa only [pow_one] using pow_le_pow_right₀ hCχ (Nat.one_le_iff_ne_zero.mpr hb0)
              exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hA b)
      have hs_b : ‖iteratedDeriv (d - b) (fun u ↦ ∏ r ∈ s, χ r u) t‖ ≤
          ((s.card : ℝ) * C_χ) ^ (d - b) * A ^ (d - b) :=
        ih (d - b)
          (fun r hr ↦ (hdiff_s r hr).of_le (Nat.sub_le d b))
          h0_s
          (fun r hr j hj hj0 ↦ hpos_s r hr j (le_trans hj (Nat.sub_le d b)) hj0)
      have hchoose : ‖(d.choose b : 𝕜)‖ ≤ (d.choose b : ℝ) := by
        simpa only [norm_one, mul_one] using
          (Nat.norm_cast_le (d.choose b) : ‖(d.choose b : 𝕜)‖ ≤ _)
      have hprod_le :
          ‖(d.choose b : 𝕜)‖ * ‖iteratedDeriv b (χ a) t‖ *
              ‖iteratedDeriv (d - b) (fun u ↦ ∏ r ∈ s, χ r u) t‖ ≤
            (d.choose b : ℝ) * (C_χ ^ b * A ^ b) *
              (((s.card : ℝ) * C_χ) ^ (d - b) * A ^ (d - b)) := by
        gcongr
      calc
        ‖(d.choose b : 𝕜) * iteratedDeriv b (χ a) t *
            iteratedDeriv (d - b) (fun u ↦ ∏ r ∈ s, χ r u) t‖
            = ‖(d.choose b : 𝕜)‖ * ‖iteratedDeriv b (χ a) t‖ *
                ‖iteratedDeriv (d - b) (fun u ↦ ∏ r ∈ s, χ r u) t‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ (d.choose b : ℝ) * (C_χ ^ b * A ^ b) *
              (((s.card : ℝ) * C_χ) ^ (d - b) * A ^ (d - b)) := hprod_le
        _ = C_χ ^ b * ((s.card : ℝ) * C_χ) ^ (d - b) * (d.choose b : ℝ) *
              (A ^ b * A ^ (d - b)) := by ring
        _ = C_χ ^ b * ((s.card : ℝ) * C_χ) ^ (d - b) * (d.choose b : ℝ) * A ^ d := by
              rw [← pow_add, Nat.add_sub_of_le hbd]
    calc
      ‖∑ b ∈ Finset.range (d + 1),
          (d.choose b : 𝕜) * iteratedDeriv b (χ a) t *
            iteratedDeriv (d - b) (fun u ↦ ∏ r ∈ s, χ r u) t‖
          ≤ ∑ b ∈ Finset.range (d + 1),
              ‖(d.choose b : 𝕜) * iteratedDeriv b (χ a) t *
                iteratedDeriv (d - b) (fun u ↦ ∏ r ∈ s, χ r u) t‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ Finset.range (d + 1),
            C_χ ^ b * ((s.card : ℝ) * C_χ) ^ (d - b) * (d.choose b : ℝ) * A ^ d :=
          Finset.sum_le_sum hterm
      _ = (∑ b ∈ Finset.range (d + 1),
            C_χ ^ b * ((s.card : ℝ) * C_χ) ^ (d - b) * (d.choose b : ℝ)) * A ^ d := by
          rw [Finset.sum_mul]
      _ = (C_χ + (s.card : ℝ) * C_χ) ^ d * A ^ d := by rw [← add_pow]
      _ = (((insert a s).card : ℝ) * C_χ) ^ d * A ^ d := by
          rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
          ring

end PaperLib

