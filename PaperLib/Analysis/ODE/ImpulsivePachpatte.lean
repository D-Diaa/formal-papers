/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Analysis.ODE.BihariOsgood
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Impulsive Pachpatte–Grönwall Integral Inequalities with Delay

This module develops the theory of impulsive Pachpatte-type Volterra integral inequalities with
iterated double integrals and delayed point impulses at a strictly increasing unbounded sequence of
times `0 = t₀ < t₁ < t₂ < ⋯` on canonical `Mathlib` and `PaperLib` carriers:

1. **Impulsive time sequences and interval index (`PaperLib.ODE.ImpulsiveSeq`,
   `PaperLib.ODE.impulsiveAlpha`)**:
   the structure `PaperLib.ODE.ImpulsiveSeq` packages `t : ℕ → ℝ` with `t 0 = 0`, `StrictMono t`,
   and `t k → +∞`, together with nonnegativity, strict positivity for `k > 0`, interval covering,
   and the impulsive interval index `PaperLib.ODE.impulsiveAlpha S x` returning `0` for `x ≤ 0` and
   the unique `j : ℕ` with `S.t j < x ≤ S.t (j + 1)` for `x > 0`.
2. **Pachpatte impulse amplification factor (`PaperLib.ODE.pachpatteImpulseFactor`)**:
   the interval-and-delay growth factor
   `exp (∫ s in a..b, f s * (1 + ∫ σ in 0..s, g σ)) +`
   `β * ∫ s in (b - τ)..(b - θ), exp (∫ σ in a..s, f σ * (1 + ∫ ξ in 0..σ, g ξ))`
   and its lower bound `1 ≤ PaperLib.ODE.pachpatteImpulseFactor f g a b θ τ β`.
3. **Sequential impulsive Pachpatte–Grönwall theorem
   (`PaperLib.ODE.le_impulsive_pachpatte_bound`)**:
   for continuous nonnegative weights `f, g` on `[0, ∞)`, nondecreasing forcing `n`, locally
   integrable nonnegative `u` on `[0, ∞)`, and delayed impulse parameters
   `0 ≤ β k`, `0 ≤ θ k ≤ τ k ≤ S.t k - S.t (k - 1)`, any `u` satisfying the impulsive double
   integral inequality obeys the sharp multiplicative exponential-product estimate on `[0, ∞)`
   (note `0 ≤ n t` follows automatically from `0 ≤ u 0 ≤ n 0` and monotonicity of `n`), together
   with the homogeneous vanishing corollary `PaperLib.ODE.eq_zero_of_le_impulsive_pachpatte_zero`.
4. **Finite-grid specialization on `[0, b]` (`PaperLib.ODE.le_impulsive_pachpatte_bound_finite`)**:
   extending a finite grid `0 = t₀ < t₁ < ⋯ < t_{m+1} = b` to a `PaperLib.ODE.ImpulsiveSeq` and
   clamping coefficients to `[0, b]` yields the pointwise bound
   `PaperLib.ODE.le_impulsive_pachpatte_bound_finite_pointwise`, the global uniform `[0, b]` bound
   `PaperLib.ODE.le_impulsive_pachpatte_bound_finite`, and the homogeneous vanishing corollary
   `PaperLib.ODE.eq_zero_of_le_impulsive_pachpatte_zero_finite`.
5. **Canonical sequence, private witnesses, and index-convention sharpness**:
   `PaperLib.ODE.natImpulsiveSeq` (`t k = k`), private exact exponential-saturation and
   active-impulse non-vacuity checks, and the sharpness counterexample
   `PaperLib.ODE.impulsive_pachpatte_index_sharpness` at `t = t₁ = 1` showing why `impulsiveAlpha`
   must place `t₁` in the first interval rather than using `t_k ≤ t` in the residual integral
   endpoint.

## Main declarations

* `PaperLib.ODE.ImpulsiveSeq`, `PaperLib.ODE.ImpulsiveSeq.nonneg`,
  `PaperLib.ODE.ImpulsiveSeq.pos_of_pos`, `PaperLib.ODE.ImpulsiveSeq.exists_le_t_succ`,
  `PaperLib.ODE.ImpulsiveSeq.exists_mem_Ioc`.
* `PaperLib.ODE.impulsiveAlpha`, `PaperLib.ODE.impulsiveAlpha_def`,
  `PaperLib.ODE.impulsiveAlpha_of_nonpos`, `PaperLib.ODE.t_impulsiveAlpha_lt_of_pos`,
  `PaperLib.ODE.le_t_impulsiveAlpha_succ`, `PaperLib.ODE.impulsiveAlpha_eq_of_mem_Ioc`,
  `PaperLib.ODE.impulsiveAlpha_t_succ`, `PaperLib.ODE.t_impulsiveAlpha_le`,
  `PaperLib.ODE.impulsiveAlpha_mono`, `PaperLib.ODE.lt_impulsiveAlpha_iff_t_succ_lt`.
* `PaperLib.ODE.pachpatteImpulseFactor`, `PaperLib.ODE.pachpatteImpulseFactor_def`,
  `PaperLib.ODE.one_le_pachpatteImpulseFactor`, `PaperLib.ODE.pachpatteImpulseFactor_congr`.
* `PaperLib.ODE.le_impulsive_pachpatte_bound`,
  `PaperLib.ODE.eq_zero_of_le_impulsive_pachpatte_zero`.
* `PaperLib.ODE.le_impulsive_pachpatte_bound_finite_pointwise`,
  `PaperLib.ODE.le_impulsive_pachpatte_bound_finite`,
  `PaperLib.ODE.eq_zero_of_le_impulsive_pachpatte_zero_finite`.
* `PaperLib.ODE.natImpulsiveSeq`, `PaperLib.ODE.natImpulsiveSeq_t`,
  `PaperLib.ODE.impulsive_pachpatte_index_sharpness`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace PaperLib.ODE

/-! ### 1. Impulsive time sequences and interval index -/

section ImpulsiveSeq

/-- An **impulsive time sequence** on `[0, ∞)`: a strictly increasing sequence `t : ℕ → ℝ`
normalized by `t 0 = 0` and diverging to `+∞`. -/
@[ext]
structure ImpulsiveSeq where
  /-- The sequence of impulsive times `0 = t 0 < t 1 < t 2 < ⋯`. -/
  t : ℕ → ℝ
  /-- Normalization at the initial time `t 0 = 0`. -/
  t_zero : t 0 = 0
  /-- Strict monotonicity of the impulsive times. -/
  strictMono : StrictMono t
  /-- Divergence to `+∞` (absence of finite accumulation points). -/
  tendsto_atTop : Tendsto t atTop atTop

attribute [simp] ImpulsiveSeq.t_zero

namespace ImpulsiveSeq

/-- Every impulsive time `S.t k` is nonnegative. -/
theorem nonneg (S : ImpulsiveSeq) (k : ℕ) : 0 ≤ S.t k :=
  S.t_zero ▸ S.strictMono.monotone (Nat.zero_le k)

/-- Every impulsive time `S.t k` with `k > 0` is strictly positive. -/
theorem pos_of_pos (S : ImpulsiveSeq) {k : ℕ} (hk : 0 < k) : 0 < S.t k :=
  S.t_zero ▸ S.strictMono hk

/-- For every `x : ℝ`, there exists `j : ℕ` with `x ≤ S.t (j + 1)`. -/
theorem exists_le_t_succ (S : ImpulsiveSeq) (x : ℝ) : ∃ j : ℕ, x ≤ S.t (j + 1) := by
  obtain ⟨N, hN⟩ := (S.tendsto_atTop.eventually_ge_atTop x).exists
  exact ⟨N, hN.trans (S.strictMono.monotone (Nat.le_succ N))⟩

/-- Every positive real `x > 0` belongs to a half-open impulsive interval `(S.t j, S.t (j + 1)]`. -/
theorem exists_mem_Ioc (S : ImpulsiveSeq) {x : ℝ} (hx : 0 < x) :
    ∃ j : ℕ, x ∈ Ioc (S.t j) (S.t (j + 1)) := by
  classical
  let p : ℕ → Prop := fun j ↦ x ≤ S.t (j + 1)
  have hex : ∃ j, p j := S.exists_le_t_succ x
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simpa [S.t_zero] using hx
  | succ k =>
    have hlt : k < Nat.find hex := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)

end ImpulsiveSeq

/-- The **impulsive interval index** `PaperLib.ODE.impulsiveAlpha S x`: `0` when `x ≤ 0`, and
otherwise the unique index `j : ℕ` satisfying `S.t j < x ≤ S.t (j + 1)`. -/
noncomputable def impulsiveAlpha (S : ImpulsiveSeq) (x : ℝ) : ℕ :=
  @dite ℕ (x ≤ 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun _ ↦ @Nat.find (fun j ↦ x ≤ S.t (j + 1)) (Classical.decPred _) (S.exists_le_t_succ x))

/-- Explicit defining formula for `PaperLib.ODE.impulsiveAlpha`. -/
theorem impulsiveAlpha_def (S : ImpulsiveSeq) (x : ℝ) :
    impulsiveAlpha S x =
      @dite ℕ (x ≤ 0) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun _ ↦ @Nat.find (fun j ↦ x ≤ S.t (j + 1)) (Classical.decPred _)
          (S.exists_le_t_succ x)) := by
  rfl

/-- Evaluation of `PaperLib.ODE.impulsiveAlpha` at nonpositive times. -/
@[simp, grind =]
theorem impulsiveAlpha_of_nonpos (S : ImpulsiveSeq) {x : ℝ} (hx : x ≤ 0) :
    impulsiveAlpha S x = 0 := by
  rw [impulsiveAlpha_def, dite_eq_left hx]

/-- Strictly below `x > 0`, the impulsive breakpoint `S.t (impulsiveAlpha S x)` precedes `x`. -/
theorem t_impulsiveAlpha_lt_of_pos (S : ImpulsiveSeq) {x : ℝ} (hx : 0 < x) :
    S.t (impulsiveAlpha S x) < x := by
  classical
  rw [impulsiveAlpha_def, dite_eq_right (not_le.mpr hx)]
  let p : ℕ → Prop := fun j ↦ x ≤ S.t (j + 1)
  have hex : ∃ j, p j := S.exists_le_t_succ x
  have hfind : @Nat.find p (Classical.decPred p) hex = Nat.find hex :=
    congrArg (@Nat.find p · hex) (Subsingleton.elim _ _)
  rw [hfind]
  cases h : Nat.find hex with
  | zero => simpa [S.t_zero] using hx
  | succ k =>
    have hlt : k < Nat.find hex := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)

/-- Every real `x` is bounded above by the right endpoint `S.t (impulsiveAlpha S x + 1)`. -/
theorem le_t_impulsiveAlpha_succ (S : ImpulsiveSeq) (x : ℝ) :
    x ≤ S.t (impulsiveAlpha S x + 1) := by
  classical
  by_cases hx : x ≤ 0
  · rw [impulsiveAlpha_of_nonpos S hx, zero_add]
    exact hx.trans (S.nonneg 1)
  · rw [impulsiveAlpha_def, dite_eq_right hx]
    let p : ℕ → Prop := fun j ↦ x ≤ S.t (j + 1)
    have hex : ∃ j, p j := S.exists_le_t_succ x
    have hfind : @Nat.find p (Classical.decPred p) hex = Nat.find hex :=
      congrArg (@Nat.find p · hex) (Subsingleton.elim _ _)
    rw [hfind]
    exact Nat.find_spec hex

/-- Characterization of `PaperLib.ODE.impulsiveAlpha S x` on `(S.t j, S.t (j + 1)]`. -/
theorem impulsiveAlpha_eq_of_mem_Ioc (S : ImpulsiveSeq) {j : ℕ} {x : ℝ}
    (hx : x ∈ Ioc (S.t j) (S.t (j + 1))) : impulsiveAlpha S x = j := by
  have hx_pos : 0 < x := (S.nonneg j).trans_lt hx.1
  have h1 : S.t (impulsiveAlpha S x) < S.t (j + 1) :=
    (t_impulsiveAlpha_lt_of_pos S hx_pos).trans_le hx.2
  have h2 : S.t j < S.t (impulsiveAlpha S x + 1) :=
    hx.1.trans_le (le_t_impulsiveAlpha_succ S x)
  have hlt1 : impulsiveAlpha S x < j + 1 := S.strictMono.lt_iff_lt.mp h1
  have hlt2 : j < impulsiveAlpha S x + 1 := S.strictMono.lt_iff_lt.mp h2
  omega

/-- At the positive breakpoint `S.t (j + 1)`, the impulsive interval index equals `j`. -/
@[simp, grind =]
theorem impulsiveAlpha_t_succ (S : ImpulsiveSeq) (j : ℕ) :
    impulsiveAlpha S (S.t (j + 1)) = j :=
  impulsiveAlpha_eq_of_mem_Ioc S ⟨S.strictMono (Nat.lt_succ_self j), le_rfl⟩

/-- For every `x ≥ 0`, `S.t (impulsiveAlpha S x) ≤ x`. -/
theorem t_impulsiveAlpha_le (S : ImpulsiveSeq) {x : ℝ} (hx : 0 ≤ x) :
    S.t (impulsiveAlpha S x) ≤ x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · exact (t_impulsiveAlpha_lt_of_pos S hx_pos).le

/-- Monotonicity of `PaperLib.ODE.impulsiveAlpha S` on `ℝ`. -/
theorem impulsiveAlpha_mono (S : ImpulsiveSeq) : Monotone (impulsiveAlpha S) := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · simp [impulsiveAlpha_of_nonpos S hx]
  · have hx_pos : 0 < x := lt_of_not_ge hx
    have hlt : S.t (impulsiveAlpha S x) < S.t (impulsiveAlpha S y + 1) :=
      (t_impulsiveAlpha_lt_of_pos S hx_pos).trans_le (hxy.trans (le_t_impulsiveAlpha_succ S y))
    exact Nat.lt_succ_iff.mp (S.strictMono.lt_iff_lt.mp hlt)

/-- Equivalence between `k < impulsiveAlpha S x` and `S.t (k + 1) < x`. -/
theorem lt_impulsiveAlpha_iff_t_succ_lt (S : ImpulsiveSeq) (k : ℕ) (x : ℝ) :
    k < impulsiveAlpha S x ↔ S.t (k + 1) < x := by
  constructor
  · intro hk
    have hpos : 0 < x := by
      by_contra hle
      have : impulsiveAlpha S x = 0 := impulsiveAlpha_of_nonpos S (not_lt.mp hle)
      omega
    exact (S.strictMono.monotone hk).trans_lt (t_impulsiveAlpha_lt_of_pos S hpos)
  · intro htx
    have hlt : S.t (k + 1) < S.t (impulsiveAlpha S x + 1) :=
      htx.trans_le (le_t_impulsiveAlpha_succ S x)
    exact Nat.succ_lt_succ_iff.mp (S.strictMono.lt_iff_lt.mp hlt)

end ImpulsiveSeq

/-! ### 2. Pachpatte impulse amplification factor -/

section ImpulseFactor

/-- The **Pachpatte impulse amplification factor** over `[a, b]` with delay parameters `θ`, `τ`
and impulse weight `β`:
`exp (∫ s in a..b, f s * (1 + ∫ σ in 0..s, g σ)) +`
`β * ∫ s in (b - τ)..(b - θ), exp (∫ σ in a..s, f σ * (1 + ∫ ξ in 0..σ, g ξ))`. -/
noncomputable def pachpatteImpulseFactor (f g : ℝ → ℝ) (a b θ τ β : ℝ) : ℝ :=
  Real.exp (∫ s in a..b, f s * (1 + ∫ σ in 0..s, g σ)) +
    β * ∫ s in (b - τ)..(b - θ), Real.exp (∫ σ in a..s, f σ * (1 + ∫ ξ in 0..σ, g ξ))

/-- Explicit defining formula for `PaperLib.ODE.pachpatteImpulseFactor`. -/
theorem pachpatteImpulseFactor_def (f g : ℝ → ℝ) (a b θ τ β : ℝ) :
    pachpatteImpulseFactor f g a b θ τ β =
      Real.exp (∫ s in a..b, f s * (1 + ∫ σ in 0..s, g σ)) +
        β * ∫ s in (b - τ)..(b - θ), Real.exp (∫ σ in a..s, f σ * (1 + ∫ ξ in 0..σ, g ξ)) := by
  rfl

/-- Every Pachpatte impulse factor with `0 ≤ a ≤ b`, `0 ≤ β`, `θ ≤ τ`, and nonnegative `f, g`
on `[0, b]` is at least `1`. -/
theorem one_le_pachpatteImpulseFactor {f g : ℝ → ℝ} {a b θ τ β : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hβ : 0 ≤ β) (hθτ : θ ≤ τ)
    (hf_nn : ∀ s ∈ Icc 0 b, 0 ≤ f s) (hg_nn : ∀ s ∈ Icc 0 b, 0 ≤ g s) :
    1 ≤ pachpatteImpulseFactor f g a b θ τ β := by
  rw [pachpatteImpulseFactor_def]
  have hint_nonneg : 0 ≤ ∫ s in a..b, f s * (1 + ∫ σ in 0..s, g σ) := by
    refine intervalIntegral.integral_nonneg hab fun s hs ↦ ?_
    have hs0 : 0 ≤ s := ha.trans hs.1
    have hg_int : 0 ≤ ∫ σ in 0..s, g σ :=
      intervalIntegral.integral_nonneg hs0 fun σ hσ ↦ hg_nn σ ⟨hσ.1, hσ.2.trans hs.2⟩
    exact mul_nonneg (hf_nn s ⟨hs0, hs.2⟩) (by linarith)
  have hexp_ge : 1 ≤ Real.exp (∫ s in a..b, f s * (1 + ∫ σ in 0..s, g σ)) :=
    Real.one_le_exp hint_nonneg
  have hdel_nonneg :
      0 ≤ β * ∫ s in (b - τ)..(b - θ),
        Real.exp (∫ σ in a..s, f σ * (1 + ∫ ξ in 0..σ, g ξ)) :=
    mul_nonneg hβ (intervalIntegral.integral_nonneg (sub_le_sub_left hθτ b) fun _ _ ↦
      (Real.exp_pos _).le)
  linarith

/-- Congruence of `PaperLib.ODE.pachpatteImpulseFactor` on `[0, b]` when `0 ≤ a ≤ b` and
`0 ≤ θ ≤ τ ≤ b - a`. -/
theorem pachpatteImpulseFactor_congr {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a b θ τ β : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hθ : 0 ≤ θ) (hθτ : θ ≤ τ) (hτ : τ ≤ b - a)
    (hf : EqOn f₁ f₂ (Icc 0 b)) (hg : EqOn g₁ g₂ (Icc 0 b)) :
    pachpatteImpulseFactor f₁ g₁ a b θ τ β = pachpatteImpulseFactor f₂ g₂ a b θ τ β := by
  have hweight : ∀ s ∈ Icc a b,
      f₁ s * (1 + ∫ σ in 0..s, g₁ σ) = f₂ s * (1 + ∫ σ in 0..s, g₂ σ) := by
    intro s hs
    have hs0 : 0 ≤ s := ha.trans hs.1
    have hg_eq : (∫ σ in 0..s, g₁ σ) = ∫ σ in 0..s, g₂ σ :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [uIcc_of_le hs0] at hσ
        exact hg ⟨hσ.1, hσ.2.trans hs.2⟩
    rw [hf ⟨hs0, hs.2⟩, hg_eq]
  have h1 : (∫ s in a..b, f₁ s * (1 + ∫ σ in 0..s, g₁ σ)) =
      ∫ s in a..b, f₂ s * (1 + ∫ σ in 0..s, g₂ σ) :=
    intervalIntegral.integral_congr fun s hs ↦ hweight s (uIcc_of_le hab ▸ hs)
  have h2 : (∫ s in (b - τ)..(b - θ),
        Real.exp (∫ σ in a..s, f₁ σ * (1 + ∫ ξ in 0..σ, g₁ ξ))) =
      ∫ s in (b - τ)..(b - θ),
        Real.exp (∫ σ in a..s, f₂ σ * (1 + ∫ ξ in 0..σ, g₂ ξ)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (sub_le_sub_left hθτ b)] at hs
    have has : a ≤ s := by linarith [hs.1]
    have hsb : s ≤ b := by linarith [hs.2]
    congr 1
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le has] at hσ
    exact hweight σ ⟨hσ.1, hσ.2.trans hsb⟩
  rw [pachpatteImpulseFactor_def, pachpatteImpulseFactor_def, h1, h2]

end ImpulseFactor

/-! ### 3. Sequential impulsive Pachpatte–Grönwall theorem -/

section MainTheorem

private lemma intervalIntegrable_of_integrableOn_Icc {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : IntegrableOn φ (Icc a b)) : IntervalIntegrable φ volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hφ

private lemma integrableOn_mul_of_continuousOn {h u : ℝ → ℝ} {a b : ℝ}
    (hh : ContinuousOn h (Icc a b)) (hu : IntegrableOn u (Icc a b)) :
    IntegrableOn (fun s ↦ h s * u s) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine hu.bdd_mul (c := C) (hh.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hC s hs

private lemma continuousOn_primitive_zero {φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hφ : IntegrableOn φ (Icc 0 T)) :
    ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, φ s) (Icc 0 T) :=
  uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hφ)

private noncomputable def pachpatteWeight (f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  f s * (1 + ∫ σ in (0 : ℝ)..s, g σ)

private lemma continuousOn_pachpatteWeight {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (pachpatteWeight f g) (Icc 0 T) :=
  hf.mul (continuousOn_const.add (continuousOn_primitive_zero hT hg.integrableOn_Icc))

private lemma pachpatteWeight_nonneg {f g : ℝ → ℝ} {T : ℝ}
    (hf_nn : ∀ s ∈ Icc 0 T, 0 ≤ f s) (hg_nn : ∀ s ∈ Icc 0 T, 0 ≤ g s) :
    ∀ s ∈ Icc 0 T, 0 ≤ pachpatteWeight f g s := fun s hs ↦ by
  have hg_int : 0 ≤ ∫ σ in (0 : ℝ)..s, g σ :=
    intervalIntegral.integral_nonneg hs.1 fun σ hσ ↦ hg_nn σ ⟨hσ.1, hσ.2.trans hs.2⟩
  exact mul_nonneg (hf_nn s hs) (by linarith)

private lemma integrableOn_mul_primitive_zero {f g u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hu : IntegrableOn u (Icc 0 T)) :
    IntegrableOn (fun s ↦ f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) (Icc 0 T) :=
  (hf.mul (continuousOn_primitive_zero hT
    (integrableOn_mul_of_continuousOn hg hu))).integrableOn_Icc

private noncomputable def pachpatteMaj (f g u : ℝ → ℝ) (C : ℝ) (r : ℝ) : ℝ :=
  C + (∫ s in (0 : ℝ)..r, f s * u s) +
    ∫ s in (0 : ℝ)..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ

private lemma continuousOn_pachpatteMaj {f g u : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hu : IntegrableOn u (Icc 0 T)) :
    ContinuousOn (pachpatteMaj f g u C) (Icc 0 T) :=
  (continuousOn_const.add
    (continuousOn_primitive_zero hT (integrableOn_mul_of_continuousOn hf hu))).add
    (continuousOn_primitive_zero hT (integrableOn_mul_primitive_zero hT hf hg hu))

private lemma monotoneOn_pachpatteMaj {f g u : ℝ → ℝ} {C T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf_nn : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hg : ContinuousOn g (Icc 0 T)) (hg_nn : ∀ s ∈ Icc 0 T, 0 ≤ g s)
    (hu : IntegrableOn u (Icc 0 T)) (hu_nn : ∀ s ∈ Icc 0 T, 0 ≤ u s) :
    MonotoneOn (pachpatteMaj f g u C) (Icc 0 T) := by
  intro x hx y hy hxy
  have hT : 0 ≤ T := hx.1.trans hx.2
  have hfu := integrableOn_mul_of_continuousOn hf hu
  have hfG := integrableOn_mul_primitive_zero hT hf hg hu
  have h1 : (∫ s in (0 : ℝ)..x, f s * u s) ≤ ∫ s in (0 : ℝ)..y, f s * u s := by
    have hdiff := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hx.1 (hfu.mono_set (Icc_subset_Icc_right hx.2)))
      (intervalIntegrable_of_integrableOn_Icc hxy (hfu.mono_set (Icc_subset_Icc hx.1 hy.2)))
    have hnn : 0 ≤ ∫ s in x..y, f s * u s :=
      intervalIntegral.integral_nonneg hxy fun s hs ↦
        mul_nonneg (hf_nn s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩)
          (hu_nn s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩)
    linarith
  have h2 : (∫ s in (0 : ℝ)..x, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) ≤
      ∫ s in (0 : ℝ)..y, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ := by
    have hdiff := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hx.1 (hfG.mono_set (Icc_subset_Icc_right hx.2)))
      (intervalIntegrable_of_integrableOn_Icc hxy (hfG.mono_set (Icc_subset_Icc hx.1 hy.2)))
    have hnn : 0 ≤ ∫ s in x..y, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ := by
      refine intervalIntegral.integral_nonneg hxy fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hx.1.trans hs.1
      have hsT : s ≤ T := hs.2.trans hy.2
      exact mul_nonneg (hf_nn s ⟨hs0, hsT⟩)
        (intervalIntegral.integral_nonneg hs0 fun σ hσ ↦
          mul_nonneg (hg_nn σ ⟨hσ.1, hσ.2.trans hsT⟩) (hu_nn σ ⟨hσ.1, hσ.2.trans hsT⟩))
    linarith
  dsimp only [pachpatteMaj]
  linarith

private lemma pachpatteMaj_le_mul_exp {f g u : ℝ → ℝ} {C a b T : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hf_nn : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hg : ContinuousOn g (Icc 0 T)) (hg_nn : ∀ s ∈ Icc 0 T, 0 ≤ g s)
    (hu : IntegrableOn u (Icc 0 T)) (hu_nn : ∀ s ∈ Icc 0 T, 0 ≤ u s)
    (huz : ∀ r ∈ Icc 0 b, u r ≤ pachpatteMaj f g u C r) :
    ∀ r ∈ Icc a b,
      pachpatteMaj f g u C r ≤
        pachpatteMaj f g u C a * Real.exp (∫ s in a..r, pachpatteWeight f g s) := by
  have hT : 0 ≤ T := ha.trans (hab.trans hbT)
  let z := pachpatteMaj f g u C
  let w := pachpatteWeight f g
  have hz_cont : ContinuousOn z (Icc 0 T) := continuousOn_pachpatteMaj hT hf hg hu
  have hz_mono : MonotoneOn z (Icc 0 T) :=
    monotoneOn_pachpatteMaj hf hf_nn hg hg_nn hu hu_nn
  have hw_cont : ContinuousOn w (Icc 0 T) := continuousOn_pachpatteWeight hT hf hg
  have hfu := integrableOn_mul_of_continuousOn hf hu
  have hgu := integrableOn_mul_of_continuousOn hg hu
  have hfG := integrableOn_mul_primitive_zero hT hf hg hu
  have hG0_cont : ContinuousOn (fun s ↦ ∫ σ in (0 : ℝ)..s, g σ) (Icc 0 T) :=
    continuousOn_primitive_zero hT hg.integrableOn_Icc
  have hsub : Icc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hbT⟩
  have hineq_z : ∀ r ∈ Icc a b, z r ≤ z a + ∫ s in a..r, w s * z s := by
    intro r hr
    have hrT : r ≤ T := hr.2.trans hbT
    have hsplit1 : (∫ s in (0 : ℝ)..r, f s * u s) - (∫ s in (0 : ℝ)..a, f s * u s) =
        ∫ s in a..r, f s * u s :=
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_Icc (ha.trans hr.1)
          (hfu.mono_set (Icc_subset_Icc_right hrT)))
        (intervalIntegrable_of_integrableOn_Icc ha
          (hfu.mono_set (Icc_subset_Icc_right (hab.trans hbT))))
    have hsplit2 : (∫ s in (0 : ℝ)..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) -
          (∫ s in (0 : ℝ)..a, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) =
        ∫ s in a..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ :=
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_Icc (ha.trans hr.1)
          (hfG.mono_set (Icc_subset_Icc_right hrT)))
        (intervalIntegrable_of_integrableOn_Icc ha
          (hfG.mono_set (Icc_subset_Icc_right (hab.trans hbT))))
    have hsub_ar : Icc a r ⊆ Icc 0 T := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hrT⟩
    have hmono1 : (∫ s in a..r, f s * u s) ≤ ∫ s in a..r, f s * z s := by
      refine intervalIntegral.integral_mono_on hr.1
        (intervalIntegrable_of_integrableOn_Icc hr.1 (hfu.mono_set hsub_ar))
        ((hf.mul hz_cont).mono hsub_ar |>.intervalIntegrable_of_Icc hr.1) fun s hs ↦ ?_
      have hs0 : 0 ≤ s := ha.trans hs.1
      have hsb : s ≤ b := hs.2.trans hr.2
      exact mul_le_mul_of_nonneg_left (huz s ⟨hs0, hsb⟩) (hf_nn s ⟨hs0, hsb.trans hbT⟩)
    have hmono2 : (∫ s in a..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) ≤
        ∫ s in a..r, (f s * ∫ σ in (0 : ℝ)..s, g σ) * z s := by
      refine intervalIntegral.integral_mono_on hr.1
        (intervalIntegrable_of_integrableOn_Icc hr.1 (hfG.mono_set hsub_ar))
        (((hf.mul hG0_cont).mul hz_cont).mono hsub_ar
          |>.intervalIntegrable_of_Icc hr.1) fun s hs ↦ ?_
      have hs0 : 0 ≤ s := ha.trans hs.1
      have hsb : s ≤ b := hs.2.trans hr.2
      have hsT : s ≤ T := hsb.trans hbT
      have hinner : (∫ σ in (0 : ℝ)..s, g σ * u σ) ≤ (∫ σ in (0 : ℝ)..s, g σ) * z s := by
        calc (∫ σ in (0 : ℝ)..s, g σ * u σ)
            ≤ ∫ σ in (0 : ℝ)..s, g σ * z s := by
              refine intervalIntegral.integral_mono_on hs0
                (intervalIntegrable_of_integrableOn_Icc hs0
                  (hgu.mono_set (Icc_subset_Icc_right hsT)))
                (((hg.mono (Icc_subset_Icc_right hsT)).mul
                  continuousOn_const).intervalIntegrable_of_Icc hs0) fun σ hσ ↦ ?_
              have hle_z : u σ ≤ z s :=
                (huz σ ⟨hσ.1, hσ.2.trans hsb⟩).trans
                  (hz_mono ⟨hσ.1, hσ.2.trans hsT⟩ ⟨hs0, hsT⟩ hσ.2)
              exact mul_le_mul_of_nonneg_left hle_z (hg_nn σ ⟨hσ.1, hσ.2.trans hsT⟩)
          _ = (∫ σ in (0 : ℝ)..s, g σ) * z s := intervalIntegral.integral_mul_const _ _
      calc f s * ∫ σ in (0 : ℝ)..s, g σ * u σ
          ≤ f s * ((∫ σ in (0 : ℝ)..s, g σ) * z s) :=
            mul_le_mul_of_nonneg_left hinner (hf_nn s ⟨hs0, hsT⟩)
        _ = (f s * ∫ σ in (0 : ℝ)..s, g σ) * z s := (mul_assoc _ _ _).symm
    have hsum_int : (∫ s in a..r, f s * z s) +
          (∫ s in a..r, (f s * ∫ σ in (0 : ℝ)..s, g σ) * z s) =
        ∫ s in a..r, w s * z s := by
      rw [← intervalIntegral.integral_add
        (f := fun s ↦ f s * z s)
        (g := fun s ↦ (f s * ∫ σ in (0 : ℝ)..s, g σ) * z s)
        ((hf.mul hz_cont).mono hsub_ar |>.intervalIntegrable_of_Icc hr.1)
        (((hf.mul hG0_cont).mul hz_cont).mono hsub_ar |>.intervalIntegrable_of_Icc hr.1)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [w, pachpatteWeight]
      ring
    have hz_eq : z r = z a + (∫ s in a..r, f s * u s) +
        (∫ s in a..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) := by
      dsimp only [z, pachpatteMaj] at hsplit1 hsplit2 ⊢
      linarith
    linarith
  exact ODE.le_mul_exp_integral_of_le_const_add_integral_mul (hz_cont.mono hsub)
    (hw_cont.mono hsub) (fun s hs ↦ pachpatteWeight_nonneg hf_nn hg_nn s (hsub hs)) hineq_z

private lemma le_impulsive_pachpatte_step {S : ImpulsiveSeq} {u f g : ℝ → ℝ}
    {θ τ β : ℕ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf_sub : ContinuousOn f (Icc 0 t₀)) (hf_nn : ∀ s ∈ Icc 0 t₀, 0 ≤ f s)
    (hg_sub : ContinuousOn g (Icc 0 t₀)) (hg_nn : ∀ s ∈ Icc 0 t₀, 0 ≤ g s)
    (hu_sub : IntegrableOn u (Icc 0 t₀)) (hu_nn : ∀ s ∈ Icc 0 t₀, 0 ≤ u s)
    (hβ : ∀ k ≥ 1, 0 ≤ β k) (hθ : ∀ k ≥ 1, 0 ≤ θ k)
    (hθτ : ∀ k ≥ 1, θ k ≤ τ k) (hτ : ∀ k ≥ 1, τ k ≤ S.t k - S.t (k - 1))
    (j : ℕ) (hS_succ : S.t (j + 1) ≤ t₀) (C : ℝ)
    (hC_le : ∀ r ∈ Icc 0 (S.t (j + 1)), u r ≤ pachpatteMaj f g u C r) :
    pachpatteMaj f g u C (S.t (j + 1)) +
        β (j + 1) * ∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)), u s ≤
      pachpatteMaj f g u C (S.t j) *
        pachpatteImpulseFactor f g (S.t j) (S.t (j + 1)) (θ (j + 1)) (τ (j + 1)) (β (j + 1)) := by
  have hk_ge : 1 ≤ j + 1 := Nat.le_add_left 1 j
  have hS_mono : S.t j ≤ S.t (j + 1) := S.strictMono.monotone (Nat.le_succ j)
  have hmaj_bound := pachpatteMaj_le_mul_exp (C := C) (S.nonneg j) hS_mono hS_succ
    hf_sub hf_nn hg_sub hg_nn hu_sub hu_nn hC_le
  have hterm1 := hmaj_bound (S.t (j + 1)) ⟨hS_mono, le_rfl⟩
  have hτj := hτ (j + 1) hk_ge
  simp only [Nat.add_sub_cancel] at hτj
  have hlo : S.t j ≤ S.t (j + 1) - τ (j + 1) := by linarith
  have hhi : S.t (j + 1) - θ (j + 1) ≤ S.t (j + 1) := by linarith [hθ (j + 1) hk_ge]
  have hdel_le : S.t (j + 1) - τ (j + 1) ≤ S.t (j + 1) - θ (j + 1) :=
    sub_le_sub_left (hθτ (j + 1) hk_ge) (S.t (j + 1))
  have hint_u : IntervalIntegrable u volume
      (S.t (j + 1) - τ (j + 1)) (S.t (j + 1) - θ (j + 1)) :=
    intervalIntegrable_of_integrableOn_Icc hdel_le
      (hu_sub.mono_set (Icc_subset_Icc ((S.nonneg j).trans hlo) (hhi.trans hS_succ)))
  have hw_cont := continuousOn_pachpatteWeight ht₀ hf_sub hg_sub
  have hexp_cont : ContinuousOn
      (fun s ↦ pachpatteMaj f g u C (S.t j) *
        Real.exp (∫ σ in S.t j..s, pachpatteWeight f g σ))
      (Icc (S.t j) (S.t (j + 1))) := by
    refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
    have hw_sub : IntegrableOn (pachpatteWeight f g) (uIcc (S.t j) (S.t (j + 1))) := by
      rw [uIcc_of_le hS_mono]
      exact (hw_cont.mono (Icc_subset_Icc (S.nonneg j) hS_succ)).integrableOn_Icc
    exact uIcc_of_le hS_mono ▸ intervalIntegral.continuousOn_primitive_interval hw_sub
  have hint_exp : IntervalIntegrable
      (fun s ↦ pachpatteMaj f g u C (S.t j) *
        Real.exp (∫ σ in S.t j..s, pachpatteWeight f g σ))
      volume (S.t (j + 1) - τ (j + 1)) (S.t (j + 1) - θ (j + 1)) :=
    (hexp_cont.mono (Icc_subset_Icc hlo hhi)).intervalIntegrable_of_Icc hdel_le
  have hterm2_int : (∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)), u s) ≤
      pachpatteMaj f g u C (S.t j) *
        ∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)),
          Real.exp (∫ σ in S.t j..s, pachpatteWeight f g σ) := by
    calc (∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)), u s)
        ≤ ∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)),
            pachpatteMaj f g u C (S.t j) *
              Real.exp (∫ σ in S.t j..s, pachpatteWeight f g σ) := by
          refine intervalIntegral.integral_mono_on hdel_le hint_u hint_exp fun s hs ↦ ?_
          have hs_mem : s ∈ Icc (S.t j) (S.t (j + 1)) := ⟨hlo.trans hs.1, hs.2.trans hhi⟩
          exact (hC_le s ⟨(S.nonneg j).trans hs_mem.1, hs_mem.2⟩).trans (hmaj_bound s hs_mem)
      _ = pachpatteMaj f g u C (S.t j) *
            ∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)),
              Real.exp (∫ σ in S.t j..s, pachpatteWeight f g σ) :=
          intervalIntegral.integral_const_mul _ _
  have hterm2 : β (j + 1) * ∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)), u s ≤
      pachpatteMaj f g u C (S.t j) * (β (j + 1) *
        ∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)),
          Real.exp (∫ σ in S.t j..s, pachpatteWeight f g σ)) := by
    linarith [mul_le_mul_of_nonneg_left hterm2_int (hβ (j + 1) hk_ge)]
  calc pachpatteMaj f g u C (S.t (j + 1)) +
          β (j + 1) * ∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)), u s
      ≤ pachpatteMaj f g u C (S.t j) *
            Real.exp (∫ s in S.t j..S.t (j + 1), pachpatteWeight f g s) +
          pachpatteMaj f g u C (S.t j) * (β (j + 1) *
            ∫ s in (S.t (j + 1) - τ (j + 1))..(S.t (j + 1) - θ (j + 1)),
              Real.exp (∫ σ in S.t j..s, pachpatteWeight f g σ)) := add_le_add hterm1 hterm2
    _ = pachpatteMaj f g u C (S.t j) *
          pachpatteImpulseFactor f g (S.t j) (S.t (j + 1)) (θ (j + 1)) (τ (j + 1)) (β (j + 1)) := by
        rw [pachpatteImpulseFactor_def]
        dsimp only [pachpatteWeight]
        ring

/-- **Sequential impulsive Pachpatte–Grönwall integral inequality.**
Let `S : ImpulsiveSeq`, let `f, g : ℝ → ℝ` be continuous and nonnegative on `[0, ∞)`, let
`n : ℝ → ℝ` be nondecreasing on `[0, ∞)`, and let `u : ℝ → ℝ` be locally integrable and
nonnegative on `[0, ∞)`. Assume delayed impulse parameters `θ, τ, β : ℕ → ℝ` satisfy
`0 ≤ β k`, `0 ≤ θ k ≤ τ k ≤ S.t k - S.t (k - 1)` for all `k ≥ 1`, and
`u t ≤ n t + (∫ s in 0..t, f s * u s) + (∫ s in 0..t, f s * ∫ σ in 0..s, g σ * u σ) +`
`∑ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1), β k * ∫ s in (S.t k - τ k)..(S.t k - θ k), u s`
for all `t ≥ 0`. Then for all `t ≥ 0`,
`u t ≤ n t * (∏ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),`
`  pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k)) *`
`Real.exp (∫ s in S.t (impulsiveAlpha S t)..t, f s * (1 + ∫ σ in 0..s, g σ))`. -/
theorem le_impulsive_pachpatte_bound {S : ImpulsiveSeq} {u f g n : ℝ → ℝ} {θ τ β : ℕ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_nn : ∀ s ≥ 0, 0 ≤ f s)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hn_mono : MonotoneOn n (Ici 0))
    (hu_int : ∀ T ≥ 0, IntegrableOn u (Icc 0 T)) (hu_nn : ∀ s ≥ 0, 0 ≤ u s)
    (hβ : ∀ k ≥ 1, 0 ≤ β k) (hθ : ∀ k ≥ 1, 0 ≤ θ k)
    (hθτ : ∀ k ≥ 1, θ k ≤ τ k) (hτ : ∀ k ≥ 1, τ k ≤ S.t k - S.t (k - 1))
    (hineq : ∀ t ≥ 0,
      u t ≤ n t + (∫ s in (0 : ℝ)..t, f s * u s) +
        (∫ s in (0 : ℝ)..t, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) +
        ∑ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),
          β k * ∫ s in (S.t k - τ k)..(S.t k - θ k), u s) :
    ∀ t ≥ 0,
      u t ≤ n t *
        (∏ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),
          pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k)) *
        Real.exp (∫ s in S.t (impulsiveAlpha S t)..t, f s * (1 + ∫ σ in (0 : ℝ)..s, g σ)) := by
  intro t₀ ht₀
  let sumTerm : ℕ → ℝ := fun k ↦ β k * ∫ s in (S.t k - τ k)..(S.t k - θ k), u s
  have hsumTerm_nn : ∀ k ≥ 1, 0 ≤ sumTerm k := fun k hk ↦ by
    refine mul_nonneg (hβ k hk) ?_
    refine intervalIntegral.integral_nonneg (sub_le_sub_left (hθτ k hk) (S.t k)) fun s hs ↦ ?_
    exact hu_nn s ((S.nonneg (k - 1)).trans (by linarith [hτ k hk, hs.1]))
  let maj : ℕ → ℝ → ℝ := fun j r ↦
    pachpatteMaj f g u (n t₀ + ∑ k ∈ Finset.Ico 1 (j + 1), sumTerm k) r
  have hu_le_maj : ∀ (j : ℕ) {r : ℝ}, 0 ≤ r → r ≤ t₀ → r ≤ S.t (j + 1) → u r ≤ maj j r := by
    intro j r hr0 hrt₀ hrS
    have hrα : impulsiveAlpha S r ≤ j := by
      simpa only [impulsiveAlpha_t_succ S j] using impulsiveAlpha_mono S hrS
    have hsum_le : ∑ k ∈ Finset.Ico 1 (impulsiveAlpha S r + 1), sumTerm k ≤
        ∑ k ∈ Finset.Ico 1 (j + 1), sumTerm k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.succ_le_succ hrα))
        fun k hk _ ↦ hsumTerm_nn k (Finset.mem_Ico.mp hk).1
    have hn_le : n r ≤ n t₀ := hn_mono hr0 ht₀ hrt₀
    have hbase := hineq r hr0
    dsimp only [maj, pachpatteMaj]
    linarith
  have hf_sub : ContinuousOn f (Icc 0 t₀) := hf_cont.mono Icc_subset_Ici_self
  have hg_sub : ContinuousOn g (Icc 0 t₀) := hg_cont.mono Icc_subset_Ici_self
  have hu_sub : IntegrableOn u (Icc 0 t₀) := hu_int t₀ ht₀
  have hf_nn_sub : ∀ s ∈ Icc 0 t₀, 0 ≤ f s := fun s hs ↦ hf_nn s hs.1
  have hg_nn_sub : ∀ s ∈ Icc 0 t₀, 0 ≤ g s := fun s hs ↦ hg_nn s hs.1
  have hu_nn_sub : ∀ s ∈ Icc 0 t₀, 0 ≤ u s := fun s hs ↦ hu_nn s hs.1
  have hind : ∀ j : ℕ, S.t j ≤ t₀ →
      maj j (S.t j) ≤ n t₀ *
        ∏ k ∈ Finset.Ico 1 (j + 1),
          pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [maj, pachpatteMaj, S.t_zero]
    | succ j ih =>
      intro hS_succ
      have hk_ge : 1 ≤ j + 1 := Nat.le_add_left 1 j
      have hS_mono : S.t j ≤ S.t (j + 1) := S.strictMono.monotone (Nat.le_succ j)
      have ih_j := ih (hS_mono.trans hS_succ)
      have hstep := le_impulsive_pachpatte_step ht₀ hf_sub hf_nn_sub hg_sub hg_nn_sub
        hu_sub hu_nn_sub hβ hθ hθτ hτ j hS_succ
        (n t₀ + ∑ k ∈ Finset.Ico 1 (j + 1), sumTerm k)
        (fun r hr ↦ hu_le_maj j hr.1 (hr.2.trans hS_succ) hr.2)
      have hmaj_split : maj (j + 1) (S.t (j + 1)) = maj j (S.t (j + 1)) + sumTerm (j + 1) := by
        dsimp only [maj, pachpatteMaj]
        rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 j)]
        ring
      have hfactor_pos : 0 ≤ pachpatteImpulseFactor f g (S.t j) (S.t (j + 1))
          (θ (j + 1)) (τ (j + 1)) (β (j + 1)) :=
        zero_le_one.trans (one_le_pachpatteImpulseFactor (S.nonneg j) hS_mono (hβ (j + 1) hk_ge)
          (hθτ (j + 1) hk_ge) (fun s hs ↦ hf_nn s hs.1) (fun s hs ↦ hg_nn s hs.1))
      rw [hmaj_split]
      calc maj j (S.t (j + 1)) + sumTerm (j + 1)
          ≤ maj j (S.t j) * pachpatteImpulseFactor f g (S.t j) (S.t (j + 1))
              (θ (j + 1)) (τ (j + 1)) (β (j + 1)) := hstep
        _ ≤ (n t₀ * ∏ k ∈ Finset.Ico 1 (j + 1),
              pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k)) *
              pachpatteImpulseFactor f g (S.t j) (S.t (j + 1))
                (θ (j + 1)) (τ (j + 1)) (β (j + 1)) := mul_le_mul_of_nonneg_right ih_j hfactor_pos
        _ = n t₀ * ∏ k ∈ Finset.Ico 1 (j + 1 + 1),
              pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k) := by
            rw [mul_assoc, Finset.prod_Ico_succ_top (Nat.le_add_left 1 j), Nat.add_sub_cancel]
  let m : ℕ := impulsiveAlpha S t₀
  have hSm_le : S.t m ≤ t₀ := t_impulsiveAlpha_le S ht₀
  have ht₀_le : t₀ ≤ S.t (m + 1) := le_t_impulsiveAlpha_succ S t₀
  have hmaj_t₀ := pachpatteMaj_le_mul_exp (C := n t₀ + ∑ k ∈ Finset.Ico 1 (m + 1), sumTerm k)
    (S.nonneg m) hSm_le le_rfl hf_sub hf_nn_sub hg_sub hg_nn_sub hu_sub hu_nn_sub
    (fun r hr ↦ hu_le_maj m hr.1 hr.2 (hr.2.trans ht₀_le)) t₀ ⟨hSm_le, le_rfl⟩
  calc u t₀
      ≤ maj m t₀ := hu_le_maj m ht₀ le_rfl ht₀_le
    _ ≤ maj m (S.t m) * Real.exp (∫ s in S.t m..t₀, pachpatteWeight f g s) := hmaj_t₀
    _ ≤ (n t₀ * ∏ k ∈ Finset.Ico 1 (m + 1),
          pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k)) *
          Real.exp (∫ s in S.t m..t₀, pachpatteWeight f g s) :=
        mul_le_mul_of_nonneg_right (hind m hSm_le) (Real.exp_pos _).le

/-- **Homogeneous zero-trapping corollary of `PaperLib.ODE.le_impulsive_pachpatte_bound`.**
When the forcing term `n` vanishes identically, every nonnegative solution `u` satisfying the
homogeneous impulsive Pachpatte integral inequality vanishes for all `t ≥ 0`. -/
theorem eq_zero_of_le_impulsive_pachpatte_zero {S : ImpulsiveSeq} {u f g : ℝ → ℝ}
    {θ τ β : ℕ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_nn : ∀ s ≥ 0, 0 ≤ f s)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hu_int : ∀ T ≥ 0, IntegrableOn u (Icc 0 T)) (hu_nn : ∀ s ≥ 0, 0 ≤ u s)
    (hβ : ∀ k ≥ 1, 0 ≤ β k) (hθ : ∀ k ≥ 1, 0 ≤ θ k)
    (hθτ : ∀ k ≥ 1, θ k ≤ τ k) (hτ : ∀ k ≥ 1, τ k ≤ S.t k - S.t (k - 1))
    (hineq : ∀ t ≥ 0,
      u t ≤ (∫ s in (0 : ℝ)..t, f s * u s) +
        (∫ s in (0 : ℝ)..t, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) +
        ∑ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),
          β k * ∫ s in (S.t k - τ k)..(S.t k - θ k), u s) :
    ∀ t ≥ 0, u t = 0 := by
  intro t ht
  have hle := le_impulsive_pachpatte_bound (n := fun _ ↦ 0) hf_cont hf_nn hg_cont hg_nn
    monotoneOn_const hu_int hu_nn hβ hθ hθτ hτ
    (fun s hs ↦ by simpa only [zero_add] using hineq s hs) t ht
  simp only [zero_mul] at hle
  exact le_antisymm hle (hu_nn t ht)

end MainTheorem

/-! ### 4. Finite-grid specialization on `[0, b]` -/

section FiniteGrid

private noncomputable def finiteImpulsiveSeq {m : ℕ} {b : ℝ} (t : Fin (m + 2) → ℝ)
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b) :
    ImpulsiveSeq where
  t k := if h : k < m + 2 then t ⟨k, h⟩ else b + ((k : ℝ) - ((m + 1 : ℕ) : ℝ))
  t_zero := by simp [ht_zero]
  strictMono i j hij := by
    by_cases hj : j < m + 2
    · have hi : i < m + 2 := hij.trans hj
      simp only [hi, hj, ↓reduceDIte]
      exact ht_mono (Fin.mk_lt_mk.mpr hij)
    · by_cases hi : i < m + 2
      · simp only [hi, hj, ↓reduceDIte]
        have hle : t ⟨i, hi⟩ ≤ b := ht_last ▸ ht_mono.monotone (Fin.le_last _)
        have hpos : (0 : ℝ) < (j : ℝ) - ((m + 1 : ℕ) : ℝ) := by
          have : m + 1 < j := by omega
          have : ((m + 1 : ℕ) : ℝ) < (j : ℝ) := Nat.cast_lt.mpr this
          linarith
        linarith
      · simp only [hi, hj, ↓reduceDIte]
        have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        linarith
  tendsto_atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max (m + 2) (Nat.ceil (B - b) + (m + 1)), fun k hk ↦ ?_⟩
    have hk1 : m + 2 ≤ k := (le_max_left _ _).trans hk
    have hk2 : Nat.ceil (B - b) + (m + 1) ≤ k := (le_max_right _ _).trans hk
    have hnot : ¬ k < m + 2 := by omega
    simp only [hnot, ↓reduceDIte]
    have hceil : B - b ≤ (Nat.ceil (B - b) : ℝ) := Nat.le_ceil (B - b)
    have hcast : (Nat.ceil (B - b) : ℝ) + ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith

private lemma finiteImpulsiveSeq_apply_lt {m : ℕ} {t : Fin (m + 2) → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    {k : ℕ} (hk : k < m + 2) :
    (finiteImpulsiveSeq t ht_zero ht_mono ht_last).t k = t ⟨k, hk⟩ :=
  dite_eq_left hk

private lemma impulsiveAlpha_finiteImpulsiveSeq_le {m : ℕ} {t : Fin (m + 2) → ℝ} {b r : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    (hr : r ≤ b) :
    impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r ≤ m := by
  let S := finiteImpulsiveSeq t ht_zero ht_mono ht_last
  have hSm : S.t (m + 1) = b := by
    rw [finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (Nat.lt_succ_self (m + 1))]
    exact ht_last
  change impulsiveAlpha S r ≤ m
  exact (impulsiveAlpha_mono S (hSm ▸ hr)).trans_eq (impulsiveAlpha_t_succ S m)

private lemma filter_t_succ_eq_lt_alpha {m : ℕ} {t : Fin (m + 2) → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b) (r : ℝ) :
    Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r) =
      Finset.univ.filter (fun k : Fin m ↦
        k.1 < impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hS : (finiteImpulsiveSeq t ht_zero ht_mono ht_last).t (k.1 + 1) = t k.succ.castSucc := by
    rw [finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
    rfl
  rw [lt_impulsiveAlpha_iff_t_succ_lt, hS]

private lemma card_filter_t_succ_eq_alpha {m : ℕ} {t : Fin (m + 2) → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    {r : ℝ} (hr : r ≤ b) :
    (Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)).card =
      impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r := by
  rw [filter_t_succ_eq_lt_alpha ht_zero ht_mono ht_last r]
  let α := impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r
  have hα : α ≤ m := impulsiveAlpha_finiteImpulsiveSeq_le ht_zero ht_mono ht_last hr
  have himg : (Finset.univ.filter (fun k : Fin m ↦ k.1 < α)).image Fin.val = Finset.range α := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hj; exact ⟨⟨j, hj.trans_le hα⟩, hj, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma finiteImpulsiveSeq_sum_eq {m : ℕ} {t : Fin (m + 2) → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    {u : ℝ → ℝ} {θ τ β : Fin m → ℝ}
    (hθ : ∀ k : Fin m, 0 ≤ θ k) (hθτ : ∀ k : Fin m, θ k ≤ τ k) {r : ℝ} (hr : r ≤ b) :
    (∑ k ∈ Finset.Ico 1
        (impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r + 1),
        (if h : 1 ≤ k ∧ k ≤ m then β ⟨k - 1, by omega⟩ else 0) *
          ∫ s in ((finiteImpulsiveSeq t ht_zero ht_mono ht_last).t k -
              if h : 1 ≤ k ∧ k ≤ m then τ ⟨k - 1, by omega⟩ else 0)..
            ((finiteImpulsiveSeq t ht_zero ht_mono ht_last).t k -
              if h : 1 ≤ k ∧ k ≤ m then θ ⟨k - 1, by omega⟩ else 0),
            (Iic b).indicator u s) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r),
        β k * ∫ s in (t k.succ.castSucc - τ k)..(t k.succ.castSucc - θ k), u s := by
  let S := finiteImpulsiveSeq t ht_zero ht_mono ht_last
  have hα : impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r ≤ m :=
    impulsiveAlpha_finiteImpulsiveSeq_le ht_zero ht_mono ht_last hr
  refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by
      have hk' := Finset.mem_Ico.mp hk
      omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    rw [filter_t_succ_eq_lt_alpha ht_zero ht_mono ht_last r, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' := Finset.mem_Ico.mp hk₁
    have hk₂' := Finset.mem_Ico.mp hk₂
    have : k₁ - 1 = k₂ - 1 := congrArg Fin.val heq
    omega
  · intro j hj
    rw [filter_t_succ_eq_lt_alpha ht_zero ht_mono ht_last r, Finset.mem_filter] at hj
    refine ⟨j.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    ext; simp
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkm : 1 ≤ k ∧ k ≤ m := ⟨hk'.1, by omega⟩
    let i : Fin m := ⟨k - 1, by omega⟩
    have htk : S.t k = t i.succ.castSucc := by
      rw [finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
      congr 1; ext; simp [i]; omega
    have ht_le_b : t i.succ.castSucc ≤ b := ht_last ▸ ht_mono.monotone (Fin.le_last _)
    rw [show (if h : 1 ≤ k ∧ k ≤ m then β ⟨k - 1, by omega⟩ else 0) = β i from dite_eq_left hkm,
      show (if h : 1 ≤ k ∧ k ≤ m then τ ⟨k - 1, by omega⟩ else 0) = τ i from dite_eq_left hkm,
      show (if h : 1 ≤ k ∧ k ≤ m then θ ⟨k - 1, by omega⟩ else 0) = θ i from dite_eq_left hkm,
      htk]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (sub_le_sub_left (hθτ i) _)] at hs
      exact indicator_of_mem (show s ≤ b by linarith [hs.2, ht_le_b, hθ i]) u

private lemma finiteImpulsiveSeq_prod_eq {m : ℕ} {t : Fin (m + 2) → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    {f g : ℝ → ℝ} {θ τ β : Fin m → ℝ}
    (hθ : ∀ k : Fin m, 0 ≤ θ k) (hθτ : ∀ k : Fin m, θ k ≤ τ k)
    (hτ : ∀ k : Fin m, τ k ≤ t k.succ.castSucc - t k.castSucc.castSucc)
    {r : ℝ} (hr : r ≤ b) :
    (∏ k ∈ Finset.Ico 1
        (impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r + 1),
        pachpatteImpulseFactor (fun s ↦ f (min s b)) (fun s ↦ g (min s b))
          ((finiteImpulsiveSeq t ht_zero ht_mono ht_last).t (k - 1))
          ((finiteImpulsiveSeq t ht_zero ht_mono ht_last).t k)
          (if h : 1 ≤ k ∧ k ≤ m then θ ⟨k - 1, by omega⟩ else 0)
          (if h : 1 ≤ k ∧ k ≤ m then τ ⟨k - 1, by omega⟩ else 0)
          (if h : 1 ≤ k ∧ k ≤ m then β ⟨k - 1, by omega⟩ else 0)) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r),
        pachpatteImpulseFactor f g (t k.castSucc.castSucc) (t k.succ.castSucc)
          (θ k) (τ k) (β k) := by
  let S := finiteImpulsiveSeq t ht_zero ht_mono ht_last
  have hα : impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r ≤ m :=
    impulsiveAlpha_finiteImpulsiveSeq_le ht_zero ht_mono ht_last hr
  have hf_eq : EqOn (fun s ↦ f (min s b)) f (Icc 0 b) := fun s hs ↦ by simp [min_eq_left hs.2]
  have hg_eq : EqOn (fun s ↦ g (min s b)) g (Icc 0 b) := fun s hs ↦ by simp [min_eq_left hs.2]
  refine Finset.prod_bij (fun k hk ↦ ⟨k - 1, by
      have hk' := Finset.mem_Ico.mp hk
      omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    rw [filter_t_succ_eq_lt_alpha ht_zero ht_mono ht_last r, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' := Finset.mem_Ico.mp hk₁
    have hk₂' := Finset.mem_Ico.mp hk₂
    have : k₁ - 1 = k₂ - 1 := congrArg Fin.val heq
    omega
  · intro j hj
    rw [filter_t_succ_eq_lt_alpha ht_zero ht_mono ht_last r, Finset.mem_filter] at hj
    refine ⟨j.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    ext; simp
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkm : 1 ≤ k ∧ k ≤ m := ⟨hk'.1, by omega⟩
    let i : Fin m := ⟨k - 1, by omega⟩
    have htk1 : S.t k = t i.succ.castSucc := by
      rw [finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
      congr 1; ext; simp [i]; omega
    have htk0 : S.t (k - 1) = t i.castSucc.castSucc := by
      rw [finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
      rfl
    rw [show (if h : 1 ≤ k ∧ k ≤ m then θ ⟨k - 1, by omega⟩ else 0) = θ i from dite_eq_left hkm,
      show (if h : 1 ≤ k ∧ k ≤ m then τ ⟨k - 1, by omega⟩ else 0) = τ i from dite_eq_left hkm,
      show (if h : 1 ≤ k ∧ k ≤ m then β ⟨k - 1, by omega⟩ else 0) = β i from dite_eq_left hkm,
      htk1, htk0]
    have ha0 : 0 ≤ t i.castSucc.castSucc := ht_zero ▸ ht_mono.monotone (Fin.zero_le _)
    have hab' : t i.castSucc.castSucc ≤ t i.succ.castSucc :=
      ht_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp))
    have hkb : t i.succ.castSucc ≤ b := ht_last ▸ ht_mono.monotone (Fin.le_last _)
    exact pachpatteImpulseFactor_congr ha0 hab' (hθ i) (hθτ i) (hτ i)
      (hf_eq.mono (Icc_subset_Icc_right hkb)) (hg_eq.mono (Icc_subset_Icc_right hkb))

/-- **Pointwise finite-grid impulsive Pachpatte–Grönwall inequality on `[0, b]`.**
Under the finite-grid hypotheses on `[0, b]`, for every `r ∈ [0, b]`,
`u r ≤ n r * (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r),`
`  pachpatteImpulseFactor f g (t k.castSucc.castSucc) (t k.succ.castSucc) (θ k) (τ k) (β k)) *`
`Real.exp (∫ s in t (Fin.castSucc ⟨(Finset.univ.filter ...).card, ...⟩)..r, ...)`. -/
theorem le_impulsive_pachpatte_bound_finite_pointwise {m : ℕ} {t : Fin (m + 2) → ℝ}
    {u f g n : ℝ → ℝ} {θ τ β : Fin m → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    (hf_cont : ContinuousOn f (Icc 0 b)) (hf_nn : ∀ s ∈ Icc 0 b, 0 ≤ f s)
    (hg_cont : ContinuousOn g (Icc 0 b)) (hg_nn : ∀ s ∈ Icc 0 b, 0 ≤ g s)
    (hn_mono : MonotoneOn n (Icc 0 b))
    (hu_int : IntegrableOn u (Icc 0 b)) (hu_nn : ∀ s ∈ Icc 0 b, 0 ≤ u s)
    (hβ : ∀ k : Fin m, 0 ≤ β k) (hθ : ∀ k : Fin m, 0 ≤ θ k)
    (hθτ : ∀ k : Fin m, θ k ≤ τ k)
    (hτ : ∀ k : Fin m, τ k ≤ t k.succ.castSucc - t k.castSucc.castSucc)
    (hineq : ∀ r ∈ Icc 0 b,
      u r ≤ n r + (∫ s in (0 : ℝ)..r, f s * u s) +
        (∫ s in (0 : ℝ)..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r),
          β k * ∫ s in (t k.succ.castSucc - τ k)..(t k.succ.castSucc - θ k), u s) :
    ∀ r ∈ Icc 0 b,
      u r ≤ n r *
        (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r),
          pachpatteImpulseFactor f g (t k.castSucc.castSucc) (t k.succ.castSucc)
            (θ k) (τ k) (β k)) *
        Real.exp (∫ s in
          t (Fin.castSucc ⟨(Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)).card,
            Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩)..r,
          f s * (1 + ∫ σ in (0 : ℝ)..s, g σ)) := by
  let S := finiteImpulsiveSeq t ht_zero ht_mono ht_last
  have hb : 0 ≤ b := ht_zero ▸ ht_last ▸ ht_mono.monotone (Fin.zero_le _)
  let clamp : ℝ → ℝ := fun s ↦ min s b
  have hclamp_mem : ∀ s ≥ 0, clamp s ∈ Icc 0 b := fun s hs ↦ ⟨le_min hs hb, min_le_right s b⟩
  have hclamp_cont : ContinuousOn clamp (Ici 0) :=
    (continuous_id.min continuous_const).continuousOn
  let f' : ℝ → ℝ := fun s ↦ f (min s b)
  let g' : ℝ → ℝ := fun s ↦ g (min s b)
  let n' : ℝ → ℝ := fun s ↦ n (min s b)
  let u' : ℝ → ℝ := (Iic b).indicator u
  let θ' : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ m then θ ⟨k - 1, by omega⟩ else 0
  let τ' : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ m then τ ⟨k - 1, by omega⟩ else 0
  let β' : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ m then β ⟨k - 1, by omega⟩ else 0
  have hf'_eq : EqOn f' f (Icc 0 b) := fun s hs ↦ by simp [f', min_eq_left hs.2]
  have hg'_eq : EqOn g' g (Icc 0 b) := fun s hs ↦ by simp [g', min_eq_left hs.2]
  have hn'_eq : EqOn n' n (Icc 0 b) := fun s hs ↦ by simp [n', min_eq_left hs.2]
  have hf'_cont : ContinuousOn f' (Ici 0) := hf_cont.comp hclamp_cont fun s hs ↦ hclamp_mem s hs
  have hf'_nn : ∀ s ≥ 0, 0 ≤ f' s := fun s hs ↦ hf_nn (clamp s) (hclamp_mem s hs)
  have hg'_cont : ContinuousOn g' (Ici 0) := hg_cont.comp hclamp_cont fun s hs ↦ hclamp_mem s hs
  have hg'_nn : ∀ s ≥ 0, 0 ≤ g' s := fun s hs ↦ hg_nn (clamp s) (hclamp_mem s hs)
  have hn'_mono : MonotoneOn n' (Ici 0) := fun x hx y hy hxy ↦
    hn_mono (hclamp_mem x hx) (hclamp_mem y hy) (min_le_min_right b hxy)
  have hu'_int : ∀ T ≥ 0, IntegrableOn u' (Icc 0 T) := fun T _ ↦ by
    have hfull : Integrable ((Icc 0 b).indicator u) volume :=
      hu_int.integrable_indicator measurableSet_Icc
    exact hfull.integrableOn.congr_fun
      (fun s hs ↦ by by_cases hsb : s ≤ b <;> simp [u', hs.1, hsb]) measurableSet_Icc
  have hu'_nn : ∀ s ≥ 0, 0 ≤ u' s := fun s hs ↦ by
    by_cases hsb : s ≤ b
    · dsimp only [u']; rw [indicator_of_mem hsb]; exact hu_nn s ⟨hs, hsb⟩
    · dsimp only [u']; rw [indicator_of_notMem hsb]
  have hβ' : ∀ k ≥ 1, 0 ≤ β' k := fun k _ ↦ by
    dsimp only [β']; split_ifs <;> [exact hβ _; exact le_rfl]
  have hθ' : ∀ k ≥ 1, 0 ≤ θ' k := fun k _ ↦ by
    dsimp only [θ']; split_ifs <;> [exact hθ _; exact le_rfl]
  have hθτ' : ∀ k ≥ 1, θ' k ≤ τ' k := fun k _ ↦ by
    dsimp only [θ', τ']; split_ifs <;> [exact hθτ _; exact le_rfl]
  have hτ' : ∀ k ≥ 1, τ' k ≤ S.t k - S.t (k - 1) := fun k hk ↦ by
    dsimp only [τ']
    split_ifs with h
    · let i : Fin m := ⟨k - 1, by omega⟩
      have ht1 : S.t k = t i.succ.castSucc := by
        rw [finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
        congr 1; ext; simp [i]; omega
      have ht0 : S.t (k - 1) = t i.castSucc.castSucc := by
        rw [finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
        rfl
      rw [ht1, ht0]
      exact hτ i
    · exact sub_nonneg.mpr (S.strictMono.monotone (Nat.sub_le k 1))
  have hu0_le_nb : 0 ≤ n b := by
    have h0 := hineq 0 ⟨le_rfl, hb⟩
    have h_filt : Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < 0) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact ht_zero ▸ ht_mono.monotone (Fin.zero_le _)
    rw [h_filt, Finset.sum_empty] at h0
    simp only [intervalIntegral.integral_same, add_zero] at h0
    exact (hu_nn 0 ⟨le_rfl, hb⟩).trans (h0.trans (hn_mono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb))
  have hineq' : ∀ r ≥ 0,
      u' r ≤ n' r + (∫ s in (0 : ℝ)..r, f' s * u' s) +
        (∫ s in (0 : ℝ)..r, f' s * ∫ σ in (0 : ℝ)..s, g' σ * u' σ) +
        ∑ k ∈ Finset.Ico 1 (impulsiveAlpha S r + 1),
          β' k * ∫ s in (S.t k - τ' k)..(S.t k - θ' k), u' s := by
    intro r hr0
    by_cases hrb : r ≤ b
    · have hr : r ∈ Icc 0 b := ⟨hr0, hrb⟩
      have hu'r : u' r = u r := indicator_of_mem hrb u
      have h1 : (∫ s in (0 : ℝ)..r, f' s * u' s) = ∫ s in (0 : ℝ)..r, f s * u s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hr0] at hs
          have hsb : s ≤ b := hs.2.trans hrb
          dsimp only [u']
          rw [hf'_eq ⟨hs.1, hsb⟩, indicator_of_mem hsb]
      have h2 : (∫ s in (0 : ℝ)..r, f' s * ∫ σ in (0 : ℝ)..s, g' σ * u' σ) =
          ∫ s in (0 : ℝ)..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hr0] at hs
          have hsb : s ≤ b := hs.2.trans hrb
          rw [hf'_eq ⟨hs.1, hsb⟩]
          congr 1
          refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
          rw [uIcc_of_le hs.1] at hσ
          have hσb : σ ≤ b := hσ.2.trans hsb
          dsimp only [u']
          rw [hg'_eq ⟨hσ.1, hσb⟩, indicator_of_mem hσb]
      rw [hu'r, hn'_eq hr, h1, h2,
        finiteImpulsiveSeq_sum_eq ht_zero ht_mono ht_last hθ hθτ hrb]
      exact hineq r hr
    · have hu'r : u' r = 0 := indicator_of_notMem hrb u
      have hn'r : 0 ≤ n' r := by
        have : min r b = b := min_eq_right (le_of_not_ge hrb)
        simpa [n', this] using hu0_le_nb
      have h1 : 0 ≤ ∫ s in (0 : ℝ)..r, f' s * u' s :=
        intervalIntegral.integral_nonneg hr0 fun s hs ↦ mul_nonneg (hf'_nn s hs.1) (hu'_nn s hs.1)
      have h2 : 0 ≤ ∫ s in (0 : ℝ)..r, f' s * ∫ σ in (0 : ℝ)..s, g' σ * u' σ :=
        intervalIntegral.integral_nonneg hr0 fun s hs ↦
          mul_nonneg (hf'_nn s hs.1)
            (intervalIntegral.integral_nonneg hs.1 fun σ hσ ↦
              mul_nonneg (hg'_nn σ hσ.1) (hu'_nn σ hσ.1))
      have h3 : 0 ≤ ∑ k ∈ Finset.Ico 1 (impulsiveAlpha S r + 1),
          β' k * ∫ s in (S.t k - τ' k)..(S.t k - θ' k), u' s :=
        Finset.sum_nonneg fun k hk ↦ by
          have hk1 := (Finset.mem_Ico.mp hk).1
          refine mul_nonneg (hβ' k hk1) ?_
          refine intervalIntegral.integral_nonneg (sub_le_sub_left (hθτ' k hk1) _) fun s hs ↦ ?_
          exact hu'_nn s ((S.nonneg (k - 1)).trans (by linarith [hτ' k hk1, hs.1]))
      rw [hu'r]
      linarith
  have hmain := le_impulsive_pachpatte_bound hf'_cont hf'_nn hg'_cont hg'_nn hn'_mono hu'_int hu'_nn
    hβ' hθ' hθτ' hτ' hineq'
  intro r hr
  have hbound := hmain r hr.1
  have hu'r : u' r = u r := indicator_of_mem hr.2 u
  have hα : impulsiveAlpha S r ≤ m :=
    impulsiveAlpha_finiteImpulsiveSeq_le ht_zero ht_mono ht_last hr.2
  have hcard_eq : (Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)).card =
      impulsiveAlpha S r := card_filter_t_succ_eq_alpha ht_zero ht_mono ht_last hr.2
  have hS_alpha : S.t (impulsiveAlpha S r) =
      t (Fin.castSucc ⟨(Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩) := by
    rw [finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
    congr 1; ext; exact hcard_eq.symm
  have hexp_eq : (∫ s in S.t (impulsiveAlpha S r)..r, f' s * (1 + ∫ σ in (0 : ℝ)..s, g' σ)) =
      ∫ s in t (Fin.castSucc ⟨(Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩)..r,
          f s * (1 + ∫ σ in (0 : ℝ)..s, g σ) := by
    have ha_le_r : S.t (impulsiveAlpha S r) ≤ r := t_impulsiveAlpha_le S hr.1
    rw [hS_alpha] at ha_le_r ⊢
    have ha0 : 0 ≤ t (Fin.castSucc
        ⟨(Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩) :=
      ht_zero ▸ ht_mono.monotone (Fin.zero_le _)
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ha_le_r] at hs
    have hs0 : 0 ≤ s := ha0.trans hs.1
    have hsb : s ≤ b := hs.2.trans hr.2
    rw [hf'_eq ⟨hs0, hsb⟩]
    congr 2
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le hs0] at hσ
    exact hg'_eq ⟨hσ.1, hσ.2.trans hsb⟩
  rw [hu'r, hn'_eq hr, finiteImpulsiveSeq_prod_eq ht_zero ht_mono ht_last hθ hθτ hτ hr.2,
    hexp_eq] at hbound
  exact hbound

private lemma finiteGrid_global_prod_le {m : ℕ} {t : Fin (m + 2) → ℝ} {f g : ℝ → ℝ}
    {θ τ β : Fin m → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    (hf_cont : ContinuousOn f (Icc 0 b)) (hf_nn : ∀ s ∈ Icc 0 b, 0 ≤ f s)
    (hg_cont : ContinuousOn g (Icc 0 b)) (hg_nn : ∀ s ∈ Icc 0 b, 0 ≤ g s)
    (hβ : ∀ k : Fin m, 0 ≤ β k) (hθτ : ∀ k : Fin m, θ k ≤ τ k)
    {r : ℝ} (hr : r ∈ Icc 0 b) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r),
        pachpatteImpulseFactor f g (t k.castSucc.castSucc) (t k.succ.castSucc)
          (θ k) (τ k) (β k)) *
      Real.exp (∫ s in
        t (Fin.castSucc ⟨(Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩)..r,
        pachpatteWeight f g s) ≤
    (∏ k : Fin m,
        pachpatteImpulseFactor f g (t k.castSucc.castSucc) (t k.succ.castSucc)
          (θ k) (τ k) (β k)) *
      Real.exp (∫ s in t (Fin.last m).castSucc..b, pachpatteWeight f g s) := by
  have hb : 0 ≤ b := ht_zero ▸ ht_last ▸ ht_mono.monotone (Fin.zero_le _)
  let Φ : Fin m → ℝ := fun k ↦
    pachpatteImpulseFactor f g (t k.castSucc.castSucc) (t k.succ.castSucc) (θ k) (τ k) (β k)
  have hΦ_ge_one : ∀ k : Fin m, 1 ≤ Φ k := fun k ↦ by
    have hk0 : 0 ≤ t k.castSucc.castSucc := ht_zero ▸ ht_mono.monotone (Fin.zero_le _)
    have hkab : t k.castSucc.castSucc ≤ t k.succ.castSucc :=
      ht_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp))
    have hkb : t k.succ.castSucc ≤ b := ht_last ▸ ht_mono.monotone (Fin.le_last _)
    exact one_le_pachpatteImpulseFactor hk0 hkab (hβ k) (hθτ k)
      (fun s hs ↦ hf_nn s ⟨hs.1, hs.2.trans hkb⟩)
      (fun s hs ↦ hg_nn s ⟨hs.1, hs.2.trans hkb⟩)
  have hΦ_nn : ∀ k : Fin m, 0 ≤ Φ k := fun k ↦ zero_le_one.trans (hΦ_ge_one k)
  let J := Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)
  have hJ_card : J.card ≤ m := (Finset.card_le_univ J).trans_eq (Fintype.card_fin m)
  have htm_le_b : t (Fin.last m).castSucc ≤ b := ht_last ▸ ht_mono.monotone (Fin.le_last _)
  have htm_nn : 0 ≤ t (Fin.last m).castSucc := ht_zero ▸ ht_mono.monotone (Fin.zero_le _)
  have hw_nn : ∀ s ∈ Icc 0 b, 0 ≤ pachpatteWeight f g s := pachpatteWeight_nonneg hf_nn hg_nn
  have hw_cont : ContinuousOn (pachpatteWeight f g) (Icc 0 b) :=
    continuousOn_pachpatteWeight hb hf_cont hg_cont
  have htail_ge_one :
      1 ≤ Real.exp (∫ s in t (Fin.last m).castSucc..b, pachpatteWeight f g s) :=
    Real.one_le_exp <|
      intervalIntegral.integral_nonneg htm_le_b fun s hs ↦ hw_nn s ⟨htm_nn.trans hs.1, hs.2⟩
  rcases hJ_card.eq_or_lt with hcard | hcard
  · have hJ_univ : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hcard)
    have ht_eq : t (Fin.castSucc ⟨J.card,
        Nat.lt_succ_of_le ((Finset.card_le_univ J).trans_eq (Fintype.card_fin m))⟩) =
        t (Fin.last m).castSucc := by
      congr 1; ext; exact hcard
    change (∏ k ∈ J, Φ k) * Real.exp (∫ s in t (Fin.castSucc ⟨J.card, _⟩)..r,
        pachpatteWeight f g s) ≤ _
    have hprod_eq : ∏ k ∈ J, Φ k = ∏ k : Fin m, Φ k := by rw [hJ_univ]
    rw [ht_eq, hprod_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Finset.prod_nonneg fun k _ ↦ hΦ_nn k)
    have htm_le_r : t (Fin.last m).castSucc ≤ r := by
      have hS_le := t_impulsiveAlpha_le (finiteImpulsiveSeq t ht_zero ht_mono ht_last) hr.1
      have hα := card_filter_t_succ_eq_alpha ht_zero ht_mono ht_last hr.2
      have h_eq : (finiteImpulsiveSeq t ht_zero ht_mono ht_last).t
          (impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r) =
          t (Fin.last m).castSucc := by
        rw [← hα, hcard, finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
        rfl
      rwa [h_eq] at hS_le
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc htm_le_r
        ((hw_cont.mono (Icc_subset_Icc htm_nn hr.2)).integrableOn_Icc))
      (intervalIntegrable_of_integrableOn_Icc hr.2
        ((hw_cont.mono (Icc_subset_Icc (htm_nn.trans htm_le_r) le_rfl)).integrableOn_Icc))
    have hnn : 0 ≤ ∫ s in r..b, pachpatteWeight f g s :=
      intervalIntegral.integral_nonneg hr.2 fun s hs ↦ hw_nn s ⟨hr.1.trans hs.1, hs.2⟩
    linarith
  · let k₀ : Fin m := ⟨J.card, hcard⟩
    have hk₀_not : k₀ ∉ J := by
      intro hk₀
      have hk₀_lt : t k₀.succ.castSucc < r := (Finset.mem_filter.mp hk₀).2
      have hS_succ := le_t_impulsiveAlpha_succ (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r
      have hα : J.card = impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r :=
        card_filter_t_succ_eq_alpha ht_zero ht_mono ht_last hr.2
      have h_eq : (finiteImpulsiveSeq t ht_zero ht_mono ht_last).t
          (impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r + 1) =
          t k₀.succ.castSucc := by
        rw [← hα, finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
        rfl
      linarith
    have hr_le_k₀ : r ≤ t k₀.succ.castSucc := by
      by_contra hlt
      exact hk₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, not_le.mp hlt⟩)
    have hk₀_lo_eq : Fin.castSucc ⟨J.card,
        Nat.lt_succ_of_le ((Finset.card_le_univ J).trans_eq (Fintype.card_fin m))⟩ =
        k₀.castSucc.castSucc := by
      ext; rfl
    have hk₀_lo_le_r : t k₀.castSucc.castSucc ≤ r := by
      have hS_le := t_impulsiveAlpha_le (finiteImpulsiveSeq t ht_zero ht_mono ht_last) hr.1
      have hα : J.card = impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r :=
        card_filter_t_succ_eq_alpha ht_zero ht_mono ht_last hr.2
      have h_eq : (finiteImpulsiveSeq t ht_zero ht_mono ht_last).t
          (impulsiveAlpha (finiteImpulsiveSeq t ht_zero ht_mono ht_last) r) =
          t k₀.castSucc.castSucc := by
        rw [← hα, finiteImpulsiveSeq_apply_lt ht_zero ht_mono ht_last (by omega)]
        rfl
      rwa [h_eq] at hS_le
    have hk₀_nn : 0 ≤ t k₀.castSucc.castSucc := ht_zero ▸ ht_mono.monotone (Fin.zero_le _)
    have hk₀_hi_le_b : t k₀.succ.castSucc ≤ b := ht_last ▸ ht_mono.monotone (Fin.le_last _)
    have hint_sub : (∫ s in t k₀.castSucc.castSucc..r, pachpatteWeight f g s) ≤
        ∫ s in t k₀.castSucc.castSucc..t k₀.succ.castSucc, pachpatteWeight f g s := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrableOn_Icc hk₀_lo_le_r
          ((hw_cont.mono (Icc_subset_Icc hk₀_nn hr.2)).integrableOn_Icc))
        (intervalIntegrable_of_integrableOn_Icc hr_le_k₀
          ((hw_cont.mono (Icc_subset_Icc hr.1 hk₀_hi_le_b)).integrableOn_Icc))
      have hnn : 0 ≤ ∫ s in r..t k₀.succ.castSucc, pachpatteWeight f g s :=
        intervalIntegral.integral_nonneg hr_le_k₀ fun s hs ↦
          hw_nn s ⟨hr.1.trans hs.1, hs.2.trans hk₀_hi_le_b⟩
      linarith
    have hexp_le_Φ :
        Real.exp (∫ s in t k₀.castSucc.castSucc..r, pachpatteWeight f g s) ≤ Φ k₀ := by
      have h_exp : Real.exp (∫ s in t k₀.castSucc.castSucc..r, pachpatteWeight f g s) ≤
          Real.exp (∫ s in t k₀.castSucc.castSucc..t k₀.succ.castSucc, pachpatteWeight f g s) :=
        Real.exp_le_exp.mpr hint_sub
      have h_del : 0 ≤ β k₀ * ∫ s in (t k₀.succ.castSucc - τ k₀)..(t k₀.succ.castSucc - θ k₀),
          Real.exp (∫ σ in t k₀.castSucc.castSucc..s, pachpatteWeight f g σ) :=
        mul_nonneg (hβ k₀)
          (intervalIntegral.integral_nonneg (sub_le_sub_left (hθτ k₀) _) fun _ _ ↦
            (Real.exp_pos _).le)
      dsimp only [Φ, pachpatteImpulseFactor, pachpatteWeight] at h_exp h_del ⊢
      linarith
    have hprod_sub : (∏ k ∈ insert k₀ J, Φ k) ≤ ∏ k : Fin m, Φ k := by
      rw [← Finset.prod_sdiff (Finset.subset_univ (insert k₀ J))]
      have hone : 1 ≤ ∏ k ∈ Finset.univ \ insert k₀ J, Φ k :=
        Finset.prod_induction _ (fun x ↦ 1 ≤ x) (fun _ _ ha hb ↦ by nlinarith) le_rfl
          fun k _ ↦ hΦ_ge_one k
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun k _ ↦ hΦ_nn k) hone
    have hJ_prod_nn : 0 ≤ ∏ k ∈ J, Φ k := Finset.prod_nonneg fun k _ ↦ hΦ_nn k
    have h_univ_nn : 0 ≤ ∏ k : Fin m, Φ k := Finset.prod_nonneg fun k _ ↦ hΦ_nn k
    change (∏ k ∈ J, Φ k) * Real.exp (∫ s in t (Fin.castSucc ⟨J.card, _⟩)..r,
        pachpatteWeight f g s) ≤ _
    calc (∏ k ∈ J, Φ k) * Real.exp (∫ s in t (Fin.castSucc ⟨J.card, _⟩)..r,
            pachpatteWeight f g s)
        = (∏ k ∈ J, Φ k) * Real.exp (∫ s in t k₀.castSucc.castSucc..r, pachpatteWeight f g s) := by
          rw [hk₀_lo_eq]
      _ ≤ (∏ k ∈ J, Φ k) * Φ k₀ := mul_le_mul_of_nonneg_left hexp_le_Φ hJ_prod_nn
      _ = ∏ k ∈ insert k₀ J, Φ k := by rw [Finset.prod_insert hk₀_not, mul_comm]
      _ ≤ ∏ k : Fin m, Φ k := hprod_sub
      _ ≤ (∏ k : Fin m, Φ k) *
            Real.exp (∫ s in t (Fin.last m).castSucc..b, pachpatteWeight f g s) :=
          le_mul_of_one_le_right h_univ_nn htail_ge_one

/-- **Global finite-grid impulsive Pachpatte–Grönwall inequality on `[0, b]`.**
Under the hypotheses of `PaperLib.ODE.le_impulsive_pachpatte_bound_finite_pointwise`, for every
`r ∈ [0, b]`,
`u r ≤ n b * (∏ k : Fin m, pachpatteImpulseFactor f g (t k.castSucc.castSucc)`
`  (t k.succ.castSucc) (θ k) (τ k) (β k)) *`
`Real.exp (∫ s in t (Fin.last m).castSucc..b, f s * (1 + ∫ σ in 0..s, g σ))`. -/
theorem le_impulsive_pachpatte_bound_finite {m : ℕ} {t : Fin (m + 2) → ℝ}
    {u f g n : ℝ → ℝ} {θ τ β : Fin m → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    (hf_cont : ContinuousOn f (Icc 0 b)) (hf_nn : ∀ s ∈ Icc 0 b, 0 ≤ f s)
    (hg_cont : ContinuousOn g (Icc 0 b)) (hg_nn : ∀ s ∈ Icc 0 b, 0 ≤ g s)
    (hn_mono : MonotoneOn n (Icc 0 b))
    (hu_int : IntegrableOn u (Icc 0 b)) (hu_nn : ∀ s ∈ Icc 0 b, 0 ≤ u s)
    (hβ : ∀ k : Fin m, 0 ≤ β k) (hθ : ∀ k : Fin m, 0 ≤ θ k)
    (hθτ : ∀ k : Fin m, θ k ≤ τ k)
    (hτ : ∀ k : Fin m, τ k ≤ t k.succ.castSucc - t k.castSucc.castSucc)
    (hineq : ∀ r ∈ Icc 0 b,
      u r ≤ n r + (∫ s in (0 : ℝ)..r, f s * u s) +
        (∫ s in (0 : ℝ)..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r),
          β k * ∫ s in (t k.succ.castSucc - τ k)..(t k.succ.castSucc - θ k), u s) :
    ∀ r ∈ Icc 0 b,
      u r ≤ n b *
        (∏ k : Fin m,
          pachpatteImpulseFactor f g (t k.castSucc.castSucc) (t k.succ.castSucc)
            (θ k) (τ k) (β k)) *
        Real.exp (∫ s in t (Fin.last m).castSucc..b, f s * (1 + ∫ σ in (0 : ℝ)..s, g σ)) := by
  intro r hr
  have hb : 0 ≤ b := ht_zero ▸ ht_last ▸ ht_mono.monotone (Fin.zero_le _)
  have hpt := le_impulsive_pachpatte_bound_finite_pointwise ht_zero ht_mono ht_last hf_cont hf_nn
    hg_cont hg_nn hn_mono hu_int hu_nn hβ hθ hθτ hτ hineq r hr
  have hprod_le := finiteGrid_global_prod_le ht_zero ht_mono ht_last hf_cont hf_nn
    hg_cont hg_nn hβ hθτ hr
  let Φ : Fin m → ℝ := fun k ↦
    pachpatteImpulseFactor f g (t k.castSucc.castSucc) (t k.succ.castSucc) (θ k) (τ k) (β k)
  let J := Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r)
  have hΦ_nn : ∀ k : Fin m, 0 ≤ Φ k := fun k ↦ by
    have hk0 : 0 ≤ t k.castSucc.castSucc := ht_zero ▸ ht_mono.monotone (Fin.zero_le _)
    have hkab : t k.castSucc.castSucc ≤ t k.succ.castSucc :=
      ht_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp))
    have hkb : t k.succ.castSucc ≤ b := ht_last ▸ ht_mono.monotone (Fin.le_last _)
    exact zero_le_one.trans (one_le_pachpatteImpulseFactor hk0 hkab (hβ k) (hθτ k)
      (fun s hs ↦ hf_nn s ⟨hs.1, hs.2.trans hkb⟩)
      (fun s hs ↦ hg_nn s ⟨hs.1, hs.2.trans hkb⟩))
  have hrhs_nn : 0 ≤ (∏ k ∈ J, Φ k) *
      Real.exp (∫ s in t (Fin.castSucc ⟨J.card,
        Nat.lt_succ_of_le ((Finset.card_le_univ J).trans_eq (Fintype.card_fin m))⟩)..r,
        pachpatteWeight f g s) :=
    mul_nonneg (Finset.prod_nonneg fun k _ ↦ hΦ_nn k) (Real.exp_pos _).le
  have hnb_nn : 0 ≤ n b := by
    have h0 := hineq 0 ⟨le_rfl, hb⟩
    have h_filt : Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < 0) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact ht_zero ▸ ht_mono.monotone (Fin.zero_le _)
    rw [h_filt, Finset.sum_empty] at h0
    simp only [intervalIntegral.integral_same, add_zero] at h0
    exact (hu_nn 0 ⟨le_rfl, hb⟩).trans (h0.trans (hn_mono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb))
  calc u r
      ≤ n r * ((∏ k ∈ J, Φ k) *
          Real.exp (∫ s in t (Fin.castSucc ⟨J.card,
            Nat.lt_succ_of_le ((Finset.card_le_univ J).trans_eq (Fintype.card_fin m))⟩)..r,
            pachpatteWeight f g s)) := by
        simpa only [mul_assoc, pachpatteWeight] using hpt
    _ ≤ n b * ((∏ k : Fin m, Φ k) *
          Real.exp (∫ s in t (Fin.last m).castSucc..b, pachpatteWeight f g s)) :=
        mul_le_mul (hn_mono hr ⟨hb, le_rfl⟩ hr.2) hprod_le hrhs_nn hnb_nn
    _ = n b * (∏ k : Fin m, Φ k) *
          Real.exp (∫ s in t (Fin.last m).castSucc..b, f s * (1 + ∫ σ in (0 : ℝ)..s, g σ)) := by
        simp only [mul_assoc, pachpatteWeight]

/-- **Homogeneous zero-trapping corollary on a finite grid `[0, b]`.** -/
theorem eq_zero_of_le_impulsive_pachpatte_zero_finite {m : ℕ} {t : Fin (m + 2) → ℝ}
    {u f g : ℝ → ℝ} {θ τ β : Fin m → ℝ} {b : ℝ}
    (ht_zero : t 0 = 0) (ht_mono : StrictMono t) (ht_last : t (Fin.last (m + 1)) = b)
    (hf_cont : ContinuousOn f (Icc 0 b)) (hf_nn : ∀ s ∈ Icc 0 b, 0 ≤ f s)
    (hg_cont : ContinuousOn g (Icc 0 b)) (hg_nn : ∀ s ∈ Icc 0 b, 0 ≤ g s)
    (hu_int : IntegrableOn u (Icc 0 b)) (hu_nn : ∀ s ∈ Icc 0 b, 0 ≤ u s)
    (hβ : ∀ k : Fin m, 0 ≤ β k) (hθ : ∀ k : Fin m, 0 ≤ θ k)
    (hθτ : ∀ k : Fin m, θ k ≤ τ k)
    (hτ : ∀ k : Fin m, τ k ≤ t k.succ.castSucc - t k.castSucc.castSucc)
    (hineq : ∀ r ∈ Icc 0 b,
      u r ≤ (∫ s in (0 : ℝ)..r, f s * u s) +
        (∫ s in (0 : ℝ)..r, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ t k.succ.castSucc < r),
          β k * ∫ s in (t k.succ.castSucc - τ k)..(t k.succ.castSucc - θ k), u s) :
    ∀ r ∈ Icc 0 b, u r = 0 := by
  intro r hr
  have hle := le_impulsive_pachpatte_bound_finite (n := fun _ ↦ 0) ht_zero ht_mono ht_last
    hf_cont hf_nn hg_cont hg_nn monotoneOn_const hu_int hu_nn hβ hθ hθτ hτ
    (fun s hs ↦ by simpa only [zero_add] using hineq s hs) r hr
  simp only [zero_mul] at hle
  exact le_antisymm hle (hu_nn r hr)

end FiniteGrid

/-! ### 5. Domain-authentic saturation witnesses and index-convention sharpness -/

section Witnesses

/-- The canonical unit-spaced impulsive sequence `t k = (k : ℝ)`. -/
def natImpulsiveSeq : ImpulsiveSeq where
  t k := (k : ℝ)
  t_zero := by simp
  strictMono := Nat.strictMono_cast
  tendsto_atTop := tendsto_natCast_atTop_atTop

@[simp]
theorem natImpulsiveSeq_t (k : ℕ) : natImpulsiveSeq.t k = (k : ℝ) := by
  rfl

/-- **Positive saturation witness on `[0, ∞)`.**
For `S = PaperLib.ODE.natImpulsiveSeq`, `u t = Real.exp t`, `n ≡ 1`, `f ≡ 1`, `g ≡ 0`, and `β ≡ 0`,
all hypotheses of `PaperLib.ODE.le_impulsive_pachpatte_bound` hold on `[0, ∞)` and the inequality
saturates with exact equality at every `t ≥ 0`. -/
private theorem impulsive_pachpatte_exp_witness :
    let S := natImpulsiveSeq
    let u : ℝ → ℝ := Real.exp
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 0
    let n : ℝ → ℝ := fun _ ↦ 1
    let θ : ℕ → ℝ := fun _ ↦ 0
    let τ : ℕ → ℝ := fun _ ↦ 0
    let β : ℕ → ℝ := fun _ ↦ 0
    (∀ t ≥ 0,
      u t = n t + (∫ s in (0 : ℝ)..t, f s * u s) +
        (∫ s in (0 : ℝ)..t, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) +
        ∑ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),
          β k * ∫ s in (S.t k - τ k)..(S.t k - θ k), u s) ∧
    (∀ t ≥ 0,
      u t = n t *
        (∏ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),
          pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k)) *
        Real.exp (∫ s in S.t (impulsiveAlpha S t)..t, f s * (1 + ∫ σ in (0 : ℝ)..s, g σ))) := by
  dsimp only
  constructor
  · intro t _
    simp only [one_mul, zero_mul, intervalIntegral.integral_zero, mul_zero,
      Finset.sum_const_zero, add_zero, integral_exp, Real.exp_zero]
    ring
  · intro t _
    let m := impulsiveAlpha natImpulsiveSeq t
    have hfactor : ∀ k ∈ Finset.Ico 1 (m + 1),
        pachpatteImpulseFactor (fun _ ↦ 1) (fun _ ↦ 0)
          (natImpulsiveSeq.t (k - 1)) (natImpulsiveSeq.t k) 0 0 0 = Real.exp 1 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      simp only [pachpatteImpulseFactor_def, natImpulsiveSeq_t, intervalIntegral.integral_zero,
        add_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul, zero_mul]
      congr 1
      rw [Nat.cast_sub hk1, Nat.cast_one]
      ring
    have hprod : (∏ k ∈ Finset.Ico 1 (m + 1),
        pachpatteImpulseFactor (fun _ ↦ 1) (fun _ ↦ 0)
          (natImpulsiveSeq.t (k - 1)) (natImpulsiveSeq.t k) 0 0 0) =
        Real.exp (m : ℝ) := by
      rw [Finset.prod_congr rfl hfactor, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel,
        ← Real.exp_nat_mul, mul_one]
    have htail : Real.exp (∫ s in natImpulsiveSeq.t m..t,
        (1 : ℝ) * (1 + ∫ σ in (0 : ℝ)..s, (0 : ℝ))) = Real.exp (t - (m : ℝ)) := by
      simp [intervalIntegral.integral_zero]
    rw [one_mul, hprod, htail, ← Real.exp_add]
    congr 1
    ring

/-- **Active-impulse non-vacuity witness.**
For `S = PaperLib.ODE.natImpulsiveSeq`, `f ≡ 1`, `g ≡ 1`, `n ≡ 1`, `β ≡ 1`, `θ ≡ 1/4`, `τ ≡ 1/2`,
and `u ≡ 1`, every hypothesis of `PaperLib.ODE.le_impulsive_pachpatte_bound` holds with strictly
positive double-integral weight `g > 0`, positive impulse weight `β > 0`, and nondegenerate delay
window `0 < θ k < τ k < S.t k - S.t (k - 1)`. -/
private theorem impulsive_pachpatte_active_witness :
    let S := natImpulsiveSeq
    let u : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 1
    let n : ℝ → ℝ := fun _ ↦ 1
    let θ : ℕ → ℝ := fun _ ↦ 1 / 4
    let τ : ℕ → ℝ := fun _ ↦ 1 / 2
    let β : ℕ → ℝ := fun _ ↦ 1
    ContinuousOn f (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ f s) ∧
    ContinuousOn g (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ g s) ∧
    MonotoneOn n (Ici 0) ∧
    (∀ T ≥ 0, IntegrableOn u (Icc 0 T)) ∧ (∀ s ≥ 0, 0 ≤ u s) ∧
    (∀ k ≥ 1, 0 ≤ β k) ∧ (∀ k ≥ 1, 0 ≤ θ k) ∧
    (∀ k ≥ 1, θ k ≤ τ k) ∧ (∀ k ≥ 1, τ k ≤ S.t k - S.t (k - 1)) ∧
    (∀ t ≥ 0,
      u t ≤ n t + (∫ s in (0 : ℝ)..t, f s * u s) +
        (∫ s in (0 : ℝ)..t, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) +
        ∑ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),
          β k * ∫ s in (S.t k - τ k)..(S.t k - θ k), u s) ∧
    (∀ t ≥ 0,
      u t ≤ n t *
        (∏ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),
          pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k)) *
        Real.exp (∫ s in S.t (impulsiveAlpha S t)..t, f s * (1 + ∫ σ in (0 : ℝ)..s, g σ))) := by
  have hf_c : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) := continuousOn_const
  have hf_nn : ∀ s ≥ (0 : ℝ), (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have hu_int : ∀ T ≥ (0 : ℝ), IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 T) := fun _ _ ↦
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hτ : ∀ k ≥ 1, (1 / 2 : ℝ) ≤ natImpulsiveSeq.t k - natImpulsiveSeq.t (k - 1) := by
    intro k hk
    simp only [natImpulsiveSeq_t]
    rw [Nat.cast_sub hk, Nat.cast_one]
    linarith
  have hineq : ∀ t ≥ (0 : ℝ),
      (1 : ℝ) ≤ 1 + (∫ s in (0 : ℝ)..t, (1 : ℝ) * 1) +
        (∫ s in (0 : ℝ)..t, (1 : ℝ) * ∫ σ in (0 : ℝ)..s, (1 : ℝ) * 1) +
        ∑ k ∈ Finset.Ico 1 (impulsiveAlpha natImpulsiveSeq t + 1),
          (1 : ℝ) * ∫ s in (natImpulsiveSeq.t k - 1 / 2)..(natImpulsiveSeq.t k - 1 / 4), 1 := by
    intro t ht
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) * 1 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg zero_le_one zero_le_one
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) * ∫ σ in (0 : ℝ)..s, (1 : ℝ) * 1 :=
      intervalIntegral.integral_nonneg ht fun s hs ↦
        mul_nonneg zero_le_one
          (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ mul_nonneg zero_le_one zero_le_one)
    have h3 : 0 ≤ ∑ k ∈ Finset.Ico 1 (impulsiveAlpha natImpulsiveSeq t + 1),
        (1 : ℝ) * ∫ s in (natImpulsiveSeq.t k - 1 / 2)..(natImpulsiveSeq.t k - 1 / 4), 1 :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg zero_le_one
          (intervalIntegral.integral_nonneg (sub_le_sub_left (by norm_num) _) fun _ _ ↦
            zero_le_one)
    calc (1 : ℝ) = 1 + 0 + 0 + 0 := by ring
      _ ≤ 1 + (∫ s in (0 : ℝ)..t, (1 : ℝ) * 1) +
            (∫ s in (0 : ℝ)..t, (1 : ℝ) * ∫ σ in (0 : ℝ)..s, (1 : ℝ) * 1) +
            ∑ k ∈ Finset.Ico 1 (impulsiveAlpha natImpulsiveSeq t + 1),
              (1 : ℝ) * ∫ s in (natImpulsiveSeq.t k - 1 / 2)..(natImpulsiveSeq.t k - 1 / 4), 1 :=
          add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3
  refine ⟨hf_c, hf_nn, hf_c, hf_nn, monotoneOn_const, hu_int, hf_nn,
    fun _ _ ↦ zero_le_one, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, hτ, hineq, ?_⟩
  exact le_impulsive_pachpatte_bound hf_c hf_nn hf_c hf_nn monotoneOn_const hu_int hf_nn
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hτ hineq

/-- **Sharpness counterexample for the interval-index inequality convention at `t = t₁ = 1`.**
For `S = PaperLib.ODE.natImpulsiveSeq`, `u t = Real.exp t`, `n ≡ 1`, `f ≡ 1`, `g ≡ 0`, and `β ≡ 0`,
the strict-`<` index gives `impulsiveAlpha S 1 = 0`, whereas replacing the residual integral's lower
endpoint `S.t (impulsiveAlpha S 1)` by `S.t 1 = 1` (corresponding to the weak `t_k ≤ t` index
`α_le = 1` paired with the strict-`<` impulse product) yields `1 < Real.exp 1 = u 1`. -/
theorem impulsive_pachpatte_index_sharpness :
    let S := natImpulsiveSeq
    let u : ℝ → ℝ := Real.exp
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 0
    let n : ℝ → ℝ := fun _ ↦ 1
    let θ : ℕ → ℝ := fun _ ↦ 0
    let τ : ℕ → ℝ := fun _ ↦ 0
    let β : ℕ → ℝ := fun _ ↦ 0
    impulsiveAlpha S (S.t 1) = 0 ∧
    S.t 1 ≤ 1 ∧
    (∀ t ≥ 0,
      u t ≤ n t + (∫ s in (0 : ℝ)..t, f s * u s) +
        (∫ s in (0 : ℝ)..t, f s * ∫ σ in (0 : ℝ)..s, g σ * u σ) +
        ∑ k ∈ Finset.Ico 1 (impulsiveAlpha S t + 1),
          β k * ∫ s in (S.t k - τ k)..(S.t k - θ k), u s) ∧
    n 1 *
      (∏ k ∈ Finset.Ico 1 (impulsiveAlpha S 1 + 1),
        pachpatteImpulseFactor f g (S.t (k - 1)) (S.t k) (θ k) (τ k) (β k)) *
      Real.exp (∫ s in S.t 1..1, f s * (1 + ∫ σ in (0 : ℝ)..s, g σ)) < u 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using impulsiveAlpha_t_succ natImpulsiveSeq 0
  · simp
  · intro t ht
    exact (impulsive_pachpatte_exp_witness.1 t ht).le
  · have hα1 : impulsiveAlpha natImpulsiveSeq 1 = 0 := by
      simpa using impulsiveAlpha_t_succ natImpulsiveSeq 0
    rw [hα1]
    simp only [zero_add, Finset.Ico_self, Finset.prod_empty, mul_one, one_mul, natImpulsiveSeq_t,
      Nat.cast_one, intervalIntegral.integral_same, Real.exp_zero]
    linarith [Real.add_one_lt_exp (one_ne_zero)]

end Witnesses

end PaperLib.ODE
