/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Almost-Analytic Extensions and the Helffer–Sjöstrand Representation

This file constructs order-`q` almost-analytic extensions of smooth compactly supported test
functions on `ℝ` and proves the Helffer–Sjöstrand resolvent representation and holomorphic
vanishing principle via elementary 1D Fundamental Theorem of Calculus and Fubini on rectangles.

## Main results

* `ProbabilityTheory.almostAnalyticExt`, `ProbabilityTheory.dbarAlmostAnalyticExt`: order-`q`
  almost-analytic extension and its `∂_x + i ∂_y` operator.
* `ProbabilityTheory.exists_smooth_plateau_cutoff`: smooth compactly supported plateau `f` and
  vertical cutoff `χ`.
* `ProbabilityTheory.helfferSjostrand_holomorphic_vanish`: vanishing of the Helffer–Sjöstrand
  integral against any function holomorphic on a neighborhood of `[A, B] × [0, η₀]` and real
  on `[A, B]`.
* `ProbabilityTheory.helfferSjostrand_resolvent_eq`: exact recovery of `f lam` from `(lam - z)⁻¹`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate BigOperators ContDiff

namespace ProbabilityTheory

/-! ### Almost-analytic extension and algebraic `∂_x + i ∂_y` identity -/

section AlmostAnalytic

/-- Order-`q` almost-analytic extension of `f : ℝ → ℝ` with vertical cutoff `χ : ℝ → ℝ`:
`almostAnalyticExt f χ q x y = χ(y) * ∑_{k=0}^q f^{(k)}(x) (i y)^k / k!`. -/
@[expose] def almostAnalyticExt (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) : ℂ :=
  (χ y : ℂ) * ∑ k ∈ Finset.range (q + 1),
    ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)

lemma almostAnalyticExt_def (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) :
    almostAnalyticExt f χ q x y =
      (χ y : ℂ) * ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ) := rfl

@[simp] lemma almostAnalyticExt_zero_y (f χ : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    almostAnalyticExt f χ q x 0 = (χ 0 : ℂ) * (f x : ℂ) := by
  rw [almostAnalyticExt_def, Finset.sum_range_succ']
  simp

/-- The Wirtinger operator `(∂_x + i ∂_y)` applied to `almostAnalyticExt f χ q`:
`χ(y) * f^{(q+1)}(x) (i y)^q / q! + i χ'(y) * ∑_{k=0}^q f^{(k)}(x) (i y)^k / k!`. -/
@[expose] def dbarAlmostAnalyticExt (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) : ℂ :=
  (χ y : ℂ) * (((iteratedDeriv (q + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ q / (Nat.factorial q : ℂ)) +
    I * ((deriv χ y : ℝ) : ℂ) * ∑ k ∈ Finset.range (q + 1),
      ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)

lemma dbarAlmostAnalyticExt_def (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) :
    dbarAlmostAnalyticExt f χ q x y =
      (χ y : ℂ) *
          (((iteratedDeriv (q + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ q / (Nat.factorial q : ℂ)) +
        I * ((deriv χ y : ℝ) : ℂ) * ∑ k ∈ Finset.range (q + 1),
          ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ) := rfl

@[simp] lemma dbarAlmostAnalyticExt_zero_f (χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) :
    dbarAlmostAnalyticExt 0 χ q x y = 0 := by
  simp [dbarAlmostAnalyticExt_def, iteratedDeriv_const_zero]

/-- Derivative of `x ↦ ((iteratedDeriv k f x : ℝ) : ℂ)` for smooth `f`. -/
private lemma hasDerivAt_ofReal_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv k f t : ℝ) : ℂ))
      ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) x := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
    hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) x
  have h1 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact hdiff.hasDerivAt
  exact h1.ofReal_comp

/-- Horizontal derivative of `almostAnalyticExt f χ q`. -/
private lemma hasDerivAt_almostAnalyticExt_x {f χ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (q : ℕ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ almostAnalyticExt f χ q t y)
      ((χ y : ℂ) * ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) x := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f t : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))
      (∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasDerivAt_ofReal_iteratedDeriv hf k x).mul_const (((y : ℂ) * I) ^ k)).div_const
      (Nat.factorial k : ℂ)
  simpa only [almostAnalyticExt_def] using hsum.const_mul (χ y : ℂ)

/-- Vertical derivative of `almostAnalyticExt f χ q`. -/
private lemma hasDerivAt_almostAnalyticExt_y {f χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ almostAnalyticExt f χ q x s)
      (((deriv χ y : ℝ) : ℂ) * (∑ k ∈ Finset.range (q + 1),
          ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
        (χ y : ℂ) * (I * ∑ k ∈ Finset.range q,
          ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) *
            ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))) y := by
  have hχd : HasDerivAt (fun s : ℝ ↦ (χ s : ℂ)) ((deriv χ y : ℝ) : ℂ) y :=
    (hχ.differentiable (by simp) y).hasDerivAt.ofReal_comp
  have hpoly : HasDerivAt
      (fun s : ℝ ↦ ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((s : ℂ) * I) ^ k / (Nat.factorial k : ℂ))
      (I * ∑ k ∈ Finset.range q,
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) y := by
    have hterm : ∀ k ∈ Finset.range (q + 1),
        HasDerivAt (fun s : ℝ ↦ ((iteratedDeriv k f x : ℝ) : ℂ) * ((s : ℂ) * I) ^ k /
          (Nat.factorial k : ℂ))
          (if k = 0 then 0 else
            I * (((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ (k - 1) /
              (Nat.factorial (k - 1) : ℂ))) y := by
      intro k _
      rcases k with _ | k
      · simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
        exact hasDerivAt_const y _
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hsI : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I y := by
          simpa using (hasDerivAt_id y).ofReal_comp.mul_const I
        have hpow : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * I) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * ((y : ℂ) * I) ^ k * I) y := by
          simpa using! hsI.pow (k + 1)
        have hmul := (hpow.const_mul ((iteratedDeriv (k + 1) f x : ℝ) : ℂ)).div_const
          (Nat.factorial (k + 1) : ℂ)
        convert hmul using 1
        have hfac : (Nat.factorial (k + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hkn : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hfn : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [hfac]; field_simp [hkn, hfn]
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
  simpa only [almostAnalyticExt_def] using! hχd.mul hpoly

/-- Exact algebraic cancellation: `(∂_x + i ∂_y) (almostAnalyticExt f χ q) = dbarAlmostAnalyticExt`.
-/
private lemma deriv_x_add_I_mul_deriv_y_almostAnalyticExt {f χ : ℝ → ℝ} (q : ℕ) (x y : ℝ) :
    ((χ y : ℂ) * ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
      I * (((deriv χ y : ℝ) : ℂ) * (∑ k ∈ Finset.range (q + 1),
          ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
        (χ y : ℂ) * (I * ∑ k ∈ Finset.range q,
          ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))) =
      dbarAlmostAnalyticExt f χ q x y := by
  rw [dbarAlmostAnalyticExt_def, Finset.sum_range_succ]
  set S₁ := ∑ k ∈ Finset.range q,
    ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)
  set S₂ := ∑ k ∈ Finset.range (q + 1),
    ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)
  set Tq := ((iteratedDeriv (q + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ q / (Nat.factorial q : ℂ)
  calc (χ y : ℂ) * (S₁ + Tq) + I * (((deriv χ y : ℝ) : ℂ) * S₂ + (χ y : ℂ) * (I * S₁))
      = (χ y : ℂ) * Tq + I * ((deriv χ y : ℝ) : ℂ) * S₂ + (χ y : ℂ) * S₁ * (1 + I * I) := by ring
    _ = (χ y : ℂ) * Tq + I * ((deriv χ y : ℝ) : ℂ) * S₂ := by rw [Complex.I_mul_I]; ring

/-- If `x ∉ tsupport f`, then `iteratedDeriv k f x = 0` for all `k`. -/
private lemma iteratedDeriv_eq_zero_of_notMem_tsupport {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport f) (k : ℕ) : iteratedDeriv k f x = 0 := by
  have hzero : f =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen (tsupport f)ᶜ := isClosed_tsupport f |>.isOpen_compl
    exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport f)ᶜ, hopen.mem_nhds hx, fun t ht ↦
      image_eq_zero_of_notMem_tsupport ht⟩
  rw [hzero.iteratedDeriv_eq k, iteratedDeriv_const_zero]

/-- If `x ∉ tsupport f`, then `almostAnalyticExt f χ q x y = 0`. -/
lemma almostAnalyticExt_eq_zero_of_notMem_tsupport {f χ : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport f) (q : ℕ) (y : ℝ) : almostAnalyticExt f χ q x y = 0 := by
  rw [almostAnalyticExt_def]
  have hsum : ∑ k ∈ Finset.range (q + 1),
      ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [iteratedDeriv_eq_zero_of_notMem_tsupport hx k]
  rw [hsum, mul_zero]

/-- Existence of a smooth plateau `f` (`0 ≤ f ≤ 1`, `f = 1` on `[a, b]`, `tsupport f ⊆ (A, B)`)
and a smooth vertical cutoff `χ` (`0 ≤ χ ≤ 1`, `χ = 1` on `[-η₀/2, η₀/2]`,
`tsupport χ ⊆ (-η₀, η₀)`). -/
theorem exists_smooth_plateau_cutoff {A a b B η₀ : ℝ}
    (hAa : A < a) (_hab : a ≤ b) (hbB : b < B) (hη₀ : 0 < η₀) :
    ∃ (f χ : ℝ → ℝ),
      ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∀ x ∈ Icc a b, f x = 1) ∧ tsupport f ⊆ Ioo A B ∧
      ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧
      (∀ y ∈ Icc (-(η₀ / 2)) (η₀ / 2), χ y = 1) ∧ tsupport χ ⊆ Ioo (-η₀) η₀ := by
  obtain ⟨f, hf_sm, hf_rng, hf_one, _, hf_supp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff (isOpen_Ioo (a := A) (b := B))
      (fun x hx ↦ ⟨hAa.trans_le hx.1, hx.2.trans_lt hbB⟩)
  obtain ⟨χ, hχ_sm, hχ_rng, hχ_one, _, hχ_supp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff (isOpen_Ioo (a := -η₀) (b := η₀))
      (fun y (hy : y ∈ Icc (-(η₀ / 2)) (η₀ / 2)) ↦ by constructor <;> linarith [hy.1, hy.2])
  refine ⟨f, χ, hf_sm, fun x ↦ (hf_rng ⟨x, rfl⟩).1, fun x ↦ (hf_rng ⟨x, rfl⟩).2,
    fun x hx ↦ interior_subset (hf_one hx), hf_supp,
    hχ_sm, fun y ↦ (hχ_rng ⟨y, rfl⟩).1, fun y ↦ (hχ_rng ⟨y, rfl⟩).2,
    fun y hy ↦ interior_subset (hχ_one hy), hχ_supp⟩

/-- Joint continuity of `dbarAlmostAnalyticExt f χ q` on `ℝ × ℝ` for smooth `f` and `χ`. -/
theorem continuous_dbarAlmostAnalyticExt {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ) (q : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f χ q p.1 p.2) := by
  have hcont_f : ∀ k : ℕ, Continuous (iteratedDeriv k f) := fun k ↦
    hf.continuous_iteratedDeriv k (by simp)
  unfold dbarAlmostAnalyticExt
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (χ p.2 : ℂ) *
      (((iteratedDeriv (q + 1) f p.1 : ℝ) : ℂ) * ((p.2 : ℂ) * I) ^ q / (Nat.factorial q : ℂ))) :=
    (Complex.continuous_ofReal.comp (hχ.continuous.comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp ((hcont_f (q + 1)).comp continuous_fst)).mul
        (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).pow q)).div_const _)
  have h2 : Continuous (fun p : ℝ × ℝ ↦ I * ((deriv χ p.2 : ℝ) : ℂ) *
      ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f p.1 : ℝ) : ℂ) * ((p.2 : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp ((hχ.continuous_deriv (by simp)).comp continuous_snd))).mul
      (continuous_finsetSum _ fun k _ ↦
        ((Complex.continuous_ofReal.comp ((hcont_f k).comp continuous_fst)).mul
          (((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const).pow k)).div_const _)
  exact h1.add h2

/-- Uniform `O(y^q)` bound on `‖dbarAlmostAnalyticExt f χ q x y‖` for `y ∈ [0, η₀ / 2]` and
global `O(1)` bound on `[A, B] × [0, η₀]`. -/
theorem norm_dbarAlmostAnalyticExt_le {f χ : ℝ → ℝ} {A B η₀ : ℝ}
    (_hAB : A ≤ B) (hη₀ : 0 < η₀)
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (hχ_one : ∀ y ∈ Icc (-(η₀ / 2)) (η₀ / 2), χ y = 1)
    (q : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) (η₀ / 2),
        ‖dbarAlmostAnalyticExt f χ q x y‖ ≤ C₁ * y ^ q) ∧
      (∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) η₀,
        ‖dbarAlmostAnalyticExt f χ q x y‖ ≤ C₂) := by
  have hcont_f : ∀ k : ℕ, Continuous (iteratedDeriv k f) := fun k ↦
    hf.continuous_iteratedDeriv k (by simp)
  have hcont_dbar := continuous_dbarAlmostAnalyticExt hf hχ q
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
    (hcont_f (q + 1)).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := A) (b := B)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := η₀)) |>.exists_bound_of_continuousOn
    hcont_dbar.continuousOn
  refine ⟨max M₁ 0 / (Nat.factorial q : ℝ), max M₂ 0, by positivity, le_max_right _ _, ?_, ?_⟩
  · intro x hx y hy
    have hχy : χ y = 1 := hχ_one y ⟨by linarith [hy.1], hy.2⟩
    have hdχy : deriv χ y = 0 := by
      have hopen : IsOpen (Ioo (-(η₀ / 2)) (η₀ / 2)) := isOpen_Ioo
      rcases hy.2.eq_or_lt with rfl | hylt
      · -- By continuity of `deriv χ` from the left on `(0, η₀/2)` where `deriv χ = 0`:
        have hzero_on : ∀ t ∈ Ioo (0 : ℝ) (η₀ / 2), deriv χ t = 0 := fun t ht ↦ by
          have hev : χ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (hopen.mem_nhds ⟨by linarith [ht.1], ht.2⟩) fun s hs ↦
              hχ_one s ⟨hs.1.le, hs.2.le⟩
          rw [hev.deriv_eq, deriv_const]
        have hlim : Tendsto (deriv χ) (𝓝[<] (η₀ / 2)) (𝓝 (deriv χ (η₀ / 2))) :=
          ((hχ.continuous_deriv (by simp)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hlim0 : Tendsto (deriv χ) (𝓝[<] (η₀ / 2)) (𝓝 0) :=
          tendsto_const_nhds.congr' <| Filter.eventually_of_mem
            (Ioo_mem_nhdsLT (half_pos hη₀)) fun t ht ↦ (hzero_on t ht).symm
        exact tendsto_nhds_unique hlim hlim0
      · have hmem : y ∈ Ioo (-(η₀ / 2)) (η₀ / 2) := ⟨by linarith [hy.1], hylt⟩
        have hev : χ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hmem) fun s hs ↦
            hχ_one s ⟨hs.1.le, hs.2.le⟩
        rw [hev.deriv_eq, deriv_const]
    rw [dbarAlmostAnalyticExt_def, hχy, hdχy]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_of_nonneg hy.1]
    have hfx : ‖iteratedDeriv (q + 1) f x‖ ≤ max M₁ 0 := (hM₁ x hx).trans (le_max_left _ _)
    calc ‖iteratedDeriv (q + 1) f x‖ * y ^ q / (Nat.factorial q : ℝ)
        ≤ max M₁ 0 * y ^ q / (Nat.factorial q : ℝ) := by
          gcongr
          exact pow_nonneg hy.1 q
      _ = max M₁ 0 / (Nat.factorial q : ℝ) * y ^ q := by ring
  · intro x hx y hy
    exact (hM₂ (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)

end AlmostAnalytic

/-! ### Rectangle 1D-FTC identity and holomorphic vanishing -/

section RectangleFTC

private lemma intervalIntegral_swap_of_continuousOn {g : ℝ → ℝ → ℂ} {A B y₁ y₂ : ℝ}
    (hAB : A ≤ B) (hy : y₁ ≤ y₂)
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc A B ×ˢ Icc y₁ y₂)) :
    ∫ y in y₁..y₂, ∫ x in A..B, g x y = ∫ x in A..B, ∫ y in y₁..y₂, g x y := by
  rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hAB]
  simp_rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hy]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ g p.2 p.1)
      ((volume.restrict (Ioc y₁ y₂)).prod (volume.restrict (Ioc A B))) := by
    have hsub : Ioc y₁ y₂ ×ˢ Ioc A B ⊆ Icc y₁ y₂ ×ˢ Icc A B :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hcont_sw : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (Icc y₁ y₂ ×ˢ Icc A B) :=
      hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    rw [Measure.prod_restrict]
    exact (hcont_sw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  exact integral_integral_swap hint_prod

/-- **Rectangle 1D-FTC identity**: if `F : ℂ → ℂ` is holomorphic on an open set `U` containing
`[A, B] × [y₁, y₂]` and `f` has `tsupport f ⊆ Ioo A B`, then
`∫ y in y₁..y₂, ∫ x in A..B, dbarAlmostAnalyticExt f χ q x y * F(x + i y) =
  I * ∫ x in A..B, (f̃(x, y₂) F(x + i y₂) - f̃(x, y₁) F(x + i y₁))`. -/
theorem helfferSjostrand_holomorphic_rectangle {f χ : ℝ → ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    {A B y₁ y₂ : ℝ} (hAB : A ≤ B) (hy : y₁ ≤ y₂)
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (hA_supp : A ∉ tsupport f) (hB_supp : B ∉ tsupport f)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hrect : ∀ x ∈ Icc A B, ∀ y ∈ Icc y₁ y₂, (x : ℂ) + (y : ℂ) * I ∈ U)
    (q : ℕ) :
    ∫ y in y₁..y₂, ∫ x in A..B,
        dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I) =
      I * ∫ x in A..B,
        (almostAnalyticExt f χ q x y₂ * F ((x : ℂ) + (y₂ : ℂ) * I) -
          almostAnalyticExt f χ q x y₁ * F ((x : ℂ) + (y₁ : ℂ) * I)) := by
  let z : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  let G : ℝ → ℝ → ℂ := fun x y ↦ almostAnalyticExt f χ q x y * F (z x y)
  let fx : ℝ → ℝ → ℂ := fun x y ↦
    (χ y : ℂ) * ∑ k ∈ Finset.range (q + 1),
      ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)
  let fy : ℝ → ℝ → ℂ := fun x y ↦
    ((deriv χ y : ℝ) : ℂ) * (∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
      (χ y : ℂ) * (I * ∑ k ∈ Finset.range q,
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))
  let Gx : ℝ → ℝ → ℂ := fun x y ↦ fx x y * F (z x y) + almostAnalyticExt f χ q x y * deriv F (z x y)
  let Gy : ℝ → ℝ → ℂ := fun x y ↦
    fy x y * F (z x y) + almostAnalyticExt f χ q x y * (deriv F (z x y) * I)
  have hF_diffAt : ∀ x ∈ Icc A B, ∀ y ∈ Icc y₁ y₂, DifferentiableAt ℂ F (z x y) := fun x hx y hy' ↦
    hF.differentiableAt (hU.mem_nhds (hrect x hx y hy'))
  have hGx_deriv : ∀ x ∈ Icc A B, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun t ↦ G t y) (Gx x y) x := by
    intro x hx y hy'
    have hzx : HasDerivAt (fun t : ℝ ↦ z t y) 1 x := by
      simpa [z] using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)
    have hFx : HasDerivAt (fun t : ℝ ↦ F (z t y)) (deriv F (z x y)) x := by
      simpa using! (hF_diffAt x hx y hy').hasDerivAt.scomp x hzx
    exact (hasDerivAt_almostAnalyticExt_x hf q x y).mul hFx
  have hGy_deriv : ∀ x ∈ Icc A B, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s ↦ G x s) (Gy x y) y := by
    intro x hx y hy'
    have hzy : HasDerivAt (fun s : ℝ ↦ z x s) I y := by
      simpa [z] using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
    have hFy : HasDerivAt (fun s : ℝ ↦ F (z x s)) (deriv F (z x y) * I) y := by
      simpa [mul_comm] using! (hF_diffAt x hx y hy').hasDerivAt.scomp y hzy
    exact (hasDerivAt_almostAnalyticExt_y hχ q x y).mul hFy
  have hsum_eq : ∀ x y, Gx x y + I * Gy x y = dbarAlmostAnalyticExt f χ q x y * F (z x y) := by
    intro x y
    have h1 := deriv_x_add_I_mul_deriv_y_almostAnalyticExt (f := f) (χ := χ) q x y
    dsimp only [Gx, Gy, fx, fy]
    calc fx x y * F (z x y) + almostAnalyticExt f χ q x y * deriv F (z x y) +
          I * (fy x y * F (z x y) + almostAnalyticExt f χ q x y * (deriv F (z x y) * I))
        = (fx x y + I * fy x y) * F (z x y) +
            almostAnalyticExt f χ q x y * deriv F (z x y) * (1 + I * I) := by ring
      _ = dbarAlmostAnalyticExt f χ q x y * F (z x y) := by
            rw [h1, Complex.I_mul_I]; ring
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F (z p.1 p.2)) (Icc A B ×ˢ Icc y₁ y₂) :=
    hF.continuousOn.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
      fun p hp ↦ hrect p.1 hp.1 p.2 hp.2
  have hdF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv F (z p.1 p.2)) (Icc A B ×ˢ Icc y₁ y₂) :=
    (hF.deriv hU).continuousOn.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
      fun p hp ↦ hrect p.1 hp.1 p.2 hp.2
  have hcont_f : ∀ k : ℕ, Continuous (iteratedDeriv k f) := fun k ↦
    hf.continuous_iteratedDeriv k (by simp)
  have hftilde_cont : Continuous (fun p : ℝ × ℝ ↦ almostAnalyticExt f χ q p.1 p.2) :=
    (Complex.continuous_ofReal.comp (hχ.continuous.comp continuous_snd)).mul
      (continuous_finsetSum _ fun k _ ↦
        ((Complex.continuous_ofReal.comp ((hcont_f k).comp continuous_fst)).mul
          (((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const).pow k)).div_const _)
  have hfx_cont : Continuous (fun p : ℝ × ℝ ↦ fx p.1 p.2) :=
    (Complex.continuous_ofReal.comp (hχ.continuous.comp continuous_snd)).mul
      (continuous_finsetSum _ fun k _ ↦
        ((Complex.continuous_ofReal.comp ((hcont_f (k + 1)).comp continuous_fst)).mul
          (((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const).pow k)).div_const _)
  have hfy_cont : Continuous (fun p : ℝ × ℝ ↦ fy p.1 p.2) :=
    ((Complex.continuous_ofReal.comp ((hχ.continuous_deriv (by simp)).comp continuous_snd)).mul
      (continuous_finsetSum _ fun k _ ↦
        ((Complex.continuous_ofReal.comp ((hcont_f k).comp continuous_fst)).mul
          (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).pow k)).div_const
          _)).add
      ((Complex.continuous_ofReal.comp (hχ.continuous.comp continuous_snd)).mul
        (continuous_const.mul
          (continuous_finsetSum _ fun k _ ↦
            ((Complex.continuous_ofReal.comp ((hcont_f (k + 1)).comp continuous_fst)).mul
              (((Complex.continuous_ofReal.comp continuous_snd).mul
                continuous_const).pow k)).div_const _)))
  have hGx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gx p.1 p.2) (Icc A B ×ˢ Icc y₁ y₂) :=
    (hfx_cont.continuousOn.mul hF_cont).add (hftilde_cont.continuousOn.mul hdF_cont)
  have hGy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gy p.1 p.2) (Icc A B ×ˢ Icc y₁ y₂) :=
    (hfy_cont.continuousOn.mul hF_cont).add
      (hftilde_cont.continuousOn.mul (hdF_cont.mul continuousOn_const))
  have hGx_int_x : ∀ y ∈ Icc y₁ y₂, IntervalIntegrable (fun x ↦ Gx x y) volume A B := fun y hy' ↦
    (hGx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨by simpa [uIcc_of_le hAB] using hx, hy'⟩).intervalIntegrable
  have hGy_int_x : ∀ y ∈ Icc y₁ y₂, IntervalIntegrable (fun x ↦ Gy x y) volume A B := fun y hy' ↦
    (hGy_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨by simpa [uIcc_of_le hAB] using hx, hy'⟩).intervalIntegrable
  have hGy_int_y : ∀ x ∈ Icc A B, IntervalIntegrable (fun y ↦ Gy x y) volume y₁ y₂ := fun x hx ↦
    (hGy_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy' ↦ ⟨hx, by simpa [uIcc_of_le hy] using hy'⟩).intervalIntegrable
  have hGx_zero : ∀ y ∈ Icc y₁ y₂, ∫ x in A..B, Gx x y = 0 := fun y hy' ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hGx_deriv x (by simpa [uIcc_of_le hAB] using hx) y hy') (hGx_int_x y hy')
    rw [hftc]
    simp only [G, almostAnalyticExt_eq_zero_of_notMem_tsupport hA_supp,
      almostAnalyticExt_eq_zero_of_notMem_tsupport hB_supp, zero_mul, sub_self]
  have hinner_eq : ∀ y ∈ Icc y₁ y₂,
      ∫ x in A..B, dbarAlmostAnalyticExt f χ q x y * F (z x y) =
        I * ∫ x in A..B, Gy x y := fun y hy' ↦ by
    have hrew : (fun x ↦ dbarAlmostAnalyticExt f χ q x y * F (z x y)) =
        fun x ↦ Gx x y + I * Gy x y := funext fun x ↦ (hsum_eq x y).symm
    rw [hrew, intervalIntegral.integral_add (hGx_int_x y hy') ((hGy_int_x y hy').const_mul I),
      hGx_zero y hy', zero_add, intervalIntegral.integral_const_mul]
  have houter_rew :
      ∫ y in y₁..y₂, ∫ x in A..B, dbarAlmostAnalyticExt f χ q x y * F (z x y) =
        I * ∫ y in y₁..y₂, ∫ x in A..B, Gy x y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy' ↦
      hinner_eq y (by simpa [uIcc_of_le hy] using hy')
  rw [houter_rew, intervalIntegral_swap_of_continuousOn hAB hy hGy_cont]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have hx' : x ∈ Icc A B := by simpa [uIcc_of_le hAB] using hx
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy' ↦ hGy_deriv x hx' y (by simpa [uIcc_of_le hy] using hy')) (hGy_int_y x hx')

/-- Real-part version of `helfferSjostrand_holomorphic_rectangle` when `χ y₂ = 0`. -/
private lemma helfferSjostrand_holomorphic_rectangle_re {f χ : ℝ → ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    {A B y₁ y₂ : ℝ} (hAB : A ≤ B) (hy : y₁ ≤ y₂)
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (hA_supp : A ∉ tsupport f) (hB_supp : B ∉ tsupport f) (hχy₂ : χ y₂ = 0)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hrect : ∀ x ∈ Icc A B, ∀ y ∈ Icc y₁ y₂, (x : ℂ) + (y : ℂ) * I ∈ U)
    (q : ℕ) :
    ∫ y in y₁..y₂, ∫ x in A..B,
        (dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re =
      ∫ x in A..B,
        (-I * almostAnalyticExt f χ q x y₁ * F ((x : ℂ) + (y₁ : ℂ) * I)).re := by
  have hrect_eq := helfferSjostrand_holomorphic_rectangle hAB hy hf hχ hA_supp hB_supp
    hU hF hrect q
  have hcont_f : ∀ k : ℕ, Continuous (iteratedDeriv k f) := fun k ↦
    hf.continuous_iteratedDeriv k (by simp)
  have hdbar_cont := continuous_dbarAlmostAnalyticExt hf hχ q
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Icc A B ×ˢ Icc y₁ y₂) :=
    hF.continuousOn.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
      fun p hp ↦ hrect p.1 hp.1 p.2 hp.2
  have hprod_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f χ q p.1 p.2 * F ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Icc A B ×ˢ Icc y₁ y₂) := hdbar_cont.continuousOn.mul hF_cont
  have hre_in : ∀ y ∈ Icc y₁ y₂,
      ∫ x in A..B, (dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re =
        (∫ x in A..B, dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re := by
    intro y hy'
    have hint : IntervalIntegrable
        (fun x ↦ dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)) volume A B :=
      (hprod_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨by simpa [uIcc_of_le hAB] using hx, hy'⟩).intervalIntegrable
    exact Complex.reCLM.intervalIntegral_comp_comm hint
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f χ q p.2 p.1 * F ((p.2 : ℂ) + (p.1 : ℂ) * I))
      ((volume.restrict (Ioc y₁ y₂)).prod (volume.restrict (Ioc A B))) := by
    have hsub : Ioc y₁ y₂ ×ˢ Ioc A B ⊆ Icc y₁ y₂ ×ˢ Icc A B :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hcont_sw : ContinuousOn
        (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f χ q p.2 p.1 * F ((p.2 : ℂ) + (p.1 : ℂ) * I))
        (Icc y₁ y₂ ×ˢ Icc A B) :=
      hprod_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    rw [Measure.prod_restrict]
    exact (hcont_sw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have houter_int : IntervalIntegrable
      (fun y ↦ ∫ x in A..B, dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I))
      volume y₁ y₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    simp_rw [intervalIntegral.integral_of_le hAB]
    exact hint_prod.integral_prod_left
  have hlhs : ∫ y in y₁..y₂, ∫ x in A..B,
        (dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re =
      (∫ y in y₁..y₂, ∫ x in A..B,
        dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re := by
    calc ∫ y in y₁..y₂, ∫ x in A..B,
            (dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re
        = ∫ y in y₁..y₂, (∫ x in A..B,
            dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re :=
          intervalIntegral.integral_congr fun y hy' ↦ hre_in y (by simpa [uIcc_of_le hy] using hy')
      _ = (∫ y in y₁..y₂, ∫ x in A..B,
            dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re :=
          Complex.reCLM.intervalIntegral_comp_comm houter_int
  rw [hlhs, hrect_eq]
  have htop_zero : ∀ x : ℝ, almostAnalyticExt f χ q x y₂ = 0 := fun x ↦ by
    simp [almostAnalyticExt_def, hχy₂]
  have hrhs_int : IntervalIntegrable
      (fun x ↦ -I * almostAnalyticExt f χ q x y₁ * F ((x : ℂ) + (y₁ : ℂ) * I)) volume A B := by
    have hftilde_cont : Continuous (fun x : ℝ ↦ almostAnalyticExt f χ q x y₁) :=
      continuous_const.mul (continuous_finsetSum _ fun k _ ↦
        ((Complex.continuous_ofReal.comp (hcont_f k)).mul continuous_const).div_const _)
    have hF1_cont : ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + (y₁ : ℂ) * I)) (Icc A B) :=
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, left_mem_Icc.mpr hy⟩
    exact ((continuousOn_const.mul hftilde_cont.continuousOn).mul
      hF1_cont).intervalIntegrable_of_Icc hAB
  have hrhs_rew : I * ∫ x in A..B,
        (almostAnalyticExt f χ q x y₂ * F ((x : ℂ) + (y₂ : ℂ) * I) -
          almostAnalyticExt f χ q x y₁ * F ((x : ℂ) + (y₁ : ℂ) * I)) =
      ∫ x in A..B, -I * almostAnalyticExt f χ q x y₁ * F ((x : ℂ) + (y₁ : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [htop_zero x]; ring
  rw [hrhs_rew]
  exact (Complex.reCLM.intervalIntegral_comp_comm hrhs_int).symm

/-- **Holomorphic vanishing**: if `F : ℂ → ℂ` is holomorphic on an open neighborhood of
`[A, B] × [0, η₀]` and real-valued on `[A, B]`, then the real part of the Helffer–Sjöstrand
integral against `F` is identically `0`. -/
theorem helfferSjostrand_holomorphic_vanish {f χ : ℝ → ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    {A B η₀ : ℝ} (hAB : A ≤ B) (hη₀ : 0 < η₀)
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (hA_supp : A ∉ tsupport f) (hB_supp : B ∉ tsupport f)
    (hχ0 : χ 0 = 1) (hχη₀ : χ η₀ = 0)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hrect : ∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) η₀, (x : ℂ) + (y : ℂ) * I ∈ U)
    (hF_real : ∀ x ∈ Icc A B, (F (x : ℂ)).im = 0)
    (q : ℕ) :
    ∫ y in (0 : ℝ)..η₀, ∫ x in A..B,
        (dbarAlmostAnalyticExt f χ q x y * F ((x : ℂ) + (y : ℂ) * I)).re = 0 := by
  rw [helfferSjostrand_holomorphic_rectangle_re hAB hη₀.le hf hχ hA_supp hB_supp hχη₀
    hU hF hrect q]
  refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
  have hx' : x ∈ Icc A B := by simpa [uIcc_of_le hAB] using hx
  simp only [almostAnalyticExt_zero_y, hχ0, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
    zero_mul, add_zero]
  rw [mul_assoc, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, hF_real x hx']
  ring

end RectangleFTC

/-! ### Helffer–Sjöstrand resolvent recovery and spectral expectation formula -/

section ResolventRecovery

/-- Elementary Poisson-type remainder estimate: for `A ≤ B`, `lam : ℝ`, `0 < ε`,
`∫ x in A..B, ε / ‖(lam : ℂ) - (↑x + ↑ε * I)‖ ≤ (B - A + 2) * √ε`. -/
private lemma integral_eps_div_norm_sub_le {A B lam ε : ℝ} (hAB : A ≤ B) (hε : 0 < ε) :
    ∫ x in A..B, ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ ≤ (B - A + 2) * √ε := by
  have hcont : Continuous (fun x : ℝ ↦ ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖) :=
    continuous_const.div
      (continuous_norm.comp (continuous_const.sub
        ((Complex.continuous_ofReal).add continuous_const)))
      fun x ↦ norm_ne_zero_iff.mpr fun h ↦ by
        have := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub, zero_add,
          Complex.zero_im, neg_eq_zero] at this
        exact hε.ne' this
  let S : Set ℝ := Icc (lam - √ε) (lam + √ε)
  have hpt : ∀ x : ℝ, ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ ≤
      √ε + S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    have him : ε ≤ ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ := by
      have h1 : ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)).im = -ε := by simp
      have h2 := Complex.abs_im_le_norm ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))
      rw [h1, abs_neg, abs_of_pos hε] at h2
      exact h2
    have hre : |lam - x| ≤ ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ := by
      have h1 : ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)).re = lam - x := by simp
      have h2 := Complex.abs_re_le_norm ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))
      rw [h1] at h2
      exact h2
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hle1 : ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ ≤ 1 :=
        (div_le_one (hε.trans_le him)).mpr him
      linarith [Real.sqrt_nonneg ε]
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hgt : √ε < |lam - x| := by
        rw [lt_abs]
        by_contra hnot
        push Not at hnot
        exact hx ⟨by linarith, by linarith⟩
      calc ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖
          ≤ ε / √ε := div_le_div_of_nonneg_left hε.le (Real.sqrt_pos.mpr hε)
            (hgt.le.trans hre)
        _ = √ε := Real.div_sqrt
  have hint_ind : IntegrableOn (S.indicator (fun _ ↦ (1 : ℝ))) (Ioc A B) volume := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc A B) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    exact h1.indicator measurableSet_Icc
  rw [intervalIntegral.integral_of_le hAB]
  calc ∫ x in Ioc A B, ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖
      ≤ ∫ x in Ioc A B, (√ε + S.indicator (fun _ ↦ (1 : ℝ)) x) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add hint_ind) (.of_forall hpt)
    _ = (∫ _ in Ioc A B, √ε) + ∫ x in Ioc A B, S.indicator (fun _ ↦ (1 : ℝ)) x :=
        integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_ind
    _ ≤ (B - A) * √ε + 2 * √ε := by
        have h1 : ∫ _ in Ioc A B, √ε = (B - A) * √ε := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hAB]
        have h2 : ∫ x in Ioc A B, S.indicator (fun _ ↦ (1 : ℝ)) x ≤ 2 * √ε := by
          calc ∫ x in Ioc A B, S.indicator (fun _ ↦ (1 : ℝ)) x
              ≤ ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x :=
                setIntegral_le_integral
                  ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
                    measurableSet_Icc)
                  (.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
            _ = ∫ _ in S, (1 : ℝ) := integral_indicator measurableSet_Icc
            _ = volume.real S := by rw [setIntegral_const, smul_eq_mul, mul_one]
            _ = 2 * √ε := by
                have hle : lam - √ε ≤ lam + √ε := by linarith [Real.sqrt_nonneg ε]
                rw [Real.volume_real_Icc_of_le hle]; ring
        linarith
    _ = (B - A + 2) * √ε := by ring

/-- Exact arctangent integral of the Poisson kernel on `[A, B]`. -/
private lemma integral_poisson_eq_arctan_sub {A B lam ε : ℝ} (hε : 0 < ε) :
    ∫ x in A..B, ε / ((lam - x) ^ 2 + ε ^ 2) =
      Real.arctan ((B - lam) / ε) - Real.arctan ((A - lam) / ε) := by
  have hderiv : ∀ x ∈ uIcc A B,
      HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - lam) / ε)) (ε / ((lam - x) ^ 2 + ε ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - lam) / ε) ε⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const lam).div_const ε
    have h2 := h1.arctan
    convert h2 using 1
    field_simp [hε.ne']
    ring
  have hcont : Continuous (fun x : ℝ ↦ ε / ((lam - x) ^ 2 + ε ^ 2)) :=
    continuous_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
      fun x ↦ by positivity
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)

/-- **Helffer–Sjöstrand resolvent recovery**: for any `1 ≤ q`, smooth plateau `f` supported in
`(A, B)`, smooth vertical cutoff `χ` with `χ = 1` on `[-η₀/2, η₀/2]` and `χ η₀ = 0`, and EVERY
real `lam : ℝ`,
`π⁻¹ * ∫ y in 0..η₀, ∫ x in A..B, Re(dbarAlmostAnalyticExt f χ q x y * (lam - (x + i y))⁻¹)`
equals `f lam`. -/
theorem helfferSjostrand_resolvent_eq {f χ : ℝ → ℝ} {A B η₀ : ℝ}
    (hAB : A ≤ B) (hη₀ : 0 < η₀)
    (hf : ContDiff ℝ ∞ f) (hf_supp : tsupport f ⊆ Ioo A B)
    (hχ : ContDiff ℝ ∞ χ) (hχ_one : ∀ y ∈ Icc (-(η₀ / 2)) (η₀ / 2), χ y = 1)
    (hχη₀ : χ η₀ = 0)
    {q : ℕ} (hq : 1 ≤ q) (lam : ℝ) :
    Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in A..B,
        (dbarAlmostAnalyticExt f χ q x y * ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re = f lam := by
  have hA_supp : A ∉ tsupport f := fun h ↦ (hf_supp h).1.ne rfl
  have hB_supp : B ∉ tsupport f := fun h ↦ (hf_supp h).2.ne rfl
  obtain ⟨C₁, C₂, hC₁, hC₂, hdbar_small, hdbar_all⟩ :=
    norm_dbarAlmostAnalyticExt_le hAB hη₀ hf hχ hχ_one q
  let H : ℝ → ℝ := fun y ↦ ∫ x in A..B,
    (dbarAlmostAnalyticExt f χ q x y * ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re
  have hH_bdd : ∀ y ∈ Ioc (0 : ℝ) η₀, |H y| ≤
      (B - A) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2)) := by
    intro y hy
    have hnorm_in : ∀ x ∈ uIoc A B,
        ‖(dbarAlmostAnalyticExt f χ q x y * ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re‖ ≤
          max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2)) := fun x hx ↦ by
      have hx' : x ∈ Icc A B := by simpa [uIcc_of_le hAB] using uIoc_subset_uIcc hx
      have him : y ≤ ‖(lam : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ := by
        have h1 : ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I)).im = -y := by simp
        have h2 := Complex.abs_im_le_norm ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))
        rw [h1, abs_neg, abs_of_pos hy.1] at h2; exact h2
      have hinv : ‖((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹‖ ≤ y⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ hy.1 him
      have hbase : ‖(dbarAlmostAnalyticExt f χ q x y *
          ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re‖ ≤
          ‖dbarAlmostAnalyticExt f χ q x y‖ * y⁻¹ :=
        (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left hinv (norm_nonneg _)))
      by_cases hy2 : y ≤ η₀ / 2
      · refine hbase.trans ((mul_le_mul_of_nonneg_right
            (hdbar_small x hx' y ⟨hy.1.le, hy2⟩) (inv_nonneg.mpr hy.1.le)).trans ?_)
        have hpow : y ^ q * y⁻¹ = y ^ (q - 1) := by
          cases q with
          | zero => omega
          | succ m => simp [pow_succ, mul_assoc, mul_inv_cancel₀ hy.1.ne']
        rw [mul_assoc, hpow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy2 (q - 1)) hC₁).trans
          (le_max_left _ _)
      · push Not at hy2
        refine hbase.trans ((mul_le_mul_of_nonneg_right
            (hdbar_all x hx' y ⟨hy.1.le, hy.2⟩) (inv_nonneg.mpr hy.1.le)).trans ?_)
        rw [← div_eq_mul_inv]
        exact (div_le_div_of_nonneg_left hC₂ (half_pos hη₀) hy2.le).trans (le_max_right _ _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_in
    simpa [H, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hAB), mul_comm] using h1
  set M_H := (B - A) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2))
  have hM_H_nn : 0 ≤ M_H :=
    mul_nonneg (sub_nonneg.mpr hAB) (le_trans (by positivity) (le_max_left _ _))
  -- Establish `H` is integrable on `[0, η₀]` and `∫ y in ε..η₀, H y → ∫ y in 0..η₀, H y`:
  have hH_cont : ContinuousOn H (Ioc (0 : ℝ) η₀) := by
    intro y hy
    have hdbar_cont := continuous_dbarAlmostAnalyticExt hf hχ q
    rw [ContinuousWithinAt]
    simp_rw [H, intervalIntegral.integral_of_le hAB]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C₂ * (y / 2)⁻¹) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with y' hy'
      have hres_cont : ContinuousOn
          (fun x : ℝ ↦ ((lam : ℂ) - ((x : ℂ) + (y' : ℂ) * I))⁻¹) (Ioc A B) :=
        ContinuousOn.inv₀
          (continuousOn_const.sub ((Complex.continuous_ofReal.continuousOn).add continuousOn_const))
          fun x _ h ↦ by
            have := congrArg Complex.im h
            simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub, zero_add,
              Complex.zero_im, neg_eq_zero] at this
            exact hy'.1.ne' this
      exact (Complex.continuous_re.continuousOn.comp
        ((hdbar_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.mul hres_cont)
        (Set.mapsTo_univ _ _)).aestronglyMeasurable measurableSet_Ioc
    · have hmem : Ioc (y / 2) η₀ ∈ 𝓝[Ioc (0 : ℝ) η₀] y :=
        Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ioc (0 : ℝ) η₀) (Ioi_mem_nhds (half_lt_self hy.1)))
          fun t ht ↦ ⟨ht.2, ht.1.2⟩
      filter_upwards [hmem] with y' hy'
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
      have him : y' ≤ ‖(lam : ℂ) - ((x : ℂ) + (y' : ℂ) * I)‖ := by
        have h1 : ((lam : ℂ) - ((x : ℂ) + (y' : ℂ) * I)).im = -y' := by simp
        have h2 := Complex.abs_im_le_norm ((lam : ℂ) - ((x : ℂ) + (y' : ℂ) * I))
        rw [h1, abs_neg, abs_of_pos ((half_pos hy.1).trans hy'.1)] at h2; exact h2
      have hinv : ‖((lam : ℂ) - ((x : ℂ) + (y' : ℂ) * I))⁻¹‖ ≤ (y / 2)⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ (half_pos hy.1) (hy'.1.le.trans him)
      exact (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans
        (mul_le_mul (hdbar_all x (Ioc_subset_Icc_self hx) y' ⟨((half_pos hy.1).trans hy'.1).le,
          hy'.2⟩) hinv (norm_nonneg _) hC₂))
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun x _ ↦ ?_
      have hne : (lam : ℂ) - ((x : ℂ) + (y : ℂ) * I) ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub, zero_add,
          Complex.zero_im, neg_eq_zero] at this
        exact hy.1.ne' this
      have hcont_y : ContinuousAt
          (fun y' : ℝ ↦ (dbarAlmostAnalyticExt f χ q x y' *
            ((lam : ℂ) - ((x : ℂ) + (y' : ℂ) * I))⁻¹).re) y :=
        Complex.continuous_re.continuousAt.comp
          ((hdbar_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.mul
            (((continuousAt_const.sub (continuousAt_const.add
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).inv₀ hne)))
      exact hcont_y.tendsto.mono_left nhdsWithin_le_nhds
  have hH_int : IntervalIntegrable H volume 0 η₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη₀.le]
    exact Integrable.of_bound (hH_cont.aestronglyMeasurable measurableSet_Ioc) M_H
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ by
        simpa [Real.norm_eq_abs] using hH_bdd y hy)
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ y in ε..η₀, H y) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..η₀, H y)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (min η₀ (δ / (M_H + 1))) :=
      Ioo_mem_nhdsGT (lt_min hη₀ (div_pos hδ (by positivity)))
    filter_upwards [hev] with ε hε
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hH_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hη₀.le]; exact ⟨hε.1.le, (hε.2.trans_le (min_le_left _ _)).le⟩)))
      (hH_int.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le hη₀.le]; exact ⟨hε.1.le, (hε.2.trans_le (min_le_left _ _)).le⟩)
        right_mem_uIcc))
    rw [Real.dist_eq,
      show (∫ y in ε..η₀, H y) - (∫ y in (0 : ℝ)..η₀, H y) = -(∫ y in (0 : ℝ)..ε, H y)
        from by linarith, abs_neg]
    have hbd_eps : |∫ y in (0 : ℝ)..ε, H y| ≤ ε * M_H := by
      rw [intervalIntegral.integral_of_le hε.1.le]
      have h1 : ‖∫ y in Ioc (0 : ℝ) ε, H y‖ ≤ ∫ _ in Ioc (0 : ℝ) ε, M_H :=
        norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ by
            simpa [Real.norm_eq_abs] using
              hH_bdd y ⟨hy.1, hy.2.trans (hε.2.trans_le (min_le_left _ _)).le⟩)
      rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hε.1.le,
        sub_zero] at h1
      exact h1
    have hlt : ε * M_H < δ := by
      have hε2 : ε < δ / (M_H + 1) := hε.2.trans_le (min_le_right _ _)
      have hpos : 0 < M_H + 1 := by positivity
      calc ε * M_H ≤ ε * (M_H + 1) := by nlinarith [hε.1]
        _ < δ / (M_H + 1) * (M_H + 1) := by gcongr
        _ = δ := div_mul_cancel₀ δ hpos.ne'
    exact hbd_eps.trans_lt hlt
  -- Compute the RHS limit as `ε ↓ 0` using `helfferSjostrand_holomorphic_rectangle_re`:
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ ∫ y in ε..η₀, H y) (𝓝[>] 0) (𝓝 (Real.pi * f lam)) := by
    have hcont_f : ∀ k : ℕ, Continuous (iteratedDeriv k f) := fun k ↦
      hf.continuous_iteratedDeriv k (by simp)
    -- Global Lipschitz constant for `f` (since `tsupport f ⊆ Ioo A B` is compact):
    obtain ⟨L_raw, hL_raw⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
      (hcont_f 1).continuousOn
    set L : ℝ := max L_raw 0
    have hL_nn : 0 ≤ L := le_max_right _ _
    have hf_lip : ∀ x : ℝ, |f x - f lam| ≤ L * |x - lam| := fun x ↦ by
      have hderiv_bd : ∀ t : ℝ, ‖deriv f t‖ ≤ L := fun t ↦ by
        by_cases ht : t ∈ Icc A B
        · have h1 : iteratedDeriv 1 f t = deriv f t := congrFun iteratedDeriv_one t
          rw [← h1]
          exact (hL_raw t ht).trans (le_max_left _ _)
        · have hnot : t ∉ tsupport f := fun h ↦ ht ⟨(hf_supp h).1.le, (hf_supp h).2.le⟩
          have h0 : deriv f t = 0 := by
            rw [← iteratedDeriv_one]
            exact iteratedDeriv_eq_zero_of_notMem_tsupport hnot 1
          rw [h0, norm_zero]; exact hL_nn
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hf.differentiable (by simp) t))
        (fun t _ ↦ hderiv_bd t) convex_univ (mem_univ lam) (mem_univ x)
      simpa [Real.norm_eq_abs] using hmv
    -- Uniform `O(ε)` bound on `almostAnalyticExt f χ q x ε - f x` for `ε ∈ (0, η₀/2)`:
    have hrem_bd : ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ x ∈ Icc A B, ∀ ε ∈ Ioo (0 : ℝ) (η₀ / 2),
        ‖almostAnalyticExt f χ q x ε - (f x : ℂ)‖ ≤ C_rem * ε := by
      have hM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc A B, |iteratedDeriv k f x| ≤ M := fun k ↦ by
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
          (hcont_f k).continuousOn
        exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
      choose M hM_nn hM_le using hM
      refine ⟨∑ k ∈ Finset.range q, M (k + 1) * (η₀ / 2) ^ k / (Nat.factorial (k + 1) : ℝ),
        Finset.sum_nonneg fun k _ ↦ by have := hM_nn (k + 1); positivity, fun x hx ε hε ↦ ?_⟩
      have hχε : χ ε = 1 := hχ_one ε ⟨by linarith [hε.1], hε.2.le⟩
      rw [almostAnalyticExt_def, hχε, Complex.ofReal_one, one_mul, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
        add_sub_cancel_right]
      calc ‖∑ k ∈ Finset.range q, ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((ε : ℂ) * I) ^ (k + 1) /
              (Nat.factorial (k + 1) : ℂ)‖
          ≤ ∑ k ∈ Finset.range q, ‖((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((ε : ℂ) * I) ^ (k + 1) /
              (Nat.factorial (k + 1) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range q,
              (M (k + 1) * (η₀ / 2) ^ k / (Nat.factorial (k + 1) : ℝ)) * ε := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
              Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_eq_abs,
              Real.norm_of_nonneg hε.1.le, pow_succ]
            have h1 : |iteratedDeriv (k + 1) f x| ≤ M (k + 1) := hM_le (k + 1) x hx
            have h2 : ε ^ k ≤ (η₀ / 2) ^ k := pow_le_pow_left₀ hε.1.le hε.2.le k
            have hMpos := hM_nn (k + 1)
            have hεpos := hε.1
            calc |iteratedDeriv (k + 1) f x| * (ε ^ k * ε) / (Nat.factorial (k + 1) : ℝ)
                ≤ M (k + 1) * ((η₀ / 2) ^ k * ε) / (Nat.factorial (k + 1) : ℝ) := by gcongr
              _ = M (k + 1) * (η₀ / 2) ^ k / (Nat.factorial (k + 1) : ℝ) * ε := by ring
        _ = (∑ k ∈ Finset.range q, M (k + 1) * (η₀ / 2) ^ k / (Nat.factorial (k + 1) : ℝ)) * ε := by
            rw [Finset.sum_mul]
    obtain ⟨C_rem, hC_rem, hrem_le⟩ := hrem_bd
    -- Compare `∫ y in ε..η₀, H y` with `f lam * ∫ x in A..B, ε / ((lam - x)^2 + ε^2)`:
    have hmain_lim : Tendsto (fun ε : ℝ ↦ f lam * (Real.arctan ((B - lam) / ε) -
        Real.arctan ((A - lam) / ε))) (𝓝[>] 0) (𝓝 (Real.pi * f lam)) := by
      by_cases hlam : lam ∈ Ioo A B
      · have hB : Tendsto (fun ε : ℝ ↦ Real.arctan ((B - lam) / ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
          (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
            (Tendsto.const_mul_atTop (sub_pos.mpr hlam.2) tendsto_inv_nhdsGT_zero
              |>.congr fun ε ↦ (div_eq_mul_inv (B - lam) ε).symm)
        have hA : Tendsto (fun ε : ℝ ↦ Real.arctan ((A - lam) / ε)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) :=
          (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
            (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hlam.1) tendsto_inv_nhdsGT_zero
              |>.congr fun ε ↦ (div_eq_mul_inv (A - lam) ε).symm)
        have hsub := hB.sub hA
        have hpi : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
        rw [hpi] at hsub
        simpa [mul_comm] using hsub.const_mul (f lam)
      · have hf0 : f lam = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hlam (hf_supp h)
        simp [hf0]
    have hdiff_lim : Tendsto (fun ε : ℝ ↦ (∫ y in ε..η₀, H y) -
        f lam * (Real.arctan ((B - lam) / ε) - Real.arctan ((A - lam) / ε))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ε ↦ (L + C_rem) * ((B - A + 2) * √ε)) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (half_pos hη₀)] with ε hε
        have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
        have hF : DifferentiableOn ℂ (fun z : ℂ ↦ ((lam : ℂ) - z)⁻¹) {z : ℂ | 0 < z.im} :=
          fun z hz ↦ ((differentiableAt_const (lam : ℂ)).sub differentiableAt_id).inv
            (fun h ↦ by
              dsimp only [Pi.sub_apply, id_eq] at h
              have := congrArg Complex.im h
              simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im,
                neg_eq_zero] at this
              exact hz.ne' this) |>.differentiableWithinAt
        have hrect_eq := helfferSjostrand_holomorphic_rectangle_re (y₁ := ε) (y₂ := η₀)
          hAB (by linarith [hε.2, hη₀]) hf hχ hA_supp hB_supp hχη₀ hU hF
          (fun x _ y hy ↦ by
            simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
            exact hε.1.trans_le hy.1) q
        rw [show (∫ y in ε..η₀, H y) = ∫ x in A..B,
            (-I * almostAnalyticExt f χ q x ε * ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re from
          hrect_eq]
        rw [← integral_poisson_eq_arctan_sub hε.1, ← intervalIntegral.integral_const_mul]
        have hpois_eq : ∀ x : ℝ, (-I * (f x : ℂ) * ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re =
            f x * (ε / ((lam - x) ^ 2 + ε ^ 2)) := fun x ↦ by
          rw [mul_assoc, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im,
            Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_sub]
          ring
        have hcont1 : Continuous (fun x : ℝ ↦
            (-I * almostAnalyticExt f χ q x ε * ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re) :=
          Complex.continuous_re.comp <|
            (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
              ((Complex.continuous_ofReal.comp (hcont_f k)).mul continuous_const).div_const _))).mul
              ((continuous_const.sub (Complex.continuous_ofReal.add continuous_const)).inv₀
                fun x h ↦ by
                  dsimp only [Pi.sub_apply, Pi.add_apply] at h
                  have := congrArg Complex.im h
                  simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
                    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub, zero_add,
                    Complex.zero_im, neg_eq_zero] at this
                  exact hε.1.ne' this)
        have hcont2 : Continuous (fun x : ℝ ↦ f lam * (ε / ((lam - x) ^ 2 + ε ^ 2))) :=
          continuous_const.mul (continuous_const.div
            (((continuous_const.sub continuous_id).pow 2).add continuous_const)
            fun _ ↦ by have := hε.1; positivity)
        rw [← intervalIntegral.integral_sub
          (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
        have hpt_sub : ∀ x ∈ Icc A B,
            ‖(-I * almostAnalyticExt f χ q x ε * ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re -
              f lam * (ε / ((lam - x) ^ 2 + ε ^ 2))‖ ≤
            (L + C_rem) * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖) := fun x hx ↦ by
          have hε0 : 0 < ε := hε.1
          have hsplit_re :
              (-I * almostAnalyticExt f χ q x ε * ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re -
                f lam * (ε / ((lam - x) ^ 2 + ε ^ 2)) =
              (f x - f lam) * (ε / ((lam - x) ^ 2 + ε ^ 2)) +
                (-I * (almostAnalyticExt f χ q x ε - (f x : ℂ)) *
                  ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re := by
            have hp := hpois_eq x
            rw [show (f x - f lam) * (ε / ((lam - x) ^ 2 + ε ^ 2)) =
              f x * (ε / ((lam - x) ^ 2 + ε ^ 2)) - f lam * (ε / ((lam - x) ^ 2 + ε ^ 2)) by ring,
              ← hp]
            simp only [mul_sub, sub_mul, Complex.sub_re]
            ring
          rw [hsplit_re, Real.norm_eq_abs]
          have hnsq : (lam - x) ^ 2 + ε ^ 2 = ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
              Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_sub]
            ring
          have hden_pos : 0 < ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ := by
            have h1 : ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)).im = -ε := by simp
            have h2 := Complex.abs_im_le_norm ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))
            rw [h1, abs_neg, abs_of_pos hε0] at h2; exact hε0.trans_le h2
          have hre_le : |x - lam| ≤ ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ := by
            have h1 : ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)).re = lam - x := by simp
            have h2 := Complex.abs_re_le_norm ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))
            rw [h1, abs_sub_comm] at h2; exact h2
          have ht1 : |(f x - f lam) * (ε / ((lam - x) ^ 2 + ε ^ 2))| ≤
              L * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖) := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < ε / ((lam - x) ^ 2 + ε ^ 2)), hnsq]
            have hdiv_nn : 0 ≤ ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 := by positivity
            calc |f x - f lam| * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2)
                ≤ (L * |x - lam|) * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right (hf_lip x) hdiv_nn
              _ ≤ (L * ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖) *
                    (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le hL_nn) hdiv_nn
              _ = L * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖) := by
                  field_simp [hden_pos.ne']
          have ht2 : |(-I * (almostAnalyticExt f χ q x ε - (f x : ℂ)) *
                ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re| ≤
              C_rem * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖) := by
            calc |(-I * (almostAnalyticExt f χ q x ε - (f x : ℂ)) *
                    ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re|
                ≤ ‖-I * (almostAnalyticExt f χ q x ε - (f x : ℂ)) *
                    ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹‖ := Complex.abs_re_le_norm _
              _ = ‖almostAnalyticExt f χ q x ε - (f x : ℂ)‖ /
                    ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ := by
                  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv,
                    div_eq_mul_inv]
              _ ≤ (C_rem * ε) / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ := by
                  gcongr; exact hrem_le x hx ε hε
              _ = C_rem * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖) := by ring
          exact (abs_add_le _ _).trans (by linarith)
        have hcont_rhs : Continuous
            (fun x : ℝ ↦ (L + C_rem) * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖)) :=
          continuous_const.mul (continuous_const.div
            (continuous_norm.comp (continuous_const.sub
              (Complex.continuous_ofReal.add continuous_const)))
            fun x ↦ norm_ne_zero_iff.mpr fun h ↦ by
              have := congrArg Complex.im h
              simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
                Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub, zero_add,
                Complex.zero_im, neg_eq_zero] at this
              exact hε.1.ne' this)
        calc ‖∫ x in A..B, ((-I * almostAnalyticExt f χ q x ε *
                ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I))⁻¹).re -
                f lam * (ε / ((lam - x) ^ 2 + ε ^ 2)))‖
            ≤ ∫ x in A..B, (L + C_rem) * (ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖) :=
              intervalIntegral.norm_integral_le_of_norm_le hAB
                (.of_forall fun x hx ↦ hpt_sub x ⟨hx.1.le, hx.2⟩) (hcont_rhs.intervalIntegrable _ _)
          _ = (L + C_rem) * ∫ x in A..B, ε / ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (L + C_rem) * ((B - A + 2) * √ε) :=
              mul_le_mul_of_nonneg_left (integral_eps_div_norm_sub_le hAB hε.1) (by positivity)
      · have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
            nhdsWithin_le_nhds
        simpa using (hsqrt.const_mul (B - A + 2)).const_mul (L + C_rem)
    have hadd := hdiff_lim.add hmain_lim
    simpa [sub_add_cancel] using hadd
  have heq : ∫ y in (0 : ℝ)..η₀, H y = Real.pi * f lam := tendsto_nhds_unique hlim_lhs hlim_rhs
  rw [show (∫ y in (0 : ℝ)..η₀, ∫ x in A..B,
      (dbarAlmostAnalyticExt f χ q x y * ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re) =
      ∫ y in (0 : ℝ)..η₀, H y from rfl, heq, inv_mul_cancel_left₀ Real.pi_ne_zero]

end ResolventRecovery

end ProbabilityTheory
