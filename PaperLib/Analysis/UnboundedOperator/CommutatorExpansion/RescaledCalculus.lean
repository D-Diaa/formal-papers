/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Affinely Rescaled Bounded Borel Functional Calculus

This module constructs the affinely rescaled bounded Borel functional calculus operator
`LinearPMap.rescaledSpectralOp` (`f((X - a) / s)`) associated to an unbounded self-adjoint operator
`X : E →ₗ.[ℂ] E` on a complex Hilbert space `E`, and establishes its algebraic, positivity,
Loewner-order monotonicity, operator-norm, and affine-shift Fréchet differentiation properties.

## Main declarations

* `LinearPMap.rescaledSpectralOp`, `LinearPMap.rescaledSpectralOp_def`,
  `LinearPMap.rescaledSpectralOp_eq_integral`: affinely rescaled bounded Borel functional calculus
  operator `f((X - a) / s)`, totalized to `0` outside bounded measurable symbols and `0 < s`.
* `LinearPMap.inner_rescaledSpectralOp_self`, `LinearPMap.isSelfAdjoint_rescaledSpectralOp`,
  `LinearPMap.isPositive_rescaledSpectralOp`, `LinearPMap.rescaledSpectralOp_nonneg`,
  `LinearPMap.norm_rescaledSpectralOp_le`: diagonal spectral-measure identity, self-adjointness,
  positivity for nonnegative symbols, and operator-norm contractivity.
* `LinearPMap.rescaledSpectralOp_zero`, `LinearPMap.rescaledSpectralOp_const`,
  `LinearPMap.rescaledSpectralOp_add`, `LinearPMap.rescaledSpectralOp_sub`,
  `LinearPMap.rescaledSpectralOp_smul`, `LinearPMap.rescaledSpectralOp_mul`,
  `LinearPMap.rescaledSpectralOp_sq`, `LinearPMap.rescaledSpectralOp_mono`: real-linear
  homomorphism properties and Loewner monotonicity.
* `LinearPMap.hasDerivAt_rescaledSpectralOp_shift`: operator-norm derivative of
  `r ↦ rescaledSpectralOp X hX f (a + c' * r) s` for `C^2` symbols with uniformly bounded `f`,
  `f'`, and `f''`.

## Source correspondence

* W. Hunziker and I. M. Sigal (2000), *Time-dependent scattering theory of $n$-body quantum
  systems*, Rev. Math. Phys. 12(8), 1033–1084, Appendix B.
* E. B. Davies (1995), *Spectral Theory and Differential Operators*, Cambridge Univ. Press, §2.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal

namespace LinearPMap

section RescaledSpectralOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma pvm_integral_smul (P : ProjValMeasure ℝ E) (c : ℂ)
    (g : TauCeti.BoundedBorelFunction ℝ) :
    P.integral (c • g) = c • P.integral g := by
  simp

private def rescaledBorelSymbol {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) (a s : ℝ) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (f ((r - a) / s) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (hf_meas.comp ((measurable_id.sub measurable_const).div_const s)))
    (let ⟨M, hM, hfM⟩ := hf_bdd
     ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM _⟩)

private lemma rescaledBorelSymbol_apply {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) (a s r : ℝ) :
    rescaledBorelSymbol hf_meas hf_bdd a s r = (f ((r - a) / s) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-- Affinely rescaled bounded Borel functional calculus operator `f((X - a) / s)` associated to a
self-adjoint operator `X : E →ₗ.[ℂ] E`, totalized to `0` unless `f` is Borel measurable,
uniformly bounded on `ℝ`, and `0 < s`. -/
def rescaledSpectralOp (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X) (f : ℝ → ℝ) (a s : ℝ) :
    E →L[ℂ] E := by
  classical
  exact if h : Measurable f ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) ∧ 0 < s then
    (X.spectralPVM hX).integral
      (TauCeti.BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (f ((r - a) / s) : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (h.1.comp ((measurable_id.sub measurable_const).div_const s)))
        (let ⟨M, hM, hfM⟩ := h.2.1
         ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM _⟩))
  else 0

theorem rescaledSpectralOp_def (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X) (f : ℝ → ℝ) (a s : ℝ) :
    rescaledSpectralOp X hX f a s = by
      classical
      exact if h : Measurable f ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) ∧ 0 < s then
        (X.spectralPVM hX).integral
          (TauCeti.BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (f ((r - a) / s) : ℂ))
            (Complex.continuous_ofReal.measurable.comp
              (h.1.comp ((measurable_id.sub measurable_const).div_const s)))
            (let ⟨M, hM, hfM⟩ := h.2.1
             ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM _⟩))
      else 0 := by rfl

/-- Spectral-integral representation of `rescaledSpectralOp X hX f a s` when `f` is measurable and
bounded and `0 < s`. -/
theorem rescaledSpectralOp_eq_integral {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) {a s : ℝ} (hs : 0 < s) :
    rescaledSpectralOp X hX f a s =
      (X.spectralPVM hX).integral
        (TauCeti.BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (f ((r - a) / s) : ℂ))
          (Complex.continuous_ofReal.measurable.comp
            (hf_meas.comp ((measurable_id.sub measurable_const).div_const s)))
          (let ⟨M, hM, hfM⟩ := hf_bdd
           ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM _⟩)) := by
  classical
  rw [rescaledSpectralOp_def]
  split_ifs with h
  · congr 1
  · exact False.elim (h ⟨hf_meas, hf_bdd, hs⟩)

private lemma rescaledSpectralOp_eq_symbol {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) {a s : ℝ} (hs : 0 < s) :
    rescaledSpectralOp X hX f a s =
      (X.spectralPVM hX).integral (rescaledBorelSymbol hf_meas hf_bdd a s) :=
  rescaledSpectralOp_eq_integral hX hf_meas hf_bdd hs

/-- Quadratic-form identity for `rescaledSpectralOp` against the diagonal spectral measure. -/
theorem inner_rescaledSpectralOp_self {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) {a s : ℝ} (hs : 0 < s) (u : E) :
    ⟪u, rescaledSpectralOp X hX f a s u⟫_ℂ =
      ∫ r : ℝ, ((f ((r - a) / s) : ℝ) : ℂ) ∂((X.spectralPVM hX).diag u) := by
  rw [rescaledSpectralOp_eq_symbol hX hf_meas hf_bdd hs,
    ← (X.spectralPVM hX).integral_diag_eq_inner_integral]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ rescaledBorelSymbol_apply ..)

/-- `rescaledSpectralOp X hX f a s` is unconditionally self-adjoint as a bounded operator. -/
theorem isSelfAdjoint_rescaledSpectralOp (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (f : ℝ → ℝ) (a s : ℝ) :
    IsSelfAdjoint (rescaledSpectralOp X hX f a s) := by
  classical
  rw [rescaledSpectralOp_def]
  split_ifs with h
  · change star ((X.spectralPVM hX).integral _) = (X.spectralPVM hX).integral _
    rw [← map_star]
    congr 1; ext r; simp [TauCeti.BoundedBorelFunction.star_apply]
  · exact IsSelfAdjoint.zero _

/-- Nonnegative symbols `f ≥ 0` yield positive operators `rescaledSpectralOp X hX f a s`. -/
theorem isPositive_rescaledSpectralOp {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f : ℝ → ℝ} (hf_nn : ∀ x : ℝ, 0 ≤ f x) (a s : ℝ) :
    (rescaledSpectralOp X hX f a s).IsPositive := by
  classical
  by_cases h : Measurable f ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) ∧ 0 < s
  · have hsa := isSelfAdjoint_rescaledSpectralOp X hX f a s
    obtain ⟨M, _, hfM⟩ := h.2.1
    have hint_f : ∀ u : E,
        Integrable (fun r : ℝ ↦ ((f ((r - a) / s) : ℝ) : ℂ)) ((X.spectralPVM hX).diag u) :=
      fun u ↦ (integrable_const (M : ℝ)).mono'
        ((Complex.continuous_ofReal.measurable.comp
          (h.1.comp ((measurable_id.sub measurable_const).div_const s))).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hfM _)
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hsa, fun u ↦ ?_⟩
    have hsym : ⟪rescaledSpectralOp X hX f a s u, u⟫_ℂ = ⟪u, rescaledSpectralOp X hX f a s u⟫_ℂ :=
      by rw [← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hsym,
      inner_rescaledSpectralOp_self hX h.1 h.2.1 h.2.2 u, ← integral_re (hint_f u)]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact integral_nonneg fun _ ↦ hf_nn _
  · rw [rescaledSpectralOp_def, dite_eq_right_of_eq_false (eq_false h)]
    exact ContinuousLinearMap.isPositive_zero

/-- Nonnegative symbols yield `0 ≤ rescaledSpectralOp X hX f a s` in the Loewner order. -/
theorem rescaledSpectralOp_nonneg {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f : ℝ → ℝ} (hf_nn : ∀ x : ℝ, 0 ≤ f x) (a s : ℝ) :
    0 ≤ rescaledSpectralOp X hX f a s :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rescaledSpectralOp hX hf_nn a s)

/-- Operator-norm bound `‖rescaledSpectralOp X hX f a s‖ ≤ M` from a pointwise bound `|f x| ≤ M`. -/
theorem norm_rescaledSpectralOp_le {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x : ℝ, |f x| ≤ M) (a s : ℝ) :
    ‖rescaledSpectralOp X hX f a s‖ ≤ M := by
  classical
  by_cases h : Measurable f ∧ (∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x : ℝ, |f x| ≤ M₀) ∧ 0 < s
  · rw [rescaledSpectralOp_eq_symbol hX h.1 h.2.1 h.2.2]
    exact (X.spectralPVM hX).norm_integral_le hM fun r ↦ by
      simpa [rescaledBorelSymbol_apply, Complex.norm_real] using hfM _
  · rw [rescaledSpectralOp_def, dite_eq_right_of_eq_false (eq_false h)]
    simpa using hM

@[simp]
theorem rescaledSpectralOp_zero (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X) (a s : ℝ) :
    rescaledSpectralOp X hX 0 a s = 0 :=
  norm_le_zero_iff.mp (norm_rescaledSpectralOp_le hX le_rfl (fun _ ↦ by simp) a s)

/-- Constant symbols map to scalar multiples of the identity operator for `0 < s`. -/
theorem rescaledSpectralOp_const {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    (c a : ℝ) {s : ℝ} (hs : 0 < s) :
    rescaledSpectralOp X hX (fun _ : ℝ ↦ c) a s = (c : ℂ) • (1 : E →L[ℂ] E) := by
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ _ : ℝ, |c| ≤ M := ⟨|c|, abs_nonneg c, fun _ ↦ le_rfl⟩
  rw [rescaledSpectralOp_eq_symbol hX measurable_const hbdd hs,
    ← _root_.map_one (X.spectralPVM hX).integral, ← pvm_integral_smul]
  congr 1; ext r
  rw [rescaledBorelSymbol_apply, TauCeti.BoundedBorelFunction.smul_apply,
    TauCeti.BoundedBorelFunction.one_apply, mul_one]

/-- Additivity of `rescaledSpectralOp` in the symbol. -/
theorem rescaledSpectralOp_add {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M)
    {a s : ℝ} (hs : 0 < s) :
    rescaledSpectralOp X hX (fun x ↦ f x + g x) a s =
      rescaledSpectralOp X hX f a s + rescaledSpectralOp X hX g a s := by
  obtain ⟨Mf, hMf, hfM⟩ := hf_bdd
  obtain ⟨Mg, hMg, hgM⟩ := hg_bdd
  have hfg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |(f + g) x| ≤ M :=
    ⟨Mf + Mg, add_nonneg hMf hMg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hfM x) (hgM x))⟩
  rw [show (fun x ↦ f x + g x) = f + g from rfl,
    rescaledSpectralOp_eq_symbol hX (hf_meas.add hg_meas) hfg_bdd hs,
    rescaledSpectralOp_eq_symbol hX hf_meas ⟨Mf, hMf, hfM⟩ hs,
    rescaledSpectralOp_eq_symbol hX hg_meas ⟨Mg, hMg, hgM⟩ hs, ← _root_.map_add]
  congr 1; ext r; simp [rescaledBorelSymbol_apply]

/-- Subtraction of symbols in `rescaledSpectralOp`. -/
theorem rescaledSpectralOp_sub {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M)
    {a s : ℝ} (hs : 0 < s) :
    rescaledSpectralOp X hX (fun x ↦ f x - g x) a s =
      rescaledSpectralOp X hX f a s - rescaledSpectralOp X hX g a s := by
  obtain ⟨Mf, hMf, hfM⟩ := hf_bdd
  obtain ⟨Mg, hMg, hgM⟩ := hg_bdd
  have hfg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |(f - g) x| ≤ M :=
    ⟨Mf + Mg, add_nonneg hMf hMg, fun x ↦ (abs_sub _ _).trans (add_le_add (hfM x) (hgM x))⟩
  rw [show (fun x ↦ f x - g x) = f - g from rfl,
    rescaledSpectralOp_eq_symbol hX (hf_meas.sub hg_meas) hfg_bdd hs,
    rescaledSpectralOp_eq_symbol hX hf_meas ⟨Mf, hMf, hfM⟩ hs,
    rescaledSpectralOp_eq_symbol hX hg_meas ⟨Mg, hMg, hgM⟩ hs, ← _root_.map_sub]
  congr 1; ext r; simp [rescaledBorelSymbol_apply]

/-- Real scalar multiplication in `rescaledSpectralOp`. -/
theorem rescaledSpectralOp_smul {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    (c : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) {a s : ℝ} (hs : 0 < s) :
    rescaledSpectralOp X hX (fun x ↦ c * f x) a s =
      (c : ℂ) • rescaledSpectralOp X hX f a s := by
  obtain ⟨Mf, hMf, hfM⟩ := hf_bdd
  have hcf_meas : Measurable (fun x : ℝ ↦ c * f x) := measurable_const.mul hf_meas
  have hcf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |c * f x| ≤ M :=
    ⟨|c| * Mf, mul_nonneg (abs_nonneg c) hMf, fun x ↦
      (abs_mul c (f x)).le.trans (mul_le_mul_of_nonneg_left (hfM x) (abs_nonneg c))⟩
  rw [rescaledSpectralOp_eq_symbol hX hcf_meas hcf_bdd hs,
    rescaledSpectralOp_eq_symbol hX hf_meas ⟨Mf, hMf, hfM⟩ hs, ← pvm_integral_smul]
  congr 1; ext r
  rw [rescaledBorelSymbol_apply, TauCeti.BoundedBorelFunction.smul_apply,
    rescaledBorelSymbol_apply, Complex.ofReal_mul]

/-- Multiplicativity of `rescaledSpectralOp` on products of bounded Borel symbols. -/
theorem rescaledSpectralOp_mul {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M)
    {a s : ℝ} (hs : 0 < s) :
    rescaledSpectralOp X hX (fun x ↦ f x * g x) a s =
      rescaledSpectralOp X hX f a s * rescaledSpectralOp X hX g a s := by
  obtain ⟨Mf, hMf, hfM⟩ := hf_bdd
  obtain ⟨Mg, hMg, hgM⟩ := hg_bdd
  have hfg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |(f * g) x| ≤ M :=
    ⟨Mf * Mg, mul_nonneg hMf hMg, fun x ↦
      (abs_mul (f x) (g x)).le.trans (mul_le_mul (hfM x) (hgM x) (abs_nonneg _) hMf)⟩
  rw [show (fun x ↦ f x * g x) = f * g from rfl,
    rescaledSpectralOp_eq_symbol hX (hf_meas.mul hg_meas) hfg_bdd hs,
    rescaledSpectralOp_eq_symbol hX hf_meas ⟨Mf, hMf, hfM⟩ hs,
    rescaledSpectralOp_eq_symbol hX hg_meas ⟨Mg, hMg, hgM⟩ hs, ← _root_.map_mul]
  congr 1; ext r; simp [rescaledBorelSymbol_apply]

/-- Squaring a bounded Borel symbol squares `rescaledSpectralOp`. -/
theorem rescaledSpectralOp_sq {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    {a s : ℝ} (hs : 0 < s) :
    rescaledSpectralOp X hX (fun x ↦ f x ^ 2) a s = rescaledSpectralOp X hX f a s ^ 2 := by
  simpa only [sq] using rescaledSpectralOp_mul hX hf_meas hf_bdd hf_meas hf_bdd hs

/-- Loewner monotonicity of `rescaledSpectralOp`: pointwise `f ≤ g` implies
`rescaledSpectralOp X hX f a s ≤ rescaledSpectralOp X hX g a s`. -/
theorem rescaledSpectralOp_mono {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M)
    {a s : ℝ} (hs : 0 < s) (hfg : ∀ x : ℝ, f x ≤ g x) :
    rescaledSpectralOp X hX f a s ≤ rescaledSpectralOp X hX g a s := by
  rw [ContinuousLinearMap.le_def, ← rescaledSpectralOp_sub hX hg_meas hg_bdd hf_meas hf_bdd hs]
  exact isPositive_rescaledSpectralOp hX (fun x ↦ sub_nonneg.mpr (hfg x)) a s

private lemma taylor_first_order_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ u : ℝ, |iteratedDeriv 2 f u| ≤ M₂) (x h : ℝ) :
    |f (x + h) - f x - deriv f x * h| ≤ M₂ * |h| ^ 2 := by
  have hdf_diff : Differentiable ℝ (deriv f) :=
    iteratedDeriv_one (f := f) ▸ hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hdf'_le : ∀ u : ℝ, ‖deriv (deriv f) u‖ ≤ M₂ := fun u ↦ by
    have h2 : deriv (deriv f) u = iteratedDeriv 2 f u := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simpa [h2, Real.norm_eq_abs] using hM₂ u
  have hdf_lip : ∀ u : ℝ, ‖deriv f (x + u) - deriv f x‖ ≤ M₂ * |u| := fun u ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun y _ ↦ hdf_diff y) (fun y _ ↦ hdf'_le y) convex_univ (Set.mem_univ x)
      (Set.mem_univ (x + u))
  let φ : ℝ → ℝ := fun u ↦ f (x + u) - f x - deriv f x * u
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (deriv f (x + u) - deriv f x) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ f (x + v)) (deriv f (x + u)) u := by
      simpa only [Function.comp_def, mul_one] using
        ((hf.differentiable (by norm_num) (x + u)).hasDerivAt.comp u
          ((hasDerivAt_id u).const_add x))
    exact (h1.sub_const (f x)).sub (by simpa using (hasDerivAt_id u).const_mul (deriv f x))
  have hφ_on : ∀ u ∈ Set.uIcc 0 h, ‖deriv φ u‖ ≤ M₂ * |h| := fun u hu ↦ by
    rw [(hφ_deriv u).deriv]
    have hu_le : |u| ≤ |h| := by
      rcases le_total 0 h with hh | hh
      · rw [Set.uIcc_of_le hh] at hu; rw [abs_of_nonneg hu.1, abs_of_nonneg hh]; exact hu.2
      · rw [Set.uIcc_of_ge hh] at hu; rw [abs_of_nonpos hu.2, abs_of_nonpos hh]; linarith [hu.1]
    exact (hdf_lip u).trans (mul_le_mul_of_nonneg_left hu_le hM₂_nn)
  simpa [φ, Real.norm_eq_abs, sq, mul_assoc] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hφ_deriv u).differentiableAt) hφ_on (convex_uIcc 0 h)
    Set.left_mem_uIcc Set.right_mem_uIcc

/-- Operator-norm Fréchet/Gateaux derivative of `r ↦ rescaledSpectralOp X hX f (a + c' * r) s` for
`C^2` symbols with bounded `f`, `f'`, and `f''`. -/
theorem hasDerivAt_rescaledSpectralOp_shift {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf'_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv f x| ≤ M)
    (hf''_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ M)
    {s : ℝ} (hs : 0 < s) (a c' t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ rescaledSpectralOp X hX f (a + c' * r) s)
      (((-s⁻¹ * c' : ℝ) : ℂ) • rescaledSpectralOp X hX (deriv f) (a + c' * t) s) t := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hf''_bdd
  have hf_meas : Measurable f := hf.continuous.measurable
  have hf'_meas : Measurable (deriv f) :=
    (iteratedDeriv_one (f := f) ▸ hf.continuous_iteratedDeriv 1 (by norm_num)).measurable
  rw [hasDerivAt_iff_tendsto]
  set C : ℝ := M₂ * (s⁻¹ * |c'|) ^ 2
  have hC_nn : 0 ≤ C := mul_nonneg hM₂_nn (sq_nonneg _)
  have hrem_le : ∀ r : ℝ,
      ‖rescaledSpectralOp X hX f (a + c' * r) s - rescaledSpectralOp X hX f (a + c' * t) s -
          (r - t) • (((-s⁻¹ * c' : ℝ) : ℂ) • rescaledSpectralOp X hX (deriv f) (a + c' * t) s)‖ ≤
        C * |r - t| ^ 2 := fun r ↦ by
    set δ : ℝ := -s⁻¹ * c' * (r - t)
    have hsmul_eq :
        (r - t) • (((-s⁻¹ * c' : ℝ) : ℂ) • rescaledSpectralOp X hX (deriv f) (a + c' * t) s) =
          (δ : ℂ) • rescaledSpectralOp X hX (deriv f) (a + c' * t) s := by
      rw [← Complex.coe_smul, smul_smul]; congr 1; dsimp [δ]; push_cast; ring
    rw [hsmul_eq, ← rescaledSpectralOp_smul hX δ hf'_meas hf'_bdd hs]
    have hδ_meas : Measurable (fun x : ℝ ↦ δ * deriv f x) := measurable_const.mul hf'_meas
    have h1 := rescaledSpectralOp_eq_symbol hX hf_meas hf_bdd hs (a := a + c' * r)
    have h2 := rescaledSpectralOp_eq_symbol hX hf_meas hf_bdd hs (a := a + c' * t)
    have h3 := rescaledSpectralOp_eq_symbol hX hδ_meas
      (let ⟨M, hM, hfM⟩ := hf'_bdd
       ⟨|δ| * M, mul_nonneg (abs_nonneg δ) hM, fun x ↦
         (abs_mul δ _).le.trans (mul_le_mul_of_nonneg_left (hfM x) (abs_nonneg δ))⟩)
      hs (a := a + c' * t)
    rw [h1, h2, h3, ← _root_.map_sub, ← _root_.map_sub]
    refine (X.spectralPVM hX).norm_integral_le (mul_nonneg hC_nn (sq_nonneg _)) fun lam ↦ ?_
    rw [TauCeti.BoundedBorelFunction.sub_apply, TauCeti.BoundedBorelFunction.sub_apply]
    simp only [rescaledBorelSymbol_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have harg : (lam - (a + c' * r)) / s = (lam - (a + c' * t)) / s + δ := by
      dsimp [δ]; field_simp [hs.ne']; ring
    have htay := taylor_first_order_bound hf hM₂_nn hM₂ ((lam - (a + c' * t)) / s) δ
    have hδ_sq : M₂ * |δ| ^ 2 = C * |r - t| ^ 2 := by
      dsimp [C, δ]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs)]; ring
    simpa only [harg, hδ_sq, mul_comm δ] using htay
  have hupper : Tendsto (fun r : ℝ ↦ C * |r - t|) (𝓝 t) (𝓝 0) := by
    simpa using (((continuous_id.sub (continuous_const (y := t))).abs.const_mul C).tendsto t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ by positivity) fun r ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases hrt : |r - t| = 0
  · simp [hrt]
  · exact (mul_le_mul_of_nonneg_left (hrem_le r) (inv_nonneg.mpr (abs_nonneg _))).trans_eq
      (by field_simp [hrt])

end RescaledSpectralOp

end LinearPMap
