/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AutomorphicForm.GL3Newform

import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Meromorphic.Counting.Basic
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# $\mathrm{GL}_3$ Spectral Coordinates, Localized Test Functions, and Zero-Density Estimates

Spectral coordinate transformations between Langlands parameters $\mu \in \mathbb{C}^3$ and
difference coordinates $\nu \in \mathbb{C}^3$, generic-position predicates on the trace-zero
spectral hyperplane $\mathfrak{a}_{\mathbb{C}}^*$, Weyl-symmetrized Gaussian-localized Kuznetsov
test functions with odd-integer pole cancellation and tempered positivity, Rankin--Selberg
archimedean normalizing factors and cuspidal families, critical-strip $L$-function zero counts,
and generic-position Kuznetsov and spectral zero-density estimate predicates.

## Main declarations

- **Spectral coordinates and generic position**:
  `PaperLib.AutomorphicForm.spectralNu`, `PaperLib.AutomorphicForm.spectralMu`,
  `PaperLib.AutomorphicForm.spectralNu_comp_perm`,
  `PaperLib.AutomorphicForm.IsGenericGL3Param`,
  `PaperLib.AutomorphicForm.exists_tempered_isGenericGL3Param`,
  `PaperLib.AutomorphicForm.isAutomorphicSpectrumParam_of_inSpectralPlane_of_re_eq_zero`.
- **Localized Kuznetsov test functions**:
  `PaperLib.AutomorphicForm.localizedGL3TestPoly`,
  `PaperLib.AutomorphicForm.localizedGL3GaussKernel`,
  `PaperLib.AutomorphicForm.localizedGL3Test`,
  with Weyl symmetry, odd-integer pole cancellation, and positivity on tempered parameters.
- **Normalizing factors and cuspidal families**:
  `PaperLib.AutomorphicForm.gl3SpectralNormFactor`,
  `PaperLib.AutomorphicForm.gl3SpectralNormFactor_pos`,
  `PaperLib.AutomorphicForm.GL3MaassCuspFamily`,
  `PaperLib.AutomorphicForm.GL3MaassCuspFamily.normFactorAt`,
  `PaperLib.AutomorphicForm.emptyGL3MaassCuspFamily`.
- **Critical-strip zero counts and spectral estimates**:
  `PaperLib.AutomorphicForm.gl3ZeroRect`, `PaperLib.AutomorphicForm.gl3ZeroCount`,
  `PaperLib.AutomorphicForm.blomerButtcaneError`,
  `PaperLib.AutomorphicForm.HasGenericGL3KuznetsovBound`,
  `PaperLib.AutomorphicForm.HasCenteredGL3ZeroDensity`,
  `PaperLib.AutomorphicForm.HasShiftedGL3ZeroDensity`.

## References

- V. Blomer, *Applications of the Kuznetsov formula on $\mathrm{GL}(3)$*,
  Invent. Math. **194** (2013), no. 3, 673–729. DOI: `10.1007/s00222-013-0454-3`.
- J. Buttcane, *The spectral Kuznetsov formula on $\mathrm{SL}(3)$*,
  Trans. Amer. Math. Soc. **368** (2016), no. 9, 6683–6714. DOI: `10.1090/tran/6833`.
- V. Blomer and J. Buttcane, *On the subconvexity problem for $L$-functions on $\mathrm{GL}(3)$*,
  Ann. Sci. Éc. Norm. Supér. (4) **53** (2020), no. 6, 1441–1500.
  DOI: `10.24033/asens.2451`.
- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge Studies in Advanced Mathematics **99**, Cambridge University Press, 2006.
- H. H. Kim, *Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth of
  $\mathrm{GL}_2$*, with Appendix 2 by H. H. Kim and P. Sarnak,
  J. Amer. Math. Soc. **16** (2003), no. 1, 139–183. DOI: `10.1090/S0894-0347-02-00410-1`.
-/

open AutomorphicForm Complex ComplexConjugate Filter MeasureTheory Set

namespace PaperLib.AutomorphicForm

/-! ### 1. Spectral Coordinates, Generic Position, and Tempered Existence -/

section SpectralCoordinates

/-- Spectral coordinate map $\nu(\mu) = \bigl(\frac{\mu_0 - \mu_1}{3}, \frac{\mu_1 - \mu_2}{3},
\frac{\mu_2 - \mu_0}{3}\bigr)$ associated to a $\mathrm{GL}_3$ Langlands parameter $\mu$. -/
@[expose]
public noncomputable def spectralNu (μ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(μ 0 - μ 1) / 3, (μ 1 - μ 2) / 3, (μ 2 - μ 0) / 3]

/-- Zeroth coordinate of `PaperLib.AutomorphicForm.spectralNu`. -/
@[simp, grind =]
public theorem spectralNu_zero (μ : Fin 3 → ℂ) : spectralNu μ 0 = (μ 0 - μ 1) / 3 := by
  rw [spectralNu]; rfl

/-- First coordinate of `PaperLib.AutomorphicForm.spectralNu`. -/
@[simp, grind =]
public theorem spectralNu_one (μ : Fin 3 → ℂ) : spectralNu μ 1 = (μ 1 - μ 2) / 3 := by
  rw [spectralNu]; rfl

/-- Second coordinate of `PaperLib.AutomorphicForm.spectralNu`. -/
@[simp, grind =]
public theorem spectralNu_two (μ : Fin 3 → ℂ) : spectralNu μ 2 = (μ 2 - μ 0) / 3 := by
  rw [spectralNu]; rfl

/-- The spectral coordinates $\nu(\mu)$ always sum to zero. -/
public theorem spectralNu_sum (μ : Fin 3 → ℂ) :
    spectralNu μ 0 + spectralNu μ 1 + spectralNu μ 2 = 0 := by
  simp only [spectralNu_zero, spectralNu_one, spectralNu_two]
  ring

/-- `PaperLib.AutomorphicForm.spectralNu μ` always lies in `AutomorphicForm.InSpectralPlane`. -/
public theorem inSpectralPlane_spectralNu (μ : Fin 3 → ℂ) : InSpectralPlane (spectralNu μ) :=
  spectralNu_sum μ

private lemma perm_fin3_cases_szd (σ : Equiv.Perm (Fin 3)) :
    (σ = 1) ∨ (σ = Equiv.swap 0 1) ∨ (σ = Equiv.swap 0 2) ∨ (σ = Equiv.swap 1 2) ∨
      (σ = Equiv.swap 0 1 * Equiv.swap 1 2) ∨ (σ = Equiv.swap 1 2 * Equiv.swap 0 1) := by
  decide +revert

/-- Permuting a Langlands parameter $\mu$ by $\sigma \in S_3$ permutes the spectral coordinates
$\nu(\mu)$ up to the sign character of $\sigma$. -/
public theorem spectralNu_comp_perm (μ : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ j : Fin 3,
      spectralNu (μ ∘ σ) j = ((Equiv.Perm.sign σ : ℤ) : ℂ) * spectralNu μ (τ j) := by
  rcases perm_fin3_cases_szd σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, fun j ↦ by simp⟩
  · exact ⟨Equiv.swap 1 2, fun j ↦ by
      fin_cases j <;> simp [Equiv.swap_apply_def] <;> ring⟩
  · exact ⟨Equiv.swap 0 1, fun j ↦ by
      fin_cases j <;> simp [Equiv.swap_apply_def] <;> ring⟩
  · exact ⟨Equiv.swap 0 2, fun j ↦ by
      fin_cases j <;> simp [Equiv.swap_apply_def] <;> ring⟩
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun j ↦ ?_⟩
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
    rw [hs]; fin_cases j <;> simp [Equiv.swap_apply_def]
  · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun j ↦ ?_⟩
    have hs : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by decide
    rw [hs]; fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Inverse spectral coordinate map $\mu(\nu) = (2\nu_0 + \nu_1, \nu_1 - \nu_0,
-\nu_0 - 2\nu_1)$. -/
@[expose]
public def spectralMu (ν : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![2 * ν 0 + ν 1, ν 1 - ν 0, -ν 0 - 2 * ν 1]

/-- Zeroth coordinate of `PaperLib.AutomorphicForm.spectralMu`. -/
@[simp, grind =]
public theorem spectralMu_zero (ν : Fin 3 → ℂ) : spectralMu ν 0 = 2 * ν 0 + ν 1 := by
  rw [spectralMu]; rfl

/-- First coordinate of `PaperLib.AutomorphicForm.spectralMu`. -/
@[simp, grind =]
public theorem spectralMu_one (ν : Fin 3 → ℂ) : spectralMu ν 1 = ν 1 - ν 0 := by
  rw [spectralMu]; rfl

/-- Second coordinate of `PaperLib.AutomorphicForm.spectralMu`. -/
@[simp, grind =]
public theorem spectralMu_two (ν : Fin 3 → ℂ) : spectralMu ν 2 = -ν 0 - 2 * ν 1 := by
  rw [spectralMu]; rfl

/-- `PaperLib.AutomorphicForm.spectralMu ν` always lies in `AutomorphicForm.InSpectralPlane`. -/
public theorem spectralMu_inSpectralPlane (ν : Fin 3 → ℂ) : InSpectralPlane (spectralMu ν) := by
  rw [inSpectralPlane_iff, spectralMu_zero, spectralMu_one, spectralMu_two]
  ring

/-- Left inversion $\mu(\nu(\mu)) = \mu$ on the trace-zero spectral hyperplane. -/
public theorem spectralMu_spectralNu {μ : Fin 3 → ℂ} (hμ : InSpectralPlane μ) :
    spectralMu (spectralNu μ) = μ := by
  rw [inSpectralPlane_iff] at hμ
  ext j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spectralMu_zero,
    spectralMu_one, spectralMu_two, spectralNu_zero, spectralNu_one]
  · linear_combination (-1 / 3 : ℂ) * hμ
  · linear_combination (-1 / 3 : ℂ) * hμ
  · linear_combination (-1 / 3 : ℂ) * hμ

/-- Right inversion $\nu(\mu(\nu)) = \nu$ on the trace-zero spectral hyperplane. -/
public theorem spectralNu_spectralMu {ν : Fin 3 → ℂ} (hν : InSpectralPlane ν) :
    spectralNu (spectralMu ν) = ν := by
  rw [inSpectralPlane_iff] at hν
  ext j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spectralNu_zero,
    spectralNu_one, spectralNu_two, spectralMu_zero, spectralMu_one, spectralMu_two]
  · ring
  · ring
  · linear_combination -hν

/-- Generic-position predicate on the $\mathrm{GL}_3$ spectral plane: $\mu \in \mathfrak{a}^*$ has
Euclidean norm $T > 0$ and all coordinates $\mu_j$ and $\nu(\mu)_j$ have norms in
$[c_1 T, c_2 T]$. -/
public def IsGenericGL3Param (c₁ c₂ T : ℝ) (μ : Fin 3 → ℂ) : Prop :=
  InSpectralPlane μ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < T ∧ spectralNorm μ = T ∧
    ∀ j : Fin 3, c₁ * T ≤ ‖μ j‖ ∧ ‖μ j‖ ≤ c₂ * T ∧
      c₁ * T ≤ ‖spectralNu μ j‖ ∧ ‖spectralNu μ j‖ ≤ c₂ * T

/-- Characterization of `PaperLib.AutomorphicForm.IsGenericGL3Param`. -/
@[grind =]
public theorem isGenericGL3Param_iff (c₁ c₂ T : ℝ) (μ : Fin 3 → ℂ) :
    IsGenericGL3Param c₁ c₂ T μ ↔
      InSpectralPlane μ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < T ∧ spectralNorm μ = T ∧
        ∀ j : Fin 3, c₁ * T ≤ ‖μ j‖ ∧ ‖μ j‖ ≤ c₂ * T ∧
          c₁ * T ≤ ‖spectralNu μ j‖ ∧ ‖spectralNu μ j‖ ≤ c₂ * T :=
  Iff.rfl

/-- Widening the generic-position ratio window $[c_1', c_2'] \subseteq [c_1, c_2]$ preserves
`PaperLib.AutomorphicForm.IsGenericGL3Param`. -/
public theorem isGenericGL3Param_mono {c₁ c₁' c₂' c₂ T : ℝ} {μ : Fin 3 → ℂ} (hc₁ : 0 < c₁)
    (h₁ : c₁ ≤ c₁') (h₂ : c₂' ≤ c₂) (hgen : IsGenericGL3Param c₁' c₂' T μ) :
    IsGenericGL3Param c₁ c₂ T μ := by
  rw [isGenericGL3Param_iff] at hgen ⊢
  rcases hgen with ⟨hplane, _, hc₁₂', hT, hnorm, hbd⟩
  refine ⟨hplane, hc₁, le_trans h₁ (le_trans hc₁₂' h₂), hT, hnorm, fun j ↦ ?_⟩
  obtain ⟨hm1, hm2, hn1, hn2⟩ := hbd j
  exact ⟨le_trans (mul_le_mul_of_nonneg_right h₁ hT.le) hm1,
    le_trans hm2 (mul_le_mul_of_nonneg_right h₂ hT.le),
    le_trans (mul_le_mul_of_nonneg_right h₁ hT.le) hn1,
    le_trans hn2 (mul_le_mul_of_nonneg_right h₂ hT.le)⟩

/-- Scaling a unit generic parameter by $T > 0$ preserves generic position at scale $T$. -/
public theorem isGenericGL3Param_smul {c₁ c₂ T : ℝ} {μ : Fin 3 → ℂ} (hT : 0 < T)
    (hgen : IsGenericGL3Param c₁ c₂ 1 μ) :
    IsGenericGL3Param c₁ c₂ T (fun j ↦ (T : ℂ) * μ j) := by
  rw [isGenericGL3Param_iff] at hgen ⊢
  rcases hgen with ⟨hplane, hc₁, hc₁₂, _, hnorm, hbd⟩
  have hT_norm : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT.le]
  have hnu : ∀ j : Fin 3,
      spectralNu (fun k ↦ (T : ℂ) * μ k) j = (T : ℂ) * spectralNu μ j := fun j ↦ by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spectralNu_zero,
      spectralNu_one, spectralNu_two] <;> ring
  refine ⟨?_, hc₁, hc₁₂, hT, ?_, fun j ↦ ?_⟩
  · rw [inSpectralPlane_iff] at hplane ⊢; linear_combination (T : ℂ) * hplane
  · rw [spectralNorm_def, spectralNormSq_def]
    simp_rw [norm_mul, hT_norm, mul_pow, ← Finset.mul_sum, ← spectralNormSq_def]
    have hsq1 : spectralNormSq μ = 1 := by rw [← spectralNorm_sq μ, hnorm, one_pow]
    rw [hsq1, mul_one, Real.sqrt_sq hT.le]
  · obtain ⟨h1, h2, h3, h4⟩ := hbd j
    rw [mul_one] at h1 h2 h3 h4
    rw [norm_mul, hT_norm, hnu j, norm_mul, hT_norm]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Generic position on the $\mathrm{GL}_3$ spectral plane is invariant under the Weyl group
$S_3$. -/
public theorem isGenericGL3Param_comp_perm {c₁ c₂ T : ℝ} {μ : Fin 3 → ℂ}
    (hgen : IsGenericGL3Param c₁ c₂ T μ) (σ : Equiv.Perm (Fin 3)) :
    IsGenericGL3Param c₁ c₂ T (μ ∘ σ) := by
  rw [isGenericGL3Param_iff] at hgen ⊢
  rcases hgen with ⟨hplane, hc₁, hc₁₂, hT, hnorm, hbd⟩
  obtain ⟨τ, hτ⟩ := spectralNu_comp_perm μ σ
  refine ⟨inSpectralPlane_perm hplane σ, hc₁, hc₁₂, hT, ?_, fun j ↦ ?_⟩
  · rw [← hnorm, spectralNorm_def, spectralNorm_def, spectralNormSq_def, spectralNormSq_def]
    congr 1
    exact Equiv.sum_comp σ (fun k ↦ ‖μ k‖ ^ 2)
  · obtain ⟨hm1, hm2, _⟩ := hbd (σ j)
    obtain ⟨_, _, hn1, hn2⟩ := hbd (τ j)
    have hnu_norm : ‖spectralNu (μ ∘ σ) j‖ = ‖spectralNu μ (τ j)‖ := by
      rw [hτ j, norm_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [Function.comp_apply, hnu_norm]
    exact ⟨hm1, hm2, hn1, hn2⟩

private noncomputable def unitGenericGL3Param : Fin 3 → ℂ :=
  ![((3 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I,
    ((-1 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I,
    ((-2 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I]

private lemma unitGenericGL3Param_re : ∀ j : Fin 3, (unitGenericGL3Param j).re = 0 := by
  intro j; fin_cases j <;> simp [unitGenericGL3Param]

private lemma isGenericGL3Param_unitGenericGL3Param :
    IsGenericGL3Param (1 / (3 * Real.sqrt 14)) (3 / Real.sqrt 14) 1 unitGenericGL3Param := by
  have hs14_pos : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  have hs14_sq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hnorm_ofReal_I : ∀ x : ℝ, ‖(x : ℂ) * Complex.I‖ = |x| := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hm0 : ‖unitGenericGL3Param 0‖ = 3 / Real.sqrt 14 := by
    rw [unitGenericGL3Param, Matrix.cons_val_zero,
      show ((3 : ℝ) / Real.sqrt 14 : ℂ) = (((3 / Real.sqrt 14 : ℝ)) : ℂ) by push_cast; rfl,
      hnorm_ofReal_I, abs_of_pos (by positivity)]
  have hm1 : ‖unitGenericGL3Param 1‖ = 1 / Real.sqrt 14 := by
    rw [unitGenericGL3Param, Matrix.cons_val_one, Matrix.cons_val_zero,
      show ((-1 : ℝ) / Real.sqrt 14 : ℂ) = (((-1 / Real.sqrt 14 : ℝ)) : ℂ) by push_cast; rfl,
      hnorm_ofReal_I, show (-1 : ℝ) / Real.sqrt 14 = -(1 / Real.sqrt 14) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have hm2 : ‖unitGenericGL3Param 2‖ = 2 / Real.sqrt 14 := by
    rw [unitGenericGL3Param, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      show ((-2 : ℝ) / Real.sqrt 14 : ℂ) = (((-2 / Real.sqrt 14 : ℝ)) : ℂ) by push_cast; rfl,
      hnorm_ofReal_I, show (-2 : ℝ) / Real.sqrt 14 = -(2 / Real.sqrt 14) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have hn0 : ‖spectralNu unitGenericGL3Param 0‖ = 4 / (3 * Real.sqrt 14) := by
    rw [spectralNu_zero, unitGenericGL3Param, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, show (((3 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I -
        ((-1 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I) / 3 =
        (((4 / (3 * Real.sqrt 14) : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      hnorm_ofReal_I, abs_of_pos (by positivity)]
  have hn1 : ‖spectralNu unitGenericGL3Param 1‖ = 1 / (3 * Real.sqrt 14) := by
    rw [spectralNu_one, unitGenericGL3Param, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      show (((-1 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I -
        ((-2 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I) / 3 =
        (((1 / (3 * Real.sqrt 14) : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      hnorm_ofReal_I, abs_of_pos (by positivity)]
  have hn2 : ‖spectralNu unitGenericGL3Param 2‖ = 5 / (3 * Real.sqrt 14) := by
    rw [spectralNu_two, unitGenericGL3Param, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, show (((-2 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I -
        ((3 : ℝ) / Real.sqrt 14 : ℂ) * Complex.I) / 3 =
        (((-(5 / (3 * Real.sqrt 14)) : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      hnorm_ofReal_I, abs_neg, abs_of_pos (by positivity)]
  rw [isGenericGL3Param_iff]
  refine ⟨?_, by positivity, ?_, one_pos, ?_, fun j ↦ ?_⟩
  · rw [inSpectralPlane_iff, unitGenericGL3Param]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    push_cast; ring
  · rw [div_le_div_iff₀ (by positivity) hs14_pos]; nlinarith
  · rw [spectralNorm_def, spectralNormSq_def, Fin.sum_univ_three, hm0, hm1, hm2]
    have hsum : (3 / Real.sqrt 14) ^ 2 + (1 / Real.sqrt 14) ^ 2 + (2 / Real.sqrt 14) ^ 2 = 1 := by
      rw [div_pow, div_pow, div_pow, hs14_sq]; norm_num
    rw [hsum, Real.sqrt_one]
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_one, hm0, hm1, hm2,
      hn0, hn1, hn2]
    · refine ⟨?_, le_rfl, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by positivity) hs14_pos]; nlinarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      · rw [div_le_div_iff₀ (by positivity) hs14_pos]; nlinarith
    · refine ⟨?_, ?_, le_rfl, ?_⟩
      · rw [div_le_div_iff₀ (by positivity) hs14_pos]; nlinarith
      · rw [div_le_div_iff₀ hs14_pos hs14_pos]; linarith
      · rw [div_le_div_iff₀ (by positivity) hs14_pos]; nlinarith
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by positivity) hs14_pos]; nlinarith
      · rw [div_le_div_iff₀ hs14_pos hs14_pos]; linarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      · rw [div_le_div_iff₀ (by positivity) hs14_pos]; nlinarith

/-- For every scale $T > 0$, there exist generic constants $c_1, c_2 > 0$ and a purely imaginary
parameter $\mu \in \mathfrak{a}_{\mathbb{C}}^*$ in $(c_1, c_2)$-generic position at scale $T$. -/
public theorem exists_tempered_isGenericGL3Param {T : ℝ} (hT : 0 < T) :
    ∃ (c₁ c₂ : ℝ) (μ : Fin 3 → ℂ),
      IsGenericGL3Param c₁ c₂ T μ ∧ ∀ j : Fin 3, (μ j).re = 0 := by
  refine ⟨1 / (3 * Real.sqrt 14), 3 / Real.sqrt 14, fun j ↦ (T : ℂ) * unitGenericGL3Param j,
    isGenericGL3Param_smul hT isGenericGL3Param_unitGenericGL3Param, fun j ↦ ?_⟩
  simp [Complex.mul_re, unitGenericGL3Param_re j]

/-- Every purely imaginary point in `AutomorphicForm.InSpectralPlane` satisfies
`AutomorphicForm.IsAutomorphicSpectrumParam`. -/
public theorem isAutomorphicSpectrumParam_of_inSpectralPlane_of_re_eq_zero {μ : Fin 3 → ℂ}
    (hμ : InSpectralPlane μ) (hre : ∀ j : Fin 3, (μ j).re = 0) :
    IsAutomorphicSpectrumParam μ := by
  have hstar : ∀ j : Fin 3, -star (μ j) = μ j := fun j ↦ by
    apply Complex.ext <;> simp [hre j]
  rw [isAutomorphicSpectrumParam_iff]
  exact ⟨hμ, by rw [hstar 0, hstar 1, hstar 2],
    fun j ↦ by rw [hre j, abs_zero]; exact theta3_pos.le⟩

end SpectralCoordinates

/-! ### 2. Localized $\mathrm{GL}_3$ Kuznetsov Test Functions -/

section LocalizedTest

/-- Odd-integer pole-cancelling polynomial prefactor $P_A(\mu_0; \mu)$ normalized by
$\|\nu(\mu_0)_j\|^2$. -/
@[expose]
public noncomputable def localizedGL3TestPoly (A : ℝ) (μ₀ μ : Fin 3 → ℂ) : ℂ :=
  ∏ n ∈ Finset.range (⌊max A 0⌋₊ + 1), ∏ j : Fin 3,
    ((spectralNu μ j - ((1 + 2 * (n : ℂ)) / 3)) * (spectralNu μ j + ((1 + 2 * (n : ℂ)) / 3))) /
      ((‖spectralNu μ₀ j‖ ^ 2 : ℝ) : ℂ)

/-- Gaussian spectral kernel $\psi(\mu) = \exp(\mu_0^2 + \mu_1^2 + \mu_2^2)$. -/
@[expose]
public noncomputable def localizedGL3GaussKernel (μ : Fin 3 → ℂ) : ℂ :=
  Complex.exp (∑ j : Fin 3, μ j ^ 2)

/-- Weyl-symmetrized Gaussian-localized $\mathrm{GL}_3$ Kuznetsov test function centered at
$\mu_0$ at width $M$. -/
@[expose]
public noncomputable def localizedGL3Test (A M : ℝ) (μ₀ μ : Fin 3 → ℂ) : ℂ :=
  localizedGL3TestPoly A μ₀ μ ^ 2 *
    (∑ σ : Equiv.Perm (Fin 3),
      localizedGL3GaussKernel (fun j ↦ (μ (σ j) - μ₀ j) / (M : ℂ))) ^ 2

/-- The pole-cancelling prefactor `PaperLib.AutomorphicForm.localizedGL3TestPoly` is invariant
under Weyl permutations of $\mu$. -/
public theorem localizedGL3TestPoly_comp_perm (A : ℝ) (μ₀ μ : Fin 3 → ℂ)
    (σ : Equiv.Perm (Fin 3)) :
    localizedGL3TestPoly A μ₀ (μ ∘ σ) = localizedGL3TestPoly A μ₀ μ := by
  obtain ⟨τ, hτ⟩ := spectralNu_comp_perm μ σ
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  simp only [localizedGL3TestPoly]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  congr 1
  refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans (Equiv.prod_comp τ fun j ↦
    (spectralNu μ j - (1 + 2 * (n : ℂ)) / 3) * (spectralNu μ j + (1 + 2 * (n : ℂ)) / 3))
  rw [hτ j]
  have hid :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * spectralNu μ (τ j) - (1 + 2 * (n : ℂ)) / 3 =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * spectralNu μ (τ j) - (1 + 2 * (n : ℂ)) / 3 := rfl
  calc
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * spectralNu μ (τ j) - (1 + 2 * (n : ℂ)) / 3) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * spectralNu μ (τ j) + (1 + 2 * (n : ℂ)) / 3)
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2 * spectralNu μ (τ j) ^ 2 -
          ((1 + 2 * (n : ℂ)) / 3) ^ 2 := by ring
    _ = (spectralNu μ (τ j) - (1 + 2 * (n : ℂ)) / 3) *
          (spectralNu μ (τ j) + (1 + 2 * (n : ℂ)) / 3) := by rw [hsq, one_mul]; ring

/-- The localized test function `PaperLib.AutomorphicForm.localizedGL3Test` is Weyl-invariant in
$\mu$. -/
public theorem localizedGL3Test_comp_perm (A M : ℝ) (μ₀ μ : Fin 3 → ℂ)
    (σ : Equiv.Perm (Fin 3)) :
    localizedGL3Test A M μ₀ (μ ∘ σ) = localizedGL3Test A M μ₀ μ := by
  simp only [localizedGL3Test, localizedGL3TestPoly_comp_perm]
  congr 2
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ : Equiv.Perm (Fin 3) ↦ localizedGL3GaussKernel (fun j ↦ (μ (τ j) - μ₀ j) / (M : ℂ)))

/-- Odd-integer pole cancellation: `PaperLib.AutomorphicForm.localizedGL3TestPoly` vanishes
whenever $\nu(\mu)_j = \pm (1 + 2n) / 3$ for some $0 \le n \le \lfloor \max(A, 0) \rfloor$. -/
public theorem localizedGL3TestPoly_eq_zero_of_spectralNu_eq (A : ℝ) (μ₀ μ : Fin 3 → ℂ)
    {n : ℕ} (hn : n ≤ ⌊max A 0⌋₊) {j : Fin 3}
    (hν : spectralNu μ j = (1 + 2 * (n : ℂ)) / 3 ∨
      spectralNu μ j = -((1 + 2 * (n : ℂ)) / 3)) :
    localizedGL3TestPoly A μ₀ μ = 0 := by
  rw [localizedGL3TestPoly]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases hν with hpos | hneg
  · simp [hpos]
  · simp [hneg]

/-- Odd-integer pole cancellation for `PaperLib.AutomorphicForm.localizedGL3Test`. -/
public theorem localizedGL3Test_eq_zero_of_spectralNu_eq (A M : ℝ) (μ₀ μ : Fin 3 → ℂ)
    {n : ℕ} (hn : n ≤ ⌊max A 0⌋₊) {j : Fin 3}
    (hν : spectralNu μ j = (1 + 2 * (n : ℂ)) / 3 ∨
      spectralNu μ j = -((1 + 2 * (n : ℂ)) / 3)) :
    localizedGL3Test A M μ₀ μ = 0 := by
  rw [localizedGL3Test, localizedGL3TestPoly_eq_zero_of_spectralNu_eq A μ₀ μ hn hν]
  simp

private lemma sq_eq_neg_im_sq_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    z ^ 2 = ((-(z.im ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [sq, hz]
  · simp [sq, hz]

private lemma localizedGL3TestPoly_eq_ofReal_of_re_eq_zero (A : ℝ) {μ₀ μ : Fin 3 → ℂ}
    (hre : ∀ j : Fin 3, (μ j).re = 0) :
    ∃ r : ℝ, localizedGL3TestPoly A μ₀ μ = (r : ℂ) := by
  have hfac : ∀ n : ℕ, ∀ j : Fin 3,
      ((spectralNu μ j - ((1 + 2 * (n : ℂ)) / 3)) *
          (spectralNu μ j + ((1 + 2 * (n : ℂ)) / 3))) /
        ((‖spectralNu μ₀ j‖ ^ 2 : ℝ) : ℂ) =
        (((-((spectralNu μ j).im ^ 2) - ((1 + 2 * (n : ℝ)) / 3) ^ 2) /
          ‖spectralNu μ₀ j‖ ^ 2 : ℝ) : ℂ) := fun n j ↦ by
    have hnure : (spectralNu μ j).re = 0 := by fin_cases j <;> simp [hre 0, hre 1, hre 2]
    rw [show (spectralNu μ j - (1 + 2 * (n : ℂ)) / 3) * (spectralNu μ j + (1 + 2 * (n : ℂ)) / 3) =
        spectralNu μ j ^ 2 - ((1 + 2 * (n : ℂ)) / 3) ^ 2 by ring,
      sq_eq_neg_im_sq_of_re_eq_zero hnure]
    push_cast; ring
  refine ⟨∏ n ∈ Finset.range (⌊max A 0⌋₊ + 1), ∏ j : Fin 3,
    (-((spectralNu μ j).im ^ 2) - ((1 + 2 * (n : ℝ)) / 3) ^ 2) / ‖spectralNu μ₀ j‖ ^ 2, ?_⟩
  simp only [localizedGL3TestPoly, hfac, ← Complex.ofReal_prod]

private lemma localizedGL3GaussKernel_eq_ofReal_of_re_eq_zero {ν : Fin 3 → ℂ}
    (hre : ∀ j : Fin 3, (ν j).re = 0) :
    localizedGL3GaussKernel ν = (Real.exp (-(∑ j : Fin 3, (ν j).im ^ 2)) : ℂ) := by
  have hsq : ∀ j : Fin 3, ν j ^ 2 = ((-(ν j).im ^ 2 : ℝ) : ℂ) := fun j ↦
    sq_eq_neg_im_sq_of_re_eq_zero (hre j)
  simp only [localizedGL3GaussKernel, hsq, ← Complex.ofReal_sum, Finset.sum_neg_distrib,
    ← Complex.ofReal_exp]

/-- On purely imaginary parameters $\mu_0, \mu$ with nonvanishing $\nu(\mu_0)$ and width $M > 0$,
`PaperLib.AutomorphicForm.localizedGL3Test` is real-valued and nonnegative. -/
public theorem localizedGL3Test_nonneg_of_re_eq_zero {A M : ℝ} (hM : 0 < M) {μ₀ μ : Fin 3 → ℂ}
    (hν₀ : ∀ j : Fin 3, spectralNu μ₀ j ≠ 0) (hre₀ : ∀ j : Fin 3, (μ₀ j).re = 0)
    (hre : ∀ j : Fin 3, (μ j).re = 0) :
    (localizedGL3Test A M μ₀ μ).im = 0 ∧ 0 ≤ (localizedGL3Test A M μ₀ μ).re := by
  have _ := hM
  have _ := hν₀
  obtain ⟨rP, hrP⟩ := localizedGL3TestPoly_eq_ofReal_of_re_eq_zero A (μ₀ := μ₀) hre
  have hker : ∀ σ : Equiv.Perm (Fin 3),
      localizedGL3GaussKernel (fun j ↦ (μ (σ j) - μ₀ j) / (M : ℂ)) =
        (Real.exp (-(∑ j : Fin 3, ((μ (σ j) - μ₀ j) / (M : ℂ)).im ^ 2)) : ℂ) := fun σ ↦ by
    refine localizedGL3GaussKernel_eq_ofReal_of_re_eq_zero fun j ↦ ?_
    have hdiff_re : (μ (σ j) - μ₀ j).re = 0 := by simp [hre (σ j), hre₀ j]
    rw [Complex.div_ofReal_re, hdiff_re, zero_div]
  set rK : ℝ := ∑ σ : Equiv.Perm (Fin 3),
    Real.exp (-(∑ j : Fin 3, ((μ (σ j) - μ₀ j) / (M : ℂ)).im ^ 2))
  have hsumK : (∑ σ : Equiv.Perm (Fin 3),
      localizedGL3GaussKernel (fun j ↦ (μ (σ j) - μ₀ j) / (M : ℂ))) = (rK : ℂ) := by
    simp_rw [hker, ← Complex.ofReal_sum]; rfl
  have hval : localizedGL3Test A M μ₀ μ = ((rP ^ 2 * rK ^ 2 : ℝ) : ℂ) := by
    rw [localizedGL3Test, hrP, hsumK]; push_cast; ring
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩

/-- At a purely imaginary generic parameter $\mu_0$ and width $M > 0$,
`PaperLib.AutomorphicForm.localizedGL3Test` is strictly positive at $\mu = \mu_0$. -/
public theorem localizedGL3Test_pos_at_center {A M c₁ c₂ T : ℝ} (hM : 0 < M) {μ₀ : Fin 3 → ℂ}
    (hgen : IsGenericGL3Param c₁ c₂ T μ₀) (hre₀ : ∀ j : Fin 3, (μ₀ j).re = 0) :
    (localizedGL3Test A M μ₀ μ₀).im = 0 ∧ 0 < (localizedGL3Test A M μ₀ μ₀).re := by
  have _ := hM
  rw [isGenericGL3Param_iff] at hgen
  rcases hgen with ⟨_, hc₁, _, hT, _, hbd⟩
  have hden_pos : ∀ j : Fin 3, 0 < ‖spectralNu μ₀ j‖ ^ 2 := fun j ↦
    sq_pos_of_pos (lt_of_lt_of_le (mul_pos hc₁ hT) (hbd j).2.2.1)
  have hP_ne : localizedGL3TestPoly A μ₀ μ₀ ≠ 0 := by
    rw [localizedGL3TestPoly, Finset.prod_ne_zero_iff]
    intro n _
    rw [Finset.prod_ne_zero_iff]
    intro j _
    refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (hden_pos j).ne')
    have hnure : (spectralNu μ₀ j).re = 0 := by fin_cases j <;> simp [hre₀ 0, hre₀ 1, hre₀ 2]
    rw [show (spectralNu μ₀ j - (1 + 2 * (n : ℂ)) / 3) *
        (spectralNu μ₀ j + (1 + 2 * (n : ℂ)) / 3) =
        spectralNu μ₀ j ^ 2 - ((1 + 2 * (n : ℂ)) / 3) ^ 2 by ring,
      sq_eq_neg_im_sq_of_re_eq_zero hnure]
    have hne : -((spectralNu μ₀ j).im ^ 2) - ((1 + 2 * (n : ℝ)) / 3) ^ 2 < 0 := by
      have hc : (0 : ℝ) < (1 + 2 * (n : ℝ)) / 3 := by positivity
      linarith [sq_nonneg (spectralNu μ₀ j).im, sq_pos_of_pos hc]
    have hcast :
        (((-(spectralNu μ₀ j).im ^ 2 : ℝ) : ℂ) - ((1 + 2 * (n : ℂ)) / 3) ^ 2) =
          (((-((spectralNu μ₀ j).im ^ 2) - ((1 + 2 * (n : ℝ)) / 3) ^ 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hne.ne
  obtain ⟨rP, hrP⟩ := localizedGL3TestPoly_eq_ofReal_of_re_eq_zero A (μ₀ := μ₀) hre₀
  have hrP_ne : rP ≠ 0 := fun h ↦ hP_ne (by rw [hrP, h, Complex.ofReal_zero])
  have hker : ∀ σ : Equiv.Perm (Fin 3),
      localizedGL3GaussKernel (fun j ↦ (μ₀ (σ j) - μ₀ j) / (M : ℂ)) =
        (Real.exp (-(∑ j : Fin 3, ((μ₀ (σ j) - μ₀ j) / (M : ℂ)).im ^ 2)) : ℂ) := fun σ ↦ by
    refine localizedGL3GaussKernel_eq_ofReal_of_re_eq_zero fun j ↦ ?_
    have hdiff_re : (μ₀ (σ j) - μ₀ j).re = 0 := by simp [hre₀ (σ j), hre₀ j]
    rw [Complex.div_ofReal_re, hdiff_re, zero_div]
  set rK : ℝ := ∑ σ : Equiv.Perm (Fin 3),
    Real.exp (-(∑ j : Fin 3, ((μ₀ (σ j) - μ₀ j) / (M : ℂ)).im ^ 2))
  have hrK_pos : 0 < rK :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ _⟩
  have hsumK : (∑ σ : Equiv.Perm (Fin 3),
      localizedGL3GaussKernel (fun j ↦ (μ₀ (σ j) - μ₀ j) / (M : ℂ))) = (rK : ℂ) := by
    simp_rw [hker, ← Complex.ofReal_sum]; rfl
  have hval : localizedGL3Test A M μ₀ μ₀ = ((rP ^ 2 * rK ^ 2 : ℝ) : ℂ) := by
    rw [localizedGL3Test, hrP, hsumK]; push_cast; ring
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_pos (sq_pos_of_ne_zero hrP_ne) (sq_pos_of_pos hrK_pos)⟩

end LocalizedTest

/-! ### 3. Normalizing Factors and $\mathrm{GL}_3$ Hecke--Maass Cuspidal Families -/

section MaassCuspFamily

private lemma cos_spectralNu_prod_pos_of_isAutomorphicSpectrumParam {μ : Fin 3 → ℂ}
    (hμ : IsAutomorphicSpectrumParam μ) :
    0 < (∏ j : Fin 3, Complex.cos (3 * (Real.pi : ℂ) / 2 * spectralNu μ j)).re := by
  by_cases hre : ∀ j : Fin 3, (μ j).re = 0
  · have hfac : ∀ j : Fin 3,
        Complex.cos (3 * (Real.pi : ℂ) / 2 * spectralNu μ j) =
          (Real.cosh (3 * Real.pi / 2 * (spectralNu μ j).im) : ℂ) := fun j ↦ by
      have hnure : (spectralNu μ j).re = 0 := by
        fin_cases j <;> simp [hre 0, hre 1, hre 2]
      have harg : 3 * (Real.pi : ℂ) / 2 * spectralNu μ j =
          ((3 * Real.pi / 2 * (spectralNu μ j).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hnure]
      rw [harg, Complex.cos_mul_I, ← Complex.ofReal_cosh]
    simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
    exact Finset.prod_pos fun _ _ ↦ Real.cosh_pos _
  · push Not at hre
    obtain ⟨i₀, hi₀⟩ := hre
    have huniv3 : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
        ({x, y, z} : Finset (Fin 3)) = Finset.univ := fun x y z hxy hxz hyz ↦ by
      refine Finset.eq_univ_of_card (s := ({x, y, z} : Finset (Fin 3))) ?_
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp
      · simpa using hyz
      · simp [hxy, hxz]
    have hmem : ∀ i : Fin 3, μ i ∈ ({-star (μ 0), -star (μ 1), -star (μ 2)} : Multiset ℂ) := by
      intro i; rw [← hμ.2.1]; fin_cases i
      · exact Multiset.mem_cons_self _ _
      · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
    have hpair : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (μ a).re = 0 ∧ μ b = -star (μ c) := by
      have hi₀_mem := hmem i₀
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi₀_mem
      have hnot_self : ∀ j : Fin 3, μ i₀ = -star (μ j) → i₀ ≠ j := fun j hj hij ↦ by
        subst hij; have hr := congrArg Complex.re hj
        simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hr
        exact hi₀ (by linarith)
      obtain ⟨j₀, hij, heq⟩ : ∃ j₀ : Fin 3, i₀ ≠ j₀ ∧ μ i₀ = -star (μ j₀) := by
        rcases hi₀_mem with h0 | h1 | h2
        · exact ⟨0, hnot_self 0 h0, h0⟩
        · exact ⟨1, hnot_self 1 h1, h1⟩
        · exact ⟨2, hnot_self 2 h2, h2⟩
      obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i₀ ∧ k ≠ j₀ := by
        fin_cases i₀ <;> fin_cases j₀ <;>
          first | exact absurd rfl hij | exact ⟨0, by decide, by decide⟩
                | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
      have hre_sum : (μ i₀).re + (μ j₀).re + (μ k).re = 0 := by
        have hp := congrArg Complex.re hμ.1
        simp only [Complex.add_re, Complex.zero_re] at hp
        have hsum : ∑ idx ∈ ({i₀, j₀, k} : Finset (Fin 3)), (μ idx).re = 0 := by
          rw [huniv3 i₀ j₀ k hij hki.symm hkj.symm, Fin.sum_univ_three]; exact hp
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
        · linarith
        · simpa using hkj.symm
        · simp [hij, hki.symm]
      have hr_ij : (μ i₀).re = -(μ j₀).re := by
        simpa [Complex.star_def] using congrArg Complex.re heq
      exact ⟨k, i₀, j₀, hki, hkj, hij, by linarith, heq⟩
    obtain ⟨a, b, c, hab, hac, hbc, hrea, heqbc⟩ := hpair
    let π : Equiv.Perm (Fin 3) :=
      { toFun := ![a, b, c]
        invFun := fun x ↦ if x = a then 0 else if x = b then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
        right_inv := fun x ↦ by
          have hx : x ∈ ({a, b, c} : Finset (Fin 3)) :=
            huniv3 a b c hab hac hbc ▸ Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc] }
    have hπ0 : μ (π 0) = μ a := rfl; have hπ1 : μ (π 1) = μ b := rfl
    have hπ2 : μ (π 2) = μ c := rfl
    set σ : ℝ := (μ b).re; set t : ℝ := (μ b).im
    have hrec : (μ c).re = -σ := by
      have hr := congrArg Complex.re heqbc
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hr; linarith
    have himc : (μ c).im = t := by
      have hi := congrArg Complex.im heqbc
      simp only [Complex.neg_im, Complex.star_def, Complex.conj_im] at hi; linarith
    have hima : (μ a).im = -2 * t := by
      have hp := congrArg Complex.im (inSpectralPlane_perm hμ.1 π)
      simp only [Function.comp_apply, Complex.add_im, Complex.zero_im, hπ0, hπ1, hπ2] at hp
      dsimp only [t] at himc ⊢; linarith
    have hμa : μ a = ((-2 * t : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [hrea, hima]
    have hμb : μ b = (σ : ℂ) + (t : ℂ) * Complex.I := by apply Complex.ext <;> simp [σ, t]
    have hμc : μ c = ((-σ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hrec, himc]
    let w : ℂ := ((Real.pi / 2 * σ : ℝ) : ℂ) + ((3 * Real.pi / 2 * t : ℝ) : ℂ) * Complex.I
    have hprod_perm :
        ∏ j : Fin 3, Complex.cos (3 * (Real.pi : ℂ) / 2 * spectralNu μ j) =
          ∏ j : Fin 3, Complex.cos (3 * (Real.pi : ℂ) / 2 * spectralNu (μ ∘ π) j) := by
      obtain ⟨τ, hτ⟩ := spectralNu_comp_perm μ π
      refine (Equiv.prod_comp τ
        (fun j ↦ Complex.cos (3 * (Real.pi : ℂ) / 2 * spectralNu μ j))).symm.trans ?_
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hτ j]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
      · rw [hs]; simp
      · rw [hs]; simp [mul_neg, Complex.cos_neg]
    have hprod_eq :
        ∏ j : Fin 3, Complex.cos (3 * (Real.pi : ℂ) / 2 * spectralNu μ j) =
          ((Real.cos (Real.pi * σ) * ‖Complex.cos w‖ ^ 2 : ℝ) : ℂ) := by
      rw [hprod_perm, Fin.prod_univ_three]
      have ha0 : 3 * (Real.pi : ℂ) / 2 * spectralNu (μ ∘ π) 0 = -w := by
        simp only [spectralNu_zero, Function.comp_apply, hπ0, hπ1, hμa, hμb]
        apply Complex.ext <;> simp [w] <;> ring
      have ha1 : 3 * (Real.pi : ℂ) / 2 * spectralNu (μ ∘ π) 1 = ((Real.pi * σ : ℝ) : ℂ) := by
        simp only [spectralNu_one, Function.comp_apply, hπ1, hπ2, hμb, hμc]
        apply Complex.ext
        · simp; ring
        · simp
      have ha2 : 3 * (Real.pi : ℂ) / 2 * spectralNu (μ ∘ π) 2 = -(star w) := by
        simp only [spectralNu_two, Function.comp_apply, hπ0, hπ2, hμa, hμc]
        apply Complex.ext <;> simp [w] <;> ring
      rw [ha0, ha1, ha2, Complex.cos_neg, Complex.cos_neg, Complex.star_def, Complex.cos_conj,
        ← Complex.ofReal_cos, mul_right_comm (Complex.cos w), Complex.mul_conj']
      push_cast; ring
    rw [hprod_eq, Complex.ofReal_re]
    have hσ_bd : |σ| ≤ 5 / 14 := by have hks := hμ.2.2 b; rw [theta3_def] at hks; exact hks
    have hcos1_pos : 0 < Real.cos (Real.pi * σ) := by
      have hpi := Real.pi_pos; obtain ⟨hlo, hhi⟩ := abs_le.mp hσ_bd
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith only [hpi, hlo, hhi]
    have hcosw_ne : Complex.cos w ≠ 0 := by
      intro hw0
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hw0
      have hre_k := congrArg Complex.re hk
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.div_ofNat_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re, Complex.intCast_im,
        Complex.one_re] at hre_k
      have hσ_int : σ = 2 * (k : ℝ) + 1 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have habs_k : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
        rcases le_or_gt (0 : ℤ) k with hk0 | hk0
        · have : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg hk0
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
          rw [abs_of_neg (by linarith)]; linarith
      rw [hσ_int] at hσ_bd; linarith
    exact mul_pos hcos1_pos (sq_pos_of_pos (norm_pos_iff.mpr hcosw_ne))

/-- Archimedean normalizing factor
$\mathcal{N}_\pi = \|\pi\|^2 \Re \prod_{j=0}^2 \cos\bigl(\frac{3\pi}{2}\nu(\mu_\pi)_j\bigr)$
for a spherical $\mathrm{GL}_3$ cuspidal newform $\pi$ of level $N$, parameterized by its
$L^2$ Petersson squared norm $\|\pi\|^2$. -/
@[expose]
public noncomputable def gl3SpectralNormFactor {N : ℕ} (π : GL3CuspNewform N)
    (peterssonNormSq : ℝ) : ℝ :=
  peterssonNormSq *
    (∏ j : Fin 3, Complex.cos (3 * (Real.pi : ℂ) / 2 * spectralNu π.archParam j)).re

/-- Strict positivity $\mathcal{N}_\pi > 0$ for every spherical $\mathrm{GL}_3$ cuspidal newform
$\pi$ with positive Petersson squared norm. -/
public theorem gl3SpectralNormFactor_pos {N : ℕ} (π : GL3CuspNewform N) {peterssonNormSq : ℝ}
    (hp : 0 < peterssonNormSq) :
    0 < gl3SpectralNormFactor π peterssonNormSq :=
  mul_pos hp
    (cos_spectralNu_prod_pos_of_isAutomorphicSpectrumParam π.isAutomorphicSpectrumParam)

/-- A family of distinct level-$N$ spherical $\mathrm{GL}_3$ Hecke--Maass cuspidal newforms
indexed by an active subset of $\mathbb{N}$, equipped with positive $L^2$ Petersson squared norms
$\|F_i\|^2 > 0$. -/
@[ext]
public structure GL3MaassCuspFamily (N : ℕ) where
  /-- Indicator selecting active spectral indices in $\mathbb{N}$. -/
  active : ℕ → Bool
  /-- The $i$-th level-$N$ spherical $\mathrm{GL}_3$ cuspidal newform for each active index. -/
  form : {i : ℕ // active i = true} → GL3CuspNewform N
  /-- Distinctness of active cuspidal newforms in the family. -/
  form_injective : Function.Injective form
  /-- Petersson squared norm $\|F_i\|^2$ for each active index $i$. -/
  peterssonNormSq : {i : ℕ // active i = true} → ℝ
  /-- Strict positivity $\|F_i\|^2 > 0$ for every active index $i$. -/
  peterssonNormSq_pos : ∀ i : {i : ℕ // active i = true}, 0 < peterssonNormSq i

namespace GL3MaassCuspFamily

/-- Normalizing factor $\mathcal{N}_{F_i}$ at an active spectral index $i$. -/
@[expose]
public noncomputable def normFactorAt {N : ℕ} (fam : GL3MaassCuspFamily N)
    (i : {i : ℕ // fam.active i = true}) : ℝ :=
  gl3SpectralNormFactor (fam.form i) (fam.peterssonNormSq i)

/-- Strict positivity $\mathcal{N}_{F_i} > 0$ at every active spectral index $i$. -/
public theorem normFactorAt_pos {N : ℕ} (fam : GL3MaassCuspFamily N)
    (i : {i : ℕ // fam.active i = true}) :
    0 < fam.normFactorAt i :=
  gl3SpectralNormFactor_pos (fam.form i) (fam.peterssonNormSq_pos i)

end GL3MaassCuspFamily

/-- The empty level-$N$ $\mathrm{GL}_3$ Hecke--Maass cuspidal family with no active indices. -/
@[expose]
public def emptyGL3MaassCuspFamily (N : ℕ) : GL3MaassCuspFamily N where
  active _ := false
  form i := Bool.noConfusion i.2
  form_injective i := Bool.noConfusion i.2
  peterssonNormSq i := Bool.noConfusion i.2
  peterssonNormSq_pos i := Bool.noConfusion i.2

/-- Every index is inactive in `PaperLib.AutomorphicForm.emptyGL3MaassCuspFamily`. -/
@[simp]
public theorem active_emptyGL3MaassCuspFamily (N i : ℕ) :
    (emptyGL3MaassCuspFamily N).active i = false :=
  rfl

example (N : ℕ) : Nonempty (GL3MaassCuspFamily N) := ⟨emptyGL3MaassCuspFamily N⟩

example {N : ℕ} (π : GL3CuspNewform N) : Nonempty (GL3MaassCuspFamily N) :=
  ⟨{ active := fun i ↦ decide (i = 0)
     form := fun _ ↦ π
     form_injective := fun i j _ ↦ Subtype.ext
       ((of_decide_eq_true i.2).trans (of_decide_eq_true j.2).symm)
     peterssonNormSq := fun _ ↦ 1
     peterssonNormSq_pos := fun _ ↦ one_pos }⟩

end MaassCuspFamily

/-! ### 4. Critical-Strip Zero-Counting Rectangles and Multiplicity Counts -/

section ZeroCounting

/-- Shifted critical-strip zero-counting rectangle
$\{\rho \in \mathbb{C} : 1/2 + \sigma < \Re(\rho) < 1,\, |\Im(\rho) - t| < H\}$. -/
@[expose]
public def gl3ZeroRect (t σ H : ℝ) : Set ℂ :=
  {s : ℂ | 1 / 2 + σ < s.re ∧ s.re < 1 ∧ |s.im - t| < H}

/-- Membership characterization for `PaperLib.AutomorphicForm.gl3ZeroRect`. -/
@[grind =]
public theorem mem_gl3ZeroRect_iff {t σ H : ℝ} {s : ℂ} :
    s ∈ gl3ZeroRect t σ H ↔ 1 / 2 + σ < s.re ∧ s.re < 1 ∧ |s.im - t| < H :=
  Iff.rfl

/-- Multiplicity-weighted zero count
$N_t(\sigma, H; \pi) = \#\{\rho \in \mathbb{C} : L(\rho, \pi) = 0,\, 1/2 + \sigma < \Re(\rho) < 1,\,
|\Im(\rho) - t| < H\}$. -/
public noncomputable def gl3ZeroCount {N : ℕ} (π : GL3CuspNewform N) (t σ H : ℝ) : ℕ :=
  TauCeti.zeroCount π.lFunction Set.univ (gl3ZeroRect t σ H)

private lemma meromorphicOn_lFunction {N : ℕ} (π : GL3CuspNewform N) :
    MeromorphicOn π.lFunction Set.univ :=
  fun s _ ↦ (π.analyticAt_lFunction s).meromorphicAt

/-- Expression of `PaperLib.AutomorphicForm.gl3ZeroCount` as the finite sum of analytic
vanishing orders `analyticOrderNatAt π.lFunction z` over
`PaperLib.AutomorphicForm.gl3ZeroRect t σ H`. -/
public theorem gl3ZeroCount_eq_finsum_analyticOrderNatAt {N : ℕ} (π : GL3CuspNewform N)
    (t σ H : ℝ) :
    gl3ZeroCount π t σ H = ∑ᶠ z ∈ gl3ZeroRect t σ H, analyticOrderNatAt π.lFunction z := by
  rw [gl3ZeroCount, TauCeti.zeroCount_def]
  refine finsum_congr fun z ↦ finsum_congr fun _ ↦ ?_
  rw [(meromorphicOn_lFunction π).divisor_eq_analyticOrderNatAt (π.analyticAt_lFunction z)
    (Set.mem_univ z), Int.toNat_natCast]

/-- Finiteness of the zero support of `π.lFunction` in
`PaperLib.AutomorphicForm.gl3ZeroRect t σ H`. -/
public theorem gl3ZeroCount_support_finite {N : ℕ} (π : GL3CuspNewform N) (t σ H : ℝ) :
    (gl3ZeroRect t σ H ∩ Function.support (analyticOrderNatAt π.lFunction)).Finite := by
  have hm := meromorphicOn_lFunction π
  have hsup : Function.support (analyticOrderNatAt π.lFunction) =
      Function.support (fun z ↦ (MeromorphicOn.divisor π.lFunction Set.univ z).toNat) := by
    ext z
    simp only [Function.mem_support, ne_eq]
    rw [hm.divisor_eq_analyticOrderNatAt (π.analyticAt_lFunction z) (Set.mem_univ z),
      Int.toNat_natCast]
  rw [hsup]
  refine TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support ?_ (subset_univ _))
  refine isBounded_iff_forall_norm_le.mpr ⟨max |1 / 2 + σ| 1 + (|t| + max H 0), fun s hs ↦ ?_⟩
  rcases hs with ⟨hre1, hre2, him⟩
  have hre : |s.re| ≤ max |1 / 2 + σ| 1 := abs_le.mpr
    ⟨by linarith [neg_abs_le (1 / 2 + σ), le_max_left |1 / 2 + σ| 1],
     by linarith [le_max_right |1 / 2 + σ| 1]⟩
  have him_abs : |s.im| ≤ |t| + max H 0 := by
    have htri := abs_sub_abs_le_abs_sub s.im t
    linarith [le_max_left H 0]
  exact (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add hre him_abs)

private lemma gl3ZeroCount_divisor_support_finite {N : ℕ} (π : GL3CuspNewform N) (t σ H : ℝ) :
    (gl3ZeroRect t σ H ∩
      Function.support (fun z ↦ (MeromorphicOn.divisor π.lFunction Set.univ z).toNat)).Finite := by
  have hm := meromorphicOn_lFunction π
  have hsup : Function.support (fun z ↦ (MeromorphicOn.divisor π.lFunction Set.univ z).toNat) =
      Function.support (analyticOrderNatAt π.lFunction) := by
    ext z
    simp only [Function.mem_support, ne_eq]
    rw [hm.divisor_eq_analyticOrderNatAt (π.analyticAt_lFunction z) (Set.mem_univ z),
      Int.toNat_natCast]
  rw [hsup]
  exact gl3ZeroCount_support_finite π t σ H

/-- Antitonicity of `PaperLib.AutomorphicForm.gl3ZeroCount` in $\sigma$. -/
public theorem gl3ZeroCount_anti_sigma {N : ℕ} (π : GL3CuspNewform N) (t : ℝ) {σ₁ σ₂ H : ℝ}
    (hσ : σ₁ ≤ σ₂) :
    gl3ZeroCount π t σ₂ H ≤ gl3ZeroCount π t σ₁ H :=
  TauCeti.zeroCount_mono (fun _ hs ↦ ⟨by linarith [hs.1], hs.2.1, hs.2.2⟩)
    (gl3ZeroCount_divisor_support_finite π t σ₁ H)

/-- Monotonicity of `PaperLib.AutomorphicForm.gl3ZeroCount` in the height $H$. -/
public theorem gl3ZeroCount_mono_height {N : ℕ} (π : GL3CuspNewform N) (t σ : ℝ) {H₁ H₂ : ℝ}
    (hH : H₁ ≤ H₂) :
    gl3ZeroCount π t σ H₁ ≤ gl3ZeroCount π t σ H₂ :=
  TauCeti.zeroCount_mono (fun _ hs ↦ ⟨hs.1, hs.2.1, hs.2.2.trans_le hH⟩)
    (gl3ZeroCount_divisor_support_finite π t σ H₂)

/-- Vanishing of `PaperLib.AutomorphicForm.gl3ZeroCount` for nonpositive height $H \le 0$. -/
public theorem gl3ZeroCount_eq_zero_of_nonpos_height {N : ℕ} (π : GL3CuspNewform N) (t σ : ℝ)
    {H : ℝ} (hH : H ≤ 0) : gl3ZeroCount π t σ H = 0 := by
  have hemp : gl3ZeroRect t σ H = ∅ := by
    ext s; simp only [mem_gl3ZeroRect_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ _; linarith [abs_nonneg (s.im - t)]
  rw [gl3ZeroCount, hemp, TauCeti.zeroCount_empty]

/-- Vanishing of `PaperLib.AutomorphicForm.gl3ZeroCount` for $\sigma \ge 1/2$. -/
public theorem gl3ZeroCount_eq_zero_of_half_le_sigma {N : ℕ} (π : GL3CuspNewform N) (t : ℝ)
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) (H : ℝ) : gl3ZeroCount π t σ H = 0 := by
  have hemp : gl3ZeroRect t σ H = ∅ := by
    ext s; simp only [mem_gl3ZeroRect_iff, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  rw [gl3ZeroCount, hemp, TauCeti.zeroCount_empty]

end ZeroCounting

/-! ### 5. Generic-Position Kuznetsov Summation and Spectral Zero-Density Predicates -/

section SpectralZeroDensityEstimates

/-- Standard Blomer--Buttcane generic-position $\mathrm{GL}_3$ Kuznetsov error envelope
$T P^{1/2} + T^3 + T M^2 P^{\theta_2}$ with $\theta_2 = 7/64$. -/
@[expose]
public noncomputable def blomerButtcaneError (T M P : ℝ) : ℝ :=
  T * P ^ (1 / 2 : ℝ) + T ^ 3 + T * M ^ 2 * P ^ theta2

/-- Generic-position $\mathrm{GL}_3$ Kuznetsov spectral summation and Weyl-law polynomial-decay
estimate for a level-$1$ cuspidal family $\mathcal{F}$, a test family $h_M(\mu_0; \cdot)$,
generic-position constants $c_1, c_2$, and error envelope $\mathrm{err}(T, M, P)$:
$$\sum_F \frac{h_M(\mu_0; \mu_F)}{\mathcal{N}_F} \overline{A_F(m_1, m_2)} A_F(n_1, n_2)
  = \delta_{n_1, m_1} \delta_{n_2, m_2} \Re\, H_{h_M(\mu_0; \cdot)}
  + O_\varepsilon\bigl((TP)^\varepsilon \mathrm{err}(T, M, P)\bigr)$$
for $P = m_1 n_1 m_2 n_2 \ge 1$. -/
public def HasGenericGL3KuznetsovBound (fam : GL3MaassCuspFamily 1)
    (test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) (c₁ c₂ : ℝ)
    (err : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∃ B : ℝ, 0 < B ∧
    Summable (fun i : {i : ℕ // fam.active i = true} ↦
      (1 + spectralNorm (fam.form i).archParam) ^ (-B) / fam.normFactorAt i)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {T M : ℝ} {μ₀ : Fin 3 → ℂ},
      1 ≤ T → 1 ≤ M → M ≤ T →
      IsGenericGL3Param c₁ c₂ T μ₀ → (∀ j : Fin 3, (μ₀ j).re = 0) →
      ∀ {m₁ m₂ n₁ n₂ : ℕ}, 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ n₁ → 1 ≤ n₂ →
        Summable (fun i : {i : ℕ // fam.active i = true} ↦
          (test M μ₀ (fam.form i).archParam / ((fam.normFactorAt i : ℝ) : ℂ)) *
            star ((fam.form i).heckeCoeff m₁ m₂) * (fam.form i).heckeCoeff n₁ n₂) ∧
        ‖(∑' i : {i : ℕ // fam.active i = true},
            (test M μ₀ (fam.form i).archParam / ((fam.normFactorAt i : ℝ) : ℂ)) *
              star ((fam.form i).heckeCoeff m₁ m₂) * (fam.form i).heckeCoeff n₁ n₂) -
            (if n₁ = m₁ ∧ n₂ = m₂ then ((spectralIntegral (test M μ₀)).re : ℂ)
              else 0)‖ ≤
          C * (T * ((m₁ * n₁ * m₂ * n₂ : ℕ) : ℝ)) ^ ε *
            err T M ((m₁ * n₁ * m₂ * n₂ : ℕ) : ℝ))

/-- Characterization of `PaperLib.AutomorphicForm.HasGenericGL3KuznetsovBound`. -/
@[grind =]
public theorem hasGenericGL3KuznetsovBound_iff (fam : GL3MaassCuspFamily 1)
    (test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) (c₁ c₂ : ℝ) (err : ℝ → ℝ → ℝ → ℝ) :
    HasGenericGL3KuznetsovBound fam test c₁ c₂ err ↔
      (∃ B : ℝ, 0 < B ∧
        Summable (fun i : {i : ℕ // fam.active i = true} ↦
          (1 + spectralNorm (fam.form i).archParam) ^ (-B) / fam.normFactorAt i)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ {T M : ℝ} {μ₀ : Fin 3 → ℂ},
          1 ≤ T → 1 ≤ M → M ≤ T →
          IsGenericGL3Param c₁ c₂ T μ₀ → (∀ j : Fin 3, (μ₀ j).re = 0) →
          ∀ {m₁ m₂ n₁ n₂ : ℕ}, 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ n₁ → 1 ≤ n₂ →
            Summable (fun i : {i : ℕ // fam.active i = true} ↦
              (test M μ₀ (fam.form i).archParam / ((fam.normFactorAt i : ℝ) : ℂ)) *
                star ((fam.form i).heckeCoeff m₁ m₂) * (fam.form i).heckeCoeff n₁ n₂) ∧
            ‖(∑' i : {i : ℕ // fam.active i = true},
                (test M μ₀ (fam.form i).archParam / ((fam.normFactorAt i : ℝ) : ℂ)) *
                  star ((fam.form i).heckeCoeff m₁ m₂) * (fam.form i).heckeCoeff n₁ n₂) -
                (if n₁ = m₁ ∧ n₂ = m₂ then ((spectralIntegral (test M μ₀)).re : ℂ)
                  else 0)‖ ≤
              C * (T * ((m₁ * n₁ * m₂ * n₂ : ℕ) : ℝ)) ^ ε *
                err T M ((m₁ * n₁ * m₂ * n₂ : ℕ) : ℝ)) :=
  Iff.rfl

/-- Enlarging the error envelope preserves
`PaperLib.AutomorphicForm.HasGenericGL3KuznetsovBound`. -/
public theorem HasGenericGL3KuznetsovBound.mono_err {fam : GL3MaassCuspFamily 1}
    {test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} {c₁ c₂ : ℝ}
    {err₁ err₂ : ℝ → ℝ → ℝ → ℝ}
    (herr : ∀ T M P : ℝ, 1 ≤ T → 1 ≤ M → M ≤ T → 1 ≤ P → err₁ T M P ≤ err₂ T M P)
    (h : HasGenericGL3KuznetsovBound fam test c₁ c₂ err₁) :
    HasGenericGL3KuznetsovBound fam test c₁ c₂ err₂ := by
  rw [hasGenericGL3KuznetsovBound_iff] at h ⊢
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := h.2 ε hε
  refine ⟨C, hC, fun {T M μ₀} hT hMlo hMhi hgen hre {m₁ m₂ n₁ n₂} hm₁ hm₂ hn₁ hn₂ ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hbd hT hMlo hMhi hgen hre hm₁ hm₂ hn₁ hn₂
  refine ⟨hsum, hle.trans ?_⟩
  have hP : (1 : ℝ) ≤ ((m₁ * n₁ * m₂ * n₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hTP_nonneg : 0 ≤ C * (T * ((m₁ * n₁ * m₂ * n₂ : ℕ) : ℝ)) ^ ε :=
    mul_nonneg hC.le (Real.rpow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  exact mul_le_mul_of_nonneg_left (herr T M _ hT hMlo hMhi hP) hTP_nonneg

/-- Shrinking the generic-position window preserves
`PaperLib.AutomorphicForm.HasGenericGL3KuznetsovBound`. -/
public theorem HasGenericGL3KuznetsovBound.mono_c {fam : GL3MaassCuspFamily 1}
    {test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} {c₁ c₁' c₂' c₂ : ℝ}
    {err : ℝ → ℝ → ℝ → ℝ} (hc₁ : 0 < c₁) (h₁ : c₁ ≤ c₁') (h₂ : c₂' ≤ c₂)
    (h : HasGenericGL3KuznetsovBound fam test c₁ c₂ err) :
    HasGenericGL3KuznetsovBound fam test c₁' c₂' err := by
  rw [hasGenericGL3KuznetsovBound_iff] at h ⊢
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := h.2 ε hε
  exact ⟨C, hC, fun hT hMlo hMhi hgen ↦
    hbd hT hMlo hMhi (isGenericGL3Param_mono hc₁ h₁ h₂ hgen)⟩

/-- Centered spectral-aspect weighted zero-density estimate for a level-$N$ $\mathrm{GL}_3$
Hecke--Maass cuspidal family $\mathcal{F}$ and test-function family $h_M(\mu_0; \cdot)$:
$$\frac{1}{\mathcal{H}} \sum_F \frac{\Re\, h_M(\mu_0; \mu_F)}{\mathcal{N}_F} N_0(\sigma, H; F)
  \le C H T^{-\theta \sigma} \log T$$
uniformly for $2 / \log T < \sigma < 1/2$ and $3 / \log T < H < T^{\delta_1}$. -/
public def HasCenteredGL3ZeroDensity {N : ℕ} (fam : GL3MaassCuspFamily N)
    (test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) (c₁ c₂ : ℝ) : Prop :=
  ∃ (δ₁ θ C T₀ : ℝ), 0 < δ₁ ∧ 0 < θ ∧ 0 < C ∧ 2 ≤ T₀ ∧
    ∀ {T M : ℝ} {μ₀ : Fin 3 → ℂ} {σ H : ℝ},
      T₀ ≤ T → T ^ (1 - δ₁) ≤ M → M ≤ T →
      IsGenericGL3Param c₁ c₂ T μ₀ → (∀ j : Fin 3, (μ₀ j).re = 0) →
      2 / Real.log T < σ → σ < 1 / 2 → 3 / Real.log T < H → H < T ^ δ₁ →
      0 < (spectralIntegral (test M μ₀)).re ∧
      Summable (fun i : {i : ℕ // fam.active i = true} ↦
        ((test M μ₀ (fam.form i).archParam).re / fam.normFactorAt i) *
          (gl3ZeroCount (fam.form i) 0 σ H : ℝ)) ∧
      (1 / (spectralIntegral (test M μ₀)).re) *
        (∑' i : {i : ℕ // fam.active i = true},
          ((test M μ₀ (fam.form i).archParam).re / fam.normFactorAt i) *
            (gl3ZeroCount (fam.form i) 0 σ H : ℝ)) ≤
        C * H * T ^ (-θ * σ) * Real.log T

/-- Characterization of `PaperLib.AutomorphicForm.HasCenteredGL3ZeroDensity`. -/
@[grind =]
public theorem hasCenteredGL3ZeroDensity_iff {N : ℕ} (fam : GL3MaassCuspFamily N)
    (test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) (c₁ c₂ : ℝ) :
    HasCenteredGL3ZeroDensity fam test c₁ c₂ ↔
      ∃ (δ₁ θ C T₀ : ℝ), 0 < δ₁ ∧ 0 < θ ∧ 0 < C ∧ 2 ≤ T₀ ∧
        ∀ {T M : ℝ} {μ₀ : Fin 3 → ℂ} {σ H : ℝ},
          T₀ ≤ T → T ^ (1 - δ₁) ≤ M → M ≤ T →
          IsGenericGL3Param c₁ c₂ T μ₀ → (∀ j : Fin 3, (μ₀ j).re = 0) →
          2 / Real.log T < σ → σ < 1 / 2 → 3 / Real.log T < H → H < T ^ δ₁ →
          0 < (spectralIntegral (test M μ₀)).re ∧
          Summable (fun i : {i : ℕ // fam.active i = true} ↦
            ((test M μ₀ (fam.form i).archParam).re / fam.normFactorAt i) *
              (gl3ZeroCount (fam.form i) 0 σ H : ℝ)) ∧
          (1 / (spectralIntegral (test M μ₀)).re) *
            (∑' i : {i : ℕ // fam.active i = true},
              ((test M μ₀ (fam.form i).archParam).re / fam.normFactorAt i) *
                (gl3ZeroCount (fam.form i) 0 σ H : ℝ)) ≤
            C * H * T ^ (-θ * σ) * Real.log T :=
  Iff.rfl

/-- Shifted-height spectral-aspect weighted zero-density estimate for a level-$N$ $\mathrm{GL}_3$
Hecke--Maass cuspidal family $\mathcal{F}$ and test-function family $h_M(\mu_0; \cdot)$:
$$\frac{1}{\mathcal{H}} \sum_F \frac{\Re\, h_M(\mu_0; \mu_F)}{\mathcal{N}_F} N_t(\sigma, H; F)
  \le C H T^{-\theta \sigma} \log T$$
uniformly in $|t| \le T^{\delta_1}$, $2 / \log T < \sigma < 1/2$, and
$3 / \log T < H < T^{\delta_1}$, with strictly positive normalizing integral
$\mathcal{H} = \Re\, H_{h_M(\mu_0; \cdot)} > 0$. -/
public def HasShiftedGL3ZeroDensity {N : ℕ} (fam : GL3MaassCuspFamily N)
    (test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) (c₁ c₂ : ℝ) : Prop :=
  ∃ (δ₁ θ C T₀ : ℝ), 0 < δ₁ ∧ 0 < θ ∧ 0 < C ∧ 2 ≤ T₀ ∧
    ∀ {T M : ℝ} {μ₀ : Fin 3 → ℂ} {t σ H : ℝ},
      T₀ ≤ T → T ^ (1 - δ₁) ≤ M → M ≤ T →
      IsGenericGL3Param c₁ c₂ T μ₀ → (∀ j : Fin 3, (μ₀ j).re = 0) →
      |t| ≤ T ^ δ₁ →
      2 / Real.log T < σ → σ < 1 / 2 → 3 / Real.log T < H → H < T ^ δ₁ →
      0 < (spectralIntegral (test M μ₀)).re ∧
      Summable (fun i : {i : ℕ // fam.active i = true} ↦
        ((test M μ₀ (fam.form i).archParam).re / fam.normFactorAt i) *
          (gl3ZeroCount (fam.form i) t σ H : ℝ)) ∧
      (1 / (spectralIntegral (test M μ₀)).re) *
        (∑' i : {i : ℕ // fam.active i = true},
          ((test M μ₀ (fam.form i).archParam).re / fam.normFactorAt i) *
            (gl3ZeroCount (fam.form i) t σ H : ℝ)) ≤
        C * H * T ^ (-θ * σ) * Real.log T

/-- Characterization of `PaperLib.AutomorphicForm.HasShiftedGL3ZeroDensity`. -/
@[grind =]
public theorem hasShiftedGL3ZeroDensity_iff {N : ℕ} (fam : GL3MaassCuspFamily N)
    (test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) (c₁ c₂ : ℝ) :
    HasShiftedGL3ZeroDensity fam test c₁ c₂ ↔
      ∃ (δ₁ θ C T₀ : ℝ), 0 < δ₁ ∧ 0 < θ ∧ 0 < C ∧ 2 ≤ T₀ ∧
        ∀ {T M : ℝ} {μ₀ : Fin 3 → ℂ} {t σ H : ℝ},
          T₀ ≤ T → T ^ (1 - δ₁) ≤ M → M ≤ T →
          IsGenericGL3Param c₁ c₂ T μ₀ → (∀ j : Fin 3, (μ₀ j).re = 0) →
          |t| ≤ T ^ δ₁ →
          2 / Real.log T < σ → σ < 1 / 2 → 3 / Real.log T < H → H < T ^ δ₁ →
          0 < (spectralIntegral (test M μ₀)).re ∧
          Summable (fun i : {i : ℕ // fam.active i = true} ↦
            ((test M μ₀ (fam.form i).archParam).re / fam.normFactorAt i) *
              (gl3ZeroCount (fam.form i) t σ H : ℝ)) ∧
          (1 / (spectralIntegral (test M μ₀)).re) *
            (∑' i : {i : ℕ // fam.active i = true},
              ((test M μ₀ (fam.form i).archParam).re / fam.normFactorAt i) *
                (gl3ZeroCount (fam.form i) t σ H : ℝ)) ≤
            C * H * T ^ (-θ * σ) * Real.log T :=
  Iff.rfl

/-- Specializing `PaperLib.AutomorphicForm.HasShiftedGL3ZeroDensity` to $t = 0$ yields
`PaperLib.AutomorphicForm.HasCenteredGL3ZeroDensity`. -/
public theorem HasShiftedGL3ZeroDensity.toCentered {N : ℕ} {fam : GL3MaassCuspFamily N}
    {test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} {c₁ c₂ : ℝ}
    (h : HasShiftedGL3ZeroDensity fam test c₁ c₂) :
    HasCenteredGL3ZeroDensity fam test c₁ c₂ := by
  rw [hasShiftedGL3ZeroDensity_iff] at h
  rw [hasCenteredGL3ZeroDensity_iff]
  rcases h with ⟨δ₁, θ, C, T₀, hδ₁, hθ, hC, hT₀, hbd⟩
  exact ⟨δ₁, θ, C, T₀, hδ₁, hθ, hC, hT₀,
    fun {T} _ _ _ _ hT hMlo hMhi hgen hre hσlo hσhi hHlo hHhi ↦
      hbd (t := 0) hT hMlo hMhi hgen hre
        (by rw [abs_zero]; exact Real.rpow_nonneg (by linarith) _)
        hσlo hσhi hHlo hHhi⟩

/-- Shrinking the generic-position window preserves
`PaperLib.AutomorphicForm.HasShiftedGL3ZeroDensity`. -/
public theorem HasShiftedGL3ZeroDensity.mono_c {N : ℕ} {fam : GL3MaassCuspFamily N}
    {test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} {c₁ c₁' c₂' c₂ : ℝ}
    (hc₁ : 0 < c₁) (h₁ : c₁ ≤ c₁') (h₂ : c₂' ≤ c₂)
    (h : HasShiftedGL3ZeroDensity fam test c₁ c₂) :
    HasShiftedGL3ZeroDensity fam test c₁' c₂' := by
  rw [hasShiftedGL3ZeroDensity_iff] at h ⊢
  rcases h with ⟨δ₁, θ, C, T₀, hδ₁, hθ, hC, hT₀, hbd⟩
  exact ⟨δ₁, θ, C, T₀, hδ₁, hθ, hC, hT₀,
    fun hT hMlo hMhi hgen ↦ hbd hT hMlo hMhi (isGenericGL3Param_mono hc₁ h₁ h₂ hgen)⟩

/-- Shrinking the generic-position window preserves
`PaperLib.AutomorphicForm.HasCenteredGL3ZeroDensity`. -/
public theorem HasCenteredGL3ZeroDensity.mono_c {N : ℕ} {fam : GL3MaassCuspFamily N}
    {test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} {c₁ c₁' c₂' c₂ : ℝ}
    (hc₁ : 0 < c₁) (h₁ : c₁ ≤ c₁') (h₂ : c₂' ≤ c₂)
    (h : HasCenteredGL3ZeroDensity fam test c₁ c₂) :
    HasCenteredGL3ZeroDensity fam test c₁' c₂' := by
  rw [hasCenteredGL3ZeroDensity_iff] at h ⊢
  rcases h with ⟨δ₁, θ, C, T₀, hδ₁, hθ, hC, hT₀, hbd⟩
  exact ⟨δ₁, θ, C, T₀, hδ₁, hθ, hC, hT₀,
    fun hT hMlo hMhi hgen ↦ hbd hT hMlo hMhi (isGenericGL3Param_mono hc₁ h₁ h₂ hgen)⟩

/-- The empty family `PaperLib.AutomorphicForm.emptyGL3MaassCuspFamily N` satisfies
`PaperLib.AutomorphicForm.HasShiftedGL3ZeroDensity` for every test-function family whose
spectral integral has strictly positive real part. -/
public theorem hasShiftedGL3ZeroDensity_empty (N : ℕ)
    {test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} (c₁ c₂ : ℝ)
    (htest : ∀ {M : ℝ} {μ₀ : Fin 3 → ℂ}, 0 < M → (∀ j : Fin 3, (μ₀ j).re = 0) →
      0 < (spectralIntegral (test M μ₀)).re) :
    HasShiftedGL3ZeroDensity (emptyGL3MaassCuspFamily N) test c₁ c₂ := by
  rw [hasShiftedGL3ZeroDensity_iff]
  refine ⟨1 / 2, 1, 1, 2, by norm_num, one_pos, one_pos, le_rfl,
    fun {T M μ₀ _ _ H} hT hMlo _ _ hre _ _ _ hHlo _ ↦ ?_⟩
  have : IsEmpty {i : ℕ // (emptyGL3MaassCuspFamily N).active i = true} :=
    ⟨fun i ↦ Bool.noConfusion i.2⟩
  have hT_pos : 0 < T := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos _) hMlo
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hH_pos : 0 < H := lt_trans (by positivity) hHlo
  refine ⟨htest hM_pos hre, hasSum_empty.summable, ?_⟩
  rw [tsum_empty, mul_zero]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_one hH_pos.le) (Real.rpow_nonneg hT_pos.le _)) hlog_pos.le

/-- The empty family `PaperLib.AutomorphicForm.emptyGL3MaassCuspFamily N` satisfies
`PaperLib.AutomorphicForm.HasCenteredGL3ZeroDensity` for every test-function family whose
spectral integral has strictly positive real part. -/
public theorem hasCenteredGL3ZeroDensity_empty (N : ℕ)
    {test : ℝ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} (c₁ c₂ : ℝ)
    (htest : ∀ {M : ℝ} {μ₀ : Fin 3 → ℂ}, 0 < M → (∀ j : Fin 3, (μ₀ j).re = 0) →
      0 < (spectralIntegral (test M μ₀)).re) :
    HasCenteredGL3ZeroDensity (emptyGL3MaassCuspFamily N) test c₁ c₂ :=
  (hasShiftedGL3ZeroDensity_empty N c₁ c₂ htest).toCentered

/-- Unconditional consistency witness: `PaperLib.AutomorphicForm.emptyGL3MaassCuspFamily N`
satisfies `PaperLib.AutomorphicForm.HasShiftedGL3ZeroDensity` with the canonical admissible
Kuznetsov test function `AutomorphicForm.canonicalTestFunction 1`. -/
public theorem hasShiftedGL3ZeroDensity_empty_canonicalTest (N : ℕ) (c₁ c₂ : ℝ) :
    HasShiftedGL3ZeroDensity (emptyGL3MaassCuspFamily N)
      (fun _ _ ↦ canonicalTestFunction 1) c₁ c₂ :=
  hasShiftedGL3ZeroDensity_empty N c₁ c₂ fun _ _ ↦
    (spectralIntegral_canonicalTestFunction_pos one_pos).2

/-- Unconditional consistency witness: `PaperLib.AutomorphicForm.emptyGL3MaassCuspFamily N`
satisfies `PaperLib.AutomorphicForm.HasCenteredGL3ZeroDensity` with the canonical admissible
Kuznetsov test function `AutomorphicForm.canonicalTestFunction 1`. -/
public theorem hasCenteredGL3ZeroDensity_empty_canonicalTest (N : ℕ) (c₁ c₂ : ℝ) :
    HasCenteredGL3ZeroDensity (emptyGL3MaassCuspFamily N)
      (fun _ _ ↦ canonicalTestFunction 1) c₁ c₂ :=
  (hasShiftedGL3ZeroDensity_empty_canonicalTest N c₁ c₂).toCentered

end SpectralZeroDensityEstimates

end PaperLib.AutomorphicForm
