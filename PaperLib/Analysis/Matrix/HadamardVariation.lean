/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hadamard First and Second Variation Formulas for Hermitian Matrices

This module develops first- and second-order Hadamard eigenvalue perturbation formulas
(Hellmann–Feynman theorem, orthogonal eigenvector derivative formula, and the second Hadamard
variation formula) for smooth families of complex Hermitian matrices acting on `EuclideanSpace ℂ n`,
together with elementary Hermitian entry-perturbation matrices, delocalised bilinear bounds, a
Cauchy–Schwarz regularised spectral-gap inequality, and a concrete `2 × 2` verification witness.

## Main declarations

- **First Hadamard variation & eigenvector derivatives (`HadamardFirstVariation`)**:
  `Matrix.hasDerivAt_eigenpair_eq`, `Matrix.inner_eigenvector_deriv_identity`,
  `Matrix.hadamard_first_variation_complex`, `Matrix.hadamard_first_variation`,
  `Matrix.hadamard_first_variation_linear`, `Matrix.inner_eigenvector_deriv_of_ne`.
- **Second Hadamard variation (`HadamardSecondVariation`)**:
  `Matrix.hadamard_second_variation_complex`, `Matrix.hadamard_second_variation`,
  `Matrix.hadamard_second_variation_eq_add_two_mul`, `Matrix.hadamard_second_variation_linear`,
  `Matrix.hadamard_second_variation_linear_eq_two_mul`,
  `Matrix.hadamard_second_variation_linear_zero`,
  `Matrix.hadamard_second_variation_linear_zero_eq_two_mul`.
- **Entrywise Hermitian perturbations & spectral-gap bounds (`EntryPerturbationBounds`)**:
  `Matrix.symmEntryPerturb`, `Matrix.skewEntryPerturb`, `Matrix.symmEntryPerturb_def`,
  `Matrix.skewEntryPerturb_def`, `Matrix.symmEntryPerturb_apply`, `Matrix.skewEntryPerturb_apply`,
  `Matrix.symmEntryPerturb_comm`, `Matrix.skewEntryPerturb_swap`, `Matrix.skewEntryPerturb_self`,
  `Matrix.symmEntryPerturb_ne_zero`, `Matrix.skewEntryPerturb_ne_zero_of_ne`,
  `Matrix.isHermitian_symmEntryPerturb`, `Matrix.isHermitian_skewEntryPerturb`,
  `Matrix.inner_symmEntryPerturb_toEuclideanLin`, `Matrix.inner_skewEntryPerturb_toEuclideanLin`,
  `Matrix.norm_inner_symmEntryPerturb_le`, `Matrix.norm_inner_skewEntryPerturb_le`,
  `Matrix.norm_inner_symmEntryPerturb_le_of_entry_le`,
  `Matrix.norm_inner_skewEntryPerturb_le_of_entry_le`,
  `Matrix.abs_hadamard_second_variation_sum_le_sqrt_gap`,
  `Matrix.abs_hadamard_second_variation_linear_le_sqrt_gap`.
- **Concrete `2 × 2` verification witness (`HadamardVariationWitness`)**:
  `Matrix.hadamard_first_variation_witness_finTwo`,
  `Matrix.hadamard_second_variation_witness_finTwo`.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Private Calculus and Hermitian Symmetry Helpers -/

private lemma isHermitian_add_real_smul {n : Type*} {A₀ V : Matrix n n ℂ} (hA₀ : A₀.IsHermitian)
    (hV : V.IsHermitian) (t : ℝ) : (A₀ + (t : ℂ) • V).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, hA₀.eq, hV.eq, Complex.star_def,
    Complex.conj_ofReal]

private lemma hasDerivAt_linear_perturb {n : Type*} [Finite n] (A₀ V : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A₀ + (s : ℂ) • V) V t := by
  have := Fintype.ofFinite n
  open scoped Matrix.Norms.Elementwise in
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * V i j) (1 * V i j) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const (V i j)
    simpa using h.const_add (A₀ i j)

private lemma hasDerivAt_const_matrix {n : Type*} [Finite n] (V : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ V) 0 t := by
  have := Fintype.ofFinite n
  open scoped Matrix.Norms.Elementwise in
  exact hasDerivAt_const t V

private lemma hasDerivAt_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    {u : ℝ → EuclideanSpace ℂ n} {u' : EuclideanSpace ℂ n} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t ↦ (A t).toEuclideanLin (u t))
      (A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u') t₀ := by
  let e : EuclideanSpace ℂ n ≃L[ℝ] (n → ℂ) :=
    (WithLp.linearEquiv 2 ℝ (n → ℂ)).toContinuousLinearEquiv
  have hA_coord : ∀ k j : n, HasDerivAt (fun t ↦ A t k j) (A' k j) t₀ := fun k j ↦ by
    open scoped Matrix.Norms.Elementwise in
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA k) j
  have hu_coord : ∀ j : n, HasDerivAt (fun t ↦ u t j) (u' j) t₀ := fun j ↦
    hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hu) j
  have hpi : HasDerivAt (fun t ↦ ((A t).toEuclideanLin (u t)).ofLp)
      (A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u').ofLp t₀ := by
    rw [hasDerivAt_pi]
    intro k
    have hsum : HasDerivAt (fun t ↦ ∑ j : n, A t k j * u t j)
        (∑ j : n, (A' k j * u t₀ j + A t₀ k j * u' j)) t₀ :=
      HasDerivAt.fun_sum fun j _ ↦ (hA_coord k j).mul (hu_coord j)
    convert hsum using 1
    · rfl
    · rw [Finset.sum_add_distrib]
      rfl
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hpi

private lemma inner_toEuclideanLin_left_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (v w : EuclideanSpace ℂ n) :
    ⟪v, M.toEuclideanLin w⟫_ℂ = ⟪M.toEuclideanLin v, w⟫_ℂ :=
  ((isSymmetric_toEuclideanLin_iff.mpr hM) v w).symm

/-! ### First Hadamard Variation and Eigenvector Derivatives -/

section HadamardFirstVariation

variable {n : Type*} [Fintype n] [DecidableEq n]

section GeneralFirst

variable {A : ℝ → Matrix n n ℂ} {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℂ n} {t₀ : ℝ}
  {A' : Matrix n n ℂ} {lam' : ℝ} {u' : EuclideanSpace ℂ n}

/-- Differentiating the eigenpair equation `(A t) (u t) = (lam t) • (u t)` at `t₀` yields
`A' (u t₀) + (A t₀) u' = lam' • (u t₀) + (lam t₀) • u'`. -/
theorem hasDerivAt_eigenpair_eq
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : HasDerivAt A A' t₀) (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀) :
    A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u' =
      (lam' : ℂ) • (u t₀) + (lam t₀ : ℂ) • u' := by
  have hrhs : HasDerivAt (fun t : ℝ ↦ (lam t : ℂ) • u t)
      ((lam' : ℂ) • u t₀ + (lam t₀ : ℂ) • u') t₀ := by
    have h := hlam.smul hu
    have hfun : (fun t : ℝ ↦ (lam t : ℂ) • u t) = (fun t : ℝ ↦ lam t • u t) :=
      funext fun t ↦ by ext k; simp [Complex.real_smul]
    have hval : (lam' : ℂ) • u t₀ + (lam t₀ : ℂ) • u' = lam t₀ • u' + lam' • u t₀ := by
      ext k; simp [Complex.real_smul, add_comm]
    rw [hfun, hval]
    exact h
  exact (hasDerivAt_toEuclideanLin_apply hA hu).unique (hrhs.congr_of_eventuallyEq heig)

/-- Pairing the differentiated eigenpair equation with any eigenvector `v` of the Hermitian matrix
`A t₀` with real eigenvalue `μ` gives
`⟪v, A' (u t₀)⟫_ℂ - lam' * ⟪v, u t₀⟫_ℂ = (lam t₀ - μ) * ⟪v, u'⟫_ℂ`. -/
theorem inner_eigenvector_deriv_identity {v : EuclideanSpace ℂ n} {μ : ℝ}
    (hHerm : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : HasDerivAt A A' t₀) (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀)
    (hv : (A t₀).toEuclideanLin v = (μ : ℂ) • v) :
    ⟪v, A'.toEuclideanLin (u t₀)⟫_ℂ - (lam' : ℂ) * ⟪v, u t₀⟫_ℂ =
      ((lam t₀ - μ : ℝ) : ℂ) * ⟪v, u'⟫_ℂ := by
  have hdiff := congrArg (fun w ↦ ⟪v, w⟫_ℂ) (hasDerivAt_eigenpair_eq heig hA hlam hu)
  simp only [inner_add_right, inner_smul_right] at hdiff
  have hsymm : ⟪v, (A t₀).toEuclideanLin u'⟫_ℂ = (μ : ℂ) * ⟪v, u'⟫_ℂ := by
    rw [inner_toEuclideanLin_left_of_isHermitian hHerm, hv, inner_smul_left, Complex.conj_ofReal]
  rw [hsymm] at hdiff
  push_cast
  linear_combination hdiff

/-- **First Hadamard Variation (Hellmann–Feynman theorem, complex form)**: for a differentiable
eigenpair `(lam, u)` of a matrix family `A` with `A t₀` Hermitian and `‖u t₀‖ = 1`, the eigenvalue
derivative satisfies `(lam' : ℂ) = ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_ℂ`. -/
theorem hadamard_first_variation_complex (hHerm : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : HasDerivAt A A' t₀) (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀)
    (hnorm : ‖u t₀‖ = 1) :
    (lam' : ℂ) = ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_ℂ := by
  have hid := inner_eigenvector_deriv_identity hHerm heig hA hlam hu heig.self_of_nhds
  have hinner : ⟪u t₀, u t₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  rw [hinner, sub_self, Complex.ofReal_zero, zero_mul, mul_one, sub_eq_zero] at hid
  exact hid.symm

/-- **First Hadamard Variation (Hellmann–Feynman theorem)**: for a differentiable eigenpair
`(lam, u)` of a matrix family `A` with `A t₀` Hermitian and `‖u t₀‖ = 1`,
`lam' = (⟪u t₀, A'.toEuclideanLin (u t₀)⟫_ℂ).re`. -/
theorem hadamard_first_variation (hHerm : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : HasDerivAt A A' t₀) (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀)
    (hnorm : ‖u t₀‖ = 1) :
    lam' = (⟪u t₀, A'.toEuclideanLin (u t₀)⟫_ℂ).re := by
  simpa using congrArg Complex.re (hadamard_first_variation_complex hHerm heig hA hlam hu hnorm)

/-- **Orthogonal Eigenvector Derivative Formula**: if `v` is an eigenvector of the Hermitian matrix
`A t₀` with eigenvalue `μ ≠ lam t₀`, then
`⟪v, u'⟫_ℂ = ⟪v, A'.toEuclideanLin (u t₀)⟫_ℂ / ((lam t₀ - μ : ℝ) : ℂ)`. -/
theorem inner_eigenvector_deriv_of_ne {v : EuclideanSpace ℂ n} {μ : ℝ}
    (hHerm : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : HasDerivAt A A' t₀) (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀)
    (hv : (A t₀).toEuclideanLin v = (μ : ℂ) • v) (hne : μ ≠ lam t₀) :
    ⟪v, u'⟫_ℂ = ⟪v, A'.toEuclideanLin (u t₀)⟫_ℂ / ((lam t₀ - μ : ℝ) : ℂ) := by
  have hsub_ne : ((lam t₀ - μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne.symm
  have hortho : ⟪v, u t₀⟫_ℂ = 0 := by
    have h1 : (lam t₀ : ℂ) * ⟪v, u t₀⟫_ℂ = (μ : ℂ) * ⟪v, u t₀⟫_ℂ := by
      calc (lam t₀ : ℂ) * ⟪v, u t₀⟫_ℂ
          = ⟪v, (lam t₀ : ℂ) • u t₀⟫_ℂ := by rw [inner_smul_right]
        _ = ⟪v, (A t₀).toEuclideanLin (u t₀)⟫_ℂ := by rw [heig.self_of_nhds]
        _ = ⟪(A t₀).toEuclideanLin v, u t₀⟫_ℂ := inner_toEuclideanLin_left_of_isHermitian hHerm _ _
        _ = ⟪(μ : ℂ) • v, u t₀⟫_ℂ := by rw [hv]
        _ = (μ : ℂ) * ⟪v, u t₀⟫_ℂ := by rw [inner_smul_left, Complex.conj_ofReal]
    have h2 : ((lam t₀ - μ : ℝ) : ℂ) * ⟪v, u t₀⟫_ℂ = 0 := by
      push_cast; linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left hsub_ne
  have hid := inner_eigenvector_deriv_identity hHerm heig hA hlam hu hv
  rw [hortho, mul_zero, sub_zero] at hid
  exact eq_div_of_mul_eq hsub_ne (mul_comm ⟪v, u'⟫_ℂ _ ▸ hid.symm)

end GeneralFirst

/-- First Hadamard variation for a linear Hermitian perturbation `t ↦ A₀ + (t : ℂ) • V`. -/
theorem hadamard_first_variation_linear {A₀ V : Matrix n n ℂ} {lam : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℂ n} {t₀ : ℝ} {lam' : ℝ} {u' : EuclideanSpace ℂ n}
    (hA₀ : A₀.IsHermitian) (hV : V.IsHermitian)
    (heig : ∀ᶠ t : ℝ in 𝓝 t₀, (A₀ + (t : ℂ) • V).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀) (hnorm : ‖u t₀‖ = 1) :
    lam' = (⟪u t₀, V.toEuclideanLin (u t₀)⟫_ℂ).re :=
  hadamard_first_variation (isHermitian_add_real_smul hA₀ hV t₀) heig
    (hasDerivAt_linear_perturb A₀ V t₀) hlam hu hnorm

end HadamardFirstVariation

/-! ### Second Hadamard Variation -/

section HadamardSecondVariation

variable {n : Type*} [Fintype n] [DecidableEq n]

section GeneralSecond

variable {A A' : ℝ → Matrix n n ℂ} {lam lam' : ℝ → ℝ} {u u' : ℝ → EuclideanSpace ℂ n}
  {t₀ : ℝ} {A'' : Matrix n n ℂ} {lam'' : ℝ} {u'' : EuclideanSpace ℂ n}

private lemma hasDerivAt_second_eigenpair_eq
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : ∀ᶠ t in 𝓝 t₀, HasDerivAt A (A' t) t) (hA' : HasDerivAt A' A'' t₀)
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀) :
    A''.toEuclideanLin (u t₀) + (2 : ℂ) • (A' t₀).toEuclideanLin (u' t₀) +
        (A t₀).toEuclideanLin u'' =
      (lam'' : ℂ) • (u t₀) + (2 : ℂ) • ((lam' t₀ : ℂ) • (u' t₀)) + (lam t₀ : ℂ) • u'' := by
  have hev : ∀ᶠ t in 𝓝 t₀,
      (A' t).toEuclideanLin (u t) + (A t).toEuclideanLin (u' t) =
        (lam' t : ℂ) • (u t) + (lam t : ℂ) • (u' t) := by
    filter_upwards [heig.eventually_nhds, hA, hlam, hu] with t ht hAt hlamt hut
    exact hasDerivAt_eigenpair_eq ht hAt hlamt hut
  have hsmul : ∀ {f : ℝ → ℝ} {f' : ℝ} {v : ℝ → EuclideanSpace ℂ n} {v' : EuclideanSpace ℂ n},
      HasDerivAt f f' t₀ → HasDerivAt v v' t₀ →
        HasDerivAt (fun t : ℝ ↦ (f t : ℂ) • v t) ((f' : ℂ) • v t₀ + (f t₀ : ℂ) • v') t₀ := by
    intro f f' v v' hf hv
    have h := hf.smul hv
    have hfun : (fun t : ℝ ↦ (f t : ℂ) • v t) = (fun t : ℝ ↦ f t • v t) :=
      funext fun t ↦ by ext k; simp [Complex.real_smul]
    have hval : (f' : ℂ) • v t₀ + (f t₀ : ℂ) • v' = f t₀ • v' + f' • v t₀ := by
      ext k; simp [Complex.real_smul, add_comm]
    rw [hfun, hval]
    exact h
  have hlhs := (hasDerivAt_toEuclideanLin_apply hA' hu.self_of_nhds).add
    (hasDerivAt_toEuclideanLin_apply hA.self_of_nhds hu')
  have hrhs := ((hsmul hlam' hu.self_of_nhds).add
    (hsmul hlam.self_of_nhds hu')).congr_of_eventuallyEq hev
  have heq := hlhs.unique hrhs
  rw [two_smul, two_smul]
  abel_nf at heq ⊢
  exact heq

/-- **Second Hadamard Variation (complex form)**: for a twice-differentiable simple eigenpair
`(lam, u)` of a matrix family `A` with `A t₀` and `A' t₀` Hermitian and eigenbasis `b` of `A t₀`
with eigenvalues `μ`,
`(lam'' : ℂ) = ⟪b i, A'' (b i)⟫_ℂ - 2 * ∑ j ≠ i, ‖⟪b j, (A' t₀) (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)`. -/
theorem hadamard_second_variation_complex
    (hHerm : (A t₀).IsHermitian) (hHerm' : (A' t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : ∀ᶠ t in 𝓝 t₀, HasDerivAt A (A' t) t) (hA' : HasDerivAt A' A'' t₀)
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (A t₀).toEuclideanLin (b j) = (μ j : ℂ) • (b j))
    (i : n) (hui : u t₀ = b i) (hlami : lam t₀ = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    (lam'' : ℂ) = ⟪b i, A''.toEuclideanLin (b i)⟫_ℂ -
      2 * ∑ j ∈ Finset.univ.erase i,
        ((‖⟪b j, (A' t₀).toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i) : ℝ) : ℂ) := by
  have h2 := congrArg (fun w ↦ ⟪b i, w⟫_ℂ)
    (hasDerivAt_second_eigenpair_eq heig hA hA' hlam hlam' hu hu')
  simp only [inner_add_right, inner_smul_right, hui] at h2
  have hbi_bi : ⟪b i, b i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hbi_Au'' : ⟪b i, (A t₀).toEuclideanLin u''⟫_ℂ = (lam t₀ : ℂ) * ⟪b i, u''⟫_ℂ := by
    rw [inner_toEuclideanLin_left_of_isHermitian hHerm, hb i, inner_smul_left,
      Complex.conj_ofReal, hlami]
  rw [hbi_bi, mul_one, hbi_Au''] at h2
  have hfirst : (lam' t₀ : ℂ) = ⟪b i, (A' t₀).toEuclideanLin (b i)⟫_ℂ := by
    have hnorm : ‖u t₀‖ = 1 := by rw [hui]; exact b.orthonormal.1 i
    simpa [hui] using hadamard_first_variation_complex hHerm heig
      hA.self_of_nhds hlam.self_of_nhds hu.self_of_nhds hnorm
  have hparseval : ⟪b i, (A' t₀).toEuclideanLin (u' t₀)⟫_ℂ =
      (lam' t₀ : ℂ) * ⟪b i, u' t₀⟫_ℂ -
        ∑ j ∈ Finset.univ.erase i,
          ((‖⟪b j, (A' t₀).toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i) : ℝ) : ℂ) := by
    rw [inner_toEuclideanLin_left_of_isHermitian hHerm',
      ← b.sum_inner_mul_inner ((A' t₀).toEuclideanLin (b i)) (u' t₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ⟪(A' t₀).toEuclideanLin (b i), b i⟫_ℂ * ⟪b i, u' t₀⟫_ℂ =
        (lam' t₀ : ℂ) * ⟪b i, u' t₀⟫_ℂ := by
      rw [← inner_toEuclideanLin_left_of_isHermitian hHerm', ← hfirst]
    have hoff : ∑ j ∈ Finset.univ.erase i,
        ⟪(A' t₀).toEuclideanLin (b i), b j⟫_ℂ * ⟪b j, u' t₀⟫_ℂ =
      -∑ j ∈ Finset.univ.erase i,
        ((‖⟪b j, (A' t₀).toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i) : ℝ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hμne : μ j ≠ lam t₀ := hlami ▸ hsimple j (Finset.ne_of_mem_erase hj)
      have hderiv := inner_eigenvector_deriv_of_ne hHerm heig
        hA.self_of_nhds hlam.self_of_nhds hu.self_of_nhds (hb j) hμne
      rw [hui, hlami] at hderiv
      have hconj : ⟪(A' t₀).toEuclideanLin (b i), b j⟫_ℂ =
          starRingEnd ℂ ⟪b j, (A' t₀).toEuclideanLin (b i)⟫_ℂ := (inner_conj_symm _ _).symm
      rw [hderiv, hconj, mul_div_assoc', Complex.conj_mul', Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_sub, ← div_neg, neg_sub]
    rw [hdiag, hoff, sub_eq_add_neg]
  rw [hparseval] at h2
  linear_combination -h2

/-- **Second Hadamard Variation Formula**: for a twice-differentiable simple eigenpair `(lam, u)`
of a matrix family `A` with `A t₀` and `A' t₀` Hermitian and eigenbasis `b` of `A t₀` with
eigenvalues `μ`,
`lam'' = (⟪b i, A'' (b i)⟫_ℂ).re - 2 * ∑ j ≠ i, ‖⟪b j, (A' t₀) (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)`. -/
theorem hadamard_second_variation
    (hHerm : (A t₀).IsHermitian) (hHerm' : (A' t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : ∀ᶠ t in 𝓝 t₀, HasDerivAt A (A' t) t) (hA' : HasDerivAt A' A'' t₀)
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (A t₀).toEuclideanLin (b j) = (μ j : ℂ) • (b j))
    (i : n) (hui : u t₀ = b i) (hlami : lam t₀ = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    lam'' = (⟪b i, A''.toEuclideanLin (b i)⟫_ℂ).re -
      2 * ∑ j ∈ Finset.univ.erase i,
        ‖⟪b j, (A' t₀).toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i) := by
  have h := congrArg Complex.re (hadamard_second_variation_complex hHerm hHerm' heig
    hA hA' hlam hlam' hu hu' b μ hb i hui hlami hsimple)
  rw [Complex.ofReal_re, Complex.sub_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact h

/-- Equivalent positive-sign form of the second Hadamard variation formula with denominator
`μ i - μ j`. -/
theorem hadamard_second_variation_eq_add_two_mul
    (hHerm : (A t₀).IsHermitian) (hHerm' : (A' t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hA : ∀ᶠ t in 𝓝 t₀, HasDerivAt A (A' t) t) (hA' : HasDerivAt A' A'' t₀)
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (A t₀).toEuclideanLin (b j) = (μ j : ℂ) • (b j))
    (i : n) (hui : u t₀ = b i) (hlami : lam t₀ = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    lam'' = (⟪b i, A''.toEuclideanLin (b i)⟫_ℂ).re +
      2 * ∑ j ∈ Finset.univ.erase i,
        ‖⟪b j, (A' t₀).toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ i - μ j) := by
  rw [hadamard_second_variation hHerm hHerm' heig hA hA' hlam hlam' hu hu' b μ hb i hui hlami
    hsimple]
  have hsum : ∑ j ∈ Finset.univ.erase i,
      ‖⟪b j, (A' t₀).toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i) =
    -∑ j ∈ Finset.univ.erase i,
      ‖⟪b j, (A' t₀).toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ i - μ j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← div_neg, neg_sub]
  rw [hsum]
  ring

end GeneralSecond

section LinearSecond

variable {A₀ V : Matrix n n ℂ} {lam lam' : ℝ → ℝ} {u u' : ℝ → EuclideanSpace ℂ n}
  {lam'' : ℝ} {u'' : EuclideanSpace ℂ n}

/-- **Second Hadamard Variation for Linear Perturbations**: for `A(t) = A₀ + (t : ℂ) • V` with
`A₀` and `V` Hermitian,
`lam'' = -2 * ∑ j ≠ i, ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)`. -/
theorem hadamard_second_variation_linear {t₀ : ℝ}
    (hA₀ : A₀.IsHermitian) (hV : V.IsHermitian)
    (heig : ∀ᶠ t : ℝ in 𝓝 t₀, (A₀ + (t : ℂ) • V).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (A₀ + (t₀ : ℂ) • V).toEuclideanLin (b j) = (μ j : ℂ) • (b j))
    (i : n) (hui : u t₀ = b i) (hlami : lam t₀ = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    lam'' = -2 * ∑ j ∈ Finset.univ.erase i,
      ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i) := by
  have h := hadamard_second_variation (isHermitian_add_real_smul hA₀ hV t₀) hV heig
    (Eventually.of_forall (hasDerivAt_linear_perturb A₀ V)) (hasDerivAt_const_matrix V t₀)
    hlam hlam' hu hu' b μ hb i hui hlami hsimple
  simpa [neg_mul] using h

/-- Positive-sign form of `hadamard_second_variation_linear` with denominator `μ i - μ j`. -/
theorem hadamard_second_variation_linear_eq_two_mul {t₀ : ℝ}
    (hA₀ : A₀.IsHermitian) (hV : V.IsHermitian)
    (heig : ∀ᶠ t : ℝ in 𝓝 t₀, (A₀ + (t : ℂ) • V).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (A₀ + (t₀ : ℂ) • V).toEuclideanLin (b j) = (μ j : ℂ) • (b j))
    (i : n) (hui : u t₀ = b i) (hlami : lam t₀ = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    lam'' = 2 * ∑ j ∈ Finset.univ.erase i,
      ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ i - μ j) := by
  have h := hadamard_second_variation_eq_add_two_mul (isHermitian_add_real_smul hA₀ hV t₀) hV heig
    (Eventually.of_forall (hasDerivAt_linear_perturb A₀ V)) (hasDerivAt_const_matrix V t₀)
    hlam hlam' hu hu' b μ hb i hui hlami hsimple
  simpa using h

/-- Specialization of `hadamard_second_variation_linear` at `t₀ = 0`, where the unperturbed matrix
is `A₀`. -/
theorem hadamard_second_variation_linear_zero
    (hA₀ : A₀.IsHermitian) (hV : V.IsHermitian)
    (heig : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (A₀ + (t : ℂ) • V).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hlam : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' 0)
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' 0)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, A₀.toEuclideanLin (b j) = (μ j : ℂ) • (b j))
    (i : n) (hui : u 0 = b i) (hlami : lam 0 = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    lam'' = -2 * ∑ j ∈ Finset.univ.erase i,
      ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i) :=
  hadamard_second_variation_linear hA₀ hV heig hlam hlam' hu hu' b μ
    (fun j ↦ by simpa using hb j) i hui hlami hsimple

/-- Positive-sign specialization of `hadamard_second_variation_linear` at `t₀ = 0`. -/
theorem hadamard_second_variation_linear_zero_eq_two_mul
    (hA₀ : A₀.IsHermitian) (hV : V.IsHermitian)
    (heig : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (A₀ + (t : ℂ) • V).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hlam : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' 0)
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' 0)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, A₀.toEuclideanLin (b j) = (μ j : ℂ) • (b j))
    (i : n) (hui : u 0 = b i) (hlami : lam 0 = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    lam'' = 2 * ∑ j ∈ Finset.univ.erase i,
      ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ i - μ j) :=
  hadamard_second_variation_linear_eq_two_mul hA₀ hV heig hlam hlam' hu hu' b μ
    (fun j ↦ by simpa using hb j) i hui hlami hsimple

end LinearSecond

end HadamardSecondVariation

/-! ### Elementary Hermitian Perturbations and Spectral-Gap Bounds -/

section EntryPerturbationBounds

variable {n : Type*} [DecidableEq n]

/-- Elementary real-symmetric Hermitian matrix unit `E_{p, q} + E_{q, p}`. -/
def symmEntryPerturb (p q : n) : Matrix n n ℂ :=
  Matrix.single p q 1 + Matrix.single q p 1

/-- Elementary purely-imaginary Hermitian matrix unit `i (E_{p, q} - E_{q, p})`. -/
def skewEntryPerturb (p q : n) : Matrix n n ℂ :=
  Complex.I • (Matrix.single p q 1 - Matrix.single q p 1)

/-- Definitional expansion of `symmEntryPerturb`. -/
theorem symmEntryPerturb_def (p q : n) :
    symmEntryPerturb p q = Matrix.single p q 1 + Matrix.single q p 1 := by
  rfl

/-- Definitional expansion of `skewEntryPerturb`. -/
theorem skewEntryPerturb_def (p q : n) :
    skewEntryPerturb p q = Complex.I • (Matrix.single p q 1 - Matrix.single q p 1) := by
  rfl

/-- Entrywise evaluation of `symmEntryPerturb p q`. -/
@[simp]
theorem symmEntryPerturb_apply (p q r s : n) :
    symmEntryPerturb p q r s =
      (if p = r ∧ q = s then 1 else 0) + (if q = r ∧ p = s then 1 else 0) := by
  simp [symmEntryPerturb, Matrix.single]

/-- Entrywise evaluation of `skewEntryPerturb p q`. -/
@[simp]
theorem skewEntryPerturb_apply (p q r s : n) :
    skewEntryPerturb p q r s =
      Complex.I * ((if p = r ∧ q = s then 1 else 0) - (if q = r ∧ p = s then 1 else 0)) := by
  simp [skewEntryPerturb, Matrix.single]

/-- `symmEntryPerturb` is symmetric in its index pair `(p, q)`. -/
theorem symmEntryPerturb_comm (p q : n) : symmEntryPerturb p q = symmEntryPerturb q p :=
  add_comm _ _

/-- Swapping indices negates `skewEntryPerturb`. -/
theorem skewEntryPerturb_swap (p q : n) : skewEntryPerturb q p = -skewEntryPerturb p q := by
  simp only [skewEntryPerturb, ← smul_neg, neg_sub]

/-- Diagonal skew entry perturbations vanish identically. -/
@[simp]
theorem skewEntryPerturb_self (p : n) : skewEntryPerturb p p = 0 := by
  simp [skewEntryPerturb]

/-- The symmetric entry perturbation `E_{p, q} + E_{q, p}` is Hermitian. -/
theorem isHermitian_symmEntryPerturb (p q : n) : (symmEntryPerturb p q).IsHermitian := by
  ext r s
  simp only [conjTranspose_apply, symmEntryPerturb_apply, star_add]
  have h1 : star (if p = s ∧ q = r then (1 : ℂ) else 0) = if q = r ∧ p = s then 1 else 0 := by
    by_cases h : p = s ∧ q = r <;> simp [h]; tauto
  have h2 : star (if q = s ∧ p = r then (1 : ℂ) else 0) = if p = r ∧ q = s then 1 else 0 := by
    by_cases h : q = s ∧ p = r <;> simp [h]; tauto
  rw [h1, h2, add_comm]

/-- The skew-imaginary entry perturbation `i (E_{p, q} - E_{q, p})` is Hermitian. -/
theorem isHermitian_skewEntryPerturb (p q : n) : (skewEntryPerturb p q).IsHermitian := by
  ext r s
  simp only [conjTranspose_apply, skewEntryPerturb_apply, star_mul', star_sub, Complex.star_def,
    Complex.conj_I]
  have h1 : (starRingEnd ℂ) (if p = s ∧ q = r then (1 : ℂ) else 0) =
      if q = r ∧ p = s then 1 else 0 := by
    by_cases h : p = s ∧ q = r <;> simp [h]; tauto
  have h2 : (starRingEnd ℂ) (if q = s ∧ p = r then (1 : ℂ) else 0) =
      if p = r ∧ q = s then 1 else 0 := by
    by_cases h : q = s ∧ p = r <;> simp [h]; tauto
  rw [h1, h2]
  ring

/-- `symmEntryPerturb p q` is always nonzero. -/
theorem symmEntryPerturb_ne_zero (p q : n) : symmEntryPerturb p q ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h p) q
  by_cases hpq : p = q
  · subst hpq; norm_num [symmEntryPerturb_apply] at h0
  · simp [symmEntryPerturb_apply, hpq] at h0

/-- `skewEntryPerturb p q` is nonzero whenever `p ≠ q`. -/
theorem skewEntryPerturb_ne_zero_of_ne {p q : n} (hpq : p ≠ q) : skewEntryPerturb p q ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h p) q
  simp [skewEntryPerturb_apply, hpq, Complex.I_ne_zero] at h0

section FintypeBounds

variable [Fintype n]

private lemma inner_single_toEuclideanLin (p q : n) (v w : EuclideanSpace ℂ n) :
    ⟪v, (Matrix.single p q (1 : ℂ)).toEuclideanLin w⟫_ℂ = star (v p) * w q := by
  rw [PiLp.inner_apply]
  have hrow : ∀ r : n, ((Matrix.single p q (1 : ℂ)).toEuclideanLin w) r =
      if p = r then w q else 0 := by
    intro r
    change ((Matrix.single p q (1 : ℂ)) *ᵥ w.ofLp) r = _
    simp only [mulVec, dotProduct, Matrix.single_apply, ite_mul, one_mul, zero_mul]
    by_cases hpr : p = r
    · subst hpr; simp
    · simp [hpr]
  simp_rw [hrow, RCLike.inner_apply, Complex.star_def]
  simp [mul_comm]

/-- Explicit bilinear evaluation of `symmEntryPerturb p q`:
`⟪v, (symmEntryPerturb p q).toEuclideanLin w⟫_ℂ = star (v p) * w q + star (v q) * w p`. -/
theorem inner_symmEntryPerturb_toEuclideanLin (p q : n) (v w : EuclideanSpace ℂ n) :
    ⟪v, (symmEntryPerturb p q).toEuclideanLin w⟫_ℂ = star (v p) * w q + star (v q) * w p := by
  rw [symmEntryPerturb_def, map_add, LinearMap.add_apply, inner_add_right,
    inner_single_toEuclideanLin, inner_single_toEuclideanLin]

/-- Explicit bilinear evaluation of `skewEntryPerturb p q`:
`⟪v, (skewEntryPerturb p q).toEuclideanLin w⟫_ℂ = I * (star (v p) * w q - star (v q) * w p)`. -/
theorem inner_skewEntryPerturb_toEuclideanLin (p q : n) (v w : EuclideanSpace ℂ n) :
    ⟪v, (skewEntryPerturb p q).toEuclideanLin w⟫_ℂ =
      Complex.I * (star (v p) * w q - star (v q) * w p) := by
  rw [skewEntryPerturb_def, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    inner_smul_right, inner_sub_right, inner_single_toEuclideanLin, inner_single_toEuclideanLin]

/-- Entrywise norm bound for `symmEntryPerturb p q`. -/
theorem norm_inner_symmEntryPerturb_le (p q : n) (v w : EuclideanSpace ℂ n) :
    ‖⟪v, (symmEntryPerturb p q).toEuclideanLin w⟫_ℂ‖ ≤ ‖v p‖ * ‖w q‖ + ‖v q‖ * ‖w p‖ := by
  rw [inner_symmEntryPerturb_toEuclideanLin]
  calc ‖star (v p) * w q + star (v q) * w p‖
      ≤ ‖star (v p) * w q‖ + ‖star (v q) * w p‖ := norm_add_le _ _
    _ = ‖v p‖ * ‖w q‖ + ‖v q‖ * ‖w p‖ := by simp

/-- Entrywise norm bound for `skewEntryPerturb p q`. -/
theorem norm_inner_skewEntryPerturb_le (p q : n) (v w : EuclideanSpace ℂ n) :
    ‖⟪v, (skewEntryPerturb p q).toEuclideanLin w⟫_ℂ‖ ≤ ‖v p‖ * ‖w q‖ + ‖v q‖ * ‖w p‖ := by
  rw [inner_skewEntryPerturb_toEuclideanLin, norm_mul, Complex.norm_I, one_mul]
  calc ‖star (v p) * w q - star (v q) * w p‖
      ≤ ‖star (v p) * w q‖ + ‖star (v q) * w p‖ := norm_sub_le _ _
    _ = ‖v p‖ * ‖w q‖ + ‖v q‖ * ‖w p‖ := by simp

/-- Delocalisation bound for `symmEntryPerturb p q`: if every entry of `v` and `w` has norm at
most `M`, then `‖⟪v, (symmEntryPerturb p q).toEuclideanLin w⟫_ℂ‖ ≤ 2 * M ^ 2`. -/
theorem norm_inner_symmEntryPerturb_le_of_entry_le (p q : n) {v w : EuclideanSpace ℂ n} {M : ℝ}
    (hv : ∀ r, ‖v r‖ ≤ M) (hw : ∀ r, ‖w r‖ ≤ M) :
    ‖⟪v, (symmEntryPerturb p q).toEuclideanLin w⟫_ℂ‖ ≤ 2 * M ^ 2 := by
  calc ‖⟪v, (symmEntryPerturb p q).toEuclideanLin w⟫_ℂ‖
      ≤ ‖v p‖ * ‖w q‖ + ‖v q‖ * ‖w p‖ := norm_inner_symmEntryPerturb_le p q v w
    _ ≤ M * M + M * M := add_le_add
        (mul_le_mul (hv p) (hw q) (norm_nonneg _) ((norm_nonneg _).trans (hv p)))
        (mul_le_mul (hv q) (hw p) (norm_nonneg _) ((norm_nonneg _).trans (hv q)))
    _ = 2 * M ^ 2 := by ring

/-- Delocalisation bound for `skewEntryPerturb p q`: if every entry of `v` and `w` has norm at
most `M`, then `‖⟪v, (skewEntryPerturb p q).toEuclideanLin w⟫_ℂ‖ ≤ 2 * M ^ 2`. -/
theorem norm_inner_skewEntryPerturb_le_of_entry_le (p q : n) {v w : EuclideanSpace ℂ n} {M : ℝ}
    (hv : ∀ r, ‖v r‖ ≤ M) (hw : ∀ r, ‖w r‖ ≤ M) :
    ‖⟪v, (skewEntryPerturb p q).toEuclideanLin w⟫_ℂ‖ ≤ 2 * M ^ 2 := by
  calc ‖⟪v, (skewEntryPerturb p q).toEuclideanLin w⟫_ℂ‖
      ≤ ‖v p‖ * ‖w q‖ + ‖v q‖ * ‖w p‖ := norm_inner_skewEntryPerturb_le p q v w
    _ ≤ M * M + M * M := add_le_add
        (mul_le_mul (hv p) (hw q) (norm_nonneg _) ((norm_nonneg _).trans (hv p)))
        (mul_le_mul (hv q) (hw p) (norm_nonneg _) ((norm_nonneg _).trans (hv q)))
    _ = 2 * M ^ 2 := by ring

/-- **Cauchy–Schwarz regularised spectral-gap bound** for the second Hadamard variation sum: if all
off-diagonal matrix elements `‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖` are bounded by `B`, then
`|2 * ∑ j ≠ i, ‖⟪b j, V (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)|` is at most
`2 * B ^ 2 * √|n| * √(∑ j ≠ i, (μ j - μ i)⁻²)`. -/
theorem abs_hadamard_second_variation_sum_le_sqrt_gap
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (V : Matrix n n ℂ) (μ : n → ℝ) (i : n)
    {B : ℝ}
    (hbound : ∀ j ∈ Finset.univ.erase i, ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ≤ B) :
    |2 * ∑ j ∈ Finset.univ.erase i, ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)| ≤
      2 * B ^ 2 * Real.sqrt (Fintype.card n : ℝ) *
        Real.sqrt (∑ j ∈ Finset.univ.erase i, ((μ j - μ i)⁻¹) ^ 2) := by
  set s := Finset.univ.erase i
  have hsum_abs :
      |∑ j ∈ s, ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)| ≤
        B ^ 2 * ∑ j ∈ s, |(μ j - μ i)⁻¹| := by
    calc |∑ j ∈ s, ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)|
        ≤ ∑ j ∈ s, |‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ s, ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 * |(μ j - μ i)⁻¹| :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ j ∈ s, B ^ 2 * |(μ j - μ i)⁻¹| :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hbound j hj) 2) (abs_nonneg _)
      _ = B ^ 2 * ∑ j ∈ s, |(μ j - μ i)⁻¹| := (Finset.mul_sum _ _ _).symm
  have hcs : ∑ j ∈ s, |(μ j - μ i)⁻¹| ≤
      Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (∑ j ∈ s, ((μ j - μ i)⁻¹) ^ 2) := by
    have hsq : (∑ j ∈ s, |(μ j - μ i)⁻¹|) ^ 2 ≤
        (s.card : ℝ) * ∑ j ∈ s, ((μ j - μ i)⁻¹) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun j ↦ |(μ j - μ i)⁻¹|)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using h
    have hcard : (s.card : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Finset.card_le_univ s
    have hsq' : (∑ j ∈ s, |(μ j - μ i)⁻¹|) ^ 2 ≤
        (Fintype.card n : ℝ) * ∑ j ∈ s, ((μ j - μ i)⁻¹) ^ 2 :=
      hsq.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    calc ∑ j ∈ s, |(μ j - μ i)⁻¹|
        = Real.sqrt ((∑ j ∈ s, |(μ j - μ i)⁻¹|) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
      _ ≤ Real.sqrt ((Fintype.card n : ℝ) * ∑ j ∈ s, ((μ j - μ i)⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt hsq'
      _ = Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (∑ j ∈ s, ((μ j - μ i)⁻¹) ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |∑ j ∈ s, ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ^ 2 / (μ j - μ i)|
      ≤ 2 * (B ^ 2 * ∑ j ∈ s, |(μ j - μ i)⁻¹|) :=
        mul_le_mul_of_nonneg_left hsum_abs (by norm_num)
    _ ≤ 2 * (B ^ 2 * (Real.sqrt (Fintype.card n : ℝ) *
          Real.sqrt (∑ j ∈ s, ((μ j - μ i)⁻¹) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg B)) (by norm_num)
    _ = 2 * B ^ 2 * Real.sqrt (Fintype.card n : ℝ) *
          Real.sqrt (∑ j ∈ s, ((μ j - μ i)⁻¹) ^ 2) := by ring

/-- Regularised spectral-gap upper bound on `|lam''|` for a linear Hermitian perturbation
`t ↦ A₀ + (t : ℂ) • V`. -/
theorem abs_hadamard_second_variation_linear_le_sqrt_gap {A₀ V : Matrix n n ℂ} {lam lam' : ℝ → ℝ}
    {u u' : ℝ → EuclideanSpace ℂ n} {t₀ : ℝ} {lam'' : ℝ} {u'' : EuclideanSpace ℂ n}
    (hA₀ : A₀.IsHermitian) (hV : V.IsHermitian)
    (heig : ∀ᶠ t : ℝ in 𝓝 t₀, (A₀ + (t : ℂ) • V).toEuclideanLin (u t) = (lam t : ℂ) • (u t))
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (A₀ + (t₀ : ℂ) • V).toEuclideanLin (b j) = (μ j : ℂ) • (b j))
    (i : n) (hui : u t₀ = b i) (hlami : lam t₀ = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i)
    {B : ℝ}
    (hbound : ∀ j ∈ Finset.univ.erase i, ‖⟪b j, V.toEuclideanLin (b i)⟫_ℂ‖ ≤ B) :
    |lam''| ≤ 2 * B ^ 2 * Real.sqrt (Fintype.card n : ℝ) *
      Real.sqrt (∑ j ∈ Finset.univ.erase i, ((μ j - μ i)⁻¹) ^ 2) := by
  rw [hadamard_second_variation_linear hA₀ hV heig hlam hlam' hu hu' b μ hb i hui hlami hsimple,
    neg_mul, abs_neg]
  exact abs_hadamard_second_variation_sum_le_sqrt_gap b V μ i hbound

end FintypeBounds

end EntryPerturbationBounds

/-! ### Concrete `2 × 2` Verification Witness -/

section HadamardVariationWitness

private def witnessEigvec (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(((1 + Real.sqrt (1 + t ^ 2)) / 2 : ℝ) : ℂ), ((t / 2 : ℝ) : ℂ)]

private lemma witnessA_eq_add_smul (t : ℝ) :
    Matrix.of ![![(1 : ℂ), (t : ℂ)], ![(t : ℂ), (-1 : ℂ)]] =
      Matrix.diagonal ![(1 : ℂ), -1] + (t : ℂ) • symmEntryPerturb (0 : Fin 2) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma witnessA_isHermitian_zero : (Matrix.diagonal ![(1 : ℂ), -1]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma witnessEigvec_zero : witnessEigvec 0 = EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  ext k; fin_cases k <;> simp [witnessEigvec, EuclideanSpace.basisFun_apply]

private lemma witnessA_eigvec (t : ℝ) :
    (Matrix.diagonal ![(1 : ℂ), -1] + (t : ℂ) • symmEntryPerturb (0 : Fin 2) 1).toEuclideanLin
        (witnessEigvec t) =
      (Real.sqrt (1 + t ^ 2) : ℂ) • (witnessEigvec t) := by
  rw [← witnessA_eq_add_smul t]
  have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  ext k
  change (Matrix.of ![![(1 : ℂ), (t : ℂ)], ![(t : ℂ), (-1 : ℂ)]] *ᵥ (witnessEigvec t).ofLp) k =
    ((Real.sqrt (1 + t ^ 2) : ℂ) • (witnessEigvec t)) k
  refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ Fin.elim0 i) k
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, witnessEigvec, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    norm_cast; nlinarith [hsq]
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, witnessEigvec, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    norm_cast; simp only [Int.cast_negSucc, zero_add]; ring

private lemma hasDerivAt_witnessEigval (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (1 : ℝ))
  convert h1.sqrt (by positivity) using 1
  field_simp

private lemma hasDerivAt_witnessEigval_deriv_zero :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) 1 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).div (hasDerivAt_witnessEigval 0) (by simp)
  convert h using 1
  · rfl
  · norm_num

private lemma hasDerivAt_toLp_finTwo {f₀ f₁ : ℝ → ℂ} {f₀' f₁' : ℂ} {t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![f₀ s, f₁ s] : ℝ → EuclideanSpace ℂ (Fin 2))
      (WithLp.toLp 2 ![f₀', f₁']) t := by
  have hpi : HasDerivAt (fun s : ℝ ↦ ![f₀ s, f₁ s]) ![f₀', f₁'] t :=
    hasDerivAt_pi.mpr fun k ↦ Fin.cases h0 (Fin.cases h1 fun i ↦ Fin.elim0 i) k
  let e : (Fin 2 → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℂ)).symm.toContinuousLinearEquiv
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

private lemma hasDerivAt_witnessEigvec (t : ℝ) :
    HasDerivAt witnessEigvec
      (WithLp.toLp 2 ![((t / (2 * Real.sqrt (1 + t ^ 2)) : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) t := by
  have hf0 : HasDerivAt (fun s : ℝ ↦ (1 + Real.sqrt (1 + s ^ 2)) / 2)
      (t / (2 * Real.sqrt (1 + t ^ 2))) t := by
    convert ((hasDerivAt_witnessEigval t).const_add (1 : ℝ)).div_const (2 : ℝ) using 1
    ring
  have hf1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  exact hasDerivAt_toLp_finTwo (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf0)
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf1)

private lemma hasDerivAt_witnessEigvec_deriv_zero :
    HasDerivAt
      (fun t : ℝ ↦
        (WithLp.toLp 2 ![((t / (2 * Real.sqrt (1 + t ^ 2)) : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] :
          EuclideanSpace ℂ (Fin 2)))
      (WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ), 0]) 0 := by
  have hf0 : HasDerivAt (fun t : ℝ ↦ t / (2 * Real.sqrt (1 + t ^ 2))) (1 / 2 : ℝ) 0 := by
    convert hasDerivAt_witnessEigval_deriv_zero.div_const (2 : ℝ) using 1
    ext t; ring
  exact hasDerivAt_toLp_finTwo (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hf0)
    (hasDerivAt_const 0 ((1 / 2 : ℝ) : ℂ))

/-- Concrete `2 × 2` verification of the first Hadamard variation formula at `t₀ = 0` for
`A(t) = [[1, t], [t, -1]]` with top eigenvalue `λ(t) = √(1 + t²)`: both direct differentiation and
the Hellmann–Feynman formula give `λ'(0) = 0`. -/
theorem hadamard_first_variation_witness_finTwo :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) 0 0 ∧
      (⟪EuclideanSpace.basisFun (Fin 2) ℂ 0,
        (symmEntryPerturb (0 : Fin 2) 1).toEuclideanLin
          (EuclideanSpace.basisFun (Fin 2) ℂ 0)⟫_ℂ).re = 0 := by
  have hlam0 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) 0 0 := by
    simpa using hasDerivAt_witnessEigval 0
  have hnorm0 : ‖witnessEigvec 0‖ = 1 := by
    rw [witnessEigvec_zero]; exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  have hvar := hadamard_first_variation_linear witnessA_isHermitian_zero
    (isHermitian_symmEntryPerturb (0 : Fin 2) 1) (Eventually.of_forall witnessA_eigvec)
    hlam0 (hasDerivAt_witnessEigvec 0) hnorm0
  rw [witnessEigvec_zero] at hvar
  exact ⟨hlam0, hvar.symm⟩

/-- Concrete `2 × 2` verification of the second Hadamard variation formula at `t₀ = 0` for
`A(t) = [[1, t], [t, -1]]` with top eigenvalue `λ(t) = √(1 + t²)`: both direct differentiation and
the second Hadamard variation formula yield `λ''(0) = 1`. -/
theorem hadamard_second_variation_witness_finTwo :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) 1 0 ∧
      -2 * ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ‖⟪EuclideanSpace.basisFun (Fin 2) ℂ j,
          (symmEntryPerturb (0 : Fin 2) 1).toEuclideanLin
            (EuclideanSpace.basisFun (Fin 2) ℂ 0)⟫_ℂ‖ ^ 2 /
          ((![(1 : ℝ), -1] : Fin 2 → ℝ) j - (![(1 : ℝ), -1] : Fin 2 → ℝ) 0) = 1 := by
  have hb : ∀ j : Fin 2,
      (Matrix.diagonal ![(1 : ℂ), -1]).toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℂ j) =
        ((![(1 : ℝ), -1] : Fin 2 → ℝ) j : ℂ) • (EuclideanSpace.basisFun (Fin 2) ℂ j) := by
    intro j; ext k
    change (Matrix.diagonal ![(1 : ℂ), -1] *ᵥ (EuclideanSpace.basisFun (Fin 2) ℂ j).ofLp) k = _
    fin_cases j <;> fin_cases k <;> simp [mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  have hsimple : ∀ j ≠ (0 : Fin 2),
      (![(1 : ℝ), -1] : Fin 2 → ℝ) j ≠ (![(1 : ℝ), -1] : Fin 2 → ℝ) 0 := by
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · norm_num
  have hvar := hadamard_second_variation_linear_zero witnessA_isHermitian_zero
    (isHermitian_symmEntryPerturb (0 : Fin 2) 1) (Eventually.of_forall witnessA_eigvec)
    (Eventually.of_forall hasDerivAt_witnessEigval) hasDerivAt_witnessEigval_deriv_zero
    (Eventually.of_forall hasDerivAt_witnessEigvec) hasDerivAt_witnessEigvec_deriv_zero
    (EuclideanSpace.basisFun (Fin 2) ℂ) ![(1 : ℝ), -1] hb 0 witnessEigvec_zero (by simp) hsimple
  exact ⟨hasDerivAt_witnessEigval_deriv_zero, hvar.symm⟩

end HadamardVariationWitness

end Matrix

end
