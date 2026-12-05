/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PaperLib.Analysis.Matrix.HadamardVariation
import PaperLib.Analysis.Matrix.HermitianSpectralCount
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Observable Expectation Derivatives and Projector-Trace Singularity Cancellation

This module develops first-order variational formulas for observable expectations and block spectral
projector traces of differentiable matrix families acting on `EuclideanSpace ℂ n`:

1. **First-order observable expectation derivative**
   (`PaperLib.Matrix.hasDerivAt_inner_eigenvector_observable`,
   `PaperLib.Matrix.deriv_inner_eigenvector_observable`): derivative of
   `t ↦ (⟪u t, A (u t)⟫_ℂ).re` along a simple unit eigenvector curve.
2. **Pairwise cancellation of internal perturbation terms**
   (`PaperLib.Matrix.sum_observable_deriv_eq_external`): cancellation of all `(i, j) ∈ S × S`
   terms when summing over `S : Finset n` for Hermitian `A` and `D`.
3. **Analytic projector-trace derivative cancellation** (`PaperLib.Matrix.spectralBlockProj`,
   `PaperLib.Matrix.hasDerivAt_trace_spectralProj_mul`,
   `PaperLib.Matrix.deriv_trace_spectralProj_mul`,
   `PaperLib.Matrix.hasDerivAt_trace_const_proj_mul_zero`,
   `PaperLib.Matrix.deriv_trace_const_proj_mul_zero`): exact derivative of
   `t ↦ ((P t * A).trace).re` under only inter-block separation `∀ i ∈ S, ∀ k ∉ S, μ i ≠ μ k`,
   allowing arbitrary degeneracies inside `S`, plus locally constant vanishing.
4. **Concrete `Fin 3` witness**
   (`PaperLib.Matrix.observable_deriv_and_projector_trace_witness_finThree`): explicit `3 × 3`
   family exhibiting `2 / ε` per-level blowup alongside constant derivative `2` of the block
   projector trace (including at the degenerate limit `ε = 0`).

## Main definitions

- `PaperLib.Matrix.spectralBlockProj`: orthogonal spectral projector onto the subspace spanned by
  `{b i | i ∈ S}` for an orthonormal basis `b`.

## Main results

- `PaperLib.Matrix.hasDerivAt_inner_eigenvector_observable`,
  `PaperLib.Matrix.deriv_inner_eigenvector_observable`: first-order derivative of a Hermitian
  observable expectation along a simple unit eigenvector curve.
- `PaperLib.Matrix.sum_observable_deriv_eq_external`: pairwise cancellation of internal
  perturbation terms over `S × S`.
- `PaperLib.Matrix.spectralBlockProj_def`, `PaperLib.Matrix.spectralBlockProj_empty`,
  `PaperLib.Matrix.spectralBlockProj_conjTranspose`,
  `PaperLib.Matrix.isStarProjection_spectralBlockProj`,
  `PaperLib.Matrix.isHermitian_spectralBlockProj`, `PaperLib.Matrix.spectralBlockProj_mul_self`,
  `PaperLib.Matrix.trace_spectralBlockProj`, `PaperLib.Matrix.toEuclideanLin_spectralBlockProj`,
  `PaperLib.Matrix.toEuclideanLin_spectralBlockProj_basis`,
  `PaperLib.Matrix.spectralBlockProj_univ`, `PaperLib.Matrix.trace_spectralBlockProj_mul`:
  algebraic, linear-operator, and trace identities for block spectral projectors.
- `PaperLib.Matrix.hasDerivAt_trace_const_proj_mul_zero`,
  `PaperLib.Matrix.deriv_trace_const_proj_mul_zero`: vanishing derivative for locally constant
  projectors.
- `PaperLib.Matrix.hasDerivAt_trace_spectralProj_mul`,
  `PaperLib.Matrix.deriv_trace_spectralProj_mul`: analytic projector-trace derivative under
  inter-block spectral separation.
- `PaperLib.Matrix.observable_deriv_and_projector_trace_witness_finThree`: concrete `3 × 3`
  avoided-crossing and projector-trace cancellation witness.

## References

- Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, 1995.
  DOI `10.1007/978-3-642-66282-9`.
- Rajendra Bhatia, *Matrix Analysis*, Springer, 1997.
  DOI `10.1007/978-1-4612-0653-8`.
- Franz Rellich, *Störungstheorie der Spektralzerlegung*, Mathematische Annalen, 1937.
  DOI `10.1007/bf01571652`.
- Lynn C. Rogers, *Derivatives of eigenvalues and eigenvectors*, AIAA Journal, 1970.
  DOI `10.2514/3.5795`.
- Durbha V. Murthy and Raphael T. Haftka, *Derivatives of eigenvalues and eigenvectors of a
  general complex matrix*, International Journal for Numerical Methods in Engineering, 1988.
  DOI `10.1002/nme.1620260202`.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Private Calculus, Hermitian, and Trace Helpers -/

private lemma inner_toEuclideanLin_left_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (v w : EuclideanSpace ℂ n) :
    ⟪v, M.toEuclideanLin w⟫_ℂ = ⟪M.toEuclideanLin v, w⟫_ℂ :=
  ((isSymmetric_toEuclideanLin_iff.mpr hM) v w).symm

private lemma hasDerivAt_matrix_iff {n : Type*} [Finite n] {F : ℝ → Matrix n n ℂ}
    {F' : Matrix n n ℂ} {θ₀ : ℝ} :
    HasDerivAt F F' θ₀ ↔ ∀ i j : n, HasDerivAt (fun t ↦ F t i j) (F' i j) θ₀ := by
  have := Fintype.ofFinite n
  open scoped Matrix.Norms.Elementwise in
  exact ⟨fun h i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j,
    fun h ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j⟩

private lemma hasDerivAt_ofReal {f : ℝ → ℝ} {f' θ : ℝ} (hf : HasDerivAt f f' θ) :
    HasDerivAt (fun t ↦ (f t : ℂ)) (f' : ℂ) θ := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hf

private lemma hasDerivAt_matrix_mul {n : Type*} [Fintype n] {F G : ℝ → Matrix n n ℂ}
    {F' G' : Matrix n n ℂ} {θ₀ : ℝ} (hF : HasDerivAt F F' θ₀) (hG : HasDerivAt G G' θ₀) :
    HasDerivAt (fun t ↦ F t * G t) (F' * G θ₀ + F θ₀ * G') θ₀ := by
  rw [hasDerivAt_matrix_iff] at hF hG ⊢
  intro i j
  have hsum : HasDerivAt (fun t ↦ ∑ k : n, F t i k * G t k j)
      (∑ k : n, (F' i k * G θ₀ k j + F θ₀ i k * G' k j)) θ₀ :=
    HasDerivAt.fun_sum fun k _ ↦ (hF i k).mul (hG k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_matrix_conjTranspose {n : Type*} [Finite n] {F : ℝ → Matrix n n ℂ}
    {F' : Matrix n n ℂ} {θ₀ : ℝ} (hF : HasDerivAt F F' θ₀) :
    HasDerivAt (fun t ↦ (F t)ᴴ) F'ᴴ θ₀ := by
  rw [hasDerivAt_matrix_iff] at hF ⊢
  intro i j
  simpa only [conjTranspose_apply, Complex.star_def, Function.comp_def,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ₀ (hF j i)

private lemma hasDerivAt_trace_mul_re {n : Type*} [Fintype n] {P : ℝ → Matrix n n ℂ}
    {P' A : Matrix n n ℂ} {θ₀ : ℝ} (hP : HasDerivAt P P' θ₀) :
    HasDerivAt (fun t ↦ ((P t * A).trace).re) (((P' * A).trace).re) θ₀ := by
  rw [hasDerivAt_matrix_iff] at hP
  have hdiag : ∀ i : n, HasDerivAt (fun t ↦ (P t * A) i i) ((P' * A) i i) θ₀ := fun i ↦ by
    simpa only [Matrix.mul_apply] using HasDerivAt.fun_sum fun k _ ↦ (hP i k).mul_const (A k i)
  have htr : HasDerivAt (fun t ↦ (P t * A).trace) (P' * A).trace θ₀ := by
    simpa only [trace, diag_apply] using HasDerivAt.fun_sum fun i _ ↦ hdiag i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ htr

private lemma trace_eq_sum_inner_orthonormalBasis {n : Type*} [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (X : Matrix n n ℂ) :
    X.trace = ∑ r : n, ⟪b r, X.toEuclideanLin (b r)⟫_ℂ := by
  let e := EuclideanSpace.basisFun n ℂ
  have hdiag : X.trace = ∑ a : n, ⟪e a, X.toEuclideanLin (e a)⟫_ℂ := by
    simp only [trace, diag_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e, EuclideanSpace.basisFun_apply, dotProduct, mulVec, Pi.single_apply]
  rw [hdiag]
  simp_rw [fun a ↦ (b.sum_inner_mul_inner (e a) (X.toEuclideanLin (e a))).symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hadj : ∀ a : n, ⟪e a, b r⟫_ℂ * ⟪b r, X.toEuclideanLin (e a)⟫_ℂ =
      ⟪Xᴴ.toEuclideanLin (b r), e a⟫_ℂ * ⟪e a, b r⟫_ℂ := fun a ↦ by
    rw [mul_comm, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  simp_rw [hadj]
  rw [e.sum_inner_mul_inner, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-! ### 1. First-Order Observable Expectation Derivative -/

section ObservableExpectationDeriv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **First-order observable expectation derivative**: along a differentiable unit-norm simple
eigenvector branch `u` of `M`, the derivative at `θ₀` of the Hermitian observable expectation
`t ↦ (⟪u t, A (u t)⟫_ℂ).re` is
`2 * (∑ j ∈ Finset.univ.erase i, ⟪b i, A (b j)⟫_ℂ * ⟪b j, M' (b i)⟫_ℂ / (μ i - μ j)).re`. -/
theorem hasDerivAt_inner_eigenvector_observable
    {M : ℝ → Matrix n n ℂ} {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℂ n} {θ₀ : ℝ}
    {M' : Matrix n n ℂ} {lam' : ℝ} {u' : EuclideanSpace ℂ n} {A : Matrix n n ℂ}
    (hHerm : (M θ₀).IsHermitian) (hA : A.IsHermitian)
    (heig : ∀ᶠ t in 𝓝 θ₀, (M t).toEuclideanLin (u t) = (lam t : ℂ) • u t)
    (hnorm : ∀ᶠ t in 𝓝 θ₀, ‖u t‖ = 1)
    (hM : HasDerivAt M M' θ₀) (hlam : HasDerivAt lam lam' θ₀) (hu : HasDerivAt u u' θ₀)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (M θ₀).toEuclideanLin (b j) = (μ j : ℂ) • b j)
    (i : n) (hui : u θ₀ = b i) (hlami : lam θ₀ = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    HasDerivAt (fun t ↦ (⟪u t, A.toEuclideanLin (u t)⟫_ℂ).re)
      (2 * (∑ j ∈ Finset.univ.erase i,
        ⟪b i, A.toEuclideanLin (b j)⟫_ℂ * ⟪b j, M'.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ j : ℝ) : ℂ)).re) θ₀ := by
  let L : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
    (toEuclideanCLM (n := n) (𝕜 := ℂ) A).restrictScalars ℝ
  have hinner : HasDerivAt (fun t ↦ ⟪u t, A.toEuclideanLin (u t)⟫_ℂ)
      (⟪u θ₀, A.toEuclideanLin u'⟫_ℂ + ⟪u', A.toEuclideanLin (u θ₀)⟫_ℂ) θ₀ := by
    simpa only [L, ContinuousLinearMap.coe_restrictScalars', Function.comp_def,
      toEuclideanCLM_apply] using hu.inner ℂ (L.hasFDerivAt.comp_hasDerivAt θ₀ hu)
  have hre : HasDerivAt (fun t ↦ (⟪u t, A.toEuclideanLin (u t)⟫_ℂ).re)
      (⟪u θ₀, A.toEuclideanLin u'⟫_ℂ + ⟪u', A.toEuclideanLin (u θ₀)⟫_ℂ).re θ₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ hinner
  have hconj : ⟪u', A.toEuclideanLin (u θ₀)⟫_ℂ = starRingEnd ℂ ⟪u θ₀, A.toEuclideanLin u'⟫_ℂ := by
    rw [inner_toEuclideanLin_left_of_isHermitian hA, inner_conj_symm]
  have hnorm_one : (fun t ↦ ⟪u t, u t⟫_ℂ) =ᶠ[𝓝 θ₀] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hnorm] with t ht; rw [inner_self_eq_norm_sq_to_K, ht]; norm_num
  have hsum_zero : ⟪u θ₀, u'⟫_ℂ + ⟪u', u θ₀⟫_ℂ = 0 :=
    (hu.inner ℂ hu).unique ((hasDerivAt_const θ₀ (1 : ℂ)).congr_of_eventuallyEq hnorm_one)
  have hre_ui : (⟪b i, u'⟫_ℂ).re = 0 := by
    have hre0 := congrArg Complex.re hsum_zero
    have hc : ⟪u', u θ₀⟫_ℂ = starRingEnd ℂ ⟪u θ₀, u'⟫_ℂ := (inner_conj_symm _ _).symm
    rw [Complex.add_re, hc, Complex.conj_re, hui, Complex.zero_re] at hre0; linarith
  have hAii_im : (⟪b i, A.toEuclideanLin (b i)⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, inner_toEuclideanLin_left_of_isHermitian hA])
  have hparseval : ⟪u θ₀, A.toEuclideanLin u'⟫_ℂ =
      ⟪b i, A.toEuclideanLin (b i)⟫_ℂ * ⟪b i, u'⟫_ℂ + ∑ j ∈ Finset.univ.erase i,
        ⟪b i, A.toEuclideanLin (b j)⟫_ℂ * ⟪b j, M'.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ j : ℝ) : ℂ) := by
    rw [hui, inner_toEuclideanLin_left_of_isHermitian hA,
      ← b.sum_inner_mul_inner (A.toEuclideanLin (b i)) u',
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [← inner_toEuclideanLin_left_of_isHermitian hA]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : μ j ≠ lam θ₀ := hlami ▸ hsimple j (Finset.ne_of_mem_erase hj)
      have hdu := inner_eigenvector_deriv_of_ne hHerm heig hM hlam hu (hb j) hne
      rw [hui, hlami] at hdu
      rw [← inner_toEuclideanLin_left_of_isHermitian hA, hdu, mul_div_assoc']
  have hdiag_re : (⟪b i, A.toEuclideanLin (b i)⟫_ℂ * ⟪b i, u'⟫_ℂ).re = 0 := by
    rw [Complex.mul_re, hAii_im, hre_ui]; ring
  have hval : (⟪u θ₀, A.toEuclideanLin u'⟫_ℂ + ⟪u', A.toEuclideanLin (u θ₀)⟫_ℂ).re =
      2 * (∑ j ∈ Finset.univ.erase i,
        ⟪b i, A.toEuclideanLin (b j)⟫_ℂ * ⟪b j, M'.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ j : ℝ) : ℂ)).re := by
    rw [Complex.add_re, hconj, Complex.conj_re, hparseval, Complex.add_re, hdiag_re, zero_add]; ring
  simpa only [hval] using hre

/-- `deriv` specialization of `PaperLib.Matrix.hasDerivAt_inner_eigenvector_observable`. -/
theorem deriv_inner_eigenvector_observable
    {M : ℝ → Matrix n n ℂ} {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℂ n} {θ₀ : ℝ}
    {M' : Matrix n n ℂ} {lam' : ℝ} {u' : EuclideanSpace ℂ n} {A : Matrix n n ℂ}
    (hHerm : (M θ₀).IsHermitian) (hA : A.IsHermitian)
    (heig : ∀ᶠ t in 𝓝 θ₀, (M t).toEuclideanLin (u t) = (lam t : ℂ) • u t)
    (hnorm : ∀ᶠ t in 𝓝 θ₀, ‖u t‖ = 1)
    (hM : HasDerivAt M M' θ₀) (hlam : HasDerivAt lam lam' θ₀) (hu : HasDerivAt u u' θ₀)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (M θ₀).toEuclideanLin (b j) = (μ j : ℂ) • b j)
    (i : n) (hui : u θ₀ = b i) (hlami : lam θ₀ = μ i) (hsimple : ∀ j ≠ i, μ j ≠ μ i) :
    deriv (fun t ↦ (⟪u t, A.toEuclideanLin (u t)⟫_ℂ).re) θ₀ =
      2 * (∑ j ∈ Finset.univ.erase i,
        ⟪b i, A.toEuclideanLin (b j)⟫_ℂ * ⟪b j, M'.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ j : ℝ) : ℂ)).re :=
  (hasDerivAt_inner_eigenvector_observable hHerm hA heig hnorm hM hlam hu b μ hb i hui hlami
    hsimple).deriv

end ObservableExpectationDeriv

/-! ### 2. Pairwise Cancellation of Internal Perturbation Terms -/

section PairwiseCancellation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Pairwise cancellation of internal perturbation terms**: when summing the first-order
observable expectation derivative over any subset `S : Finset n` for Hermitian matrices `A` and
`D`, all internal pairs `(i, j) ∈ S × S` cancel pairwise, leaving only external transitions
`i ∈ S`, `k ∈ Finset.univ \ S`. -/
theorem sum_observable_deriv_eq_external
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    {A D : Matrix n n ℂ} (hA : A.IsHermitian) (hD : D.IsHermitian)
    (μ : n → ℝ) (S : Finset n) :
    ∑ i ∈ S, 2 * (∑ j ∈ Finset.univ.erase i,
      ⟪b i, A.toEuclideanLin (b j)⟫_ℂ * ⟪b j, D.toEuclideanLin (b i)⟫_ℂ /
        ((μ i - μ j : ℝ) : ℂ)).re =
      2 * (∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
        ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, D.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ k : ℝ) : ℂ)).re := by
  let g : n → n → ℝ := fun i j ↦
    (⟪b i, A.toEuclideanLin (b j)⟫_ℂ * ⟪b j, D.toEuclideanLin (b i)⟫_ℂ /
      ((μ i - μ j : ℝ) : ℂ)).re
  have hanti : ∀ i j : n, g j i = -g i j := fun i j ↦ by
    have hAij : ⟪b j, A.toEuclideanLin (b i)⟫_ℂ =
        starRingEnd ℂ ⟪b i, A.toEuclideanLin (b j)⟫_ℂ := by
      rw [inner_toEuclideanLin_left_of_isHermitian hA, inner_conj_symm]
    have hDij : ⟪b i, D.toEuclideanLin (b j)⟫_ℂ =
        starRingEnd ℂ ⟪b j, D.toEuclideanLin (b i)⟫_ℂ := by
      rw [inner_toEuclideanLin_left_of_isHermitian hD, inner_conj_symm]
    have hden : ((μ j - μ i : ℝ) : ℂ) = -starRingEnd ℂ ((μ i - μ j : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal]; push_cast; ring
    simp only [g, hAij, hDij, hden, ← map_mul, div_neg, ← map_div₀, Complex.neg_re,
      Complex.conj_re]
  have hdiag : ∀ i : n, g i i = 0 := fun i ↦ by linarith [hanti i i]
  have hinter : ∑ i ∈ S, ∑ j ∈ S.erase i, g i j = 0 := by
    have hfull : ∑ i ∈ S, ∑ j ∈ S, g i j = 0 := by
      have hswap : ∑ i ∈ S, ∑ j ∈ S, g i j = -∑ i ∈ S, ∑ j ∈ S, g i j := by
        calc ∑ i ∈ S, ∑ j ∈ S, g i j = ∑ j ∈ S, ∑ i ∈ S, g i j := Finset.sum_comm
          _ = ∑ j ∈ S, ∑ i ∈ S, -g j i :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hanti j i]
          _ = -∑ j ∈ S, ∑ i ∈ S, g j i := by simp only [Finset.sum_neg_distrib]
      linarith
    have herase : ∀ i ∈ S, ∑ j ∈ S.erase i, g i j = ∑ j ∈ S, g i j := fun i hi ↦ by
      rw [← Finset.add_sum_erase S (g i) hi, hdiag i, zero_add]
    rw [Finset.sum_congr rfl herase, hfull]
  have hsplit : ∀ i ∈ S,
      ∑ j ∈ Finset.univ.erase i, g i j = ∑ j ∈ S.erase i, g i j + ∑ k ∈ Finset.univ \ S, g i k := by
    intro i hi
    have hdisj : Disjoint (S.erase i) (Finset.univ \ S) := Finset.disjoint_left.mpr fun x hxS hxC ↦
      (Finset.mem_sdiff.mp hxC).2 (Finset.mem_of_mem_erase hxS)
    have hunion : S.erase i ∪ (Finset.univ \ S) = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, trivial⟩) fun h2 ↦ ⟨fun heq ↦ h2 (heq ▸ hi), trivial⟩,
        fun ⟨hx, _⟩ ↦ by by_cases hxS : x ∈ S; exacts [Or.inl ⟨hx, hxS⟩, Or.inr hxS]⟩
    rw [← hunion, Finset.sum_union hdisj]
  calc ∑ i ∈ S, 2 * (∑ j ∈ Finset.univ.erase i,
        ⟪b i, A.toEuclideanLin (b j)⟫_ℂ * ⟪b j, D.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ j : ℝ) : ℂ)).re
      = 2 * ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, g i j := by
        simp only [← Finset.mul_sum, Complex.re_sum, g]
    _ = 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, g i j + ∑ i ∈ S, ∑ k ∈ Finset.univ \ S, g i k) := by
        rw [← Finset.sum_add_distrib]; exact congrArg (2 * ·) (Finset.sum_congr rfl hsplit)
    _ = 2 * (∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
        ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, D.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ k : ℝ) : ℂ)).re := by
        rw [hinter, zero_add]; simp only [Complex.re_sum, g]

end PairwiseCancellation

/-! ### 3. Block Spectral Projector API -/

section SpectralBlockProjector

variable {n : Type*} [Fintype n]

/-- Orthogonal spectral projector onto the subspace spanned by `{b i | i ∈ S}` for an
orthonormal basis `b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)`. -/
def spectralBlockProj (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (S : Finset n) :
    Matrix n n ℂ :=
  ∑ i ∈ S, vecMulVec (b i).ofLp (star (b i).ofLp)

/-- Definitional formula for `PaperLib.Matrix.spectralBlockProj`. -/
theorem spectralBlockProj_def (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (S : Finset n) :
    spectralBlockProj b S = ∑ i ∈ S, vecMulVec (b i).ofLp (star (b i).ofLp) := by rfl

@[simp, grind =]
theorem spectralBlockProj_empty (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    spectralBlockProj b ∅ = 0 := by simp [spectralBlockProj_def]

@[simp, grind =]
theorem spectralBlockProj_conjTranspose (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) :
    (spectralBlockProj b S)ᴴ = spectralBlockProj b S := by
  rw [spectralBlockProj_def, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [conjTranspose_vecMulVec]

/-- Every block spectral projector `PaperLib.Matrix.spectralBlockProj b S` is an orthogonal
projection (`IsStarProjection`). -/
theorem isStarProjection_spectralBlockProj (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) : IsStarProjection (spectralBlockProj b S) := by
  classical
  have hsum : spectralBlockProj b S =
      ∑ i : S, vecMulVec (b i.1).ofLp (star (b i.1).ofLp) := by
    rw [spectralBlockProj_def, ← Finset.sum_coe_sort S]
  rw [hsum]
  exact isStarProjection_sum_vecMulVec (b.orthonormal.comp Subtype.val Subtype.val_injective)

/-- Every block spectral projector `PaperLib.Matrix.spectralBlockProj b S` is Hermitian. -/
theorem isHermitian_spectralBlockProj (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) : (spectralBlockProj b S).IsHermitian :=
  (isStarProjection_spectralBlockProj b S).isHermitian

@[simp, grind =]
theorem spectralBlockProj_mul_self (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) :
    spectralBlockProj b S * spectralBlockProj b S = spectralBlockProj b S :=
  (isStarProjection_spectralBlockProj b S).isIdempotentElem.eq

@[simp, grind =]
theorem trace_spectralBlockProj (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (S : Finset n) :
    (spectralBlockProj b S).trace = (S.card : ℂ) := by
  rw [spectralBlockProj_def, trace_sum]
  have hterm : ∀ i ∈ S, (vecMulVec (b i).ofLp (star (b i).ofLp)).trace = (1 : ℂ) := fun i _ ↦ by
    rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

section LinearMapAction

variable [DecidableEq n]

/-- Linear-operator action of `PaperLib.Matrix.spectralBlockProj b S` on `EuclideanSpace ℂ n`. -/
theorem toEuclideanLin_spectralBlockProj (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) (x : EuclideanSpace ℂ n) :
    (spectralBlockProj b S).toEuclideanLin x = ∑ i ∈ S, ⟪b i, x⟫_ℂ • b i := by
  ext a
  change ((spectralBlockProj b S) *ᵥ x.ofLp) a = (∑ i ∈ S, ⟪b i, x⟫_ℂ • b i).ofLp a
  rw [spectralBlockProj_def, sum_mulVec]
  simp only [vecMulVec_mulVec, op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, WithLp.ofLp_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]

@[simp, grind =]
theorem toEuclideanLin_spectralBlockProj_basis (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) (j : n) :
    (spectralBlockProj b S).toEuclideanLin (b j) = if j ∈ S then b j else 0 := by
  rw [toEuclideanLin_spectralBlockProj]
  have hinner : ∀ i ∈ S, ⟪b i, b j⟫_ℂ • b i = if i = j then b j else 0 := fun i _ ↦ by
    by_cases hij : i = j
    · subst hij; rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    · rw [b.orthonormal.2 hij]; simp [hij]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']

@[simp, grind =]
theorem spectralBlockProj_univ (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    spectralBlockProj b Finset.univ = 1 := by
  apply toEuclideanLin.injective; ext x
  rw [toEuclideanLin_spectralBlockProj, toLpLin_one, LinearMap.id_apply, b.sum_repr']

/-- The trace of `spectralBlockProj b S * A` equals `∑ i ∈ S, ⟪b i, A (b i)⟫_ℂ`. -/
theorem trace_spectralBlockProj_mul (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (S : Finset n) (A : Matrix n n ℂ) :
    (spectralBlockProj b S * A).trace = ∑ i ∈ S, ⟪b i, A.toEuclideanLin (b i)⟫_ℂ := by
  rw [spectralBlockProj_def, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  exact (EuclideanSpace.inner_eq_star_dotProduct (b i) (A.toEuclideanLin (b i))).symm

end LinearMapAction

end SpectralBlockProjector

/-! ### 4. Analytic Projector-Trace Derivative Cancellation -/

section ProjectorTraceDeriv

variable {n : Type*} [Fintype n]

/-- When a differentiable matrix family `P` is locally constant near `θ₀`, the derivative of
`t ↦ ((P t * A).trace).re` vanishes identically at `θ₀`. -/
theorem hasDerivAt_trace_const_proj_mul_zero {P : ℝ → Matrix n n ℂ} (A : Matrix n n ℂ) {θ₀ : ℝ}
    (hconst : ∀ᶠ t in 𝓝 θ₀, P t = P θ₀) :
    HasDerivAt (fun t ↦ ((P t * A).trace).re) 0 θ₀ := by
  have hev : (fun t ↦ ((P t * A).trace).re) =ᶠ[𝓝 θ₀] fun _ ↦ ((P θ₀ * A).trace).re := by
    filter_upwards [hconst] with t ht; rw [ht]
  exact (hasDerivAt_const θ₀ (((P θ₀ * A).trace).re)).congr_of_eventuallyEq hev

/-- `deriv` specialization of `PaperLib.Matrix.hasDerivAt_trace_const_proj_mul_zero`. -/
theorem deriv_trace_const_proj_mul_zero {P : ℝ → Matrix n n ℂ} (A : Matrix n n ℂ) {θ₀ : ℝ}
    (hconst : ∀ᶠ t in 𝓝 θ₀, P t = P θ₀) :
    deriv (fun t ↦ ((P t * A).trace).re) θ₀ = 0 :=
  (hasDerivAt_trace_const_proj_mul_zero A hconst).deriv

variable [DecidableEq n]

/-- **Analytic projector-trace derivative cancellation**: for a differentiable family `M` with
`(M θ₀).IsHermitian` and a locally Hermitian, idempotent, commuting projector family `P` with
`P θ₀ = spectralBlockProj b S`, the derivative of `t ↦ ((P t * A).trace).re` at `θ₀` equals the
purely external sum over `i ∈ S`, `k ∈ Finset.univ \ S` under only inter-block separation
`∀ i ∈ S, ∀ k ∉ S, μ i ≠ μ k`, allowing arbitrary eigenvalue coincidences inside `S` and outside
`S`. -/
theorem hasDerivAt_trace_spectralProj_mul
    {M P : ℝ → Matrix n n ℂ} {M' P' A : Matrix n n ℂ} {θ₀ : ℝ}
    (hM₀ : (M θ₀).IsHermitian) (hA : A.IsHermitian)
    (hM : HasDerivAt M M' θ₀) (hP : HasDerivAt P P' θ₀)
    (hPidem : ∀ᶠ t in 𝓝 θ₀, P t * P t = P t)
    (hPherm : ∀ᶠ t in 𝓝 θ₀, (P t).IsHermitian)
    (hcomm : ∀ᶠ t in 𝓝 θ₀, M t * P t = P t * M t)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (M θ₀).toEuclideanLin (b j) = (μ j : ℂ) • b j)
    (S : Finset n) (hP₀ : P θ₀ = spectralBlockProj b S)
    (hsep : ∀ i ∈ S, ∀ k ∉ S, μ i ≠ μ k) :
    HasDerivAt (fun t ↦ ((P t * A).trace).re)
      (2 * (∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
        ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, M'.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ k : ℝ) : ℂ)).re) θ₀ := by
  have hP'herm : P'.IsHermitian := by
    ext i j
    have hev : (fun t ↦ (P t)ᴴ i j) =ᶠ[𝓝 θ₀] fun t ↦ P t i j := by
      filter_upwards [hPherm] with t ht; exact congrFun (congrFun ht.eq i) j
    exact (hasDerivAt_matrix_iff.mp (hasDerivAt_matrix_conjTranspose hP) i j).unique
      ((hasDerivAt_matrix_iff.mp hP i j).congr_of_eventuallyEq hev)
  have hP'idem : P' * P θ₀ + P θ₀ * P' = P' := by
    ext i j
    have hev : (fun t ↦ (P t * P t) i j) =ᶠ[𝓝 θ₀] fun t ↦ P t i j := by
      filter_upwards [hPidem] with t ht; exact congrFun (congrFun ht i) j
    exact (hasDerivAt_matrix_iff.mp (hasDerivAt_matrix_mul hP hP) i j).unique
      ((hasDerivAt_matrix_iff.mp hP i j).congr_of_eventuallyEq hev)
  have hcomm_deriv : M' * P θ₀ + M θ₀ * P' = P' * M θ₀ + P θ₀ * M' := by
    ext i j
    have hev : (fun t ↦ (M t * P t) i j) =ᶠ[𝓝 θ₀] fun t ↦ (P t * M t) i j := by
      filter_upwards [hcomm] with t ht; exact congrFun (congrFun ht i) j
    exact (hasDerivAt_matrix_iff.mp (hasDerivAt_matrix_mul hM hP) i j).unique
      ((hasDerivAt_matrix_iff.mp (hasDerivAt_matrix_mul hP hM) i j).congr_of_eventuallyEq hev)
  have hP₀herm : (P θ₀).IsHermitian := hP₀ ▸ isHermitian_spectralBlockProj b S
  have hdiag_S : ∀ i ∈ S, ∀ j ∈ S, ⟪b i, P'.toEuclideanLin (b j)⟫_ℂ = 0 := fun i hi j hj ↦ by
    have h1 := congrArg (fun X ↦ ⟪b i, X.toEuclideanLin (b j)⟫_ℂ) hP'idem
    have hPbi : (P θ₀).toEuclideanLin (b i) = b i := by simp [hP₀, hi]
    have hPbj : (P θ₀).toEuclideanLin (b j) = b j := by simp [hP₀, hj]
    simp only [map_add, LinearMap.add_apply, toLpLin_mul_same, LinearMap.comp_apply,
      inner_add_right, hPbj] at h1
    rw [inner_toEuclideanLin_left_of_isHermitian hP₀herm, hPbi] at h1
    linear_combination h1
  have hdiag_compl : ∀ k ∉ S, ∀ l ∉ S, ⟪b k, P'.toEuclideanLin (b l)⟫_ℂ = 0 := fun k hk l hl ↦ by
    have h1 := congrArg (fun X ↦ ⟪b k, X.toEuclideanLin (b l)⟫_ℂ) hP'idem
    have hPbk : (P θ₀).toEuclideanLin (b k) = 0 := by simp [hP₀, hk]
    have hPbl : (P θ₀).toEuclideanLin (b l) = 0 := by simp [hP₀, hl]
    simp only [map_add, LinearMap.add_apply, toLpLin_mul_same, LinearMap.comp_apply,
      hPbl, map_zero, zero_add] at h1
    rw [inner_toEuclideanLin_left_of_isHermitian hP₀herm, hPbk, inner_zero_left] at h1
    exact h1.symm
  have hoff : ∀ i ∈ S, ∀ k ∉ S,
      ⟪b k, P'.toEuclideanLin (b i)⟫_ℂ =
        ⟪b k, M'.toEuclideanLin (b i)⟫_ℂ / ((μ i - μ k : ℝ) : ℂ) := fun i hi k hk ↦ by
    have h1 := congrArg (fun X ↦ ⟪b k, X.toEuclideanLin (b i)⟫_ℂ) hcomm_deriv
    have hPbi : (P θ₀).toEuclideanLin (b i) = b i := by simp [hP₀, hi]
    have hPbk : (P θ₀).toEuclideanLin (b k) = 0 := by simp [hP₀, hk]
    simp only [map_add, LinearMap.add_apply, toLpLin_mul_same, LinearMap.comp_apply,
      inner_add_right, hPbi, hb i, map_smul, inner_smul_right] at h1
    rw [inner_toEuclideanLin_left_of_isHermitian hM₀, hb k, inner_smul_left,
      Complex.conj_ofReal, inner_toEuclideanLin_left_of_isHermitian hP₀herm, hPbk,
      inner_zero_left, add_zero] at h1
    have hne : ((μ i - μ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hsep i hi k hk)
    refine eq_div_of_mul_eq hne ?_; push_cast; linear_combination -h1
  have htr_re : (((P' * A).trace).re) =
      2 * (∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
        ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, M'.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ k : ℝ) : ℂ)).re := by
    have htr : (P' * A).trace =
        ∑ r : n, ∑ s : n, ⟪b r, P'.toEuclideanLin (b s)⟫_ℂ * ⟪b s, A.toEuclideanLin (b r)⟫_ℂ := by
      rw [trace_eq_sum_inner_orthonormalBasis b (P' * A)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [toLpLin_mul_same, LinearMap.comp_apply,
        inner_toEuclideanLin_left_of_isHermitian hP'herm,
        ← b.sum_inner_mul_inner (P'.toEuclideanLin (b r)) (A.toEuclideanLin (b r))]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [← inner_toEuclideanLin_left_of_isHermitian hP'herm]
    have hsplit_sum : ∀ f : n → ℂ,
        ∑ x : n, f x = ∑ x ∈ S, f x + ∑ x ∈ Finset.univ \ S, f x := fun f ↦
      (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
    rw [htr, hsplit_sum]; simp_rw [hsplit_sum]
    have hSS : ∑ i ∈ S, ∑ j ∈ S,
        ⟪b i, P'.toEuclideanLin (b j)⟫_ℂ * ⟪b j, A.toEuclideanLin (b i)⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [hdiag_S i hi j hj, zero_mul]
    have hCC : ∑ k ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
        ⟪b k, P'.toEuclideanLin (b l)⟫_ℂ * ⟪b l, A.toEuclideanLin (b k)⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ by
        rw [hdiag_compl k (Finset.mem_sdiff.mp hk).2 l (Finset.mem_sdiff.mp hl).2, zero_mul]
    simp_rw [Finset.sum_add_distrib, hSS, hCC, zero_add, add_zero]
    have hSC : ∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
          ⟪b i, P'.toEuclideanLin (b k)⟫_ℂ * ⟪b k, A.toEuclideanLin (b i)⟫_ℂ =
        ∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
          starRingEnd ℂ (⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, P'.toEuclideanLin (b i)⟫_ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [map_mul, inner_toEuclideanLin_left_of_isHermitian hA, inner_conj_symm,
          inner_toEuclideanLin_left_of_isHermitian hP'herm, inner_conj_symm, mul_comm]
    have hCS : ∑ k ∈ Finset.univ \ S, ∑ i ∈ S,
          ⟪b k, P'.toEuclideanLin (b i)⟫_ℂ * ⟪b i, A.toEuclideanLin (b k)⟫_ℂ =
        ∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
          ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, P'.toEuclideanLin (b i)⟫_ℂ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hSC, hCS, Complex.add_re, Complex.re_sum, Complex.re_sum]
    have hconj_sum : ∑ i ∈ S, (∑ k ∈ Finset.univ \ S,
          starRingEnd ℂ (⟪b i, A.toEuclideanLin (b k)⟫_ℂ *
            ⟪b k, P'.toEuclideanLin (b i)⟫_ℂ)).re =
        ∑ i ∈ S, (∑ k ∈ Finset.univ \ S,
          ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, P'.toEuclideanLin (b i)⟫_ℂ).re :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [Complex.re_sum, Complex.conj_re]
    rw [hconj_sum, ← Complex.re_sum]
    have hsub : ∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
          ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, P'.toEuclideanLin (b i)⟫_ℂ =
        ∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
          ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, M'.toEuclideanLin (b i)⟫_ℂ /
            ((μ i - μ k : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ by
        rw [hoff i hi k (Finset.mem_sdiff.mp hk).2, mul_div_assoc']
    rw [hsub]; ring
  simpa only [htr_re] using hasDerivAt_trace_mul_re (A := A) hP

/-- `deriv` specialization of `PaperLib.Matrix.hasDerivAt_trace_spectralProj_mul`. -/
theorem deriv_trace_spectralProj_mul
    {M P : ℝ → Matrix n n ℂ} {M' P' A : Matrix n n ℂ} {θ₀ : ℝ}
    (hM₀ : (M θ₀).IsHermitian) (hA : A.IsHermitian)
    (hM : HasDerivAt M M' θ₀) (hP : HasDerivAt P P' θ₀)
    (hPidem : ∀ᶠ t in 𝓝 θ₀, P t * P t = P t)
    (hPherm : ∀ᶠ t in 𝓝 θ₀, (P t).IsHermitian)
    (hcomm : ∀ᶠ t in 𝓝 θ₀, M t * P t = P t * M t)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ : n → ℝ)
    (hb : ∀ j, (M θ₀).toEuclideanLin (b j) = (μ j : ℂ) • b j)
    (S : Finset n) (hP₀ : P θ₀ = spectralBlockProj b S)
    (hsep : ∀ i ∈ S, ∀ k ∉ S, μ i ≠ μ k) :
    deriv (fun t ↦ ((P t * A).trace).re) θ₀ =
      2 * (∑ i ∈ S, ∑ k ∈ Finset.univ \ S,
        ⟪b i, A.toEuclideanLin (b k)⟫_ℂ * ⟪b k, M'.toEuclideanLin (b i)⟫_ℂ /
          ((μ i - μ k : ℝ) : ℂ)).re :=
  (hasDerivAt_trace_spectralProj_mul hM₀ hA hM hP hPidem hPherm hcomm b μ hb S hP₀ hsep).deriv

end ProjectorTraceDeriv

/-! ### 5. Concrete `3 × 3` Avoided-Crossing and Cancellation Witness -/

section ObservableDerivWitness

private def witnessRot (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, (Real.cos θ : ℂ), (Real.cos θ : ℂ)] +
    (Real.sin θ : ℂ) • (Matrix.single 2 1 (1 : ℂ) - Matrix.single 1 2 (1 : ℂ))

private def witnessBlock (ε θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![((1 + ε : ℝ) : ℂ), 1, 4] + (θ : ℂ) • symmEntryPerturb (0 : Fin 3) 1

private def witnessMat (ε θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  witnessRot θ * witnessBlock ε θ * (witnessRot θ)ᴴ

private def witnessProj (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  witnessRot θ * Matrix.diagonal ![(1 : ℂ), 1, 0] * (witnessRot θ)ᴴ

private def witnessObs : Matrix (Fin 3) (Fin 3) ℂ :=
  symmEntryPerturb (0 : Fin 3) 1 + symmEntryPerturb (1 : Fin 3) 2

private def witnessMatDeriv : Matrix (Fin 3) (Fin 3) ℂ :=
  symmEntryPerturb (0 : Fin 3) 1 + (-3 : ℂ) • symmEntryPerturb (1 : Fin 3) 2

private def witnessPhi (ε θ : ℝ) : ℝ := Real.arctan (2 * θ / ε) / 2

private def witnessEigval (ε θ : ℝ) : ℝ := 1 + ε / 2 + Real.sqrt ((ε / 2) ^ 2 + θ ^ 2)

private def witnessEigvec (ε θ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(Real.cos (witnessPhi ε θ) : ℂ),
    ((Real.cos θ * Real.sin (witnessPhi ε θ) : ℝ) : ℂ),
    ((Real.sin θ * Real.sin (witnessPhi ε θ) : ℝ) : ℂ)]

private lemma witnessRot_zero : witnessRot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessRot]

private lemma witnessRot_conjTranspose_mul (θ : ℝ) :
    (witnessRot θ)ᴴ * witnessRot θ = 1 := by
  have hcs : (Real.cos θ : ℂ) * Real.cos θ + (Real.sin θ : ℂ) * Real.sin θ = 1 := by
    exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq θ)
  have hcs' : (Real.sin θ : ℂ) * Real.sin θ + (Real.cos θ : ℂ) * Real.cos θ = 1 := by
    linear_combination hcs
  have hc0 : -(Real.cos θ : ℂ) * Real.sin θ + Real.sin θ * Real.cos θ = 0 := by ring
  have hc1 : -(Real.sin θ : ℂ) * Real.cos θ + Real.cos θ * Real.sin θ = 0 := by ring
  ext i j; fin_cases i <;> fin_cases j
  all_goals first
    | (simp [witnessRot, Matrix.mul_apply, Fin.sum_univ_three,
        -Complex.ofReal_cos, -Complex.ofReal_sin]; done)
    | simpa [witnessRot, Matrix.mul_apply, Fin.sum_univ_three,
        -Complex.ofReal_cos, -Complex.ofReal_sin] using hcs
    | simpa [witnessRot, Matrix.mul_apply, Fin.sum_univ_three,
        -Complex.ofReal_cos, -Complex.ofReal_sin] using hcs'
    | simpa [witnessRot, Matrix.mul_apply, Fin.sum_univ_three,
        -Complex.ofReal_cos, -Complex.ofReal_sin] using hc0
    | simpa [witnessRot, Matrix.mul_apply, Fin.sum_univ_three,
        -Complex.ofReal_cos, -Complex.ofReal_sin] using hc1

private lemma hasDerivAt_witnessRot (θ : ℝ) :
    HasDerivAt witnessRot
      (Matrix.diagonal ![0, ((-Real.sin θ : ℝ) : ℂ), ((-Real.sin θ : ℝ) : ℂ)] +
        (Real.cos θ : ℂ) • (Matrix.single 2 1 (1 : ℂ) - Matrix.single 1 2 (1 : ℂ))) θ := by
  let J : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 2 1 (1 : ℂ) - Matrix.single 1 2 (1 : ℂ)
  rw [hasDerivAt_matrix_iff]; intro i j
  have hc : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ :=
    hasDerivAt_ofReal (Real.hasDerivAt_cos θ)
  have hs : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
    hasDerivAt_ofReal (Real.hasDerivAt_sin θ)
  have hdiag : HasDerivAt
      (fun t : ℝ ↦ Matrix.diagonal ![1, (Real.cos t : ℂ), (Real.cos t : ℂ)] i j)
      (Matrix.diagonal ![0, ((-Real.sin θ : ℝ) : ℂ), ((-Real.sin θ : ℝ) : ℂ)] i j) θ := by
    fin_cases i <;> fin_cases j <;> first | exact hasDerivAt_const θ _ | simpa using hc
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ) * J i j)
      ((Real.cos θ : ℂ) * J i j) θ := hs.mul_const (J i j)
  have hsum := hdiag.fun_add hsin
  simpa only [witnessRot, J, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hsum

private lemma hasDerivAt_witnessMat_zero (ε : ℝ) :
    HasDerivAt (witnessMat ε) witnessMatDeriv 0 := by
  have hB : HasDerivAt (witnessBlock ε) (symmEntryPerturb (0 : Fin 3) 1) 0 := by
    rw [hasDerivAt_matrix_iff]; intro i j
    have hsum := (hasDerivAt_const (0 : ℝ) ((Matrix.diagonal ![((1 + ε : ℝ) : ℂ), 1, 4]) i j)).add
      ((hasDerivAt_ofReal (hasDerivAt_id 0)).mul_const (symmEntryPerturb (0 : Fin 3) 1 i j))
    exact hsum.congr_deriv (by simp)
  have hR := hasDerivAt_witnessRot 0
  have hprod := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hR hB)
    (hasDerivAt_matrix_conjTranspose hR)
  change HasDerivAt (fun t ↦ witnessRot t * witnessBlock ε t * (witnessRot t)ᴴ) witnessMatDeriv 0
  convert hprod using 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessMatDeriv, witnessRot_zero, witnessBlock, symmEntryPerturb_apply,
      Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma hasDerivAt_witnessProj_zero :
    HasDerivAt witnessProj (symmEntryPerturb (1 : Fin 3) 2) 0 := by
  have hR := hasDerivAt_witnessRot 0
  have hD : HasDerivAt (fun _ : ℝ ↦ Matrix.diagonal ![(1 : ℂ), 1, 0])
      (0 : Matrix (Fin 3) (Fin 3) ℂ) 0 := by
    rw [hasDerivAt_matrix_iff]; intro i j; exact hasDerivAt_const (0 : ℝ) _
  have hprod := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hR hD)
    (hasDerivAt_matrix_conjTranspose hR)
  change HasDerivAt (fun t ↦ witnessRot t * Matrix.diagonal ![(1 : ℂ), 1, 0] * (witnessRot t)ᴴ)
    (symmEntryPerturb (1 : Fin 3) 2) 0
  convert hprod using 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessRot_zero, symmEntryPerturb_apply, Matrix.mul_apply, Fin.sum_univ_three]

private lemma witnessMat_eigvec_eq {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    (witnessMat ε θ).toEuclideanLin (witnessEigvec ε θ) =
      (witnessEigval ε θ : ℂ) • witnessEigvec ε θ := by
  let w : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![(Real.cos (witnessPhi ε θ) : ℂ), (Real.sin (witnessPhi ε θ) : ℂ), 0]
  have hrot_w : (witnessRot θ).toEuclideanLin w = witnessEigvec ε θ := by
    ext k; change (witnessRot θ *ᵥ w.ofLp) k = (witnessEigvec ε θ) k
    fin_cases k <;> simp [w, witnessEigvec, witnessRot, mulVec, dotProduct, Fin.sum_univ_three]
  let r : ℝ := Real.sqrt ((ε / 2) ^ 2 + θ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h2phi : 2 * witnessPhi ε θ = Real.arctan (2 * θ / ε) := by dsimp only [witnessPhi]; ring
  have hsq_eq : 1 + (2 * θ / ε) ^ 2 = ((ε / 2) ^ 2 + θ ^ 2) / (ε / 2) ^ 2 := by
    field_simp [hε.ne']
  have hsqrt_eq : Real.sqrt (1 + (2 * θ / ε) ^ 2) = r / (ε / 2) := by
    rw [hsq_eq, Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
  have hcos2 : r * Real.cos (2 * witnessPhi ε θ) = ε / 2 := by
    rw [h2phi, Real.cos_arctan, hsqrt_eq]; field_simp [hε.ne', hr_pos.ne']
  have hsin2 : r * Real.sin (2 * witnessPhi ε θ) = θ := by
    rw [h2phi, Real.sin_arctan, hsqrt_eq]; field_simp [hε.ne', hr_pos.ne']
  have h0 : (ε / 2) * Real.cos (witnessPhi ε θ) + θ * Real.sin (witnessPhi ε θ) =
      r * Real.cos (witnessPhi ε θ) := by
    calc (ε / 2) * Real.cos (witnessPhi ε θ) + θ * Real.sin (witnessPhi ε θ)
        = (r * Real.cos (2 * witnessPhi ε θ)) * Real.cos (witnessPhi ε θ) +
            (r * Real.sin (2 * witnessPhi ε θ)) * Real.sin (witnessPhi ε θ) := by
          rw [hcos2, hsin2]
      _ = r * (Real.cos (2 * witnessPhi ε θ) * Real.cos (witnessPhi ε θ) +
            Real.sin (2 * witnessPhi ε θ) * Real.sin (witnessPhi ε θ)) := by ring
      _ = r * Real.cos (witnessPhi ε θ) := by rw [← Real.cos_sub]; congr 2; ring
  have h1 : θ * Real.cos (witnessPhi ε θ) - (ε / 2) * Real.sin (witnessPhi ε θ) =
      r * Real.sin (witnessPhi ε θ) := by
    calc θ * Real.cos (witnessPhi ε θ) - (ε / 2) * Real.sin (witnessPhi ε θ)
        = (r * Real.sin (2 * witnessPhi ε θ)) * Real.cos (witnessPhi ε θ) -
            (r * Real.cos (2 * witnessPhi ε θ)) * Real.sin (witnessPhi ε θ) := by
          rw [hcos2, hsin2]
      _ = r * (Real.sin (2 * witnessPhi ε θ) * Real.cos (witnessPhi ε θ) -
            Real.cos (2 * witnessPhi ε θ) * Real.sin (witnessPhi ε θ)) := by ring
      _ = r * Real.sin (witnessPhi ε θ) := by rw [← Real.sin_sub]; congr 2; ring
  have hBw : witnessBlock ε θ *ᵥ w.ofLp = (witnessEigval ε θ : ℂ) • w.ofLp := by
    ext k; fin_cases k
    · have hr : (1 + ε) * Real.cos (witnessPhi ε θ) + θ * Real.sin (witnessPhi ε θ) =
          (1 + ε / 2 + r) * Real.cos (witnessPhi ε θ) := by linarith [h0]
      simpa [w, witnessBlock, witnessEigval, mulVec, dotProduct, Fin.sum_univ_three,
        symmEntryPerturb_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] using
        congrArg ((↑) : ℝ → ℂ) hr
    · have hr : θ * Real.cos (witnessPhi ε θ) + Real.sin (witnessPhi ε θ) =
          (1 + ε / 2 + r) * Real.sin (witnessPhi ε θ) := by linarith [h1]
      simpa [w, witnessBlock, witnessEigval, mulVec, dotProduct, Fin.sum_univ_three,
        symmEntryPerturb_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] using
        congrArg ((↑) : ℝ → ℂ) hr
    · simp [w, witnessBlock, mulVec, dotProduct, Fin.sum_univ_three, symmEntryPerturb_apply]
  ext k
  change (witnessMat ε θ *ᵥ (witnessEigvec ε θ).ofLp) k =
    ((witnessEigval ε θ : ℂ) • witnessEigvec ε θ).ofLp k
  have hvec : (witnessEigvec ε θ).ofLp = witnessRot θ *ᵥ w.ofLp := by
    simpa [toLpLin_apply] using congrArg WithLp.ofLp hrot_w.symm
  rw [hvec, witnessMat, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_mulVec w.ofLp (witnessRot θ)ᴴ (witnessRot θ), witnessRot_conjTranspose_mul,
    one_mulVec, hBw, mulVec_smul, ← hvec]
  rfl

private lemma witnessEigvec_norm (ε θ : ℝ) : ‖witnessEigvec ε θ‖ = 1 := by
  have hreal : Real.cos (witnessPhi ε θ) ^ 2 + (Real.cos θ * Real.sin (witnessPhi ε θ)) ^ 2 +
      (Real.sin θ * Real.sin (witnessPhi ε θ)) ^ 2 = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq (witnessPhi ε θ)]
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖witnessEigvec ε θ i‖ ^ 2 = 1 := by
    simpa [witnessEigvec, Fin.sum_univ_three, mul_pow, sq_abs, -Complex.ofReal_cos,
      -Complex.ofReal_sin] using (by ring_nf at hreal ⊢; exact hreal : _)
  rw [hsum, Real.sqrt_one]

private lemma hasDerivAt_witnessEigvec_zero {ε : ℝ} (_hε : 0 < ε) :
    HasDerivAt (witnessEigvec ε) (WithLp.toLp 2 ![0, ((1 / ε : ℝ) : ℂ), 0]) 0 := by
  have harg : HasDerivAt (fun θ : ℝ ↦ 2 * θ / ε) (2 / ε) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).div_const ε
  have hphi : HasDerivAt (witnessPhi ε) (1 / ε) 0 := by
    have ha := ((Real.hasDerivAt_arctan (2 * 0 / ε)).comp 0 harg).div_const 2
    have ha' : HasDerivAt (witnessPhi ε) (1 / (1 + (2 * 0 / ε) ^ 2) * (2 / ε) / 2) 0 := ha
    exact ha'.congr_deriv (by norm_num; ring)
  have hcos_phi : HasDerivAt (fun θ ↦ Real.cos (witnessPhi ε θ)) 0 0 :=
    ((Real.hasDerivAt_cos (witnessPhi ε 0)).comp 0 hphi).congr_deriv (by simp [witnessPhi])
  have hsin_phi : HasDerivAt (fun θ ↦ Real.sin (witnessPhi ε θ)) (1 / ε) 0 :=
    ((Real.hasDerivAt_sin (witnessPhi ε 0)).comp 0 hphi).congr_deriv (by simp [witnessPhi])
  have hc0 : HasDerivAt (fun θ ↦ (Real.cos (witnessPhi ε θ) : ℂ)) 0 0 :=
    (hasDerivAt_ofReal hcos_phi).congr_deriv (by simp)
  have hc1 : HasDerivAt (fun θ ↦ ((Real.cos θ * Real.sin (witnessPhi ε θ) : ℝ) : ℂ))
      ((1 / ε : ℝ) : ℂ) 0 :=
    hasDerivAt_ofReal (((Real.hasDerivAt_cos 0).mul hsin_phi).congr_deriv (by simp [witnessPhi]))
  have hc2 : HasDerivAt (fun θ ↦ ((Real.sin θ * Real.sin (witnessPhi ε θ) : ℝ) : ℂ)) 0 0 := by
    have hm : HasDerivAt (fun θ ↦ Real.sin θ * Real.sin (witnessPhi ε θ)) 0 0 :=
      ((Real.hasDerivAt_sin 0).mul hsin_phi).congr_deriv (by simp [witnessPhi])
    exact (hasDerivAt_ofReal hm).congr_deriv Complex.ofReal_zero
  have hpi : HasDerivAt
      (fun θ ↦ ![(Real.cos (witnessPhi ε θ) : ℂ),
        ((Real.cos θ * Real.sin (witnessPhi ε θ) : ℝ) : ℂ),
        ((Real.sin θ * Real.sin (witnessPhi ε θ) : ℝ) : ℂ)])
      ![0, ((1 / ε : ℝ) : ℂ), 0] 0 :=
    hasDerivAt_pi.mpr fun k ↦ by fin_cases k <;> assumption
  let e : (Fin 3 → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℂ)).symm.toContinuousLinearEquiv
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpi

/-- **Concrete `Fin 3` avoided-crossing and cancellation witness**: on an explicit rotated
$3 \times 3$ Hermitian family `M ε θ` with derivative `M'` at `0`, observable `A = S₀₁ + S₁₂`,
and `{0, 1}`-projector `P θ`, for every `ε > 0` (`ε ≠ 3`) the simple per-level observable
derivative diverges as `2 / ε`, whereas for every `ε` (`ε ≠ 3`)---including the exact intra-block
degeneracy `ε = 0`---the block projector trace has the constant finite derivative `2`, matching
`PaperLib.Matrix.hasDerivAt_trace_spectralProj_mul`. -/
theorem observable_deriv_and_projector_trace_witness_finThree :
    ∃ (M : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ) (M' : Matrix (Fin 3) (Fin 3) ℂ)
      (P : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ)
      (u : ℝ → ℝ → EuclideanSpace ℂ (Fin 3)) (lam : ℝ → ℝ → ℝ),
      A.IsHermitian ∧ (∀ ε : ℝ, HasDerivAt (M ε) M' 0) ∧
      (∀ ε : ℝ, HasDerivAt (fun θ ↦ ((P θ * A).trace).re) 2 0 ∧
        (ε ≠ 3 →
          2 * (∑ i ∈ ({0, 1} : Finset (Fin 3)),
            ∑ k ∈ Finset.univ \ ({0, 1} : Finset (Fin 3)),
              ⟪EuclideanSpace.basisFun (Fin 3) ℂ i,
                  A.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℂ k)⟫_ℂ *
                ⟪EuclideanSpace.basisFun (Fin 3) ℂ k,
                  M'.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℂ i)⟫_ℂ /
                ((![1 + ε, 1, 4] i - ![1 + ε, 1, 4] k : ℝ) : ℂ)).re = 2)) ∧
      (∀ ε > 0, ε ≠ 3 →
        (∀ θ, (M ε θ).toEuclideanLin (u ε θ) = (lam ε θ : ℂ) • u ε θ ∧ ‖u ε θ‖ = 1) ∧
        HasDerivAt (fun θ ↦ (⟪u ε θ, A.toEuclideanLin (u ε θ)⟫_ℂ).re) (2 / ε) 0 ∧
        2 * (∑ j ∈ Finset.univ.erase (0 : Fin 3),
          ⟪EuclideanSpace.basisFun (Fin 3) ℂ 0,
              A.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℂ j)⟫_ℂ *
            ⟪EuclideanSpace.basisFun (Fin 3) ℂ j,
              M'.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℂ 0)⟫_ℂ /
            ((![1 + ε, 1, 4] 0 - ![1 + ε, 1, 4] j : ℝ) : ℂ)).re = 2 / ε) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  have hb_eig : ∀ (ε : ℝ) (j : Fin 3),
      (witnessMat ε 0).toEuclideanLin (b j) = ((![1 + ε, 1, 4] j : ℝ) : ℂ) • b j := fun ε j ↦ by
    ext k; change (witnessMat ε 0 *ᵥ (b j).ofLp) k = (((![1 + ε, 1, 4] j : ℝ) : ℂ) • b j).ofLp k
    fin_cases j <;> fin_cases k <;>
      simp [b, witnessMat, witnessRot_zero, witnessBlock, mulVec, dotProduct,
        EuclideanSpace.basisFun_apply]
  have hM₀_herm : ∀ ε : ℝ, (witnessMat ε 0).IsHermitian := fun ε ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessMat, witnessRot_zero, witnessBlock, Complex.conj_ofReal]
  have hObs_herm : witnessObs.IsHermitian :=
    (isHermitian_symmEntryPerturb 0 1).add (isHermitian_symmEntryPerturb 1 2)
  have hP₀ : witnessProj 0 = spectralBlockProj b {0, 1} := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, witnessProj, witnessRot_zero, spectralBlockProj_def, vecMulVec_apply,
        EuclideanSpace.basisFun_apply]
  have hP_herm : ∀ θ : ℝ, (witnessProj θ).IsHermitian := fun θ ↦ by
    rw [IsHermitian, witnessProj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    have hd : (Matrix.diagonal ![(1 : ℂ), 1, 0])ᴴ = Matrix.diagonal ![(1 : ℂ), 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hd, Matrix.mul_assoc]
  have hP_idem : ∀ θ : ℝ, witnessProj θ * witnessProj θ = witnessProj θ := fun θ ↦ by
    have hd : Matrix.diagonal ![(1 : ℂ), 1, 0] * Matrix.diagonal ![(1 : ℂ), 1, 0] =
        Matrix.diagonal ![(1 : ℂ), 1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp
    calc witnessProj θ * witnessProj θ = witnessRot θ * (Matrix.diagonal ![(1 : ℂ), 1, 0] *
          ((witnessRot θ)ᴴ * witnessRot θ) * Matrix.diagonal ![(1 : ℂ), 1, 0]) *
          (witnessRot θ)ᴴ := by simp only [witnessProj, Matrix.mul_assoc]
      _ = witnessProj θ := by rw [witnessRot_conjTranspose_mul, Matrix.mul_one, hd, witnessProj]
  have hcomm : ∀ ε θ : ℝ, witnessMat ε θ * witnessProj θ = witnessProj θ * witnessMat ε θ :=
    fun ε θ ↦ by
      have hc : witnessBlock ε θ * Matrix.diagonal ![(1 : ℂ), 1, 0] =
          Matrix.diagonal ![(1 : ℂ), 1, 0] * witnessBlock ε θ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [witnessBlock, symmEntryPerturb_apply]
      calc witnessMat ε θ * witnessProj θ = witnessRot θ * (witnessBlock ε θ *
            ((witnessRot θ)ᴴ * witnessRot θ) * Matrix.diagonal ![(1 : ℂ), 1, 0]) *
            (witnessRot θ)ᴴ := by simp only [witnessMat, witnessProj, Matrix.mul_assoc]
        _ = witnessRot θ * (Matrix.diagonal ![(1 : ℂ), 1, 0] * ((witnessRot θ)ᴴ * witnessRot θ) *
            witnessBlock ε θ) * (witnessRot θ)ᴴ := by
          rw [witnessRot_conjTranspose_mul, Matrix.mul_one, hc, Matrix.mul_one]
        _ = witnessProj θ * witnessMat ε θ := by
          simp only [witnessMat, witnessProj, Matrix.mul_assoc]
  have hbas : ∀ (X : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3),
      ⟪b i, X.toEuclideanLin (b j)⟫_ℂ = X i j := fun X i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (X *ᵥ (b j).ofLp) ⬝ᵥ star (b i).ofLp = X i j
    fin_cases i <;> fin_cases j <;>
      simp [b, dotProduct, mulVec, EuclideanSpace.basisFun_apply, Fin.sum_univ_three]
  refine ⟨witnessMat, witnessMatDeriv, witnessProj, witnessObs, witnessEigvec, witnessEigval,
    hObs_herm, hasDerivAt_witnessMat_zero, ?_, ?_⟩
  · intro ε
    have htr_eq : ∀ θ : ℝ, ((witnessProj θ * witnessObs).trace).re =
        2 * (Real.cos θ * Real.sin θ) := fun θ ↦ by
      have htr : (witnessProj θ * witnessObs).trace =
          ((2 * (Real.cos θ * Real.sin θ) : ℝ) : ℂ) := by
        simp [trace, diag_apply, witnessProj, witnessObs, Matrix.mul_apply, witnessRot,
          Fin.sum_univ_three, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
      rw [htr, Complex.ofReal_re]
    have htr_deriv : HasDerivAt (fun θ ↦ ((witnessProj θ * witnessObs).trace).re) 2 0 :=
      ((((Real.hasDerivAt_cos 0).mul (Real.hasDerivAt_sin 0)).const_mul 2).congr_deriv
        (by norm_num)).congr_of_eventuallyEq (Eventually.of_forall htr_eq)
    refine ⟨htr_deriv, fun hε3 ↦ ?_⟩
    have hsep : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ k ∉ ({0, 1} : Finset (Fin 3)),
          (![1 + ε, 1, 4] : Fin 3 → ℝ) i ≠ ![1 + ε, 1, 4] k := fun i hi k hk ↦ by
      fin_cases i <;> fin_cases k <;> simp at hi hk
      · exact fun h ↦ hε3 (by dsimp at h; linarith)
      · dsimp; norm_num
    exact (hasDerivAt_trace_spectralProj_mul (hM₀_herm ε) hObs_herm
      (hasDerivAt_witnessMat_zero ε) hasDerivAt_witnessProj_zero (Eventually.of_forall hP_idem)
      (Eventually.of_forall hP_herm) (Eventually.of_forall (hcomm ε)) b ![1 + ε, 1, 4]
      (hb_eig ε) {0, 1} hP₀ hsep).unique htr_deriv
  · intro ε hε hε3
    have hpair : ∀ θ, (witnessMat ε θ).toEuclideanLin (witnessEigvec ε θ) =
        (witnessEigval ε θ : ℂ) • witnessEigvec ε θ ∧ ‖witnessEigvec ε θ‖ = 1 := fun θ ↦
      ⟨witnessMat_eigvec_eq hε θ, witnessEigvec_norm ε θ⟩
    have hlam0 : HasDerivAt (witnessEigval ε) 0 0 := by
      have h1 : HasDerivAt (fun θ : ℝ ↦ (ε / 2) ^ 2 + θ ^ 2) (2 * 0) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add ((ε / 2) ^ 2)
      exact ((hasDerivAt_const (0 : ℝ) (1 + ε / 2)).add (h1.sqrt (by positivity))).congr_deriv
        (by norm_num)
    have hui : witnessEigvec ε 0 = b 0 := by
      ext k; fin_cases k <;> simp [b, witnessEigvec, witnessPhi, EuclideanSpace.basisFun_apply]
    have hlami : witnessEigval ε 0 = ![1 + ε, 1, 4] 0 := by
      simp [witnessEigval, Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]; ring
    have hsimple : ∀ j ≠ (0 : Fin 3), (![1 + ε, 1, 4] : Fin 3 → ℝ) j ≠ ![1 + ε, 1, 4] 0 := by
      intro j hj; fin_cases j
      · exact absurd rfl hj
      · exact fun h ↦ hε.ne' (by simp at h; linarith)
      · exact fun h ↦ hε3 (by simp at h; linarith)
    have hobs := hasDerivAt_inner_eigenvector_observable (hM₀_herm ε) hObs_herm
      (Eventually.of_forall fun θ ↦ (hpair θ).1) (Eventually.of_forall fun θ ↦ (hpair θ).2)
      (hasDerivAt_witnessMat_zero ε) hlam0 (hasDerivAt_witnessEigvec_zero hε) b ![1 + ε, 1, 4]
      (hb_eig ε) 0 hui hlami hsimple
    have hsum_val : 2 * (∑ j ∈ Finset.univ.erase (0 : Fin 3),
        ⟪b 0, witnessObs.toEuclideanLin (b j)⟫_ℂ *
          ⟪b j, witnessMatDeriv.toEuclideanLin (b 0)⟫_ℂ /
            ((![1 + ε, 1, 4] 0 - ![1 + ε, 1, 4] j : ℝ) : ℂ)).re = 2 / ε := by
      have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [herase]
      simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq,
        not_false_eq_true, hbas]
      simp [witnessObs, witnessMatDeriv, symmEntryPerturb_apply]; ring
    rw [hsum_val] at hobs
    exact ⟨hpair, hobs, hsum_val⟩

end ObservableDerivWitness

end PaperLib.Matrix

end
