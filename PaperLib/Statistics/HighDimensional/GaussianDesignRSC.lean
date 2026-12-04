/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.GaussianDesignTail

import PaperLib.Statistics.HighDimensional.GaussianDesignPeeling
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Global and Distributed Block $\Sigma$-Gaussian Design RSC/RSM

This module completes the Raskutti–Wainwright–Yu restricted strong convexity and restricted
smoothness (RSC/RSM) theory for general finite nonempty index types on
`TauCeti.Probability.matrixNormalMeasure 0 1 Σ` and distributed i.i.d. agent blocks, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProbabilityTheory.matrixNormal_global_rsc_rsm`: global $\Sigma$-Gaussian RSC/RSM for
  all finite nonempty row and column index types `M` and `J`.
* `PaperLib.ProbabilityTheory.hasLaw_stackRows_matrixNormalMeasure`: row-block stacking law for
  i.i.d. matrix normal agent blocks with a global matrix normal design.
* `PaperLib.ProbabilityTheory.matrixNormal_block_rsm`,
  `PaperLib.ProbabilityTheory.exists_matrixNormal_rsc_rsm_constants`: joint global RSC/RSM and
  local agent block RSM for distributed $\Sigma$-Gaussian designs.

## References

* G. Raskutti, M. J. Wainwright, and B. Yu, *Restricted eigenvalue properties for correlated
  Gaussian designs*, J. Mach. Learn. Res. 11 (2010), 2241–2259, doi:10.5555/1756006.1859929.
* S. N. Negahban, P. Ravikumar, M. J. Wainwright, and B. Yu, *A unified framework for
  high-dimensional analysis of $M$-estimators with decomposable regularizers*, Statist. Sci. 27
  (2012), no. 4, 538–557, doi:10.1214/12-STS400.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
  Press (2019), doi:10.1017/9781108627771.

## Tags

Gaussian design, restricted strong convexity, restricted smoothness, matrix normal distribution
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators InnerProductSpace Kronecker Matrix MatrixOrder NNReal

namespace PaperLib.ProbabilityTheory

section GlobalAndBlock

private lemma matrixNormal_global_rsc_rsm_of_equiv {M J : Type*}
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J] [Nonempty J]
    {N d : ℕ} (hN1 : 1 ≤ N) (hd1 : 1 ≤ d) (eM : M ≃ Fin N) (eJ : J ≃ Fin d)
    (Cov : Matrix J J ℝ) (hCov : Cov.PosSemidef) :
    let ζ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ Cov j j
    1 - Real.exp (-gaussianRSCExpRate * (N : ℝ)) <
      (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix M M ℝ) Cov).real
        { X : Matrix M J ℝ |
          (∀ u : J → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq X u) ∧
          (∀ u : J → ℝ, PaperLib.Matrix.designNormSq X u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2) } := by
  classical
  intro ζ
  -- Step 1: Conjugate X by permutation matrices A and B to Fin N × Fin d.
  let Cov' : Matrix (Fin d) (Fin d) ℝ := Cov.submatrix eJ.symm eJ.symm
  have hCov' : Cov'.PosSemidef := hCov.submatrix eJ.symm
  let A : Matrix (Fin N) M ℝ := Matrix.of fun i m ↦ if eM m = i then 1 else 0
  let B : Matrix J (Fin d) ℝ := Matrix.of fun j k ↦ if eJ j = k then 1 else 0
  have hAX (X : Matrix M J ℝ) (i : Fin N) (j : J) : (A * X) i j = X (eM.symm i) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (eM.symm i)]
    · simp [A]
    · intro m _ hm
      have hne : eM m ≠ i := fun h ↦ hm (eM.eq_symm_apply.mpr h)
      simp [A, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hAXB (X : Matrix M J ℝ) (i : Fin N) (k : Fin d) :
      (A * X * B) i k = X (eM.symm i) (eJ.symm k) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (eJ.symm k)]
    · simp [B, hAX]
    · intro j _ hj
      have hne : eJ j ≠ k := fun h ↦ hj (eJ.eq_symm_apply.mpr h)
      simp [B, hne]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hAA : A * Aᵀ = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (eM.symm i₁)]
    · simp [A, Matrix.one_apply, eq_comm]
    · intro m _ hm
      have hne : eM m ≠ i₁ := fun h ↦ hm (eM.eq_symm_apply.mpr h)
      simp [A, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hBC (k₁ : Fin d) (j : J) : (Bᵀ * Cov) k₁ j = Cov (eJ.symm k₁) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (eJ.symm k₁)]
    · simp [B]
    · intro r _ hr
      have hne : eJ r ≠ k₁ := fun h ↦ hr (eJ.eq_symm_apply.mpr h)
      simp [B, hne]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  have hBB : Bᵀ * Cov * B = Cov' := by
    ext k₁ k₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (eJ.symm k₂)]
    · rw [hBC]; simp [B, Cov']
    · intro j _ hj
      have hne : eJ j ≠ k₂ := fun h ↦ hj (eJ.eq_symm_apply.mpr h)
      simp [B, hne]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hlaw_reidx :
      (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix M M ℝ) Cov).map
          (fun X : Matrix M J ℝ ↦ A * X * B) =
        TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (Fin N) (Fin N) ℝ) Cov' := by
    rw [show (fun X : Matrix M J ℝ ↦ A * X * B) = fun X ↦ A * X * B + 0 by funext X; simp,
      TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one hCov A B 0]
    rw [Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_one, hAA, hBB]
  -- Step 2: Match quadratic form, design norm, l1 norm, and diagonal supremum across eM, eJ.
  let ζ' : ℝ := Finset.univ.sup' ⟨⟨0, hd1⟩, Finset.mem_univ _⟩ fun k ↦ Cov' k k
  have hζ_eq : ζ' = ζ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      change Cov (eJ.symm k) (eJ.symm k) ≤ ζ
      exact Finset.le_sup' (fun j ↦ Cov j j) (Finset.mem_univ _)
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hid : Cov j j = Cov' (eJ j) (eJ j) := by simp [Cov']
      rw [hid]
      exact Finset.le_sup' (fun k ↦ Cov' k k) (Finset.mem_univ _)
  let goodFin : Set (Matrix (Fin N) (Fin d) ℝ) :=
    { Y | (∀ u' : Fin d → ℝ, (1 / 2 : ℝ) * (u' ⬝ᵥ (Cov' *ᵥ u')) -
              gaussianRSCPenaltyConst * ζ' * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u') ^ 2 ≤
              PaperLib.Matrix.designNormSq Y u') ∧
          (∀ u' : Fin d → ℝ, PaperLib.Matrix.designNormSq Y u' ≤ 2 * (u' ⬝ᵥ (Cov' *ᵥ u')) +
              gaussianRSCPenaltyConst * ζ' * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u') ^ 2) }
  have hgoodFin_meas : MeasurableSet goodFin :=
    Matrix.measurableSet_rsc_rsm (M := Fin N) (J := Fin d) Cov'
      (gaussianRSCPenaltyConst * ζ' * (Real.log d / N))
  have hpre :
      { X : Matrix M J ℝ |
        (∀ u : J → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
            gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
            PaperLib.Matrix.designNormSq X u) ∧
        (∀ u : J → ℝ, PaperLib.Matrix.designNormSq X u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
            gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (PaperLib.Matrix.vecL1Norm u) ^ 2) } =
        (fun X : Matrix M J ℝ ↦ A * X * B) ⁻¹' goodFin := by
    have hinv (X : Matrix M J ℝ) (u : J → ℝ) :
        let u' : Fin d → ℝ := u ∘ eJ.symm
        PaperLib.Matrix.designNormSq (A * X * B) u' = PaperLib.Matrix.designNormSq X u ∧
        PaperLib.Matrix.vecL1Norm u' = PaperLib.Matrix.vecL1Norm u ∧
        u' ⬝ᵥ (Cov' *ᵥ u') = u ⬝ᵥ (Cov *ᵥ u) := by
      intro u'
      have hmv (i : Fin N) : (A * X * B).mulVec u' i = X.mulVec u (eM.symm i) := by
        simp only [Matrix.mulVec, dotProduct, hAXB]
        exact Fintype.sum_equiv eJ.symm _ _ fun k ↦ by simp [u']
      refine ⟨?_, ?_, ?_⟩
      · have hcardM : Fintype.card M = N := by simpa using Fintype.card_congr eM
        rw [PaperLib.Matrix.designNormSq_def, PaperLib.Matrix.designNormSq_def,
          Fintype.card_fin, hcardM]
        congr 1
        simp_rw [hmv]
        exact Fintype.sum_equiv eM.symm _ _ fun i ↦ rfl
      · rw [PaperLib.Matrix.vecL1Norm_def, PaperLib.Matrix.vecL1Norm_def]
        exact Fintype.sum_equiv eJ.symm _ _ fun k ↦ by simp [u']
      · simp only [dotProduct, Matrix.mulVec, Cov', Matrix.submatrix_apply, u',
          Function.comp_apply]
        exact Fintype.sum_equiv eJ.symm _ _ fun k₁ ↦ by
          congr 1
          exact Fintype.sum_equiv eJ.symm _ _ fun k₂ ↦ rfl
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, goodFin, hζ_eq]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun u' ↦ ?_, fun u' ↦ ?_⟩
      · obtain ⟨hd', hl1, hq⟩ := hinv X (u' ∘ eJ)
        have hu : (u' ∘ eJ) ∘ eJ.symm = u' := by funext k; simp
        rw [hu] at hd' hl1 hq
        rw [hd', hl1, hq]; exact hL (u' ∘ eJ)
      · obtain ⟨hd', hl1, hq⟩ := hinv X (u' ∘ eJ)
        have hu : (u' ∘ eJ) ∘ eJ.symm = u' := by funext k; simp
        rw [hu] at hd' hl1 hq
        rw [hd', hl1, hq]; exact hR (u' ∘ eJ)
    · rintro ⟨hL, hR⟩
      refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
      · obtain ⟨hd', hl1, hq⟩ := hinv X u
        rw [← hd', ← hl1, ← hq]; exact hL (u ∘ eJ.symm)
      · obtain ⟨hd', hl1, hq⟩ := hinv X u
        rw [← hd', ← hl1, ← hq]; exact hR (u ∘ eJ.symm)
  -- Step 3: Pull back probability to stdGaussianMatrix N d * CFC.sqrt Cov'.
  have hmeas_AB : Measurable fun X : Matrix M J ℝ ↦ A * X * B :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hprob_eq : (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix M M ℝ) Cov).real
      ((fun X : Matrix M J ℝ ↦ A * X * B) ⁻¹' goodFin) =
      (TauCeti.Probability.stdGaussianMatrix N d).real
        ((fun G : Matrix (Fin N) (Fin d) ℝ ↦ G * CFC.sqrt Cov') ⁻¹' goodFin) := by
    rw [Measure.real_def, ← Measure.map_apply hmeas_AB hgoodFin_meas, hlaw_reidx,
      ← map_mul_sqrt_stdGaussianMatrix N d hCov',
      Measure.map_apply (by fun_prop : Measurable fun G : Matrix (Fin N) (Fin d) ℝ ↦
        G * CFC.sqrt Cov') hgoodFin_meas,
      ← Measure.real_def]
  rw [hpre, hprob_eq]
  change 1 - Real.exp (-gaussianRSCExpRate * (N : ℝ)) <
    (TauCeti.Probability.stdGaussianMatrix N d).real ((fun G ↦ G * CFC.sqrt Cov') ⁻¹' goodFin)
  -- Step 4: Dispatch the d = 1, small-N (1 ≤ N < 6000), and large-N (6000 ≤ N) regimes.
  rcases Nat.eq_or_lt_of_le hd1 with hd1' | hd2
  · have he : d = 1 := hd1'.symm
    subst he
    have h1d := stdGaussianMatrix_one_dim_rsc_rsm hN1 Cov' hCov'
    refine h1d.trans_le (measureReal_mono fun G ⟨hL, hR⟩ ↦ ?_)
    have hpen_nn (u : Fin 1 → ℝ) :
        0 ≤ gaussianRSCPenaltyConst * ζ' * (Real.log 1 / N) *
          (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
      simp [Real.log_one]
    exact ⟨fun u ↦ by linarith [hL u, hpen_nn u], fun u ↦ by linarith [hR u, hpen_nn u]⟩
  · by_cases hN6000 : N < 6000
    · exact stdGaussianMatrix_smallN_rsc_rsm hd2 hN1 hN6000 Cov' hCov'
    · exact stdGaussianMatrix_largeN_rsc_rsm hd2 (Nat.le_of_not_lt hN6000) Cov' hCov'

/-- **Global $\Sigma$-Gaussian RSC/RSM bound**: for any nonempty finite row and column index
types `M` and `J` and any positive semidefinite covariance `Cov : Matrix J J ℝ`, a matrix normal
design `X ~ matrixNormalMeasure 0 1 Cov` satisfies both global RSC and RSM inequalities with
probability greater than `1 - exp(-c₀ · |M|)`. -/
theorem matrixNormal_global_rsc_rsm {M J : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype J] [DecidableEq J] [Nonempty J] (Cov : Matrix J J ℝ) (hCov : Cov.PosSemidef) :
    let ζ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ Cov j j
    1 - Real.exp (-gaussianRSCExpRate * (Fintype.card M : ℝ)) <
      (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix M M ℝ) Cov).real
        { X : Matrix M J ℝ |
          (∀ u : J → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ *
                (Real.log (Fintype.card J) / Fintype.card M) *
                  (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq X u) ∧
          (∀ u : J → ℝ, PaperLib.Matrix.designNormSq X u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ *
                (Real.log (Fintype.card J) / Fintype.card M) *
                  (PaperLib.Matrix.vecL1Norm u) ^ 2) } :=
  matrixNormal_global_rsc_rsm_of_equiv (Fintype.card_pos) (Fintype.card_pos)
    (Fintype.equivFin M) (Fintype.equivFin J) Cov hCov

/-- **Row-block stacking law**: stacking `ι`-many i.i.d. `matrixNormalMeasure 0 1 Cov` blocks of
shape `ν × κ` yields `matrixNormalMeasure 0 1 Cov` of shape `(ι × ν) × κ`. -/
theorem hasLaw_stackRows_matrixNormalMeasure {ι ν κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
    (Cov : Matrix κ κ ℝ) (hCov : Cov.PosSemidef) :
    HasLaw (fun X : ι → Matrix ν κ ℝ ↦ Matrix.of fun p : ι × ν ↦ fun j : κ ↦ X p.1 p.2 j)
      (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (ι × ν) (ι × ν) ℝ) Cov)
      (Measure.pi fun _ : ι ↦
        TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix ν ν ℝ) Cov) := by
  classical
  -- Step 1: Prove measurability of stack and introduce vectorization into EuclideanSpace.
  let μPi : Measure (ι → Matrix ν κ ℝ) := Measure.pi fun _ : ι ↦
    TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix ν ν ℝ) Cov
  let stack : (ι → Matrix ν κ ℝ) → Matrix (ι × ν) κ ℝ :=
    fun X ↦ Matrix.of fun p : ι × ν ↦ fun j : κ ↦ X p.1 p.2 j
  have hmeas : Measurable stack :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun j ↦
      (Matrix.measurable_apply (i := p.2) (j := j)).comp (measurable_pi_apply p.1)
  refine ⟨hmeas.aemeasurable, ?_⟩
  let e : Matrix (ι × ν) κ ℝ ≃ᵐ EuclideanSpace ℝ (κ × (ι × ν)) :=
    TauCeti.matrixVecMeasurableEquiv 2
  have he_eq : (e : Matrix (ι × ν) κ ℝ → EuclideanSpace ℝ (κ × (ι × ν))) =
      fun M ↦ WithLp.toLp 2 M.vec := funext fun M ↦ TauCeti.matrixVecMeasurableEquiv_apply 2 M
  -- Step 2: Equate characteristic functions of vectorized laws via product-measure factorization.
  have hchar_eq : (μPi.map stack).map e =
      (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (ι × ν) (ι × ν) ℝ) Cov).map e := by
    rw [he_eq, TauCeti.Probability.map_vec_matrixNormalMeasure 0 Matrix.PosSemidef.one hCov]
    rw [← he_eq, Measure.map_map e.measurable hmeas]
    apply Measure.ext_of_charFun
    ext t
    have hcov_stack : (Cov ⊗ₖ (1 : Matrix (ι × ν) (ι × ν) ℝ)).PosSemidef :=
      hCov.kronecker Matrix.PosSemidef.one
    rw [charFun_multivariateGaussian hcov_stack t, charFun_apply,
      integral_map (e.measurable.comp hmeas).aemeasurable
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (κ × (ι × ν)) ↦
          Complex.exp (⟪x, t⟫_ℝ * Complex.I)).aestronglyMeasurable]
    let tBlock : ι → EuclideanSpace ℝ (κ × ν) :=
      fun i ↦ WithLp.toLp 2 fun q : κ × ν ↦ t (q.1, (i, q.2))
    have hinner_split (X : ι → Matrix ν κ ℝ) :
        ⟪e (stack X), t⟫_ℝ = ∑ i : ι, ⟪WithLp.toLp 2 (X i).vec, tBlock i⟫_ℝ := by
      simp only [e, TauCeti.matrixVecMeasurableEquiv_apply, PiLp.inner_apply, RCLike.inner_apply,
        Fintype.sum_prod_type, Matrix.vec, stack, Matrix.of_apply, tBlock]
      rw [Finset.sum_comm]
    have hexp_prod (X : ι → Matrix ν κ ℝ) :
        Complex.exp ((⟪e (stack X), t⟫_ℝ : ℂ) * Complex.I) =
          ∏ i : ι, Complex.exp ((⟪WithLp.toLp 2 (X i).vec, tBlock i⟫_ℝ : ℂ) * Complex.I) := by
      rw [hinner_split, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hprod_int :
        ∫ X : ι → Matrix ν κ ℝ,
            (∏ i : ι, Complex.exp ((⟪WithLp.toLp 2 (X i).vec, tBlock i⟫_ℝ : ℂ) * Complex.I)) ∂μPi =
          ∏ i : ι, ∫ M : Matrix ν κ ℝ,
            Complex.exp ((⟪WithLp.toLp 2 M.vec, tBlock i⟫_ℝ : ℂ) * Complex.I)
              ∂(TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix ν ν ℝ) Cov) := by
      refine integral_fintype_prod_eq_prod (fun i (M : Matrix ν κ ℝ) ↦
        Complex.exp ((⟪WithLp.toLp 2 M.vec, tBlock i⟫_ℝ : ℂ) * Complex.I))
    have hsingle (i : ι) :
        ∫ M : Matrix ν κ ℝ,
            Complex.exp ((⟪WithLp.toLp 2 M.vec, tBlock i⟫_ℝ : ℂ) * Complex.I)
              ∂(TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix ν ν ℝ) Cov) =
          Complex.exp (-(tBlock i ⬝ᵥ ((Cov ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ tBlock i) : ℝ) / 2) := by
      have hmap_M := TauCeti.Probability.map_vec_matrixNormalMeasure (ι := ν) (κ := κ) 0
        Matrix.PosSemidef.one hCov
      have hchar := congrFun (congrArg charFun hmap_M) (tBlock i)
      rw [charFun_apply, integral_map (by fun_prop : Measurable fun M : Matrix ν κ ℝ ↦
          WithLp.toLp 2 M.vec).aemeasurable
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (κ × ν) ↦
            Complex.exp (⟪x, tBlock i⟫_ℝ * Complex.I)).aestronglyMeasurable,
        charFun_multivariateGaussian (hCov.kronecker Matrix.PosSemidef.one)] at hchar
      simpa [WithLp.toLp_zero, Matrix.vec_zero, inner_zero_right, neg_div] using hchar
    simp_rw [Function.comp_def, hexp_prod, hprod_int, hsingle, ← Complex.exp_sum]
    congr 1
    have hquad_sum :
        ∑ i : ι, (-(tBlock i ⬝ᵥ ((Cov ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ tBlock i) : ℝ) / 2) =
          -(t ⬝ᵥ ((Cov ⊗ₖ (1 : Matrix (ι × ν) (ι × ν) ℝ)) *ᵥ t) : ℝ) / 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, tBlock, mul_ite, mul_one, mul_zero]
      have hlhs (i : ι) :
          (∑ j₁ : κ, ∑ r₁ : ν, t (j₁, (i, r₁)) *
            ∑ j₂ : κ, ∑ r₂ : ν, (if r₁ = r₂ then Cov j₁ j₂ else 0) * t (j₂, (i, r₂))) =
          ∑ j₁ : κ, ∑ r₁ : ν, ∑ j₂ : κ, t (j₁, (i, r₁)) * (Cov j₁ j₂ * t (j₂, (i, r₁))) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        simp
      have hrhs :
          (∑ j₁ : κ, ∑ i₁ : ι, ∑ r₁ : ν, t (j₁, (i₁, r₁)) *
            ∑ j₂ : κ, ∑ i₂ : ι, ∑ r₂ : ν,
              (if (i₁, r₁) = (i₂, r₂) then Cov j₁ j₂ else 0) * t (j₂, (i₂, r₂))) =
          ∑ i₁ : ι, ∑ j₁ : κ, ∑ r₁ : ν, ∑ j₂ : κ,
            t (j₁, (i₁, r₁)) * (Cov j₁ j₂ * t (j₂, (i₁, r₁))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
          Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        congr 1
        rw [Finset.sum_eq_single i₁]
        · simp [Prod.ext_iff]
        · intro i₂ _ hi₂
          simp [Prod.ext_iff, hi₂.symm]
        · intro hi₁
          exact absurd (Finset.mem_univ _) hi₁
      simp_rw [hlhs, hrhs]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_div]
    simp only [neg_div] at hquad_sum
    simp only [WithLp.toLp_zero, Matrix.vec_zero, inner_zero_right, Complex.ofReal_zero,
      zero_mul, zero_sub, neg_div]
    exact_mod_cast hquad_sum
  -- Step 3: Pull back equality of laws along the measurable equivalence e.
  calc μPi.map stack
      = ((μPi.map stack).map e).map e.symm := by
        rw [Measure.map_map e.symm.measurable e.measurable]; simp
    _ = ((TauCeti.Probability.matrixNormalMeasure 0
          (1 : Matrix (ι × ν) (ι × ν) ℝ) Cov).map e).map e.symm := by
        rw [hchar_eq]
    _ = TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (ι × ν) (ι × ν) ℝ) Cov := by
        rw [Measure.map_map e.symm.measurable e.measurable]; simp

/-- **Distributed Gaussian design global RSC/RSM and local agent block RSM**: given `ι`-many i.i.d.
$\Sigma$-Gaussian blocks `X i : Matrix ν κ ℝ`, the stacked global matrix satisfies global RSC/RSM
and every agent block `X i` satisfies local RSM with parameters scaled by `Fintype.card ι`,
jointly with probability greater than `1 - exp(-c₀ · |ι| · |ν|)`. -/
theorem matrixNormal_block_rsm {ι ν κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype ν] [DecidableEq ν] [Nonempty ν]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (Cov : Matrix κ κ ℝ) (hCov : Cov.PosSemidef) :
    let m : ℝ := Fintype.card ι
    let n : ℝ := Fintype.card ν
    let d : ℝ := Fintype.card κ
    let N : ℝ := m * n
    let ζ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ Cov j j
    let stack : (ι → Matrix ν κ ℝ) → Matrix (ι × ν) κ ℝ :=
      fun X ↦ Matrix.of fun p : ι × ν ↦ fun j : κ ↦ X p.1 p.2 j
    1 - Real.exp (-gaussianRSCExpRate * N) <
      (Measure.pi fun _ : ι ↦
          TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix ν ν ℝ) Cov).real
        { X : ι → Matrix ν κ ℝ |
          (∀ u : κ → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq (stack X) u) ∧
          (∀ u : κ → ℝ, PaperLib.Matrix.designNormSq (stack X) u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2) ∧
          (∀ i : ι, ∀ u : κ → ℝ, PaperLib.Matrix.designNormSq (X i) u ≤
              2 * m * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ * (m * Real.log d / n) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2) } := by
  classical
  intro m n d N ζ stack
  -- Step 1: Apply global RSC/RSM on (ι × ν) × κ and identify stacked law via hasLaw_stackRows.
  have hglobal := matrixNormal_global_rsc_rsm (M := ι × ν) (J := κ) Cov hCov
  let goodStack : Set (Matrix (ι × ν) κ ℝ) :=
    { S | (∀ u : κ → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ *
                (Real.log d / (Fintype.card (ι × ν) : ℝ)) *
                  (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq S u) ∧
          (∀ u : κ → ℝ, PaperLib.Matrix.designNormSq S u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ *
                (Real.log d / (Fintype.card (ι × ν) : ℝ)) *
                  (PaperLib.Matrix.vecL1Norm u) ^ 2) }
  have hgoodStack_meas : MeasurableSet goodStack :=
    Matrix.measurableSet_rsc_rsm (M := ι × ν) (J := κ) Cov
      (gaussianRSCPenaltyConst * ζ * (Real.log d / (Fintype.card (ι × ν) : ℝ)))
  have hlaw := hasLaw_stackRows_matrixNormalMeasure (ι := ι) (ν := ν) (κ := κ) Cov hCov
  have hcard : (Fintype.card (ι × ν) : ℝ) = N := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 2: Deduce local block RSM from global stacked RSM via designNormSq_block_le_card_mul.
  have hpre_sub : stack ⁻¹' goodStack ⊆
      { X : ι → Matrix ν κ ℝ |
        (∀ u : κ → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
            gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
            PaperLib.Matrix.designNormSq (stack X) u) ∧
        (∀ u : κ → ℝ, PaperLib.Matrix.designNormSq (stack X) u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
            gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (PaperLib.Matrix.vecL1Norm u) ^ 2) ∧
        (∀ i : ι, ∀ u : κ → ℝ, PaperLib.Matrix.designNormSq (X i) u ≤
            2 * m * (u ⬝ᵥ (Cov *ᵥ u)) +
            gaussianRSCPenaltyConst * ζ * (m * Real.log d / n) *
              (PaperLib.Matrix.vecL1Norm u) ^ 2) } := by
    intro X hX
    rcases hX with ⟨hL, hR⟩
    rw [hcard] at hL hR
    refine ⟨hL, hR, fun i u ↦ ?_⟩
    have hblock := Matrix.designNormSq_block_le_card_mul X i u
    change PaperLib.Matrix.designNormSq (X i) u ≤
      m * PaperLib.Matrix.designNormSq (stack X) u at hblock
    have hmul := mul_le_mul_of_nonneg_left (hR u) hm_pos.le
    have h1_le_m : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
    have hlog_nn : 0 ≤ Real.log d :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    have hζ_nn : 0 ≤ ζ :=
      (hCov.diag_nonneg (i := Classical.arbitrary κ)).trans
        (Finset.le_sup' (fun j ↦ Cov j j) (Finset.mem_univ _))
    have hid1 : m * (gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
        (PaperLib.Matrix.vecL1Norm u) ^ 2) ≤
        gaussianRSCPenaltyConst * ζ * (m * Real.log d / n) *
          (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
      have hm_mul : m * (Real.log d / N) = Real.log d / n := by
        dsimp [N]
        field_simp [hm_pos.ne', hn_pos.ne']
      have hdiv : Real.log d / n ≤ m * Real.log d / n := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (div_nonneg hlog_nn hn_pos.le) h1_le_m
      have hid_eq : m * (gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
          (PaperLib.Matrix.vecL1Norm u) ^ 2) =
          gaussianRSCPenaltyConst * ζ * (Real.log d / n) *
            (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
        calc m * (gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2)
            = gaussianRSCPenaltyConst * ζ * (m * (Real.log d / N)) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2 := by ring
          _ = gaussianRSCPenaltyConst * ζ * (Real.log d / n) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
                rw [hm_mul]
      rw [hid_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv (mul_nonneg gaussianRSCPenaltyConst_pos.le hζ_nn))
        (sq_nonneg _)
    calc PaperLib.Matrix.designNormSq (X i) u
        ≤ m * PaperLib.Matrix.designNormSq (stack X) u := hblock
      _ ≤ m * (2 * (u ⬝ᵥ (Cov *ᵥ u)) +
            gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (PaperLib.Matrix.vecL1Norm u) ^ 2) := hmul
      _ = 2 * m * (u ⬝ᵥ (Cov *ᵥ u)) +
            m * (gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (PaperLib.Matrix.vecL1Norm u) ^ 2) := by ring
      _ ≤ 2 * m * (u ⬝ᵥ (Cov *ᵥ u)) +
            gaussianRSCPenaltyConst * ζ * (m * Real.log d / n) *
              (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
          linarith [hid1]
  -- Step 3: Transfer probability bound from the global stacked design to the product measure.
  have hmeas_stack : Measurable stack :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun j ↦
      (Matrix.measurable_apply (i := p.2) (j := j)).comp (measurable_pi_apply p.1)
  have hprob_stack :
      (Measure.pi fun _ : ι ↦
          TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix ν ν ℝ) Cov).real
        (stack ⁻¹' goodStack) =
      (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (ι × ν) (ι × ν) ℝ) Cov).real
        goodStack := by
    rw [Measure.real_def, ← Measure.map_apply hmeas_stack hgoodStack_meas, hlaw.map_eq,
      ← Measure.real_def]
  have hglobal' : 1 - Real.exp (-gaussianRSCExpRate * N) <
      (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (ι × ν) (ι × ν) ℝ) Cov).real
        goodStack := by
    simpa [goodStack, d, ζ, hcard] using hglobal
  refine hglobal'.trans_le ?_
  rw [← hprob_stack]
  exact measureReal_mono hpre_sub

universe u v w in
/-- **Existential universal-constant form of global and distributed Gaussian RSC/RSM**: there exist
positive universal constants `c₀ c₁ : ℝ` simultaneously certifying both global and distributed
block Gaussian RSC/RSM across all finite nonempty index types `ι`, `ν`, `κ` and positive
semidefinite covariances `Cov`. -/
theorem exists_matrixNormal_rsc_rsm_constants :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      (∀ (ι : Type u) (ν : Type v) (κ : Type w) [Fintype ι] [Nonempty ι]
        [Fintype ν] [DecidableEq ν] [Nonempty ν] [Fintype κ] [DecidableEq κ] [Nonempty κ]
        (Cov : Matrix κ κ ℝ), Cov.PosSemidef →
        let m : ℝ := Fintype.card ι
        let n : ℝ := Fintype.card ν
        let d : ℝ := Fintype.card κ
        let N : ℝ := m * n
        let ζ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ Cov j j
        let stack : (ι → Matrix ν κ ℝ) → Matrix (ι × ν) κ ℝ :=
          fun X ↦ Matrix.of fun p : ι × ν ↦ fun j : κ ↦ X p.1 p.2 j
        1 - Real.exp (-c₀ * N) <
          (Measure.pi fun _ : ι ↦
              TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix ν ν ℝ) Cov).real
            { X : ι → Matrix ν κ ℝ |
              (∀ u : κ → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
                  c₁ * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
                  PaperLib.Matrix.designNormSq (stack X) u) ∧
              (∀ u : κ → ℝ, PaperLib.Matrix.designNormSq (stack X) u ≤
                  2 * (u ⬝ᵥ (Cov *ᵥ u)) +
                  c₁ * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2) ∧
              (∀ i : ι, ∀ u : κ → ℝ, PaperLib.Matrix.designNormSq (X i) u ≤
                  2 * m * (u ⬝ᵥ (Cov *ᵥ u)) +
                  c₁ * ζ * (m * Real.log d / n) * (PaperLib.Matrix.vecL1Norm u) ^ 2) }) :=
  ⟨gaussianRSCExpRate, gaussianRSCPenaltyConst, gaussianRSCExpRate_pos,
    gaussianRSCPenaltyConst_pos, by
      intro ι ν κ _ _ _ _ _ _ _ _ Cov hCov
      exact matrixNormal_block_rsm Cov hCov⟩

end GlobalAndBlock

section Witnesses

-- Zero-covariance boundary check: when `Cov = 0`, `matrixNormalMeasure 0 1 0` is a point mass
-- at `0`, and both RSC/RSM inequalities hold identically with probability `1`.
example (N d : ℕ) :
    (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (Fin N) (Fin N) ℝ)
        (0 : Matrix (Fin d) (Fin d) ℝ)).real
      { X : Matrix (Fin N) (Fin d) ℝ |
        (∀ u : Fin d → ℝ, (0 : ℝ) ≤ PaperLib.Matrix.designNormSq X u) ∧
        (∀ u : Fin d → ℝ, PaperLib.Matrix.designNormSq X u ≤ 0) } = 1 := by
  have hdirac : TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (Fin N) (Fin N) ℝ)
      (0 : Matrix (Fin d) (Fin d) ℝ) = Measure.dirac 0 :=
    TauCeti.Probability.matrixNormalMeasure_zero_right 0 1
  rw [hdirac]
  have hmem : (0 : Matrix (Fin N) (Fin d) ℝ) ∈
      { X : Matrix (Fin N) (Fin d) ℝ |
        (∀ u : Fin d → ℝ, (0 : ℝ) ≤ PaperLib.Matrix.designNormSq X u) ∧
        (∀ u : Fin d → ℝ, PaperLib.Matrix.designNormSq X u ≤ 0) } := by
    simp [PaperLib.Matrix.zero_designNormSq]
  rw [Measure.real_def, Measure.dirac_apply' _ (by
    simpa [Set.mem_ofPred_eq] using Matrix.measurableSet_rsc_rsm (M := Fin N) (J := Fin d)
      (0 : Matrix (Fin d) (Fin d) ℝ) 0)]
  simp [hmem]

-- Concrete `Fin 2 × Fin 2` identity-covariance non-vacuity check: `matrixNormal_global_rsc_rsm`
-- applied to `Cov = 1 : Matrix (Fin 2) (Fin 2) ℝ` yields probability `> 1 - exp(-2 c₀) > 0`.
example :
    let Cov : Matrix (Fin 2) (Fin 2) ℝ := 1
    0 < 1 - Real.exp (-gaussianRSCExpRate * (2 : ℝ)) ∧
    1 - Real.exp (-gaussianRSCExpRate * (2 : ℝ)) <
      (TauCeti.Probability.matrixNormalMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) Cov).real
        { X : Matrix (Fin 2) (Fin 2) ℝ |
          (∀ u : Fin 2 → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * (Real.log 2 / 2) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq X u) ∧
          (∀ u : Fin 2 → ℝ, PaperLib.Matrix.designNormSq X u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * (Real.log 2 / 2) *
                (PaperLib.Matrix.vecL1Norm u) ^ 2) } := by
  have hpos : 0 < 1 - Real.exp (-gaussianRSCExpRate * (2 : ℝ)) := by
    have hneg : -gaussianRSCExpRate * (2 : ℝ) < 0 := by
      have := gaussianRSCExpRate_pos; linarith
    linarith [Real.exp_lt_one_iff.mpr hneg]
  have hglob := matrixNormal_global_rsc_rsm (M := Fin 2) (J := Fin 2)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.PosSemidef.one
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
      (1 : Matrix (Fin 2) (Fin 2) ℝ) j j) = 1 := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun j _ ↦ by simp
    · exact (Finset.le_sup' (fun j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) j j)
        (Finset.mem_univ 0)).trans_eq' (by simp)
  exact ⟨hpos, by simpa [hsup] using hglob⟩

end Witnesses

end PaperLib.ProbabilityTheory
