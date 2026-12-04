/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Toeplitz.TimeToeplitzOperator
public import PaperLib.Analysis.TorusSobolev.FracSobolevProduct

/-!
# Reality and Reversibility Symmetries for Time-Toeplitz Operators

Develops reality (`PaperLib.UnitAddTorus.IsRealOp`), reversibility
(`PaperLib.UnitAddTorus.IsReversibleOp`), and reversibility-preservation
(`PaperLib.UnitAddTorus.IsReversibilityPreservingOp`) predicates for bounded `ℂ`-linear operators
on product-torus fractional Sobolev spaces `FracSobolev (ι₁ ⊕ ι₂) r₀`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.UnitAddTorus.IsRealOp`, `PaperLib.UnitAddTorus.IsReversibleOp`,
  `PaperLib.UnitAddTorus.IsReversibilityPreservingOp`: reality, reversibility, and
  reversibility-preservation predicates on
  `FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀`.

## Main results

* `PaperLib.UnitAddTorus.isRealOp_iff_fourierMatrixCoeff`,
  `PaperLib.UnitAddTorus.isReversibleOp_iff_fourierMatrixCoeff`,
  `PaperLib.UnitAddTorus.isReversibilityPreservingOp_iff_fourierMatrixCoeff`,
  `PaperLib.UnitAddTorus.isRealOp_iff_toeplitzKernel`,
  `PaperLib.UnitAddTorus.isReversibleOp_iff_toeplitzKernel`,
  `PaperLib.UnitAddTorus.isReversibilityPreservingOp_iff_toeplitzKernel`: exact Fourier matrix and
  reduced Toeplitz kernel characterizations.
* `PaperLib.UnitAddTorus.isEvenSym_iff_negInvolutionCLM`,
  `PaperLib.UnitAddTorus.isOddSym_iff_negInvolutionCLM`,
  `PaperLib.UnitAddTorus.IsReversibleOp.maps_even_to_odd`,
  `PaperLib.UnitAddTorus.IsReversibleOp.maps_odd_to_even`,
  `PaperLib.UnitAddTorus.IsReversibilityPreservingOp.maps_even_to_even`,
  `PaperLib.UnitAddTorus.IsReversibilityPreservingOp.maps_odd_to_odd`,
  `PaperLib.UnitAddTorus.isReversibleOp_iff_maps_even_odd`,
  `PaperLib.UnitAddTorus.isReversibilityPreservingOp_iff_maps_even_odd`: parity subspace action
  and characterizations.
* Algebraic, composition parity, off-diagonal frequency cutoff (`toeplitzTrunc`,
  `toeplitzTruncPerp`), and topological closure theorems.
* Multiplication operator symmetry and exact off-diagonal norm results
  (`PaperLib.UnitAddTorus.fourierMatrixCoeff_sobolevMulCLM`,
  `PaperLib.UnitAddTorus.isTimeToeplitz_sobolevMulCLM`,
  `PaperLib.UnitAddTorus.isRealOp_sobolevMulCLM_of_isRealSym`,
  `PaperLib.UnitAddTorus.isReversibilityPreservingOp_sobolevMulCLM_of_isEvenSym`,
  `PaperLib.UnitAddTorus.isReversibleOp_sobolevMulCLM_of_isOddSym`,
  `PaperLib.UnitAddTorus.offDiagProfile_sobolevMulCLM`,
  `PaperLib.UnitAddTorus.hasOffDiagBound_sobolevMulCLM`,
  `PaperLib.UnitAddTorus.offDiagNorm_sobolevMulCLM_eq`,
  `PaperLib.UnitAddTorus.offDiagNorm_sobolevMulCLM_le`,
  `PaperLib.UnitAddTorus.hasOffDiagBound_sobolevMulCLM_self`,
  `PaperLib.UnitAddTorus.offDiagNorm_sobolevMulCLM_self`).
* Non-vacuity and strict separation theorems across all symmetry classes.

## References

* [W. Rudin, *Functional analysis*][rudin1991] (1991), McGraw-Hill, New York, Ch. 4, Ch. 12, ISBN
  0-07-054236-8, Zbl 0867.46001.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Springer, Berlin, Ch. VII,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), Springer, New
  York, Ch. 4, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1, MR2744150.

## Tags

time-Toeplitz operator, reality symmetry, reversibility symmetry, Sobolev space, torus
-/

public section

noncomputable section

open UnitAddTorus UnitAddTorus.FracSobolev

namespace PaperLib.UnitAddTorus

private theorem mFourierCoeff_add_loc {d : Type*} [Fintype d] {s : ℝ}
    (u v : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (u + v).val k = mFourierCoeff u.val k + mFourierCoeff v.val k := by
  rw [← mFourierCoeffCLM_apply, map_add, mFourierCoeffCLM_apply, mFourierCoeffCLM_apply]

private theorem mFourierCoeff_neg_loc {d : Type*} [Fintype d] {s : ℝ}
    (u : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (-u).val k = -mFourierCoeff u.val k := by
  rw [← mFourierCoeffCLM_apply, map_neg, mFourierCoeffCLM_apply]

private theorem mFourierCoeff_smul_loc {d : Type*} [Fintype d] {s : ℝ}
    (c : ℂ) (u : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (c • u).val k = c * mFourierCoeff u.val k := by
  rw [← mFourierCoeffCLM_apply, map_smul, mFourierCoeffCLM_apply, smul_eq_mul]

/-! ### 1. Operator Symmetry Predicates -/

section SymmetryDefs

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

/-- Reality symmetry: `A` maps `IsRealSym` functions to `IsRealSym` functions. -/
def IsRealOp (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) : Prop :=
  ∀ u, IsRealSym u → IsRealSym (A u)

/-- Definitional unfolding of `IsRealOp`. -/
theorem isRealOp_def (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsRealOp A ↔ ∀ u, IsRealSym u → IsRealSym (A u) :=
  Iff.rfl

/-- Characterization of `IsRealOp` via preservation of `IsRealSym`. -/
theorem isRealOp_iff (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsRealOp A ↔ ∀ u, IsRealSym u → IsRealSym (A u) :=
  Iff.rfl

/-- Reversibility: `A` anti-commutes with the reflection `negInvolutionCLM r₀`. -/
def IsReversibleOp (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) : Prop :=
  A.comp (negInvolutionCLM r₀).toContinuousLinearMap =
    -((negInvolutionCLM r₀).toContinuousLinearMap.comp A)

/-- Definitional unfolding of `IsReversibleOp`. -/
theorem isReversibleOp_def (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibleOp A ↔
      A.comp (negInvolutionCLM r₀).toContinuousLinearMap =
        -((negInvolutionCLM r₀).toContinuousLinearMap.comp A) :=
  Iff.rfl

/-- Characterization of `IsReversibleOp` as anti-commutation with `negInvolutionCLM r₀`. -/
@[grind =]
theorem isReversibleOp_iff (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibleOp A ↔
      A.comp (negInvolutionCLM r₀).toContinuousLinearMap =
        -((negInvolutionCLM r₀).toContinuousLinearMap.comp A) :=
  Iff.rfl

/-- Pointwise characterization of `IsReversibleOp`. -/
theorem isReversibleOp_iff_apply
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibleOp A ↔ ∀ u, A (negInvolutionCLM r₀ u) = -negInvolutionCLM r₀ (A u) := by
  rw [isReversibleOp_iff, ContinuousLinearMap.ext_iff]
  exact forall_congr' fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, neg_apply, LinearIsometry.coe_toContinuousLinearMap]

/-- Reversibility applied to a vector `u`. -/
theorem IsReversibleOp.apply_negInvolution
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsReversibleOp A)
    (u : FracSobolev (ι₁ ⊕ ι₂) r₀) :
    A (negInvolutionCLM r₀ u) = -negInvolutionCLM r₀ (A u) :=
  (isReversibleOp_iff_apply A).1 hA u

/-- Reversibility-preservation: `A` commutes with the reflection `negInvolutionCLM r₀`. -/
def IsReversibilityPreservingOp
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) : Prop :=
  A.comp (negInvolutionCLM r₀).toContinuousLinearMap =
    (negInvolutionCLM r₀).toContinuousLinearMap.comp A

/-- Definitional unfolding of `IsReversibilityPreservingOp`. -/
theorem isReversibilityPreservingOp_def
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibilityPreservingOp A ↔
      A.comp (negInvolutionCLM r₀).toContinuousLinearMap =
        (negInvolutionCLM r₀).toContinuousLinearMap.comp A :=
  Iff.rfl

/-- Characterization of `IsReversibilityPreservingOp` via `negInvolutionCLM r₀`. -/
@[grind =]
theorem isReversibilityPreservingOp_iff
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibilityPreservingOp A ↔
      A.comp (negInvolutionCLM r₀).toContinuousLinearMap =
        (negInvolutionCLM r₀).toContinuousLinearMap.comp A :=
  Iff.rfl

/-- Pointwise characterization of `IsReversibilityPreservingOp`. -/
theorem isReversibilityPreservingOp_iff_apply
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibilityPreservingOp A ↔
      ∀ u, A (negInvolutionCLM r₀ u) = negInvolutionCLM r₀ (A u) := by
  rw [isReversibilityPreservingOp_iff, ContinuousLinearMap.ext_iff]
  exact forall_congr' fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]

/-- Reversibility-preservation applied to a vector `u`. -/
theorem IsReversibilityPreservingOp.apply_negInvolution
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) (u : FracSobolev (ι₁ ⊕ ι₂) r₀) :
    A (negInvolutionCLM r₀ u) = negInvolutionCLM r₀ (A u) :=
  (isReversibilityPreservingOp_iff_apply A).1 hA u

/-- An operator that is both reversible and reversibility-preserving is zero. -/
theorem eq_zero_of_isReversibleOp_of_isReversibilityPreservingOp
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hrev : IsReversibleOp A) (hpres : IsReversibilityPreservingOp A) : A = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hadd : negInvolutionCLM r₀ (A u) + negInvolutionCLM r₀ (A u) = 0 :=
    add_eq_zero_iff_eq_neg.2
      ((hpres.apply_negInvolution u).symm.trans (hrev.apply_negInvolution u))
  rw [← two_smul ℂ (negInvolutionCLM r₀ (A u)), smul_eq_zero] at hadd
  have h0 : negInvolutionCLM r₀ (A u) = 0 := hadd.resolve_left two_ne_zero
  calc A u = negInvolutionCLM r₀ (negInvolutionCLM r₀ (A u)) :=
        (negInvolutionCLM_involutive r₀ (A u)).symm
    _ = 0 := by rw [h0, map_zero]

end SymmetryDefs

/-! ### 2. Exact Fourier Matrix Characterizations -/

section FourierChar

private theorem sumElim_neg {ι₁ ι₂ : Type*} (l : ι₁ → ℤ) (j : ι₂ → ℤ) :
    -Sum.elim l j = Sum.elim (-l) (-j) := by ext x; cases x <;> rfl

private theorem sumElim_sub {ι₁ ι₂ : Type*} (l₁ l₀ : ι₁ → ℤ) (j₁ j₀ : ι₂ → ℤ) :
    Sum.elim l₁ j₁ - Sum.elim l₀ j₀ = Sum.elim (l₁ - l₀) (j₁ - j₀) := by
  ext x; cases x <;> rfl

private theorem sumElim_sub_neg {ι₁ ι₂ : Type*} (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    Sum.elim (-l - -l₀) (-j - -j₀) = -Sum.elim (l - l₀) (j - j₀) := by
  ext x; cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.sub_apply] <;> ring

private theorem negInvolutionCLM_singleMode {d : Type*} [Fintype d]
    (s : ℝ) (k : d → ℤ) (c : ℂ) :
    negInvolutionCLM s (singleMode s k c) = singleMode s (-k) c := by
  refine FracSobolev.eq_of_mFourierCoeff_eq fun n ↦ ?_
  rw [mFourierCoeff_negInvolutionCLM, mFourierCoeff_singleMode, mFourierCoeff_singleMode]
  simp only [neg_eq_iff_eq_neg]

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

private theorem fourierMatrixCoeff_comp_negInvolution
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (A.comp (negInvolutionCLM r₀).toContinuousLinearMap) l₀ l j₀ j =
      fourierMatrixCoeff A (-l₀) l (-j₀) j := by
  rw [fourierMatrixCoeff_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, negInvolutionCLM_singleMode,
    sumElim_neg, fourierMatrixCoeff_apply]

private theorem fourierMatrixCoeff_negInvolution_comp
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff ((negInvolutionCLM r₀).toContinuousLinearMap.comp A) l₀ l j₀ j =
      fourierMatrixCoeff A l₀ (-l) j₀ (-j) := by
  rw [fourierMatrixCoeff_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, mFourierCoeff_negInvolutionCLM,
    sumElim_neg, fourierMatrixCoeff_apply]

private theorem ext_of_fourierMatrixCoeff_eq
    {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h : ∀ l₀ l j₀ j, fourierMatrixCoeff A l₀ l j₀ j = fourierMatrixCoeff B l₀ l j₀ j) :
    A = B := by
  refine ContinuousLinearMap.ext fun u ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [show k = Sum.elim (fun i ↦ k (Sum.inl i)) (fun j ↦ k (Sum.inr j)) from
    by ext x; cases x <;> rfl]
  rw [mFourierCoeff_apply_eq_tsum, mFourierCoeff_apply_eq_tsum]
  exact tsum_congr fun p ↦ by rw [h p.1 _ p.2 _]

private theorem isRealSym_cosMode (s : ℝ) (k₀ : ι₁ ⊕ ι₂ → ℤ) :
    IsRealSym (singleMode s k₀ 1 + singleMode s (-k₀) 1) := by
  rw [isRealSym_iff]; intro k
  simp only [mFourierCoeff_add_loc, mFourierCoeff_singleMode, neg_eq_iff_eq_neg, neg_neg,
    Complex.star_def, map_add, apply_ite (starRingEnd ℂ), map_one, map_zero]
  rw [add_comm]

private theorem isRealSym_sinMode (s : ℝ) (k₀ : ι₁ ⊕ ι₂ → ℤ) :
    IsRealSym ((-Complex.I) • singleMode s k₀ 1 + Complex.I • singleMode s (-k₀) 1) := by
  rw [isRealSym_iff]; intro k
  simp only [mFourierCoeff_add_loc, mFourierCoeff_smul_loc, mFourierCoeff_singleMode,
    neg_eq_iff_eq_neg, Complex.star_def, map_add, map_mul, map_neg, Complex.conj_I,
    neg_neg, apply_ite (starRingEnd ℂ), map_one, map_zero]
  rw [add_comm]

/-- Exact Fourier matrix characterization of reality for bounded operators on
`FracSobolev (ι₁ ⊕ ι₂) r₀`. -/
theorem isRealOp_iff_fourierMatrixCoeff
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsRealOp A ↔ ∀ l₀ l j₀ j,
      fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j) =
        starRingEnd ℂ (fourierMatrixCoeff A l₀ l j₀ j) := by
  refine ⟨fun hA l₀ l j₀ j ↦ ?_, fun h u hu ↦ ?_⟩
  · -- Step 1: Test reality on real-symmetric cosine and sine modes at `(l₀, j₀)`.
    let k₀ := Sum.elim l₀ j₀
    let k₁ := Sum.elim l j
    have hcos := (isRealSym_iff _).1 (hA _ (isRealSym_cosMode r₀ k₀)) k₁
    have hsin := (isRealSym_iff _).1 (hA _ (isRealSym_sinMode r₀ k₀)) k₁
    rw [map_add A, mFourierCoeff_add_loc, mFourierCoeff_add_loc, star_add] at hcos
    rw [map_add A, map_smul A, map_smul A, mFourierCoeff_add_loc, mFourierCoeff_smul_loc,
      mFourierCoeff_smul_loc, mFourierCoeff_add_loc, mFourierCoeff_smul_loc,
      mFourierCoeff_smul_loc, star_add, star_mul, star_mul] at hsin
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg] at hcos hsin
    have hcosEntry : fourierMatrixCoeff A l₀ (-l) j₀ (-j) +
        fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j) =
        starRingEnd ℂ (fourierMatrixCoeff A l₀ l j₀ j) +
          starRingEnd ℂ (fourierMatrixCoeff A (-l₀) l (-j₀) j) := by
      simpa only [fourierMatrixCoeff_apply, k₀, k₁, sumElim_neg] using hcos
    have hsinEntry : (-Complex.I) * fourierMatrixCoeff A l₀ (-l) j₀ (-j) +
        Complex.I * fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j) =
        Complex.I * starRingEnd ℂ (fourierMatrixCoeff A l₀ l j₀ j) +
          (-Complex.I) * starRingEnd ℂ (fourierMatrixCoeff A (-l₀) l (-j₀) j) := by
      simpa only [fourierMatrixCoeff_apply, k₀, k₁, sumElim_neg, mul_comm _ Complex.I,
        mul_comm _ (-Complex.I)] using hsin
    -- Step 2: Eliminate the cross-frequency entry via `hcosEntry - i * hsinEntry`.
    have hdouble : (2 : ℂ) * fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j) =
        2 * starRingEnd ℂ (fourierMatrixCoeff A l₀ l j₀ j) := by
      calc (2 : ℂ) * fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j)
          = (fourierMatrixCoeff A l₀ (-l) j₀ (-j) +
              fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j)) -
              Complex.I * ((-Complex.I) * fourierMatrixCoeff A l₀ (-l) j₀ (-j) +
                Complex.I * fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j)) := by
              ring_nf; rw [Complex.I_sq]; ring
        _ = (starRingEnd ℂ (fourierMatrixCoeff A l₀ l j₀ j) +
              starRingEnd ℂ (fourierMatrixCoeff A (-l₀) l (-j₀) j)) -
              Complex.I * (Complex.I * starRingEnd ℂ (fourierMatrixCoeff A l₀ l j₀ j) +
                (-Complex.I) * starRingEnd ℂ (fourierMatrixCoeff A (-l₀) l (-j₀) j)) := by
              rw [hcosEntry, hsinEntry]
        _ = 2 * starRingEnd ℂ (fourierMatrixCoeff A l₀ l j₀ j) := by
              ring_nf; rw [Complex.I_sq]; ring
    exact mul_left_cancel₀ two_ne_zero hdouble
  · rw [isRealSym_iff]; intro k
    let l : ι₁ → ℤ := fun i ↦ k (Sum.inl i)
    let j : ι₂ → ℤ := fun i ↦ k (Sum.inr i)
    have hk : k = Sum.elim l j := by ext x; cases x <;> rfl
    have hnk : -k = Sum.elim (-l) (-j) := by rw [hk, sumElim_neg]
    rw [hnk, hk, mFourierCoeff_apply_eq_tsum, mFourierCoeff_apply_eq_tsum,
      ← (Equiv.neg ((ι₁ → ℤ) × (ι₂ → ℤ))).tsum_eq]
    change _ = Complex.conjCLE (∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
      fourierMatrixCoeff A p.1 l p.2 j * mFourierCoeff u.val (Sum.elim p.1 p.2))
    rw [Complex.conjCLE.map_tsum]
    refine tsum_congr fun p ↦ ?_
    simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Complex.conjCLE_apply, map_mul]
    rw [h p.1 l p.2 j, ← sumElim_neg, ← Complex.star_def, (isRealSym_iff u).1 hu _]

/-- Exact Fourier matrix characterization of reversibility for bounded operators on
`FracSobolev (ι₁ ⊕ ι₂) r₀`. -/
theorem isReversibleOp_iff_fourierMatrixCoeff
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibleOp A ↔ ∀ l₀ l j₀ j,
      fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j) = -fourierMatrixCoeff A l₀ l j₀ j := by
  refine ⟨fun hA l₀ l j₀ j ↦ ?_, fun h ↦ ?_⟩
  · rw [isReversibleOp_iff] at hA
    have h1 := fourierMatrixCoeff_comp_negInvolution A l₀ (-l) j₀ (-j)
    rw [hA, fourierMatrixCoeff_neg, fourierMatrixCoeff_negInvolution_comp, neg_neg, neg_neg] at h1
    exact h1.symm
  · rw [isReversibleOp_iff]
    refine ext_of_fourierMatrixCoeff_eq fun l₀ l j₀ j ↦ ?_
    rw [fourierMatrixCoeff_comp_negInvolution, fourierMatrixCoeff_neg,
      fourierMatrixCoeff_negInvolution_comp]
    have h1 := h (-l₀) l (-j₀) j
    rw [neg_neg, neg_neg] at h1
    rw [h1, neg_neg]

/-- Exact Fourier matrix characterization of reversibility-preservation for bounded operators
on `FracSobolev (ι₁ ⊕ ι₂) r₀`. -/
theorem isReversibilityPreservingOp_iff_fourierMatrixCoeff
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibilityPreservingOp A ↔ ∀ l₀ l j₀ j,
      fourierMatrixCoeff A (-l₀) (-l) (-j₀) (-j) = fourierMatrixCoeff A l₀ l j₀ j := by
  refine ⟨fun hA l₀ l j₀ j ↦ ?_, fun h ↦ ?_⟩
  · rw [isReversibilityPreservingOp_iff] at hA
    have h1 := fourierMatrixCoeff_comp_negInvolution A l₀ (-l) j₀ (-j)
    rw [hA, fourierMatrixCoeff_negInvolution_comp, neg_neg, neg_neg] at h1
    exact h1.symm
  · rw [isReversibilityPreservingOp_iff]
    refine ext_of_fourierMatrixCoeff_eq fun l₀ l j₀ j ↦ ?_
    rw [fourierMatrixCoeff_comp_negInvolution, fourierMatrixCoeff_negInvolution_comp]
    have h1 := h (-l₀) l (-j₀) j
    rw [neg_neg, neg_neg] at h1
    exact h1.symm

/-- Reduced Toeplitz kernel characterization of reality for time-Toeplitz operators. -/
theorem isRealOp_iff_toeplitzKernel
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsTimeToeplitz A) :
    IsRealOp A ↔ ∀ l j₀ j,
      toeplitzKernel A (-l) (-j₀) (-j) = starRingEnd ℂ (toeplitzKernel A l j₀ j) := by
  rw [isRealOp_iff_fourierMatrixCoeff]
  refine ⟨fun h l j₀ j ↦ by simpa using h 0 l j₀ j, fun h l₀ l j₀ j ↦ ?_⟩
  rw [hA.fourierMatrixCoeff_eq, hA.fourierMatrixCoeff_eq,
    show -l - -l₀ = -(l - l₀) by abel, h (l - l₀) j₀ j]

/-- Reduced Toeplitz kernel characterization of reversibility for time-Toeplitz operators. -/
theorem isReversibleOp_iff_toeplitzKernel
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsTimeToeplitz A) :
    IsReversibleOp A ↔ ∀ l j₀ j,
      toeplitzKernel A (-l) (-j₀) (-j) = -toeplitzKernel A l j₀ j := by
  rw [isReversibleOp_iff_fourierMatrixCoeff]
  refine ⟨fun h l j₀ j ↦ by simpa using h 0 l j₀ j, fun h l₀ l j₀ j ↦ ?_⟩
  rw [hA.fourierMatrixCoeff_eq, hA.fourierMatrixCoeff_eq,
    show -l - -l₀ = -(l - l₀) by abel, h (l - l₀) j₀ j]

/-- Reduced Toeplitz kernel characterization of reversibility-preservation for time-Toeplitz
operators. -/
theorem isReversibilityPreservingOp_iff_toeplitzKernel
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsTimeToeplitz A) :
    IsReversibilityPreservingOp A ↔ ∀ l j₀ j,
      toeplitzKernel A (-l) (-j₀) (-j) = toeplitzKernel A l j₀ j := by
  rw [isReversibilityPreservingOp_iff_fourierMatrixCoeff]
  refine ⟨fun h l j₀ j ↦ by simpa using h 0 l j₀ j, fun h l₀ l j₀ j ↦ ?_⟩
  rw [hA.fourierMatrixCoeff_eq, hA.fourierMatrixCoeff_eq,
    show -l - -l₀ = -(l - l₀) by abel, h (l - l₀) j₀ j]

end FourierChar

/-! ### 3. Action on Even and Odd Subspaces -/

section Subspaces

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

/-- Equivalence between `IsEvenSym u` and invariance under `negInvolutionCLM s`. -/
theorem isEvenSym_iff_negInvolutionCLM {d : Type*} [Fintype d] {s : ℝ}
    (u : FracSobolev d s) : IsEvenSym u ↔ negInvolutionCLM s u = u := by
  rw [isEvenSym_iff]
  refine ⟨fun h ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
      rw [mFourierCoeff_negInvolutionCLM, h k],
    fun h k ↦ by rw [← mFourierCoeff_negInvolutionCLM, h]⟩

/-- Equivalence between `IsOddSym u` and sign-reversal under `negInvolutionCLM s`. -/
theorem isOddSym_iff_negInvolutionCLM {d : Type*} [Fintype d] {s : ℝ}
    (u : FracSobolev d s) : IsOddSym u ↔ negInvolutionCLM s u = -u := by
  rw [isOddSym_iff]
  refine ⟨fun h ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
      rw [mFourierCoeff_negInvolutionCLM, mFourierCoeff_neg_loc, h k],
    fun h k ↦ by rw [← mFourierCoeff_negInvolutionCLM, h, mFourierCoeff_neg_loc]⟩

/-- A reversible operator maps the even subspace into the odd subspace. -/
theorem IsReversibleOp.maps_even_to_odd
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsReversibleOp A)
    {u : FracSobolev (ι₁ ⊕ ι₂) r₀} (hu : IsEvenSym u) : IsOddSym (A u) := by
  rw [isOddSym_iff_negInvolutionCLM]
  have h1 := hA.apply_negInvolution u
  rw [(isEvenSym_iff_negInvolutionCLM u).1 hu] at h1
  calc negInvolutionCLM r₀ (A u) = -(-negInvolutionCLM r₀ (A u)) := (neg_neg _).symm
    _ = -(A u) := by rw [← h1]

/-- A reversible operator maps the odd subspace into the even subspace. -/
theorem IsReversibleOp.maps_odd_to_even
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsReversibleOp A)
    {u : FracSobolev (ι₁ ⊕ ι₂) r₀} (hu : IsOddSym u) : IsEvenSym (A u) := by
  rw [isEvenSym_iff_negInvolutionCLM]
  have h1 := hA.apply_negInvolution u
  rw [(isOddSym_iff_negInvolutionCLM u).1 hu, map_neg] at h1
  exact (neg_inj.1 h1).symm

/-- A reversibility-preserving operator maps the even subspace into itself. -/
theorem IsReversibilityPreservingOp.maps_even_to_even
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) {u : FracSobolev (ι₁ ⊕ ι₂) r₀} (hu : IsEvenSym u) :
    IsEvenSym (A u) := by
  rw [isEvenSym_iff_negInvolutionCLM]
  have h1 := hA.apply_negInvolution u
  rw [(isEvenSym_iff_negInvolutionCLM u).1 hu] at h1
  exact h1.symm

/-- A reversibility-preserving operator maps the odd subspace into itself. -/
theorem IsReversibilityPreservingOp.maps_odd_to_odd
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) {u : FracSobolev (ι₁ ⊕ ι₂) r₀} (hu : IsOddSym u) :
    IsOddSym (A u) := by
  rw [isOddSym_iff_negInvolutionCLM]
  have h1 := hA.apply_negInvolution u
  rw [(isOddSym_iff_negInvolutionCLM u).1 hu, map_neg] at h1
  exact h1.symm

private theorem evenPart_isEvenSym {d : Type*} [Fintype d] {s : ℝ} (u : FracSobolev d s) :
    IsEvenSym ((1 / 2 : ℂ) • (u + negInvolutionCLM s u)) := by
  rw [isEvenSym_iff_negInvolutionCLM, map_smul, map_add, negInvolutionCLM_involutive, add_comm]

private theorem oddPart_isOddSym {d : Type*} [Fintype d] {s : ℝ} (u : FracSobolev d s) :
    IsOddSym ((1 / 2 : ℂ) • (u - negInvolutionCLM s u)) := by
  rw [isOddSym_iff_negInvolutionCLM, map_smul, map_sub, negInvolutionCLM_involutive, ← smul_neg,
    neg_sub]

private theorem evenPart_add_oddPart {d : Type*} [Fintype d] {s : ℝ} (u : FracSobolev d s) :
    (1 / 2 : ℂ) • (u + negInvolutionCLM s u) +
      (1 / 2 : ℂ) • (u - negInvolutionCLM s u) = u := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ u, smul_smul]; norm_num

private theorem evenPart_sub_oddPart {d : Type*} [Fintype d] {s : ℝ} (u : FracSobolev d s) :
    (1 / 2 : ℂ) • (u + negInvolutionCLM s u) -
      (1 / 2 : ℂ) • (u - negInvolutionCLM s u) = negInvolutionCLM s u := by
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℂ (negInvolutionCLM s u), smul_smul]; norm_num

/-- Characterization of reversibility via swapping the even and odd subspaces. -/
theorem isReversibleOp_iff_maps_even_odd
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibleOp A ↔
      (∀ u, IsEvenSym u → IsOddSym (A u)) ∧ (∀ u, IsOddSym u → IsEvenSym (A u)) := by
  refine ⟨fun hA ↦ ⟨fun _ hu ↦ hA.maps_even_to_odd hu, fun _ hu ↦ hA.maps_odd_to_even hu⟩,
    fun ⟨hEO, hOE⟩ ↦ (isReversibleOp_iff_apply A).2 fun u ↦ ?_⟩
  let uE := (1 / 2 : ℂ) • (u + negInvolutionCLM r₀ u)
  let uO := (1 / 2 : ℂ) • (u - negInvolutionCLM r₀ u)
  have h1 := (isOddSym_iff_negInvolutionCLM (A uE)).1 (hEO uE (evenPart_isEvenSym u))
  have h2 := (isEvenSym_iff_negInvolutionCLM (A uO)).1 (hOE uO (oddPart_isOddSym u))
  calc A (negInvolutionCLM r₀ u) = A (uE - uO) := by rw [evenPart_sub_oddPart]
    _ = A uE - A uO := map_sub A uE uO
    _ = -negInvolutionCLM r₀ (A uE) - negInvolutionCLM r₀ (A uO) := by rw [h1, h2]; abel
    _ = -negInvolutionCLM r₀ (A (uE + uO)) := by rw [map_add A uE uO, map_add]; abel
    _ = -negInvolutionCLM r₀ (A u) := by rw [evenPart_add_oddPart]

/-- Characterization of reversibility-preservation via invariance of the even and odd
subspaces. -/
theorem isReversibilityPreservingOp_iff_maps_even_odd
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsReversibilityPreservingOp A ↔
      (∀ u, IsEvenSym u → IsEvenSym (A u)) ∧ (∀ u, IsOddSym u → IsOddSym (A u)) := by
  refine ⟨fun hA ↦ ⟨fun _ hu ↦ hA.maps_even_to_even hu, fun _ hu ↦ hA.maps_odd_to_odd hu⟩,
    fun ⟨hEE, hOO⟩ ↦ (isReversibilityPreservingOp_iff_apply A).2 fun u ↦ ?_⟩
  let uE := (1 / 2 : ℂ) • (u + negInvolutionCLM r₀ u)
  let uO := (1 / 2 : ℂ) • (u - negInvolutionCLM r₀ u)
  have h1 := (isEvenSym_iff_negInvolutionCLM (A uE)).1 (hEE uE (evenPart_isEvenSym u))
  have h2 := (isOddSym_iff_negInvolutionCLM (A uO)).1 (hOO uO (oddPart_isOddSym u))
  calc A (negInvolutionCLM r₀ u) = A (uE - uO) := by rw [evenPart_sub_oddPart]
    _ = A uE - A uO := map_sub A uE uO
    _ = negInvolutionCLM r₀ (A uE) - (-negInvolutionCLM r₀ (A uO)) := by rw [h1, h2]; abel
    _ = negInvolutionCLM r₀ (A (uE + uO)) := by rw [map_add A uE uO, map_add]; abel
    _ = negInvolutionCLM r₀ (A u) := by rw [evenPart_add_oddPart]

end Subspaces

/-! ### 4. Algebraic, Composition, Truncation, and Topological Closure -/

section Closure

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

/-- The zero operator is real. -/
@[simp]
theorem isRealOp_zero : IsRealOp (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :=
  fun _ _ ↦ by simpa only [zero_apply] using isRealSym_zero (s := r₀)

/-- The identity operator is real. -/
@[simp]
theorem isRealOp_id : IsRealOp (ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) :=
  fun _ hu ↦ hu

/-- Sum of two real operators is real. -/
theorem IsRealOp.add {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsRealOp A) (hB : IsRealOp B) : IsRealOp (A + B) :=
  fun u hu ↦ by simpa only [add_apply] using (hA u hu).add (hB u hu)

/-- Negation of a real operator is real. -/
theorem IsRealOp.neg {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsRealOp A) : IsRealOp (-A) := fun u hu ↦ by
  simpa using (hA u hu).smul_real (r := -1)

/-- Difference of two real operators is real. -/
theorem IsRealOp.sub {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsRealOp A) (hB : IsRealOp B) : IsRealOp (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- Real scalar multiple of a real operator is real. -/
theorem IsRealOp.smul_real (c : ℝ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsRealOp A) :
    IsRealOp (c • A) := fun u hu ↦ by
  simpa using (hA u hu).smul_real (r := c)

/-- Composition of two real operators is real. -/
theorem IsRealOp.comp {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsRealOp A) (hB : IsRealOp B) : IsRealOp (A.comp B) :=
  fun u hu ↦ hA (B u) (hB u hu)

/-- Low-pass off-diagonal frequency cutoff `toeplitzTrunc N` preserves `IsRealOp`. -/
theorem IsRealOp.toeplitzTrunc (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsRealOp A) :
    IsRealOp (toeplitzTrunc N A) := by
  rw [isRealOp_iff_fourierMatrixCoeff] at hA ⊢
  intro l₀ l j₀ j
  rw [fourierMatrixCoeff_toeplitzTrunc, fourierMatrixCoeff_toeplitzTrunc,
    sumElim_sub_neg, torusSplitBracket_neg]
  split_ifs
  · exact hA l₀ l j₀ j
  · simp only [map_zero]

/-- High-pass off-diagonal frequency cutoff `toeplitzTruncPerp N` preserves `IsRealOp`. -/
theorem IsRealOp.toeplitzTruncPerp (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsRealOp A) :
    IsRealOp (toeplitzTruncPerp N A) := by
  rw [toeplitzTruncPerp_apply]; exact hA.sub (hA.toeplitzTrunc N)

/-- The set of real operators is closed in the operator norm topology. -/
theorem isClosed_isRealOp :
    IsClosed { A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ | IsRealOp A } := by
  have heq :
      { A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ | IsRealOp A } =
        ⋂ u : { u : FracSobolev (ι₁ ⊕ ι₂) r₀ // IsRealSym u },
          (ContinuousLinearMap.apply ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀) u.1) ⁻¹'
            { v : FracSobolev (ι₁ ⊕ ι₂) r₀ | IsRealSym v } := by
    ext A
    simp only [Set.mem_ofPred_eq, isRealOp_iff, Set.mem_iInter, Set.mem_preimage,
      ContinuousLinearMap.apply_apply, Subtype.forall]
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_isRealSym.preimage
    (ContinuousLinearMap.apply ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀) u.1).continuous

/-- The zero operator is reversible. -/
@[simp]
theorem isReversibleOp_zero :
    IsReversibleOp (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) := by
  simp only [isReversibleOp_iff, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    neg_zero]

/-- Sum of two reversible operators is reversible. -/
theorem IsReversibleOp.add {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibleOp A) (hB : IsReversibleOp B) : IsReversibleOp (A + B) := by
  rw [isReversibleOp_iff] at hA hB ⊢
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hA, hB, neg_add]

/-- Negation of a reversible operator is reversible. -/
theorem IsReversibleOp.neg {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibleOp A) : IsReversibleOp (-A) := by
  rw [isReversibleOp_iff] at hA ⊢
  rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, hA]

/-- Difference of two reversible operators is reversible. -/
theorem IsReversibleOp.sub {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibleOp A) (hB : IsReversibleOp B) : IsReversibleOp (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- Complex scalar multiple of a reversible operator is reversible. -/
theorem IsReversibleOp.smul (c : ℂ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsReversibleOp A) :
    IsReversibleOp (c • A) := by
  rw [isReversibleOp_iff] at hA ⊢
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hA, smul_neg]

/-- Real scalar multiple of a reversible operator is reversible. -/
theorem IsReversibleOp.smul_real (c : ℝ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsReversibleOp A) :
    IsReversibleOp (c • A) := by simpa using hA.smul (c : ℂ)

/-- Low-pass off-diagonal frequency cutoff `toeplitzTrunc N` preserves `IsReversibleOp`. -/
theorem IsReversibleOp.toeplitzTrunc (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsReversibleOp A) :
    IsReversibleOp (toeplitzTrunc N A) := by
  rw [isReversibleOp_iff_fourierMatrixCoeff] at hA ⊢
  intro l₀ l j₀ j
  rw [fourierMatrixCoeff_toeplitzTrunc, fourierMatrixCoeff_toeplitzTrunc,
    sumElim_sub_neg, torusSplitBracket_neg]
  split_ifs
  · exact hA l₀ l j₀ j
  · simp only [neg_zero]

/-- High-pass off-diagonal frequency cutoff `toeplitzTruncPerp N` preserves `IsReversibleOp`. -/
theorem IsReversibleOp.toeplitzTruncPerp (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsReversibleOp A) :
    IsReversibleOp (toeplitzTruncPerp N A) := by
  rw [toeplitzTruncPerp_apply]; exact hA.sub (hA.toeplitzTrunc N)

/-- The set of reversible operators is closed in the operator norm topology. -/
theorem isClosed_isReversibleOp : IsClosed
    { A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ | IsReversibleOp A } := by
  let R := (negInvolutionCLM (d := ι₁ ⊕ ι₂) r₀).toContinuousLinearMap
  have heq :
      { A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ | IsReversibleOp A } =
        { A | R.precomp (FracSobolev (ι₁ ⊕ ι₂) r₀) A =
          -R.postcomp (FracSobolev (ι₁ ⊕ ι₂) r₀) A } := by
    ext A
    simp only [Set.mem_ofPred_eq, isReversibleOp_iff, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.postcomp_apply, R]
  rw [heq]
  exact isClosed_eq (R.precomp (FracSobolev (ι₁ ⊕ ι₂) r₀)).continuous
    (R.postcomp (FracSobolev (ι₁ ⊕ ι₂) r₀)).continuous.neg

/-- The zero operator is reversibility-preserving. -/
@[simp]
theorem isReversibilityPreservingOp_zero :
    IsReversibilityPreservingOp
      (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) := by
  simp only [isReversibilityPreservingOp_iff, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

/-- The identity operator is reversibility-preserving. -/
@[simp]
theorem isReversibilityPreservingOp_id :
    IsReversibilityPreservingOp (ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) := by
  simp only [isReversibilityPreservingOp_iff, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]

/-- Sum of two reversibility-preserving operators is reversibility-preserving. -/
theorem IsReversibilityPreservingOp.add
    {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) (hB : IsReversibilityPreservingOp B) :
    IsReversibilityPreservingOp (A + B) := by
  rw [isReversibilityPreservingOp_iff] at hA hB ⊢
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hA, hB]

/-- Negation of a reversibility-preserving operator is reversibility-preserving. -/
theorem IsReversibilityPreservingOp.neg
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) : IsReversibilityPreservingOp (-A) := by
  rw [isReversibilityPreservingOp_iff] at hA ⊢
  rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, hA]

/-- Difference of two reversibility-preserving operators is reversibility-preserving. -/
theorem IsReversibilityPreservingOp.sub
    {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) (hB : IsReversibilityPreservingOp B) :
    IsReversibilityPreservingOp (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- Complex scalar multiple of a reversibility-preserving operator is reversibility-preserving. -/
theorem IsReversibilityPreservingOp.smul (c : ℂ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) : IsReversibilityPreservingOp (c • A) := by
  rw [isReversibilityPreservingOp_iff] at hA ⊢
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hA]

/-- Real scalar multiple of a reversibility-preserving operator is reversibility-preserving. -/
theorem IsReversibilityPreservingOp.smul_real (c : ℝ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) : IsReversibilityPreservingOp (c • A) := by
  simpa using hA.smul (c : ℂ)

/-- Low-pass off-diagonal frequency cutoff `toeplitzTrunc N` preserves
`IsReversibilityPreservingOp`. -/
theorem IsReversibilityPreservingOp.toeplitzTrunc (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) : IsReversibilityPreservingOp (toeplitzTrunc N A) := by
  rw [isReversibilityPreservingOp_iff_fourierMatrixCoeff] at hA ⊢
  intro l₀ l j₀ j
  rw [fourierMatrixCoeff_toeplitzTrunc, fourierMatrixCoeff_toeplitzTrunc,
    sumElim_sub_neg, torusSplitBracket_neg]
  split_ifs
  · exact hA l₀ l j₀ j
  · rfl

/-- High-pass off-diagonal frequency cutoff `toeplitzTruncPerp N` preserves
`IsReversibilityPreservingOp`. -/
theorem IsReversibilityPreservingOp.toeplitzTruncPerp (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) :
    IsReversibilityPreservingOp (toeplitzTruncPerp N A) := by
  rw [toeplitzTruncPerp_apply]; exact hA.sub (hA.toeplitzTrunc N)

/-- The set of reversibility-preserving operators is closed in the operator norm topology. -/
theorem isClosed_isReversibilityPreservingOp : IsClosed
    { A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ |
      IsReversibilityPreservingOp A } := by
  let R := (negInvolutionCLM (d := ι₁ ⊕ ι₂) r₀).toContinuousLinearMap
  have heq :
      { A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ |
        IsReversibilityPreservingOp A } =
        { A | R.precomp (FracSobolev (ι₁ ⊕ ι₂) r₀) A =
          R.postcomp (FracSobolev (ι₁ ⊕ ι₂) r₀) A } := by
    ext A
    simp only [Set.mem_ofPred_eq, isReversibilityPreservingOp_iff,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.postcomp_apply, R]
  rw [heq]
  exact isClosed_eq (R.precomp (FracSobolev (ι₁ ⊕ ι₂) r₀)).continuous
    (R.postcomp (FracSobolev (ι₁ ⊕ ι₂) r₀)).continuous

/-- Composition of two reversible operators is reversibility-preserving. -/
theorem IsReversibleOp.comp_reversible
    {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibleOp A) (hB : IsReversibleOp B) :
    IsReversibilityPreservingOp (A.comp B) := by
  rw [isReversibilityPreservingOp_iff]
  rw [isReversibleOp_iff] at hA hB
  calc (A.comp B).comp (negInvolutionCLM r₀).toContinuousLinearMap
      = A.comp (B.comp (negInvolutionCLM r₀).toContinuousLinearMap) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = -((A.comp (negInvolutionCLM r₀).toContinuousLinearMap).comp B) := by
        rw [hB, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]
    _ = (negInvolutionCLM r₀).toContinuousLinearMap.comp (A.comp B) := by
        rw [hA, ContinuousLinearMap.neg_comp, neg_neg, ContinuousLinearMap.comp_assoc]

/-- Composition of two reversibility-preserving operators is reversibility-preserving. -/
theorem IsReversibilityPreservingOp.comp_revPres
    {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) (hB : IsReversibilityPreservingOp B) :
    IsReversibilityPreservingOp (A.comp B) := by
  rw [isReversibilityPreservingOp_iff] at hA hB ⊢
  calc (A.comp B).comp (negInvolutionCLM r₀).toContinuousLinearMap
      = (A.comp (negInvolutionCLM r₀).toContinuousLinearMap).comp B := by
        rw [ContinuousLinearMap.comp_assoc, hB, ← ContinuousLinearMap.comp_assoc]
    _ = (negInvolutionCLM r₀).toContinuousLinearMap.comp (A.comp B) := by
        rw [hA, ContinuousLinearMap.comp_assoc]

/-- Composition of a reversible operator with a reversibility-preserving operator is
reversible. -/
theorem IsReversibleOp.comp_revPres
    {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibleOp A) (hB : IsReversibilityPreservingOp B) :
    IsReversibleOp (A.comp B) := by
  rw [isReversibleOp_iff] at hA ⊢
  rw [isReversibilityPreservingOp_iff] at hB
  calc (A.comp B).comp (negInvolutionCLM r₀).toContinuousLinearMap
      = (A.comp (negInvolutionCLM r₀).toContinuousLinearMap).comp B := by
        rw [ContinuousLinearMap.comp_assoc, hB, ← ContinuousLinearMap.comp_assoc]
    _ = -((negInvolutionCLM r₀).toContinuousLinearMap.comp (A.comp B)) := by
        rw [hA, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]

/-- Composition of a reversibility-preserving operator with a reversible operator is
reversible. -/
theorem IsReversibilityPreservingOp.comp_reversible
    {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsReversibilityPreservingOp A) (hB : IsReversibleOp B) :
    IsReversibleOp (A.comp B) := by
  rw [isReversibleOp_iff] at hB ⊢
  rw [isReversibilityPreservingOp_iff] at hA
  calc (A.comp B).comp (negInvolutionCLM r₀).toContinuousLinearMap
      = -((A.comp (negInvolutionCLM r₀).toContinuousLinearMap).comp B) := by
        rw [ContinuousLinearMap.comp_assoc, hB, ContinuousLinearMap.comp_neg,
          ContinuousLinearMap.comp_assoc]
    _ = -((negInvolutionCLM r₀).toContinuousLinearMap.comp (A.comp B)) := by
        rw [hA, ContinuousLinearMap.comp_assoc]

end Closure

/-! ### 5. Multiplication Operators on Supercritical Product Tori -/

section MultiplicationOps

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

/-- Exact Fourier matrix entry of the multiplication operator `sobolevMulCLM hs M`. -/
theorem fourierMatrixCoeff_sobolevMulCLM
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀)
    (M : FracSobolev (ι₁ ⊕ ι₂) r₀) (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (sobolevMulCLM hs M) l₀ l j₀ j =
      mFourierCoeff M.val (Sum.elim (l - l₀) (j - j₀)) := by
  rw [fourierMatrixCoeff_apply, sobolevMulCLM_apply, mFourierCoeff_sobolevMul, seqConv_apply]
  have heq : (fun m : ι₁ ⊕ ι₂ → ℤ ↦
        mFourierCoeff M.val m *
          mFourierCoeff (singleMode r₀ (Sum.elim l₀ j₀) 1).val (Sum.elim l j - m)) =
      fun m ↦ if m = Sum.elim (l - l₀) (j - j₀)
        then mFourierCoeff M.val (Sum.elim (l - l₀) (j - j₀)) else 0 := by
    ext m
    rw [mFourierCoeff_singleMode]
    have hiff : Sum.elim l j - m = Sum.elim l₀ j₀ ↔ m = Sum.elim (l - l₀) (j - j₀) := by
      rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, eq_comm, sumElim_sub]
    simp only [hiff]
    split_ifs with hm
    · rw [hm, mul_one]
    · rw [mul_zero]
  rw [heq, tsum_ite_eq]

/-- Every Sobolev multiplication operator `sobolevMulCLM hs M` is time-Toeplitz. -/
theorem isTimeToeplitz_sobolevMulCLM
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) (M : FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsTimeToeplitz (sobolevMulCLM hs M) := by
  rw [isTimeToeplitz_iff]
  intro l l₀ j j₀
  simp only [fourierMatrixCoeff_sobolevMulCLM, sub_zero]

/-- Multiplication by a real-symmetric symbol `M` is a real operator. -/
theorem isRealOp_sobolevMulCLM_of_isRealSym
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) {M : FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hM : IsRealSym M) : IsRealOp (sobolevMulCLM hs M) := fun u hu ↦ by
  rw [sobolevMulCLM_apply]; exact hM.sobolevMul hs hu

/-- Multiplication by an even symbol `M` is reversibility-preserving. -/
theorem isReversibilityPreservingOp_sobolevMulCLM_of_isEvenSym
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) {M : FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hM : IsEvenSym M) : IsReversibilityPreservingOp (sobolevMulCLM hs M) := by
  rw [isReversibilityPreservingOp_iff_fourierMatrixCoeff]
  intro l₀ l j₀ j
  rw [fourierMatrixCoeff_sobolevMulCLM, fourierMatrixCoeff_sobolevMulCLM, sumElim_sub_neg]
  exact (isEvenSym_iff M).1 hM _

/-- Multiplication by an odd symbol `M` is reversible. -/
theorem isReversibleOp_sobolevMulCLM_of_isOddSym
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) {M : FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hM : IsOddSym M) : IsReversibleOp (sobolevMulCLM hs M) := by
  rw [isReversibleOp_iff_fourierMatrixCoeff]
  intro l₀ l j₀ j
  rw [fourierMatrixCoeff_sobolevMulCLM, fourierMatrixCoeff_sobolevMulCLM, sumElim_sub_neg]
  exact (isOddSym_iff M).1 hM _

/-- Exact off-diagonal profile of `sobolevMulCLM hs M`. -/
theorem offDiagProfile_sobolevMulCLM
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) (M : FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (sobolevMulCLM hs M) p = ‖mFourierCoeff M.val (Sum.elim p.1 p.2)‖ := by
  rw [offDiagProfile_apply]
  have heq : (fun j₀ : ι₂ → ℤ ↦
        ‖toeplitzKernel (sobolevMulCLM hs M) p.1 j₀ (j₀ + p.2)‖) =
      fun _ ↦ ‖mFourierCoeff M.val (Sum.elim p.1 p.2)‖ := funext fun j₀ ↦ by
    rw [toeplitzKernel_apply, fourierMatrixCoeff_sobolevMulCLM, sub_zero, add_sub_cancel_left]
  rw [heq, ciSup_const]

/-- Multiplication by `toLower h M` for `M : FracSobolev (ι₁ ⊕ ι₂) s` (`r₀ ≤ s`) satisfies
`HasOffDiagBound s`. -/
theorem hasOffDiagBound_sobolevMulCLM
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) {s : ℝ} (h : r₀ ≤ s)
    (M : FracSobolev (ι₁ ⊕ ι₂) s) :
    HasOffDiagBound s (sobolevMulCLM hs (toLower h M)) := by
  refine HasOffDiagBound.of_summable ?_
  let e := (Equiv.sumArrowEquivProdArrow ι₁ ι₂ ℤ).symm
  have hsum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (e p) ^ (2 * s) * ‖mFourierCoeff M.val (e p)‖ ^ 2 :=
    e.summable_iff.2 (summable_torusSplitBracket_mul_norm_sq M)
  exact hsum.congr fun p ↦ by
    change torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        ‖mFourierCoeff M.val (Sum.elim p.1 p.2)‖ ^ 2 = _
    rw [offDiagProfile_sobolevMulCLM, val_toLower]

/-- Exact identity between `offDiagNorm s (sobolevMulCLM hs (toLower h M))` and
`splitNorm s M`. -/
theorem offDiagNorm_sobolevMulCLM_eq
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) {s : ℝ} (h : r₀ ≤ s)
    (M : FracSobolev (ι₁ ⊕ ι₂) s) :
    offDiagNorm s (sobolevMulCLM hs (toLower h M)) = splitNorm s M := by
  rw [offDiagNorm_apply, splitNorm_apply]
  refine congrArg Real.sqrt ?_
  let e := (Equiv.sumArrowEquivProdArrow ι₁ ι₂ ℤ).symm
  rw [← e.tsum_eq]
  exact tsum_congr fun p ↦ by
    change torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        offDiagProfile (sobolevMulCLM hs (toLower h M)) p ^ 2 =
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        ‖mFourierCoeff M.val (Sum.elim p.1 p.2)‖ ^ 2
    rw [offDiagProfile_sobolevMulCLM, val_toLower]

/-- Upper bound `offDiagNorm s (sobolevMulCLM hs (toLower h M)) ≤ splitNorm s M`. -/
theorem offDiagNorm_sobolevMulCLM_le
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) {s : ℝ} (h : r₀ ≤ s)
    (M : FracSobolev (ι₁ ⊕ ι₂) s) :
    offDiagNorm s (sobolevMulCLM hs (toLower h M)) ≤ splitNorm s M :=
  (offDiagNorm_sobolevMulCLM_eq hs h M).le

/-- Self-regularity `HasOffDiagBound r₀` for `sobolevMulCLM hs M`. -/
theorem hasOffDiagBound_sobolevMulCLM_self
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) (M : FracSobolev (ι₁ ⊕ ι₂) r₀) :
    HasOffDiagBound r₀ (sobolevMulCLM hs M) := by
  simpa only [toLower_refl] using hasOffDiagBound_sobolevMulCLM hs le_rfl M

/-- Self-regularity identity `offDiagNorm r₀ (sobolevMulCLM hs M) = splitNorm r₀ M`. -/
theorem offDiagNorm_sobolevMulCLM_self
    (hs : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < r₀) (M : FracSobolev (ι₁ ⊕ ι₂) r₀) :
    offDiagNorm r₀ (sobolevMulCLM hs M) = splitNorm r₀ M := by
  simpa only [toLower_refl] using offDiagNorm_sobolevMulCLM_eq hs le_rfl M

end MultiplicationOps

/-! ### 6. Non-Vacuity and Strict Separation Witnesses -/

section Witnesses

private def witnessMode : Fin 1 ⊕ Fin 1 → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

private theorem inl_one_ne_zero : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 0)

private theorem witnessMode_ne_neg : witnessMode ≠ -witnessMode := fun h ↦ by
  have h0 := congrFun h (Sum.inl 0)
  simp only [witnessMode, Pi.neg_apply, Sum.elim_inl] at h0
  omega

private theorem witnessMode_ne_zero : witnessMode ≠ 0 := fun h ↦
  inl_one_ne_zero <| funext fun i ↦ by
    simpa only [witnessMode, Pi.zero_apply, Sum.elim_inl] using congrFun h (Sum.inl i)

private def witnessSinSymbol : FracSobolev (Fin 1 ⊕ Fin 1) 2 :=
  singleMode 2 witnessMode (-Complex.I) + singleMode 2 (-witnessMode) Complex.I

private theorem mFourierCoeff_witnessSinSymbol (k : Fin 1 ⊕ Fin 1 → ℤ) :
    mFourierCoeff witnessSinSymbol.val k =
      (if k = witnessMode then -Complex.I else 0) +
        (if k = -witnessMode then Complex.I else 0) := by
  simp only [witnessSinSymbol, mFourierCoeff_add_loc, mFourierCoeff_singleMode]

private theorem witnessSinSymbol_at_pos :
    mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) = -Complex.I := by
  rw [show Sum.elim (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ (0 : ℤ)) = witnessMode from rfl,
    mFourierCoeff_witnessSinSymbol, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h witnessMode_ne_neg, add_zero]

private theorem witnessSinSymbol_at_neg :
    mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)) = Complex.I := by
  rw [show Sum.elim (fun _ : Fin 1 ↦ (-1 : ℤ)) (fun _ : Fin 1 ↦ (0 : ℤ)) = -witnessMode by
      ext x; cases x <;> rfl,
    mFourierCoeff_witnessSinSymbol,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm witnessMode_ne_neg,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]

private theorem witnessSinSymbol_at_zero :
    mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) = 0 := by
  rw [show Sum.elim (fun _ : Fin 1 ↦ (0 : ℤ)) (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 by
      ext x; cases x <;> rfl,
    mFourierCoeff_witnessSinSymbol,
    ite_eq_right_iff.mpr fun h ↦ absurd h witnessMode_ne_zero.symm,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm (neg_ne_zero.2 witnessMode_ne_zero), add_zero]

private theorem witnessSinSymbol_isRealSym : IsRealSym witnessSinSymbol := by
  rw [isRealSym_iff]; intro k
  simp only [mFourierCoeff_witnessSinSymbol, neg_eq_iff_eq_neg, Complex.star_def,
    map_add, apply_ite (starRingEnd ℂ), map_neg, Complex.conj_I, neg_neg, map_zero]
  rw [add_comm]

private theorem witnessSinSymbol_isOddSym : IsOddSym witnessSinSymbol := by
  rw [isOddSym_iff]; intro k
  simp only [mFourierCoeff_witnessSinSymbol, neg_eq_iff_eq_neg, neg_add, neg_ite,
    neg_neg, neg_zero]
  rw [add_comm]

private theorem witnessSupercrit : (Fintype.card (Fin 1 ⊕ Fin 1) : ℝ) / 2 < (2 : ℝ) := by
  norm_num

/-- Non-vacuity: `id` on `FracSobolev (Fin 1 ⊕ Fin 1) 2` is time-Toeplitz, real, and
reversibility-preserving, but not reversible. -/
theorem exists_isRealOp_and_isReversibilityPreservingOp_and_not_isReversibleOp :
    ∃ A : FracSobolev (Fin 1 ⊕ Fin 1) 2 →L[ℂ] FracSobolev (Fin 1 ⊕ Fin 1) 2,
      IsTimeToeplitz A ∧ IsRealOp A ∧ IsReversibilityPreservingOp A ∧ ¬ IsReversibleOp A := by
  refine ⟨ContinuousLinearMap.id ℂ _, isTimeToeplitz_id, isRealOp_id,
    isReversibilityPreservingOp_id, fun hrev ↦ ?_⟩
  have h0 := (isReversibleOp_iff_fourierMatrixCoeff _).1 hrev 0 0 0 0
  simp only [neg_zero, fourierMatrixCoeff_id, and_self, ↓reduceIte] at h0
  norm_num at h0

/-- Separation: `Complex.I • id` on `FracSobolev (Fin 1 ⊕ Fin 1) 2` is time-Toeplitz and
reversibility-preserving, but neither real nor reversible. -/
theorem exists_isReversibilityPreservingOp_and_not_isRealOp :
    ∃ A : FracSobolev (Fin 1 ⊕ Fin 1) 2 →L[ℂ] FracSobolev (Fin 1 ⊕ Fin 1) 2,
      IsTimeToeplitz A ∧ IsReversibilityPreservingOp A ∧ ¬ IsRealOp A ∧ ¬ IsReversibleOp A := by
  let A : FracSobolev (Fin 1 ⊕ Fin 1) 2 →L[ℂ] FracSobolev (Fin 1 ⊕ Fin 1) 2 :=
    Complex.I • ContinuousLinearMap.id ℂ _
  refine ⟨A, isTimeToeplitz_id.smul Complex.I, isReversibilityPreservingOp_id.smul Complex.I,
    fun hreal ↦ ?_, fun hrev ↦ ?_⟩
  · have h0 := (isRealOp_iff_fourierMatrixCoeff A).1 hreal 0 0 0 0
    simp only [A, neg_zero, fourierMatrixCoeff_smul, fourierMatrixCoeff_id, and_self,
      ↓reduceIte, mul_one, Complex.conj_I] at h0
    have him := congrArg Complex.im h0; norm_num at him
  · have h0 := (isReversibleOp_iff_fourierMatrixCoeff A).1 hrev 0 0 0 0
    simp only [A, neg_zero, fourierMatrixCoeff_smul, fourierMatrixCoeff_id, and_self,
      ↓reduceIte, mul_one] at h0
    have him := congrArg Complex.im h0; norm_num at him

/-- Non-vacuity: multiplication by `witnessSinSymbol` on `FracSobolev (Fin 1 ⊕ Fin 1) 2`
is time-Toeplitz, real, and reversible, but not reversibility-preserving. -/
theorem exists_isRealOp_and_isReversibleOp_and_not_isReversibilityPreservingOp :
    ∃ A : FracSobolev (Fin 1 ⊕ Fin 1) 2 →L[ℂ] FracSobolev (Fin 1 ⊕ Fin 1) 2,
      IsTimeToeplitz A ∧ IsRealOp A ∧ IsReversibleOp A ∧ ¬ IsReversibilityPreservingOp A := by
  let A := sobolevMulCLM witnessSupercrit witnessSinSymbol
  refine ⟨A, isTimeToeplitz_sobolevMulCLM witnessSupercrit witnessSinSymbol,
    isRealOp_sobolevMulCLM_of_isRealSym witnessSupercrit witnessSinSymbol_isRealSym,
    isReversibleOp_sobolevMulCLM_of_isOddSym witnessSupercrit witnessSinSymbol_isOddSym,
    fun hpres ↦ ?_⟩
  have h0 := (isReversibilityPreservingOp_iff_fourierMatrixCoeff A).1 hpres
    0 (fun _ ↦ 1) 0 (fun _ ↦ 0)
  rw [fourierMatrixCoeff_sobolevMulCLM, fourierMatrixCoeff_sobolevMulCLM, sub_zero] at h0
  change mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)) =
    mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) at h0
  rw [witnessSinSymbol_at_neg, witnessSinSymbol_at_pos] at h0
  have him := congrArg Complex.im h0; norm_num at him

/-- Separation: `Complex.I • sobolevMulCLM witnessSupercrit witnessSinSymbol` on
`FracSobolev (Fin 1 ⊕ Fin 1) 2` is time-Toeplitz and reversible, but neither real nor
reversibility-preserving. -/
theorem exists_isReversibleOp_and_not_isRealOp :
    ∃ A : FracSobolev (Fin 1 ⊕ Fin 1) 2 →L[ℂ] FracSobolev (Fin 1 ⊕ Fin 1) 2,
      IsTimeToeplitz A ∧ IsReversibleOp A ∧ ¬ IsRealOp A ∧ ¬ IsReversibilityPreservingOp A := by
  let A := Complex.I • sobolevMulCLM witnessSupercrit witnessSinSymbol
  refine ⟨A, (isTimeToeplitz_sobolevMulCLM witnessSupercrit witnessSinSymbol).smul Complex.I,
    (isReversibleOp_sobolevMulCLM_of_isOddSym witnessSupercrit
      witnessSinSymbol_isOddSym).smul Complex.I,
    fun hreal ↦ ?_, fun hpres ↦ ?_⟩
  · have h0 := (isRealOp_iff_fourierMatrixCoeff A).1 hreal 0 (fun _ ↦ 1) 0 (fun _ ↦ 0)
    rw [fourierMatrixCoeff_smul, fourierMatrixCoeff_smul, fourierMatrixCoeff_sobolevMulCLM,
      fourierMatrixCoeff_sobolevMulCLM, sub_zero] at h0
    change Complex.I * mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)) =
      starRingEnd ℂ
        (Complex.I * mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))) at h0
    rw [witnessSinSymbol_at_neg, witnessSinSymbol_at_pos, Complex.I_mul_I, map_mul,
      Complex.conj_I, map_neg, Complex.conj_I] at h0
    norm_num at h0
  · have h0 := (isReversibilityPreservingOp_iff_fourierMatrixCoeff A).1 hpres
      0 (fun _ ↦ 1) 0 (fun _ ↦ 0)
    rw [fourierMatrixCoeff_smul, fourierMatrixCoeff_smul, fourierMatrixCoeff_sobolevMulCLM,
      fourierMatrixCoeff_sobolevMulCLM, sub_zero] at h0
    change Complex.I * mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)) =
      Complex.I * mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) at h0
    rw [witnessSinSymbol_at_neg, witnessSinSymbol_at_pos, Complex.I_mul_I] at h0
    norm_num at h0

/-- Separation: `id + sobolevMulCLM witnessSupercrit witnessSinSymbol` on
`FracSobolev (Fin 1 ⊕ Fin 1) 2` is time-Toeplitz and real, but neither reversible nor
reversibility-preserving. -/
theorem exists_isRealOp_and_not_isReversibleOp_and_not_isReversibilityPreservingOp :
    ∃ A : FracSobolev (Fin 1 ⊕ Fin 1) 2 →L[ℂ] FracSobolev (Fin 1 ⊕ Fin 1) 2,
      IsTimeToeplitz A ∧ IsRealOp A ∧ ¬ IsReversibleOp A ∧ ¬ IsReversibilityPreservingOp A := by
  let A := ContinuousLinearMap.id ℂ (FracSobolev (Fin 1 ⊕ Fin 1) 2) +
    sobolevMulCLM witnessSupercrit witnessSinSymbol
  refine ⟨A, isTimeToeplitz_id.add (isTimeToeplitz_sobolevMulCLM witnessSupercrit witnessSinSymbol),
    isRealOp_id.add (isRealOp_sobolevMulCLM_of_isRealSym witnessSupercrit
      witnessSinSymbol_isRealSym),
    fun hrev ↦ ?_, fun hpres ↦ ?_⟩
  · have h0 := (isReversibleOp_iff_fourierMatrixCoeff A).1 hrev 0 0 0 0
    rw [fourierMatrixCoeff_add, fourierMatrixCoeff_add, fourierMatrixCoeff_id,
      fourierMatrixCoeff_id, fourierMatrixCoeff_sobolevMulCLM, fourierMatrixCoeff_sobolevMulCLM,
      neg_zero, sub_zero] at h0
    change (if (0 : Fin 1 → ℤ) = 0 ∧ (0 : Fin 1 → ℤ) = 0 then (1 : ℂ) else 0) +
        mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) =
      -((if (0 : Fin 1 → ℤ) = 0 ∧ (0 : Fin 1 → ℤ) = 0 then (1 : ℂ) else 0) +
        mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))) at h0
    rw [witnessSinSymbol_at_zero] at h0
    simp only [and_self, ↓reduceIte, add_zero] at h0
    norm_num at h0
  · have h0 := (isReversibilityPreservingOp_iff_fourierMatrixCoeff A).1 hpres
      0 (fun _ ↦ 1) 0 (fun _ ↦ 0)
    have hid1 : ¬((-(fun _ : Fin 1 ↦ (1 : ℤ))) = 0 ∧ (-(fun _ : Fin 1 ↦ (0 : ℤ))) = 0) :=
      fun ⟨h1, _⟩ ↦ inl_one_ne_zero (neg_eq_zero.1 h1)
    have hid2 : ¬((fun _ : Fin 1 ↦ (1 : ℤ)) = 0 ∧ (fun _ : Fin 1 ↦ (0 : ℤ)) = 0) :=
      fun ⟨h1, _⟩ ↦ inl_one_ne_zero h1
    rw [fourierMatrixCoeff_add, fourierMatrixCoeff_add, fourierMatrixCoeff_id,
      fourierMatrixCoeff_id, neg_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hid1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hid2, fourierMatrixCoeff_sobolevMulCLM,
      fourierMatrixCoeff_sobolevMulCLM, sub_zero] at h0
    change 0 + mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)) =
      0 + mFourierCoeff witnessSinSymbol.val (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) at h0
    rw [witnessSinSymbol_at_neg, witnessSinSymbol_at_pos] at h0
    have him := congrArg Complex.im h0; norm_num at him

end Witnesses

end PaperLib.UnitAddTorus
