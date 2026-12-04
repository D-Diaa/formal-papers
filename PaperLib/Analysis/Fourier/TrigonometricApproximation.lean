/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.LatticeFourier.HausdorffYoung

import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Harmonic Analysis and Nikol'skii Inequality on the Standard Torus

This module develops harmonic analysis on the standard $d$-dimensional torus
$\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$, modeled via the standard integer lattice
`PaperLib.ZLattice.stdLattice d` and its fundamental domain `stdTorusDomain d` equipped with the
normalized probability measure `stdTorusMeasure d`. It establishes orthonormal trigonometric
monomial expansions, Parseval's identity, toroidal $L^p \hookrightarrow L^2$ embeddings, the dual
Hausdorff--Young inequality, and Nikol'skii's inequality for multivariate trigonometric
polynomials.

## Main declarations

* `MeasureTheory.stdTorusDomain`, `MeasureTheory.stdTorusMeasure`,
  `MeasureTheory.isAddFundamentalDomain_stdTorusDomain`,
  `MeasureTheory.isProbabilityMeasure_stdTorusMeasure`: standard unit-cube fundamental domain
  $[0, 1)^d$ and its normalized probability measure on `EuclideanSpace ℝ (Fin d)`.
* `MeasureTheory.stdFourierCoeff`, `MeasureTheory.stdTrigMonomial`,
  `MeasureTheory.stdFourierCoeff_stdTrigMonomial`, `MeasureTheory.stdFourierCoeff_sum_trigMonomial`:
  standard Fourier coefficients indexed by $\mathbb{Z}^d$ and orthonormal trigonometric monomials
  $x \mapsto \mathbf{e}(k \cdot x)$.
* `MeasureTheory.trigPolyCube`, `MeasureTheory.card_trigPolyCube`, `MeasureTheory.trigPolySpace`,
  `MeasureTheory.trigPolySpace_eq_fourier_sum`, `MeasureTheory.trigPolyLpBall`,
  `MeasureTheory.bestNTermTrigError`: frequency cube $[-n, n]^d \cap \mathbb{Z}^d$, trigonometric
  polynomial space $\mathcal{T}_n(\mathbb{T}^d)$, $\ell^q$-coefficient unit balls, and best
  $m$-term trigonometric approximation error in $L^p$.
* `MeasureTheory.eLpNorm_stdFourierCoeff_two_eq`: Parseval's identity on $\mathbb{T}^d$.
* `MeasureTheory.eLpNorm_le_eLpNorm_two_stdTorus`: toroidal $L^p \hookrightarrow L^2$ embedding for
  $1 \le p \le 2$.
* `MeasureTheory.eLpNorm_le_eLpNorm_stdFourierCoeff_of_two_le`: dual Hausdorff--Young inequality
  $\|f\|_{L^p(\mathbb{T}^d)} \le \|\hat{f}\|_{\ell^{p'}(\mathbb{Z}^d)}$ for $2 \le p < \infty$.
* `MeasureTheory.trigPoly_eLpNorm_top_le_nikolskii`: Nikol'skii's inequality
  $\|T\|_{L^\infty(\mathbb{T}^d)} \le 3^d (2n + 1)^{d / p} \|T\|_{L^p(\mathbb{T}^d)}$ for
  $T \in \mathcal{T}_n(\mathbb{T}^d)$.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Module Finset
open scoped ENNReal NNReal InnerProductSpace BigOperators ComplexConjugate

namespace MeasureTheory

open PaperLib.MeasureTheory (fundamentalDomainMeasure fundamentalDomainMeasure_def
  isProbabilityMeasure_fundamentalDomainMeasure volume_fundamentalDomain_eq_ofReal_covolume
  latticeChar latticeChar_def fourierCoeffFD fourierCoeffFD_def fourierCoeffFD_congr_ae
  fourierCoeffFD_add fourierCoeffFD_smul coeFn_latticeFourierBasis latticeFourierBasis_repr_apply
  eLpNorm_fourierCoeffFD_le eLpNorm_fourierCoeffFD_two_eq)

/-! ### Standard Torus Domain, Measure, Fourier Coefficients, and Monomials -/

section StandardTorus

/-- The standard fundamental domain $[0, 1)^d$ of the integer lattice
`PaperLib.ZLattice.stdLattice d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def stdTorusDomain (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- Defining formula for `stdTorusDomain`. -/
theorem stdTorusDomain_def (d : ℕ) :
    stdTorusDomain d = ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis :=
  rfl

/-- `stdTorusDomain d` is an additive fundamental domain for `PaperLib.ZLattice.stdLattice d`. -/
theorem isAddFundamentalDomain_stdTorusDomain (d : ℕ) :
    IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice d) (stdTorusDomain d) volume := by
  let hb := ZLattice.basisSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)
  have hof : hb.ofZLatticeBasis ℝ (PaperLib.ZLattice.stdLattice d) =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    rw [hb.ofZLatticeBasis_apply ℝ (PaperLib.ZLattice.stdLattice d)]
    exact ZLattice.coe_basisSpanOrthonormalBasis_apply (EuclideanSpace.basisFun (Fin d) ℝ) i
  have h : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice d)
      (ZSpan.fundamentalDomain (hb.ofZLatticeBasis ℝ (PaperLib.ZLattice.stdLattice d))) volume :=
    ZLattice.isAddFundamentalDomain hb volume
  rw [stdTorusDomain_def, ← hof]
  exact h

/-- The normalized Lebesgue probability measure on the standard $d$-torus fundamental domain
`stdTorusDomain d`. -/
@[expose] def stdTorusMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  fundamentalDomainMeasure (stdTorusDomain d)

/-- Defining formula for `stdTorusMeasure`. -/
theorem stdTorusMeasure_def (d : ℕ) :
    stdTorusMeasure d = fundamentalDomainMeasure (stdTorusDomain d) :=
  rfl

/-- `stdTorusMeasure d` is a probability measure. -/
instance isProbabilityMeasure_stdTorusMeasure (d : ℕ) :
    IsProbabilityMeasure (stdTorusMeasure d) :=
  isProbabilityMeasure_fundamentalDomainMeasure (isAddFundamentalDomain_stdTorusDomain d)

/-- Canonical equivalence between $\mathbb{Z}^d$ and the dual of
`PaperLib.ZLattice.stdLattice d`. -/
@[expose] def stdDualEquiv (d : ℕ) :
    (Fin d → ℤ) ≃ ZLattice.dual (PaperLib.ZLattice.stdLattice d) :=
  let hb := ZLattice.basisSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)
  (hb.equivFun.symm.trans
    (LinearEquiv.ofEq _ _ (PaperLib.ZLattice.dual_stdLattice d).symm)).toEquiv

private theorem coe_stdDualEquiv {d : ℕ} (k : Fin d → ℤ) :
    ((stdDualEquiv d k : ZLattice.dual (PaperLib.ZLattice.stdLattice d)) :
        EuclideanSpace ℝ (Fin d)) =
      ∑ i : Fin d, (k i : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i := by
  let hb := ZLattice.basisSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)
  change ((hb.equivFun.symm k : PaperLib.ZLattice.stdLattice d) : EuclideanSpace ℝ (Fin d)) = _
  rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SetLike.val_smul, ZLattice.coe_basisSpanOrthonormalBasis_apply, Int.cast_smul_eq_zsmul ℝ]

private theorem inner_stdDualEquiv {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪((stdDualEquiv d k : ZLattice.dual (PaperLib.ZLattice.stdLattice d)) :
        EuclideanSpace ℝ (Fin d)), x⟫_ℝ =
      ∑ i : Fin d, (k i : ℝ) * x i := by
  rw [coe_stdDualEquiv, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm, EuclideanSpace.inner_basisFun_real]

/-- The $k$-th standard Fourier coefficient of $f : \mathbb{R}^d \to \mathbb{C}$ on the torus,
defined via `fourierCoeffFD` on `PaperLib.ZLattice.stdLattice d` and `stdTorusDomain d`. -/
@[expose] def stdFourierCoeff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) : ℂ :=
  fourierCoeffFD (PaperLib.ZLattice.stdLattice d) (stdTorusDomain d) f (stdDualEquiv d k)

/-- Defining formula for `stdFourierCoeff`. -/
theorem stdFourierCoeff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) :
    stdFourierCoeff f k =
      fourierCoeffFD (PaperLib.ZLattice.stdLattice d) (stdTorusDomain d) f (stdDualEquiv d k) :=
  rfl

/-- Integral representation of `stdFourierCoeff`. -/
theorem stdFourierCoeff_eq_integral {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) :
    stdFourierCoeff f k =
      ∫ x, (Real.fourierChar (-∑ i : Fin d, (k i : ℝ) * x i) : ℂ) * f x ∂(stdTorusMeasure d) := by
  rw [stdFourierCoeff_def, fourierCoeffFD_def, stdTorusMeasure_def]
  simp_rw [inner_stdDualEquiv]

/-- The standard trigonometric monomial $x \mapsto \mathbf{e}(\sum_{i=1}^d k_i x_i)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def stdTrigMonomial {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Real.fourierChar (∑ i : Fin d, (k i : ℝ) * x i) : ℂ)

/-- Defining formula for `stdTrigMonomial`. -/
theorem stdTrigMonomial_def {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    stdTrigMonomial k x = (Real.fourierChar (∑ i : Fin d, (k i : ℝ) * x i) : ℂ) :=
  rfl

/-- Evaluation of `stdTrigMonomial`. -/
@[simp]
theorem stdTrigMonomial_apply {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    stdTrigMonomial k x = (Real.fourierChar (∑ i : Fin d, (k i : ℝ) * x i) : ℂ) :=
  rfl

private theorem stdTrigMonomial_eq_latticeChar {d : ℕ} (k : Fin d → ℤ) :
    stdTrigMonomial k = latticeChar (PaperLib.ZLattice.stdLattice d) (stdDualEquiv d k) := by
  funext x
  rw [stdTrigMonomial_apply, latticeChar_def, inner_stdDualEquiv]

/-- Every standard trigonometric monomial has pointwise modulus `1`. -/
theorem norm_stdTrigMonomial {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖stdTrigMonomial k x‖ = 1 :=
  Circle.norm_coe _

/-- Every standard trigonometric monomial is continuous. -/
theorem continuous_stdTrigMonomial {d : ℕ} (k : Fin d → ℤ) :
    Continuous (stdTrigMonomial k) := by
  unfold stdTrigMonomial
  fun_prop

/-- Every standard trigonometric monomial lies in $L^p(\mathbb{T}^d)$ for
all $0 \le p \le \infty$. -/
theorem memLp_stdTrigMonomial {d : ℕ} (k : Fin d → ℤ) (p : ℝ≥0∞) :
    MemLp (stdTrigMonomial k) p (stdTorusMeasure d) :=
  (memLp_top_of_bound (continuous_stdTrigMonomial k).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simp)).mono_exponent le_top

/-- Orthonormality of standard trigonometric monomials under `stdFourierCoeff`. -/
@[simp]
theorem stdFourierCoeff_stdTrigMonomial {d : ℕ} (k j : Fin d → ℤ) :
    stdFourierCoeff (stdTrigMonomial k) j = if j = k then 1 else 0 := by
  have hΩ := isAddFundamentalDomain_stdTorusDomain d
  rw [stdFourierCoeff_def, stdTrigMonomial_eq_latticeChar]
  have hcongr := fourierCoeffFD_congr_ae
    (coeFn_latticeFourierBasis (L := PaperLib.ZLattice.stdLattice d) hΩ (stdDualEquiv d k)).symm
    (stdDualEquiv d j)
  rw [hcongr, ← latticeFourierBasis_repr_apply (PaperLib.ZLattice.stdLattice d) hΩ,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((stdDualEquiv d).injective h1) h2
  · exact absurd (congrArg (stdDualEquiv d) h2) h1
  · rfl

end StandardTorus

/-! ### Trigonometric Polynomial Spaces, Balls, and Best `m`-Term Error -/

section TrigPolyDefs

/-- The integer frequency cube $[-n, n]^d \cap \mathbb{Z}^d$. -/
@[expose] def trigPolyCube (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Defining formula for `trigPolyCube`. -/
theorem trigPolyCube_def (d n : ℕ) :
    trigPolyCube d n = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
  rfl

/-- Membership characterization for `trigPolyCube`. -/
@[simp]
theorem mem_trigPolyCube_iff {d n : ℕ} {k : Fin d → ℤ} :
    k ∈ trigPolyCube d n ↔ ∀ i, |k i| ≤ (n : ℤ) := by
  simp [trigPolyCube_def, abs_le]

/-- The frequency cube `trigPolyCube d n` has cardinality $(2n + 1)^d$. -/
@[simp]
theorem card_trigPolyCube (d n : ℕ) :
    (trigPolyCube d n).card = (2 * n + 1) ^ d := by
  rw [trigPolyCube_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- The space $\mathcal{T}_n(\mathbb{T}^d)$ of complex trigonometric polynomials with frequencies
in `trigPolyCube d n`. -/
@[expose] def trigPolySpace (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℂ) :=
  {T | ∃ c : (Fin d → ℤ) → ℂ, T = ∑ k ∈ trigPolyCube d n, c k • stdTrigMonomial k}

/-- Defining formula for `trigPolySpace`. -/
theorem trigPolySpace_def (d n : ℕ) :
    trigPolySpace d n =
      {T | ∃ c : (Fin d → ℤ) → ℂ, T = ∑ k ∈ trigPolyCube d n, c k • stdTrigMonomial k} :=
  rfl

/-- Membership characterization for `trigPolySpace`. -/
theorem mem_trigPolySpace_iff {d n : ℕ} {T : EuclideanSpace ℝ (Fin d) → ℂ} :
    T ∈ trigPolySpace d n ↔
      ∃ c : (Fin d → ℤ) → ℂ, T = ∑ k ∈ trigPolyCube d n, c k • stdTrigMonomial k :=
  Iff.rfl

/-- Fourier coefficients of a finite linear combination of standard trigonometric monomials. -/
theorem stdFourierCoeff_sum_trigMonomial {d : ℕ} (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (j : Fin d → ℤ) :
    stdFourierCoeff (∑ k ∈ s, c k • stdTrigMonomial k) j = if j ∈ s then c j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [stdFourierCoeff_def]
  | @insert a t ha ih =>
    have hint_a : Integrable (c a • stdTrigMonomial a) (stdTorusMeasure d) :=
      ((memLp_stdTrigMonomial a 1).const_smul (c a)).integrable le_rfl
    have hint_t : Integrable (∑ k ∈ t, c k • stdTrigMonomial k) (stdTorusMeasure d) := by
      have h := integrable_finsetSum t fun k _ ↦
        ((memLp_stdTrigMonomial k 1).const_smul (c k)).integrable le_rfl
      exact h.congr (ae_of_all _ fun x ↦ (Finset.sum_apply x t _).symm)
    rw [Finset.sum_insert ha, stdFourierCoeff_def,
      fourierCoeffFD_add hint_a hint_t, fourierCoeffFD_smul,
      ← stdFourierCoeff_def, ← stdFourierCoeff_def,
      stdFourierCoeff_stdTrigMonomial, ih]
    by_cases hja : j = a
    · subst hja
      simp [ha]
    · simp [hja]

/-- Canonical Fourier expansion of any trigonometric polynomial in `trigPolySpace d n`. -/
theorem trigPolySpace_eq_fourier_sum {d n : ℕ} {T : EuclideanSpace ℝ (Fin d) → ℂ}
    (hT : T ∈ trigPolySpace d n) :
    T = ∑ k ∈ trigPolyCube d n, stdFourierCoeff T k • stdTrigMonomial k := by
  obtain ⟨c, rfl⟩ := hT
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [stdFourierCoeff_sum_trigMonomial, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

/-- Fourier coefficients of a polynomial in `trigPolySpace d n` vanish outside
`trigPolyCube d n`. -/
theorem stdFourierCoeff_eq_zero_of_notMem_cube {d n : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → ℂ} (hT : T ∈ trigPolySpace d n)
    {k : Fin d → ℤ} (hk : k ∉ trigPolyCube d n) :
    stdFourierCoeff T k = 0 := by
  obtain ⟨c, rfl⟩ := hT
  rw [stdFourierCoeff_sum_trigMonomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- Every trigonometric polynomial in `trigPolySpace d n` lies in $L^p(\mathbb{T}^d)$ for all
$0 \le p \le \infty$. -/
theorem memLp_of_mem_trigPolySpace {d n : ℕ} {T : EuclideanSpace ℝ (Fin d) → ℂ}
    (hT : T ∈ trigPolySpace d n) (p : ℝ≥0∞) :
    MemLp T p (stdTorusMeasure d) := by
  obtain ⟨c, rfl⟩ := hT
  have h := memLp_finsetSum (trigPolyCube d n) fun k _ ↦
    (memLp_stdTrigMonomial k p).const_smul (c k)
  exact h.ae_eq (ae_of_all _ fun x ↦ (Finset.sum_apply x _ _).symm)

/-- The $\ell^q$-coefficient unit ball in $\mathcal{T}_n(\mathbb{T}^d)$ for $0 < q \le \infty$. -/
@[expose] def trigPolyLpBall (d n : ℕ) (q : ℝ≥0∞) : Set (EuclideanSpace ℝ (Fin d) → ℂ) :=
  {T | T ∈ trigPolySpace d n ∧ eLpNorm (stdFourierCoeff T) q Measure.count ≤ 1}

/-- Defining formula for `trigPolyLpBall`. -/
theorem trigPolyLpBall_def (d n : ℕ) (q : ℝ≥0∞) :
    trigPolyLpBall d n q =
      {T | T ∈ trigPolySpace d n ∧ eLpNorm (stdFourierCoeff T) q Measure.count ≤ 1} :=
  rfl

/-- Membership characterization for `trigPolyLpBall`. -/
theorem mem_trigPolyLpBall_iff {d n : ℕ} {q : ℝ≥0∞} {T : EuclideanSpace ℝ (Fin d) → ℂ} :
    T ∈ trigPolyLpBall d n q ↔
      T ∈ trigPolySpace d n ∧ eLpNorm (stdFourierCoeff T) q Measure.count ≤ 1 :=
  Iff.rfl

/-- Characterization of `trigPolyLpBall d n ∞` via the supremum of Fourier coefficients. -/
theorem mem_trigPolyLpBall_top_iff {d n : ℕ} {T : EuclideanSpace ℝ (Fin d) → ℂ} :
    T ∈ trigPolyLpBall d n ∞ ↔
      T ∈ trigPolySpace d n ∧ (⨆ k, ‖stdFourierCoeff T k‖ₑ) ≤ 1 := by
  have hm : AEStronglyMeasurable (stdFourierCoeff T) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [mem_trigPolyLpBall_iff, eLpNorm_exponent_top hm]
  have hsup : eLpNormEssSup (stdFourierCoeff T) Measure.count = ⨆ k, ‖stdFourierCoeff T k‖ₑ := by
    refine le_antisymm ?_ ?_
    · exact eLpNormEssSup_le_of_ae_eNorm_bound
        (ae_of_all _ fun k ↦ le_iSup (fun k ↦ ‖stdFourierCoeff T k‖ₑ) k)
    · refine iSup_le fun k ↦ ?_
      by_contra hle
      have hsub : ({k} : Set (Fin d → ℤ)) ⊆
          {j | ¬‖stdFourierCoeff T j‖ₑ ≤ eLpNormEssSup (stdFourierCoeff T) Measure.count} :=
        Set.singleton_subset_iff.mpr hle
      have h0 : Measure.count ({k} : Set (Fin d → ℤ)) = 0 :=
        measure_mono_null hsub
          (ae_iff.mp (eNorm_ae_le_eLpNormEssSup (stdFourierCoeff T) Measure.count))
      simp at h0
  rw [hsup]

/-- Characterization of `trigPolyLpBall d n q` for `0 < q < ∞` via the finite $\ell^q$ sum over
`trigPolyCube d n`. -/
theorem mem_trigPolyLpBall_of_pos_of_ne_top {d n : ℕ} {q : ℝ≥0∞} (hq0 : 0 < q) (hq_top : q ≠ ∞)
    {T : EuclideanSpace ℝ (Fin d) → ℂ} :
    T ∈ trigPolyLpBall d n q ↔
      T ∈ trigPolySpace d n ∧
        (∑ k ∈ trigPolyCube d n, ‖stdFourierCoeff T k‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤ 1 := by
  have hm : AEStronglyMeasurable (stdFourierCoeff T) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_top
  rw [mem_trigPolyLpBall_iff]
  refine and_congr_right fun hT ↦ ?_
  rw [eLpNorm_eq_eLpNorm' hq0.ne' hq_top hm, eLpNorm', lintegral_count]
  have htsum : (∑' k : Fin d → ℤ, ‖stdFourierCoeff T k‖ₑ ^ q.toReal) =
      ∑ k ∈ trigPolyCube d n, ‖stdFourierCoeff T k‖ₑ ^ q.toReal := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [stdFourierCoeff_eq_zero_of_notMem_cube hT hk, eNorm_zero, ENNReal.zero_rpow_of_pos hqr]
  rw [htsum]

/-- The best $m$-term trigonometric approximation error of $f$ in $L^p(\mathbb{T}^d)$. -/
@[expose] def bestNTermTrigError {d : ℕ} (p : ℝ≥0∞) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  ⨅ (γ : Finset (Fin d → ℤ)) (_ : γ.card ≤ m) (c : γ → ℂ),
    eLpNorm (fun x ↦ f x - ∑ k : γ, c k * stdTrigMonomial k.1 x) p (stdTorusMeasure d)

/-- Defining formula for `bestNTermTrigError`. -/
theorem bestNTermTrigError_def {d : ℕ} (p : ℝ≥0∞) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    bestNTermTrigError p m f =
      ⨅ (γ : Finset (Fin d → ℤ)) (_ : γ.card ≤ m) (c : γ → ℂ),
        eLpNorm (fun x ↦ f x - ∑ k : γ, c k * stdTrigMonomial k.1 x) p (stdTorusMeasure d) :=
  rfl

/-- Upper bound on `bestNTermTrigError` from any explicit $m$-sparse trigonometric polynomial. -/
theorem bestNTermTrigError_le {d : ℕ} (p : ℝ≥0∞) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (γ : Finset (Fin d → ℤ)) (hγ : γ.card ≤ m)
    (c : γ → ℂ) :
    bestNTermTrigError p m f ≤
      eLpNorm (fun x ↦ f x - ∑ k : γ, c k * stdTrigMonomial k.1 x) p (stdTorusMeasure d) :=
  iInf₂_le_of_le γ hγ (iInf_le _ c)

/-- `bestNTermTrigError` is bounded above by `eLpNorm f p (stdTorusMeasure d)`. -/
theorem bestNTermTrigError_le_eLpNorm {d : ℕ} (p : ℝ≥0∞) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    bestNTermTrigError p m f ≤ eLpNorm f p (stdTorusMeasure d) := by
  refine (bestNTermTrigError_le p m f ∅ (Nat.zero_le m) (fun _ ↦ 0)).trans_eq ?_
  simp

end TrigPolyDefs

/-! ### Toroidal $L^p \hookrightarrow L^2$ Embedding and Dual Hausdorff--Young Inequality -/

section LpAndDualHY

/-- Toroidal $L^p \hookrightarrow L^2$ embedding for $p \le 2$ on the standard probability
torus. -/
theorem eLpNorm_le_eLpNorm_two_stdTorus {d : ℕ} {p : ℝ≥0∞} (hp : p ≤ 2)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    eLpNorm f p (stdTorusMeasure d) ≤ eLpNorm f 2 (stdTorusMeasure d) :=
  eLpNorm_le_eLpNorm_of_exponent_le hp

private theorem eLpNorm_comp_equiv_count {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (e : α ≃ β) (g : β → ℂ) (p : ℝ≥0∞) :
    eLpNorm (g ∘ e) p Measure.count = eLpNorm g p Measure.count := by
  let em : α ≃ᵐ β :=
    { toEquiv := e
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hmp : MeasurePreserving em Measure.count Measure.count := by
    refine ⟨em.measurable, ?_⟩
    ext s hs
    have hpre : em ⁻¹' s = em.symm '' s := by ext x; simp [em.symm_apply_eq]
    rw [Measure.map_apply em.measurable hs, Measure.count_apply hs,
      Measure.count_apply (em.measurable hs), hpre, em.symm.injective.encard_image s]
  exact eLpNorm_comp_measurePreserving (measurable_of_countable g).aestronglyMeasurable hmp

private theorem eLpNorm_stdFourierCoeff_eq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) :
    eLpNorm (stdFourierCoeff f) p Measure.count =
      eLpNorm (fourierCoeffFD (PaperLib.ZLattice.stdLattice d) (stdTorusDomain d) f) p
        Measure.count :=
  eLpNorm_comp_equiv_count (stdDualEquiv d) _ p

private theorem eLpNorm_stdFourierCoeff_le {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f p (stdTorusMeasure d)) :
    eLpNorm (stdFourierCoeff f) p.conjExponent Measure.count ≤
      eLpNorm f p (stdTorusMeasure d) := by
  rw [eLpNorm_stdFourierCoeff_eq, stdTorusMeasure_def]
  exact eLpNorm_fourierCoeffFD_le (isAddFundamentalDomain_stdTorusDomain d) hp1 hp2 hf

/-- Parseval's identity on the standard torus: $\|\hat{f}\|_{\ell^2(\mathbb{Z}^d)} =
\|f\|_{L^2(\mathbb{T}^d)}$ for $f \in L^2(\mathbb{T}^d)$. -/
theorem eLpNorm_stdFourierCoeff_two_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f 2 (stdTorusMeasure d)) :
    eLpNorm (stdFourierCoeff f) 2 Measure.count = eLpNorm f 2 (stdTorusMeasure d) := by
  rw [eLpNorm_stdFourierCoeff_eq, stdTorusMeasure_def]
  exact eLpNorm_fourierCoeffFD_two_eq (PaperLib.ZLattice.stdLattice d)
    (isAddFundamentalDomain_stdTorusDomain d) hf

private theorem eLpNorm_subtype_count_le {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℂ) (r : ℝ≥0∞) :
    eLpNorm (fun k : s ↦ f k.1) r Measure.count ≤ eLpNorm f r Measure.count := by
  have hs : MeasurableSet (s : Set α) := s.measurableSet
  have hmp : MeasurePreserving (Subtype.val : s → α) Measure.count
      (Measure.count.restrict (s : Set α)) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    ext t ht
    rw [Measure.map_apply measurable_subtype_coe ht, Measure.restrict_apply ht,
      Measure.count_apply (measurable_subtype_coe ht), Measure.count_apply (ht.inter hs)]
    have himg : (Subtype.val : s → α) '' ((Subtype.val : s → α) ⁻¹' t) = t ∩ (s : Set α) := by
      ext x; simp [and_comm]
    rw [← himg, Subtype.val_injective.encard_image]
  calc eLpNorm (f ∘ (Subtype.val : s → α)) r Measure.count
      = eLpNorm f r (Measure.count.restrict (s : Set α)) :=
        eLpNorm_comp_measurePreserving (measurable_of_countable f).aestronglyMeasurable hmp
    _ ≤ eLpNorm f r Measure.count := eLpNorm_restrict_le f r Measure.count (s : Set α)

/-- **Dual Hausdorff--Young inequality on the torus.** For $2 \le p < \infty$ with Hölder
conjugate $p' = p / (p - 1)$ and every trigonometric polynomial $T \in \mathcal{T}_n(\mathbb{T}^d)$,
$\|T\|_{L^p(\mathbb{T}^d)} \le \|\hat{T}\|_{\ell^{p'}(\mathbb{Z}^d)}$. -/
theorem eLpNorm_le_eLpNorm_stdFourierCoeff_of_two_le {d n : ℕ} {p : ℝ≥0∞}
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) {T : EuclideanSpace ℝ (Fin d) → ℂ}
    (hT : T ∈ trigPolySpace d n) :
    eLpNorm T p (stdTorusMeasure d) ≤
      eLpNorm (stdFourierCoeff T) p.conjExponent Measure.count := by
  have hp₁ : 1 ≤ p := one_le_two.trans hp₂
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  set q := p.conjExponent
  have hqp : q.HolderConjugate p := (inferInstance : p.HolderConjugate q).symm
  have hq₁ : 1 ≤ q := hqp.one_le
  have hq₂ : q ≤ 2 := by
    change p.conjExponent ≤ 2
    rw [ENNReal.conjExponent, ← one_add_one_eq_two]
    have hsub : 1 ≤ p - 1 :=
      ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top (by rwa [one_add_one_eq_two])
    have hinv : (p - 1)⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hsub
    exact add_le_add le_rfl hinv
  refine (memLp_of_mem_trigPolySpace hT p).eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top
    hp_top (q' := q) fun g hg ↦ ?_
  have hg₁ : Integrable g (stdTorusMeasure d) := hg.integrable hq₁
  have hpair : ∫ x, T x * g x ∂(stdTorusMeasure d) =
      ∑ k ∈ trigPolyCube d n, stdFourierCoeff T k * stdFourierCoeff g (-k) := by
    conv_lhs => rw [trigPolySpace_eq_fourier_sum hT]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    have hint : ∀ k ∈ trigPolyCube d n,
        Integrable (fun x ↦ stdFourierCoeff T k * (stdTrigMonomial k x * g x))
          (stdTorusMeasure d) := fun k _ ↦ by
      refine (hg₁.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)).const_mul _
      · exact (continuous_stdTrigMonomial k).aestronglyMeasurable.mul hg₁.aestronglyMeasurable
      · simp
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, stdFourierCoeff_eq_integral g (-k)]
    congr 2 with x
    simp [stdTrigMonomial_apply, neg_mul]
  have hcount : ∫ k : ↥(trigPolyCube d n), stdFourierCoeff T k.1 * stdFourierCoeff g (-k.1)
      ∂Measure.count =
      ∑ k ∈ trigPolyCube d n, stdFourierCoeff T k * stdFourierCoeff g (-k) := by
    rw [integral_count, Finset.sum_coe_sort (trigPolyCube d n)
      (fun k ↦ stdFourierCoeff T k * stdFourierCoeff g (-k))]
  rw [hpair, ← hcount]
  calc ‖∫ k : ↥(trigPolyCube d n), stdFourierCoeff T k.1 * stdFourierCoeff g (-k.1)
          ∂Measure.count‖ₑ
      ≤ eLpNorm (fun k : ↥(trigPolyCube d n) ↦ stdFourierCoeff T k.1) q Measure.count *
          eLpNorm (fun k : ↥(trigPolyCube d n) ↦ stdFourierCoeff g (-k.1)) p Measure.count :=
        TauCeti.enorm_integral_mul_le
    _ ≤ eLpNorm (stdFourierCoeff T) q Measure.count *
          eLpNorm (fun k ↦ stdFourierCoeff g (-k)) p Measure.count :=
        mul_le_mul' (eLpNorm_subtype_count_le (trigPolyCube d n) (stdFourierCoeff T) q)
          (eLpNorm_subtype_count_le (trigPolyCube d n) (fun k ↦ stdFourierCoeff g (-k)) p)
    _ = eLpNorm (stdFourierCoeff T) q Measure.count *
          eLpNorm (stdFourierCoeff g) q.conjExponent Measure.count := by
        change eLpNorm (stdFourierCoeff T) q Measure.count *
            eLpNorm (stdFourierCoeff g ∘ Equiv.neg (Fin d → ℤ)) p Measure.count = _
        rw [hqp.conjExponent_eq,
          eLpNorm_comp_equiv_count (Equiv.neg (Fin d → ℤ)) (stdFourierCoeff g) p]
    _ ≤ eLpNorm (stdFourierCoeff T) q Measure.count * eLpNorm g q (stdTorusMeasure d) :=
        mul_le_mul_of_nonneg_left (eLpNorm_stdFourierCoeff_le hq₁ hq₂ hg) (by simp)

end LpAndDualHY

/-! ### De la Vallée Poussin Kernel and Nikol'skii's Inequality -/

section Nikolskii

private def char1D (k : ℤ) (t : ℝ) : ℂ :=
  (Real.fourierChar ((k : ℝ) * t) : ℂ)

private theorem norm_char1D (k : ℤ) (t : ℝ) : ‖char1D k t‖ = 1 :=
  Circle.norm_coe _

private theorem char1D_add (k j : ℤ) (t : ℝ) :
    char1D (k + j) t = char1D k t * char1D j t := by
  simp only [char1D, Int.cast_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem char1D_add_int (k m : ℤ) (t : ℝ) :
    char1D k (t + (m : ℝ)) = char1D k t := by
  simp only [char1D, Real.fourierChar_apply]
  have harg : (↑(2 * Real.pi * ((k : ℝ) * (t + (m : ℝ)))) * Complex.I : ℂ) =
      ↑(2 * Real.pi * ((k : ℝ) * t)) * Complex.I +
        ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

private theorem volume_stdTorusDomain (d : ℕ) : volume (stdTorusDomain d) = 1 := by
  rw [volume_fundamentalDomain_eq_ofReal_covolume (isAddFundamentalDomain_stdTorusDomain d),
    PaperLib.ZLattice.covolume_stdLattice, ENNReal.ofReal_one]

private theorem map_ofLp_volume_eq_pi (d : ℕ) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) volume =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := by
  let eL : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let eH : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    eL.toContinuousLinearEquiv.toHomeomorph
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) := eH.measurable
  let μ' : Measure (Fin d → ℝ) := Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) volume
  have hhaar : Measure.IsAddHaarMeasure μ' :=
    eL.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  let K : TopologicalSpace.PositiveCompacts (Fin d → ℝ) :=
    ⟨⟨Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1,
      isCompact_univ_pi fun _ ↦ isCompact_Icc⟩, by
      rw [interior_pi_set Set.finite_univ]
      exact ⟨fun _ ↦ 1 / 2, by simp; norm_num⟩⟩
  have hK_pre_ae : (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹' (K : Set (Fin d → ℝ)) =ᵐ[volume]
      stdTorusDomain d := by
    rw [ae_eq_set]
    have hsub1 : ((fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹' (K : Set (Fin d → ℝ))) \
        stdTorusDomain d ⊆ ⋃ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' {1} := by
      intro x ⟨hxK, hxD⟩
      simp only [K, TopologicalSpace.PositiveCompacts.coe_mk, Set.mem_preimage,
        stdTorusDomain_def, ZSpan.mem_fundamentalDomain, Set.mem_Ico, not_forall] at hxK hxD
      obtain ⟨i, hi⟩ := hxD
      change ¬(0 ≤ x.ofLp i ∧ x.ofLp i < 1) at hi
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have h1 := (hxK i (Set.mem_univ i)).1
      have h2 := (hxK i (Set.mem_univ i)).2
      exact le_antisymm h2 (not_lt.mp fun hlt ↦ hi ⟨h1, hlt⟩)
    have hsub2 : stdTorusDomain d \
        ((fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹' (K : Set (Fin d → ℝ))) = ∅ := by
      ext x
      simp only [Set.mem_sdiff, stdTorusDomain_def, ZSpan.mem_fundamentalDomain, Set.mem_Ico, K,
        TopologicalSpace.PositiveCompacts.coe_mk, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h hxK
      exact hxK (Set.mem_pi.mpr fun i _ ↦ ⟨(h i).1, (h i).2.le⟩)
    refine ⟨measure_mono_null hsub1 (measure_iUnion_null fun i ↦ ?_), by simp [hsub2]⟩
    let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
    have hker : LinearMap.ker f ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker f :=
        htop.symm ▸ Submodule.mem_top
      simp [f] at hmem
    let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let kerSet : Set (EuclideanSpace ℝ (Fin d)) :=
      (LinearMap.ker f : Set (EuclideanSpace ℝ (Fin d)))
    have hpre1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' {1} =
        (fun v : EuclideanSpace ℝ (Fin d) ↦ x₀ + v) '' kerSet := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · intro h
        refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
        simp [kerSet, f, x₀, h]
      · rintro ⟨v, hv, rfl⟩
        have hv0 : v.ofLp i = 0 := hv
        simp [x₀, hv0]
    have hpre_add : (fun v : EuclideanSpace ℝ (Fin d) ↦ x₀ + v) ⁻¹'
        ((fun v : EuclideanSpace ℝ (Fin d) ↦ x₀ + v) '' kerSet) = kerSet :=
      (add_right_injective x₀).preimage_image kerSet
    have hvol_img := (measurePreserving_add_left volume x₀).measure_preimage_emb
      (Homeomorph.addLeft x₀).measurableEmbedding
      ((fun v : EuclideanSpace ℝ (Fin d) ↦ x₀ + v) '' kerSet)
    rw [hpre_add] at hvol_img
    rw [hpre1, ← hvol_img]
    exact Measure.addHaar_submodule volume (LinearMap.ker f) hker
  have hμ'_K : μ' (K : Set (Fin d → ℝ)) = 1 := by
    rw [Measure.map_apply hmeas K.isCompact.measurableSet, measure_congr hK_pre_ae,
      volume_stdTorusDomain]
  have hpi_K : (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) (K : Set (Fin d → ℝ)) = 1 := by
    dsimp [K]
    rw [Measure.pi_pi]
    simp
  change μ' = Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))
  rw [Measure.addHaarMeasure_unique μ' K, hμ'_K, one_smul,
    Measure.addHaarMeasure_unique (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) K,
    hpi_K, one_smul]

private theorem measurePreserving_stdTorus_pi (d : ℕ) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) (stdTorusMeasure d)
      (Measure.pi fun _ : Fin d ↦ unitIntervalMeasure) := by
  let eL : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let eH : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    eL.toContinuousLinearEquiv.toHomeomorph
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) := eH.measurable
  let box : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hdom : stdTorusDomain d = (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹' box := by
    ext x
    simp [box, stdTorusDomain_def, ZSpan.mem_fundamentalDomain, Set.mem_pi]
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, stdTorusMeasure_def, fundamentalDomainMeasure_def,
    volume_stdTorusDomain, inv_one, one_smul, Measure.restrict_apply (hmeas hs), hdom,
    ← Set.preimage_inter, ← Measure.map_apply hmeas (hs.inter hbox_meas),
    map_ofLp_volume_eq_pi, ← Measure.restrict_apply hs]
  simp only [unitIntervalMeasure, box]
  rw [Measure.restrict_pi_pi]

private theorem measurePreserving_stdTorus_coord_one :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (stdTorusMeasure 1) unitIntervalMeasure := by
  have hmp1 := measurePreserving_stdTorus_pi 1
  have hmp2 : MeasurePreserving (fun u : Fin 1 → ℝ ↦ u 0)
      (Measure.pi fun _ : Fin 1 ↦ unitIntervalMeasure) unitIntervalMeasure :=
    measurePreserving_eval (fun _ : Fin 1 ↦ unitIntervalMeasure) 0
  exact hmp2.comp hmp1

private theorem integral_unitInterval_char1D (k : ℤ) :
    ∫ t, char1D k t ∂unitIntervalMeasure = if k = 0 then 1 else 0 := by
  have h1 := stdFourierCoeff_stdTrigMonomial (d := 1) (fun _ ↦ k) (fun _ ↦ 0)
  rw [stdFourierCoeff_eq_integral] at h1
  simp only [Int.cast_zero, zero_mul, stdTrigMonomial_apply] at h1
  have hmp := measurePreserving_stdTorus_coord_one
  have hm : AEStronglyMeasurable (char1D k)
      (Measure.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (stdTorusMeasure 1)) :=
    Continuous.aestronglyMeasurable (by unfold char1D; fun_prop)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm]
  by_cases hk0 : k = 0
  · subst hk0
    simp [char1D]
  · have hne : (fun _ : Fin 1 ↦ (0 : ℤ)) ≠ fun _ : Fin 1 ↦ k :=
      fun h ↦ hk0 (congrFun h 0).symm
    simp only [char1D, neg_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at h1 ⊢
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at h1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    simpa using h1

private theorem integral_unitInterval_eq_intervalIntegral {g : ℝ → ℝ} :
    ∫ t, g t ∂unitIntervalMeasure = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, unitIntervalMeasure]
  exact setIntegral_congr_set Ico_ae_eq_Ioc

private theorem integral_unitInterval_periodic_shift {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hper : ∀ t : ℝ, f (t + 1) = f t) (a : ℝ) :
    ∫ t, f (a - t) ∂unitIntervalMeasure = ∫ t, f t ∂unitIntervalMeasure := by
  have hshift : ∀ (m : ℤ) (u : ℝ), f (u + (m : ℝ)) = f u := by
    intro m u
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hper, ih]
    | pred k ih =>
      have hstep : f (u + ((-k - 1 : ℤ) : ℝ)) = f ((u + ((-k - 1 : ℤ) : ℝ)) + 1) :=
        (hper _).symm
      rw [hstep]
      convert ih using 2
      push_cast; ring
  rw [integral_unitInterval_eq_intervalIntegral, integral_unitInterval_eq_intervalIntegral]
  have hrefl : ∫ t in (0 : ℝ)..1, f (a - t) = ∫ t in (a - 1)..a, f t := by
    simp [sub_zero, intervalIntegral.integral_comp_sub_left f a]
  rw [hrefl]
  set m : ℤ := ⌊a⌋
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (a - 1) (m : ℝ))
      (hf_cont.intervalIntegrable (m : ℝ) a)]
  have h1 : ∫ t in (a - 1)..(m : ℝ), f t = ∫ u in (a - (m : ℝ))..1, f u := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (a := a - (m : ℝ)) (b := 1) f ((m - 1 : ℤ) : ℝ)
    have heq1 : a - (m : ℝ) + ((m - 1 : ℤ) : ℝ) = a - 1 := by push_cast; ring
    have heq2 : (1 : ℝ) + ((m - 1 : ℤ) : ℝ) = (m : ℝ) := by push_cast; ring
    rw [heq1, heq2] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ hshift (m - 1) u
  have h2 : ∫ t in (m : ℝ)..a, f t = ∫ u in (0 : ℝ)..(a - (m : ℝ)), f u := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (a := 0) (b := a - (m : ℝ)) f (m : ℝ)
    have heq1 : (0 : ℝ) + (m : ℝ) = (m : ℝ) := zero_add _
    have heq2 : a - (m : ℝ) + (m : ℝ) = a := sub_add_cancel _ _
    rw [heq1, heq2] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ hshift m u
  rw [h1, h2, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)

private theorem lintegral_pi_unitInterval_prod :
    ∀ (d : ℕ) (g : Fin d → ℝ → ℝ≥0∞),
      (∀ i, Measurable (g i)) →
      ∫⁻ u : Fin d → ℝ, (∏ i : Fin d, g i (u i))
          ∂(Measure.pi fun _ : Fin d ↦ unitIntervalMeasure) =
        ∏ i : Fin d, ∫⁻ t, g i t ∂unitIntervalMeasure
  | 0, _, _ => by simp
  | d + 1, g, hg => by
    let μd := Measure.pi fun _ : Fin d ↦ unitIntervalMeasure
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ unitIntervalMeasure) 0
    have hm_tail : Measurable (fun v : Fin d → ℝ ↦ ∏ i : Fin d, g i.succ (v i)) :=
      Finset.measurable_prod _ fun i _ ↦ (hg i.succ).comp (measurable_pi_apply i)
    have hm_prod : Measurable (fun p : ℝ × (Fin d → ℝ) ↦
        g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i)) :=
      (hg 0).comp measurable_fst |>.mul (hm_tail.comp measurable_snd)
    have hrew : ∫⁻ u : Fin (d + 1) → ℝ, (∏ i : Fin (d + 1), g i (u i))
        ∂(Measure.pi fun _ : Fin (d + 1) ↦ unitIntervalMeasure) =
        ∫⁻ p : ℝ × (Fin d → ℝ), g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i)
          ∂(unitIntervalMeasure.prod μd) := by
      rw [← hmp.map_eq, lintegral_map hm_prod hmp.measurable]
      refine lintegral_congr fun u ↦ ?_
      simp [Fin.prod_univ_succ, Fin.tail]
    rw [hrew, lintegral_prod_mul (f := g 0) (g := fun v : Fin d → ℝ ↦ ∏ i : Fin d, g i.succ (v i))
        (hg 0).aemeasurable hm_tail.aemeasurable,
      Fin.prod_univ_succ, lintegral_pi_unitInterval_prod d (fun i ↦ g i.succ) (fun i ↦ hg i.succ)]

private theorem integral_pi_unitInterval_prod (d : ℕ) (g : Fin d → ℝ → ℝ)
    (hg_cont : ∀ i, Continuous (g i)) (hg_nn : ∀ i t, 0 ≤ g i t) :
    ∫ u : Fin d → ℝ, (∏ i : Fin d, g i (u i))
        ∂(Measure.pi fun _ : Fin d ↦ unitIntervalMeasure) =
      ∏ i : Fin d, ∫ t, g i t ∂unitIntervalMeasure := by
  have hmeas_prod : AEStronglyMeasurable (fun u : Fin d → ℝ ↦ ∏ i : Fin d, g i (u i))
      (Measure.pi fun _ : Fin d ↦ unitIntervalMeasure) := by
    have hcont : Continuous fun u : Fin d → ℝ ↦ ∏ i : Fin d, g i (u i) := by fun_prop
    exact hcont.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i (u i)) hmeas_prod]
  have hofReal : (fun u : Fin d → ℝ ↦ ENNReal.ofReal (∏ i : Fin d, g i (u i))) =
      fun u ↦ ∏ i : Fin d, ENNReal.ofReal (g i (u i)) := funext fun u ↦
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hg_nn i (u i)
  rw [hofReal, lintegral_pi_unitInterval_prod d (fun i t ↦ ENNReal.ofReal (g i t))
      (fun i ↦ (hg_cont i).measurable.ennreal_ofReal),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t ↦ hg_nn i t) (hg_cont i).aestronglyMeasurable]

private def fejer1D (M : ℕ) (t : ℝ) : ℝ :=
  ((M + 1 : ℝ)⁻¹) * ‖∑ j ∈ Finset.range (M + 1), char1D j t‖ ^ 2

private theorem fejer1D_nonneg (M : ℕ) (t : ℝ) : 0 ≤ fejer1D M t := by
  unfold fejer1D; positivity

private theorem fejer1D_coe_eq (M : ℕ) (t : ℝ) :
    (fejer1D M t : ℂ) = ((M + 1 : ℂ)⁻¹) *
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((M + 1 - k.natAbs : ℕ) : ℂ) * char1D k t := by
  unfold fejer1D
  rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, ← Complex.mul_conj]
  congr 1
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (M + 1), ∀ l ∈ Finset.range (M + 1),
      char1D j t * starRingEnd ℂ (char1D l t) = char1D ((j : ℤ) - (l : ℤ)) t := fun j _ l _ ↦ by
    have hconj : starRingEnd ℂ (char1D l t) = char1D (-l) t := by
      simp only [char1D, Int.cast_neg, neg_mul, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hconj, ← char1D_add, sub_eq_add_neg]
  have hsum_term : ∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
      char1D j t * starRingEnd ℂ (char1D l t) =
      ∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        char1D ((j : ℤ) - (l : ℤ)) t :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ hterm j hj l hl
  rw [hsum_term]
  let S := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  have hprod : ∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
      char1D ((j : ℤ) - (l : ℤ)) t =
      ∑ p ∈ S, char1D ((p.1 : ℤ) - (p.2 : ℤ)) t :=
    (Finset.sum_product (s := Finset.range (M + 1)) (t := Finset.range (M + 1))
      (f := fun p : ℕ × ℕ ↦ char1D ((p.1 : ℤ) - (p.2 : ℤ)) t)).symm
  rw [hprod]
  have hmaps : ∀ p ∈ S, ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro p hp
    simp only [S, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hcard : (S.filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k).card = M + 1 - k.natAbs := by
    rw [← Finset.card_range (M + 1 - k.natAbs)]
    refine Finset.card_bij (fun p _ ↦ min p.1 p.2) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      ext <;> omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      by_cases hk0 : 0 ≤ k
      · refine ⟨(r + k.natAbs, r), ?_, by omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · refine ⟨(r, r + k.natAbs), ?_, by omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
  exact hcard

private theorem integral_unitInterval_fejer1D (M : ℕ) :
    ∫ t, fejer1D M t ∂unitIntervalMeasure = 1 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_one]
  have hcoe : ((∫ t, fejer1D M t ∂unitIntervalMeasure : ℝ) : ℂ) =
      ∫ t, (fejer1D M t : ℂ) ∂unitIntervalMeasure :=
    (integral_ofReal (𝕜 := ℂ) (f := fejer1D M) (μ := unitIntervalMeasure)).symm
  rw [hcoe]
  simp_rw [fejer1D_coe_eq]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ by
    refine (integrable_const (‖((M + 1 - k.natAbs : ℕ) : ℂ)‖)).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by unfold char1D; fun_prop)
    · simp [norm_char1D]]
  simp_rw [integral_const_mul, integral_unitInterval_char1D, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_Icc]
  have h0 : -(M : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ M := ⟨by omega, by omega⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
  simp only [Int.natAbs_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
  have hne : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : M + 1 ≠ 0)
  exact inv_mul_cancel₀ hne

private def vpCoeff1D (n : ℕ) (k : ℤ) : ℝ :=
  match n with
  | 0 => if k = 0 then 1 else 0
  | m + 1 =>
    (((2 * (m + 1) + 1 - k.natAbs : ℕ) : ℝ) -
      (if k.natAbs ≤ m then ((m + 1 - k.natAbs : ℕ) : ℝ) else 0)) / ((m + 1 : ℝ) + 1)

private theorem vpCoeff1D_nonneg (n : ℕ) (k : ℤ) : 0 ≤ vpCoeff1D n k := by
  cases n with
  | zero => dsimp [vpCoeff1D]; split_ifs <;> norm_num
  | succ m =>
    dsimp [vpCoeff1D]
    split_ifs with h
    · have hle : (m + 1 - k.natAbs : ℕ) ≤ 2 * (m + 1) + 1 - k.natAbs := by omega
      have hle' : ((m + 1 - k.natAbs : ℕ) : ℝ) ≤ (2 * (m + 1) + 1 - k.natAbs : ℕ) :=
        Nat.cast_le.mpr hle
      exact div_nonneg (sub_nonneg.mpr hle') (by positivity)
    · simp only [sub_zero]
      exact div_nonneg (Nat.cast_nonneg _) (by positivity)

private theorem vpCoeff1D_le_one (n : ℕ) (k : ℤ) : vpCoeff1D n k ≤ 1 := by
  cases n with
  | zero => dsimp [vpCoeff1D]; split_ifs <;> norm_num
  | succ m =>
    dsimp [vpCoeff1D]
    rw [div_le_one (by positivity)]
    split_ifs with h
    · have hle : (2 * (m + 1) + 1 - k.natAbs : ℕ) ≤
          (m + 1 - k.natAbs : ℕ) + (m + 2) := by omega
      have hle' : ((2 * (m + 1) + 1 - k.natAbs : ℕ) : ℝ) ≤
          ((m + 1 - k.natAbs : ℕ) : ℝ) + ((m + 1 : ℝ) + 1) := by
        exact_mod_cast hle
      linarith
    · have hle : (2 * (m + 1) + 1 - k.natAbs : ℕ) ≤ m + 2 := by omega
      have hle' : ((2 * (m + 1) + 1 - k.natAbs : ℕ) : ℝ) ≤ (m + 1 : ℝ) + 1 := by
        exact_mod_cast hle
      linarith

private theorem vpCoeff1D_eq_one_of_abs_le {n : ℕ} {k : ℤ} (hk : |k| ≤ (n : ℤ)) :
    vpCoeff1D n k = 1 := by
  have hk_bounds := abs_le.mp hk
  cases n with
  | zero =>
    have hk0 : k = 0 := by omega
    simp [vpCoeff1D, hk0]
  | succ m =>
    dsimp [vpCoeff1D]
    rw [div_eq_one_iff_eq (by positivity)]
    split_ifs with h
    · have heq : (2 * (m + 1) + 1 - k.natAbs : ℕ) =
          (m + 1 - k.natAbs : ℕ) + (m + 2) := by omega
      have heq' : ((2 * (m + 1) + 1 - k.natAbs : ℕ) : ℝ) =
          ((m + 1 - k.natAbs : ℕ) : ℝ) + ((m + 1 : ℝ) + 1) := by
        exact_mod_cast heq
      linarith
    · have heq : (2 * (m + 1) + 1 - k.natAbs : ℕ) = m + 2 := by omega
      have heq' : ((2 * (m + 1) + 1 - k.natAbs : ℕ) : ℝ) = (m + 1 : ℝ) + 1 := by
        exact_mod_cast heq
      linarith

private def valleePoussin1D (n : ℕ) (t : ℝ) : ℂ :=
  match n with
  | 0 => 1
  | m + 1 =>
    (((2 * (m + 1) + 1 : ℝ) / ((m + 1 : ℝ) + 1) : ℝ) : ℂ) * (fejer1D (2 * (m + 1)) t : ℂ) -
      (((m + 1 : ℝ) / ((m + 1 : ℝ) + 1) : ℝ) : ℂ) * (fejer1D m t : ℂ)

private theorem valleePoussin1D_eq_sum (n : ℕ) (t : ℝ) :
    valleePoussin1D n t =
      ∑ k ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n : ℤ), (vpCoeff1D n k : ℂ) * char1D k t := by
  cases n with
  | zero =>
    simp [valleePoussin1D, vpCoeff1D, char1D]
  | succ m =>
    dsimp [valleePoussin1D]
    rw [fejer1D_coe_eq (2 * (m + 1)) t, fejer1D_coe_eq m t]
    have hsub_sum :
        ∑ k ∈ Finset.Icc (-((m : ℕ) : ℤ)) (m : ℤ), ((m + 1 - k.natAbs : ℕ) : ℂ) * char1D k t =
        ∑ k ∈ Finset.Icc (-(2 * ((m + 1 : ℕ) : ℤ))) (2 * ((m + 1 : ℕ) : ℤ)),
          (if k.natAbs ≤ m then ((m + 1 - k.natAbs : ℕ) : ℂ) else 0) * char1D k t := by
      refine Finset.sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_Icc] at hk ⊢
        push_cast at hk ⊢
        exact ⟨by omega, by omega⟩
      · simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk
        split_ifs with hle
        · exfalso
          exact hk.2 ⟨by omega, by omega⟩
        · exact zero_mul _
      · simp only [Finset.mem_Icc] at hk
        split_ifs with hle
        · rfl
        · exfalso
          omega
    rw [hsub_sum]
    simp_rw [Finset.mul_sum]
    have hsame : Finset.Icc (-((2 * (m + 1) : ℕ) : ℤ)) ((2 * (m + 1) : ℕ) : ℤ) =
        Finset.Icc (-(2 * ((m + 1 : ℕ) : ℤ))) (2 * ((m + 1 : ℕ) : ℤ)) := by
      push_cast; rfl
    rw [hsame, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [vpCoeff1D]
    push_cast
    have hden : ((m : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    have hden2 : (2 * ((m : ℂ) + 1) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * (m + 1) + 1 ≠ 0)
    have hden1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    field_simp [hden, hden2, hden1]
    split_ifs <;> push_cast <;> ring

private theorem valleePoussin1D_add_int (n : ℕ) (m : ℤ) (t : ℝ) :
    valleePoussin1D n (t + (m : ℝ)) = valleePoussin1D n t := by
  simp_rw [valleePoussin1D_eq_sum, char1D_add_int]

private theorem norm_valleePoussin1D_le (n : ℕ) (t : ℝ) :
    ‖valleePoussin1D n t‖ ≤ 3 * (2 * (n : ℝ) + 1) := by
  rw [valleePoussin1D_eq_sum]
  calc ‖∑ k ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n : ℤ), (vpCoeff1D n k : ℂ) * char1D k t‖
      ≤ ∑ k ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n : ℤ),
          ‖(vpCoeff1D n k : ℂ) * char1D k t‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n : ℤ), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (vpCoeff1D_nonneg n k),
          norm_char1D, mul_one]
        exact vpCoeff1D_le_one n k
    _ = ((Finset.Icc (-(2 * n : ℤ)) (2 * n : ℤ)).card : ℝ) := by simp
    _ ≤ 3 * (2 * (n : ℝ) + 1) := by
        rw [Int.card_Icc]
        have hcard : (2 * (n : ℤ) + 1 - -(2 * (n : ℤ))).toNat = 4 * n + 1 := by omega
        rw [hcard]
        push_cast
        linarith

private theorem integrable_unitInterval_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g unitIntervalMeasure :=
  hg.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private theorem integral_unitInterval_norm_valleePoussin1D_le (n : ℕ) :
    ∫ t, ‖valleePoussin1D n t‖ ∂unitIntervalMeasure ≤ 3 := by
  cases n with
  | zero =>
    simp [valleePoussin1D]
  | succ m =>
    have hpt : ∀ t : ℝ, ‖valleePoussin1D (m + 1) t‖ ≤
        ((2 * (m + 1) + 1 : ℝ) / ((m + 1 : ℝ) + 1)) * fejer1D (2 * (m + 1)) t +
          ((m + 1 : ℝ) / ((m + 1 : ℝ) + 1)) * fejer1D m t := fun t ↦ by
      dsimp [valleePoussin1D]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (by positivity) (by positivity)),
          Real.norm_of_nonneg (fejer1D_nonneg _ _)]
      · rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (by positivity) (by positivity)),
          Real.norm_of_nonneg (fejer1D_nonneg _ _)]
    have hint1 : Integrable (fejer1D (2 * (m + 1))) unitIntervalMeasure :=
      integrable_unitInterval_of_continuous (by unfold fejer1D char1D; fun_prop)
    have hint2 : Integrable (fejer1D m) unitIntervalMeasure :=
      integrable_unitInterval_of_continuous (by unfold fejer1D char1D; fun_prop)
    have hint_lhs : Integrable (fun t ↦ ‖valleePoussin1D (m + 1) t‖) unitIntervalMeasure :=
      integrable_unitInterval_of_continuous (by unfold valleePoussin1D fejer1D char1D; fun_prop)
    calc ∫ t, ‖valleePoussin1D (m + 1) t‖ ∂unitIntervalMeasure
        ≤ ∫ t, (((2 * (m + 1) + 1 : ℝ) / ((m + 1 : ℝ) + 1)) * fejer1D (2 * (m + 1)) t +
            ((m + 1 : ℝ) / ((m + 1 : ℝ) + 1)) * fejer1D m t) ∂unitIntervalMeasure :=
          integral_mono hint_lhs ((hint1.const_mul _).add (hint2.const_mul _)) hpt
      _ = ((2 * (m + 1) + 1 : ℝ) / ((m + 1 : ℝ) + 1)) *
            ∫ t, fejer1D (2 * (m + 1)) t ∂unitIntervalMeasure +
            ((m + 1 : ℝ) / ((m + 1 : ℝ) + 1)) * ∫ t, fejer1D m t ∂unitIntervalMeasure := by
          rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (2 * (m + 1) + 1 : ℝ) / ((m + 1 : ℝ) + 1) + (m + 1 : ℝ) / ((m + 1 : ℝ) + 1) := by
          rw [integral_unitInterval_fejer1D, integral_unitInterval_fejer1D, mul_one, mul_one]
      _ ≤ 3 := by
          rw [← add_div, div_le_iff₀ (by positivity)]
          linarith

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private def valleePoussin (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ i : Fin d, valleePoussin1D n (x i)

private theorem continuous_valleePoussin (d n : ℕ) : Continuous (valleePoussin d n) := by
  unfold valleePoussin valleePoussin1D fejer1D char1D
  cases n <;> fun_prop

private theorem norm_valleePoussin_le (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖valleePoussin d n x‖ ≤ (3 : ℝ) ^ d * (2 * (n : ℝ) + 1) ^ d := by
  unfold valleePoussin
  rw [norm_prod, ← mul_pow]
  calc ∏ i : Fin d, ‖valleePoussin1D n (x i)‖
      ≤ ∏ _i : Fin d, (3 * (2 * (n : ℝ) + 1)) :=
        prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
          (fun i _ ↦ norm_valleePoussin1D_le n (x i))
    _ = (3 * (2 * (n : ℝ) + 1)) ^ d := by simp

private theorem valleePoussin_eq_sum (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    valleePoussin d n x =
      ∑ k ∈ trigPolyCube d (2 * n),
        (∏ i : Fin d, (vpCoeff1D n (k i) : ℂ)) * stdTrigMonomial k x := by
  unfold valleePoussin
  simp_rw [valleePoussin1D_eq_sum]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr (by ext k; simp [trigPolyCube_def, Fintype.mem_piFinset]) fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [stdTrigMonomial_apply, char1D, Real.fourierChar_apply, Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

private theorem integral_norm_valleePoussin_sub_le (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ‖valleePoussin d n (x - y)‖ ∂(stdTorusMeasure d) ≤ (3 : ℝ) ^ d := by
  have hmp := measurePreserving_stdTorus_pi d
  have hm : AEStronglyMeasurable
      (fun u : Fin d → ℝ ↦ ∏ i : Fin d, ‖valleePoussin1D n (x i - u i)‖)
      (Measure.map (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp) (stdTorusMeasure d)) := by
    refine Continuous.aestronglyMeasurable ?_
    cases n <;> unfold valleePoussin1D fejer1D char1D <;> fun_prop
  have hrew : ∫ y, ‖valleePoussin d n (x - y)‖ ∂(stdTorusMeasure d) =
      ∫ u : Fin d → ℝ, ∏ i : Fin d, ‖valleePoussin1D n (x i - u i)‖
        ∂(Measure.pi fun _ : Fin d ↦ unitIntervalMeasure) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [valleePoussin, norm_prod]
  have hcont_vp : Continuous (valleePoussin1D n) := by
    cases n <;> unfold valleePoussin1D fejer1D char1D <;> fun_prop
  rw [hrew, integral_pi_unitInterval_prod d (fun i t ↦ ‖valleePoussin1D n (x i - t)‖)
    (fun i ↦ (hcont_vp.comp (continuous_const.sub continuous_id)).norm)
    (fun _ _ ↦ norm_nonneg _)]
  calc ∏ i : Fin d, ∫ t, ‖valleePoussin1D n (x i - t)‖ ∂unitIntervalMeasure
      ≤ ∏ _i : Fin d, (3 : ℝ) := by
        refine prod_le_prod_of_nonneg Finset.univ
          (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i _ ↦ ?_
        rw [integral_unitInterval_periodic_shift hcont_vp.norm (fun t ↦ by
          have h1 : t + 1 = t + ((1 : ℤ) : ℝ) := by norm_num
          rw [h1, valleePoussin1D_add_int]) (x i)]
        exact integral_unitInterval_norm_valleePoussin1D_le n
    _ = (3 : ℝ) ^ d := by simp

private def valleePoussinConv (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y, f y * valleePoussin d n (x - y) ∂(stdTorusMeasure d)

private theorem valleePoussinConv_eq_self {d n : ℕ} {T : EuclideanSpace ℝ (Fin d) → ℂ}
    (hT : T ∈ trigPolySpace d n) (x : EuclideanSpace ℝ (Fin d)) :
    valleePoussinConv d n T x = T x := by
  unfold valleePoussinConv
  have hvp : ∀ y, valleePoussin d n (x - y) =
      ∑ j ∈ trigPolyCube d (2 * n),
        ((∏ i : Fin d, (vpCoeff1D n (j i) : ℂ)) * stdTrigMonomial j x) *
          stdTrigMonomial (-j) y := by
    intro y
    rw [valleePoussin_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
    congr 1
    simp only [stdTrigMonomial_apply, Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg, sub_eq_add_neg,
      PiLp.add_apply, PiLp.neg_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul,
      Circle.coe_mul]
  simp_rw [hvp, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ ↦ ?_]
  swap
  · have hT1 : Integrable T (stdTorusMeasure d) :=
      (memLp_of_mem_trigPolySpace hT 1).integrable le_rfl
    have hmul : Integrable (fun y ↦ T y * stdTrigMonomial (-j) y) (stdTorusMeasure d) :=
      hT1.norm.mono'
        (hT1.aestronglyMeasurable.mul (continuous_stdTrigMonomial (-j)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by simp)
    have hrew_int : (fun y ↦ T y * (((∏ i : Fin d, (vpCoeff1D n (j i) : ℂ)) *
        stdTrigMonomial j x) * stdTrigMonomial (-j) y)) =
        fun y ↦ ((∏ i : Fin d, (vpCoeff1D n (j i) : ℂ)) * stdTrigMonomial j x) *
          (T y * stdTrigMonomial (-j) y) := funext fun y ↦ by ring
    rw [hrew_int]
    exact hmul.const_mul _
  have hterm : ∀ j ∈ trigPolyCube d (2 * n),
      ∫ y, T y * (((∏ i : Fin d, (vpCoeff1D n (j i) : ℂ)) * stdTrigMonomial j x) *
        stdTrigMonomial (-j) y) ∂(stdTorusMeasure d) =
      ((∏ i : Fin d, (vpCoeff1D n (j i) : ℂ)) * stdTrigMonomial j x) * stdFourierCoeff T j := by
    intro j _
    have hrew : ∀ y, T y * (((∏ i : Fin d, (vpCoeff1D n (j i) : ℂ)) * stdTrigMonomial j x) *
        stdTrigMonomial (-j) y) =
        ((∏ i : Fin d, (vpCoeff1D n (j i) : ℂ)) * stdTrigMonomial j x) *
          ((Real.fourierChar (-∑ i : Fin d, (j i : ℝ) * y i) : ℂ) * T y) := fun y ↦ by
      simp only [stdTrigMonomial_apply, Pi.neg_apply, Int.cast_neg, neg_mul,
        Finset.sum_neg_distrib]
      ring
    simp_rw [hrew, integral_const_mul]
    rw [stdFourierCoeff_eq_integral T j]
  rw [Finset.sum_congr rfl hterm]
  have hsub : trigPolyCube d n ⊆ trigPolyCube d (2 * n) := by
    intro k hk
    simp only [mem_trigPolyCube_iff] at hk ⊢
    intro i; have := hk i; omega
  rw [← Finset.sum_subset hsub fun j _ hj ↦ by
    rw [stdFourierCoeff_eq_zero_of_notMem_cube hT hj, mul_zero]]
  conv_rhs => rw [trigPolySpace_eq_fourier_sum hT]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h1 : (∏ i : Fin d, (vpCoeff1D n (k i) : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [vpCoeff1D_eq_one_of_abs_le ((mem_trigPolyCube_iff.mp hk) i), Complex.ofReal_one]
  rw [h1, one_mul, mul_comm]

/-- **Nikol'skii's inequality on the torus.** For every $1 \le p \le \infty$ and every
trigonometric polynomial $T \in \mathcal{T}_n(\mathbb{T}^d)$,
$\|T\|_{L^\infty(\mathbb{T}^d)} \le 3^d (2n + 1)^{d / p} \|T\|_{L^p(\mathbb{T}^d)}$. -/
theorem trigPoly_eLpNorm_top_le_nikolskii {d n : ℕ} {p : ℝ≥0∞} (hp₁ : 1 ≤ p)
    {T : EuclideanSpace ℝ (Fin d) → ℂ} (hT : T ∈ trigPolySpace d n) :
    eLpNorm T ∞ (stdTorusMeasure d) ≤
      ENNReal.ofReal ((3 : ℝ) ^ d * ((2 * (n : ℝ) + 1) ^ ((d : ℝ) / p.toReal))) *
        eLpNorm T p (stdTorusMeasure d) := by
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((3 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
    calc eLpNorm T ∞ (stdTorusMeasure d)
        = 1 * eLpNorm T ∞ (stdTorusMeasure d) := (one_mul _).symm
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * eLpNorm T ∞ (stdTorusMeasure d) :=
          mul_le_mul_of_nonneg_right h1 (by simp)
  · have : Fact (1 ≤ p) := ⟨hp₁⟩
    set q := p.conjExponent
    have hpq : p.HolderConjugate q := inferInstance
    have hq_bound : ∀ x : EuclideanSpace ℝ (Fin d),
        eLpNorm (fun y ↦ valleePoussin d n (x - y)) q (stdTorusMeasure d) ≤
          ENNReal.ofReal ((3 : ℝ) ^ d * ((2 * (n : ℝ) + 1) ^ ((d : ℝ) / p.toReal))) := by
      intro x
      have hm : AEStronglyMeasurable (fun y ↦ valleePoussin d n (x - y))
          (stdTorusMeasure d) :=
        ((continuous_valleePoussin d n).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      by_cases hp1_eq : p = 1
      · subst hp1_eq
        have hq_inf : q = ∞ := by simp [q, ENNReal.conjExponent]
        rw [ENNReal.toReal_one, div_one, Real.rpow_natCast, hq_inf, eLpNorm_exponent_top hm]
        exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun y ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_valleePoussin_le d n (x - y)))
      · have hp_gt1 : 1 < p := lt_of_le_of_ne hp₁ (Ne.symm hp1_eq)
        have hq_top : q ≠ ∞ := by
          intro hq_inf
          have hinv := hpq.inv_add_inv_eq_one
          rw [hq_inf, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv
          exact hp1_eq hinv
        have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hpq.symm.ne_zero hq_top
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hpq.ne_zero hp_top
        rw [eLpNorm_eq_eLpNorm' hpq.symm.ne_zero hq_top hm, eLpNorm']
        set M_inf : ℝ := (3 : ℝ) ^ d * (2 * (n : ℝ) + 1) ^ d
        have hM_nn : 0 ≤ M_inf := by positivity
        have hsub_nn : 0 ≤ q.toReal - 1 := by
          have hq1 : (1 : ℝ) ≤ q.toReal := by
            simpa using ENNReal.toReal_mono hq_top hpq.symm.one_le
          linarith
        have hpt_rpow : ∀ y : EuclideanSpace ℝ (Fin d),
            ‖valleePoussin d n (x - y)‖ₑ ^ q.toReal ≤
              ENNReal.ofReal (M_inf ^ (q.toReal - 1)) * ‖valleePoussin d n (x - y)‖ₑ := by
          intro y
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsplit : ‖valleePoussin d n (x - y)‖ ^ q.toReal =
              ‖valleePoussin d n (x - y)‖ ^ (q.toReal - 1) * ‖valleePoussin d n (x - y)‖ := by
            rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith)]
            ring_nf
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) (norm_valleePoussin_le d n (x - y)) hsub_nn)
            (norm_nonneg _)
        have hlin : ∫⁻ y, ‖valleePoussin d n (x - y)‖ₑ ^ q.toReal ∂(stdTorusMeasure d) ≤
            ENNReal.ofReal (M_inf ^ (q.toReal - 1) * (3 : ℝ) ^ d) := by
          calc ∫⁻ y, ‖valleePoussin d n (x - y)‖ₑ ^ q.toReal ∂(stdTorusMeasure d)
              ≤ ∫⁻ y, ENNReal.ofReal (M_inf ^ (q.toReal - 1)) *
                  ‖valleePoussin d n (x - y)‖ₑ ∂(stdTorusMeasure d) :=
                lintegral_mono hpt_rpow
            _ = ENNReal.ofReal (M_inf ^ (q.toReal - 1)) *
                  ∫⁻ y, ‖valleePoussin d n (x - y)‖ₑ ∂(stdTorusMeasure d) :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (M_inf ^ (q.toReal - 1)) * ENNReal.ofReal ((3 : ℝ) ^ d) := by
                refine mul_le_mul_of_nonneg_left ?_ (by simp)
                have hint : Integrable (fun y ↦ valleePoussin d n (x - y)) (stdTorusMeasure d) :=
                  Integrable.of_bound hm ((3 : ℝ) ^ d * (2 * (n : ℝ) + 1) ^ d)
                    (ae_of_all _ fun y ↦ norm_valleePoussin_le d n (x - y))
                rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
                exact ENNReal.ofReal_le_ofReal (integral_norm_valleePoussin_sub_le d n x)
            _ = ENNReal.ofReal (M_inf ^ (q.toReal - 1) * (3 : ℝ) ^ d) :=
                (ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _)).symm
        calc (∫⁻ y, ‖valleePoussin d n (x - y)‖ₑ ^ q.toReal ∂(stdTorusMeasure d)) ^ (1 / q.toReal)
            ≤ (ENNReal.ofReal (M_inf ^ (q.toReal - 1) * (3 : ℝ) ^ d)) ^ (1 / q.toReal) :=
              ENNReal.rpow_le_rpow hlin (by positivity)
          _ = ENNReal.ofReal ((M_inf ^ (q.toReal - 1) * (3 : ℝ) ^ d) ^ (1 / q.toReal)) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
          _ = ENNReal.ofReal ((3 : ℝ) ^ d * ((2 * (n : ℝ) + 1) ^ ((d : ℝ) / p.toReal))) := by
              congr 1
              have hp_real_gt1 : (1 : ℝ) < p.toReal := by
                simpa using ENNReal.toReal_strict_mono hp_top hp_gt1
              have hr_conj : p.toReal.HolderConjugate q.toReal := hpq.toReal hp_real_gt1
              have hq_exp : (q.toReal - 1) * (1 / q.toReal) = 1 / p.toReal := by
                have hinv := hr_conj.inv_add_inv_eq_one
                field_simp [hq_pos.ne', hp_pos.ne'] at hinv ⊢
                linarith
              rw [Real.mul_rpow (Real.rpow_nonneg hM_nn _) (by positivity),
                ← Real.rpow_mul hM_nn, hq_exp]
              dsimp [M_inf]
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (3 : ℝ) d, ← Real.rpow_natCast (2 * (n : ℝ) + 1) d,
                ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
                ← Real.rpow_mul (by positivity), mul_right_comm, ← Real.rpow_add (by positivity)]
              have h3_exp : (d : ℝ) * (1 / p.toReal) + (d : ℝ) * (1 / q.toReal) = (d : ℝ) := by
                rw [one_div, one_div, ← mul_add, hr_conj.inv_add_inv_eq_one, mul_one]
              rw [h3_exp, Real.rpow_natCast, mul_one_div]
    rw [eLpNorm_exponent_top (memLp_of_mem_trigPolySpace hT ∞).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
    rw [← valleePoussinConv_eq_self hT x, valleePoussinConv]
    calc ‖∫ y, T y * valleePoussin d n (x - y) ∂(stdTorusMeasure d)‖ₑ
        ≤ eLpNorm T p (stdTorusMeasure d) *
            eLpNorm (fun y ↦ valleePoussin d n (x - y)) q (stdTorusMeasure d) :=
          TauCeti.enorm_integral_mul_le
      _ ≤ eLpNorm T p (stdTorusMeasure d) *
            ENNReal.ofReal ((3 : ℝ) ^ d * ((2 * (n : ℝ) + 1) ^ ((d : ℝ) / p.toReal))) :=
          mul_le_mul_of_nonneg_left (hq_bound x) (by simp)
      _ = ENNReal.ofReal ((3 : ℝ) ^ d * ((2 * (n : ℝ) + 1) ^ ((d : ℝ) / p.toReal))) *
            eLpNorm T p (stdTorusMeasure d) :=
          mul_comm _ _

end Nikolskii

end MeasureTheory

end
