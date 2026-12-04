module

public import PaperLib.Probability.Distributions.MultivariateHermite.Basic
public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.HypoellipticDiffusion.GaussianSteinFisher
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Rodrigues Formula and Gaussian Integration by Parts for Correlated Hermite Polynomials

This module develops the analytic calculus and Gaussian integration by parts for the algebraic
correlated multivariate Hermite polynomials `MvPolynomial.correlatedHermite S⁻¹ α` under a
centered nondegenerate multivariate Gaussian law `multivariateGaussian 0 S` with symmetric
positive-definite covariance matrix `S : Matrix ι ι ℝ`.

## Main declarations

* **Analytic multi-index partial derivatives & Rodrigues formula**:
  `contDiff_coordPartial_top`, `coordPartial_comm`, `coordPartialSmoothEnd`,
  `coordPartialSmoothEnd_def`, `coe_coordPartialSmoothEnd_apply`,
  `commute_coordPartialSmoothEnd`, `multiCoordPartial`, `multiCoordPartial_def`,
  `multiCoordPartial_of_not_contDiff`, `contDiff_multiCoordPartial`, `multiCoordPartial_zero`,
  `multiCoordPartial_single_one`, `multiCoordPartial_single`, `multiCoordPartial_add`,
  `contDiff_eval_mvPolynomial`, `multiCoordPartial_eval_mvPolynomial`,
  `contDiff_multivariateGaussianPDFReal`, `multiCoordPartial_multivariateGaussianPDFReal`,
  `eval_correlatedHermite_eq_rodrigues`.
* **Polynomial `L^p` integrability & Gaussian IBP**:
  `memLp_eval_mvPolynomial_multivariateGaussian`,
  `integrable_eval_mvPolynomial_multivariateGaussian`,
  `integral_eval_precisionLinearForm_mul_multivariateGaussian`,
  `integral_eval_correlatedHermite_mul_multivariateGaussian`,
  `integral_eval_correlatedHermite_mul_multiPDeriv`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real
open scoped ContDiff ENNReal MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Part 1: Analytic Multi-Index Partial Derivatives & Rodrigues Formula -/

section MultiCoordPartialAndRodrigues

variable {ι : Type*}

/-- Smoothness preservation for coordinate partial derivatives: `coordPartial i` maps
`ContDiff ℝ ⊤` functions to `ContDiff ℝ ⊤` functions. -/
theorem contDiff_coordPartial_top [Fintype ι] [DecidableEq ι] (i : ι)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (coordPartial i F) := by
  have hcp : coordPartial i F = fun x ↦ fderiv ℝ F x (Pi.single i 1) :=
    funext fun _ ↦ (hF.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  rw [hcp]
  exact (hF.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

/-- Schwarz symmetry for `coordPartial` on `ContDiff ℝ ⊤` functions. -/
theorem coordPartial_comm [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ⊤ F) (i j : ι) :
    coordPartial i (coordPartial j F) = coordPartial j (coordPartial i F) := by
  ext x
  have hd : ∀ y, HasFDerivAt F (fderiv ℝ F y) y :=
    fun y ↦ ((hF.differentiable (by simp)) y).hasFDerivAt
  have hf' : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := ⊤) (by simp)).differentiable (by simp)
  have hsymm := second_derivative_symmetric hd (hf' x).hasFDerivAt
    (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hder : ∀ k : ι, HasFDerivAt (coordPartial k F)
      (fderiv ℝ F x ∘SL (0 : (ι → ℝ) →L[ℝ] (ι → ℝ)) +
        (fderiv ℝ (fderiv ℝ F) x).flip (Pi.single k (1 : ℝ))) x := fun k ↦ by
    have hck : coordPartial k F = fun y ↦ fderiv ℝ F y (Pi.single k 1) :=
      funext fun y ↦ (hd y).differentiableAt.lineDeriv_eq_fderiv
    rw [hck]
    exact ((hf' x).hasFDerivAt).clm_apply (hasFDerivAt_const (𝕜 := ℝ) _ x)
  rw [coordPartial_apply, (hder j).differentiableAt.lineDeriv_eq_fderiv, (hder j).fderiv,
    coordPartial_apply, (hder i).differentiableAt.lineDeriv_eq_fderiv, (hder i).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsymm

/-- Coordinate partial derivative acting as an endomorphism on `ContDiff ℝ ⊤` functions. -/
def coordPartialSmoothEnd [Fintype ι] [DecidableEq ι] (i : ι) :
    Function.End {G : (ι → ℝ) → ℝ // ContDiff ℝ ⊤ G} :=
  fun s ↦ ⟨coordPartial i s.1, contDiff_coordPartial_top i s.2⟩

theorem coordPartialSmoothEnd_def [Fintype ι] [DecidableEq ι] (i : ι) :
    coordPartialSmoothEnd i =
      fun s : {G : (ι → ℝ) → ℝ // ContDiff ℝ ⊤ G} ↦
        ⟨coordPartial i s.1, contDiff_coordPartial_top i s.2⟩ := rfl

@[simp, grind =]
theorem coe_coordPartialSmoothEnd_apply [Fintype ι] [DecidableEq ι] (i : ι)
    (s : {G : (ι → ℝ) → ℝ // ContDiff ℝ ⊤ G}) :
    (coordPartialSmoothEnd i s).1 = coordPartial i s.1 := rfl

/-- Pairwise commutativity of coordinate partial derivative endomorphisms on smooth functions. -/
theorem commute_coordPartialSmoothEnd [Fintype ι] [DecidableEq ι] (i j : ι) :
    Commute (coordPartialSmoothEnd i) (coordPartialSmoothEnd j) := by
  change coordPartialSmoothEnd i ∘ coordPartialSmoothEnd j =
    coordPartialSmoothEnd j ∘ coordPartialSmoothEnd i
  ext ⟨G, hG⟩ x
  exact congrFun (coordPartial_comm hG i j) x

/-- Analytic multi-index partial derivative `∂^α F` on `ContDiff ℝ ⊤` functions `(ι → ℝ) → ℝ`,
defined via `Finset.noncommProd` of iterated `coordPartial i` (returning `0` when
`¬ ContDiff ℝ ⊤ F`). -/
def multiCoordPartial [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ)
    (F : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  @dite _ (ContDiff ℝ ⊤ F) (Classical.propDecidable _)
    (fun hF ↦ (α.support.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
      (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left (α i) |>.pow_right (α j))
      ⟨F, hF⟩).1)
    (fun _ ↦ 0)

/-- Definitional unfolding of `multiCoordPartial` on smooth and non-smooth functions. -/
theorem multiCoordPartial_def [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ)
    (F : (ι → ℝ) → ℝ) :
    multiCoordPartial α F =
      @dite _ (ContDiff ℝ ⊤ F) (Classical.propDecidable _)
        (fun hF ↦ (α.support.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
          (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left (α i) |>.pow_right (α j))
          ⟨F, hF⟩).1)
        (fun _ ↦ 0) := rfl

private lemma multiCoordPartial_eq_noncommProd [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ⊤ F) :
    multiCoordPartial α F =
      (α.support.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
        (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left (α i) |>.pow_right (α j))
        ⟨F, hF⟩).1 := by
  rw [multiCoordPartial_def, dite_eq_left hF]

/-- `multiCoordPartial` returns `0` on functions that are not `ContDiff ℝ ⊤`. -/
theorem multiCoordPartial_of_not_contDiff [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ)
    {F : (ι → ℝ) → ℝ} (hF : ¬ ContDiff ℝ ⊤ F) :
    multiCoordPartial α F = 0 := by
  rw [multiCoordPartial_def, dite_eq_right hF]

private lemma noncommProd_coordPartialEnd_eq_univ [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ) :
    α.support.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
      (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left (α i) |>.pow_right (α j)) =
    Finset.univ.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
      (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left (α i) |>.pow_right (α j)) := by
  have hcomm : ∀ s : Finset ι, (s : Set ι).Pairwise
      (Function.onFun Commute fun i ↦ (coordPartialSmoothEnd i) ^ (α i)) :=
    fun _ i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left (α i) |>.pow_right (α j)
  have hrest : (Finset.univ \ α.support).noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
      (hcomm _) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ (hcomm _) 1 fun i hi ↦ by
      rw [Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hi).2, pow_zero]).trans (one_pow _)
  have hunion := Finset.noncommProd_union_of_disjoint
    (Finset.disjoint_sdiff (s := α.support) (t := Finset.univ))
    (fun i ↦ (coordPartialSmoothEnd i) ^ (α i)) (hcomm _)
  have hcongr := Finset.noncommProd_congr
    (Finset.union_sdiff_of_subset (Finset.subset_univ α.support)).symm
    (fun _ _ ↦ rfl) (hcomm Finset.univ)
  calc _ = α.support.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i)) (hcomm _) * 1 :=
        (mul_one _).symm
    _ = α.support.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i)) (hcomm _) *
          (Finset.univ \ α.support).noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
            (hcomm _) := by rw [hrest]
    _ = (α.support ∪ (Finset.univ \ α.support)).noncommProd
          (fun i ↦ (coordPartialSmoothEnd i) ^ (α i)) (hcomm _) := hunion.symm
    _ = Finset.univ.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i)) (hcomm _) :=
        hcongr.symm

/-- `multiCoordPartial` preserves `ContDiff ℝ ⊤` smoothness. -/
theorem contDiff_multiCoordPartial [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (multiCoordPartial α F) := by
  rw [multiCoordPartial_eq_noncommProd α hF]
  exact Subtype.prop _

@[simp]
theorem multiCoordPartial_zero [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ⊤ F) :
    multiCoordPartial 0 F = F := by
  rw [multiCoordPartial_eq_noncommProd 0 hF]
  have hcongr := Finset.noncommProd_congr (Finsupp.support_zero (α := ι) (M := ℕ))
    (f := fun j ↦ (coordPartialSmoothEnd j) ^ ((0 : ι →₀ ℕ) j))
    (g := fun j ↦ (coordPartialSmoothEnd j) ^ ((0 : ι →₀ ℕ) j)) (fun _ _ ↦ rfl)
    (fun a _ b _ _ ↦ (commute_coordPartialSmoothEnd a b).pow_left _ |>.pow_right _)
  rw [hcongr.trans (Finset.noncommProd_empty _ _)]; rfl

@[simp]
theorem multiCoordPartial_single_one [Fintype ι] [DecidableEq ι] (i : ι) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ⊤ F) :
    multiCoordPartial (Finsupp.single i 1) F = coordPartial i F := by
  rw [multiCoordPartial_eq_noncommProd (Finsupp.single i 1) hF]
  have hcongr := Finset.noncommProd_congr (Finsupp.support_single i Nat.one_ne_zero)
    (f := fun j ↦ (coordPartialSmoothEnd j) ^ (Finsupp.single i 1 j))
    (g := fun j ↦ (coordPartialSmoothEnd j) ^ (Finsupp.single i 1 j)) (fun _ _ ↦ rfl)
    (fun a _ b _ _ ↦ (commute_coordPartialSmoothEnd a b).pow_left _ |>.pow_right _)
  rw [hcongr, Finset.noncommProd_singleton, Finsupp.single_eq_same, pow_one]; rfl

/-- Multi-index additivity of `multiCoordPartial` on smooth functions:
`multiCoordPartial (α + β) F = multiCoordPartial α (multiCoordPartial β F)`. -/
theorem multiCoordPartial_add [Fintype ι] [DecidableEq ι] (α β : ι →₀ ℕ) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ⊤ F) :
    multiCoordPartial (α + β) F = multiCoordPartial α (multiCoordPartial β F) := by
  have hβ := contDiff_multiCoordPartial β hF
  have hβ_sub : (⟨multiCoordPartial β F, hβ⟩ : {G : (ι → ℝ) → ℝ // ContDiff ℝ ⊤ G}) =
      (Finset.univ.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (β i))
        (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left _ |>.pow_right _))
        ⟨F, hF⟩ := by
    apply Subtype.ext
    exact (multiCoordPartial_eq_noncommProd β hF).trans
      (by rw [noncommProd_coordPartialEnd_eq_univ β])
  rw [multiCoordPartial_eq_noncommProd (α + β) hF, noncommProd_coordPartialEnd_eq_univ (α + β),
    multiCoordPartial_eq_noncommProd α hβ, noncommProd_coordPartialEnd_eq_univ α, hβ_sub]
  have hmul := Finset.noncommProd_mul_distrib (s := (Finset.univ : Finset ι))
    (f := fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
    (g := fun i ↦ (coordPartialSmoothEnd i) ^ (β i))
    (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left _ |>.pow_right _)
    (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left _ |>.pow_right _)
    (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left _ |>.pow_right _)
  have heq : Finset.univ.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ ((α + β) i))
      (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left _ |>.pow_right _) =
      Finset.univ.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (α i))
        (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left _ |>.pow_right _) *
      Finset.univ.noncommProd (fun i ↦ (coordPartialSmoothEnd i) ^ (β i))
        (fun i _ j _ _ ↦ (commute_coordPartialSmoothEnd i j).pow_left _ |>.pow_right _) := by
    rw [← hmul]
    exact Finset.noncommProd_congr rfl
      (fun i _ ↦ by rw [Pi.mul_apply, Finsupp.add_apply, pow_add]) _
  rw [heq]; rfl

/-- Iterated single-coordinate specialization of `multiCoordPartial` on smooth functions. -/
theorem multiCoordPartial_single [Fintype ι] [DecidableEq ι] (i : ι) (k : ℕ)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ⊤ F) :
    multiCoordPartial (Finsupp.single i k) F = (coordPartial i)^[k] F := by
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    rw [show Finsupp.single i (k + 1) = Finsupp.single i 1 + Finsupp.single i k by
      rw [← Finsupp.single_add, add_comm],
      multiCoordPartial_add _ _ hF, ih,
      multiCoordPartial_single_one i (ih ▸ contDiff_multiCoordPartial (Finsupp.single i k) hF),
      Function.iterate_succ_apply']

/-- Every multivariate polynomial evaluation `y ↦ MvPolynomial.eval y f` is `C^∞`. -/
theorem contDiff_eval_mvPolynomial [Fintype ι] (f : MvPolynomial ι ℝ) :
    ContDiff ℝ ⊤ (fun y : ι → ℝ ↦ MvPolynomial.eval y f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const (c := a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hproj : ContDiff ℝ ⊤ (fun y : ι → ℝ ↦ y i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hproj

private lemma differentiable_eval_mvPolynomial_update [DecidableEq ι]
    (f : MvPolynomial ι ℝ) (x : ι → ℝ) (i : ι) :
    Differentiable ℝ (fun t : ℝ ↦ MvPolynomial.eval (Function.update x i t) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hfun : (fun t : ℝ ↦ MvPolynomial.eval (Function.update x i t) (p + q)) =
        fun t ↦ MvPolynomial.eval (Function.update x i t) p +
          MvPolynomial.eval (Function.update x i t) q := funext fun _ ↦ map_add _ _ _
    rw [hfun]; exact hp.add hq
  | mul_X p j hp =>
    have hfun : (fun t : ℝ ↦ MvPolynomial.eval (Function.update x i t) (p * MvPolynomial.X j)) =
        fun t ↦ MvPolynomial.eval (Function.update x i t) p * Function.update x i t j :=
      funext fun _ ↦ by simp
    have hj : Differentiable ℝ (fun t : ℝ ↦ Function.update x i t j) := by
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    rw [hfun]; exact hp.mul hj

private lemma coordPartial_eval_mvPolynomial [DecidableEq ι] (i : ι)
    (f : MvPolynomial ι ℝ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ MvPolynomial.eval y f) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [coordPartial_eq_deriv_update, map_add] at hp hq ⊢
    rw [deriv_fun_add ((differentiable_eval_mvPolynomial_update p x i) (x i))
      ((differentiable_eval_mvPolynomial_update q x i) (x i)), hp, hq]
  | mul_X p j hp =>
    have hdx : DifferentiableAt ℝ (fun t ↦ Function.update x i t j) (x i) := by
      by_cases hj : j = i <;> simp [hj]
    simp only [coordPartial_eq_deriv_update, map_mul, MvPolynomial.eval_X,
      MvPolynomial.pderiv_mul, map_add] at hp ⊢
    rw [deriv_fun_mul ((differentiable_eval_mvPolynomial_update p x i) (x i)) hdx, hp]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]

/-- On multivariate polynomials `f : MvPolynomial ι ℝ`, the analytic multi-index partial
derivative `multiCoordPartial α` coincides with algebraic `MvPolynomial.multiPDeriv α`. -/
theorem multiCoordPartial_eval_mvPolynomial [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ)
    (f : MvPolynomial ι ℝ) (x : ι → ℝ) :
    multiCoordPartial α (fun y ↦ MvPolynomial.eval y f) x =
      MvPolynomial.eval x (MvPolynomial.multiPDeriv α f) := by
  induction α using Finsupp.induction_add_single generalizing f x with
  | h0 => simp [contDiff_eval_mvPolynomial f]
  | hstep β i ih =>
    rw [add_comm β (Finsupp.single i 1), multiCoordPartial_add _ _ (contDiff_eval_mvPolynomial f),
      MvPolynomial.multiPDeriv_add]
    have hf1 : multiCoordPartial β (fun y ↦ MvPolynomial.eval y f) =
        fun y ↦ MvPolynomial.eval y (MvPolynomial.multiPDeriv β f) := funext fun y ↦ ih f y
    rw [hf1, multiCoordPartial_single_one i (contDiff_eval_mvPolynomial _),
      coordPartial_eval_mvPolynomial, MvPolynomial.multiPDeriv_single_one]

private lemma isSymm_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) : S.IsSymm :=
  hS.isHermitian.eq

/-- The centered multivariate Gaussian density `y ↦ φ(y; S)` is `C^∞` on `ι → ℝ`. -/
theorem contDiff_multivariateGaussianPDFReal [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    ContDiff ℝ ⊤ (fun y : ι → ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) := by
  have hfun : (fun y : ι → ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) =
      fun y : ι → ℝ ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪WithLp.toLp 2 y, S⁻¹.toEuclideanLin (WithLp.toLp 2 y)⟫ / 2) := by
    ext y; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp only [sub_zero]
  rw [hfun]
  have htoLp : ContDiff ℝ ⊤ (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := PiLp.contDiff_toLp
  have hlin : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin z) := by
    have heq : (fun z : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin z) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ :=
      funext fun z ↦ (Matrix.toEuclideanCLM_apply S⁻¹ z).symm
    rw [heq]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).contDiff
  exact contDiff_const.mul (ContDiff.exp ((htoLp.inner ℝ (hlin.comp htoLp)).neg.div_const 2))

private lemma inner_toEuclideanLin_eq_eval_quad [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (y : ι → ℝ) :
    ⟪WithLp.toLp 2 y, P.toEuclideanLin (WithLp.toLp 2 y)⟫ =
      MvPolynomial.eval y (∑ j : ι, MvPolynomial.X j * MvPolynomial.precisionLinearForm P j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, map_sum, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_precisionLinearForm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (P.toEuclideanLin (WithLp.toLp 2 y)).ofLp j = ∑ k, P j k * y k := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  rw [hj]; change (∑ k, P j k * y k) * y j = y j * ∑ k, P j k * y k; ring

private lemma coordPartial_multivariateGaussianPDFReal_single [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) (x : ι → ℝ) :
    coordPartial i (fun y ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) x =
      -MvPolynomial.eval x (MvPolynomial.precisionLinearForm S⁻¹ i) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) := by
  have hP : S⁻¹.IsSymm := (isSymm_of_posDef hS).inv
  let Q : MvPolynomial ι ℝ := ∑ j : ι, MvPolynomial.X j * MvPolynomial.precisionLinearForm S⁻¹ j
  have hQ_deriv : MvPolynomial.pderiv i Q = (2 : ℝ) • MvPolynomial.precisionLinearForm S⁻¹ i := by
    rw [map_sum]; simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_precisionLinearForm]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j : ι, MvPolynomial.pderiv i (MvPolynomial.X j) *
        MvPolynomial.precisionLinearForm S⁻¹ j) = MvPolynomial.precisionLinearForm S⁻¹ i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [MvPolynomial.pderiv_X_of_ne hji, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : (∑ j : ι, MvPolynomial.X j * MvPolynomial.C (S⁻¹ j i)) =
        MvPolynomial.precisionLinearForm S⁻¹ i := by
      rw [MvPolynomial.precisionLinearForm_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hP.apply j i, mul_comm]
    rw [h1, h2, two_smul]
  have hderivQ : deriv (fun t : ℝ ↦ -MvPolynomial.eval (Function.update x i t) Q / 2) (x i) =
      -MvPolynomial.eval x (MvPolynomial.precisionLinearForm S⁻¹ i) := by
    rw [← coordPartial_eq_deriv_update i (fun y ↦ -MvPolynomial.eval y Q / 2) x]
    have hfun : (fun y : ι → ℝ ↦ -MvPolynomial.eval y Q / 2) =
        fun y ↦ MvPolynomial.eval y (MvPolynomial.C (-2⁻¹ : ℝ) * Q) := by ext y; simp; ring
    rw [hfun, coordPartial_eval_mvPolynomial, MvPolynomial.pderiv_C_mul, hQ_deriv, map_mul,
      MvPolynomial.eval_C, two_smul, map_add]; ring
  have hdiffQ : DifferentiableAt ℝ (fun t : ℝ ↦ -MvPolynomial.eval (Function.update x i t) Q / 2)
      (x i) :=
    ((((contDiff_eval_mvPolynomial Q).neg.div_const 2).differentiable (by simp)).comp
      (differentiable_update_coord x i)).differentiableAt
  have heq : (fun t : ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 (Function.update x i t))) =
      fun t : ℝ ↦ ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-MvPolynomial.eval (Function.update x i t) Q / 2) := by
    ext t; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp only [sub_zero]
    rw [inner_toEuclideanLin_eq_eval_quad]
  have hexp_d : deriv (fun t : ℝ ↦ Real.exp (-MvPolynomial.eval (Function.update x i t) Q / 2))
      (x i) = Real.exp (-MvPolynomial.eval (Function.update x i (x i)) Q / 2) *
        deriv (fun t : ℝ ↦ -MvPolynomial.eval (Function.update x i t) Q / 2) (x i) :=
    ((Real.hasDerivAt_exp _).comp (x i) hdiffQ.hasDerivAt).deriv
  rw [coordPartial_eq_deriv_update, heq, deriv_const_mul_field, hexp_d, hderivQ,
    Function.update_eq_self, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero]; rw [inner_toEuclideanLin_eq_eval_quad]; ring

private lemma coordPartial_eval_mul_gaussianPDFReal [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) (f : MvPolynomial ι ℝ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ MvPolynomial.eval y f *
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) x =
      (-MvPolynomial.eval x (MvPolynomial.hermiteRaise S⁻¹ i f)) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) := by
  have hdf : DifferentiableAt ℝ (fun t ↦ MvPolynomial.eval (Function.update x i t) f) (x i) :=
    (((contDiff_eval_mvPolynomial f).differentiable (by simp)).comp
      (differentiable_update_coord x i)).differentiableAt
  have hdφ : DifferentiableAt ℝ (fun t ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 (Function.update x i t)))
      (x i) :=
    (((contDiff_multivariateGaussianPDFReal S).differentiable (by simp)).comp
      (differentiable_update_coord x i)).differentiableAt
  rw [coordPartial_eq_deriv_update, deriv_fun_mul hdf hdφ,
    ← coordPartial_eq_deriv_update i (fun y ↦ MvPolynomial.eval y f) x,
    ← coordPartial_eq_deriv_update i (fun y ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) x,
    coordPartial_eval_mvPolynomial, coordPartial_multivariateGaussianPDFReal_single hS,
    Function.update_eq_self, MvPolynomial.hermiteRaise_apply, map_sub, map_mul]
  ring

/-- **Analytic multivariate Rodrigues formula**: for a symmetric positive-definite covariance
matrix `S` and multi-index `α`,
`∂^α φ(x; S) = (-1)^|α| H_α(x; S⁻¹) φ(x; S)`. -/
theorem multiCoordPartial_multivariateGaussianPDFReal [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : ι →₀ ℕ) (x : ι → ℝ) :
    multiCoordPartial α (fun y ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) x =
      (-1 : ℝ) ^ α.degree * MvPolynomial.eval x (MvPolynomial.correlatedHermite S⁻¹ α) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) := by
  have hP : S⁻¹.IsSymm := (isSymm_of_posDef hS).inv
  have hφ := contDiff_multivariateGaussianPDFReal S
  induction α using Finsupp.induction_add_single generalizing x with
  | h0 => simp [hφ, MvPolynomial.correlatedHermite_zero hP]
  | hstep β i ih =>
    rw [add_comm β (Finsupp.single i 1), multiCoordPartial_add _ _ hφ]
    have hfun : multiCoordPartial β (fun y ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) =
        fun y ↦ (-1 : ℝ) ^ β.degree *
          (MvPolynomial.eval y (MvPolynomial.correlatedHermite S⁻¹ β) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) := by
      ext y; rw [ih y, mul_assoc]
    rw [hfun, multiCoordPartial_single_one i
      (contDiff_const.mul ((contDiff_eval_mvPolynomial _).mul hφ))]
    have hcp_smul : coordPartial i (fun y ↦ (-1 : ℝ) ^ β.degree *
        (MvPolynomial.eval y (MvPolynomial.correlatedHermite S⁻¹ β) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y))) x =
        (-1 : ℝ) ^ β.degree * coordPartial i (fun y ↦
          MvPolynomial.eval y (MvPolynomial.correlatedHermite S⁻¹ β) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) x := by
      rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, deriv_const_mul_field]
    have hraise : MvPolynomial.hermiteRaise S⁻¹ i (MvPolynomial.correlatedHermite S⁻¹ β) =
        MvPolynomial.correlatedHermite S⁻¹ (Finsupp.single i 1 + β) := by
      rw [add_comm, MvPolynomial.correlatedHermite_add_single hP, MvPolynomial.hermiteRaise_apply]
    rw [hcp_smul, coordPartial_eval_mul_gaussianPDFReal hS, hraise,
      map_add, Finsupp.degree_single, add_comm 1 β.degree, pow_succ]
    ring

/-- Inverse Rodrigues formula expressing `H_α(x; S⁻¹)` as
`(-1)^|α| φ(x; S)⁻¹ ∂^α φ(x; S)`. -/
theorem eval_correlatedHermite_eq_rodrigues [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : ι →₀ ℕ) (x : ι → ℝ) :
    MvPolynomial.eval x (MvPolynomial.correlatedHermite S⁻¹ α) =
      (-1 : ℝ) ^ α.degree *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x))⁻¹ *
        multiCoordPartial α (fun y ↦
          TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)) x := by
  have hpos : TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) ≠ 0 :=
    (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos 0 (WithLp.toLp 2 x)).ne'
  have hsign : (-1 : ℝ) ^ α.degree * (-1 : ℝ) ^ α.degree = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [multiCoordPartial_multivariateGaussianPDFReal hS α x]
  calc MvPolynomial.eval x (MvPolynomial.correlatedHermite S⁻¹ α)
      = ((-1 : ℝ) ^ α.degree * (-1 : ℝ) ^ α.degree) *
          MvPolynomial.eval x (MvPolynomial.correlatedHermite S⁻¹ α) *
          ((TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x))⁻¹ *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x)) := by
          rw [hsign, inv_mul_cancel₀ hpos, one_mul, mul_one]
    _ = _ := by ring

end MultiCoordPartialAndRodrigues

/-! ### Part 2: Polynomial Integrability & Multivariate Correlated Gaussian IBP -/

section PolynomialIntegrabilityAndIBP

variable {ι : Type*} [Fintype ι]

/-- Every multivariate polynomial belongs to `L^p(multivariateGaussian m S)` for every `p ≠ ⊤`
(for arbitrary mean `m` and covariance matrix `S`, without requiring `S` to be positive definite).
-/
theorem memLp_eval_mvPolynomial_multivariateGaussian [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (f : MvPolynomial ι ℝ)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp f) p
      (multivariateGaussian m S) := by
  induction f using MvPolynomial.induction_on generalizing p with
  | C a =>
    simpa only [MvPolynomial.eval_C] using memLp_const a
  | add g h hg hh =>
    simpa only [map_add, Pi.add_def] using (hg hp).add (hh hp)
  | mul_X g i hg =>
    by_cases hp0 : p = 0
    · subst hp0
      exact memLp_zero_iff_aestronglyMeasurable.mpr
        ((contDiff_eval_mvPolynomial (g * MvPolynomial.X i)).continuous.comp
          (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))).aestronglyMeasurable
    · have h2p : 2 * p ≠ ⊤ := ENNReal.mul_ne_top (by simp) hp
      have : ENNReal.HolderTriple (2 * p) (2 * p) p := by
        refine ⟨?_⟩
        rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      have hcoord : MemLp (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) (2 * p)
          (multivariateGaussian m S) :=
        IsGaussian.memLp_dual (multivariateGaussian m S) (EuclideanSpace.proj i) (2 * p) h2p
      simpa only [map_mul, MvPolynomial.eval_X] using (hg h2p).fun_mul hcoord

/-- Every multivariate polynomial is integrable under any multivariate Gaussian measure
`multivariateGaussian m S` (without requiring `S` to be positive definite). -/
theorem integrable_eval_mvPolynomial_multivariateGaussian [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (f : MvPolynomial ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp f)
      (multivariateGaussian m S) :=
  memLp_one_iff_integrable.mp
    (memLp_eval_mvPolynomial_multivariateGaussian m S f (p := 1) ENNReal.one_ne_top)

private lemma integrable_eval_mvPolynomial_gaussianRefMeasure_one (f : MvPolynomial ι ℝ) :
    Integrable (fun z : ι → ℝ ↦ MvPolynomial.eval z f) (gaussianRefMeasure ι 1) := by
  classical
  have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (gaussianRefMeasure ι 1) (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) :=
    { measurable := (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
      map_eq := by
        rw [gaussianRefMeasure_def, map_pi_eq_stdGaussian, multivariateGaussian_zero_one] }
  have hint := integrable_eval_mvPolynomial_multivariateGaussian 0 (1 : Matrix ι ι ℝ) f
  simpa only [Function.comp_def, WithLp.ofLp_toLp] using
    hmp.integrable_comp_of_integrable hint

private lemma inv_mul_sqrt_eq_one [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet : (CFC.sqrt S).det ≠ 0 := by
    intro h0; have hpos := hS.det_pos; rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact Matrix.nonsing_inv_mul (CFC.sqrt S) (isUnit_iff_ne_zero.mpr hdet)

private lemma inv_mul_sqrt_eq_inv_sqrt [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    S⁻¹ * CFC.sqrt S = (CFC.sqrt S)⁻¹ := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  calc S⁻¹ * CFC.sqrt S = (CFC.sqrt S * CFC.sqrt S)⁻¹ * CFC.sqrt S := by rw [hsq]
    _ = (CFC.sqrt S)⁻¹ * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) := by
        rw [Matrix.mul_inv_rev, Matrix.mul_assoc]
    _ = (CFC.sqrt S)⁻¹ := by rw [inv_mul_sqrt_eq_one hS, Matrix.mul_one]

private lemma integral_multivariateGaussian_zero_eq_gaussianRefMeasure_one [DecidableEq ι]
    (S : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) :
    ∫ x, MvPolynomial.eval x.ofLp p ∂(multivariateGaussian 0 S) =
      ∫ z, MvPolynomial.eval (CFC.sqrt S *ᵥ z) p ∂(gaussianRefMeasure ι 1) := by
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp p)
      ((stdGaussian (EuclideanSpace ℝ ι)).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S))) :=
    ((contDiff_eval_mvPolynomial p).continuous.comp
      (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦
        MvPolynomial.eval ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) x).ofLp p)
      (Measure.map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) (gaussianRefMeasure ι 1)) :=
    ((contDiff_eval_mvPolynomial p).continuous.comp
      ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous)).aestronglyMeasurable
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    integral_map (by fun_prop) hm, ← map_pi_eq_stdGaussian, ← gaussianRefMeasure_def,
    integral_map (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable hm2]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hof : (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 z)).ofLp =
      CFC.sqrt S *ᵥ z := by
    ext i; simp [mulVec, dotProduct]
  rw [hof]

/-- **One-step multivariate Stein identity** for centered nondegenerate multivariate Gaussians:
`∫ L_i(S⁻¹)(x) f(x) dN(0, S) = ∫ ∂_i f(x) dN(0, S)`. -/
theorem integral_eval_precisionLinearForm_mul_multivariateGaussian [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) (f : MvPolynomial ι ℝ) :
    ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.precisionLinearForm S⁻¹ i * f)
        ∂(multivariateGaussian 0 S) =
      ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i f) ∂(multivariateGaussian 0 S) := by
  let A : Matrix ι ι ℝ := CFC.sqrt S
  have hA_symm : A.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  let subst : ι → MvPolynomial ι ℝ := fun j ↦ ∑ k : ι, MvPolynomial.C (A j k) * MvPolynomial.X k
  let g : MvPolynomial ι ℝ := MvPolynomial.aeval subst f
  have haeval_eval : ∀ (q : MvPolynomial ι ℝ) (z : ι → ℝ),
      MvPolynomial.eval z (MvPolynomial.aeval subst q) = MvPolynomial.eval (A *ᵥ z) q := by
    intro q z
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p j hp => simp [subst, mulVec, dotProduct, hp]
  have hpderiv_g : ∀ (k : ι) (z : ι → ℝ),
      MvPolynomial.eval z (MvPolynomial.pderiv k g) =
        ∑ j : ι, A k j * MvPolynomial.eval (A *ᵥ z) (MvPolynomial.pderiv j f) := fun k z ↦ by
    change MvPolynomial.eval z (MvPolynomial.pderiv k (MvPolynomial.aeval subst f)) = _
    rw [MvPolynomial.pderiv_aeval, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hps : MvPolynomial.pderiv k (subst j) = MvPolynomial.C (A j k) := by
      simp only [subst, map_sum, MvPolynomial.pderiv_C_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; rw [MvPolynomial.pderiv_X_of_ne hlk, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [map_mul, hps, MvPolynomial.eval_C, hA_symm.apply j k, mul_comm, haeval_eval]
  have hL_eval : ∀ z : ι → ℝ,
      MvPolynomial.eval (A *ᵥ z) (MvPolynomial.precisionLinearForm S⁻¹ i) =
        ∑ k : ι, A⁻¹ i k * z k := fun z ↦ by
    rw [MvPolynomial.eval_precisionLinearForm]
    change (S⁻¹ *ᵥ (A *ᵥ z)) i = (A⁻¹ *ᵥ z) i
    rw [Matrix.mulVec_mulVec, inv_mul_sqrt_eq_inv_sqrt hS]
  have hxk_g_int : ∀ k : ι,
      Integrable (fun z : ι → ℝ ↦ z k * MvPolynomial.eval z g) (gaussianRefMeasure ι 1) :=
    fun k ↦ by
      have h := integrable_eval_mvPolynomial_gaussianRefMeasure_one (MvPolynomial.X k * g)
      have hfun : (fun z : ι → ℝ ↦ MvPolynomial.eval z (MvPolynomial.X k * g)) =
          fun z ↦ z k * MvPolynomial.eval z g := funext fun z ↦ by simp
      rwa [hfun] at h
  have hstein : ∀ k : ι,
      ∫ z, z k * MvPolynomial.eval z g ∂(gaussianRefMeasure ι 1) =
        ∫ z, MvPolynomial.eval z (MvPolynomial.pderiv k g) ∂(gaussianRefMeasure ι 1) := fun k ↦ by
    have hcp : coordPartial k (fun z ↦ MvPolynomial.eval z g) =
        fun z ↦ MvPolynomial.eval z (MvPolynomial.pderiv k g) :=
      funext fun z ↦ coordPartial_eval_mvPolynomial k g z
    simpa only [NNReal.coe_one, one_mul, hcp] using
      integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure k 1
        (fun z ↦ differentiable_eval_mvPolynomial_update g z k)
        (hcp ▸ integrable_eval_mvPolynomial_gaussianRefMeasure_one _) (hxk_g_int k)
  rw [integral_multivariateGaussian_zero_eq_gaussianRefMeasure_one S,
    integral_multivariateGaussian_zero_eq_gaussianRefMeasure_one S]
  have hlhs : (fun z : ι → ℝ ↦
      MvPolynomial.eval (A *ᵥ z) (MvPolynomial.precisionLinearForm S⁻¹ i * f)) =
      fun z ↦ ∑ k : ι, A⁻¹ i k * (z k * MvPolynomial.eval z g) := by
    ext z; rw [map_mul, hL_eval z, ← haeval_eval f z, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, integral_finsetSum Finset.univ (fun k _ ↦ (hxk_g_int k).const_mul (A⁻¹ i k))]
  simp_rw [integral_const_mul, hstein, hpderiv_g]
  have hint_df : ∀ j : ι,
      Integrable (fun z : ι → ℝ ↦ MvPolynomial.eval (A *ᵥ z) (MvPolynomial.pderiv j f))
        (gaussianRefMeasure ι 1) := fun j ↦ by
    simpa only [haeval_eval] using integrable_eval_mvPolynomial_gaussianRefMeasure_one
      (MvPolynomial.aeval subst (MvPolynomial.pderiv j f))
  have hinner : ∀ k : ι,
      ∫ z, ∑ j : ι, A k j * MvPolynomial.eval (A *ᵥ z) (MvPolynomial.pderiv j f)
          ∂(gaussianRefMeasure ι 1) =
        ∑ j : ι, A k j * ∫ z, MvPolynomial.eval (A *ᵥ z) (MvPolynomial.pderiv j f)
            ∂(gaussianRefMeasure ι 1) := fun k ↦ by
    rw [integral_finsetSum Finset.univ (fun j _ ↦ (hint_df j).const_mul (A k j))]
    simp_rw [integral_const_mul]
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcollapse : ∀ j : ι,
      (∑ k : ι, A⁻¹ i k * (A k j *
        ∫ z, MvPolynomial.eval (A *ᵥ z) (MvPolynomial.pderiv j f) ∂(gaussianRefMeasure ι 1))) =
      (if i = j then 1 else 0) *
        ∫ z, MvPolynomial.eval (A *ᵥ z) (MvPolynomial.pderiv j f) ∂(gaussianRefMeasure ι 1) := by
    intro j
    have hmul_sum : (∑ k : ι, A⁻¹ i k * (A k j *
        ∫ z, MvPolynomial.eval (A *ᵥ z) (MvPolynomial.pderiv j f) ∂(gaussianRefMeasure ι 1))) =
        (∑ k : ι, A⁻¹ i k * A k j) *
          ∫ z, MvPolynomial.eval (A *ᵥ z) (MvPolynomial.pderiv j f) ∂(gaussianRefMeasure ι 1) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 : ∑ k : ι, A⁻¹ i k * A k j = (1 : Matrix ι ι ℝ) i j := by
      change (A⁻¹ * A) i j = _; rw [inv_mul_sqrt_eq_one hS]
    rw [hmul_sum, h1, Matrix.one_apply]
  simp_rw [hcollapse]
  rw [Finset.sum_eq_single i]
  · simp [A]
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Multi-index Gaussian integration by parts** for correlated multivariate Hermite polynomials:
`∫ H_α(x; S⁻¹) f(x) dN(0, S) = ∫ ∂^α f(x) dN(0, S)`. -/
theorem integral_eval_correlatedHermite_mul_multivariateGaussian [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : ι →₀ ℕ) (f : MvPolynomial ι ℝ) :
    ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ α * f)
        ∂(multivariateGaussian 0 S) =
      ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.multiPDeriv α f)
        ∂(multivariateGaussian 0 S) := by
  have hP : S⁻¹.IsSymm := (isSymm_of_posDef hS).inv
  induction α using Finsupp.induction_add_single generalizing f with
  | h0 => simp [MvPolynomial.correlatedHermite_zero hP]
  | hstep β i ih =>
    rw [MvPolynomial.correlatedHermite_add_single hP, sub_mul, mul_assoc]
    have hsub : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp
        (MvPolynomial.precisionLinearForm S⁻¹ i * (MvPolynomial.correlatedHermite S⁻¹ β * f) -
          MvPolynomial.pderiv i (MvPolynomial.correlatedHermite S⁻¹ β) * f)) =
        fun x ↦ MvPolynomial.eval x.ofLp
          (MvPolynomial.precisionLinearForm S⁻¹ i * (MvPolynomial.correlatedHermite S⁻¹ β * f)) -
          MvPolynomial.eval x.ofLp
            (MvPolynomial.pderiv i (MvPolynomial.correlatedHermite S⁻¹ β) * f) :=
      funext fun _ ↦ map_sub _ _ _
    rw [hsub, integral_sub (integrable_eval_mvPolynomial_multivariateGaussian 0 S _)
        (integrable_eval_mvPolynomial_multivariateGaussian 0 S _),
      integral_eval_precisionLinearForm_mul_multivariateGaussian hS i _, MvPolynomial.pderiv_mul]
    have hadd : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp
        (MvPolynomial.pderiv i (MvPolynomial.correlatedHermite S⁻¹ β) * f +
          MvPolynomial.correlatedHermite S⁻¹ β * MvPolynomial.pderiv i f)) =
        fun x ↦ MvPolynomial.eval x.ofLp
            (MvPolynomial.pderiv i (MvPolynomial.correlatedHermite S⁻¹ β) * f) +
          MvPolynomial.eval x.ofLp
            (MvPolynomial.correlatedHermite S⁻¹ β * MvPolynomial.pderiv i f) :=
      funext fun _ ↦ map_add _ _ _
    rw [hadd, integral_add (integrable_eval_mvPolynomial_multivariateGaussian 0 S _)
        (integrable_eval_mvPolynomial_multivariateGaussian 0 S _),
      add_sub_cancel_left, ih (MvPolynomial.pderiv i f),
      MvPolynomial.multiPDeriv_add, MvPolynomial.multiPDeriv_single_one]

/-- Derivative-product Gaussian duality:
`E[H_α(ξ) ∂^β H_γ(ξ)] = E[∂^{α + β} H_γ(ξ)]`. -/
theorem integral_eval_correlatedHermite_mul_multiPDeriv [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (α β γ : ι →₀ ℕ) :
    ∫ x, MvPolynomial.eval x.ofLp
        (MvPolynomial.correlatedHermite S⁻¹ α *
          MvPolynomial.multiPDeriv β (MvPolynomial.correlatedHermite S⁻¹ γ))
        ∂(multivariateGaussian 0 S) =
      ∫ x, MvPolynomial.eval x.ofLp
        (MvPolynomial.multiPDeriv (α + β) (MvPolynomial.correlatedHermite S⁻¹ γ))
        ∂(multivariateGaussian 0 S) := by
  rw [integral_eval_correlatedHermite_mul_multivariateGaussian hS, MvPolynomial.multiPDeriv_add]

end PolynomialIntegrabilityAndIBP

end ProbabilityTheory
