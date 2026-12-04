module

public import PaperLib.Probability.Moments.PolynomialChaos.Completeness
public import PaperLib.Probability.Moments.PolynomialChaos.MultiIndex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

import PaperLib.Probability.Gaussian.KibbleSlepian.HermiteIdentities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval

/-!
# Product Heterogeneous Gaussian Hermite Basis and Polynomial Chaos Subspaces

Generalizes `TauCeti.gaussianHermitePiBasis` from the standard product Gaussian measure
`Measure.pi (fun _ ↦ gaussianReal 0 1)` to heterogeneous-mean, positive-variance product Gaussian
measures
`PaperLib.ProbabilityTheory.piGaussianReal μ v := Measure.pi (fun i ↦ gaussianReal (μ i) (v i))`
with `∀ i, 0 < v i`:

1. **Product heterogeneous Gaussian measure and exponential moment**:
   `PaperLib.ProbabilityTheory.piGaussianReal`, its probability-measure instance
   `PaperLib.ProbabilityTheory.isProbabilityMeasure_piGaussianReal`, and exponential integrability
   `PaperLib.ProbabilityTheory.exists_integrable_exp_piGaussianReal`, enabling direct use of
   `PaperLib.MeasureTheory.totalDegSubspaceLp`.
2. **Coordinatewise standardization equivalence**:
   `PaperLib.ProbabilityTheory.standardizePiEquiv`, mapping `x i` to `(x i - μ i) / √(v i)`,
   together with `PaperLib.ProbabilityTheory.measurePreserving_standardizePiEquiv`.
3. **Hilbert basis, orthogonality, Parseval, and $L^2$ expansion**:
   `PaperLib.ProbabilityTheory.piGaussianL2Equiv`,
   `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`, pointwise a.e. normalized Hermite
   product formula `coeFn_scaledGaussianHermitePiBasis`, integral representation
   `scaledGaussianHermitePiBasis_repr_apply`, explicit orthogonality
   (`integral_prod_scaledHermite_mul_piGaussianReal` and its normalized companion), Parseval
   (`tsum_norm_sq_scaledGaussianHermitePiBasis`), and `L^2` expansion
   (`hasSum_scaledGaussianHermitePiBasis_expansion`).
4. **Scaled multivariate Hermite polynomials and total-degree polynomial chaos span**:
   `PaperLib.ProbabilityTheory.scaledMvHermite`, total-degree multi-index finset
   `PaperLib.ProbabilityTheory.totalDegMultiIndexFinset`, constructive span equality
   `PaperLib.ProbabilityTheory.totalDegSubmodule_eq_span_scaledMvHermite`, $L^2$ subspace span
   equality `PaperLib.ProbabilityTheory.totalDegSubspaceLp_eq_span_scaledGaussianHermitePiBasis`,
   and the Parseval norm formula
   `PaperLib.ProbabilityTheory.norm_sq_starProjection_totalDegSubspaceLp`.

All declarations are proved using only standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.piGaussianReal`: product Gaussian measure on `ι → ℝ` with coordinate
  means `μ` and variances `v`.
* `PaperLib.ProbabilityTheory.standardizePiEquiv`: coordinatewise affine standardization
  equivalence `(ι → ℝ) ≃ᵐ (ι → ℝ)`.
* `PaperLib.ProbabilityTheory.piGaussianL2Equiv`: linear isometric equivalence between standard
  and heterogeneous product Gaussian `L²` spaces.
* `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`: scaled multi-index Hermite Hilbert
  basis of `Lp 𝕜 2 (piGaussianReal μ v)`.
* `PaperLib.ProbabilityTheory.scaledMvHermite`: scaled multivariate probabilists' Hermite
  polynomials in `MvPolynomial ι ℝ`.
* `PaperLib.ProbabilityTheory.totalDegMultiIndexFinset`: finite set of multi-indices `a : ι → ℕ`
  with `∑ i, a i ≤ D`.

## Main results

* `PaperLib.ProbabilityTheory.piGaussianReal_def`,
  `PaperLib.ProbabilityTheory.piGaussianReal_apply`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_piGaussianReal`,
  `PaperLib.ProbabilityTheory.exists_integrable_exp_piGaussianReal`.
* `PaperLib.ProbabilityTheory.standardizePiEquiv_def`,
  `PaperLib.ProbabilityTheory.standardizePiEquiv_symm_def`,
  `PaperLib.ProbabilityTheory.standardizePiEquiv_apply`,
  `PaperLib.ProbabilityTheory.standardizePiEquiv_symm_apply`,
  `PaperLib.ProbabilityTheory.measurePreserving_standardizePiEquiv`.
* `PaperLib.ProbabilityTheory.piGaussianL2Equiv_def`,
  `PaperLib.ProbabilityTheory.piGaussianL2Equiv_apply`,
  `PaperLib.ProbabilityTheory.piGaussianL2Equiv_symm_apply`.
* `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis_def`,
  `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis_apply`,
  `PaperLib.ProbabilityTheory.coeFn_scaledGaussianHermitePiBasis`,
  `PaperLib.ProbabilityTheory.orthonormal_scaledGaussianHermitePiBasis`,
  `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis_repr_apply`,
  `PaperLib.ProbabilityTheory.integral_prod_scaledHermite_mul_piGaussianReal`,
  `PaperLib.ProbabilityTheory.integral_prod_scaledHermite_div_sqrt_factorial_mul_piGaussianReal`,
  `PaperLib.ProbabilityTheory.tsum_norm_sq_scaledGaussianHermitePiBasis`,
  `PaperLib.ProbabilityTheory.hasSum_scaledGaussianHermitePiBasis_expansion`.
* `PaperLib.ProbabilityTheory.scaledMvHermite_def`,
  `PaperLib.ProbabilityTheory.eval_scaledMvHermite`,
  `PaperLib.ProbabilityTheory.totalDegree_scaledMvHermite_le`,
  `PaperLib.ProbabilityTheory.totalDegMultiIndexFinset_def`,
  `PaperLib.ProbabilityTheory.mem_totalDegMultiIndexFinset_iff`,
  `PaperLib.ProbabilityTheory.totalDegSubmodule_eq_span_scaledMvHermite`,
  `PaperLib.ProbabilityTheory.mvPolynomialEvalLp_scaledMvHermite`,
  `PaperLib.ProbabilityTheory.totalDegSubspaceLp_eq_span_scaledGaussianHermitePiBasis`,
  `PaperLib.ProbabilityTheory.starProjection_totalDegSubspaceLp_eq_sum`,
  `PaperLib.ProbabilityTheory.norm_sq_starProjection_totalDegSubspaceLp`.

## References

* R. H. Cameron and W. T. Martin, *The orthogonal development of non-linear functionals in series
  of Fourier–Hermite functionals*, Ann. of Math. 48(2) (1947), 385–392, doi:10.2307/1969178.
* S. Janson, *Gaussian Hilbert Spaces*, Cambridge Tracts in Mathematics 129, Cambridge University
  Press (1997), doi:10.1017/cbo9780511526169.
* D. Xiu and G. E. Karniadakis, *The Wiener–Askey polynomial chaos for stochastic differential
  equations*, SIAM J. Sci. Comput. 24(2) (2002), 619–644, doi:10.1137/s1064827501387826.
* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer (2006),
  doi:10.1007/3-540-28329-3.
* G. Peccati and M. S. Taqqu, *Wiener Chaos: Moments, Cumulants and Diagrams*, Springer (2011),
  doi:10.1007/978-88-470-1679-8.
-/

public section

open MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal Nat NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Product heterogeneous Gaussian measure and exponential moment -/

section MeasureAndExpMoment

/-- Product Gaussian measure on `ι → ℝ` with coordinate means `μ : ι → ℝ` and
coordinate variances `v : ι → ℝ≥0`. -/
noncomputable def piGaussianReal {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) :
    Measure (ι → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (μ i) (v i)

/-- Definitional formula for `PaperLib.ProbabilityTheory.piGaussianReal`. -/
theorem piGaussianReal_def {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) :
    piGaussianReal μ v = Measure.pi fun i ↦ gaussianReal (μ i) (v i) := by
  rw [piGaussianReal]

/-- Evaluation formula for `PaperLib.ProbabilityTheory.piGaussianReal` on sets. -/
@[simp, grind =]
theorem piGaussianReal_apply {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0)
    (s : Set (ι → ℝ)) :
    piGaussianReal μ v s = (Measure.pi fun i ↦ gaussianReal (μ i) (v i)) s := by
  rw [piGaussianReal_def]

/-- `PaperLib.ProbabilityTheory.piGaussianReal μ v` is a probability measure. -/
instance isProbabilityMeasure_piGaussianReal {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) :
    IsProbabilityMeasure (piGaussianReal μ v) := by
  rw [piGaussianReal_def]
  infer_instance

/-- Every finite product Gaussian measure admits an integrable exponential moment
`∫ exp (α * ‖x‖) < ∞` for some `α > 0`. -/
theorem exists_integrable_exp_piGaussianReal {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) :
    ∃ α : ℝ, 0 < α ∧
      Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) (piGaussianReal μ v) := by
  have hcoord : ∀ i : ι,
      Integrable (fun y : ℝ ↦ Real.exp (1 * |y|)) (gaussianReal (μ i) (v i)) :=
    fun i ↦ integrable_exp_mul_abs (X := fun y : ℝ ↦ y) (t := 1)
      (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1))
  have hprod :
      Integrable (fun x : ι → ℝ ↦ ∏ i, Real.exp (1 * |x i|)) (piGaussianReal μ v) := by
    rw [piGaussianReal_def]
    exact Integrable.fintype_prod hcoord
  refine ⟨1, one_pos, hprod.mono' ?_ (ae_of_all _ fun x ↦ ?_)⟩
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  · have hnorm : ‖x‖ ≤ ∑ i : ι, |x i| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))).mpr ?_
      intro i
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (1 * ‖x‖)
        ≤ Real.exp (∑ i : ι, 1 * |x i|) := by
          refine Real.exp_le_exp.mpr ?_
          simpa only [one_mul] using hnorm
      _ = ∏ i : ι, Real.exp (1 * |x i|) := Real.exp_sum Finset.univ fun i ↦ 1 * |x i|

end MeasureAndExpMoment

/-! ### 2. Coordinatewise standardization measurable equivalence -/

section StandardizationEquiv

/-- Coordinatewise affine standardization `x i ↦ (x i - μ i) / √(v i)` as a measurable
equivalence `(ι → ℝ) ≃ᵐ (ι → ℝ)` when `∀ i, 0 < v i`. -/
noncomputable def standardizePiEquiv {ι : Type*} (μ : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, 0 < v i) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun x i := (x i - μ i) / Real.sqrt (v i : ℝ)
  invFun z i := μ i + Real.sqrt (v i : ℝ) * z i
  left_inv x := by
    ext i
    have hsqrt : Real.sqrt (v i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hv i)).ne'
    field_simp [hsqrt]
    ring
  right_inv z := by
    ext i
    have hsqrt : Real.sqrt (v i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hv i)).ne'
    field_simp [hsqrt]
    ring
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    change Measurable fun x : ι → ℝ ↦ (x i - μ i) / Real.sqrt (v i : ℝ)
    exact ((measurable_pi_apply (X := fun _ ↦ ℝ) i).sub_const (μ i)).div_const _
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    change Measurable fun z : ι → ℝ ↦ μ i + Real.sqrt (v i : ℝ) * z i
    exact measurable_const.add (measurable_const.mul (measurable_pi_apply (X := fun _ ↦ ℝ) i))

/-- Definitional formula for `PaperLib.ProbabilityTheory.standardizePiEquiv`. -/
theorem standardizePiEquiv_def {ι : Type*} (μ : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, 0 < v i) :
    (standardizePiEquiv μ v hv : (ι → ℝ) → (ι → ℝ)) =
      fun x i ↦ (x i - μ i) / Real.sqrt (v i : ℝ) := by
  rw [standardizePiEquiv]
  rfl

/-- Inverse definitional formula for `PaperLib.ProbabilityTheory.standardizePiEquiv`. -/
theorem standardizePiEquiv_symm_def {ι : Type*} (μ : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, 0 < v i) :
    ((standardizePiEquiv μ v hv).symm : (ι → ℝ) → (ι → ℝ)) =
      fun z i ↦ μ i + Real.sqrt (v i : ℝ) * z i := by
  rw [standardizePiEquiv]
  rfl

/-- Forward coordinate evaluation of `PaperLib.ProbabilityTheory.standardizePiEquiv`. -/
@[simp, grind =]
theorem standardizePiEquiv_apply {ι : Type*} (μ : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, 0 < v i) (x : ι → ℝ) (i : ι) :
    standardizePiEquiv μ v hv x i = (x i - μ i) / Real.sqrt (v i : ℝ) := by
  rw [standardizePiEquiv_def]

/-- Inverse coordinate evaluation of `PaperLib.ProbabilityTheory.standardizePiEquiv`. -/
@[simp, grind =]
theorem standardizePiEquiv_symm_apply {ι : Type*} (μ : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, 0 < v i) (z : ι → ℝ) (i : ι) :
    (standardizePiEquiv μ v hv).symm z i = μ i + Real.sqrt (v i : ℝ) * z i := by
  rw [standardizePiEquiv_symm_def]

/-- `PaperLib.ProbabilityTheory.standardizePiEquiv μ v hv` is measure-preserving from
`piGaussianReal μ v` to the standard product Gaussian measure. -/
theorem measurePreserving_standardizePiEquiv {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    MeasurePreserving (standardizePiEquiv μ v hv) (piGaussianReal μ v)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine ⟨(standardizePiEquiv μ v hv).measurable, ?_⟩
  let f : ι → ℝ → ℝ := fun i y ↦ (y - μ i) / Real.sqrt (v i : ℝ)
  have hcoord : ∀ i : ι, (gaussianReal (μ i) (v i)).map (f i) = gaussianReal 0 1 := by
    intro i
    have hcomp : f i = (fun y ↦ y / Real.sqrt (v i : ℝ)) ∘ (fun y ↦ y - μ i) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
      sub_self, gaussianReal_map_div_const, zero_div]
    have hvar : v i / NNReal.mk ((Real.sqrt (v i : ℝ)) ^ 2) (sq_nonneg _) = 1 := by
      have hsq : NNReal.mk ((Real.sqrt (v i : ℝ)) ^ 2) (sq_nonneg _) = v i := by
        ext
        exact Real.sq_sqrt (v i).coe_nonneg
      rw [hsq, div_self (hv i).ne']
    rw [hvar]
  have hsf : ∀ i : ι, SigmaFinite ((gaussianReal (μ i) (v i)).map (f i)) := fun i ↦ by
    rw [hcoord i]
    infer_instance
  have hm : ∀ i : ι, AEMeasurable (f i) (gaussianReal (μ i) (v i)) := fun i ↦ by
    dsimp only [f]
    fun_prop
  have hfun : ⇑(standardizePiEquiv μ v hv) = fun x i ↦ f i (x i) := by
    ext x i
    simp [f]
  rw [piGaussianReal_def, hfun, Measure.pi_map_pi hm]
  congr 1
  ext1 i
  exact hcoord i

end StandardizationEquiv

/-! ### 3. Hilbert basis, orthogonality, Parseval, and expansion on `L²(piGaussianReal μ v)` -/

section HilbertBasisAndParseval

/-- Linear isometric equivalence between `Lp 𝕜 2 (Measure.pi fun _ ↦ gaussianReal 0 1)` and
`Lp 𝕜 2 (piGaussianReal μ v)` induced by `PaperLib.ProbabilityTheory.standardizePiEquiv`. -/
noncomputable def piGaussianL2Equiv (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    Lp 𝕜 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≃ₗᵢ[𝕜] Lp 𝕜 2 (piGaussianReal μ v) :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜
    (measurePreserving_standardizePiEquiv μ v hv)
    (measurePreserving_standardizePiEquiv μ v hv).symm
    (Filter.Eventually.of_forall (standardizePiEquiv μ v hv).apply_symm_apply)

/-- Definitional formula for `PaperLib.ProbabilityTheory.piGaussianL2Equiv`. -/
theorem piGaussianL2Equiv_def (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    piGaussianL2Equiv 𝕜 μ v hv =
      Lp.compMeasurePreservingₗᵢEquiv 𝕜
        (measurePreserving_standardizePiEquiv μ v hv)
        (measurePreserving_standardizePiEquiv μ v hv).symm
        (Filter.Eventually.of_forall (standardizePiEquiv μ v hv).apply_symm_apply) := by
  rw [piGaussianL2Equiv]

/-- Forward application formula for `PaperLib.ProbabilityTheory.piGaussianL2Equiv`. -/
@[simp, grind =]
theorem piGaussianL2Equiv_apply (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (g : Lp 𝕜 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    piGaussianL2Equiv 𝕜 μ v hv g =
      Lp.compMeasurePreserving (standardizePiEquiv μ v hv)
        (measurePreserving_standardizePiEquiv μ v hv) g := by
  rw [piGaussianL2Equiv_def]
  exact Lp.compMeasurePreservingₗᵢEquiv_apply 𝕜
    (measurePreserving_standardizePiEquiv μ v hv)
    (measurePreserving_standardizePiEquiv μ v hv).symm
    (Filter.Eventually.of_forall (standardizePiEquiv μ v hv).apply_symm_apply) g

/-- Inverse application formula for `PaperLib.ProbabilityTheory.piGaussianL2Equiv`. -/
@[simp, grind =]
theorem piGaussianL2Equiv_symm_apply (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (f : Lp 𝕜 2 (piGaussianReal μ v)) :
    (piGaussianL2Equiv 𝕜 μ v hv).symm f =
      Lp.compMeasurePreserving (standardizePiEquiv μ v hv).symm
        (measurePreserving_standardizePiEquiv μ v hv).symm f := by
  rw [piGaussianL2Equiv_def]
  exact Lp.compMeasurePreservingₗᵢEquiv_symm_apply 𝕜
    (measurePreserving_standardizePiEquiv μ v hv)
    (measurePreserving_standardizePiEquiv μ v hv).symm
    (Filter.Eventually.of_forall (standardizePiEquiv μ v hv).apply_symm_apply) f

/-- Scaled multi-index Hermite Hilbert basis of `Lp 𝕜 2 (piGaussianReal μ v)`. -/
noncomputable def scaledGaussianHermitePiBasis (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    HilbertBasis (ι → ℕ) 𝕜 (Lp 𝕜 2 (piGaussianReal μ v)) :=
  (TauCeti.gaussianHermitePiBasis 𝕜 ι).mapₗᵢ (piGaussianL2Equiv 𝕜 μ v hv)

/-- Definitional formula for `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`. -/
theorem scaledGaussianHermitePiBasis_def (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    scaledGaussianHermitePiBasis 𝕜 μ v hv =
      (TauCeti.gaussianHermitePiBasis 𝕜 ι).mapₗᵢ (piGaussianL2Equiv 𝕜 μ v hv) := by
  rw [scaledGaussianHermitePiBasis]

/-- Evaluation of `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis` at multi-index `a`. -/
@[simp, grind =]
theorem scaledGaussianHermitePiBasis_apply (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (a : ι → ℕ) :
    scaledGaussianHermitePiBasis 𝕜 μ v hv a =
      piGaussianL2Equiv 𝕜 μ v hv (TauCeti.gaussianHermitePiBasis 𝕜 ι a) := by
  rw [scaledGaussianHermitePiBasis_def]
  exact (TauCeti.gaussianHermitePiBasis 𝕜 ι).mapₗᵢ_apply (piGaussianL2Equiv 𝕜 μ v hv) a

/-- Almost-everywhere explicit formula for the `a`-th vector of
`PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`. -/
theorem coeFn_scaledGaussianHermitePiBasis (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (a : ι → ℕ) :
    ⇑(scaledGaussianHermitePiBasis 𝕜 μ v hv a) =ᵐ[piGaussianReal μ v]
      fun x ↦ ∏ i, (algebraMap ℝ 𝕜)
        (aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i)) /
          Real.sqrt ((a i).factorial : ℝ)) := by
  rw [scaledGaussianHermitePiBasis_apply]
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜
    (measurePreserving_standardizePiEquiv μ v hv)
    (measurePreserving_standardizePiEquiv μ v hv).symm
    (Filter.Eventually.of_forall (standardizePiEquiv μ v hv).apply_symm_apply)
    (TauCeti.gaussianHermitePiBasis 𝕜 ι a)
  have h2 := (measurePreserving_standardizePiEquiv μ v hv).quasiMeasurePreserving.ae_eq_comp
    (TauCeti.coeFn_gaussianHermitePiBasis 𝕜 ι a)
  rw [← piGaussianL2Equiv_def] at h1
  refine h1.trans (h2.trans (Filter.Eventually.of_forall fun x ↦ ?_))
  simp only [Function.comp_apply, standardizePiEquiv_apply]

/-- Orthonormality of `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`. -/
theorem orthonormal_scaledGaussianHermitePiBasis (𝕜 : Type*) [RCLike 𝕜]
    {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    Orthonormal 𝕜 (scaledGaussianHermitePiBasis 𝕜 μ v hv) :=
  (scaledGaussianHermitePiBasis 𝕜 μ v hv).orthonormal

/-- Integral representation of the `a`-th coordinate of `f` in
`PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`. -/
theorem scaledGaussianHermitePiBasis_repr_apply (𝕜 : Type*) [RCLike 𝕜]
    {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (f : Lp 𝕜 2 (piGaussianReal μ v)) (a : ι → ℕ) :
    (scaledGaussianHermitePiBasis 𝕜 μ v hv).repr f a =
      ∫ x : ι → ℝ, (∏ i, (algebraMap ℝ 𝕜)
        (aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i)) /
          Real.sqrt ((a i).factorial : ℝ))) * f x ∂(piGaussianReal μ v) := by
  rw [(scaledGaussianHermitePiBasis 𝕜 μ v hv).repr_apply_apply, _root_.MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledGaussianHermitePiBasis 𝕜 μ v hv a] with x hx
  rw [hx]
  simp [RCLike.algebraMap_eq_ofReal, map_prod, mul_comm]

/-- Direct `L¹`-style orthogonality of unnormalized scaled Hermite products under
`PaperLib.ProbabilityTheory.piGaussianReal μ v`. -/
theorem integral_prod_scaledHermite_mul_piGaussianReal {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (a b : ι → ℕ) :
    ∫ x : ι → ℝ,
      (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i))) *
        (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ))
          (hermite (b i))) ∂(piGaussianReal μ v) =
      if a = b then ∏ i, ((a i).factorial : ℝ) else 0 := by
  let g : (ι → ℝ) → ℝ := fun z ↦
    (∏ i, aeval (z i) (hermite (a i))) * (∏ i, aeval (z i) (hermite (b i)))
  have hcomp :
      ∫ x : ι → ℝ, g (standardizePiEquiv μ v hv x) ∂(piGaussianReal μ v) =
        ∫ z : ι → ℝ, g z ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    (measurePreserving_standardizePiEquiv μ v hv).integral_comp' g
  have hlhs :
      (fun x : ι → ℝ ↦
        (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i))) *
          (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (b i)))) =
        fun x ↦ g (standardizePiEquiv μ v hv x) := by
    ext x
    simp [g]
  rw [hlhs, hcomp]
  have hprod :
      (fun z : ι → ℝ ↦ g z) =
        fun z ↦ ∏ i, aeval (z i) (hermite (a i)) * aeval (z i) (hermite (b i)) := by
    ext z
    simp [g, Finset.prod_mul_distrib]
  rw [hprod, _root_.MeasureTheory.integral_fintype_prod_eq_prod
    (fun i y ↦ aeval y (hermite (a i)) * aeval y (hermite (b i)))]
  have h1d :
      (∏ i : ι, ∫ y : ℝ, aeval y (hermite (a i)) * aeval y (hermite (b i)) ∂(gaussianReal 0 1)) =
        ∏ i : ι, if a i = b i then ((a i).factorial : ℝ) else 0 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.integral_hermite_mul_hermite_gaussianReal]
    split_ifs with h
    · rw [h]
    · rfl
  rw [h1d]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)

/-- Direct `L¹`-style orthonormality of normalized scaled Hermite products under
`PaperLib.ProbabilityTheory.piGaussianReal μ v`. -/
theorem integral_prod_scaledHermite_div_sqrt_factorial_mul_piGaussianReal {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (a b : ι → ℕ) :
    ∫ x : ι → ℝ,
      (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i)) /
          Real.sqrt ((a i).factorial : ℝ)) *
        (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (b i)) /
          Real.sqrt ((b i).factorial : ℝ)) ∂(piGaussianReal μ v) =
      if a = b then 1 else 0 := by
  let c : (ι → ℕ) → ℝ := fun e ↦ ∏ i, Real.sqrt ((e i).factorial : ℝ)
  have heq :
      (fun x : ι → ℝ ↦
        (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i)) /
            Real.sqrt ((a i).factorial : ℝ)) *
          (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (b i)) /
            Real.sqrt ((b i).factorial : ℝ))) =
        fun x ↦ (c a * c b)⁻¹ *
          ((∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i))) *
            (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (b i)))) := by
    ext x
    simp only [c, Finset.prod_div_distrib]
    ring
  rw [heq, integral_const_mul, integral_prod_scaledHermite_mul_piGaussianReal μ v hv a b]
  split_ifs with hab
  · subst hab
    have hc_pos : 0 < c a := Finset.prod_pos fun i _ ↦
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (a i).factorial_pos)
    have hc_sq : c a * c a = ∏ i, ((a i).factorial : ℝ) := by
      dsimp only [c]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [← hc_sq, inv_mul_cancel₀ (mul_pos hc_pos hc_pos).ne']
  · simp

/-- Parseval's identity for `PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`. -/
theorem tsum_norm_sq_scaledGaussianHermitePiBasis (𝕜 : Type*) [RCLike 𝕜]
    {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (f : Lp 𝕜 2 (piGaussianReal μ v)) :
    ∑' a : ι → ℕ, ‖(scaledGaussianHermitePiBasis 𝕜 μ v hv).repr f a‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply] using
    (scaledGaussianHermitePiBasis 𝕜 μ v hv).tsum_norm_sq_inner f

/-- `L²` Hermite chaos series expansion for
`PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`. -/
theorem hasSum_scaledGaussianHermitePiBasis_expansion (𝕜 : Type*) [RCLike 𝕜]
    {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (f : Lp 𝕜 2 (piGaussianReal μ v)) :
    HasSum (fun a : ι → ℕ ↦
      (scaledGaussianHermitePiBasis 𝕜 μ v hv).repr f a •
        scaledGaussianHermitePiBasis 𝕜 μ v hv a) f :=
  (scaledGaussianHermitePiBasis 𝕜 μ v hv).hasSum_repr f

end HilbertBasisAndParseval

/-! ### 4. Scaled multivariate Hermite polynomials and `totalDegSubspaceLp` spanning -/

section ScaledMvHermiteAndSpan

/-- Scaled multivariate Hermite polynomial
`∏ i, He_{a i}((X i - μ i) / √(v i))` in `MvPolynomial ι ℝ`. -/
noncomputable def scaledMvHermite {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (a : ι → ℕ) : MvPolynomial ι ℝ :=
  ∏ i, aeval ((MvPolynomial.X i - MvPolynomial.C (μ i)) *
    MvPolynomial.C (Real.sqrt (v i : ℝ))⁻¹) (hermite (a i))

/-- Definitional formula for `PaperLib.ProbabilityTheory.scaledMvHermite`. -/
theorem scaledMvHermite_def {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (a : ι → ℕ) :
    scaledMvHermite μ v a =
      ∏ i, aeval ((MvPolynomial.X i - MvPolynomial.C (μ i)) *
        MvPolynomial.C (Real.sqrt (v i : ℝ))⁻¹) (hermite (a i)) := by
  rw [scaledMvHermite]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.scaledMvHermite`. -/
@[simp, grind =]
theorem eval_scaledMvHermite {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (a : ι → ℕ) (x : ι → ℝ) :
    MvPolynomial.eval x (scaledMvHermite μ v a) =
      ∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i)) := by
  rw [scaledMvHermite_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [aeval_def, aeval_def]
  change (MvPolynomial.eval x : MvPolynomial ι ℝ →+* ℝ)
      (eval₂ (algebraMap ℤ (MvPolynomial ι ℝ))
        ((MvPolynomial.X i - MvPolynomial.C (μ i)) * MvPolynomial.C (Real.sqrt (v i : ℝ))⁻¹)
        (hermite (a i))) =
    eval₂ (algebraMap ℤ ℝ) ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i))
  rw [Polynomial.hom_eval₂]
  have hcomp :
      (MvPolynomial.eval x : MvPolynomial ι ℝ →+* ℝ).comp
        (algebraMap ℤ (MvPolynomial ι ℝ)) = algebraMap ℤ ℝ :=
    RingHom.ext_int _ _
  have harg :
      (MvPolynomial.eval x : MvPolynomial ι ℝ →+* ℝ)
        ((MvPolynomial.X i - MvPolynomial.C (μ i)) * MvPolynomial.C (Real.sqrt (v i : ℝ))⁻¹) =
        (x i - μ i) / Real.sqrt (v i : ℝ) := by
    simp [div_eq_mul_inv]
  rw [hcomp, harg]

private lemma totalDegree_aeval_le_of_totalDegree_le_one {ι : Type*}
    (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ 1) (P : ℤ[X]) :
    (aeval q P).totalDegree ≤ P.natDegree := by
  rw [aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsmul : ((P.coeff k : ℤ) • q ^ k : MvPolynomial ι ℝ) =
      MvPolynomial.C ((P.coeff k : ℤ) : ℝ) * q ^ k := by
    simp [zsmul_eq_mul]
  rw [hsmul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  calc (q ^ k).totalDegree
      ≤ k * q.totalDegree := MvPolynomial.totalDegree_pow q k
    _ ≤ k * 1 := Nat.mul_le_mul_left k hq
    _ = k := mul_one k
    _ ≤ P.natDegree := hk_le

/-- Total degree bound for `PaperLib.ProbabilityTheory.scaledMvHermite`. -/
theorem totalDegree_scaledMvHermite_le {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (a : ι → ℕ) :
    (scaledMvHermite μ v a).totalDegree ≤ ∑ i, a i := by
  rw [scaledMvHermite_def]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hq : ((MvPolynomial.X i - MvPolynomial.C (μ i)) *
      MvPolynomial.C (Real.sqrt (v i : ℝ))⁻¹ : MvPolynomial ι ℝ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hneg : (-MvPolynomial.C (μ i) : MvPolynomial ι ℝ) = MvPolynomial.C (-μ i) := by simp
    rw [MvPolynomial.totalDegree_C, add_zero, sub_eq_add_neg, hneg]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    norm_num
  exact (totalDegree_aeval_le_of_totalDegree_le_one _ hq _).trans
    (by simp [Polynomial.natDegree_hermite])

/-- Finite set of function-typed multi-indices `a : ι → ℕ` with total degree `∑ i, a i ≤ D`. -/
noncomputable def totalDegMultiIndexFinset (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℕ) :
    Finset (ι → ℕ) :=
  (PaperLib.Finsupp.totalDegFinset ι D).map
    (_root_.Finsupp.equivFunOnFinite (α := ι) (M := ℕ)).toEmbedding

/-- Definitional formula for `PaperLib.ProbabilityTheory.totalDegMultiIndexFinset`. -/
theorem totalDegMultiIndexFinset_def (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℕ) :
    totalDegMultiIndexFinset ι D =
      (PaperLib.Finsupp.totalDegFinset ι D).map
        (_root_.Finsupp.equivFunOnFinite (α := ι) (M := ℕ)).toEmbedding := by
  rw [totalDegMultiIndexFinset]

/-- Membership characterization for `PaperLib.ProbabilityTheory.totalDegMultiIndexFinset`. -/
@[simp, grind =]
theorem mem_totalDegMultiIndexFinset_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} {a : ι → ℕ} :
    a ∈ totalDegMultiIndexFinset ι D ↔ ∑ i, a i ≤ D := by
  rw [totalDegMultiIndexFinset_def, Finset.mem_map]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rw [PaperLib.Finsupp.mem_totalDegFinset_iff, _root_.Finsupp.degree_apply] at hα
    have hsum : ∑ i : ι, (_root_.Finsupp.equivFunOnFinite α) i = ∑ i ∈ α.support, α i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      exact _root_.Finsupp.notMem_support_iff.mp hi
    exact hsum ▸ hα
  · intro ha
    refine ⟨_root_.Finsupp.equivFunOnFinite.symm a, ?_, Equiv.apply_symm_apply _ a⟩
    rw [PaperLib.Finsupp.mem_totalDegFinset_iff, _root_.Finsupp.degree_apply]
    have hsum : ∑ i ∈ (_root_.Finsupp.equivFunOnFinite.symm a).support,
        (_root_.Finsupp.equivFunOnFinite.symm a) i = ∑ i : ι, a i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      exact _root_.Finsupp.notMem_support_iff.mp hi
    exact hsum ▸ ha

private lemma X_pow_eq_sum_scaledHermite {ι : Type*}
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (i : ι) (k : ℕ) :
    ∃ (T : Finset (Σ _ : ℕ, ℕ)) (c : ℕ → ℕ → ℝ) (m : ℕ → ℕ → ℕ),
      (∀ t ∈ T, m t.1 t.2 ≤ k) ∧
      (MvPolynomial.X i : MvPolynomial ι ℝ) ^ k =
        ∑ t ∈ T, MvPolynomial.C (c t.1 t.2) *
          aeval ((MvPolynomial.X i - MvPolynomial.C (μ i)) *
            MvPolynomial.C (Real.sqrt (v i : ℝ))⁻¹) (hermite (m t.1 t.2)) := by
  let s : ℝ := Real.sqrt (v i : ℝ)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (hv i)).ne'
  let Z : MvPolynomial ι ℝ := (MvPolynomial.X i - MvPolynomial.C (μ i)) * MvPolynomial.C s⁻¹
  have hX : (MvPolynomial.X i : MvPolynomial ι ℝ) =
      MvPolynomial.C s * Z + MvPolynomial.C (μ i) := by
    dsimp only [Z]
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hs, map_one, mul_one, sub_add_cancel]
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range (k + 1)).sigma fun j ↦ Finset.range (j / 2 + 1)
  let c : ℕ → ℕ → ℝ := fun j r ↦
    (k.choose j : ℝ) * (μ i) ^ (k - j) * s ^ j * ((j.choose (2 * r) * (2 * r - 1)‼ : ℕ) : ℝ)
  let m : ℕ → ℕ → ℕ := fun j r ↦ j - 2 * r
  refine ⟨T, c, m, fun t ht ↦ ?_, ?_⟩
  · have ht1 : t.1 < k + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp ht).1
    dsimp only [m]
    omega
  · have hbin : (MvPolynomial.X i : MvPolynomial ι ℝ) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          MvPolynomial.C ((k.choose j : ℝ) * (μ i) ^ (k - j) * s ^ j) * Z ^ j := by
      rw [hX, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      simp only [← map_pow, ← map_natCast MvPolynomial.C, map_mul]
      ring
    rw [hbin]
    have hinner : ∀ j ∈ Finset.range (k + 1),
        MvPolynomial.C ((k.choose j : ℝ) * (μ i) ^ (k - j) * s ^ j) * Z ^ j =
          ∑ r ∈ Finset.range (j / 2 + 1),
            MvPolynomial.C (c j r) * aeval Z (hermite (m j r)) := by
      intro j _
      rw [PaperLib.Polynomial.pow_eq_sum_aeval_hermite j Z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcast :
          ((j.choose (2 * r) : MvPolynomial ι ℝ) * ((2 * r - 1)‼ : MvPolynomial ι ℝ)) =
            MvPolynomial.C ((j.choose (2 * r) * (2 * r - 1)‼ : ℕ) : ℝ) := by
        simp
      rw [← mul_assoc, hcast, ← map_mul]
      rfl
    rw [Finset.sum_congr rfl hinner]
    dsimp only [T, Z, s]
    rw [Finset.sum_sigma']

/-- Constructive polynomial span identity: `PaperLib.MvPolynomial.totalDegSubmodule ι D` equals
the `ℝ`-linear span of `PaperLib.ProbabilityTheory.scaledMvHermite μ v a` over `a` with
`∑ i, a i ≤ D`. -/
theorem totalDegSubmodule_eq_span_scaledMvHermite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (D : ℕ) :
    PaperLib.MvPolynomial.totalDegSubmodule ι D =
      Submodule.span ℝ ((fun a ↦ scaledMvHermite μ v a) ''
        (totalDegMultiIndexFinset ι D : Set (ι → ℕ))) := by
  apply le_antisymm
  · rw [PaperLib.MvPolynomial.totalDegSubmodule_def, Submodule.span_le]
    rintro p ⟨α, hα, rfl⟩
    rw [Finset.mem_coe, PaperLib.Finsupp.mem_totalDegFinset_iff, _root_.Finsupp.degree_apply] at hα
    have hmon : (MvPolynomial.monomial α (1 : ℝ) : MvPolynomial ι ℝ) =
        ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ α i := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul]
      exact _root_.Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
    choose T c m hm_le hpow using fun i ↦ X_pow_eq_sum_scaledHermite μ v hv i (α i)
    dsimp only
    rw [SetLike.mem_coe, hmon]
    have hprod_sum : (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ α i) =
        ∑ g ∈ Fintype.piFinset T,
          (∏ i : ι, c i (g i).1 (g i).2) •
            scaledMvHermite μ v (fun i ↦ m i (g i).1 (g i).2) := by
      calc (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ α i)
          = ∏ i : ι, ∑ t ∈ T i, MvPolynomial.C (c i t.1 t.2) *
              aeval ((MvPolynomial.X i - MvPolynomial.C (μ i)) *
                MvPolynomial.C (Real.sqrt (v i : ℝ))⁻¹) (hermite (m i t.1 t.2)) := by
            refine Finset.prod_congr rfl fun i _ ↦ hpow i
        _ = ∑ g ∈ Fintype.piFinset T, ∏ i : ι, (MvPolynomial.C (c i (g i).1 (g i).2) *
              aeval ((MvPolynomial.X i - MvPolynomial.C (μ i)) *
                MvPolynomial.C (Real.sqrt (v i : ℝ))⁻¹) (hermite (m i (g i).1 (g i).2))) :=
            Finset.prod_univ_sum T _
        _ = ∑ g ∈ Fintype.piFinset T,
              (∏ i : ι, c i (g i).1 (g i).2) •
                scaledMvHermite μ v (fun i ↦ m i (g i).1 (g i).2) := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [Finset.prod_mul_distrib, ← map_prod, ← MvPolynomial.smul_eq_C_mul,
              ← scaledMvHermite_def]
    rw [hprod_sum]
    refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨fun i ↦ m i (g i).1 (g i).2, ?_, rfl⟩
    rw [Finset.mem_coe, mem_totalDegMultiIndexFinset_iff]
    have hdeg : ∑ i : ι, m i (g i).1 (g i).2 ≤ ∑ i : ι, α i :=
      Finset.sum_le_sum fun i _ ↦ hm_le i (g i) (Fintype.mem_piFinset.mp hg i)
    have hsum_α : ∑ i : ι, α i = ∑ i ∈ α.support, α i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        _root_.Finsupp.notMem_support_iff.mp hi).symm
    exact hdeg.trans (hsum_α ▸ hα)
  · refine Submodule.span_le.mpr ?_
    rintro p ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, PaperLib.MvPolynomial.mem_totalDegSubmodule_iff]
    rw [Finset.mem_coe, mem_totalDegMultiIndexFinset_iff] at ha
    exact (totalDegree_scaledMvHermite_le μ v a).trans ha

/-- `PaperLib.MeasureTheory.mvPolynomialEvalLp` maps
`PaperLib.ProbabilityTheory.scaledMvHermite μ v a` to
`(∏ i, √((a i)!)) • scaledGaussianHermitePiBasis ℝ μ v hv a`. -/
theorem mvPolynomialEvalLp_scaledMvHermite {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) (piGaussianReal μ v))
    (a : ι → ℕ) :
    PaperLib.MeasureTheory.mvPolynomialEvalLp hexp (scaledMvHermite μ v a) =
      (∏ i, Real.sqrt ((a i).factorial : ℝ)) • scaledGaussianHermitePiBasis ℝ μ v hv a := by
  apply Lp.ext
  have h1 : ⇑(PaperLib.MeasureTheory.mvPolynomialEvalLp hexp (scaledMvHermite μ v a))
      =ᵐ[piGaussianReal μ v]
      fun x ↦ ∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i)) := by
    filter_upwards [PaperLib.MeasureTheory.coeFn_mvPolynomialEvalLp hexp (scaledMvHermite μ v a)]
      with x hx
    rw [hx, eval_scaledMvHermite]
  have h2 : ⇑((∏ i, Real.sqrt ((a i).factorial : ℝ)) •
        scaledGaussianHermitePiBasis ℝ μ v hv a) =ᵐ[piGaussianReal μ v]
      fun x ↦ ∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (a i)) := by
    filter_upwards [Lp.coeFn_smul (∏ i, Real.sqrt ((a i).factorial : ℝ))
        (scaledGaussianHermitePiBasis ℝ μ v hv a),
      coeFn_scaledGaussianHermitePiBasis ℝ μ v hv a] with x hsmul hbasis
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hbasis]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_div_distrib]
    have hden : (∏ i : ι, Real.sqrt ((a i).factorial : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (a i).factorial_pos)).ne'
    exact mul_div_cancel₀ _ hden
  exact h1.trans h2.symm

/-- Exact spanning equality for the total-degree `L²(piGaussianReal μ v)` polynomial chaos
subspace `PaperLib.MeasureTheory.totalDegSubspaceLp` in terms of
`scaledGaussianHermitePiBasis`. -/
theorem totalDegSubspaceLp_eq_span_scaledGaussianHermitePiBasis {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) (piGaussianReal μ v))
    (D : ℕ) :
    PaperLib.MeasureTheory.totalDegSubspaceLp hexp D =
      Submodule.span ℝ ((scaledGaussianHermitePiBasis ℝ μ v hv) ''
        (totalDegMultiIndexFinset ι D : Set (ι → ℕ))) := by
  rw [PaperLib.MeasureTheory.totalDegSubspaceLp_def,
    totalDegSubmodule_eq_span_scaledMvHermite μ v hv D, Submodule.map_span]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, ⟨a, ha, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mvPolynomialEvalLp_scaledMvHermite μ v hv hexp a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    have hden : (∏ i : ι, Real.sqrt ((a i).factorial : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (a i).factorial_pos)).ne'
    have hinv : scaledGaussianHermitePiBasis ℝ μ v hv a =
        (∏ i : ι, Real.sqrt ((a i).factorial : ℝ))⁻¹ •
          PaperLib.MeasureTheory.mvPolynomialEvalLp hexp (scaledMvHermite μ v a) := by
      rw [mvPolynomialEvalLp_scaledMvHermite μ v hv hexp a, smul_smul, inv_mul_cancel₀ hden,
        one_smul]
    rw [SetLike.mem_coe, hinv]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨scaledMvHermite μ v a, ⟨a, ha, rfl⟩, rfl⟩)

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hUV : U = V) (x : E) : U.starProjection x = V.starProjection x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [hUV]
    exact V.starProjection_apply_mem x
  · intro w hw
    rw [hUV] at hw
    exact V.starProjection_inner_eq_zero x w hw

private lemma starProjection_span_eq_sum {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype κ] {ψ : κ → E} (hψ : Orthonormal ℝ ψ)
    [FiniteDimensional ℝ (Submodule.span ℝ (Set.range ψ))] (x : E) :
    (Submodule.span ℝ (Set.range ψ)).starProjection x = ∑ i : κ, ⟪ψ i, x⟫ • ψ i := by
  classical
  have hv_mem : (∑ i : κ, ⟪ψ i, x⟫ • ψ i) ∈ Submodule.span ℝ (Set.range ψ) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩
    rw [inner_sub_left, sum_inner]
    have hsum : (∑ j : κ, ⟪⟪ψ j, x⟫ • ψ j, ψ i⟫) = ⟪x, ψ i⟫ := by
      simp_rw [inner_smul_left, RCLike.conj_to_real, (orthonormal_iff_ite.mp hψ)]
      simp [real_inner_comm]
    rw [hsum, sub_self]
  | zero => simp
  | add a b _ _ iha ihb => rw [inner_add_right, iha, ihb, add_zero]
  | smul c a _ iha => rw [inner_smul_right, iha, mul_zero]

/-- Explicit finite Fourier expansion of
`(PaperLib.MeasureTheory.totalDegSubspaceLp hexp D).starProjection f` in
`PaperLib.ProbabilityTheory.scaledGaussianHermitePiBasis`. -/
theorem starProjection_totalDegSubspaceLp_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) (piGaussianReal μ v))
    (D : ℕ) (f : Lp ℝ 2 (piGaussianReal μ v)) :
    (PaperLib.MeasureTheory.totalDegSubspaceLp hexp D).starProjection f =
      ∑ a ∈ totalDegMultiIndexFinset ι D,
        (scaledGaussianHermitePiBasis ℝ μ v hv).repr f a •
          scaledGaussianHermitePiBasis ℝ μ v hv a := by
  let ψ : totalDegMultiIndexFinset ι D → Lp ℝ 2 (piGaussianReal μ v) :=
    fun a ↦ scaledGaussianHermitePiBasis ℝ μ v hv a.1
  have hψ : Orthonormal ℝ ψ :=
    (orthonormal_scaledGaussianHermitePiBasis ℝ μ v hv).comp Subtype.val Subtype.val_injective
  have hrange : Set.range ψ = (scaledGaussianHermitePiBasis ℝ μ v hv) ''
      (totalDegMultiIndexFinset ι D : Set (ι → ℕ)) := by
    ext x
    simp [ψ]
  have hsub : PaperLib.MeasureTheory.totalDegSubspaceLp hexp D =
      Submodule.span ℝ (Set.range ψ) := by
    rw [totalDegSubspaceLp_eq_span_scaledGaussianHermitePiBasis μ v hv hexp D, hrange]
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range ψ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  rw [starProjection_congr hsub f, starProjection_span_eq_sum hψ f]
  have hterm : (∑ a : totalDegMultiIndexFinset ι D, ⟪ψ a, f⟫ • ψ a) =
      ∑ a : totalDegMultiIndexFinset ι D,
        (scaledGaussianHermitePiBasis ℝ μ v hv).repr f a.1 •
          scaledGaussianHermitePiBasis ℝ μ v hv a.1 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [HilbertBasis.repr_apply_apply]
  rw [hterm]
  exact Finset.sum_coe_sort (totalDegMultiIndexFinset ι D)
    fun a ↦ (scaledGaussianHermitePiBasis ℝ μ v hv).repr f a •
      scaledGaussianHermitePiBasis ℝ μ v hv a

/-- Parseval norm-squared formula for the orthogonal projection onto
`PaperLib.MeasureTheory.totalDegSubspaceLp`. -/
theorem norm_sq_starProjection_totalDegSubspaceLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) (piGaussianReal μ v))
    (D : ℕ) (f : Lp ℝ 2 (piGaussianReal μ v)) :
    ‖(PaperLib.MeasureTheory.totalDegSubspaceLp hexp D).starProjection f‖ ^ 2 =
      ∑ a ∈ totalDegMultiIndexFinset ι D,
        ((scaledGaussianHermitePiBasis ℝ μ v hv).repr f a) ^ 2 := by
  let b := scaledGaussianHermitePiBasis ℝ μ v hv
  let c : (ι → ℕ) → ℝ := fun a ↦ b.repr f a
  rw [starProjection_totalDegSubspaceLp_eq_sum μ v hv hexp D f]
  have horth := orthonormal_iff_ite.mp (orthonormal_scaledGaussianHermitePiBasis ℝ μ v hv)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [inner_sum]
  have hdiag : (∑ x ∈ totalDegMultiIndexFinset ι D, ⟪c a • b a, c x • b x⟫) = c a ^ 2 := by
    rw [Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, sq]
    · intro x _ hxa
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hxa), mul_zero, mul_zero]
    · exact fun hna ↦ absurd ha hna
  exact hdiag

end ScaledMvHermiteAndSpan

/-! ### 5. Heterogeneous `Fin 2` non-vacuity check -/

section Witness

-- Concrete non-vacuity check on `Fin 2` with heterogeneous means `μ = ![0, 1]` and positive
-- heterogeneous variances `v = ![1, 4]`: verifies positivity of variances, degree-1 orthogonality
-- under `piGaussianReal μ v`, and the exact degree-1 projection Parseval identity `1² + 4 = 5`
-- for the second coordinate `x ↦ x 1`.
example :
    let μ : Fin 2 → ℝ := ![0, 1]
    let v : Fin 2 → ℝ≥0 := ![1, 4]
    (∀ i : Fin 2, 0 < v i) ∧
      (∫ x : Fin 2 → ℝ, x 0 * ((x 1 - 1) / 2) ∂(piGaussianReal μ v) = 0) ∧
      (∀ hv : ∀ i : Fin 2, 0 < v i,
        let hexp := exists_integrable_exp_piGaussianReal μ v
        let f : Lp ℝ 2 (piGaussianReal μ v) :=
          (PaperLib.MeasureTheory.memLp_mvPolynomial_of_exists_integrable_exp hexp
            (MvPolynomial.X 1)).toLp _
        ‖(PaperLib.MeasureTheory.totalDegSubspaceLp hexp 1).starProjection f‖ ^ 2 = 5 ∧
          ∑ a ∈ totalDegMultiIndexFinset (Fin 2) 1,
            ((scaledGaussianHermitePiBasis ℝ μ v hv).repr f a) ^ 2 = 5) := by
  intro μ v
  have hv0 : ∀ i : Fin 2, 0 < v i := fun i ↦ by fin_cases i <;> simp [v]
  refine ⟨hv0, ?_, fun hv ↦ ?_⟩
  · have h := integral_prod_scaledHermite_mul_piGaussianReal μ v hv0 ![1, 0] ![0, 1]
    have hne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by
      intro heq
      have h0 := congrFun heq 0
      simp at h0
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne] at h
    have heq : (fun x : Fin 2 → ℝ ↦ x 0 * ((x 1 - 1) / 2)) =
        fun x ↦
          (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (![1, 0] i))) *
            (∏ i, aeval ((x i - μ i) / Real.sqrt (v i : ℝ)) (hermite (![0, 1] i))) := by
      ext x
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [μ, v, Fin.prod_univ_two, hermite_zero, hs4]
    rw [heq, h]
  · intro hexp f
    have hpoly : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        (2 : ℝ) • scaledMvHermite μ v ![0, 1] + (1 : ℝ) • scaledMvHermite μ v ![0, 0] := by
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [scaledMvHermite_def, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hermite_zero, hermite_one, map_one, aeval_X, μ, v,
        NNReal.coe_one, Real.sqrt_one, inv_one, mul_one, NNReal.coe_ofNat,
        hs4, MvPolynomial.smul_eq_C_mul]
      have hinv : (MvPolynomial.C 2 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.C 2⁻¹ = 1 := by
        rw [← map_mul]
        norm_num
      calc (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
          = (MvPolynomial.X 1 - 1) * ((MvPolynomial.C 2 : MvPolynomial (Fin 2) ℝ) *
              MvPolynomial.C 2⁻¹) + 1 := by
            rw [hinv]
            ring
        _ = MvPolynomial.C 2 * (1 * ((MvPolynomial.X 1 - 1) * MvPolynomial.C 2⁻¹)) + 1 := by
            ring
    let b := scaledGaussianHermitePiBasis ℝ μ v hv
    have h1 : f = PaperLib.MeasureTheory.mvPolynomialEvalLp hexp (MvPolynomial.X 1) :=
      (PaperLib.MeasureTheory.mvPolynomialEvalLp_def hexp (MvPolynomial.X 1)).symm
    have hf_eq : f = (2 : ℝ) • b ![0, 1] + (1 : ℝ) • b ![0, 0] := by
      rw [h1, hpoly, map_add, map_smul, map_smul,
        mvPolynomialEvalLp_scaledMvHermite μ v hv hexp ![0, 1],
        mvPolynomialEvalLp_scaledMvHermite μ v hv hexp ![0, 0]]
      simp [b, Fin.prod_univ_two]
    have hf_mem : f ∈ PaperLib.MeasureTheory.totalDegSubspaceLp hexp 1 := by
      rw [PaperLib.MeasureTheory.totalDegSubspaceLp_def, Submodule.mem_map]
      refine ⟨MvPolynomial.X 1, ?_, h1.symm⟩
      rw [PaperLib.MvPolynomial.mem_totalDegSubmodule_iff, MvPolynomial.totalDegree_X]
    have hnorm : ‖f‖ ^ 2 = 5 := by
      have hne : (![0, 1] : Fin 2 → ℕ) ≠ ![0, 0] := by
        intro heq
        have h1 := congrFun heq 1
        simp at h1
      rw [hf_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      have horth := orthonormal_iff_ite.mp (orthonormal_scaledGaussianHermitePiBasis ℝ μ v hv)
      rw [horth, horth, horth, horth,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      norm_num
    have hproj : ‖(PaperLib.MeasureTheory.totalDegSubspaceLp hexp 1).starProjection f‖ ^ 2 = 5 := by
      rw [Submodule.starProjection_eq_self_iff.mpr hf_mem, hnorm]
    refine ⟨hproj, ?_⟩
    rw [← norm_sq_starProjection_totalDegSubspaceLp μ v hv hexp 1 f, hproj]

end Witness

end PaperLib.ProbabilityTheory
