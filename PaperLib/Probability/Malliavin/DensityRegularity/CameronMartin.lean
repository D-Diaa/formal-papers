module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Cameron–Martin Shifts, Malliavin Covariance Matrices, and Integration-by-Parts Weights

This module develops deterministic Cameron–Martin quasi-invariance and directional integration by
parts on finite-dimensional Gaussian product spaces, the Malliavin covariance (Gram) matrix and its
positivity and affine congruence properties, and scalar Malliavin integration-by-parts weights for
nondegenerate smooth polynomial-growth observables.

## Main declarations

- `ProbabilityTheory.cameronMartinDensity`, `ProbabilityTheory.map_add_right_pi_gaussianReal`,
  `ProbabilityTheory.integral_add_right_pi_gaussianReal`,
  `ProbabilityTheory.integral_sum_mul_coordPartial_pi_gaussianReal`: Cameron–Martin Radon–Nikodym
  shift density, Gaussian translation quasi-invariance, shift expectation formulas, and directional
  Bismut–Cameron–Martin integration by parts.
- `ProbabilityTheory.malliavinMatrix`, `ProbabilityTheory.malliavinGradSq`,
  `ProbabilityTheory.posSemidef_malliavinMatrix`, `ProbabilityTheory.det_malliavinMatrix_nonneg`,
  `ProbabilityTheory.posDef_malliavinMatrix_iff_linearIndependent`,
  `ProbabilityTheory.malliavinMatrix_affine`: Malliavin covariance (Gram) matrix and squared
  Malliavin gradient norm, symmetry, positive semidefiniteness, positive definiteness via linear
  independence of coordinate gradients, and affine congruence.
- `ProbabilityTheory.malliavinIBPWeight`,
  `ProbabilityTheory.memLp_two_malliavinIBPWeight`,
  `ProbabilityTheory.integrable_malliavinIBPWeight`,
  `ProbabilityTheory.integral_deriv_comp_mul_eq_integral_comp_mul_malliavinIBPWeight`,
  `ProbabilityTheory.integral_deriv_comp_mul_eq_of_malliavinGradSq_ge`: scalar Malliavin
  integration-by-parts weight, $L^2(\gamma^\iota)$ and $L^1(\gamma^\iota)$ integrability, and
  derivative-transfer identity.
-/

@[expose] public section

open MeasureTheory Set Filter Function Matrix
open scoped ContDiff NNReal ENNReal InnerProductSpace

namespace ProbabilityTheory

section CameronMartinShift

/-- Cameron–Martin Radon–Nikodym shift density
$\Lambda_v(x) = \exp\bigl(\sum_{i \in \iota} v_i x_i - \frac{1}{2}\sum_{i \in \iota} v_i^2\bigr)$
for translating the standard Gaussian product measure on $\iota \to \mathbb{R}$ by $v$. -/
noncomputable def cameronMartinDensity {ι : Type*} [Fintype ι] (v x : ι → ℝ) : ℝ :=
  Real.exp ((∑ i, v i * x i) - (∑ i, v i ^ 2) / 2)

/-- Definitional expansion of `cameronMartinDensity v`. -/
lemma cameronMartinDensity_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    cameronMartinDensity v = fun x ↦ Real.exp ((∑ i, v i * x i) - (∑ i, v i ^ 2) / 2) := rfl

/-- Pointwise evaluation of `cameronMartinDensity`. -/
@[simp, grind =] lemma cameronMartinDensity_apply {ι : Type*} [Fintype ι] (v x : ι → ℝ) :
    cameronMartinDensity v x = Real.exp ((∑ i, v i * x i) - (∑ i, v i ^ 2) / 2) := rfl

/-- At zero shift, `ProbabilityTheory.cameronMartinDensity` evaluates identically to `1`. -/
lemma cameronMartinDensity_zero_left {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    cameronMartinDensity (0 : ι → ℝ) x = 1 := by simp [cameronMartinDensity_apply]

/-- Strict positivity $\Lambda_v(x) > 0$ of `ProbabilityTheory.cameronMartinDensity`. -/
theorem cameronMartinDensity_pos {ι : Type*} [Fintype ι] (v x : ι → ℝ) :
    0 < cameronMartinDensity v x := Real.exp_pos _

/-- Nonnegativity $0 \le \Lambda_v(x)$ of `ProbabilityTheory.cameronMartinDensity`. -/
theorem cameronMartinDensity_nonneg {ι : Type*} [Fintype ι] (v x : ι → ℝ) :
    0 ≤ cameronMartinDensity v x := (cameronMartinDensity_pos v x).le

/-- Forward translation cocycle identity $\Lambda_{-v}(x)\,\Lambda_v(x + v) = 1$. -/
theorem cameronMartinDensity_neg_mul_add {ι : Type*} [Fintype ι] (v x : ι → ℝ) :
    cameronMartinDensity (-v) x * cameronMartinDensity v (x + v) = 1 := by
  rw [cameronMartinDensity_apply, cameronMartinDensity_apply, ← Real.exp_add,
    show ∑ i, v i * (x + v) i = (∑ i, v i * x i) + ∑ i, v i ^ 2 by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sq],
    show ∑ i, (-v) i * x i = -(∑ i, v i * x i) by simp [Finset.sum_neg_distrib],
    show ∑ i, (-v) i ^ 2 = ∑ i, v i ^ 2 by simp]
  exact Real.exp_zero ▸ congrArg Real.exp (by ring)

/-- Inverse-shift cocycle identity $\Lambda_{-v}(x - v)\,\Lambda_v(x) = 1$. -/
theorem cameronMartinDensity_neg_sub_mul {ι : Type*} [Fintype ι] (v x : ι → ℝ) :
    cameronMartinDensity (-v) (x - v) * cameronMartinDensity v x = 1 := by
  simpa only [sub_add_cancel] using cameronMartinDensity_neg_mul_add v (x - v)

private lemma measurable_cameronMartinDensity {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Measurable (cameronMartinDensity v) :=
  Real.continuous_exp.measurable.comp
    ((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)).sub
      measurable_const)

private lemma prod_gaussianPDFReal_sub_eq_cameronMartinDensity_mul {ι : Type*} [Fintype ι]
    (v x : ι → ℝ) : (∏ i, gaussianPDFReal 0 1 (x i - v i)) =
      cameronMartinDensity v x * ∏ i, gaussianPDFReal 0 1 (x i) := by
  have h1 := TauCeti.Probability.prod_gaussianPDFReal_zero_one ι (x - v)
  simp only [Pi.sub_apply] at h1
  rw [h1, TauCeti.Probability.prod_gaussianPDFReal_zero_one ι x, cameronMartinDensity_apply]
  have hs : ∑ i, (x i - v i) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, v i * x i + ∑ i, v i ^ 2 := by
    simp_rw [show ∀ i : ι, (x i - v i) ^ 2 = x i ^ 2 + (-2 * (v i * x i) + v i ^ 2) from
      fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [show -(∑ i, (x i - v i) ^ 2) / 2 =
      ((∑ i, v i * x i) - (∑ i, v i ^ 2) / 2) + (-(∑ i, x i ^ 2) / 2) by rw [hs]; ring,
    Real.exp_add]; ring

/-- **Cameron–Martin quasi-invariance identity**: pushing $\gamma^\iota = \bigotimes_{i \in \iota}
\mathcal{N}(0, 1)$ forward along $x \mapsto x + v$ yields $\gamma^\iota$ weighted by
`ProbabilityTheory.cameronMartinDensity`. -/
theorem map_add_right_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ x + v) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (cameronMartinDensity v x)) := by
  rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity ι,
    Measure.map_add_right_withDensity (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) _ v,
    ← withDensity_mul₀
      (TauCeti.Probability.measurable_prod_gaussianPDFReal ι).ennreal_ofReal.aemeasurable
      (measurable_cameronMartinDensity v).ennreal_ofReal.aemeasurable]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  rw [prod_gaussianPDFReal_sub_eq_cameronMartinDensity_mul v x,
    ENNReal.ofReal_mul (cameronMartinDensity_nonneg v x), mul_comm]

/-- Forward Cameron–Martin absolute continuity: $(x \mapsto x + v)_\# \gamma^\iota \ll
\gamma^\iota$. -/
theorem absolutelyContinuous_map_add_right_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ x + v) ≪
      Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
  rw [map_add_right_pi_gaussianReal v]; exact withDensity_absolutelyContinuous _ _

/-- Reverse Cameron–Martin absolute continuity: $\gamma^\iota \ll (x \mapsto x + v)_\#
\gamma^\iota$. -/
theorem absolutelyContinuous_pi_gaussianReal_map_add_right {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≪
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ x + v) := by
  rw [map_add_right_pi_gaussianReal v]
  exact absolutelyContinuous_withDensity_ofReal (measurable_cameronMartinDensity v).aemeasurable
    (ae_of_all _ (cameronMartinDensity_pos v))

/-- Integrability of `ProbabilityTheory.cameronMartinDensity` under $\gamma^\iota$. -/
theorem integrable_cameronMartinDensity {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Integrable (cameronMartinDensity v) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hm : Measurable (fun x : ι → ℝ ↦ x + v) := measurable_id.add_const v
  have huniv : ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ x + v)) univ = 1 := by
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  rw [map_add_right_pi_gaussianReal v, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  refine ⟨(measurable_cameronMartinDensity v).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (cameronMartinDensity_nonneg v)), huniv]
  exact ENNReal.one_lt_top

/-- Unit normalization $\int \Lambda_v(x)\,d\gamma^\iota(x) = 1$ of
`ProbabilityTheory.cameronMartinDensity`. -/
theorem integral_cameronMartinDensity {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ∫ x, cameronMartinDensity v x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 1 := by
  have hm : Measurable (fun x : ι → ℝ ↦ x + v) := measurable_id.add_const v
  have huniv : ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ x + v)) univ = 1 := by
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  rw [map_add_right_pi_gaussianReal v, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_cameronMartinDensity v)
      (ae_of_all _ (cameronMartinDensity_nonneg v))] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

/-- Integrability equivalence under deterministic Cameron–Martin translation: $x \mapsto F(x + v)$
is $\gamma^\iota$-integrable if and only if $x \mapsto F(x)\,\Lambda_v(x)$ is
$\gamma^\iota$-integrable. -/
theorem integrable_comp_add_right_pi_gaussianReal_iff {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (F : (ι → ℝ) → ℝ) :
    Integrable (fun x ↦ F (x + v)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ↔
      Integrable (fun x ↦ F x * cameronMartinDensity v x)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hemb : MeasurableEmbedding (fun x : ι → ℝ ↦ x + v) :=
    (MeasurableEquiv.addRight v).measurableEmbedding
  rw [show (fun x ↦ F (x + v)) = F ∘ (fun x ↦ x + v) from rfl, ← hemb.integrable_map_iff,
    map_add_right_pi_gaussianReal v, integrable_withDensity_iff
      (measurable_cameronMartinDensity v).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (cameronMartinDensity_nonneg v x)])

/-- Cameron–Martin expectation shift formula
$\int F(x + v)\,d\gamma^\iota(x) = \int F(x)\,\Lambda_v(x)\,d\gamma^\iota(x)$. -/
theorem integral_add_right_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ι → ℝ) (F : (ι → ℝ) → ℝ) :
    ∫ x, F (x + v) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, F x * cameronMartinDensity v x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hemb : MeasurableEmbedding (fun x : ι → ℝ ↦ x + v) :=
    (MeasurableEquiv.addRight v).measurableEmbedding
  rw [← hemb.integral_map,
    map_add_right_pi_gaussianReal v, integral_withDensity_eq_integral_toReal_smul
      (measurable_cameronMartinDensity v).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (cameronMartinDensity_nonneg v x), smul_eq_mul, mul_comm])

/-- Compensated Girsanov–Cameron–Martin shift identity
$\int F(x + v)\,\Lambda_{-v}(x)\,d\gamma^\iota(x) = \int F(x)\,d\gamma^\iota(x)$. -/
theorem integral_add_right_mul_cameronMartinDensity_neg {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (F : (ι → ℝ) → ℝ) :
    ∫ x, F (x + v) * cameronMartinDensity (-v) x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, F x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have h := integral_add_right_pi_gaussianReal (-v) (fun y ↦ F (y + v))
  exact h.symm.trans (by rw [show (fun x : ι → ℝ ↦ F (x + -v + v)) = F from
    funext fun x ↦ congrArg F (by abel)])

/-- Divided Girsanov–Cameron–Martin shift identity
$\int F(x + v)\,\Lambda_v(x + v)^{-1}\,d\gamma^\iota(x) = \int F(x)\,d\gamma^\iota(x)$. -/
theorem integral_add_right_div_cameronMartinDensity {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (F : (ι → ℝ) → ℝ) :
    ∫ x, F (x + v) * (cameronMartinDensity v (x + v))⁻¹ ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, F x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [← integral_add_right_mul_cameronMartinDensity_neg v F]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [← eq_inv_of_mul_eq_one_left (cameronMartinDensity_neg_mul_add v x)])

/-- Directional Bismut–Cameron–Martin integration-by-parts formula: for every $F \in
\mathcal{P}^\infty(\iota \to \mathbb{R})$ and $v \in \mathbb{R}^\iota$,
$\int (\sum_i v_i \partial_i F(x))\,d\gamma^\iota(x) =
\int F(x)\,(\sum_i v_i x_i)\,d\gamma^\iota(x)$. -/
theorem integral_sum_mul_coordPartial_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ∫ x, (∑ i, v i * coordPartial i F x) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, F x * (∑ i, v i * x i) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x ↦ v i * coordPartial i F x)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := fun i _ ↦
    (integrable_pi_gaussianReal_of_hasPolynomialGrowth
      (hF.coordPartial_contDiff_and_poly i).1.continuous
      (hF.coordPartial_contDiff_and_poly i).2.1).const_mul (v i)
  have hdiv : ∀ x, classicalSkorokhodDiv (fun _ i ↦ v i) x = ∑ i, v i * x i := fun x ↦ by
    rw [classicalSkorokhodDiv_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coordPartial_const, sub_zero, mul_comm]
  rw [integral_finsetSum Finset.univ hi,
    Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
    sum_integral_coordPartial_mul_eq_integral_mul_classicalSkorokhodDiv hF
      (fun i ↦ isAdmissibleObservable_const (v i))]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hdiv])

end CameronMartinShift

section MalliavinMatrix

/-- Malliavin covariance (Gram) matrix $\Gamma_F(x) \in \mathrm{M}_\kappa(\mathbb{R})$ of $F :
(\iota \to \mathbb{R}) \to (\kappa \to \mathbb{R})$ at $x$, with entries $(\Gamma_F(x))_{j, k} =
\sum_{i \in \iota} \partial_i F_j(x)\,\partial_i F_k(x)$. -/
noncomputable def malliavinMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k ↦ ∑ i : ι, coordPartial i (fun y ↦ F y j) x * coordPartial i (fun y ↦ F y k) x

/-- Definitional expansion of `malliavinMatrix F x`. -/
lemma malliavinMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) : malliavinMatrix F x = Matrix.of fun j k ↦
      ∑ i : ι, coordPartial i (fun y ↦ F y j) x * coordPartial i (fun y ↦ F y k) x := rfl

/-- Entrywise evaluation of `malliavinMatrix`. -/
@[simp, grind =] lemma malliavinMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) (j k : κ) : malliavinMatrix F x j k =
      ∑ i : ι, coordPartial i (fun y ↦ F y j) x * coordPartial i (fun y ↦ F y k) x := rfl

/-- Squared Malliavin gradient norm $\sigma_F^2(x) = \sum_{i \in \iota} (\partial_i F(x))^2$. -/
noncomputable def malliavinGradSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := ∑ i : ι, (coordPartial i F x) ^ 2

/-- Definitional expansion of `malliavinGradSq F`. -/
lemma malliavinGradSq_def {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ℝ) :
    malliavinGradSq F = fun x ↦ ∑ i : ι, (coordPartial i F x) ^ 2 := rfl

/-- Pointwise evaluation of `malliavinGradSq`. -/
@[simp, grind =] lemma malliavinGradSq_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : malliavinGradSq F x = ∑ i : ι, (coordPartial i F x) ^ 2 := rfl

/-- Nonnegativity $0 \le \sigma_F^2(x)$ of `ProbabilityTheory.malliavinGradSq`. -/
theorem malliavinGradSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : 0 ≤ malliavinGradSq F x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (coordPartial i F x)

/-- Constant observables have identically zero squared Malliavin gradient norm. -/
lemma malliavinGradSq_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (x : ι → ℝ) : malliavinGradSq (fun _ : ι → ℝ ↦ c) x = 0 := by
  simp [malliavinGradSq_apply]

/-- Diagonal entry identification $(\Gamma_F(x))_{j, j} = \sigma_{F_j}^2(x)$. -/
theorem malliavinGradSq_eq_malliavinMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) (j : κ) :
    malliavinGradSq (fun y ↦ F y j) x = malliavinMatrix F x j j := by
  simp only [malliavinGradSq_apply, malliavinMatrix_apply, sq]

/-- Symmetry $(\Gamma_F(x))^{\mathsf{T}} = \Gamma_F(x)$ of `ProbabilityTheory.malliavinMatrix`. -/
@[simp] theorem transpose_malliavinMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) : (malliavinMatrix F x).transpose = malliavinMatrix F x := by
  ext j k; simp only [Matrix.transpose_apply, malliavinMatrix_apply, mul_comm]

/-- `ProbabilityTheory.malliavinMatrix` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_malliavinMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) : (malliavinMatrix F x).IsSymm :=
  transpose_malliavinMatrix F x

/-- `ProbabilityTheory.malliavinMatrix` is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_malliavinMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) : (malliavinMatrix F x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_malliavinMatrix F x)

private lemma malliavinMatrix_eq_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) :
    malliavinMatrix F x = Matrix.gram ℝ (fun j : κ ↦ WithLp.toLp 2 fun i : ι ↦
      coordPartial i (fun y ↦ F y j) x) := by
  ext j k; simp [malliavinMatrix_apply, Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm]

/-- Quadratic form sum-of-squares identity
$\xi^{\mathsf{T}} \Gamma_F(x)\,\xi = \sum_{i \in \iota} (\sum_{j \in \kappa} \xi_j\,\partial_i
F_j(x))^2$. -/
theorem star_dotProduct_malliavinMatrix_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) (ξ : κ → ℝ) :
    star ξ ⬝ᵥ (malliavinMatrix F x).mulVec ξ =
      ∑ i : ι, (∑ j : κ, ξ j * coordPartial i (fun y ↦ F y j) x) ^ 2 := by
  rw [malliavinMatrix_eq_gram, Matrix.star_dotProduct_gram_mulVec]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq]

/-- Positive semidefiniteness of `ProbabilityTheory.malliavinMatrix`. -/
theorem posSemidef_malliavinMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) : (malliavinMatrix F x).PosSemidef := by
  rw [malliavinMatrix_eq_gram]; exact Matrix.posSemidef_gram ℝ _

/-- Determinant nonnegativity $\det \Gamma_F(x) \ge 0$ of `ProbabilityTheory.malliavinMatrix`. -/
theorem det_malliavinMatrix_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) :
    0 ≤ (malliavinMatrix F x).det := (posSemidef_malliavinMatrix F x).det_nonneg

/-- Positive definiteness characterization: $\Gamma_F(x)$ is positive definite if and only if the
coordinate Malliavin gradients $(\partial_\bullet F_j(x))_{j \in \kappa}$ are linearly
independent. -/
theorem posDef_malliavinMatrix_iff_linearIndependent {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] (F : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) :
    (malliavinMatrix F x).PosDef ↔
      LinearIndependent ℝ (fun j : κ ↦ fun i : ι ↦ coordPartial i (fun y ↦ F y j) x) := by
  cases nonempty_fintype κ
  rw [malliavinMatrix_eq_gram, Matrix.posDef_gram_iff_linearIndependent]
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  change LinearIndependent ℝ (e.toLinearMap ∘ _) ↔ _
  exact LinearMap.linearIndependent_iff_of_injOn e.toLinearMap e.injective.injOn

/-- Affine congruence $\Gamma_{A F + b}(x) = A\,\Gamma_F(x)\,A^{\mathsf{T}}$ when each $F_j$ is
differentiable at $x$. -/
theorem malliavinMatrix_affine {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : (ι → ℝ) → κ → ℝ} {x : ι → ℝ} (hF : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (A : Matrix κ' κ ℝ) (b : κ' → ℝ) :
    malliavinMatrix (fun y m ↦ (∑ j : κ, A m j * F y j) + b m) x =
      A * malliavinMatrix F x * A.transpose := by
  have hcp : ∀ (m : κ') (i : ι), coordPartial i (fun y ↦ (∑ j : κ, A m j * F y j) + b m) x =
      ∑ j : κ, A m j * coordPartial i (fun y ↦ F y j) x := fun m i ↦ by
    have hs : DifferentiableAt ℝ (fun y ↦ ∑ j : κ, A m j * F y j) x :=
      DifferentiableAt.fun_sum fun j _ ↦ (hF j).const_mul (A m j)
    rw [coordPartial_apply, (hs.add_const (b m)).lineDeriv_eq_fderiv, fderiv_add_const,
      fderiv_fun_sum (fun j _ ↦ (hF j).const_mul (A m j)), sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_mul (hF j), smul_apply, smul_eq_mul, ← (hF j).lineDeriv_eq_fderiv,
      ← coordPartial_apply]
  let J : Matrix κ ι ℝ := Matrix.of fun j i ↦ coordPartial i (fun y ↦ F y j) x
  have hJF : malliavinMatrix F x = J * J.transpose := by
    ext j k; simp [malliavinMatrix_apply, Matrix.mul_apply, J]
  have hJA : malliavinMatrix (fun y m ↦ (∑ j : κ, A m j * F y j) + b m) x =
      (A * J) * (A * J).transpose := by
    ext m₁ m₂
    simp only [malliavinMatrix_apply, hcp, Matrix.mul_apply, Matrix.transpose_apply, J, of_apply]
  rw [hJA, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A J J.transpose, ← hJF]

end MalliavinMatrix

section MalliavinIBPWeight

/-- Scalar Malliavin integration-by-parts weight
$H(F, G)(x) = \sum_{i \in \iota} \bigl(x_i\,G(x)\,\sigma_F^{-2}(x)\,\partial_i F(x) -
\partial_i(G\,\sigma_F^{-2}\,\partial_i F)(x)\bigr)$. -/
noncomputable def malliavinIBPWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, (x i * (G x * (malliavinGradSq F x)⁻¹ * coordPartial i F x) -
    coordPartial i (fun y ↦ G y * (malliavinGradSq F y)⁻¹ * coordPartial i F y) x)

/-- Definitional expansion of `malliavinIBPWeight F G`. -/
lemma malliavinIBPWeight_def {ι : Type*} [Fintype ι] [DecidableEq ι] (F G : (ι → ℝ) → ℝ) :
    malliavinIBPWeight F G = fun x ↦
      ∑ i : ι, (x i * (G x * (malliavinGradSq F x)⁻¹ * coordPartial i F x) -
        coordPartial i (fun y ↦ G y * (malliavinGradSq F y)⁻¹ * coordPartial i F y) x) := rfl

/-- Pointwise evaluation of `malliavinIBPWeight`. -/
@[simp, grind =] lemma malliavinIBPWeight_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : (ι → ℝ) → ℝ) (x : ι → ℝ) : malliavinIBPWeight F G x =
      ∑ i : ι, (x i * (G x * (malliavinGradSq F x)⁻¹ * coordPartial i F x) -
        coordPartial i (fun y ↦ G y * (malliavinGradSq F y)⁻¹ * coordPartial i F y) x) := rfl

private lemma malliavinGradSq_contDiff_and_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ContDiff ℝ ∞ (malliavinGradSq F) ∧ HasPolynomialGrowth (malliavinGradSq F) ∧
      ∀ i : ι, HasPolynomialGrowth (coordPartial i (malliavinGradSq F)) := by
  refine ⟨malliavinGradSq_def F ▸ ContDiff.sum fun i _ ↦
      (hF.coordPartial_contDiff_and_poly i).1.pow 2,
    malliavinGradSq_def F ▸ HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦
      (hF.coordPartial_contDiff_and_poly i).2.1.sq, fun i ↦ ?_⟩
  have hcp_eq : coordPartial i (malliavinGradSq F) = fun x ↦
      ∑ j : ι, 2 * (coordPartial j F x * coordPartial i (coordPartial j F) x) := by
    ext x
    rw [malliavinGradSq_def, coordPartial_finsetSum_of_differentiableAt Finset.univ i
      (F := fun j y ↦ (coordPartial j F y) ^ 2) (fun j _ ↦
      (((hF.coordPartial_contDiff_and_poly j).1.differentiable (by simp)) x).pow 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj := ((hF.coordPartial_contDiff_and_poly j).1.differentiable (by simp)) x
    rw [show (fun y ↦ (coordPartial j F y) ^ 2) =
      fun y ↦ coordPartial j F y * coordPartial j F y from funext fun _ ↦ sq _,
      coordPartial_mul_of_differentiableAt i hdj hdj]; ring
  exact hcp_eq ▸ HasPolynomialGrowth.finsetSum Finset.univ fun j _ ↦
    (((hF.coordPartial_contDiff_and_poly j).2.1).mul
      (hF.hasPolynomialGrowth_coordPartial_coordPartial i j)).const_mul 2

private lemma malliavinWeightCoord_contDiff_and_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G)
    (hpos : ∀ x, 0 < malliavinGradSq F x)
    (hinv_poly : HasPolynomialGrowth (fun x ↦ (malliavinGradSq F x)⁻¹)) (i : ι) :
    let w : (ι → ℝ) → ℝ := fun y ↦ G y * (malliavinGradSq F y)⁻¹ * coordPartial i F y
    ContDiff ℝ ∞ w ∧ HasPolynomialGrowth w ∧ HasPolynomialGrowth (coordPartial i w) := by
  intro w
  obtain ⟨hc_sig, _, hcp_sig⟩ := malliavinGradSq_contDiff_and_poly hF
  obtain ⟨hc_Fi, hp_Fi, _, hp_Fii⟩ := hF.coordPartial_contDiff_and_poly i
  obtain ⟨_, hp_Gi, _, _⟩ := hG.coordPartial_contDiff_and_poly i
  have hc_inv : ContDiff ℝ ∞ (fun y ↦ (malliavinGradSq F y)⁻¹) := hc_sig.inv fun y ↦ (hpos y).ne'
  have hp_dinv : HasPolynomialGrowth (coordPartial i (fun y ↦ (malliavinGradSq F y)⁻¹)) := by
    have heq : coordPartial i (fun y ↦ (malliavinGradSq F y)⁻¹) =
        fun x ↦ -(coordPartial i (malliavinGradSq F) x) * ((malliavinGradSq F x)⁻¹) ^ 2 := by
      ext x
      rw [coordPartial_inv_of_differentiableAt i ((hc_sig.differentiable (by simp)) x) (hpos x).ne',
        div_eq_mul_inv, inv_pow]
    exact heq ▸ (hcp_sig i).neg.mul hinv_poly.sq
  refine ⟨(hG.contDiff.mul hc_inv).mul hc_Fi, (hG.hasPolynomialGrowth.mul hinv_poly).mul hp_Fi, ?_⟩
  have heq : coordPartial i w = fun x ↦
      (coordPartial i G x * (malliavinGradSq F x)⁻¹ +
        G x * coordPartial i (fun y ↦ (malliavinGradSq F y)⁻¹) x) * coordPartial i F x +
      (G x * (malliavinGradSq F x)⁻¹) * coordPartial i (coordPartial i F) x := by
    ext x
    have hdG := (hG.contDiff.differentiable (by simp)) x
    have hdinv := (hc_inv.differentiable (by simp)) x
    have hdFi := (hc_Fi.differentiable (by simp)) x
    have hdGinv : DifferentiableAt ℝ (fun y ↦ G y * (malliavinGradSq F y)⁻¹) x := hdG.mul hdinv
    dsimp only [w]
    rw [coordPartial_mul_of_differentiableAt i hdGinv hdFi,
      coordPartial_mul_of_differentiableAt i hdG hdinv]
  exact heq ▸ (((hp_Gi.mul hinv_poly).add (hG.hasPolynomialGrowth.mul hp_dinv)).mul hp_Fi).add
    ((hG.hasPolynomialGrowth.mul hinv_poly).mul hp_Fii)

private lemma malliavinIBPWeight_cont_and_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G)
    (hpos : ∀ x, 0 < malliavinGradSq F x)
    (hinv_poly : HasPolynomialGrowth (fun x ↦ (malliavinGradSq F x)⁻¹)) :
    Continuous (malliavinIBPWeight F G) ∧ HasPolynomialGrowth (malliavinIBPWeight F G) := by
  have hw := fun i ↦ malliavinWeightCoord_contDiff_and_poly hF hG hpos hinv_poly i
  refine ⟨malliavinIBPWeight_def F G ▸ (ContDiff.sum fun i _ ↦
      ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).mul (hw i).1).sub
        (contDiff_coordPartial i (hw i).1)).continuous,
    malliavinIBPWeight_def F G ▸ HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦
      ((hw i).2.1.eval_mul i).sub (hw i).2.2⟩

/-- Square-integrability $H(F, G) \in L^2(\gamma^\iota)$ of `ProbabilityTheory.malliavinIBPWeight`
whenever $F, G \in \mathcal{P}^\infty(\iota \to \mathbb{R})$, $\sigma_F^2 > 0$ everywhere, and
$\sigma_F^{-2}$ has polynomial growth. -/
theorem memLp_two_malliavinIBPWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G)
    (hpos : ∀ x, 0 < malliavinGradSq F x)
    (hinv_poly : HasPolynomialGrowth (fun x ↦ (malliavinGradSq F x)⁻¹)) :
    MemLp (malliavinIBPWeight F G) 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  let ⟨hcont, hpoly⟩ := malliavinIBPWeight_cont_and_poly hF hG hpos hinv_poly
  memLp_two_pi_gaussianReal_of_hasPolynomialGrowth hcont hpoly

/-- Integrability $H(F, G) \in L^1(\gamma^\iota)$ of `ProbabilityTheory.malliavinIBPWeight` under
positivity and polynomial growth of $\sigma_F^{-2}$. -/
theorem integrable_malliavinIBPWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G)
    (hpos : ∀ x, 0 < malliavinGradSq F x)
    (hinv_poly : HasPolynomialGrowth (fun x ↦ (malliavinGradSq F x)⁻¹)) :
    Integrable (malliavinIBPWeight F G) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  let ⟨hcont, hpoly⟩ := malliavinIBPWeight_cont_and_poly hF hG hpos hinv_poly
  integrable_pi_gaussianReal_of_hasPolynomialGrowth hcont hpoly

/-- **Scalar Malliavin integration-by-parts formula**: for $F, G \in \mathcal{P}^\infty(\iota \to
\mathbb{R})$ with $\sigma_F^2 > 0$ everywhere and $\sigma_F^{-2}$ of polynomial growth, and for
every $\varphi \in C^1(\mathbb{R})$ with bounded derivative $|\varphi'| \le B$,
$\int \varphi'(F(x))\,G(x)\,d\gamma^\iota(x) = \int \varphi(F(x))\,H(F, G)(x)\,d\gamma^\iota(x)$. -/
theorem integral_deriv_comp_mul_eq_integral_comp_mul_malliavinIBPWeight
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F G : (ι → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G)
    (hpos : ∀ x, 0 < malliavinGradSq F x)
    (hinv_poly : HasPolynomialGrowth (fun x ↦ (malliavinGradSq F x)⁻¹))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ∃ B : ℝ, ∀ y, |deriv φ y| ≤ B) :
    ∫ x, deriv φ (F x) * G x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, φ (F x) * malliavinIBPWeight F G x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  obtain ⟨B, hB⟩ := hφ'
  let B₀ : ℝ := max B 0
  have hB₀ : ∀ y, ‖deriv φ y‖ ≤ B₀ := fun y ↦
    (Real.norm_eq_abs _).trans_le ((hB y).trans (le_max_left B 0))
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hp_absF : HasPolynomialGrowth (fun x ↦ |F x|) := by
    simpa only [Real.norm_eq_abs] using (hasPolynomialGrowth_norm_iff F).mpr hF.hasPolynomialGrowth
  have hp_φF : HasPolynomialGrowth (fun x ↦ φ (F x)) :=
    ((hasPolynomialGrowth_const |φ 0|).add (hp_absF.const_mul B₀)).of_le fun x ↦ by
      have hsub := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
        (fun z _ ↦ hφ_diff z) (fun z _ ↦ hB₀ z) convex_univ (mem_univ 0) (mem_univ (F x))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hsub
      linarith [abs_sub_abs_le_abs_sub (φ (F x)) (φ 0)]
  have hp_dφF : HasPolynomialGrowth (fun x ↦ deriv φ (F x)) :=
    (hasPolynomialGrowth_const B₀).of_le fun x ↦ by simpa only [Real.norm_eq_abs] using hB₀ (F x)
  have hc_φF : Continuous (fun x ↦ φ (F x)) := hφ.continuous.comp hF.contDiff.continuous
  have hc_dφF : Continuous (fun x ↦ deriv φ (F x)) :=
    (hφ.continuous_deriv le_rfl).comp hF.contDiff.continuous
  let γ := gaussianRefMeasure ι 1; rw [← gaussianRefMeasure_def ι 1]
  let w : ι → (ι → ℝ) → ℝ := fun i y ↦ G y * (malliavinGradSq F y)⁻¹ * coordPartial i F y
  have hw := fun i ↦ malliavinWeightCoord_contDiff_and_poly hF hG hpos hinv_poly i
  have hlhs_pt : ∀ x, deriv φ (F x) * G x =
      ∑ i : ι, (deriv φ (F x) * coordPartial i F x) * w i x := fun x ↦ by
    have hsum : ∑ i : ι, (deriv φ (F x) * coordPartial i F x) * w i x =
        deriv φ (F x) * G x * (malliavinGradSq F x)⁻¹ * ∑ i : ι, (coordPartial i F x) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; ring
    rw [hsum, ← malliavinGradSq_apply, inv_mul_cancel_right₀ (hpos x).ne']
  have hi_lhs : ∀ i ∈ Finset.univ,
      Integrable (fun x ↦ (deriv φ (F x) * coordPartial i F x) * w i x) γ := fun i _ ↦
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      ((hc_dφF.fun_mul (hF.coordPartial_contDiff_and_poly i).1.continuous).fun_mul
        (hw i).1.continuous)
      ((hp_dφF.mul (hF.coordPartial_contDiff_and_poly i).2.1).mul (hw i).2.1)
  have hi_rhs : ∀ i ∈ Finset.univ,
      Integrable (fun x ↦ φ (F x) * (x i * w i x - coordPartial i (w i) x)) γ := fun i _ ↦
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (hc_φF.fun_mul (((continuous_apply i).fun_mul (hw i).1.continuous).fun_sub
        (contDiff_coordPartial i (hw i).1).continuous))
      (hp_φF.mul (((hw i).2.1.eval_mul i).sub (hw i).2.2))
  rw [show (fun x ↦ deriv φ (F x) * G x) =
      fun x ↦ ∑ i : ι, (deriv φ (F x) * coordPartial i F x) * w i x from funext hlhs_pt,
    show (fun x ↦ φ (F x) * malliavinIBPWeight F G x) =
      fun x ↦ ∑ i : ι, φ (F x) * (x i * w i x - coordPartial i (w i) x) from
      funext fun x ↦ by rw [malliavinIBPWeight_apply, Finset.mul_sum],
    integral_finsetSum Finset.univ hi_lhs, integral_finsetSum Finset.univ hi_rhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let P : (ι → ℝ) → ℝ := fun y ↦ φ (F y) * w i y
  have hdF := hF.contDiff.differentiable (by simp)
  have hdw := (hw i).1.differentiable (by simp)
  have hdφF : Differentiable ℝ (fun y ↦ φ (F y)) := hφ_diff.comp hdF
  have hdP : Differentiable ℝ P := hdφF.mul hdw
  have hcpP : coordPartial i P = fun x ↦
      (deriv φ (F x) * coordPartial i F x) * w i x + φ (F x) * coordPartial i (w i) x := by
    ext x; dsimp only [P]
    rw [coordPartial_mul_of_differentiableAt i (hdφF x) (hdw x),
      coordPartial_comp_of_differentiableAt i (hφ_diff (F x)) (hdF x)]
  have hi_t1 := hi_lhs i (Finset.mem_univ i)
  have hi_t2 := integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
    (hc_φF.fun_mul (contDiff_coordPartial i (hw i).1).continuous) (hp_φF.mul (hw i).2.2)
  have hxiP_eq : (fun x ↦ x i * P x) = fun x ↦ φ (F x) * (x i * w i x) := funext fun _ ↦ by
    dsimp only [P]; ring
  have hi_xwf := integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
    (hc_φF.fun_mul ((continuous_apply i).fun_mul (hw i).1.continuous))
    (hp_φF.mul ((hw i).2.1.eval_mul i))
  have hstein := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i 1
    (fun x ↦ hdP.comp (differentiable_update_coord x i))
    (hcpP ▸ hi_t1.add hi_t2) (hxiP_eq.symm ▸ hi_xwf)
  simp only [NNReal.coe_one, one_mul] at hstein
  rw [hcpP, integral_add hi_t1 hi_t2, hxiP_eq] at hstein
  rw [show (fun x ↦ φ (F x) * (x i * w i x - coordPartial i (w i) x)) =
      fun x ↦ φ (F x) * (x i * w i x) - φ (F x) * coordPartial i (w i) x from
    funext fun _ ↦ mul_sub _ _ _, integral_sub hi_xwf hi_t2]
  linarith

private lemma hasPolynomialGrowth_inv_malliavinGradSq_of_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {c : ℝ} (hc : 0 < c) (hge : ∀ x, c ≤ malliavinGradSq F x) :
    (∀ x, 0 < malliavinGradSq F x) ∧ HasPolynomialGrowth (fun x ↦ (malliavinGradSq F x)⁻¹) :=
  ⟨fun x ↦ hc.trans_le (hge x), (hasPolynomialGrowth_const c⁻¹).of_le fun x ↦ by
    rw [abs_of_pos (inv_pos.mpr (hc.trans_le (hge x)))]; exact inv_anti₀ hc (hge x)⟩

/-- Square-integrability $H(F, G) \in L^2(\gamma^\iota)$ under $\sigma_F^2(x) \ge c > 0$. -/
theorem memLp_two_malliavinIBPWeight_of_malliavinGradSq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G)
    {c : ℝ} (hc : 0 < c) (hge : ∀ x, c ≤ malliavinGradSq F x) :
    MemLp (malliavinIBPWeight F G) 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  let ⟨hpos, hinv⟩ := hasPolynomialGrowth_inv_malliavinGradSq_of_ge hc hge
  memLp_two_malliavinIBPWeight hF hG hpos hinv

/-- Integrability $H(F, G) \in L^1(\gamma^\iota)$ under $\sigma_F^2(x) \ge c > 0$. -/
theorem integrable_malliavinIBPWeight_of_malliavinGradSq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G)
    {c : ℝ} (hc : 0 < c) (hge : ∀ x, c ≤ malliavinGradSq F x) :
    Integrable (malliavinIBPWeight F G) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  let ⟨hpos, hinv⟩ := hasPolynomialGrowth_inv_malliavinGradSq_of_ge hc hge
  integrable_malliavinIBPWeight hF hG hpos hinv

/-- Scalar Malliavin integration-by-parts identity under $\sigma_F^2(x) \ge c > 0$. -/
theorem integral_deriv_comp_mul_eq_of_malliavinGradSq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G)
    {c : ℝ} (hc : 0 < c) (hge : ∀ x, c ≤ malliavinGradSq F x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ∃ B : ℝ, ∀ y, |deriv φ y| ≤ B) :
    ∫ x, deriv φ (F x) * G x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, φ (F x) * malliavinIBPWeight F G x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  let ⟨hpos, hinv⟩ := hasPolynomialGrowth_inv_malliavinGradSq_of_ge hc hge
  integral_deriv_comp_mul_eq_integral_comp_mul_malliavinIBPWeight hF hG hpos hinv hφ hφ'

end MalliavinIBPWeight

end ProbabilityTheory
