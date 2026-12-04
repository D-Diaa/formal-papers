module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Slepian's Normal Comparison Inequality

Slepian's normal comparison inequality (1962) compares two centered Gaussian distributions on
$\mathbb{R}^\iota$ with equal coordinate variances and ordered off-diagonal covariances: if
$S, S' \in \mathbb{R}^{\iota \times \iota}$ are positive semidefinite (possibly singular) with
$S_{ii} = S'_{ii}$ for all $i$ and $S_{ij} \le S'_{ij}$ for all $i \ne j$, then
$\mathcal{N}(0, S)(\{x : \forall i,\, x_i \le t_i\}) \le
\mathcal{N}(0, S')(\{x : \forall i,\, x_i \le t_i\})$ for every $t \in \mathbb{R}^\iota$.
We establish Kahane's separable smooth comparison inequality via trigonometric Gaussian
interpolation and coordinatewise Gaussian integration by parts, approximate orthant indicators
pointwise everywhere by an explicit $C^2$ quintic Hermite unit-step spline, and deduce
`HasGaussianLaw` orthant, maximum-tail, and expected-maximum inequalities plus sharpness witnesses.

## Main declarations

- `ProbabilityTheory.multivariateGaussian_integral_prod_le_of_cov_le`: Kahane's separable Gaussian
  comparison inequality for products of bounded nonincreasing $C^2$ coordinate functions.
- `ProbabilityTheory.multivariateGaussian_real_orthant_le_of_cov_le`,
  `ProbabilityTheory.multivariateGaussian_orthant_le_of_cov_le`, and
  `ProbabilityTheory.multivariateGaussian_upperOrthant_le_of_cov_le`: Slepian's lower- and
  upper-orthant comparison inequalities for `multivariateGaussian 0 S`.
- `ProbabilityTheory.HasGaussianLaw.measureReal_forall_le_of_cov_le`,
  `ProbabilityTheory.HasGaussianLaw.measure_forall_le_of_cov_le`,
  `ProbabilityTheory.HasGaussianLaw.measureReal_sSup_range_le_of_cov_le`, and
  `ProbabilityTheory.HasGaussianLaw.integral_sSup_range_ge_of_cov_le`: random-vector orthant,
  maximum-tail, and expected-maximum Slepian inequalities on `EuclideanSpace ℝ ι`.
- `ProbabilityTheory.slepian_fin_two_witness`,
  `ProbabilityTheory.slepian_offDiag_sharpness_witness`, and
  `ProbabilityTheory.slepian_diag_sharpness_witness`: benchmark and hypothesis-sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Coordinate Gaussian Integration by Parts and Kahane Interpolation -/

section KahaneSeparable

private lemma contDiff_one_deriv_of_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (deriv g) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2

private lemma continuous_finset_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private lemma continuous_finset_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_abs_eval_pi_stdGaussian {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_stdGaussian {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_stdGaussian a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma integral_eval_mul_eq_integral_deriv_pi_stdGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) {f g : (ι → ℝ) → ℝ} {M B : ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bdd : ∀ x, |f x| ≤ M) (hg_bdd : ∀ x, |g x| ≤ B)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ f (Function.update x a s))
      (g (Function.update x a t)) t) :
    ∫ x, x a * f x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, g x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure ℝ := gaussianReal 0 1
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  have hmp : MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 a q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ γ) a
  have hLHS : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * f (Function.update q.1 a q.2)) (μ.prod γ) :=
    (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_snd (μ := μ)).const_mul M).mono'
      (continuous_snd.mul (hf_cont.comp
        (continuous_fst.update a continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _))
  have hRHS : Integrable (fun q : (ι → ℝ) × ℝ ↦ g (Function.update q.1 a q.2)) (μ.prod γ) :=
    (integrable_const B).mono'
      (hg_cont.comp (continuous_fst.update a continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  have hxf_cont : Continuous (fun x : ι → ℝ ↦ x a * f x) := (continuous_apply a).mul hf_cont
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hxf_cont.aestronglyMeasurable,
    integral_map hmp.measurable.aemeasurable hg_cont.aestronglyMeasurable]
  simp only [Function.update_self]
  rw [integral_prod _ hLHS, integral_prod _ hRHS]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hder_eq : deriv (fun s : ℝ ↦ f (Function.update x a s)) =
      fun t ↦ g (Function.update x a t) := funext fun t ↦ (hderiv x t).deriv
  have hslice_xf : Integrable (fun t : ℝ ↦ t * f (Function.update x a t)) γ :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M).mono'
      (continuous_id.mul (hf_cont.comp
        (continuous_const.update a continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _))
  have hslice_g : Integrable (deriv (fun s : ℝ ↦ f (Function.update x a s))) γ := by
    rw [hder_eq]
    exact (integrable_const B).mono'
      (hg_cont.comp (continuous_const.update a continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun s ↦ f (Function.update x a s)) (fun t ↦ (hderiv x t).differentiableAt)
    hslice_xf hslice_g, hder_eq]

private def prodGrad {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → ℝ) (i : ι)
    (w : ι → ℝ) : ℝ :=
  (∏ k ∈ Finset.univ.erase i, f k (w k)) * deriv (f i) (w i)

private def prodHess {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → ℝ) (i j : ι)
    (w : ι → ℝ) : ℝ :=
  if i = j then
    (∏ k ∈ Finset.univ.erase i, f k (w k)) * deriv (deriv (f i)) (w i)
  else
    (∏ k ∈ (Finset.univ.erase i).erase j, f k (w k)) * deriv (f i) (w i) * deriv (f j) (w j)

private lemma abs_finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i u, 0 ≤ f i u) (hf_le : ∀ i u, f i u ≤ 1) (w : ι → ℝ) :
    |∏ k ∈ s, f k (w k)| ≤ 1 := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ hf_nn k (w k))]
  exact Finset.prod_le_one₀ (fun k _ ↦ hf_nn k (w k)) fun k _ ↦ hf_le k (w k)

private lemma continuous_prodGrad_comp {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    [DecidableEq ι] {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i))
    {z : α → ι → ℝ} (hz : ∀ k, Continuous fun p ↦ z p k) (i : ι) :
    Continuous fun p ↦ prodGrad f i (z p) :=
  (continuous_finset_prod _ fun k _ ↦ (hf k).continuous.comp (hz k)).mul
    ((contDiff_one_deriv_of_two (hf i)).continuous.comp (hz i))

private lemma abs_prodGrad_le {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i u, 0 ≤ f i u) (hf_le : ∀ i u, f i u ≤ 1) {B₁ : ι → ℝ}
    (hB₁ : ∀ i u, |deriv (f i) u| ≤ B₁ i) (i : ι) (w : ι → ℝ) :
    |prodGrad f i w| ≤ B₁ i := by
  rw [prodGrad, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_finset_prod_le_one _ hf_nn hf_le w)).trans
    (hB₁ i _)

private lemma continuous_prodHess_comp {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    [DecidableEq ι] {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i))
    {z : α → ι → ℝ} (hz : ∀ k, Continuous fun p ↦ z p k) (i j : ι) :
    Continuous fun p ↦ prodHess f i j (z p) := by
  dsimp only [prodHess]
  split_ifs
  · exact (continuous_finset_prod _ fun k _ ↦ (hf k).continuous.comp (hz k)).mul
      ((contDiff_one_deriv_of_two (hf i)).continuous_deriv_one.comp (hz i))
  · exact ((continuous_finset_prod _ fun k _ ↦ (hf k).continuous.comp (hz k)).mul
      ((contDiff_one_deriv_of_two (hf i)).continuous.comp (hz i))).mul
      ((contDiff_one_deriv_of_two (hf j)).continuous.comp (hz j))

private lemma abs_prodHess_le {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ}
    (hf_nn : ∀ i u, 0 ≤ f i u) (hf_le : ∀ i u, f i u ≤ 1) {B₁ B₂ : ι → ℝ}
    (hB₁ : ∀ i u, |deriv (f i) u| ≤ B₁ i) (hB₂ : ∀ i u, |deriv (deriv (f i)) u| ≤ B₂ i)
    (i j : ι) (w : ι → ℝ) :
    |prodHess f i j w| ≤ if i = j then B₂ i else B₁ i * B₁ j := by
  dsimp only [prodHess]
  split_ifs
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_finset_prod_le_one _ hf_nn hf_le w)).trans
      (hB₂ i _)
  · rw [abs_mul, abs_mul]
    have hp : |∏ k ∈ (Finset.univ.erase i).erase j, f k (w k)| * |deriv (f i) (w i)| ≤ B₁ i :=
      (mul_le_of_le_one_left (abs_nonneg _)
        (abs_finset_prod_le_one ((Finset.univ.erase i).erase j) hf_nn hf_le w)).trans (hB₁ i _)
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hB₁ j _) (le_trans (abs_nonneg _) (hB₁ i 0)))

private lemma hasDerivAt_prodGrad_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ → ℝ} (hf_smooth : ∀ i, ContDiff ℝ 2 (f i))
    {z : ℝ → ι → ℝ} {z' : ι → ℝ} {t : ℝ} (hz : ∀ k, HasDerivAt (fun s ↦ z s k) (z' k) t)
    (i : ι) :
    HasDerivAt (fun s ↦ prodGrad f i (z s)) (∑ j : ι, prodHess f i j (z t) * z' j) t := by
  have hf_diff (k : ι) (u : ℝ) : HasDerivAt (f k) (deriv (f k) u) u :=
    ((hf_smooth k).differentiable (by decide) u).hasDerivAt
  have hf'_diff : HasDerivAt (deriv (f i)) (deriv (deriv (f i)) (z t i)) (z t i) :=
    ((contDiff_one_deriv_of_two (hf_smooth i)).differentiable one_ne_zero (z t i)).hasDerivAt
  have hprod : HasDerivAt (fun s ↦ ∏ k ∈ Finset.univ.erase i, f k (z s k))
      (∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, f k (z t k)) * (deriv (f j) (z t j) * z' j)) t := by
    simpa using HasDerivAt.fun_finsetProd (u := Finset.univ.erase i)
      fun j _ ↦ (hf_diff j (z t j)).comp t (hz j)
  have hder_i : HasDerivAt (fun s ↦ deriv (f i) (z s i))
      (deriv (deriv (f i)) (z t i) * z' i) t := by
    change HasDerivAt (deriv (f i) ∘ fun s ↦ z s i) (deriv (deriv (f i)) (z t i) * z' i) t
    exact hf'_diff.comp t (hz i)
  refine (hprod.mul hder_i).congr_deriv ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [prodHess, ↓reduceIte, Finset.sum_mul]
  rw [add_comm]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j hj ↦ ?_)
  simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
  ring

private lemma integral_prodGrad_ibp_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ → ℝ} (hf_smooth : ∀ i, ContDiff ℝ 2 (f i))
    (hf_nn : ∀ i u, 0 ≤ f i u) (hf_le : ∀ i u, f i u ≤ 1)
    {B₁ B₂ : ι → ℝ} (hB₁ : ∀ i u, |deriv (f i) u| ≤ B₁ i)
    (hB₂ : ∀ i u, |deriv (deriv (f i)) u| ≤ B₂ i)
    (C : ι → ι → ℝ) (y : ι → ℝ) (s : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → ι → ℝ := fun g j ↦ s * (∑ a : ι, C j a * g a) + y j
    ∫ g, (∑ i : ι, ∑ a : ι, C i a * (g a * prodGrad f i (Z g))) ∂μ =
      ∫ g, s * ∑ i : ι, ∑ j : ι, (∑ a : ι, C i a * C j a) * prodHess f i j (Z g) ∂μ := by
  intro μ Z
  have hZ_cont (j : ι) : Continuous (fun g : ι → ℝ ↦ Z g j) := by dsimp [Z]; fun_prop
  have hG_cont (i : ι) := continuous_prodGrad_comp hf_smooth hZ_cont i
  have hG_bdd (i : ι) (g : ι → ℝ) := abs_prodGrad_le hf_nn hf_le hB₁ i (Z g)
  have hH_cont (i j : ι) := continuous_prodHess_comp hf_smooth hZ_cont i j
  let BH (i j : ι) : ℝ := if i = j then B₂ i else B₁ i * B₁ j
  have hH_bdd (i j : ι) (g : ι → ℝ) : |prodHess f i j (Z g)| ≤ BH i j :=
    abs_prodHess_le hf_nn hf_le hB₁ hB₂ i j (Z g)
  have hfib (i a : ι) : Integrable (fun g : ι → ℝ ↦ C i a * (g a * prodGrad f i (Z g))) μ :=
    (((integrable_abs_eval_pi_stdGaussian a).const_mul (B₁ i)).mono'
      ((continuous_apply a).mul (hG_cont i)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, mul_comm (B₁ i)]
        exact mul_le_mul_of_nonneg_left (hG_bdd i g) (abs_nonneg _))).const_mul (C i a)
  have haux_cont (i a : ι) :
      Continuous (fun g : ι → ℝ ↦ ∑ j : ι, prodHess f i j (Z g) * (s * C j a)) :=
    continuous_finset_sum_univ fun j ↦ (hH_cont i j).mul continuous_const
  have haux_bdd (i a : ι) (g : ι → ℝ) :
      |∑ j : ι, prodHess f i j (Z g) * (s * C j a)| ≤ ∑ j : ι, BH i j * |s * C j a| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hH_bdd i j g) (abs_nonneg _)
  have haux_int (i a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i a * ∑ j : ι, prodHess f i j (Z g) * (s * C j a)) μ :=
    ((integrable_const (∑ j : ι, BH i j * |s * C j a|)).mono'
      (haux_cont i a).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs]; exact haux_bdd i a g)).const_mul (C i a)
  have hIBP (i a : ι) : ∫ g, g a * prodGrad f i (Z g) ∂μ =
      ∫ g, (∑ j : ι, prodHess f i j (Z g) * (s * C j a)) ∂μ := by
    refine integral_eval_mul_eq_integral_deriv_pi_stdGaussian a
      (hG_cont i) (haux_cont i a) (hG_bdd i) (haux_bdd i a) fun g t ↦
      hasDerivAt_prodGrad_comp hf_smooth (fun j ↦ ?_) i
    have hdecomp (u : ℝ) : ∑ a' : ι, C j a' * Function.update g a u a' =
        C j a * u + ∑ a' ∈ Finset.univ.erase a, C j a' * g a' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
    have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C j a' * Function.update g a u a') (C j a) t := by
      simp_rw [hdecomp]
      simpa using ((hasDerivAt_id t).const_mul (C j a)).add_const
        (∑ a' ∈ Finset.univ.erase a, C j a' * g a')
    exact (hsum.const_mul s).add_const (y j)
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦ hfib i a]
  calc
    ∑ i : ι, ∫ g, ∑ a : ι, C i a * (g a * prodGrad f i (Z g)) ∂μ
        = ∑ i : ι, ∑ a : ι, ∫ g, C i a * ∑ j : ι, prodHess f i j (Z g) * (s * C j a) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i a]
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [integral_const_mul, hIBP i a, ← integral_const_mul]
    _ = ∫ g, ∑ i : ι, ∑ a : ι, C i a * ∑ j : ι, prodHess f i j (Z g) * (s * C j a) ∂μ := by
          rw [integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun a _ ↦ haux_int i a]
          exact Finset.sum_congr rfl fun i _ ↦
            (integral_finsetSum Finset.univ fun a _ ↦ haux_int i a).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
          dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma integral_prod_multivariateGaussian_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {f : ι → ℝ → ℝ} (hf_cont : ∀ i, Continuous (f i)) :
    ∫ x, (∏ i : ι, f i (x i)) ∂(multivariateGaussian 0 S) =
      ∫ g, (∏ i : ι, f i (∑ a : ι, CFC.sqrt S i a * g a))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hF_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∏ i : ι, f i (x i)) :=
    continuous_finset_prod _ fun i _ ↦ (hf_cont i).comp (PiLp.continuous_apply 2 _ i)
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) hF_cont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g ↦ Finset.prod_congr rfl fun i _ ↦ congrArg (f i) ?_)
  dsimp only [Function.comp_apply]
  rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- **Kahane's separable Gaussian comparison inequality**: if `S, S' : Matrix ι ι ℝ` are positive
semidefinite (possibly singular) with `S i i = S' i i` for all `i` and `S i j ≤ S' i j` for all
`i ≠ j`, and each `f i : ℝ → ℝ` is twice continuously differentiable taking values in `[0, 1]` with
`deriv (f i) ≤ 0` and bounded first and second derivatives, then
`∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 S) ≤`
`∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 S')`. -/
theorem multivariateGaussian_integral_prod_le_of_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hdiag : ∀ i : ι, S i i = S' i i) (hoff : ∀ i j : ι, i ≠ j → S i j ≤ S' i j)
    {f : ι → ℝ → ℝ} (hf_smooth : ∀ i, ContDiff ℝ 2 (f i))
    (hf_nonneg : ∀ i u, 0 ≤ f i u) (hf_le_one : ∀ i u, f i u ≤ 1)
    (hf_deriv_nonpos : ∀ i u, deriv (f i) u ≤ 0)
    (hf_deriv_bdd : ∀ i, ∃ B, ∀ u, |deriv (f i) u| ≤ B)
    (hf_deriv2_bdd : ∀ i, ∃ B, ∀ u, |deriv (deriv (f i)) u| ≤ B) :
    ∫ x, (∏ i : ι, f i (x i)) ∂(multivariateGaussian 0 S) ≤
      ∫ x, (∏ i : ι, f i (x i)) ∂(multivariateGaussian 0 S') := by
  choose B₁ hB₁ using hf_deriv_bdd
  choose B₂ hB₂ using hf_deriv2_bdd
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let A : Matrix ι ι ℝ := CFC.sqrt S
  let B : Matrix ι ι ℝ := CFC.sqrt S'
  have hAA (i j : ι) : ∑ a : ι, A i a * A j a = S i j := by
    simpa [A, Matrix.mul_apply] using congr_fun (congr_fun hS.sqrt_mul_transpose_sqrt i) j
  have hBB (i j : ι) : ∑ a : ι, B i a * B j a = S' i j := by
    simpa [B, Matrix.mul_apply] using congr_fun (congr_fun hS'.sqrt_mul_transpose_sqrt i) j
  let X (i : ι) (g : ι → ℝ) : ℝ := ∑ a : ι, A i a * g a
  let Y (i : ι) (h : ι → ℝ) : ℝ := ∑ a : ι, B i a * h a
  let Z (θ : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (i : ι) : ℝ :=
    Real.cos θ * X i p.1 + Real.sin θ * Y i p.2
  let F (w : ι → ℝ) : ℝ := ∏ i : ι, f i (w i)
  let φ (θ : ℝ) : ℝ := ∫ p, F (Z θ p) ∂(μ.prod μ)
  have hf_cont (i : ι) : Continuous (f i) := (hf_smooth i).continuous
  have hZ_cont (θ : ℝ) (i : ι) : Continuous (fun p ↦ Z θ p i) := by dsimp [Z, X, Y]; fun_prop
  have hF_cont (θ : ℝ) : Continuous (fun p ↦ F (Z θ p)) :=
    continuous_finset_prod _ fun i _ ↦ (hf_cont i).comp (hZ_cont θ i)
  have hF_int (θ : ℝ) : Integrable (fun p ↦ F (Z θ p)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' (hF_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_finset_prod_le_one _ hf_nonneg hf_le_one (Z θ p))
  have hG_cont (θ : ℝ) (i : ι) := continuous_prodGrad_comp hf_smooth (hZ_cont θ) i
  have hG_bdd (θ : ℝ) (i : ι) (p : (ι → ℝ) × (ι → ℝ)) :=
    abs_prodGrad_le hf_nonneg hf_le_one hB₁ i (Z θ p)
  have hdom_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ∑ i : ι, B₁ i * (|X i p.1| + |Y i p.2|)) (μ.prod μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (((integrable_abs_linear_pi_stdGaussian (A i)).comp_fst (ν := μ)).add
        ((integrable_abs_linear_pi_stdGaussian (B i)).comp_snd (μ := μ))).const_mul (B₁ i)
  let F' (θ : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
    ∑ i : ι, prodGrad f i (Z θ p) * (-Real.sin θ * X i p.1 + Real.cos θ * Y i p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ.prod μ)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_finset_sum_univ fun i ↦ (hG_cont θ i).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hdom_int
      (ae_of_all _ fun p t _ ↦ ?_)).2
    · rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      have hcomb : |-Real.sin t * X i p.1 + Real.cos t * Y i p.2| ≤ |X i p.1| + |Y i p.2| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one t))
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one t))
      exact mul_le_mul (hG_bdd t i p) hcomb (abs_nonneg _) (le_trans (abs_nonneg _) (hB₁ i 0))
    · have hf_diff (i : ι) : HasDerivAt (fun s ↦ f i (Z s p i))
          (deriv (f i) (Z t p i) * (-Real.sin t * X i p.1 + Real.cos t * Y i p.2)) t :=
        (((hf_smooth i).differentiable (by decide) (Z t p i)).hasDerivAt).comp t
          (((Real.hasDerivAt_cos t).mul_const (X i p.1)).add
            ((Real.hasDerivAt_sin t).mul_const (Y i p.2)))
      refine (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hf_diff i).congr_deriv ?_
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [prodGrad]; ring
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv φ θ := by
    rw [(hderiv_φ θ).deriv]
    let BH (i j : ι) : ℝ := if i = j then B₂ i else B₁ i * B₁ j
    have hH_cont (i j : ι) := continuous_prodHess_comp hf_smooth (hZ_cont θ) i j
    have hH_bdd (i j : ι) (p : (ι → ℝ) × (ι → ℝ)) : |prodHess f i j (Z θ p)| ≤ BH i j :=
      abs_prodHess_le hf_nonneg hf_le_one hB₁ hB₂ i j (Z θ p)
    have hquad_int (M : Matrix ι ι ℝ) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        Real.sin θ * Real.cos θ * ∑ i : ι, ∑ j : ι, M i j * prodHess f i j (Z θ p))
        (μ.prod μ) := by
      refine (integrable_const (|Real.sin θ * Real.cos θ| *
          ∑ i : ι, ∑ j : ι, |M i j| * BH i j)).mono'
        (continuous_const.mul (continuous_finset_sum_univ fun i ↦ continuous_finset_sum_univ
          fun j ↦ continuous_const.mul (hH_cont i j))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hH_bdd i j p) (abs_nonneg _)
    have hlin_int (C : Matrix ι ι ℝ) (π : (ι → ℝ) × (ι → ℝ) → ι → ℝ)
        (hπ_cont : Continuous π) (hπ_int : ∀ a, Integrable (fun p ↦ |π p a|) (μ.prod μ)) :
        Integrable (fun p ↦ ∑ i : ι, ∑ a : ι, C i a * (π p a * prodGrad f i (Z θ p)))
          (μ.prod μ) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        (((hπ_int a).const_mul (B₁ i)).mono'
          (((continuous_apply a).comp hπ_cont).mul (hG_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, mul_comm (B₁ i)]
            exact mul_le_mul_of_nonneg_left (hG_bdd θ i p) (abs_nonneg _))).const_mul (C i a)
    have hY_int := hlin_int B Prod.snd continuous_snd
      fun a ↦ (integrable_abs_eval_pi_stdGaussian a).comp_snd (μ := μ)
    have hX_int := hlin_int A Prod.fst continuous_fst
      fun a ↦ (integrable_abs_eval_pi_stdGaussian a).comp_fst (ν := μ)
    have hF'_eq (p : (ι → ℝ) × (ι → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i : ι, ∑ a : ι, B i a * (p.2 a * prodGrad f i (Z θ p))) -
        Real.sin θ * ∑ i : ι, ∑ a : ι, A i a * (p.1 a * prodGrad f i (Z θ p)) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : ι, ∑ a : ι,
          B i a * (p.2 a * prodGrad f i (Z θ p)) ∂(μ.prod μ) =
        ∫ p, Real.sin θ * Real.cos θ *
          ∑ i : ι, ∑ j : ι, S' i j * prodHess f i j (Z θ p) ∂(μ.prod μ) := by
      rw [integral_prod _ hY_int, ← integral_const_mul, integral_prod _ (hquad_int S')]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_prodGrad_ibp_factor hf_smooth hf_nonneg hf_le_one hB₁ hB₂
        (fun i a ↦ B i a) (fun j ↦ Real.cos θ * X j g) (Real.sin θ)
      have hZeq (h : ι → ℝ) :
          (fun j ↦ Real.sin θ * (∑ a : ι, B j a * h a) + Real.cos θ * X j g) = Z θ (g, h) := by
        funext j; simp [Z, Y, add_comm]
      simp_rw [hZeq, hBB] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : ι, ∑ a : ι,
          A i a * (p.1 a * prodGrad f i (Z θ p)) ∂(μ.prod μ) =
        ∫ p, Real.sin θ * Real.cos θ *
          ∑ i : ι, ∑ j : ι, S i j * prodHess f i j (Z θ p) ∂(μ.prod μ) := by
      rw [integral_prod_symm _ hX_int, ← integral_const_mul, integral_prod_symm _ (hquad_int S)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_prodGrad_ibp_factor hf_smooth hf_nonneg hf_le_one hB₁ hB₂
        (fun i a ↦ A i a) (fun j ↦ Real.sin θ * Y j h) (Real.cos θ)
      have hZeq (g : ι → ℝ) :
          (fun j ↦ Real.cos θ * (∑ a : ι, A j a * g a) + Real.sin θ * Y j h) = Z θ (g, h) := rfl
      simp_rw [hZeq, hAA] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_int.const_mul _) (hX_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hquad_int S') (hquad_int S)]
    refine integral_nonneg fun p ↦ ?_
    dsimp only [Pi.sub_apply]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    refine mul_nonneg (mul_nonneg hsin hcos) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [← sub_mul]
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · dsimp only [prodHess]; simp only [hij, ↓reduceIte]
      have hdiff_nn : 0 ≤ S' i j - S i j := sub_nonneg.mpr (hoff i j hij)
      have hprod_nn : 0 ≤ ∏ k ∈ (Finset.univ.erase i).erase j, f k (Z θ p k) :=
        Finset.prod_nonneg fun k _ ↦ hf_nonneg k _
      have hder_nn : 0 ≤ deriv (f i) (Z θ p i) * deriv (f j) (Z θ p j) :=
        mul_nonneg_of_nonpos_of_nonpos (hf_deriv_nonpos i _) (hf_deriv_nonpos j _)
      rw [mul_assoc]
      exact mul_nonneg hdiff_nn (mul_nonneg hprod_nn hder_nn)
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, F (fun i ↦ X i g) ∂μ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, F (fun i ↦ Y i h) ∂μ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rw [integral_prod_multivariateGaussian_eq_pi S hf_cont,
    integral_prod_multivariateGaussian_eq_pi S' hf_cont]
  rwa [hφ0, hφpi] at h0le

end KahaneSeparable

/-! ### Smooth Monotone Quintic Unit-Step Spline and Orthant Comparison -/

section OrthantComparison

private lemma hasDerivAt_piecewise_unit {p p' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hp : ∀ t, HasDerivAt p (p' t) t)
    (hp0 : p 0 = c₀) (hp1 : p 1 = c₁) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ 0 then c₀ else if 1 ≤ s then c₁ else p s)
      (if t ≤ 0 then 0 else if 1 ≤ t then 0 else p' t) t := by
  set g : ℝ → ℝ := fun s ↦ if s ≤ 0 then c₀ else if 1 ≤ s then c₁ else p s
  by_cases hlt0 : t < 0
  · simp only [hlt0.le, ↓reduceIte]
    exact (hasDerivAt_const t c₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt0) fun s hs ↦ by simp [g, hs.le])
  · by_cases hgt1 : 1 < t
    · simp only [show ¬ t ≤ 0 by linarith, hgt1.le, ↓reduceIte]
      exact (hasDerivAt_const t c₁).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt1) fun s hs ↦ by
          simp [g, not_le.mpr (lt_trans zero_lt_one hs), hs.le])
    · by_cases ht0 : t = 0
      · subst ht0; simp only [le_rfl, ↓reduceIte]
        have hL : HasDerivWithinAt g 0 (Iic 0) 0 :=
          (hasDerivWithinAt_const 0 (Iic 0) c₀).congr (fun s hs ↦ by simp [g, hs.out]) (by simp [g])
        have hR : HasDerivWithinAt g 0 (Ici 0) 0 := by
          have hev : g =ᶠ[𝓝[Ici (0 : ℝ)] 0] p := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one),
              self_mem_nhdsWithin] with s hs1 hs0
            rcases eq_or_lt_of_le hs0 with rfl | hpos
            · simp [g, hp0]
            · simp [g, not_le.mpr hpos, not_le.mpr hs1]
          exact (hp'0 ▸ (hp 0).hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq hev
            (by simp [g, hp0])
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]; exact hL.union hR
      · by_cases ht1 : t = 1
        · subst ht1; simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, le_rfl, ↓reduceIte]
          have hR : HasDerivWithinAt g 0 (Ici 1) 1 :=
            (hasDerivWithinAt_const 1 (Ici 1) c₁).congr
              (fun s hs ↦ by simp [g, not_le.mpr (lt_of_lt_of_le zero_lt_one hs.out), hs.out])
              (by simp [g])
          have hL : HasDerivWithinAt g 0 (Iic 1) 1 := by
            have hev : g =ᶠ[𝓝[Iic (1 : ℝ)] 1] p := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one),
                self_mem_nhdsWithin] with s hs0 hs1
              rcases eq_or_lt_of_le hs1 with h1 | hlt
              · subst h1; simp [g, hp1]
              · simp [g, not_le.mpr hs0, not_le.mpr hlt]
            exact (hp'1 ▸ (hp 1).hasDerivWithinAt (s := Iic 1)).congr_of_eventuallyEq hev
              (by simp [g, hp1])
          rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]; exact hL.union hR
        · have ht_mem : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne (le_of_not_gt hlt0) (Ne.symm ht0),
             lt_of_le_of_ne (le_of_not_gt hgt1) ht1⟩
          simp only [not_le.mpr ht_mem.1, not_le.mpr ht_mem.2, ↓reduceIte]
          exact (hp t).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs ↦ by
              simp [g, not_le.mpr hs.1, not_le.mpr hs.2])

private def slepianStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if 1 ≤ u then 0 else 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5

private def slepianStepDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else -30 * u ^ 2 * (1 - u) ^ 2

private def slepianStepDeriv2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else -60 * u * (1 - u) * (1 - 2 * u)

private lemma slepianStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : slepianStep u = 1 := by
  simp [slepianStep, hu]

private lemma slepianStep_of_one_le {u : ℝ} (hu : 1 ≤ u) : slepianStep u = 0 := by
  have hnot : ¬ u ≤ 0 := by linarith
  simp [slepianStep, hnot, hu]

private lemma slepianStepDeriv_nonpos (u : ℝ) : slepianStepDeriv u ≤ 0 := by
  unfold slepianStepDeriv
  split_ifs <;> nlinarith [sq_nonneg (u * (1 - u))]

private lemma abs_slepianStepDeriv_le (u : ℝ) : |slepianStepDeriv u| ≤ 2 := by
  unfold slepianStepDeriv
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hprod : 0 ≤ u * (1 - u) ∧ u * (1 - u) ≤ 1 / 4 :=
      ⟨by nlinarith, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
    have hsq : (u * (1 - u)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hprod.1 hprod.2 2
    rw [show -30 * u ^ 2 * (1 - u) ^ 2 = -(30 * (u * (1 - u)) ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    nlinarith

private lemma abs_slepianStepDeriv2_le (u : ℝ) : |slepianStepDeriv2 u| ≤ 15 := by
  unfold slepianStepDeriv2
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hprod : 0 ≤ u * (1 - u) ∧ u * (1 - u) ≤ 1 / 4 :=
      ⟨by nlinarith, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
    have h2 : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show -60 * u * (1 - u) * (1 - 2 * u) = -(60 * (u * (1 - u)) * (1 - 2 * u)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by nlinarith)]
    nlinarith

private lemma hasDerivAt_slepianStep (u : ℝ) :
    HasDerivAt slepianStep (slepianStepDeriv u) u := by
  unfold slepianStep slepianStepDeriv
  exact hasDerivAt_piecewise_unit (c₀ := 1) (c₁ := 0)
    (p' := fun s ↦ -30 * s ^ 2 * (1 - s) ^ 2)
    (fun s ↦ ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 3 s).const_mul 10)).add
      ((hasDerivAt_pow 4 s).const_mul 15)).sub ((hasDerivAt_pow 5 s).const_mul 6)).congr_deriv
      (by ring))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private lemma hasDerivAt_slepianStepDeriv (u : ℝ) :
    HasDerivAt slepianStepDeriv (slepianStepDeriv2 u) u := by
  unfold slepianStepDeriv slepianStepDeriv2
  exact hasDerivAt_piecewise_unit (c₀ := 0) (c₁ := 0)
    (p' := fun s ↦ -60 * s * (1 - s) * (1 - 2 * s))
    (fun s ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact (((hasDerivAt_pow 2 s).const_mul (-30)).mul (hsub.pow 2)).congr_deriv
        (by dsimp only [Pi.pow_apply]; ring))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private lemma continuous_slepianStepDeriv2 : Continuous slepianStepDeriv2 := by
  unfold slepianStepDeriv2
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id ?_
    intro x hx; rw [← hx]; norm_num
  · intro x hx; rw [hx]; norm_num

private lemma contDiff_slepianStep : ContDiff ℝ 2 slepianStep := by
  have hd1 : deriv slepianStep = slepianStepDeriv :=
    funext fun u ↦ (hasDerivAt_slepianStep u).deriv
  have hd2 : deriv slepianStepDeriv = slepianStepDeriv2 :=
    funext fun u ↦ (hasDerivAt_slepianStepDeriv u).deriv
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) slepianStep
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_slepianStep u).differentiableAt, by simp, ?_⟩
  rw [hd1, contDiff_one_iff_deriv]
  exact ⟨fun u ↦ (hasDerivAt_slepianStepDeriv u).differentiableAt,
    hd2 ▸ continuous_slepianStepDeriv2⟩

private lemma antitone_slepianStep : Antitone slepianStep :=
  antitone_of_deriv_nonpos (fun u ↦ (hasDerivAt_slepianStep u).differentiableAt)
    fun u ↦ by rw [(hasDerivAt_slepianStep u).deriv]; exact slepianStepDeriv_nonpos u

private lemma slepianStep_nonneg (u : ℝ) : 0 ≤ slepianStep u := by
  by_cases hu : 1 ≤ u
  · rw [slepianStep_of_one_le hu]
  · exact (slepianStep_of_one_le le_rfl).symm ▸ antitone_slepianStep (le_of_not_ge hu)

private lemma slepianStep_le_one (u : ℝ) : slepianStep u ≤ 1 := by
  by_cases hu : u ≤ 0
  · rw [slepianStep_of_nonpos hu]
  · exact (slepianStep_of_nonpos le_rfl).symm ▸ antitone_slepianStep (le_of_not_ge hu)

private lemma measurableSet_lowerOrthant {ι : Type*} [Countable ι] (t : ι → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} := by
  have h_eq : {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} =
      ⋂ i : ι, {x : EuclideanSpace ℝ ι | x i ≤ t i} := by ext x; simp
  rw [h_eq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (PiLp.continuous_apply 2 _ i).measurable
    measurable_const

/-- **Slepian's normal comparison inequality (real-valued lower orthant form)**: if
`S, S' : Matrix ι ι ℝ` are positive semidefinite (possibly singular) with `S i i = S' i i` for all
`i` and `S i j ≤ S' i j` for all `i ≠ j`, then for every threshold vector `t : ι → ℝ`,
`(multivariateGaussian 0 S).real {x | ∀ i, x i ≤ t i} ≤`
`(multivariateGaussian 0 S').real {x | ∀ i, x i ≤ t i}`. -/
theorem multivariateGaussian_real_orthant_le_of_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hdiag : ∀ i : ι, S i i = S' i i)
    (hoff : ∀ i j : ι, i ≠ j → S i j ≤ S' i j) (t : ι → ℝ) :
    (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ t i} ≤
      (multivariateGaussian 0 S').real {x | ∀ i, x i ≤ t i} := by
  set K : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ≤ t i}
  have hK_meas : MeasurableSet K := measurableSet_lowerOrthant t
  let fm (m : ℕ) (i : ι) (u : ℝ) : ℝ := slepianStep ((u - t i) * ((m : ℝ) + 1))
  let Fm (m : ℕ) (x : EuclideanSpace ℝ ι) : ℝ := ∏ i : ι, fm m i (x i)
  have hstep_le (m : ℕ) :
      ∫ x, Fm m x ∂(multivariateGaussian 0 S) ≤ ∫ x, Fm m x ∂(multivariateGaussian 0 S') := by
    set c : ℝ := (m : ℝ) + 1
    have hc : 0 ≤ c := by positivity
    have hlin (i : ι) (u : ℝ) : HasDerivAt (fun s : ℝ ↦ (s - t i) * c) c u := by
      simpa using ((hasDerivAt_id u).sub_const (t i)).mul_const c
    have hder1 (i : ι) (u : ℝ) :
        HasDerivAt (fm m i) (slepianStepDeriv ((u - t i) * c) * c) u := by
      change HasDerivAt (slepianStep ∘ fun s : ℝ ↦ (s - t i) * c)
        (slepianStepDeriv ((u - t i) * c) * c) u
      exact (hasDerivAt_slepianStep ((u - t i) * c)).comp u (hlin i u)
    have hder1_eq (i : ι) : deriv (fm m i) = fun u ↦ slepianStepDeriv ((u - t i) * c) * c :=
      funext fun u ↦ (hder1 i u).deriv
    have hder2 (i : ι) (u : ℝ) :
        HasDerivAt (deriv (fm m i)) (slepianStepDeriv2 ((u - t i) * c) * c * c) u := by
      rw [hder1_eq i]
      have hcomp : HasDerivAt (fun v : ℝ ↦ slepianStepDeriv ((v - t i) * c))
          (slepianStepDeriv2 ((u - t i) * c) * c) u := by
        change HasDerivAt (slepianStepDeriv ∘ fun s : ℝ ↦ (s - t i) * c)
          (slepianStepDeriv2 ((u - t i) * c) * c) u
        exact (hasDerivAt_slepianStepDeriv ((u - t i) * c)).comp u (hlin i u)
      exact hcomp.mul_const c
    refine multivariateGaussian_integral_prod_le_of_cov_le hS hS' hdiag hoff
      (fun i ↦ contDiff_slepianStep.comp ((contDiff_id.sub contDiff_const).mul contDiff_const))
      (fun _ _ ↦ slepianStep_nonneg _) (fun _ _ ↦ slepianStep_le_one _)
      (fun i u ↦ by
        rw [(hder1 i u).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (slepianStepDeriv_nonpos _) hc)
      (fun i ↦ ⟨2 * c, fun u ↦ by
        rw [(hder1 i u).deriv, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_right (abs_slepianStepDeriv_le _) hc⟩)
      (fun i ↦ ⟨15 * c * c, fun u ↦ by
        rw [(hder2 i u).deriv, abs_mul, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_slepianStepDeriv2_le _) hc) hc⟩)
  have hpt (x : EuclideanSpace ℝ ι) :
      Tendsto (fun m : ℕ ↦ Fm m x) atTop (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) x)) := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
      exact (Finset.prod_eq_one fun i _ ↦ slepianStep_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx i)) (by positivity))).symm
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ i₀ : ι, t i₀ < x i₀ := by by_contra hall; push Not at hall; exact hx hall
      obtain ⟨i₀, hi₀⟩ := hex
      have hδ : 0 < x i₀ - t i₀ := sub_pos.mpr hi₀
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x i₀ - t i₀))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) (slepianStep_of_one_le ?_)
      have hm_gt : 1 / (x i₀ - t i₀) ≤ (m : ℝ) + 1 := by
        have hN_le : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        linarith
      exact mul_comm ((m : ℝ) + 1) (x i₀ - t i₀) ▸ (div_le_iff₀ hδ).mp hm_gt
  have htend (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] :
      Tendsto (fun m : ℕ ↦ ∫ x, Fm m x ∂ν) atTop (𝓝 (ν.real K)) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (continuous_finset_prod _ fun i _ ↦
        contDiff_slepianStep.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (integrable_const (μ := ν) (1 : ℝ))
      (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_finset_prod_le_one _ (fun _ _ ↦ slepianStep_nonneg _)
          (fun _ _ ↦ slepianStep_le_one _) _)
      (ae_of_all _ hpt)
    rwa [integral_indicator_const 1 hK_meas, smul_eq_mul, mul_one] at h
  exact le_of_tendsto_of_tendsto (htend (multivariateGaussian 0 S))
    (htend (multivariateGaussian 0 S')) (Eventually.of_forall hstep_le)

/-- **Slepian's normal comparison inequality (lower orthants)**: if `S, S' : Matrix ι ι ℝ` are
positive semidefinite (possibly singular) with `S i i = S' i i` for all `i` and `S i j ≤ S' i j`
for all `i ≠ j`, then for every threshold vector `t : ι → ℝ`,
`multivariateGaussian 0 S {x | ∀ i, x i ≤ t i} ≤`
`multivariateGaussian 0 S' {x | ∀ i, x i ≤ t i}`. -/
theorem multivariateGaussian_orthant_le_of_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hdiag : ∀ i : ι, S i i = S' i i)
    (hoff : ∀ i j : ι, i ≠ j → S i j ≤ S' i j) (t : ι → ℝ) :
    multivariateGaussian 0 S {x | ∀ i, x i ≤ t i} ≤
      multivariateGaussian 0 S' {x | ∀ i, x i ≤ t i} := by
  have hreal := multivariateGaussian_real_orthant_le_of_cov_le hS hS' hdiag hoff t
  rw [← ENNReal.ofReal_toReal (measure_ne_top (multivariateGaussian 0 S) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (multivariateGaussian 0 S') _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Slepian's normal comparison inequality (upper orthants)**: if `S, S' : Matrix ι ι ℝ` are
positive semidefinite (possibly singular) with `S i i = S' i i` for all `i` and `S i j ≤ S' i j`
for all `i ≠ j`, then for every threshold vector `t : ι → ℝ`,
`multivariateGaussian 0 S {x | ∀ i, t i ≤ x i} ≤`
`multivariateGaussian 0 S' {x | ∀ i, t i ≤ x i}`. -/
theorem multivariateGaussian_upperOrthant_le_of_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hdiag : ∀ i : ι, S i i = S' i i)
    (hoff : ∀ i j : ι, i ≠ j → S i j ≤ S' i j) (t : ι → ℝ) :
    multivariateGaussian 0 S {x | ∀ i, t i ≤ x i} ≤
      multivariateGaussian 0 S' {x | ∀ i, t i ≤ x i} := by
  have hU_meas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, t i ≤ x i} := by
    have h_eq : {x : EuclideanSpace ℝ ι | ∀ i, t i ≤ x i} =
        ⋂ i : ι, {x : EuclideanSpace ℝ ι | t i ≤ x i} := by ext x; simp
    rw [h_eq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
      (PiLp.continuous_apply 2 _ i).measurable
  have hpre : (fun x : EuclideanSpace ℝ ι ↦ -x) ⁻¹' {x | ∀ i, t i ≤ x i} =
      {x | ∀ i, x i ≤ -t i} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, PiLp.neg_apply]
    exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hneg (M : Matrix ι ι ℝ) : multivariateGaussian 0 M {x | ∀ i, t i ≤ x i} =
      multivariateGaussian 0 M {x | ∀ i, x i ≤ -t i} := by
    conv_lhs => rw [← IsGaussian.map_neg_eq_self (multivariateGaussian 0 M)
      integral_id_multivariateGaussian, Measure.map_apply measurable_neg hU_meas, hpre]
  rw [hneg S, hneg S']
  exact multivariateGaussian_orthant_le_of_cov_le hS hS' hdiag hoff (-t)

end OrthantComparison

/-! ### Random-Vector (`HasGaussianLaw`) Forms, Maxima, and Expected Maxima -/

section RandomVectorSlepian

private lemma HasGaussianLaw.map_eq_multivariateGaussian_zero {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P)
    (hmean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) :
    P.map X = multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    ext i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := P.map X))
    simp only [EuclideanSpace.coe_proj] at hproj
    rw [← hproj, integral_map hX.aemeasurable (PiLp.continuous_apply 2 _ i).aestronglyMeasurable,
      hmean i, PiLp.zero_apply]
  apply IsGaussian.ext
  · simp only [id_eq, hmap_mean, integral_id_multivariateGaussian]
  · ext u w
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map X) IsGaussian.memLp_two_id u w,
      covarianceBilin_multivariateGaussian hS]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma covMatrix_map_apply_eq_cov {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) (i j : ι) :
    TauCeti.covMatrix (P.map X) i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by
  cases nonempty_fintype ι
  rw [TauCeti.covMatrix_apply, covariance_map
    (PiLp.continuous_apply 2 _ i).aestronglyMeasurable
    (PiLp.continuous_apply 2 _ j).aestronglyMeasurable hX]
  rfl

/-- **Random-vector Slepian's inequality (real-valued probability form)**: if
`X : Ω → EuclideanSpace ℝ ι` and `Y : Ω' → EuclideanSpace ℝ ι` have centered Gaussian laws with
matching coordinate variances and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` for all `i ≠ j`,
then `P.real {ω | ∀ i, X ω i ≤ t i} ≤ P'.real {ω' | ∀ i, Y ω' i ≤ t i}` for every `t : ι → ℝ`. -/
theorem HasGaussianLaw.measureReal_forall_le_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P'])
    (t : ι → ℝ) :
    P.real {ω | ∀ i, X ω i ≤ t i} ≤ P'.real {ω' | ∀ i, Y ω' i ≤ t i} := by
  classical
  cases nonempty_fintype ι
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have : IsGaussian (P'.map Y) := hY.isGaussian_map
  have hS := TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id
  have hS' := TauCeti.posSemidef_covMatrix (P'.map Y) IsGaussian.memLp_two_id
  have hK_meas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} :=
    measurableSet_lowerOrthant t
  have hdiag (i : ι) : TauCeti.covMatrix (P.map X) i i = TauCeti.covMatrix (P'.map Y) i i := by
    have hXi : AEMeasurable (fun ω ↦ X ω i) P :=
      (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable hX.aemeasurable
    have hYi : AEMeasurable (fun ω' ↦ Y ω' i) P' :=
      (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable hY.aemeasurable
    rw [covMatrix_map_apply_eq_cov hX.aemeasurable, covMatrix_map_apply_eq_cov hY.aemeasurable,
      covariance_self hXi, covariance_self hYi, hvar i]
  have hoff (i j : ι) (hij : i ≠ j) :
      TauCeti.covMatrix (P.map X) i j ≤ TauCeti.covMatrix (P'.map Y) i j := by
    rw [covMatrix_map_apply_eq_cov hX.aemeasurable, covMatrix_map_apply_eq_cov hY.aemeasurable]
    exact hcov i j hij
  have hX_pre : {ω | ∀ i, X ω i ≤ t i} = X ⁻¹' {x | ∀ i, x i ≤ t i} := rfl
  have hY_pre : {ω' | ∀ i, Y ω' i ≤ t i} = Y ⁻¹' {x | ∀ i, x i ≤ t i} := rfl
  rw [hX_pre, hY_pre, ← map_measureReal_apply_of_aemeasurable hX.aemeasurable hK_meas,
    ← map_measureReal_apply_of_aemeasurable hY.aemeasurable hK_meas,
    hX.map_eq_multivariateGaussian_zero hX_mean, hY.map_eq_multivariateGaussian_zero hY_mean]
  exact multivariateGaussian_real_orthant_le_of_cov_le hS hS' hdiag hoff t

/-- **Random-vector Slepian's inequality (`ℝ≥0∞` measure form)**: if `X : Ω → EuclideanSpace ℝ ι`
and `Y : Ω' → EuclideanSpace ℝ ι` have centered Gaussian laws with matching coordinate variances
and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` for all `i ≠ j`, then
`P {ω | ∀ i, X ω i ≤ t i} ≤ P' {ω' | ∀ i, Y ω' i ≤ t i}` for every `t : ι → ℝ`. -/
theorem HasGaussianLaw.measure_forall_le_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P'])
    (t : ι → ℝ) :
    P {ω | ∀ i, X ω i ≤ t i} ≤ P' {ω' | ∀ i, Y ω' i ≤ t i} := by
  cases nonempty_fintype ι
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
  have hreal := hX.measureReal_forall_le_of_cov_le hY hX_mean hY_mean hvar hcov t
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← ENNReal.ofReal_toReal (measure_ne_top P' _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma sSup_range_eq_finset_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    sSup (Set.range z) = Finset.univ.sup' Finset.univ_nonempty z :=
  le_antisymm
    (csSup_le (Set.range_nonempty z)
      (by rintro _ ⟨i, rfl⟩; exact Finset.le_sup' z (Finset.mem_univ i)))
    (Finset.sup'_le _ _ fun i _ ↦ le_csSup (Set.finite_range z).bddAbove ⟨i, rfl⟩)

/-- **Slepian's inequality for the distribution of the coordinate maximum**: for nonempty finite `ι`
and centered Gaussian random vectors `X, Y` on `EuclideanSpace ℝ ι` with matching coordinate
variances and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` (`i ≠ j`),
`P.real {ω | sSup (Set.range fun i ↦ X ω i) ≤ t} ≤`
`P'.real {ω' | sSup (Set.range fun i ↦ Y ω' i) ≤ t}` for every `t : ℝ`. -/
theorem HasGaussianLaw.measureReal_sSup_range_le_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι] [Nonempty ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P'])
    (t : ℝ) :
    P.real {ω | sSup (Set.range fun i ↦ X ω i) ≤ t} ≤
      P'.real {ω' | sSup (Set.range fun i ↦ Y ω' i) ≤ t} := by
  cases nonempty_fintype ι
  have heq_X : {ω | sSup (Set.range fun i ↦ X ω i) ≤ t} = {ω | ∀ i, X ω i ≤ t} := by
    ext ω; simp [sSup_range_eq_finset_sup', Finset.sup'_le_iff]
  have heq_Y : {ω' | sSup (Set.range fun i ↦ Y ω' i) ≤ t} = {ω' | ∀ i, Y ω' i ≤ t} := by
    ext ω'; simp [sSup_range_eq_finset_sup', Finset.sup'_le_iff]
  rw [heq_X, heq_Y]
  exact hX.measureReal_forall_le_of_cov_le hY hX_mean hY_mean hvar hcov fun _ ↦ t

/-- **Slepian's inequality for expected maxima**: for nonempty finite `ι` and centered Gaussian
random vectors `X : Ω → EuclideanSpace ℝ ι` and `Y : Ω' → EuclideanSpace ℝ ι` with matching
coordinate variances and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` (`i ≠ j`),
`∫ ω', sSup (Set.range fun i ↦ Y ω' i) ∂P' ≤ ∫ ω, sSup (Set.range fun i ↦ X ω i) ∂P`. -/
theorem HasGaussianLaw.integral_sSup_range_ge_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι] [Nonempty ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P']) :
    ∫ ω', sSup (Set.range fun i ↦ Y ω' i) ∂P' ≤
      ∫ ω, sSup (Set.range fun i ↦ X ω i) ∂P := by
  cases nonempty_fintype ι
  set ν : Measure (EuclideanSpace ℝ ι) := P.map X
  set ν' : Measure (EuclideanSpace ℝ ι) := P'.map Y
  have : IsGaussian ν := hX.isGaussian_map
  have : IsGaussian ν' := hY.isGaussian_map
  let M (z : EuclideanSpace ℝ ι) : ℝ := sSup (Set.range fun i ↦ z i)
  have hM_cont : Continuous M := by
    dsimp only [M]; simp_rw [sSup_range_eq_finset_sup']
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ PiLp.continuous_apply 2 _ i
  have hM_int (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ₀] : Integrable M μ₀ := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      ((IsGaussian.memLp_dual μ₀ (EuclideanSpace.proj i) 2 (by simp)).integrable one_le_two).norm)
      |>.mono' hM_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [M]; rw [Real.norm_eq_abs, sSup_range_eq_finset_sup']
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ z i
    rw [hi₀]
    exact Finset.single_le_sum (f := fun i ↦ |z i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
  have hcdf_le (t : ℝ) : ν {z | M z ≤ t} ≤ ν' {z | M z ≤ t} := by
    have hM_meas : MeasurableSet {z : EuclideanSpace ℝ ι | M z ≤ t} :=
      (isClosed_le hM_cont continuous_const).measurableSet
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable hM_meas,
      Measure.map_apply_of_aemeasurable hY.aemeasurable hM_meas]
    have heq_X : X ⁻¹' {z | M z ≤ t} = {ω | ∀ i, X ω i ≤ t} := by
      ext ω; simp [M, sSup_range_eq_finset_sup', Finset.sup'_le_iff]
    have heq_Y : Y ⁻¹' {z | M z ≤ t} = {ω' | ∀ i, Y ω' i ≤ t} := by
      ext ω'; simp [M, sSup_range_eq_finset_sup', Finset.sup'_le_iff]
    rw [heq_X, heq_Y]
    exact hX.measure_forall_le_of_cov_le hY hX_mean hY_mean hvar hcov fun _ ↦ t
  let Mp (z : EuclideanSpace ℝ ι) : ℝ := max (M z) 0
  let Mn (z : EuclideanSpace ℝ ι) : ℝ := max (-M z) 0
  have hM_ν : Integrable M ν := hM_int ν
  have hM_ν' : Integrable M ν' := hM_int ν'
  have hMp_ν : Integrable Mp ν := hM_ν.pos_part
  have hMp_ν' : Integrable Mp ν' := hM_ν'.pos_part
  have hMn_ν : Integrable Mn ν := hM_ν.neg_part
  have hMn_ν' : Integrable Mn ν' := hM_ν'.neg_part
  have hMp_nn (z : EuclideanSpace ℝ ι) : 0 ≤ Mp z := le_max_right (M z) 0
  have hMn_nn (z : EuclideanSpace ℝ ι) : 0 ≤ Mn z := le_max_right (-M z) 0
  have hMp_le : ∫ z, Mp z ∂ν' ≤ ∫ z, Mp z ∂ν := by
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hMp_nn)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hMp_ν' (.of_forall hMp_nn),
      ofReal_integral_eq_lintegral_ofReal hMp_ν (.of_forall hMp_nn),
      lintegral_eq_lintegral_meas_lt ν' (.of_forall hMp_nn) hMp_ν'.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν (.of_forall hMp_nn) hMp_ν.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hset : {z | u < Mp z} = {z | M z ≤ u}ᶜ := by
      ext z; simp only [mem_ofPred_eq, mem_compl_iff, Mp, lt_max_iff]
      exact ⟨fun h ↦ h.elim not_le.mpr fun h0 ↦ by linarith, fun h ↦ Or.inl (lt_of_not_ge h)⟩
    have hmeas_le : MeasurableSet {z | M z ≤ u} :=
      (isClosed_le hM_cont continuous_const).measurableSet
    rw [hset, measure_compl hmeas_le (measure_ne_top ν' _),
      measure_compl hmeas_le (measure_ne_top ν _), measure_univ, measure_univ]
    exact tsub_le_tsub_left (hcdf_le u) 1
  have hMn_le : ∫ z, Mn z ∂ν ≤ ∫ z, Mn z ∂ν' := by
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hMn_nn)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hMn_ν (.of_forall hMn_nn),
      ofReal_integral_eq_lintegral_ofReal hMn_ν' (.of_forall hMn_nn),
      lintegral_eq_lintegral_meas_lt ν (.of_forall hMn_nn) hMn_ν.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν' (.of_forall hMn_nn) hMn_ν'.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    let Sseq (n : ℕ) : Set (EuclideanSpace ℝ ι) := {z | M z ≤ -u - ((n : ℝ) + 1)⁻¹}
    have hmono_S : Monotone Sseq := fun m n hmn z hz ↦ by
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      change M z ≤ -u - ((n : ℝ) + 1)⁻¹
      have hz' : M z ≤ -u - ((m : ℝ) + 1)⁻¹ := hz
      linarith
    have hunion : {z | u < Mn z} = ⋃ n : ℕ, Sseq n := by
      ext z; simp only [mem_ofPred_eq, mem_iUnion, Mn, lt_max_iff, Sseq]
      constructor
      · rintro (h | h)
        · have hδ : 0 < -u - M z := by linarith
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-u - M z))
          refine ⟨n, ?_⟩
          have hlt : ((n : ℝ) + 1)⁻¹ < -u - M z := by
            rw [one_div] at hn; exact inv_lt_of_inv_lt₀ hδ (by linarith)
          linarith
        · linarith
      · rintro ⟨n, hn⟩
        have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        exact Or.inl (by linarith)
    rw [hunion, hmono_S.measure_iUnion, hmono_S.measure_iUnion]
    exact iSup_mono fun n ↦ hcdf_le (-u - ((n : ℝ) + 1)⁻¹)
  have hsplit (μ₀ : Measure (EuclideanSpace ℝ ι)) (hInt : Integrable M μ₀) :
      ∫ z, M z ∂μ₀ = ∫ z, Mp z ∂μ₀ - ∫ z, Mn z ∂μ₀ := by
    rw [← integral_sub hInt.pos_part hInt.neg_part]
    exact integral_congr_ae (ae_of_all _ fun z ↦ (max_zero_sub_max_neg_zero_eq_self (M z)).symm)
  change ∫ ω', M (Y ω') ∂P' ≤ ∫ ω, M (X ω) ∂P
  rw [← integral_map hY.aemeasurable hM_cont.aestronglyMeasurable,
    ← integral_map hX.aemeasurable hM_cont.aestronglyMeasurable,
    hsplit ν' hM_ν', hsplit ν hM_ν]
  linarith

end RandomVectorSlepian

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma gaussianReal_zero_one_Iic_zero :
    gaussianReal 0 1 (Set.Iic (0 : ℝ)) = 1 / 2 := by
  have hreal : (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) _), ← measureReal_def, hreal,
    ENNReal.ofReal_div_of_pos two_pos]
  simp

private lemma multivariateGaussian_one_orthant_zero {n : ℕ} :
    multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) {x | ∀ i, x i ≤ 0} =
      (1 / 2 : ℝ≥0∞) ^ n := by
  have hK_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ≤ 0} :=
    measurableSet_lowerOrthant fun _ ↦ 0
  have hpre : (WithLp.toLp 2) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ≤ 0} =
      Set.univ.pi fun _ : Fin n ↦ Set.Iic (0 : ℝ) := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, mem_Iic]
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  simp only [PiLp.zero_apply]
  rw [Measure.map_apply (by fun_prop) hK_meas, hpre, Measure.pi_pi]
  simp [gaussianReal_zero_one_Iic_zero]

private lemma posSemidef_allOnes_fin_two :
    (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)).PosSemidef := by
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ : L * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Lᵀ = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
    ext i j; simp [L, Matrix.mul_apply]
  rw [← hJ, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same L

private lemma multivariateGaussian_allOnes_fin_two_orthant_zero :
    multivariateGaussian 0 (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) {x | ∀ i, x i ≤ 0} = 1 / 2 := by
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ : L * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Lᵀ = J₂ := by
    ext i j; simp [L, J₂, Matrix.mul_apply]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 1)) Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, hJ] at hmap
  have hK_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ≤ 0} :=
    measurableSet_lowerOrthant fun _ ↦ 0
  have hL_meas :
      Measurable (L.toEuclideanLin : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hpre : (L.toEuclideanLin) ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ≤ 0} =
      {y : EuclideanSpace ℝ (Fin 1) | ∀ j, y j ≤ 0} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, Fin.forall_fin_two, Fin.forall_fin_one]
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  change multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} = 1 / 2
  rw [← hmap, Measure.map_apply hL_meas hK_meas, hpre, multivariateGaussian_one_orthant_zero,
    pow_one]

/-- **Bivariate benchmark witness for Slepian's inequality**: on `Fin 2`, `1` and the rank-one
all-ones matrix `J₂ = Matrix.of fun _ _ ↦ 1` are positive semidefinite with matching diagonal
variances `1` and `1 i j ≤ J₂ i j` (`i ≠ j`), and satisfy
`multivariateGaussian 0 1 {x | ∀ i, x i ≤ 0} = 1 / 4 < 1 / 2 =`
`multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0}`. -/
theorem slepian_fin_two_witness :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧ J₂.PosSemidef ∧
      (∀ i : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i i = J₂ i i) ∧
      (∀ i j : Fin 2, i ≠ j → (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ J₂ i j) ∧
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) {x | ∀ i, x i ≤ 0} = 1 / 4 ∧
      multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} = 1 / 2 ∧
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) {x | ∀ i, x i ≤ 0} <
        multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} := by
  intro J₂
  have h1 : multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) {x | ∀ i, x i ≤ 0} = 1 / 4 := by
    rw [multivariateGaussian_one_orthant_zero, sq, one_div, ← ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have h2 : multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} = 1 / 2 :=
    multivariateGaussian_allOnes_fin_two_orthant_zero
  have hlt : (1 / 4 : ℝ≥0∞) < 1 / 2 := by
    rw [one_div, one_div, ENNReal.inv_lt_inv]
    norm_num
  exact ⟨Matrix.PosSemidef.one, posSemidef_allOnes_fin_two, fun i ↦ by simp [J₂],
    fun i j hij ↦ by simp [J₂, Matrix.one_apply_ne hij], h1, h2, h1.symm ▸ h2.symm ▸ hlt⟩

/-- **Sharpness witness for the off-diagonal covariance hypothesis**: on `Fin 2`, `S = J₂` and
`S' = 1` are positive semidefinite with equal diagonal entries `S i i = S' i i = 1`, fail
`S i j ≤ S' i j` off the diagonal, and strictly violate the orthant inequality
(`1 / 2 > 1 / 4`). -/
theorem slepian_offDiag_sharpness_witness :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    J₂.PosSemidef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      (∀ i : Fin 2, J₂ i i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i i) ∧
      ¬ (∀ i j : Fin 2, i ≠ j → J₂ i j ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) {x | ∀ i, x i ≤ 0} <
        multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} := by
  intro J₂
  obtain ⟨hI_psd, hJ_psd, hdiag, _, _, _, hlt⟩ := slepian_fin_two_witness
  refine ⟨hJ_psd, hI_psd, fun i ↦ (hdiag i).symm, ?_, hlt⟩
  intro hoff
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have h01 := hoff 0 1 hne
  simp only [J₂, Matrix.of_apply, Matrix.one_apply_ne hne] at h01
  linarith

/-- **Sharpness witness for the equal-diagonal-variance hypothesis**: on `Fin 1`, `S = 0` and
`S' = 1` are positive semidefinite and vacuously satisfy `S i j ≤ S' i j` for `i ≠ j` (and even
`S ≤ S'` entrywise and in the Loewner order), yet unequal diagonal variances reverse the orthant
inequality at `t = 0` (`1 > 1 / 2`). -/
theorem slepian_diag_sharpness_witness :
    (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
      (∀ i j : Fin 1, i ≠ j →
        (0 : Matrix (Fin 1) (Fin 1) ℝ) i j ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j) ∧
      ¬ (∀ i : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℝ) i i = (1 : Matrix (Fin 1) (Fin 1) ℝ) i i) ∧
      multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} = 1 ∧
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} = 1 / 2 ∧
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} <
        multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} := by
  have h0_orth :
      multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} = 1 := by
    rw [TauCeti.Probability.multivariateGaussian_zero_right,
      Measure.dirac_apply' 0 (measurableSet_lowerOrthant fun _ ↦ 0)]
    exact Set.indicator_of_mem (fun _ ↦ le_rfl) 1
  have h1_orth :
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} = 1 / 2 := by
    rw [multivariateGaussian_one_orthant_zero, pow_one]
  have hlt : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [one_div, ENNReal.inv_lt_one]
    norm_num
  exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun h ↦ by simpa using h 0, h0_orth, h1_orth, h1_orth.symm ▸ h0_orth.symm ▸ hlt⟩

end Witnesses

end ProbabilityTheory
