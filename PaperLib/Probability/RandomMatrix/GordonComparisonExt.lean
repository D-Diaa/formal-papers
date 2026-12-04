module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.RandomMatrix.GordonMinMaxExt
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Non-Asymptotic Gaussian Matrix Comparison Bounds

Building on Gordon's min–max comparison theorem
(`PaperLib.Probability.RandomMatrix.GordonMinMaxExt`) and Sudakov–Fernique comparison
(`PaperLib.Probability.RandomMatrix.GaussianComparison`), this module formalizes:

1. **Non-asymptotic Gaussian matrix norm comparison bounds**:
   upper and lower bounds for the expected supremum and infimum of `‖G x‖₂` over finite subsets
   `X ⊂ EuclideanSpace ℝ (Fin n)` under `G ~ stdGaussianMatrix m n`, via sphere `η`-nets, chi
   radius moment bounds, and Pisier's finite sub-Gaussian maximal inequality, plus binary `{±1}^n`
   hypercube forms.
2. **Tightness and hypothesis-sharpness witnesses**:
   exact `1 × 1` tightness at `√(2 / π)`, strict counterexamples showing sharpness of both the
   same-row and different-row increment hypotheses in Gordon's theorem, and strict counterexamples
   showing sharpness of `‖x‖ = 1` in the lower bound and `‖x‖ ≤ 1` in the upper bound.

## Main declarations

All public declarations below live in namespace `ProbabilityTheory`:

* `integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le`,
  `integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_stdGaussian`,
  `integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_sqrt_add`.
* `le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix`,
  `le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix_stdGaussian`,
  `sqrt_div_two_sub_sqrt_log_le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix`
  (closed-form `√(m / 2) - √(2 log |X|)` lower bound).
* `integral_sup'_norm_toEuclideanLin_binary_stdGaussianMatrix_le`,
  `le_integral_inf'_norm_toEuclideanLin_binary_stdGaussianMatrix`.
* `hopfield_one_one_witness`, `gordon_same_row_sharpness_witness`,
  `gordon_diff_row_sharpness_witness`, `hopfield_lower_unit_norm_sharpness_witness`,
  `hopfield_upper_unit_ball_sharpness_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Non-asymptotic Gaussian matrix comparison bounds -/

section GaussianMatrixComparison

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma inner_toEuclideanLin_eq_sum {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, G.toEuclideanLin x⟫ = ∑ q : Fin m × Fin n, (y q.1 * x q.2) * G q.1 q.2 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hopfield_sq_sub_le_upper {m n : ℕ} (x₁ x₂ : Fin n → ℝ) (y₁ y₂ : Fin m → ℝ)
    (hy₁ : ‖WithLp.toLp 2 y₁‖ = 1) (hy₂ : ‖WithLp.toLp 2 y₂‖ = 1) :
    ∑ q : Fin m × Fin n, (y₁ q.1 * x₁ q.2 - y₂ q.1 * x₂ q.2) ^ 2 ≤
      ∑ s : Fin m ⊕ Fin n,
        (Sum.elim (fun i ↦ ‖WithLp.toLp 2 x₁‖ * y₁ i) x₁ s -
          Sum.elim (fun i ↦ ‖WithLp.toLp 2 x₂‖ * y₂ i) x₂ s) ^ 2 := by
  let nx₁ := ‖WithLp.toLp 2 x₁‖; let nx₂ := ‖WithLp.toLp 2 x₂‖
  have hsq {d : ℕ} (v : Fin d → ℝ) : ∑ i : Fin d, v i ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hlin {d : ℕ} (c₁ c₂ : ℝ) (v₁ v₂ : Fin d → ℝ) :
      ∑ i : Fin d, (c₁ * v₁ i - c₂ * v₂ i) ^ 2 =
        c₁ ^ 2 * ‖WithLp.toLp 2 v₁‖ ^ 2 + c₂ ^ 2 * ‖WithLp.toLp 2 v₂‖ ^ 2 -
          2 * c₁ * c₂ * ∑ i : Fin d, v₁ i * v₂ i := by
    have hexp (i : Fin d) : (c₁ * v₁ i - c₂ * v₂ i) ^ 2 =
        c₁ ^ 2 * v₁ i ^ 2 + c₂ ^ 2 * v₂ i ^ 2 - (2 * c₁ * c₂) * (v₁ i * v₂ i) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
  have hix : ∑ j : Fin n, x₁ j * x₂ j ≤ nx₁ * nx₂ := by
    simpa [nx₁, nx₂, PiLp.inner_apply, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 x₁) (WithLp.toLp 2 x₂)
  have hiy : ∑ i : Fin m, y₁ i * y₂ i ≤ 1 := by
    simpa [hy₁, hy₂, PiLp.inner_apply, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 y₁) (WithLp.toLp 2 y₂)
  set ix := ∑ j : Fin n, x₁ j * x₂ j; set iy := ∑ i : Fin m, y₁ i * y₂ i
  have hLHS : ∑ q : Fin m × Fin n, (y₁ q.1 * x₁ q.2 - y₂ q.1 * x₂ q.2) ^ 2 =
      nx₁ ^ 2 + nx₂ ^ 2 - 2 * ix * iy := by
    rw [Fintype.sum_prod_type]
    have hexp (i : Fin m) (j : Fin n) : (y₁ i * x₁ j - y₂ i * x₂ j) ^ 2 =
        y₁ i ^ 2 * x₁ j ^ 2 + y₂ i ^ 2 * x₂ j ^ 2 - 2 * (y₁ i * y₂ i * (x₁ j * x₂ j)) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsq, hy₁, hy₂]; ring
  have hRHS : ∑ s : Fin m ⊕ Fin n,
        (Sum.elim (fun i ↦ nx₁ * y₁ i) x₁ s - Sum.elim (fun i ↦ nx₂ * y₂ i) x₂ s) ^ 2 =
      2 * nx₁ ^ 2 + 2 * nx₂ ^ 2 - 2 * nx₁ * nx₂ * iy - 2 * ix := by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 := hlin nx₁ nx₂ y₁ y₂; have h2 := hlin 1 1 x₁ x₂
    simp only [hy₁, hy₂, one_pow, one_mul, mul_one] at h1 h2
    rw [h1, h2]; ring
  rw [hLHS, hRHS]
  have hnonneg : 0 ≤ (nx₁ - nx₂) ^ 2 + 2 * (nx₁ * nx₂ - ix) * (1 - iy) :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hix)) (sub_nonneg.mpr hiy))
  linarith

private lemma hopfield_sq_sub_same {m n : ℕ} (x : Fin n → ℝ) (v₁ v₂ : Fin m → ℝ)
    (hx : ‖WithLp.toLp 2 x‖ = 1) :
    ∑ s : Fin m ⊕ Fin n, (Sum.elim v₁ x s - Sum.elim v₂ x s) ^ 2 =
      ∑ q : Fin m × Fin n, (v₁ q.1 * x q.2 - v₂ q.1 * x q.2) ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero]
  have h2 : ‖WithLp.toLp 2 x‖ ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hx
  have hsq : ∑ j : Fin n, x j ^ 2 = 1 := by simpa [EuclideanSpace.norm_sq_eq] using h2
  calc ∑ i : Fin m, (v₁ i - v₂ i) ^ 2
      = ∑ i : Fin m, (v₁ i - v₂ i) ^ 2 * ∑ j : Fin n, x j ^ 2 := by simp [hsq]
    _ = ∑ i : Fin m, ∑ j : Fin n, (v₁ i * x j - v₂ i * x j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma measurePreserving_neg_pi_gaussianReal {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun h : ι → ℝ ↦ fun i ↦ -h i)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg, ?_⟩
  have hlaw := (iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦
      aemeasurable_id).hasLaw_pi_mul_gaussianReal_of_abs_eq_one
    (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw)
    (fun _ : ι ↦ by norm_num : ∀ _ : ι, |(-1 : ℝ)| = 1)
  simpa using hlaw.map_eq

private lemma continuous_toEuclideanCLM_rect {m n : ℕ} :
    Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G.toEuclideanLin.toContinuousLinearMap) :=
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x i; simp [Matrix.toLpLin_apply]
      map_smul' := fun _ _ ↦ by ext x i; simp [Matrix.toLpLin_apply] }
  L.continuous_of_finiteDimensional

private lemma integrable_norm_toEuclideanLin_sup'_stdGaussianMatrix {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
      (stdGaussianMatrix m n) := by
  let R : ℝ := X.sup' hX_ne fun x ↦ ‖x‖
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) :=
    Continuous.finset_sup'_apply hX_ne fun x _ ↦
      continuous_norm.comp (continuous_toEuclideanCLM_rect.clm_apply continuous_const)
  have hdom : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      R * ∑ i : Fin m, ∑ j : Fin n, |G i j|) (stdGaussianMatrix m n) := by
    rw [stdGaussianMatrix_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((memLp_apply_matrixNormalMeasure 0 1 1 i j 1).integrable le_rfl).abs).const_mul R
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  have hsup_nn : 0 ≤ X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖ := by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    exact (norm_nonneg _).trans (Finset.le_sup' (fun x ↦ ‖G.toEuclideanLin x‖) hx₀)
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn]
  refine Finset.sup'_le hX_ne _ fun x hx ↦ ?_
  calc ‖G.toEuclideanLin x‖ = √(∑ i : Fin m, |(G *ᵥ x.ofLp) i| ^ 2) := by
        rw [EuclideanSpace.norm_eq]; simp [Matrix.toLpLin_apply]
    _ ≤ ∑ i : Fin m, |(G *ᵥ x.ofLp) i| :=
        (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, |G i j| * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
          (abs_nonneg _)
    _ = ‖x‖ * ∑ i : Fin m, ∑ j : Fin n, |G i j| := by simp_rw [← Finset.sum_mul]; ring
    _ ≤ R * ∑ i : Fin m, ∑ j : Fin n, |G i j| :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' (fun x' ↦ ‖x'‖) hx)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma integrable_norm_toEuclideanLin_inf'_stdGaussianMatrix {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ X.inf' hX_ne fun x ↦ ‖G.toEuclideanLin x‖)
      (stdGaussianMatrix m n) := by
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      X.inf' hX_ne fun x ↦ ‖G.toEuclideanLin x‖) :=
    Continuous.finset_inf'_apply hX_ne fun x _ ↦
      continuous_norm.comp (continuous_toEuclideanCLM_rect.clm_apply continuous_const)
  refine (integrable_norm_toEuclideanLin_sup'_stdGaussianMatrix (m := m) X hX_ne).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.le_inf' hX_ne _ fun _ _ ↦ norm_nonneg _)]
  obtain ⟨x₀, hx₀⟩ := hX_ne
  exact (Finset.inf'_le (fun x ↦ ‖G.toEuclideanLin x‖) hx₀).trans
    (Finset.le_sup' (fun x ↦ ‖G.toEuclideanLin x‖) hx₀)

private lemma integrable_norm_pi_gaussianReal {m : ℕ} :
    Integrable (fun g : Fin m → ℝ ↦ ‖WithLp.toLp 2 g‖)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i : Fin m ↦ fun _ ↦
      integrable_abs_eval_pi_gaussianReal i).mono'
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).norm.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), EuclideanSpace.norm_eq]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

private lemma integrable_sup'_inner_pi_gaussianReal {n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) :
    Integrable (fun h : Fin n → ℝ ↦ X.sup' hX_ne fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let _ : Nonempty X := hX_ne.coe_sort
  have heq (h : Fin n → ℝ) : (X.sup' hX_ne fun x ↦ ⟪WithLp.toLp 2 h, x⟫) =
      Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ ∑ j : Fin n, x.1 j * h j := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hX_ne _ fun x hx ↦ ?_
      have hle := Finset.le_sup' (fun x' : X ↦ ∑ j : Fin n, x'.1 j * h j)
        (Finset.mem_univ (⟨x, hx⟩ : X))
      convert hle using 1
    · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
      have hle := Finset.le_sup' (fun x' : EuclideanSpace ℝ (Fin n) ↦ ⟪WithLp.toLp 2 h, x'⟫) x.2
      convert hle using 1
  simp_rw [heq]
  have hcont : Continuous (fun h : Fin n → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ ∑ j : Fin n, x.1 j * h j) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun x _ ↦ by fun_prop
  refine (integrable_finsetSum Finset.univ fun x : X ↦ fun _ ↦
      integrable_abs_linear_pi_gaussianReal (fun j ↦ x.1 j)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun x : X ↦ ∑ j : Fin n, x.1 j * h j)
  rw [hx₀]
  exact Finset.single_le_sum (f := fun x : X ↦ |∑ j : Fin n, x.1 j * h j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x₀)

private lemma integral_sup'_inner_pi_gaussianReal_nonneg {n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) :
    0 ≤ ∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
      ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  set μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let f : (Fin n → ℝ) → ℝ := fun h ↦ X.sup' hX_ne fun x ↦ ⟪WithLp.toLp 2 h, x⟫
  have hf_int : Integrable f μn := integrable_sup'_inner_pi_gaussianReal X hX_ne
  have hmp := measurePreserving_neg_pi_gaussianReal (ι := Fin n)
  have hcont : Continuous f := Continuous.finset_sup'_apply hX_ne fun x _ ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).inner continuous_const
  have hsymm : ∫ h, f (-h) ∂μn = ∫ h, f h ∂μn := integral_comp_mp hmp hcont.measurable
  have hf_neg_int : Integrable (fun h ↦ f (-h)) μn :=
    (hmp.integrable_comp hcont.aestronglyMeasurable).mpr hf_int
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hpt : ∀ h, (0 : ℝ) ≤ f h + f (-h) := fun h ↦ by
    have h1 : ⟪WithLp.toLp 2 h, x₀⟫ ≤ f h := Finset.le_sup' (fun x ↦ ⟪WithLp.toLp 2 h, x⟫) hx₀
    have hneg : ⟪WithLp.toLp 2 (-h), x₀⟫ = -⟪WithLp.toLp 2 h, x₀⟫ := by
      rw [← inner_neg_left]; rfl
    have h2 : -⟪WithLp.toLp 2 h, x₀⟫ ≤ f (-h) :=
      hneg ▸ Finset.le_sup' (fun x ↦ ⟪WithLp.toLp 2 (-h), x⟫) hx₀
    linarith
  have hnonneg : 0 ≤ ∫ h, (f h + f (-h)) ∂μn := integral_nonneg hpt
  rw [integral_add hf_int hf_neg_int, hsymm] at hnonneg
  linarith

private lemma integral_sup'_inner_pi_gaussianReal_le_sqrt {n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1) :
    ∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ≤
      √(2 * Real.log X.card) := by
  set μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hindep : iIndepFun (fun j (h : Fin n → ℝ) ↦ h j) μn :=
    iIndepFun_pi (X := fun _ : Fin n ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (j : Fin n) : HasLaw (fun h : Fin n → ℝ ↦ h j) (gaussianReal 0 1) μn :=
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).hasLaw
  have hsub (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ X) :
      HasSubgaussianMGF (fun h : Fin n → ℝ ↦ ⟪WithLp.toLp 2 h, x⟫) 1 μn := by
    have hs := hasSubgaussianMGF_sum_mul_of_hasLaw_gaussianReal hindep hlaw
      (fun j ↦ x j) Finset.univ
    have hproxy : (∑ j : Fin n, NNReal.mk ((x j) ^ 2) (sq_nonneg (x j)) * (1 : ℝ≥0)) ≤ 1 := by
      rw [← NNReal.coe_le_coe]; push_cast
      have hsq : ∑ j : Fin n, (x j) ^ 2 = ‖x‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      simpa only [mul_one, hsq] using (pow_le_pow_left₀ (norm_nonneg x) (hX x hx) 2).trans_eq
        (one_pow 2)
    exact (hs.mono hproxy).congr (ae_of_all _ fun h ↦ by simp [PiLp.inner_apply, mul_comm])
  simpa using ProbabilityTheory.integral_sup'_le_sqrt_of_hasSubgaussianMGF hX_ne hsub

private lemma integral_norm_pi_gaussianReal_eq_chi (m : ℕ) :
    ∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      ∫ r, r ∂chiMeasure m 1 := by
  have hmap := map_norm_pi_gaussianReal (ι := Fin m) (v := 1) one_ne_zero
  have hint : ∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      ∫ r, r ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map fun x ↦ ‖WithLp.toLp 2 x‖) :=
    (integral_map (μ := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (φ := fun x ↦ ‖WithLp.toLp 2 x‖) (by fun_prop)
      (by fun_prop : Continuous (id : ℝ → ℝ)).aestronglyMeasurable).symm
  rw [hint, hmap]; simp

private lemma exists_nonempty_sphere_cover {m : ℕ} (hm : 0 < m) {η : ℝ≥0} (hη : η ≠ 0) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin m)),
      (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (V : Set _) ∧
      V.Nonempty := by
  obtain ⟨V, hV_sub, hV_cov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin m)) hη
  have hV_ne : V.Nonempty := by
    obtain ⟨v, hv, _⟩ := hV_cov.exists_norm_sub_le
      (by simp : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) ∈ Metric.sphere 0 1)
    exact ⟨v, hv⟩
  exact ⟨V, hV_sub, hV_cov, hV_ne⟩

private lemma le_of_forall_pos_eta {C B : ℝ} (hC : 0 ≤ C)
    (h : ∀ η : ℝ≥0, 0 < η → η < 1 → (1 - (η : ℝ)) * C ≤ B) : C ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ≥0 := ⟨min (1 / 2) (ε / (C + 1)), by positivity⟩
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη : η < 1 := (min_le_left (1 / 2 : ℝ) _).trans_lt (by norm_num)
  have hη_mul : (η : ℝ) * C ≤ ε := by
    have hpos : 0 < C + 1 := by linarith
    calc (η : ℝ) * C ≤ (ε / (C + 1)) * C := by gcongr; exact min_le_right _ _
      _ = ε * (C / (C + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  linarith [h η hη0 hη]

private lemma integrable_sup'_linear_pi_gaussianReal {I ι : Type*} [Fintype I] [Nonempty I]
    [Fintype ι] (C : I → ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ a, C p a * g a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun g : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ a : ι, C p a * g a) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ by fun_prop
  refine (integrable_finsetSum Finset.univ fun p : I ↦ fun _ ↦
      integrable_abs_linear_pi_gaussianReal (C p)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : I ↦ ∑ a : ι, C p a * g a)
  rw [hp₀]
  exact Finset.single_le_sum (f := fun p : I ↦ |∑ a : ι, C p a * g a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p₀)

/-- **Non-asymptotic Gaussian matrix upper bound (Gaussian product form).** For any nonempty
finite subset `X ⊂ EuclideanSpace ℝ (Fin n)` inside the closed unit ball (`∀ x ∈ X, ‖x‖ ≤ 1`)
and any `m, n : ℕ`, under `G ~ stdGaussianMatrix m n`,
`𝔼[max_{x ∈ X} ‖G x‖₂] ≤ 𝔼[‖g‖₂] + 𝔼[max_{x ∈ X} ⟨h, x⟩]`. -/
theorem integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1) :
    ∫ G, X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix m n) ≤
      (∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) +
        ∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  classical
  set μG := stdGaussianMatrix m n
  set μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  set μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  by_cases hm : m = 0
  · subst hm
    have hz (G : Matrix (Fin 0) (Fin n) ℝ) :
        X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) = 0 := by
      have hx0 (x : EuclideanSpace ℝ (Fin n)) : ‖G.toEuclideanLin x‖ = 0 := by
        rw [Subsingleton.elim (G.toEuclideanLin x) 0, norm_zero]
      simp [hx0, Finset.sup'_const hX_ne]
    have hg0 (g : Fin 0 → ℝ) : ‖WithLp.toLp 2 g‖ = 0 := by
      rw [Subsingleton.elim (WithLp.toLp 2 g) 0, norm_zero]
    simp_rw [hz, hg0]; rw [integral_zero, integral_zero, zero_add]
    exact integral_sup'_inner_pi_gaussianReal_nonneg X hX_ne
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  set f : Matrix (Fin m) (Fin n) ℝ → ℝ := fun G ↦ X.sup' hX_ne fun x ↦ ‖G.toEuclideanLin x‖
  have hf_int : Integrable f μG := integrable_norm_toEuclideanLin_sup'_stdGaussianMatrix X hX_ne
  have hLHS_nonneg : 0 ≤ ∫ G, f G ∂μG := integral_nonneg fun G ↦ by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    exact (norm_nonneg _).trans (Finset.le_sup' (fun x ↦ ‖G.toEuclideanLin x‖) hx₀)
  refine le_of_forall_pos_eta hLHS_nonneg fun η hη0 hη ↦ ?_
  obtain ⟨V, hV_sub, hV_cov, hV_ne⟩ := exists_nonempty_sphere_cover hm_pos hη0.ne'
  let I := ↥(X ×ˢ V)
  have : Nonempty I := (hX_ne.product hV_ne).coe_sort
  let A : I → Fin m × Fin n → ℝ := fun p q ↦ p.1.2 q.1 * p.1.1 q.2
  let B : I → Fin m ⊕ Fin n → ℝ := fun p s ↦
    Sum.elim (fun i ↦ ‖p.1.1‖ * p.1.2 i) (fun j ↦ p.1.1 j) s
  have hpt (G : Matrix (Fin m) (Fin n) ℝ) : (1 - (η : ℝ)) * f G ≤
      Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q : Fin m × Fin n, A p q * G q.1 q.2 := by
    have h1η : 0 ≤ 1 - (η : ℝ) := sub_nonneg.mpr (by exact_mod_cast hη.le)
    have hsup_eq : X.sup' hX_ne (fun x ↦ (1 - (η : ℝ)) * ‖G.toEuclideanLin x‖) =
        (1 - (η : ℝ)) * f G := by
      refine le_antisymm (Finset.sup'_le hX_ne _ fun x hx ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun x' ↦ ‖G.toEuclideanLin x'‖) hx) h1η) ?_
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
      dsimp only [f]; rw [hx₀_eq]
      exact Finset.le_sup' (fun x ↦ (1 - (η : ℝ)) * ‖G.toEuclideanLin x‖) hx₀
    rw [← hsup_eq]
    refine Finset.sup'_le hX_ne _ fun x hx ↦
      (ProbabilityTheory.one_sub_mul_norm_le_sup'_inner_of_isCover_sphere hV_ne hV_cov
        (G.toEuclideanLin x)).trans (Finset.sup'_le hV_ne _ fun y hy ↦ ?_)
    rw [inner_toEuclideanLin_eq_sum]
    exact Finset.le_sup' (fun p : I ↦ ∑ q : Fin m × Fin n, A p q * G q.1 q.2)
      (Finset.mem_univ (⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩ : I))
  have hmpG := measurePreserving_entry_stdGaussianMatrix m n
  have hcontX : Continuous (fun g : Fin m × Fin n → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q : Fin m × Fin n, A p q * g q) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ by fun_prop
  have hsupG_int : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ q : Fin m × Fin n, A p q * G q.1 q.2) μG :=
    (hmpG.integrable_comp hcontX.aestronglyMeasurable).mpr
      (integrable_sup'_linear_pi_gaussianReal A)
  have hstep1 : (1 - (η : ℝ)) * ∫ G, f G ∂μG ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ q : Fin m × Fin n, A p q * g q)
        ∂(Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) := by
    rw [← integral_const_mul]
    exact (integral_mono (hf_int.const_mul _) hsupG_int hpt).trans_eq
      (integral_comp_mp hmpG hcontX.measurable)
  have hSF := integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B fun p₁ p₂ ↦ by
    have hy₁ : ‖WithLp.toLp 2 (fun i ↦ p₁.1.2 i)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p₁.2).2)
    have hy₂ : ‖WithLp.toLp 2 (fun i ↦ p₂.1.2 i)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p₂.2).2)
    exact hopfield_sq_sub_le_upper (fun j ↦ p₁.1.1 j) (fun j ↦ p₂.1.1 j)
      (fun i ↦ p₁.1.2 i) (fun i ↦ p₂.1.2 i) hy₁ hy₂
  set μS : Measure (Fin m ⊕ Fin n → ℝ) := Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1
  let gOf : (Fin m ⊕ Fin n → ℝ) → Fin m → ℝ := fun z i ↦ z (Sum.inl i)
  let hOf : (Fin m ⊕ Fin n → ℝ) → Fin n → ℝ := fun z j ↦ z (Sum.inr j)
  have hY_pt (z : Fin m ⊕ Fin n → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ s : Fin m ⊕ Fin n, B p s * z s) ≤
        ‖WithLp.toLp 2 (gOf z)‖ + X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 (hOf z), x⟫) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    have hx_le : ‖p.1.1‖ ≤ 1 := hX p.1.1 (Finset.mem_product.mp p.2).1
    have hy_eq : ‖p.1.2‖ = 1 := mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p.2).2)
    rw [Fintype.sum_sum_type]; simp only [B, Sum.elim_inl, Sum.elim_inr]
    have hterm1 : ∑ i : Fin m, ‖p.1.1‖ * p.1.2 i * gOf z i ≤ ‖WithLp.toLp 2 (gOf z)‖ := by
      have hinner : ∑ i : Fin m, ‖p.1.1‖ * p.1.2 i * gOf z i =
          ‖p.1.1‖ * ⟪WithLp.toLp 2 (gOf z), p.1.2⟫ := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm, mul_assoc]
      rw [hinner]
      exact (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans_eq
        (by rw [hy_eq, mul_one])) (norm_nonneg _)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hx_le)
    have hterm2 : ∑ j : Fin n, p.1.1 j * hOf z j ≤
        X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 (hOf z), x⟫) := by
      have hinner : ∑ j : Fin n, p.1.1 j * hOf z j = ⟪WithLp.toLp 2 (hOf z), p.1.1⟫ := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      rw [hinner]
      exact Finset.le_sup' (fun x ↦ ⟪WithLp.toLp 2 (hOf z), x⟫) (Finset.mem_product.mp p.2).1
    exact add_le_add hterm1 hterm2
  have hmp_g : MeasurePreserving gOf μS μm :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1))
  have hmp_h : MeasurePreserving hOf μS μn :=
    measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1))
  have hg_int := integrable_norm_pi_gaussianReal (m := m)
  have hh_int := integrable_sup'_inner_pi_gaussianReal X hX_ne
  have hg_comp : Integrable (fun z ↦ ‖WithLp.toLp 2 (gOf z)‖) μS :=
    (hmp_g.integrable_comp hg_int.aestronglyMeasurable).mpr hg_int
  have hh_comp : Integrable (fun z ↦ X.sup' hX_ne fun x ↦ ⟪WithLp.toLp 2 (hOf z), x⟫) μS :=
    (hmp_h.integrable_comp hh_int.aestronglyMeasurable).mpr hh_int
  have hg_cont : Continuous (fun g : Fin m → ℝ ↦ ‖WithLp.toLp 2 g‖) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).norm
  have hh_cont : Continuous (fun h : Fin n → ℝ ↦ X.sup' hX_ne fun x ↦ ⟪WithLp.toLp 2 h, x⟫) :=
    Continuous.finset_sup'_apply hX_ne fun x _ ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).inner continuous_const
  have hstep2 : ∫ z, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
        ∑ s : Fin m ⊕ Fin n, B p s * z s) ∂μS ≤
      (∫ g, ‖WithLp.toLp 2 g‖ ∂μm) + ∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫) ∂μn := by
    have hint_eq : ∫ z, (‖WithLp.toLp 2 (gOf z)‖ +
          X.sup' hX_ne fun x ↦ ⟪WithLp.toLp 2 (hOf z), x⟫) ∂μS =
        (∫ g, ‖WithLp.toLp 2 g‖ ∂μm) + ∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫) ∂μn := by
      rw [integral_add hg_comp hh_comp, integral_comp_mp hmp_g hg_cont.measurable,
        integral_comp_mp hmp_h hh_cont.measurable]
    exact (integral_mono (integrable_sup'_linear_pi_gaussianReal B) (hg_comp.add hh_comp)
      hY_pt).trans_eq hint_eq
  exact hstep1.trans (hSF.trans hstep2)

/-- **Non-asymptotic Gaussian matrix upper bound (`stdGaussian` form).** For any nonempty
finite subset `X ⊂ EuclideanSpace ℝ (Fin n)` inside the closed unit ball (`∀ x ∈ X, ‖x‖ ≤ 1`),
`𝔼[max_{x ∈ X} ‖G x‖₂] ≤ 𝔼_{g ~ stdGaussian}[‖g‖₂] + 𝔼_{h ~ stdGaussian}[max_{x ∈ X} ⟨h, x⟩]`. -/
theorem integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_stdGaussian {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1) :
    ∫ G, X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix m n) ≤
      (∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) +
        ∫ h, X.sup' hX_ne (fun x ↦ ⟪h, x⟫) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hm_eq : ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have hn_eq : ∫ h, X.sup' hX_ne (fun x ↦ ⟪h, x⟫) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
      ((Continuous.finset_sup'_apply hX_ne fun x _ ↦
        continuous_id.inner continuous_const).aestronglyMeasurable)]
  rw [hm_eq, hn_eq]
  exact integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le X hX_ne hX

/-- **Closed-form non-asymptotic Gaussian matrix upper bound.** For any nonempty finite subset
`X ⊂ EuclideanSpace ℝ (Fin n)` inside the closed unit ball (`∀ x ∈ X, ‖x‖ ≤ 1`),
`𝔼[max_{x ∈ X} ‖G x‖₂] ≤ √m + √(2 log |X|)`. -/
theorem integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_sqrt_add {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ ≤ 1) :
    ∫ G, X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix m n) ≤
      √(m : ℝ) + √(2 * Real.log X.card) := by
  have hchi : ∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≤ √(m : ℝ) := by
    rw [integral_norm_pi_gaussianReal_eq_chi]
    simpa using integral_id_chiMeasure_le (k := (m : ℝ)) (s := 1) zero_le_one
  exact (integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le X hX_ne hX).trans
    (add_le_add hchi (integral_sup'_inner_pi_gaussianReal_le_sqrt X hX_ne hX))

private lemma integrable_inf'_sup'_linear_pi_gaussianReal {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I × J → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C (i, j) a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C (i, j) a * x a) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  refine (integrable_finsetSum Finset.univ fun p : I × J ↦ fun _ ↦
      integrable_abs_linear_pi_gaussianReal (C p)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C (i, j) a * x a)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ ∑ a : ι, C (i₀, j) a * x a)
  rw [hi₀, hj₀]
  exact Finset.single_le_sum (f := fun p : I × J ↦ |∑ a : ι, C p a * x a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i₀, j₀))

/-- **Non-asymptotic Gaussian matrix lower bound (Gaussian product form).** For any nonempty
finite subset `X ⊂ EuclideanSpace ℝ (Fin n)` of unit vectors (`∀ x ∈ X, ‖x‖ = 1`) and any
`m, n : ℕ`, under `G ~ stdGaussianMatrix m n`,
`𝔼[‖g‖₂] - 𝔼[max_{x ∈ X} ⟨h, x⟩] ≤ 𝔼[min_{x ∈ X} ‖G x‖₂]`. -/
theorem le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ = 1) :
    (∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) -
        (∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      ∫ G, X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix m n) := by
  classical
  set μG := stdGaussianMatrix m n
  set μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  set μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  by_cases hm : m = 0
  · subst hm
    have hz (G : Matrix (Fin 0) (Fin n) ℝ) :
        X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) = 0 := by
      have hx0 (x : EuclideanSpace ℝ (Fin n)) : ‖G.toEuclideanLin x‖ = 0 := by
        rw [Subsingleton.elim (G.toEuclideanLin x) 0, norm_zero]
      simp [hx0, Finset.inf'_const hX_ne]
    have hg0 (g : Fin 0 → ℝ) : ‖WithLp.toLp 2 g‖ = 0 := by
      rw [Subsingleton.elim (WithLp.toLp 2 g) 0, norm_zero]
    simp_rw [hz, hg0]; rw [integral_zero, integral_zero, zero_sub]
    linarith [integral_sup'_inner_pi_gaussianReal_nonneg X hX_ne]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hg_int := integrable_norm_pi_gaussianReal (m := m)
  have hg_nonneg : 0 ≤ ∫ g, ‖WithLp.toLp 2 g‖ ∂μm := integral_nonneg fun _ ↦ norm_nonneg _
  have hinf_int := integrable_norm_toEuclideanLin_inf'_stdGaussianMatrix (m := m) X hX_ne
  rw [sub_le_iff_le_add']
  refine le_of_forall_pos_eta hg_nonneg fun η hη0 _ ↦ ?_
  obtain ⟨V, hV_sub, hV_cov, hV_ne⟩ := exists_nonempty_sphere_cover hm_pos hη0.ne'
  let _ : Nonempty X := hX_ne.coe_sort; let _ : Nonempty V := hV_ne.coe_sort
  let A : X × V → Fin m ⊕ Fin n → ℝ := fun p s ↦
    Sum.elim (fun i ↦ p.2.1 i) (fun j ↦ p.1.1 j) s
  let B : X × V → Fin m × Fin n → ℝ := fun p q ↦ p.2.1 q.1 * p.1.1 q.2
  have hsame : ∀ x : X, ∀ y y' : V,
      ∑ s : Fin m ⊕ Fin n, (A (x, y) s - A (x, y') s) ^ 2 ≤
        ∑ q : Fin m × Fin n, (B (x, y) q - B (x, y') q) ^ 2 := fun x y y' ↦
    (hopfield_sq_sub_same (fun j ↦ x.1 j) (fun i ↦ y.1 i) (fun i ↦ y'.1 i)
      (by simpa using hX x.1 x.2)).le
  have hdiff : ∀ x x' : X, x ≠ x' → ∀ y y' : V,
      ∑ q : Fin m × Fin n, (B (x, y) q - B (x', y') q) ^ 2 ≤
        ∑ s : Fin m ⊕ Fin n, (A (x, y) s - A (x', y') s) ^ 2 := fun x x' _ y y' ↦ by
    have hx₁ : ‖WithLp.toLp 2 (fun j ↦ x.1 j)‖ = 1 := by simpa using hX x.1 x.2
    have hx₂ : ‖WithLp.toLp 2 (fun j ↦ x'.1 j)‖ = 1 := by simpa using hX x'.1 x'.2
    have hy₁ : ‖WithLp.toLp 2 (fun i ↦ y.1 i)‖ = 1 := by
      simpa using mem_sphere_zero_iff_norm.mp (hV_sub y.2)
    have hy₂ : ‖WithLp.toLp 2 (fun i ↦ y'.1 i)‖ = 1 := by
      simpa using mem_sphere_zero_iff_norm.mp (hV_sub y'.2)
    simpa only [hx₁, hx₂, one_mul] using
      hopfield_sq_sub_le_upper (fun j ↦ x.1 j) (fun j ↦ x'.1 j)
        (fun i ↦ y.1 i) (fun i ↦ y'.1 i) hy₁ hy₂
  have hgordon := integral_inf'_sup'_le_of_gordon A B hsame hdiff
  set μS : Measure (Fin m ⊕ Fin n → ℝ) := Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1
  let gOf : (Fin m ⊕ Fin n → ℝ) → Fin m → ℝ := fun z i ↦ z (Sum.inl i)
  let hOf : (Fin m ⊕ Fin n → ℝ) → Fin n → ℝ := fun z j ↦ z (Sum.inr j)
  have hmp_g : MeasurePreserving gOf μS μm :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1))
  have hmp_h : MeasurePreserving hOf μS μn :=
    measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1))
  have hLHS_id (z : Fin m ⊕ Fin n → ℝ) :
      (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : V ↦ ∑ s : Fin m ⊕ Fin n, A (x, y) s * z s) =
        V.sup' hV_ne (fun y ↦ ⟪y, WithLp.toLp 2 (gOf z)⟫) -
          X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 (-hOf z), x⟫) := by
    have hterm (x : X) (y : V) : ∑ s : Fin m ⊕ Fin n, A (x, y) s * z s =
        ⟪y.1, WithLp.toLp 2 (gOf z)⟫ - ⟪WithLp.toLp 2 (-hOf z), x.1⟫ := by
      rw [Fintype.sum_sum_type]
      simp only [A, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply, gOf, hOf, RCLike.inner_apply,
        conj_trivial, Pi.neg_apply]
      rw [show ∑ i : Fin m, y.1 i * z (Sum.inl i) = ∑ i : Fin m, z (Sum.inl i) * y.1 i from
        Finset.sum_congr rfl fun i _ ↦ by ring,
        show ∑ j : Fin n, x.1 j * z (Sum.inr j) = -∑ j : Fin n, x.1 j * (-z (Sum.inr j)) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      ring
    simp_rw [hterm]
    have hrow (x : X) : (Finset.univ.sup' Finset.univ_nonempty fun y : V ↦
        ⟪y.1, WithLp.toLp 2 (gOf z)⟫ - ⟪WithLp.toLp 2 (-hOf z), x.1⟫) =
        V.sup' hV_ne (fun y ↦ ⟪y, WithLp.toLp 2 (gOf z)⟫) - ⟪WithLp.toLp 2 (-hOf z), x.1⟫ :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦
          sub_le_sub_right (Finset.le_sup' (fun y' ↦ ⟪y', WithLp.toLp 2 (gOf z)⟫) y.2) _)
        (sub_le_iff_le_add.mpr (Finset.sup'_le hV_ne _ fun y hy ↦ sub_le_iff_le_add.mp
          (Finset.le_sup' (fun y' : V ↦
            ⟪y'.1, WithLp.toLp 2 (gOf z)⟫ - ⟪WithLp.toLp 2 (-hOf z), x.1⟫)
            (Finset.mem_univ (⟨y, hy⟩ : V)))))
    simp_rw [hrow]
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦
      sub_le_sub_left (Finset.le_sup' (fun x' ↦ ⟪WithLp.toLp 2 (-hOf z), x'⟫) x.2) _)
    rw [le_sub_iff_add_le]; refine add_le_of_le_sub_left (Finset.sup'_le hX_ne _ fun x hx ↦ ?_)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    exact Finset.inf'_le (fun x' : X ↦ V.sup' hV_ne (fun y ↦ ⟪y, WithLp.toLp 2 (gOf z)⟫) -
      ⟪WithLp.toLp 2 (-hOf z), x'.1⟫) (Finset.mem_univ (⟨x, hx⟩ : X))
  have hVsup_int : Integrable (fun g : Fin m → ℝ ↦
      V.sup' hV_ne fun y ↦ ⟪y, WithLp.toLp 2 g⟫) μm := by
    simpa only [real_inner_comm] using integrable_sup'_inner_pi_gaussianReal V hV_ne
  have hVsup_comp : Integrable (fun z ↦ V.sup' hV_ne fun y ↦ ⟪y, WithLp.toLp 2 (gOf z)⟫) μS :=
    (hmp_g.integrable_comp hVsup_int.aestronglyMeasurable).mpr hVsup_int
  have hh_int := integrable_sup'_inner_pi_gaussianReal X hX_ne
  have hmp_neg : MeasurePreserving (fun z ↦ -hOf z) μS μn :=
    (measurePreserving_neg_pi_gaussianReal (ι := Fin n)).comp hmp_h
  have hXsup_comp : Integrable (fun z ↦ X.sup' hX_ne fun x ↦ ⟪WithLp.toLp 2 (-hOf z), x⟫) μS :=
    (hmp_neg.integrable_comp hh_int.aestronglyMeasurable).mpr hh_int
  have hV_cont : Continuous (fun g : Fin m → ℝ ↦ V.sup' hV_ne fun y ↦ ⟪y, WithLp.toLp 2 g⟫) :=
    Continuous.finset_sup'_apply hV_ne fun y _ ↦
      continuous_const.inner (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ))
  have hh_cont : Continuous (fun h : Fin n → ℝ ↦ X.sup' hX_ne fun x ↦ ⟪WithLp.toLp 2 h, x⟫) :=
    Continuous.finset_sup'_apply hX_ne fun x _ ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).inner continuous_const
  have hLHS_step : (1 - (η : ℝ)) * (∫ g, ‖WithLp.toLp 2 g‖ ∂μm) -
        (∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫) ∂μn) ≤
      ∫ z, (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : V ↦
          ∑ s : Fin m ⊕ Fin n, A (x, y) s * z s) ∂μS := by
    simp_rw [hLHS_id]
    have hsub_eq : ∫ z, (V.sup' hV_ne (fun y ↦ ⟪y, WithLp.toLp 2 (gOf z)⟫) -
          X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 (-hOf z), x⟫)) ∂μS =
        (∫ g, V.sup' hV_ne (fun y ↦ ⟪y, WithLp.toLp 2 g⟫) ∂μm) -
          ∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫) ∂μn := by
      rw [integral_sub hVsup_comp hXsup_comp, integral_comp_mp hmp_g hV_cont.measurable,
        integral_comp_mp hmp_neg hh_cont.measurable]
    rw [hsub_eq]
    have h3 : (1 - (η : ℝ)) * ∫ g, ‖WithLp.toLp 2 g‖ ∂μm ≤
        ∫ g, V.sup' hV_ne (fun y ↦ ⟪y, WithLp.toLp 2 g⟫) ∂μm := by
      rw [← integral_const_mul]
      exact integral_mono (hg_int.const_mul _) hVsup_int fun g ↦
        ProbabilityTheory.one_sub_mul_norm_le_sup'_inner_of_isCover_sphere hV_ne hV_cov
          (WithLp.toLp 2 g)
    linarith
  have hmpG := measurePreserving_entry_stdGaussianMatrix m n
  have hB_cont : Continuous (fun g : Fin m × Fin n → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun x : X ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : V ↦ ∑ q : Fin m × Fin n, B (x, y) q * g q) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun x _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun y _ ↦ by fun_prop
  have hB_int := integrable_inf'_sup'_linear_pi_gaussianReal B
  have hRHS_step : ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : V ↦ ∑ q : Fin m × Fin n, B (x, y) q * g q)
        ∂(Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) ≤
      ∫ G, X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) ∂μG := by
    rw [← integral_comp_mp hmpG hB_cont.measurable]
    refine integral_mono ((hmpG.integrable_comp hB_int.aestronglyMeasurable).mpr hB_int) hinf_int
      fun G ↦ Finset.le_inf' hX_ne _ fun x hx ↦ ?_
    refine (Finset.inf'_le (fun x' : X ↦ Finset.univ.sup' Finset.univ_nonempty fun y : V ↦
      ∑ q : Fin m × Fin n, B (x', y) q * G q.1 q.2) (Finset.mem_univ (⟨x, hx⟩ : X))).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_)
    have hy_eq : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hV_sub y.2)
    calc ∑ q : Fin m × Fin n, B (⟨x, hx⟩, y) q * G q.1 q.2
        = ⟪y.1, G.toEuclideanLin x⟫ := (inner_toEuclideanLin_eq_sum G x y.1).symm
      _ ≤ ‖G.toEuclideanLin x‖ := (real_inner_le_norm _ _).trans_eq (by rw [hy_eq, one_mul])
  linarith [hLHS_step, hgordon, hRHS_step]

/-- **Non-asymptotic Gaussian matrix lower bound (`stdGaussian` form).** For any nonempty
finite subset `X ⊂ EuclideanSpace ℝ (Fin n)` of unit vectors (`∀ x ∈ X, ‖x‖ = 1`),
`𝔼_{g ~ stdGaussian}[‖g‖₂] - 𝔼_{h ~ stdGaussian}[max_{x ∈ X} ⟨h, x⟩] ≤ 𝔼[min_{x ∈ X} ‖G x‖₂]`. -/
theorem le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix_stdGaussian {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (hX : ∀ x ∈ X, ‖x‖ = 1) :
    (∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) -
        (∫ h, X.sup' hX_ne (fun x ↦ ⟪h, x⟫) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) ≤
      ∫ G, X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix m n) := by
  have hm_eq : ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have hn_eq : ∫ h, X.sup' hX_ne (fun x ↦ ⟪h, x⟫) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ h, X.sup' hX_ne (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
      ((Continuous.finset_sup'_apply hX_ne fun x _ ↦
        continuous_id.inner continuous_const).aestronglyMeasurable)]
  rw [hm_eq, hn_eq]
  exact le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne hX

/-- **Closed-form non-asymptotic Gaussian matrix lower bound.** For `1 ≤ m` and any nonempty
finite subset `X ⊂ EuclideanSpace ℝ (Fin n)` of unit vectors (`∀ x ∈ X, ‖x‖ = 1`),
`√(m / 2) - √(2 log |X|) ≤ 𝔼[min_{x ∈ X} ‖G x‖₂]`. -/
theorem sqrt_div_two_sub_sqrt_log_le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix
    {m n : ℕ} (hm : 1 ≤ m) (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (hX : ∀ x ∈ X, ‖x‖ = 1) :
    √((m : ℝ) / 2) - √(2 * Real.log X.card) ≤
      ∫ G, X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix m n) := by
  have hchi : √((m : ℝ) / 2) ≤
      ∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    rw [integral_norm_pi_gaussianReal_eq_chi]
    simpa using mul_sqrt_div_two_le_integral_id_chiMeasure
      (k := (m : ℝ)) (s := 1) (by exact_mod_cast hm) zero_le_one
  have hmax := integral_sup'_inner_pi_gaussianReal_le_sqrt X hX_ne (fun x hx ↦ (hX x hx).le)
  exact (sub_le_sub hchi hmax).trans
    (le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix X hX_ne hX)

private lemma norm_toLp_binary_eq {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ j : Fin n, σ j ^ 2 = 1) :
    ‖WithLp.toLp 2 σ‖ = √(n : ℝ) := by
  rw [EuclideanSpace.norm_eq]; simp [hσ]

private lemma binary_normalize_unit {n : ℕ} (hn : n ≠ 0) (S : Finset (Fin n → ℝ))
    (hS : ∀ σ ∈ S, ∀ j : Fin n, σ j ^ 2 = 1) :
    ∀ x ∈ S.image (fun σ ↦ (√(n : ℝ))⁻¹ • WithLp.toLp 2 σ), ‖x‖ = 1 := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  intro x hx; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
    norm_toLp_binary_eq (hS σ hσ), inv_mul_cancel₀ hsqrt_pos.ne']

/-- **Binary hypercube Gaussian matrix upper bound.** For any nonempty finite set `S` of binary
sign vectors `σ ∈ {±1}^n` (`∀ j, σ j ^ 2 = 1`), under `G ~ stdGaussianMatrix m n`,
`𝔼[max_{σ ∈ S} ‖G σ‖₂] ≤ √n (√m + √(2 log |S|))`. -/
theorem integral_sup'_norm_toEuclideanLin_binary_stdGaussianMatrix_le {m n : ℕ}
    (S : Finset (Fin n → ℝ)) (hS_ne : S.Nonempty) (hS : ∀ σ ∈ S, ∀ j : Fin n, σ j ^ 2 = 1) :
    ∫ G, S.sup' hS_ne (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) ∂(stdGaussianMatrix m n) ≤
      √(n : ℝ) * (√(m : ℝ) + √(2 * Real.log S.card)) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have h0 (G : Matrix (Fin m) (Fin 0) ℝ) :
        S.sup' hS_ne (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) = 0 := by
      have hz (σ : Fin 0 → ℝ) : ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖ = 0 := by
        rw [Subsingleton.elim (WithLp.toLp 2 σ) 0, map_zero, norm_zero]
      rw [show (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) = fun _ ↦ (0 : ℝ) from funext hz]
      exact Finset.sup'_const hS_ne 0
    simp_rw [h0, integral_zero]; simp
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  let f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun σ ↦ (√(n : ℝ))⁻¹ • WithLp.toLp 2 σ
  let X : Finset (EuclideanSpace ℝ (Fin n)) := S.image f
  have hX_ne : X.Nonempty := hS_ne.image f
  have hX_norm : ∀ x ∈ X, ‖x‖ ≤ 1 := fun x hx ↦ (binary_normalize_unit hn S hS x hx).le
  have hsup_eq (G : Matrix (Fin m) (Fin n) ℝ) :
      S.sup' hS_ne (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) =
        √(n : ℝ) * X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) := by
    have h1 (σ : Fin n → ℝ) : ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖ =
        √(n : ℝ) * ‖G.toEuclideanLin (f σ)‖ := by
      dsimp only [f]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    rw [show (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) =
      fun σ ↦ √(n : ℝ) * ‖G.toEuclideanLin (f σ)‖ from funext h1]
    have h2 : S.sup' hS_ne (fun σ ↦ √(n : ℝ) * ‖G.toEuclideanLin (f σ)‖) =
        √(n : ℝ) * S.sup' hS_ne (fun σ ↦ ‖G.toEuclideanLin (f σ)‖) := by
      refine le_antisymm (Finset.sup'_le hS_ne _ fun σ hσ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun σ' ↦ ‖G.toEuclideanLin (f σ')‖) hσ) hsqrt_pos.le) ?_
      obtain ⟨σ₀, hσ₀, hσ₀_eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun σ ↦ ‖G.toEuclideanLin (f σ)‖)
      rw [hσ₀_eq]; exact Finset.le_sup' (fun σ ↦ √(n : ℝ) * ‖G.toEuclideanLin (f σ)‖) hσ₀
    rw [h2]; exact congrArg (√(n : ℝ) * ·)
      (Finset.sup'_image hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)).symm
  simp_rw [hsup_eq]; rw [integral_const_mul]
  have hlog : Real.log X.card ≤ Real.log S.card :=
    Real.log_le_log (by exact_mod_cast hX_ne.card_pos) (by exact_mod_cast Finset.card_image_le)
  have hcard : √(m : ℝ) + √(2 * Real.log X.card) ≤ √(m : ℝ) + √(2 * Real.log S.card) := by
    gcongr
  exact mul_le_mul_of_nonneg_left
    ((integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_sqrt_add X hX_ne hX_norm).trans hcard)
    hsqrt_pos.le

/-- **Binary hypercube Gaussian matrix lower bound.** For `1 ≤ m` and any nonempty finite set
`S` of binary sign vectors `σ ∈ {±1}^n` (`∀ j, σ j ^ 2 = 1`), under `G ~ stdGaussianMatrix m n`,
`√n (√(m / 2) - √(2 log |S|)) ≤ 𝔼[min_{σ ∈ S} ‖G σ‖₂]`. -/
theorem le_integral_inf'_norm_toEuclideanLin_binary_stdGaussianMatrix {m n : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin n → ℝ)) (hS_ne : S.Nonempty) (hS : ∀ σ ∈ S, ∀ j : Fin n, σ j ^ 2 = 1) :
    √(n : ℝ) * (√((m : ℝ) / 2) - √(2 * Real.log S.card)) ≤
      ∫ G, S.inf' hS_ne (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖)
        ∂(stdGaussianMatrix m n) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have h0 (G : Matrix (Fin m) (Fin 0) ℝ) :
        S.inf' hS_ne (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) = 0 := by
      have hz (σ : Fin 0 → ℝ) : ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖ = 0 := by
        rw [Subsingleton.elim (WithLp.toLp 2 σ) 0, map_zero, norm_zero]
      rw [show (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) = fun _ ↦ (0 : ℝ) from funext hz]
      exact Finset.inf'_const hS_ne 0
    simp_rw [h0, integral_zero]; simp
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  let f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun σ ↦ (√(n : ℝ))⁻¹ • WithLp.toLp 2 σ
  let X : Finset (EuclideanSpace ℝ (Fin n)) := S.image f
  have hX_ne : X.Nonempty := hS_ne.image f
  have hX_norm : ∀ x ∈ X, ‖x‖ = 1 := binary_normalize_unit hn S hS
  have hinf_eq (G : Matrix (Fin m) (Fin n) ℝ) :
      S.inf' hS_ne (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) =
        √(n : ℝ) * X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) := by
    have h1 (σ : Fin n → ℝ) : ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖ =
        √(n : ℝ) * ‖G.toEuclideanLin (f σ)‖ := by
      dsimp only [f]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    rw [show (fun σ ↦ ‖G.toEuclideanLin (WithLp.toLp 2 σ)‖) =
      fun σ ↦ √(n : ℝ) * ‖G.toEuclideanLin (f σ)‖ from funext h1]
    have h2 : S.inf' hS_ne (fun σ ↦ √(n : ℝ) * ‖G.toEuclideanLin (f σ)‖) =
        √(n : ℝ) * S.inf' hS_ne (fun σ ↦ ‖G.toEuclideanLin (f σ)‖) := by
      refine le_antisymm ?_ (Finset.le_inf' hS_ne _ fun σ hσ ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun σ' ↦ ‖G.toEuclideanLin (f σ')‖) hσ) hsqrt_pos.le)
      obtain ⟨σ₀, hσ₀, hσ₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun σ ↦ ‖G.toEuclideanLin (f σ)‖)
      rw [hσ₀_eq]; exact Finset.inf'_le (fun σ ↦ √(n : ℝ) * ‖G.toEuclideanLin (f σ)‖) hσ₀
    rw [h2]; exact congrArg (√(n : ℝ) * ·)
      (Finset.inf'_image hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)).symm
  simp_rw [hinf_eq]; rw [integral_const_mul]
  have hlog : Real.log X.card ≤ Real.log S.card :=
    Real.log_le_log (by exact_mod_cast hX_ne.card_pos) (by exact_mod_cast Finset.card_image_le)
  have hlow := sqrt_div_two_sub_sqrt_log_le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix
    hm X hX_ne hX_norm
  have hcard : √((m : ℝ) / 2) - √(2 * Real.log S.card) ≤
      √((m : ℝ) / 2) - √(2 * Real.log X.card) := by
    gcongr
  exact mul_le_mul_of_nonneg_left (hcard.trans hlow) hsqrt_pos.le

end GaussianMatrixComparison

/-! ### 2. Tightness and hypothesis-sharpness witnesses -/

section Witnesses

private lemma integral_eval_zero_pi_gaussianReal {k : ℕ} [NeZero k] :
    ∫ h : Fin k → ℝ, h 0 ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) = 0 :=
  (integral_comp_mp (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) 0)
    measurable_id).trans (by simp [integral_id_gaussianReal])

private lemma integral_sup'_single_inner_zero (c : ℝ) :
    ∫ h : Fin 1 → ℝ, ({c • EuclideanSpace.single 0 (1 : ℝ)} :
        Finset (EuclideanSpace ℝ (Fin 1))).sup' (Finset.singleton_nonempty _)
        (fun x ↦ ⟪WithLp.toLp 2 h, x⟫) ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = 0 := by
  have hpt (h : Fin 1 → ℝ) : ({c • EuclideanSpace.single 0 (1 : ℝ)} :
      Finset (EuclideanSpace ℝ (Fin 1))).sup' (Finset.singleton_nonempty _)
      (fun x ↦ ⟪WithLp.toLp 2 h, x⟫) = c * h 0 := by
    simp [Finset.sup'_singleton, PiLp.inner_apply, mul_comm]
  simp_rw [hpt, integral_const_mul, integral_eval_zero_pi_gaussianReal, mul_zero]

private lemma integral_abs_sub_fin_two_gaussianReal :
    ∫ g : Fin 2 → ℝ, |g 0 - g 1| ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      √(4 / Real.pi) := by
  set μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hindep_raw : IndepFun (fun g : Fin 2 → ℝ ↦ g 0) (fun g : Fin 2 → ℝ ↦ g 1) μ :=
    (iIndepFun_pi (X := fun _ : Fin 2 ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).indepFun
      (by decide)
  have hindep : IndepFun (fun g : Fin 2 → ℝ ↦ g 0) (fun g : Fin 2 → ℝ ↦ -g 1) μ :=
    hindep_raw.comp measurable_id measurable_neg
  have hlaw0 : HasLaw (fun g : Fin 2 → ℝ ↦ g 0) (gaussianReal 0 1) μ :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).hasLaw
  have hlaw1 : HasLaw (fun g : Fin 2 → ℝ ↦ -g 1) (gaussianReal 0 1) μ := by
    simpa using ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1)
      1).hasLaw).gaussianReal_const_mul_of_abs_eq_one (c := -1) (by norm_num)
  have hsub_map : μ.map (fun g : Fin 2 → ℝ ↦ g 0 - g 1) = gaussianReal 0 2 := by
    simpa [Pi.add_def, sub_eq_add_neg, show (1 : ℝ≥0) + 1 = 2 by norm_num] using
      gaussianReal_add_gaussianReal_of_indepFun hindep hlaw0 hlaw1
  have hint := (integral_map (μ := μ) (φ := fun g : Fin 2 → ℝ ↦ g 0 - g 1)
    (by fun_prop) (by fun_prop : Continuous (abs : ℝ → ℝ)).aestronglyMeasurable).symm
  rw [hsub_map] at hint
  rw [hint, integral_abs_gaussianReal, Real.sqrt_div (by norm_num)]
  norm_num

private lemma integral_max_fin_two_gaussianReal :
    ∫ g : Fin 2 → ℝ, max (g 0) (g 1) ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      √(4 / Real.pi) / 2 := by
  set μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hpt (g : Fin 2 → ℝ) : max (g 0) (g 1) = (g 0 + g 1) / 2 + |g 0 - g 1| / 2 := by
    cases le_total (g 0) (g 1) with
    | inl h => rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    | inr h => rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [hpt]
  have hint (i : Fin 2) : Integrable (fun g : Fin 2 → ℝ ↦ g i) μ :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).integrable_comp
      IsGaussian.integrable_id.aestronglyMeasurable).mpr IsGaussian.integrable_id
  have hmean1 : ∫ g : Fin 2 → ℝ, g 1 ∂μ = 0 :=
    (integral_comp_mp (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1)
      measurable_id).trans (by simp [integral_id_gaussianReal])
  have hsum_int : Integrable (fun g : Fin 2 → ℝ ↦ (g 0 + g 1) / 2) μ :=
    ((hint 0).add (hint 1)).div_const 2
  have habs_int : Integrable (fun g : Fin 2 → ℝ ↦ |g 0 - g 1| / 2) μ :=
    ((hint 0).sub (hint 1)).abs.div_const 2
  have h01 : ∫ g : Fin 2 → ℝ, (g 0 + g 1) / 2 ∂μ = 0 := by
    rw [integral_div]
    have hadd : ∫ g : Fin 2 → ℝ, (g 0 + g 1) ∂μ = 0 := by
      rw [integral_add (hint 0) (hint 1), integral_eval_zero_pi_gaussianReal, hmean1, add_zero]
    rw [hadd, zero_div]
  rw [integral_add hsum_int habs_int, h01, zero_add, integral_div,
    integral_abs_sub_fin_two_gaussianReal]

private lemma integral_min_fin_two_gaussianReal :
    ∫ g : Fin 2 → ℝ, min (g 0) (g 1) ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      -(√(4 / Real.pi) / 2) := by
  have hpt (g : Fin 2 → ℝ) : min (g 0) (g 1) = -(max (-g 0) (-g 1)) := by
    cases le_total (g 0) (g 1) with
    | inl h => rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    | inr h => rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  simp_rw [hpt, integral_neg]
  have hm : Measurable (fun g : Fin 2 → ℝ ↦ max (g 0) (g 1)) :=
    (measurable_pi_apply 0).max (measurable_pi_apply 1)
  have h := (integral_comp_mp (measurePreserving_neg_pi_gaussianReal (ι := Fin 2)) hm).trans
    integral_max_fin_two_gaussianReal
  rw [h]

private lemma integral_gaussianReal_one_abs :
    ∫ g : Fin 1 → ℝ, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
      √(2 / Real.pi) := by
  have hnorm (g : Fin 1 → ℝ) : ‖WithLp.toLp 2 g‖ = |g 0| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  simp_rw [hnorm]
  exact (integral_comp_mp (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0)
    (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable).trans
    (by simpa using integral_abs_gaussianReal 1)

private lemma integral_scalar_unit_stdGaussianMatrix_one_one (c : ℝ) :
    ∫ G, ({c • EuclideanSpace.single 0 (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1))).sup'
        (Finset.singleton_nonempty _) (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1) =
      |c| * √(2 / Real.pi) := by
  have hpt (G : Matrix (Fin 1) (Fin 1) ℝ) :
      ({c • EuclideanSpace.single 0 (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1))).sup'
        (Finset.singleton_nonempty _) (fun x ↦ ‖G.toEuclideanLin x‖) = |c| * |G 0 0| := by
    rw [Finset.sup'_singleton, map_smul, norm_smul, Real.norm_eq_abs]
    congr 1; simp [EuclideanSpace.norm_eq, Matrix.toLpLin_apply, Real.sqrt_sq_eq_abs]
  simp_rw [hpt, integral_const_mul]
  have hmap : (stdGaussianMatrix 1 1).map (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0) =
      gaussianReal 0 1 := by
    simpa [stdGaussianMatrix_def] using map_apply_matrixNormalMeasure
      (0 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one 0 0
  have hint := (integral_map (μ := stdGaussianMatrix 1 1)
    (φ := fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0)
    (Matrix.measurable_apply (i := 0) (j := 0)).aemeasurable
    (continuous_abs : Continuous (abs : ℝ → ℝ)).aestronglyMeasurable).symm
  rw [hmap] at hint
  exact congrArg (|c| * ·) (hint.trans (by simpa using integral_abs_gaussianReal 1))

/-- **Non-vacuity witness (`1 × 1` Hopfield comparison tightness).** For `X = {e₀}` on
`EuclideanSpace ℝ (Fin 1)`, every `x ∈ X` has `‖x‖ = 1`, and both the Hopfield `sup'` and `inf'`
expectations under `stdGaussianMatrix 1 1` equal `√(2 / π)`, matching the Gaussian comparison
upper and lower bounds with exact equality. -/
theorem hopfield_one_one_witness :
    let X : Finset (EuclideanSpace ℝ (Fin 1)) := {EuclideanSpace.single 0 1}
    let hX : X.Nonempty := Finset.singleton_nonempty _
    (∀ x ∈ X, ‖x‖ = 1) ∧
      (∫ G, X.sup' hX (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1) =
        √(2 / Real.pi)) ∧
      (∫ G, X.inf' hX (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1) =
        √(2 / Real.pi)) ∧
      ((∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) +
        ∫ h, X.sup' hX (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = √(2 / Real.pi)) ∧
      ((∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) -
        ∫ h, X.sup' hX (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = √(2 / Real.pi)) := by
  dsimp only
  have hunit : ∀ x ∈ ({EuclideanSpace.single 0 (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1))),
      ‖x‖ = 1 := fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; simp
  have hsup : ∫ G, ({EuclideanSpace.single 0 (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1))).sup'
        (Finset.singleton_nonempty _) (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1) =
      √(2 / Real.pi) := by simpa using integral_scalar_unit_stdGaussianMatrix_one_one 1
  have hinf : ∫ G, ({EuclideanSpace.single 0 (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1))).inf'
        (Finset.singleton_nonempty _) (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1) =
      √(2 / Real.pi) := by simpa only [Finset.inf'_singleton, Finset.sup'_singleton] using hsup
  have hinner0 : ∫ h : Fin 1 → ℝ,
      ({EuclideanSpace.single 0 (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1))).sup'
        (Finset.singleton_nonempty _) (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
      ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = 0 := by
    simpa using integral_sup'_single_inner_zero 1
  exact ⟨hunit, hsup, hinf, by rw [integral_gaussianReal_one_abs, hinner0, add_zero],
    by rw [integral_gaussianReal_one_abs, hinner0, sub_zero]⟩

/-- **Sharpness witness for same-row increment dominance in Gordon's inequality.**
With `I = Fin 1` and `J = Fin 2`, the different-row condition holds vacuously, but taking
independent `N(0, 1)` entries `A (0, 0) = ![1, 0]`, `A (0, 1) = ![0, 1]` versus identical
`N(0, 1)` entries `B (0, 0) = B (0, 1) = ![1]` violates same-row dominance and reverses
`𝔼[min_i max_j X] ≤ 𝔼[min_i max_j Y]` (`√(4 / π) / 2 > 0`). -/
theorem gordon_same_row_sharpness_witness :
    let A : Fin 1 × Fin 2 → Fin 2 → ℝ := fun p ↦ if p.2 = 0 then ![1, 0] else ![0, 1]
    let B : Fin 1 × Fin 2 → Fin 1 → ℝ := fun _ ↦ ![1]
    (∀ i i' : Fin 1, i ≠ i' → ∀ j j' : Fin 2,
      ∑ b : Fin 1, (B (i, j) b - B (i', j') b) ^ 2 ≤
        ∑ a : Fin 2, (A (i, j) a - A (i', j') a) ^ 2) ∧
      ¬ (∀ i : Fin 1, ∀ j j' : Fin 2,
        ∑ a : Fin 2, (A (i, j) a - A (i, j') a) ^ 2 ≤
          ∑ b : Fin 1, (B (i, j) b - B (i, j') b) ^ 2) ∧
      ¬ (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 2, A (i, j) a * g a)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) ≤
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ b : Fin 1, B (i, j) b * h b)
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) := by
  dsimp only
  refine ⟨fun i i' hii' ↦ False.elim (hii' (Subsingleton.elim i i')), ?_, ?_⟩
  · intro h; have h01 := h 0 0 1; simp [Fin.sum_univ_two] at h01; norm_num at h01
  · have hptA (g : Fin 2 → ℝ) : (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
          ∑ a : Fin 2, (if j = 0 then ![1, 0] else ![0, 1]) a * g a) = max (g 0) (g 1) := by
      have hrow : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
          ∑ a : Fin 2, (if j = 0 then ![1, 0] else ![0, 1]) a * g a) = max (g 0) (g 1) :=
        le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
            fin_cases j <;> simp [Fin.sum_univ_two])
          (max_le ((Finset.le_sup' (fun j : Fin 2 ↦ ∑ a : Fin 2,
              (if j = 0 then ![1, 0] else ![0, 1]) a * g a)
              (Finset.mem_univ (0 : Fin 2))).trans_eq' (by simp [Fin.sum_univ_two]))
            ((Finset.le_sup' (fun j : Fin 2 ↦ ∑ a : Fin 2,
              (if j = 0 then ![1, 0] else ![0, 1]) a * g a)
              (Finset.mem_univ (1 : Fin 2))).trans_eq' (by simp [Fin.sum_univ_two])))
      simp_rw [hrow, Finset.inf'_const]
    have hptB (h : Fin 1 → ℝ) : (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 2 ↦
          ∑ b : Fin 1, (![(1 : ℝ)] b) * h b) = h 0 := by
      simp_rw [Fin.sum_univ_one]; simp [Finset.sup'_const, Finset.inf'_const]
    simp_rw [hptA, hptB, integral_max_fin_two_gaussianReal, integral_eval_zero_pi_gaussianReal]
    have hpos : 0 < √(4 / Real.pi) / 2 :=
      div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)) zero_lt_two
    linarith

/-- **Sharpness witness for different-row increment dominance in Gordon's inequality.**
With `I = Fin 2` and `J = Fin 1`, the same-row condition holds trivially, but taking identical
`N(0, 1)` rows `A (0, 0) = A (1, 0) = ![1]` versus independent `N(0, 1)` rows `B (0, 0) = ![1, 0]`,
`B (1, 0) = ![0, 1]` violates different-row dominance and reverses
`𝔼[min_i max_j X] ≤ 𝔼[min_i max_j Y]` (`0 > -√(4 / π) / 2`). -/
theorem gordon_diff_row_sharpness_witness :
    let A : Fin 2 × Fin 1 → Fin 1 → ℝ := fun _ ↦ ![1]
    let B : Fin 2 × Fin 1 → Fin 2 → ℝ := fun p ↦ if p.1 = 0 then ![1, 0] else ![0, 1]
    (∀ i : Fin 2, ∀ j j' : Fin 1,
      ∑ a : Fin 1, (A (i, j) a - A (i, j') a) ^ 2 ≤
        ∑ b : Fin 2, (B (i, j) b - B (i, j') b) ^ 2) ∧
      ¬ (∀ i i' : Fin 2, i ≠ i' → ∀ j j' : Fin 1,
        ∑ b : Fin 2, (B (i, j) b - B (i', j') b) ^ 2 ≤
          ∑ a : Fin 1, (A (i, j) a - A (i', j') a) ^ 2) ∧
      ¬ (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 1 ↦ ∑ a : Fin 1, A (i, j) a * g a)
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) ≤
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 1 ↦ ∑ b : Fin 2, B (i, j) b * h b)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) := by
  dsimp only
  refine ⟨fun i j j' ↦ by rcases Subsingleton.elim j j' with rfl; simp, ?_, ?_⟩
  · intro h; have h01 := h 0 1 (by decide) 0 0; simp [Fin.sum_univ_two] at h01; norm_num at h01
  · have hptA (g : Fin 1 → ℝ) : (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦
          ∑ a : Fin 1, (![(1 : ℝ)] a) * g a) = g 0 := by
      simp_rw [Fin.sum_univ_one]; simp [Finset.sup'_const, Finset.inf'_const]
    have hptB (h : Fin 2 → ℝ) : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦
          ∑ b : Fin 2, (if i = 0 then ![1, 0] else ![0, 1]) b * h b) = min (h 0) (h 1) := by
      have hrow (i : Fin 2) : (Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦
          ∑ b : Fin 2, (if i = 0 then ![1, 0] else ![0, 1]) b * h b) =
          if i = 0 then h 0 else h 1 := by
        rw [show (fun _ : Fin 1 ↦ ∑ b : Fin 2, (if i = 0 then ![1, 0] else ![0, 1]) b * h b) =
          fun _ ↦ if i = 0 then h 0 else h 1 from funext fun _ ↦ by
            fin_cases i <;> simp [Fin.sum_univ_two]]
        exact Finset.sup'_const Finset.univ_nonempty _
      simp_rw [hrow]
      refine le_antisymm (le_min
        ((Finset.inf'_le (fun i : Fin 2 ↦ if i = 0 then h 0 else h 1)
          (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp))
        ((Finset.inf'_le (fun i : Fin 2 ↦ if i = 0 then h 0 else h 1)
          (Finset.mem_univ (1 : Fin 2))).trans_eq (by simp)))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp)
    simp_rw [hptA, hptB, integral_eval_zero_pi_gaussianReal, integral_min_fin_two_gaussianReal]
    have hpos : 0 < √(4 / Real.pi) / 2 :=
      div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)) zero_lt_two
    linarith

/-- **Sharpness witness for the unit-norm hypothesis `‖x‖ = 1` in the Hopfield lower bound.**
Taking `X = {(1 / 2) • e₀}` satisfies `∀ x ∈ X, ‖x‖ ≤ 1`, violates `‖x‖ = 1`, and strictly
reverses the Hopfield lower bound (`(1 / 2) √(2 / π) < √(2 / π)`). -/
theorem hopfield_lower_unit_norm_sharpness_witness :
    let X : Finset (EuclideanSpace ℝ (Fin 1)) := {(1 / 2 : ℝ) • EuclideanSpace.single 0 1}
    let hX : X.Nonempty := Finset.singleton_nonempty _
    (∀ x ∈ X, ‖x‖ ≤ 1) ∧
      ¬ (∀ x ∈ X, ‖x‖ = 1) ∧
      ¬ ((∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) -
          (∫ h, X.sup' hX (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
            ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) ≤
        ∫ G, X.inf' hX (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1)) := by
  dsimp only
  have hle1 : ∀ x ∈ ({(1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} :
      Finset (EuclideanSpace ℝ (Fin 1))), ‖x‖ ≤ 1 := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx, norm_smul]; norm_num
  have hne1 : ¬ ∀ x ∈ ({(1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} :
      Finset (EuclideanSpace ℝ (Fin 1))), ‖x‖ = 1 := fun h ↦ by
    have h0 := h ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) (Finset.mem_singleton_self _)
    rw [norm_smul] at h0; norm_num at h0
  have hinf : ∫ G, ({(1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} :
      Finset (EuclideanSpace ℝ (Fin 1))).inf' (Finset.singleton_nonempty _)
        (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1) = (1 / 2) * √(2 / Real.pi) := by
    simpa only [Finset.inf'_singleton, Finset.sup'_singleton,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      integral_scalar_unit_stdGaussianMatrix_one_one (1 / 2)
  refine ⟨hle1, hne1, ?_⟩
  rw [integral_gaussianReal_one_abs, integral_sup'_single_inner_zero (1 / 2), sub_zero, hinf]
  have hpos : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)
  linarith

/-- **Sharpness witness for the closed-unit-ball hypothesis `‖x‖ ≤ 1` in the Hopfield upper
bound.** Taking `X = {2 • e₀}` violates `‖x‖ ≤ 1` and strictly exceeds the Hopfield upper bound
(`2 √(2 / π) > √(2 / π)`). -/
theorem hopfield_upper_unit_ball_sharpness_witness :
    let X : Finset (EuclideanSpace ℝ (Fin 1)) := {(2 : ℝ) • EuclideanSpace.single 0 1}
    let hX : X.Nonempty := Finset.singleton_nonempty _
    ¬ (∀ x ∈ X, ‖x‖ ≤ 1) ∧
      ¬ (∫ G, X.sup' hX (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1) ≤
        (∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) +
          ∫ h, X.sup' hX (fun x ↦ ⟪WithLp.toLp 2 h, x⟫)
            ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) := by
  dsimp only
  have hnot : ¬ ∀ x ∈ ({(2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} :
      Finset (EuclideanSpace ℝ (Fin 1))), ‖x‖ ≤ 1 := fun h ↦ by
    have h0 := h ((2 : ℝ) • EuclideanSpace.single 0 1) (Finset.mem_singleton_self _)
    rw [norm_smul] at h0; norm_num at h0
  have hsup : ∫ G, ({(2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} :
      Finset (EuclideanSpace ℝ (Fin 1))).sup' (Finset.singleton_nonempty _)
        (fun x ↦ ‖G.toEuclideanLin x‖) ∂(stdGaussianMatrix 1 1) = 2 * √(2 / Real.pi) := by
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      integral_scalar_unit_stdGaussianMatrix_one_one 2
  refine ⟨hnot, ?_⟩
  rw [hsup, integral_gaussianReal_one_abs, integral_sup'_single_inner_zero 2, add_zero]
  have hpos : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)
  linarith

end Witnesses

end ProbabilityTheory
