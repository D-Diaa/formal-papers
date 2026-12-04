module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.SuperbosonizationConst
public import PaperLib.Probability.RandomMatrixUniversality.SpectralMomentMap
public import PaperLib.Probability.RandomMatrixUniversality.TridiagonalMomentMap
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# Dumitriu--Edelman Tridiagonal Eigenvalue Density for Dyson Symmetry Classes

Unified Dumitriu--Edelman tridiagonal random matrix eigenvalue density across all three classical
Dyson symmetry classes $\beta \in \{1, 2, 4\}$ (`DysonIndex.orthogonal`, `DysonIndex.unitary`,
`DysonIndex.symplectic`) and all matrix dimensions $N = m + 1 \ge 1$, proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.dysonTridiagMeasure`: the independent Gaussian-diagonal and
  $\chi$-subdiagonal Dumitriu--Edelman law on $(\mathbb{R}^N) \times (\mathbb{R}^{N - 1})$ scaled
  to match the canonical Dyson Hermitian trace quadratic form $\gamma_2(\beta)\,
  \mathrm{tr}(H^2)/2$.
* `PaperLib.ProbabilityTheory.dysonGaussNormConst`: the Gaussian normalization constant
  $(2\pi / \gamma_2)^{N / 2} (\pi / \gamma_2)^{\beta N (N - 1) / 4}$.
* `PaperLib.ProbabilityTheory.dysonGaussOrderedDensity`: the ordered-chamber eigenvalue density
  $(N!\,\mathrm{FU}_N^{(\beta)} / Z_N^{(\beta)})
  \exp(-\gamma_2 \sum_i \lambda_i^2 / 2) \prod_{i < j} |\lambda_i - \lambda_j|^\beta$.

## Main results

* `PaperLib.ProbabilityTheory.map_eigenvalues₀_dysonTridiagMeasure`: pushing forward
  `dysonTridiagMeasure β (m + 1)` by the ordered tridiagonal eigenvalue map
  `triEigenvalues m ∘ packTri m` yields Lebesgue measure restricted to the strictly decreasing
  Weyl chamber $\{ \lambda : \mathrm{Fin}\,(m + 1) \to \mathbb{R} \mid \mathrm{StrictAnti}\,\lambda
  \}$ with density `dysonGaussOrderedDensity β (m + 1)`.

## References

* I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830--5847.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier/Academic
  Press, Amsterdam, 2004.
* P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs
  Series 34, Princeton University Press, Princeton, NJ, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Section 1: Public Definitions and Basic API -/

/-- The Dumitriu--Edelman tridiagonal probability measure for Dyson index $\beta \in \{1, 2, 4\}$
and dimension $N$, with independent $\mathcal{N}(0, \gamma_2(\beta)^{-1})$ diagonal entries and
$\chi_{\beta (N - 1 - j)}$ subdiagonal entries scaled by $(2 \gamma_2(\beta))^{-1/2}$. -/
def dysonTridiagMeasure (β : DysonIndex) (N : ℕ) :
    Measure ((Fin N → ℝ) × (Fin (N - 1) → ℝ)) :=
  (Measure.pi fun _ : Fin N ↦
    gaussianReal 0 ⟨(β.gamma2 : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩).prod
    (Measure.pi fun j : Fin (N - 1) ↦
      chiMeasure (((β : ℕ) : ℝ) * ((N - 1 - j.1 : ℕ) : ℝ))
        (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹)

/-- Definitional expansion of `dysonTridiagMeasure`. -/
theorem dysonTridiagMeasure_def (β : DysonIndex) (N : ℕ) :
    dysonTridiagMeasure β N =
      (Measure.pi fun _ : Fin N ↦
        gaussianReal 0 ⟨(β.gamma2 : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩).prod
        (Measure.pi fun j : Fin (N - 1) ↦
          chiMeasure (((β : ℕ) : ℝ) * ((N - 1 - j.1 : ℕ) : ℝ))
            (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) := by
  rfl

/-- `dysonTridiagMeasure β N` is a probability measure for all `β : DysonIndex` and `N : ℕ`. -/
instance instIsProbabilityMeasureDysonTridiagMeasure (β : DysonIndex) (N : ℕ) :
    IsProbabilityMeasure (dysonTridiagMeasure β N) := by
  let v0 : ℝ≥0 := ⟨(β.gamma2 : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  have : ∀ j : Fin (N - 1),
      IsProbabilityMeasure (chiMeasure (((β : ℕ) : ℝ) * ((N - 1 - j.1 : ℕ) : ℝ))
        (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) := fun j ↦
    isProbabilityMeasure_chiMeasure (by positivity) (by positivity)
  change IsProbabilityMeasure
    ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 v0).prod
      (Measure.pi fun j : Fin (N - 1) ↦
        chiMeasure (((β : ℕ) : ℝ) * ((N - 1 - j.1 : ℕ) : ℝ))
          (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹))
  infer_instance

/-- Gaussian normalization constant
$(2\pi / \gamma_2(\beta))^{N / 2} (\pi / \gamma_2(\beta))^{\beta N (N - 1) / 4}$
matching $\int \exp(-\mathrm{tr}(H^2)/2)\, d[H]$ on `DysonHermMatrix β N`. -/
def dysonGaussNormConst (β : DysonIndex) (N : ℕ) : ℝ :=
  (2 * Real.pi / (β.gamma2 : ℝ)) ^ ((N : ℝ) / 2) *
    (Real.pi / (β.gamma2 : ℝ)) ^ (((β : ℕ) : ℝ) * (N : ℝ) * ((N : ℝ) - 1) / 4)

/-- Definitional expansion of `dysonGaussNormConst`. -/
theorem dysonGaussNormConst_def (β : DysonIndex) (N : ℕ) :
    dysonGaussNormConst β N =
      (2 * Real.pi / (β.gamma2 : ℝ)) ^ ((N : ℝ) / 2) *
        (Real.pi / (β.gamma2 : ℝ)) ^ (((β : ℕ) : ℝ) * (N : ℝ) * ((N : ℝ) - 1) / 4) := by rfl

@[simp] theorem dysonGaussNormConst_zero (β : DysonIndex) : dysonGaussNormConst β 0 = 1 := by
  simp [dysonGaussNormConst_def]

/-- Strict positivity of `dysonGaussNormConst β N`. -/
theorem dysonGaussNormConst_pos (β : DysonIndex) (N : ℕ) : 0 < dysonGaussNormConst β N := by
  rw [dysonGaussNormConst_def]
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)

/-- Ordered-chamber Gaussian eigenvalue density for Dyson index $\beta \in \{1, 2, 4\}$ and
dimension $N$. -/
def dysonGaussOrderedDensity (β : DysonIndex) (N : ℕ) (lam : Fin N → ℝ) : ℝ :=
  ((N.factorial : ℝ) * dysonFlagUnitRatio β N / dysonGaussNormConst β N) *
    Real.exp (-(β.gamma2 : ℝ) * (∑ i : Fin N, lam i ^ 2) / 2) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |lam i - lam j| ^ ((β : ℕ) : ℝ)

/-- Definitional expansion of `dysonGaussOrderedDensity`. -/
theorem dysonGaussOrderedDensity_def (β : DysonIndex) (N : ℕ) (lam : Fin N → ℝ) :
    dysonGaussOrderedDensity β N lam =
      ((N.factorial : ℝ) * dysonFlagUnitRatio β N / dysonGaussNormConst β N) *
        Real.exp (-(β.gamma2 : ℝ) * (∑ i : Fin N, lam i ^ 2) / 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |lam i - lam j| ^ ((β : ℕ) : ℝ) := by rfl

@[simp] theorem dysonGaussOrderedDensity_zero (β : DysonIndex) (lam : Fin 0 → ℝ) :
    dysonGaussOrderedDensity β 0 lam = 1 := by simp [dysonGaussOrderedDensity_def]

/-- Nonnegativity of `dysonGaussOrderedDensity`. -/
theorem dysonGaussOrderedDensity_nonneg (β : DysonIndex) (N : ℕ) (lam : Fin N → ℝ) :
    0 ≤ dysonGaussOrderedDensity β N lam := by
  rw [dysonGaussOrderedDensity_def]
  refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (dysonFlagUnitRatio_pos β N).le) (dysonGaussNormConst_pos β N).le) (Real.exp_nonneg _)) ?_
  exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _

private lemma measurable_vdm_rpow (N : ℕ) (p : ℝ) :
    Measurable fun lam : Fin N → ℝ ↦
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |lam i - lam j| ^ p :=
  Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
    (continuous_abs.measurable.comp
      ((measurable_pi_apply (X := fun _ : Fin N ↦ ℝ) i).sub (measurable_pi_apply j))).pow_const p

/-- Measurability of `dysonGaussOrderedDensity β N`. -/
theorem measurable_dysonGaussOrderedDensity (β : DysonIndex) (N : ℕ) :
    Measurable (dysonGaussOrderedDensity β N) := by
  have hfn : dysonGaussOrderedDensity β N = fun lam ↦
      ((N.factorial : ℝ) * dysonFlagUnitRatio β N / dysonGaussNormConst β N) *
        Real.exp (-(β.gamma2 : ℝ) * (∑ i : Fin N, lam i ^ 2) / 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |lam i - lam j| ^ ((β : ℕ) : ℝ) :=
    funext (dysonGaussOrderedDensity_def β N)
  rw [hfn]
  refine (measurable_const.mul (Real.measurable_exp.comp
    ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2)).div_const 2))).mul (measurable_vdm_rpow N _)

/-! ### Section 2: Product Measures, Dirichlet Simplex Integral, and Constant Algebra -/

section Helpers

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_fullWeights_rpow (m : ℕ) (p : ℝ) :
    Measurable fun w' : Fin m → ℝ ↦ ∏ r : Fin (m + 1), (fullWeights w' r) ^ p := by
  refine Finset.measurable_prod _ fun r _ ↦ Measurable.pow_const ?_ p
  refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · simp_rw [fullWeights_last]
    exact measurable_const.sub (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  · simp_rw [fullWeights_castSucc]
    exact measurable_pi_apply j

private lemma lintegral_fin_prod {n : ℕ} (g : Fin n → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, g i (x i) ∂volume =
      ∏ i : Fin n, ∫⁻ t : ℝ, g i t ∂volume := by
  induction n with
  | zero =>
    change ∫⁻ _ : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) = 1
    simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hcomp : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), g i (x i) ∂volume =
        ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) ∂volume := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      exact lintegral_congr fun p ↦ by simp [e, Fin.prod_univ_succ]
    rw [hcomp]
    have hmeas_tail : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, g j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun (j : Fin n) _ ↦
        (hg j.succ).comp (measurable_pi_apply j)
    have hprod_mul := lintegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ))) (hg 0).aemeasurable hmeas_tail.aemeasurable
    change ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)
        ∂(volume.prod volume) = _
    rw [hprod_mul, ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_eq_withDensity_prod {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hprob : ∀ i, IsProbabilityMeasure (volume.withDensity (f i))) :
    Measure.pi (fun i ↦ volume.withDensity (f i)) =
      volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, f i (x i)) := by
  refine Measure.pi_eq (μ := fun i ↦ volume.withDensity (f i)) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin n, f i (y i)) x =
        ∏ i : Fin n, (s i).indicator (f i) (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind]
  rw [lintegral_fin_prod (fun i ↦ (s i).indicator (f i)) fun i ↦ (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private lemma lintegral_openSimplex_fullWeights_rpow (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫⁻ w' in openSimplex m,
        ENNReal.ofReal (∏ r : Fin (m + 1), (fullWeights w' r) ^ (α - 1)) ∂volume =
      ENNReal.ofReal (Real.Gamma α ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) * α)) := by
  let ι := {i : Fin (m + 1) // i ≠ Fin.last m}
  let eIdx : Fin m ≃ ι :=
    { toFun := fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩
      invFun := fun i ↦ ⟨i.1.1, by
        have hlt := i.1.isLt
        have hne : i.1.1 ≠ m := fun h ↦ i.2 (Fin.ext h)
        omega⟩
      left_inv := fun j ↦ Fin.ext rfl
      right_inv := fun i ↦ Subtype.ext (Fin.ext rfl) }
  let e : (Fin m → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) eIdx
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) eIdx
  have he_apply : ∀ (w' : Fin m → ℝ) (j : Fin m), e w' (eIdx j) = w' j := fun w' j ↦ by
    simp [e, MeasurableEquiv.coe_piCongrLeft]
  have hsum_eq : ∀ w' : Fin m → ℝ, ∑ i : ι, e w' i = ∑ j : Fin m, w' j := fun w' ↦ by
    rw [← Equiv.sum_comp eIdx]; exact Finset.sum_congr rfl fun j _ ↦ he_apply w' j
  have hmem_iff : ∀ w' : Fin m → ℝ,
      e w' ∈ dirichletChartRegion (Fin.last m) ↔ w' ∈ openSimplex m := fun w' ↦ by
    rw [mem_dirichletChartRegion_iff, mem_openSimplex, hsum_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ by rw [← he_apply w' j]; exact h1 (eIdx j), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by rw [← eIdx.apply_symm_apply i, he_apply]; exact h1 _, h2⟩⟩
  let a : Fin (m + 1) → ℝ := fun _ ↦ α
  have hC_pos : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) * α) / Real.Gamma α ^ (m + 1) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (Real.Gamma_pos_of_pos hα) _)
  have hC_eq : Real.Gamma (∑ i : Fin (m + 1), a i) / (∏ i : Fin (m + 1), Real.Gamma (a i)) =
      Real.Gamma (((m + 1 : ℕ) : ℝ) * α) / Real.Gamma α ^ (m + 1) := by
    simp [a, Finset.sum_const, Finset.prod_const, nsmul_eq_mul]
  have hcomp : ∫⁻ w' : Fin m → ℝ, dirichletChartPDF a (Fin.last m) (e w') ∂volume = 1 := by
    rw [hmp.lintegral_comp_emb e.measurableEmbedding,
      lintegral_dirichletChartPDF_eq_one (fun _ ↦ hα) (Fin.last m)]
  have hrew : ∀ w' : Fin m → ℝ, dirichletChartPDF a (Fin.last m) (e w') =
        (openSimplex m).indicator (fun w' ↦
          ENNReal.ofReal (Real.Gamma (((m + 1 : ℕ) : ℝ) * α) / Real.Gamma α ^ (m + 1)) *
            ENNReal.ofReal (∏ r : Fin (m + 1), (fullWeights w' r) ^ (α - 1))) w' := fun w' ↦ by
    by_cases hw : w' ∈ openSimplex m
    · have hw' : e w' ∈ dirichletChartRegion (Fin.last m) := (hmem_iff w').mpr hw
      rw [Set.indicator_of_mem hw, dirichletChartPDF_of_mem a hw', hC_eq,
        ← ENNReal.ofReal_mul hC_pos.le, mul_assoc]
      congr 2; rw [Fin.prod_univ_castSucc, fullWeights_last, hsum_eq]; congr 1
      rw [← Equiv.prod_comp eIdx]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [he_apply, fullWeights_castSucc]
    · rw [Set.indicator_of_notMem hw, dirichletChartPDF_of_notMem a (mt (hmem_iff w').mp hw)]
  simp_rw [hrew] at hcomp
  have hmeas_w : Measurable fun w' : Fin m → ℝ ↦
      ENNReal.ofReal (∏ r : Fin (m + 1), (fullWeights w' r) ^ (α - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_fullWeights_rpow m (α - 1))
  rw [lintegral_indicator (measurableSet_openSimplex m), lintegral_const_mul _ hmeas_w] at hcomp
  have hmul : ENNReal.ofReal (Real.Gamma (((m + 1 : ℕ) : ℝ) * α) / Real.Gamma α ^ (m + 1)) *
      ENNReal.ofReal (Real.Gamma α ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) * α)) = 1 := by
    rw [← ENNReal.ofReal_mul hC_pos.le]
    have hG1 : Real.Gamma α ^ (m + 1) ≠ 0 := (pow_pos (Real.Gamma_pos_of_pos hα) _).ne'
    have hG2 : Real.Gamma (((m + 1 : ℕ) : ℝ) * α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [show (Real.Gamma (((m + 1 : ℕ) : ℝ) * α) / Real.Gamma α ^ (m + 1)) *
        (Real.Gamma α ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) * α)) = 1 by
        field_simp [hG1, hG2], ENNReal.ofReal_one]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hC_pos).ne' ENNReal.ofReal_ne_top).mp
    (hcomp.trans hmul.symm)

private def dysonTriBaseConst (β : DysonIndex) (m : ℕ) : ℝ :=
  ((2 * Real.pi / (β.gamma2 : ℝ)) ^ (((m + 1 : ℕ) : ℝ) / 2))⁻¹ *
    (β.gamma2 : ℝ) ^ (((β : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 4) *
    (∏ j : Fin m, Real.Gamma (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) / 2))⁻¹

private lemma dysonTriBaseConst_pos (β : DysonIndex) (m : ℕ) :
    0 < dysonTriBaseConst β m := by
  dsimp only [dysonTriBaseConst]
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  refine mul_pos (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos hg2 _)) (inv_pos.mpr (Finset.prod_pos fun j _ ↦ ?_))
  have hmj : (0 : ℝ) < (m - j.1 : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt)
  exact Real.Gamma_pos_of_pos (by positivity)

private lemma sum_fin_sub_eq (m : ℕ) :
    (∑ j : Fin m, ((m - j.1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]; push_cast; ring

private lemma prod_Icc_pi_beta_pred (β : DysonIndex) (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 (m + 1), Real.pi ^ (((β : ℕ) : ℝ) * ((j : ℝ) - 1) / 2)) =
      Real.pi ^ (((β : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 4) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, ← Real.rpow_add Real.pi_pos]
    congr 1; push_cast; ring

private lemma prod_gamma_fin_eq_Icc (β : DysonIndex) (m : ℕ) :
    (∏ j : Fin m, Real.Gamma (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) / 2)) =
      ∏ k ∈ Finset.Icc 1 m, Real.Gamma (((β : ℕ) : ℝ) * (k : ℝ) / 2) := by
  refine Finset.prod_bij (fun j _ ↦ m - j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _; exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt j.isLt, Nat.sub_le m j.1⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact ⟨⟨m - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

private lemma dysonTriBaseConst_mul_dirichlet_eq (β : DysonIndex) (m : ℕ) :
    dysonTriBaseConst β m *
        (Real.Gamma (((β : ℕ) : ℝ) / 2) ^ (m + 1) /
          Real.Gamma (((m + 1 : ℕ) : ℝ) * (((β : ℕ) : ℝ) / 2))) =
      ((m + 1).factorial : ℝ) * dysonFlagUnitRatio β (m + 1) /
        dysonGaussNormConst β (m + 1) := by
  dsimp only [dysonTriBaseConst]
  rw [dysonFlagUnitRatio_def, dysonGaussNormConst_def, prod_gamma_fin_eq_Icc]
  have hfact_ne : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  have hflag :
      ((m + 1).factorial : ℝ) *
        ((1 / ((m + 1).factorial : ℝ)) *
          ∏ j ∈ Finset.Icc 1 (m + 1),
            Real.pi ^ (((β : ℕ) : ℝ) * ((j : ℝ) - 1) / 2) *
              Real.Gamma (((β : ℕ) : ℝ) / 2) /
              Real.Gamma (((β : ℕ) : ℝ) * (j : ℝ) / 2)) =
      Real.pi ^ (((β : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 4) *
        Real.Gamma (((β : ℕ) : ℝ) / 2) ^ (m + 1) /
        ((∏ k ∈ Finset.Icc 1 m, Real.Gamma (((β : ℕ) : ℝ) * (k : ℝ) / 2)) *
          Real.Gamma (((m + 1 : ℕ) : ℝ) * (((β : ℕ) : ℝ) / 2))) := by
    rw [← mul_assoc, mul_one_div_cancel hfact_ne, one_mul, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, prod_Icc_pi_beta_pred, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel, Finset.prod_Icc_succ_top (by omega)]
    congr 2; ring_nf
  rw [hflag, show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    Real.div_rpow Real.pi_pos.le hg2.le]
  have hpi_ne : Real.pi ^ (((β : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hg2_ne : (β.gamma2 : ℝ) ^ (((β : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos hg2 _).ne'
  have h2pi_ne : (2 * Real.pi / (β.gamma2 : ℝ)) ^ (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hGprod_ne : (∏ k ∈ Finset.Icc 1 m, Real.Gamma (((β : ℕ) : ℝ) * (k : ℝ) / 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
      have hk1 : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGtop_ne : Real.Gamma (((m + 1 : ℕ) : ℝ) * (((β : ℕ) : ℝ) / 2)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hpi_ne, hg2_ne, h2pi_ne, hGprod_ne, hGtop_ne]

end Helpers

/-! ### Section 3: Packed Tridiagonal Lebesgue Density and Moment-Map Pushforward -/

section DensityProof

private def dysonTridiagDensityReal (β : DysonIndex) (m : ℕ) (v : Fin (2 * m + 1) → ℝ) : ℝ :=
  let a := ((packTri m).symm v).1
  let b := ((packTri m).symm v).2
  2 ^ m * dysonTriBaseConst β m *
    (∏ j : Fin m, (b j) ^ (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) - 1)) *
    Real.exp (-(β.gamma2 : ℝ) *
      ((∑ i : Fin (m + 1), a i ^ 2) + 2 * ∑ j : Fin m, b j ^ 2) / 2)

private lemma prod_gaussian_chi_eq_dysonTridiagDensityReal (β : DysonIndex) (m : ℕ)
    {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ triDomain m) :
    (∏ i : Fin (m + 1),
        gaussianPDFReal 0 (⟨(β.gamma2 : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩ : ℝ≥0)
          (((packTri m).symm v).1 i)) *
      (∏ j : Fin m,
        chiPDFReal (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
          (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ (((packTri m).symm v).2 j)) =
      dysonTridiagDensityReal β m v := by
  set a := ((packTri m).symm v).1
  set b := ((packTri m).symm v).2
  have hb : ∀ j : Fin m, 0 < b j := mem_triDomain.mp hv
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  let v0 : ℝ≥0 := ⟨(β.gamma2 : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  have hgauss : (∏ i : Fin (m + 1), gaussianPDFReal 0 v0 (a i)) =
      ((2 * Real.pi / (β.gamma2 : ℝ)) ^ (((m + 1 : ℕ) : ℝ) / 2))⁻¹ *
        Real.exp (-(β.gamma2 : ℝ) * (∑ i : Fin (m + 1), a i ^ 2) / 2) := by
    have hterm (i : Fin (m + 1)) : gaussianPDFReal 0 v0 (a i) =
        (Real.sqrt (2 * Real.pi / (β.gamma2 : ℝ)))⁻¹ *
          Real.exp (-(β.gamma2 : ℝ) * a i ^ 2 / 2) := by
      rw [gaussianPDFReal_def]; simp only [sub_zero]
      change (Real.sqrt (2 * Real.pi * (β.gamma2 : ℝ)⁻¹))⁻¹ *
          Real.exp (-a i ^ 2 / (2 * (β.gamma2 : ℝ)⁻¹)) = _
      rw [show 2 * Real.pi * (β.gamma2 : ℝ)⁻¹ = 2 * Real.pi / (β.gamma2 : ℝ) by ring,
        show -a i ^ 2 / (2 * (β.gamma2 : ℝ)⁻¹) = -(β.gamma2 : ℝ) * a i ^ 2 / 2 by
          field_simp [hg2.ne']]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      inv_pow, ← Real.exp_sum]
    have hpow : (Real.sqrt (2 * Real.pi / (β.gamma2 : ℝ))) ^ (m + 1) =
        (2 * Real.pi / (β.gamma2 : ℝ)) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hpow, show ∑ i : Fin (m + 1), -(β.gamma2 : ℝ) * a i ^ 2 / 2 =
      -(β.gamma2 : ℝ) * (∑ i : Fin (m + 1), a i ^ 2) / 2 by rw [← Finset.sum_div, ← Finset.mul_sum]]
  have hchi :
      (∏ j : Fin m, chiPDFReal (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
          (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ (b j)) =
      2 ^ m * (β.gamma2 : ℝ) ^ (((β : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 4) *
        (∏ j : Fin m, Real.Gamma (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) / 2))⁻¹ *
        (∏ j : Fin m, (b j) ^ (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) - 1)) *
        Real.exp (-(β.gamma2 : ℝ) * (∑ j : Fin m, b j ^ 2)) := by
    have hterm (j : Fin m) :
        chiPDFReal (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
          (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ (b j) =
          (2 * (β.gamma2 : ℝ) ^ (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) / 2) *
            (Real.Gamma (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) / 2))⁻¹) *
            (b j) ^ (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) - 1) *
            Real.exp (-(β.gamma2 : ℝ) * b j ^ 2) := by
      set k : ℝ := ((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ)
      have hk_pos : 0 < k := by
        have : 0 < m - j.1 := Nat.sub_pos_of_lt j.isLt; dsimp only [k]; positivity
      have hs_pos : 0 < (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      rw [chiPDFReal_of_pos hk_pos hs_pos (hb j),
        show -((b j / (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) ^ 2) / 2 = -(β.gamma2 : ℝ) * b j ^ 2 by
          rw [div_inv_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring,
        show (b j / (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) ^ (k - 1) =
          (b j) ^ (k - 1) * (Real.sqrt (2 * (β.gamma2 : ℝ))) ^ (k - 1) by
          rw [div_inv_eq_mul, Real.mul_rpow (hb j).le (Real.sqrt_nonneg _)]]
      have hpow_comb :
          (2 : ℝ) ^ (1 - k / 2) * (Real.sqrt (2 * (β.gamma2 : ℝ))) ^ (k - 1) /
            (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ = 2 * (β.gamma2 : ℝ) ^ (k / 2) := by
        have hsr_pos : 0 < Real.sqrt (2 * (β.gamma2 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        rw [div_inv_eq_mul, mul_assoc, ← Real.rpow_add_one hsr_pos.ne', sub_add_cancel,
          Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * k = k / 2 by ring, Real.mul_rpow two_pos.le hg2.le,
          ← mul_assoc, ← Real.rpow_add two_pos, show 1 - k / 2 + k / 2 = 1 by ring, Real.rpow_one]
      rw [← hpow_comb]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    rw [show (∏ j : Fin m, (β.gamma2 : ℝ) ^ (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) / 2)) =
        (β.gamma2 : ℝ) ^ (((β : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 4) by
      rw [← Real.rpow_sum_of_pos hg2, ← Finset.sum_div, ← Finset.mul_sum, sum_fin_sub_eq]
      congr 1; ring]
  rw [hgauss, hchi]; dsimp only [dysonTridiagDensityReal, dysonTriBaseConst, a, b]
  rw [show Real.exp (-(β.gamma2 : ℝ) * ((∑ i : Fin (m + 1), a i ^ 2) +
        2 * ∑ j : Fin m, b j ^ 2) / 2) =
      Real.exp (-(β.gamma2 : ℝ) * (∑ i : Fin (m + 1), a i ^ 2) / 2) *
        Real.exp (-(β.gamma2 : ℝ) * (∑ j : Fin m, b j ^ 2)) by rw [← Real.exp_add]; congr 1; ring]
  ring

private lemma map_packTri_dysonTridiagMeasure (β : DysonIndex) (m : ℕ) :
    (dysonTridiagMeasure β (m + 1)).map (packTri m) =
      volume.withDensity (fun v ↦
        (triDomain m).indicator (fun v ↦ ENNReal.ofReal (dysonTridiagDensityReal β m v)) v) := by
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
  let v0 : ℝ≥0 := ⟨(β.gamma2 : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  have hv0_ne : v0 ≠ 0 := fun h ↦ (inv_pos.mpr hg2).ne' (congrArg NNReal.toReal h)
  have hG : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 v0) =
      volume.withDensity (fun a : Fin (m + 1) → ℝ ↦
        ∏ i : Fin (m + 1), gaussianPDF 0 v0 (a i)) := by
    rw [show (fun _ : Fin (m + 1) ↦ gaussianReal 0 v0) =
      fun _ ↦ volume.withDensity (gaussianPDF 0 v0) from
      funext fun _ ↦ gaussianReal_of_var_ne_zero 0 hv0_ne]
    exact pi_withDensity_eq_withDensity_prod (fun _ ↦ gaussianPDF 0 v0)
      (fun _ ↦ measurable_gaussianPDF 0 v0)
      (fun _ ↦ by rw [← gaussianReal_of_var_ne_zero 0 hv0_ne]; infer_instance)
  have hC : (Measure.pi fun j : Fin m ↦
        chiMeasure (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ)) (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) =
      volume.withDensity (fun b : Fin m → ℝ ↦
        ∏ j : Fin m, chiPDF (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
          (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ (b j)) := by
    have hfun : (fun j : Fin m ↦
          chiMeasure (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ)) (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) =
        fun j ↦ volume.withDensity
          (chiPDF (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ)) (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) :=
      funext fun j ↦ chiMeasure_eq_withDensity
        (by have : 0 < m - j.1 := Nat.sub_pos_of_lt j.isLt; positivity)
    rw [hfun]
    refine pi_withDensity_eq_withDensity_prod _ (fun j ↦ measurable_chiPDF _ _) (fun j ↦ ?_)
    rw [← congrFun hfun j]; exact isProbabilityMeasure_chiMeasure (by positivity) (by positivity)
  let φ : (Fin (m + 1) → ℝ) × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
    (∏ i : Fin (m + 1), gaussianPDF 0 v0 (p.1 i)) *
      (∏ j : Fin m, chiPDF (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
        (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ (p.2 j))
  have hprod : dysonTridiagMeasure β (m + 1) = volume.withDensity φ := by
    have hdef : dysonTridiagMeasure β (m + 1) =
        (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 v0).prod
          (Measure.pi fun j : Fin m ↦ chiMeasure (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
            (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) := by
      simpa [Nat.add_sub_cancel, v0] using dysonTridiagMeasure_def β (m + 1)
    have hmf1 : Measurable (fun a : Fin (m + 1) → ℝ ↦
        ∏ i : Fin (m + 1), gaussianPDF 0 v0 (a i)) :=
      Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDF 0 v0).comp (measurable_pi_apply i)
    have hmf2 : Measurable (fun b : Fin m → ℝ ↦
        ∏ j : Fin m, chiPDF (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
          (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ (b j)) :=
      Finset.measurable_prod _ fun j _ ↦ (measurable_chiPDF _ _).comp (measurable_pi_apply j)
    rw [hdef, hG, hC, prod_withDensity hmf1 hmf2]; rfl
  rw [hprod]
  have hmp := volume_preserving_packTri m
  ext s hs
  rw [Measure.map_apply (packTri m).measurable hs,
    withDensity_apply _ ((packTri m).measurable hs), withDensity_apply _ hs,
    show ∫⁻ p in (packTri m) ⁻¹' s, φ p ∂volume = ∫⁻ v in s, φ ((packTri m).symm v) ∂volume by
      rw [← lintegral_indicator ((packTri m).measurable hs), ← lintegral_indicator hs,
        ← hmp.lintegral_comp_emb (packTri m).measurableEmbedding]
      exact lintegral_congr fun p ↦ by by_cases hp : packTri m p ∈ s <;> simp [hp]]
  refine setLIntegral_congr_fun hs fun v _ ↦ ?_
  by_cases hv : v ∈ triDomain m
  · rw [Set.indicator_of_mem hv]; simp only [φ, gaussianPDF_def, chiPDF_eq_ofReal]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 v0 _),
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ chiPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 v0 _),
      prod_gaussian_chi_eq_dysonTridiagDensityReal β m hv]
  · rw [Set.indicator_of_notMem hv]; simp only [mem_triDomain, not_forall, not_lt] at hv
    rcases hv with ⟨j₀, hj₀⟩
    simp only [φ]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (chiPDF_of_nonpos hj₀), mul_zero]

private lemma measurable_triEigenvalues (m : ℕ) : Measurable (triEigenvalues m) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hfn : (fun v ↦ triEigenvalues m v i) = fun v ↦
      (isHermitian_triMat m v).eigenvalues₀ (finCongr (Fintype.card_fin (m + 1)).symm i) :=
    funext fun v ↦ triEigenvalues_apply m v i
  rw [hfn]
  have hcont_mat : Continuous (triMat m) :=
    continuous_matrix fun r c ↦ by simp only [triMat_apply]; split_ifs <;> fun_prop
  exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    (Continuous.subtype_mk (f := triMat m) hcont_mat (isHermitian_triMat m)))).measurable

private lemma measurableSet_strictAnti (n : ℕ) :
    MeasurableSet {lam : Fin n → ℝ | StrictAnti lam} := by
  rw [show {lam : Fin n → ℝ | StrictAnti lam} =
      ⋂ p : {q : Fin n × Fin n // q.1 < q.2}, {lam : Fin n → ℝ | lam p.1.2 < lam p.1.1} by
    ext lam; simp only [Set.mem_ofPred_eq, StrictAnti, Set.mem_iInter, Subtype.forall, Prod.forall]]
  exact MeasurableSet.iInter fun p ↦
    measurableSet_lt (measurable_pi_apply p.1.2) (measurable_pi_apply p.1.1)

private lemma lintegral_dysonTridiagMeasure_eigenvalues (β : DysonIndex) (m : ℕ)
    (F : (Fin (m + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F (triEigenvalues m (packTri m p)) ∂(dysonTridiagMeasure β (m + 1)) =
      ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
        ENNReal.ofReal (dysonGaussOrderedDensity β (m + 1) lam) * F lam ∂volume := by
  have hmeas_eig : Measurable (triEigenvalues m) := measurable_triEigenvalues m
  have hmeas_dens : Measurable (dysonTridiagDensityReal β m) := by
    unfold dysonTridiagDensityReal
    have hfst := measurable_fst.comp (packTri m).symm.measurable
    have hsnd := measurable_snd.comp (packTri m).symm.measurable
    refine (measurable_const.mul (Finset.measurable_prod _ fun j _ ↦
      ((measurable_pi_apply j).comp hsnd).pow_const _)).mul
      (Real.measurable_exp.comp ((measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp hfst).pow_const 2).add
        (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          ((measurable_pi_apply j).comp hsnd).pow_const 2)))).div_const 2))
  have hmeas_ind : Measurable (fun v ↦ (triDomain m).indicator
      (fun v ↦ ENNReal.ofReal (dysonTridiagDensityReal β m v)) v) :=
    (ENNReal.measurable_ofReal.comp hmeas_dens).indicator (measurableSet_triDomain m)
  change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
      (F ∘ triEigenvalues m) (packTri m p) ∂(dysonTridiagMeasure β (m + 1)) = _
  rw [← lintegral_map (hF.comp hmeas_eig) (packTri m).measurable,
    map_packTri_dysonTridiagMeasure β m,
    lintegral_withDensity_eq_lintegral_mul₀ hmeas_ind.aemeasurable (hF.comp hmeas_eig).aemeasurable]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [show (fun v ↦ (triDomain m).indicator
        (fun v ↦ ENNReal.ofReal (dysonTridiagDensityReal β m v)) v * F (triEigenvalues m v)) =
      (triDomain m).indicator
        (fun v ↦ ENNReal.ofReal (dysonTridiagDensityReal β m v) * F (triEigenvalues m v)) from
      funext fun v ↦ by by_cases hv : v ∈ triDomain m <;> simp [hv],
    lintegral_indicator (measurableSet_triDomain m)]
  let G : (Fin (2 * m + 1) → ℝ) → ℝ≥0∞ := fun y ↦
    @dite _ (∃ u ∈ specDomain m, specMomentMap m u = y) (Classical.propDecidable _)
      (fun h ↦
        let u := Classical.choose h
        let lam := ((packSpec m).symm u).1
        let w' := ((packSpec m).symm u).2
        ENNReal.ofReal (dysonTriBaseConst β m *
          Real.exp (-(β.gamma2 : ℝ) * (∑ r : Fin (m + 1), lam r ^ 2) / 2) *
          ((∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 2) ^
            (((β : ℕ) : ℝ) / 2 - 2)) * F lam)
      (fun _ ↦ 0)
  have hG_at_spec {u : Fin (2 * m + 1) → ℝ} (hu : u ∈ specDomain m) :
      G (specMomentMap m u) =
        ENNReal.ofReal (dysonTriBaseConst β m *
          Real.exp (-(β.gamma2 : ℝ) * (∑ r : Fin (m + 1), ((packSpec m).symm u).1 r ^ 2) / 2) *
          ((∏ r : Fin (m + 1), fullWeights ((packSpec m).symm u).2 r) *
            (tmVdmProd ((packSpec m).symm u).1) ^ 2) ^ (((β : ℕ) : ℝ) / 2 - 2)) *
        F ((packSpec m).symm u).1 := by
    dsimp only [G]
    split_ifs with h
    · have hch_eq : Classical.choose h = u :=
        injOn_specMomentMap m (Classical.choose_spec h).1 hu (Classical.choose_spec h).2
      rw [hch_eq]
    · exact absurd ⟨u, hu, rfl⟩ h
  have htri_side :
      ∫⁻ y in triMomentMap m '' triDomain m, G y ∂volume =
        ∫⁻ v in triDomain m,
          ENNReal.ofReal (dysonTridiagDensityReal β m v) * F (triEigenvalues m v) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_triDomain m)
      (fun v _ ↦ (differentiable_triMomentMap m v).hasFDerivAt.hasFDerivWithinAt)
      (injOn_triMomentMap m) G]
    refine setLIntegral_congr_fun (measurableSet_triDomain m) fun v hv ↦ ?_
    rcases exists_specDomain_of_triDomain m hv with ⟨w', hu, hmom, hkrylov, htrace⟩
    set u := packSpec m (triEigenvalues m v, w')
    rw [← hmom, hG_at_spec hu, abs_det_fderiv_triMomentMap m hv]
    simp only [u, MeasurableEquiv.symm_apply_apply]
    set b := ((packTri m).symm v).2
    have hb : ∀ j : Fin m, 0 < b j := mem_triDomain.mp hv
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg two_pos.le m)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hb j).le _))]
    congr 2; rw [← hkrylov, ← htrace]; dsimp only [dysonTridiagDensityReal]
    have hpow_comb :
        (∏ j : Fin m, b j ^ (4 * (m - j.1) - 1)) *
          (∏ j : Fin m, b j ^ (2 * (m - j.1))) ^ (((β : ℕ) : ℝ) / 2 - 2) =
        ∏ j : Fin m, (b j) ^ (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ) - 1) := by
      rw [finset_prod_rpow _ _ _ (fun j _ ↦ pow_nonneg (hb j).le _), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast (b j), ← Real.rpow_natCast (b j) (2 * (m - j.1)),
        ← Real.rpow_mul (hb j).le, ← Real.rpow_add (hb j)]
      congr 1
      have h1 : 1 ≤ 4 * (m - j.1) := by have := j.isLt; omega
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [← hpow_comb]; ring
  have hspec_side :
      ∫⁻ y in specMomentMap m '' specDomain m, G y ∂volume =
        ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
          ENNReal.ofReal (dysonGaussOrderedDensity β (m + 1) lam) * F lam ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_specDomain m)
      (fun u _ ↦ (differentiable_specMomentMap m u).hasFDerivAt.hasFDerivWithinAt)
      (injOn_specMomentMap m) G]
    let Φ_lam : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun lam ↦
      ENNReal.ofReal (dysonTriBaseConst β m *
        Real.exp (-(β.gamma2 : ℝ) * (∑ r : Fin (m + 1), lam r ^ 2) / 2) *
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, |lam i - lam j| ^ ((β : ℕ) : ℝ)) * F lam
    let Ψ_w : (Fin m → ℝ) → ℝ≥0∞ := fun w' ↦
      ENNReal.ofReal (∏ r : Fin (m + 1), (fullWeights w' r) ^ (((β : ℕ) : ℝ) / 2 - 1))
    have hcongr :
        ∫⁻ u in specDomain m,
          ENNReal.ofReal |(fderiv ℝ (specMomentMap m) u).det| * G (specMomentMap m u) ∂volume =
        ∫⁻ u in specDomain m,
          Φ_lam ((packSpec m).symm u).1 * Ψ_w ((packSpec m).symm u).2 ∂volume := by
      refine setLIntegral_congr_fun (measurableSet_specDomain m) fun u hu ↦ ?_
      rw [hG_at_spec hu, abs_det_fderiv_specMomentMap m hu]
      set lam := ((packSpec m).symm u).1
      set w' := ((packSpec m).symm u).2
      have hus := mem_specDomain.mp hu
      have hw_pos : ∀ r : Fin (m + 1), 0 < fullWeights w' r := fullWeights_pos hus.2
      have hPw_pos : 0 < ∏ r : Fin (m + 1), fullWeights w' r :=
        Finset.prod_pos fun r _ ↦ hw_pos r
      have hΔ_pos : 0 < tmVdmProd lam := vandermondeProd_pos_of_strictAnti hus.1
      have hΔ_eq : (tmVdmProd lam) ^ ((β : ℕ) : ℝ) =
          ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, |lam i - lam j| ^ ((β : ℕ) : ℝ) := by
        rw [vandermondeProd_eq_prod_Ioi,
          finset_prod_rpow _ _ _ (fun i _ ↦ Finset.prod_nonneg fun j hj ↦
            (sub_pos.mpr (hus.1 (Finset.mem_Ioi.mp hj))).le)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [finset_prod_rpow _ _ _ (fun j hj ↦ (sub_pos.mpr (hus.1 (Finset.mem_Ioi.mp hj))).le)]
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [abs_of_pos (sub_pos.mpr (hus.1 (Finset.mem_Ioi.mp hj)))]
      have hreal :
          (∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 4 *
            (dysonTriBaseConst β m *
              Real.exp (-(β.gamma2 : ℝ) * (∑ r : Fin (m + 1), lam r ^ 2) / 2) *
              ((∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 2) ^
                (((β : ℕ) : ℝ) / 2 - 2)) =
          (dysonTriBaseConst β m *
            Real.exp (-(β.gamma2 : ℝ) * (∑ r : Fin (m + 1), lam r ^ 2) / 2) *
            ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, |lam i - lam j| ^ ((β : ℕ) : ℝ)) *
          (∏ r : Fin (m + 1), (fullWeights w' r) ^ (((β : ℕ) : ℝ) / 2 - 1)) := by
        rw [Real.mul_rpow hPw_pos.le (sq_nonneg _), ← hΔ_eq,
          ← finset_prod_rpow _ _ _ (fun r _ ↦ (hw_pos r).le)]
        have hPw_pow : (∏ r : Fin (m + 1), fullWeights w' r) *
            (∏ r : Fin (m + 1), fullWeights w' r) ^ (((β : ℕ) : ℝ) / 2 - 2) =
            (∏ r : Fin (m + 1), fullWeights w' r) ^ (((β : ℕ) : ℝ) / 2 - 1) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (∏ r : Fin (m + 1), fullWeights w' r)]
          rw [← Real.rpow_add hPw_pos]; congr 1; ring
        have hΔ_pow : (tmVdmProd lam) ^ 4 *
            ((tmVdmProd lam) ^ 2) ^ (((β : ℕ) : ℝ) / 2 - 2) =
            (tmVdmProd lam) ^ ((β : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast (tmVdmProd lam) 4, ← Real.rpow_natCast (tmVdmProd lam) 2,
            ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_add hΔ_pos]
          congr 1; push_cast; ring
        rw [← hΔ_pow, ← hPw_pow]; ring
      dsimp only [Φ_lam, Ψ_w]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hPw_pos.le (by positivity)), hreal,
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (dysonTriBaseConst_pos β m).le
          (Real.exp_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
            Real.rpow_nonneg (abs_nonneg _) _))]
      ring
    rw [hcongr]
    let S_lam : Set (Fin (m + 1) → ℝ) := {lam | StrictAnti lam}
    have hS_lam_meas : MeasurableSet S_lam := measurableSet_strictAnti (m + 1)
    rw [← lintegral_indicator (measurableSet_specDomain m),
      ← (volume_preserving_packSpec m).lintegral_comp_emb (packSpec m).measurableEmbedding]
    have hind2 : ∀ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (specDomain m).indicator (fun u ↦
          Φ_lam ((packSpec m).symm u).1 * Ψ_w ((packSpec m).symm u).2) (packSpec m p) =
        (S_lam.indicator Φ_lam p.1) * ((openSimplex m).indicator Ψ_w p.2) := by
      rintro ⟨lam, w'⟩
      by_cases hp : packSpec m (lam, w') ∈ specDomain m
      · have hp' : lam ∈ S_lam ∧ w' ∈ openSimplex m := by simpa [S_lam] using mem_specDomain.mp hp
        simp [hp, hp'.1, hp'.2]
      · have hp' : ¬ (lam ∈ S_lam ∧ w' ∈ openSimplex m) := fun h ↦
          hp (mem_specDomain.mpr (by simpa [S_lam] using h))
        by_cases h1 : lam ∈ S_lam
        · simp [hp, h1, show w' ∉ openSimplex m from fun h ↦ hp' ⟨h1, h⟩]
        · simp [hp, h1]
    simp_rw [hind2]
    change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (S_lam.indicator Φ_lam p.1) * ((openSimplex m).indicator Ψ_w p.2)
          ∂(volume.prod volume) = _
    have hmeas_Φ : Measurable Φ_lam :=
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply i).pow_const 2)).div_const 2))).mul
        (measurable_vdm_rpow (m + 1) _))).mul hF
    have hmeas2 : Measurable ((openSimplex m).indicator Ψ_w) :=
      (ENNReal.measurable_ofReal.comp (measurable_fullWeights_rpow m _)).indicator
        (measurableSet_openSimplex m)
    have hβ2_pos : (0 : ℝ) < ((β : ℕ) : ℝ) / 2 := by
      have : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos; positivity
    rw [lintegral_prod_mul (hmeas_Φ.indicator hS_lam_meas).aemeasurable hmeas2.aemeasurable,
      lintegral_indicator (measurableSet_openSimplex m),
      lintegral_openSimplex_fullWeights_rpow m hβ2_pos,
      lintegral_indicator hS_lam_meas, ← lintegral_mul_const _ hmeas_Φ]
    refine setLIntegral_congr_fun hS_lam_meas fun lam _ ↦ ?_
    dsimp only [Φ_lam]
    rw [mul_right_comm, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
      (dysonTriBaseConst_pos β m).le (Real.exp_nonneg _))
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _))]
    congr 2; rw [dysonGaussOrderedDensity_def, ← dysonTriBaseConst_mul_dirichlet_eq β m]; ring
  rw [← htri_side, image_triMomentMap_eq_image_specMomentMap m, hspec_side]

/-- **Dumitriu--Edelman tridiagonal eigenvalue pushforward measure for all Dyson symmetry classes**:
for every $\beta \in \{1, 2, 4\}$ (`β : DysonIndex`) and $m \in \mathbb{N}$, pushing
`dysonTridiagMeasure β (m + 1)` forward by the ordered eigenvalue map
`triEigenvalues m ∘ packTri m` yields Lebesgue measure restricted to the strictly decreasing Weyl
chamber `{lam : Fin (m + 1) → ℝ | StrictAnti lam}` with density
`dysonGaussOrderedDensity β (m + 1)`. -/
theorem map_eigenvalues₀_dysonTridiagMeasure (β : DysonIndex) (m : ℕ) :
    (dysonTridiagMeasure β (m + 1)).map
        (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ triEigenvalues m (packTri m p)) =
      (volume.restrict {lam : Fin (m + 1) → ℝ | StrictAnti lam}).withDensity
        (fun lam ↦ ENNReal.ofReal (dysonGaussOrderedDensity β (m + 1) lam)) := by
  let μ : Measure ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) := dysonTridiagMeasure β (m + 1)
  have hmeas : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      triEigenvalues m (packTri m p)) :=
    (measurable_triEigenvalues m).comp (packTri m).measurable
  refine Measure.ext fun E hE ↦ ?_
  change μ.map (fun p ↦ triEigenvalues m (packTri m p)) E = _
  rw [Measure.map_apply hmeas hE, withDensity_apply _ hE, ← lintegral_indicator hE,
    show μ ((fun p ↦ triEigenvalues m (packTri m p)) ⁻¹' E) =
      ∫⁻ p, (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) (triEigenvalues m (packTri m p)) ∂μ by
      rw [← lintegral_indicator_one (hE.preimage hmeas)]
      exact lintegral_congr fun p ↦ by
        by_cases hp : triEigenvalues m (packTri m p) ∈ E <;> simp [hp]]
  refine (lintegral_dysonTridiagMeasure_eigenvalues β m _ (measurable_const.indicator hE)).trans ?_
  exact setLIntegral_congr_fun (measurableSet_strictAnti (m + 1)) fun lam _ ↦ by
    by_cases hlam : lam ∈ E <;> simp [hlam]

end DensityProof

end PaperLib.ProbabilityTheory

end
