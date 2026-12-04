module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Bentkus's Multivariate Berry–Esseen Theorem over Convex Sets

This module states the canonical multivariate Berry–Esseen megatheorem over measurable convex sets
in `EuclideanSpace ℝ (Fin p)` due to Bentkus (2003) and Raič (2019), develops the normalized
multivariate Lyapunov sum API and norm perturbation bounds under standard Lean axioms, derives
complement, seminorm, Euclidean norm, and anti-concentration perturbation corollaries, and proves
three base-case and hypothesis-sharpness results under standard Lean axioms.

## Main declarations

* **Normalized Lyapunov sum & perturbation helpers (standard Lean axioms)**:
  `multivariateLyapunovSum`, `multivariateLyapunovSum_def`, `multivariateLyapunovSum_apply`,
  `multivariateLyapunovSum_nonneg`, `sum_integral_norm_inv_sqrt_sq_eq`,
  `multivariateLyapunovSum_le_of_ae_whitened_le`, `multivariateLyapunovSum_le_of_ae_norm_le`,
  `sum_integral_norm_inv_sqrt_pow_three_le_of_ae_norm_le`, `abs_measureReal_gt_perturbed_sub_le`.
* **Canonical megatheorem & `@[megatheorem_corollary]` consequences**:
  `bentkus_convex_berryEsseen`, `abs_measureReal_notMem_sub_multivariateGaussian_le`,
  `abs_measureReal_seminorm_gt_sub_multivariateGaussian_le`,
  `abs_measureReal_norm_gt_sub_multivariateGaussian_le`,
  `abs_measureReal_norm_gt_perturbed_sub_multivariateGaussian_le`.
* **Base case & hypothesis-sharpness counterexamples (standard Lean axioms)**:
  `abs_measureReal_single_hasLaw_multivariateGaussian_le`,
  `exists_not_convex_counterexample_bentkus`, `exists_nonzero_mean_counterexample_bentkus`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Normalized Multivariate Lyapunov Sum & Perturbation Bounds (Standard Lean Axioms) -/

/-- **Normalized multivariate Lyapunov sum**: for `n` random vectors `X i : Ω → ℝ^p` and a scaling
matrix `S ∈ ℝ^{p × p}`, the sum of third absolute moments of the whitened summands
`S^{-1/2} X_i`. -/
noncomputable def multivariateLyapunovSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P

/-- Unapplied lambda characterization of `multivariateLyapunovSum`. -/
theorem multivariateLyapunovSum_def {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ} :
    multivariateLyapunovSum (Ω := Ω) (p := p) (n := n) =
      fun P S X ↦ ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P := by
  rfl

@[simp, grind =]
theorem multivariateLyapunovSum_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    multivariateLyapunovSum P S X =
      ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P := by
  rfl

/-- The normalized multivariate Lyapunov sum is always nonnegative. -/
theorem multivariateLyapunovSum_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    0 ≤ multivariateLyapunovSum P S X :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma toEuclideanLin_one_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x = x := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), map_one, one_apply_eq_self]

private lemma norm_toEuclideanLin_inv_sqrt_sq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ x‖ ^ 2 =
      ∑ j : Fin p, ∑ k : Fin p, S⁻¹ j k * (x j * x k) := by
  have hstar : ((CFC.sqrt S)⁻¹)ᴴ = (CFC.sqrt S)⁻¹ := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose,
      (CFC.sqrt_nonneg S).star_eq]
  have hinv := hS.inv_sub_eq_conjugate (0 : Matrix (Fin p) (Fin p) ℝ)
  simp only [sub_zero, Matrix.mul_zero, zero_mul] at hinv
  have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin
    ((CFC.sqrt S)⁻¹) (1 : Matrix (Fin p) (Fin p) ℝ) x
  rw [toEuclideanLin_one_apply] at hquad
  rw [← real_inner_self_eq_norm_sq, hquad, hstar, ← hinv, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma integrable_coord_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : MemLp Y 2 P) (j k : Fin p) :
    Integrable (fun ω ↦ Y ω j * Y ω k) P := by
  have hj : MemLp (fun ω ↦ Y ω j) 2 P := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hY
  have hk : MemLp (fun ω ↦ Y ω k) 2 P := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hY
  exact hj.integrable_mul hk

/-- **Whitened quadratic trace identity**: when `S` is positive definite and equals the sum of
second-moment matrices of square-integrable random vectors `X 0, ..., X (n - 1)` in `ℝ^p`, the sum
of expected squared Euclidean norms of `(CFC.sqrt S)⁻¹ X_i` equals `p`. -/
theorem sum_integral_norm_inv_sqrt_sq_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (h_lp : ∀ i, MemLp (X i) 2 P)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) :
    (∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 2 ∂P) = (p : ℝ) := by
  have hterm (i : Fin n) : ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 2 ∂P =
      ∑ j : Fin p, ∑ k : Fin p, S⁻¹ j k * ∫ ω, X i ω j * X i ω k ∂P := by
    simp_rw [norm_toEuclideanLin_inv_sqrt_sq hS]
    rw [integral_finset_sum_real _ fun j _ ↦ integrable_finset_sum_real _ fun k _ ↦
      (integrable_coord_mul_of_memLp_two (h_lp i) j k).const_mul (S⁻¹ j k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finset_sum_real _ fun k _ ↦
      (integrable_coord_mul_of_memLp_two (h_lp i) j k).const_mul (S⁻¹ j k)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (S⁻¹ j k) _
  simp_rw [hterm]; rw [Finset.sum_comm]
  calc
    (∑ j : Fin p, ∑ i : Fin n, ∑ k : Fin p, S⁻¹ j k * ∫ ω, X i ω j * X i ω k ∂P)
      = ∑ j : Fin p, ∑ k : Fin p, S⁻¹ j k * ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j : Fin p, (S⁻¹ * S) j j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsym : S j k = S k j := by
            simpa only [RCLike.star_def, conj_trivial] using hS.isHermitian.apply k j
          rw [← h_cov j k, hsym]
    _ = (p : ℝ) := by
          rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hS.isUnit)]; simp

/-- **Normalized Lyapunov bound for almost-surely bounded whitened summands**: if every whitened
summand `(CFC.sqrt S)⁻¹ X_i` has norm at most `B` almost everywhere, then
`multivariateLyapunovSum P S X ≤ B * p`. -/
theorem multivariateLyapunovSum_le_of_ae_whitened_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (h_lp : ∀ i, MemLp (X i) 2 P)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) {B : ℝ}
    (h_bdd : ∀ i, ∀ᵐ ω ∂P, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ≤ B) :
    multivariateLyapunovSum P S X ≤ B * (p : ℝ) := by
  rw [multivariateLyapunovSum_apply, ← sum_integral_norm_inv_sqrt_sq_eq P h_lp hS h_cov,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  have hY : MemLp (fun ω ↦ L (X i ω)) 2 P := L.comp_memLp' (h_lp i)
  have hint2 : Integrable (fun ω ↦ ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 2) P := by
    simpa only [L, Matrix.toEuclideanCLM_apply] using hY.integrable_norm_pow (by norm_num)
  have hae_le : ∀ᵐ ω ∂P, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ≤
      B * ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 2 := by
    filter_upwards [h_bdd i] with ω hω
    nlinarith [sq_nonneg ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖]
  have hmeas3 : AEStronglyMeasurable (fun ω ↦ ‖L (X i ω)‖ ^ 3) P :=
    hY.aestronglyMeasurable.norm.pow 3
  have hint3 : Integrable (fun ω ↦ ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3) P := by
    refine (hint2.const_mul B).mono' (by simpa only [L, Matrix.toEuclideanCLM_apply] using hmeas3)
      ?_
    filter_upwards [hae_le] with ω hω; rwa [Real.norm_of_nonneg (by positivity)]
  rw [← integral_const_mul]
  exact integral_mono_ae hint3 (hint2.const_mul B) hae_le

/-- **Normalized Lyapunov bound for almost-surely bounded summands**: if every summand `X_i`
satisfies `‖X_i ω‖ ≤ M` almost everywhere, then
`multivariateLyapunovSum P S X ≤ ‖toEuclideanCLM (CFC.sqrt S)⁻¹‖ * M * p`. -/
theorem multivariateLyapunovSum_le_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p n : ℕ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (h_lp : ∀ i, MemLp (X i) 2 P)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P)
    {M : ℝ} (h_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ M) :
    multivariateLyapunovSum P S X ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹‖ * M * (p : ℝ) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  refine multivariateLyapunovSum_le_of_ae_whitened_le P h_lp hS h_cov fun i ↦ ?_
  filter_upwards [h_bdd i] with ω hω
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
  exact (L.le_opNorm (X i ω)).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg L))

/-- Unfolded sum presentation of `multivariateLyapunovSum_le_of_ae_norm_le`. -/
theorem sum_integral_norm_inv_sqrt_pow_three_le_of_ae_norm_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (h_lp : ∀ i, MemLp (X i) 2 P)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P)
    {M : ℝ} (h_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ M) :
    (∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹‖ * M * (p : ℝ) :=
  multivariateLyapunovSum_le_of_ae_norm_le P h_lp hS h_cov h_bdd

/-- **Norm tail perturbation inequality**: if `V` is close in norm tail probability to a reference
measure `γ` at thresholds `z - δ` and `z + δ`, and `γ` satisfies radial anti-concentration of
width `δ` around `z`, then any perturbed random vector `U` satisfies the combined tail bound with
error `P.real {ω | δ < ‖U ω - V ω‖}`. -/
theorem abs_measureReal_gt_perturbed_sub_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] (P : Measure Ω) [IsFiniteMeasure P] (γ : Measure E)
    (U V : Ω → E) {B C_A δ : ℝ} (z : ℝ)
    (h_lo : |P.real {ω | z - δ < ‖V ω‖} - γ.real {x | z - δ < ‖x‖}| ≤ B)
    (h_hi : |P.real {ω | z + δ < ‖V ω‖} - γ.real {x | z + δ < ‖x‖}| ≤ B)
    (h_ac_lo : γ.real {x | z - δ < ‖x‖} - γ.real {x | z < ‖x‖} ≤ C_A * δ)
    (h_ac_hi : γ.real {x | z < ‖x‖} - γ.real {x | z + δ < ‖x‖} ≤ C_A * δ) :
    |P.real {ω | z < ‖U ω‖} - γ.real {x | z < ‖x‖}| ≤
      B + C_A * δ + P.real {ω | δ < ‖U ω - V ω‖} := by
  have hsub₁ : {ω | z < ‖U ω‖} ⊆ {ω | z - δ < ‖V ω‖} ∪ {ω | δ < ‖U ω - V ω‖} := fun ω hω ↦ by
    by_cases hδ : δ < ‖U ω - V ω‖
    · exact Or.inr hδ
    · push Not at hδ; have hω' : z < ‖U ω‖ := hω
      have htri : ‖U ω‖ ≤ ‖V ω‖ + ‖U ω - V ω‖ := by
        simpa only [add_sub_cancel] using norm_add_le (V ω) (U ω - V ω)
      exact Or.inl (show z - δ < ‖V ω‖ by linarith)
  have hsub₂ : {ω | z + δ < ‖V ω‖} ⊆ {ω | z < ‖U ω‖} ∪ {ω | δ < ‖U ω - V ω‖} := fun ω hω ↦ by
    by_cases hδ : δ < ‖U ω - V ω‖
    · exact Or.inr hδ
    · push Not at hδ; have hω' : z + δ < ‖V ω‖ := hω
      have htri : ‖V ω‖ ≤ ‖U ω‖ + ‖U ω - V ω‖ := by
        simpa only [sub_sub_cancel, norm_neg] using norm_sub_le (U ω) (U ω - V ω)
      exact Or.inl (show z < ‖U ω‖ by linarith)
  have hm₁ :=
    (measureReal_mono (μ := P) hsub₁ (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hm₂ :=
    (measureReal_mono (μ := P) hsub₂ (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [abs_sub_le_iff]
  exact ⟨by linarith [(abs_sub_le_iff.mp h_lo).1], by linarith [(abs_sub_le_iff.mp h_hi).2]⟩

/-! ### 2. Canonical Megatheorem & `@[megatheorem_corollary]` Consequences -/

/-- **Bentkus's multivariate Berry–Esseen theorem over convex sets** (V. Bentkus 2003,
*J. Statist. Plann. Inference* 113(2), 385–402, Thm. 1.1; M. Raič 2019, *Bernoulli* 25(4A),
2824–2853, Thm. 1.1): for mutually independent centered `L^3` random vectors
`X 0, ..., X (n - 1)` in `ℝ^p` (`1 ≤ p`) whose sum has positive-definite covariance matrix `S`,
every measurable convex set `A ⊆ ℝ^p` satisfies
`|P(∑ X_i ∈ A) - N(0, S)(A)| ≤ 400 p^{1/4} ∑_i E[‖S^{-1/2} X_i‖^3]`. -/
megatheorem bentkus_convex_berryEsseen
    {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    {p n : ℕ} (hp : 1 ≤ p)
    {X : Fin n → W → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P)
    (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ w, X i w ∂P = 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ w, X i w j * X i w k ∂P)
    {A : Set (EuclideanSpace ℝ (Fin p))} (hA_conv : Convex ℝ A) (hA_meas : MeasurableSet A) :
    |P.real {w | (∑ i, X i w) ∈ A} - (multivariateGaussian 0 S).real A| ≤
      400 * (p : ℝ) ^ ((1 : ℝ) / 4) *
        ∑ i : Fin n, ∫ w, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i w)‖ ^ 3 ∂P

/-- **Complement-of-convex-set multivariate Berry–Esseen bound**: the Bentkus bound transfers
unchanged from a measurable convex set `A` to its complement `Aᶜ`. -/
@[megatheorem_corollary]
theorem abs_measureReal_notMem_sub_multivariateGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p n : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P) (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P)
    {A : Set (EuclideanSpace ℝ (Fin p))} (hA_conv : Convex ℝ A) (hA_meas : MeasurableSet A) :
    |P.real {ω | (∑ i, X i ω) ∉ A} - (multivariateGaussian 0 S).real Aᶜ| ≤
      400 * (p : ℝ) ^ ((1 : ℝ) / 4) *
        ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P := by
  have hsum_ae : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (h_lp i).aestronglyMeasurable.aemeasurable
  have hnull : NullMeasurableSet {ω | (∑ i, X i ω) ∈ A} P :=
    hsum_ae.nullMeasurableSet_preimage hA_meas
  have hcompl_eq : {ω | (∑ i, X i ω) ∉ A} = {ω | (∑ i, X i ω) ∈ A}ᶜ := rfl
  rw [hcompl_eq, probReal_compl_eq_one_sub₀ hnull, probReal_compl_eq_one_sub hA_meas,
    show (1 - P.real {ω | (∑ i, X i ω) ∈ A}) - (1 - (multivariateGaussian 0 S).real A) =
      -(P.real {ω | (∑ i, X i ω) ∈ A} - (multivariateGaussian 0 S).real A) by ring, abs_neg]
  exact bentkus_convex_berryEsseen P hp h_indep h_lp h_mean hS h_cov hA_conv hA_meas

/-- **Seminorm upper-tail multivariate Berry–Esseen bound**: for every real seminorm `φ` on
`EuclideanSpace ℝ (Fin p)` and threshold `z : ℝ`, `{x | φ x ≤ z}` is convex and closed, yielding
the `400 p^{1/4}` Gaussian approximation bound for `{x | z < φ x}`. -/
@[megatheorem_corollary]
theorem abs_measureReal_seminorm_gt_sub_multivariateGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p n : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P) (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P)
    (φ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (z : ℝ) :
    |P.real {ω | z < φ (∑ i, X i ω)} - (multivariateGaussian 0 S).real {x | z < φ x}| ≤
      400 * (p : ℝ) ^ ((1 : ℝ) / 4) *
        ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P := by
  let A : Set (EuclideanSpace ℝ (Fin p)) := {x | φ x ≤ z}
  have hA_conv : Convex ℝ A := fun x hx y hy a b ha hb hab ↦ by
    change φ (a • x + b • y) ≤ z
    calc
      φ (a • x + b • y) ≤ φ (a • x) + φ (b • y) := map_add_le_add φ _ _
      _ = a * φ x + b * φ y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * z + b * z :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = z := by linear_combination z * hab
  have hA_meas : MeasurableSet A :=
    (isClosed_Iic.preimage φ.continuous_of_finiteDimensional).measurableSet
  have hset₁ : {ω | z < φ (∑ i, X i ω)} = {ω | (∑ i, X i ω) ∉ A} := by ext ω; simp [A]
  have hset₂ : {x : EuclideanSpace ℝ (Fin p) | z < φ x} = Aᶜ := by ext x; simp [A]
  rw [hset₁, hset₂]
  exact abs_measureReal_notMem_sub_multivariateGaussian_le P hp h_indep h_lp h_mean hS h_cov
    hA_conv hA_meas

/-- **Euclidean-norm upper-tail multivariate Berry–Esseen bound**: specialization of
`abs_measureReal_seminorm_gt_sub_multivariateGaussian_le` to the Euclidean norm `‖·‖`. -/
@[megatheorem_corollary]
theorem abs_measureReal_norm_gt_sub_multivariateGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p n : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P) (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) (z : ℝ) :
    |P.real {ω | z < ‖∑ i, X i ω‖} - (multivariateGaussian 0 S).real {x | z < ‖x‖}| ≤
      400 * (p : ℝ) ^ ((1 : ℝ) / 4) *
        ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P := by
  simpa only [coe_normSeminorm] using
    abs_measureReal_seminorm_gt_sub_multivariateGaussian_le P hp h_indep h_lp h_mean hS h_cov
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin p))) z

/-- **Perturbed Euclidean-norm upper-tail Berry–Esseen bound**: combines Bentkus's norm tail bound
for `∑ i, X_i` with radial Gaussian anti-concentration around `z` to approximate `P(z < ‖U‖)` for
any perturbed random vector `U : Ω → ℝ^p`. -/
@[megatheorem_corollary]
theorem abs_measureReal_norm_gt_perturbed_sub_multivariateGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p n : ℕ} (hp : 1 ≤ p) {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P) (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P)
    (U : Ω → EuclideanSpace ℝ (Fin p)) {δ C_A : ℝ} (z : ℝ)
    (h_ac_lo : (multivariateGaussian 0 S).real {x | z - δ < ‖x‖} -
        (multivariateGaussian 0 S).real {x | z < ‖x‖} ≤ C_A * δ)
    (h_ac_hi : (multivariateGaussian 0 S).real {x | z < ‖x‖} -
        (multivariateGaussian 0 S).real {x | z + δ < ‖x‖} ≤ C_A * δ) :
    |P.real {ω | z < ‖U ω‖} - (multivariateGaussian 0 S).real {x | z < ‖x‖}| ≤
      400 * (p : ℝ) ^ ((1 : ℝ) / 4) *
        (∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P) +
        C_A * δ + P.real {ω | δ < ‖U ω - ∑ i, X i ω‖} :=
  let hbe := abs_measureReal_norm_gt_sub_multivariateGaussian_le P hp h_indep h_lp h_mean hS h_cov
  abs_measureReal_gt_perturbed_sub_le P (multivariateGaussian 0 S) U (fun ω ↦ ∑ i, X i ω) z
    (hbe (z - δ)) (hbe (z + δ)) h_ac_lo h_ac_hi

/-! ### 3. Base Cases & Hypothesis-Sharpness Witnesses Under Standard Lean Axioms -/

/-- **Base case 1 (single Gaussian summand, standard Lean axioms)**: when `n = 1` and `X 0` has
law `multivariateGaussian 0 S` (`S.PosDef`), `X` satisfies the independence, moment, centering,
and covariance hypotheses of Bentkus's theorem, and for every measurable set `A ⊆ ℝ^p` the exact
discrepancy vanishes (`= 0 ≤ 400 p^{1/4} E[‖S^{-1/2} X_0‖^3]`). -/
theorem abs_measureReal_single_hasLaw_multivariateGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p : ℕ}
    {X : Fin 1 → Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hLaw : HasLaw (X 0) (multivariateGaussian 0 S) P)
    {A : Set (EuclideanSpace ℝ (Fin p))} (hA_meas : MeasurableSet A) :
    iIndepFun X P ∧ (∀ i, MemLp (X i) 3 P) ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ j k : Fin p, S j k = ∑ i : Fin 1, ∫ ω, X i ω j * X i ω k ∂P) ∧
      |P.real {ω | (∑ i : Fin 1, X i ω) ∈ A} - (multivariateGaussian 0 S).real A| = 0 ∧
      |P.real {ω | (∑ i : Fin 1, X i ω) ∈ A} - (multivariateGaussian 0 S).real A| ≤
        400 * (p : ℝ) ^ ((1 : ℝ) / 4) *
          ∑ i : Fin 1, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P := by
  have hind : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro K _ _
    rcases K.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    · have hK : K = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Fin.eq_zero i₀ ▸ hi₀, fun j _ ↦ Fin.eq_zero j⟩
      subst hK; simp
  have hlp : ∀ i : Fin 1, MemLp (X i) 3 P := fun i ↦ by
    rw [Fin.eq_zero i]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hLaw.aemeasurable).mp
      (hLaw.map_eq.symm ▸ IsGaussian.memLp_id (multivariateGaussian 0 S) 3 (by simp))
  have hmean : ∀ i : Fin 1, ∫ ω, X i ω ∂P = 0 := fun i ↦
    Fin.eq_zero i ▸ TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hLaw
  have hcov : ∀ j k : Fin p, S j k = ∑ i : Fin 1, ∫ ω, X i ω j * X i ω k ∂P := fun j k ↦ by
    rw [Fin.sum_univ_one]
    have hgm (r : Fin p) : ∫ x, x r ∂multivariateGaussian 0 S = 0 :=
      TauCeti.Probability.integral_eval_multivariateGaussian 0 S r
    have hgc := covariance_eval_multivariateGaussian (μ := 0) hS.posSemidef j k
    have hf : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin p) ↦ x j * x k) (P.map (X 0)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurable).aestronglyMeasurable
    have hmap : ∫ ω, X 0 ω j * X 0 ω k ∂P = ∫ x, x j * x k ∂multivariateGaussian 0 S := by
      rw [← hLaw.map_eq, integral_map hLaw.aemeasurable hf]
    let γ := multivariateGaussian 0 S
    have hlj : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x j) 2 γ :=
      IsGaussian.memLp_dual γ (EuclideanSpace.proj (𝕜 := ℝ) j) 2 (by simp)
    have hlk : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x k) 2 γ :=
      IsGaussian.memLp_dual γ (EuclideanSpace.proj (𝕜 := ℝ) k) 2 (by simp)
    have hcov_sub := covariance_eq_sub hlj hlk
    simp only [γ, Pi.mul_apply, hgm j, zero_mul, sub_zero] at hcov_sub
    exact hgc.symm.trans (hcov_sub.trans hmap.symm)
  have heq : |P.real {ω | (∑ i : Fin 1, X i ω) ∈ A} - (multivariateGaussian 0 S).real A| = 0 := by
    have hpre : {ω | (∑ i : Fin 1, X i ω) ∈ A} = X 0 ⁻¹' A := by ext ω; simp
    rw [hpre, measureReal_def, measureReal_def, ← Measure.map_apply_of_aemeasurable
      hLaw.aemeasurable hA_meas, hLaw.map_eq, sub_self, abs_zero]
  refine ⟨hind, hlp, hmean, hcov, heq, heq.trans_le ?_⟩
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _))
    (multivariateLyapunovSum_nonneg P S X)

private lemma inv_sqrt_fin_one_apply {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ 0 0 = (√(S 0 0))⁻¹ := by
  have h00 : CFC.sqrt S 0 0 * CFC.sqrt S 0 0 = S 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using
      congr_fun (congr_fun (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg) 0) 0
  have hsqrt_eq : CFC.sqrt S 0 0 = √(S 0 0) :=
    ((Real.sqrt_eq_iff_eq_sq hS.diag_pos.le
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).diag_nonneg).mpr
      (by linear_combination -h00)).symm
  have hinv_mul : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
    Matrix.nonsing_inv_mul _
      (Matrix.isUnit_iff_isUnit_det _ |>.mp (hS.isStrictlyPositive.isUnit_cfcSqrt S))
  have h1 : (CFC.sqrt S)⁻¹ 0 0 * CFC.sqrt S 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using congr_fun (congr_fun hinv_mul 0) 0
  rw [hsqrt_eq] at h1
  exact eq_inv_of_mul_eq_one_left h1

private lemma measureReal_fin_one_Iic_multivariateGaussian
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef) (z : ℝ) :
    (multivariateGaussian 0 S).real {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ z} =
      cdf (gaussianReal 0 1) ((√(S 0 0))⁻¹ * z) := by
  have hS00_pos : 0 < S 0 0 := hS.diag_pos
  have hmp :=
    measurePreserving_eval_multivariateGaussian (μ := 0) hS.posSemidef (i := (0 : Fin 1))
  have hpre : {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ z} = (fun x ↦ x 0) ⁻¹' Set.Iic z := rfl
  have hv_ne : (S 0 0).toNNReal ≠ 0 := by simp [Real.toNNReal_eq_zero, not_le.mpr hS00_pos]
  rw [hpre, measureReal_def, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet,
    PiLp.zero_apply, ← ofReal_cdf, ENNReal.toReal_ofReal (cdf_nonneg _ _),
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne z]
  simp [Real.coe_toNNReal _ hS00_pos.le, div_eq_inv_mul]

private noncomputable def rademacherRangeSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range fun b : Fin n → Bool ↦
    ∑ _i : Fin n, WithLp.toLp 2 (fun _ : Fin 1 ↦ (√(n : ℝ))⁻¹ * (if b _i then (1 : ℝ) else -1))

private lemma not_convex_rademacherRangeSet_odd {n : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n) :
    ¬ Convex ℝ (rademacherRangeSet n) := by
  intro hconv
  let x_pos : EuclideanSpace ℝ (Fin 1) :=
    ∑ _i : Fin n, WithLp.toLp 2 (fun _ : Fin 1 ↦ (√(n : ℝ))⁻¹ * (1 : ℝ))
  let x_neg : EuclideanSpace ℝ (Fin 1) :=
    ∑ _i : Fin n, WithLp.toLp 2 (fun _ : Fin 1 ↦ (√(n : ℝ))⁻¹ * (-1 : ℝ))
  have hmid : (0 : EuclideanSpace ℝ (Fin 1)) ∈ rademacherRangeSet n := by
    have h0 : (1 / 2 : ℝ) • x_pos + (1 / 2 : ℝ) • x_neg = 0 := by
      ext k; fin_cases k; simp [x_pos, x_neg]
    exact h0 ▸ hconv ⟨fun _ ↦ true, rfl⟩ ⟨fun _ ↦ false, rfl⟩
      (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with ⟨b, hb⟩
  have hb0 : (∑ i : Fin n, (√(n : ℝ))⁻¹ * (if b i then (1 : ℝ) else -1)) = 0 := by
    simpa [Finset.sum_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hb
  rw [← Finset.mul_sum] at hb0
  have hsq_ne : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
  have hsum_zero : (∑ i : Fin n, (if b i then (1 : ℝ) else -1)) = 0 :=
    (mul_eq_zero.mp hb0).resolve_left hsq_ne
  let s : ℤ := ∑ i : Fin n, if b i then (1 : ℤ) else -1
  have hs_zero : s = 0 := by
    have hcast : (s : ℝ) = ∑ i : Fin n, (if b i then (1 : ℝ) else -1) := by simp [s]
    exact Int.cast_injective (hcast.trans (hsum_zero.trans Int.cast_zero.symm))
  rcases hn_odd with ⟨k, hk⟩
  have hmod : ∀ i : Fin n, ∃ m : ℤ, (if b i then (1 : ℤ) else -1) = 2 * m + 1 := fun i ↦
    if hb_i : b i then ⟨0, by simp [hb_i]⟩ else ⟨-1, by simp [hb_i]⟩
  choose m hm using hmod
  have hs_eq : s = 2 * ((∑ i : Fin n, m i) + k) + 1 := by
    calc
      s = ∑ i : Fin n, (2 * m i + 1) := Finset.sum_congr rfl fun i _ ↦ hm i
      _ = 2 * (∑ i : Fin n, m i) + (n : ℤ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ = 2 * ((∑ i : Fin n, m i) + k) + 1 := by omega
  omega

/-- **Sharpness witness 1 (necessity of `Convex ℝ A`, standard Lean axioms)**: in dimension
`p = 1` with `n = 160001` independent centered Rademacher summands of scale `1 / √160001`, unit
covariance `S = 1`, and the finite measurable non-convex support set `A`, every hypothesis of
`bentkus_convex_berryEsseen` except `Convex ℝ A` holds, yet
`|P(∑ X_i ∈ A) - N(0, 1)(A)| = 1 > 400 · 1^{1/4} · ∑_i E[‖S^{-1/2} X_i‖^3]`. -/
theorem exists_not_convex_counterexample_bentkus :
    ∃ (P : Measure (ℕ → ℝ)) (n : ℕ) (X : Fin n → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1))
      (S : Matrix (Fin 1) (Fin 1) ℝ) (A : Set (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ i, MemLp (X i) 3 P) ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧ S.PosDef ∧
      (∀ j k : Fin 1, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) ∧
      MeasurableSet A ∧ ¬ Convex ℝ A ∧
      400 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
        (∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P) <
          |P.real {ω | (∑ i, X i ω) ∈ A} - (multivariateGaussian 0 S).real A| := by
  let n : ℕ := 160001
  have hn_pos : 0 < n := by decide
  have hn_rpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_rpos
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (√(n : ℝ))⁻¹ * u)
  have hf_cont : Continuous f :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_const.mul continuous_id)
  let X : Fin n → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) := fun i ω ↦ f (ω i.1)
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A : Set (EuclideanSpace ℝ (Fin 1)) := rademacherRangeSet n
  have hmp (i : Fin n) : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i.1) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) i.1
  have hind : iIndepFun X P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ f x)
      fun _ ↦ hf_cont.measurable).precomp Fin.val_injective
  have hnorm_ae (i : Fin n) : ∀ᵐ ω ∂P, ‖X i ω‖ = (√(n : ℝ))⁻¹ := by
    have hae :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp i).map_eq
    filter_upwards [hae] with ω hω
    have habs : |ω i.1| = 1 := by rcases hω with h1 | h1 <;> simp [h1]
    rw [PiLp.norm_eq_of_L2]; simp [X, f, habs, abs_of_pos hsqn_pos]
  have hlp : ∀ i : Fin n, MemLp (X i) 3 P := fun i ↦
    MemLp.of_bound ((hf_cont.measurable.comp (measurable_pi_apply i.1)).aestronglyMeasurable)
      (√(n : ℝ))⁻¹ ((hnorm_ae i).mono fun _ h ↦ h.le)
  have hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    have hm := integral_map (μ := P) (φ := fun ω : ℕ → ℝ ↦ ω i.1)
      (measurable_pi_apply i.1).aemeasurable hf_cont.measurable.aestronglyMeasurable
    rw [(hmp i).map_eq, TauCeti.Probability.integral_rademacherMeasure] at hm
    refine hm.symm.trans ?_; ext k; fin_cases k; simp [f]
  have hS_pd : S.PosDef := Matrix.PosDef.one
  have hcov : ∀ j k : Fin 1, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P := fun j k ↦ by
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    have hterm (i : Fin n) : ∫ ω, X i ω 0 * X i ω 0 ∂P = (n : ℝ)⁻¹ := by
      have hae_sq : ∀ᵐ ω ∂P, X i ω 0 * X i ω 0 = (n : ℝ)⁻¹ := by
        have hae :=
          TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp i).map_eq
        filter_upwards [hae] with ω hω
        have hsq1 : ω i.1 * ω i.1 = 1 := by rcases hω with h1 | h1 <;> simp [h1]
        have hx0 : X i ω 0 = (√(n : ℝ))⁻¹ * ω i.1 := rfl
        rw [hx0, mul_mul_mul_comm, hsq1, mul_one, ← sq, inv_pow, Real.sq_sqrt hn_rpos.le]
      rw [integral_congr_ae hae_sq, integral_const, probReal_univ, one_smul]
    simp_rw [hterm]; simp [S, hn_rpos.ne']
  have hA_fin : A.Finite := Set.finite_range _
  have hA_meas : MeasurableSet A := hA_fin.isClosed.measurableSet
  have hA_nconv : ¬ Convex ℝ A := not_convex_rademacherRangeSet_odd hn_pos ⟨80000, by decide⟩
  have hG_zero : (multivariateGaussian 0 S).real A = 0 := by
    have hmeasA : multivariateGaussian 0 S A = 0 := by
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd 0,
        withDensity_apply _ hA_meas, Measure.restrict_eq_zero.mpr (hA_fin.measure_zero volume),
        lintegral_zero_measure]
    simp [measureReal_def, hmeasA]
  have hP_one : P.real {ω | (∑ i, X i ω) ∈ A} = 1 := by
    have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ω i.1 = 1 ∨ ω i.1 = -1 :=
      Filter.eventually_all.mpr fun i ↦
        TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp i).map_eq
    have hae_mem : ∀ᵐ ω ∂P, (∑ i, X i ω) ∈ A := by
      filter_upwards [hae_all] with ω hω
      refine ⟨fun i ↦ decide (ω i.1 = 1), Finset.sum_congr rfl fun i _ ↦ ?_⟩
      rcases hω i with h1 | h1
      · simp [X, f, h1]
      · simp [X, f, h1, (by norm_num : (-1 : ℝ) ≠ 1)]
    have hmeas_ev : MeasurableSet {ω | (∑ i, X i ω) ∈ A} :=
      hA_meas.preimage (Finset.measurable_sum Finset.univ fun i _ ↦
        hf_cont.measurable.comp (measurable_pi_apply i.1))
    simp [measureReal_def, (prob_compl_eq_zero_iff hmeas_ev).mp (ae_iff.mp hae_mem)]
  have hlyap : (∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P) =
      (√(n : ℝ))⁻¹ := by
    have hsqrt1 : (CFC.sqrt S)⁻¹ = 1 := by
      ext j k; rw [Subsingleton.elim j 0, Subsingleton.elim k 0, inv_sqrt_fin_one_apply hS_pd]
      simp [S]
    have hterm (i : Fin n) :
        ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P = ((√(n : ℝ))⁻¹) ^ 3 := by
      rw [hsqrt1]
      have hae_eq : ∀ᵐ ω ∂P,
          ‖Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (X i ω)‖ ^ 3 =
            ((√(n : ℝ))⁻¹) ^ 3 := by
        filter_upwards [hnorm_ae i] with ω hω; rw [toEuclideanLin_one_apply, hω]
      rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
    simp_rw [hterm]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc
      (n : ℝ) * ((√(n : ℝ))⁻¹) ^ 3
        = ((√(n : ℝ)) ^ 2 * (√(n : ℝ))⁻¹ ^ 2) * (√(n : ℝ))⁻¹ := by
            rw [Real.sq_sqrt hn_rpos.le]; ring
      _ = (√(n : ℝ))⁻¹ := by rw [← mul_pow, mul_inv_cancel₀ hsqn_pos.ne', one_pow, one_mul]
  refine ⟨P, n, X, S, A, inferInstance, hind, hlp, hmean, hS_pd, hcov, hA_meas, hA_nconv, ?_⟩
  rw [hlyap, hP_one, hG_zero]
  have h400_lt : (400 : ℝ) < √(n : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num [n])
  have hlt1 : 400 * (√(n : ℝ))⁻¹ < 1 := (mul_inv_lt_iff₀ hsqn_pos).mpr (by linarith)
  simpa using hlt1

/-- **Sharpness witness 2 (necessity of `∀ i, ∫ X_i = 0`, standard Lean axioms)**: in dimension
`p = 1` with `n = 1000^2` independent deterministic-shift summands `X_i = 1000⁻¹`, unit
second-moment matrix `S = 1`, and the convex measurable half-line `A = {x | x 0 ≤ 0}`, every
hypothesis of `bentkus_convex_berryEsseen` except `∫ X_i = 0` holds, yet the bound fails. -/
theorem exists_nonzero_mean_counterexample_bentkus :
    ∃ (P : Measure (ℕ → ℝ)) (n : ℕ) (X : Fin n → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1))
      (S : Matrix (Fin 1) (Fin 1) ℝ) (A : Set (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ i, MemLp (X i) 3 P) ∧
      (∀ i, ∫ ω, X i ω ∂P ≠ 0) ∧ S.PosDef ∧
      (∀ j k : Fin 1, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) ∧
      Convex ℝ A ∧ MeasurableSet A ∧
      400 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
        (∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P) <
          |P.real {ω | (∑ i, X i ω) ∈ A} - (multivariateGaussian 0 S).real A| := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 800 < m := ⟨1000, by norm_num⟩
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let n : ℕ := m ^ 2
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (m : ℝ)⁻¹)
  let X : Fin n → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ c
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ≤ 0}
  have hind : iIndepFun X P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ (_ : ℝ) ↦ c)
      fun _ ↦ measurable_const).precomp Fin.val_injective
  have hmean_ne : ∀ i : Fin n, ∫ ω, X i ω ∂P ≠ 0 := fun _ h0 ↦ by
    rw [integral_const, probReal_univ, one_smul] at h0
    exact inv_ne_zero hm_pos.ne' (congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0)
  have hS_pd : S.PosDef := Matrix.PosDef.one
  have hcov : ∀ j k : Fin 1, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P := fun j k ↦ by
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    have hterm (i : Fin n) : ∫ ω, X i ω 0 * X i ω 0 ∂P = ((m : ℝ)⁻¹) ^ 2 := by
      have hx0 (ω : ℕ → ℝ) : X i ω 0 * X i ω 0 = ((m : ℝ)⁻¹) ^ 2 := by dsimp [X, c]; ring
      simp_rw [hx0, integral_const, probReal_univ, one_smul]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, S, Matrix.one_apply_eq, n,
      Nat.cast_pow]; field_simp [hm_pos.ne']
  have hA_conv : Convex ℝ A := fun x hx y hy a b ha hb _ ↦ by
    change a * x 0 + b * y 0 ≤ 0
    have hx' : x 0 ≤ 0 := hx; have hy' : y 0 ≤ 0 := hy; nlinarith
  have hA_meas : MeasurableSet A :=
    (isClosed_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).measurableSet
  have hG_half : (multivariateGaussian 0 S).real A = 1 / 2 := by
    rw [measureReal_fin_one_Iic_multivariateGaussian hS_pd 0]
    simp [TauCeti.Probability.cdf_gaussianReal_self]
  have hP_zero : P.real {ω | (∑ i, X i ω) ∈ A} = 0 := by
    have hemp : {ω : ℕ → ℝ | (∑ i : Fin n, X i ω) ∈ A} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro _ hω
      have hle : (∑ _i : Fin n, c) 0 ≤ 0 := hω
      have hs0 : (∑ _i : Fin n, c) 0 = (m : ℝ) := by
        have h1 : (∑ _i : Fin n, c) 0 = ∑ _i : Fin n, (m : ℝ)⁻¹ := by simp [c]
        rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        simp only [n, Nat.cast_pow]; field_simp [hm_pos.ne']
      linarith
    rw [hemp, measureReal_empty]
  have hlyap : (∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P) =
      (m : ℝ)⁻¹ := by
    have hsqrt1 : (CFC.sqrt S)⁻¹ = 1 := by
      ext j k; rw [Subsingleton.elim j 0, Subsingleton.elim k 0, inv_sqrt_fin_one_apply hS_pd]
      simp [S]
    have hnorm_c : ‖c‖ = (m : ℝ)⁻¹ := by rw [PiLp.norm_eq_of_L2]; simp [c]
    have hterm (i : Fin n) :
        ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P = ((m : ℝ)⁻¹) ^ 3 := by
      rw [hsqrt1]
      simp_rw [X, toEuclideanLin_one_apply, hnorm_c, integral_const, probReal_univ, one_smul]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, n, Nat.cast_pow]
    field_simp [hm_pos.ne']
  refine ⟨P, n, X, S, A, inferInstance, hind, fun _ ↦ memLp_const c, hmean_ne, hS_pd, hcov,
    hA_conv, hA_meas, ?_⟩
  rw [hlyap, hP_zero, hG_half]
  have hm_gt : (800 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [show 400 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = 400 by norm_num,
    show |0 - (1 / 2 : ℝ)| = 1 / 2 by norm_num, (mul_inv_lt_iff₀ hm_pos)]
  linarith

end ProbabilityTheory
