/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.WassersteinCLT.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Integrable
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Stein Kernels and Isotropic Dynamical Transport--Stein Inequality

Proves under standard Lean axioms:

1. **Multivariate standard Gaussian integration by parts** and the Hilbert--Schmidt second moment
   identity $\int \|B g\|_2^2 \,\mathrm{d}\gamma(g) = \|B\|_{\mathrm{HS}}^2$.
2. **Isotropic dynamical transport--Stein inequality** (M. Ledoux, I. Nourdin, and G. Peccati,
   *Geom. Funct. Anal.* **25** (2015), no. 1, 256–306) via the Benamou--Brenier lower bound along
   the interpolation $X(t) = \sqrt{1 - t^2}\, X + t G$ on $[0, 1]$:
   $W_2(X_\# P, \mathcal{N}(0, I))^2 \le \int \|T(\omega) - I\|_{\mathrm{HS}}^2 \,\mathrm{d}P$.

## Main definitions

- `PaperLib.Probability.HasSteinKernel`: Stein kernel relation on `EuclideanSpace ℝ ι`.

## Main results

- `PaperLib.Probability.integral_coord_mul_eq_integral_fderiv_stdGaussian`
- `PaperLib.Probability.integral_norm_sq_toEuclideanCLM_stdGaussian`
- `PaperLib.Probability.wassersteinEDist_two_sq_stdGaussian_le_of_hasSteinKernel`

## References

- M. Ledoux, I. Nourdin, and G. Peccati, *Stein's method, logarithmic Sobolev and transport
  inequalities*, Geom. Funct. Anal. **25** (2015), no. 1, 256–306, DOI:10.1007/s00039-015-0312-0.
- I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics **192**, Cambridge University Press, 2012,
  DOI:10.1017/CBO9781139084659.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer, 2009, DOI:10.1007/978-3-540-71050-9.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace PaperLib.Probability

/-! ### Private matrix and calculus helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

private lemma frobenius_norm_sq_eq_sum_sq (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma norm_toEuclideanCLM_le_frobenius [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq_eq_sum_sq]
  have hc (i : ι) : ((Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp i) ^ 2 ≤
      (∑ j : ι, (A i j) ^ 2) * ‖v‖ ^ 2 := by
    rw [Matrix.toEuclideanCLM_apply_apply, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)
  calc
    ∑ i : ι, ((Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp i) ^ 2
      ≤ ∑ i : ι, (∑ j : ι, (A i j) ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hc i
    _ = (∑ i : ι, ∑ j : ι, (A i j) ^ 2) * ‖v‖ ^ 2 := by rw [← Finset.sum_mul]

private lemma fderiv_apply_eq_sum_single [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ ι →L[ℝ] E) (v : EuclideanSpace ℝ ι) :
    L v = ∑ i : ι, v.ofLp i • L (EuclideanSpace.single i 1) := by
  have hv : v = ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

private lemma fderiv_comp_affine_apply (ψ : EuclideanSpace ℝ ι → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (a : EuclideanSpace ℝ ι) (c : ℝ) (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ ψ (c • y + a)) x v = c * fderiv ℝ ψ (c • x + a) v := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ c • y + a)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := by
    simpa using ((hasFDerivAt_id x).const_smul c).add_const a
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ (c • x + a)) (c • x + a) :=
    (hψ.differentiable one_ne_zero _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ψ (c • y + a))
      ((fderiv ℝ ψ (c • x + a)).comp (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))) x :=
    h2.comp x h1
  rw [hcomp.fderiv]
  simp

private lemma fderiv_prod_snd_eq_fderiv_slice (φ : ℝ × EuclideanSpace ℝ ι → ℝ)
    (hφ : ContDiff ℝ 1 φ) (t : ℝ) (y v : EuclideanSpace ℝ ι) :
    fderiv ℝ φ (t, y) (0, v) = fderiv ℝ (fun z ↦ φ (t, z)) y v := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (t, z))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (t, y)) (t, y) :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ φ (t, z))
      ((fderiv ℝ φ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι))) y :=
    h2.comp y h1
  rw [hcomp.fderiv]
  rfl

private lemma hasCompactSupport_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hψc : HasCompactSupport ψ) {c : ℝ} (hc : c ≠ 0) (a : E) :
    HasCompactSupport (fun x ↦ ψ (c • x + a)) := by
  let e : E ≃ₜ E := (Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addRight a)
  have hfun : (fun x ↦ ψ (c • x + a)) = ψ ∘ e := rfl
  rw [hfun]
  exact hψc.comp_homeomorph e

omit [Fintype ι] in
private lemma measurable_matrix_entry {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → Matrix ι ι ℝ} (hTm : Measurable T) (i j : ι) :
    Measurable (fun ω ↦ T ω i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hTm)

private lemma integrable_entry_of_integrable_frobenius_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Matrix ι ι ℝ} (hTm : Measurable T)
    (hTnorm : Integrable (fun ω ↦ ‖T ω‖) P) (i j : ι) :
    Integrable (fun ω ↦ T ω i j) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ T ω i j) P :=
    (measurable_matrix_entry hTm i j).aestronglyMeasurable
  refine hTnorm.mono' hm (.of_forall fun ω ↦ Matrix.norm_apply_le_frobenius_norm (T ω) i j)

private lemma integrable_frobenius_norm_of_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → Matrix ι ι ℝ} (S : Matrix ι ι ℝ)
    (hTm : Measurable T) (hT2 : Integrable (fun ω ↦ ‖T ω - S‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖T ω‖) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ‖T ω‖) P := by
    have hsum_m : Measurable (fun ω ↦ Real.sqrt (∑ i : ι, ∑ j : ι, (T ω i j) ^ 2)) :=
      Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        Finset.measurable_sum _ fun j _ ↦ (measurable_matrix_entry hTm i j).pow_const 2)
    have heq : (fun ω ↦ ‖T ω‖) = fun ω ↦ Real.sqrt (∑ i : ι, ∑ j : ι, (T ω i j) ^ 2) :=
      funext fun ω ↦ by rw [← Real.sqrt_sq (norm_nonneg (T ω)), frobenius_norm_sq_eq_sum_sq]
    rw [heq]; exact hsum_m.aestronglyMeasurable
  refine (hT2.add (integrable_const (1 + ‖S‖))).mono' hm (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have htri : ‖T ω‖ ≤ ‖T ω - S‖ + ‖S‖ := by simpa using norm_add_le (T ω - S) S
  have hsq : ‖T ω - S‖ ≤ ‖T ω - S‖ ^ 2 + 1 := by nlinarith [norm_nonneg (T ω - S)]
  dsimp only [Pi.add_apply]; linarith

private lemma aesm_clm_apply {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : α → E →L[ℝ] F} {v : α → E}
    (hL : AEStronglyMeasurable L μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun a ↦ L a (v a)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hL.prodMk hv)

end Helpers

/-! ### Section 1: Multivariate Gaussian integration by parts and Hilbert--Schmidt moments -/

section GaussianIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma piSingle_coord_update_aux {α : Type*} [DecidableEq α]
    (x : α → ℝ) (i : α) (s : ℝ) :
    WithLp.toLp 2 (Function.update x i s) =
      WithLp.toLp 2 x + (s - x i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hji]

private lemma hasDerivAt_comp_toLp_update {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (x : ι → ℝ) (i : ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (WithLp.toLp 2 (Function.update x i t)))
      (fderiv ℝ f (WithLp.toLp 2 (Function.update x i s)) (EuclideanSpace.single i 1)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x i t))
      (EuclideanSpace.single i (1 : ℝ)) s := by
    have hfun : (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x i t)) =
        fun t : ℝ ↦ WithLp.toLp 2 x + (t - x i) • EuclideanSpace.single i (1 : ℝ) :=
      funext (piSingle_coord_update_aux x i)
    rw [hfun]
    simpa using (((hasDerivAt_id s).sub_const (x i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add (WithLp.toLp 2 x)
  have hf' : HasFDerivAt f (fderiv ℝ f (WithLp.toLp 2 (Function.update x i s)))
      (WithLp.toLp 2 (Function.update x i s)) :=
    (hf.differentiable one_ne_zero _).hasFDerivAt
  exact hf'.comp_hasDerivAt s hlin

/-- **Multivariate standard Gaussian integration by parts** for a single coordinate: for every $C^1$
function $f \colon \mathbb{R}^\iota \to \mathbb{R}$ such that $g \mapsto g_i f(g)$ and
$g \mapsto \partial_i f(g)$ are integrable under `stdGaussian (EuclideanSpace ℝ ι)`,
$\int g_i f(g) \,\mathrm{d}\gamma(g) = \int \mathrm{D}f(g)(e_i) \,\mathrm{d}\gamma(g)$. -/
theorem integral_coord_mul_eq_integral_fderiv_stdGaussian (i : ι)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hxf : Integrable (fun g : EuclideanSpace ℝ ι ↦ g.ofLp i * f g)
      (stdGaussian (EuclideanSpace ℝ ι)))
    (hdf : Integrable (fun g : EuclideanSpace ℝ ι ↦
      fderiv ℝ f g (EuclideanSpace.single i 1)) (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ g, g.ofLp i * f g ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ g, fderiv ℝ f g (EuclideanSpace.single i 1) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set γ₁ : Measure ℝ := gaussianReal 0 1
  set μπ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ γ₁)
  set toE : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  have htoE_meas : Measurable toE := (PiLp.continuous_toLp 2 _).measurable
  have hmap : μπ.map toE = stdGaussian (EuclideanSpace ℝ ι) := by
    simpa [μπ, γ₁, toE] using map_pi_eq_stdGaussian (ι := ι)
  rw [← hmap] at hxf hdf ⊢
  have hxf_π : Integrable (fun x : ι → ℝ ↦ x i * f (toE x)) μπ := by
    have h := (integrable_map_measure hxf.aestronglyMeasurable htoE_meas.aemeasurable).mp hxf
    simpa [Function.comp_def, toE] using h
  have hdf_π : Integrable (fun x : ι → ℝ ↦
      fderiv ℝ f (toE x) (EuclideanSpace.single i 1)) μπ := by
    have h := (integrable_map_measure hdf.aestronglyMeasurable htoE_meas.aemeasurable).mp hdf
    simpa [Function.comp_def, toE] using h
  rw [integral_map htoE_meas.aemeasurable hxf.aestronglyMeasurable,
    integral_map htoE_meas.aemeasurable hdf.aestronglyMeasurable]
  -- Split `ι` into `{j // j = i}` and `{j // j ≠ i}`.
  let p : ι → Prop := fun j ↦ j = i
  let e : (ι → ℝ) ≃ᵐ ({j // p j} → ℝ) × ({j // ¬ p j} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  let e₁ : ({j // p j} → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique {j // p j} ℝ
  have hmp_split : MeasurePreserving e μπ
      ((@Measure.pi {j // p j} (fun _ ↦ ℝ) (Subtype.fintype p) _ (fun _ ↦ γ₁)).prod
        (Measure.pi fun _ : {j // ¬ p j} ↦ γ₁)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ γ₁) p
  have hpi_eq : @Measure.pi {j // p j} (fun _ ↦ ℝ) (Subtype.fintype p) _ (fun _ ↦ γ₁) =
      @Measure.pi {j // p j} (fun _ ↦ ℝ) (Unique.fintype) _ (fun _ ↦ γ₁) := by
    congr 1
    exact Subsingleton.elim _ _
  have hmp_e₁ : MeasurePreserving e₁
      (@Measure.pi {j // p j} (fun _ ↦ ℝ) (Unique.fintype) _ (fun _ ↦ γ₁)) γ₁ :=
    measurePreserving_funUnique γ₁ {j // p j}
  set μrest : Measure ({j // ¬ p j} → ℝ) := Measure.pi (fun _ : {j // ¬ p j} ↦ γ₁)
  let Φ : (ι → ℝ) ≃ᵐ ℝ × ({j // ¬ p j} → ℝ) := e.trans (e₁.prodCongr (MeasurableEquiv.refl _))
  have hmp_Φ : MeasurePreserving Φ μπ (γ₁.prod μrest) := by
    rw [hpi_eq] at hmp_split
    exact (hmp_e₁.prod (MeasurePreserving.id μrest)).comp hmp_split
  -- Express `Φ.symm (s, y)` via `Function.update`.
  have hΦ_symm (s : ℝ) (y : {j // ¬ p j} → ℝ) :
      Φ.symm (s, y) = Function.update (Φ.symm (0, y)) i s := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [Φ, e, e₁, p]
      rfl
    · simp [Φ, e, e₁, p, hji]
      rfl
  have hΦ_symm_i (s : ℝ) (y : {j // ¬ p j} → ℝ) : Φ.symm (s, y) i = s := by
    simp [Φ, e, e₁, p]
    rfl
  -- Pull both integrals over to `γ₁.prod μrest`.
  have hL : ∫ x, x i * f (toE x) ∂μπ =
      ∫ q : ℝ × ({j // ¬ p j} → ℝ), q.1 * f (toE (Φ.symm q)) ∂(γ₁.prod μrest) := by
    rw [← hmp_Φ.symm.integral_comp Φ.symm.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    simp [hΦ_symm_i]
  have hR : ∫ x, fderiv ℝ f (toE x) (EuclideanSpace.single i 1) ∂μπ =
      ∫ q : ℝ × ({j // ¬ p j} → ℝ),
        fderiv ℝ f (toE (Φ.symm q)) (EuclideanSpace.single i 1) ∂(γ₁.prod μrest) := by
    rw [← hmp_Φ.symm.integral_comp Φ.symm.measurableEmbedding]
  have hxf_prod : Integrable (fun q : ℝ × ({j // ¬ p j} → ℝ) ↦ q.1 * f (toE (Φ.symm q)))
      (γ₁.prod μrest) := by
    have h := (hmp_Φ.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hxf_π
    exact h.congr (.of_forall fun q ↦ by simp [hΦ_symm_i])
  have hdf_prod : Integrable (fun q : ℝ × ({j // ¬ p j} → ℝ) ↦
      fderiv ℝ f (toE (Φ.symm q)) (EuclideanSpace.single i 1)) (γ₁.prod μrest) :=
    (hmp_Φ.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hdf_π
  rw [hL, hR, integral_prod_symm _ hxf_prod, integral_prod_symm _ hdf_prod]
  refine integral_congr_ae ?_
  filter_upwards [hxf_prod.prod_left_ae, hdf_prod.prod_left_ae] with y hxy hdy
  let g : ℝ → ℝ := fun s ↦ f (toE (Φ.symm (s, y)))
  have hg_deriv : ∀ s, HasDerivAt g
      (fderiv ℝ f (toE (Φ.symm (s, y))) (EuclideanSpace.single i 1)) s := fun s ↦ by
    have hfun : g = fun t ↦ f (toE (Function.update (Φ.symm (0, y)) i t)) := by
      funext t
      change f (toE (Φ.symm (t, y))) = _
      rw [hΦ_symm t y]
    rw [hfun, hΦ_symm s y]
    exact hasDerivAt_comp_toLp_update hf (Φ.symm (0, y)) i s
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_deriv_eq : deriv g = fun s ↦
      fderiv ℝ f (toE (Φ.symm (s, y))) (EuclideanSpace.single i 1) :=
    funext fun s ↦ (hg_deriv s).deriv
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g hg_diff
    (by simpa [g] using hxy) (by simpa [hg_deriv_eq] using hdy)
  simpa [g, hg_deriv_eq] using hibp

/-- Under `stdGaussian (EuclideanSpace ℝ ι)`, the expected squared Euclidean norm of `B *ᵥ g`
equals the squared Frobenius (Hilbert--Schmidt) norm `‖B‖ ^ 2`. -/
theorem integral_norm_sq_toEuclideanCLM_stdGaussian (B : Matrix ι ι ℝ) :
    ∫ g, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      ‖B‖ ^ 2 := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  have hcov : TauCeti.covMatrix γ = 1 := ProbabilityTheory.covMatrix_stdGaussian
  have hmean : ∀ j : ι, ∫ g, g.ofLp j ∂γ = 0 := fun j ↦ by
    have h := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) j
    simpa [multivariateGaussian_zero_one] using h
  have h2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 γ :=
    IsGaussian.memLp_two_id
  have hcoord : ∀ j : ι, MemLp (fun g : EuclideanSpace ℝ ι ↦ g.ofLp j) 2 γ := fun j ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      h2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hprod_int : ∀ j k : ι,
      Integrable (fun g : EuclideanSpace ℝ ι ↦ g.ofLp j * g.ofLp k) γ :=
    fun j k ↦ (hcoord j).integrable_mul (hcoord k)
  have hprod_eq : ∀ j k : ι,
      ∫ g, g.ofLp j * g.ofLp k ∂γ = (1 : Matrix ι ι ℝ) j k := fun j k ↦ by
    have hc := congr_fun (congr_fun hcov j) k
    rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord j) (hcoord k),
      hmean j, hmean k, mul_zero, sub_zero] at hc
    exact hc
  have hexpand : ∀ g : EuclideanSpace ℝ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B g‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, (B i j * B i k) * (g.ofLp j * g.ofLp k) := fun g ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (hprod_int j k).const_mul _]
  have hsum : (∑ i : ι, ∫ g, ∑ j : ι, ∑ k : ι, (B i j * B i k) * (g.ofLp j * g.ofLp k) ∂γ) =
      ∑ i : ι, ∑ j : ι, (B i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (hprod_int j k).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hprod_int j k).const_mul _]
    have hinner : (∑ k : ι, ∫ g, (B i j * B i k) * (g.ofLp j * g.ofLp k) ∂γ) =
        ∑ k : ι, (B i j * B i k) * (1 : Matrix ι ι ℝ) j k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, hprod_eq j k]
    rw [hinner, Finset.sum_eq_single j]
    · simp [sq]
    · intro k _ hkj
      simp [Matrix.one_apply_ne (Ne.symm hkj)]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum, frobenius_norm_sq_eq_sum_sq]

end GaussianIBP

/-! ### Section 2: Stein kernels and the isotropic dynamical transport--Stein inequality -/

section IsotropicTransportStein

/-- A matrix-valued random variable $T$ on $(\Omega, P)$ is a **Stein kernel** for
$X \colon \Omega \to \mathbb{R}^\iota$ if
$\int X_i h(X) \,\mathrm{d}P = \int \sum_j T_{ij} \partial_j h(X) \,\mathrm{d}P$
for all $i \in \iota$ and all $h \in C_c^\infty(\mathbb{R}^\iota)$. -/
def HasSteinKernel {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (T : Ω → Matrix ι ι ℝ) : Prop :=
  ∀ (i : ι) (h : EuclideanSpace ℝ ι → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) h → HasCompactSupport h →
    ∫ ω, (X ω).ofLp i * h (X ω) ∂P =
      ∫ ω, ∑ j : ι, T ω i j * fderiv ℝ h (X ω) (EuclideanSpace.single j 1) ∂P

/-- Unfolding characterization of `HasSteinKernel`. -/
theorem hasSteinKernel_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ} :
    HasSteinKernel P X T ↔
      ∀ (i : ι) (h : EuclideanSpace ℝ ι → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) h → HasCompactSupport h →
        ∫ ω, (X ω).ofLp i * h (X ω) ∂P =
          ∫ ω, ∑ j : ι, T ω i j * fderiv ℝ h (X ω) (EuclideanSpace.single j 1) ∂P :=
  Iff.rfl

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

private lemma integral_fderiv_neg_mulVec_gaussian_slice
    (ψ : EuclideanSpace ℝ ι → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (t : ℝ) :
    ∫ g : EuclideanSpace ℝ ι,
        -fderiv ℝ ψ (a + t • g) (Matrix.toEuclideanCLM (𝕜 := ℝ) M g)
        ∂stdGaussian (EuclideanSpace ℝ ι) =
      -t * ∫ g : EuclideanSpace ℝ ι,
        ∑ i : ι, ∑ j : ι,
          M i j *
            fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) (a + t • g)
              (EuclideanSpace.single j 1)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set d₁ : ι → EuclideanSpace ℝ ι → ℝ := fun i y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)
  have hd₁_smooth (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (d₁ i) :=
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hd₁_cs (i : ι) : HasCompactSupport (d₁ i) :=
    (hψc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦
      L (EuclideanSpace.single i 1)) rfl
  obtain ⟨M₁, hM₁⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  have hg_int : Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖) γ :=
    (IsGaussian.integrable_id (μ := γ)).norm
  have hexp (g : EuclideanSpace ℝ ι) :
      -fderiv ℝ ψ (a + t • g) (Matrix.toEuclideanCLM (𝕜 := ℝ) M g) =
        -∑ i : ι, ∑ j : ι, M i j * (g.ofLp j * d₁ i (a + t • g)) := by
    rw [fderiv_apply_eq_sum_single]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [d₁]
    ring
  have hg_coord_int (i j : ι) : Integrable
      (fun g : EuclideanSpace ℝ ι ↦ g.ofLp j * d₁ i (a + t • g)) γ := by
    have hproj : Continuous (fun g : EuclideanSpace ℝ ι ↦ g.ofLp j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have hd1c : Continuous (fun g : EuclideanSpace ℝ ι ↦ d₁ i (a + t • g)) :=
      (hd₁_smooth i).continuous.comp
        ((continuous_const (y := a)).add ((continuous_const (y := t)).smul continuous_id))
    refine (hg_int.const_mul M₁).mono' (hproj.mul hd1c).aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [norm_mul, mul_comm M₁]
    have h2 : ‖d₁ i (a + t • g)‖ ≤ M₁ := by
      simpa [d₁, PiLp.norm_single] using
        ((fderiv ℝ ψ (a + t • g)).le_opNorm (EuclideanSpace.single i 1)).trans
          (by simpa [PiLp.norm_single] using hM₁ (a + t • g))
    exact mul_le_mul (PiLp.norm_apply_le g j) h2 (norm_nonneg _) (norm_nonneg _)
  have hder_int (i j : ι) : Integrable
      (fun g : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun y ↦ d₁ i (a + t • y)) g (EuclideanSpace.single j 1)) γ := by
    obtain ⟨C, hC⟩ := ((hd₁_smooth i).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hd₁_cs i).fderiv ℝ)
    have hrew : ∀ g : EuclideanSpace ℝ ι,
        fderiv ℝ (fun y ↦ d₁ i (a + t • y)) g (EuclideanSpace.single j 1) =
          t * fderiv ℝ (d₁ i) (a + t • g) (EuclideanSpace.single j 1) := fun g ↦ by
      have hcomm : (fun y : EuclideanSpace ℝ ι ↦ d₁ i (a + t • y)) =
          fun y ↦ d₁ i (t • y + a) := funext fun y ↦ by rw [add_comm]
      rw [hcomm, fderiv_comp_affine_apply (d₁ i) ((hd₁_smooth i).of_le (by simp)), add_comm]
    simp_rw [hrew]
    have hc : Continuous (fun g : EuclideanSpace ℝ ι ↦
        t * fderiv ℝ (d₁ i) (a + t • g) (EuclideanSpace.single j 1)) :=
      (continuous_const (y := t)).mul ((((hd₁_smooth i).continuous_fderiv (by simp)).comp
        ((continuous_const (y := a)).add
          ((continuous_const (y := t)).smul continuous_id))).clm_apply
        (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))
    refine (integrable_const (|t| * C)).mono' hc.aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    have hb : ‖fderiv ℝ (d₁ i) (a + t • g) (EuclideanSpace.single j 1)‖ ≤ C := by
      simpa [PiLp.norm_single] using
        ((fderiv ℝ (d₁ i) (a + t • g)).le_opNorm (EuclideanSpace.single j 1)).trans
          (by simpa [PiLp.norm_single] using hC (a + t • g))
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg t)
  have hMij_g (i j : ι) : Integrable (fun g : EuclideanSpace ℝ ι ↦
      M i j * fderiv ℝ (d₁ i) (a + t • g) (EuclideanSpace.single j 1)) γ := by
    obtain ⟨C, hC⟩ := ((hd₁_smooth i).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hd₁_cs i).fderiv ℝ)
    have hc : Continuous (fun g : EuclideanSpace ℝ ι ↦
        M i j * fderiv ℝ (d₁ i) (a + t • g) (EuclideanSpace.single j 1)) :=
      (continuous_const (y := M i j)).mul ((((hd₁_smooth i).continuous_fderiv (by simp)).comp
        ((continuous_const (y := a)).add
          ((continuous_const (y := t)).smul continuous_id))).clm_apply
        (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))
    refine (integrable_const (‖M i j‖ * C)).mono' hc.aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [norm_mul]
    have hb : ‖fderiv ℝ (d₁ i) (a + t • g) (EuclideanSpace.single j 1)‖ ≤ C := by
      simpa [PiLp.norm_single] using
        ((fderiv ℝ (d₁ i) (a + t • g)).le_opNorm (EuclideanSpace.single j 1)).trans
          (by simpa [PiLp.norm_single] using hC (a + t • g))
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have hL_eq : ∫ g : EuclideanSpace ℝ ι,
        -fderiv ℝ ψ (a + t • g) (Matrix.toEuclideanCLM (𝕜 := ℝ) M g) ∂γ =
      -∫ g : EuclideanSpace ℝ ι, ∑ i : ι, ∑ j : ι, M i j * (g.ofLp j * d₁ i (a + t • g)) ∂γ := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall hexp)
  rw [hL_eq]
  change -∫ g : EuclideanSpace ℝ ι, ∑ i : ι, ∑ j : ι, M i j * (g.ofLp j * d₁ i (a + t • g)) ∂γ =
    -t * ∫ g : EuclideanSpace ℝ ι,
      ∑ i : ι, ∑ j : ι, M i j * fderiv ℝ (d₁ i) (a + t • g) (EuclideanSpace.single j 1) ∂γ
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hg_coord_int i j).const_mul (M i j),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hMij_g i j,
    neg_mul, ← neg_eq_iff_eq_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hg_coord_int i j).const_mul (M i j),
    integral_finsetSum _ fun j _ ↦ hMij_g i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  have hibp := integral_coord_mul_eq_integral_fderiv_stdGaussian j
    (f := fun y ↦ d₁ i (a + t • y))
    (((hd₁_smooth i).comp ((contDiff_const (c := a)).add
      ((contDiff_const (c := t)).smul contDiff_id))).of_le (by simp))
    (hg_coord_int i j) (hder_int i j)
  have hrew : ∀ g : EuclideanSpace ℝ ι,
      fderiv ℝ (fun y ↦ d₁ i (a + t • y)) g (EuclideanSpace.single j 1) =
        t * fderiv ℝ (d₁ i) (a + t • g) (EuclideanSpace.single j 1) := fun g ↦ by
    have hcomm : (fun y : EuclideanSpace ℝ ι ↦ d₁ i (a + t • y)) =
        fun y ↦ d₁ i (t • y + a) := funext fun y ↦ by rw [add_comm]
    rw [hcomm, fderiv_comp_affine_apply (d₁ i) ((hd₁_smooth i).of_le (by simp)), add_comm]
  simp_rw [hrew, integral_const_mul] at hibp
  rw [hibp]
  ring

private lemma integral_fderiv_neg_mulVec_eq_stein_slice
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ}
    (hTm : Measurable T)
    (hX : Integrable X P) (hTnorm : Integrable (fun ω ↦ ‖T ω‖) P) (hStein : HasSteinKernel P X T)
    {φ : ℝ × EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ p : Ω × EuclideanSpace ℝ ι,
        fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2)
          (0, -(Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2))
        ∂(P.prod (stdGaussian (EuclideanSpace ℝ ι))) =
      ∫ p : Ω × EuclideanSpace ℝ ι,
        fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2)
          (0, -(t / Real.sqrt (1 - t ^ 2)) • X p.1)
        ∂(P.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  set ψ : EuclideanSpace ℝ ι → ℝ := fun y ↦ φ (t, y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hψc : HasCompactSupport ψ := by
    have hsub : tsupport ψ ⊆ Prod.snd '' tsupport φ := by
      intro y hy
      refine ⟨(t, y), ?_, rfl⟩
      exact (tsupport_comp_subset_preimage φ (f := fun z ↦ (t, z))
        (continuous_const.prodMk continuous_id)) hy
    exact (hφc.isCompact.image continuous_snd).of_isClosed_subset (isClosed_tsupport ψ) hsub
  obtain ⟨M₁, hM₁⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  set d₁ : ι → EuclideanSpace ℝ ι → ℝ := fun i y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)
  have hd₁_smooth (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (d₁ i) :=
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hd₁_cs (i : ι) : HasCompactSupport (d₁ i) :=
    (hψc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦
      L (EuclideanSpace.single i 1)) rfl
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℝ, ∀ i j y,
      ‖fderiv ℝ (d₁ i) y (EuclideanSpace.single j 1)‖ ≤ M₂ := by
    have hbound : ∀ i : ι, ∃ C : ℝ, ∀ y, ‖fderiv ℝ (d₁ i) y‖ ≤ C := fun i ↦
      ((hd₁_smooth i).continuous_fderiv (by simp)).bounded_above_of_compact_support
        ((hd₁_cs i).fderiv ℝ)
    choose C hC using hbound
    refine ⟨∑ i : ι, max (C i) 0, fun i j y ↦ ?_⟩
    have h1 : ‖fderiv ℝ (d₁ i) y (EuclideanSpace.single j 1)‖ ≤ ‖fderiv ℝ (d₁ i) y‖ := by
      simpa [PiLp.norm_single] using (fderiv ℝ (d₁ i) y).le_opNorm (EuclideanSpace.single j 1)
    have h2 : ‖fderiv ℝ (d₁ i) y‖ ≤ max (C i) 0 := (hC i y).trans (le_max_left _ _)
    exact (h1.trans h2).trans (Finset.single_le_sum (fun k _ ↦ le_max_right (C k) 0)
      (Finset.mem_univ i))
  have hL_rew (p : Ω × EuclideanSpace ℝ ι) :
      fderiv ℝ φ (t, s • X p.1 + t • p.2)
          (0, -(Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2)) =
        -fderiv ℝ ψ (s • X p.1 + t • p.2) (Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2) := by
    rw [fderiv_prod_snd_eq_fderiv_slice φ (hφ.of_le (by simp)), map_neg]
  have hR_rew (p : Ω × EuclideanSpace ℝ ι) :
      fderiv ℝ φ (t, s • X p.1 + t • p.2) (0, -(t / s) • X p.1) =
        -(t / s) * fderiv ℝ ψ (s • X p.1 + t • p.2) (X p.1) := by
    rw [fderiv_prod_snd_eq_fderiv_slice φ (hφ.of_le (by simp)), map_smul, smul_eq_mul]
  simp_rw [hL_rew, hR_rew]
  have hT_op_int : Integrable (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T ω)‖) P := by
    have hm : AEStronglyMeasurable (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T ω)‖) P :=
      (continuous_norm.comp Matrix.continuous_toEuclideanCLM |>.measurable.comp
        hTm).aestronglyMeasurable
    refine hTnorm.mono' hm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_toEuclideanCLM_le_frobenius (T ω)
  have hg_int : Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖) γ :=
    (IsGaussian.integrable_id (μ := γ)).norm
  have harg : AEStronglyMeasurable (fun p : Ω × EuclideanSpace ℝ ι ↦ s • X p.1 + t • p.2)
      (P.prod γ) :=
    ((hX.aestronglyMeasurable.comp_fst).const_smul s).add
      ((aestronglyMeasurable_id.comp_snd).const_smul t)
  have hL_int : Integrable (fun p : Ω × EuclideanSpace ℝ ι ↦
      -fderiv ℝ ψ (s • X p.1 + t • p.2) (Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2))
      (P.prod γ) := by
    have hvec : AEStronglyMeasurable
        (fun p : Ω × EuclideanSpace ℝ ι ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2)
        (P.prod γ) := by
      have hcont : Continuous (fun q : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ×
          EuclideanSpace ℝ ι ↦ q.1 q.2) :=
        continuous_fst.clm_apply continuous_snd
      have hTmap : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1)) :=
        Matrix.continuous_toEuclideanCLM.measurable.comp (hTm.comp measurable_fst)
      exact (hcont.measurable.comp (hTmap.prodMk measurable_snd)).aestronglyMeasurable
    have hm := (aesm_clm_apply
      ((hψ.continuous_fderiv (by simp)).comp_aestronglyMeasurable harg) hvec).neg
    refine ((hT_op_int.mul_prod hg_int).const_mul M₁).mono' hm (.of_forall fun p ↦ ?_)
    rw [norm_neg]
    calc
      ‖fderiv ℝ ψ (s • X p.1 + t • p.2) (Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2)‖
        ≤ ‖fderiv ℝ ψ (s • X p.1 + t • p.2)‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2‖ :=
            (fderiv ℝ ψ _).le_opNorm _
      _ ≤ M₁ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1)‖ * ‖p.2‖) :=
            mul_le_mul (hM₁ _) ((Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1)).le_opNorm p.2)
              (norm_nonneg _) hM₁_nn
  have hR_int : Integrable (fun p : Ω × EuclideanSpace ℝ ι ↦
      -(t / s) * fderiv ℝ ψ (s • X p.1 + t • p.2) (X p.1)) (P.prod γ) := by
    have hm := (aesm_clm_apply
      ((hψ.continuous_fderiv (by simp)).comp_aestronglyMeasurable harg)
      hX.aestronglyMeasurable.comp_fst).const_mul (-(t / s))
    refine ((hX.norm.comp_fst (ν := γ)).const_mul (|-(t / s)| * M₁)).mono' hm
      (.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact ((fderiv ℝ ψ _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM₁ _) (norm_nonneg _))
  have hmid_int (i j : ι) : Integrable (fun p : Ω × EuclideanSpace ℝ ι ↦
      T p.1 i j * fderiv ℝ (d₁ i) (s • X p.1 + t • p.2) (EuclideanSpace.single j 1))
      (P.prod γ) := by
    have hTij := integrable_entry_of_integrable_frobenius_norm hTm hTnorm i j
    have hder : AEStronglyMeasurable (fun p : Ω × EuclideanSpace ℝ ι ↦
        fderiv ℝ (d₁ i) (s • X p.1 + t • p.2) (EuclideanSpace.single j 1)) (P.prod γ) :=
      aesm_clm_apply (((hd₁_smooth i).continuous_fderiv (by simp)).comp_aestronglyMeasurable harg)
        aestronglyMeasurable_const
    refine ((hTij.norm.comp_fst (ν := γ)).const_mul M₂).mono'
      ((hTij.aestronglyMeasurable.comp_fst).mul hder) (.of_forall fun p ↦ ?_)
    rw [norm_mul, mul_comm M₂]
    exact mul_le_mul_of_nonneg_left (hM₂ i j _) (norm_nonneg _)
  -- Step 1: Evaluate LHS via Gaussian IBP in `g` for each fixed `ω`.
  have hLHS : ∫ p : Ω × EuclideanSpace ℝ ι,
        -fderiv ℝ ψ (s • X p.1 + t • p.2) (Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2)
        ∂(P.prod γ) =
      -t * ∫ p : Ω × EuclideanSpace ℝ ι,
        ∑ i : ι, ∑ j : ι,
          T p.1 i j * fderiv ℝ (d₁ i) (s • X p.1 + t • p.2) (EuclideanSpace.single j 1)
        ∂(P.prod γ) := by
    rw [integral_prod _ hL_int, integral_prod _ (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hmid_int i j), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact integral_fderiv_neg_mulVec_gaussian_slice ψ hψ hψc (T ω) (s • X ω) t
  -- Step 2: Evaluate RHS via Stein's identity in `ω` for each fixed `g`.
  have hRHS : ∫ p : Ω × EuclideanSpace ℝ ι,
        -(t / s) * fderiv ℝ ψ (s • X p.1 + t • p.2) (X p.1) ∂(P.prod γ) =
      -t * ∫ p : Ω × EuclideanSpace ℝ ι,
        ∑ i : ι, ∑ j : ι,
          T p.1 i j * fderiv ℝ (d₁ i) (s • X p.1 + t • p.2) (EuclideanSpace.single j 1)
        ∂(P.prod γ) := by
    rw [integral_prod_symm _ hR_int, integral_prod_symm _ (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hmid_int i j), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    have hexp (ω : Ω) :
        -(t / s) * fderiv ℝ ψ (s • X ω + t • g) (X ω) =
          -(t / s) * ∑ i : ι, (X ω).ofLp i * d₁ i (s • X ω + t • g) := by
      congr 1
      rw [fderiv_apply_eq_sum_single]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [d₁, smul_eq_mul]
    simp_rw [hexp, integral_const_mul]
    have hXi_int (i : ι) : Integrable
        (fun ω ↦ (X ω).ofLp i * d₁ i (s • X ω + t • g)) P := by
      have hm : AEStronglyMeasurable
          (fun ω ↦ (X ω).ofLp i * d₁ i (s • X ω + t • g)) P :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
          hX.aestronglyMeasurable).mul
          (((hd₁_smooth i).continuous).comp_aestronglyMeasurable
            ((hX.aestronglyMeasurable.const_smul s).add aestronglyMeasurable_const))
      refine (hX.norm.const_mul M₁).mono' hm (.of_forall fun ω ↦ ?_)
      rw [norm_mul, mul_comm M₁]
      have h2 : ‖d₁ i (s • X ω + t • g)‖ ≤ M₁ := by
        simpa [d₁, PiLp.norm_single] using
          ((fderiv ℝ ψ (s • X ω + t • g)).le_opNorm (EuclideanSpace.single i 1)).trans
            (by simpa [PiLp.norm_single] using hM₁ (s • X ω + t • g))
      exact mul_le_mul (PiLp.norm_apply_le (X ω) i) h2 (norm_nonneg _) (norm_nonneg _)
    have hTij_int (i j : ι) : Integrable
        (fun ω ↦ T ω i j * fderiv ℝ (d₁ i) (s • X ω + t • g) (EuclideanSpace.single j 1)) P := by
      have hTij := integrable_entry_of_integrable_frobenius_norm hTm hTnorm i j
      have hder : AEStronglyMeasurable (fun ω ↦
          fderiv ℝ (d₁ i) (s • X ω + t • g) (EuclideanSpace.single j 1)) P :=
        aesm_clm_apply
          (((hd₁_smooth i).continuous_fderiv (by simp)).comp_aestronglyMeasurable
            ((hX.aestronglyMeasurable.const_smul s).add aestronglyMeasurable_const))
          aestronglyMeasurable_const
      refine (hTij.norm.const_mul M₂).mono' (hTij.aestronglyMeasurable.mul hder)
        (.of_forall fun ω ↦ ?_)
      rw [norm_mul, mul_comm M₂]
      exact mul_le_mul_of_nonneg_left (hM₂ i j _) (norm_nonneg _)
    rw [integral_finsetSum _ fun i _ ↦ hXi_int i,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hTij_int i j,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstein_i := hStein i (fun x ↦ d₁ i (s • x + t • g))
      ((hd₁_smooth i).comp (((contDiff_const (c := s)).smul contDiff_id).add
        (contDiff_const (c := t • g))))
      (hasCompactSupport_comp_affine (hd₁_cs i) hs_ne (t • g))
    have hrew : ∀ ω,
        (∑ j : ι, T ω i j *
            fderiv ℝ (fun x ↦ d₁ i (s • x + t • g)) (X ω) (EuclideanSpace.single j 1)) =
          s * ∑ j : ι,
            T ω i j * fderiv ℝ (d₁ i) (s • X ω + t • g) (EuclideanSpace.single j 1) := fun ω ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_comp_affine_apply (d₁ i) ((hd₁_smooth i).of_le (by simp))]
      ring
    simp_rw [hrew, integral_const_mul] at hstein_i
    rw [hstein_i]
    field_simp
  rw [hLHS, hRHS]

private lemma integral_fderiv_interp_eq_zero {ι' : Type*} [Fintype ι']
    {φ : ℝ × EuclideanSpace ℝ ι' → ℝ} (hφ1 : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (x g : EuclideanSpace ℝ ι') :
    ∫ t in Ioo (0 : ℝ) 1,
      fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • x + t • g)
        (1, -(t / Real.sqrt (1 - t ^ 2)) • x + g) = 0 := by
  have hK_sub : Prod.fst '' tsupport φ ⊆ Ioo (0 : ℝ) 1 := by
    rintro t ⟨⟨t', x'⟩, hmem, rfl⟩; exact (hφs hmem).1
  have hK_comp : IsCompact (Prod.fst '' tsupport φ) := hφc.isCompact.image continuous_fst
  by_cases hne : (Prod.fst '' tsupport φ).Nonempty
  · obtain ⟨t_min, ht_min_mem, ht_min⟩ := hK_comp.exists_isMinOn hne continuousOn_id
    obtain ⟨t_max, ht_max_mem, ht_max⟩ := hK_comp.exists_isMaxOn hne continuousOn_id
    have ha0 : 0 < t_min := (hK_sub ht_min_mem).1
    have hb1 : t_max < 1 := (hK_sub ht_max_mem).2
    let a : ℝ := t_min / 2
    let b : ℝ := (t_max + 1) / 2
    have ha_eq : a = t_min / 2 := rfl
    have hb_eq : b = (t_max + 1) / 2 := rfl
    have ha_pos : 0 < a := by linarith
    have hb_lt : b < 1 := by linarith
    have hab : a ≤ b := by have : t_min ≤ t_max := ht_min ht_max_mem; linarith
    have hsub_ab : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun t ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    have hzero_out : ∀ t ∈ Ioo (0 : ℝ) 1 \ Ioo a b,
        fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • x + t • g)
          (1, -(t / Real.sqrt (1 - t ^ 2)) • x + g) = 0 := by
      intro t ⟨_, hnot⟩
      have hnot_mem : t ∉ Prod.fst '' tsupport φ := fun hm ↦ by
        have h1 : t_min ≤ t := ht_min hm; have h2 : t ≤ t_max := ht_max hm
        exact hnot ⟨by linarith, by linarith⟩
      have hz : fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • x + t • g) = 0 :=
        fderiv_of_notMem_tsupport ℝ fun hx ↦ hnot_mem ⟨_, hx, rfl⟩
      simp [hz]
    have hint_eq : ∫ t in Ioo (0 : ℝ) 1,
          fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • x + t • g)
            (1, -(t / Real.sqrt (1 - t ^ 2)) • x + g) =
        ∫ t in a..b,
          fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • x + t • g)
            (1, -(t / Real.sqrt (1 - t ^ 2)) • x + g) := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
        measurableSet_Ioo.nullMeasurableSet hsub_ab
        (.of_forall fun t ht ↦ hzero_out t ht)
    rw [hint_eq]
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s ↦ φ (s, Real.sqrt (1 - s ^ 2) • x + s • g))
          (fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • x + t • g)
            (1, -(t / Real.sqrt (1 - t ^ 2)) • x + g)) t := by
      intro t ht; rw [uIcc_of_le hab] at ht
      have h1sub : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, ha_pos, hb_lt]
      have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
          (-(t / Real.sqrt (1 - t ^ 2))) t := by
        have hinner : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
          convert h using 1
          ring
        exact (hinner.sqrt h1sub.ne').congr_deriv (by field_simp)
      have hγd : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) • x + s • g)
          (-(t / Real.sqrt (1 - t ^ 2)) • x + g) t := by
        have h := (hsqrt.smul_const x).add ((hasDerivAt_id t).smul_const g)
        convert h using 1
        · funext s; rfl
        · simp
      exact ((hφ1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk hγd)
    have hcont_der : ContinuousOn
        (fun t ↦ fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • x + t • g)
          (1, -(t / Real.sqrt (1 - t ^ 2)) • x + g)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      have hγc : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) • x + t • g) (Icc a b) := by
        fun_prop
      have hVc : ContinuousOn (fun t : ℝ ↦ -(t / Real.sqrt (1 - t ^ 2)) • x + g) (Icc a b) := by
        have hr : ContinuousOn (fun t : ℝ ↦ -(t / Real.sqrt (1 - t ^ 2))) (Icc a b) :=
          (continuousOn_id.div
            (Real.continuous_sqrt.comp ((continuous_const (y := (1 : ℝ))).sub
              (continuous_pow 2))).continuousOn
            fun t ht ↦ (Real.sqrt_pos.mpr (by
              dsimp only [Pi.sub_apply]; nlinarith [ht.1, ht.2, ha_pos, hb_lt])).ne').neg
        exact (hr.smul continuousOn_const).add continuousOn_const
      exact (hφ1.continuous_fderiv one_ne_zero |>.comp_continuousOn
        (continuousOn_id.prodMk hγc)).clm_apply (continuousOn_const.prodMk hVc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_der.intervalIntegrable]
    have hfa : φ (a, Real.sqrt (1 - a ^ 2) • x + a • g) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx ↦ by
        have hle : t_min ≤ a := ht_min ⟨_, hx, rfl⟩
        change t_min ≤ t_min / 2 at hle; linarith
    have hfb : φ (b, Real.sqrt (1 - b ^ 2) • x + b • g) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx ↦ by
        have hle : b ≤ t_max := ht_max ⟨_, hx, rfl⟩
        change (t_max + 1) / 2 ≤ t_max at hle; linarith
    rw [hfa, hfb, sub_self]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    have hz : fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • x + t • g) = 0 :=
      fderiv_of_notMem_tsupport ℝ fun hx ↦ by
        have : t ∈ (∅ : Set ℝ) := hne ▸ ⟨_, hx, rfl⟩
        exact this
    simp [hz]

private lemma integral_fderiv_interp_W_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ}
    (hXm : Measurable X) (hTm : Measurable T) (hX1 : Integrable X P)
    (hTnorm : Integrable (fun ω ↦ ‖T ω‖) P) (hStein : HasSteinKernel P X T)
    {φ : ℝ × EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∫ t in Ioo (0 : ℝ) 1, ∫ p : Ω × EuclideanSpace ℝ ι,
        fderiv ℝ φ (t, Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2)
          (1, Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T p.1) p.2)
        ∂(P.prod (stdGaussian (EuclideanSpace ℝ ι))) = 0 := by
  let E := EuclideanSpace ℝ ι
  set γ : Measure E := stdGaussian E
  set Q : Measure (Ω × E) := P.prod γ
  set ν_time : Measure (ℝ × (Ω × E)) := (volume.restrict (Ioo (0 : ℝ) 1)).prod Q
  have hν_fin : IsFiniteMeasure ν_time := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    infer_instance
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hDφ := hφ1.continuous_fderiv one_ne_zero
  obtain ⟨Cφ, hCφ⟩ := hDφ.bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  set γ_path : (Ω × E) → ℝ → E := fun p t ↦ Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2
  have hγt_meas (t : ℝ) : Measurable (γ_path · t) := by
    have h1 : Measurable (fun p : Ω × E ↦ Real.sqrt (1 - t ^ 2) • X p.1) := by fun_prop
    have h2 : Measurable (fun p : Ω × E ↦ t • p.2) := by fun_prop
    exact h1.add h2
  set V_path : ℝ → (Ω × E) → E := fun t p ↦ -(t / Real.sqrt (1 - t ^ 2)) • X p.1 + p.2
  have hslice_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫ p, fderiv ℝ φ (t, γ_path p t)
          (1, Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T p.1) p.2) ∂Q =
        ∫ p, fderiv ℝ φ (t, γ_path p t) (1, V_path t p) ∂Q := by
    intro t ⟨ht0, ht1⟩
    have hterm1 : Integrable (fun p : Ω × E ↦ fderiv ℝ φ (t, γ_path p t) (1, p.2)) Q :=
      TauCeti.integrable_fderiv_apply hφ1 hφc
        (measurable_const.prodMk (hγt_meas t)).aestronglyMeasurable
        ((integrable_const 1).prodMk
          (Integrable.comp_snd (μ := P) (IsGaussian.integrable_id (μ := γ))))
    have htermW : Integrable (fun p : Ω × E ↦
        fderiv ℝ φ (t, γ_path p t) (0, -(Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2))) Q := by
      have hT_op : Integrable (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T ω)‖) P := by
        have hm : AEStronglyMeasurable (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T ω)‖) P :=
          (continuous_norm.comp Matrix.continuous_toEuclideanCLM |>.measurable.comp
            hTm).aestronglyMeasurable
        refine hTnorm.mono' hm (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_toEuclideanCLM_le_frobenius (T ω)
      have harg : AEStronglyMeasurable (fun p : Ω × E ↦ (t, γ_path p t)) Q :=
        (measurable_const.prodMk (hγt_meas t)).aestronglyMeasurable
      have hvec : AEStronglyMeasurable
          (fun p : Ω × E ↦ ((0 : ℝ), -(Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2))) Q := by
        have hcont : Continuous (fun q : (E →L[ℝ] E) × E ↦ -(q.1 q.2)) :=
          (continuous_fst.clm_apply continuous_snd).neg
        have hTmap : Measurable (fun p : Ω × E ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1)) :=
          Matrix.continuous_toEuclideanCLM.measurable.comp (hTm.comp measurable_fst)
        exact aestronglyMeasurable_const.prodMk
          (hcont.measurable.comp (hTmap.prodMk measurable_snd)).aestronglyMeasurable
      refine ((hT_op.mul_prod (IsGaussian.integrable_id (μ := γ)).norm).const_mul Cφ).mono'
        (aesm_clm_apply (hDφ.comp_aestronglyMeasurable harg) hvec) (.of_forall fun p ↦ ?_)
      calc
        ‖fderiv ℝ φ (t, γ_path p t) (0, -(Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2))‖
          ≤ ‖fderiv ℝ φ (t, γ_path p t)‖ *
              ‖((0 : ℝ), -(Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2))‖ :=
            (fderiv ℝ φ _).le_opNorm _
        _ ≤ Cφ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1)‖ * ‖p.2‖) := by
            rw [Prod.norm_def, norm_zero, norm_neg, max_eq_right (norm_nonneg _)]
            exact mul_le_mul (hCφ _) ((Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1)).le_opNorm p.2)
              (norm_nonneg _) hCφ0
    have htermV : Integrable (fun p : Ω × E ↦
        fderiv ℝ φ (t, γ_path p t) (0, -(t / Real.sqrt (1 - t ^ 2)) • X p.1)) Q :=
      TauCeti.integrable_fderiv_apply hφ1 hφc
        (measurable_const.prodMk (hγt_meas t)).aestronglyMeasurable
        ((integrable_zero _ ℝ Q).prodMk
          (((hX1.comp_fst (ν := γ)).smul (-(t / Real.sqrt (1 - t ^ 2)))).congr
            (.of_forall fun _ ↦ rfl)))
    have hsplitW : (fun p : Ω × E ↦
          fderiv ℝ φ (t, γ_path p t) (1, Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T p.1) p.2)) =
        fun p ↦ fderiv ℝ φ (t, γ_path p t) (1, p.2) +
          fderiv ℝ φ (t, γ_path p t) (0, -(Matrix.toEuclideanCLM (𝕜 := ℝ) (T p.1) p.2)) := by
      funext p; rw [← map_add, Prod.mk_add_mk, add_zero]; congr 2; simp [sub_eq_add_neg]
    have hsplitV : (fun p : Ω × E ↦ fderiv ℝ φ (t, γ_path p t) (1, V_path t p)) =
        fun p ↦ fderiv ℝ φ (t, γ_path p t) (1, p.2) +
          fderiv ℝ φ (t, γ_path p t) (0, -(t / Real.sqrt (1 - t ^ 2)) • X p.1) := by
      funext p; rw [← map_add, Prod.mk_add_mk, add_zero]; congr 2; simp [V_path, add_comm]
    rw [hsplitW, hsplitV, integral_add hterm1 htermW, integral_add hterm1 htermV]
    congr 1
    exact integral_fderiv_neg_mulVec_eq_stein_slice hTm hX1 hTnorm hStein hφ hφc ht0 ht1
  have hFV_int : Integrable (fun q : ℝ × (Ω × E) ↦
      fderiv ℝ φ (q.1, γ_path q.2 q.1) (1, V_path q.1 q.2)) ν_time := by
    have hK_sub : Prod.fst '' tsupport φ ⊆ Ioo (0 : ℝ) 1 := by
      rintro t ⟨⟨t', x'⟩, hmem, rfl⟩; exact (hφs hmem).1
    have hK_comp : IsCompact (Prod.fst '' tsupport φ) := hφc.isCompact.image continuous_fst
    have hcont_r : ContinuousOn (fun t : ℝ ↦ t / Real.sqrt (1 - t ^ 2)) (Ioo (0 : ℝ) 1) :=
      continuousOn_id.div
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
        fun t ⟨ht0, ht1⟩ ↦ (Real.sqrt_pos.mpr (by nlinarith)).ne'
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧
        ∀ t ∈ Prod.fst '' tsupport φ, |t / Real.sqrt (1 - t ^ 2)| ≤ R := by
      by_cases hne : (Prod.fst '' tsupport φ).Nonempty
      · obtain ⟨t₀, _, ht₀⟩ := hK_comp.exists_isMaxOn hne
          ((continuous_abs.comp_continuousOn hcont_r).mono hK_sub)
        exact ⟨|t₀ / Real.sqrt (1 - t₀ ^ 2)|, abs_nonneg _, fun t ht ↦ ht₀ ht⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, fun t ht ↦ by simp [hne] at ht⟩
    have hG_meas : Measurable (fun q : ℝ × (Ω × E) ↦ (q.1, γ_path q.2 q.1)) := by
      have hc : Measurable (fun q : ℝ × (Ω × E) ↦ Real.sqrt (1 - q.1 ^ 2)) :=
        (Real.continuous_sqrt.comp ((continuous_const (y := (1 : ℝ))).sub
          (continuous_pow 2))).measurable.comp measurable_fst
      have h1 : Measurable (fun q : ℝ × (Ω × E) ↦ Real.sqrt (1 - q.1 ^ 2) • X q.2.1) :=
        hc.smul (hXm.comp (measurable_fst.comp measurable_snd))
      have h2 : Measurable (fun q : ℝ × (Ω × E) ↦ q.1 • q.2.2) :=
        measurable_fst.smul (measurable_snd.comp measurable_snd)
      exact measurable_fst.prodMk (h1.add h2)
    have hV_meas : Measurable (fun q : ℝ × (Ω × E) ↦ V_path q.1 q.2) := by
      have hr : Measurable (fun q : ℝ × (Ω × E) ↦ -(q.1 / Real.sqrt (1 - q.1 ^ 2))) :=
        ((measurable_id.div ((Real.continuous_sqrt.comp
          ((continuous_const (y := (1 : ℝ))).sub (continuous_pow 2))).measurable)).neg).comp
          measurable_fst
      have h1 : Measurable (fun q : ℝ × (Ω × E) ↦ -(q.1 / Real.sqrt (1 - q.1 ^ 2)) • X q.2.1) :=
        hr.smul (hXm.comp (measurable_fst.comp measurable_snd))
      exact h1.add (measurable_snd.comp measurable_snd)
    have hm : AEStronglyMeasurable
        (fun q : ℝ × (Ω × E) ↦ fderiv ℝ φ (q.1, γ_path q.2 q.1) (1, V_path q.1 q.2)) ν_time :=
      aesm_clm_apply (hDφ.comp_aestronglyMeasurable hG_meas.aestronglyMeasurable)
        (aestronglyMeasurable_const.prodMk hV_meas.aestronglyMeasurable)
    have hdom : Integrable (fun q : ℝ × (Ω × E) ↦
        Cφ * (1 + R * ‖X q.2.1‖ + ‖q.2.2‖)) ν_time :=
      (((integrable_const 1).add
        (((hX1.norm.comp_fst (ν := γ)).comp_snd (μ := volume.restrict (Ioo (0 : ℝ) 1))).const_mul R)
        ).add ((((IsGaussian.integrable_id (μ := γ)).norm).comp_snd (μ := P)).comp_snd
          (μ := volume.restrict (Ioo (0 : ℝ) 1)))).const_mul Cφ
    refine hdom.mono' hm (.of_forall fun q ↦ ?_)
    by_cases hmem : q.1 ∈ Prod.fst '' tsupport φ
    · calc
        ‖fderiv ℝ φ (q.1, γ_path q.2 q.1) (1, V_path q.1 q.2)‖
          ≤ ‖fderiv ℝ φ (q.1, γ_path q.2 q.1)‖ * ‖((1 : ℝ), V_path q.1 q.2)‖ :=
            (fderiv ℝ φ _).le_opNorm _
        _ ≤ Cφ * (1 + R * ‖X q.2.1‖ + ‖q.2.2‖) := by
            refine mul_le_mul (hCφ _) ?_ (norm_nonneg _) hCφ0
            rw [Prod.norm_def, norm_one]
            refine max_le
              (by linarith [mul_nonneg hR.1 (norm_nonneg (X q.2.1)), norm_nonneg q.2.2]) ?_
            calc
              ‖V_path q.1 q.2‖
                ≤ ‖-(q.1 / Real.sqrt (1 - q.1 ^ 2)) • X q.2.1‖ + ‖q.2.2‖ := norm_add_le _ _
              _ = |q.1 / Real.sqrt (1 - q.1 ^ 2)| * ‖X q.2.1‖ + ‖q.2.2‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_neg]
              _ ≤ R * ‖X q.2.1‖ + ‖q.2.2‖ := by gcongr; exact hR.2 q.1 hmem
              _ ≤ 1 + R * ‖X q.2.1‖ + ‖q.2.2‖ := by linarith
    · rw [fderiv_of_notMem_tsupport ℝ fun hx ↦ hmem ⟨_, hx, rfl⟩,
        zero_apply, norm_zero]
      exact mul_nonneg hCφ0
        (by linarith [mul_nonneg hR.1 (norm_nonneg (X q.2.1)), norm_nonneg q.2.2])
  calc
    ∫ t in Ioo (0 : ℝ) 1, ∫ p, fderiv ℝ φ (t, γ_path p t)
        (1, Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T p.1) p.2) ∂Q
      = ∫ t in Ioo (0 : ℝ) 1, ∫ p, fderiv ℝ φ (t, γ_path p t) (1, V_path t p) ∂Q :=
          setIntegral_congr_fun measurableSet_Ioo hslice_eq
    _ = ∫ p, (∫ t in Ioo (0 : ℝ) 1, fderiv ℝ φ (t, γ_path p t) (1, V_path t p)) ∂Q :=
          (integral_prod _ hFV_int).symm.trans (integral_prod_symm _ hFV_int)
    _ = 0 := integral_eq_zero_of_ae (.of_forall fun p ↦
          integral_fderiv_interp_eq_zero hφ1 hφc hφs (X p.1) p.2)

private lemma continuous_interp_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x g : E) :
    Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) • x + t • g) := by
  have h1 : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact (h1.smul continuous_const).add (continuous_id.smul continuous_const)

private lemma measurable_toEuclideanCLM_apply {α : Type*} [MeasurableSpace α]
    {A : α → Matrix ι ι ℝ} {v : α → EuclideanSpace ℝ ι}
    (hAm : Measurable A) (hvm : Measurable v) :
    Measurable (fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A a) (v a)) := by
  have heq : (fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A a) (v a)) =
      WithLp.toLp 2 ∘ fun a i ↦ ∑ j : ι, A a i j * (v a).ofLp j := by
    funext a; ext i; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact Finset.measurable_sum _ fun j _ ↦
    (measurable_matrix_entry hAm i j).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hvm)

private lemma measurable_one_sub_matrix {α ι' : Type*} [MeasurableSpace α] [DecidableEq ι']
    {T : α → Matrix ι' ι' ℝ} (hTm : Measurable T) :
    Measurable (fun a ↦ (1 : Matrix ι' ι' ℝ) - T a) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_const.sub ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hTm))

private lemma lintegral_interp_W_sq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Matrix ι ι ℝ} (hTm : Measurable T)
    (hT2 : Integrable (fun ω ↦ ‖T ω - 1‖ ^ 2) P) :
    ∫⁻ q : ℝ × (Ω × EuclideanSpace ℝ ι),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T q.2.1) q.2.2‖ₑ ^ (2 : ℝ)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
          (P.prod (stdGaussian (EuclideanSpace ℝ ι)))) =
      ENNReal.ofReal (∫ ω, ‖T ω - 1‖ ^ 2 ∂P) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let Q := P.prod γ
  have hW_meas : Measurable
      (fun q : ℝ × (Ω × EuclideanSpace ℝ ι) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T q.2.1) q.2.2) :=
    measurable_toEuclideanCLM_apply
      (measurable_one_sub_matrix (hTm.comp (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)
  have hprod_Q :
      ∫⁻ p : Ω × EuclideanSpace ℝ ι,
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T p.1) p.2‖ₑ ^ (2 : ℝ) ∂Q =
        ENNReal.ofReal (∫ ω, ‖T ω - 1‖ ^ 2 ∂P) := by
    have hm_enorm : Measurable fun p : Ω × EuclideanSpace ℝ ι ↦
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T p.1) p.2‖ₑ ^ (2 : ℝ) :=
      (measurable_toEuclideanCLM_apply (measurable_one_sub_matrix (hTm.comp measurable_fst))
        measurable_snd).eNorm.pow_const (2 : ℝ)
    rw [lintegral_prod _ hm_enorm.aemeasurable]
    have hslice (ω : Ω) :
        ∫⁻ g, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T ω) g‖ₑ ^ (2 : ℝ) ∂γ =
          ENNReal.ofReal (‖T ω - 1‖ ^ 2) := by
      have hint_g : Integrable
          (fun g : EuclideanSpace ℝ ι ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T ω) g‖ ^ 2) γ := by
        have h2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 γ :=
          IsGaussian.memLp_two_id
        simpa [Function.comp_def] using
          ((h2.continuousLinearMap_comp
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T ω))).norm).integrable_sq
      have heq : (fun g : EuclideanSpace ℝ ι ↦
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T ω) g‖ₑ ^ (2 : ℝ)) =
          fun g ↦ ENNReal.ofReal (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T ω) g‖ ^ 2) :=
        funext fun g ↦ by
          rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ sq_nonneg _),
        integral_norm_sq_toEuclideanCLM_stdGaussian, ← neg_sub, norm_neg]
    simp_rw [hslice]
    exact (ofReal_integral_eq_lintegral_ofReal hT2 (.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [lintegral_prod _ (hW_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
  change ∫⁻ _t in Ioo (0 : ℝ) 1,
      ∫⁻ p : Ω × EuclideanSpace ℝ ι,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T p.1) p.2‖ₑ ^ (2 : ℝ) ∂Q = _
  simp_rw [hprod_Q]
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

private lemma lintegral_condExp_rpow_map_le
    {α E : Type*} [MeasurableSpace α] {Q : Measure α} [SFinite Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {γ_path : ℝ → α → E} (hγm : Measurable (uncurry γ_path))
    {W : ℝ × α → E} {u : ℝ × E → E}
    (hu : StronglyMeasurable u)
    (hcu : ((volume.restrict (Ioo (0 : ℝ) 1)).prod Q)[W |
        MeasurableSpace.comap (fun q : ℝ × α ↦ (q.1, γ_path q.1 q.2)) inferInstance] =
      u ∘ fun q : ℝ × α ↦ (q.1, γ_path q.1 q.2))
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y, ‖u (t, y)‖ₑ ^ p ∂Q.map (γ_path t) ≤
      ∫⁻ q, ‖W q‖ₑ ^ p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod Q) := by
  let ν_time := (volume.restrict (Ioo (0 : ℝ) 1)).prod Q
  let G : ℝ × α → ℝ × E := fun q ↦ (q.1, γ_path q.1 q.2)
  have hG_meas : Measurable G := measurable_fst.prodMk hγm
  have hγt_meas (t : ℝ) : Measurable (γ_path t) :=
    hγm.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hj := TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (μ := ν_time)
    (m := MeasurableSpace.comap G inferInstance) W hp
  rw [hcu] at hj
  have hmap (t : ℝ) : ∫⁻ y, ‖u (t, y)‖ₑ ^ p ∂Q.map (γ_path t) =
      ∫⁻ x, ‖u (t, γ_path t x)‖ₑ ^ p ∂Q :=
    lintegral_map ((hu.measurable.comp measurable_prodMk_left).eNorm.pow_const _) (hγt_meas t)
  simp_rw [hmap]
  rwa [lintegral_prod _ ((hu.measurable.comp hG_meas).eNorm.pow_const _).aemeasurable] at hj

private lemma integrable_of_lintegral_enorm_sq_lt_top
    {β E : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {W : β → E} (hWm : Measurable W) (hW2 : ∫⁻ q, ‖W q‖ₑ ^ (2 : ℝ) ∂ν < ∞) :
    Integrable W ν := by
  refine ⟨hWm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ q, ‖W q‖ₑ ≤ ‖W q‖ₑ ^ (2 : ℝ) + 1 := fun q ↦ by
    by_cases h1 : ‖W q‖ₑ ≤ 1
    · exact h1.trans le_add_self
    · push Not at h1
      have hsq : ‖W q‖ₑ ≤ ‖W q‖ₑ ^ (2 : ℝ) := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_le h1.le (one_le_two : (1 : ℝ) ≤ 2)
      exact hsq.trans le_self_add
  calc
    ∫⁻ q, ‖W q‖ₑ ∂ν ≤ ∫⁻ q, (‖W q‖ₑ ^ (2 : ℝ) + 1) ∂ν := lintegral_mono hle
    _ = ∫⁻ q, ‖W q‖ₑ ^ (2 : ℝ) ∂ν + ν univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hW2, measure_lt_top _ _⟩

private lemma measurable_interp_path
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {X : α → E} (hXm : Measurable X) :
    Measurable (uncurry fun (t : ℝ) (p : α × E) ↦ Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2) := by
  have hcont : Continuous fun z : ℝ × (E × E) ↦
      Real.sqrt (1 - z.1 ^ 2) • z.2.1 + z.1 • z.2.2 := by
    have hsqrt : Continuous fun z : ℝ × (E × E) ↦ Real.sqrt (1 - z.1 ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
    exact (hsqrt.smul (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))
  have harg : Measurable fun q : ℝ × (α × E) ↦ (q.1, (X q.2.1, q.2.2)) :=
    measurable_fst.prodMk
      ((hXm.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  exact hcont.measurable.comp harg

private lemma integral_fderiv_condExp_eq
    {β E : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : β → ℝ × E} (hGm : Measurable G)
    {W : β → E} (hW : Integrable W ν)
    {u : ℝ × E → E}
    (hcu : ν[W | MeasurableSpace.comap G inferInstance] = u ∘ G)
    {φ : ℝ × E → ℝ} (hφ1 : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ q, fderiv ℝ φ (G q) (1, u (G q)) ∂ν = ∫ q, fderiv ℝ φ (G q) (1, W q) ∂ν := by
  have hm_le : MeasurableSpace.comap G inferInstance ≤ (inferInstance : MeasurableSpace β) :=
    hGm.comap_le
  have hcint : Integrable (fun q ↦ u (G q)) ν :=
    integrable_condExp.congr (.of_forall (congr_fun hcu))
  have hDφ := hφ1.continuous_fderiv one_ne_zero
  obtain ⟨Cφ, hCφ⟩ := hDφ.bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  let L : β → E →L[ℝ] ℝ :=
    fun q ↦ (fderiv ℝ φ (G q)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hLC (q : β) : ‖L q‖ ≤ Cφ :=
    ContinuousLinearMap.opNorm_le_bound _ hCφ0 fun w ↦
      (fderiv ℝ φ (G q)).le_of_opNorm_le_of_le (hCφ _) (by simp [Prod.norm_def])
  have hL : StronglyMeasurable[MeasurableSpace.comap G inferInstance] L :=
    (hDφ.clm_comp continuous_const).stronglyMeasurable.comp_measurable (comap_measurable G)
  have hL_apply (q : β) (w : E) : L q w = fderiv ℝ φ (G q) (0, w) := by
    simp [L]
  have hsplit {Y : β → E} (hY : Integrable Y ν) :
      ∫ q, fderiv ℝ φ (G q) (1, Y q) ∂ν =
        ∫ q, fderiv ℝ φ (G q) (1, 0) ∂ν + ∫ q, L q (Y q) ∂ν := by
    have hA : Integrable (fun q ↦ fderiv ℝ φ (G q) (1, 0)) ν :=
      TauCeti.integrable_fderiv_apply hφ1 hφc hGm.aestronglyMeasurable
        ((integrable_const 1).prodMk (integrable_zero _ E ν))
    have hLY : Integrable (fun q ↦ L q (Y q)) ν := by
      refine ((TauCeti.integrable_fderiv_apply hφ1 hφc hGm.aestronglyMeasurable
        ((integrable_const 1).prodMk hY)).sub hA).congr (.of_forall fun q ↦ ?_)
      simp only [Pi.sub_apply, hL_apply, ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
    rw [← integral_add hA hLY]
    congr 1 with q; rw [hL_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit hcint, hsplit hW]; congr 1
  have hpull := condExp_stronglyMeasurable_bilin_of_bound
    (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) hm_le hL hW Cφ (.of_forall hLC)
  simp only [ContinuousLinearMap.id_apply, hcu, Function.comp_apply] at hpull
  rw [← integral_condExp hm_le (f := fun q ↦ L q (W q))]
  exact (integral_congr_ae hpull).symm

private lemma exists_isContinuityEquation_interp
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ}
    (hXm : Measurable X) (hTm : Measurable T) (hX1 : Integrable X P)
    (hT2 : Integrable (fun ω ↦ ‖T ω - 1‖ ^ 2) P) (hStein : HasSteinKernel P X T) :
    ∃ u : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      TauCeti.IsContinuityEquation
        (fun t ↦ (P.prod (stdGaussian (EuclideanSpace ℝ ι))).map
          (fun p ↦ Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2))
        (fun t y ↦ u (t, y)) 0 1 ∧
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y, ‖u (t, y)‖ₑ ^ (2 : ℝ)
          ∂(P.prod (stdGaussian (EuclideanSpace ℝ ι))).map
            (fun p ↦ Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2) ≤
        ENNReal.ofReal (∫ ω, ‖T ω - 1‖ ^ 2 ∂P) := by
  let Q := P.prod (stdGaussian (EuclideanSpace ℝ ι))
  have : IsProbabilityMeasure Q := inferInstance
  let γ_path : ℝ → (Ω × EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
    fun t p ↦ Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2
  have hTnorm : Integrable (fun ω ↦ ‖T ω‖) P := integrable_frobenius_norm_of_sub_sq 1 hTm hT2
  have hγ_meas : Measurable (uncurry γ_path) := measurable_interp_path hXm
  have hγt_meas (t : ℝ) : Measurable (γ_path t) :=
    ((continuous_const_smul (Real.sqrt (1 - t ^ 2))).measurable.comp
      (hXm.comp measurable_fst)).add
      ((continuous_const_smul t).measurable.comp measurable_snd)
  let ν_time : Measure (ℝ × (Ω × EuclideanSpace ℝ ι)) := (volume.restrict (Ioo (0 : ℝ) 1)).prod Q
  have hν_fin : IsFiniteMeasure ν_time := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    infer_instance
  let G : ℝ × (Ω × EuclideanSpace ℝ ι) → ℝ × EuclideanSpace ℝ ι := fun q ↦ (q.1, γ_path q.1 q.2)
  have hG_meas : Measurable G := measurable_fst.prodMk hγ_meas
  let W : ℝ × (Ω × EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
    fun q ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - T q.2.1) q.2.2
  have hW_meas : Measurable W :=
    measurable_toEuclideanCLM_apply
      (measurable_one_sub_matrix (hTm.comp (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)
  have hW_sq_lintegral :
      ∫⁻ q, ‖W q‖ₑ ^ (2 : ℝ) ∂ν_time = ENNReal.ofReal (∫ ω, ‖T ω - 1‖ ^ 2 ∂P) :=
    lintegral_interp_W_sq hTm hT2
  have hW_int : Integrable W ν_time :=
    integrable_of_lintegral_enorm_sq_lt_top hW_meas
      (hW_sq_lintegral.symm ▸ ENNReal.ofReal_lt_top)
  obtain ⟨u, hu, hcu⟩ := (stronglyMeasurable_condExp (μ := ν_time) (f := W)
    (m := MeasurableSpace.comap G inferInstance)).exists_eq_measurable_comp
  refine ⟨u, ?_,
    (lintegral_condExp_rpow_map_le (Q := Q) (γ_path := γ_path) (W := W)
      hγ_meas hu hcu one_le_two).trans_eq hW_sq_lintegral⟩
  refine ⟨TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hγ_meas,
    hu.measurable, ?_, ?_, fun φ hφ hφc hφs ↦ ?_⟩
  · have huniv (t : ℝ) : Q.map (γ_path t) univ = 1 := measure_univ
    change ∫⁻ t in Ioo (0 : ℝ) 1, Q.map (γ_path t) univ ∂volume < ⊤
    simp_rw [huniv]
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
    exact ENNReal.one_lt_top
  · have h1 := lintegral_condExp_rpow_map_le (Q := Q) (γ_path := γ_path) (W := W)
      hγ_meas hu hcu (p := 1) le_rfl
    simp only [ENNReal.rpow_one] at h1
    exact h1.trans_lt (by simpa [hasFiniteIntegral_iff_eNorm] using hW_int.2)
  · have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hF : Measurable fun q : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ φ q (1, u q) :=
      (TauCeti.measurable_fderiv_apply ℝ φ).comp
        (measurable_id.prodMk (measurable_const.prodMk hu.measurable))
    have hpush (t : ℝ) : ∫ y, fderiv ℝ φ (t, y) (1, u (t, y)) ∂Q.map (γ_path t) =
        ∫ x, fderiv ℝ φ (t, γ_path t x) (1, u (t, γ_path t x)) ∂Q :=
      integral_map (hγt_meas t).aemeasurable (hF.comp measurable_prodMk_left).aestronglyMeasurable
    change ∫ t in Ioo (0 : ℝ) 1, ∫ y, fderiv ℝ φ (t, y) (1, u (t, y)) ∂Q.map (γ_path t) = 0
    simp_rw [hpush]
    have hcint : Integrable (fun q ↦ u (G q)) ν_time :=
      integrable_condExp.congr (.of_forall (congr_fun hcu))
    have hFu_int : Integrable (fun q ↦ fderiv ℝ φ (G q) (1, u (G q))) ν_time :=
      TauCeti.integrable_fderiv_apply hφ1 hφc hG_meas.aestronglyMeasurable
        ((integrable_const 1).prodMk hcint)
    have hFW_int : Integrable (fun q ↦ fderiv ℝ φ (G q) (1, W q)) ν_time :=
      TauCeti.integrable_fderiv_apply hφ1 hφc hG_meas.aestronglyMeasurable
        ((integrable_const 1).prodMk hW_int)
    calc
      ∫ t in Ioo (0 : ℝ) 1, ∫ p, fderiv ℝ φ (t, γ_path t p) (1, u (t, γ_path t p)) ∂Q
        = ∫ q, fderiv ℝ φ (G q) (1, u (G q)) ∂ν_time := (integral_prod _ hFu_int).symm
      _ = ∫ q, fderiv ℝ φ (G q) (1, W q) ∂ν_time :=
          integral_fderiv_condExp_eq (ν := ν_time) (G := G) (W := W) (u := u)
            hG_meas hW_int hcu hφ1 hφc
      _ = ∫ t in Ioo (0 : ℝ) 1, ∫ p, fderiv ℝ φ (t, γ_path t p) (1, W (t, p)) ∂Q :=
          integral_prod _ hFW_int
      _ = 0 := integral_fderiv_interp_W_eq_zero hXm hTm hX1 hTnorm hStein hφ hφc hφs

/-- **Isotropic Ledoux--Nourdin--Peccati Dynamical Transport--Stein Inequality**
(M. Ledoux, I. Nourdin, and G. Peccati, *Geom. Funct. Anal.* **25** (2015), no. 1, 256–306):
if $T$ is a Stein kernel for $X$ under a probability measure $P$, then the squared $2$-Wasserstein
distance from $X_\# P$ to $\mathcal{N}(0, I_\iota)$ is bounded by the expected squared Frobenius
discrepancy $\int \|T(\omega) - I_\iota\|_{\mathrm{HS}}^2 \,\mathrm{d}P(\omega)$. -/
theorem wassersteinEDist_two_sq_stdGaussian_le_of_hasSteinKernel
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ}
    (hXm : Measurable X) (hTm : Measurable T)
    (hX1 : Integrable X P)
    (hT2 : Integrable (fun ω ↦ ‖T ω - 1‖ ^ 2) P)
    (hStein : HasSteinKernel P X T) :
    TauCeti.wassersteinEDist 2 (P.map X) (stdGaussian (EuclideanSpace ℝ ι)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (∫ ω, ‖T ω - 1‖ ^ 2 ∂P) := by
  let γ : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
  let Q : Measure (Ω × EuclideanSpace ℝ ι) := P.prod γ
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let γ_path : (Ω × EuclideanSpace ℝ ι) → ℝ → EuclideanSpace ℝ ι :=
    fun p t ↦ Real.sqrt (1 - t ^ 2) • X p.1 + t • p.2
  have hγt_meas (t : ℝ) : Measurable (γ_path · t) := by
    have h1 : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦ Real.sqrt (1 - t ^ 2) • X p.1) := by
      fun_prop
    have h2 : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦ t • p.2) := by fun_prop
    exact h1.add h2
  obtain ⟨u, hce, haction⟩ := exists_isContinuityEquation_interp hXm hTm hX1 hT2 hStein
  let ν_prob : ℝ → ProbabilityMeasure (EuclideanSpace ℝ ι) := fun t ↦
    ⟨Q.map (γ_path · t), inferInstance⟩
  have hν_cont_prob : ContinuousOn ν_prob (Icc (0 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro f
    have hmap_f (t : ℝ) :
        ∫ y, f y ∂(ν_prob t : Measure (EuclideanSpace ℝ ι)) = ∫ p, f (γ_path p t) ∂Q :=
      integral_map (hγt_meas t).aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [hmap_f]
    refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
      (fun t ↦ (f.continuous.measurable.comp (hγt_meas t)).aestronglyMeasurable)
      (fun t ↦ .of_forall fun p ↦ f.norm_coe_le_norm _)
      (integrable_const ‖f‖) (.of_forall fun p ↦ f.continuous.comp (continuous_interp_path _ _))
  let ν_fin : ℝ → FiniteMeasure (EuclideanSpace ℝ ι) := fun t ↦ (ν_prob t).toFiniteMeasure
  have hν_cont : ContinuousOn ν_fin (Icc (0 : ℝ) 1) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn hν_cont_prob
  have : IsProbabilityMeasure (ν_fin 0 : Measure (EuclideanSpace ℝ ι)) := (ν_prob 0).prop
  have : IsProbabilityMeasure (ν_fin 1 : Measure (EuclideanSpace ℝ ι)) := (ν_prob 1).prop
  have hbb := hce.wassersteinEDist_rpow_le (ν := ν_fin) hν_cont zero_le_one (p := 2)
    one_le_two ENNReal.ofNat_ne_top
  have h0 : (ν_fin 0 : Measure (EuclideanSpace ℝ ι)) = P.map X := by
    change Q.map (γ_path · 0) = P.map X
    have hfun : (γ_path · (0 : ℝ)) = X ∘ Prod.fst := funext fun p ↦ by simp [γ_path]
    rw [hfun, ← Measure.map_map hXm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h1 : (ν_fin 1 : Measure (EuclideanSpace ℝ ι)) = γ := by
    change Q.map (γ_path · 1) = γ
    have hfun : (γ_path · (1 : ℝ)) = Prod.snd := funext fun p ↦ by simp [γ_path]
    rw [hfun, Measure.map_snd_prod, measure_univ, one_smul]
  rw [h0, h1, ENNReal.toReal_ofNat] at hbb
  simp only [sub_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hbb
  exact hbb.trans haction

end IsotropicTransportStein

end PaperLib.Probability
