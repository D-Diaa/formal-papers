module

public import PaperLib.Probability.GaussianDiscrepancy.IsoperimetricProfile
public import TauCeti.Probability.Distributions.Gaussian.Projection

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multivariate Bakry–Ledoux Functional Gaussian Isoperimetric Inequality

Building on the one-dimensional inequality in
`PaperLib.Probability.GaussianDiscrepancy.IsoperimetricProfile`, this module proves the
multivariate Bakry–Ledoux functional Gaussian isoperimetric inequality on `EuclideanSpace ℝ (Fin n)`
and on arbitrary finite-dimensional real inner product spaces $E$:

$$
  I\!\left(\int_E f(x)\,\mathrm{d}\gamma_E(x)\right)
    \le \int_E \sqrt{I(f(x))^2 + \|\nabla f(x)\|^2}\,\mathrm{d}\gamma_E(x).
$$

The proof inducts on dimension $n$ via the orthogonal coordinate splitting
$\mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^{n+1}$, combining the one-dimensional Bakry–Ledoux
inequality on the last coordinate with scalar Cauchy–Schwarz Minkowski subadditivity for
$\sqrt{A^2 + B^2}$, and transports the result along `(stdOrthonormalBasis ℝ E).repr`.

## Main declarations

- `ProbabilityTheory.gaussianIsoperimetricProfile_integral_euclideanSpace_le`: multivariate
  Bakry–Ledoux functional inequality on `EuclideanSpace ℝ (Fin n)`.
- `ProbabilityTheory.gaussianIsoperimetricProfile_integral_stdGaussian_le`: multivariate
  Bakry–Ledoux functional inequality on any finite-dimensional real inner product space $E$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section MultivariateBakryLedoux

/-- Scalar Cauchy–Schwarz Minkowski subadditivity for $\sqrt{A^2 + B^2}$ under any measure. -/
private lemma sqrt_sq_integral_add_sq_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A B : Ω → ℝ}
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω)
    (hAi : Integrable A μ) (hBi : Integrable B μ)
    (hABi : Integrable (fun ω ↦ √(A ω ^ 2 + B ω ^ 2)) μ) :
    √((∫ ω, A ω ∂μ) ^ 2 + (∫ ω, B ω ∂μ) ^ 2) ≤ ∫ ω, √(A ω ^ 2 + B ω ^ 2) ∂μ := by
  set U : ℝ := ∫ ω, A ω ∂μ
  set V : ℝ := ∫ ω, B ω ∂μ
  have hU0 : 0 ≤ U := integral_nonneg hA0
  have hV0 : 0 ≤ V := integral_nonneg hB0
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (U ^ 2 + V ^ 2)) with hR0 | hR_pos
  · rw [← hR0]
    exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  · set R : ℝ := √(U ^ 2 + V ^ 2)
    have hR2 : R ^ 2 = U ^ 2 + V ^ 2 := Real.sq_sqrt (by positivity)
    set c : ℝ := U / R
    set s : ℝ := V / R
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]; field_simp [hR_pos.ne']; linarith
    have hc0 : 0 ≤ c := div_nonneg hU0 hR_pos.le
    have hs0 : 0 ≤ s := div_nonneg hV0 hR_pos.le
    have hpt : ∀ ω, c * A ω + s * B ω ≤ √(A ω ^ 2 + B ω ^ 2) := fun ω ↦ by
      have hcomb_nn : 0 ≤ c * A ω + s * B ω :=
        add_nonneg (mul_nonneg hc0 (hA0 ω)) (mul_nonneg hs0 (hB0 ω))
      have hsq : (c * A ω + s * B ω) ^ 2 ≤ A ω ^ 2 + B ω ^ 2 := by
        calc (c * A ω + s * B ω) ^ 2
            = (c ^ 2 + s ^ 2) * (A ω ^ 2 + B ω ^ 2) - (c * B ω - s * A ω) ^ 2 := by ring
          _ = A ω ^ 2 + B ω ^ 2 - (c * B ω - s * A ω) ^ 2 := by rw [hcs, one_mul]
          _ ≤ A ω ^ 2 + B ω ^ 2 := sub_le_self _ (sq_nonneg _)
      exact (Real.sqrt_sq hcomb_nn).symm.trans_le (Real.sqrt_le_sqrt hsq)
    calc R = (U ^ 2 + V ^ 2) / R := by rw [← hR2, sq, mul_div_cancel_right₀ R hR_pos.ne']
      _ = c * U + s * V := by dsimp [c, s]; ring
      _ = ∫ ω, (c * A ω + s * B ω) ∂μ := by
            rw [integral_add (hAi.const_mul c) (hBi.const_mul s),
              integral_const_mul, integral_const_mul]
      _ ≤ ∫ ω, √(A ω ^ 2 + B ω ^ 2) ∂μ :=
            integral_mono ((hAi.const_mul c).add (hBi.const_mul s)) hABi hpt

/-- Polymorphic parametric differentiation under `gaussianReal 0 1` for bounded smooth maps. -/
private lemma hasFDerivAt_integral_gaussianReal_of_bdd {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : E → ℝ → W} {dG : E → ℝ → E →L[ℝ] W} {C₀ C₁ : ℝ}
    (hG_t : ∀ x, AEStronglyMeasurable (fun t ↦ G x t) (gaussianReal 0 1))
    (hGb : ∀ x t, ‖G x t‖ ≤ C₀)
    (hdG_t : ∀ x, AEStronglyMeasurable (fun t ↦ dG x t) (gaussianReal 0 1))
    (hdGb : ∀ x t, ‖dG x t‖ ≤ C₁)
    (hderiv : ∀ x t, HasFDerivAt (fun y ↦ G y t) (dG x t) x) (x : E) :
    HasFDerivAt (fun y ↦ ∫ t, G y t ∂gaussianReal 0 1)
      (∫ t, dG x t ∂gaussianReal 0 1) x :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := gaussianReal 0 1)
    (F := G) (F' := dG) (x₀ := x) (s := univ) (bound := fun _ ↦ C₁) univ_mem
    (.of_forall hG_t)
    (Integrable.of_bound (hG_t x) C₀ (.of_forall fun t ↦ hGb x t))
    (hdG_t x)
    (.of_forall fun t y _ ↦ hdGb y t)
    (integrable_const C₁)
    (.of_forall fun t y _ ↦ hderiv y t)

private def euclidSnoc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp t)

private def euclidSnocLeftCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.snoc x.ofLp 0)
      map_add' := fun x y ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c x ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }

private def euclidSnocRightCLM (n : ℕ) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ WithLp.toLp 2 (Fin.snoc (0 : Fin n → ℝ) t)
      map_add' := fun s t ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c t ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }

private lemma euclidSnoc_eq_add {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidSnoc x t = euclidSnocLeftCLM n x + euclidSnocRightCLM n t := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp [euclidSnoc, euclidSnocLeftCLM, euclidSnocRightCLM]

private lemma norm_euclidSnocLeftCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclidSnocLeftCLM n x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [euclidSnocLeftCLM]

private lemma norm_euclidSnocRightCLM_apply {n : ℕ} (t : ℝ) :
    ‖euclidSnocRightCLM n t‖ = |t| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [euclidSnocRightCLM, Real.sqrt_sq_eq_abs]

private lemma opNorm_euclidSnocLeftCLM_le (n : ℕ) : ‖euclidSnocLeftCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [norm_euclidSnocLeftCLM_apply, one_mul]

private lemma dual_norm_sq_euclidSnoc {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :
    ‖L.comp (euclidSnocLeftCLM n)‖ ^ 2 + (L (euclidSnocRightCLM n 1)) ^ 2 = ‖L‖ ^ 2 := by
  set v : EuclideanSpace ℝ (Fin (n + 1)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm L
  have hv_norm : ‖v‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ L
  have hv_apply : ∀ w, L w = ⟪v, w⟫ := fun w ↦ by
    simp [v]
  let v' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ v.ofLp i.castSucc)
  have hcomp_eq : L.comp (euclidSnocLeftCLM n) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v' := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hv_apply,
      PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [euclidSnocLeftCLM, v']
  have hright_eq : L (euclidSnocRightCLM n 1) = v.ofLp (Fin.last n) := by
    rw [hv_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [euclidSnocRightCLM]
  rw [hcomp_eq, LinearIsometryEquiv.norm_map, hright_eq, ← hv_norm,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [v', Real.norm_eq_abs, sq_abs]

private lemma map_euclidSnoc_stdGaussian (n : ℕ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)).map
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidSnoc p.1 p.2) =
      stdGaussian (EuclideanSpace ℝ (Fin (n + 1))) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidSnoc p.1 p.2) := by
    simp_rw [show ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      euclidSnoc p.1 p.2 = euclidSnocLeftCLM n p.1 + euclidSnocRightCLM n p.2
      from fun p ↦ euclidSnoc_eq_add p.1 p.2]
    exact ((euclidSnocLeftCLM n).continuous.comp continuous_fst).add
      ((euclidSnocRightCLM n).continuous.comp continuous_snd)
  apply Measure.ext_of_charFun
  funext t
  let t' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ t.ofLp i.castSucc)
  let tl : ℝ := t.ofLp (Fin.last n)
  have hinner : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      ⟪euclidSnoc p.1 p.2, t⟫ = ⟪p.1, t'⟫ + p.2 * tl := fun p ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [euclidSnoc, t', tl, mul_comm]
  have hnorm : ‖t‖ ^ 2 = ‖t'‖ ^ 2 + tl ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [t', tl, Real.norm_eq_abs, sq_abs]
  calc charFun (((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)).map
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidSnoc p.1 p.2)) t
      = ∫ p, Complex.exp (↑⟪euclidSnoc p.1 p.2, t⟫ * Complex.I)
          ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)) := by
          rw [charFun_apply, integral_map hcont.aemeasurable (by fun_prop)]
    _ = ∫ p, Complex.exp (↑⟪p.1, t'⟫ * Complex.I) * Complex.exp (↑tl * ↑p.2 * Complex.I)
          ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)) := by
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only
          rw [hinner p, mul_comm p.2 tl, Complex.ofReal_add, Complex.ofReal_mul, add_mul,
            Complex.exp_add]
    _ = (∫ x, Complex.exp (↑⟪x, t'⟫ * Complex.I) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) *
          (∫ s, Complex.exp (↑tl * ↑s * Complex.I) ∂gaussianReal 0 1) :=
          integral_prod_mul (fun x ↦ Complex.exp (↑⟪x, t'⟫ * Complex.I))
            (fun s : ℝ ↦ Complex.exp (↑tl * ↑s * Complex.I))
    _ = charFun (stdGaussian (EuclideanSpace ℝ (Fin n))) t' *
          charFun (gaussianReal 0 1) tl := by
          rw [← charFun_apply, ← charFun_apply_real]
    _ = charFun (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) t := by
          rw [charFun_stdGaussian, charFun_gaussianReal, charFun_stdGaussian]
          simp only [Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, ← Complex.exp_add]
          congr 1
          have hnormC : (‖t‖ : ℂ) ^ 2 = (‖t'‖ : ℂ) ^ 2 + (tl : ℂ) ^ 2 := by exact_mod_cast hnorm
          rw [hnormC]; ring

private lemma stdGaussian_euclidSnoc_integral {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∫ z, g z ∂stdGaussian (EuclideanSpace ℝ (Fin (n + 1))) =
      ∫ x, (∫ t, g (euclidSnoc x t) ∂gaussianReal 0 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidSnoc p.1 p.2) := by
    simp_rw [show ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      euclidSnoc p.1 p.2 = euclidSnocLeftCLM n p.1 + euclidSnocRightCLM n p.2
      from fun p ↦ euclidSnoc_eq_add p.1 p.2]
    exact ((euclidSnocLeftCLM n).continuous.comp continuous_fst).add
      ((euclidSnocRightCLM n).continuous.comp continuous_snd)
  have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidSnoc p.1 p.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) :=
    ⟨hcont.measurable, map_euclidSnoc_stdGaussian n⟩
  rw [← map_euclidSnoc_stdGaussian n,
    integral_map hcont.aemeasurable
      (by rw [map_euclidSnoc_stdGaussian n]; exact hg.aestronglyMeasurable)]
  exact integral_prod _ (hmp.integrable_comp_of_integrable hg)

private structure BoundedC3On {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (M₁ M₂ M₃ : ℝ) : Prop where
  cont : Continuous f
  exists_derivs :
    ∃ (df : E → E →L[ℝ] ℝ) (d2f : E → E →L[ℝ] E →L[ℝ] ℝ)
      (d3f : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ),
      Continuous df ∧ Continuous d2f ∧ Continuous d3f ∧
      (∀ x, HasFDerivAt f (df x) x) ∧
      (∀ x, HasFDerivAt df (d2f x) x) ∧
      (∀ x, HasFDerivAt d2f (d3f x) x) ∧
      (∀ x, ‖df x‖ ≤ M₁) ∧ (∀ x, ‖d2f x‖ ≤ M₂) ∧ (∀ x, ‖d3f x‖ ≤ M₃)

private lemma boundedC3On_slice_oneDim {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {M₁ M₂ M₃ : ℝ} (hf : BoundedC3On f M₁ M₂ M₃) (x : EuclideanSpace ℝ (Fin n)) :
    let g : ℝ → ℝ := fun t ↦ f (euclidSnoc x t)
    ContDiff ℝ 3 g ∧
      (∀ t, |deriv g t| ≤ M₁) ∧
      (∀ t, |deriv (deriv g) t| ≤ M₂) ∧
      (∀ t, |deriv (deriv (deriv g)) t| ≤ M₃) ∧
      (∀ t, deriv g t = fderiv ℝ f (euclidSnoc x t) (euclidSnocRightCLM n 1)) := by
  obtain ⟨df, d2f, d3f, _, _, hd3c, hdf, hd2f, hd3f, hb1, hb2, hb3⟩ := hf.exists_derivs
  let R := euclidSnocRightCLM n
  have hR_le : ‖R 1‖ ≤ 1 := by rw [norm_euclidSnocRightCLM_apply]; norm_num
  have hsnoc_d : ∀ t, HasDerivAt (fun s ↦ euclidSnoc x s) (R 1) t := fun t ↦ by
    have heq : (fun s ↦ euclidSnoc x s) = fun s ↦ euclidSnocLeftCLM n x + R s :=
      funext fun s ↦ euclidSnoc_eq_add x s
    rw [heq]
    simpa using (R.hasDerivAt (x := t)).const_add (euclidSnocLeftCLM n x)
  let g1 : ℝ → ℝ := fun t ↦ df (euclidSnoc x t) (R 1)
  let g2 : ℝ → ℝ := fun t ↦ d2f (euclidSnoc x t) (R 1) (R 1)
  let g3 : ℝ → ℝ := fun t ↦ d3f (euclidSnoc x t) (R 1) (R 1) (R 1)
  have hg1 : ∀ t, HasDerivAt (fun s ↦ f (euclidSnoc x s)) (g1 t) t := fun t ↦
    (hdf (euclidSnoc x t)).comp_hasDerivAt t (hsnoc_d t)
  have hg2 : ∀ t, HasDerivAt g1 (g2 t) t := fun t ↦ by
    have hd := (hd2f (euclidSnoc x t)).comp_hasDerivAt t (hsnoc_d t)
    exact (ContinuousLinearMap.apply ℝ ℝ (R 1)).hasFDerivAt.comp_hasDerivAt t hd
  have hg3 : ∀ t, HasDerivAt g2 (g3 t) t := fun t ↦ by
    have hd := (hd3f (euclidSnoc x t)).comp_hasDerivAt t (hsnoc_d t)
    have hd' := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (R 1))
      |>.hasFDerivAt.comp_hasDerivAt t hd
    exact (ContinuousLinearMap.apply ℝ ℝ (R 1)).hasFDerivAt.comp_hasDerivAt t hd'
  have hd_eq1 : deriv (fun s ↦ f (euclidSnoc x s)) = g1 := funext fun t ↦ (hg1 t).deriv
  have hd_eq2 : deriv g1 = g2 := funext fun t ↦ (hg2 t).deriv
  have hd_eq3 : deriv g2 = g3 := funext fun t ↦ (hg3 t).deriv
  have hg3_cont : Continuous g3 := by
    have hsc : Continuous fun t : ℝ ↦ euclidSnoc x t :=
      Differentiable.continuous fun t ↦ (hsnoc_d t).differentiableAt
    dsimp [g3]; fun_prop
  have hcd3 : ContDiff ℝ 3 (fun s ↦ f (euclidSnoc x s)) := by
    have hc1 : ContDiff ℝ 1 g2 := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hg3 t).differentiableAt, by rwa [hd_eq3]⟩
    have hc2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) g1 :=
      (contDiff_succ_iff_deriv (n := 1)).mpr
        ⟨fun t ↦ (hg2 t).differentiableAt, by simp, by rwa [hd_eq2]⟩
    have hc3' : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ f (euclidSnoc x s)) :=
      (contDiff_succ_iff_deriv (n := 2)).mpr
        ⟨fun t ↦ (hg1 t).differentiableAt, by simp, by rw [hd_eq1]; simpa using hc2⟩
    simpa using hc3'
  refine ⟨hcd3, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hd_eq1]; dsimp [g1]; rw [← Real.norm_eq_abs]
    calc ‖df (euclidSnoc x t) (R 1)‖ ≤ ‖df (euclidSnoc x t)‖ * ‖R 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * 1 := mul_le_mul (hb1 _) hR_le (norm_nonneg _) ((norm_nonneg _).trans (hb1 0))
      _ = M₁ := mul_one M₁
  · rw [hd_eq1, hd_eq2]; dsimp [g2]; rw [← Real.norm_eq_abs]
    calc ‖d2f (euclidSnoc x t) (R 1) (R 1)‖
        ≤ ‖d2f (euclidSnoc x t) (R 1)‖ * ‖R 1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖d2f (euclidSnoc x t)‖ * ‖R 1‖) * 1 :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _) hR_le (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (M₂ * 1) * 1 := by gcongr; exacts [((norm_nonneg _).trans (hb2 0)), hb2 _]
      _ = M₂ := by ring
  · rw [hd_eq1, hd_eq2, hd_eq3]; dsimp [g3]; rw [← Real.norm_eq_abs]
    calc ‖d3f (euclidSnoc x t) (R 1) (R 1) (R 1)‖
        ≤ ‖d3f (euclidSnoc x t) (R 1) (R 1)‖ * ‖R 1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖d3f (euclidSnoc x t) (R 1)‖ * ‖R 1‖) * 1 :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _) hR_le (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ((‖d3f (euclidSnoc x t)‖ * ‖R 1‖) * 1) * 1 := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((M₃ * 1) * 1) * 1 := by gcongr; exacts [((norm_nonneg _).trans (hb3 0)), hb3 _]
      _ = M₃ := by ring
  · rw [hd_eq1, (hdf (euclidSnoc x t)).fderiv]

private lemma boundedC3On_marginal {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {M₀ M₁ M₂ M₃ : ℝ} (hM₀ : ∀ z, |f z| ≤ M₀) (hf : BoundedC3On f M₁ M₂ M₃) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ t, f (euclidSnoc x t) ∂gaussianReal 0 1
    BoundedC3On F M₁ M₂ M₃ ∧
      ∀ x, fderiv ℝ F x =
        ∫ t, (fderiv ℝ f (euclidSnoc x t)).comp (euclidSnocLeftCLM n) ∂gaussianReal 0 1 := by
  obtain ⟨df, d2f, d3f, hdfc, hd2fc, hd3fc, hdf, hd2f, hd3f, hb1, hb2, hb3⟩ := hf.exists_derivs
  let L := euclidSnocLeftCLM n
  have hL_le : ‖L‖ ≤ 1 := opNorm_euclidSnocLeftCLM_le n
  have hsnoc_fd : ∀ x t, HasFDerivAt (fun y ↦ euclidSnoc y t) L x := fun x t ↦ by
    have heq : (fun y ↦ euclidSnoc y t) = fun y ↦ L y + euclidSnocRightCLM n t :=
      funext fun y ↦ euclidSnoc_eq_add y t
    rw [heq]
    simpa using (L.hasFDerivAt (x := x)).add_const (euclidSnocRightCLM n t)
  have hsnoc_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidSnoc p.1 p.2) := by
    simp_rw [show ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      euclidSnoc p.1 p.2 = L p.1 + euclidSnocRightCLM n p.2
      from fun p ↦ euclidSnoc_eq_add p.1 p.2]
    exact (L.continuous.comp continuous_fst).add
      ((euclidSnocRightCLM n).continuous.comp continuous_snd)
  let E0 := EuclideanSpace ℝ (Fin n)
  let E1 := EuclideanSpace ℝ (Fin (n + 1))
  let P1 : (E1 →L[ℝ] ℝ) →L[ℝ] (E0 →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun φ ↦ φ.comp L
        map_add' := fun φ ψ ↦ by ext v; simp
        map_smul' := fun c φ ↦ by ext v; simp }
  let P2 : (E1 →L[ℝ] E1 →L[ℝ] ℝ) →L[ℝ] (E0 →L[ℝ] E0 →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Φ ↦ (P1.comp Φ).comp L
        map_add' := fun Φ Ψ ↦ by ext u v; simp [P1]
        map_smul' := fun c Φ ↦ by ext u v; simp [P1] }
  let P3 : (E1 →L[ℝ] E1 →L[ℝ] E1 →L[ℝ] ℝ) →L[ℝ] (E0 →L[ℝ] E0 →L[ℝ] E0 →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Ξ ↦ (P2.comp Ξ).comp L
        map_add' := fun Ξ Θ ↦ by ext u v w; simp [P2, P1]
        map_smul' := fun c Ξ ↦ by ext u v w; simp [P2, P1] }
  have hP1_norm : ∀ φ, ‖P1 φ‖ ≤ ‖φ‖ := fun φ ↦
    (φ.opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg φ) hL_le)
  have hP2_norm : ∀ Φ, ‖P2 Φ‖ ≤ ‖Φ‖ := fun Φ ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun u ↦ by
      calc ‖P2 Φ u‖ = ‖P1 (Φ (L u))‖ := rfl
        _ ≤ ‖Φ (L u)‖ := hP1_norm _
        _ ≤ ‖Φ‖ * ‖L u‖ := Φ.le_opNorm _
        _ ≤ ‖Φ‖ * ‖u‖ := mul_le_mul_of_nonneg_left
            ((L.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hL_le)) (norm_nonneg Φ)
  have hP3_norm : ∀ Ξ, ‖P3 Ξ‖ ≤ ‖Ξ‖ := fun Ξ ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Ξ) fun u ↦ by
      calc ‖P3 Ξ u‖ = ‖P2 (Ξ (L u))‖ := rfl
        _ ≤ ‖Ξ (L u)‖ := hP2_norm _
        _ ≤ ‖Ξ‖ * ‖L u‖ := Ξ.le_opNorm _
        _ ≤ ‖Ξ‖ * ‖u‖ := mul_le_mul_of_nonneg_left
            ((L.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hL_le)) (norm_nonneg Ξ)
  let G1 : E0 → ℝ → E0 →L[ℝ] ℝ := fun x t ↦ P1 (df (euclidSnoc x t))
  let G2 : E0 → ℝ → E0 →L[ℝ] E0 →L[ℝ] ℝ := fun x t ↦ P2 (d2f (euclidSnoc x t))
  let G3 : E0 → ℝ → E0 →L[ℝ] E0 →L[ℝ] E0 →L[ℝ] ℝ := fun x t ↦ P3 (d3f (euclidSnoc x t))
  have hsnoc_y : ∀ y : E0, Continuous (fun t : ℝ ↦ euclidSnoc y t) := fun y ↦ by
    have heq : (fun t : ℝ ↦ euclidSnoc y t) = fun t ↦ L y + euclidSnocRightCLM n t :=
      funext fun t ↦ euclidSnoc_eq_add y t
    rw [heq]; exact continuous_const.add (euclidSnocRightCLM n).continuous
  have hsnoc_t : ∀ t : ℝ, Continuous (fun y : E0 ↦ euclidSnoc y t) := fun t ↦ by
    have heq : (fun y : E0 ↦ euclidSnoc y t) = fun y ↦ L y + euclidSnocRightCLM n t :=
      funext fun y ↦ euclidSnoc_eq_add y t
    rw [heq]; exact L.continuous.add continuous_const
  let F : E0 → ℝ := fun x ↦ ∫ t, f (euclidSnoc x t) ∂gaussianReal 0 1
  let dF : E0 → E0 →L[ℝ] ℝ := fun x ↦ ∫ t, G1 x t ∂gaussianReal 0 1
  let d2F : E0 → E0 →L[ℝ] E0 →L[ℝ] ℝ := fun x ↦ ∫ t, G2 x t ∂gaussianReal 0 1
  let d3F : E0 → E0 →L[ℝ] E0 →L[ℝ] E0 →L[ℝ] ℝ := fun x ↦ ∫ t, G3 x t ∂gaussianReal 0 1
  have hF_fd : ∀ x, HasFDerivAt F (dF x) x := fun x ↦
    hasFDerivAt_integral_gaussianReal_of_bdd (G := fun y t ↦ f (euclidSnoc y t)) (dG := G1)
      (fun y ↦ (hf.cont.comp (hsnoc_y y)).aestronglyMeasurable)
      (fun y t ↦ by simpa [Real.norm_eq_abs] using hM₀ _)
      (fun y ↦ (P1.continuous.comp (hdfc.comp (hsnoc_y y))).aestronglyMeasurable)
      (fun y t ↦ (hP1_norm _).trans (hb1 _))
      (fun y t ↦ (hdf (euclidSnoc y t)).comp y (hsnoc_fd y t)) x
  have hdF_fd : ∀ x, HasFDerivAt dF (d2F x) x := fun x ↦
    hasFDerivAt_integral_gaussianReal_of_bdd (G := G1) (dG := G2)
      (fun y ↦ (P1.continuous.comp (hdfc.comp (hsnoc_y y))).aestronglyMeasurable)
      (fun y t ↦ (hP1_norm _).trans (hb1 _))
      (fun y ↦ (P2.continuous.comp (hd2fc.comp (hsnoc_y y))).aestronglyMeasurable)
      (fun y t ↦ (hP2_norm _).trans (hb2 _))
      (fun y t ↦ P1.hasFDerivAt.comp y ((hd2f (euclidSnoc y t)).comp y (hsnoc_fd y t))) x
  have hd2F_fd : ∀ x, HasFDerivAt d2F (d3F x) x := fun x ↦
    hasFDerivAt_integral_gaussianReal_of_bdd (G := G2) (dG := G3)
      (fun y ↦ (P2.continuous.comp (hd2fc.comp (hsnoc_y y))).aestronglyMeasurable)
      (fun y t ↦ (hP2_norm _).trans (hb2 _))
      (fun y ↦ (P3.continuous.comp (hd3fc.comp (hsnoc_y y))).aestronglyMeasurable)
      (fun y t ↦ (hP3_norm _).trans (hb3 _))
      (fun y t ↦ P2.hasFDerivAt.comp y ((hd3f (euclidSnoc y t)).comp y (hsnoc_fd y t))) x
  have hd3F_cont : Continuous d3F :=
    MeasureTheory.continuous_of_dominated
      (fun y ↦ (P3.continuous.comp (hd3fc.comp (hsnoc_y y))).aestronglyMeasurable)
      (fun y ↦ .of_forall fun t ↦ (hP3_norm _).trans (hb3 _))
      (integrable_const M₃)
      (.of_forall fun t ↦ P3.continuous.comp (hd3fc.comp (hsnoc_t t)))
  refine ⟨⟨Differentiable.continuous fun x ↦ (hF_fd x).differentiableAt,
    ⟨dF, d2F, d3F,
      Differentiable.continuous fun x ↦ (hdF_fd x).differentiableAt,
      Differentiable.continuous fun x ↦ (hd2F_fd x).differentiableAt,
      hd3F_cont, hF_fd, hdF_fd, hd2F_fd,
      fun x ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
          (.of_forall fun t ↦ (hP1_norm _).trans (hb1 _)),
      fun x ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
          (.of_forall fun t ↦ (hP2_norm _).trans (hb2 _)),
      fun x ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
          (.of_forall fun t ↦ (hP3_norm _).trans (hb3 _))⟩⟩,
    fun x ↦ ?_⟩
  rw [(hF_fd x).fderiv]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [G1, P1]
  rw [(hdf (euclidSnoc x t)).fderiv]; rfl

private lemma bakry_ledoux_slice_step {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {η M₁ M₂ M₃ : ℝ}
    (hf : BoundedC3On f M₁ M₂ M₃) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hbounds : ∀ z, η ≤ f z ∧ f z ≤ 1 - η)
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_def : ∀ x, F x = ∫ t, f (euclidSnoc x t) ∂gaussianReal 0 1)
    (hdF_eq : ∀ x, fderiv ℝ F x =
      ∫ t, (fderiv ℝ f (euclidSnoc x t)).comp (euclidSnocLeftCLM n) ∂gaussianReal 0 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    √(gaussianIsoperimetricProfile (F x) ^ 2 + ‖fderiv ℝ F x‖ ^ 2) ≤
      ∫ t, √(gaussianIsoperimetricProfile (f (euclidSnoc x t)) ^ 2 +
        ‖fderiv ℝ f (euclidSnoc x t)‖ ^ 2) ∂gaussianReal 0 1 := by
  obtain ⟨df, _, _, hdfc, _, _, hdf, _, _, hb1, _, _⟩ := hf.exists_derivs
  have hdf_eq : ∀ z, fderiv ℝ f z = df z := fun z ↦ (hdf z).fderiv
  have hM1_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hb1 0)
  let P1 : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun φ ↦ φ.comp (euclidSnocLeftCLM n)
        map_add' := fun φ ψ ↦ by ext v; simp
        map_smul' := fun c φ ↦ by ext v; simp }
  obtain ⟨hcd3, hg1, hg2, hg3, hg_eq⟩ := boundedC3On_slice_oneDim hf x
  let g : ℝ → ℝ := fun t ↦ f (euclidSnoc x t)
  have h1D : gaussianIsoperimetricProfile (F x) ≤
      ∫ t, √(gaussianIsoperimetricProfile (g t) ^ 2 + deriv g t ^ 2) ∂gaussianReal 0 1 := by
    rw [hF_def x]
    exact gaussianIsoperimetricProfile_integral_gaussianReal_le hcd3 hη0 hη1
      (fun _ ↦ hbounds _) hg1 hg2 hg3
  let A : ℝ → ℝ := fun t ↦ √(gaussianIsoperimetricProfile (g t) ^ 2 + deriv g t ^ 2)
  let B : ℝ → ℝ := fun t ↦ ‖(fderiv ℝ f (euclidSnoc x t)).comp (euclidSnocLeftCLM n)‖
  have hsnoc_t : Continuous fun t : ℝ ↦ euclidSnoc x t := by
    have heq : (fun t : ℝ ↦ euclidSnoc x t) =
        fun t ↦ euclidSnocLeftCLM n x + euclidSnocRightCLM n t :=
      funext fun t ↦ euclidSnoc_eq_add x t
    rw [heq]; exact continuous_const.add (euclidSnocRightCLM n).continuous
  have hA_i : Integrable A (gaussianReal 0 1) := by
    have hc : Continuous A := Real.continuous_sqrt.comp
      (((continuous_gaussianIsoperimetricProfile.comp (hf.cont.comp hsnoc_t)).pow 2).add
        (((hcd3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_deriv le_rfl).pow 2))
    refine Integrable.of_bound hc.aestronglyMeasurable ((√(2 * π))⁻¹ + M₁) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hI2 : gaussianIsoperimetricProfile (g t) ^ 2 ≤ ((√(2 * π))⁻¹) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (gaussianIsoperimetricProfile_nonneg _),
        abs_of_nonneg (by positivity)]; exact gaussianIsoperimetricProfile_le_inv_sqrt_two_pi _)
    have hd2 : deriv g t ^ 2 ≤ M₁ ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hM1_nn] using hg1 t)
    exact (Real.sqrt_le_sqrt (by nlinarith [(by positivity : 0 ≤ (√(2 * π))⁻¹), hM1_nn])).trans_eq
      (Real.sqrt_sq (by positivity))
  have hB_c : Continuous B := by
    have hBeq : B = fun t ↦ ‖P1 (df (euclidSnoc x t))‖ := funext fun t ↦ by simp [B, P1, hdf_eq]
    rw [hBeq]; exact continuous_norm.comp (P1.continuous.comp (hdfc.comp hsnoc_t))
  have hB_i : Integrable B (gaussianReal 0 1) :=
    Integrable.of_bound hB_c.aestronglyMeasurable M₁ (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      simpa [B, hdf_eq] using ((df _).opNorm_comp_le _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (opNorm_euclidSnocLeftCLM_le n)).trans (hb1 _)))
  have hAB_eq : ∀ t, A t ^ 2 + B t ^ 2 =
      gaussianIsoperimetricProfile (f (euclidSnoc x t)) ^ 2 +
        ‖fderiv ℝ f (euclidSnoc x t)‖ ^ 2 := fun t ↦ by
    dsimp [A, B, g]
    rw [Real.sq_sqrt (by positivity), hg_eq t, add_assoc, add_comm (_ ^ 2) (‖_‖ ^ 2),
      dual_norm_sq_euclidSnoc]
  have hAB_i : Integrable (fun t ↦ √(A t ^ 2 + B t ^ 2)) (gaussianReal 0 1) := by
    have hc : Continuous fun t ↦ √(A t ^ 2 + B t ^ 2) := by
      have heq : (fun t ↦ √(A t ^ 2 + B t ^ 2)) = fun t ↦
          √(gaussianIsoperimetricProfile (f (euclidSnoc x t)) ^ 2 + ‖df (euclidSnoc x t)‖ ^ 2) :=
        funext fun t ↦ by rw [hAB_eq t, hdf_eq]
      rw [heq]
      exact Real.continuous_sqrt.comp
        (((continuous_gaussianIsoperimetricProfile.comp (hf.cont.comp hsnoc_t)).pow 2).add
          ((continuous_norm.comp (hdfc.comp hsnoc_t)).pow 2))
    refine Integrable.of_bound hc.aestronglyMeasurable ((√(2 * π))⁻¹ + M₁) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hAB_eq, hdf_eq]
    have hI2 : gaussianIsoperimetricProfile (f (euclidSnoc x t)) ^ 2 ≤ ((√(2 * π))⁻¹) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (gaussianIsoperimetricProfile_nonneg _),
        abs_of_nonneg (by positivity)]; exact gaussianIsoperimetricProfile_le_inv_sqrt_two_pi _)
    have hd2 : ‖df (euclidSnoc x t)‖ ^ 2 ≤ M₁ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM1_nn]; exact hb1 _)
    exact (Real.sqrt_le_sqrt (by nlinarith [(by positivity : 0 ≤ (√(2 * π))⁻¹), hM1_nn])).trans_eq
      (Real.sqrt_sq (by positivity))
  have hnorm_dF : ‖fderiv ℝ F x‖ ≤ ∫ t, B t ∂gaussianReal 0 1 := by
    rw [hdF_eq x]; exact norm_integral_le_integral_norm _
  calc √(gaussianIsoperimetricProfile (F x) ^ 2 + ‖fderiv ℝ F x‖ ^ 2)
      ≤ √((∫ t, A t ∂gaussianReal 0 1) ^ 2 + (∫ t, B t ∂gaussianReal 0 1) ^ 2) :=
          Real.sqrt_le_sqrt (add_le_add
            (pow_le_pow_left₀ (gaussianIsoperimetricProfile_nonneg _) h1D 2)
            (pow_le_pow_left₀ (norm_nonneg _) hnorm_dF 2))
    _ ≤ ∫ t, √(A t ^ 2 + B t ^ 2) ∂gaussianReal 0 1 :=
          sqrt_sq_integral_add_sq_integral_le (fun _ ↦ Real.sqrt_nonneg _)
            (fun _ ↦ norm_nonneg _) hA_i hB_i hAB_i
    _ = ∫ t, √(gaussianIsoperimetricProfile (f (euclidSnoc x t)) ^ 2 +
          ‖fderiv ℝ f (euclidSnoc x t)‖ ^ 2) ∂gaussianReal 0 1 :=
          integral_congr_ae (.of_forall fun t ↦ congrArg Real.sqrt (hAB_eq t))

private lemma bakry_ledoux_induction :
    ∀ (n : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ} {η M₁ M₂ M₃ : ℝ},
      BoundedC3On f M₁ M₂ M₃ → 0 < η → η < 1 / 2 →
      (∀ x, η ≤ f x ∧ f x ≤ 1 - η) →
      gaussianIsoperimetricProfile (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))
  | 0, f, η, _, _, _, _, _, _, _ => by
      have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      have hdf0 : ∀ x, fderiv ℝ f x = 0 := fun x ↦ by
        rw [hf_const]; exact fderiv_const_apply (f 0)
      simp_rw [hdf0, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg _)]
      have hf_val : ∀ x, f x = f 0 := fun x ↦ congrArg f (Subsingleton.elim x 0)
      simp_rw [hf_val]
      simp
  | n + 1, f, η, M₁, M₂, M₃, hf, hη0, hη1, hbounds => by
      have hM0 : ∀ z, |f z| ≤ 1 := fun z ↦
        abs_le.mpr ⟨by linarith [(hbounds z).1], by linarith [(hbounds z).2]⟩
      obtain ⟨df, _, _, hdfc, _, _, hdf, _, _, hb1, _, _⟩ := hf.exists_derivs
      have hdf_eq : ∀ z, fderiv ℝ f z = df z := fun z ↦ (hdf z).fderiv
      have hM1_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hb1 0)
      let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ t, f (euclidSnoc x t) ∂gaussianReal 0 1
      obtain ⟨hFB, hdF_eq⟩ := boundedC3On_marginal hM0 hf
      have hF_bounds : ∀ x, η ≤ F x ∧ F x ≤ 1 - η := fun x ↦ by
        have hsc : Continuous fun t ↦ f (euclidSnoc x t) := by
          have heq : (fun t ↦ f (euclidSnoc x t)) =
              fun t ↦ f (euclidSnocLeftCLM n x + euclidSnocRightCLM n t) :=
            funext fun t ↦ congrArg f (euclidSnoc_eq_add x t)
          rw [heq]
          exact hf.cont.comp (continuous_const.add (euclidSnocRightCLM n).continuous)
        have hi : Integrable (fun t ↦ f (euclidSnoc x t)) (gaussianReal 0 1) :=
          Integrable.of_bound hsc.aestronglyMeasurable 1
            (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hM0 _)
        exact ⟨(by simp : η = ∫ _t, η ∂gaussianReal 0 1).trans_le
            (integral_mono (integrable_const η) hi fun _ ↦ (hbounds _).1),
          (integral_mono hi (integrable_const (1 - η)) fun _ ↦ (hbounds _).2).trans_eq (by simp)⟩
      have hIH := bakry_ledoux_induction n hFB hη0 hη1 hF_bounds
      have hint_f : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) :=
        Integrable.of_bound hf.cont.aestronglyMeasurable 1
          (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hM0 z)
      have hmean_eq : ∫ z, f z ∂stdGaussian (EuclideanSpace ℝ (Fin (n + 1))) =
          ∫ x, F x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        stdGaussian_euclidSnoc_integral hint_f
      have hstep : ∀ x : EuclideanSpace ℝ (Fin n),
          √(gaussianIsoperimetricProfile (F x) ^ 2 + ‖fderiv ℝ F x‖ ^ 2) ≤
            ∫ t, √(gaussianIsoperimetricProfile (f (euclidSnoc x t)) ^ 2 +
              ‖fderiv ℝ f (euclidSnoc x t)‖ ^ 2) ∂gaussianReal 0 1 :=
        fun x ↦ bakry_ledoux_slice_step hf hη0 hη1 hbounds (fun _ ↦ rfl) hdF_eq x
      have hint_rhs : Integrable
          (fun z ↦ √(gaussianIsoperimetricProfile (f z) ^ 2 + ‖fderiv ℝ f z‖ ^ 2))
          (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
        have hc : Continuous fun z ↦
            √(gaussianIsoperimetricProfile (f z) ^ 2 + ‖fderiv ℝ f z‖ ^ 2) := by
          simp_rw [hdf_eq]
          exact Real.continuous_sqrt.comp
            (((continuous_gaussianIsoperimetricProfile.comp hf.cont).pow 2).add
              ((continuous_norm.comp hdfc).pow 2))
        refine Integrable.of_bound hc.aestronglyMeasurable ((√(2 * π))⁻¹ + M₁)
          (.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hdf_eq]
        have hI2 : gaussianIsoperimetricProfile (f z) ^ 2 ≤ ((√(2 * π))⁻¹) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (gaussianIsoperimetricProfile_nonneg _),
            abs_of_nonneg (by positivity)]; exact gaussianIsoperimetricProfile_le_inv_sqrt_two_pi _)
        have hd2 : ‖df z‖ ^ 2 ≤ M₁ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM1_nn]; exact hb1 z)
        have hpi_nn : 0 ≤ (√(2 * π))⁻¹ := by positivity
        exact (Real.sqrt_le_sqrt (by nlinarith [hpi_nn, hM1_nn])).trans_eq
          (Real.sqrt_sq (by positivity))
      have hint_lhs : Integrable
          (fun x ↦ √(gaussianIsoperimetricProfile (F x) ^ 2 + ‖fderiv ℝ F x‖ ^ 2))
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        obtain ⟨dF', _, _, hdFc', _, _, hdF', _, _, hbF1, _, _⟩ := hFB.exists_derivs
        have hdF_eq' : ∀ x, fderiv ℝ F x = dF' x := fun x ↦ (hdF' x).fderiv
        have hc : Continuous fun x ↦
            √(gaussianIsoperimetricProfile (F x) ^ 2 + ‖fderiv ℝ F x‖ ^ 2) := by
          simp_rw [hdF_eq']
          exact Real.continuous_sqrt.comp
            (((continuous_gaussianIsoperimetricProfile.comp hFB.cont).pow 2).add
              ((continuous_norm.comp hdFc').pow 2))
        refine Integrable.of_bound hc.aestronglyMeasurable ((√(2 * π))⁻¹ + M₁)
          (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hdF_eq']
        have hI2 : gaussianIsoperimetricProfile (F x) ^ 2 ≤ ((√(2 * π))⁻¹) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (gaussianIsoperimetricProfile_nonneg _),
            abs_of_nonneg (by positivity)]; exact gaussianIsoperimetricProfile_le_inv_sqrt_two_pi _)
        have hd2 : ‖dF' x‖ ^ 2 ≤ M₁ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM1_nn]; exact hbF1 x)
        have hpi_nn : 0 ≤ (√(2 * π))⁻¹ := by positivity
        exact (Real.sqrt_le_sqrt (by nlinarith [hpi_nn, hM1_nn])).trans_eq
          (Real.sqrt_sq (by positivity))
      have hint_marg : Integrable
          (fun x ↦ ∫ t, √(gaussianIsoperimetricProfile (f (euclidSnoc x t)) ^ 2 +
            ‖fderiv ℝ f (euclidSnoc x t)‖ ^ 2) ∂gaussianReal 0 1)
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidSnoc p.1 p.2) := by
          simp_rw [show ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
            euclidSnoc p.1 p.2 = euclidSnocLeftCLM n p.1 + euclidSnocRightCLM n p.2
            from fun p ↦ euclidSnoc_eq_add p.1 p.2]
          exact ((euclidSnocLeftCLM n).continuous.comp continuous_fst).add
            ((euclidSnocRightCLM n).continuous.comp continuous_snd)
        have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidSnoc p.1 p.2)
            ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))
            (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) :=
          ⟨hcont.measurable, map_euclidSnoc_stdGaussian n⟩
        exact (hmp.integrable_comp_of_integrable hint_rhs).integral_prod_left
      rw [hmean_eq]
      calc gaussianIsoperimetricProfile (∫ x, F x ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
          ≤ ∫ x, √(gaussianIsoperimetricProfile (F x) ^ 2 + ‖fderiv ℝ F x‖ ^ 2)
              ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := hIH
        _ ≤ ∫ x, (∫ t, √(gaussianIsoperimetricProfile (f (euclidSnoc x t)) ^ 2 +
              ‖fderiv ℝ f (euclidSnoc x t)‖ ^ 2) ∂gaussianReal 0 1)
              ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
            integral_mono hint_lhs hint_marg hstep
        _ = ∫ z, √(gaussianIsoperimetricProfile (f z) ^ 2 + ‖fderiv ℝ f z‖ ^ 2)
              ∂stdGaussian (EuclideanSpace ℝ (Fin (n + 1))) :=
            (stdGaussian_euclidSnoc_integral hint_rhs).symm

private lemma boundedC3On_of_contDiff_of_const_outside_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {R₀ c : ℝ} (hf : ContDiff ℝ 3 f)
    (hconst : ∀ x, R₀ < ‖x‖ → f x = c) :
    ∃ M₁ M₂ M₃, BoundedC3On f M₁ M₂ M₃ := by
  let df : E → E →L[ℝ] ℝ := fderiv ℝ f
  let d2f : E → E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ df
  let d3f : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ d2f
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf2 : ContDiff ℝ 2 df := hf.fderiv_right (m := 2) (by norm_num)
  have hdf1 : ContDiff ℝ 1 df := hdf2.of_le one_le_two
  have hd2f1 : ContDiff ℝ 1 d2f := hdf2.fderiv_right (m := 1) le_rfl
  have hd3fc : Continuous d3f := (hd2f1.fderiv_right (m := 0) le_rfl).continuous
  let R₁ : ℝ := max R₀ 0 + 1
  have hdf_zero : ∀ x, R₁ < ‖x‖ → df x = 0 := fun x hx ↦ by
    have heq : f =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show R₀ < ‖x‖ by linarith [le_max_left R₀ 0])] with y hy using hconst y hy
    simpa [df] using heq.fderiv_eq.trans (fderiv_const_apply c)
  have hd2f_zero : ∀ x, R₁ < ‖x‖ → d2f x = 0 := fun x hx ↦ by
    have heq : df =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using
        hdf_zero y hy
    simpa [d2f] using heq.fderiv_eq.trans (fderiv_const_apply 0)
  have hd3f_zero : ∀ x, R₁ < ‖x‖ → d3f x = 0 := fun x hx ↦ by
    have heq : d2f =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using
        hd2f_zero y hy
    simpa [d3f] using heq.fderiv_eq.trans (fderiv_const_apply 0)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) R₁).exists_bound_of_continuousOn
    hdf1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) R₁).exists_bound_of_continuousOn
    hd2f1.continuous.continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall (0 : E) R₁).exists_bound_of_continuousOn
    hd3fc.continuousOn
  refine ⟨max M₁ 0, max M₂ 0, max M₃ 0, hf.continuous, df, d2f, d3f,
    hdf1.continuous, hd2f1.continuous, hd3fc,
    fun x ↦ (hf1.differentiable one_ne_zero x).hasFDerivAt,
    fun x ↦ (hdf1.differentiable one_ne_zero x).hasFDerivAt,
    fun x ↦ (hd2f1.differentiable one_ne_zero x).hasFDerivAt,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : ‖x‖ ≤ R₁
    · exact (hM₁ x (by simpa using hx)).trans (le_max_left _ _)
    · rw [hdf_zero x (not_le.mp hx), norm_zero]; exact le_max_right _ _
  · by_cases hx : ‖x‖ ≤ R₁
    · exact (hM₂ x (by simpa using hx)).trans (le_max_left _ _)
    · rw [hd2f_zero x (not_le.mp hx), norm_zero]; exact le_max_right _ _
  · by_cases hx : ‖x‖ ≤ R₁
    · exact (hM₃ x (by simpa using hx)).trans (le_max_left _ _)
    · rw [hd3f_zero x (not_le.mp hx), norm_zero]; exact le_max_right _ _

/-- **Multivariate Bakry–Ledoux Functional Gaussian Isoperimetric Inequality (`EuclideanSpace`)**:
for every $C^3$ function $f \colon \mathbb{R}^n \to [\eta, 1 - \eta]$ ($0 < \eta < 1 / 2$) that is
constant outside a bounded ball,
$I\bigl(\int f\,d\gamma_n\bigr) \le \int \sqrt{I(f(x))^2 + \|\nabla f(x)\|_2^2}\,d\gamma_n(x)$. -/
theorem gaussianIsoperimetricProfile_integral_euclideanSpace_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {η R₀ c : ℝ}
    (hf : ContDiff ℝ 3 f) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hbounds : ∀ x, η ≤ f x ∧ f x ≤ 1 - η)
    (hconst : ∀ x, R₀ < ‖x‖ → f x = c) :
    gaussianIsoperimetricProfile (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨M₁, M₂, M₃, hB⟩ := boundedC3On_of_contDiff_of_const_outside_ball hf hconst
  exact bakry_ledoux_induction n hB hη0 hη1 hbounds

/-- Linear isometries push `stdGaussian` forward to `stdGaussian`. -/
theorem map_linearIsometryEquiv_stdGaussian {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) :
    (stdGaussian E).map e = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  calc charFun ((stdGaussian E).map e) t
      = charFun (stdGaussian E) (e.symm t) := by
          rw [charFun_apply, charFun_apply, integral_map e.continuous.aemeasurable (by fun_prop)]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [e.inner_map_eq_flip]
    _ = charFun (stdGaussian F) t := by
          rw [charFun_stdGaussian, charFun_stdGaussian, LinearIsometryEquiv.norm_map]

/-- **Multivariate Bakry–Ledoux Functional Gaussian Isoperimetric Inequality**: on any
finite-dimensional real inner product space $E$, every $C^3$ function
$f \colon E \to [\eta, 1 - \eta]$ ($0 < \eta < 1 / 2$) that is constant outside a bounded ball
satisfies
$I\bigl(\int_E f\,d\gamma_E\bigr) \le \int_E \sqrt{I(f(x))^2 + \|\nabla f(x)\|^2}\,d\gamma_E(x)$. -/
theorem gaussianIsoperimetricProfile_integral_stdGaussian_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {η R₀ c : ℝ}
    (hf : ContDiff ℝ 3 f) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hbounds : ∀ x, η ≤ f x ∧ f x ≤ 1 - η)
    (hconst : ∀ x, R₀ < ‖x‖ → f x = c) :
    gaussianIsoperimetricProfile (∫ x, f x ∂stdGaussian E) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  set d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f (e.symm y)
  have hg : ContDiff ℝ 3 g := hf.comp e.symm.contDiff
  have hconst_g : ∀ y, R₀ < ‖y‖ → g y = c := fun y hy ↦ by
    apply hconst; rwa [LinearIsometryEquiv.norm_map]
  have hmap := map_linearIsometryEquiv_stdGaussian e
  have hmean : ∫ x, f x ∂stdGaussian E = ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [← hmap, integral_map e.continuous.aemeasurable hg.continuous.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [g])
  have hnorm_fd : ∀ x : E, ‖fderiv ℝ g (e x)‖ = ‖fderiv ℝ f x‖ := fun x ↦ by
    have hfd : HasFDerivAt f
        ((fderiv ℝ g (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) x := by
      have hg1 : DifferentiableAt ℝ g (e x) :=
        (hg.of_le (by norm_num)).differentiable one_ne_zero (e x)
      have hcomp := hg1.hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt
      exact hcomp.congr_of_eventuallyEq (.of_forall fun z ↦ by simp [g])
    rw [hfd.fderiv]
    exact ((fderiv ℝ g (e x)).opNorm_comp_linearIsometryEquiv e).symm
  have hrhs_c : Continuous fun y ↦
      √(gaussianIsoperimetricProfile (g y) ^ 2 + ‖fderiv ℝ g y‖ ^ 2) :=
    Real.continuous_sqrt.comp
      (((continuous_gaussianIsoperimetricProfile.comp hg.continuous).pow 2).add
      ((continuous_norm.comp ((hg.fderiv_right (m := 2) (by norm_num)).continuous)).pow 2))
  have hrhs : ∫ y, √(gaussianIsoperimetricProfile (g y) ^ 2 + ‖fderiv ℝ g y‖ ^ 2)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
    rw [← hmap, integral_map e.continuous.aemeasurable hrhs_c.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [g, hnorm_fd x])
  rw [hmean, ← hrhs]
  exact gaussianIsoperimetricProfile_integral_euclideanSpace_le hg hη0 hη1
    (fun _ ↦ hbounds _) hconst_g

end MultivariateBakryLedoux

end ProbabilityTheory

end
