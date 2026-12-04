module

public import PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.CollisionGeometry
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Multi-Species Local Maxwellians, Velocity Moments, and Factorization

Multi-species local Maxwellian velocity distributions $M_{m, n, u, T}$ on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), their identification with scaled
`BoltzmannCollision.globalMaxwellian` equilibria, Cartesian coordinate-product factorization,
integrability and exact velocity moments up to third order (mass, momentum, covariance tensor,
temperature, and energy flux) in arbitrary dimension $d \in \mathbb{N}$, two-Maxwellian
center-of-mass / relative-velocity Gaussian factorization, and detailed balance under
unequal-mass binary elastic collisions.

## Main declarations

- Local Maxwellian & factorizations:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_def`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_apply`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_pos`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_nonneg`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_zero_density`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_eq_globalMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_eq_prod`.
- Integrability:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_smul_id_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_mul_coord_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_sub_mul_sub_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_mul_coord_mul_coord_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_norm_sq_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integrable_norm_sq_smul_multiMaxwellian`.
- Moments:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_coord_mul_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiMaxwellian_smul_id`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_sub_mul_sub_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_mul_coord_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_norm_sub_sq_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_norm_sq_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_norm_sq_smul_multiMaxwellian`.
- Two-Maxwellian factorization & detailed balance:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collRelCenterOfMass`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collFactorMu`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collFactorGamma`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collMaxwellianProdConst`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_mul_eq_exp_centerOfMass_sub`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_mul_multiSigmaPostVel_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_mul_multiElasticPostVel_eq`.
-/

public section

open Real MeasureTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace PaperLib.Analysis.PDE.MultiSpeciesBoltzmann

/-! ### Section 1: Multi-Species Local Maxwellian and Product Factorization -/

section LocalMaxwellian

/-- Multi-species local Maxwellian velocity distribution
$M_{m, n, u, T}(v) = n \left(\frac{m}{2\pi T}\right)^{d/2}
\exp\left(-\frac{m}{2T}\lVert v - u \rVert^2\right)$ for species mass $m$, number density $n$,
bulk velocity $u \in \mathbb{R}^d$, and temperature $T$. -/
noncomputable def multiMaxwellian {d : ℕ} (m n : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  n * (m / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) * Real.exp (-(m / (2 * T)) * ‖v - u‖ ^ 2)

/-- Unfolding identity for `multiMaxwellian`. -/
theorem multiMaxwellian_def {d : ℕ} (m n : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    multiMaxwellian m n u T = fun v ↦
      n * (m / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) * Real.exp (-(m / (2 * T)) * ‖v - u‖ ^ 2) := by
  rfl

@[simp, grind =]
lemma multiMaxwellian_apply {d : ℕ} (m n : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    multiMaxwellian m n u T v =
      n * (m / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) * Real.exp (-(m / (2 * T)) * ‖v - u‖ ^ 2) := by
  rfl

/-- Strict positivity of `multiMaxwellian` for positive mass, density, and temperature. -/
lemma multiMaxwellian_pos {d : ℕ} {m n T : ℝ} (hm : 0 < m) (hn : 0 < n) (hT : 0 < T)
    (u v : EuclideanSpace ℝ (Fin d)) : 0 < multiMaxwellian m n u T v := by
  rw [multiMaxwellian_apply]; positivity

/-- Non-negativity of `multiMaxwellian` for non-negative mass, density, and temperature. -/
lemma multiMaxwellian_nonneg {d : ℕ} {m n T : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hT : 0 ≤ T)
    (u v : EuclideanSpace ℝ (Fin d)) : 0 ≤ multiMaxwellian m n u T v := by
  rw [multiMaxwellian_apply]; positivity

/-- Vanishing of `multiMaxwellian` at zero number density. -/
lemma multiMaxwellian_zero_density {d : ℕ} (m : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : multiMaxwellian m 0 u T v = 0 := by
  rw [multiMaxwellian_apply, zero_mul, zero_mul]

/-- Exact bridge to `BoltzmannCollision.globalMaxwellian`:
$M_{m, n, u, T}(v) = M^{\mathrm{glob}}_{n, u, T / m}(v)$ for $m, T > 0$. -/
theorem multiMaxwellian_eq_globalMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (v : EuclideanSpace ℝ (Fin d)) :
    multiMaxwellian m n u T v = globalMaxwellian n u (T / m) v := by
  rw [multiMaxwellian_apply, globalMaxwellian_apply]
  have hbase : 0 < m / (2 * Real.pi * T) := by positivity
  have hinv : 2 * Real.pi * (T / m) = (m / (2 * Real.pi * T))⁻¹ := by
    field_simp [hm.ne', hT.ne']
  rw [hinv, Real.inv_rpow hbase.le, ← Real.rpow_neg hbase.le, neg_div, neg_neg,
    show -(m / (2 * T)) * ‖v - u‖ ^ 2 = -‖v - u‖ ^ 2 / (2 * (T / m)) by
      field_simp [hm.ne', hT.ne']]

private lemma norm_sub_sq_eq_sum {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    ‖v - u‖ ^ 2 = ∑ i : Fin d, (v i - u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Cartesian product factorization of `multiMaxwellian` over coordinates $i \in \mathrm{Fin}\,d$
for $m, T > 0$. -/
theorem multiMaxwellian_eq_prod {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (v : EuclideanSpace ℝ (Fin d)) :
    multiMaxwellian m n u T v =
      n * ∏ i : Fin d, (Real.sqrt (m / (2 * Real.pi * T)) *
        Real.exp (-(m / (2 * T)) * (v i - u i) ^ 2)) := by
  have ha : 0 ≤ m / (2 * Real.pi * T) := by positivity
  have hsqrt : Real.sqrt (m / (2 * Real.pi * T)) ^ d =
      (m / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; ring
  rw [multiMaxwellian_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    hsqrt, ← Real.exp_sum, ← Finset.mul_sum, ← norm_sub_sq_eq_sum v u, mul_assoc]

end LocalMaxwellian

/-! ### Section 2: Integrability and Velocity Moments -/

section VelocityMoments

private noncomputable def gaussWeight1D (m T t : ℝ) : ℝ :=
  Real.sqrt (m / (2 * Real.pi * T)) * Real.exp (-(m / (2 * T)) * t ^ 2)

private noncomputable def gaussVar (m T : ℝ) : ℝ≥0 := Real.toNNReal (T / m)

private lemma coe_gaussVar {m T : ℝ} (hm : 0 < m) (hT : 0 < T) : (gaussVar m T : ℝ) = T / m :=
  Real.coe_toNNReal (T / m) (div_pos hT hm).le

private lemma gaussVar_ne_zero {m T : ℝ} (hm : 0 < m) (hT : 0 < T) : gaussVar m T ≠ 0 :=
  (Real.toNNReal_pos.mpr (div_pos hT hm)).ne'

private lemma gaussWeight1D_eq_gaussianPDFReal {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (t : ℝ) :
    gaussWeight1D m T t = ProbabilityTheory.gaussianPDFReal 0 (gaussVar m T) t := by
  rw [gaussWeight1D, ProbabilityTheory.gaussianPDFReal_def, coe_gaussVar hm hT]
  exact congrArg₂ (· * Real.exp ·)
    (by rw [← Real.sqrt_inv]; congr 1; field_simp [hm.ne', hT.ne'])
    (by field_simp [hm.ne', hT.ne']; ring)

private lemma integrable_pow_mul_gaussWeight1D {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k * gaussWeight1D m T t) volume := by
  have htau := TauCeti.integrable_eval_mul_gaussianEnvelope (μ := 0) (Polynomial.X ^ k)
    (gaussVar_ne_zero hm hT)
  have hfun : (fun t : ℝ ↦ t ^ k * gaussWeight1D m T t) =
      fun t : ℝ ↦ Real.sqrt (m / (2 * Real.pi * T)) *
        ((Polynomial.X ^ k : Polynomial ℝ).eval t *
          Real.exp (-(t - 0) ^ 2 / (2 * (gaussVar m T : ℝ)))) := by
    funext t
    simp only [Polynomial.eval_pow, Polynomial.eval_X, gaussWeight1D, sub_zero,
      coe_gaussVar hm hT]
    rw [show -(m / (2 * T)) * t ^ 2 = -(t ^ 2) / (2 * (T / m)) by field_simp [hm.ne', hT.ne']]
    ring
  rw [hfun]; exact htau.const_mul _

private lemma integral_mul_gaussWeight1D_eq {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (f : ℝ → ℝ) :
    (∫ t : ℝ, f t * gaussWeight1D m T t) =
      ∫ t : ℝ, f t ∂ProbabilityTheory.gaussianReal 0 (gaussVar m T) := by
  have hfn : (fun t : ℝ ↦ f t * gaussWeight1D m T t) =
      fun t : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 (gaussVar m T) t • f t := by
    funext t; rw [gaussWeight1D_eq_gaussianPDFReal hm hT t, smul_eq_mul, mul_comm]
  rw [hfn, ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul (gaussVar_ne_zero hm hT)]

private lemma integral_gaussWeight1D {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    (∫ t : ℝ, gaussWeight1D m T t) = 1 := by
  simp_rw [gaussWeight1D_eq_gaussianPDFReal hm hT]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (gaussVar_ne_zero hm hT)

private lemma integral_id_mul_gaussWeight1D {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    (∫ t : ℝ, t * gaussWeight1D m T t) = 0 := by
  rw [integral_mul_gaussWeight1D_eq hm hT (fun t ↦ t)]
  exact ProbabilityTheory.integral_id_gaussianReal

private lemma integral_sq_mul_gaussWeight1D {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    (∫ t : ℝ, t ^ 2 * gaussWeight1D m T t) = T / m := by
  rw [integral_mul_gaussWeight1D_eq hm hT (fun t ↦ t ^ 2),
    TauCeti.Probability.integral_sq_gaussianReal, coe_gaussVar hm hT, zero_pow two_ne_zero,
    add_zero]

private lemma integral_cube_mul_gaussWeight1D {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    (∫ t : ℝ, t ^ 3 * gaussWeight1D m T t) = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 (gaussVar m T) 1
  simp only [ProbabilityTheory.centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq,
    Nat.reduceMul, Nat.reduceAdd, ProbabilityTheory.integral_id_gaussianReal, sub_zero] at h
  rwa [integral_mul_gaussWeight1D_eq hm hT (fun t ↦ t ^ 3)]

private lemma integrable_prod_euclideanSpace {d : ℕ} (F : Fin d → ℝ → ℝ)
    (hF : ∀ i : Fin d, Integrable (F i) volume) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, F i (v i)) volume := by
  have hpi : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, F i (x i)) volume :=
    Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) hF
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  simpa [Function.comp_def, e] using (he.integrable_comp_emb e.measurableEmbedding).mpr hpi

private lemma integral_prod_euclideanSpace {d : ℕ} (F : Fin d → ℝ → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin d), ∏ i : Fin d, F i (v i)) = ∏ i : Fin d, ∫ t : ℝ, F i t := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp := he.integral_comp e.measurableEmbedding
    (fun x : Fin d → ℝ ↦ ∏ i : Fin d, F i (x i))
  have hpi := integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d ↦ ℝ) F
  simpa [Function.comp_def, e, hpi] using hcomp

private lemma prod_mul_multiMaxwellian_eq {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (f : Fin d → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∏ i : Fin d, f i (v i - u i)) * multiMaxwellian m n u T v =
      n * ∏ i : Fin d, (f i ((v - u) i) * gaussWeight1D m T ((v - u) i)) := by
  rw [multiMaxwellian_eq_prod hm n u hT v]
  simp only [gaussWeight1D, PiLp.sub_apply, Finset.prod_mul_distrib]; ring

private lemma integrable_prod_mul_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (f : Fin d → ℝ → ℝ)
    (hf : ∀ i : Fin d, Integrable (fun t : ℝ ↦ f i t * gaussWeight1D m T t) volume) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (∏ i : Fin d, f i (v i - u i)) * multiMaxwellian m n u T v) volume := by
  have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      n * ∏ i : Fin d, (f i (y i) * gaussWeight1D m T (y i))) volume :=
    (integrable_prod_euclideanSpace (fun i t ↦ f i t * gaussWeight1D m T t) hf).const_mul n
  exact (hbase.comp_sub_right u).congr
    (Filter.Eventually.of_forall fun v ↦ (prod_mul_multiMaxwellian_eq hm n u hT f v).symm)

private lemma integral_prod_mul_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (f : Fin d → ℝ → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin d),
        (∏ i : Fin d, f i (v i - u i)) * multiMaxwellian m n u T v) =
      n * ∏ i : Fin d, ∫ t : ℝ, f i t * gaussWeight1D m T t := by
  rw [show (fun v ↦ (∏ i : Fin d, f i (v i - u i)) * multiMaxwellian m n u T v) =
      fun v ↦ n * ∏ i : Fin d, (f i ((v - u) i) * gaussWeight1D m T ((v - u) i)) from
      funext (prod_mul_multiMaxwellian_eq hm n u hT f),
    integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦
      n * ∏ i : Fin d, (f i (y i) * gaussWeight1D m T (y i))) u,
    integral_const_mul, integral_prod_euclideanSpace (fun i t ↦ f i t * gaussWeight1D m T t)]

private lemma integrable_smul_euclideanSpace_of_coord {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * φ v) volume) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ φ v • v) volume := by
  have hsum : (fun v : EuclideanSpace ℝ (Fin d) ↦ φ v • v) =
      fun v ↦ ∑ i : Fin d, (v i * φ v) • EuclideanSpace.single i (1 : ℝ) := by
    funext v; ext j; simp [Pi.single_apply, mul_comm]
  rw [hsum]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hφ i).smul_const _

private lemma integral_smul_euclideanSpace_apply {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ φ v • v) volume) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), φ v • v) i = ∫ v : EuclideanSpace ℝ (Fin d), v i * φ v := by
  have heval := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hφ
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ v, φ v • v) = _
  rw [← heval]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp [mul_comm])

private lemma prod_ite_pow_eq {d : ℕ} (i j : Fin d) (a b : ℕ) (x : Fin d → ℝ) :
    (∏ k : Fin d, (if k = i then x k ^ a else 1) * (if k = j then x k ^ b else 1)) =
      x i ^ a * x j ^ b := by
  rw [Finset.prod_mul_distrib]; simp

private lemma integrable_sub_pow_mul_sub_pow_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m)
    (n : ℝ) (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i j : Fin d) (a b : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (v i - u i) ^ a * (v j - u j) ^ b * multiMaxwellian m n u T v) volume := by
  let f : Fin d → ℝ → ℝ := fun k t ↦ (if k = i then t ^ a else 1) * (if k = j then t ^ b else 1)
  have hf : ∀ k : Fin d, Integrable (fun t : ℝ ↦ f k t * gaussWeight1D m T t) volume := fun k ↦ by
    dsimp [f]; split_ifs
    · simpa [← pow_add] using integrable_pow_mul_gaussWeight1D hm hT (a + b)
    · simpa using integrable_pow_mul_gaussWeight1D hm hT a
    · simpa using integrable_pow_mul_gaussWeight1D hm hT b
    · simpa using integrable_pow_mul_gaussWeight1D hm hT 0
  exact (integrable_prod_mul_multiMaxwellian hm n u hT f hf).congr
    (Filter.Eventually.of_forall fun v ↦ by
      dsimp only [f]; rw [prod_ite_pow_eq i j a b (fun k ↦ v k - u k)])

private lemma integral_sub_pow_mul_sub_pow_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m)
    (n : ℝ) (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i j : Fin d) (a b : ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin d),
        (v i - u i) ^ a * (v j - u j) ^ b * multiMaxwellian m n u T v) =
      n * ∏ k : Fin d, ∫ t : ℝ,
        ((if k = i then t ^ a else 1) * (if k = j then t ^ b else 1)) * gaussWeight1D m T t := by
  let f : Fin d → ℝ → ℝ := fun k t ↦ (if k = i then t ^ a else 1) * (if k = j then t ^ b else 1)
  have h := integral_prod_mul_multiMaxwellian hm n u hT f
  rwa [show (fun v : EuclideanSpace ℝ (Fin d) ↦
        (∏ k : Fin d, f k (v k - u k)) * multiMaxwellian m n u T v) =
      fun v ↦ (v i - u i) ^ a * (v j - u j) ^ b * multiMaxwellian m n u T v from
      funext fun v ↦ congrArg (· * multiMaxwellian m n u T v)
        (prod_ite_pow_eq i j a b (fun k ↦ v k - u k))] at h

/-- A multi-species local Maxwellian `multiMaxwellian m n u T` is integrable on $\mathbb{R}^d$
for $m, T > 0$. -/
theorem integrable_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    Integrable (multiMaxwellian m n u T) volume :=
  by simpa only [Finset.prod_const_one, one_mul] using
    integrable_prod_mul_multiMaxwellian hm n u hT (fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ by simpa using integrable_pow_mul_gaussWeight1D hm hT 0)

/-- Total mass of a multi-species local Maxwellian:
$\int_{\mathbb{R}^d} M_{m, n, u, T}(v) \, dv = n$. -/
theorem integral_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    (∫ v : EuclideanSpace ℝ (Fin d), multiMaxwellian m n u T v) = n :=
  by simpa only [Finset.prod_const_one, one_mul, integral_gaussWeight1D hm hT, mul_one] using
    integral_prod_mul_multiMaxwellian hm n u hT (fun _ _ ↦ (1 : ℝ))

private lemma integrable_sub_coord_mul_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i : Fin d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (v i - u i) * multiMaxwellian m n u T v)
      volume := by simpa using integrable_sub_pow_mul_sub_pow_multiMaxwellian hm n u hT i i 1 0

private lemma integral_sub_coord_mul_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), (v i - u i) * multiMaxwellian m n u T v) = 0 := by
  have h := integral_sub_pow_mul_sub_pow_multiMaxwellian hm n u hT i i 1 0
  have hzero : (∏ k : Fin d, ∫ t : ℝ,
      ((if k = i then t ^ 1 else 1) * (if k = i then t ^ 0 else 1)) *
        gaussWeight1D m T t) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [integral_id_mul_gaussWeight1D hm hT])
  rw [hzero, mul_zero] at h; simpa using h

/-- Integrability of each coordinate-weighted multi-species Maxwellian $v \mapsto v_i M(v)$. -/
theorem integrable_mul_coord_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i : Fin d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * multiMaxwellian m n u T v) volume :=
  ((integrable_sub_coord_mul_multiMaxwellian hm n u hT i).add
    ((integrable_multiMaxwellian hm n u hT).const_mul (u i))).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp; ring)

/-- Integrability of the vector-valued momentum integrand
$v \mapsto M_{m, n, u, T}(v) \cdot v$. -/
theorem integrable_smul_id_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ multiMaxwellian m n u T v • v) volume :=
  integrable_smul_euclideanSpace_of_coord (integrable_mul_coord_multiMaxwellian hm n u hT)

/-- Coordinate first moment of a multi-species Maxwellian:
$\int_{\mathbb{R}^d} v_i M_{m, n, u, T}(v) \, dv = n u_i$. -/
theorem integral_coord_mul_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i * multiMaxwellian m n u T v) = n * u i := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun v ↦
        show v i * multiMaxwellian m n u T v =
          (v i - u i) * multiMaxwellian m n u T v + u i * multiMaxwellian m n u T v by ring),
    integral_add (integrable_sub_coord_mul_multiMaxwellian hm n u hT i)
      ((integrable_multiMaxwellian hm n u hT).const_mul (u i)),
    integral_sub_coord_mul_multiMaxwellian hm n u hT i, zero_add, integral_const_mul,
    integral_multiMaxwellian hm n u hT, mul_comm]

/-- Mean momentum of a multi-species Maxwellian:
$\int_{\mathbb{R}^d} M_{m, n, u, T}(v) v \, dv = n u$. -/
theorem integral_multiMaxwellian_smul_id {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    (∫ v : EuclideanSpace ℝ (Fin d), multiMaxwellian m n u T v • v) = n • u := by
  ext i
  rw [integral_smul_euclideanSpace_apply (integrable_smul_id_multiMaxwellian hm n u hT) i,
    integral_coord_mul_multiMaxwellian hm n u hT i, PiLp.smul_apply, smul_eq_mul]

/-- Integrability of centered second-order coordinate products
$v \mapsto (v_i - u_i)(v_j - u_j) M_{m, n, u, T}(v)$. -/
theorem integrable_sub_mul_sub_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i j : Fin d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (v i - u i) * (v j - u j) * multiMaxwellian m n u T v) volume := by
  simpa using integrable_sub_pow_mul_sub_pow_multiMaxwellian hm n u hT i j 1 1

/-- Centered covariance tensor of a multi-species Maxwellian:
$\int_{\mathbb{R}^d} (v_i - u_i)(v_j - u_j) M_{m, n, u, T}(v) \, dv =
\delta_{ij} \frac{n T}{m}$. -/
theorem integral_sub_mul_sub_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i j : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d),
        (v i - u i) * (v j - u j) * multiMaxwellian m n u T v) =
      if i = j then n * T / m else 0 := by
  have h := integral_sub_pow_mul_sub_pow_multiMaxwellian hm n u hT i j 1 1
  simp only [pow_one] at h; rw [h]
  split_ifs with hij
  · subst hij
    have hfval : ∀ k : Fin d, (∫ t : ℝ,
        ((if k = i then t else 1) * (if k = i then t else 1)) * gaussWeight1D m T t) =
        if k = i then T / m else 1 := fun k ↦ by
      split_ifs
      · simpa [← sq] using integral_sq_mul_gaussWeight1D hm hT
      · simpa using integral_gaussWeight1D hm hT
    simp only [hfval, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  · have hzero : (∏ k : Fin d, ∫ t : ℝ,
        ((if k = i then t else 1) * (if k = j then t else 1)) * gaussWeight1D m T t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [hij, integral_id_mul_gaussWeight1D hm hT])
    rw [hzero, mul_zero]

/-- Integrability of quadratic coordinate products $v \mapsto v_i v_j M_{m, n, u, T}(v)$. -/
theorem integrable_mul_coord_mul_coord_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i j : Fin d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v i * v j * multiMaxwellian m n u T v) volume :=
  (((integrable_sub_mul_sub_multiMaxwellian hm n u hT i j).add
      ((integrable_mul_coord_multiMaxwellian hm n u hT j).const_mul (u i))).add
    (((integrable_mul_coord_multiMaxwellian hm n u hT i).const_mul (u j)).sub
      ((integrable_multiMaxwellian hm n u hT).const_mul (u i * u j)))).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp; ring)

/-- Uncentered second-moment tensor of a multi-species Maxwellian:
$\int_{\mathbb{R}^d} v_i v_j M_{m, n, u, T}(v) \, dv = n u_i u_j + \delta_{ij} \frac{n T}{m}$. -/
theorem integral_mul_coord_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i j : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i * v j * multiMaxwellian m n u T v) =
      n * (u i * u j) + if i = j then n * T / m else 0 := by
  have h1 := integrable_sub_mul_sub_multiMaxwellian hm n u hT i j
  have h2 := (integrable_mul_coord_multiMaxwellian hm n u hT j).const_mul (u i)
  have h3 := (integrable_mul_coord_multiMaxwellian hm n u hT i).const_mul (u j)
  have h4 := (integrable_multiMaxwellian hm n u hT).const_mul (u i * u j)
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v j * multiMaxwellian m n u T v) =
        ((fun v ↦ (v i - u i) * (v j - u j) * multiMaxwellian m n u T v) +
          (fun v ↦ u i * (v j * multiMaxwellian m n u T v))) +
        ((fun v ↦ u j * (v i * multiMaxwellian m n u T v)) -
          (fun v ↦ (u i * u j) * multiMaxwellian m n u T v)) by funext v; dsimp; ring,
    integral_add' (h1.add h2) (h3.sub h4), integral_add' h1 h2, integral_sub' h3 h4]
  simp only [integral_sub_mul_sub_multiMaxwellian hm n u hT i j, integral_const_mul,
    integral_coord_mul_multiMaxwellian hm n u hT, integral_multiMaxwellian hm n u hT]
  ring

/-- Centered kinetic energy moment of a multi-species Maxwellian:
$\int_{\mathbb{R}^d} \lVert v - u \rVert^2 M_{m, n, u, T}(v) \, dv = d \frac{n T}{m}$. -/
theorem integral_norm_sub_sq_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    (∫ v : EuclideanSpace ℝ (Fin d), ‖v - u‖ ^ 2 * multiMaxwellian m n u T v) =
      (d : ℝ) * n * T / m := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 2 * multiMaxwellian m n u T v) =
      fun v ↦ ∑ i : Fin d, (v i - u i) * (v i - u i) * multiMaxwellian m n u T v := by
    funext v; simp [norm_sub_sq_eq_sum v u, Finset.sum_mul, sq]
  rw [hfun, integral_finsetSum Finset.univ fun i _ ↦
    integrable_sub_mul_sub_multiMaxwellian hm n u hT i i]
  simp only [integral_sub_mul_sub_multiMaxwellian hm n u hT, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]; ring

/-- Integrability of the squared-speed weighted multi-species Maxwellian
$v \mapsto \lVert v \rVert^2 M_{m, n, u, T}(v)$. -/
theorem integrable_norm_sq_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * multiMaxwellian m n u T v)
      volume := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * multiMaxwellian m n u T v) =
      fun v ↦ ∑ i : Fin d, v i * v i * multiMaxwellian m n u T v := by
    funext v; simpa [Finset.sum_mul, sq] using congrArg (· * multiMaxwellian m n u T v)
      (norm_sub_sq_eq_sum v 0)
  rw [hfun]; exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_mul_coord_mul_coord_multiMaxwellian hm n u hT i i

/-- Total kinetic energy moment of a multi-species Maxwellian:
$\int_{\mathbb{R}^d} \lVert v \rVert^2 M_{m, n, u, T}(v) \, dv =
n \lVert u \rVert^2 + d \frac{n T}{m}$. -/
theorem integral_norm_sq_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    (∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 * multiMaxwellian m n u T v) =
      n * ‖u‖ ^ 2 + (d : ℝ) * n * T / m := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * multiMaxwellian m n u T v) =
      fun v ↦ ∑ i : Fin d, v i * v i * multiMaxwellian m n u T v := by
    funext v; simpa [Finset.sum_mul, sq] using congrArg (· * multiMaxwellian m n u T v)
      (norm_sub_sq_eq_sum v 0)
  have hnorm_u : ‖u‖ ^ 2 = ∑ i : Fin d, u i * u i := by
    simpa [sq] using norm_sub_sq_eq_sum u 0
  rw [hfun, integral_finsetSum Finset.univ fun i _ ↦
    integrable_mul_coord_mul_coord_multiMaxwellian hm n u hT i i]
  simp only [integral_mul_coord_multiMaxwellian hm n u hT, ↓reduceIte]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← hnorm_u]; ring

private lemma integral_sub_coord_mul_sub_sq_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (j i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d),
      (v j - u j) * (v i - u i) ^ 2 * multiMaxwellian m n u T v) = 0 := by
  have h := integral_sub_pow_mul_sub_pow_multiMaxwellian hm n u hT j i 1 2
  have hzero : (∏ k : Fin d, ∫ t : ℝ,
      ((if k = j then t ^ 1 else 1) * (if k = i then t ^ 2 else 1)) *
        gaussWeight1D m T t) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [↓reduceIte, pow_one]; split_ifs
    · simpa [show ∀ t : ℝ, t * t ^ 2 = t ^ 3 from fun t ↦ by ring] using
        integral_cube_mul_gaussWeight1D hm hT
    · simpa using integral_id_mul_gaussWeight1D hm hT
  rw [hzero, mul_zero] at h; simpa using h

private lemma coord_mul_norm_sq_weighted_decomp {d : ℕ} (m n : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (T : ℝ) (j : Fin d) :
    v j * (‖v‖ ^ 2 * multiMaxwellian m n u T v) =
      ((∑ i : Fin d, (v j - u j) * (v i - u i) ^ 2 * multiMaxwellian m n u T v) +
        (2 * ∑ i : Fin d, u i * ((v j - u j) * (v i - u i) * multiMaxwellian m n u T v))) +
        (‖u‖ ^ 2 * ((v j - u j) * multiMaxwellian m n u T v) +
          u j * (‖v‖ ^ 2 * multiMaxwellian m n u T v)) := by
  have hvnorm : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * inner ℝ (v - u) u + ‖u‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel v u, norm_add_sq_real]
  have hinner : inner ℝ (v - u) u = ∑ i : Fin d, (v i - u i) * u i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hs1 : (v j - u j) * ‖v - u‖ ^ 2 * multiMaxwellian m n u T v =
      ∑ i : Fin d, (v j - u j) * (v i - u i) ^ 2 * multiMaxwellian m n u T v := by
    rw [norm_sub_sq_eq_sum v u, Finset.mul_sum, Finset.sum_mul]
  have hs2 : (v j - u j) * (2 * inner ℝ (v - u) u) * multiMaxwellian m n u T v =
      2 * ∑ i : Fin d, u i * ((v j - u j) * (v i - u i) * multiMaxwellian m n u T v) := by
    rw [hinner, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h12 : (v j - u j) * ‖v‖ ^ 2 * multiMaxwellian m n u T v =
      ((∑ i : Fin d, (v j - u j) * (v i - u i) ^ 2 * multiMaxwellian m n u T v) +
        (2 * ∑ i : Fin d, u i * ((v j - u j) * (v i - u i) * multiMaxwellian m n u T v))) +
        ‖u‖ ^ 2 * ((v j - u j) * multiMaxwellian m n u T v) := by
    rw [hvnorm]; linear_combination hs1 + hs2
  linear_combination h12

private lemma integrable_norm_sq_decomp_terms {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (j : Fin d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (v j - u j) * (v i - u i) ^ 2 * multiMaxwellian m n u T v) volume ∧
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      2 * ∑ i : Fin d, u i * ((v j - u j) * (v i - u i) * multiMaxwellian m n u T v)) volume :=
  ⟨integrable_finsetSum Finset.univ fun i _ ↦ by
      simpa using integrable_sub_pow_mul_sub_pow_multiMaxwellian hm n u hT j i 1 2,
   (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_sub_mul_sub_multiMaxwellian hm n u hT j i).const_mul (u i)).const_mul 2⟩

private lemma integrable_coord_mul_norm_sq_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (j : Fin d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v j * (‖v‖ ^ 2 * multiMaxwellian m n u T v)) volume := by
  have ⟨h1, h2⟩ := integrable_norm_sq_decomp_terms hm n u hT j
  have h3 := (integrable_sub_coord_mul_multiMaxwellian hm n u hT j).const_mul (‖u‖ ^ 2)
  have h4 := (integrable_norm_sq_multiMaxwellian hm n u hT).const_mul (u j)
  exact ((h1.add h2).add (h3.add h4)).congr (Filter.Eventually.of_forall fun v ↦
    (coord_mul_norm_sq_weighted_decomp m n u v T j).symm)

/-- Integrability of the vector-valued energy-flux integrand
$v \mapsto \lVert v \rVert^2 M_{m, n, u, T}(v) \cdot v$. -/
theorem integrable_norm_sq_smul_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (‖v‖ ^ 2 * multiMaxwellian m n u T v) • v) volume :=
  integrable_smul_euclideanSpace_of_coord (integrable_coord_mul_norm_sq_multiMaxwellian hm n u hT)

/-- Vector-valued energy-flux moment of a multi-species Maxwellian:
$\int_{\mathbb{R}^d} \lVert v \rVert^2 M_{m, n, u, T}(v) v \, dv =
\left(n \lVert u \rVert^2 + (d + 2)\frac{n T}{m}\right) u$. -/
theorem integral_norm_sq_smul_multiMaxwellian {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    (∫ v : EuclideanSpace ℝ (Fin d), (‖v‖ ^ 2 * multiMaxwellian m n u T v) • v) =
      (n * ‖u‖ ^ 2 + ((d : ℝ) + 2) * n * T / m) • u := by
  ext j
  rw [integral_smul_euclideanSpace_apply (integrable_norm_sq_smul_multiMaxwellian hm n u hT) j,
    PiLp.smul_apply, smul_eq_mul]
  have ⟨h1, h2⟩ := integrable_norm_sq_decomp_terms hm n u hT j
  have h3 := (integrable_sub_coord_mul_multiMaxwellian hm n u hT j).const_mul (‖u‖ ^ 2)
  have h4 := (integrable_norm_sq_multiMaxwellian hm n u hT).const_mul (u j)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun v ↦
        coord_mul_norm_sq_weighted_decomp m n u v T j),
    integral_add (by exact h1.add h2) (by exact h3.add h4),
    integral_add h1 h2, integral_add h3 h4]
  have hg₁ : (∫ v : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, (v j - u j) * (v i - u i) ^ 2 * multiMaxwellian m n u T v) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ by
      simpa using integrable_sub_pow_mul_sub_pow_multiMaxwellian hm n u hT j i 1 2]
    simp only [integral_sub_coord_mul_sub_sq_multiMaxwellian hm n u hT, Finset.sum_const_zero]
  have hg₂ : (∫ v : EuclideanSpace ℝ (Fin d),
      2 * ∑ i : Fin d, u i * ((v j - u j) * (v i - u i) * multiMaxwellian m n u T v)) =
      2 * (u j * (n * T / m)) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      (integrable_sub_mul_sub_multiMaxwellian hm n u hT j i).const_mul (u i)]
    simp only [integral_const_mul, integral_sub_mul_sub_multiMaxwellian hm n u hT,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hg₁, hg₂, zero_add]
  simp only [integral_const_mul, integral_sub_coord_mul_multiMaxwellian hm n u hT j,
    mul_zero, zero_add, integral_norm_sq_multiMaxwellian hm n u hT]
  ring

end VelocityMoments

/-! ### Section 3: Two-Maxwellian Factorization and Detailed Balance -/

section TwoMaxwellians

/-- Relative center-of-mass velocity
$\mathcal{V}(u_1, u_2) - \mathcal{V}(v, v_*)$ between bulk velocities $(u_1, u_2)$ and particle
velocities $(v, v_*)$. -/
noncomputable def collRelCenterOfMass {d : ℕ} (m₁ m₂ : ℝ)
    (u₁ u₂ v vStar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  collCenterOfMass m₁ m₂ u₁ u₂ - collCenterOfMass m₁ m₂ v vStar

/-- Unfolding identity for `collRelCenterOfMass`. -/
theorem collRelCenterOfMass_def {d : ℕ} (m₁ m₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    collRelCenterOfMass m₁ m₂ u₁ u₂ = fun v vStar ↦
      collCenterOfMass m₁ m₂ u₁ u₂ - collCenterOfMass m₁ m₂ v vStar := by rfl

@[simp, grind =]
lemma collRelCenterOfMass_apply {d : ℕ} (m₁ m₂ : ℝ)
    (u₁ u₂ v vStar : EuclideanSpace ℝ (Fin d)) :
    collRelCenterOfMass m₁ m₂ u₁ u₂ v vStar =
      collCenterOfMass m₁ m₂ u₁ u₂ - collCenterOfMass m₁ m₂ v vStar := by rfl

/-- Center-of-mass Gaussian temperature-scale denominator $\frac{2 T}{m_1 + m_2}$. -/
noncomputable def collFactorMu (m₁ m₂ T : ℝ) : ℝ := 2 * T / (m₁ + m₂)

/-- Unfolding identity for `collFactorMu`. -/
theorem collFactorMu_def (m₁ m₂ : ℝ) : collFactorMu m₁ m₂ = fun T ↦ 2 * T / (m₁ + m₂) := by rfl

@[simp, grind =]
lemma collFactorMu_apply (m₁ m₂ T : ℝ) : collFactorMu m₁ m₂ T = 2 * T / (m₁ + m₂) := by rfl

/-- Positivity of `collFactorMu` for positive masses and temperature. -/
lemma collFactorMu_pos {m₁ m₂ T : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) :
    0 < collFactorMu m₁ m₂ T := by rw [collFactorMu_apply]; positivity

/-- Relative-velocity Gaussian temperature-scale denominator
$\frac{2 (m_1 + m_2) T}{m_1 m_2}$. -/
noncomputable def collFactorGamma (m₁ m₂ T : ℝ) : ℝ :=
  2 * (m₁ + m₂) * T / (m₁ * m₂)

/-- Unfolding identity for `collFactorGamma`. -/
theorem collFactorGamma_def (m₁ m₂ : ℝ) :
    collFactorGamma m₁ m₂ = fun T ↦ 2 * (m₁ + m₂) * T / (m₁ * m₂) := by rfl

@[simp, grind =]
lemma collFactorGamma_apply (m₁ m₂ T : ℝ) :
    collFactorGamma m₁ m₂ T = 2 * (m₁ + m₂) * T / (m₁ * m₂) := by rfl

/-- Positivity of `collFactorGamma` for positive masses and temperature. -/
lemma collFactorGamma_pos {m₁ m₂ T : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : 0 < T) :
    0 < collFactorGamma m₁ m₂ T := by rw [collFactorGamma_apply]; positivity

/-- Normalization prefactor $n_1 n_2 (m_1 m_2)^{d / 2} / (2 \pi T)^d$ of the product of two
equal-temperature Maxwellians. -/
noncomputable def collMaxwellianProdConst (d : ℕ) (m₁ m₂ n₁ n₂ T : ℝ) : ℝ :=
  n₁ * n₂ * (m₁ * m₂) ^ ((d : ℝ) / 2) / (2 * Real.pi * T) ^ d

/-- Unfolding identity for `collMaxwellianProdConst`. -/
theorem collMaxwellianProdConst_def (d : ℕ) (m₁ m₂ n₁ n₂ : ℝ) :
    collMaxwellianProdConst d m₁ m₂ n₁ n₂ = fun T ↦
      n₁ * n₂ * (m₁ * m₂) ^ ((d : ℝ) / 2) / (2 * Real.pi * T) ^ d := by rfl

@[simp, grind =]
lemma collMaxwellianProdConst_apply (d : ℕ) (m₁ m₂ n₁ n₂ T : ℝ) :
    collMaxwellianProdConst d m₁ m₂ n₁ n₂ T =
      n₁ * n₂ * (m₁ * m₂) ^ ((d : ℝ) / 2) / (2 * Real.pi * T) ^ d := by rfl

/-- Positivity of `collMaxwellianProdConst` for positive masses, densities, and temperature. -/
lemma collMaxwellianProdConst_pos (d : ℕ) {m₁ m₂ n₁ n₂ T : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hT : 0 < T) :
    0 < collMaxwellianProdConst d m₁ m₂ n₁ n₂ T := by
  rw [collMaxwellianProdConst_apply]; positivity

private lemma weighted_norm_sq_split {d : ℕ} (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    m₁ * ‖x‖ ^ 2 + m₂ * ‖y‖ ^ 2 =
      (m₁ + m₂) * ‖collCenterOfMass m₁ m₂ x y‖ ^ 2 + collReducedMass m₁ m₂ * ‖x - y‖ ^ 2 := by
  have h1 : ‖collCenterOfMass m₁ m₂ x y‖ ^ 2 =
      (m₁ / (m₁ + m₂)) ^ 2 * ‖x‖ ^ 2 + 2 * (m₁ / (m₁ + m₂)) * (m₂ / (m₁ + m₂)) * inner ℝ x y +
        (m₂ / (m₁ + m₂)) ^ 2 * ‖y‖ ^ 2 := by
    rw [collCenterOfMass_def, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      conj_trivial]
    ring
  rw [h1, norm_sub_sq_real, collReducedMass_def]; field_simp [hm]; ring

/-- Center-of-mass / relative-velocity Gaussian factorization of two equal-temperature
multi-species Maxwellians for $m_1, m_2, T > 0$. -/
theorem multiMaxwellian_mul_eq_exp_centerOfMass_sub {d : ℕ} {m₁ m₂ : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (n₁ n₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    (v vStar : EuclideanSpace ℝ (Fin d)) :
    multiMaxwellian m₁ n₁ u₁ T v * multiMaxwellian m₂ n₂ u₂ T vStar =
      collMaxwellianProdConst d m₁ m₂ n₁ n₂ T *
        Real.exp (-‖collRelCenterOfMass m₁ m₂ u₁ u₂ v vStar‖ ^ 2 / collFactorMu m₁ m₂ T -
          ‖(v - vStar) - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T) := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  have h2πT : 0 < 2 * Real.pi * T := by positivity
  have hpref : (m₁ / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) *
        (m₂ / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) =
      (m₁ * m₂) ^ ((d : ℝ) / 2) / (2 * Real.pi * T) ^ d := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (m₁ / (2 * Real.pi * T)) * (m₂ / (2 * Real.pi * T)) =
        (m₁ * m₂) / (2 * Real.pi * T) ^ 2 by ring,
      Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 * Real.pi * T) 2, ← Real.rpow_mul h2πT.le,
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hcm : collRelCenterOfMass m₁ m₂ u₁ u₂ v vStar =
      -collCenterOfMass m₁ m₂ (v - u₁) (vStar - u₂) := by
    rw [collRelCenterOfMass_apply]; ext i
    simp only [collCenterOfMass_def, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hexp : Real.exp (-(m₁ / (2 * T)) * ‖v - u₁‖ ^ 2) *
        Real.exp (-(m₂ / (2 * T)) * ‖vStar - u₂‖ ^ 2) =
      Real.exp (-‖collRelCenterOfMass m₁ m₂ u₁ u₂ v vStar‖ ^ 2 / collFactorMu m₁ m₂ T -
        ‖(v - vStar) - (u₁ - u₂)‖ ^ 2 / collFactorGamma m₁ m₂ T) := by
    rw [← Real.exp_add]; congr 1
    rw [hcm, norm_neg, show (v - vStar) - (u₁ - u₂) = (v - u₁) - (vStar - u₂) by abel,
      collFactorMu_apply, collFactorGamma_apply]
    have hsplit := weighted_norm_sq_split m₁ m₂ hm (v - u₁) (vStar - u₂)
    rw [collReducedMass_def] at hsplit
    have hdiv : -(m₁ * ‖v - u₁‖ ^ 2 + m₂ * ‖vStar - u₂‖ ^ 2) / (2 * T) =
        -‖collCenterOfMass m₁ m₂ (v - u₁) (vStar - u₂)‖ ^ 2 / (2 * T / (m₁ + m₂)) -
          ‖(v - u₁) - (vStar - u₂)‖ ^ 2 / (2 * (m₁ + m₂) * T / (m₁ * m₂)) := by
      rw [hsplit]; field_simp [hm, hm₁.ne', hm₂.ne', hT.ne']; ring
    linarith [show -(m₁ / (2 * T)) * ‖v - u₁‖ ^ 2 + -(m₂ / (2 * T)) * ‖vStar - u₂‖ ^ 2 =
        -(m₁ * ‖v - u₁‖ ^ 2 + m₂ * ‖vStar - u₂‖ ^ 2) / (2 * T) by ring]
  rw [multiMaxwellian_apply, multiMaxwellian_apply, collMaxwellianProdConst_apply]
  calc
    _ = n₁ * n₂ * ((m₁ / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) *
          (m₂ / (2 * Real.pi * T)) ^ ((d : ℝ) / 2)) *
          (Real.exp (-(m₁ / (2 * T)) * ‖v - u₁‖ ^ 2) *
            Real.exp (-(m₂ / (2 * T)) * ‖vStar - u₂‖ ^ 2)) := by ring
    _ = _ := by rw [hpref, hexp]; ring

private lemma multiMaxwellian_mul_eq_of_weighted_norm_sq {d : ℕ} (m₁ m₂ n₁ n₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (v₁' v₂' v₁ v₂ : EuclideanSpace ℝ (Fin d))
    (hnorm : m₁ * ‖v₁' - u‖ ^ 2 + m₂ * ‖v₂' - u‖ ^ 2 =
      m₁ * ‖v₁ - u‖ ^ 2 + m₂ * ‖v₂ - u‖ ^ 2) :
    multiMaxwellian m₁ n₁ u T v₁' * multiMaxwellian m₂ n₂ u T v₂' =
      multiMaxwellian m₁ n₁ u T v₁ * multiMaxwellian m₂ n₂ u T v₂ := by
  have hexp : Real.exp (-(m₁ / (2 * T)) * ‖v₁' - u‖ ^ 2) *
        Real.exp (-(m₂ / (2 * T)) * ‖v₂' - u‖ ^ 2) =
      Real.exp (-(m₁ / (2 * T)) * ‖v₁ - u‖ ^ 2) *
        Real.exp (-(m₂ / (2 * T)) * ‖v₂ - u‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    linear_combination -(1 / (2 * T)) * hnorm
  simp only [multiMaxwellian_apply]
  linear_combination (n₁ * (m₁ / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) *
    (n₂ * (m₂ / (2 * Real.pi * T)) ^ ((d : ℝ) / 2))) * hexp

/-- Detailed balance in the $\sigma$-representation at common bulk velocity $u$ and
temperature $T$:
$M_{m_1, n_1, u, T}(v'_\sigma) M_{m_2, n_2, u, T}(v'_{*,\sigma}) =
M_{m_1, n_1, u, T}(v) M_{m_2, n_2, u, T}(v_*)$ whenever $m_1 + m_2 \neq 0$ and
$\lVert \sigma \rVert = 1$. -/
theorem multiMaxwellian_mul_multiSigmaPostVel_eq {d : ℕ} (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (n₁ n₂ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (v vStar : EuclideanSpace ℝ (Fin d))
    {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    multiMaxwellian m₁ n₁ u T (multiSigmaPostVel m₁ m₂ v vStar σ) *
        multiMaxwellian m₂ n₂ u T (multiSigmaPostVelStar m₁ m₂ v vStar σ) =
      multiMaxwellian m₁ n₁ u T v * multiMaxwellian m₂ n₂ u T vStar := by
  refine multiMaxwellian_mul_eq_of_weighted_norm_sq m₁ m₂ n₁ n₂ u T _ _ v vStar ?_
  have hcm : collCenterOfMass m₁ m₂ v vStar - u =
      collCenterOfMass m₁ m₂ (v - u) (vStar - u) := by
    ext i; simp only [collCenterOfMass_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; field_simp [hm]; ring
  have hv1 : multiSigmaPostVel m₁ m₂ v vStar σ - u =
      multiSigmaPostVel m₁ m₂ (v - u) (vStar - u) σ := by
    simp only [multiSigmaPostVel_apply, add_sub_right_comm, hcm, sub_sub_sub_cancel_right]
  have hv2 : multiSigmaPostVelStar m₁ m₂ v vStar σ - u =
      multiSigmaPostVelStar m₁ m₂ (v - u) (vStar - u) σ := by
    simp only [multiSigmaPostVelStar_apply, sub_right_comm, hcm, sub_sub_sub_cancel_right]
  rw [hv1, hv2]
  exact multiSigmaPostVel_weighted_norm_sq m₁ m₂ hm (v - u) (vStar - u) hσ

/-- Detailed balance in the $\omega$-representation at common bulk velocity $u$ and
temperature $T$:
$M_{m_1, n_1, u, T}(v'_\omega) M_{m_2, n_2, u, T}(v'_{*,\omega}) =
M_{m_1, n_1, u, T}(v) M_{m_2, n_2, u, T}(v_*)$ whenever $m_1 + m_2 \neq 0$ and
$\lVert \omega \rVert = 1$. -/
theorem multiMaxwellian_mul_multiElasticPostVel_eq {d : ℕ} (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (n₁ n₂ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (v vStar : EuclideanSpace ℝ (Fin d))
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    multiMaxwellian m₁ n₁ u T (multiElasticPostVel m₁ m₂ v vStar ω) *
        multiMaxwellian m₂ n₂ u T (multiElasticPostVelStar m₁ m₂ v vStar ω) =
      multiMaxwellian m₁ n₁ u T v * multiMaxwellian m₂ n₂ u T vStar := by
  refine multiMaxwellian_mul_eq_of_weighted_norm_sq m₁ m₂ n₁ n₂ u T _ _ v vStar ?_
  have hv1 : multiElasticPostVel m₁ m₂ v vStar ω - u =
      multiElasticPostVel m₁ m₂ (v - u) (vStar - u) ω := by
    simp only [multiElasticPostVel_apply, sub_sub_sub_cancel_right]; abel
  have hv2 : multiElasticPostVelStar m₁ m₂ v vStar ω - u =
      multiElasticPostVelStar m₁ m₂ (v - u) (vStar - u) ω := by
    simp only [multiElasticPostVelStar_apply, sub_sub_sub_cancel_right]; abel
  rw [hv1, hv2]
  exact multiElasticPostVel_weighted_norm_sq m₁ m₂ hm (v - u) (vStar - u) hω

end TwoMaxwellians

end PaperLib.Analysis.PDE.MultiSpeciesBoltzmann
