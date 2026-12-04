module

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Positive-Definite Gaussian Integrals, Laplace's Method, and Free Energy

Foundational multivariate Laplace theory on `EuclideanSpace ℝ (Fin d)`:
1. Spectral coercivity, Bochner integrability, and exact evaluation of multivariate
   positive-definite Gaussian integrals
   $\int_{\mathbb{R}^d} \exp(-\frac{1}{2}\langle x, H x\rangle)\,\mathrm{d}x
   = (2\pi)^{d/2} / \sqrt{\det H}$, plus scaling for isotropic norm-power Gaussian moments.
2. Monotonicity of Laplace integrability above a base exponent $\sigma_0$, local quadratic Taylor
   coercivity, and leading-order multivariate Laplace asymptotics (`tendsto_laplace_euclidean`,
   `isEquivalent_integral_mul_exp_neg_mul_euclidean`, `isEquivalent_laplace_euclidean`).
3. Logarithmic free-energy expansion (`isBigO_neg_inv_mul_log_laplace_euclidean`) and eventual
   strict underestimate (`eventually_neg_inv_mul_log_laplace_lt`) in positive dimension $d \ge 1$.
4. Self-normalized Laplace ratio phase-weighted integrability (`integrable_mul_exp_neg_mul_of_lt`),
   variational lower bounds (`le_div_integral_exp_neg_mul`, `lt_div_integral_exp_neg_mul`), and
   unconditional ratio convergence (`tendsto_div_integral_exp_neg_mul`,
   `isEquivalent_div_integral_exp_neg_mul`).

## Main declarations

- `Asymptotics.integrable_exp_neg_half_quadForm`, `Asymptotics.integral_exp_neg_half_quadForm`,
  `Asymptotics.integrable_exp_neg_mul_quadForm`, `Asymptotics.integral_exp_neg_mul_quadForm`.
- `Asymptotics.integrable_mul_exp_neg_mul_of_ge`, `Asymptotics.integrable_exp_neg_mul_of_ge`,
  `Asymptotics.tendsto_laplace_euclidean`, `Asymptotics.isEquivalent_laplace_euclidean`,
  `Asymptotics.isEquivalent_integral_mul_exp_neg_mul_euclidean`.
- `Asymptotics.isBigO_neg_inv_mul_log_laplace_euclidean`,
  `Asymptotics.eventually_neg_inv_mul_log_laplace_lt`.
- `Asymptotics.integrable_mul_exp_neg_mul_of_lt`, `Asymptotics.le_div_integral_exp_neg_mul`,
  `Asymptotics.lt_div_integral_exp_neg_mul`, `Asymptotics.tendsto_div_integral_exp_neg_mul`,
  `Asymptotics.isEquivalent_div_integral_exp_neg_mul`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Asymptotics

/-! ### 1. Multivariate Positive-Definite Gaussian Integral -/

section GaussianQuadForm

private lemma matVecMul_eigenvectorBasis {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (j : Fin d) :
    EuclideanGeometry.matVecMul H (hH.eigenvectorBasis j) =
      hH.eigenvalues j • hH.eigenvectorBasis j := by
  ext i; simpa [EuclideanGeometry.matVecMul_apply, Matrix.mulVec, dotProduct] using
    congrFun (hH.mulVec_eigenvectorBasis j) i

private lemma inner_eigenvectorBasis_repr_symm_matVecMul {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪hH.eigenvectorBasis.repr.symm y,
      EuclideanGeometry.matVecMul H (hH.eigenvectorBasis.repr.symm y)⟫_ℝ =
      ∑ i : Fin d, hH.eigenvalues i * (y i) ^ 2 := by
  let b := hH.eigenvectorBasis
  have hrepr : b.repr.symm y = ∑ i : Fin d, y i • b i := (b.sum_repr_symm y).symm
  have hmv : EuclideanGeometry.matVecMul H (b.repr.symm y) =
      ∑ j : Fin d, (y j * hH.eigenvalues j) • b j := by
    rw [hrepr, EuclideanGeometry.matVecMul_def, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, ← EuclideanGeometry.matVecMul_def, matVecMul_eigenvectorBasis hH j, smul_smul]
  rw [hmv, hrepr, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm : ∀ j : Fin d, ⟪y i • b i, (y j * hH.eigenvalues j) • b j⟫_ℝ =
      if i = j then hH.eigenvalues i * (y i) ^ 2 else 0 := fun j ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs with hij <;> [subst hij; skip] <;> ring
  simp [hterm]

lemma exists_pos_quadForm_bounds {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      c₀ * ‖x‖ ^ 2 ≤ ⟪x, EuclideanGeometry.matVecMul H x⟫_ℝ ∧
        ⟪x, EuclideanGeometry.matVecMul H x⟫_ℝ ≤ C₀ * ‖x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, 1, one_pos, one_pos, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
    refine ⟨Finset.univ.inf' hne hH.1.eigenvalues, Finset.univ.sup' hne hH.1.eigenvalues,
      (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hH.eigenvalues_pos i,
      lt_of_lt_of_le (hH.eigenvalues_pos ⟨0, hd⟩) (Finset.le_sup' _ (Finset.mem_univ _)),
      fun x ↦ ?_⟩
    let b := hH.1.eigenvectorBasis; let y := b.repr x
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (y i) ▸ sq_abs (y i)
    have hinner : ⟪x, EuclideanGeometry.matVecMul H x⟫_ℝ =
        ∑ i : Fin d, hH.1.eigenvalues i * (y i) ^ 2 := by
      conv_lhs => rw [← b.repr.symm_apply_apply x]
      exact inner_eigenvectorBasis_repr_symm_matVecMul hH.1 y
    rw [hnorm, hinner, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)⟩

/-- For a positive-definite $d \times d$ real matrix $H$,
$x \mapsto \exp\bigl(-\frac{1}{2}\langle x, H x\rangle\bigr)$ is Bochner integrable on
$\mathbb{R}^d$. -/
theorem integrable_exp_neg_half_quadForm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2) * ⟪x, EuclideanGeometry.matVecMul H x⟫_ℝ)) := by
  let b := hH.1.eigenvectorBasis
  rw [← b.repr.symm.measurePreserving.integrable_comp_emb
    b.repr.symm.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  refine (Integrable.fintype_prod fun i : Fin d ↦
    integrable_exp_neg_mul_sq (half_pos (hH.eigenvalues_pos i))).congr
    (Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply, MeasurableEquiv.coe_toLp]
  rw [← Real.exp_sum, inner_eigenvectorBasis_repr_symm_matVecMul hH.1, Finset.mul_sum]
  exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- **Multivariate Positive-Definite Gaussian Integral.** For a positive-definite $d \times d$
real matrix $H$,
$\int_{\mathbb{R}^d} \exp\bigl(-\frac{1}{2}\langle x, H x\rangle\bigr)\,\mathrm{d}x
= (2\pi)^{d/2} / \sqrt{\det H}$. -/
theorem integral_exp_neg_half_quadForm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      Real.exp (-(1 / 2) * ⟪x, EuclideanGeometry.matVecMul H x⟫_ℝ)) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det := by
  let b := hH.1.eigenvectorBasis; let μ := hH.1.eigenvalues
  rw [← b.repr.symm.measurePreserving.integral_comp b.repr.symm.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have heq : (fun v : Fin d → ℝ ↦
      Real.exp (-(1 / 2) * ⟪b.repr.symm (WithLp.toLp 2 v),
        EuclideanGeometry.matVecMul H (b.repr.symm (WithLp.toLp 2 v))⟫_ℝ)) =
      fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(μ i / 2) * (v i) ^ 2) := by
    ext v; rw [← Real.exp_sum, inner_eigenvectorBasis_repr_symm_matVecMul hH.1, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ]; ring)
  change (∫ v : Fin d → ℝ,
      Real.exp (-(1 / 2) * ⟪b.repr.symm (WithLp.toLp 2 v),
        EuclideanGeometry.matVecMul H (b.repr.symm (WithLp.toLp 2 v))⟫_ℝ)) = _
  rw [heq, integral_fintype_prod_volume_eq_prod
    (f := fun i (t : ℝ) ↦ Real.exp (-(μ i / 2) * t ^ 2))]
  have h1d : ∀ i : Fin d, (∫ t : ℝ, Real.exp (-(μ i / 2) * t ^ 2)) =
      Real.sqrt (2 * Real.pi) / Real.sqrt (μ i) := fun i ↦ by
    have hμ : 0 < μ i := hH.eigenvalues_pos i
    rw [integral_gaussian (μ i / 2), show Real.pi / (μ i / 2) = (2 * Real.pi) / μ i by ring,
      Real.sqrt_div (by positivity)]
  simp_rw [h1d, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnum : Real.sqrt (2 * Real.pi) ^ d = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hdet : H.det = ∏ x : Fin d, μ x := by simpa [μ] using hH.1.det_eq_prod_eigenvalues
  rw [hnum, hdet, Real.sqrt_prod _ fun i _ ↦ (hH.eigenvalues_pos i).le]

/-- For a positive-definite $d \times d$ real matrix $H$ and $\lambda > 0$,
$x \mapsto \exp\bigl(-\frac{\lambda}{2}\langle x, H x\rangle\bigr)$ is Bochner integrable on
$\mathbb{R}^d$. -/
theorem integrable_exp_neg_mul_quadForm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-lam * ((1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul H x⟫_ℝ))) :=
  (integrable_exp_neg_half_quadForm (hH.smul hlam)).congr (Eventually.of_forall fun x ↦ by
    simp only [EuclideanGeometry.smul_matVecMul, real_inner_smul_right]; ring_nf)

/-- For a positive-definite $d \times d$ real matrix $H$ and $\lambda > 0$,
$\int_{\mathbb{R}^d} \exp\bigl(-\frac{\lambda}{2}\langle x, H x\rangle\bigr)\,\mathrm{d}x
= (2\pi / \lambda)^{d/2} / \sqrt{\det H}$. -/
theorem integral_exp_neg_mul_quadForm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      Real.exp (-lam * ((1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul H x⟫_ℝ))) =
      (2 * Real.pi / lam) ^ ((d : ℝ) / 2) / Real.sqrt H.det := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-lam * ((1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul H x⟫_ℝ))) =
      fun x ↦ Real.exp (-(1 / 2) * ⟪x, EuclideanGeometry.matVecMul (lam • H) x⟫_ℝ) := by
    ext x; simp only [EuclideanGeometry.smul_matVecMul, real_inner_smul_right]; ring_nf
  rw [heq, integral_exp_neg_half_quadForm (hH.smul hlam), Matrix.det_smul, Fintype.card_fin,
    Real.sqrt_mul (pow_nonneg hlam.le d), Real.sqrt_eq_rpow (lam ^ d), ← Real.rpow_natCast lam d,
    ← Real.rpow_mul hlam.le, div_mul_eq_div_div,
    show (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring, ← Real.div_rpow (by positivity) hlam.le]

lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖ ^ 2)) :=
  (integrable_exp_neg_half_quadForm
    ((Matrix.PosDef.one (n := Fin d)).smul (by positivity : 0 < 2 * c))).congr
    (Eventually.of_forall fun x ↦ by
      simp only [EuclideanGeometry.smul_matVecMul, EuclideanGeometry.matVecMul_one,
        real_inner_smul_right, real_inner_self_eq_norm_sq]; ring_nf)

lemma integrable_norm_pow_mul_exp_neg_mul_norm_sq {d : ℕ} (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-c * ‖x‖ ^ 2)) := by
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (k : ℝ) * Real.exp (-(c / 2) * t ^ 2)) atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos hc) (k : ℝ)).trans_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ ↦ t ^ k * Real.exp (-(c / 2) * t ^ 2)) (s := Icc 0 (max R 0))
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ k * Real.exp (-(c / 2) * t ^ 2)).continuousOn)
  have hbd : ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-(c / 2) * t ^ 2) ≤ max M 1 := fun t ht ↦ by
    rcases le_or_gt t (max R 0) with htR | htR
    · have hm := hM t ⟨ht, htR⟩
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le)] at hm
      exact hm.trans (le_max_left M 1)
    · have hb := mem_ball_zero_iff.mp (hR t ((le_max_left R 0).trans htR.le))
      rw [Real.rpow_natCast,
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le)] at hb
      exact hb.le.trans (le_max_right M 1)
  refine ((integrable_exp_neg_mul_norm_sq (d := d) (half_pos hc)).const_mul (max M 1)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le),
    show -c * ‖x‖ ^ 2 = -(c / 2) * ‖x‖ ^ 2 + -(c / 2) * ‖x‖ ^ 2 by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbd ‖x‖ (norm_nonneg x)) (Real.exp_pos _).le

lemma integral_norm_pow_mul_exp_neg_mul_lam_norm_sq {d : ℕ} (k : ℕ) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) :
    (∫ q : EuclideanSpace ℝ (Fin d), ‖q‖ ^ k * Real.exp (-c * lam * ‖q‖ ^ 2)) =
      lam ^ (-(d : ℝ) / 2 - (k : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ k * Real.exp (-c * ‖y‖ ^ 2) := by
  let r := Real.sqrt lam; have hr : 0 < r := Real.sqrt_pos.mpr hlam
  have hcomp := (volume : Measure (EuclideanSpace ℝ (Fin d))).integral_comp_smul
    (fun q : EuclideanSpace ℝ (Fin d) ↦ ‖q‖ ^ k * Real.exp (-c * lam * ‖q‖ ^ 2)) r⁻¹
  rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hr d), smul_eq_mul] at hcomp
  have hrpow : ∀ m : ℕ, ((Real.sqrt lam)⁻¹) ^ m = lam ^ (-(m : ℝ) / 2) := fun m ↦ by
    rw [inv_pow, ← Real.rpow_natCast (Real.sqrt lam) m, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hlam.le, ← Real.rpow_neg hlam.le]; congr 1; ring
  have hcongr : (∫ x : EuclideanSpace ℝ (Fin d),
      ‖r⁻¹ • x‖ ^ k * Real.exp (-c * lam * ‖r⁻¹ • x‖ ^ 2)) =
      lam ^ (-(k : ℝ) / 2) * ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ k * Real.exp (-c * ‖y‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [r]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, mul_pow,
      inv_pow (Real.sqrt lam) 2, Real.sq_sqrt hlam.le, hrpow k,
      show -c * lam * (lam⁻¹ * ‖y‖ ^ 2) = -c * ‖y‖ ^ 2 by field_simp [hlam.ne'], mul_assoc]
  have hmul := congrArg (fun z ↦ r⁻¹ ^ d * z) hcomp
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul] at hmul
  rw [← hmul, show r⁻¹ ^ d = lam ^ (-(d : ℝ) / 2) from hrpow d, hcongr, ← mul_assoc,
    ← Real.rpow_add hlam]
  exact congrArg (· * _) (by congr 1; ring)

end GaussianQuadForm

/-! ### 2. Leading-Order Multivariate Laplace's Method on `EuclideanSpace ℝ (Fin d)` -/

section LeadingOrderLaplace

/-- If $p_*$ is a global minimizer of a measurable phase $\varphi$ and
$p \mapsto h(p)\mathrm{e}^{-\sigma_0 \varphi(p)}$ is integrable, then
$p \mapsto h(p)\mathrm{e}^{-\lambda \varphi(p)}$ is integrable for every $\lambda \ge \sigma_0$. -/
theorem integrable_mul_exp_neg_mul_of_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ h : α → ℝ} {pStar : α} {σ₀ lam : ℝ} (hφ_meas : Measurable φ) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p)) μ) (hlam : σ₀ ≤ lam) :
    Integrable (fun p ↦ h p * Real.exp (-lam * φ p)) μ := by
  have hbd : ∀ᵐ p ∂μ, ‖Real.exp (-(lam - σ₀) * φ p)‖ ≤ Real.exp (-(lam - σ₀) * φ pStar) :=
    Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]; nlinarith [hφ_min p]
  refine (hh_int.bdd_mul ((hφ_meas.const_mul (-(lam - σ₀))).exp).aestronglyMeasurable hbd).congr
    (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- If $p_*$ is a global minimizer of a measurable phase $\varphi$ and
$\mathrm{e}^{-\sigma_0 \varphi}$ is integrable, then $\mathrm{e}^{-\lambda \varphi}$ is integrable
for every $\lambda \ge \sigma_0$. -/
theorem integrable_exp_neg_mul_of_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} {pStar : α} {σ₀ lam : ℝ} (hφ_meas : Measurable φ) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p)) μ) (hlam : σ₀ ≤ lam) :
    Integrable (fun p ↦ Real.exp (-lam * φ p)) μ := by
  simpa using integrable_mul_exp_neg_mul_of_ge hφ_meas hφ_min
    (h := fun _ ↦ (1 : ℝ)) (by simpa using hφ_int) hlam

lemma iteratedFDeriv_two_eq_inner_matVecMul_euclideanHessian {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) (q : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 φ x (fun _ : Fin 2 ↦ q) =
      ⟪q, EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ x) q⟫_ℝ := by
  let L :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
  have hg : DifferentiableAt ℝ (gradient φ) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
      |>.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hcomp : fderiv ℝ φ = L ∘ gradient φ := by
    ext y z
    change (fderiv ℝ φ y) z =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient φ y)) z
    rw [toDual_gradient]
  have hfd : HasFDerivAt (fderiv ℝ φ) (L.comp (fderiv ℝ (gradient φ) x)) x := by
    rw [hcomp]; exact L.hasFDerivAt.comp x hg.hasFDerivAt
  rw [iteratedFDeriv_two_apply, hfd.fderiv]
  change ⟪fderiv ℝ (gradient φ) x q, q⟫_ℝ = _
  rw [EuclideanGeometry.fderiv_gradient_eq_matVecMul_euclideanHessian hg q, real_inner_comm]

private lemma taylor_two_peano_and_coercive {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} (hφ_C2 : ContDiffAt ℝ 2 φ pStar)
    (hφ_min : ∀ p, φ pStar ≤ φ p) (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) :
    ((fun q ↦ φ (pStar + q) - φ pStar -
        (1 / 2 : ℝ) *
          ⟪q, EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ pStar) q⟫_ℝ)
      =o[𝓝 0] fun q ↦ ‖q‖ ^ 2) ∧
      ∃ δ > 0, ∃ c₀ > 0, ∀ q : EuclideanSpace ℝ (Fin d),
        ‖q‖ < δ → c₀ * ‖q‖ ^ 2 ≤ φ (pStar + q) - φ pStar := by
  have hfderiv0 : fderiv ℝ φ pStar = 0 := IsLocalMin.fderiv_eq_zero (Eventually.of_forall hφ_min)
  have hcont_d2 : ContinuousAt (iteratedFDeriv ℝ 2 φ) pStar :=
    (hφ_C2.iteratedFDeriv_right (i := 2) (m := 0) (by simp)).continuousAt
  obtain ⟨r₁, hr₁, hball_C2⟩ := Metric.eventually_nhds_iff.mp (hφ_C2.eventually (by simp))
  have hrem_bound : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ q : EuclideanSpace ℝ (Fin d), ‖q‖ < δ →
      |φ (pStar + q) - φ pStar - (1 / 2 : ℝ) *
        ⟪q, EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ pStar) q⟫_ℝ| ≤
      ε * ‖q‖ ^ 2 := by
    intro ε hε
    obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.continuousAt_iff.mp hcont_d2 ε hε
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq ↦ ?_⟩
    have hq₁ : ‖q‖ < r₁ := hq.trans_le (min_le_left _ _)
    have hq₂ : ‖q‖ < r₂ := hq.trans_le (min_le_right _ _)
    have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, dist (pStar + t • q) pStar < r₁ := fun t ht ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg q) ht.2).trans_lt hq₁
    have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1)
      (fun t ht ↦ (hball_C2 (hseg_ball t ht) : ContDiffAt ℝ (1 + 1) φ (pStar + t • q)))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, Nat.factorial_one,
      iteratedFDeriv_one_apply, hfderiv0, zero_apply, pow_one, smul_eq_mul, one_mul,
      add_zero] at htaylor
    have hint_half : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
    have hcont_seg : ContinuousOn
        (fun t : ℝ ↦ (1 - t) * iteratedFDeriv ℝ 2 φ (pStar + t • q) (fun _ ↦ q))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]; intro t ht
      have hc := ((hball_C2 (hseg_ball t ht)).iteratedFDeriv_right (i := 2) (m := 0)
        (by simp)).continuousAt
      exact (continuousOn_const.sub continuousOn_id t ht).mul
        ((hc.comp (x := t) (by fun_prop)).continuousWithinAt.eval_const _)
    have hdiff_eq : φ (pStar + q) - φ pStar - (1 / 2 : ℝ) *
        ⟪q, EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ pStar) q⟫_ℝ =
        ∫ t in (0 : ℝ)..1, (1 - t) * (iteratedFDeriv ℝ 2 φ (pStar + t • q) (fun _ ↦ q) -
          iteratedFDeriv ℝ 2 φ pStar (fun _ ↦ q)) := by
      rw [htaylor, ← iteratedFDeriv_two_eq_inner_matVecMul_euclideanHessian hφ_C2 q, ← hint_half,
        ← intervalIntegral.integral_mul_const]
      have hconst_int : IntervalIntegrable
          (fun t : ℝ ↦ (1 - t) * iteratedFDeriv ℝ 2 φ pStar (fun _ ↦ q)) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      convert (intervalIntegral.integral_sub hcont_seg.intervalIntegrable hconst_int).symm using 1
      · norm_num
      · exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hdiff_eq, ← Real.norm_eq_abs]
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖(1 - t) * (iteratedFDeriv ℝ 2 φ (pStar + t • q)
        (fun _ ↦ q) - iteratedFDeriv ℝ 2 φ pStar (fun _ ↦ q))‖ ≤ ε * ‖q‖ ^ 2 := by
      rw [Set.uIoc_of_le zero_le_one]; intro t ht
      rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      have hdist : dist (pStar + t • q) pStar < r₂ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg q) ht.2).trans_lt hq₂
      have hop : ‖iteratedFDeriv ℝ 2 φ (pStar + t • q) - iteratedFDeriv ℝ 2 φ pStar‖ < ε := by
        simpa [dist_eq_norm] using hr₂_bd hdist
      have heval := (iteratedFDeriv ℝ 2 φ (pStar + t • q) -
        iteratedFDeriv ℝ 2 φ pStar).le_opNorm (fun _ : Fin 2 ↦ q)
      simp only [sub_apply, Fin.prod_const, sq] at heval ⊢
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans
        (heval.trans (mul_le_mul_of_nonneg_right hop.le
          (mul_nonneg (norm_nonneg q) (norm_nonneg q))))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hpeano : (fun q ↦ φ (pStar + q) - φ pStar - (1 / 2 : ℝ) *
      ⟪q, EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ pStar) q⟫_ℝ)
      =o[𝓝 0] fun q ↦ ‖q‖ ^ 2 := by
    rw [isLittleO_iff]; intro c hc
    obtain ⟨δ, hδ, hbd⟩ := hrem_bound hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hδ] with q hq
    simpa [Real.norm_eq_abs] using hbd q (mem_ball_zero_iff.mp hq)
  obtain ⟨c_H, _, hc_H, -, hH_bds⟩ := exists_pos_quadForm_bounds hH
  obtain ⟨δ, hδ, hbd⟩ := hrem_bound (show 0 < c_H / 4 by positivity)
  exact ⟨hpeano, δ, hδ, c_H / 4, by positivity, fun q hq ↦ by
    linarith [(hH_bds q).1, (abs_le.mp (hbd q hq)).1]⟩

lemma tendsto_rpow_mul_exp_neg_mul_atTop_zero (s : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun lam : ℝ ↦ lam ^ s * Real.exp (-η * lam)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-u) * u ^ s) atTop (𝓝 0) :=
    (Real.Gamma_integrand_isLittleO s).trans_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  have hcomp := (h0.comp (tendsto_id.const_mul_atTop hη)).const_mul ((η ^ s)⁻¹)
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_apply, id_eq]; rw [Real.mul_rpow hη.le hlam.le]
  have hηs : η ^ s ≠ 0 := (Real.rpow_pos_of_pos hη s).ne'
  field_simp [hηs]

private lemma tendsto_laplace_tail_zero {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ δ η : ℝ} (hφ_meas : Measurable φ)
    (hφ_min : ∀ p, φ pStar ≤ φ p) (hη : 0 < η)
    (hsep : ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) :
    Tendsto (fun lam : ℝ ↦ lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ pStar) *
      ∫ p in (ball pStar δ)ᶜ, h p * Real.exp (-lam * φ p)) atTop (𝓝 0) := by
  let C_tail := Real.exp (σ₀ * φ pStar + σ₀ * η) * ∫ p, ‖h p * Real.exp (-σ₀ * φ p)‖
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_zero ((d : ℝ) / 2) hη).const_mul C_tail
  rw [mul_zero] at h0
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop (max σ₀ 0)] with lam hlam
  have hlam_pos : 0 < lam := (le_max_right σ₀ 0).trans_lt hlam
  have hlam_ge : σ₀ ≤ lam := (le_max_left σ₀ 0).trans hlam.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam_pos _),
    abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
  have hset_bd : ‖∫ p in (ball pStar δ)ᶜ, h p * Real.exp (-lam * φ p)‖ ≤
      Real.exp (-(lam - σ₀) * φ pStar - (lam - σ₀) * η) * ∫ p, ‖h p * Real.exp (-σ₀ * φ p)‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on
      (integrable_mul_exp_neg_mul_of_ge hφ_meas hφ_min hh_int hlam_ge).norm.integrableOn
      (hh_int.norm.const_mul
        (Real.exp (-(lam - σ₀) * φ pStar - (lam - σ₀) * η))).integrableOn
      measurableSet_ball.compl fun p hp ↦ ?_).trans ?_
    · have hp_sep : φ pStar + η ≤ φ p := hsep p (by simpa [mem_ball, dist_eq_norm] using hp)
      have hrew : h p * Real.exp (-lam * φ p) =
          Real.exp (-(lam - σ₀) * φ p) * (h p * Real.exp (-σ₀ * φ p)) := by
        calc h p * Real.exp (-lam * φ p)
            = h p * (Real.exp (-(lam - σ₀) * φ p) * Real.exp (-σ₀ * φ p)) := by
                rw [← Real.exp_add]; congr 2; ring
          _ = _ := by ring
      rw [hrew, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hh_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
        (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hset_bd (by positivity)).trans_eq ?_
  dsimp only [C_tail]
  have hexp : Real.exp (lam * φ pStar) * Real.exp (-(lam - σ₀) * φ pStar - (lam - σ₀) * η) =
      Real.exp (σ₀ * φ pStar + σ₀ * η) * Real.exp (-η * lam) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ pStar) *
        (Real.exp (-(lam - σ₀) * φ pStar - (lam - σ₀) * η) * ∫ p, ‖h p * Real.exp (-σ₀ * φ p)‖)
      = lam ^ ((d : ℝ) / 2) *
          (Real.exp (lam * φ pStar) * Real.exp (-(lam - σ₀) * φ pStar - (lam - σ₀) * η)) *
          ∫ p, ‖h p * Real.exp (-σ₀ * φ p)‖ := by ring
    _ = _ := by rw [hexp]; ring

private lemma tendsto_laplace_local_dct {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {H : Matrix (Fin d) (Fin d) ℝ} {δ c₀ : ℝ}
    (hφ_meas : Measurable φ) (hh_aesm : AEStronglyMeasurable h volume)
    (hh_cont : ContinuousAt h pStar) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hh_bd : ∀ q : EuclideanSpace ℝ (Fin d), ‖q‖ < δ → |h (pStar + q)| ≤ |h pStar| + 1)
    (hcoerc : ∀ q : EuclideanSpace ℝ (Fin d), ‖q‖ < δ → c₀ * ‖q‖ ^ 2 ≤ φ (pStar + q) - φ pStar)
    (hpeano : (fun q ↦ φ (pStar + q) - φ pStar -
      (1 / 2 : ℝ) * ⟪q, EuclideanGeometry.matVecMul H q⟫_ℝ) =o[𝓝 0] fun q ↦ ‖q‖ ^ 2) :
    Tendsto (fun lam : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d),
      (ball (0 : EuclideanSpace ℝ (Fin d)) (δ * Real.sqrt lam)).indicator
        (fun y ↦ h (pStar + (Real.sqrt lam)⁻¹ • y) *
          Real.exp (-lam * (φ (pStar + (Real.sqrt lam)⁻¹ • y) - φ pStar))) y) atTop
      (𝓝 (∫ y : EuclideanSpace ℝ (Fin d),
        h pStar * Real.exp (-(1 / 2) * ⟪y, EuclideanGeometry.matVecMul H y⟫_ℝ))) := by
  let E := EuclideanSpace ℝ (Fin d)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : E ↦ (|h pStar| + 1) * Real.exp (-c₀ * ‖y‖ ^ 2)) ?_ ?_
    ((integrable_exp_neg_mul_norm_sq hc₀).const_mul (|h pStar| + 1)) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hr : (Real.sqrt lam)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hlam).ne'
    have hqmp_smul : QuasiMeasurePreserving (fun y : E ↦ (Real.sqrt lam)⁻¹ • y) volume volume :=
      ⟨by fun_prop,
        by rw [Measure.map_addHaar_smul volume hr]; exact Measure.smul_absolutelyContinuous⟩
    have hqmp := (measurePreserving_add_left volume pStar).quasiMeasurePreserving.comp hqmp_smul
    exact ((hh_aesm.comp_quasiMeasurePreserving hqmp).mul
      ((((hφ_meas.comp (by fun_prop)).sub measurable_const).const_mul (-lam)).exp
        |>.aestronglyMeasurable)).indicator measurableSet_ball
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ ball (0 : E) (δ * Real.sqrt lam)
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hr_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      have hy_norm : ‖(Real.sqrt lam)⁻¹ • y‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        exact (inv_mul_lt_iff₀ hr_pos).mpr (by linarith [mem_ball_zero_iff.mp hy])
      have hc1 := hcoerc _ hy_norm
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow,
        Real.sq_sqrt hlam.le] at hc1
      have hφ_ge : c₀ * ‖y‖ ^ 2 ≤ lam * (φ (pStar + (Real.sqrt lam)⁻¹ • y) - φ pStar) := by
        calc c₀ * ‖y‖ ^ 2 = lam * (c₀ * (lam⁻¹ * ‖y‖ ^ 2)) := by field_simp [hlam.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hc1 hlam.le
      exact mul_le_mul (hh_bd _ hy_norm) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le (by positivity)
    · rw [indicator_of_notMem hy, norm_zero]; positivity
  · refine Eventually.of_forall fun y ↦ ?_
    have hsmul_zero : Tendsto (fun lam : ℝ ↦ (Real.sqrt lam)⁻¹ • y) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).smul_const y
    have hh_lim : Tendsto (fun lam : ℝ ↦ h (pStar + (Real.sqrt lam)⁻¹ • y)) atTop (𝓝 (h pStar)) :=
      hh_cont.tendsto.comp (by simpa using tendsto_const_nhds.add hsmul_zero)
    have hrem_zero : Tendsto
        (fun lam : ℝ ↦ lam * (φ (pStar + (Real.sqrt lam)⁻¹ • y) - φ pStar -
          (1 / 2 : ℝ) * ⟪(Real.sqrt lam)⁻¹ • y,
            EuclideanGeometry.matVecMul H ((Real.sqrt lam)⁻¹ • y)⟫_ℝ)) atTop (𝓝 0) := by
      rcases eq_or_ne y 0 with rfl | hy0
      · simp
      · have hlo := hpeano.comp_tendsto hsmul_zero
        rw [isLittleO_iff_tendsto'] at hlo
        · have hmul := hlo.const_mul (‖y‖ ^ 2)
          rw [mul_zero] at hmul
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
          dsimp only [Function.comp_apply]
          have hr_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow,
            Real.sq_sqrt hlam.le]
          have hy_sq : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)
          field_simp [hlam.ne', hy_sq]
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam h0
          rw [Function.comp_apply, sq_eq_zero_iff, norm_eq_zero, smul_eq_zero] at h0
          rcases h0 with h0 | h0
          · exact absurd h0 (inv_ne_zero (Real.sqrt_pos.mpr hlam).ne')
          · exact absurd h0 hy0
    have hquad_lim : Tendsto (fun lam : ℝ ↦ lam * (φ (pStar + (Real.sqrt lam)⁻¹ • y) - φ pStar))
        atTop (𝓝 ((1 / 2 : ℝ) * ⟪y, EuclideanGeometry.matVecMul H y⟫_ℝ)) := by
      have hadd := hrem_zero.add
        (tendsto_const_nhds (x := (1 / 2 : ℝ) * ⟪y, EuclideanGeometry.matVecMul H y⟫_ℝ))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hsc : (Real.sqrt lam)⁻¹ * ((Real.sqrt lam)⁻¹ * ⟪y, EuclideanGeometry.matVecMul H y⟫_ℝ) =
          lam⁻¹ * ⟪y, EuclideanGeometry.matVecMul H y⟫_ℝ := by
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hlam.le]
      rw [EuclideanGeometry.matVecMul_smul, real_inner_smul_left, real_inner_smul_right, hsc]
      field_simp [hlam.ne']; ring
    have hexp_lim : Tendsto
        (fun lam : ℝ ↦ Real.exp (-lam * (φ (pStar + (Real.sqrt lam)⁻¹ • y) - φ pStar)))
        atTop (𝓝 (Real.exp (-(1 / 2) * ⟪y, EuclideanGeometry.matVecMul H y⟫_ℝ))) := by
      have hc := (Real.continuous_exp.tendsto _).comp hquad_lim.neg
      rw [show -(1 / 2 * ⟪y, EuclideanGeometry.matVecMul H y⟫_ℝ) =
          -(1 / 2) * ⟪y, EuclideanGeometry.matVecMul H y⟫_ℝ by ring] at hc
      exact hc.congr fun lam ↦ by dsimp only [Function.comp_apply]; rw [neg_mul]
    refine (hh_lim.mul hexp_lim).congr' ?_
    filter_upwards [(Real.tendsto_sqrt_atTop.const_mul_atTop hδ).eventually
      (eventually_gt_atTop ‖y‖)] with lam hlam
    simp only [indicator_of_mem (mem_ball_zero_iff.mpr hlam)]

/-- **Leading-Order Multivariate Laplace's Method on $\mathbb{R}^d$.** Let
$\varphi \colon \mathbb{R}^d \to \mathbb{R}$ be measurable and $C^2$ at a global minimizer $p_*$
separated away from $p_*$ with positive-definite Hessian $H_\varphi(p_*)$. If $h$ is continuous at
$p_*$ and $p \mapsto h(p)\mathrm{e}^{-\sigma_0 \varphi(p)}$ is integrable, then
$\lambda^{d/2}\mathrm{e}^{\lambda \varphi(p_*)}
\int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda \varphi(p)}\,\mathrm{d}p
\to \frac{(2\pi)^{d/2}}{\sqrt{\det H_\varphi(p_*)}}\,h(p_*)$ as $\lambda \to +\infty$. -/
theorem tendsto_laplace_euclidean {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) :
    Tendsto (fun lam : ℝ ↦ lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ pStar) *
        ∫ p, h p * Real.exp (-lam * φ p)) atTop
      (𝓝 (((2 * Real.pi) ^ ((d : ℝ) / 2) /
          Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det) * h pStar)) := by
  let E := EuclideanSpace ℝ (Fin d); let H := EuclideanGeometry.euclideanHessian φ pStar
  obtain ⟨hpeano, δ₁, hδ₁, c₀, hc₀, hcoerc⟩ := taylor_two_peano_and_coercive hφ_C2 hφ_min hH
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hh_cont 1 one_pos
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨η, hη, hsep⟩ := hφ_sep δ hδ
  have hh_aesm : AEStronglyMeasurable h volume := by
    rw [show h = fun p ↦ (h p * Real.exp (-σ₀ * φ p)) * Real.exp (σ₀ * φ p) by
      ext p; rw [mul_assoc, ← Real.exp_add]; simp [neg_mul]]
    exact hh_int.aestronglyMeasurable.mul ((hφ_meas.const_mul σ₀).exp).aestronglyMeasurable
  have hh_bd : ∀ q : E, ‖q‖ < δ → |h (pStar + q)| ≤ |h pStar| + 1 := fun q hq ↦ by
    have hd2 : dist (pStar + q) pStar < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hq.trans_le (min_le_right _ _)
    linarith [Real.dist_eq (h (pStar + q)) (h pStar) ▸ hδ₂_bd hd2,
      abs_sub_abs_le_abs_sub (h (pStar + q)) (h pStar)]
  have hlocal_dct := tendsto_laplace_local_dct hφ_meas hh_aesm hh_cont hδ hc₀ hh_bd
    (fun q hq ↦ hcoerc q (hq.trans_le (min_le_left _ _))) hpeano
  rw [integral_const_mul, integral_exp_neg_half_quadForm hH, mul_comm] at hlocal_dct
  have hlocal : Tendsto (fun lam : ℝ ↦ lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ pStar) *
      ∫ p in ball pStar δ, h p * Real.exp (-lam * φ p)) atTop
      (𝓝 (((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det) * h pStar)) := by
    refine hlocal_dct.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    let r := Real.sqrt lam; have hr : 0 < r := Real.sqrt_pos.mpr hlam
    let g_p : E → ℝ := (ball pStar δ).indicator
      (fun p ↦ Real.exp (lam * φ pStar) * (h p * Real.exp (-lam * φ p)))
    have hcomp := (volume : Measure E).integral_comp_smul (fun q ↦ g_p (pStar + q)) r⁻¹
    rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos hr d), smul_eq_mul] at hcomp
    have hr_pow : r ^ d = lam ^ ((d : ℝ) / 2) := by
      dsimp only [r]
      rw [← Real.rpow_natCast (Real.sqrt lam) d, Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
      congr 1; ring
    have hF_eq : (fun y : E ↦ (ball (0 : E) (δ * Real.sqrt lam)).indicator
        (fun y ↦ h (pStar + (Real.sqrt lam)⁻¹ • y) *
          Real.exp (-lam * (φ (pStar + (Real.sqrt lam)⁻¹ • y) - φ pStar))) y) =
        fun y ↦ g_p (pStar + r⁻¹ • y) := by
      ext y; dsimp only [g_p, r]
      by_cases hy : y ∈ ball (0 : E) (δ * Real.sqrt lam)
      · have hp : pStar + (Real.sqrt lam)⁻¹ • y ∈ ball pStar δ := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
          exact (inv_mul_lt_iff₀ hr).mpr (by linarith [mem_ball_zero_iff.mp hy])
        rw [indicator_of_mem hy, indicator_of_mem hp, ← mul_assoc,
          mul_comm (Real.exp (lam * φ pStar)) (h _), mul_assoc, ← Real.exp_add]; congr 2; ring
      · have hp : pStar + (Real.sqrt lam)⁻¹ • y ∉ ball pStar δ := fun hp_in ↦ hy <| by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hp_in
          exact mem_ball_zero_iff.mpr (by linarith [(inv_mul_lt_iff₀ hr).mp hp_in])
        rw [indicator_of_notMem hy, indicator_of_notMem hp]
    rw [hF_eq, hcomp, hr_pow, integral_add_left_eq_self g_p pStar]
    dsimp only [g_p]; rw [integral_indicator measurableSet_ball, integral_const_mul, ← mul_assoc]
  have hsum := hlocal.add (tendsto_laplace_tail_zero hφ_meas hφ_min hη hsep hh_int)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (max σ₀ 0)] with lam hlam
  rw [← mul_add, integral_add_compl measurableSet_ball
    (integrable_mul_exp_neg_mul_of_ge hφ_meas hφ_min hh_int ((le_max_left _ _).trans hlam.le))]

/-- **Multivariate Laplace's Method (unscaled asymptotic equivalence).** Under the hypotheses of
`tendsto_laplace_euclidean` with $h(p_*) \ne 0$,
$\int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda \varphi(p)}\,\mathrm{d}p \sim
(2\pi)^{d/2} (\det H_\varphi(p_*))^{-1/2} \lambda^{-d/2}\mathrm{e}^{-\lambda \varphi(p_*)} h(p_*)$
as $\lambda \to +\infty$. -/
theorem isEquivalent_integral_mul_exp_neg_mul_euclidean {d : ℕ}
    {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) (hh0 : h pStar ≠ 0) :
    (fun lam : ℝ ↦ ∫ p, h p * Real.exp (-lam * φ p)) ~[atTop]
      (fun lam : ℝ ↦ ((2 * Real.pi) ^ ((d : ℝ) / 2) /
          Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det) *
        lam ^ (-((d : ℝ) / 2)) * Real.exp (-lam * φ pStar) * h pStar) := by
  let C := (2 * Real.pi) ^ ((d : ℝ) / 2) /
    Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.sqrt_pos.mpr hH.det_pos)
  have hne : ∀ᶠ lam : ℝ in atTop,
      C * lam ^ (-((d : ℝ) / 2)) * Real.exp (-lam * φ pStar) * h pStar ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hC_pos.ne' (Real.rpow_pos_of_pos hlam _).ne') (Real.exp_pos _).ne')
      hh0
  rw [isEquivalent_iff_tendsto_one hne]
  have hdiv := (tendsto_laplace_euclidean hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hh_int).div_const
    (C * h pStar)
  rw [div_self (mul_ne_zero hC_pos.ne' hh0)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Pi.div_apply]
  rw [Real.rpow_neg hlam.le, show -lam * φ pStar = -(lam * φ pStar) by ring, Real.exp_neg]
  have hrp : lam ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hexp_ne : Real.exp (lam * φ pStar) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hC_pos.ne', hh0, hrp, hexp_ne]

/-- **Multivariate Laplace's Method ($\lambda^d$-scaled asymptotic equivalence).** Under the
hypotheses of `tendsto_laplace_euclidean` with $h(p_*) \ne 0$,
$\lambda^d \int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda \varphi(p)}\,\mathrm{d}p \sim
(2\pi)^{d/2} (\det H_\varphi(p_*))^{-1/2} \lambda^{d/2}\mathrm{e}^{-\lambda \varphi(p_*)} h(p_*)$
as $\lambda \to +\infty$. -/
theorem isEquivalent_laplace_euclidean {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) (hh0 : h pStar ≠ 0) :
    (fun lam : ℝ ↦ lam ^ d * ∫ p, h p * Real.exp (-lam * φ p)) ~[atTop]
      (fun lam : ℝ ↦ ((2 * Real.pi) ^ ((d : ℝ) / 2) /
          Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det) *
        lam ^ ((d : ℝ) / 2) * Real.exp (-lam * φ pStar) * h pStar) := by
  refine ((IsEquivalent.refl (u := fun lam : ℝ ↦ lam ^ d) (l := atTop)).mul
    (isEquivalent_integral_mul_exp_neg_mul_euclidean hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hh_int
      hh0)).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hpow : lam ^ d * lam ^ (-((d : ℝ) / 2)) = lam ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast lam d, ← Real.rpow_add hlam]; congr 1; ring
  calc lam ^ d * (((2 * Real.pi) ^ ((d : ℝ) / 2) /
          Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det) *
        lam ^ (-((d : ℝ) / 2)) * Real.exp (-lam * φ pStar) * h pStar)
      = ((2 * Real.pi) ^ ((d : ℝ) / 2) /
          Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det) *
        (lam ^ d * lam ^ (-((d : ℝ) / 2))) * Real.exp (-lam * φ pStar) * h pStar := by ring
    _ = _ := by rw [hpow]

end LeadingOrderLaplace

/-! ### 3. Logarithmic Free-Energy Expansion & Underestimate -/

section FreeEnergyExpansion

private lemma neg_inv_mul_log_pow_mul_eq {d : ℕ} {lam φ₀ I : ℝ} (hlam : 0 < lam)
    (hA_pos : 0 < lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ₀) * I) :
    -(1 / lam) * Real.log (lam ^ d * I) =
      φ₀ - ((d : ℝ) / 2) * (Real.log lam / lam) -
        Real.log (lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ₀) * I) / lam := by
  have hrp_pos : 0 < lam ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
  have hprod_eq : lam ^ d * I =
      lam ^ ((d : ℝ) / 2) * Real.exp (-lam * φ₀) *
        (lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ₀) * I) := by
    have hpow : lam ^ d = lam ^ ((d : ℝ) / 2) * lam ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast lam d, ← Real.rpow_add hlam, add_halves]
    have hexp : Real.exp (-lam * φ₀) * Real.exp (lam * φ₀) = 1 := by
      rw [← Real.exp_add]; simp [neg_mul]
    calc lam ^ d * I
        = lam ^ ((d : ℝ) / 2) * (Real.exp (-lam * φ₀) * Real.exp (lam * φ₀)) *
            (lam ^ ((d : ℝ) / 2) * I) := by rw [hpow, hexp]; ring
      _ = _ := by ring
  rw [hprod_eq, Real.log_mul (mul_pos hrp_pos (Real.exp_pos _)).ne' hA_pos.ne',
    Real.log_mul hrp_pos.ne' (Real.exp_pos _).ne', Real.log_rpow hlam, Real.log_exp]
  field_simp [hlam.ne']; ring

/-- **Logarithmic Free-Energy Asymptotic Expansion.** Under the hypotheses of
`tendsto_laplace_euclidean` with $h(p_*) > 0$,
$-\lambda^{-1}\log\bigl(\lambda^d \int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda \varphi(p)}
\,\mathrm{d}p\bigr) - \bigl(\varphi(p_*) - \frac{d}{2}\lambda^{-1}\log \lambda\bigr)
= O(\lambda^{-1})$ as $\lambda \to +\infty$. -/
theorem isBigO_neg_inv_mul_log_laplace_euclidean {d : ℕ}
    {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) (hh_pos : 0 < h pStar) :
    (fun lam : ℝ ↦ -(1 / lam) * Real.log (lam ^ d * ∫ p, h p * Real.exp (-lam * φ p)) -
      (φ pStar - ((d : ℝ) / 2) * (Real.log lam / lam))) =O[atTop] (fun lam : ℝ ↦ 1 / lam) := by
  let A : ℝ → ℝ := fun lam ↦
    lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ pStar) * ∫ p, h p * Real.exp (-lam * φ p)
  let L : ℝ := ((2 * Real.pi) ^ ((d : ℝ) / 2) /
    Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det) * h pStar
  have hL_pos : 0 < L := mul_pos
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hH.det_pos)) hh_pos
  have hA_lim : Tendsto A atTop (𝓝 L) :=
    tendsto_laplace_euclidean hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hh_int
  have hlog_lim : Tendsto (fun lam ↦ -Real.log (A lam)) atTop (𝓝 (-Real.log L)) :=
    ((Real.continuousAt_log hL_pos.ne').tendsto.comp hA_lim).neg
  refine ((hlog_lim.isBigO_one ℝ).mul (isBigO_refl (fun lam : ℝ ↦ 1 / lam) atTop)).congr' ?_
    (Eventually.of_forall fun lam ↦ by simp)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hA_lim.eventually (lt_mem_nhds hL_pos)]
    with lam hlam hA_pos
  rw [neg_inv_mul_log_pow_mul_eq hlam hA_pos]; dsimp only [A]; ring

/-- **Eventual Free-Energy Underestimate in Positive Dimension.** Under the hypotheses of
`tendsto_laplace_euclidean` with $h(p_*) > 0$ and $d \ge 1$, eventually
$-\lambda^{-1}\log\bigl(\lambda^d \int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda \varphi(p)}
\,\mathrm{d}p\bigr) < \varphi(p_*)$. -/
theorem eventually_neg_inv_mul_log_laplace_lt {d : ℕ} (hd : 1 ≤ d)
    {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) (hh_pos : 0 < h pStar) :
    ∀ᶠ lam : ℝ in atTop,
      -(1 / lam) * Real.log (lam ^ d * ∫ p, h p * Real.exp (-lam * φ p)) < φ pStar := by
  let A : ℝ → ℝ := fun lam ↦
    lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ pStar) * ∫ p, h p * Real.exp (-lam * φ p)
  let L : ℝ := ((2 * Real.pi) ^ ((d : ℝ) / 2) /
    Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det) * h pStar
  have hL_pos : 0 < L := mul_pos
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hH.det_pos)) hh_pos
  have hA_lim : Tendsto A atTop (𝓝 L) :=
    tendsto_laplace_euclidean hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hh_int
  have hd_half : 0 < (d : ℝ) / 2 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
    positivity
  have hlog_top : Tendsto (fun lam : ℝ ↦ ((d : ℝ) / 2) * Real.log lam) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hd_half
  have hlogA : Tendsto (fun lam : ℝ ↦ Real.log (A lam)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL_pos.ne').tendsto.comp hA_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hA_lim.eventually (lt_mem_nhds hL_pos),
    hlog_top.eventually (eventually_gt_atTop (-Real.log L + 1)),
    hlogA.eventually (lt_mem_nhds (sub_one_lt (Real.log L)))] with lam hlam hA_pos hlog_gt hA_gt
  rw [neg_inv_mul_log_pow_mul_eq hlam hA_pos]
  have hpos_div : 0 < (((d : ℝ) / 2) * Real.log lam + Real.log (A lam)) / lam :=
    div_pos (by linarith) hlam
  dsimp only [A] at hpos_div ⊢
  rw [show φ pStar - ((d : ℝ) / 2) * (Real.log lam / lam) -
      Real.log (lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ pStar) *
        ∫ p, h p * Real.exp (-lam * φ p)) / lam =
      φ pStar - (((d : ℝ) / 2) * Real.log lam +
        Real.log (lam ^ ((d : ℝ) / 2) * Real.exp (lam * φ pStar) *
          ∫ p, h p * Real.exp (-lam * φ p))) / lam by ring]; linarith

end FreeEnergyExpansion

/-! ### 4. Self-Normalized Laplace Ratio: Integrability, Variational Bounds, and Limit -/

section SelfNormalizedRatio

/-- **Automatic Phase-Weighted Integrability Above the Base Exponent.** If $\varphi$ is measurable
with global minimum $\varphi(p_*)$ and $\mathrm{e}^{-\sigma_0 \varphi}$ is integrable on
$(\alpha, \mu)$, then $p \mapsto \varphi(p)\mathrm{e}^{-\lambda \varphi(p)}$ is integrable for
every $\lambda > \sigma_0$. -/
theorem integrable_mul_exp_neg_mul_of_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} {pStar : α} {σ₀ lam : ℝ} (hφ_meas : Measurable φ) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p)) μ) (hlam : σ₀ < lam) :
    Integrable (fun p ↦ φ p * Real.exp (-lam * φ p)) μ := by
  let δ := lam - σ₀; have hδ : 0 < δ := sub_pos.mpr hlam
  let w : α → ℝ := fun p ↦ φ p * Real.exp (-δ * φ p)
  have hw_bd : ∀ᵐ p ∂μ, ‖w p‖ ≤ (1 / δ + |φ pStar|) * Real.exp (-δ * φ pStar) :=
    Eventually.of_forall fun p ↦ by
      let t := φ p - φ pStar; have ht : 0 ≤ t := sub_nonneg.mpr (hφ_min p)
      have hte : t * Real.exp (-δ * t) ≤ 1 / δ := by
        have h1 : δ * t ≤ Real.exp (δ * t) := (le_add_of_nonneg_left zero_le_one).trans
          (by simpa [add_comm] using Real.add_one_le_exp (δ * t))
        rw [show t * Real.exp (-δ * t) = t / Real.exp (δ * t) by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul], div_le_div_iff₀ (Real.exp_pos _) hδ]
        linarith
      have hw_eq : w p = (t * Real.exp (-δ * t) + φ pStar * Real.exp (-δ * t)) *
          Real.exp (-δ * φ pStar) := by
        dsimp only [w, t]; rw [← add_mul, mul_assoc, ← Real.exp_add]
        rw [sub_add_cancel, show -δ * (φ p - φ pStar) + -δ * φ pStar = -δ * φ p by ring]
      rw [hw_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        (Real.exp_pos _).le
      · rwa [abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le)]
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  refine (hφ_int.bdd_mul (hφ_meas.mul ((hφ_meas.const_mul (-δ)).exp)).aestronglyMeasurable
    hw_bd).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [w, δ]; simp only [Pi.mul_apply]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integral_exp_neg_mul_pos {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hφ_int : Integrable (fun p ↦ Real.exp (-lam * φ p))) :
    0 < ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-lam * φ p) := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hφ_int,
    show Function.support (fun p : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-lam * φ p)) = Set.univ by
      ext p; simp [(Real.exp_pos _).ne']]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- **Non-Strict Lower Bound for the Self-Normalized Laplace Ratio.** If $h(p) \ge m$ everywhere on
$\mathbb{R}^d$ and $\mathrm{e}^{-\lambda \varphi}$ and $h\,\mathrm{e}^{-\lambda \varphi}$ are
integrable, then
$m \le (\int h\,\mathrm{e}^{-\lambda \varphi}) / (\int \mathrm{e}^{-\lambda \varphi})$. -/
theorem le_div_integral_exp_neg_mul {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {m lam : ℝ}
    (hh_ge : ∀ p, m ≤ h p) (hφ_int : Integrable (fun p ↦ Real.exp (-lam * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-lam * φ p))) :
    m ≤ (∫ p, h p * Real.exp (-lam * φ p)) / (∫ p, Real.exp (-lam * φ p)) := by
  rw [le_div_iff₀ (integral_exp_neg_mul_pos hφ_int), ← integral_const_mul]
  exact integral_mono (hφ_int.const_mul m) hh_int fun p ↦
    mul_le_mul_of_nonneg_right (hh_ge p) (Real.exp_pos _).le

/-- **Strict Lower Bound for the Self-Normalized Laplace Ratio.** If $h$ is continuous with
$h(p) \ge m$ everywhere and $h(p_0) > m$ at some $p_0 \in \mathbb{R}^d$, and
$\mathrm{e}^{-\lambda \varphi}$ and $h\,\mathrm{e}^{-\lambda \varphi}$ are integrable, then
$m < (\int h\,\mathrm{e}^{-\lambda \varphi}) / (\int \mathrm{e}^{-\lambda \varphi})$. -/
theorem lt_div_integral_exp_neg_mul {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {m lam : ℝ}
    (hh_cont : Continuous h) (hh_ge : ∀ p, m ≤ h p) (hh_gt : ∃ p₀, m < h p₀)
    (hφ_int : Integrable (fun p ↦ Real.exp (-lam * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-lam * φ p))) :
    m < (∫ p, h p * Real.exp (-lam * φ p)) / (∫ p, Real.exp (-lam * φ p)) := by
  rw [lt_div_iff₀ (integral_exp_neg_mul_pos hφ_int)]
  have hdiff_int : Integrable (fun p ↦ (h p - m) * Real.exp (-lam * φ p)) :=
    (hh_int.sub (hφ_int.const_mul m)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hdiff_pos : 0 < ∫ p, (h p - m) * Real.exp (-lam * φ p) := by
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun p ↦
      mul_nonneg (sub_nonneg.mpr (hh_ge p)) (Real.exp_pos _).le) hdiff_int]
    obtain ⟨p₀, hp₀⟩ := hh_gt
    have hsupp : Function.support (fun p ↦ (h p - m) * Real.exp (-lam * φ p)) = {p | m < h p} := by
      ext p; simp only [Function.mem_support, Set.mem_ofPred_eq, mul_ne_zero_iff, sub_ne_zero]
      exact ⟨fun hne ↦ lt_of_le_of_ne (hh_ge p) hne.1.symm,
        fun hlt ↦ ⟨hlt.ne', (Real.exp_pos _).ne'⟩⟩
    rw [hsupp]; exact (isOpen_lt continuous_const hh_cont).measure_pos volume ⟨p₀, hp₀⟩
  have heq : (∫ p, (h p - m) * Real.exp (-lam * φ p)) =
      (∫ p, h p * Real.exp (-lam * φ p)) - m * ∫ p, Real.exp (-lam * φ p) := by
    rw [show (fun p ↦ (h p - m) * Real.exp (-lam * φ p)) =
      fun p ↦ h p * Real.exp (-lam * φ p) - m * Real.exp (-lam * φ p) by ext p; ring,
      integral_sub hh_int (hφ_int.const_mul m), integral_const_mul]
  linarith

/-- **Unconditional Convergence of the Self-Normalized Laplace Ratio.** Under the hypotheses of
`tendsto_laplace_euclidean` together with base integrability of $\mathrm{e}^{-\sigma_0 \varphi}$,
$\bigl(\int h\,\mathrm{e}^{-\lambda \varphi}\bigr) / \bigl(\int \mathrm{e}^{-\lambda \varphi}\bigr)
\to h(p_*)$ as $\lambda \to +\infty$. -/
theorem tendsto_div_integral_exp_neg_mul {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) :
    Tendsto (fun lam : ℝ ↦ (∫ p, h p * Real.exp (-lam * φ p)) / (∫ p, Real.exp (-lam * φ p)))
      atTop (𝓝 (h pStar)) := by
  let C := (2 * Real.pi) ^ ((d : ℝ) / 2) /
    Real.sqrt (EuclideanGeometry.euclideanHessian φ pStar).det
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.sqrt_pos.mpr hH.det_pos)
  have hnum := tendsto_laplace_euclidean hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hh_int
  have hden := tendsto_laplace_euclidean hφ_meas hφ_C2 hφ_min hφ_sep hH
    (h := fun _ ↦ (1 : ℝ)) continuousAt_const (by simpa using hφ_int)
  simp only [one_mul, mul_one] at hden
  have hdiv := hnum.div hden hC_pos.ne'
  rw [mul_div_cancel_left₀ (h pStar) hC_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact mul_div_mul_left _ _ (mul_ne_zero (Real.rpow_pos_of_pos hlam _).ne' (Real.exp_pos _).ne')

/-- **Asymptotic Equivalence of the Self-Normalized Laplace Ratio.** When $h(p_*) \ne 0$, the
self-normalized Laplace ratio is asymptotically equivalent to $h(p_*)$ as $\lambda \to +\infty$. -/
theorem isEquivalent_div_integral_exp_neg_mul {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) (hh0 : h pStar ≠ 0) :
    (fun lam : ℝ ↦ (∫ p, h p * Real.exp (-lam * φ p)) / (∫ p, Real.exp (-lam * φ p))) ~[atTop]
      (fun _ ↦ h pStar) := by
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ hh0)]
  have hdiv := (tendsto_div_integral_exp_neg_mul hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont
    hφ_int hh_int).div_const (h pStar)
  rwa [div_self hh0] at hdiv

end SelfNormalizedRatio

end Asymptotics
