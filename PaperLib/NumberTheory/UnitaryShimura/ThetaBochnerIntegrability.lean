module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Integral.ContinuousMap

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum

/-!
# Global Unitary Theta Kernels, Siegel-Domain Bochner Integrability, and Seesaw Periods

Dominated $L^1$ and Bochner integrability of global unitary theta kernels paired against cusp
forms on compact anisotropic quotients and split-corank Siegel reduction domains, together with
term-by-term lattice-period interchange, unitary Weil operator commutation, and seesaw adjoint
period identities, following Borel and Jacquet (1979), Section 4, and Rallis (1984), Sections I--II:

1. **Lattice Gaussian and Unitary Weil-Scaled Theta Series**: Integer-lattice Gaussian series
   `gaussianTheta1D` and `gaussianTheta`, the Rallis bound $\sum_{\xi \in \mathbb{Z}^d}
   e^{-\pi t \|\xi\|^2} \le (1 + \frac{2}{\pi t})^d$, direct/dual Levi-scaled series
   `unitaryThetaSeries`, `dualUnitaryThetaSeries`, and `splitDualThetaSeries`, continuity, and
   polynomial moderate growth on Siegel cones.
2. **Anisotropic and Split-Corank Siegel Bochner Integrability**: Bochner integrability and $L^1$
   bounds on finite-measure anisotropic quotients (`thetaLiftAnisotropic`,
   `vecThetaLiftAnisotropic`), Pareto tail integrability on $[t_0, \infty)^r$, and Bochner
   integrability of scalar- and Banach-space-valued theta kernels paired against rapidly decaying
   cusp forms weighted by parabolic Haar moduli (`integrable_cuspForm_mul_thetaKernel_siegel`,
   `integrable_cuspForm_smul_thetaKernel_siegel`, `thetaLiftSiegel`).
3. **Automorphic Period Interchange, Weil Operator Commutation, and Seesaw Duality**: Term-by-term
   period/theta-sum interchange (`integral_anisotropic_mul_theta_eq_tsum`,
   `integral_cuspForm_mul_dualTheta_eq_tsum_siegel`), continuous linear Weil operator commutation
   (`weilOperator_vecThetaLiftAnisotropic_comm`, `weilOperator_vecThetaLiftSiegel_comm`), and
   Fubini seesaw adjoint period identities (`seesaw_period_siegel_anisotropic`,
   `seesaw_period_siegel_siegel`).
4. **Concrete Ground Constructions and Sharpness Counterexamples**: Ground Schwartz majorants,
   Weil theta kernels, rank-$1$ and rank-$2$ cusp forms, bi-moderate dual-pair kernels, and
   non-integrability counterexamples (`not_integrable_constant_form_mul_theta_on_siegel`,
   `not_integrable_constant_form_mul_dualTheta_on_siegel`,
   `not_integrableOn_inv_mul_theta_on_siegel`).

## Main declarations

- `UnitaryShimura.ThetaBochner.gaussianTheta1D`, `UnitaryShimura.ThetaBochner.gaussianTheta`,
  `UnitaryShimura.ThetaBochner.gaussianTheta_le_rallis_bound`,
  `UnitaryShimura.ThetaBochner.IsGaussianMajorized`,
  `UnitaryShimura.ThetaBochner.unitaryThetaSeries`,
  `UnitaryShimura.ThetaBochner.dualUnitaryThetaSeries`,
  `UnitaryShimura.ThetaBochner.splitDualThetaSeries`.
- `UnitaryShimura.ThetaBochner.siegelCone`, `UnitaryShimura.ThetaBochner.haarModulus`,
  `UnitaryShimura.ThetaBochner.IsThetaModerateGrowth`,
  `UnitaryShimura.ThetaBochner.IsSiegelRapidDecay`,
  `UnitaryShimura.ThetaBochner.thetaLiftAnisotropic`,
  `UnitaryShimura.ThetaBochner.thetaLiftSiegel`,
  `UnitaryShimura.ThetaBochner.integrable_cuspForm_mul_thetaKernel_siegel`,
  `UnitaryShimura.ThetaBochner.integrable_cuspForm_smul_thetaKernel_siegel`,
  `UnitaryShimura.ThetaBochner.norm_thetaLiftSiegel_le`.
- `UnitaryShimura.ThetaBochner.integral_anisotropic_mul_theta_eq_tsum`,
  `UnitaryShimura.ThetaBochner.integral_cuspForm_mul_dualTheta_eq_tsum_siegel`,
  `UnitaryShimura.ThetaBochner.weilOperator_vecThetaLiftSiegel_comm`,
  `UnitaryShimura.ThetaBochner.seesaw_period_siegel_anisotropic`,
  `UnitaryShimura.ThetaBochner.seesaw_period_siegel_siegel`,
  `UnitaryShimura.ThetaBochner.not_integrable_constant_form_mul_theta_on_siegel`.
-/
@[expose] public section
namespace UnitaryShimura.ThetaBochner
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
noncomputable section

/-! ### 1. Lattice Gaussian and Unitary Weil-Scaled Theta Series -/

/-- One-dimensional integer-lattice Gaussian summand $\exp(-\pi t n^2)$. -/
def gaussianTerm1D (t : ℝ) (n : ℤ) : ℝ := Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

@[scoped simp] theorem gaussianTerm1D_zero (t : ℝ) :
    gaussianTerm1D t 0 = 1 := by simp [gaussianTerm1D]

@[scoped simp] theorem gaussianTerm1D_neg (t : ℝ) (n : ℤ) :
    gaussianTerm1D t (-n) = gaussianTerm1D t n := by simp [gaussianTerm1D]

/-- Nonnegativity of every one-dimensional Gaussian lattice summand. -/
theorem gaussianTerm1D_nonneg (t : ℝ) (n : ℤ) : 0 ≤ gaussianTerm1D t n := (Real.exp_pos _).le

private lemma gaussianTerm1D_antitone {s t : ℝ} (hst : s ≤ t) (n : ℤ) :
    gaussianTerm1D t n ≤ gaussianTerm1D s n := by
  rw [gaussianTerm1D, gaussianTerm1D, Real.exp_le_exp]
  linarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hst)) (sq_nonneg (n : ℝ))]

private lemma abs_intCast_le_sq (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · nlinarith [sq_abs (n : ℝ), (by exact_mod_cast Int.one_le_abs hn : (1 : ℝ) ≤ |(n : ℝ)|)]

/-- Geometric-series majorization $\exp(-\pi t n^2) \le \exp(-\pi t |n|)$ on $\mathbb{Z}$ for
$t \ge 0$. -/
theorem gaussianTerm1D_le_exp_neg_pi_mul_abs {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    gaussianTerm1D t n ≤ Real.exp (-(Real.pi * t * |(n : ℝ)|)) := by
  rw [gaussianTerm1D, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (abs_intCast_le_sq n) (mul_nonneg Real.pi_pos.le ht)]

private lemma one_add_exp_neg_div_one_sub_le {u : ℝ} (hu : 0 < u) :
    (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ≤ 1 + 2 / u := by
  rw [div_le_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)))]
  have hprod : (1 + u) * Real.exp (-u) ≤ 1 := by
    calc
      (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos (-u)).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hclear : (1 + 2 / u) * u = u + 2 := by field_simp [hu.ne']
  refine le_of_mul_le_mul_right ?_ hu
  calc
    (1 + Real.exp (-u)) * u ≤ (1 - Real.exp (-u)) * (u + 2) := by nlinarith
    _ = (1 - Real.exp (-u)) * ((1 + 2 / u) * u) := by rw [hclear]
    _ = (1 + 2 / u) * (1 - Real.exp (-u)) * u := by ring

/-- One-dimensional Jacobi-Rallis Gaussian theta series
$\theta_1(t) = \sum_{n \in \mathbb{Z}} \exp(-\pi t n^2)$. -/
def gaussianTheta1D (t : ℝ) : ℝ := ∑' n : ℤ, gaussianTerm1D t n

/-- Summability of the one-dimensional Gaussian lattice series on $\mathbb{Z}$ for $t > 0$. -/
theorem summable_gaussianTerm1D {t : ℝ} (ht : 0 < t) : Summable (gaussianTerm1D t) :=
  Summable.of_nonneg_of_le (fun n ↦ gaussianTerm1D_nonneg t n)
    (fun n ↦ gaussianTerm1D_le_exp_neg_pi_mul_abs ht.le n)
    (TauCeti.summable_exp_neg_mul_abs_int (mul_pos Real.pi_pos ht))

/-- Nonnegativity of $\theta_1(t)$ for all $t \in \mathbb{R}$. -/
theorem gaussianTheta1D_nonneg (t : ℝ) : 0 ≤ gaussianTheta1D t :=
  tsum_nonneg (fun n ↦ gaussianTerm1D_nonneg t n)

/-- Lower bound $1 \le \theta_1(t)$ for $t > 0$ from the zero lattice vector $n = 0$. -/
theorem one_le_gaussianTheta1D {t : ℝ} (ht : 0 < t) : 1 ≤ gaussianTheta1D t := by
  rw [gaussianTheta1D, ← gaussianTerm1D_zero t]
  exact (summable_gaussianTerm1D ht).le_tsum 0 (fun m _ ↦ gaussianTerm1D_nonneg t m)

/-- Explicit Rallis moderate-growth bound $\theta_1(t) \le 1 + \frac{2}{\pi t}$ for $t > 0$. -/
theorem gaussianTheta1D_le_one_add_two_div {t : ℝ} (ht : 0 < t) :
    gaussianTheta1D t ≤ 1 + 2 / (Real.pi * t) := by
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  calc
    gaussianTheta1D t ≤ ∑' n : ℤ, Real.exp (-(Real.pi * t * |(n : ℝ)|)) :=
      (summable_gaussianTerm1D ht).tsum_le_tsum
        (fun n ↦ gaussianTerm1D_le_exp_neg_pi_mul_abs ht.le n)
        (TauCeti.summable_exp_neg_mul_abs_int hpt)
    _ = (1 + Real.exp (-(Real.pi * t))) / (1 - Real.exp (-(Real.pi * t))) :=
      TauCeti.tsum_int_exp_neg_mul_abs hpt
    _ ≤ 1 + 2 / (Real.pi * t) := one_add_exp_neg_div_one_sub_le hpt

/-- Continuity of $\theta_1$ on every closed ray $[t_0, \infty)$ with $t_0 > 0$. -/
theorem continuousOn_gaussianTheta1D {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn gaussianTheta1D (Ici t₀) :=
  continuousOn_tsum (fun _ ↦ (by
    unfold gaussianTerm1D
    fun_prop : Continuous _).continuousOn)
    (summable_gaussianTerm1D ht₀) (fun n t ht ↦ by
      rw [Real.norm_of_nonneg (gaussianTerm1D_nonneg t n)]
      exact gaussianTerm1D_antitone ht n)

/-- Continuity of $\theta_1$ on the open positive half-line $(0, \infty)$. -/
theorem continuousOn_gaussianTheta1D_Ioi : ContinuousOn gaussianTheta1D (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_iff_continuousAt.mpr (fun x ↦
    ((continuousOn_gaussianTheta1D (half_pos x.2)).continuousAt
      (Ici_mem_nhds (half_lt_self x.2))).comp continuous_subtype_val.continuousAt)

/-- Euclidean squared norm $\|\xi\|^2 = \sum_{i = 1}^d \xi_i^2$ of $\xi \in \mathbb{Z}^d$. -/
def latticeNormSq {d : ℕ} (ξ : Fin d → ℤ) : ℝ := ∑ i : Fin d, (ξ i : ℝ) ^ 2

/-- The $d$-dimensional Gaussian summand $\exp(-\pi t \|\xi\|^2)$ on $\mathbb{Z}^d$. -/
def gaussianTerm (d : ℕ) (t : ℝ) (ξ : Fin d → ℤ) : ℝ := Real.exp (-Real.pi * t * latticeNormSq ξ)

private lemma gaussianTerm_nonneg (d : ℕ) (t : ℝ) (ξ : Fin d → ℤ) : 0 ≤ gaussianTerm d t ξ :=
  (Real.exp_pos _).le

/-- Coordinate tensor factorization of the $d$-dimensional Gaussian summand on $\mathbb{Z}^d$. -/
theorem gaussianTerm_eq_prod (d : ℕ) (t : ℝ) (ξ : Fin d → ℤ) :
    gaussianTerm d t ξ = ∏ i : Fin d, gaussianTerm1D t (ξ i) := by
  rw [gaussianTerm, latticeNormSq, Finset.mul_sum, Real.exp_sum]
  rfl

/-- The $d$-dimensional lattice Gaussian theta series $\theta_d(t)$ on $\mathbb{Z}^d$. -/
def gaussianTheta (d : ℕ) (t : ℝ) : ℝ := ∑' ξ : Fin d → ℤ, gaussianTerm d t ξ

/-- Summability of the $d$-dimensional Gaussian lattice series on $\mathbb{Z}^d$ for $t > 0$. -/
theorem summable_gaussianTerm (d : ℕ) {t : ℝ} (ht : 0 < t) : Summable (gaussianTerm d t) := by
  have h1 : ∀ _ : Fin d, Summable (fun n : ℤ ↦ ‖gaussianTerm1D t n‖) := fun _ ↦
    (summable_gaussianTerm1D ht).congr
      (fun n ↦ (Real.norm_of_nonneg (gaussianTerm1D_nonneg t n)).symm)
  exact (TauCeti.summable_norm_prod_of_summable_norm h1).of_norm.congr
    (fun ξ ↦ (gaussianTerm_eq_prod d t ξ).symm)

/-- Tensor-power identity $\theta_d(t) = \theta_1(t)^d$ for $t > 0$. -/
theorem gaussianTheta_eq_pow (d : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianTheta d t = (gaussianTheta1D t) ^ d := by
  have h1 : ∀ _ : Fin d, Summable (fun n : ℤ ↦ ‖gaussianTerm1D t n‖) := fun _ ↦
    (summable_gaussianTerm1D ht).congr
      (fun n ↦ (Real.norm_of_nonneg (gaussianTerm1D_nonneg t n)).symm)
  calc
    gaussianTheta d t = ∑' ξ : Fin d → ℤ, ∏ i : Fin d, gaussianTerm1D t (ξ i) :=
      tsum_congr (fun ξ ↦ gaussianTerm_eq_prod d t ξ)
    _ = ∏ _ : Fin d, ∑' n : ℤ, gaussianTerm1D t n :=
      (TauCeti.prod_tsum_of_summable_norm h1).symm
    _ = (gaussianTheta1D t) ^ d := by simp [gaussianTheta1D]

/-- Lower bound $1 \le \theta_d(t)$ for $t > 0$. -/
theorem one_le_gaussianTheta (d : ℕ) {t : ℝ} (ht : 0 < t) : 1 ≤ gaussianTheta d t := by
  rw [gaussianTheta_eq_pow d ht]
  exact one_le_pow₀ (one_le_gaussianTheta1D ht)

/-- Rallis moderate-growth bound $\theta_d(t) \le (1 + \frac{2}{\pi t})^d$ for $t > 0$. -/
theorem gaussianTheta_le_rallis_bound (d : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianTheta d t ≤ (1 + 2 / (Real.pi * t)) ^ d := by
  rw [gaussianTheta_eq_pow d ht]
  exact pow_le_pow_left₀ (gaussianTheta1D_nonneg t) (gaussianTheta1D_le_one_add_two_div ht) d

/-- Dual-scaled Rallis bound $\theta_d(a^{-2}) \le (1 + \frac{2 a^2}{\pi})^d$ for $a > 0$. -/
theorem gaussianTheta_inv_sq_le (d : ℕ) {a : ℝ} (ha : 0 < a) :
    gaussianTheta d (a⁻¹ ^ 2) ≤ (1 + 2 * a ^ 2 / Real.pi) ^ d := by
  have hbound := gaussianTheta_le_rallis_bound d (pow_pos (inv_pos.mpr ha) 2)
  have hrew : 2 / (Real.pi * a⁻¹ ^ 2) = 2 * a ^ 2 / Real.pi := by
    field_simp [Real.pi_pos.ne', ha.ne']
  rwa [hrew] at hbound

/-- Continuity of $\theta_d$ on $[t_0, \infty)$ for every $t_0 > 0$. -/
theorem continuousOn_gaussianTheta (d : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (gaussianTheta d) (Ici t₀) :=
  ContinuousOn.congr ((continuousOn_gaussianTheta1D ht₀).pow d)
    (fun _ ht ↦ gaussianTheta_eq_pow d (lt_of_lt_of_le ht₀ ht))

/-- Canonical inclusion $\mathbb{Z}^d \hookrightarrow \mathbb{R}^d$ of the integer lattice. -/
def embedLattice {d : ℕ} (ξ : Fin d → ℤ) : Fin d → ℝ := fun i ↦ (ξ i : ℝ)

@[scoped simp] theorem embedLattice_apply {d : ℕ} (ξ : Fin d → ℤ) (i : Fin d) :
    embedLattice ξ i = (ξ i : ℝ) := rfl

/-- Gaussian-Schwartz majorization on $H \times \mathbb{R}^d$. -/
def IsGaussianMajorized {H : Type*} {d : ℕ} (hNorm : H → ℝ) (C_Φ : ℝ) (B : ℕ)
    (Φ : H → (Fin d → ℝ) → ℂ) : Prop :=
  0 ≤ C_Φ ∧ (∀ h : H, 0 ≤ hNorm h) ∧
    ∀ (h : H) (x : Fin d → ℝ),
      ‖Φ h x‖ ≤ C_Φ * (1 + hNorm h) ^ B * Real.exp (-Real.pi * ∑ i : Fin d, (x i) ^ 2)

/-- Direct Weil-scaled lattice summand $a^{m_0} \Phi(h, a \xi)$. -/
def weilDirectTerm {H : Type*} {d : ℕ} (m₀ : ℕ) (Φ : H → (Fin d → ℝ) → ℂ)
    (a : ℝ) (h : H) (ξ : Fin d → ℤ) : ℂ := (a : ℂ) ^ m₀ * Φ h (a • embedLattice ξ)

/-- Direct Weil-scaled unitary lattice theta series $\Theta_\Phi^{\mathrm{dir}}(a, h)$. -/
def unitaryThetaSeries {H : Type*} {d : ℕ} (m₀ : ℕ) (Φ : H → (Fin d → ℝ) → ℂ)
    (a : ℝ) (h : H) : ℂ := ∑' ξ : Fin d → ℤ, weilDirectTerm m₀ Φ a h ξ

/-- Dual Weil-scaled lattice summand $a^{m_0} \Phi(h, a^{-1} \xi)$. -/
def weilDualTerm {H : Type*} {d : ℕ} (m₀ : ℕ) (Φ : H → (Fin d → ℝ) → ℂ)
    (a : ℝ) (h : H) (ξ : Fin d → ℤ) : ℂ := (a : ℂ) ^ m₀ * Φ h (a⁻¹ • embedLattice ξ)

/-- Dual Weil-scaled unitary lattice theta series $\Theta_\Phi^{\mathrm{dual}}(a, h)$. -/
def dualUnitaryThetaSeries {H : Type*} {d : ℕ} (m₀ : ℕ) (Φ : H → (Fin d → ℝ) → ℂ)
    (a : ℝ) (h : H) : ℂ := ∑' ξ : Fin d → ℤ, weilDualTerm m₀ Φ a h ξ

private lemma gaussianTerm_antitone {d : ℕ} {s t : ℝ} (hst : s ≤ t) (ξ : Fin d → ℤ) :
    gaussianTerm d t ξ ≤ gaussianTerm d s ξ := by
  rw [gaussianTerm_eq_prod, gaussianTerm_eq_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ gaussianTerm1D_nonneg t (ξ i))
    (fun i _ ↦ gaussianTerm1D_antitone hst (ξ i))

private lemma norm_scaledWeil_le {H : Type*} {d : ℕ} {hNorm : H → ℝ} {C_Φ : ℝ} {B : ℕ}
    {Φ : H → (Fin d → ℝ) → ℂ} (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) (h : H) (ξ : Fin d → ℤ) :
    ‖(a : ℂ) ^ m₀ * Φ h (s • embedLattice ξ)‖ ≤
      C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * gaussianTerm d (s ^ 2) ξ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha]
  have hb := hΦ.2.2 h (s • embedLattice ξ)
  have hsum : (∑ i : Fin d, ((s • embedLattice ξ) i) ^ 2) = s ^ 2 * latticeNormSq ξ := by
    rw [latticeNormSq, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, embedLattice_apply]
      ring)
  rw [hsum, ← mul_assoc] at hb
  change ‖Φ h (s • embedLattice ξ)‖ ≤ C_Φ * (1 + hNorm h) ^ B * gaussianTerm d (s ^ 2) ξ at hb
  linarith [mul_le_mul_of_nonneg_left hb (pow_nonneg ha m₀)]

private lemma summable_scaledWeil {H : Type*} {d : ℕ} {hNorm : H → ℝ} {C_Φ : ℝ} {B : ℕ}
    {Φ : H → (Fin d → ℝ) → ℂ} (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s ^ 2) (h : H) :
    Summable (fun ξ : Fin d → ℤ ↦ (a : ℂ) ^ m₀ * Φ h (s • embedLattice ξ)) :=
  Summable.of_norm_bounded ((summable_gaussianTerm d hs).mul_left _)
    (fun ξ ↦ norm_scaledWeil_le hΦ m₀ ha s h ξ)

private lemma tsum_norm_scaledWeil_le {H : Type*} {d : ℕ} {hNorm : H → ℝ} {C_Φ : ℝ} {B : ℕ}
    {Φ : H → (Fin d → ℝ) → ℂ} (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s ^ 2) (h : H) :
    (∑' ξ : Fin d → ℤ, ‖(a : ℂ) ^ m₀ * Φ h (s • embedLattice ξ)‖) ≤
      C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * (1 + 2 / (Real.pi * s ^ 2)) ^ d := by
  have hCnn : 0 ≤ C_Φ * (1 + hNorm h) ^ B * a ^ m₀ :=
    mul_nonneg (mul_nonneg hΦ.1 (pow_nonneg (by linarith [hΦ.2.1 h]) B)) (pow_nonneg ha m₀)
  calc
    (∑' ξ : Fin d → ℤ, ‖(a : ℂ) ^ m₀ * Φ h (s • embedLattice ξ)‖) ≤
        ∑' ξ : Fin d → ℤ, C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * gaussianTerm d (s ^ 2) ξ :=
      (summable_scaledWeil hΦ m₀ ha hs h).norm.tsum_le_tsum
        (fun ξ ↦ norm_scaledWeil_le hΦ m₀ ha s h ξ) ((summable_gaussianTerm d hs).mul_left _)
    _ = C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * gaussianTheta d (s ^ 2) := by
      rw [tsum_mul_left, gaussianTheta]
    _ ≤ C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * (1 + 2 / (Real.pi * s ^ 2)) ^ d :=
      mul_le_mul_of_nonneg_left (gaussianTheta_le_rallis_bound d hs) hCnn

private lemma dual_poly_factor_le (d m₀ : ℕ) {a : ℝ} (ha : 0 < a) :
    a ^ m₀ * (1 + 2 * a ^ 2 / Real.pi) ^ d ≤
      (1 + 2 / Real.pi) ^ d * (1 + a) ^ (m₀ + 2 * d) := by
  have hquad : 1 + 2 * a ^ 2 / Real.pi ≤ (1 + 2 / Real.pi) * (1 + a) ^ 2 := by
    have hinv : 0 ≤ 2 / Real.pi := by positivity
    nlinarith [sq_nonneg a, (by ring : 2 * a ^ 2 / Real.pi = (2 / Real.pi) * a ^ 2)]
  have hd_pow : (1 + 2 * a ^ 2 / Real.pi) ^ d ≤ (1 + 2 / Real.pi) ^ d * (1 + a) ^ (2 * d) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hquad d
  calc
    a ^ m₀ * (1 + 2 * a ^ 2 / Real.pi) ^ d ≤
        (1 + a) ^ m₀ * ((1 + 2 / Real.pi) ^ d * (1 + a) ^ (2 * d)) :=
      mul_le_mul (pow_le_pow_left₀ ha.le (by linarith) m₀) hd_pow
        (by positivity) (pow_nonneg (by linarith) m₀)
    _ = (1 + 2 / Real.pi) ^ d * (1 + a) ^ (m₀ + 2 * d) := by
      rw [pow_add]
      ring

private lemma one_add_pow_le_ray {t₀ a : ℝ} (ht₀ : 0 < t₀) (ha : t₀ ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ (t₀⁻¹ + 1) ^ k * a ^ k := by
  rw [← mul_pow]
  have h1 : 1 ≤ t₀⁻¹ * a := by
    rw [← inv_mul_cancel₀ ht₀.ne']
    exact mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr ht₀.le)
  exact pow_le_pow_left₀ (by linarith [lt_of_lt_of_le ht₀ ha]) (by linarith) k

private lemma continuousOn_scaledWeilSeries {H : Type*} {d : ℕ} {hNorm : H → ℝ} {C_Φ : ℝ}
    {B : ℕ} {Φ : H → (Fin d → ℝ) → ℂ} (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (s : ℝ → ℝ)
    (hs_cont : ∀ R : ℝ, t₀ < R → ContinuousOn s (Icc t₀ R))
    (δ : ℝ → ℝ) (hδ_pos : ∀ R : ℝ, t₀ < R → 0 < δ R)
    (hδ_le : ∀ R : ℝ, t₀ < R → ∀ a ∈ Icc t₀ R, δ R ≤ s a ^ 2) (h : H) (hcont : Continuous (Φ h)) :
    ContinuousOn (fun a : ℝ ↦ ∑' ξ : Fin d → ℤ, (a : ℂ) ^ m₀ * Φ h (s a • embedLattice ξ))
      (Ici t₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr (fun x ↦ ?_)
  let R : ℝ := (x : ℝ) + 1
  have hR : t₀ < R := lt_of_le_of_lt x.2 (lt_add_one (x : ℝ))
  have hcont_S : ContinuousOn
      (fun a : ℝ ↦ ∑' ξ : Fin d → ℤ, (a : ℂ) ^ m₀ * Φ h (s a • embedLattice ξ)) (Icc t₀ R) := by
    refine continuousOn_tsum (fun _ ↦ (Complex.continuous_ofReal.pow m₀).continuousOn.mul
      (hcont.comp_continuousOn ((hs_cont R hR).smul continuousOn_const)))
      ((summable_gaussianTerm d (hδ_pos R hR)).mul_left (C_Φ * (1 + hNorm h) ^ B * R ^ m₀))
      (fun ξ a haS ↦ ?_)
    have ha_pos : 0 < a := lt_of_lt_of_le ht₀ haS.1
    have hC1 : 0 ≤ C_Φ * (1 + hNorm h) ^ B :=
      mul_nonneg hΦ.1 (pow_nonneg (by linarith [hΦ.2.1 h]) B)
    have hm : a ^ m₀ * gaussianTerm d (s a ^ 2) ξ ≤ R ^ m₀ * gaussianTerm d (δ R) ξ :=
      mul_le_mul (pow_le_pow_left₀ ha_pos.le haS.2 m₀)
        (gaussianTerm_antitone (hδ_le R hR a haS) ξ)
        (gaussianTerm_nonneg d (s a ^ 2) ξ) (pow_nonneg (lt_of_lt_of_le ha_pos haS.2).le m₀)
    linarith [norm_scaledWeil_le hΦ m₀ ha_pos.le (s a) h ξ, mul_le_mul_of_nonneg_left hm hC1]
  have hsub : {y : Ici t₀ | (y : ℝ) ∈ Icc t₀ R} ∈ 𝓝 x :=
    Filter.mem_of_superset
      ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds (lt_add_one (x : ℝ)))
      (fun y hy ↦ ⟨y.2, le_of_lt hy⟩)
  exact (hcont_S.comp continuous_subtype_val.continuousOn (fun _ hy ↦ hy)).continuousAt hsub

section WeilSeries

variable {H : Type*} {d : ℕ} {hNorm : H → ℝ} {C_Φ : ℝ} {B : ℕ} {Φ : H → (Fin d → ℝ) → ℂ}

/-- Pointwise Gaussian majorant for each direct Weil-scaled lattice summand ($a \ge 0$). -/
theorem norm_weilDirectTerm_le (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 ≤ a) (h : H) (ξ : Fin d → ℤ) : ‖weilDirectTerm m₀ Φ a h ξ‖ ≤
      C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * gaussianTerm d (a ^ 2) ξ :=
  norm_scaledWeil_le hΦ m₀ ha a h ξ

/-- Summability of the direct Weil-scaled lattice series for every $a > 0$ and $h \in H$. -/
theorem summable_weilDirectTerm (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 < a) (h : H) : Summable (weilDirectTerm m₀ Φ a h) :=
  summable_scaledWeil hΦ m₀ ha.le (pow_pos ha 2) h

/-- Exact Rallis bound on the direct Weil-scaled theta series for $a > 0$. -/
theorem norm_unitaryThetaSeries_le_rallis (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 < a) (h : H) : ‖unitaryThetaSeries m₀ Φ a h‖ ≤
      C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * (1 + 2 / (Real.pi * a ^ 2)) ^ d :=
  le_trans (norm_tsum_le_tsum_norm (summable_weilDirectTerm hΦ m₀ ha h).norm)
    (tsum_norm_scaledWeil_le hΦ m₀ ha.le (pow_pos ha 2) h)

/-- Uniform polynomial moderate growth of `unitaryThetaSeries` on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem norm_unitaryThetaSeries_le_poly (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (a : ℝ) (ha : t₀ ≤ a) (h : H) :
    ‖unitaryThetaSeries m₀ Φ a h‖ ≤
      C_Φ * (1 + 2 / (Real.pi * t₀ ^ 2)) ^ d * (1 + hNorm h) ^ B * (1 + a) ^ m₀ := by
  have hapos : 0 < a := lt_of_lt_of_le ht₀ ha
  have hdiv : 2 / (Real.pi * a ^ 2) ≤ 2 / (Real.pi * t₀ ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos (pow_pos ht₀ 2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le ha 2) Real.pi_pos.le)
  have hC1 : 0 ≤ C_Φ * (1 + hNorm h) ^ B :=
    mul_nonneg hΦ.1 (pow_nonneg (by linarith [hΦ.2.1 h]) B)
  have hmul1 : a ^ m₀ * (1 + 2 / (Real.pi * a ^ 2)) ^ d ≤
      (1 + a) ^ m₀ * (1 + 2 / (Real.pi * t₀ ^ 2)) ^ d :=
    mul_le_mul (pow_le_pow_left₀ hapos.le (by linarith) m₀)
      (pow_le_pow_left₀ (by positivity) (by linarith) d)
      (by positivity) (pow_nonneg (by linarith) m₀)
  linarith [norm_unitaryThetaSeries_le_rallis hΦ m₀ hapos h, mul_le_mul_of_nonneg_left hmul1 hC1]

/-- Pointwise Gaussian majorant for each dual Weil-scaled lattice summand ($a > 0$). -/
theorem norm_weilDualTerm_le (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 < a) (h : H) (ξ : Fin d → ℤ) : ‖weilDualTerm m₀ Φ a h ξ‖ ≤
      C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * gaussianTerm d (a⁻¹ ^ 2) ξ :=
  norm_scaledWeil_le hΦ m₀ ha.le a⁻¹ h ξ

/-- Summability of the dual Weil-scaled lattice series for every $a > 0$ and $h \in H$. -/
theorem summable_weilDualTerm (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 < a) (h : H) : Summable (weilDualTerm m₀ Φ a h) :=
  summable_scaledWeil hΦ m₀ ha.le (pow_pos (inv_pos.mpr ha) 2) h

private lemma tsum_norm_weilDualTerm_le_rallis (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 < a) (h : H) : (∑' ξ : Fin d → ℤ, ‖weilDualTerm m₀ Φ a h ξ‖) ≤
      C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * (1 + 2 * a ^ 2 / Real.pi) ^ d := by
  have hb := tsum_norm_scaledWeil_le hΦ m₀ ha.le (pow_pos (inv_pos.mpr ha) 2) h
  have hrew : 2 / (Real.pi * a⁻¹ ^ 2) = 2 * a ^ 2 / Real.pi := by
    field_simp [Real.pi_pos.ne', ha.ne']
  rwa [hrew] at hb

/-- Exact Rallis bound on the dual Weil-scaled theta series for $a > 0$. -/
theorem norm_dualUnitaryThetaSeries_le_rallis (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 < a) (h : H) : ‖dualUnitaryThetaSeries m₀ Φ a h‖ ≤
      C_Φ * (1 + hNorm h) ^ B * a ^ m₀ * (1 + 2 * a ^ 2 / Real.pi) ^ d :=
  le_trans (norm_tsum_le_tsum_norm (summable_weilDualTerm hΦ m₀ ha h).norm)
    (tsum_norm_weilDualTerm_le_rallis hΦ m₀ ha h)

/-- Polynomial moderate-growth bound of degree $m_0 + 2 d$ for `dualUnitaryThetaSeries` on
$(0, \infty)$. -/
theorem norm_dualUnitaryThetaSeries_le_poly (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {a : ℝ} (ha : 0 < a) (h : H) : ‖dualUnitaryThetaSeries m₀ Φ a h‖ ≤
      C_Φ * (1 + 2 / Real.pi) ^ d * (1 + hNorm h) ^ B * (1 + a) ^ (m₀ + 2 * d) := by
  have hC1 : 0 ≤ C_Φ * (1 + hNorm h) ^ B :=
    mul_nonneg hΦ.1 (pow_nonneg (by linarith [hΦ.2.1 h]) B)
  linarith [norm_dualUnitaryThetaSeries_le_rallis hΦ m₀ ha h,
    mul_le_mul_of_nonneg_left (dual_poly_factor_le d m₀ ha) hC1]

/-- Continuity of $a \mapsto \Theta_\Phi^{\mathrm{dir}}(a, h)$ on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem continuousOn_unitaryThetaSeries (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (h : H) (hcont : Continuous (Φ h)) :
    ContinuousOn (fun a : ℝ ↦ unitaryThetaSeries m₀ Φ a h) (Ici t₀) :=
  continuousOn_scaledWeilSeries hΦ m₀ ht₀ id (fun _ _ ↦ continuousOn_id)
    (fun _ ↦ t₀ ^ 2) (fun _ _ ↦ pow_pos ht₀ 2)
    (fun _ _ _ haS ↦ pow_le_pow_left₀ ht₀.le haS.1 2) h hcont

/-- Continuity of $a \mapsto \Theta_\Phi^{\mathrm{dual}}(a, h)$ on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem continuousOn_dualUnitaryThetaSeries (hΦ : IsGaussianMajorized hNorm C_Φ B Φ)
    (m₀ : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (h : H) (hcont : Continuous (Φ h)) :
    ContinuousOn (fun a : ℝ ↦ dualUnitaryThetaSeries m₀ Φ a h) (Ici t₀) :=
  continuousOn_scaledWeilSeries hΦ m₀ ht₀ Inv.inv
    (fun _ _ ↦ continuousOn_inv₀.mono (fun _ (hy : _ ∈ Icc t₀ _) ↦ (lt_of_lt_of_le ht₀ hy.1).ne'))
    (fun R ↦ R⁻¹ ^ 2) (fun _ hR ↦ pow_pos (inv_pos.mpr (lt_trans ht₀ hR)) 2)
    (fun _ hR _ haS ↦ pow_le_pow_left₀ (inv_pos.mpr (lt_trans ht₀ hR)).le
      (inv_anti₀ (lt_of_lt_of_le ht₀ haS.1) haS.2) 2) h hcont

end WeilSeries

/-- Split-corank $r$ product of dual Weil-scaled theta series $\Theta_\Phi^{\mathrm{split}}$. -/
def splitDualThetaSeries {H : Type*} {r d : ℕ} (m₀ : Fin r → ℕ)
    (Φ : Fin r → H → (Fin d → ℝ) → ℂ) (a : Fin r → ℝ) (h : H) : ℂ :=
  ∏ i : Fin r, dualUnitaryThetaSeries (m₀ i) (Φ i) (a i) h

/-- Polynomial moderate growth of `splitDualThetaSeries` on positive Levi cones $(0, \infty)^r$. -/
theorem norm_splitDualThetaSeries_le_poly {H : Type*} {r d : ℕ} {hNorm : H → ℝ}
    {C_Φ : ℝ} {B : ℕ} (m₀ : Fin r → ℕ) {Φ : Fin r → H → (Fin d → ℝ) → ℂ}
    (hΦ : ∀ i : Fin r, IsGaussianMajorized hNorm C_Φ B (Φ i))
    {a : Fin r → ℝ} (ha : ∀ i : Fin r, 0 < a i) (h : H) : ‖splitDualThetaSeries m₀ Φ a h‖ ≤
      (C_Φ * (1 + 2 / Real.pi) ^ d) ^ r * (1 + hNorm h) ^ (r * B) *
        ∏ i : Fin r, (1 + a i) ^ (m₀ i + 2 * d) := by
  rw [splitDualThetaSeries, norm_prod]
  calc
    ∏ i : Fin r, ‖dualUnitaryThetaSeries (m₀ i) (Φ i) (a i) h‖ ≤
        ∏ i : Fin r,
          ((C_Φ * (1 + 2 / Real.pi) ^ d * (1 + hNorm h) ^ B) * (1 + a i) ^ (m₀ i + 2 * d)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ norm_dualUnitaryThetaSeries_le_poly (hΦ i) (m₀ i) (ha i) h)
    _ = (∏ _ : Fin r, (C_Φ * (1 + 2 / Real.pi) ^ d * (1 + hNorm h) ^ B)) *
          ∏ i : Fin r, (1 + a i) ^ (m₀ i + 2 * d) := Finset.prod_mul_distrib
    _ = (C_Φ * (1 + 2 / Real.pi) ^ d) ^ r * (1 + hNorm h) ^ (r * B) *
          ∏ i : Fin r, (1 + a i) ^ (m₀ i + 2 * d) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_pow, ← pow_mul, mul_comm B r]

/-! ### 2. Anisotropic and Split-Corank Siegel Bochner Integrability -/

section Anisotropic

variable {X H : Type*} [MeasurableSpace X]

/-- Global scalar theta lift $\int_X \varphi(x) \overline{\Theta(x, h)} \, d\mu(x)$ on an
anisotropic (finite-measure) automorphic quotient $(X, \mu)$. -/
def thetaLiftAnisotropic (μ : Measure X) (φ : X → ℂ) (Θ : X → H → ℂ) (h : H) : ℂ :=
  ∫ x, φ x * star (Θ x h) ∂μ

/-- Banach-space-valued global theta lift $\int_X \varphi(x) \cdot \Theta(x, h) \, d\mu(x)$ on an
anisotropic automorphic quotient $(X, \mu)$. -/
def vecThetaLiftAnisotropic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure X) (φ : X → ℂ) (Θ : X → H → E) (h : H) : E :=
  ∫ x, φ x • Θ x h ∂μ

/-- Bochner integrability of a bounded measurable automorphic form paired against a
polynomial-in-$h$ bounded vector theta kernel on a finite-measure space $(X, \mu)$. -/
theorem integrable_anisotropic_smul_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure X) [IsFiniteMeasure μ] {φ : X → ℂ} {Θ : X → H → E}
    {hNorm : H → ℝ} {C_φ C_Θ : ℝ} {B : ℕ} (hCφ : 0 ≤ C_φ)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bd : ∀ x : X, ‖φ x‖ ≤ C_φ)
    (h : H) (hΘ_meas : AEStronglyMeasurable (fun x : X ↦ Θ x h) μ)
    (hΘ_bd : ∀ x : X, ‖Θ x h‖ ≤ C_Θ * (1 + hNorm h) ^ B) :
    Integrable (fun x : X ↦ φ x • Θ x h) μ :=
  (integrable_const (C_φ * (C_Θ * (1 + hNorm h) ^ B))).mono'
    (hφ_meas.smul hΘ_meas) (Filter.Eventually.of_forall (fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul (hφ_bd x) (hΘ_bd x) (norm_nonneg _) hCφ))

/-- Bochner integrability of the scalar anisotropic theta-lift integrand under $L^\infty$ bounds. -/
theorem integrable_anisotropic_mul_star_of_bound (μ : Measure X) [IsFiniteMeasure μ]
    {φ : X → ℂ} {Θ : X → H → ℂ} {hNorm : H → ℝ} {C_φ C_Θ : ℝ} {B : ℕ} (hCφ : 0 ≤ C_φ)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bd : ∀ x : X, ‖φ x‖ ≤ C_φ)
    (h : H) (hΘ_meas : AEStronglyMeasurable (fun x : X ↦ Θ x h) μ)
    (hΘ_bd : ∀ x : X, ‖Θ x h‖ ≤ C_Θ * (1 + hNorm h) ^ B) :
    Integrable (fun x : X ↦ φ x * star (Θ x h)) μ :=
  integrable_anisotropic_smul_of_bound (E := ℂ) (Θ := fun x h' ↦ star (Θ x h')) μ
    hCφ hφ_meas hφ_bd h hΘ_meas.star (fun x ↦ by simpa only [norm_star] using hΘ_bd x)

/-- Explicit polynomial-growth $L^1$ norm bound on `vecThetaLiftAnisotropic`. -/
theorem norm_vecThetaLiftAnisotropic_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure X) [IsFiniteMeasure μ] {φ : X → ℂ} {Θ : X → H → E}
    {hNorm : H → ℝ} {C_φ C_Θ : ℝ} {B : ℕ} (hCφ : 0 ≤ C_φ) (hφ_bd : ∀ x : X, ‖φ x‖ ≤ C_φ)
    (h : H) (hΘ_bd : ∀ x : X, ‖Θ x h‖ ≤ C_Θ * (1 + hNorm h) ^ B) :
    ‖vecThetaLiftAnisotropic μ φ Θ h‖ ≤ C_φ * C_Θ * μ.real univ * (1 + hNorm h) ^ B := by
  rw [vecThetaLiftAnisotropic]
  linarith [norm_integral_le_of_norm_le_const (μ := μ) (f := fun x ↦ φ x • Θ x h)
    (C := C_φ * (C_Θ * (1 + hNorm h) ^ B)) (Filter.Eventually.of_forall (fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul (hφ_bd x) (hΘ_bd x) (norm_nonneg _) hCφ))]

/-- Explicit polynomial-growth $L^1$ norm bound on `thetaLiftAnisotropic`. -/
theorem norm_thetaLiftAnisotropic_le (μ : Measure X) [IsFiniteMeasure μ]
    {φ : X → ℂ} {Θ : X → H → ℂ} {hNorm : H → ℝ} {C_φ C_Θ : ℝ} {B : ℕ}
    (hCφ : 0 ≤ C_φ) (hφ_bd : ∀ x : X, ‖φ x‖ ≤ C_φ)
    (h : H) (hΘ_bd : ∀ x : X, ‖Θ x h‖ ≤ C_Θ * (1 + hNorm h) ^ B) :
    ‖thetaLiftAnisotropic μ φ Θ h‖ ≤ C_φ * C_Θ * μ.real univ * (1 + hNorm h) ^ B :=
  norm_vecThetaLiftAnisotropic_le (E := ℂ) (Θ := fun x h' ↦ star (Θ x h')) μ
    hCφ hφ_bd h (fun x ↦ by simpa only [norm_star] using hΘ_bd x)

end Anisotropic

/-- Bochner integrability of continuous $\varphi \overline{\Theta(\cdot, h)}$ on compact $X$. -/
theorem integrable_anisotropic_mul_star_of_continuous {X H : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {φ : X → ℂ} {Θ : X → H → ℂ}
    (hφ : Continuous φ) (h : H) (hΘ : Continuous (fun x : X ↦ Θ x h)) :
    Integrable (fun x : X ↦ φ x * star (Θ x h)) μ :=
  (hφ.mul hΘ.star).integrable_of_compactSpace

/-- Continuity of `thetaLiftAnisotropic` when $X$ is compact, $\varphi$ is continuous, and $\Theta$
is jointly continuous on $X \times H$. -/
theorem continuous_thetaLiftAnisotropic {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace H]
    (μ : Measure X) [IsFiniteMeasure μ] {φ : X → ℂ} {Θ : X → H → ℂ}
    (hφ : Continuous φ) (hΘ : Continuous (Function.uncurry Θ)) :
    Continuous (thetaLiftAnisotropic μ φ Θ) := by
  let F : C(H × X, ℂ) :=
    ⟨fun p ↦ φ p.2 * star (Θ p.2 p.1),
      (hφ.comp continuous_snd).mul (hΘ.comp (continuous_snd.prodMk continuous_fst)).star⟩
  exact TauCeti.continuous_integral_continuousMap.comp F.curry.continuous

/-- Split-corank $r$ Siegel chamber cone $\mathcal{A}_{t_0}^r = [t_0, \infty)^r$. -/
def siegelCone (r : ℕ) (t₀ : ℝ) : Set (Fin r → ℝ) := Set.univ.pi (fun _ : Fin r ↦ Ici t₀)

@[scoped simp] theorem mem_siegelCone {r : ℕ} {t₀ : ℝ} {a : Fin r → ℝ} :
    a ∈ siegelCone r t₀ ↔ ∀ i : Fin r, t₀ ≤ a i := by
  simp only [siegelCone, mem_univ_pi, mem_Ici]

/-- Measurability of the closed Siegel chamber cone $[t_0, \infty)^r$. -/
theorem measurableSet_siegelCone (r : ℕ) (t₀ : ℝ) : MeasurableSet (siegelCone r t₀) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ici)

/-- Restricted Lebesgue product measure on the split-corank $r$ Siegel cone $[t_0, \infty)^r$. -/
def siegelConeMeasure (r : ℕ) (t₀ : ℝ) : Measure (Fin r → ℝ) :=
  (Measure.pi (fun _ : Fin r ↦ (volume : Measure ℝ))).restrict (siegelCone r t₀)

/-- Identification of `siegelConeMeasure` with the product of restricted ray measures. -/
theorem siegelConeMeasure_eq_pi (r : ℕ) (t₀ : ℝ) : siegelConeMeasure r t₀ =
      Measure.pi (fun _ : Fin r ↦ (volume : Measure ℝ).restrict (Ici t₀)) :=
  Measure.restrict_pi_pi (μ := fun _ : Fin r ↦ (volume : Measure ℝ)) (fun _ : Fin r ↦ Ici t₀)

/-- Product Siegel reduction-domain measure $\mu_K \otimes \mathrm{vol}|_{[t_0, \infty)^r}$. -/
def siegelMeasure {K : Type*} [MeasurableSpace K] (μK : Measure K) (r : ℕ) (t₀ : ℝ) :
    Measure (K × (Fin r → ℝ)) := μK.prod (siegelConeMeasure r t₀)

/-- Parabolic Haar modulus weight $\delta_P^{-1}(a) = \prod_{i=1}^r a_i^{\rho_i}$. -/
def haarModulus {r : ℕ} (ρ : Fin r → ℤ) (a : Fin r → ℝ) : ℝ := ∏ i : Fin r, (a i) ^ (ρ i)

/-- Pareto tail integrability on $[t_0, \infty)$ ($t_0 > 0$) for any real exponent $p > 1$. -/
theorem integrableOn_rpow_neg_Ici {t₀ p : ℝ} (ht₀ : 0 < t₀) (hp : 1 < p) :
    IntegrableOn (fun a : ℝ ↦ a ^ (-p)) (Ici t₀) volume :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) ht₀).congr_set_ae Ioi_ae_eq_Ici.symm

/-- Closed-form Pareto tail integral $\int_{t_0}^\infty a^{-p} \, da = \frac{t_0^{1-p}}{p - 1}$
for $t_0 > 0$ and $p > 1$. -/
theorem integral_rpow_neg_Ici {t₀ p : ℝ} (ht₀ : 0 < t₀) (hp : 1 < p) :
    ∫ a : ℝ in Ici t₀, a ^ (-p) = t₀ ^ (1 - p) / (p - 1) := by
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    integral_Ioi_rpow_of_lt (by linarith : -p < -1) ht₀]
  have h1 : -p + 1 = -(p - 1) := by ring
  have h2 : 1 - p = -p + 1 := by ring
  rw [h2, h1]
  field_simp [(by linarith : p - 1 ≠ 0)]

private lemma integrableOn_zpow_neg_two_Ici {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntegrableOn (fun a : ℝ ↦ a ^ (-2 : ℤ)) (Ici t₀) volume :=
  (integrableOn_rpow_neg_Ici ht₀ (by norm_num : (1 : ℝ) < 2)).congr_fun
    (fun _ _ ↦ by norm_cast) measurableSet_Ici

private lemma integral_zpow_neg_two_Ici {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∫ a : ℝ in Ici t₀, a ^ (-2 : ℤ) = t₀⁻¹ := by
  rw [setIntegral_congr_fun measurableSet_Ici (fun _ _ ↦ (by norm_cast : _ = _ ^ (-(2 : ℝ)))),
    integral_rpow_neg_Ici ht₀ (by norm_num : (1 : ℝ) < 2)]
  have hexp : (1 : ℝ) - 2 = ((-1 : ℤ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_intCast, zpow_neg_one]
  ring

/-- Split-corank $r$ Pareto integrability of $\prod_{i=1}^r a_i^{-2}$ on $[t_0, \infty)^r$. -/
theorem integrable_prod_zpow_neg_two_siegelCone (r : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Integrable (fun a : Fin r → ℝ ↦ ∏ i : Fin r, (a i) ^ (-2 : ℤ))
      (siegelConeMeasure r t₀) := by
  rw [siegelConeMeasure_eq_pi]
  exact MeasureTheory.Integrable.fintype_prod (fun _ ↦ integrableOn_zpow_neg_two_Ici ht₀)

/-- Split-corank $r$ Pareto integral $\int_{[t_0, \infty)^r} \prod_i a_i^{-2} \, da = t_0^{-r}$. -/
theorem integral_prod_zpow_neg_two_siegelCone (r : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∫ a : Fin r → ℝ, (∏ i : Fin r, (a i) ^ (-2 : ℤ)) ∂(siegelConeMeasure r t₀) =
      (t₀⁻¹) ^ r := by
  rw [siegelConeMeasure_eq_pi,
    MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin r) (fun x : ℝ ↦ x ^ (-2 : ℤ)),
    Fintype.card_fin, integral_zpow_neg_two_Ici ht₀]

private lemma zpow_le_cutoff_mul_neg_two {t₀ a : ℝ} (ht₀ : 0 < t₀) (ha : t₀ ≤ a)
    {k : ℤ} (hk : k ≤ -2) : a ^ k ≤ t₀ ^ (k + 2) * a ^ (-2 : ℤ) := by
  have hapos : 0 < a := lt_of_lt_of_le ht₀ ha
  let m : ℕ := (-2 - k).toNat
  have hm_eq : k + 2 = -(m : ℤ) := by
    dsimp only [m]
    omega
  have hk_eq : k = -(m : ℤ) + (-2 : ℤ) := by omega
  have hzpow_m : a ^ (-(m : ℤ)) ≤ t₀ ^ (-(m : ℤ)) := by
    simpa [zpow_neg, zpow_natCast] using inv_anti₀ (pow_pos ht₀ m) (pow_le_pow_left₀ ht₀.le ha m)
  calc
    a ^ k = a ^ (-(m : ℤ)) * a ^ (-2 : ℤ) := by rw [hk_eq, zpow_add₀ hapos.ne']
    _ ≤ t₀ ^ (-(m : ℤ)) * a ^ (-2 : ℤ) :=
      mul_le_mul_of_nonneg_right hzpow_m (zpow_nonneg hapos.le (-2))
    _ = t₀ ^ (k + 2) * a ^ (-2 : ℤ) := by rw [hm_eq]

/-- Moderate growth of a Banach-space-valued theta kernel on $K \times [t_0, \infty)^r$ (Borel and
Jacquet 1979, Section 4.2, and Rallis 1984, Section I). -/
def IsThetaModerateGrowth {K H E : Type*} [MeasurableSpace K] [NormedAddCommGroup E]
    {r : ℕ} (t₀ : ℝ) (hNorm : H → ℝ) (C_Θ : ℝ) (B : ℕ) (α : Fin r → ℕ)
    (μK : Measure K) (Θ : K → (Fin r → ℝ) → H → E) : Prop :=
  0 ≤ C_Θ ∧ (∀ h : H, 0 ≤ hNorm h) ∧
    (∀ h : H, AEStronglyMeasurable
      (fun p : K × (Fin r → ℝ) ↦ Θ p.1 p.2 h) (siegelMeasure μK r t₀)) ∧
    ∀ (k : K) (a : Fin r → ℝ) (h : H), a ∈ siegelCone r t₀ →
      ‖Θ k a h‖ ≤ C_Θ * (1 + hNorm h) ^ B * ∏ i : Fin r, (a i) ^ (α i)

/-- Every split-corank dual Weil theta series attached to continuous Gaussian-majorized test
functions $\Phi_i$ satisfies `IsThetaModerateGrowth` on $K \times [t_0, \infty)^r$ ($t_0 > 0$). -/
theorem isThetaModerateGrowth_splitDualThetaSeries {K H : Type*} [MeasurableSpace K]
    (μK : Measure K) {r d : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) {hNorm : H → ℝ} {C_Φ : ℝ} {B : ℕ}
    (hhN : ∀ h : H, 0 ≤ hNorm h) (hC : 0 ≤ C_Φ) (m₀ : Fin r → ℕ) {Φ : Fin r → H → (Fin d → ℝ) → ℂ}
    (hΦ : ∀ i : Fin r, IsGaussianMajorized hNorm C_Φ B (Φ i))
    (hcont : ∀ (i : Fin r) (h : H), Continuous (Φ i h)) : IsThetaModerateGrowth t₀ hNorm
      ((C_Φ * (1 + 2 / Real.pi) ^ d) ^ r * ∏ i : Fin r, (t₀⁻¹ + 1) ^ (m₀ i + 2 * d))
      (r * B) (fun i ↦ m₀ i + 2 * d) μK
      (fun (_ : K) (a : Fin r → ℝ) (h : H) ↦ splitDualThetaSeries m₀ Φ a h) := by
  refine ⟨mul_nonneg (pow_nonneg (mul_nonneg hC (by positivity)) r)
    (Finset.prod_nonneg (fun _ _ ↦ pow_nonneg (by positivity) _)), hhN, fun h ↦ ?_,
    fun _ a h ha ↦ ?_⟩
  · have hprod : ContinuousOn
        (∏ i : Fin r, fun a : Fin r → ℝ ↦ dualUnitaryThetaSeries (m₀ i) (Φ i) (a i) h)
        (siegelCone r t₀) :=
      Finset.prod_induction _ (fun g ↦ ContinuousOn g (siegelCone r t₀))
        (fun _ _ hg1 hg2 ↦ hg1.mul hg2) (continuousOn_const (c := (1 : ℂ)))
        (fun i _ ↦ (continuousOn_dualUnitaryThetaSeries (hΦ i) (m₀ i) ht₀ h (hcont i h)).comp
          (continuous_apply i).continuousOn (fun a ha ↦ mem_siegelCone.mp ha i))
    have hc : ContinuousOn (fun a : Fin r → ℝ ↦ splitDualThetaSeries m₀ Φ a h) (siegelCone r t₀) :=
      hprod.congr (fun a _ ↦ by simp [splitDualThetaSeries, Finset.prod_apply])
    exact (hc.aestronglyMeasurable (measurableSet_siegelCone r t₀)).comp_snd
  · have hapos : ∀ i : Fin r, 0 < a i := fun i ↦ lt_of_lt_of_le ht₀ (mem_siegelCone.mp ha i)
    have hprod_le : ∏ i : Fin r, (1 + a i) ^ (m₀ i + 2 * d) ≤
        (∏ i : Fin r, (t₀⁻¹ + 1) ^ (m₀ i + 2 * d)) * ∏ i : Fin r, (a i) ^ (m₀ i + 2 * d) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (by linarith [hapos i]) _)
        (fun i _ ↦ one_add_pow_le_ray ht₀ (mem_siegelCone.mp ha i) (m₀ i + 2 * d))
    have hK_nn : 0 ≤ (C_Φ * (1 + 2 / Real.pi) ^ d) ^ r * (1 + hNorm h) ^ (r * B) :=
      mul_nonneg (pow_nonneg (mul_nonneg hC (by positivity)) r)
        (pow_nonneg (by linarith [hhN h]) (r * B))
    linarith [norm_splitDualThetaSeries_le_poly m₀ hΦ hapos h,
      mul_le_mul_of_nonneg_left hprod_le hK_nn]

/-- Rapid polynomial cuspidal decay of an automorphic cusp form on $K \times [t_0, \infty)^r$
(Borel and Jacquet 1979, Section 4.4). -/
def IsSiegelRapidDecay {K : Type*} [MeasurableSpace K] {r : ℕ} (t₀ : ℝ)
    (μK : Measure K) (φ : K → (Fin r → ℝ) → ℂ) : Prop :=
  AEStronglyMeasurable (fun p : K × (Fin r → ℝ) ↦ φ p.1 p.2) (siegelMeasure μK r t₀) ∧
    ∀ M : ℕ, ∃ C_M : ℝ, 0 ≤ C_M ∧
      ∀ (k : K) (a : Fin r → ℝ), a ∈ siegelCone r t₀ →
        ‖φ k a‖ ≤ C_M * ∏ i : Fin r, (a i) ^ (-(M : ℤ))

/-- Canonical Siegel cutoff exponent $M(\alpha, \rho) = 2 + \sum_{i=1}^r (\alpha_i + \rho_i^+)$. -/
def siegelCutoffExponent {r : ℕ} (α : Fin r → ℕ) (ρ : Fin r → ℤ) : ℕ :=
  (∑ i : Fin r, (α i + (ρ i).toNat)) + 2

private lemma exp_sum_le_neg_two {r : ℕ} (α : Fin r → ℕ) (ρ : Fin r → ℤ) (i : Fin r) :
    -(siegelCutoffExponent α ρ : ℤ) + (α i : ℤ) + ρ i ≤ -2 := by
  have hterm : α i + (ρ i).toNat ≤ ∑ j : Fin r, (α j + (ρ j).toNat) :=
    Finset.single_le_sum (f := fun j : Fin r ↦ α j + (ρ j).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  unfold siegelCutoffExponent
  omega

private lemma prod_siegel_majorant_bound {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (α : Fin r → ℕ) (ρ : Fin r → ℤ) {a : Fin r → ℝ} (ha : a ∈ siegelCone r t₀) :
    (∏ i : Fin r, (a i) ^ (-(siegelCutoffExponent α ρ : ℤ))) *
        (∏ i : Fin r, (a i) ^ (α i)) * |haarModulus ρ a| ≤
      (∏ i : Fin r, t₀ ^ (-(siegelCutoffExponent α ρ : ℤ) + (α i : ℤ) + ρ i + 2)) *
        ∏ i : Fin r, (a i) ^ (-2 : ℤ) := by
  have hapos : ∀ i : Fin r, 0 < a i := fun i ↦ lt_of_lt_of_le ht₀ (mem_siegelCone.mp ha i)
  rw [haarModulus, abs_of_nonneg (Finset.prod_nonneg (fun i _ ↦ zpow_nonneg (hapos i).le (ρ i))),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (mul_nonneg (zpow_nonneg (hapos i).le _)
    (pow_nonneg (hapos i).le _)) (zpow_nonneg (hapos i).le _)) (fun i _ ↦ ?_)
  rw [← zpow_natCast (a i) (α i), ← zpow_add₀ (hapos i).ne', ← zpow_add₀ (hapos i).ne']
  exact zpow_le_cutoff_mul_neg_two ht₀ (mem_siegelCone.mp ha i) (exp_sum_le_neg_two α ρ i)

private lemma aemeasurable_haarModulus {K : Type*} [MeasurableSpace K] (μK : Measure K)
    {r : ℕ} (t₀ : ℝ) (ρ : Fin r → ℤ) :
    AEStronglyMeasurable (fun p : K × (Fin r → ℝ) ↦ (haarModulus ρ p.2 : ℂ))
      (siegelMeasure μK r t₀) :=
  (Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod Finset.univ
    (fun i _ ↦ ((measurable_pi_apply i).comp measurable_snd).pow_const (ρ i)))).aestronglyMeasurable

private lemma ae_mem_siegelCone {K : Type*} [MeasurableSpace K] (μK : Measure K)
    (r : ℕ) (t₀ : ℝ) : ∀ᵐ p : K × (Fin r → ℝ) ∂(siegelMeasure μK r t₀), p.2 ∈ siegelCone r t₀ :=
  MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_restrict_mem (measurableSet_siegelCone r t₀))

private lemma pointwise_siegel_cutoff_bound {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    {C_M C_Θ B_val : ℝ} (hCM : 0 ≤ C_M) (hCΘ : 0 ≤ C_Θ) (hB : 0 ≤ B_val)
    (α : Fin r → ℕ) (ρ : Fin r → ℤ) {φ_norm Θ_norm : ℝ} (hΘ_nn : 0 ≤ Θ_norm)
    {a : Fin r → ℝ} (ha : a ∈ siegelCone r t₀)
    (hbφ : φ_norm ≤ C_M * ∏ i : Fin r, (a i) ^ (-(siegelCutoffExponent α ρ : ℤ)))
    (hbΘ : Θ_norm ≤ C_Θ * B_val * ∏ i : Fin r, (a i) ^ (α i)) :
    φ_norm * Θ_norm * |haarModulus ρ a| ≤
      (C_M * C_Θ * B_val *
        ∏ i : Fin r, t₀ ^ (-(siegelCutoffExponent α ρ : ℤ) + (α i : ℤ) + ρ i + 2)) *
        ∏ i : Fin r, (a i) ^ (-2 : ℤ) := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hbφ hbΘ hΘ_nn
    (mul_nonneg hCM (Finset.prod_nonneg (fun i _ ↦
      zpow_nonneg (lt_of_lt_of_le ht₀ (mem_siegelCone.mp ha i)).le _))))
    (abs_nonneg (haarModulus ρ a))
  have h2 := mul_le_mul_of_nonneg_left (prod_siegel_majorant_bound ht₀ α ρ ha)
    (mul_nonneg (mul_nonneg hCM hCΘ) hB)
  linarith

/-- Bochner integrability of a rapidly decaying cusp form $\varphi$ paired against a
moderate-growth Banach-space-valued theta kernel $\Theta$ and parabolic Haar modulus on
$K \times [t_0, \infty)^r$. -/
theorem integrable_cuspForm_smul_thetaKernel_siegel {K H E : Type*} [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (μK : Measure K) [IsFiniteMeasure μK]
    {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ρ : Fin r → ℤ)
    {φ : K → (Fin r → ℝ) → ℂ} (hφ : IsSiegelRapidDecay t₀ μK φ)
    {hNorm : H → ℝ} {C_Θ : ℝ} {B : ℕ} {α : Fin r → ℕ} {Θ : K → (Fin r → ℝ) → H → E}
    (hΘ : IsThetaModerateGrowth t₀ hNorm C_Θ B α μK Θ) (h : H) : Integrable
      (fun p : K × (Fin r → ℝ) ↦ (φ p.1 p.2 * (haarModulus ρ p.2 : ℂ)) • Θ p.1 p.2 h)
      (siegelMeasure μK r t₀) := by
  rcases hφ with ⟨hφ_meas, hφ_dec⟩
  rcases hΘ with ⟨hCΘ, hhN, hΘ_meas, hΘ_bd⟩
  rcases hφ_dec (siegelCutoffExponent α ρ) with ⟨C_M, hCM, hφM⟩
  let K_t0 : ℝ := ∏ i : Fin r, t₀ ^ (-(siegelCutoffExponent α ρ : ℤ) + (α i : ℤ) + ρ i + 2)
  refine ((integrable_const (C_M * C_Θ * (1 + hNorm h) ^ B * K_t0)).mul_prod
    (integrable_prod_zpow_neg_two_siegelCone r ht₀)).mono'
    ((hφ_meas.mul (aemeasurable_haarModulus μK t₀ ρ)).smul (hΘ_meas h))
    ((ae_mem_siegelCone μK r t₀).mono (fun p hp ↦ ?_))
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_right_comm]
  exact pointwise_siegel_cutoff_bound ht₀ hCM hCΘ
    (pow_nonneg (by linarith [hhN h]) B) α ρ (norm_nonneg _) hp
    (hφM p.1 p.2 hp) (hΘ_bd p.1 p.2 h hp)

section ScalarSiegel

variable {K H : Type*} [MeasurableSpace K]

/-- Headline scalar Siegel-domain integrability theorem: pairing a rapidly decaying cusp form
$\varphi$ against a moderate-growth unitary theta kernel $\overline{\Theta(k, a, h)}$ and parabolic
Haar modulus $\delta_P^{-1}(a)$ is Bochner integrable on $K \times [t_0, \infty)^r$. -/
theorem integrable_cuspForm_mul_thetaKernel_siegel (μK : Measure K) [IsFiniteMeasure μK]
    {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ρ : Fin r → ℤ)
    {φ : K → (Fin r → ℝ) → ℂ} (hφ : IsSiegelRapidDecay t₀ μK φ)
    {hNorm : H → ℝ} {C_Θ : ℝ} {B : ℕ} {α : Fin r → ℕ} {Θ : K → (Fin r → ℝ) → H → ℂ}
    (hΘ : IsThetaModerateGrowth t₀ hNorm C_Θ B α μK Θ) (h : H) : Integrable
      (fun p : K × (Fin r → ℝ) ↦ φ p.1 p.2 * star (Θ p.1 p.2 h) * (haarModulus ρ p.2 : ℂ))
      (siegelMeasure μK r t₀) := by
  have hΘ_star : IsThetaModerateGrowth t₀ hNorm C_Θ B α μK (fun k a h' ↦ star (Θ k a h')) :=
    ⟨hΘ.1, hΘ.2.1, fun h' ↦ (hΘ.2.2.1 h').star, fun k a h' ha ↦ by
      simpa only [norm_star] using hΘ.2.2.2 k a h' ha⟩
  refine (integrable_cuspForm_smul_thetaKernel_siegel μK ht₀ ρ hφ hΘ_star h).congr
    (Filter.Eventually.of_forall (fun _ ↦ ?_))
  simp only [smul_eq_mul]
  ring

/-- `IntegrableOn` formulation of `integrable_cuspForm_mul_thetaKernel_siegel` on
$K \times [t_0, \infty)^r \subseteq K \times \mathbb{R}^r$. -/
theorem integrableOn_cuspForm_mul_thetaKernel_siegel (μK : Measure K) [IsFiniteMeasure μK]
    {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ρ : Fin r → ℤ)
    {φ : K → (Fin r → ℝ) → ℂ} (hφ : IsSiegelRapidDecay t₀ μK φ)
    {hNorm : H → ℝ} {C_Θ : ℝ} {B : ℕ} {α : Fin r → ℕ} {Θ : K → (Fin r → ℝ) → H → ℂ}
    (hΘ : IsThetaModerateGrowth t₀ hNorm C_Θ B α μK Θ) (h : H) : IntegrableOn
      (fun p : K × (Fin r → ℝ) ↦ φ p.1 p.2 * star (Θ p.1 p.2 h) * (haarModulus ρ p.2 : ℂ))
      (univ ×ˢ siegelCone r t₀)
      (μK.prod (Measure.pi (fun _ : Fin r ↦ (volume : Measure ℝ)))) := by
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  exact integrable_cuspForm_mul_thetaKernel_siegel μK ht₀ ρ hφ hΘ h

/-- Scalar Siegel-domain Bochner theta lift $\mathcal{I}_\Theta(\varphi)(h)$. -/
def thetaLiftSiegel (μK : Measure K) {r : ℕ} (t₀ : ℝ) (ρ : Fin r → ℤ)
    (φ : K → (Fin r → ℝ) → ℂ) (Θ : K → (Fin r → ℝ) → H → ℂ) (h : H) : ℂ :=
  ∫ p, φ p.1 p.2 * star (Θ p.1 p.2 h) * (haarModulus ρ p.2 : ℂ) ∂(siegelMeasure μK r t₀)

/-- Explicit closed-form polynomial bound in $h$ on `thetaLiftSiegel` from a cuspidal bound at
the canonical cutoff exponent `siegelCutoffExponent α ρ`. -/
theorem norm_thetaLiftSiegel_le (μK : Measure K) [IsFiniteMeasure μK]
    {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ρ : Fin r → ℤ)
    {φ : K → (Fin r → ℝ) → ℂ} {C_M : ℝ} (hCM : 0 ≤ C_M)
    {hNorm : H → ℝ} {C_Θ : ℝ} {B : ℕ} {α : Fin r → ℕ} {Θ : K → (Fin r → ℝ) → H → ℂ}
    (hφM : ∀ (k : K) (a : Fin r → ℝ), a ∈ siegelCone r t₀ →
      ‖φ k a‖ ≤ C_M * ∏ i : Fin r, (a i) ^ (-(siegelCutoffExponent α ρ : ℤ)))
    (hΘ : IsThetaModerateGrowth t₀ hNorm C_Θ B α μK Θ) (h : H) : ‖thetaLiftSiegel μK t₀ ρ φ Θ h‖ ≤
      C_M * C_Θ *
        (∏ i : Fin r, t₀ ^ (-(siegelCutoffExponent α ρ : ℤ) + (α i : ℤ) + ρ i + 2)) *
        μK.real univ * (t₀⁻¹) ^ r * (1 + hNorm h) ^ B := by
  rcases hΘ with ⟨hCΘ, hhN, _, hΘ_bd⟩
  let K_t0 : ℝ := ∏ i : Fin r, t₀ ^ (-(siegelCutoffExponent α ρ : ℤ) + (α i : ℤ) + ρ i + 2)
  let B_const : ℝ := C_M * C_Θ * (1 + hNorm h) ^ B * K_t0
  have hae_bd : ∀ᵐ p : K × (Fin r → ℝ) ∂(siegelMeasure μK r t₀),
      ‖φ p.1 p.2 * star (Θ p.1 p.2 h) * (haarModulus ρ p.2 : ℂ)‖ ≤
        B_const * ∏ i : Fin r, (p.2 i) ^ (-2 : ℤ) :=
    (ae_mem_siegelCone μK r t₀).mono (fun p hp ↦ by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      exact pointwise_siegel_cutoff_bound ht₀ hCM hCΘ
        (pow_nonneg (by linarith [hhN h]) B) α ρ (norm_nonneg _) hp
        (hφM p.1 p.2 hp) (hΘ_bd p.1 p.2 h hp))
  rw [thetaLiftSiegel]
  calc
    ‖∫ p, φ p.1 p.2 * star (Θ p.1 p.2 h) * (haarModulus ρ p.2 : ℂ) ∂(siegelMeasure μK r t₀)‖ ≤
        ∫ p, B_const * (∏ i : Fin r, (p.2 i) ^ (-2 : ℤ)) ∂(siegelMeasure μK r t₀) :=
      norm_integral_le_of_norm_le
        ((integrable_const B_const).mul_prod (integrable_prod_zpow_neg_two_siegelCone r ht₀)) hae_bd
    _ = (μK.real univ * B_const) * (t₀⁻¹) ^ r := by
      rw [siegelMeasure, siegelConeMeasure,
        MeasureTheory.integral_prod_mul (fun _ : K ↦ B_const)
          (fun a : Fin r → ℝ ↦ ∏ i : Fin r, (a i) ^ (-2 : ℤ)),
        integral_const, smul_eq_mul, ← siegelConeMeasure,
        integral_prod_zpow_neg_two_siegelCone r ht₀]
    _ = C_M * C_Θ * K_t0 * μK.real univ * (t₀⁻¹) ^ r * (1 + hNorm h) ^ B := by
      dsimp only [B_const]
      ring

/-- Polynomial moderate growth in $h$ of `thetaLiftSiegel`. -/
theorem exists_poly_bound_thetaLiftSiegel (μK : Measure K) [IsFiniteMeasure μK]
    {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ρ : Fin r → ℤ)
    {φ : K → (Fin r → ℝ) → ℂ} (hφ : IsSiegelRapidDecay t₀ μK φ)
    {hNorm : H → ℝ} {C_Θ : ℝ} {B : ℕ} {α : Fin r → ℕ} {Θ : K → (Fin r → ℝ) → H → ℂ}
    (hΘ : IsThetaModerateGrowth t₀ hNorm C_Θ B α μK Θ) : ∃ C_lift : ℝ, 0 ≤ C_lift ∧ ∀ h : H,
      ‖thetaLiftSiegel μK t₀ ρ φ Θ h‖ ≤ C_lift * (1 + hNorm h) ^ B := by
  rcases hφ.2 (siegelCutoffExponent α ρ) with ⟨C_M, hCM, hφM⟩
  let K_t0 : ℝ := ∏ i : Fin r, t₀ ^ (-(siegelCutoffExponent α ρ : ℤ) + (α i : ℤ) + ρ i + 2)
  exact ⟨C_M * C_Θ * K_t0 * μK.real univ * (t₀⁻¹) ^ r, mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hCM hΘ.1)
      (Finset.prod_nonneg (fun _ _ ↦ zpow_nonneg ht₀.le _))) measureReal_nonneg)
    (pow_nonneg (inv_nonneg.mpr ht₀.le) r), fun h ↦ norm_thetaLiftSiegel_le μK ht₀ ρ hCM hφM hΘ h⟩

end ScalarSiegel

/-- Banach-space-valued Siegel-domain Bochner theta lift on $K \times [t_0, \infty)^r$. -/
def vecThetaLiftSiegel {K H E : Type*} [MeasurableSpace K] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μK : Measure K) {r : ℕ} (t₀ : ℝ) (ρ : Fin r → ℤ)
    (φ : K → (Fin r → ℝ) → ℂ) (Θ : K → (Fin r → ℝ) → H → E) (h : H) : E :=
  ∫ p, (φ p.1 p.2 * (haarModulus ρ p.2 : ℂ)) • Θ p.1 p.2 h ∂(siegelMeasure μK r t₀)

/-! ### 3. Automorphic Period Interchange, Weil Operator Commutation, and Seesaw Duality -/

/-- Dominated term-by-term interchange of an automorphic period and a Gaussian-majorized lattice
theta sum on a finite-measure anisotropic space $(X, \mu)$ (Rallis 1984, Section II). -/
theorem integral_anisotropic_mul_theta_eq_tsum {X H : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {d : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    {φ : X → ℂ} {C_φ : ℝ} (hCφ : 0 ≤ C_φ) (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_bd : ∀ x : X, ‖φ x‖ ≤ C_φ) {ω_Φ : X → H → (Fin d → ℤ) → ℂ}
    {hNorm : H → ℝ} {C_Φ : ℝ} {B : ℕ} (h : H)
    (hω_meas : ∀ ξ : Fin d → ℤ, AEStronglyMeasurable (fun x : X ↦ ω_Φ x h ξ) μ)
    (hω_bd : ∀ (x : X) (ξ : Fin d → ℤ),
      ‖ω_Φ x h ξ‖ ≤ C_Φ * (1 + hNorm h) ^ B * gaussianTerm d t₀ ξ) :
    ∫ x, φ x * (∑' ξ : Fin d → ℤ, ω_Φ x h ξ) ∂μ =
      ∑' ξ : Fin d → ℤ, ∫ x, φ x * ω_Φ x h ξ ∂μ := by
  let M_h : ℝ := C_φ * (C_Φ * (1 + hNorm h) ^ B)
  have hpt : ∀ (x : X) (ξ : Fin d → ℤ), ‖φ x * ω_Φ x h ξ‖ ≤ M_h * gaussianTerm d t₀ ξ :=
    fun x ξ ↦ by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hφ_bd x) (hω_bd x ξ) (norm_nonneg _) hCφ
  have hint : ∀ ξ : Fin d → ℤ, Integrable (fun x : X ↦ φ x * ω_Φ x h ξ) μ := fun ξ ↦
    (integrable_const (M_h * gaussianTerm d t₀ ξ)).mono'
      (hφ_meas.mul (hω_meas ξ)) (Filter.Eventually.of_forall (fun x ↦ hpt x ξ))
  have hsum_int : Summable (fun ξ : Fin d → ℤ ↦ ∫ x, ‖φ x * ω_Φ x h ξ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
      (fun ξ ↦ ?_) ((summable_gaussianTerm d ht₀).mul_left (M_h * μ.real univ))
    rw [mul_right_comm, ← Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun x ↦ by
      simpa only [norm_norm] using hpt x ξ))
  simp_rw [← tsum_mul_left]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum_int).symm

/-- Dominated term-by-term interchange of a cuspidal Siegel-domain automorphic period and the
dual Weil-scaled lattice theta series via Tonelli's theorem, Rallis moderate growth, and rapid
cuspidal decay (Rallis 1984, Section II). -/
theorem integral_cuspForm_mul_dualTheta_eq_tsum_siegel {K H : Type*} [MeasurableSpace K]
    (μK : Measure K) [IsFiniteMeasure μK] {r d : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ρ : Fin r → ℤ) (i₀ : Fin r) (m₀ : ℕ)
    {φ : K → (Fin r → ℝ) → ℂ} (hφ : IsSiegelRapidDecay t₀ μK φ)
    {hNorm : H → ℝ} {C_Φ : ℝ} {B : ℕ} {Φ : H → (Fin d → ℝ) → ℂ}
    (hΦ : IsGaussianMajorized hNorm C_Φ B Φ) (h : H) (hcont : Continuous (Φ h)) :
    ∫ p, φ p.1 p.2 * dualUnitaryThetaSeries m₀ Φ (p.2 i₀) h *
        (haarModulus ρ p.2 : ℂ) ∂(siegelMeasure μK r t₀) =
      ∑' ξ : Fin d → ℤ,
        ∫ p, φ p.1 p.2 * weilDualTerm m₀ Φ (p.2 i₀) h ξ *
          (haarModulus ρ p.2 : ℂ) ∂(siegelMeasure μK r t₀) := by
  let F : (Fin d → ℤ) → K × (Fin r → ℝ) → ℂ :=
    fun ξ p ↦ φ p.1 p.2 * weilDualTerm m₀ Φ (p.2 i₀) h ξ * (haarModulus ρ p.2 : ℂ)
  have hF_meas : ∀ ξ : Fin d → ℤ, AEStronglyMeasurable (F ξ) (siegelMeasure μK r t₀) := fun ξ ↦ by
    have hinv : ContinuousOn (fun a : Fin r → ℝ ↦ (a i₀)⁻¹) (siegelCone r t₀) :=
      (continuous_apply i₀).continuousOn.inv₀
        (fun a ha ↦ (lt_of_lt_of_le ht₀ (mem_siegelCone.mp ha i₀)).ne')
    have hc : ContinuousOn (fun a : Fin r → ℝ ↦ weilDualTerm m₀ Φ (a i₀) h ξ) (siegelCone r t₀) :=
      ((Complex.continuous_ofReal.comp (continuous_apply i₀)).pow m₀).continuousOn.mul
        (hcont.comp_continuousOn (hinv.smul continuousOn_const))
    exact (hφ.1.mul ((hc.aestronglyMeasurable (measurableSet_siegelCone r t₀)).comp_snd)).mul
      (aemeasurable_haarModulus μK t₀ ρ)
  let α₀ : Fin r → ℕ := fun i ↦ if i = i₀ then m₀ + 2 * d else 0
  rcases hφ.2 (siegelCutoffExponent α₀ ρ) with ⟨C_M, hCM, hφM⟩
  let C_mod : ℝ := C_Φ * (1 + 2 / Real.pi) ^ d * (t₀⁻¹ + 1) ^ (m₀ + 2 * d)
  let K_t0 : ℝ := ∏ i : Fin r, t₀ ^ (-(siegelCutoffExponent α₀ ρ : ℤ) + (α₀ i : ℤ) + ρ i + 2)
  let G : K × (Fin r → ℝ) → ℝ :=
    fun p ↦ (C_M * C_mod * (1 + hNorm h) ^ B * K_t0) * ∏ i : Fin r, (p.2 i) ^ (-2 : ℤ)
  have hG_int : Integrable G (siegelMeasure μK r t₀) :=
    (integrable_const _).mul_prod (integrable_prod_zpow_neg_two_siegelCone r ht₀)
  have hfin : (∑' ξ : Fin d → ℤ, ∫⁻ p, ‖F ξ p‖ₑ ∂(siegelMeasure μK r t₀)) ≠ ∞ := by
    rw [← MeasureTheory.lintegral_tsum (fun ξ ↦ (hF_meas ξ).eNorm)]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae
      ((ae_mem_siegelCone μK r t₀).mono (fun p hp ↦ ?_))) hG_int.2)
    have ha₀ : 0 < p.2 i₀ := lt_of_lt_of_le ht₀ (mem_siegelCone.mp hp i₀)
    have hF_sum : Summable (fun ξ : Fin d → ℤ ↦ ‖F ξ p‖) :=
      ((((summable_weilDualTerm hΦ m₀ ha₀ h).norm).mul_left ‖φ p.1 p.2‖).mul_right
        ‖(haarModulus ρ p.2 : ℂ)‖).congr (fun _ ↦ by simp only [F, norm_mul])
    have hw_bd : (∑' ξ : Fin d → ℤ, ‖weilDualTerm m₀ Φ (p.2 i₀) h ξ‖) ≤
        C_mod * (1 + hNorm h) ^ B * ∏ i : Fin r, (p.2 i) ^ (α₀ i) := by
      have hp0 : ∏ i : Fin r, (p.2 i) ^ (α₀ i) = (p.2 i₀) ^ (m₀ + 2 * d) := by simp [α₀]
      rw [hp0]
      calc
        (∑' ξ : Fin d → ℤ, ‖weilDualTerm m₀ Φ (p.2 i₀) h ξ‖) ≤
            (C_Φ * (1 + hNorm h) ^ B) *
              ((p.2 i₀) ^ m₀ * (1 + 2 * (p.2 i₀) ^ 2 / Real.pi) ^ d) := by
          simpa only [mul_assoc] using tsum_norm_weilDualTerm_le_rallis hΦ m₀ ha₀ h
        _ ≤ (C_Φ * (1 + hNorm h) ^ B) * ((1 + 2 / Real.pi) ^ d *
              ((t₀⁻¹ + 1) ^ (m₀ + 2 * d) * (p.2 i₀) ^ (m₀ + 2 * d))) :=
          mul_le_mul_of_nonneg_left (le_trans (dual_poly_factor_le d m₀ ha₀)
            (mul_le_mul_of_nonneg_left
              (one_add_pow_le_ray ht₀ (mem_siegelCone.mp hp i₀) (m₀ + 2 * d))
              (by positivity))) (mul_nonneg hΦ.1 (pow_nonneg (by linarith [hΦ.2.1 h]) B))
        _ = C_mod * (1 + hNorm h) ^ B * (p.2 i₀) ^ (m₀ + 2 * d) := by
          dsimp only [C_mod]
          ring
    have hF_le : (∑' ξ : Fin d → ℤ, ‖F ξ p‖) ≤ G p := by
      have hsplit : (∑' ξ : Fin d → ℤ, ‖F ξ p‖) =
          ‖φ p.1 p.2‖ * (∑' ξ : Fin d → ℤ, ‖weilDualTerm m₀ Φ (p.2 i₀) h ξ‖) *
            |haarModulus ρ p.2| := by
        simp_rw [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, tsum_mul_right, tsum_mul_left]
      rw [hsplit]
      exact pointwise_siegel_cutoff_bound ht₀ hCM
        (mul_nonneg (mul_nonneg hΦ.1 (by positivity)) (pow_nonneg (by positivity) _))
        (pow_nonneg (by linarith [hΦ.2.1 h]) B) α₀ ρ
        (tsum_nonneg (fun _ ↦ norm_nonneg _)) hp (hφM p.1 p.2 hp) hw_bd
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_le_ofReal (le_trans hF_le (le_abs_self (G p)))
  rw [show (∫ p, φ p.1 p.2 * dualUnitaryThetaSeries m₀ Φ (p.2 i₀) h *
        (haarModulus ρ p.2 : ℂ) ∂(siegelMeasure μK r t₀)) =
      ∫ p, (∑' ξ : Fin d → ℤ, F ξ p) ∂(siegelMeasure μK r t₀) from
    integral_congr_ae (Filter.Eventually.of_forall (fun p ↦ by
      dsimp only [F, dualUnitaryThetaSeries]
      rw [tsum_mul_right, tsum_mul_left])),
    MeasureTheory.integral_tsum hF_meas hfin]

/-- Unitary Weil operator commutation on anisotropic finite-measure quotients. -/
theorem weilOperator_vecThetaLiftAnisotropic_comm {X H E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (W_op : E →L[ℂ] F) (μ : Measure X) [IsFiniteMeasure μ]
    {φ : X → ℂ} {Θ_vec : X → H → E} {hNorm : H → ℝ} {C_φ C_Θ : ℝ} {B : ℕ}
    (hCφ : 0 ≤ C_φ) (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bd : ∀ x : X, ‖φ x‖ ≤ C_φ)
    (h : H) (hΘ_meas : AEStronglyMeasurable (fun x : X ↦ Θ_vec x h) μ)
    (hΘ_bd : ∀ x : X, ‖Θ_vec x h‖ ≤ C_Θ * (1 + hNorm h) ^ B) :
    W_op (vecThetaLiftAnisotropic μ φ Θ_vec h) =
      vecThetaLiftAnisotropic μ φ (fun x h' ↦ W_op (Θ_vec x h')) h := by
  have hint := integrable_anisotropic_smul_of_bound μ hCφ hφ_meas hφ_bd h hΘ_meas hΘ_bd
  rw [vecThetaLiftAnisotropic, vecThetaLiftAnisotropic, ← W_op.integral_comp_comm hint]
  simp_rw [ContinuousLinearMap.map_smul]

/-- Unitary Weil operator commutation on split-corank Siegel reduction domains. -/
theorem weilOperator_vecThetaLiftSiegel_comm {K H E F : Type*} [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (W_op : E →L[ℂ] F) (μK : Measure K) [IsFiniteMeasure μK]
    {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ρ : Fin r → ℤ)
    {φ : K → (Fin r → ℝ) → ℂ} (hφ : IsSiegelRapidDecay t₀ μK φ)
    {hNorm : H → ℝ} {C_Θ : ℝ} {B : ℕ} {α : Fin r → ℕ} {Θ_vec : K → (Fin r → ℝ) → H → E}
    (hΘ : IsThetaModerateGrowth t₀ hNorm C_Θ B α μK Θ_vec) (h : H) :
    W_op (vecThetaLiftSiegel μK t₀ ρ φ Θ_vec h) =
      vecThetaLiftSiegel μK t₀ ρ φ (fun k a h' ↦ W_op (Θ_vec k a h')) h := by
  have hint := integrable_cuspForm_smul_thetaKernel_siegel μK ht₀ ρ hφ hΘ h
  rw [vecThetaLiftSiegel, vecThetaLiftSiegel, ← W_op.integral_comp_comm hint]
  simp_rw [ContinuousLinearMap.map_smul]

section MixedSeesaw

variable {K H : Type*} [MeasurableSpace K] [MeasurableSpace H]
  (μK : Measure K) [IsFiniteMeasure μK] (μH : Measure H) [IsFiniteMeasure μH]
  {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ρ : Fin r → ℤ)
  {φ : K → (Fin r → ℝ) → ℂ} (hφ : IsSiegelRapidDecay t₀ μK φ)
  {ψ : H → ℂ} {C_ψ : ℝ} (hψ_meas : AEStronglyMeasurable ψ μH)
  (hψ_bd : ∀ h : H, ‖ψ h‖ ≤ C_ψ)
  {hNorm : H → ℝ} {M_H C_Θ : ℝ} {B : ℕ} {α : Fin r → ℕ} (hMH : 0 ≤ M_H)
  (hhN_nn : ∀ h : H, 0 ≤ hNorm h) (hhN_bd : ∀ h : H, hNorm h ≤ M_H) (hCΘ : 0 ≤ C_Θ)
  {Θ : K → (Fin r → ℝ) → H → ℂ}
  (hΘ_joint : AEStronglyMeasurable (fun q : (K × (Fin r → ℝ)) × H ↦ Θ q.1.1 q.1.2 q.2)
    ((siegelMeasure μK r t₀).prod μH))
  (hΘ_bd : ∀ (k : K) (a : Fin r → ℝ) (h : H), a ∈ siegelCone r t₀ →
    ‖Θ k a h‖ ≤ C_Θ * (1 + hNorm h) ^ B * ∏ i : Fin r, (a i) ^ (α i))
include ht₀ hφ hψ_meas hψ_bd hMH hhN_nn hhN_bd hCΘ hΘ_joint hΘ_bd in
/-- Joint product integrability on $(K \times [t_0, \infty)^r) \times H$ for a mixed
cuspidal-anisotropic seesaw pair $(\varphi, \psi)$. -/
theorem integrable_seesaw_siegel_anisotropic : Integrable (fun q : (K × (Fin r → ℝ)) × H ↦
        ψ q.2 * (φ q.1.1 q.1.2 * star (Θ q.1.1 q.1.2 q.2) * (haarModulus ρ q.1.2 : ℂ)))
      ((siegelMeasure μK r t₀).prod μH) := by
  rcases hφ with ⟨hφ_meas, hφ_dec⟩
  rcases hφ_dec (siegelCutoffExponent α ρ) with ⟨C_M, hCM, hφM⟩
  let K_t0 : ℝ := ∏ i : Fin r, t₀ ^ (-(siegelCutoffExponent α ρ : ℤ) + (α i : ℤ) + ρ i + 2)
  let C_G : ℝ := C_M * C_Θ * (1 + M_H) ^ B * K_t0
  refine (((integrable_const C_G).mul_prod
    (integrable_prod_zpow_neg_two_siegelCone r ht₀)).mul_prod (integrable_const C_ψ)).mono'
    (hψ_meas.comp_snd.mul
      ((hφ_meas.comp_fst.mul hΘ_joint.star).mul ((aemeasurable_haarModulus μK t₀ ρ).comp_fst)))
    ((MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_mem_siegelCone μK r t₀)).mono (fun q hq ↦ ?_))
  rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖ψ _‖]
  have hΘ_q : ‖Θ q.1.1 q.1.2 q.2‖ ≤ C_Θ * (1 + M_H) ^ B * ∏ i : Fin r, (q.1.2 i) ^ (α i) :=
    le_trans (hΘ_bd q.1.1 q.1.2 q.2 hq)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hhN_nn q.2]) (by linarith [hhN_bd q.2]) B) hCΘ)
        (Finset.prod_nonneg (fun i _ ↦
          pow_nonneg (lt_of_lt_of_le ht₀ (mem_siegelCone.mp hq i)).le _)))
  exact mul_le_mul (pointwise_siegel_cutoff_bound ht₀ hCM hCΘ
    (pow_nonneg (by linarith [hMH]) B) α ρ (norm_nonneg _) hq (hφM q.1.1 q.1.2 hq) hΘ_q)
    (hψ_bd q.2) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCM hCΘ) (pow_nonneg (by linarith) B))
      (Finset.prod_nonneg (fun _ _ ↦ zpow_nonneg ht₀.le _)))
      (Finset.prod_nonneg (fun i _ ↦
        zpow_nonneg (lt_of_lt_of_le ht₀ (mem_siegelCone.mp hq i)).le _)))

include ht₀ hφ hψ_meas hψ_bd hMH hhN_nn hhN_bd hCΘ hΘ_joint hΘ_bd in
/-- Mixed cuspidal-anisotropic seesaw adjoint period identity via Fubini's theorem
(Rallis 1984, Section II). -/
theorem seesaw_period_siegel_anisotropic : ∫ h, ψ h * thetaLiftSiegel μK t₀ ρ φ Θ h ∂μH =
      ∫ p, φ p.1 p.2 * thetaLiftAnisotropic μH ψ (fun h q ↦ Θ q.1 q.2 h) p *
        (haarModulus ρ p.2 : ℂ) ∂(siegelMeasure μK r t₀) := by
  have hjoint := integrable_seesaw_siegel_anisotropic μK μH ht₀ ρ hφ hψ_meas hψ_bd
    hMH hhN_nn hhN_bd hCΘ hΘ_joint hΘ_bd
  have hswap : ∫ h, ∫ p, ψ h * (φ p.1 p.2 * star (Θ p.1 p.2 h) * (haarModulus ρ p.2 : ℂ))
        ∂(siegelMeasure μK r t₀) ∂μH =
      ∫ p, ∫ h, ψ h * (φ p.1 p.2 * star (Θ p.1 p.2 h) * (haarModulus ρ p.2 : ℂ))
        ∂μH ∂(siegelMeasure μK r t₀) := by
    rw [siegelMeasure, siegelConeMeasure] at hjoint ⊢
    exact (MeasureTheory.integral_integral_swap hjoint).symm
  calc
    ∫ h, ψ h * thetaLiftSiegel μK t₀ ρ φ Θ h ∂μH =
        ∫ h, ∫ p, ψ h * (φ p.1 p.2 * star (Θ p.1 p.2 h) * (haarModulus ρ p.2 : ℂ))
          ∂(siegelMeasure μK r t₀) ∂μH := by
      simp_rw [thetaLiftSiegel, ← integral_const_mul]
    _ = _ := hswap
    _ = ∫ p, φ p.1 p.2 * thetaLiftAnisotropic μH ψ (fun h q ↦ Θ q.1 q.2 h) p *
          (haarModulus ρ p.2 : ℂ) ∂(siegelMeasure μK r t₀) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun p ↦ by
        dsimp only [thetaLiftAnisotropic]
        rw [mul_right_comm, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall (fun _ ↦ by
          dsimp only
          ring))))

end MixedSeesaw

/-- Joint bi-moderate growth of a dual-pair theta kernel on a product of two split-corank Siegel
domains $(K_G \times [t_{0, G}, \infty)^{r_G}) \times (K_H \times [t_{0, H}, \infty)^{r_H})$. -/
def IsBiThetaModerateGrowth {KG KH : Type*} [MeasurableSpace KG] [MeasurableSpace KH]
    {rG rH : ℕ} (t₀G t₀H : ℝ) (C_Θ : ℝ) (αG : Fin rG → ℕ) (αH : Fin rH → ℕ)
    (μKG : Measure KG) (μKH : Measure KH)
    (Θ : (KG × (Fin rG → ℝ)) → (KH × (Fin rH → ℝ)) → ℂ) : Prop :=
  0 ≤ C_Θ ∧
    AEStronglyMeasurable (Function.uncurry Θ)
      ((siegelMeasure μKG rG t₀G).prod (siegelMeasure μKH rH t₀H)) ∧
    ∀ (g : KG × (Fin rG → ℝ)) (h : KH × (Fin rH → ℝ)),
      g.2 ∈ siegelCone rG t₀G → h.2 ∈ siegelCone rH t₀H →
      ‖Θ g h‖ ≤ C_Θ * (∏ i : Fin rG, (g.2 i) ^ (αG i)) * ∏ j : Fin rH, (h.2 j) ^ (αH j)

section SplitSplitSeesaw

variable {KG KH : Type*} [MeasurableSpace KG] [MeasurableSpace KH]
  (μKG : Measure KG) [IsFiniteMeasure μKG] (μKH : Measure KH) [IsFiniteMeasure μKH]
  {rG rH : ℕ} {t₀G t₀H : ℝ} (ht₀G : 0 < t₀G) (ht₀H : 0 < t₀H)
  (ρG : Fin rG → ℤ) (ρH : Fin rH → ℤ)
  {φ : KG → (Fin rG → ℝ) → ℂ} (hφ : IsSiegelRapidDecay t₀G μKG φ)
  {ψ : KH → (Fin rH → ℝ) → ℂ} (hψ : IsSiegelRapidDecay t₀H μKH ψ)
  {C_Θ : ℝ} {αG : Fin rG → ℕ} {αH : Fin rH → ℕ}
  {Θ : (KG × (Fin rG → ℝ)) → (KH × (Fin rH → ℝ)) → ℂ}
  (hΘ : IsBiThetaModerateGrowth t₀G t₀H C_Θ αG αH μKG μKH Θ)
include ht₀G ht₀H hφ hψ hΘ in
/-- Joint product integrability on two split-corank Siegel reduction domains when both $\varphi$
and $\psi$ satisfy `IsSiegelRapidDecay`. -/
theorem integrable_seesaw_siegel_siegel : Integrable
      (fun q : (KG × (Fin rG → ℝ)) × (KH × (Fin rH → ℝ)) ↦
        ψ q.2.1 q.2.2 * (φ q.1.1 q.1.2 * star (Θ q.1 q.2) * (haarModulus ρG q.1.2 : ℂ)) *
          (haarModulus ρH q.2.2 : ℂ))
      ((siegelMeasure μKG rG t₀G).prod (siegelMeasure μKH rH t₀H)) := by
  rcases hφ with ⟨hφ_meas, hφ_dec⟩
  rcases hψ with ⟨hψ_meas, hψ_dec⟩
  rcases hΘ with ⟨hCΘ, hΘ_meas, hΘ_bd⟩
  rcases hφ_dec (siegelCutoffExponent αG ρG) with ⟨C_MG, hCMG, hφM⟩
  rcases hψ_dec (siegelCutoffExponent αH ρH) with ⟨C_MH, hCMH, hψM⟩
  let KG_t0 : ℝ :=
    ∏ i : Fin rG, t₀G ^ (-(siegelCutoffExponent αG ρG : ℤ) + (αG i : ℤ) + ρG i + 2)
  let KH_t0 : ℝ :=
    ∏ j : Fin rH, t₀H ^ (-(siegelCutoffExponent αH ρH : ℤ) + (αH j : ℤ) + ρH j + 2)
  have hIntG : Integrable
      (fun g : KG × (Fin rG → ℝ) ↦ (C_MG * C_Θ * 1 * KG_t0) * ∏ i : Fin rG, (g.2 i) ^ (-2 : ℤ))
      (siegelMeasure μKG rG t₀G) :=
    (integrable_const _).mul_prod (integrable_prod_zpow_neg_two_siegelCone rG ht₀G)
  have hIntH : Integrable
      (fun h : KH × (Fin rH → ℝ) ↦ (C_MH * 1 * 1 * KH_t0) * ∏ j : Fin rH, (h.2 j) ^ (-2 : ℤ))
      (siegelMeasure μKH rH t₀H) :=
    (integrable_const _).mul_prod (integrable_prod_zpow_neg_two_siegelCone rH ht₀H)
  refine (hIntG.mul_prod hIntH).mono'
    ((hψ_meas.comp_snd.mul ((hφ_meas.comp_fst.mul hΘ_meas.star).mul
      ((aemeasurable_haarModulus μKG t₀G ρG).comp_fst))).mul
      ((aemeasurable_haarModulus μKH t₀H ρH).comp_snd))
    (((MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_mem_siegelCone μKG rG t₀G)).and
      (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_mem_siegelCone μKH rH t₀H))).mono (fun q ⟨hqG, hqH⟩ ↦ ?_))
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hpG_nn : 0 ≤ C_Θ * 1 * ∏ i : Fin rG, (q.1.2 i) ^ (αG i) :=
    mul_nonneg (mul_nonneg hCΘ zero_le_one) (Finset.prod_nonneg (fun i _ ↦
      pow_nonneg (lt_of_lt_of_le ht₀G (mem_siegelCone.mp hqG i)).le _))
  have hpH_nn : 0 ≤ ∏ j : Fin rH, (q.2.2 j) ^ (αH j) :=
    Finset.prod_nonneg (fun j _ ↦ pow_nonneg (lt_of_lt_of_le ht₀H (mem_siegelCone.mp hqH j)).le _)
  have hbG := pointwise_siegel_cutoff_bound ht₀G hCMG hCΘ zero_le_one αG ρG hpG_nn hqG
    (hφM q.1.1 q.1.2 hqG) (by linarith)
  have hbH := pointwise_siegel_cutoff_bound ht₀H hCMH zero_le_one zero_le_one αH ρH hpH_nn hqH
    (hψM q.2.1 q.2.2 hqH) (by linarith)
  have hΘ_le := mul_le_mul_of_nonneg_left (hΘ_bd q.1 q.2 hqG hqH)
    (mul_nonneg (mul_nonneg (norm_nonneg (ψ q.2.1 q.2.2)) (norm_nonneg (φ q.1.1 q.1.2)))
      (mul_nonneg (abs_nonneg (haarModulus ρG q.1.2)) (abs_nonneg (haarModulus ρH q.2.2))))
  have hprod_GH := mul_le_mul hbG hbH
    (mul_nonneg (mul_nonneg (norm_nonneg _) hpH_nn) (abs_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCMG hCΘ) zero_le_one)
      (Finset.prod_nonneg (fun _ _ ↦ zpow_nonneg ht₀G.le _)))
      (Finset.prod_nonneg (fun i _ ↦
        zpow_nonneg (lt_of_lt_of_le ht₀G (mem_siegelCone.mp hqG i)).le _)))
  linarith

include ht₀G ht₀H hφ hψ hΘ in
/-- Split-split cuspidal seesaw adjoint period identity on a pair of split-corank Siegel reduction
domains via Fubini's theorem (Rallis 1984, Section II). -/
theorem seesaw_period_siegel_siegel :
    ∫ h, ψ h.1 h.2 * thetaLiftSiegel μKG t₀G ρG φ (fun kG aG h' ↦ Θ (kG, aG) h') h *
        (haarModulus ρH h.2 : ℂ) ∂(siegelMeasure μKH rH t₀H) =
      ∫ g, φ g.1 g.2 * thetaLiftSiegel μKH t₀H ρH ψ (fun kH aH g' ↦ Θ g' (kH, aH)) g *
        (haarModulus ρG g.2 : ℂ) ∂(siegelMeasure μKG rG t₀G) := by
  have hjoint := integrable_seesaw_siegel_siegel μKG μKH ht₀G ht₀H ρG ρH hφ hψ hΘ
  have hswap : ∫ h, ∫ g, ψ h.1 h.2 * (φ g.1 g.2 * star (Θ g h) * (haarModulus ρG g.2 : ℂ)) *
          (haarModulus ρH h.2 : ℂ) ∂(siegelMeasure μKG rG t₀G) ∂(siegelMeasure μKH rH t₀H) =
      ∫ g, ∫ h, ψ h.1 h.2 * (φ g.1 g.2 * star (Θ g h) * (haarModulus ρG g.2 : ℂ)) *
          (haarModulus ρH h.2 : ℂ) ∂(siegelMeasure μKH rH t₀H) ∂(siegelMeasure μKG rG t₀G) := by
    rw [siegelMeasure, siegelConeMeasure, siegelMeasure, siegelConeMeasure] at hjoint ⊢
    exact (MeasureTheory.integral_integral_swap hjoint).symm
  calc
    ∫ h, ψ h.1 h.2 * thetaLiftSiegel μKG t₀G ρG φ (fun kG aG h' ↦ Θ (kG, aG) h') h *
          (haarModulus ρH h.2 : ℂ) ∂(siegelMeasure μKH rH t₀H) =
        ∫ h, ∫ g, ψ h.1 h.2 * (φ g.1 g.2 * star (Θ g h) * (haarModulus ρG g.2 : ℂ)) *
          (haarModulus ρH h.2 : ℂ) ∂(siegelMeasure μKG rG t₀G) ∂(siegelMeasure μKH rH t₀H) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun h ↦ by
        dsimp only [thetaLiftSiegel]
        rw [mul_right_comm, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall (fun _ ↦ by
          dsimp only
          ring))))
    _ = _ := hswap
    _ = ∫ g, φ g.1 g.2 * thetaLiftSiegel μKH t₀H ρH ψ (fun kH aH g' ↦ Θ g' (kH, aH)) g *
          (haarModulus ρG g.2 : ℂ) ∂(siegelMeasure μKG rG t₀G) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun g ↦ by
        dsimp only [thetaLiftSiegel]
        rw [mul_right_comm, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall (fun _ ↦ by
          dsimp only
          ring))))

end SplitSplitSeesaw

/-! ### 4. Concrete Ground Constructions and Sharpness Counterexamples -/

/-- Standard archimedean Gaussian Schwartz function $\Phi_0(x) = \exp(-\pi \sum_i x_i^2)$. -/
def standardGaussianSchwartz (d : ℕ) : Unit → (Fin d → ℝ) → ℂ :=
  fun _ x ↦ Complex.ofReal (Real.exp (-Real.pi * ∑ i : Fin d, (x i) ^ 2))

/-- Ground verification that `standardGaussianSchwartz d` satisfies `IsGaussianMajorized`. -/
theorem isGaussianMajorized_standardGaussianSchwartz (d : ℕ) :
    IsGaussianMajorized (fun _ : Unit ↦ 0) 1 0 (standardGaussianSchwartz d) :=
  ⟨zero_le_one, fun _ ↦ le_refl 0, fun _ _ ↦ by
    simp only [standardGaussianSchwartz, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      pow_zero, one_mul, le_refl]⟩

/-- Non-radial Hermite-modulated Schwartz function on $\mathbb{C} \times \mathbb{R}^d$. -/
def hermiteModulatedSchwartz (d : ℕ) : ℂ → (Fin d → ℝ) → ℂ := fun h x ↦ (1 + h) * Complex.ofReal
    ((∑ i : Fin d, x i) * Real.exp (-2 * Real.pi * ∑ i : Fin d, (x i) ^ 2))

/-- Ground verification that `hermiteModulatedSchwartz d` satisfies `IsGaussianMajorized`. -/
theorem isGaussianMajorized_hermiteModulatedSchwartz (d : ℕ) :
    IsGaussianMajorized (fun h : ℂ ↦ ‖h‖) (d : ℝ) 1 (hermiteModulatedSchwartz d) := by
  refine ⟨Nat.cast_nonneg d, fun h ↦ norm_nonneg h, fun h x ↦ ?_⟩
  rw [hermiteModulatedSchwartz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), pow_one]
  have h1h : ‖1 + h‖ ≤ 1 + ‖h‖ := by simpa only [norm_one] using norm_add_le (1 : ℂ) h
  have hsum_le : |∑ i : Fin d, x i| ≤ (d : ℝ) * Real.exp (Real.pi * ∑ j : Fin d, (x j) ^ 2) := by
    calc
      |∑ i : Fin d, x i| ≤ ∑ i : Fin d, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, Real.exp (Real.pi * ∑ j : Fin d, (x j) ^ 2) :=
        Finset.sum_le_sum (fun i _ ↦ by
          have hxi : |x i| ≤ 1 + (x i) ^ 2 := by nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
          have hpi : 1 ≤ Real.pi := le_trans (by norm_num : (1 : ℝ) ≤ 2) Real.two_le_pi
          have hsq : (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
          exact le_trans (by nlinarith [sq_nonneg (x i)] : |x i| ≤ 1 + Real.pi * ∑ j, (x j) ^ 2)
            (by linarith [Real.add_one_le_exp (Real.pi * ∑ j : Fin d, (x j) ^ 2)]))
      _ = (d : ℝ) * Real.exp (Real.pi * ∑ j : Fin d, (x j) ^ 2) := by simp
  calc
    ‖1 + h‖ * (|∑ i : Fin d, x i| * Real.exp (-2 * Real.pi * ∑ i : Fin d, (x i) ^ 2)) ≤
        (1 + ‖h‖) * (((d : ℝ) * Real.exp (Real.pi * ∑ j : Fin d, (x j) ^ 2)) *
          Real.exp (-2 * Real.pi * ∑ i : Fin d, (x i) ^ 2)) :=
      mul_le_mul h1h (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le)
        (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (by positivity)
    _ = (d : ℝ) * (1 + ‖h‖) * Real.exp (-Real.pi * ∑ i : Fin d, (x i) ^ 2) := by
      rw [mul_assoc (d : ℝ), ← Real.exp_add]
      have hexp : Real.pi * (∑ j : Fin d, (x j) ^ 2) + -2 * Real.pi * ∑ i : Fin d, (x i) ^ 2 =
          -Real.pi * ∑ i : Fin d, (x i) ^ 2 := by ring
      rw [hexp]
      ring

/-- Rank-$1$ dual Gaussian Weil theta kernel on $\mathrm{Unit} \times [1, \infty)$. -/
def rankOneDualGaussianKernel : Unit → (Fin 1 → ℝ) → Unit → ℂ :=
  fun _ a h ↦ splitDualThetaSeries (fun _ ↦ 0) (fun _ ↦ standardGaussianSchwartz 1) a h

/-- Ground verification of `IsThetaModerateGrowth` for `rankOneDualGaussianKernel`. -/
theorem isThetaModerateGrowth_rankOneDualGaussianKernel :
    IsThetaModerateGrowth 1 (fun _ : Unit ↦ 0)
      ((1 * (1 + 2 / Real.pi) ^ 1) ^ 1 * ∏ _ : Fin 1, ((1 : ℝ)⁻¹ + 1) ^ (0 + 2 * 1))
      0 (fun _ ↦ 0 + 2 * 1) Measure.count rankOneDualGaussianKernel := by
  unfold rankOneDualGaussianKernel
  refine isThetaModerateGrowth_splitDualThetaSeries (K := Unit) Measure.count
    zero_lt_one (fun _ : Unit ↦ le_refl 0) zero_le_one (fun _ : Fin 1 ↦ 0)
    (fun _ ↦ isGaussianMajorized_standardGaussianSchwartz 1) (fun _ _ ↦ ?_)
  unfold standardGaussianSchwartz
  fun_prop

/-- Rank-$2$ Hermite-modulated dual Weil theta kernel on
$\mathrm{UnitAddCircle} \times [1, \infty)^2$. -/
def rankTwoModulatedThetaKernel : UnitAddCircle → (Fin 2 → ℝ) → ℂ → ℂ :=
  fun _ a h ↦ splitDualThetaSeries (fun _ ↦ 1) (fun _ ↦ hermiteModulatedSchwartz 1) a h

/-- Ground verification of `IsThetaModerateGrowth` for `rankTwoModulatedThetaKernel`. -/
theorem isThetaModerateGrowth_rankTwoModulatedThetaKernel :
    IsThetaModerateGrowth 1 (fun h : ℂ ↦ ‖h‖)
      ((((1 : ℕ) : ℝ) * (1 + 2 / Real.pi) ^ 1) ^ 2 *
        ∏ _ : Fin 2, ((1 : ℝ)⁻¹ + 1) ^ (1 + 2 * 1))
      (2 * 1) (fun _ ↦ 1 + 2 * 1) (volume : Measure UnitAddCircle)
      rankTwoModulatedThetaKernel := by
  unfold rankTwoModulatedThetaKernel
  refine isThetaModerateGrowth_splitDualThetaSeries (K := UnitAddCircle)
    (volume : Measure UnitAddCircle) zero_lt_one (fun h : ℂ ↦ norm_nonneg h)
    (Nat.cast_nonneg 1) (fun _ : Fin 2 ↦ 1)
    (fun _ ↦ isGaussianMajorized_hermiteModulatedSchwartz 1) (fun _ _ ↦ ?_)
  unfold hermiteModulatedSchwartz
  fun_prop

private lemma exp_neg_mul_le_zpow_neg {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (M : ℕ) :
    Real.exp (-(c * u)) ≤ ((M + 1 : ℝ) / c) ^ M * u ^ (-(M : ℤ)) := by
  let x : ℝ := c * u / (M + 1 : ℝ)
  have hx_pos : 0 < x := div_pos (mul_pos hc hu) (by positivity)
  have hpow : x ^ M ≤ Real.exp (c * u) := by
    calc
      x ^ M ≤ (Real.exp x) ^ M :=
        pow_le_pow_left₀ hx_pos.le (by linarith [Real.add_one_le_exp x]) M
      _ ≤ (Real.exp x) ^ (M + 1) := pow_le_pow_right₀ (Real.one_le_exp hx_pos.le) (Nat.le_succ M)
      _ = Real.exp (c * u) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [x]
        push_cast
        field_simp [(by positivity : (M : ℝ) + 1 ≠ 0)]
  have hprod : x ^ M * Real.exp (-(c * u)) ≤ 1 := by
    rw [← Real.exp_zero, ← add_neg_cancel (c * u), Real.exp_add]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  have hrew : ((M + 1 : ℝ) / c) ^ M * u ^ (-(M : ℤ)) * x ^ M = 1 := by
    dsimp only [x]
    rw [zpow_neg, zpow_natCast, mul_right_comm, ← mul_pow]
    have hbase : (M + 1 : ℝ) / c * (c * u / (M + 1 : ℝ)) = u := by
      field_simp [hc.ne', (by positivity : (M : ℝ) + 1 ≠ 0)]
    rw [hbase, mul_inv_cancel₀ (pow_pos hu M).ne']
  refine le_of_mul_le_mul_right ?_ (pow_pos hx_pos M)
  rw [mul_comm (Real.exp _) (x ^ M), hrew]
  exact hprod

/-- Concrete split-rank-$1$ Fourier-Whittaker cusp form $\varphi_1(a) = \exp(-2\pi a_0)$ on
$\mathrm{Unit} \times [1, \infty)$. -/
def rankOneWhittakerCuspForm : Unit → (Fin 1 → ℝ) → ℂ :=
  fun _ a ↦ Complex.ofReal (Real.exp (-(2 * Real.pi * a 0)))

/-- Ground verification of `IsSiegelRapidDecay` for `rankOneWhittakerCuspForm`. -/
theorem isSiegelRapidDecay_rankOneWhittakerCuspForm :
    IsSiegelRapidDecay 1 Measure.count rankOneWhittakerCuspForm := by
  refine ⟨(by
    unfold rankOneWhittakerCuspForm
    fun_prop : Continuous _).aestronglyMeasurable,
    fun M ↦ ⟨((M + 1 : ℝ) / (2 * Real.pi)) ^ M, by positivity, fun _ a ha ↦ ?_⟩⟩
  rw [rankOneWhittakerCuspForm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Fin.prod_univ_one]
  exact exp_neg_mul_le_zpow_neg (mul_pos two_pos Real.pi_pos)
    (lt_of_lt_of_le zero_lt_one (mem_siegelCone.mp ha 0)) M

/-- Concrete split-rank-$2$ cusp form with nontrivial $K$-type character on
$\mathrm{UnitAddCircle} \times [1, \infty)^2$. -/
def rankTwoKTypeCuspForm : UnitAddCircle → (Fin 2 → ℝ) → ℂ :=
  fun k a ↦ (AddCircle.toCircle k : ℂ) *
    Complex.ofReal (Real.exp (-(Real.pi * a 0)) * Real.exp (-(Real.pi * a 1)))

/-- Ground verification of `IsSiegelRapidDecay` for `rankTwoKTypeCuspForm`. -/
theorem isSiegelRapidDecay_rankTwoKTypeCuspForm :
    IsSiegelRapidDecay 1 (volume : Measure UnitAddCircle) rankTwoKTypeCuspForm := by
  refine ⟨((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)).mul
    (by fun_prop : Continuous (fun p : UnitAddCircle × (Fin 2 → ℝ) ↦
      Complex.ofReal (Real.exp (-(Real.pi * p.2 0)) *
        Real.exp (-(Real.pi * p.2 1)))))).aestronglyMeasurable,
    fun M ↦ ⟨(((M + 1 : ℝ) / Real.pi) ^ M) ^ 2, by positivity, fun k a ha ↦ ?_⟩⟩
  have ha0 : 0 < a 0 := lt_of_lt_of_le zero_lt_one (mem_siegelCone.mp ha 0)
  have ha1 : 0 < a 1 := lt_of_lt_of_le zero_lt_one (mem_siegelCone.mp ha 1)
  rw [rankTwoKTypeCuspForm, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), Fin.prod_univ_two]
  linarith [mul_le_mul (exp_neg_mul_le_zpow_neg Real.pi_pos ha0 M)
    (exp_neg_mul_le_zpow_neg Real.pi_pos ha1 M) (Real.exp_pos _).le
    (mul_nonneg (by positivity) (zpow_nonneg ha0.le _))]

/-- Concrete rank-$(1, 1)$ bi-moderate dual-pair Gaussian theta kernel. -/
def biGaussianThetaKernel11 : (Unit × (Fin 1 → ℝ)) → (Unit × (Fin 1 → ℝ)) → ℂ :=
  fun g h ↦ Complex.ofReal (gaussianTheta1D ((g.2 0)⁻¹ ^ 2) * gaussianTheta1D ((h.2 0)⁻¹ ^ 2))

/-- Ground verification of `IsBiThetaModerateGrowth` for `biGaussianThetaKernel11`. -/
theorem isBiThetaModerateGrowth_biGaussianThetaKernel11 :
    IsBiThetaModerateGrowth 1 1 ((1 + 2 / Real.pi) ^ 2 * 16) (fun _ ↦ 2) (fun _ ↦ 2)
      Measure.count Measure.count biGaussianThetaKernel11 := by
  refine ⟨by positivity, ?_, fun g h hg hh ↦ ?_⟩
  · have hc_ray : ContinuousOn (fun x : ℝ ↦ gaussianTheta1D (x⁻¹ ^ 2)) (Ici 1) :=
      continuousOn_gaussianTheta1D_Ioi.comp
        ((continuousOn_inv₀.mono (fun x (hx : x ∈ Ici (1 : ℝ)) ↦
          (lt_of_lt_of_le zero_lt_one hx).ne')).pow 2)
        (fun x hx ↦ pow_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hx)) 2)
    have hm1 : AEStronglyMeasurable
        (fun g : Unit × (Fin 1 → ℝ) ↦ gaussianTheta1D ((g.2 0)⁻¹ ^ 2))
        (siegelMeasure Measure.count 1 1) :=
      ((hc_ray.comp (continuous_apply 0).continuousOn
        (fun a ha ↦ mem_siegelCone.mp ha 0)).aestronglyMeasurable
        (measurableSet_siegelCone 1 1)).comp_snd
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hm1.comp_fst.mul hm1.comp_snd)
  · have hray : ∀ x : ℝ, 1 ≤ x → gaussianTheta1D (x⁻¹ ^ 2) ≤ (1 + 2 / Real.pi) * 4 * x ^ 2 := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have h1 := gaussianTheta_inv_sq_le 1 hx0
      rw [gaussianTheta_eq_pow 1 (pow_pos (inv_pos.mpr hx0) 2), pow_one, pow_one] at h1
      have hinv : 0 ≤ 2 / Real.pi := by positivity
      nlinarith [(by ring : 2 * x ^ 2 / Real.pi = (2 / Real.pi) * x ^ 2)]
    rw [biGaussianThetaKernel11, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (gaussianTheta1D_nonneg _) (gaussianTheta1D_nonneg _)),
      Fin.prod_univ_one, Fin.prod_univ_one]
    linarith [mul_le_mul (hray _ (mem_siegelCone.mp hg 0)) (hray _ (mem_siegelCone.mp hh 0))
      (gaussianTheta1D_nonneg _) (by positivity)]

/-- Concrete rank-$(2, 1)$ $K$-equivariant polynomial bi-moderate theta kernel. -/
def biModulatedThetaKernel21 :
    (UnitAddCircle × (Fin 2 → ℝ)) → (UnitAddCircle × (Fin 1 → ℝ)) → ℂ :=
  fun g h ↦ (AddCircle.toCircle (g.1 - h.1) : ℂ) *
    Complex.ofReal (g.2 0 * g.2 1 * (h.2 0) ^ 2)

/-- Ground verification of `IsBiThetaModerateGrowth` for `biModulatedThetaKernel21`. -/
theorem isBiThetaModerateGrowth_biModulatedThetaKernel21 :
    IsBiThetaModerateGrowth 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2)
      (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle)
      biModulatedThetaKernel21 := by
  refine ⟨zero_le_one, ((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
    ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)))).mul
    (by fun_prop : Continuous (fun q : (UnitAddCircle × (Fin 2 → ℝ)) ×
      (UnitAddCircle × (Fin 1 → ℝ)) ↦
      Complex.ofReal (q.1.2 0 * q.1.2 1 * (q.2.2 0) ^ 2)))).aestronglyMeasurable,
    fun g h hg _ ↦ ?_⟩
  have hg0 : 0 ≤ g.2 0 := le_trans zero_le_one (mem_siegelCone.mp hg 0)
  have hg1 : 0 ≤ g.2 1 := le_trans zero_le_one (mem_siegelCone.mp hg 1)
  rw [biModulatedThetaKernel21, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg hg0 hg1) (sq_nonneg _)),
    Fin.prod_univ_two, Fin.prod_univ_one]
  simp

private lemma not_integrableOn_Ici_of_one_le {f : ℝ → ℝ}
    (hf : ∀ a ∈ Ici (1 : ℝ), 1 ≤ f a) : ¬ IntegrableOn f (Ici (1 : ℝ)) volume := by
  intro hint
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (1 : ℝ)) volume :=
    hint.mono' aestronglyMeasurable_const ((ae_restrict_mem measurableSet_Ici).mono (fun a ha ↦ by
      rw [Real.norm_of_nonneg zero_le_one]
      exact hf a ha))
  have hlt_top : volume (Ici (1 : ℝ)) < ∞ :=
    ((integrableOn_const_iff (C := (1 : ℝ)) (by simp)).mp hconst).resolve_left (by simp)
  simp [Real.volume_Ici] at hlt_top

/-- Sharpness counterexample: the non-cuspidal constant automorphic function $\varphi \equiv 1$
paired against the positive Gaussian theta kernel $\theta_1(a)$ on $[1, \infty)$ is NOT Lebesgue
integrable, showing that cuspidal decay is indispensable prior to regularization. -/
theorem not_integrable_constant_form_mul_theta_on_siegel :
    ¬ IntegrableOn (fun a : ℝ ↦ (1 : ℝ) * gaussianTheta1D a) (Ici (1 : ℝ)) volume :=
  not_integrableOn_Ici_of_one_le (fun a ha ↦ by
    simpa only [one_mul] using one_le_gaussianTheta1D (lt_of_lt_of_le zero_lt_one ha))

/-- Sharpness counterexample under dual Lagrangian dilation: $\varphi \equiv 1$ paired against
$\theta_1(a^{-2}) = \sum_{n \in \mathbb{Z}} \exp(-\pi a^{-2} n^2)$ is NOT integrable on
$[1, \infty)$. -/
theorem not_integrable_constant_form_mul_dualTheta_on_siegel :
    ¬ IntegrableOn (fun a : ℝ ↦ (1 : ℝ) * gaussianTheta1D (a⁻¹ ^ 2)) (Ici (1 : ℝ)) volume :=
  not_integrableOn_Ici_of_one_le (fun a ha ↦ by
    simpa only [one_mul] using
      one_le_gaussianTheta1D (pow_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one ha)) 2))

/-- Critical-exponent sharpness counterexample: even with boundary harmonic decay $a^{-1}$ ($p = 1$
in the Pareto threshold $p > 1$), $a \mapsto a^{-1} \theta_1(a)$ fails to be integrable on
$[1, \infty)$. -/
theorem not_integrableOn_inv_mul_theta_on_siegel :
    ¬ IntegrableOn (fun a : ℝ ↦ a⁻¹ * gaussianTheta1D a) (Ici (1 : ℝ)) volume := by
  intro hint
  have hm : AEStronglyMeasurable (fun a : ℝ ↦ a ^ (-1 : ℝ))
      ((volume : Measure ℝ).restrict (Ioi (1 : ℝ))) :=
    (continuousOn_id.rpow_const (fun a (ha : a ∈ Ioi (1 : ℝ)) ↦
      Or.inl (lt_trans zero_lt_one ha).ne')).aestronglyMeasurable measurableSet_Ioi
  have hrpow : IntegrableOn (fun a : ℝ ↦ a ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume :=
    (hint.mono_set Ioi_subset_Ici_self).mono' hm
      ((ae_restrict_mem measurableSet_Ioi).mono (fun a ha ↦ by
        have ha_pos : 0 < a := lt_trans zero_lt_one ha
        rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_pos.mpr ha_pos).le]
        exact le_mul_of_one_le_right (inv_pos.mpr ha_pos).le (one_le_gaussianTheta1D ha_pos)))
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := (1 : ℝ)) (le_refl (-1 : ℝ)) hrpow

end

end UnitaryShimura.ThetaBochner

end
