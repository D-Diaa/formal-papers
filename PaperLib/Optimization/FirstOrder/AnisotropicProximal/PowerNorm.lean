/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Anisotropic Power Norms, Power Kernels, and Epigraphical Scaling

This module develops the power-norm, power-kernel, and epigraphical-scaling calculus on
finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin m)` for anisotropic proximal
optimization (uniform convexity and `EuclideanSpace ℝ (Fin 2)` sharpness witnesses are proved in
the companion module `PaperLib.Optimization.FirstOrder.AnisotropicProximal.UniformConvexity`):

1. **Power-norm geometry (`PowerNormKind`, `powerDualParam`, `powerNorm`, `powerDualNorm`)**:
   unified parameterization across the isotropic `.euclidean` ($\ell^2$) and separable `.lp`
   ($\ell^{p+1}$) geometries, conjugate parameter $q = p^{-1}$ satisfying
   `(p + 1).HolderConjugate (q + 1)` for `0 < p`, `PiLp` norm bridges, homogeneity, triangle
   inequality, continuity, norm equivalence with the Euclidean norm, and Hölder's inequality.
2. **Power kernels and Legendre conjugates (`powerKernel`, `powerConjKernel`, `powerKernelGrad`,
   `powerConjKernelGrad`)**: $C^1$ Fréchet/gradient calculus, dual-norm gradient identities,
   mutual gradient inversion, homogeneity, strict convexity, and exact Legendre–Fenchel
   conjugacy.
3. **Epigraphical scaling (`epiScale`)**: $\lambda \star f$ for $\lambda > 0$ and the indicator
   extension $\iota_{\{0\}}$ for $\lambda \le 0$, closed-form scaling of `powerKernel`, Fenchel
   conjugacy, and preservation of $\Gamma_0$.

## Main definitions

- `PaperLib.Optimization.PowerNormKind`, `PaperLib.Optimization.powerDualParam`,
  `PaperLib.Optimization.powerNorm`, `PaperLib.Optimization.powerDualNorm`.
- `PaperLib.Optimization.powerKernel`, `PaperLib.Optimization.powerConjKernel`,
  `PaperLib.Optimization.powerKernelGrad`, `PaperLib.Optimization.powerConjKernelGrad`,
  `PaperLib.Optimization.epiScale`.

## Main results

- `PaperLib.Optimization.holderConjugate_add_one`,
  `PaperLib.Optimization.powerNorm_lp_eq_piLp_norm`,
  `PaperLib.Optimization.powerDualNorm_lp_eq_piLp_norm`,
  `PaperLib.Optimization.powerNorm_add_le`, `PaperLib.Optimization.powerDualNorm_add_le`,
  `PaperLib.Optimization.exists_equiv_norm_powerNorm`,
  `PaperLib.Optimization.exists_equiv_norm_powerDualNorm`,
  `PaperLib.Optimization.abs_inner_le_powerNorm_mul_powerDualNorm`,
  `PaperLib.Optimization.exists_powerNorm_le_one_inner_eq_powerDualNorm`,
  `PaperLib.Optimization.sSup_inner_eq_powerDualNorm`.
- `PaperLib.Optimization.hasGradientAt_powerKernel`,
  `PaperLib.Optimization.contDiff_powerKernel`,
  `PaperLib.Optimization.hasGradientAt_powerConjKernel`,
  `PaperLib.Optimization.powerKernelGrad_comp_powerConjKernelGrad`,
  `PaperLib.Optimization.powerConjKernelGrad_comp_powerKernelGrad`,
  `PaperLib.Optimization.strictConvexOn_powerKernel`,
  `PaperLib.Optimization.strictConvexOn_powerConjKernel`,
  `PaperLib.Optimization.fenchelConjugate_powerKernel`,
  `PaperLib.Optimization.fenchelConjugate_powerConjKernel`.
- `PaperLib.Optimization.epiScale_powerKernel`,
  `PaperLib.Optimization.toReal_epiScale_powerKernel`,
  `PaperLib.Optimization.hasGradientAt_toReal_epiScale_powerKernel`,
  `PaperLib.Optimization.contDiff_toReal_epiScale_powerKernel`,
  `PaperLib.Optimization.gradient_toReal_epiScale_powerKernel`,
  `PaperLib.Optimization.fenchelConjugate_epiScale`,
  `PaperLib.Optimization.inGamma0_epiScale`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
- H. H. Bauschke, J. Bolte, and M. Teboulle, *A Descent Lemma Beyond Lipschitz Gradient
  Continuity: First-Order Methods Revisited and Applications*, Math. Oper. Res. (2017),
  doi:10.1287/moor.2016.0817.
- C. Zălinescu, *On uniformly convex functions*, J. Math. Anal. Appl. 95 (1983), 344–374,
  doi:10.1016/0022-247x(83)90112-9.
-/

public section

open Filter Set Topology
open VariationalAnalysis (InGamma0 inGamma0_iff)
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Power-norm kind and dual exponent parameter -/

/-- Choice of ambient norm geometry for anisotropic power kernels. -/
inductive PowerNormKind : Type
  | /-- Standard Euclidean $\ell^2$ geometry on `EuclideanSpace ℝ (Fin m)`. -/
    euclidean
  | /-- Separable $\ell^{p+1}$ power-norm geometry on `EuclideanSpace ℝ (Fin m)`. -/
    lp
  deriving DecidableEq, Repr

/-- The dual exponent parameter `p⁻¹` corresponding to primal exponent parameter `p`. -/
noncomputable def powerDualParam (p : ℝ) : ℝ := p⁻¹

/-- Definitional unfolding of `Optimization.powerDualParam`. -/
theorem powerDualParam_def (p : ℝ) : powerDualParam p = p⁻¹ := by rfl

@[simp, grind =]
theorem powerDualParam_one : powerDualParam 1 = 1 := by simp [powerDualParam_def]

@[simp, grind =]
theorem powerDualParam_two : powerDualParam 2 = 2⁻¹ := by rfl

@[simp, grind =]
theorem powerDualParam_powerDualParam {p : ℝ} (_hp : p ≠ 0) :
    powerDualParam (powerDualParam p) = p := by
  rw [powerDualParam_def, powerDualParam_def, inv_inv]

/-- For `0 < p`, the dual exponent parameter `powerDualParam p` is strictly positive. -/
theorem powerDualParam_pos {p : ℝ} (hp : 0 < p) : 0 < powerDualParam p :=
  inv_pos.2 hp

/-- For `0 < p`, `1 < powerDualParam p + 1`. -/
theorem one_lt_powerDualParam_add_one {p : ℝ} (hp : 0 < p) : 1 < powerDualParam p + 1 := by
  linarith [powerDualParam_pos hp]

/-- For every `0 < p` (and in particular `1 ≤ p`), `p + 1` and `powerDualParam p + 1` are
Hölder conjugate exponents. -/
theorem holderConjugate_add_one {p : ℝ} (hp : 0 < p) :
    (p + 1).HolderConjugate (powerDualParam p + 1) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  rw [powerDualParam_def]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hq1 : p⁻¹ + 1 ≠ 0 := (zero_lt_one.trans (one_lt_powerDualParam_add_one hp)).ne'
  field_simp [hp.ne', hp1, hq1]
  ring

/-! ### Anisotropic primal and dual power norms -/

section PowerNormDefs

variable {m : ℕ}

/-- The primal anisotropic power norm on `EuclideanSpace ℝ (Fin m)`: the Euclidean norm `‖x‖`
for `.euclidean`, and `(∑ i : Fin m, |x i| ^ (p + 1)) ^ (p + 1)⁻¹` for `.lp`. -/
noncomputable def powerNorm (kind : PowerNormKind) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  match kind with
  | .euclidean => ‖x‖
  | .lp => (∑ i : Fin m, |x i| ^ (p + 1)) ^ (p + 1)⁻¹

/-- The dual anisotropic power norm on `EuclideanSpace ℝ (Fin m)`: the Euclidean norm `‖y‖`
for `.euclidean`, and `(∑ i : Fin m, |y i| ^ (p⁻¹ + 1)) ^ (p⁻¹ + 1)⁻¹` for `.lp`. -/
noncomputable def powerDualNorm (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  powerNorm kind (powerDualParam p) y

/-- Definitional unfolding of `Optimization.powerNorm`. -/
theorem powerNorm_def (kind : PowerNormKind) (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerNorm kind p x = match kind with
      | .euclidean => ‖x‖
      | .lp => (∑ i : Fin m, |x i| ^ (p + 1)) ^ (p + 1)⁻¹ := by rfl

@[simp, grind =]
theorem powerNorm_euclidean (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerNorm .euclidean p x = ‖x‖ := by rfl

@[simp, grind =]
theorem powerNorm_lp (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerNorm .lp p x = (∑ i : Fin m, |x i| ^ (p + 1)) ^ (p + 1)⁻¹ := by rfl

/-- Definitional unfolding of `Optimization.powerDualNorm`. -/
theorem powerDualNorm_def (kind : PowerNormKind) (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm kind p y = match kind with
      | .euclidean => ‖y‖
      | .lp => (∑ i : Fin m, |y i| ^ (p⁻¹ + 1)) ^ (p⁻¹ + 1)⁻¹ := by
  cases kind <;> rfl

/-- Expression of `powerDualNorm` in terms of `powerNorm` at `powerDualParam p`. -/
theorem powerDualNorm_eq_powerNorm (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm kind p y = powerNorm kind (powerDualParam p) y := by rfl

@[simp, grind =]
theorem powerDualNorm_euclidean (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm .euclidean p y = ‖y‖ := by rfl

@[simp, grind =]
theorem powerDualNorm_lp (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm .lp p y = (∑ i : Fin m, |y i| ^ (p⁻¹ + 1)) ^ (p⁻¹ + 1)⁻¹ := by rfl

/-- Bridge identifying `powerNorm .lp p x` with the canonical `PiLp` norm for `0 < p + 1`. -/
theorem powerNorm_lp_eq_piLp_norm {p : ℝ} (hp : 0 < p + 1) (x : EuclideanSpace ℝ (Fin m)) :
    powerNorm .lp p x = ‖WithLp.toLp (ENNReal.ofReal (p + 1)) x.ofLp‖ := by
  have htoReal : (ENNReal.ofReal (p + 1)).toReal = p + 1 := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp), htoReal, powerNorm_lp]
  simp [Real.norm_eq_abs, one_div]

/-- Bridge identifying `powerDualNorm .lp p y` with the canonical `PiLp` norm for `0 < p`. -/
theorem powerDualNorm_lp_eq_piLp_norm {p : ℝ} (hp : 0 < p) (y : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm .lp p y = ‖WithLp.toLp (ENNReal.ofReal (p⁻¹ + 1)) y.ofLp‖ :=
  powerNorm_lp_eq_piLp_norm (by linarith [powerDualParam_pos hp]) y

/-- Nonnegativity of `powerNorm`. -/
theorem powerNorm_nonneg (kind : PowerNormKind) (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ powerNorm kind p x := by
  cases kind
  · exact norm_nonneg x
  · exact Real.rpow_nonneg
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) _

/-- Nonnegativity of `powerDualNorm`. -/
theorem powerDualNorm_nonneg (kind : PowerNormKind) (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ powerDualNorm kind p y :=
  powerNorm_nonneg kind (powerDualParam p) y

@[simp]
theorem powerNorm_zero (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1) :
    powerNorm kind p (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  cases kind
  · simp
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.2 hp).ne']

@[simp]
theorem powerDualNorm_zero (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    powerDualNorm kind p (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  powerNorm_zero kind (by linarith [powerDualParam_pos hp])

@[simp]
theorem powerNorm_neg (kind : PowerNormKind) (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerNorm kind p (-x) = powerNorm kind p x := by
  cases kind
  · exact norm_neg x
  · simp [powerNorm_lp]

@[simp]
theorem powerDualNorm_neg (kind : PowerNormKind) (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm kind p (-y) = powerDualNorm kind p y :=
  powerNorm_neg kind (powerDualParam p) y

/-- Positive/absolute homogeneity of `powerNorm` for `0 < p + 1`. -/
theorem powerNorm_smul (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    powerNorm kind p (c • x) = |c| * powerNorm kind p x := by
  cases kind
  · simp [norm_smul, Real.norm_eq_abs]
  · simp only [powerNorm_lp, PiLp.smul_apply, smul_eq_mul, abs_mul]
    simp_rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _),
      Real.rpow_rpow_inv (abs_nonneg c) hp.ne']

/-- Positive/absolute homogeneity of `powerDualNorm` for `0 < p`. -/
theorem powerDualNorm_smul (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm kind p (c • y) = |c| * powerDualNorm kind p y :=
  powerNorm_smul kind (by linarith [powerDualParam_pos hp]) c y

@[simp]
theorem powerNorm_eq_zero_iff (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1)
    {x : EuclideanSpace ℝ (Fin m)} :
    powerNorm kind p x = 0 ↔ x = 0 := by
  cases kind
  · exact norm_eq_zero
  · rw [powerNorm_lp, Real.rpow_eq_zero
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _)
        (inv_pos.2 hp).ne',
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _]
    simp_rw [Finset.mem_univ, forall_true_left,
      Real.rpow_eq_zero (abs_nonneg _) hp.ne', abs_eq_zero]
    exact ⟨fun h ↦ PiLp.ext h, fun h i ↦ by rw [h]; rfl⟩

@[simp]
theorem powerDualNorm_eq_zero_iff (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    {y : EuclideanSpace ℝ (Fin m)} :
    powerDualNorm kind p y = 0 ↔ y = 0 :=
  powerNorm_eq_zero_iff kind (by linarith [powerDualParam_pos hp])

/-- Strict positivity equivalence for `powerNorm`. -/
theorem powerNorm_pos_iff (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1)
    {x : EuclideanSpace ℝ (Fin m)} :
    0 < powerNorm kind p x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, powerNorm_eq_zero_iff kind hp]
  exact and_iff_right (powerNorm_nonneg kind p x)

/-- Strict positivity equivalence for `powerDualNorm`. -/
theorem powerDualNorm_pos_iff (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    {y : EuclideanSpace ℝ (Fin m)} :
    0 < powerDualNorm kind p y ↔ y ≠ 0 :=
  powerNorm_pos_iff kind (by linarith [powerDualParam_pos hp])

/-- Triangle inequality for `powerNorm` whenever `0 ≤ p` (in particular for `1 ≤ p`). -/
theorem powerNorm_add_le (kind : PowerNormKind) {p : ℝ} (hp : 0 ≤ p)
    (x y : EuclideanSpace ℝ (Fin m)) :
    powerNorm kind p (x + y) ≤ powerNorm kind p x + powerNorm kind p y := by
  cases kind
  · exact norm_add_le x y
  · simpa only [powerNorm_lp, PiLp.add_apply, one_div] using
      Real.Lp_add_le Finset.univ x y (by linarith)

/-- Triangle inequality for `powerDualNorm` whenever `0 < p` (in particular for `1 ≤ p`). -/
theorem powerDualNorm_add_le (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x y : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm kind p (x + y) ≤ powerDualNorm kind p x + powerDualNorm kind p y :=
  powerNorm_add_le kind (powerDualParam_pos hp).le x y

/-- Continuity of `powerNorm kind p` on `EuclideanSpace ℝ (Fin m)` for `0 < p + 1`. -/
theorem continuous_powerNorm (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1) :
    Continuous (powerNorm kind p : EuclideanSpace ℝ (Fin m) → ℝ) := by
  cases kind
  · exact continuous_norm
  · have heq : (powerNorm .lp p : EuclideanSpace ℝ (Fin m) → ℝ) =
        fun x ↦ (∑ i : Fin m, |x i| ^ (p + 1)) ^ (p + 1)⁻¹ :=
      funext (powerNorm_lp p)
    rw [heq]
    refine (Real.continuous_rpow_const (inv_pos.2 hp).le).comp ?_
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (Real.continuous_rpow_const hp.le).comp ((PiLp.continuous_apply 2 _ i).abs)

/-- Continuity of `powerDualNorm kind p` on `EuclideanSpace ℝ (Fin m)` for `0 < p`. -/
theorem continuous_powerDualNorm (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    Continuous (powerDualNorm kind p : EuclideanSpace ℝ (Fin m) → ℝ) :=
  continuous_powerNorm kind (by linarith [powerDualParam_pos hp])

private lemma lp_norm_antitone {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (x : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, |x i| ^ s) ^ s⁻¹ ≤ (∑ i : Fin m, |x i| ^ r) ^ r⁻¹ := by
  have hs : 0 < s := hr.trans_le hrs
  set R : ℝ := (∑ i : Fin m, |x i| ^ r) ^ r⁻¹
  have hR_nn : 0 ≤ R :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) _
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · have hsum0 : ∑ i : Fin m, |x i| ^ r = 0 := by
      have := congrArg (· ^ r) hR0.symm
      rwa [Real.zero_rpow hr.ne',
        Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦
          Real.rpow_nonneg (abs_nonneg (x i)) _) hr.ne'] at this
    have hx0 : ∀ i : Fin m, x i = 0 := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Real.rpow_nonneg (abs_nonneg (x j)) _).1 hsum0 i (Finset.mem_univ i)
      exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg _) hr.ne').1 hi)
    simp [← hR0, hx0, Real.zero_rpow hs.ne', Real.zero_rpow (inv_pos.2 hs).ne']
  · have hsum_R : ∑ i : Fin m, |x i| ^ r = R ^ r :=
      (Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦
        Real.rpow_nonneg (abs_nonneg (x i)) _) hr.ne').symm
    have hcoord : ∀ i : Fin m, |x i| / R ≤ 1 := fun i ↦ by
      refine (div_le_one hR_pos).2 ?_
      have hle_sum : |x i| ^ r ≤ R ^ r := by
        rw [← hsum_R]
        exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) _)
          (Finset.mem_univ i)
      exact (Real.rpow_le_rpow_iff (abs_nonneg _) hR_nn hr).1 hle_sum
    have hdiv_sum : (∑ i : Fin m, |x i| ^ s) / R ^ s ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ i : Fin m, |x i| ^ s / R ^ s
          = ∑ i : Fin m, (|x i| / R) ^ s := Finset.sum_congr rfl fun i _ ↦
              (Real.div_rpow (abs_nonneg (x i)) hR_pos.le s).symm
        _ ≤ ∑ i : Fin m, (|x i| / R) ^ r := Finset.sum_le_sum fun i _ ↦
              Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hR_pos.le)
                (hcoord i) hr.le hrs
        _ = (∑ i : Fin m, |x i| ^ r) / R ^ r := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun i _ ↦
                Real.div_rpow (abs_nonneg (x i)) hR_pos.le r
        _ = 1 := by rw [hsum_R, div_self (Real.rpow_pos_of_pos hR_pos r).ne']
    have hpow_le : ∑ i : Fin m, |x i| ^ s ≤ R ^ s :=
      (div_le_one (Real.rpow_pos_of_pos hR_pos s)).1 hdiv_sum
    have hpow_le' : ((∑ i : Fin m, |x i| ^ s) ^ s⁻¹) ^ s ≤ R ^ s := by
      rwa [Real.rpow_inv_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) hs.ne']
    exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) _) hR_nn hs).1
      hpow_le'

private lemma lp_norm_le_const_mul {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (x : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, |x i| ^ r) ^ r⁻¹ ≤
      (max (m : ℝ) 1) ^ (r⁻¹ - s⁻¹) * (∑ i : Fin m, |x i| ^ s) ^ s⁻¹ := by
  have hs : 0 < s := hr.trans_le hrs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.zero_rpow (inv_pos.2 hr).ne', Real.zero_rpow (inv_pos.2 hs).ne']
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmax_m : max (m : ℝ) 1 = m := max_eq_left (by exact_mod_cast hm)
  have hpow := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i : Fin m ↦ |x i| ^ r)
    (p := s / r) ((one_le_div hr).2 hrs)
  have hcard : ((Finset.univ : Finset (Fin m)).card : ℝ) = m := by simp
  have hleft : (∑ i : Fin m, |(|x i| ^ r)|) ^ (s / r) = (∑ i : Fin m, |x i| ^ r) ^ (s / r) := by
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hright : ∑ i : Fin m, |(|x i| ^ r)| ^ (s / r) = ∑ i : Fin m, |x i| ^ s := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ hr.ne']
  rw [hcard, hleft, hright] at hpow
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) _)
    hpow (inv_pos.2 hs).le
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _),
    show s / r * s⁻¹ = r⁻¹ by field_simp [hr.ne', hs.ne'],
    Real.mul_rpow (Real.rpow_nonneg hm_pos.le _)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _),
    ← Real.rpow_mul hm_pos.le,
    show (s / r - 1) * s⁻¹ = r⁻¹ - s⁻¹ by field_simp [hr.ne', hs.ne']] at hroot
  rw [hmax_m]
  exact hroot

private lemma norm_eq_lp_two (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ = (∑ i : Fin m, |x i| ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two]

/-- For `1 ≤ p`, `powerNorm kind p x ≤ ‖x‖`. -/
theorem powerNorm_le_norm (kind : PowerNormKind) {p : ℝ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin m)) :
    powerNorm kind p x ≤ ‖x‖ := by
  cases kind
  · exact le_rfl
  · rw [powerNorm_lp, norm_eq_lp_two]
    exact lp_norm_antitone zero_lt_two (by linarith) x

/-- For `1 ≤ p`, `‖y‖ ≤ powerDualNorm kind p y`. -/
theorem norm_le_powerDualNorm (kind : PowerNormKind) {p : ℝ} (hp : 1 ≤ p)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ≤ powerDualNorm kind p y := by
  cases kind
  · exact le_rfl
  · rw [powerDualNorm_lp, norm_eq_lp_two]
    have hle2 : p⁻¹ + 1 ≤ 2 := by linarith [inv_le_one_of_one_le₀ hp]
    exact lp_norm_antitone (by linarith [inv_pos.2 (zero_lt_one.trans_le hp)]) hle2 y

/-- Norm equivalence between `powerNorm kind p` and `‖·‖` on `EuclideanSpace ℝ (Fin m)` for
`1 ≤ p`. -/
theorem exists_equiv_norm_powerNorm (kind : PowerNormKind) {p : ℝ} (hp : 1 ≤ p) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin m),
      c₁ * ‖x‖ ≤ powerNorm kind p x ∧ powerNorm kind p x ≤ c₂ * ‖x‖ := by
  cases kind
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ by simp⟩
  · have hM_pos : (0 : ℝ) < max (m : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hc_pos : (0 : ℝ) < ((max (m : ℝ) 1) ^ ((2 : ℝ)⁻¹ - (p + 1)⁻¹))⁻¹ :=
      inv_pos.2 (Real.rpow_pos_of_pos hM_pos _)
    refine ⟨((max (m : ℝ) 1) ^ ((2 : ℝ)⁻¹ - (p + 1)⁻¹))⁻¹, hc_pos, 1, zero_lt_one, fun x ↦ ?_⟩
    refine ⟨?_, by simpa only [one_mul] using powerNorm_le_norm .lp hp x⟩
    have hbound := lp_norm_le_const_mul zero_lt_two (by linarith : (2 : ℝ) ≤ p + 1) x
    rw [← norm_eq_lp_two, ← powerNorm_lp] at hbound
    rwa [inv_mul_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)]

/-- Norm equivalence between `powerDualNorm kind p` and `‖·‖` on `EuclideanSpace ℝ (Fin m)` for
`1 ≤ p`. -/
theorem exists_equiv_norm_powerDualNorm (kind : PowerNormKind) {p : ℝ} (hp : 1 ≤ p) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin m),
      c₁ * ‖y‖ ≤ powerDualNorm kind p y ∧ powerDualNorm kind p y ≤ c₂ * ‖y‖ := by
  cases kind
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun y ↦ by simp⟩
  · have hM_pos : (0 : ℝ) < max (m : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hq_pos : 0 < p⁻¹ + 1 := by linarith [inv_pos.2 (zero_lt_one.trans_le hp)]
    have hc_pos : (0 : ℝ) < (max (m : ℝ) 1) ^ ((p⁻¹ + 1)⁻¹ - (2 : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos hM_pos _
    refine ⟨1, zero_lt_one, (max (m : ℝ) 1) ^ ((p⁻¹ + 1)⁻¹ - (2 : ℝ)⁻¹), hc_pos, fun y ↦ ?_⟩
    refine ⟨by simpa only [one_mul] using norm_le_powerDualNorm .lp hp y, ?_⟩
    have hle2 : p⁻¹ + 1 ≤ 2 := by linarith [inv_le_one_of_one_le₀ hp]
    have hbound := lp_norm_le_const_mul hq_pos hle2 y
    rwa [← norm_eq_lp_two, ← powerDualNorm_lp] at hbound

/-- **Hölder inequality** for `powerNorm` and `powerDualNorm` (`0 < p`). -/
theorem abs_inner_le_powerNorm_mul_powerDualNorm (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x y : EuclideanSpace ℝ (Fin m)) :
    |⟪x, y⟫_ℝ| ≤ powerNorm kind p x * powerDualNorm kind p y := by
  cases kind
  · exact abs_real_inner_le_norm x y
  · rw [PiLp.inner_apply]
    have habs : |∑ i : Fin m, ⟪x i, y i⟫_ℝ| ≤ ∑ i : Fin m, |x i| * |y i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [RCLike.inner_apply, conj_trivial, abs_mul, mul_comm]
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (holderConjugate_add_one hp)
      (fun i _ ↦ abs_nonneg (x i)) (fun i _ ↦ abs_nonneg (y i))
    simp only [one_div, powerNorm_lp, powerDualNorm_lp] at hhold ⊢
    exact habs.trans hhold

/-- Non-absolute Hölder inequality `⟪x, y⟫_ℝ ≤ powerNorm kind p x * powerDualNorm kind p y`. -/
theorem inner_le_powerNorm_mul_powerDualNorm (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, y⟫_ℝ ≤ powerNorm kind p x * powerDualNorm kind p y :=
  (le_abs_self _).trans (abs_inner_le_powerNorm_mul_powerDualNorm kind hp x y)

end PowerNormDefs

/-! ### Anisotropic power kernels, conjugate kernels, gradients, and Fenchel conjugates -/

section PowerKernels

variable {m : ℕ}

/-- The primal anisotropic power kernel
`φ(x) = (p + 1)⁻¹ * (powerNorm kind p x) ^ (p + 1)`. -/
noncomputable def powerKernel (kind : PowerNormKind) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (p + 1)⁻¹ * powerNorm kind p x ^ (p + 1)

/-- The conjugate anisotropic power kernel
`φ⋆(y) = (p⁻¹ + 1)⁻¹ * (powerDualNorm kind p y) ^ (p⁻¹ + 1)`. -/
noncomputable def powerConjKernel (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  powerKernel kind (powerDualParam p) y

/-- The gradient map of `powerKernel kind p`:
`‖x‖ ^ (p - 1) • x` for `.euclidean`, and `WithLp.toLp 2 (fun i ↦ |x i| ^ (p - 1) * x i)`
for `.lp`. -/
noncomputable def powerKernelGrad (kind : PowerNormKind) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  match kind with
  | .euclidean => ‖x‖ ^ (p - 1) • x
  | .lp => WithLp.toLp 2 (fun i ↦ |x i| ^ (p - 1) * x i)

/-- The gradient map of `powerConjKernel kind p`:
`‖y‖ ^ (p⁻¹ - 1) • y` for `.euclidean`, and `WithLp.toLp 2 (fun i ↦ |y i| ^ (p⁻¹ - 1) * y i)`
for `.lp`. -/
noncomputable def powerConjKernelGrad (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  powerKernelGrad kind (powerDualParam p) y

/-- Definitional unfolding of `Optimization.powerKernel`. -/
theorem powerKernel_def (kind : PowerNormKind) (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernel kind p x = (p + 1)⁻¹ * powerNorm kind p x ^ (p + 1) := by rfl

@[simp, grind =]
theorem powerKernel_euclidean (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernel .euclidean p x = (p + 1)⁻¹ * ‖x‖ ^ (p + 1) := by rfl

@[simp, grind =]
theorem powerKernel_lp {p : ℝ} (hp : 0 < p + 1) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernel .lp p x = (p + 1)⁻¹ * ∑ i : Fin m, |x i| ^ (p + 1) := by
  rw [powerKernel_def, powerNorm_lp, Real.rpow_inv_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) hp.ne']

/-- Definitional unfolding of `Optimization.powerConjKernel`. -/
theorem powerConjKernel_def (kind : PowerNormKind) (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernel kind p y = (p⁻¹ + 1)⁻¹ * powerDualNorm kind p y ^ (p⁻¹ + 1) := by rfl

/-- Expression of `powerConjKernel` as `powerKernel` at `powerDualParam p`. -/
theorem powerConjKernel_eq_powerKernel (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernel kind p y = powerKernel kind (powerDualParam p) y := by rfl

@[simp, grind =]
theorem powerConjKernel_euclidean (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernel .euclidean p y = (p⁻¹ + 1)⁻¹ * ‖y‖ ^ (p⁻¹ + 1) := by rfl

@[simp, grind =]
theorem powerConjKernel_lp {p : ℝ} (hp : 0 < p) (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernel .lp p y = (p⁻¹ + 1)⁻¹ * ∑ i : Fin m, |y i| ^ (p⁻¹ + 1) :=
  powerKernel_lp (by linarith [powerDualParam_pos hp]) y

/-- Definitional unfolding of `Optimization.powerKernelGrad`. -/
theorem powerKernelGrad_def (kind : PowerNormKind) (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad kind p x = match kind with
      | .euclidean => ‖x‖ ^ (p - 1) • x
      | .lp => WithLp.toLp 2 (fun i ↦ |x i| ^ (p - 1) * x i) := by rfl

@[simp, grind =]
theorem powerKernelGrad_euclidean (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad .euclidean p x = ‖x‖ ^ (p - 1) • x := by rfl

@[simp, grind =]
theorem powerKernelGrad_lp (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad .lp p x = WithLp.toLp 2 (fun i ↦ |x i| ^ (p - 1) * x i) := by rfl

/-- Definitional unfolding of `Optimization.powerConjKernelGrad`. -/
theorem powerConjKernelGrad_def (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernelGrad kind p y = match kind with
      | .euclidean => ‖y‖ ^ (p⁻¹ - 1) • y
      | .lp => WithLp.toLp 2 (fun i ↦ |y i| ^ (p⁻¹ - 1) * y i) := by
  cases kind <;> rfl

/-- Expression of `powerConjKernelGrad` as `powerKernelGrad` at `powerDualParam p`. -/
theorem powerConjKernelGrad_eq_powerKernelGrad (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernelGrad kind p y = powerKernelGrad kind (powerDualParam p) y := by rfl

@[simp, grind =]
theorem powerConjKernelGrad_euclidean (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernelGrad .euclidean p y = ‖y‖ ^ (p⁻¹ - 1) • y := by rfl

@[simp, grind =]
theorem powerConjKernelGrad_lp (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernelGrad .lp p y = WithLp.toLp 2 (fun i ↦ |y i| ^ (p⁻¹ - 1) * y i) := by rfl

/-- Nonnegativity of `powerKernel` for `0 < p + 1`. -/
theorem powerKernel_nonneg (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1)
    (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ powerKernel kind p x :=
  mul_nonneg (inv_pos.2 hp).le (Real.rpow_nonneg (powerNorm_nonneg kind p x) _)

/-- Nonnegativity of `powerConjKernel` for `0 < p`. -/
theorem powerConjKernel_nonneg (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ powerConjKernel kind p y :=
  powerKernel_nonneg kind (by linarith [powerDualParam_pos hp]) y

@[simp]
theorem powerKernel_zero (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1) :
    powerKernel kind p (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  rw [powerKernel_def, powerNorm_zero kind hp, Real.zero_rpow hp.ne', mul_zero]

@[simp]
theorem powerConjKernel_zero (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    powerConjKernel kind p (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  powerKernel_zero kind (by linarith [powerDualParam_pos hp])

@[simp]
theorem powerKernel_neg (kind : PowerNormKind) (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernel kind p (-x) = powerKernel kind p x := by
  rw [powerKernel_def, powerNorm_neg, ← powerKernel_def]

@[simp]
theorem powerConjKernel_neg (kind : PowerNormKind) (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernel kind p (-y) = powerConjKernel kind p y :=
  powerKernel_neg kind (powerDualParam p) y

@[simp]
theorem powerKernel_eq_zero_iff (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1)
    {x : EuclideanSpace ℝ (Fin m)} :
    powerKernel kind p x = 0 ↔ x = 0 := by
  rw [powerKernel_def, mul_eq_zero, or_iff_right (inv_pos.2 hp).ne',
    Real.rpow_eq_zero (powerNorm_nonneg kind p x) hp.ne', powerNorm_eq_zero_iff kind hp]

@[simp]
theorem powerConjKernel_eq_zero_iff (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    {y : EuclideanSpace ℝ (Fin m)} :
    powerConjKernel kind p y = 0 ↔ y = 0 :=
  powerKernel_eq_zero_iff kind (by linarith [powerDualParam_pos hp])

/-- Homogeneity of degree `p + 1` for `powerKernel`: `powerKernel kind p (c • x) =
|c| ^ (p + 1) * powerKernel kind p x`. -/
theorem powerKernel_smul (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    powerKernel kind p (c • x) = |c| ^ (p + 1) * powerKernel kind p x := by
  rw [powerKernel_def, powerNorm_smul kind hp,
    Real.mul_rpow (abs_nonneg c) (powerNorm_nonneg kind p x), powerKernel_def]
  ring

/-- Homogeneity of degree `p⁻¹ + 1` for `powerConjKernel`: `powerConjKernel kind p (c • y) =
|c| ^ (p⁻¹ + 1) * powerConjKernel kind p y`. -/
theorem powerConjKernel_smul (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernel kind p (c • y) = |c| ^ (p⁻¹ + 1) * powerConjKernel kind p y :=
  powerKernel_smul kind (by linarith [powerDualParam_pos hp]) c y

@[simp]
theorem powerKernelGrad_zero (kind : PowerNormKind) (p : ℝ) :
    powerKernelGrad kind p (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  cases kind
  · simp
  · ext i; simp

@[simp]
theorem powerConjKernelGrad_zero (kind : PowerNormKind) (p : ℝ) :
    powerConjKernelGrad kind p (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  powerKernelGrad_zero kind (powerDualParam p)

/-- Oddness of `powerKernelGrad`: `powerKernelGrad kind p (-x) = -powerKernelGrad kind p x`. -/
theorem powerKernelGrad_neg (kind : PowerNormKind) (p : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad kind p (-x) = -powerKernelGrad kind p x := by
  cases kind
  · simp [powerKernelGrad_euclidean, norm_neg, smul_neg]
  · ext i; simp [powerKernelGrad_lp, abs_neg]

/-- Oddness of `powerConjKernelGrad`. -/
theorem powerConjKernelGrad_neg (kind : PowerNormKind) (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    powerConjKernelGrad kind p (-y) = -powerConjKernelGrad kind p y :=
  powerKernelGrad_neg kind (powerDualParam p) y

/-- Positive homogeneity of `powerKernelGrad` for `0 ≤ c` and `0 < p`. -/
theorem powerKernelGrad_smul_of_nonneg (kind : PowerNormKind) {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad kind p (c • x) = c ^ p • powerKernelGrad kind p x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.zero_rpow hp.ne']
  cases kind
  · simp only [powerKernelGrad_euclidean, norm_smul, Real.norm_of_nonneg hc,
      Real.mul_rpow hc (norm_nonneg x), smul_smul]
    congr 1
    rw [mul_right_comm (c ^ (p - 1)), ← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
  · ext i
    simp only [powerKernelGrad_lp, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
    rw [← mul_assoc, mul_right_comm (c ^ (p - 1)), ← mul_assoc,
      ← Real.rpow_add_one hc_pos.ne', sub_add_cancel]

/-- Exact gradient of `powerKernel kind p` at every `x : EuclideanSpace ℝ (Fin m)` for `0 < p`. -/
theorem hasGradientAt_powerKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (powerKernel kind p) (powerKernelGrad kind p x) x := by
  have hp1 : 1 < p + 1 := by linarith
  have hp1_ne : p + 1 ≠ 0 := (zero_lt_one.trans hp1).ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  cases kind
  · have hd := (hasFDerivAt_norm_rpow x hp1).const_mul (p + 1)⁻¹
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      powerKernelGrad_euclidean, real_inner_smul_left]
    rw [show p + 1 - 2 = p - 1 by ring]
    field_simp [hp1_ne]
  · have heq : powerKernel .lp p =
        fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, (p + 1)⁻¹ * |z i| ^ (p + 1) := by
      ext z; rw [powerKernel_lp (by linarith), Finset.mul_sum]
    rw [heq]
    have hterm (i : Fin m) : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin m) ↦ (p + 1)⁻¹ * |z i| ^ (p + 1))
        ((|x i| ^ (p - 1) * x i) • (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i :
          EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) x := by
      have h1d := (hasDerivAt_abs_rpow (x i) hp1).const_mul (p + 1)⁻¹
      have h1d' : HasDerivAt (fun t : ℝ ↦ (p + 1)⁻¹ * |t| ^ (p + 1))
          (|x i| ^ (p - 1) * x i) (x i) := by
        convert h1d using 1
        rw [show p + 1 - 2 = p - 1 by ring]
        field_simp [hp1_ne]
      have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z i)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i) x :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).hasFDerivAt
      convert h1d'.comp_hasFDerivAt x hproj using 1
      ext v
      simp [mul_comm]
    convert HasFDerivAt.fun_sum (fun i _ ↦ hterm i) using 1
    ext v
    simp only [sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, powerKernelGrad_lp,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `C¹` smoothness of `powerKernel kind p` on `EuclideanSpace ℝ (Fin m)` for `0 < p`. -/
theorem contDiff_powerKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    ContDiff ℝ 1 (powerKernel kind p : EuclideanSpace ℝ (Fin m) → ℝ) := by
  have hp1 : 1 < p + 1 := by linarith
  cases kind
  · exact (contDiff_norm_rpow hp1).const_smul (p + 1)⁻¹
  · have heq : powerKernel .lp p =
        fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, (p + 1)⁻¹ * |z i| ^ (p + 1) := by
      ext z; rw [powerKernel_lp (by linarith), Finset.mul_sum]
    rw [heq]
    refine ContDiff.sum fun i _ ↦ ?_
    have h1d : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ (p + 1)) := by
      simpa only [Real.norm_eq_abs] using contDiff_norm_rpow (E := ℝ) hp1
    exact (h1d.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).contDiff).const_smul
      (p + 1)⁻¹

/-- `gradient (powerKernel kind p) x = powerKernelGrad kind p x` for `0 < p`. -/
theorem gradient_powerKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin m)) :
    gradient (powerKernel kind p) x = powerKernelGrad kind p x :=
  (hasGradientAt_powerKernel kind hp x).gradient

/-- Continuity of `powerKernelGrad kind p` on `EuclideanSpace ℝ (Fin m)` for `0 < p`. -/
theorem continuous_powerKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    Continuous (powerKernelGrad kind p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  have heq : (powerKernelGrad kind p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (fderiv ℝ (powerKernel kind p) x) := by
    funext x
    symm
    rw [LinearIsometryEquiv.symm_apply_eq, (hasGradientAt_powerKernel kind hp x).hasFDerivAt.fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp
    ((contDiff_powerKernel kind hp).continuous_fderiv one_ne_zero)

/-- Exact gradient of `powerConjKernel kind p` at every `y : EuclideanSpace ℝ (Fin m)` for
`0 < p`. -/
theorem hasGradientAt_powerConjKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (powerConjKernel kind p) (powerConjKernelGrad kind p y) y :=
  hasGradientAt_powerKernel kind (powerDualParam_pos hp) y

/-- `C¹` smoothness of `powerConjKernel kind p` on `EuclideanSpace ℝ (Fin m)` for `0 < p`. -/
theorem contDiff_powerConjKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    ContDiff ℝ 1 (powerConjKernel kind p : EuclideanSpace ℝ (Fin m) → ℝ) :=
  contDiff_powerKernel kind (powerDualParam_pos hp)

/-- `gradient (powerConjKernel kind p) y = powerConjKernelGrad kind p y` for `0 < p`. -/
theorem gradient_powerConjKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin m)) :
    gradient (powerConjKernel kind p) y = powerConjKernelGrad kind p y :=
  (hasGradientAt_powerConjKernel kind hp y).gradient

/-- Continuity of `powerConjKernelGrad kind p` on `EuclideanSpace ℝ (Fin m)` for `0 < p`. -/
theorem continuous_powerConjKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    Continuous (powerConjKernelGrad kind p :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :=
  continuous_powerKernelGrad kind (powerDualParam_pos hp)

private lemma abs_rpow_sub_one_mul_self {p : ℝ} (hp : p ≠ 0) (t : ℝ) :
    |(|t| ^ (p - 1) * t)| = |t| ^ p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hp]
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
      ← Real.rpow_add_one (abs_pos.2 ht).ne', sub_add_cancel]

private lemma rpow_sub_one_mul_self_rpow_sub_one {p q t : ℝ} (hpq : p * q = 1) :
    |(|t| ^ (q - 1) * t)| ^ (p - 1) * (|t| ^ (q - 1) * t) = t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hq0 : q ≠ 0 := right_ne_zero_of_mul_eq_one hpq
    have hq : |(|t| ^ (q - 1) * t)| = |t| ^ q := abs_rpow_sub_one_mul_self hq0 t
    rw [hq, ← Real.rpow_mul (abs_nonneg t), ← mul_assoc, ← Real.rpow_add (abs_pos.2 ht)]
    have hexp : q * (p - 1) + (q - 1) = 0 := by linarith
    rw [hexp, Real.rpow_zero, one_mul]

/-- Dual-norm identity for `powerKernelGrad`:
`powerDualNorm kind p (powerKernelGrad kind p x) = (powerNorm kind p x) ^ p` for `0 < p`. -/
theorem powerDualNorm_powerKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin m)) :
    powerDualNorm kind p (powerKernelGrad kind p x) = powerNorm kind p x ^ p := by
  cases kind
  · simp only [powerDualNorm_euclidean, powerKernelGrad_euclidean, powerNorm_euclidean]
    by_cases hx : x = 0
    · simp [hx, Real.zero_rpow hp.ne']
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _),
        ← Real.rpow_add_one hnx.ne', sub_add_cancel]
  · simp only [powerDualNorm_lp, powerKernelGrad_lp, powerNorm_lp]
    have hsum : ∑ i : Fin m, |(|x i| ^ (p - 1) * x i)| ^ (p⁻¹ + 1) =
        ∑ i : Fin m, |x i| ^ (p + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_rpow_sub_one_mul_self hp.ne' (x i), ← Real.rpow_mul (abs_nonneg _),
        show p * (p⁻¹ + 1) = p + 1 by field_simp [hp.ne']; ring]
    rw [hsum, ← Real.rpow_mul
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _)]
    congr 1
    have hp1 : p + 1 ≠ 0 := by linarith
    have hq1 : p⁻¹ + 1 ≠ 0 := (zero_lt_one.trans (one_lt_powerDualParam_add_one hp)).ne'
    field_simp [hp.ne', hp1, hq1]
    ring

/-- Primal-norm identity for `powerConjKernelGrad`:
`powerNorm kind p (powerConjKernelGrad kind p y) = (powerDualNorm kind p y) ^ p⁻¹` for `0 < p`. -/
theorem powerNorm_powerConjKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerNorm kind p (powerConjKernelGrad kind p y) = powerDualNorm kind p y ^ p⁻¹ := by
  rw [powerDualNorm_eq_powerNorm, powerConjKernelGrad_eq_powerKernelGrad]
  simpa only [powerDualNorm_eq_powerNorm, powerDualParam_def, inv_inv] using
    powerDualNorm_powerKernelGrad kind (powerDualParam_pos hp) y

/-- Left/right inverse property of gradients:
`powerKernelGrad kind p (powerConjKernelGrad kind p y) = y` for `0 < p`. -/
theorem powerKernelGrad_comp_powerConjKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad kind p (powerConjKernelGrad kind p y) = y := by
  cases kind
  · simp only [powerConjKernelGrad_euclidean, powerKernelGrad_euclidean]
    by_cases hy : y = 0
    · simp [hy]
    · have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hny.le _),
        ← Real.rpow_add_one hny.ne', sub_add_cancel, smul_smul, ← Real.rpow_mul hny.le,
        ← Real.rpow_add hny]
      have hexp : p⁻¹ * (p - 1) + (p⁻¹ - 1) = 0 := by field_simp [hp.ne']; ring
      rw [hexp, Real.rpow_zero, one_smul]
  · ext i
    simp only [powerConjKernelGrad_lp, powerKernelGrad_lp, PiLp.toLp_apply]
    exact rpow_sub_one_mul_self_rpow_sub_one (mul_inv_cancel₀ hp.ne')

/-- Converse inverse property of gradients:
`powerConjKernelGrad kind p (powerKernelGrad kind p x) = x` for `0 < p`. -/
theorem powerConjKernelGrad_comp_powerKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin m)) :
    powerConjKernelGrad kind p (powerKernelGrad kind p x) = x := by
  rw [powerConjKernelGrad_eq_powerKernelGrad]
  simpa only [powerConjKernelGrad_eq_powerKernelGrad,
    powerDualParam_powerDualParam hp.ne'] using
    powerKernelGrad_comp_powerConjKernelGrad kind (powerDualParam_pos hp) x

/-- Energy identity at the conjugate gradient:
`powerKernel kind p (powerConjKernelGrad kind p y) = p⁻¹ * powerConjKernel kind p y` for `0 < p`. -/
theorem powerKernel_powerConjKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin m)) :
    powerKernel kind p (powerConjKernelGrad kind p y) = p⁻¹ * powerConjKernel kind p y := by
  rw [powerKernel_def, powerNorm_powerConjKernelGrad kind hp y,
    ← Real.rpow_mul (powerDualNorm_nonneg kind p y), powerConjKernel_def]
  have hq1 : p⁻¹ + 1 ≠ 0 := (zero_lt_one.trans (one_lt_powerDualParam_add_one hp)).ne'
  have hexp : p⁻¹ * (p + 1) = p⁻¹ + 1 := by field_simp [hp.ne']; ring
  have hcoeff : (p + 1)⁻¹ = p⁻¹ * (p⁻¹ + 1)⁻¹ := by
    field_simp [hp.ne', (by linarith : p + 1 ≠ 0), hq1]
    ring
  rw [hexp, hcoeff, mul_assoc]

/-- Dual energy identity at the primal gradient:
`powerConjKernel kind p (powerKernelGrad kind p x) = p * powerKernel kind p x` for `0 < p`. -/
theorem powerConjKernel_powerKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin m)) :
    powerConjKernel kind p (powerKernelGrad kind p x) = p * powerKernel kind p x := by
  rw [powerConjKernel_eq_powerKernel]
  simpa only [powerConjKernel_eq_powerKernel, powerConjKernelGrad_eq_powerKernelGrad,
    powerDualParam_def, inv_inv] using
    powerKernel_powerConjKernelGrad kind (powerDualParam_pos hp) x

/-- Euler pairing identity `⟪x, powerKernelGrad kind p x⟫_ℝ = powerNorm kind p x ^ (p + 1)`
for `0 < p`. -/
theorem inner_self_powerKernelGrad (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, powerKernelGrad kind p x⟫_ℝ = powerNorm kind p x ^ (p + 1) := by
  cases kind
  · simp only [powerKernelGrad_euclidean, powerNorm_euclidean, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    by_cases hx : x = 0
    · simp [hx, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [← Real.rpow_two, ← Real.rpow_add hnx]
      ring_nf
  · rw [PiLp.inner_apply, powerNorm_lp, Real.rpow_inv_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _)
        (by linarith : p + 1 ≠ 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [powerKernelGrad_lp, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
    by_cases hxi : x i = 0
    · simp [hxi, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    · have ha : 0 < |x i| := abs_pos.2 hxi
      calc (|x i| ^ (p - 1) * x i) * x i = |x i| ^ (p - 1) * (x i) ^ 2 := by ring
        _ = |x i| ^ (p - 1) * |x i| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
        _ = |x i| ^ (p + 1) := by rw [← Real.rpow_add ha]; ring_nf

/-- Unit-ball attainment of `powerDualNorm` as a dual supremum for `0 < p`. -/
theorem exists_powerNorm_le_one_inner_eq_powerDualNorm (kind : PowerNormKind) {p : ℝ}
    (hp : 0 < p) (y : EuclideanSpace ℝ (Fin m)) :
    ∃ x : EuclideanSpace ℝ (Fin m), powerNorm kind p x ≤ 1 ∧
      ⟪x, y⟫_ℝ = powerDualNorm kind p y := by
  by_cases hy : y = 0
  · subst hy
    exact ⟨0, by simp [powerNorm_zero kind (by linarith : 0 < p + 1)],
      by simp [powerDualNorm_zero kind hp]⟩
  · have hpos : 0 < powerDualNorm kind p y := (powerDualNorm_pos_iff kind hp).2 hy
    have hr_pos : 0 < powerDualNorm kind p y ^ p⁻¹ := Real.rpow_pos_of_pos hpos _
    refine ⟨(powerDualNorm kind p y ^ p⁻¹)⁻¹ • powerConjKernelGrad kind p y, ?_, ?_⟩
    · rw [powerNorm_smul kind (by linarith : 0 < p + 1),
        abs_of_nonneg (inv_nonneg.2 hr_pos.le), powerNorm_powerConjKernelGrad kind hp y,
        inv_mul_cancel₀ hr_pos.ne']
    · rw [real_inner_smul_left, real_inner_comm]
      have hself : ⟪y, powerConjKernelGrad kind p y⟫_ℝ = powerDualNorm kind p y ^ (p⁻¹ + 1) := by
        simpa only [powerDualNorm_eq_powerNorm, powerConjKernelGrad_eq_powerKernelGrad,
          powerDualParam_def] using inner_self_powerKernelGrad kind (powerDualParam_pos hp) y
      rw [hself, Real.rpow_add hpos, Real.rpow_one, ← mul_assoc,
        inv_mul_cancel₀ hr_pos.ne', one_mul]

/-- Exact dual-norm representation `powerDualNorm kind p y = sSup {⟪x, y⟫_ℝ | ‖x‖_r ≤ 1}`
for `0 < p`. -/
theorem sSup_inner_eq_powerDualNorm (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin m)) :
    sSup ((fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, y⟫_ℝ) ''
        {x : EuclideanSpace ℝ (Fin m) | powerNorm kind p x ≤ 1}) =
      powerDualNorm kind p y := by
  set S : Set ℝ := (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, y⟫_ℝ) ''
    {x : EuclideanSpace ℝ (Fin m) | powerNorm kind p x ≤ 1}
  obtain ⟨xStar, hxStar_le, hxStar_eq⟩ :=
    exists_powerNorm_le_one_inner_eq_powerDualNorm kind hp y
  have hne : S.Nonempty := ⟨powerDualNorm kind p y, xStar, hxStar_le, hxStar_eq⟩
  have hbdd : BddAbove S := ⟨powerDualNorm kind p y, by
    rintro r ⟨x, hx, rfl⟩
    exact (inner_le_powerNorm_mul_powerDualNorm kind hp x y).trans
      (mul_le_of_le_one_left (powerDualNorm_nonneg kind p y) hx)⟩
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ⟨xStar, hxStar_le, hxStar_eq⟩)
  rintro r ⟨x, hx, rfl⟩
  exact (inner_le_powerNorm_mul_powerDualNorm kind hp x y).trans
    (mul_le_of_le_one_left (powerDualNorm_nonneg kind p y) hx)

/-- Global convexity of `powerKernel kind p` for `0 ≤ p`. -/
theorem convexOn_powerKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (powerKernel kind p : EuclideanSpace ℝ (Fin m) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, powerKernel_def]
  have hp1 : 1 ≤ p + 1 := by linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hnorm_comb : powerNorm kind p (a • x + b • y) ≤
      a * powerNorm kind p x + b * powerNorm kind p y := by
    refine (powerNorm_add_le kind hp (a • x) (b • y)).trans_eq ?_
    rw [powerNorm_smul kind hp1_pos, powerNorm_smul kind hp1_pos,
      abs_of_nonneg ha, abs_of_nonneg hb]
  have hpow_mono := Real.rpow_le_rpow (powerNorm_nonneg kind p _) hnorm_comb hp1_pos.le
  have hpow_conv := (convexOn_rpow hp1).2 (mem_Ici.2 (powerNorm_nonneg kind p x))
    (mem_Ici.2 (powerNorm_nonneg kind p y)) ha hb hab
  simp only [smul_eq_mul] at hpow_conv
  exact (mul_le_mul_of_nonneg_left (hpow_mono.trans hpow_conv)
    (inv_pos.2 hp1_pos).le).trans_eq (by ring)

/-- Global convexity of `powerConjKernel kind p` for `0 < p`. -/
theorem convexOn_powerConjKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    ConvexOn ℝ Set.univ (powerConjKernel kind p : EuclideanSpace ℝ (Fin m) → ℝ) :=
  convexOn_powerKernel kind (powerDualParam_pos hp).le

private lemma strictConvexOn_abs_rpow {r : ℝ} (hr : 1 < r) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ r) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmono : |a * x + b * y| ^ r ≤ (a * |x| + b * |y|) ^ r := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (zero_lt_one.trans hr).le
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb.le])
  by_cases habs : |x| = |y|
  · have hx_ne : x ≠ 0 := by
      rintro rfl; rw [abs_zero, eq_comm, abs_eq_zero] at habs; exact hxy habs.symm
    have hy_neg : y = -x := by
      rcases abs_eq_abs.1 habs with rfl | hneg
      · exact (hxy rfl).elim
      · exact neg_eq_iff_eq_neg.1 hneg.symm
    have hab_lt : |a - b| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hstrict : |a * x + b * y| < |x| := by
      rw [hy_neg, show a * x + b * (-x) = (a - b) * x by ring, abs_mul]
      exact mul_lt_of_lt_one_left (abs_pos.2 hx_ne) hab_lt
    have hrpow_lt := Real.rpow_lt_rpow (abs_nonneg _) hstrict (zero_lt_one.trans hr)
    refine hrpow_lt.trans_eq ?_
    rw [← habs]; linear_combination -hab * |x| ^ r
  · have hconv := (strictConvexOn_rpow hr).2 (mem_Ici.2 (abs_nonneg x))
      (mem_Ici.2 (abs_nonneg y)) habs ha hb hab
    simp only [smul_eq_mul] at hconv
    exact hmono.trans_lt hconv

/-- Global strict convexity of `powerKernel kind p` for `0 < p`. -/
theorem strictConvexOn_powerKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    StrictConvexOn ℝ Set.univ (powerKernel kind p : EuclideanSpace ℝ (Fin m) → ℝ) := by
  have hp1 : 1 < p + 1 := by linarith
  have hp1_pos : 0 < p + 1 := by linarith
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  cases kind
  · simp only [powerKernel_euclidean]
    have hpow_lt : ‖a • x + b • y‖ ^ (p + 1) < a * ‖x‖ ^ (p + 1) + b * ‖y‖ ^ (p + 1) := by
      by_cases hnorm_eq : ‖x‖ = ‖y‖
      · have _hx_ne : x ≠ 0 := by
          rintro rfl; rw [norm_zero, eq_comm, norm_eq_zero] at hnorm_eq; exact hxy hnorm_eq.symm
        have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_iff.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))
        have hcomb_sq : ‖a • x + b • y‖ ^ 2 < ‖x‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
            Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right, hnorm_eq]
          have hpol : 2 * ⟪x, y⟫_ℝ = 2 * ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := by
            have hns := norm_sub_sq_real x y
            rw [hnorm_eq] at hns
            linarith
          have hring : (a * ‖y‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2 =
              (a + b) ^ 2 * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
            linear_combination a * b * hpol
          rw [hring, hab, one_pow, one_mul, ← hnorm_eq]
          linarith [mul_pos (mul_pos ha hb) hdiff_pos]
        have hcomb_lt : ‖a • x + b • y‖ < ‖x‖ := by
          nlinarith [norm_nonneg (a • x + b • y), norm_nonneg x]
        have hrpow_lt := Real.rpow_lt_rpow (norm_nonneg _) hcomb_lt hp1_pos
        refine hrpow_lt.trans_eq ?_
        rw [← hnorm_eq]; linear_combination -hab * ‖x‖ ^ (p + 1)
      · have hnorm_le : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
          (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le])
        have hmono := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp1_pos.le
        have hconv := (strictConvexOn_rpow hp1).2 (mem_Ici.2 (norm_nonneg x))
          (mem_Ici.2 (norm_nonneg y)) hnorm_eq ha hb hab
        simp only [smul_eq_mul] at hconv
        exact hmono.trans_lt hconv
    calc (p + 1)⁻¹ * ‖a • x + b • y‖ ^ (p + 1)
        < (p + 1)⁻¹ * (a * ‖x‖ ^ (p + 1) + b * ‖y‖ ^ (p + 1)) :=
          mul_lt_mul_of_pos_left hpow_lt (inv_pos.2 hp1_pos)
      _ = a * ((p + 1)⁻¹ * ‖x‖ ^ (p + 1)) + b * ((p + 1)⁻¹ * ‖y‖ ^ (p + 1)) := by ring
  · simp only [powerKernel_lp hp1_pos]
    have hcoord : ∃ i₀ : Fin m, x i₀ ≠ y i₀ := by
      by_contra hall; push Not at hall; exact hxy (PiLp.ext hall)
    obtain ⟨i₀, hi₀⟩ := hcoord
    have hsum_lt : ∑ i : Fin m, |(a • x + b • y) i| ^ (p + 1) <
        a * ∑ i : Fin m, |x i| ^ (p + 1) + b * ∑ i : Fin m, |y i| ^ (p + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          (strictConvexOn_abs_rpow hp1).convexOn.2 (mem_univ (x i)) (mem_univ (y i))
            ha.le hb.le hab
      · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          (strictConvexOn_abs_rpow hp1).2 (mem_univ (x i₀)) (mem_univ (y i₀)) hi₀ ha hb hab
    calc (p + 1)⁻¹ * ∑ i : Fin m, |(a • x + b • y) i| ^ (p + 1)
        < (p + 1)⁻¹ * (a * ∑ i : Fin m, |x i| ^ (p + 1) + b * ∑ i : Fin m, |y i| ^ (p + 1)) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.2 hp1_pos)
      _ = a * ((p + 1)⁻¹ * ∑ i : Fin m, |x i| ^ (p + 1)) +
          b * ((p + 1)⁻¹ * ∑ i : Fin m, |y i| ^ (p + 1)) := by ring

/-- Global strict convexity of `powerConjKernel kind p` for `0 < p`. -/
theorem strictConvexOn_powerConjKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    StrictConvexOn ℝ Set.univ (powerConjKernel kind p : EuclideanSpace ℝ (Fin m) → ℝ) :=
  strictConvexOn_powerKernel kind (powerDualParam_pos hp)

/-- **Legendre–Fenchel conjugate of `powerKernel`**: for `0 < p`,
`fenchelConjugate (innerₗ _) (fun x ↦ (powerKernel kind p x : EReal)) y =
(powerConjKernel kind p y : EReal)`. -/
theorem fenchelConjugate_powerKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun x ↦ (powerKernel kind p x : EReal)) y =
      (powerConjKernel kind p y : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hyoung := Real.young_inequality_of_nonneg (powerNorm_nonneg kind p x)
      (powerDualNorm_nonneg kind p y) (holderConjugate_add_one hp)
    have hinner := inner_le_powerNorm_mul_powerDualNorm kind hp x y
    have hpk : powerNorm kind p x ^ (p + 1) / (p + 1) = powerKernel kind p x := by
      rw [powerKernel_def, div_eq_inv_mul]
    have hck : powerDualNorm kind p y ^ (powerDualParam p + 1) / (powerDualParam p + 1) =
        powerConjKernel kind p y := by
      rw [powerConjKernel_def, powerDualParam_def, div_eq_inv_mul]
    linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun x ↦ (powerKernel kind p x : EReal)) (powerConjKernelGrad kind p y) y
    rw [innerₗ_apply_apply, ← EReal.coe_sub, real_inner_comm] at hsub
    refine le_trans (le_of_eq ?_) hsub
    congr 1
    have hpair : ⟪y, powerConjKernelGrad kind p y⟫_ℝ =
        powerDualNorm kind p y ^ (p⁻¹ + 1) := by
      simpa only [powerDualNorm_eq_powerNorm, powerConjKernelGrad_eq_powerKernelGrad,
        powerDualParam_def] using inner_self_powerKernelGrad kind (powerDualParam_pos hp) y
    have hval := powerKernel_powerConjKernelGrad kind hp y
    have hq1 : p⁻¹ + 1 ≠ 0 := (zero_lt_one.trans (one_lt_powerDualParam_add_one hp)).ne'
    have hck : powerDualNorm kind p y ^ (p⁻¹ + 1) = (p⁻¹ + 1) * powerConjKernel kind p y := by
      rw [powerConjKernel_def, ← mul_assoc, mul_inv_cancel₀ hq1, one_mul]
    linarith

/-- **Legendre–Fenchel conjugate of `powerConjKernel`**: for `0 < p`,
`fenchelConjugate (innerₗ _) (fun y ↦ (powerConjKernel kind p y : EReal)) x =
(powerKernel kind p x : EReal)`. -/
theorem fenchelConjugate_powerConjKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun y ↦ (powerConjKernel kind p y : EReal)) x =
      (powerKernel kind p x : EReal) := by
  simpa only [powerConjKernel_eq_powerKernel, powerDualParam_powerDualParam hp.ne'] using
    fenchelConjugate_powerKernel kind (powerDualParam_pos hp) x

/-- `powerKernel kind p` belongs to `Γ₀(EuclideanSpace ℝ (Fin m))` for `0 ≤ p`. -/
theorem inGamma0_powerKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 ≤ p) :
    InGamma0 (fun x : EuclideanSpace ℝ (Fin m) ↦ (powerKernel kind p x : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · have hcont : Continuous (powerKernel kind p : EuclideanSpace ℝ (Fin m) → ℝ) := by
      rw [show powerKernel kind p = fun x ↦ (p + 1)⁻¹ * powerNorm kind p x ^ (p + 1) from rfl]
      exact continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
        (continuous_powerNorm kind (by linarith)))
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · convert (convexOn_powerKernel kind hp).convex_epigraph using 1
    ext ⟨_, _⟩
    simp [EReal.coe_le_coe_iff]

/-- `powerConjKernel kind p` belongs to `Γ₀(EuclideanSpace ℝ (Fin m))` for `0 < p`. -/
theorem inGamma0_powerConjKernel (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    InGamma0 (fun y : EuclideanSpace ℝ (Fin m) ↦ (powerConjKernel kind p y : EReal)) :=
  inGamma0_powerKernel kind (powerDualParam_pos hp).le

end PowerKernels

/-! ### Epigraphical scaling -/

section EpiScale

/-- Epigraphical scaling `(λ ⋆ f)(x) = λ f(λ⁻¹ • x)` for `0 < λ`, extended by the
extended-real indicator `TauCeti.erealIndicator {0} x` for `λ ≤ 0`. -/
noncomputable def epiScale {E : Type*} [Zero E] [SMul ℝ E] (f : E → EReal) (lam : ℝ)
    (x : E) : EReal :=
  if 0 < lam then (lam : EReal) * f (lam⁻¹ • x) else TauCeti.erealIndicator {0} x

/-- Definitional unfolding of `Optimization.epiScale`. -/
theorem epiScale_def {E : Type*} [Zero E] [SMul ℝ E] (f : E → EReal) (lam : ℝ) (x : E) :
    epiScale f lam x =
      if 0 < lam then (lam : EReal) * f (lam⁻¹ • x) else TauCeti.erealIndicator {0} x := by rfl

@[simp, grind =]
theorem epiScale_of_pos {E : Type*} [Zero E] [SMul ℝ E] (f : E → EReal) {lam : ℝ}
    (hlam : 0 < lam) (x : E) :
    epiScale f lam x = (lam : EReal) * f (lam⁻¹ • x) := by
  rw [epiScale_def, ite_eq_left hlam]

@[simp, grind =]
theorem epiScale_of_nonpos {E : Type*} [Zero E] [SMul ℝ E] (f : E → EReal) {lam : ℝ}
    (hlam : lam ≤ 0) (x : E) :
    epiScale f lam x = TauCeti.erealIndicator {0} x := by
  rw [epiScale_def, ite_eq_right (not_lt.2 hlam)]

/-- At `lam = 0`, `epiScale f 0` equals `TauCeti.erealIndicator {0}`. -/
theorem epiScale_zero {E : Type*} [Zero E] [SMul ℝ E] (f : E → EReal) (x : E) :
    epiScale f 0 x = TauCeti.erealIndicator {0} x :=
  epiScale_of_nonpos f le_rfl x

/-- At `lam = 1`, `epiScale f 1` equals `f`. -/
theorem epiScale_one {E : Type*} [Zero E] [MulAction ℝ E] (f : E → EReal) (x : E) :
    epiScale f 1 x = f x := by
  rw [epiScale_of_pos f zero_lt_one, inv_one, one_smul, EReal.coe_one, one_mul]

/-- `epiScale f lam x` never takes the value `⊥` when `f` never takes `⊥`. -/
theorem epiScale_ne_bot {E : Type*} [Zero E] [SMul ℝ E] {f : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (lam : ℝ) (x : E) :
    epiScale f lam x ≠ ⊥ := by
  by_cases hlam : 0 < lam
  · rw [epiScale_of_pos f hlam]
    exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hf _),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hlam.le)⟩
  · rw [epiScale_of_nonpos f (not_lt.1 hlam)]
    exact TauCeti.erealIndicator_ne_bot {0} x

/-- When `lam ≤ 0`, `epiScale f lam x` is nonnegative unconditionally. -/
theorem epiScale_nonneg_of_nonpos {E : Type*} [Zero E] [SMul ℝ E] (f : E → EReal)
    {lam : ℝ} (hlam : lam ≤ 0) (x : E) :
    0 ≤ epiScale f lam x := by
  rw [epiScale_of_nonpos f hlam]
  exact TauCeti.erealIndicator_nonneg {0} x

/-- When `f` is everywhere nonnegative, `epiScale f lam x` is nonnegative for all `lam : ℝ`. -/
theorem epiScale_nonneg {E : Type*} [Zero E] [SMul ℝ E] {f : E → EReal}
    (hf : ∀ z, 0 ≤ f z) (lam : ℝ) (x : E) :
    0 ≤ epiScale f lam x := by
  by_cases hlam : 0 < lam
  · rw [epiScale_of_pos f hlam]
    exact EReal.mul_nonneg (EReal.coe_nonneg.2 hlam.le) (hf _)
  · exact epiScale_nonneg_of_nonpos f (not_lt.1 hlam) x

/-- Nonnegativity of `epiScale f lam` for `0 ≤ lam` when `f` is nonnegative. -/
theorem epiScale_nonneg_of_nonneg {E : Type*} [Zero E] [SMul ℝ E] {f : E → EReal}
    (hf : ∀ z, 0 ≤ f z) {lam : ℝ} (hlam : 0 ≤ lam) (x : E) :
    0 ≤ epiScale f lam x := by
  rcases eq_or_lt_of_le hlam with rfl | _hpos
  · exact epiScale_nonneg_of_nonpos f le_rfl x
  · exact epiScale_nonneg hf lam x

/-- Closed-form epigraphical scaling of `powerKernel` for `0 < lam` and `0 < p + 1`:
`epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam x =
((lam ^ (-p) * powerKernel kind p x : ℝ) : EReal)`. -/
theorem epiScale_powerKernel {m : ℕ} (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p + 1)
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin m)) :
    epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam x =
      ((lam ^ (-p) * powerKernel kind p x : ℝ) : EReal) := by
  rw [epiScale_of_pos _ hlam, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    powerKernel_smul kind hp, abs_of_pos (inv_pos.2 hlam)]
  rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  nth_rw 1 [← Real.rpow_one lam]
  rw [← mul_assoc, ← Real.rpow_add hlam]
  congr 2
  ring

/-- Real-valued closed form of the epigraphically scaled `powerKernel` for `0 < lam` and
`0 < p + 1`. -/
theorem toReal_epiScale_powerKernel {m : ℕ} (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p + 1)
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin m)) :
    (epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam x).toReal =
      lam ^ (-p) * powerKernel kind p x := by
  rw [epiScale_powerKernel kind hp hlam x, EReal.toReal_coe]

/-- Scaling identity relating `powerKernelGrad kind p (lam⁻¹ • x)` to
`lam ^ (-p) • powerKernelGrad kind p x` for `0 < p` and `0 < lam`. -/
theorem powerKernelGrad_inv_smul_eq {m : ℕ} (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad kind p (lam⁻¹ • x) = lam ^ (-p) • powerKernelGrad kind p x := by
  rw [powerKernelGrad_smul_of_nonneg kind hp (inv_pos.2 hlam).le,
    Real.inv_rpow hlam.le, Real.rpow_neg hlam.le]

/-- Exact gradient of `epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam` for `0 < p` and
`0 < lam`. -/
theorem hasGradientAt_toReal_epiScale_powerKernel {m : ℕ} (kind : PowerNormKind) {p lam : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        (epiScale (fun w ↦ (powerKernel kind p w : EReal)) lam z).toReal)
      (powerKernelGrad kind p (lam⁻¹ • x)) x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦
        (epiScale (fun w ↦ (powerKernel kind p w : EReal)) lam z).toReal) =
      fun z ↦ lam ^ (-p) * powerKernel kind p z :=
    funext (toReal_epiScale_powerKernel kind (by linarith) hlam)
  rw [hfun, powerKernelGrad_inv_smul_eq kind hp hlam x, hasGradientAt_iff_hasFDerivAt]
  have hfd := ((hasGradientAt_powerKernel kind hp x).hasFDerivAt).const_mul (lam ^ (-p))
  refine hfd.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]

/-- `C¹` regularity of the real-valued epigraphically scaled `powerKernel` for `0 < p` and
`0 < lam`. -/
theorem contDiff_toReal_epiScale_powerKernel {m : ℕ} (kind : PowerNormKind) {p lam : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin m) ↦
      (epiScale (fun w ↦ (powerKernel kind p w : EReal)) lam z).toReal) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦
        (epiScale (fun w ↦ (powerKernel kind p w : EReal)) lam z).toReal) =
      fun z ↦ lam ^ (-p) * powerKernel kind p z :=
    funext (toReal_epiScale_powerKernel kind (by linarith) hlam)
  rw [hfun]
  exact (contDiff_powerKernel kind hp).const_smul (lam ^ (-p))

/-- Gradient formula `∇(lam ⋆ φ)(x) = powerKernelGrad kind p (lam⁻¹ • x)` for `0 < p` and
`0 < lam`. -/
theorem gradient_toReal_epiScale_powerKernel {m : ℕ} (kind : PowerNormKind) {p lam : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin m)) :
    gradient (fun z : EuclideanSpace ℝ (Fin m) ↦
        (epiScale (fun w ↦ (powerKernel kind p w : EReal)) lam z).toReal) x =
      powerKernelGrad kind p (lam⁻¹ • x) :=
  (hasGradientAt_toReal_epiScale_powerKernel kind hp hlam x).gradient

private lemma coe_mul_sub_of_pos {c : ℝ} (hc : 0 < c) (r : ℝ) (a : EReal) :
    ((c * r : ℝ) : EReal) - (c : EReal) * a = (c : EReal) * ((r : EReal) - a) := by
  induction a with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_sub_bot, EReal.coe_sub_bot,
      EReal.coe_mul_top_of_pos hc]
  | top =>
    rw [EReal.coe_mul_top_of_pos hc, EReal.sub_top, EReal.sub_top,
      EReal.coe_mul_bot_of_pos hc]
  | coe s => simp only [← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma coe_mul_iSup_of_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (g : ι → EReal) :
    (c : EReal) * (⨆ i, g i) = ⨆ i, ((c : EReal) * g i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ mul_le_mul_of_nonneg_left (le_iSup g i)
    (EReal.coe_nonneg.2 hc.le))
  have h1 : (⨆ i, g i) ≤ ((c⁻¹ : ℝ) : EReal) * (⨆ i, ((c : EReal) * g i)) := iSup_le fun i ↦ by
    rw [← EReal.coe_mul_le_coe_mul_iff hc, ← mul_assoc, ← EReal.coe_mul,
      mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
    exact le_iSup (fun j ↦ (c : EReal) * g j) i
  have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 hc.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at h2

/-- **Legendre–Fenchel conjugate of `epiScale`** on any real inner product space (in particular
every real Hilbert space): for `0 < lam`, `(lam ⋆ f)⋆ = lam * f⋆`. -/
theorem fenchelConjugate_epiScale {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) {lam : ℝ} (hlam : 0 < lam) (y : E) :
    TauCeti.fenchelConjugate (innerₗ E) (epiScale f lam) y =
      (lam : EReal) * TauCeti.fenchelConjugate (innerₗ E) f y := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, coe_mul_iSup_of_pos hlam]
  let e : E ≃ E := ⟨(lam • ·), (lam⁻¹ • ·), inv_smul_smul₀ hlam.ne', smul_inv_smul₀ hlam.ne'⟩
  rw [← e.iSup_comp]
  refine iSup_congr fun u ↦ ?_
  change ((innerₗ E (lam • u) y : ℝ) : EReal) - epiScale f lam (lam • u) =
    (lam : EReal) * (((innerₗ E u y : ℝ) : EReal) - f u)
  rw [epiScale_of_pos f hlam, inv_smul_smul₀ hlam.ne', innerₗ_apply_apply, innerₗ_apply_apply,
    real_inner_smul_left]
  exact coe_mul_sub_of_pos hlam _ _

/-- At `lam ≤ 0`, `fenchelConjugate (innerₗ E) (epiScale f lam) y = 0`. -/
theorem fenchelConjugate_epiScale_of_nonpos {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → EReal) {lam : ℝ} (hlam : lam ≤ 0) (y : E) :
    TauCeti.fenchelConjugate (innerₗ E) (epiScale f lam) y = 0 := by
  have heq : epiScale f lam = TauCeti.erealIndicator {0} := funext (epiScale_of_nonpos f hlam)
  rw [heq, TauCeti.fenchelConjugate_erealIndicator_zero]

/-- Epigraphical scaling by `0 < lam` preserves `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_epiScale {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {f : E → EReal} (hf : InGamma0 f) {lam : ℝ} (hlam : 0 < lam) :
    InGamma0 (epiScale f lam) := by
  have heq : epiScale f lam = fun x ↦ (lam : EReal) * f (lam⁻¹ • x) :=
    funext (epiScale_of_pos f hlam)
  rw [heq]
  have hcomp : InGamma0 (fun x : E ↦ f (lam⁻¹ • x)) := by
    obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    refine ⟨⟨fun x ↦ hf.ne_bot (lam⁻¹ • x), lam • x₀, by
        simpa [inv_smul_smul₀ hlam.ne'] using hx₀⟩,
      hf.lowerSemicontinuous.comp (continuous_const_smul lam⁻¹), ?_⟩
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul] at h₁ h₂ ⊢
    have hl : lam⁻¹ • (a • x₁ + b • x₂) = a • (lam⁻¹ • x₁) + b • (lam⁻¹ • x₂) := by
      simp only [smul_add, smul_smul, mul_comm lam⁻¹]
    rw [hl]
    exact hf.convex_epigraph (x := (lam⁻¹ • x₁, t₁)) (y := (lam⁻¹ • x₂, t₂)) h₁ h₂ ha hb hab
  exact hcomp.smul_pos hlam

/-- For `lam ≤ 0` on a `T1Space` (in particular any normed space), `epiScale f lam` belongs to
`VariationalAnalysis.InGamma0`. -/
theorem inGamma0_epiScale_of_nonpos {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [T1Space E] (f : E → EReal) {lam : ℝ} (hlam : lam ≤ 0) :
    InGamma0 (epiScale f lam) := by
  have heq : epiScale f lam = TauCeti.erealIndicator {0} := funext (epiScale_of_nonpos f hlam)
  rw [heq, inGamma0_iff]
  refine ⟨⟨TauCeti.erealIndicator_ne_bot {0}, 0, by simp⟩,
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton,
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton 0)⟩

end EpiScale

end PaperLib.Optimization
