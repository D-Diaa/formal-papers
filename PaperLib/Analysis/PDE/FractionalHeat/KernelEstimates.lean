module

public import PaperLib.Probability.JumpDirichletHeatKernel.CauchySubordination
public import PaperLib.Probability.JumpDirichletHeatKernel.IsotropicStableKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Levy
import TauCeti.Probability.Distributions.Stable.Tails

/-!
# Fractional Heat Kernels, Fourier Representation, and Two-Sided Polynomial Bounds

This module constructs the whole-space fractional heat profile `PDE.fracHeatProfile` and
self-similar fractional heat kernel `PDE.fracHeatKernel` associated with the fractional
Laplacian $(-\Delta)^s$ ($0 < s < 1$) on
$\mathbb{R}^d = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ via Bochner
subordination of the Gauss--Weierstrass heat kernel against the one-sided $s$-stable
subordinator.

## Main declarations

* `PDE.fracHeatProfile`, `PDE.fracHeatKernel`: unit-time fractional heat profile
  $P_s(x) = p^{\mathrm{stable}}_{2s}(1, x, 0)$ and self-similar fractional heat kernel
  $p_{s, t}(x) = t^{-d/(2s)} P_s(t^{-1/(2s)} x)$ for $t > 0$ (and $0$ for $t \le 0$).
* `PDE.continuous_fracHeatProfile`, `PDE.continuous_fracHeatKernel`,
  `PDE.integrable_fracHeatProfile`, `PDE.integral_fracHeatProfile_eq_one`,
  `PDE.integrable_fracHeatKernel`, `PDE.integral_fracHeatKernel_eq_one`: positivity, radial
  symmetry, continuity, Bochner integrability, and total mass normalization.
* `PDE.fracHeatProfile_eq_fourier`: Fourier inversion representation
  $P_s(x) = (2\pi)^{-d} \int_{\mathbb{R}^d} \cos\langle x, \xi \rangle e^{-\|\xi\|^{2s}}\,d\xi$.
* `PDE.fracHeatProfile_half`: explicit Cauchy--Poisson evaluation at $s = 1/2$,
  $P_{1/2}(x) = c_d (1 + \|x\|^2)^{-(d + 1)/2}$.
* `PDE.exists_fracHeatProfile_bounds`, `PDE.exists_fracHeatKernel_bounds`: sharp two-sided
  polynomial bounds $c_s (1 + \|x\|)^{-d - 2s} \le P_s(x) \le C_s (1 + \|x\|)^{-d - 2s}$ and their
  self-similar space-time counterparts.
* `PDE.memLp_fracHeatProfile`, `PDE.memLp_fracHeatKernel`,
  `PDE.eLpNorm_fracHeatKernel_eq`, `PDE.eLpNorm_fracHeatKernel_top_eq`: $L^p(\mathbb{R}^d)$
  membership for all $1 \le p \le \infty$ and exact $L^p$ scaling laws.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace

namespace PDE

/-! ### Definitions and Elementary Structural Properties -/

/-- Unit-time fractional heat profile $P_s(x) = p^{\mathrm{stable}}_{2s}(1, x, 0)$ associated
with $(-\Delta)^s$ on $\mathbb{R}^d = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
def fracHeatProfile (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  isotropicStableKernel d (2 * s) 1 x 0

/-- Unfolding formula for `PDE.fracHeatProfile`. -/
@[grind =]
lemma fracHeatProfile_def (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatProfile d s x = isotropicStableKernel d (2 * s) 1 x 0 := rfl

/-- Self-similar fractional heat kernel $p_{s, t}(x) = t^{-d/(2s)} P_s(t^{-1/(2s)} x)$ for $t > 0$
(and $0$ for $t \le 0$) associated with $(-\Delta)^s$ on $\mathbb{R}^d$. -/
def fracHeatKernel (d : ℕ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then
    t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • x)
  else 0

/-- Unfolding formula for `PDE.fracHeatKernel`. -/
@[grind =]
lemma fracHeatKernel_def (d : ℕ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s t x =
      if 0 < t then
        t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • x)
      else 0 := rfl

/-- Positive-time evaluation of `PDE.fracHeatKernel`. -/
lemma fracHeatKernel_of_pos {d : ℕ} (s : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s t x =
      t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • x) := by
  rw [fracHeatKernel_def, ite_eq_left ht]

/-- Nonpositive-time vanishing of `PDE.fracHeatKernel`. -/
@[simp, grind =]
lemma fracHeatKernel_of_nonpos {d : ℕ} (s : ℝ) {t : ℝ} (ht : t ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s t x = 0 := by
  rw [fracHeatKernel_def, ite_eq_right (not_lt.mpr ht)]

/-- At $t = 0$, `PDE.fracHeatKernel` vanishes identically. -/
lemma fracHeatKernel_zero (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s 0 x = 0 :=
  fracHeatKernel_of_nonpos s le_rfl x

/-- At $t = 1$, `PDE.fracHeatKernel` reduces to `PDE.fracHeatProfile`. -/
@[simp]
lemma fracHeatKernel_one (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s 1 x = fracHeatProfile d s x := by
  simp [fracHeatKernel_of_pos s one_pos]

/-- Bochner subordination integral representation of `PDE.fracHeatProfile` for $s < 1$. -/
theorem fracHeatProfile_eq_integral {d : ℕ} {s : ℝ} (hs1 : s < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatProfile d s x =
      ∫ u in Ioi (0 : ℝ), gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u := by
  rw [fracHeatProfile_def, isotropicStableKernel_of_lt_two (by linarith) one_pos]

/-- Agreement of `PDE.fracHeatKernel` with `ProbabilityTheory.isotropicStableKernel` at index
$\alpha = 2 s$ and $y = 0$ for all $0 < s < 1$ and $t > 0$. -/
theorem fracHeatKernel_eq_isotropicStableKernel {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s t x = isotropicStableKernel d (2 * s) t x 0 := by
  rw [fracHeatKernel_of_pos s ht, fracHeatProfile_eq_integral hs1,
    isotropicStableKernel_eq_scaled_integral (by positivity) (by linarith) ht,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu' : 0 < u := hu
  have hexp1 : 2 / (2 * s) = 1 / s := by field_simp
  have hscale : 0 < t ^ (-(1 : ℝ) / (2 * s)) := Real.rpow_pos_of_pos ht _
  rw [gaussianWholeSpaceKernel_of_pos (mul_pos two_pos hu'),
    gaussianWholeSpaceKernel_of_pos (by positivity), sub_zero, sub_zero,
    TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, hexp1]
  have hnorm : ‖t ^ (-(1 : ℝ) / (2 * s)) • x‖ ^ 2 = t ^ (-(1 : ℝ) / s) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hscale.le, mul_pow, ← Real.rpow_natCast (t ^ _) 2,
      ← Real.rpow_mul ht.le]
    congr 2; push_cast; ring
  have hpow_pref : (4 * Real.pi * (2 * t ^ ((1 : ℝ) / s) * u / 2)) ^ (-(d : ℝ) / 2) =
      t ^ (-(d : ℝ) / (2 * s)) * (4 * Real.pi * (2 * u / 2)) ^ (-(d : ℝ) / 2) := by
    have h4 : 4 * Real.pi * (2 * t ^ ((1 : ℝ) / s) * u / 2) =
        t ^ ((1 : ℝ) / s) * (4 * Real.pi * (2 * u / 2)) := by ring
    rw [h4, Real.mul_rpow (Real.rpow_nonneg ht.le _) (by positivity), ← Real.rpow_mul ht.le]
    congr 2; ring
  have hexp_arg : -(t ^ (-(1 : ℝ) / s) * ‖x‖ ^ 2) / (4 * (2 * u / 2)) =
      -‖x‖ ^ 2 / (4 * (2 * t ^ ((1 : ℝ) / s) * u / 2)) := by
    have hinv : t ^ (-(1 : ℝ) / s) = (t ^ ((1 : ℝ) / s))⁻¹ := by
      rw [neg_div, Real.rpow_neg ht.le]
    rw [hinv]
    have htne : t ^ ((1 : ℝ) / s) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp [htne, hu'.ne']
  rw [hnorm, hpow_pref, hexp_arg]
  ring

/-- Nonnegativity of `PDE.fracHeatProfile`. -/
theorem fracHeatProfile_nonneg (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fracHeatProfile d s x :=
  isotropicStableKernel_nonneg (2 * s) 1 x 0

/-- Nonnegativity of `PDE.fracHeatKernel`. -/
theorem fracHeatKernel_nonneg (d : ℕ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fracHeatKernel d s t x := by
  by_cases ht : 0 < t
  · rw [fracHeatKernel_of_pos s ht]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (fracHeatProfile_nonneg d s _)
  · rw [fracHeatKernel_of_nonpos s (not_lt.mp ht)]

/-- Strict positivity of `PDE.fracHeatProfile` for $0 < s \le 1$. -/
theorem fracHeatProfile_pos {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < fracHeatProfile d s x :=
  isotropicStableKernel_pos (by positivity) (by linarith) one_pos x 0

/-- Strict positivity of `PDE.fracHeatKernel` for $0 < s \le 1$ and $t > 0$. -/
theorem fracHeatKernel_pos {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < fracHeatKernel d s t x := by
  rw [fracHeatKernel_of_pos s ht]
  exact mul_pos (Real.rpow_pos_of_pos ht _) (fracHeatProfile_pos hs0 hs1 _)

/-- Reflection symmetry $P_s(-x) = P_s(x)$ of `PDE.fracHeatProfile`. -/
@[simp]
theorem fracHeatProfile_neg (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatProfile d s (-x) = fracHeatProfile d s x := by
  rw [fracHeatProfile_def, fracHeatProfile_def]
  have h := isotropicStableKernel_linearIsometryEquiv
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) (2 * s) 1 x 0
  simpa using h

/-- Reflection symmetry $p_{s, t}(-x) = p_{s, t}(x)$ of `PDE.fracHeatKernel`. -/
@[simp]
theorem fracHeatKernel_neg (d : ℕ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s t (-x) = fracHeatKernel d s t x := by
  simp only [fracHeatKernel_def, smul_neg, fracHeatProfile_neg]

/-- Orthogonal invariance $P_s(L x) = P_s(x)$ under linear isometries of $\mathbb{R}^d$. -/
theorem fracHeatProfile_linearIsometryEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatProfile d s (L x) = fracHeatProfile d s x := by
  rw [fracHeatProfile_def, fracHeatProfile_def]
  simpa using isotropicStableKernel_linearIsometryEquiv L (2 * s) 1 x 0

/-- Orthogonal invariance $p_{s, t}(L x) = p_{s, t}(x)$ under linear isometries of
$\mathbb{R}^d$. -/
theorem fracHeatKernel_linearIsometryEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s t (L x) = fracHeatKernel d s t x := by
  simp only [fracHeatKernel_def, ← L.map_smul, fracHeatProfile_linearIsometryEquiv]

/-- Global on-diagonal upper bound $P_s(x) \le P_s(0)$ for $0 < s \le 1$. -/
theorem fracHeatProfile_le_onDiag {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatProfile d s x ≤ fracHeatProfile d s 0 :=
  isotropicStableKernel_le_onDiag (by positivity) (by linarith) 1 x 0

/-- Global on-diagonal upper bound $p_{s, t}(x) \le t^{-d/(2s)} P_s(0)$ for $0 < s \le 1$ and
$t > 0$. -/
theorem fracHeatKernel_le_onDiag {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s t x ≤ t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0 := by
  rw [fracHeatKernel_of_pos s ht]
  exact mul_le_mul_of_nonneg_left (fracHeatProfile_le_onDiag hs0 hs1 _) (Real.rpow_nonneg ht.le _)

/-- Space-time parabolic scaling $p_{s, \lambda^{2s} t}(\lambda x) = \lambda^{-d} p_{s, t}(x)$ for
$s > 0$, $t > 0$, and $\lambda > 0$. -/
theorem fracHeatKernel_smul {d : ℕ} {s t lam : ℝ} (hs0 : 0 < s) (ht : 0 < t) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatKernel d s (lam ^ (2 * s) * t) (lam • x) =
      lam ^ (-(d : ℝ)) * fracHeatKernel d s t x := by
  have hlt : 0 < lam ^ (2 * s) * t := mul_pos (Real.rpow_pos_of_pos hlam _) ht
  rw [fracHeatKernel_of_pos s hlt, fracHeatKernel_of_pos s ht]
  have hpref : (lam ^ (2 * s) * t) ^ (-(d : ℝ) / (2 * s)) =
      lam ^ (-(d : ℝ)) * t ^ (-(d : ℝ) / (2 * s)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) ht.le, ← Real.rpow_mul hlam.le]
    have hexp : 2 * s * (-(d : ℝ) / (2 * s)) = -(d : ℝ) := by field_simp [hs0.ne']
    rw [hexp]
  have hsp : (lam ^ (2 * s) * t) ^ (-(1 : ℝ) / (2 * s)) • (lam • x) =
      t ^ (-(1 : ℝ) / (2 * s)) • x := by
    rw [smul_smul, Real.mul_rpow (Real.rpow_nonneg hlam.le _) ht.le, ← Real.rpow_mul hlam.le]
    have hexp : 2 * s * (-(1 : ℝ) / (2 * s)) = -1 := by field_simp [hs0.ne']
    rw [hexp, Real.rpow_neg_one, mul_right_comm, inv_mul_cancel₀ hlam.ne', one_mul]
  rw [hpref, hsp]
  ring

/-- Spatial continuity of `PDE.fracHeatProfile` for $0 < s \le 1$. -/
theorem continuous_fracHeatProfile {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Continuous (fracHeatProfile d s) := by
  have hc := continuousOn_isotropicStableKernel (d := d) (α := 2 * s) (by positivity) (by linarith)
  have hmap : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((1 : ℝ), x, (0 : EuclideanSpace ℝ (Fin d)))) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  change Continuous ((fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    isotropicStableKernel d (2 * s) q.1 q.2.1 q.2.2) ∘ fun x : EuclideanSpace ℝ (Fin d) ↦
      ((1 : ℝ), x, (0 : EuclideanSpace ℝ (Fin d))))
  exact hc.comp_continuous hmap fun _ ↦ ⟨one_pos, trivial, trivial⟩

/-- Spatial continuity of `PDE.fracHeatKernel d s t` for $0 < s \le 1$ and all
$t \in \mathbb{R}$. -/
theorem continuous_fracHeatKernel {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (t : ℝ) :
    Continuous (fracHeatKernel d s t) := by
  by_cases ht : 0 < t
  · have hfn : fracHeatKernel d s t = fun x : EuclideanSpace ℝ (Fin d) ↦
        t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • x) :=
      funext (fracHeatKernel_of_pos s ht)
    rw [hfn]
    exact continuous_const.mul
      ((continuous_fracHeatProfile hs0 hs1).comp (continuous_const_smul _))
  · have h0 : fracHeatKernel d s t = fun _ ↦ 0 :=
      funext (fracHeatKernel_of_nonpos s (not_lt.mp ht))
    rw [h0]
    exact continuous_const

/-- Bochner integrability of `PDE.fracHeatProfile` on $\mathbb{R}^d$ for $0 < s \le 1$. -/
theorem integrable_fracHeatProfile {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Integrable (fracHeatProfile d s) volume := by
  have hsymm : fracHeatProfile d s = fun x : EuclideanSpace ℝ (Fin d) ↦
      isotropicStableKernel d (2 * s) 1 0 x :=
    funext fun x ↦ isotropicStableKernel_symm (2 * s) 1 x 0
  rw [hsymm]
  exact integrable_isotropicStableKernel (by positivity) (by linarith) one_pos 0

/-- Unit total mass $\int_{\mathbb{R}^d} P_s(x)\,dx = 1$ of `PDE.fracHeatProfile` for
$0 < s \le 1$. -/
@[simp]
theorem integral_fracHeatProfile_eq_one {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫ x : EuclideanSpace ℝ (Fin d), fracHeatProfile d s x = 1 := by
  have hsymm : fracHeatProfile d s = fun x : EuclideanSpace ℝ (Fin d) ↦
      isotropicStableKernel d (2 * s) 1 0 x :=
    funext fun x ↦ isotropicStableKernel_symm (2 * s) 1 x 0
  rw [hsymm]
  exact integral_isotropicStableKernel_eq_one (by positivity) (by linarith) one_pos 0

/-- Bochner integrability of `PDE.fracHeatKernel d s t` on $\mathbb{R}^d$ for $0 < s \le 1$ and
$t > 0$. -/
theorem integrable_fracHeatKernel {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) :
    Integrable (fracHeatKernel d s t) volume := by
  have hfn : fracHeatKernel d s t = fun x : EuclideanSpace ℝ (Fin d) ↦
      t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • x) :=
    funext (fracHeatKernel_of_pos s ht)
  rw [hfn]
  have hc : t ^ (-(1 : ℝ) / (2 * s)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  exact ((integrable_fracHeatProfile hs0 hs1).comp_smul hc).const_mul _

/-- Unit total mass $\int_{\mathbb{R}^d} p_{s, t}(x)\,dx = 1$ of `PDE.fracHeatKernel` for
$0 < s \le 1$ and $t > 0$. -/
@[simp]
theorem integral_fracHeatKernel_eq_one {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin d), fracHeatKernel d s t x = 1 := by
  have hfn : fracHeatKernel d s t = fun x : EuclideanSpace ℝ (Fin d) ↦
      t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • x) :=
    funext (fracHeatKernel_of_pos s ht)
  rw [hfn, integral_const_mul]
  set c : ℝ := t ^ (-(1 : ℝ) / (2 * s))
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hchg : ∫ x : EuclideanSpace ℝ (Fin d), fracHeatProfile d s (c • x) =
      c ^ (-(d : ℝ)) * ∫ y : EuclideanSpace ℝ (Fin d), fracHeatProfile d s y := by
    have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hc.ne'
    have heq : (∫ x : EuclideanSpace ℝ (Fin d), fracHeatProfile d s (c • x)) =
        ∫ y : EuclideanSpace ℝ (Fin d), fracHeatProfile d s y
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).map (c • ·)) :=
      (integral_map (measurable_const_smul c).aemeasurable
        (continuous_fracHeatProfile hs0 hs1).aestronglyMeasurable).symm
    rw [heq, hmap, integral_smul_measure, smul_eq_mul, finrank_euclideanSpace_fin,
      abs_inv, abs_pow, abs_of_nonneg hc.le, ← Real.rpow_natCast c d, ← Real.rpow_neg hc.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)]
  rw [hchg, integral_fracHeatProfile_eq_one hs0 hs1, mul_one]
  dsimp only [c]
  rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  have hexp : -(d : ℝ) / (2 * s) + -(1 : ℝ) / (2 * s) * -(d : ℝ) = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-! ### Fourier Inversion Representation and Explicit Cauchy--Poisson Specialization -/

private lemma gaussianWholeSpaceKernel_eq_fourier {d : ℕ} {u : ℝ} (hu : 0 < u)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel (2 * u) x 0 =
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ ξ : EuclideanSpace ℝ (Fin d), Real.cos (inner ℝ x ξ) * Real.exp (-u * ‖ξ‖ ^ 2) := by
  have hb : (0 : ℝ) < (u : ℂ).re := by simpa using hu
  have hft := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d)) hb
    ((2 * Real.pi)⁻¹ • x)
  have hre := congrArg Complex.re hft
  rw [Real.fourier_eq'] at hre
  simp only [smul_eq_mul] at hre
  have hint_gau : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ ξ ((2 * Real.pi)⁻¹ • x)) * Complex.I) *
        Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2)) volume := by
    have h1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) hb (-2 * Real.pi * Complex.I) ((2 * Real.pi)⁻¹ • x)
    refine h1.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Complex.exp_add, real_inner_comm]
    congr 1
    push_cast
    ring
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_gau] at hre
  have hlhs_congr : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.reCLM (Complex.exp (↑(-2 * Real.pi * inner ℝ ξ ((2 * Real.pi)⁻¹ • x)) * Complex.I) *
        Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2))) =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.cos (inner ℝ x ξ) * Real.exp (-u * ‖ξ‖ ^ 2) := by
    ext ξ
    have hinner : (inner ℝ ξ ((2 * Real.pi)⁻¹ • x) : ℝ) = (2 * Real.pi)⁻¹ * inner ℝ x ξ := by
      rw [inner_smul_right, real_inner_comm]
    have hphase : (↑(-2 * Real.pi * inner ℝ ξ ((2 * Real.pi)⁻¹ • x)) : ℂ) * Complex.I =
        (-(inner ℝ x ξ : ℝ) : ℂ) * Complex.I := by
      rw [hinner]
      push_cast
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      field_simp [h2pi]
    have hreal : Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
        ((Real.exp (-u * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    rw [Complex.reCLM_apply, hphase, hreal, Complex.exp_mul_I, Complex.cos_neg,
      ← Complex.ofReal_cos, Complex.sin_neg, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, neg_zero, sub_zero, mul_zero, mul_one,
      add_zero]
  rw [hlhs_congr] at hre
  have hrhs_re : (((Real.pi : ℂ) / (u : ℂ)) ^
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℂ) / 2) *
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖(2 * Real.pi)⁻¹ • x‖ : ℂ) ^ 2 / (u : ℂ))).re =
      (Real.pi / u) ^ ((d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * u)) := by
    rw [finrank_euclideanSpace_fin]
    have hcpow : ((Real.pi : ℂ) / (u : ℂ)) ^ ((d : ℂ) / 2) =
        (((Real.pi / u) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_natCast d, ← Complex.ofReal_ofNat 2,
        ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    have hexp_eq : -(Real.pi : ℂ) ^ 2 * (‖(2 * Real.pi)⁻¹ • x‖ : ℂ) ^ 2 / (u : ℂ) =
        ((-‖x‖ ^ 2 / (4 * u) : ℝ) : ℂ) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
      ring
    rw [hcpow, hexp_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs_re] at hre
  rw [hre, gaussianWholeSpaceKernel_of_pos (mul_pos two_pos hu), sub_zero,
    TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, ← mul_assoc]
  congr 1
  · have h4pi : (4 * Real.pi * (2 * u / 2)) ^ (-(d : ℝ) / 2) =
        (4 * Real.pi * u) ^ (-(d : ℝ) / 2) := by
      congr 1; ring
    rw [h4pi]
    have h2pi_sq : (2 * Real.pi) ^ (-(d : ℝ)) = ((2 * Real.pi) ^ (2 : ℝ)) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [h2pi_sq, neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    norm_num
    field_simp [Real.pi_ne_zero, hu.ne']
    norm_num
  · congr 2; ring

private lemma integrable_exp_neg_norm_rpow {d : ℕ} {s : ℝ} (hs0 : 0 < s) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖ξ‖ ^ (2 * s))) volume := by
  let m : ℕ := ⌈((d : ℝ) + 1) / (2 * s)⌉₊
  have hm_ge : ((d : ℝ) + 1) / (2 * s) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_mul : (d : ℝ) + 1 ≤ (m : ℝ) * (2 * s) := (div_le_iff₀ (by positivity)).mp hm_ge
  let C : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1) * (1 + (m.factorial : ℝ))
  have hC : 0 < C := by positivity
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      C * (1 + ‖ξ‖) ^ (-((d : ℝ) + 1))) volume :=
    (integrable_one_add_norm (by simp)).const_mul C
  refine hdom.mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbase : 0 < 1 + ‖ξ‖ := by positivity
  rw [Real.rpow_neg hbase.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hbase _)]
  rcases le_or_gt ‖ξ‖ 1 with hξ | hξ
  · have h1 : (1 + ‖ξ‖) ^ ((d : ℝ) + 1) ≤ (2 : ℝ) ^ ((d : ℝ) + 1) :=
      Real.rpow_le_rpow hbase.le (by linarith) (by positivity)
    have h2 : (1 : ℝ) ≤ (1 + (m.factorial : ℝ)) * Real.exp (‖ξ‖ ^ (2 * s)) := by
      have hexp : 1 ≤ Real.exp (‖ξ‖ ^ (2 * s)) :=
        Real.one_le_exp (Real.rpow_nonneg (norm_nonneg ξ) _)
      have hfac : (1 : ℝ) ≤ 1 + (m.factorial : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) m.factorial]
      nlinarith
    have hexp_inv : Real.exp (-‖ξ‖ ^ (2 * s)) = (Real.exp (‖ξ‖ ^ (2 * s)))⁻¹ :=
      Real.exp_neg _
    rw [hexp_inv, inv_mul_eq_div, div_le_iff₀' (Real.exp_pos _)]
    calc (1 + ‖ξ‖) ^ ((d : ℝ) + 1)
          ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * 1 := h1.trans_eq (mul_one _).symm
      _ ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * ((1 + (m.factorial : ℝ)) * Real.exp (‖ξ‖ ^ (2 * s))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp (‖ξ‖ ^ (2 * s)) * C := by dsimp [C]; ring
  · have h1 : (1 + ‖ξ‖) ^ ((d : ℝ) + 1) ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * ‖ξ‖ ^ ((d : ℝ) + 1) := by
      calc (1 + ‖ξ‖) ^ ((d : ℝ) + 1) ≤ (2 * ‖ξ‖) ^ ((d : ℝ) + 1) :=
            Real.rpow_le_rpow hbase.le (by linarith) (by positivity)
        _ = (2 : ℝ) ^ ((d : ℝ) + 1) * ‖ξ‖ ^ ((d : ℝ) + 1) :=
            Real.mul_rpow zero_le_two (norm_nonneg ξ)
    have h2 : ‖ξ‖ ^ ((d : ℝ) + 1) ≤ (‖ξ‖ ^ (2 * s)) ^ m := by
      rw [← Real.rpow_natCast (‖ξ‖ ^ (2 * s)) m, ← Real.rpow_mul (norm_nonneg ξ), mul_comm]
      exact Real.rpow_le_rpow_of_exponent_le hξ.le hm_mul
    have h3 : (‖ξ‖ ^ (2 * s)) ^ m ≤ (m.factorial : ℝ) * Real.exp (‖ξ‖ ^ (2 * s)) := by
      have hfac := Real.pow_div_factorial_le_exp (‖ξ‖ ^ (2 * s))
        (Real.rpow_nonneg (norm_nonneg ξ) _) m
      exact (div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hfac
    have h4 : (‖ξ‖ ^ (2 * s)) ^ m ≤ (1 + (m.factorial : ℝ)) * Real.exp (‖ξ‖ ^ (2 * s)) :=
      h3.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    have hexp_inv : Real.exp (-‖ξ‖ ^ (2 * s)) = (Real.exp (‖ξ‖ ^ (2 * s)))⁻¹ :=
      Real.exp_neg _
    rw [hexp_inv, inv_mul_eq_div, div_le_iff₀' (Real.exp_pos _)]
    calc (1 + ‖ξ‖) ^ ((d : ℝ) + 1)
          ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * ((1 + (m.factorial : ℝ)) * Real.exp (‖ξ‖ ^ (2 * s))) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity))
      _ = Real.exp (‖ξ‖ ^ (2 * s)) * C := by dsimp [C]; ring

/-- **Fourier inversion formula for the fractional heat profile**: for $d \ge 1$, $0 < s < 1$,
and $x \in \mathbb{R}^d$,
$$P_s(x) = (2\pi)^{-d} \int_{\mathbb{R}^d} \cos\langle x, \xi \rangle\,e^{-\|\xi\|^{2s}}\,d\xi.$$ -/
theorem fracHeatProfile_eq_fourier {d : ℕ} (_hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatProfile d s x =
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ ξ : EuclideanSpace ℝ (Fin d), Real.cos (inner ℝ x ξ) * Real.exp (-‖ξ‖ ^ (2 * s)) := by
  rw [fracHeatProfile_eq_integral hs1]
  have hstep : ∀ u ∈ Ioi (0 : ℝ),
      gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u =
        (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ ξ : EuclideanSpace ℝ (Fin d),
            Real.cos (inner ℝ x ξ) * Real.exp (-u * ‖ξ‖ ^ 2) * stableSubDensity (2 * s) 1 u := by
    intro u hu
    rw [gaussianWholeSpaceKernel_eq_fourier hu x, mul_assoc, ← integral_mul_const]
  rw [setIntegral_congr_fun measurableSet_Ioi hstep, integral_const_mul]
  congr 1
  have hmeas_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.cos (inner ℝ x p.2) * Real.exp (-p.1 * ‖p.2‖ ^ 2) * stableSubDensity (2 * s) 1 p.1) := by
    have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.cos (inner ℝ x p.2)) :=
      Real.measurable_cos.comp ((continuous_const.inner continuous_snd).measurable)
    have h2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-p.1 * ‖p.2‖ ^ 2)) :=
      Real.measurable_exp.comp
        ((measurable_fst.neg).mul ((measurable_norm.comp measurable_snd).pow_const 2))
    exact (h1.mul h2).mul ((measurable_stableSubDensity (2 * s) 1).comp measurable_fst)
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.cos (inner ℝ x p.2) * Real.exp (-p.1 * ‖p.2‖ ^ 2) * stableSubDensity (2 * s) 1 p.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' hmeas_prod.aestronglyMeasurable]
    refine ⟨.of_forall fun ξ ↦ ?_, ?_⟩
    · have hdom : IntegrableOn (fun u : ℝ ↦ stableSubDensity (2 * s) 1 u) (Ioi 0) volume :=
        integrableOn_stableSubDensity (2 * s) 1
      refine hdom.mono'
        (hmeas_prod.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (stableSubDensity_nonneg (2 * s) 1 u)]
      have h1 : |Real.cos (inner ℝ x ξ)| * Real.exp (-u * ‖ξ‖ ^ 2) ≤ 1 := by
        calc |Real.cos (inner ℝ x ξ)| * Real.exp (-u * ‖ξ‖ ^ 2)
              ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
                (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖]))
                (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_of_le_one_left (stableSubDensity_nonneg (2 * s) 1 u) h1
    · refine (integrable_exp_neg_norm_rpow (d := d) hs0).mono'
        (hmeas_prod.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        (.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hmeas_u : Measurable (fun u : ℝ ↦
          Real.exp (-(‖ξ‖ ^ 2 * u)) * stableSubDensity (2 * s) 1 u) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
          (measurable_stableSubDensity (2 * s) 1)
      have hle : ∫ u in Ioi (0 : ℝ),
            ‖Real.cos (inner ℝ x ξ) * Real.exp (-u * ‖ξ‖ ^ 2) * stableSubDensity (2 * s) 1 u‖ ≤
          ∫ u in Ioi (0 : ℝ), Real.exp (-(‖ξ‖ ^ 2 * u)) * stableSubDensity (2 * s) 1 u := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun u _ ↦ ?_
        · refine (integrableOn_stableSubDensity (2 * s) 1).norm.mono'
            ((hmeas_prod.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu' : 0 < u := hu
          rw [norm_norm, Real.norm_of_nonneg (stableSubDensity_nonneg (2 * s) 1 u),
            Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
            abs_of_nonneg (stableSubDensity_nonneg (2 * s) 1 u)]
          have h1 : |Real.cos (inner ℝ x ξ)| * Real.exp (-u * ‖ξ‖ ^ 2) ≤ 1 := by
            calc |Real.cos (inner ℝ x ξ)| * Real.exp (-u * ‖ξ‖ ^ 2)
                  ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
                    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖]))
                    (Real.exp_pos _).le zero_le_one
              _ = 1 := one_mul 1
          exact mul_le_of_le_one_left (stableSubDensity_nonneg (2 * s) 1 u) h1
        · refine (integrableOn_stableSubDensity (2 * s) 1).mono' hmeas_u.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu' : 0 < u := hu
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (stableSubDensity_nonneg (2 * s) 1 u))]
          exact mul_le_of_le_one_left (stableSubDensity_nonneg (2 * s) 1 u)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖]))
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
            abs_of_nonneg (stableSubDensity_nonneg (2 * s) 1 u),
            show -u * ‖ξ‖ ^ 2 = -(‖ξ‖ ^ 2 * u) by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))
            (stableSubDensity_nonneg (2 * s) 1 u)
      refine hle.trans_eq ?_
      rw [laplace_stableSubDensity (by positivity) (by linarith) one_pos (sq_nonneg ‖ξ‖), one_mul]
      congr 2
      have h2s : 2 * s / 2 = s := by ring
      rw [h2s, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
      congr 1
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  simp_rw [mul_assoc, integral_const_mul]
  congr 1
  have hlap := laplace_stableSubDensity (α := 2 * s) (t := 1) (u := ‖ξ‖ ^ 2)
    (by positivity) (by linarith) one_pos (sq_nonneg ‖ξ‖)
  have hcongr_u : (∫ u in Ioi (0 : ℝ), Real.exp (-u * ‖ξ‖ ^ 2) * stableSubDensity (2 * s) 1 u) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(‖ξ‖ ^ 2 * u)) * stableSubDensity (2 * s) 1 u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show -u * ‖ξ‖ ^ 2 = -(‖ξ‖ ^ 2 * u) by ring]
  rw [hcongr_u, hlap, one_mul]
  congr 2
  have h2s : 2 * s / 2 = s := by ring
  rw [h2s, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
  congr 1

/-- Explicit evaluation at $s = 1 / 2$: $P_{1/2}(x) = c_d (1 + \|x\|^2)^{-(d + 1)/2}$ is the
unit-time Cauchy--Poisson kernel. -/
theorem fracHeatProfile_half {d : ℕ} (_hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatProfile d (1 / 2) x =
      cauchyPoissonConst d / (1 + ‖x‖ ^ 2) ^ (((d : ℝ) + 1) / 2) := by
  have htwo : 2 * ((1 : ℝ) / 2) = 1 := by norm_num
  have hscale : stableSubScale 1 1 = (2 : ℝ≥0)⁻¹ := by
    apply NNReal.coe_injective
    rw [stableSubScale_of_pos one_pos one_lt_two one_pos]
    have hcos : Real.cos (Real.pi * (1 / 2) / 2) = Real.sqrt 2 / 2 := by
      convert Real.cos_pi_div_four using 2; ring
    rw [one_mul, hcos]
    norm_num [div_pow, Real.sq_sqrt zero_le_two]
  have hloc : stableSubLoc 1 1 = 1 / 2 := by
    rw [stableSubLoc_def, hscale]
    have htan : Real.tan (Real.pi * (1 / 2) / 2) = 1 := by
      convert Real.tan_pi_div_four using 2; ring
    rw [htan, mul_one]
    norm_num
  have hmeas_eq : stableSubMeasure 1 1 = TauCeti.Probability.levyMeasure 0 (1 ^ 2 / 2) := by
    rw [stableSubMeasure_def, hscale, hloc]
    have h12 : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
    rw [h12, TauCeti.Probability.stableMeasure_one_half_one (s := (2 : ℝ≥0)⁻¹) (by norm_num) 2⁻¹]
    congr 1 <;> norm_num
  have hdens_ae : stableSubDensity 1 1 =ᵐ[volume]
      TauCeti.Probability.levyPDFReal 0 (1 ^ 2 / 2) := by
    have hw1 := stableSubMeasure_eq_withDensity one_pos one_lt_two one_pos
    have hw2 := TauCeti.Probability.levyMeasure_eq_withDensity (m := 0) (c := 1 ^ 2 / 2)
    rw [hmeas_eq, hw2] at hw1
    have hae : (fun u ↦ ENNReal.ofReal (stableSubDensity 1 1 u)) =ᵐ[volume]
        fun u ↦ ENNReal.ofReal (TauCeti.Probability.levyPDFReal 0 (1 ^ 2 / 2) u) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (measurable_stableSubDensity 1 1).ennreal_ofReal
        (TauCeti.Probability.measurable_levyPDFReal 0 (1 ^ 2 / 2)).ennreal_ofReal
        fun A hA _ ↦ ?_
      have hA_eq := congrArg (fun μ : Measure ℝ ↦ μ A) hw1
      simp only [withDensity_apply _ hA, TauCeti.Probability.levyPDF_eq_ofReal] at hA_eq
      exact hA_eq.symm
    filter_upwards [hae] with u hu
    have htoReal := congrArg ENNReal.toReal hu
    rwa [ENNReal.toReal_ofReal (stableSubDensity_nonneg 1 1 u),
      ENNReal.toReal_ofReal (TauCeti.Probability.levyPDFReal_nonneg 0 (1 ^ 2 / 2) u)] at htoReal
  rw [fracHeatProfile_eq_integral (by norm_num), htwo]
  have hcongr : ∫ u in Ioi (0 : ℝ),
        gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity 1 1 u =
      ∫ u in Ioi (0 : ℝ),
        TauCeti.heatKernel u x * TauCeti.Probability.levyPDFReal 0 (1 ^ 2 / 2) u := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hdens_ae] with u hu hu0
    rw [gaussianWholeSpaceKernel_of_pos (mul_pos two_pos hu0), sub_zero, hu]
    congr 2; ring
  rw [hcongr, ← bochnerSubordinatedHeatKernel_of_pos one_pos x,
    bochnerSubordinatedHeatKernel_eq_cauchyPoissonHeatKernel 1 x,
    cauchyPoissonHeatKernel_of_pos one_pos, finrank_euclideanSpace_fin, one_pow, one_div,
    mul_comm]
  ring

/-! ### Two-Sided Polynomial Bounds -/

private lemma integrableOn_gaussian_mul_stableSubDensity_zero {d : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
      (fun u : ℝ ↦ gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u)
      (Ioi 0) volume := by
  have hmeas : Measurable (fun u : ℝ ↦
      gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u) := by
    have hg : Measurable (fun u : ℝ ↦ gaussianWholeSpaceKernel (2 * u) x 0) := by
      refine Measurable.ite (measurableSet_Ioi.preimage (measurable_const.mul measurable_id)) ?_
        measurable_const
      simp_rw [TauCeti.heatKernel_apply]; fun_prop
    exact hg.mul (measurable_stableSubDensity (2 * s) 1)
  have hbound : ∀ u ∈ Ioi (0 : ℝ),
      gaussianWholeSpaceKernel (2 * u) x 0 ≤
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) := by
    intro u hu
    have hu0 : 0 < u := hu
    rw [gaussianWholeSpaceKernel_of_pos (mul_pos two_pos hu0), sub_zero,
      TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    have h4 : 4 * Real.pi * (2 * u / 2) = (4 * Real.pi) * u := by ring
    rw [h4, Real.mul_rpow (by positivity) hu0.le]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  by_cases hd0 : d = 0
  · subst hd0
    refine ((integrableOn_stableSubDensity (2 * s) 1).const_mul 1).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hnn := mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * u) x 0)
      (stableSubDensity_nonneg (2 * s) 1 u)
    rw [Real.norm_of_nonneg hnn]
    have hle := hbound u hu
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] at hle
    simpa [one_mul] using mul_le_mul_of_nonneg_right hle (stableSubDensity_nonneg (2 * s) 1 u)
  · have hdpos : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0); linarith
    refine ((integrableOn_rpow_neg_mul_stableSubDensity (α := 2 * s) (by positivity) (by linarith)
      one_pos hdpos).const_mul ((4 * Real.pi) ^ (-(d : ℝ) / 2))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hnn := mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * u) x 0)
      (stableSubDensity_nonneg (2 * s) 1 u)
    rw [Real.norm_of_nonneg hnn, ← mul_assoc, ← neg_div]
    exact mul_le_mul_of_nonneg_right (hbound u hu) (stableSubDensity_nonneg (2 * s) 1 u)

private lemma setIntegral_stableSubDensity_Ioi_eq_measureReal {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : ℝ) :
    ∫ w in Ioi u, stableSubDensity (2 * s) 1 w = (stableSubMeasure (2 * s) 1).real (Ioi u) := by
  rw [measureReal_def, stableSubMeasure_eq_withDensity (by positivity) (by linarith) one_pos,
    withDensity_apply _ measurableSet_Ioi,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w _ ↦ stableSubDensity_nonneg (2 * s) 1 w)
      (measurable_stableSubDensity (2 * s) 1).aestronglyMeasurable]

private lemma setIntegral_stableSubDensity_Ioc_eq_sub {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u v : ℝ} (huv : u ≤ v) :
    ∫ w in Ioc u v, stableSubDensity (2 * s) 1 w =
      (stableSubMeasure (2 * s) 1).real (Ioi u) - (stableSubMeasure (2 * s) 1).real (Ioi v) := by
  have hunion := setIntegral_union (Ioc_disjoint_Ioi_same (a := u) (b := v))
    measurableSet_Ioi (integrable_stableSubDensity (2 * s) 1).integrableOn
    (integrable_stableSubDensity (2 * s) 1).integrableOn
  rw [Ioc_union_Ioi_eq_Ioi huv,
    setIntegral_stableSubDensity_Ioi_eq_measureReal hs0 hs1 u,
    setIntegral_stableSubDensity_Ioi_eq_measureReal hs0 hs1 v] at hunion
  linarith

private lemma exists_stableSubMeasure_tail_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ U₁ ≥ (1 : ℝ), ∃ M > (1 : ℝ), ∃ c_lo > (0 : ℝ), ∃ C_hi > (0 : ℝ),
      (∀ u > 0, (stableSubMeasure (2 * s) 1).real (Ioi u) ≤ C_hi * u ^ (-s)) ∧
      (∀ v ≥ U₁, c_lo * v ^ (-s) ≤ (stableSubMeasure (2 * s) 1).real (Ioc v (M * v))) := by
  have hs_mem : s ∈ Ioo (0 : ℝ) 2 := ⟨hs0, by linarith⟩
  have hlim := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi (α := s) (β := 1)
    (s := stableSubScale (2 * s) 1) (m := stableSubLoc (2 * s) 1) hs_mem (by norm_num)
  have hrew : (fun u : ℝ ↦ u ^ s * (TauCeti.Probability.stableMeasure s 1
      (stableSubScale (2 * s) 1) (stableSubLoc (2 * s) 1)).real (Ioi u)) =
      fun u : ℝ ↦ u ^ s * (stableSubMeasure (2 * s) 1).real (Ioi u) := by
    ext u
    have h2s : (2 * s) / 2 = s := by ring
    rw [stableSubMeasure_def, h2s]
  rw [hrew] at hlim
  set c_tail : ℝ := TauCeti.Probability.stableTailConstant s *
    (stableSubScale (2 * s) 1 : ℝ) ^ s * (1 + 1)
  have hscale_pos : 0 < (stableSubScale (2 * s) 1 : ℝ) :=
    NNReal.coe_pos.mpr (stableSubScale_pos (by positivity) (by linarith) one_pos)
  have hc_tail : 0 < c_tail :=
    mul_pos (mul_pos (TauCeti.Probability.stableTailConstant_pos hs_mem)
      (Real.rpow_pos_of_pos hscale_pos s)) (by norm_num)
  obtain ⟨U₀, hU₀⟩ := (Metric.tendsto_atTop.mp hlim) (c_tail / 2) (half_pos hc_tail)
  set U₁ : ℝ := max U₀ 1
  have hU₁ : 1 ≤ U₁ := le_max_right U₀ 1
  set C_hi : ℝ := max (3 * c_tail / 2) (U₁ ^ s)
  have hC_hi : 0 < C_hi := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set M : ℝ := (6 : ℝ) ^ (1 / s)
  have hM : 1 < M := Real.one_lt_rpow (by norm_num) (by positivity)
  have hMs : M ^ s = 6 := by
    dsimp only [M]
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hs0.ne', Real.rpow_one]
  let _ := isProbabilityMeasure_stableSubMeasure (by positivity : 0 < 2 * s)
    (by linarith : 2 * s < 2) 1
  refine ⟨U₁, hU₁, M, hM, c_tail / 4, by positivity, C_hi, hC_hi, ?_, ?_⟩
  · intro u hu
    rcases le_or_gt U₁ u with huU | huU
    · have hbd := hU₀ u ((le_max_left U₀ 1).trans huU)
      rw [Real.dist_eq, abs_lt] at hbd
      have hup : u ^ s * (stableSubMeasure (2 * s) 1).real (Ioi u) ≤ 3 * c_tail / 2 := by
        linarith
      rw [Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu s), mul_comm]
      exact hup.trans (le_max_left _ _)
    · have hprob : (stableSubMeasure (2 * s) 1).real (Ioi u) ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          ((measure_mono (subset_univ _)).trans_eq (measure_univ.trans ENNReal.ofReal_one.symm))
      have hus : u ^ s ≤ U₁ ^ s := Real.rpow_le_rpow hu.le huU.le hs0.le
      rw [Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu s)]
      calc (stableSubMeasure (2 * s) 1).real (Ioi u) * u ^ s
            ≤ 1 * U₁ ^ s := mul_le_mul hprob hus (Real.rpow_nonneg hu.le s) zero_le_one
          _ = U₁ ^ s := one_mul _
          _ ≤ C_hi := le_max_right _ _
  · intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one (hU₁.trans hv)
    have hMv_ge : U₁ ≤ M * v := by nlinarith
    have hbd_v := hU₀ v ((le_max_left U₀ 1).trans hv)
    have hbd_Mv := hU₀ (M * v) ((le_max_left U₀ 1).trans hMv_ge)
    rw [Real.dist_eq, abs_lt] at hbd_v hbd_Mv
    have hlo_v : (c_tail / 2) * v ^ (-s) ≤ (stableSubMeasure (2 * s) 1).real (Ioi v) := by
      rw [Real.rpow_neg hv_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hv_pos s),
        mul_comm]
      linarith
    have hhi_Mv : (stableSubMeasure (2 * s) 1).real (Ioi (M * v)) ≤
        (3 * c_tail / 2) * (M * v) ^ (-s) := by
      rw [Real.rpow_neg (mul_pos (zero_lt_one.trans hM) hv_pos).le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hM) hv_pos) s), mul_comm]
      linarith
    have hMv_pow : (M * v) ^ (-s) = 6⁻¹ * v ^ (-s) := by
      rw [Real.mul_rpow (zero_lt_one.trans hM).le hv_pos.le,
        Real.rpow_neg (zero_lt_one.trans hM).le, hMs]
    have hunion_m : (stableSubMeasure (2 * s) 1).real (Ioi v) =
        (stableSubMeasure (2 * s) 1).real (Ioc v (M * v)) +
          (stableSubMeasure (2 * s) 1).real (Ioi (M * v)) := by
      rw [← measureReal_union (Ioc_disjoint_Ioi_same (a := v) (b := M * v)) measurableSet_Ioi,
        Ioc_union_Ioi_eq_Ioi (by nlinarith)]
    have h_alg : (3 * c_tail / 2) * (6⁻¹ * v ^ (-s)) = (c_tail / 4) * v ^ (-s) := by ring
    rw [hMv_pow, h_alg] at hhi_Mv
    linarith

private lemma rpow_add_one_eq_integral_Ioc {s u : ℝ} (hs0 : 0 < s) (hu : 0 < u) :
    u ^ (s + 1) = (s + 1) * ∫ w in Ioc (0 : ℝ) u, w ^ s := by
  have hint := integral_rpow (a := 0) (b := u) (r := s) (Or.inl (by linarith))
  rw [intervalIntegral.integral_of_le hu.le, Real.zero_rpow (by linarith), sub_zero] at hint
  rw [hint]
  field_simp [(by linarith : s + 1 ≠ 0)]

private lemma setIntegral_rpow_mul_stableSubDensity_Ioc_le {s C_hi v : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hC_hi : 0 < C_hi) (hv : 0 < v)
    (htail : ∀ w > 0, (stableSubMeasure (2 * s) 1).real (Ioi w) ≤ C_hi * w ^ (-s)) :
    ∫ u in Ioc (0 : ℝ) v, u ^ (s + 1) * stableSubDensity (2 * s) 1 u ≤ (s + 1) * C_hi * v := by
  let μv : Measure ℝ := volume.restrict (Ioc (0 : ℝ) v)
  have hmeas_F : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (if p.2 ≤ p.1 then p.2 ^ s * stableSubDensity (2 * s) 1 p.1 else 0)) := by
    refine Measurable.ennreal_ofReal
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        ((measurable_snd.pow_const s).mul
          ((measurable_stableSubDensity (2 * s) 1).comp measurable_fst))
        measurable_const)
  have hlhs_lint :
      ENNReal.ofReal (∫ u in Ioc (0 : ℝ) v, u ^ (s + 1) * stableSubDensity (2 * s) 1 u) =
        ENNReal.ofReal (s + 1) * ∫⁻ u, (∫⁻ w,
          ENNReal.ofReal (if w ≤ u then w ^ s * stableSubDensity (2 * s) 1 u else 0) ∂μv) ∂μv := by
    have hint_lhs : IntegrableOn (fun u : ℝ ↦ u ^ (s + 1) * stableSubDensity (2 * s) 1 u)
        (Ioc 0 v) volume := by
      refine ((integrableOn_stableSubDensity (2 * s) 1).mono_set Ioc_subset_Ioi_self |>.const_mul
        (v ^ (s + 1))).mono'
        (((measurable_id.pow_const (s + 1)).mul
          (measurable_stableSubDensity (2 * s) 1)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
        (stableSubDensity_nonneg (2 * s) 1 u))]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hu.1.le hu.2 (by positivity))
        (stableSubDensity_nonneg (2 * s) 1 u)
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          mul_nonneg (Real.rpow_nonneg hu.1.le _) (stableSubDensity_nonneg (2 * s) 1 u)),
      ← lintegral_const_mul _ (hmeas_F.lintegral_prod_right' (ν := μv))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have huv : u ≤ v := hu.2
    rw [rpow_add_one_eq_integral_Ioc hs0 hu0, mul_assoc, ← integral_mul_const]
    have hcongr_w : (∫ w in Ioc (0 : ℝ) u, w ^ s * stableSubDensity (2 * s) 1 u) =
        ∫ w in Ioc (0 : ℝ) v, (if w ≤ u then w ^ s * stableSubDensity (2 * s) 1 u else 0) := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      by_cases hw0 : 0 < w
      · by_cases hwu : w ≤ u
        · have hwv : w ≤ v := hwu.trans huv
          simp [hw0, hwu, hwv]
        · by_cases hwv : w ≤ v <;> simp [hw0, hwu, hwv]
      · simp [hw0]
    have hint_w : IntegrableOn (fun w : ℝ ↦
        if w ≤ u then w ^ s * stableSubDensity (2 * s) 1 u else 0) (Ioc 0 v) volume := by
      have hdom : IntegrableOn (fun _ : ℝ ↦ v ^ s * stableSubDensity (2 * s) 1 u)
          (Ioc 0 v) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine hdom.mono' (Measurable.ite (measurableSet_Iic (a := u))
        ((measurable_id.pow_const s).mul measurable_const) measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      split_ifs with hwu
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hw.1.le _)
          (stableSubDensity_nonneg (2 * s) 1 u))]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw.1.le hw.2 hs0.le)
          (stableSubDensity_nonneg (2 * s) 1 u)
      · rw [Real.norm_of_nonneg le_rfl]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (stableSubDensity_nonneg (2 * s) 1 u)
    rw [hcongr_w, ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_w
        (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ by
          dsimp only
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg hw.1.le _) (stableSubDensity_nonneg (2 * s) 1 u)
          · exact le_rfl)]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hlhs_lint,
    lintegral_lintegral_swap hmeas_F.aemeasurable]
  have hinner_w : ∀ w ∈ Ioc (0 : ℝ) v,
      (∫⁻ u, ENNReal.ofReal (if w ≤ u then w ^ s * stableSubDensity (2 * s) 1 u else 0) ∂μv) ≤
        ENNReal.ofReal C_hi := by
    intro w hw
    have hw0 : 0 < w := hw.1
    have hcongr_u : (∫⁻ u,
          ENNReal.ofReal (if w ≤ u then w ^ s * stableSubDensity (2 * s) 1 u else 0) ∂μv) =
        ENNReal.ofReal (w ^ s) *
          ∫⁻ u in Ioc w v, ENNReal.ofReal (stableSubDensity (2 * s) 1 u) := by
      have hset : (∫⁻ u in Ioc w v, ENNReal.ofReal (stableSubDensity (2 * s) 1 u)) =
          ∫⁻ u, ENNReal.ofReal (if w ≤ u then stableSubDensity (2 * s) 1 u else 0) ∂μv := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton w)] with u (hu : u ≠ w)
        simp only [Set.indicator, Set.mem_Ioc]
        split_ifs <;> simp_all only [and_true, not_and, not_lt, ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero, ENNReal.zero_eq_ofReal]
        all_goals first | linarith | exact absurd (le_antisymm ‹_› ‹_›) hu
      rw [hset, ← lintegral_const_mul _ (Measurable.ite (measurableSet_Ici (a := w))
        (measurable_stableSubDensity (2 * s) 1) measurable_const).ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      split_ifs with hwu
      · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hw0.le _)]
      · simp
    rw [hcongr_u]
    have htail_lint : (∫⁻ u in Ioc w v, ENNReal.ofReal (stableSubDensity (2 * s) 1 u)) ≤
        ENNReal.ofReal (C_hi * w ^ (-s)) := by
      have hsub := lintegral_mono_set (μ := volume)
        (f := fun u ↦ ENNReal.ofReal (stableSubDensity (2 * s) 1 u))
        (Ioc_subset_Ioi_self : Ioc w v ⊆ Ioi w)
      have hint_w : IntegrableOn (stableSubDensity (2 * s) 1) (Ioi w) volume :=
        (integrableOn_stableSubDensity (2 * s) 1).mono_set
          (Ioi_subset_Ioi hw0.le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_w
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
            stableSubDensity_nonneg (2 * s) 1 u),
        setIntegral_stableSubDensity_Ioi_eq_measureReal hs0 hs1 w] at hsub
      exact hsub.trans (ENNReal.ofReal_le_ofReal (htail w hw0))
    calc ENNReal.ofReal (w ^ s) *
            ∫⁻ u in Ioc w v, ENNReal.ofReal (stableSubDensity (2 * s) 1 u)
          ≤ ENNReal.ofReal (w ^ s) * ENNReal.ofReal (C_hi * w ^ (-s)) :=
            mul_le_mul_of_nonneg_left htail_lint zero_le
      _ = ENNReal.ofReal (w ^ s * (C_hi * w ^ (-s))) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hw0.le _)).symm
      _ = ENNReal.ofReal C_hi := by
            congr 1
            rw [mul_left_comm, ← Real.rpow_add hw0, add_neg_cancel, Real.rpow_zero, mul_one]
  calc ENNReal.ofReal (s + 1) * ∫⁻ w, (∫⁻ u,
          ENNReal.ofReal (if w ≤ u then w ^ s * stableSubDensity (2 * s) 1 u else 0) ∂μv) ∂μv
        ≤ ENNReal.ofReal (s + 1) * ∫⁻ _, ENNReal.ofReal C_hi ∂μv :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc hinner_w) zero_le
    _ = ENNReal.ofReal ((s + 1) * C_hi * v) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul hC_hi.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- **Two-sided polynomial bounds for the fractional heat profile**: for every $d \ge 1$ and
$0 < s < 1$, there exist constants $0 < c_s \le C_s$ such that for all $x \in \mathbb{R}^d$,
$$c_s (1 + \|x\|)^{-d - 2s} \le P_s(x) \le C_s (1 + \|x\|)^{-d - 2s}.$$ -/
theorem exists_fracHeatProfile_bounds {d : ℕ} (_hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c_s > 0, ∃ C_s > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      c_s * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) ≤ fracHeatProfile d s x ∧
        fracHeatProfile d s x ≤ C_s * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) := by
  obtain ⟨U₁, hU₁, M, hM, c_lo, hc_lo, C_hi, hC_hi, htail_hi, htail_lo⟩ :=
    exists_stableSubMeasure_tail_bounds hs0 hs1
  set R₀ : ℝ := Real.sqrt U₁
  have hR₀ : 1 ≤ R₀ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hU₁
  have hR₀_sq : R₀ ^ 2 = U₁ := Real.sq_sqrt (zero_le_one.trans hU₁)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀) :=
    isCompact_closedBall 0 R₀
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).Nonempty :=
    Metric.nonempty_closedBall.mpr (zero_le_one.trans hR₀)
  obtain ⟨x₀, hx₀, hx₀_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_fracHeatProfile hs0 hs1.le).continuousOn
  set m₀ : ℝ := fracHeatProfile d s x₀
  have hm₀ : 0 < m₀ := fracHeatProfile_pos hs0 hs1.le x₀
  set c_far : ℝ := (4 * Real.pi * M) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 4) * c_lo
  have hc_far : 0 < c_far := by positivity
  set c_s : ℝ := min m₀ c_far
  have hc_s : 0 < c_s := lt_min hm₀ hc_far
  let m_fac : ℕ := d + 3
  set K₀ : ℝ := (4 : ℝ) ^ m_fac * (m_fac.factorial : ℝ)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  set C_far : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * (K₀ * ((s + 1) * C_hi) + C_hi) *
    (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  set C_near : ℝ := fracHeatProfile d s 0 * (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  have hC_near : 0 < C_near := by
    dsimp [C_near]
    exact mul_pos (fracHeatProfile_pos hs0 hs1.le 0) (by positivity)
  set C_s : ℝ := max C_near C_far
  have hC_s : 0 < C_s := lt_of_lt_of_le hC_near (le_max_left _ _)
  let _ := isProbabilityMeasure_stableSubMeasure (by positivity : 0 < 2 * s)
    (by linarith : 2 * s < 2) 1
  refine ⟨c_s, hc_s, C_s, hC_s, fun x ↦ ⟨?_, ?_⟩⟩
  · -- Lower bound
    rcases le_or_gt ‖x‖ R₀ with hx | hx
    · have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hpow_le : (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
      calc c_s * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s)
            ≤ m₀ * 1 := mul_le_mul (min_le_left _ _) hpow_le (by positivity) hm₀.le
          _ = m₀ := mul_one _
          _ ≤ fracHeatProfile d s x := hx₀_min hx_mem
    · have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (zero_lt_one.trans_le hR₀) hx.le
      set v : ℝ := ‖x‖ ^ 2
      have hv_ge : U₁ ≤ v := by
        rw [← hR₀_sq]
        exact (sq_le_sq₀ (zero_le_one.trans hR₀) (norm_nonneg x)).mpr hx.le
      have hv_pos : 0 < v := sq_pos_of_pos hxpos
      have hMv : v ≤ M * v := by nlinarith
      rw [fracHeatProfile_eq_integral hs1]
      have hsub_set : Ioc v (M * v) ⊆ Ioi (0 : ℝ) :=
        Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hv_pos.le)
      have hsub_int : ∫ u in Ioc v (M * v),
            gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u ≤
          ∫ u in Ioi (0 : ℝ),
            gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u :=
        setIntegral_mono_set
          (integrableOn_gaussian_mul_stableSubDensity_zero hs0 hs1 x)
          (ae_of_all _ fun u ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
            (stableSubDensity_nonneg _ _ _))
          hsub_set.eventuallySubset
      have hg_low : ∀ u ∈ Ioc v (M * v),
          ((4 * Real.pi * M) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 4) * ‖x‖ ^ (-(d : ℝ))) *
            stableSubDensity (2 * s) 1 u ≤
          gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u := by
        intro u hu
        have hu0 : 0 < u := lt_trans hv_pos hu.1
        refine mul_le_mul_of_nonneg_right ?_ (stableSubDensity_nonneg (2 * s) 1 u)
        rw [gaussianWholeSpaceKernel_of_pos (mul_pos two_pos hu0), sub_zero,
          TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
        have h4 : 4 * Real.pi * (2 * u / 2) = 4 * Real.pi * u := by ring
        rw [h4]
        have hpow_u : (4 * Real.pi * M) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ)) ≤
            (4 * Real.pi * u) ^ (-(d : ℝ) / 2) := by
          have hxu : (4 * Real.pi * M) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ)) =
              (4 * Real.pi * (M * v)) ^ (-(d : ℝ) / 2) := by
            have hv_rpow : v ^ (-(d : ℝ) / 2) = ‖x‖ ^ (-(d : ℝ)) := by
              dsimp only [v]
              rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
              congr 1; push_cast; ring
            rw [← hv_rpow, ← Real.mul_rpow (by positivity) hv_pos.le, mul_assoc]
          rw [hxu]
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (by nlinarith [Real.pi_pos, hu.2]) (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hexp_u : Real.exp (-1 / 4) ≤ Real.exp (-‖x‖ ^ 2 / (4 * (2 * u / 2))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show 4 * (2 * u / 2) = 4 * u by ring, neg_div, neg_div, neg_le_neg_iff,
            show (1 : ℝ) / 4 = v / (4 * v) by field_simp [hv_pos.ne']]
          exact div_le_div_of_nonneg_left hv_pos.le (by positivity) (by linarith [hu.1])
        calc (4 * Real.pi * M) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 4) * ‖x‖ ^ (-(d : ℝ))
              = ((4 * Real.pi * M) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ))) *
                  Real.exp (-1 / 4) := by ring
          _ ≤ (4 * Real.pi * u) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖x‖ ^ 2 / (4 * (2 * u / 2))) :=
              mul_le_mul hpow_u hexp_u (Real.exp_pos _).le (by positivity)
      have hint_low : (4 * Real.pi * M) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 4) * ‖x‖ ^ (-(d : ℝ)) *
          ((stableSubMeasure (2 * s) 1).real (Ioc v (M * v))) ≤
          ∫ u in Ioc v (M * v),
            gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u := by
        have h1 := setIntegral_mono_on
          ((integrableOn_stableSubDensity (2 * s) 1).mono_set hsub_set |>.const_mul _)
          ((integrableOn_gaussian_mul_stableSubDensity_zero hs0 hs1 x).mono_set hsub_set)
          measurableSet_Ioc hg_low
        have hunion_m : (stableSubMeasure (2 * s) 1).real (Ioi v) =
            (stableSubMeasure (2 * s) 1).real (Ioc v (M * v)) +
              (stableSubMeasure (2 * s) 1).real (Ioi (M * v)) := by
          rw [← measureReal_union (Ioc_disjoint_Ioi_same (a := v) (b := M * v)) measurableSet_Ioi,
            Ioc_union_Ioi_eq_Ioi hMv]
        rw [integral_const_mul, setIntegral_stableSubDensity_Ioc_eq_sub hs0 hs1 hMv, hunion_m] at h1
        simpa [add_sub_cancel_right] using h1
      have hv_pow : ‖x‖ ^ (-(d : ℝ)) * v ^ (-s) = ‖x‖ ^ (-(d : ℝ) - 2 * s) := by
        dsimp only [v]
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
        congr 1; push_cast; ring
      have h1x : (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) ≤ ‖x‖ ^ (-(d : ℝ) - 2 * s) :=
        Real.rpow_le_rpow_of_nonpos hxpos (by linarith) (by linarith)
      calc c_s * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s)
            ≤ c_far * ‖x‖ ^ (-(d : ℝ) - 2 * s) :=
              mul_le_mul (min_le_right _ _) h1x (by positivity) hc_far.le
          _ = (4 * Real.pi * M) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 4) * ‖x‖ ^ (-(d : ℝ)) *
                (c_lo * v ^ (-s)) := by
              dsimp only [c_far]; rw [← hv_pow]; ring
          _ ≤ (4 * Real.pi * M) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 4) * ‖x‖ ^ (-(d : ℝ)) *
                (stableSubMeasure (2 * s) 1).real (Ioc v (M * v)) :=
              mul_le_mul_of_nonneg_left (htail_lo v hv_ge) (by positivity)
          _ ≤ ∫ u in Ioc v (M * v),
                gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u := hint_low
          _ ≤ ∫ u in Ioi (0 : ℝ),
                gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u := hsub_int
  · -- Upper bound
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have h2x : (2 : ℝ) ^ (-(d : ℝ) - 2 * s) ≤ (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      calc fracHeatProfile d s x
            ≤ fracHeatProfile d s 0 := fracHeatProfile_le_onDiag hs0 hs1.le x
          _ = C_near * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) := by
              dsimp only [C_near]
              rw [mul_assoc, ← Real.rpow_add zero_lt_two]
              have hexp : (d : ℝ) + 2 * s + (-(d : ℝ) - 2 * s) = 0 := by ring
              rw [hexp, Real.rpow_zero, mul_one]
          _ ≤ C_s * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) :=
              mul_le_mul (le_max_left _ _) h2x (by positivity) (by positivity)
    · have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
      set v : ℝ := ‖x‖ ^ 2
      have hv1 : 1 < v := one_lt_pow₀ hx (by norm_num)
      have hv_pos : 0 < v := zero_lt_one.trans hv1
      rw [fracHeatProfile_eq_integral hs1, ← Ioc_union_Ioi_eq_Ioi hv_pos.le,
        setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := v)) measurableSet_Ioi
          ((integrableOn_gaussian_mul_stableSubDensity_zero hs0 hs1 x).mono_set
            Ioc_subset_Ioi_self)
          ((integrableOn_gaussian_mul_stableSubDensity_zero hs0 hs1 x).mono_set
            (Ioi_subset_Ioi hv_pos.le))]
      have hpiece1 : ∫ u in Ioc (0 : ℝ) v,
            gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u ≤
          (4 * Real.pi) ^ (-(d : ℝ) / 2) * (K₀ * ((s + 1) * C_hi)) * ‖x‖ ^ (-(d : ℝ) - 2 * s) := by
        have hg_up : ∀ u ∈ Ioc (0 : ℝ) v,
            gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u ≤
              ((4 * Real.pi) ^ (-(d : ℝ) / 2) * K₀ * v ^ (-(d : ℝ) / 2 - s - 1)) *
                (u ^ (s + 1) * stableSubDensity (2 * s) 1 u) := by
          intro u hu
          have hu0 : 0 < u := hu.1
          have huv : u ≤ v := hu.2
          set z : ℝ := v / u
          have hz1 : 1 ≤ z := (one_le_div hu0).mpr huv
          have hz_fac : z ^ ((d : ℝ) / 2 + s + 1) * Real.exp (-z / 4) ≤ K₀ := by
            have hzp : z ^ ((d : ℝ) / 2 + s + 1) ≤ (4 : ℝ) ^ m_fac * (z / 4) ^ m_fac := by
              calc z ^ ((d : ℝ) / 2 + s + 1) ≤ z ^ (m_fac : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hz1 (by dsimp [m_fac]; push_cast; linarith)
                _ = z ^ m_fac := Real.rpow_natCast z m_fac
                _ = (4 : ℝ) ^ m_fac * (z / 4) ^ m_fac := by
                    rw [← mul_pow]; congr 1; ring
            have hexp_z : (z / 4) ^ m_fac ≤ (m_fac.factorial : ℝ) * Real.exp (z / 4) :=
              (div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos m_fac))).mp
                (Real.pow_div_factorial_le_exp (z / 4) (by positivity) m_fac)
            have hez : Real.exp (-z / 4) = (Real.exp (z / 4))⁻¹ := by
              rw [neg_div, Real.exp_neg]
            rw [hez, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            calc z ^ ((d : ℝ) / 2 + s + 1)
                  ≤ (4 : ℝ) ^ m_fac * ((m_fac.factorial : ℝ) * Real.exp (z / 4)) :=
                    hzp.trans (mul_le_mul_of_nonneg_left hexp_z (by positivity))
              _ = K₀ * Real.exp (z / 4) := by dsimp [K₀]; ring
          have hg_eq : gaussianWholeSpaceKernel (2 * u) x 0 =
              (4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(d : ℝ) / 2 - s - 1) *
                (z ^ ((d : ℝ) / 2 + s + 1) * Real.exp (-z / 4)) * u ^ (s + 1) := by
            rw [gaussianWholeSpaceKernel_of_pos (mul_pos two_pos hu0), sub_zero,
              TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
            have h4 : 4 * Real.pi * (2 * u / 2) = (4 * Real.pi) * u := by ring
            have hexp_z : -‖x‖ ^ 2 / (4 * (2 * u / 2)) = -z / 4 := by
              dsimp only [z, v]; field_simp [hu0.ne']
            rw [h4, hexp_z, Real.mul_rpow (by positivity) hu0.le]
            have hz_decomp : z ^ ((d : ℝ) / 2 + s + 1) =
                v ^ ((d : ℝ) / 2 + s + 1) * (u ^ ((d : ℝ) / 2) * u ^ (s + 1))⁻¹ := by
              dsimp only [z]
              rw [Real.div_rpow hv_pos.le hu0.le, ← Real.rpow_add hu0, div_eq_mul_inv]
              congr 3; ring
            have hv_cancel : v ^ (-(d : ℝ) / 2 - s - 1) * v ^ ((d : ℝ) / 2 + s + 1) = 1 := by
              rw [← Real.rpow_add hv_pos]
              have hexp : -(d : ℝ) / 2 - s - 1 + ((d : ℝ) / 2 + s + 1) = 0 := by ring
              rw [hexp, Real.rpow_zero]
            have hu_cancel : (u ^ ((d : ℝ) / 2) * u ^ (s + 1))⁻¹ * u ^ (s + 1) =
                u ^ (-(d : ℝ) / 2) := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hu0 _).ne', mul_one,
                neg_div, Real.rpow_neg hu0.le]
            rw [hz_decomp]
            calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) * Real.exp (-z / 4)
                  = (4 * Real.pi) ^ (-(d : ℝ) / 2) *
                      (v ^ (-(d : ℝ) / 2 - s - 1) * v ^ ((d : ℝ) / 2 + s + 1)) *
                      ((u ^ ((d : ℝ) / 2) * u ^ (s + 1))⁻¹ * u ^ (s + 1)) * Real.exp (-z / 4) := by
                    rw [hv_cancel, hu_cancel, mul_one]
              _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(d : ℝ) / 2 - s - 1) *
                    (v ^ ((d : ℝ) / 2 + s + 1) * (u ^ ((d : ℝ) / 2) * u ^ (s + 1))⁻¹ *
                      Real.exp (-z / 4)) * u ^ (s + 1) := by ring
          calc gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u
                = ((4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(d : ℝ) / 2 - s - 1) *
                    (z ^ ((d : ℝ) / 2 + s + 1) * Real.exp (-z / 4))) *
                    (u ^ (s + 1) * stableSubDensity (2 * s) 1 u) := by rw [hg_eq]; ring
            _ ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * K₀ * v ^ (-(d : ℝ) / 2 - s - 1)) *
                  (u ^ (s + 1) * stableSubDensity (2 * s) 1 u) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (mul_nonneg (Real.rpow_nonneg hu0.le _) (stableSubDensity_nonneg (2 * s) 1 u))
                calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(d : ℝ) / 2 - s - 1) *
                        (z ^ ((d : ℝ) / 2 + s + 1) * Real.exp (-z / 4))
                      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(d : ℝ) / 2 - s - 1) * K₀ :=
                        mul_le_mul_of_nonneg_left hz_fac (by positivity)
                  _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * K₀ * v ^ (-(d : ℝ) / 2 - s - 1) := by ring
        have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (s + 1) * stableSubDensity (2 * s) 1 u)
            (Ioc 0 v) volume := by
          refine (((integrableOn_stableSubDensity (2 * s) 1).mono_set Ioc_subset_Ioi_self).const_mul
            (v ^ (s + 1))).mono'
            (((measurable_id.pow_const (s + 1)).mul
              (measurable_stableSubDensity (2 * s) 1)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
            (stableSubDensity_nonneg (2 * s) 1 u))]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hu.1.le hu.2 (by positivity))
            (stableSubDensity_nonneg (2 * s) 1 u)
        have h1 := setIntegral_mono_on
          ((integrableOn_gaussian_mul_stableSubDensity_zero hs0 hs1 x).mono_set
            Ioc_subset_Ioi_self)
          (hint_u.const_mul _) measurableSet_Ioc hg_up
        rw [integral_const_mul] at h1
        have hv_x : v ^ (-(d : ℝ) / 2 - s - 1) * v = ‖x‖ ^ (-(d : ℝ) - 2 * s) := by
          have hv1' : v ^ (-(d : ℝ) / 2 - s - 1) * v = v ^ (-(d : ℝ) / 2 - s) := by
            rw [← Real.rpow_add_one hv_pos.ne']; congr 1; ring
          rw [hv1']
          dsimp only [v]
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
          congr 1; push_cast; ring
        have h_ioc_bd := setIntegral_rpow_mul_stableSubDensity_Ioc_le hs0 hs1 hC_hi hv_pos htail_hi
        have h_pref_nn : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * K₀ * v ^ (-(d : ℝ) / 2 - s - 1) := by
          have h1' : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
          have h2' : 0 ≤ v ^ (-(d : ℝ) / 2 - s - 1) := Real.rpow_nonneg hv_pos.le _
          exact mul_nonneg (mul_nonneg h1' hK₀.le) h2'
        calc ∫ u in Ioc (0 : ℝ) v,
              gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u
              ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * K₀ * v ^ (-(d : ℝ) / 2 - s - 1)) *
                  ∫ u in Ioc (0 : ℝ) v, u ^ (s + 1) * stableSubDensity (2 * s) 1 u := h1
          _ ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * K₀ * v ^ (-(d : ℝ) / 2 - s - 1)) *
                ((s + 1) * C_hi * v) :=
              mul_le_mul_of_nonneg_left h_ioc_bd h_pref_nn
          _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (K₀ * ((s + 1) * C_hi)) *
                (v ^ (-(d : ℝ) / 2 - s - 1) * v) := by ring
          _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (K₀ * ((s + 1) * C_hi)) *
                ‖x‖ ^ (-(d : ℝ) - 2 * s) := by rw [hv_x]
      have hpiece2 : ∫ u in Ioi v,
            gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u ≤
          (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_hi * ‖x‖ ^ (-(d : ℝ) - 2 * s) := by
        have hg_hi : ∀ u ∈ Ioi v,
            gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u ≤
              ((4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ))) *
                stableSubDensity (2 * s) 1 u := by
          intro u hu
          have hu0 : 0 < u := lt_trans hv_pos hu
          refine mul_le_mul_of_nonneg_right ?_ (stableSubDensity_nonneg (2 * s) 1 u)
          rw [gaussianWholeSpaceKernel_of_pos (mul_pos two_pos hu0), sub_zero,
            TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
          have h4 : 4 * Real.pi * (2 * u / 2) = 4 * Real.pi * u := by ring
          rw [h4, Real.mul_rpow (by positivity) hu0.le]
          have hu_le : u ^ (-(d : ℝ) / 2) ≤ ‖x‖ ^ (-(d : ℝ)) := by
            have hxv : v ^ (-(d : ℝ) / 2) = ‖x‖ ^ (-(d : ℝ)) := by
              dsimp only [v]
              rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
              congr 1; push_cast; ring
            rw [← hxv]
            exact Real.rpow_le_rpow_of_nonpos hv_pos (le_of_lt hu)
              (by linarith [Nat.cast_nonneg (α := ℝ) d])
          calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) *
                  Real.exp (-‖x‖ ^ 2 / (4 * (2 * u / 2)))
                ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ)) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hu_le (by positivity))
                    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
                    (Real.exp_pos _).le (by positivity)
            _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ)) := mul_one _
        have h2 := setIntegral_mono_on
          ((integrableOn_gaussian_mul_stableSubDensity_zero hs0 hs1 x).mono_set
            (Ioi_subset_Ioi hv_pos.le))
          (((integrableOn_stableSubDensity (2 * s) 1).mono_set
            (Ioi_subset_Ioi hv_pos.le)).const_mul _)
          measurableSet_Ioi hg_hi
        rw [integral_const_mul, setIntegral_stableSubDensity_Ioi_eq_measureReal hs0 hs1 v] at h2
        have hv_x : ‖x‖ ^ (-(d : ℝ)) * v ^ (-s) = ‖x‖ ^ (-(d : ℝ) - 2 * s) := by
          dsimp only [v]
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
          congr 1; push_cast; ring
        calc ∫ u in Ioi v, gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u
              ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ))) *
                  (stableSubMeasure (2 * s) 1).real (Ioi v) := h2
          _ ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ))) * (C_hi * v ^ (-s)) :=
              mul_le_mul_of_nonneg_left (htail_hi v hv_pos) (by positivity)
          _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_hi * (‖x‖ ^ (-(d : ℝ)) * v ^ (-s)) := by ring
          _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_hi * ‖x‖ ^ (-(d : ℝ) - 2 * s) := by rw [hv_x]
      have hx_1x : ‖x‖ ^ (-(d : ℝ) - 2 * s) ≤
          (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) := by
        have h1 : ((2 : ℝ) ^ ((d : ℝ) + 2 * s))⁻¹ * ‖x‖ ^ (-(d : ℝ) - 2 * s) ≤
            (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) := by
          have h2 : (2 * ‖x‖) ^ (-(d : ℝ) - 2 * s) ≤ (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          have h2pow : (2 * ‖x‖) ^ (-(d : ℝ) - 2 * s) =
              ((2 : ℝ) ^ ((d : ℝ) + 2 * s))⁻¹ * ‖x‖ ^ (-(d : ℝ) - 2 * s) := by
            rw [Real.mul_rpow zero_le_two hxpos.le,
              show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
              Real.rpow_neg zero_le_two]
          rwa [h2pow] at h2
        calc ‖x‖ ^ (-(d : ℝ) - 2 * s)
              = (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
                  (((2 : ℝ) ^ ((d : ℝ) + 2 * s))⁻¹ * ‖x‖ ^ (-(d : ℝ) - 2 * s)) := by
                rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne', one_mul]
          _ ≤ (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (∫ u in Ioc (0 : ℝ) v,
              gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u) +
            ∫ u in Ioi v,
              gaussianWholeSpaceKernel (2 * u) x 0 * stableSubDensity (2 * s) 1 u
            ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (K₀ * ((s + 1) * C_hi)) +
                (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_hi) * ‖x‖ ^ (-(d : ℝ) - 2 * s) := by
              linarith
          _ ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (K₀ * ((s + 1) * C_hi)) +
                (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_hi) *
                ((2 : ℝ) ^ ((d : ℝ) + 2 * s) * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s)) :=
              mul_le_mul_of_nonneg_left hx_1x (by positivity)
          _ = C_far * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) := by dsimp only [C_far]; ring
          _ ≤ C_s * (1 + ‖x‖) ^ (-(d : ℝ) - 2 * s) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Two-sided polynomial bounds for the self-similar fractional heat kernel**: for $d \ge 1$ and
$0 < s < 1$, there exist $0 < c_s \le C_s$ such that for all $t > 0$ and $x \in \mathbb{R}^d$,
$$c_s\,t^{-d/(2s)}\bigl(1 + t^{-1/(2s)}\|x\|\bigr)^{-d - 2s} \le p_{s, t}(x)
\le C_s\,t^{-d/(2s)}\bigl(1 + t^{-1/(2s)}\|x\|\bigr)^{-d - 2s}.$$ -/
theorem exists_fracHeatKernel_bounds {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c_s > 0, ∃ C_s > 0, ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      c_s * (t ^ (-(d : ℝ) / (2 * s)) *
          (1 + t ^ (-(1 : ℝ) / (2 * s)) * ‖x‖) ^ (-(d : ℝ) - 2 * s)) ≤
        fracHeatKernel d s t x ∧
      fracHeatKernel d s t x ≤
        C_s * (t ^ (-(d : ℝ) / (2 * s)) *
          (1 + t ^ (-(1 : ℝ) / (2 * s)) * ‖x‖) ^ (-(d : ℝ) - 2 * s)) := by
  obtain ⟨c_s, hc_s, C_s, hC_s, hprof⟩ := exists_fracHeatProfile_bounds hd hs0 hs1
  refine ⟨c_s, hc_s, C_s, hC_s, fun t ht x ↦ ?_⟩
  rw [fracHeatKernel_of_pos s ht]
  have hnorm : ‖t ^ (-(1 : ℝ) / (2 * s)) • x‖ = t ^ (-(1 : ℝ) / (2 * s)) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  obtain ⟨hlo, hhi⟩ := hprof (t ^ (-(1 : ℝ) / (2 * s)) • x)
  rw [hnorm] at hlo hhi
  refine ⟨?_, ?_⟩
  · calc c_s * (t ^ (-(d : ℝ) / (2 * s)) *
            (1 + t ^ (-(1 : ℝ) / (2 * s)) * ‖x‖) ^ (-(d : ℝ) - 2 * s))
          = t ^ (-(d : ℝ) / (2 * s)) *
              (c_s * (1 + t ^ (-(1 : ℝ) / (2 * s)) * ‖x‖) ^ (-(d : ℝ) - 2 * s)) := by ring
      _ ≤ t ^ (-(d : ℝ) / (2 * s)) *
            fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • x) :=
          mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg ht.le _)
  · calc t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • x)
          ≤ t ^ (-(d : ℝ) / (2 * s)) *
              (C_s * (1 + t ^ (-(1 : ℝ) / (2 * s)) * ‖x‖) ^ (-(d : ℝ) - 2 * s)) :=
            mul_le_mul_of_nonneg_left hhi (Real.rpow_nonneg ht.le _)
      _ = C_s * (t ^ (-(d : ℝ) / (2 * s)) *
            (1 + t ^ (-(1 : ℝ) / (2 * s)) * ‖x‖) ^ (-(d : ℝ) - 2 * s)) := by ring

/-! ### $L^p(\mathbb{R}^d)$ Regularity and Parabolic $L^p$ Scaling Laws -/

/-- For every $d \ge 1$, $0 < s < 1$, and $1 \le p \le \infty$, the fractional heat profile
`PDE.fracHeatProfile d s` belongs to $L^p(\mathbb{R}^d)$. -/
theorem memLp_fracHeatProfile {d : ℕ} (_hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (fracHeatProfile d s) p volume := by
  have hm : AEStronglyMeasurable (fracHeatProfile d s) volume :=
    (continuous_fracHeatProfile hs0 hs1.le).aestronglyMeasurable
  set c : ℝ := fracHeatProfile d s 0
  have hc : 0 < c := fracHeatProfile_pos hs0 hs1.le 0
  have hbound : ∀ x : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s x‖ ≤ c := fun x ↦ by
    rw [Real.norm_of_nonneg (fracHeatProfile_nonneg d s x)]
    exact fracHeatProfile_le_onDiag hs0 hs1.le x
  by_cases hpt : p = ∞
  · subst p
    exact memLp_top_of_bound hm c (.of_forall hbound)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp
    have hpow (x : EuclideanSpace ℝ (Fin d)) :
        ‖fracHeatProfile d s x‖ₑ ^ p.toReal ≤
          ENNReal.ofReal (c ^ (p.toReal - 1)) * ENNReal.ofReal (fracHeatProfile d s x) := by
      have hnn := fracHeatProfile_nonneg d s x
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases hnn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · calc fracHeatProfile d s x ^ p.toReal
              = fracHeatProfile d s x ^ (p.toReal - 1) * fracHeatProfile d s x := by
                rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
          _ ≤ c ^ (p.toReal - 1) * fracHeatProfile d s x :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hnn (fracHeatProfile_le_onDiag hs0 hs1.le x) (by linarith)) hnn
    have hint : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s x‖ₑ ^ p.toReal ≤
        ENNReal.ofReal (c ^ (p.toReal - 1)) := by
      calc (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s x‖ₑ ^ p.toReal)
            ≤ ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ENNReal.ofReal (c ^ (p.toReal - 1)) * ENNReal.ofReal (fracHeatProfile d s x) :=
              lintegral_mono hpow
        _ = ENNReal.ofReal (c ^ (p.toReal - 1)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                ← ofReal_integral_eq_lintegral_ofReal (integrable_fracHeatProfile hs0 hs1.le)
                  (.of_forall (fracHeatProfile_nonneg d s)),
                integral_fracHeatProfile_eq_one hs0 hs1.le, ENNReal.ofReal_one, mul_one]
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hint.trans_lt ENNReal.ofReal_lt_top).ne

/-- Exact finite-exponent $L^p$ scaling law ($1 \le p < \infty$) for `PDE.fracHeatKernel`:
$$\|p_{s, t}\|_{L^p(\mathbb{R}^d)} = t^{-(d / (2s))(1 - 1/p)} \|P_s\|_{L^p(\mathbb{R}^d)}.$$ -/
theorem eLpNorm_fracHeatKernel_eq {d : ℕ} (_hd : 1 ≤ d) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) :
    eLpNorm (fracHeatKernel d s t) p volume =
      ENNReal.ofReal (t ^ (-(d : ℝ) / (2 * s) * (1 - p.toReal⁻¹))) *
        eLpNorm (fracHeatProfile d s) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hm_prof : AEStronglyMeasurable (fracHeatProfile d s) volume :=
    (continuous_fracHeatProfile hs0 hs1.le).aestronglyMeasurable
  set a : ℝ := t ^ (-(d : ℝ) / (2 * s))
  set c : ℝ := t ^ (-(1 : ℝ) / (2 * s))
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hfn : fracHeatKernel d s t = a • fun x : EuclideanSpace ℝ (Fin d) ↦
      fracHeatProfile d s (c • x) := by
    ext x; rw [Pi.smul_apply, smul_eq_mul, fracHeatKernel_of_pos s ht]
  rw [hfn, eLpNorm_const_smul, Real.eNorm_eq_ofReal ha.le]
  have hm_dil : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      fracHeatProfile d s (c • x)) volume :=
    (continuous_fracHeatProfile hs0 hs1.le).comp (continuous_const_smul c) |>.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm_dil,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm_prof]
  have hlint_dil : (∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖fracHeatProfile d s (c • x)‖ₑ ^ p.toReal) =
      ENNReal.ofReal (t ^ ((d : ℝ) / (2 * s))) *
        ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s y‖ₑ ^ p.toReal := by
    have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hc.ne'
    have hmeas_g : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖fracHeatProfile d s y‖ₑ ^ p.toReal) :=
      ((continuous_fracHeatProfile hs0 hs1.le).measurable.eNorm).pow_const p.toReal
    have heq : (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s (c • x)‖ₑ ^ p.toReal) =
        ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s y‖ₑ ^ p.toReal
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).map (c • ·)) :=
      (lintegral_map hmeas_g (measurable_const_smul c)).symm
    rw [heq, hmap, lintegral_smul_measure, finrank_euclideanSpace_fin,
      abs_inv, abs_pow, abs_of_nonneg hc.le, ← Real.rpow_natCast c d, ← Real.rpow_neg hc.le]
    congr 2
    dsimp only [c]
    rw [← Real.rpow_mul ht.le]
    congr 1; ring
  have hrpow_ofReal : ENNReal.ofReal (t ^ ((d : ℝ) / (2 * s))) ^ p.toReal⁻¹ =
      ENNReal.ofReal ((t ^ ((d : ℝ) / (2 * s))) ^ p.toReal⁻¹) :=
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht ((d : ℝ) / (2 * s)))
  rw [hlint_dil, one_div, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hpr.le),
    hrpow_ofReal, ← Real.rpow_mul ht.le, ← mul_assoc, ← ENNReal.ofReal_mul ha.le]
  congr 1
  dsimp only [a]
  rw [← Real.rpow_add ht]
  congr 2; ring

/-- Exact $L^\infty$ scaling law for `PDE.fracHeatKernel`:
$$\|p_{s, t}\|_{L^\infty(\mathbb{R}^d)} = t^{-d / (2s)} \|P_s\|_{L^\infty(\mathbb{R}^d)}.$$ -/
theorem eLpNorm_fracHeatKernel_top_eq {d : ℕ} (_hd : 1 ≤ d) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) :
    eLpNorm (fracHeatKernel d s t) ∞ volume =
      ENNReal.ofReal (t ^ (-(d : ℝ) / (2 * s))) *
        eLpNorm (fracHeatProfile d s) ∞ volume := by
  have hm_prof : AEStronglyMeasurable (fracHeatProfile d s) volume :=
    (continuous_fracHeatProfile hs0 hs1.le).aestronglyMeasurable
  set a : ℝ := t ^ (-(d : ℝ) / (2 * s))
  set c : ℝ := t ^ (-(1 : ℝ) / (2 * s))
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hfn : fracHeatKernel d s t = a • fun x : EuclideanSpace ℝ (Fin d) ↦
      fracHeatProfile d s (c • x) := by
    ext x; rw [Pi.smul_apply, smul_eq_mul, fracHeatKernel_of_pos s ht]
  rw [hfn, eLpNorm_const_smul, Real.eNorm_eq_ofReal ha.le]
  have hm_dil : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      fracHeatProfile d s (c • x)) volume :=
    (continuous_fracHeatProfile hs0 hs1.le).comp (continuous_const_smul c) |>.aestronglyMeasurable
  rw [eLpNorm_exponent_top hm_dil, eLpNorm_exponent_top hm_prof,
    eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
  congr 1
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
    (Homeomorph.smul (Units.mk0 c hc.ne')).measurableEmbedding
  have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hc.ne'
  have hne_zero : ENNReal.ofReal |(c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hc.ne'))
  have hess := hemb.essSup_map_measure (μ := volume)
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖fracHeatProfile d s y‖ₑ)
  rw [hmap, essSup_ennreal_smul_measure hne_zero] at hess
  exact hess.symm

/-- For every $d \ge 1$, $0 < s < 1$, $t > 0$, and $1 \le p \le \infty$, the self-similar
fractional heat kernel `PDE.fracHeatKernel d s t` belongs to $L^p(\mathbb{R}^d)$. -/
theorem memLp_fracHeatKernel {d : ℕ} (hd : 1 ≤ d) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (fracHeatKernel d s t) p volume := by
  have hprof := (memLp_fracHeatProfile hd hs0 hs1 hp).eLpNorm_lt_top
  by_cases hpt : p = ∞
  · subst p
    rw [memLp_iff, eLpNorm_fracHeatKernel_top_eq hd hs0 hs1 ht]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprof
  · rw [memLp_iff, eLpNorm_fracHeatKernel_eq hd hs0 hs1 ht hp hpt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprof

end PDE
