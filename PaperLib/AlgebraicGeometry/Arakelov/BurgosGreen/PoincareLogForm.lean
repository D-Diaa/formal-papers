module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.InvLog
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Punctured-Disc Poincaré Metric Forms and Pre-Log-Log Local Integrability

This module develops the radial and polar real-analytic calculus underlying logarithmic and
pre-log-log differential forms on a punctured complex coordinate disc
$\Delta^*(r_0) = \{z \in \mathbb{C} : 0 < |z| \le r_0\}$, following §§7.1–7.2 of Burgos Gil,
Kramer, and Kühn (2007) and §1 of Mumford (1977).

In polar coordinates $z = r e^{i\theta}$ with $r \in (0, 1)$, the hyperbolic metric
$ds_{\mathrm{Poin}}^2 = |dz|^2 / (|z|^2 (\log |z|^2)^2)$ induces the radial arc-length factor
$\rho_{\mathrm{Poin}}(r) = (2 r \log(1/r))^{-1}$, the normalized Kähler $(1,1)$ planar density
$\kappa_{\mathrm{Poin}}(r) = (4\pi r^2 (\log(1/r))^2)^{-1}$, and the angularly integrated radial
density $w_{\mathrm{Poin}}(r) = 2\pi r \kappa_{\mathrm{Poin}}(r) = (2 r (\log(1/r))^2)^{-1}$.

## Main definitions and results

* **Canonical cusp radii and envelopes**: `cuspRadiusTwoPi`, `iteratedExpRadius`, `unitLogRadius`,
  `tendsto_log_log_one_div_nhdsGT_zero`, sharp bound $(\log u)^M / u \le (M / e)^M$
  (`pow_log_div_le_pow_div_exp`), and $\lim_{r \to 0^+} (\log\log(1/r))^M / \log(1/r) = 0$.
* **Poincaré metric densities and potential calculus**: `poincareLengthFactor`,
  `poincareRadialAreaIntegrand`, `poincarePlanarDensity`, `poincareLogLogPotential`, `radialFlux`,
  `radialLaplacian`, exact derivatives (`hasDerivAt_negLogLogInv`, `hasDerivAt_invLogInv`),
  radial Laplacian (`radialLaplacian_negLogLogInv`), Stokes flux vanishing, and geodesic divergence.
* **Improper FTC and Poincaré cusp area**: `integrableOn_Ioc_zero_of_hasDerivAt`,
  `integral_Ioc_zero_of_hasDerivAt`, `not_integrableOn_Ioc_zero_of_tendsto_atTop`, and cusp areas
  `setIntegral_inv_r_mul_sq_log` and `setIntegral_poincareRadialAreaIntegrand`.
* **Pre-log-log local $L^1$ integrability (BKK Prop. 7.6(1))**: `preLogLogAntideriv`,
  `integrableOn_of_hasPreLogLogOneOneRadialBound`, `integrableOn_of_hasPreLogLogOneZeroPolarBound`,
  and polar wedge-product closure (`hasPreLogLogOneOneRadialBound_polarWedge`).
* **Concrete non-vacuity witnesses and sharpness counterexamples**:
  Witnesses at $r_0 = e^{-e}$, $r_0 = e^{-2\pi}$, twisted pre-log-log Kähler density
  $(1 + \log\log(1/r)) / (r (\log(1/r))^2)$, and the complete real-exponent characterization
  `integrableOn_logPowerRadialIntegrand_iff` proving $(r (\log(1/r))^\alpha)^{-1}$ is integrable on
  $(0, r_0]$ iff $\alpha > 1$.

## References

* J. I. Burgos Gil, J. Kramer, and U. Kühn, *Cohomological arithmetic Chow rings*,
  J. Inst. Math. Jussieu **6** (2007), no. 1, 1–172, §§7.1–7.2.
* D. Mumford, *Hirzebruch's proportionality theorem in the non-compact case*,
  Invent. Math. **42** (1977), 239–272, §1.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.BurgosGreen.PoincareLogForm

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Section 1: Canonical Cusp Radii and Iterated-Logarithmic Regimes -/

/-- Modular cusp radius $r_0 = e^{-2\pi}$ ($\mathrm{Im}(\tau) = 1$ under $q = e^{2\pi i\tau}$). -/
noncomputable def cuspRadiusTwoPi : ℝ := Real.exp (-2 * Real.pi)

/-- Pre-log-log normalization radius $r_0 = e^{-e}$, below which $\log\log(1/r) \ge 1$. -/
noncomputable def iteratedExpRadius : ℝ := Real.exp (-Real.exp 1)

/-- Unit-logarithm radius $r_0 = e^{-1}$, where $\log(1/r) \ge 1$ and $\log\log(1/r) \ge 0$. -/
noncomputable def unitLogRadius : ℝ := Real.exp (-1)

/-- Algebraic rewrite $\log(1/r) = -\log r$ holding for all real arguments. -/
@[scoped simp]
theorem log_one_div (r : ℝ) : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]

/-- Exact evaluation $\log(1 / e^{-2\pi}) = 2\pi$ at the modular cusp radius. -/
@[scoped simp]
theorem log_one_div_cuspRadiusTwoPi : Real.log (1 / cuspRadiusTwoPi) = 2 * Real.pi := by
  unfold cuspRadiusTwoPi
  rw [log_one_div, Real.log_exp]
  ring

/-- Exact evaluation $\log(1 / e^{-e}) = e$ at the iterated-exponential radius. -/
@[scoped simp]
theorem log_one_div_iteratedExpRadius : Real.log (1 / iteratedExpRadius) = Real.exp 1 := by
  unfold iteratedExpRadius
  rw [log_one_div, Real.log_exp, neg_neg]

/-- Exact evaluation $\log(\log(1 / e^{-e})) = 1$ at the iterated-exponential radius. -/
@[scoped simp]
theorem log_log_one_div_iteratedExpRadius : Real.log (Real.log (1 / iteratedExpRadius)) = 1 := by
  rw [log_one_div_iteratedExpRadius, Real.log_exp]

/-- Exact evaluation $\log(1 / e^{-1}) = 1$ at the unit-logarithm radius. -/
@[scoped simp]
theorem log_one_div_unitLogRadius : Real.log (1 / unitLogRadius) = 1 := by
  unfold unitLogRadius
  rw [log_one_div, Real.log_exp, neg_neg]

/-- Exact evaluation $\log(\log(1 / e^{-1})) = 0$ at the unit-logarithm radius. -/
@[scoped simp]
theorem log_log_one_div_unitLogRadius : Real.log (Real.log (1 / unitLogRadius)) = 0 := by
  rw [log_one_div_unitLogRadius, Real.log_one]

/-- Strict positivity $0 < e^{-2\pi}$. -/
theorem cuspRadiusTwoPi_pos : 0 < cuspRadiusTwoPi := Real.exp_pos _

/-- Strict positivity $0 < e^{-e}$. -/
theorem iteratedExpRadius_pos : 0 < iteratedExpRadius := Real.exp_pos _

/-- Strict positivity $0 < e^{-1}$. -/
theorem unitLogRadius_pos : 0 < unitLogRadius := Real.exp_pos _

/-- Strict inclusion $e^{-2\pi} < e^{-e}$ between the modular and iterated-exponential radii. -/
theorem cuspRadiusTwoPi_lt_iteratedExpRadius : cuspRadiusTwoPi < iteratedExpRadius := by
  unfold cuspRadiusTwoPi iteratedExpRadius
  have he3 := Real.exp_one_lt_three
  have hpi2 := Real.two_le_pi
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Strict inclusion $e^{-e} < e^{-1}$ between the iterated-exponential and unit-log radii. -/
theorem iteratedExpRadius_lt_unitLogRadius : iteratedExpRadius < unitLogRadius := by
  unfold iteratedExpRadius unitLogRadius
  have he2 := Real.exp_one_gt_two
  exact Real.exp_lt_exp.mpr (by linarith)

/-- The unit-logarithm radius satisfies $e^{-1} < 1$. -/
theorem unitLogRadius_lt_one : unitLogRadius < 1 := by
  unfold unitLogRadius
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- The iterated-exponential radius satisfies $e^{-e} < 1$. -/
theorem iteratedExpRadius_lt_one : iteratedExpRadius < 1 :=
  iteratedExpRadius_lt_unitLogRadius.trans unitLogRadius_lt_one

/-- The modular cusp radius satisfies $e^{-2\pi} < 1$. -/
theorem cuspRadiusTwoPi_lt_one : cuspRadiusTwoPi < 1 :=
  cuspRadiusTwoPi_lt_iteratedExpRadius.trans iteratedExpRadius_lt_one

/-- On $(0, 1)$, $\log(1/r)$ is strictly positive. -/
theorem log_one_div_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < Real.log (1 / r) := by
  rw [log_one_div, neg_pos]
  exact Real.log_neg hr0 hr1

private lemma log_one_div_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Real.log (1 / r) ≠ 0 :=
  (log_one_div_pos hr0 hr1).ne'

private lemma continuousAt_log_one_div {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (fun x : ℝ => Real.log (1 / x)) r :=
  ((Real.continuousAt_log hr).neg).congr (Eventually.of_forall fun x => (log_one_div x).symm)

private lemma continuousAt_log_log_one_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousAt (fun x : ℝ => Real.log (Real.log (1 / x))) r :=
  (continuousAt_log_one_div hr0.ne').log (log_one_div_ne_zero hr0 hr1)

/-- On $(0, e^{-1}]$, the radial logarithm satisfies $1 \le \log(1/r)$. -/
theorem one_le_log_one_div {r : ℝ} (hr0 : 0 < r) (hre : r ≤ unitLogRadius) :
    1 ≤ Real.log (1 / r) := by
  have hlog := Real.log_le_log hr0 hre
  unfold unitLogRadius at hlog
  rw [Real.log_exp] at hlog
  rw [log_one_div]
  linarith

/-- On $(0, e^{-1}]$, the iterated logarithm $\log(\log(1/r))$ is nonnegative. -/
theorem log_log_one_div_nonneg {r : ℝ} (hr0 : 0 < r) (hre : r ≤ unitLogRadius) :
    0 ≤ Real.log (Real.log (1 / r)) :=
  Real.log_nonneg (one_le_log_one_div hr0 hre)

/-- On $(0, e^{-e}]$, the radial logarithm satisfies $e \le \log(1/r)$. -/
theorem exp_one_le_log_one_div {r : ℝ} (hr0 : 0 < r) (hre : r ≤ iteratedExpRadius) :
    Real.exp 1 ≤ Real.log (1 / r) := by
  have hlog := Real.log_le_log hr0 hre
  unfold iteratedExpRadius at hlog
  rw [Real.log_exp] at hlog
  rw [log_one_div]
  linarith

/-- On $(0, e^{-e}]$, the iterated logarithm satisfies $1 \le \log(\log(1/r))$. -/
theorem one_le_log_log_one_div {r : ℝ} (hr0 : 0 < r) (hre : r ≤ iteratedExpRadius) :
    1 ≤ Real.log (Real.log (1 / r)) :=
  (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (exp_one_le_log_one_div hr0 hre))

/-- As $r \to 0^+$, the logarithmic coordinate $\log(1/r)$ diverges to $+\infty$. -/
theorem tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun r : ℝ => Real.log (1 / r)) (𝓝[>] 0) atTop := by
  refine (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun r => ?_
  dsimp only [Function.comp_apply]
  rw [one_div]

/-- As $r \to 0^+$, the iterated logarithm $\log(\log(1/r))$ diverges to $+\infty$. -/
theorem tendsto_log_log_one_div_nhdsGT_zero :
    Tendsto (fun r : ℝ => Real.log (Real.log (1 / r))) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_one_div_nhdsGT_zero

/-- Tangent bound $\log z \le z / e$ for every $z > 0$, with equality at $z = e$. -/
theorem log_le_div_exp_one {z : ℝ} (hz : 0 < z) : Real.log z ≤ z / Real.exp 1 := by
  have hsub := Real.log_le_sub_one_of_pos (div_pos hz (Real.exp_pos 1))
  rw [Real.log_div hz.ne' (Real.exp_pos 1).ne', Real.log_exp] at hsub
  linarith

/-- Sharp global envelope for logarithmic powers: for every $M \ge 1$ and $u \ge 1$,
$(\log u)^M / u \le (M / e)^M$. -/
theorem pow_log_div_le_pow_div_exp {M : ℕ} (hM : 1 ≤ M) {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ^ M / u ≤ ((M : ℝ) / Real.exp 1) ^ M := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let z : ℝ := u ^ ((M : ℝ)⁻¹)
  have hbound : (M : ℝ)⁻¹ * Real.log u ≤ z / Real.exp 1 := by
    rw [← Real.log_rpow hu_pos ((M : ℝ)⁻¹)]
    exact log_le_div_exp_one (Real.rpow_pos_of_pos hu_pos _)
  have hlog_le : Real.log u ≤ (M : ℝ) / Real.exp 1 * z := by
    have hmul := mul_le_mul_of_nonneg_left hbound hM_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul
    calc
      Real.log u ≤ (M : ℝ) * (z / Real.exp 1) := hmul
      _ = (M : ℝ) / Real.exp 1 * z := by ring
  have hpow := pow_le_pow_left₀ (Real.log_nonneg hu) hlog_le M
  have hzM : z ^ M = u := by
    change (u ^ ((M : ℝ)⁻¹)) ^ M = u
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, inv_mul_cancel₀ hM_pos.ne', Real.rpow_one]
  rw [div_le_iff₀ hu_pos]
  calc
    Real.log u ^ M ≤ ((M : ℝ) / Real.exp 1) ^ M * z ^ M := by simpa only [mul_pow] using hpow
    _ = ((M : ℝ) / Real.exp 1) ^ M * u := by rw [hzM]

/-- Sub-linear decay of every natural power of the logarithm:
$\lim_{u \to +\infty} (\log u)^M / u = 0$. -/
theorem tendsto_pow_log_div_atTop_zero (M : ℕ) :
    Tendsto (fun u : ℝ => Real.log u ^ M / u) atTop (𝓝 0) := by
  cases M with
  | zero =>
    have hcongr : (fun u : ℝ => Real.log u ^ 0 / u) = fun u : ℝ => u⁻¹ := by
      funext u
      rw [pow_zero, one_div]
    rw [hcongr]
    exact tendsto_inv_atTop_zero
  | succ k =>
    let M' : ℕ := k + 1
    have h2M : 1 ≤ 2 * M' := by omega
    let C : ℝ := (((2 * M' : ℕ) : ℝ) / Real.exp 1) ^ M'
    have hC : 0 ≤ C := pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos 1).le) M'
    have hupper : ∀ᶠ u : ℝ in atTop, Real.log u ^ M' / u ≤ C * u ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := zero_lt_one.trans_le hu
      have hsq_bound := pow_log_div_le_pow_div_exp h2M hu
      have hrhs_nonneg : 0 ≤ C * u ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg hC (Real.rpow_nonneg hu_pos.le _)
      have hu_rpow : (u ^ (-(1 / 2 : ℝ))) ^ 2 = u⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
        norm_num
        rw [Real.rpow_neg_one]
      have hsq_le : (Real.log u ^ M' / u) ^ 2 ≤ (C * u ^ (-(1 / 2 : ℝ))) ^ 2 := by
        calc
          (Real.log u ^ M' / u) ^ 2 = (Real.log u ^ (2 * M') / u) * u⁻¹ := by
            rw [div_pow, ← pow_mul, mul_comm M' 2]
            ring
          _ ≤ (((2 * M' : ℕ) : ℝ) / Real.exp 1) ^ (2 * M') * u⁻¹ :=
            mul_le_mul_of_nonneg_right hsq_bound (inv_nonneg.mpr hu_pos.le)
          _ = C ^ 2 * (u ^ (-(1 / 2 : ℝ))) ^ 2 := by rw [hu_rpow, ← pow_mul, mul_comm M' 2]
          _ = (C * u ^ (-(1 / 2 : ℝ))) ^ 2 := by rw [mul_pow]
      exact le_of_sq_le_sq hsq_le hrhs_nonneg
    have hlower : ∀ᶠ u : ℝ in atTop, 0 ≤ Real.log u ^ M' / u := by
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with u hu
      exact div_nonneg (pow_nonneg (Real.log_nonneg hu) M') (zero_lt_one.trans_le hu).le
    have htend_rhs : Tendsto (fun u : ℝ => C * u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs hlower hupper

/-- Iterated-logarithmic ratios $(\log\log(1/r))^M / \log(1/r)$ vanish as $r \to 0^+$. -/
theorem tendsto_pow_log_log_div_log_nhdsGT_zero (M : ℕ) :
    Tendsto (fun r : ℝ => Real.log (Real.log (1 / r)) ^ M / Real.log (1 / r))
      (𝓝[>] 0) (𝓝 0) :=
  (tendsto_pow_log_div_atTop_zero M).comp tendsto_log_one_div_nhdsGT_zero

/-! ### Section 2: Punctured-Disc Poincaré Metric & Pre-Log-Log Potential Calculus -/

/-- Radial Poincaré arc-length factor $\rho_{\mathrm{Poin}}(r) = (2 r \log(1/r))^{-1}$ for
$ds_{\mathrm{Poin}}^2 = |dz|^2 / (|z|^2 (\log |z|^2)^2)$ on $\Delta^*$. -/
noncomputable def poincareLengthFactor (r : ℝ) : ℝ := (2 * r * Real.log (1 / r))⁻¹

/-- Normalized radial Kähler $(1,1)$-area integrand
$w_{\mathrm{Poin}}(r) = (2 r (\log(1/r))^2)^{-1}$ with respect to $dr$. -/
noncomputable def poincareRadialAreaIntegrand (r : ℝ) : ℝ :=
  1 / (2 * r * Real.log (1 / r) ^ 2)

/-- Planar Kähler $(1,1)$-density $\kappa_{\mathrm{Poin}}(r) = (4\pi r^2 (\log(1/r))^2)^{-1}$ with
respect to Euclidean area $dx \wedge dy = r\,dr \wedge d\theta$. -/
noncomputable def poincarePlanarDensity (r : ℝ) : ℝ :=
  1 / (4 * Real.pi * r ^ 2 * Real.log (1 / r) ^ 2)

/-- Unscaled iterated-logarithmic radial potential $-\log(\log(1/r))$ on $(0, 1)$. -/
noncomputable def negLogLogInv (r : ℝ) : ℝ := -Real.log (Real.log (1 / r))

/-- Inverse-logarithmic radial flux $(\log(1/r))^{-1}$ on $(0, 1)$. -/
noncomputable def invLogInv (r : ℝ) : ℝ := 1 / Real.log (1 / r)

/-- Pre-log-log Kähler potential $\varphi_{\mathrm{Poin}}(r) = -\log(2\log(1/r))$ generating the
punctured-disc Poincaré $(1,1)$-form (Burgos Gil–Kramer–Kühn 2007, §7.1). -/
noncomputable def poincareLogLogPotential (r : ℝ) : ℝ := -Real.log (2 * Real.log (1 / r))

/-- Radial gradient flux operator $\mathcal{F}_{\mathrm{rad}}(u)(r) = r u'(r)$. -/
noncomputable def radialFlux (u : ℝ → ℝ) (r : ℝ) : ℝ := r * deriv u r

/-- Radial planar Laplacian $\Delta_{\mathrm{rad}}(u)(r) = r^{-1} \frac{d}{dr}(r u'(r))$. -/
noncomputable def radialLaplacian (u : ℝ → ℝ) (r : ℝ) : ℝ := r⁻¹ * deriv (radialFlux u) r

/-- Polar Jacobian relation $2\pi r \cdot \kappa_{\mathrm{Poin}}(r) = w_{\mathrm{Poin}}(r)$. -/
@[scoped simp]
theorem two_pi_mul_r_mul_poincarePlanarDensity (r : ℝ) :
    2 * Real.pi * r * poincarePlanarDensity r = poincareRadialAreaIntegrand r := by
  unfold poincarePlanarDensity poincareRadialAreaIntegrand
  by_cases hr : r = 0
  · subst hr
    simp
  · have hpi : 2 * Real.pi * r ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hr
    calc
      2 * Real.pi * r * (1 / (4 * Real.pi * r ^ 2 * Real.log (1 / r) ^ 2))
          = (2 * Real.pi * r * 1) /
              ((2 * Real.pi * r) * (2 * r * Real.log (1 / r) ^ 2)) := by ring
      _ = 1 / (2 * r * Real.log (1 / r) ^ 2) :=
        mul_div_mul_left 1 (2 * r * Real.log (1 / r) ^ 2) hpi

/-- Quadratic relation $2 r \rho_{\mathrm{Poin}}(r)^2 = w_{\mathrm{Poin}}(r)$. -/
@[scoped simp]
theorem two_mul_r_mul_sq_poincareLengthFactor (r : ℝ) :
    2 * r * poincareLengthFactor r ^ 2 = poincareRadialAreaIntegrand r := by
  unfold poincareLengthFactor poincareRadialAreaIntegrand
  by_cases hr : r = 0
  · subst hr
    simp
  · calc
      2 * r * (2 * r * Real.log (1 / r))⁻¹ ^ 2
          = (2 * r * 1) / ((2 * r) * (2 * r * Real.log (1 / r) ^ 2)) := by ring
      _ = 1 / (2 * r * Real.log (1 / r) ^ 2) :=
        mul_div_mul_left 1 (2 * r * Real.log (1 / r) ^ 2) (mul_ne_zero two_ne_zero hr)

/-- Quadratic relation $\kappa_{\mathrm{Poin}}(r) = \pi^{-1} \rho_{\mathrm{Poin}}(r)^2$. -/
theorem poincarePlanarDensity_eq_inv_pi_mul_sq_length (r : ℝ) :
    poincarePlanarDensity r = Real.pi⁻¹ * poincareLengthFactor r ^ 2 := by
  unfold poincarePlanarDensity poincareLengthFactor
  ring

/-- Factorization $w_{\mathrm{Poin}}(r) = \frac{1}{2} \cdot \frac{1}{r (\log(1/r))^2}$. -/
theorem poincareRadialAreaIntegrand_eq_half_mul (r : ℝ) :
    poincareRadialAreaIntegrand r = (1 / 2 : ℝ) * (1 / (r * Real.log (1 / r) ^ 2)) := by
  unfold poincareRadialAreaIntegrand
  ring

/-- Strict positivity of `poincareLengthFactor` on $(0, 1)$. -/
theorem poincareLengthFactor_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < poincareLengthFactor r := by
  unfold poincareLengthFactor
  have hlog : 0 < Real.log (1 / r) := log_one_div_pos hr0 hr1
  positivity

/-- Strict positivity of `poincareRadialAreaIntegrand` on $(0, 1)$. -/
theorem poincareRadialAreaIntegrand_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < poincareRadialAreaIntegrand r := by
  unfold poincareRadialAreaIntegrand
  have hlog : 0 < Real.log (1 / r) := log_one_div_pos hr0 hr1
  positivity

/-- Strict positivity of `poincarePlanarDensity` on $(0, 1)$. -/
theorem poincarePlanarDensity_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < poincarePlanarDensity r := by
  unfold poincarePlanarDensity
  have hlog : 0 < Real.log (1 / r) := log_one_div_pos hr0 hr1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- On $(0, 1)$, `poincareLogLogPotential` differs from `negLogLogInv` by $-\log 2$. -/
theorem poincareLogLogPotential_eq_sub_log_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    poincareLogLogPotential r = negLogLogInv r - Real.log 2 := by
  unfold poincareLogLogPotential negLogLogInv
  rw [Real.log_mul two_ne_zero (log_one_div_ne_zero hr0 hr1)]
  ring

/-- Derivative of $x \mapsto \log(1/x)$ at any nonzero point: $\frac{d}{dr}\log(1/r) = -r^{-1}$. -/
theorem hasDerivAt_log_one_div {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log (1 / x)) (-r⁻¹) r :=
  ((Real.hasDerivAt_log hr).neg).congr_of_eventuallyEq (Eventually.of_forall log_one_div)

/-- Exact first-order radial derivative on $(0, 1)$:
$\frac{d}{dr}\bigl(-\log(\log(1/r))\bigr) = \frac{1}{r \log(1/r)}$. -/
theorem hasDerivAt_negLogLogInv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x : ℝ => -Real.log (Real.log (1 / x))) (1 / (r * Real.log (1 / r))) r := by
  have hlog_ne : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr0 hr1
  have hd := ((hasDerivAt_log_one_div hr0.ne').log hlog_ne).neg
  convert hd using 1
  field_simp [hr0.ne', hlog_ne]

/-- Pointwise `deriv` formula for `negLogLogInv` on $(0, 1)$. -/
theorem deriv_negLogLogInv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    deriv negLogLogInv r = 1 / (r * Real.log (1 / r)) :=
  (hasDerivAt_negLogLogInv hr0 hr1).deriv

/-- Exact first-order radial derivative of `poincareLogLogPotential`:
$\frac{d}{dr}\bigl(-\log(2\log(1/r))\bigr) = \frac{1}{r \log(1/r)} = 2 \rho_{\mathrm{Poin}}(r)$. -/
theorem hasDerivAt_poincareLogLogPotential {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt poincareLogLogPotential (1 / (r * Real.log (1 / r))) r := by
  have heq : poincareLogLogPotential =ᶠ[𝓝 r] fun x => negLogLogInv x - Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hr0 hr1] with x hx
    exact poincareLogLogPotential_eq_sub_log_two hx.1 hx.2
  have hneg : HasDerivAt negLogLogInv (1 / (r * Real.log (1 / r))) r :=
    hasDerivAt_negLogLogInv hr0 hr1
  exact (hneg.sub_const (Real.log 2)).congr_of_eventuallyEq heq

/-- Pointwise `deriv` formula for `poincareLogLogPotential` on $(0, 1)$. -/
theorem deriv_poincareLogLogPotential {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    deriv poincareLogLogPotential r = 1 / (r * Real.log (1 / r)) :=
  (hasDerivAt_poincareLogLogPotential hr0 hr1).deriv

/-- Exact radial derivative of the inverse-logarithm flux on $(0, 1)$:
$\frac{d}{dr}\bigl(\frac{1}{\log(1/r)}\bigr) = \frac{1}{r (\log(1/r))^2}$. -/
theorem hasDerivAt_invLogInv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x : ℝ => 1 / Real.log (1 / x)) (1 / (r * Real.log (1 / r) ^ 2)) r := by
  have hlog_ne : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr0 hr1
  have h_inv := (hasDerivAt_log_one_div hr0.ne').inv hlog_ne
  rw [show (fun x : ℝ => 1 / Real.log (1 / x)) = fun x : ℝ => (Real.log (1 / x))⁻¹ from
    funext fun _ => one_div _]
  convert h_inv using 1
  field_simp [hr0.ne', hlog_ne]

/-- Exact antiderivative $\frac{d}{dr}\bigl(\frac{1}{2\log(1/r)}\bigr) = w_{\mathrm{Poin}}(r)$. -/
theorem hasDerivAt_poincareRadialAreaAntideriv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x : ℝ => 1 / (2 * Real.log (1 / x))) (poincareRadialAreaIntegrand r) r := by
  rw [show (fun x : ℝ => 1 / (2 * Real.log (1 / x))) =
      fun x : ℝ => (1 / 2 : ℝ) * (1 / Real.log (1 / x)) from funext fun _ => by ring,
    poincareRadialAreaIntegrand_eq_half_mul]
  exact (hasDerivAt_invLogInv hr0 hr1).const_mul (1 / 2 : ℝ)

/-- Exact antiderivative $\frac{d}{dr}\bigl(-\frac{1}{2}\log\log(1/r)\bigr) =
\rho_{\mathrm{Poin}}(r)$. -/
theorem hasDerivAt_poincareLengthAntideriv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * Real.log (Real.log (1 / x)))
      (poincareLengthFactor r) r := by
  rw [show (fun x : ℝ => -(1 / 2 : ℝ) * Real.log (Real.log (1 / x))) =
      fun x : ℝ => (1 / 2 : ℝ) * -Real.log (Real.log (1 / x)) from funext fun _ => by ring]
  convert (hasDerivAt_negLogLogInv hr0 hr1).const_mul (1 / 2 : ℝ) using 1
  unfold poincareLengthFactor
  ring

/-- Radial gradient flux $r \frac{d}{dr}(-\log\log(1/r)) = (\log(1/r))^{-1}$ on $(0, 1)$. -/
theorem radialFlux_negLogLogInv_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    radialFlux negLogLogInv r = 1 / Real.log (1 / r) := by
  unfold radialFlux
  rw [deriv_negLogLogInv hr0 hr1]
  have hlog : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr0 hr1
  field_simp [hr0.ne', hlog]

/-- Radial gradient flux $r \frac{d}{dr}(-\log(2\log(1/r))) = (\log(1/r))^{-1}$ on $(0, 1)$. -/
theorem radialFlux_poincareLogLogPotential_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    radialFlux poincareLogLogPotential r = 1 / Real.log (1 / r) := by
  unfold radialFlux
  rw [deriv_poincareLogLogPotential hr0 hr1]
  have hlog : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr0 hr1
  field_simp [hr0.ne', hlog]

/-- Second-order radial Laplacian identity on $(0, 1)$:
$\frac{1}{r}\frac{d}{dr}\bigl(r \frac{d}{dr}(-\log\log(1/r))\bigr) = (r^2 (\log(1/r))^2)^{-1}$. -/
theorem radialLaplacian_negLogLogInv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r⁻¹ * deriv (fun x : ℝ => x * deriv (fun y : ℝ => -Real.log (Real.log (1 / y))) x) r =
      1 / (r ^ 2 * Real.log (1 / r) ^ 2) := by
  have heq : (fun x : ℝ => x * deriv (fun y : ℝ => -Real.log (Real.log (1 / y))) x) =ᶠ[𝓝 r]
      fun x : ℝ => 1 / Real.log (1 / x) := by
    filter_upwards [Ioo_mem_nhds hr0 hr1] with x hx
    exact radialFlux_negLogLogInv_eq hx.1 hx.2
  rw [((hasDerivAt_invLogInv hr0 hr1).congr_of_eventuallyEq heq).deriv]
  have hlog : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr0 hr1
  field_simp [hr0.ne', hlog]

/-- Second-order `radialLaplacian` formula for `poincareLogLogPotential` on $(0, 1)$. -/
theorem radialLaplacian_poincareLogLogPotential {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    radialLaplacian poincareLogLogPotential r = 1 / (r ^ 2 * Real.log (1 / r) ^ 2) := by
  unfold radialLaplacian
  have heq : radialFlux poincareLogLogPotential =ᶠ[𝓝 r] fun x : ℝ => 1 / Real.log (1 / x) := by
    filter_upwards [Ioo_mem_nhds hr0 hr1] with x hx
    exact radialFlux_poincareLogLogPotential_eq hx.1 hx.2
  rw [((hasDerivAt_invLogInv hr0 hr1).congr_of_eventuallyEq heq).deriv]
  have hlog : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr0 hr1
  field_simp [hr0.ne', hlog]

/-- Kähler potential identity $(4\pi)^{-1} \Delta_{\mathrm{rad}}(\varphi_{\mathrm{Poin}})(r) =
\kappa_{\mathrm{Poin}}(r)$ on $(0, 1)$. -/
theorem inv_four_pi_mul_radialLaplacian_poincareLogLogPotential {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    (4 * Real.pi)⁻¹ * radialLaplacian poincareLogLogPotential r = poincarePlanarDensity r := by
  rw [radialLaplacian_poincareLogLogPotential hr0 hr1]
  unfold poincarePlanarDensity
  ring

/-- Vanishing Stokes boundary flux $r \varphi_{\mathrm{Poin}}'(r) \to 0$ as $r \to 0^+$. -/
theorem tendsto_radialFlux_poincareLogLogPotential_nhdsGT_zero :
    Tendsto (radialFlux poincareLogLogPotential) (𝓝[>] 0) (𝓝 0) := by
  have heq : radialFlux poincareLogLogPotential =ᶠ[𝓝[>] 0] fun r : ℝ => (Real.log (1 / r))⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [radialFlux_poincareLogLogPotential_eq hr.1 hr.2, one_div]
  exact (tendsto_inv_atTop_zero.comp tendsto_log_one_div_nhdsGT_zero).congr' heq.symm

/-! ### Section 3: Reusable Improper Fundamental Theorem of Calculus Engine Near $0^+$ -/

/-- Excised-annulus FTC on $[\varepsilon, r_0] \subseteq (0, r_0]$. -/
theorem intervalIntegral_eq_sub_of_hasDerivAt_Ioc {F f : ℝ → ℝ} {ε r₀ : ℝ} (hε : 0 < ε)
    (hεr : ε ≤ r₀) (hderiv : ∀ r ∈ Ioc 0 r₀, HasDerivAt F (f r) r)
    (hcont : ContinuousOn f (Ioc 0 r₀)) : ∫ r in ε..r₀, f r = F r₀ - F ε := by
  have hsub : uIcc ε r₀ ⊆ Ioc 0 r₀ := by
    rw [uIcc_of_le hεr]
    exact fun _ hx => ⟨hε.trans_le hx.1, hx.2⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hderiv x (hsub hx)) (hcont.mono hsub).intervalIntegrable

/-- Improper integrability criterion on $(0, r_0]$ for continuous nonnegative derivatives. -/
theorem integrableOn_Ioc_zero_of_hasDerivAt {F f : ℝ → ℝ} {r₀ L : ℝ} (hr₀ : 0 < r₀)
    (hderiv : ∀ r ∈ Ioc 0 r₀, HasDerivAt F (f r) r) (hcont : ContinuousOn f (Ioc 0 r₀))
    (hnonneg : ∀ r ∈ Ioc 0 r₀, 0 ≤ f r) (htend : Tendsto F (𝓝[>] 0) (𝓝 L)) :
    IntegrableOn f (Ioc 0 r₀) := by
  let a : ℕ → ℝ := fun n => r₀ / ((n : ℝ) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => div_pos hr₀ (by positivity)
  have ha_le : ∀ n : ℕ, a n ≤ r₀ := fun n => by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact div_le_self hr₀.le (by linarith)
  have ha_tend_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_tend_gt : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tend_zero
      (Eventually.of_forall ha_pos)
  have hfi : ∀ n : ℕ, IntegrableOn f (Ioc (a n) r₀) := fun n =>
    (hcont.mono (show Icc (a n) r₀ ⊆ Ioc 0 r₀ from
      fun _ hx => ⟨(ha_pos n).trans_le hx.1, hx.2⟩)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hlim_seq : Tendsto (fun n : ℕ => F r₀ - F (a n)) atTop (𝓝 (F r₀ - L)) :=
    tendsto_const_nhds.sub (htend.comp ha_tend_gt)
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := F r₀ - L + 1)
    hfi ha_tend_zero ?_
  filter_upwards [hlim_seq.eventually (gt_mem_nhds (lt_add_one (F r₀ - L)))] with n hn
  have hnorm_eq : ∫ r in Ioc (a n) r₀, ‖f r‖ = ∫ r in a n..r₀, f r := by
    rw [intervalIntegral.integral_of_le (ha_le n)]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr =>
      Real.norm_of_nonneg (hnonneg r ⟨(ha_pos n).trans hr.1, hr.2⟩)
  rw [hnorm_eq, intervalIntegral_eq_sub_of_hasDerivAt_Ioc (ha_pos n) (ha_le n) hderiv hcont]
  exact hn.le

/-- Convergence $\int_\varepsilon^{r_0} f \to \int_{(0, r_0]} f$ as $\varepsilon \to 0^+$. -/
theorem tendsto_intervalIntegral_nhdsGT_zero_of_integrableOn {f : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hfi : IntegrableOn f (Ioc 0 r₀)) :
    Tendsto (fun ε : ℝ => ∫ r in ε..r₀, f r) (𝓝[>] 0) (𝓝 (∫ r in Ioc 0 r₀, f r)) := by
  have hcov : AECover (volume.restrict (Ioc 0 r₀)) (𝓝[>] 0) (fun ε : ℝ => Ioc ε r₀) :=
    aecover_Ioc_of_Ioc (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds
  refine (hcov.integral_tendsto_of_countably_generated hfi).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
  have hinter : Ioc ε r₀ ∩ Ioc 0 r₀ = Ioc ε r₀ :=
    inter_eq_left.mpr fun _ hx => ⟨hε.1.trans hx.1, hx.2⟩
  rw [intervalIntegral.integral_of_le hε.2.le, Measure.restrict_restrict measurableSet_Ioc, hinter]

/-- Improper FTC on $(0, r_0]$: $\int_{(0, r_0]} f(r)\,dr = F(r_0) - L$. -/
theorem integral_Ioc_zero_of_hasDerivAt {F f : ℝ → ℝ} {r₀ L : ℝ} (hr₀ : 0 < r₀)
    (hderiv : ∀ r ∈ Ioc 0 r₀, HasDerivAt F (f r) r) (hcont : ContinuousOn f (Ioc 0 r₀))
    (hnonneg : ∀ r ∈ Ioc 0 r₀, 0 ≤ f r) (htend : Tendsto F (𝓝[>] 0) (𝓝 L)) :
    ∫ r in Ioc 0 r₀, f r = F r₀ - L := by
  have hfi := integrableOn_Ioc_zero_of_hasDerivAt hr₀ hderiv hcont hnonneg htend
  have ht1 := tendsto_intervalIntegral_nhdsGT_zero_of_integrableOn hr₀ hfi
  have heq : (fun ε : ℝ => ∫ r in ε..r₀, f r) =ᶠ[𝓝[>] 0] fun ε : ℝ => F r₀ - F ε := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
    exact intervalIntegral_eq_sub_of_hasDerivAt_Ioc hε.1 hε.2.le hderiv hcont
  exact tendsto_nhds_unique (ht1.congr' heq) (tendsto_const_nhds.sub htend)

/-- Improper divergence criterion on $(0, r_0]$. -/
theorem not_integrableOn_Ioc_zero_of_tendsto_atTop {f : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdiv : Tendsto (fun ε : ℝ => ∫ r in ε..r₀, f r) (𝓝[>] 0) atTop) :
    ¬ IntegrableOn f (Ioc 0 r₀) := fun hfi =>
  not_tendsto_nhds_of_tendsto_atTop hdiv _
    (tendsto_intervalIntegral_nhdsGT_zero_of_integrableOn hr₀ hfi)

/-! ### Section 4: Exact Finite Poincaré Cusp Area & Geodesic Completeness Contrast -/

private lemma continuousOn_inv_r_mul_sq_log {r₀ : ℝ} (hr₀1 : r₀ < 1) :
    ContinuousOn (fun r : ℝ => 1 / (r * Real.log (1 / r) ^ 2)) (Ioc 0 r₀) := fun r hr => by
  have hlog : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr.1 (hr.2.trans_lt hr₀1)
  have h_den := continuousAt_id.mul ((continuousAt_log_one_div hr.1.ne').pow 2)
  exact (continuousAt_const.div h_den
    (mul_ne_zero hr.1.ne' (pow_ne_zero 2 hlog))).continuousWithinAt

/-- Excised-annulus integral $\int_\varepsilon^{r_0} (r (\log(1/r))^2)^{-1}\,dr =
(\log(1/r_0))^{-1} - (\log(1/\varepsilon))^{-1}$. -/
theorem intervalIntegral_inv_r_mul_sq_log {ε r₀ : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r₀) (hr₀1 : r₀ < 1) :
    ∫ r in ε..r₀, 1 / (r * Real.log (1 / r) ^ 2) =
      1 / Real.log (1 / r₀) - 1 / Real.log (1 / ε) :=
  intervalIntegral_eq_sub_of_hasDerivAt_Ioc (F := fun r => 1 / Real.log (1 / r)) hε hεr
    (fun _ hr => hasDerivAt_invLogInv hr.1 (hr.2.trans_lt hr₀1))
    (continuousOn_inv_r_mul_sq_log hr₀1)

private lemma tendsto_invLogInv_nhdsGT_zero :
    Tendsto (fun ε : ℝ => 1 / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_log_one_div_nhdsGT_zero).congr fun _ => (one_div _).symm

/-- Improper $\varepsilon \to 0^+$ limit of the excised-annulus Poincaré kernel integral. -/
theorem tendsto_intervalIntegral_inv_r_mul_sq_log {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    Tendsto (fun ε : ℝ => ∫ r in ε..r₀, 1 / (r * Real.log (1 / r) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / Real.log (1 / r₀))) := by
  have htend_sub : Tendsto (fun ε : ℝ => 1 / Real.log (1 / r₀) - 1 / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (1 / Real.log (1 / r₀))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_invLogInv_nhdsGT_zero
  refine htend_sub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀0] with ε hε
  exact (intervalIntegral_inv_r_mul_sq_log hε.1 hε.2.le hr₀1).symm

/-- Local Lebesgue integrability of $(r (\log(1/r))^2)^{-1}$ on $(0, r_0]$ for $r_0 \in (0, 1)$. -/
theorem integrableOn_inv_r_mul_sq_log {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    IntegrableOn (fun r : ℝ => 1 / (r * Real.log (1 / r) ^ 2)) (Ioc 0 r₀) := by
  refine integrableOn_Ioc_zero_of_hasDerivAt hr₀0
    (fun _ hr => hasDerivAt_invLogInv hr.1 (hr.2.trans_lt hr₀1))
    (continuousOn_inv_r_mul_sq_log hr₀1) (fun r hr => ?_) tendsto_invLogInv_nhdsGT_zero
  have hlog : 0 < Real.log (1 / r) := log_one_div_pos hr.1 (hr.2.trans_lt hr₀1)
  have hr_pos : 0 < r := hr.1
  positivity

/-- Exact cusp integral $\int_{(0, r_0]} (r (\log(1/r))^2)^{-1}\,dr = (\log(1/r_0))^{-1}$. -/
theorem setIntegral_inv_r_mul_sq_log {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    ∫ r in Ioc 0 r₀, 1 / (r * Real.log (1 / r) ^ 2) = 1 / Real.log (1 / r₀) := by
  have heq := integral_Ioc_zero_of_hasDerivAt hr₀0
    (fun _ hr => hasDerivAt_invLogInv hr.1 (hr.2.trans_lt hr₀1))
    (continuousOn_inv_r_mul_sq_log hr₀1)
    (fun r hr => by
      have hlog : 0 < Real.log (1 / r) := log_one_div_pos hr.1 (hr.2.trans_lt hr₀1)
      have hr_pos : 0 < r := hr.1
      positivity)
    tendsto_invLogInv_nhdsGT_zero
  simpa only [sub_zero] using heq

/-- Excised-annulus Poincaré area formula $\int_\varepsilon^{r_0} w_{\mathrm{Poin}}(r)\,dr =
(2\log(1/r_0))^{-1} - (2\log(1/\varepsilon))^{-1}$. -/
theorem intervalIntegral_poincareRadialAreaIntegrand {ε r₀ : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r₀) (hr₀1 : r₀ < 1) :
    ∫ r in ε..r₀, poincareRadialAreaIntegrand r =
      1 / (2 * Real.log (1 / r₀)) - 1 / (2 * Real.log (1 / ε)) :=
  intervalIntegral_eq_sub_of_hasDerivAt_Ioc
    (F := fun r => 1 / (2 * Real.log (1 / r))) hε hεr
    (fun _ hr => hasDerivAt_poincareRadialAreaAntideriv hr.1 (hr.2.trans_lt hr₀1))
    (((continuousOn_inv_r_mul_sq_log hr₀1).const_smul (1 / 2 : ℝ)).congr
      fun r _ => poincareRadialAreaIntegrand_eq_half_mul r)

/-- Improper $\varepsilon \to 0^+$ limit of the excised-annulus Poincaré Kähler area. -/
theorem tendsto_intervalIntegral_poincareRadialAreaIntegrand {r₀ : ℝ}
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    Tendsto (fun ε : ℝ => ∫ r in ε..r₀, poincareRadialAreaIntegrand r)
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.log (1 / r₀)))) := by
  have ht := (tendsto_intervalIntegral_inv_r_mul_sq_log hr₀0 hr₀1).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (1 / Real.log (1 / r₀)) = 1 / (2 * Real.log (1 / r₀)) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀0] with ε hε
  rw [intervalIntegral_inv_r_mul_sq_log hε.1 hε.2.le hr₀1,
    intervalIntegral_poincareRadialAreaIntegrand hε.1 hε.2.le hr₀1]
  ring

/-- Local Lebesgue integrability of `poincareRadialAreaIntegrand` on $(0, r_0]$. -/
theorem integrableOn_poincareRadialAreaIntegrand {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    IntegrableOn poincareRadialAreaIntegrand (Ioc 0 r₀) := by
  have hint : IntegrableOn
      (fun r : ℝ => (1 / 2 : ℝ) * (1 / (r * Real.log (1 / r) ^ 2))) (Ioc 0 r₀) :=
    (integrableOn_inv_r_mul_sq_log hr₀0 hr₀1).const_mul (1 / 2 : ℝ)
  exact IntegrableOn.congr_fun hint
    (fun r _ => (poincareRadialAreaIntegrand_eq_half_mul r).symm) measurableSet_Ioc

/-- Exact normalized Poincaré cusp area $\int_{(0, r_0]} w_{\mathrm{Poin}}(r)\,dr =
(2\log(1/r_0))^{-1}$. -/
theorem setIntegral_poincareRadialAreaIntegrand {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    ∫ r in Ioc 0 r₀, poincareRadialAreaIntegrand r = 1 / (2 * Real.log (1 / r₀)) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun r _ => poincareRadialAreaIntegrand_eq_half_mul r,
    integral_const_mul, setIntegral_inv_r_mul_sq_log hr₀0 hr₀1]
  ring

/-- Geodesic completeness of the Poincaré punctured disc (Mumford 1977, §1): the radial geodesic
length $\int_\varepsilon^{r_0} \rho_{\mathrm{Poin}}(r)\,dr$ equals
$\frac{1}{2}(\log\log(1/\varepsilon) - \log\log(1/r_0))$. -/
theorem intervalIntegral_poincareLengthFactor {ε r₀ : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r₀) (hr₀1 : r₀ < 1) :
    ∫ r in ε..r₀, poincareLengthFactor r =
      (1 / 2 : ℝ) * (Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / r₀))) := by
  have hcont : ContinuousOn poincareLengthFactor (Ioc 0 r₀) := by
    intro r hr
    have hlog : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr.1 (hr.2.trans_lt hr₀1)
    have h2x : ContinuousAt (fun x : ℝ => 2 * x) r :=
      (continuousAt_const (y := (2 : ℝ))).mul continuousAt_id
    have h_den := h2x.mul (continuousAt_log_one_div hr.1.ne')
    exact (h_den.inv₀ (mul_ne_zero (mul_ne_zero two_ne_zero hr.1.ne') hlog)).continuousWithinAt
  have hint := intervalIntegral_eq_sub_of_hasDerivAt_Ioc
    (F := fun r => -(1 / 2 : ℝ) * Real.log (Real.log (1 / r))) hε hεr
    (fun _ hr => hasDerivAt_poincareLengthAntideriv hr.1 (hr.2.trans_lt hr₀1)) hcont
  linarith

/-- Divergence of radial Poincaré geodesic distance to the puncture $\varepsilon \to 0^+$. -/
theorem tendsto_poincareGeodesicDist_atTop {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    Tendsto (fun ε : ℝ => ∫ r in ε..r₀, poincareLengthFactor r) (𝓝[>] 0) atTop := by
  have ht1 : Tendsto (fun ε : ℝ => Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / r₀)))
      (𝓝[>] 0) atTop :=
    tendsto_log_log_one_div_nhdsGT_zero.atTop_add tendsto_const_nhds
  have ht2 := Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) ht1
  refine ht2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀0] with ε hε
  exact (intervalIntegral_poincareLengthFactor hε.1 hε.2.le hr₀1).symm

/-! ### Section 5: Pre-Log-Log $(1,1)$ and $(1,0)$/$(0,1)$ Integrability (BKK Prop. 7.6(1)) -/

/-- Canonical degree-$N$ pre-log-log $(1,1)$ radial model weight
$W_N(r) = (\log\log(1/r))^N / (r (\log(1/r))^2)$ (including the polar Jacobian $r$). -/
noncomputable def preLogLogOneOneModel (N : ℕ) (r : ℝ) : ℝ :=
  Real.log (Real.log (1 / r)) ^ N / (r * Real.log (1 / r) ^ 2)

/-- Canonical degree-$M$ pre-log-log $(1,0)$/$(0,1)$ polar model weight
$Q_M(r) = (\log\log(1/r))^M / \log(1/r)$ (after multiplying by the polar Jacobian $r$). -/
noncomputable def preLogLogOneZeroPolarModel (M : ℕ) (r : ℝ) : ℝ :=
  Real.log (Real.log (1 / r)) ^ M / Real.log (1 / r)

/-- Closed-form factorial antiderivative of `preLogLogOneOneModel N` obtained by $N$-fold
integration by parts:
$A_N(r) = \frac{N!}{\log(1/r)} \sum_{k=0}^N \frac{(\log\log(1/r))^k}{k!}$. -/
noncomputable def preLogLogAntideriv (N : ℕ) (r : ℝ) : ℝ :=
  (Nat.factorial N : ℝ) / Real.log (1 / r) *
    ∑ k ∈ Finset.range (N + 1), Real.log (Real.log (1 / r)) ^ k / (Nat.factorial k : ℝ)

/-- Degree-$0$ simplification of `preLogLogOneOneModel`. -/
@[scoped simp]
theorem preLogLogOneOneModel_zero (r : ℝ) :
    preLogLogOneOneModel 0 r = 1 / (r * Real.log (1 / r) ^ 2) := by
  unfold preLogLogOneOneModel
  rw [pow_zero]

/-- Degree-$0$ simplification of `preLogLogOneZeroPolarModel`. -/
@[scoped simp]
theorem preLogLogOneZeroPolarModel_zero (r : ℝ) :
    preLogLogOneZeroPolarModel 0 r = 1 / Real.log (1 / r) := by
  unfold preLogLogOneZeroPolarModel
  rw [pow_zero]

/-- Degree-$0$ simplification of `preLogLogAntideriv`: $A_0(r) = (\log(1/r))^{-1}$. -/
@[scoped simp]
theorem preLogLogAntideriv_zero (r : ℝ) :
    preLogLogAntideriv 0 r = 1 / Real.log (1 / r) := by
  unfold preLogLogAntideriv
  simp

/-- Integration-by-parts recurrence for `preLogLogAntideriv`:
$A_{N+1}(r) = Q_{N+1}(r) + (N + 1) A_N(r)$. -/
theorem preLogLogAntideriv_succ (N : ℕ) (r : ℝ) :
    preLogLogAntideriv (N + 1) r =
      preLogLogOneZeroPolarModel (N + 1) r + ((N + 1 : ℕ) : ℝ) * preLogLogAntideriv N r := by
  unfold preLogLogAntideriv preLogLogOneZeroPolarModel
  rw [Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_mul]
  by_cases hL : Real.log (1 / r) = 0
  · rw [hL]
    simp only [div_zero, zero_mul, mul_zero, add_zero]
  · have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hfac : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    field_simp [hL, hN, hfac]
    ring

/-- Derivative of `preLogLogOneZeroPolarModel (N + 1)` on $(0, 1)$, encoding the integration by
parts step $\frac{d}{dr} Q_{N+1}(r) = W_{N+1}(r) - (N + 1) W_N(r)$. -/
theorem hasDerivAt_preLogLogOneZeroPolarModel_succ (N : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (preLogLogOneZeroPolarModel (N + 1))
      (preLogLogOneOneModel (N + 1) r - ((N + 1 : ℕ) : ℝ) * preLogLogOneOneModel N r) r := by
  have hlog_ne : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr0 hr1
  have h_ll : HasDerivAt (fun x : ℝ => Real.log (Real.log (1 / x)))
      (-1 / (r * Real.log (1 / r))) r := by
    have hd := (hasDerivAt_log_one_div hr0.ne').log hlog_ne
    convert hd using 1
    field_simp [hr0.ne', hlog_ne]
  have h_prod := (h_ll.pow (N + 1)).mul (hasDerivAt_invLogInv hr0 hr1)
  have h_eq : preLogLogOneZeroPolarModel (N + 1) =
      ((fun x : ℝ => Real.log (Real.log (1 / x))) ^ (N + 1)) *
        fun x : ℝ => 1 / Real.log (1 / x) := by
    funext x
    simp only [Pi.mul_apply, Pi.pow_apply, preLogLogOneZeroPolarModel]
    ring
  rw [h_eq]
  convert h_prod using 1
  simp only [Nat.add_sub_cancel, Pi.pow_apply, preLogLogOneOneModel]
  field_simp [hr0.ne', hlog_ne]
  ring

/-- Exact antiderivative theorem $\frac{d}{dr} A_N(r) = W_N(r)$ on $(0, 1)$. -/
theorem hasDerivAt_preLogLogAntideriv (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (preLogLogAntideriv N) (preLogLogOneOneModel N r) r := by
  induction N with
  | zero =>
    rw [funext preLogLogAntideriv_zero, preLogLogOneOneModel_zero]
    exact hasDerivAt_invLogInv hr0 hr1
  | succ k ih =>
    rw [funext (preLogLogAntideriv_succ k)]
    convert (hasDerivAt_preLogLogOneZeroPolarModel_succ k hr0 hr1).add
      (ih.const_mul ((k + 1 : ℕ) : ℝ)) using 1
    ring

/-- Vanishing of the factorial antiderivative $A_N(r) \to 0$ as $r \to 0^+$. -/
theorem tendsto_preLogLogAntideriv_nhdsGT_zero (N : ℕ) :
    Tendsto (preLogLogAntideriv N) (𝓝[>] 0) (𝓝 0) := by
  induction N with
  | zero =>
    rw [show preLogLogAntideriv 0 =
        fun r : ℝ => Real.log (Real.log (1 / r)) ^ 0 / Real.log (1 / r) from
      funext (fun r => by rw [preLogLogAntideriv_zero, pow_zero])]
    exact tendsto_pow_log_log_div_log_nhdsGT_zero 0
  | succ k ih =>
    rw [funext (preLogLogAntideriv_succ k)]
    have ht1 : Tendsto (preLogLogOneZeroPolarModel (k + 1)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_pow_log_log_div_log_nhdsGT_zero (k + 1)
    have ht2 : Tendsto (fun r : ℝ => ((k + 1 : ℕ) : ℝ) * preLogLogAntideriv k r)
        (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using ih.const_mul ((k + 1 : ℕ) : ℝ)
    simpa only [add_zero] using ht1.add ht2

private lemma continuousOn_preLogLogOneOneModel (N : ℕ) {r₀ : ℝ} (hr₀1 : r₀ < 1) :
    ContinuousOn (preLogLogOneOneModel N) (Ioc 0 r₀) := fun r hr => by
  have hr1 : r < 1 := hr.2.trans_lt hr₀1
  have hlog_ne : Real.log (1 / r) ≠ 0 := log_one_div_ne_zero hr.1 hr1
  exact (((continuousAt_log_log_one_div hr.1 hr1).pow N).div
    (continuousAt_id.mul ((continuousAt_log_one_div hr.1.ne').pow 2))
    (mul_ne_zero hr.1.ne' (pow_ne_zero 2 hlog_ne))).continuousWithinAt

/-- Nonnegativity of `preLogLogOneOneModel N` on $(0, e^{-1}]$. -/
theorem preLogLogOneOneModel_nonneg (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hre : r ≤ unitLogRadius) :
    0 ≤ preLogLogOneOneModel N r := by
  unfold preLogLogOneOneModel
  have hlog : 0 < Real.log (1 / r) := log_one_div_pos hr0 (hre.trans_lt unitLogRadius_lt_one)
  exact div_nonneg (pow_nonneg (log_log_one_div_nonneg hr0 hre) N) (by positivity)

/-- Local $L^1$ integrability of `preLogLogOneOneModel N` on $(0, r_0]$ ($0 < r_0 \le e^{-1}$). -/
theorem integrableOn_preLogLogOneOneModel (N : ℕ) {r₀ : ℝ}
    (hr₀0 : 0 < r₀) (hr₀e : r₀ ≤ unitLogRadius) :
    IntegrableOn (preLogLogOneOneModel N) (Ioc 0 r₀) := by
  have hr₀1 : r₀ < 1 := hr₀e.trans_lt unitLogRadius_lt_one
  exact integrableOn_Ioc_zero_of_hasDerivAt hr₀0
    (fun _ hr => hasDerivAt_preLogLogAntideriv N hr.1 (hr.2.trans_lt hr₀1))
    (continuousOn_preLogLogOneOneModel N hr₀1)
    (fun _ hr => preLogLogOneOneModel_nonneg N hr.1 (hr.2.trans hr₀e))
    (tendsto_preLogLogAntideriv_nhdsGT_zero N)

/-- Closed-form improper cusp integral $\int_{(0, r_0]} W_N(r)\,dr = A_N(r_0)$. -/
theorem setIntegral_preLogLogOneOneModel (N : ℕ) {r₀ : ℝ}
    (hr₀0 : 0 < r₀) (hr₀e : r₀ ≤ unitLogRadius) :
    ∫ r in Ioc 0 r₀, preLogLogOneOneModel N r = preLogLogAntideriv N r₀ := by
  have hr₀1 : r₀ < 1 := hr₀e.trans_lt unitLogRadius_lt_one
  simpa only [sub_zero] using integral_Ioc_zero_of_hasDerivAt hr₀0
    (fun _ hr => hasDerivAt_preLogLogAntideriv N hr.1 (hr.2.trans_lt hr₀1))
    (continuousOn_preLogLogOneOneModel N hr₀1)
    (fun _ hr => preLogLogOneOneModel_nonneg N hr.1 (hr.2.trans hr₀e))
    (tendsto_preLogLogAntideriv_nhdsGT_zero N)

/-- Pre-log-log $(1,1)$ radial growth condition $|g(r)| \le C W_N(r)$ on $(0, r_0]$. -/
def HasPreLogLogOneOneRadialBound (g : ℝ → ℝ) (r₀ C : ℝ) (N : ℕ) : Prop :=
  0 ≤ C ∧ AEStronglyMeasurable g (volume.restrict (Ioc 0 r₀)) ∧
    ∀ r ∈ Ioc 0 r₀, |g r| ≤ C * preLogLogOneOneModel N r

/-- Pre-log-log $(1,0)$/$(0,1)$ polar growth condition $|h(r)| \le C Q_M(r)$ on $(0, r_0]$. -/
def HasPreLogLogOneZeroPolarBound (h : ℝ → ℝ) (r₀ C : ℝ) (M : ℕ) : Prop :=
  0 ≤ C ∧ AEStronglyMeasurable h (volume.restrict (Ioc 0 r₀)) ∧
    ∀ r ∈ Ioc 0 r₀, |h r| ≤ C * preLogLogOneZeroPolarModel M r

/-- Producer theorem: `preLogLogOneOneModel N` satisfies `HasPreLogLogOneOneRadialBound`. -/
theorem hasPreLogLogOneOneRadialBound_model (N : ℕ) {r₀ : ℝ}
    (hr₀0 : 0 < r₀) (hr₀e : r₀ ≤ unitLogRadius) :
    HasPreLogLogOneOneRadialBound (preLogLogOneOneModel N) r₀ 1 N :=
  ⟨zero_le_one, (integrableOn_preLogLogOneOneModel N hr₀0 hr₀e).aestronglyMeasurable, fun r hr =>
    by rw [one_mul, abs_of_nonneg (preLogLogOneOneModel_nonneg N hr.1 (hr.2.trans hr₀e))]⟩

/-- Producer theorem: `poincareRadialAreaIntegrand` satisfies `HasPreLogLogOneOneRadialBound`. -/
theorem hasPreLogLogOneOneRadialBound_poincare {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    HasPreLogLogOneOneRadialBound poincareRadialAreaIntegrand r₀ (1 / 2) 0 := by
  refine ⟨by norm_num,
    (integrableOn_poincareRadialAreaIntegrand hr₀0 hr₀1).aestronglyMeasurable, fun r hr => ?_⟩
  rw [abs_of_pos (poincareRadialAreaIntegrand_pos hr.1 (hr.2.trans_lt hr₀1)),
    preLogLogOneOneModel_zero, poincareRadialAreaIntegrand_eq_half_mul]

/-- **Burgos–Kramer–Kühn Proposition 7.6(1) ($(1,1)$-Forms)**: Every radial density satisfying
`HasPreLogLogOneOneRadialBound` on $(0, r_0]$ ($0 < r_0 \le e^{-1}$) is integrable on $(0, r_0]$. -/
theorem integrableOn_of_hasPreLogLogOneOneRadialBound {g : ℝ → ℝ} {r₀ C : ℝ} {N : ℕ}
    (hr₀0 : 0 < r₀) (hr₀e : r₀ ≤ unitLogRadius)
    (hg : HasPreLogLogOneOneRadialBound g r₀ C N) :
    IntegrableOn g (Ioc 0 r₀) := by
  rcases hg with ⟨_, hmeas, hbound⟩
  refine ((integrableOn_preLogLogOneOneModel N hr₀0 hr₀e).const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simpa only [Real.norm_eq_abs] using hbound r hr

/-- Explicit $L^1$ norm bound $\int_{(0, r_0]} |g(r)|\,dr \le C \cdot A_N(r_0)$. -/
theorem setIntegral_abs_le_of_hasPreLogLogOneOneRadialBound {g : ℝ → ℝ} {r₀ C : ℝ} {N : ℕ}
    (hr₀0 : 0 < r₀) (hr₀e : r₀ ≤ unitLogRadius)
    (hg : HasPreLogLogOneOneRadialBound g r₀ C N) :
    ∫ r in Ioc 0 r₀, |g r| ≤ C * preLogLogAntideriv N r₀ := by
  have hint_g := integrableOn_of_hasPreLogLogOneOneRadialBound hr₀0 hr₀e hg
  have hint_dom := (integrableOn_preLogLogOneOneModel N hr₀0 hr₀e).const_mul C
  calc
    ∫ r in Ioc 0 r₀, |g r| ≤ ∫ r in Ioc 0 r₀, C * preLogLogOneOneModel N r :=
      setIntegral_mono_on hint_g.abs hint_dom measurableSet_Ioc hg.2.2
    _ = C * ∫ r in Ioc 0 r₀, preLogLogOneOneModel N r := integral_const_mul C _
    _ = C * preLogLogAntideriv N r₀ := by rw [setIntegral_preLogLogOneOneModel N hr₀0 hr₀e]

/-- Uniform finiteness $\sup_{\varepsilon \in (0, r_0)} \int_\varepsilon^{r_0} |g(r)|\,dr \le
C \cdot A_N(r_0) < \infty$ for pre-log-log $(1,1)$ radial densities. -/
theorem bddAbove_and_csSup_le_of_hasPreLogLogOneOneRadialBound {g : ℝ → ℝ} {r₀ C : ℝ} {N : ℕ}
    (hr₀0 : 0 < r₀) (hr₀e : r₀ ≤ unitLogRadius)
    (hg : HasPreLogLogOneOneRadialBound g r₀ C N) :
    BddAbove ((fun ε : ℝ => ∫ r in ε..r₀, |g r|) '' Ioo 0 r₀) ∧
      sSup ((fun ε : ℝ => ∫ r in ε..r₀, |g r|) '' Ioo 0 r₀) ≤ C * preLogLogAntideriv N r₀ := by
  have hint_abs := (integrableOn_of_hasPreLogLogOneOneRadialBound hr₀0 hr₀e hg).abs
  have htotal := setIntegral_abs_le_of_hasPreLogLogOneOneRadialBound hr₀0 hr₀e hg
  have h_each : ∀ ε ∈ Ioo (0 : ℝ) r₀, ∫ r in ε..r₀, |g r| ≤ C * preLogLogAntideriv N r₀ := by
    intro ε hε
    rw [intervalIntegral.integral_of_le hε.2.le]
    exact (setIntegral_mono_set hint_abs (Eventually.of_forall fun r => abs_nonneg (g r))
      (show Ioc ε r₀ ⊆ Ioc 0 r₀ from fun _ hr => ⟨hε.1.trans hr.1, hr.2⟩).eventuallySubset).trans
      htotal
  have hbdd : BddAbove ((fun ε : ℝ => ∫ r in ε..r₀, |g r|) '' Ioo 0 r₀) := by
    refine ⟨C * preLogLogAntideriv N r₀, ?_⟩
    rintro _ ⟨ε, hε, rfl⟩
    exact h_each ε hε
  have hne : ((fun ε : ℝ => ∫ r in ε..r₀, |g r|) '' Ioo 0 r₀).Nonempty :=
    ⟨∫ r in (r₀ / 2)..r₀, |g r|, r₀ / 2, ⟨half_pos hr₀0, half_lt_self hr₀0⟩, rfl⟩
  refine ⟨hbdd, csSup_le hne ?_⟩
  rintro _ ⟨ε, hε, rfl⟩
  exact h_each ε hε

/-- Polar Jacobian cancellation for pre-log-log $(1,0)$ and $(0,1)$ forms on $(0, e^{-e}]$:
for every $N \ge 1$ and $r \in (0, e^{-e}]$,
$r \cdot \frac{(\log\log(1/r))^N}{r \log(1/r) \log\log(1/r)} =
\frac{(\log\log(1/r))^{N-1}}{\log(1/r)}$. -/
theorem polarJacobian_mul_preLogLogOneZeroWeight {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : 0 < r) (hre : r ≤ iteratedExpRadius) :
    r * (Real.log (Real.log (1 / r)) ^ N /
      (r * Real.log (1 / r) * Real.log (Real.log (1 / r)))) =
      preLogLogOneZeroPolarModel (N - 1) r := by
  unfold preLogLogOneZeroPolarModel
  have hlog_ne : Real.log (1 / r) ≠ 0 :=
    log_one_div_ne_zero hr0 (hre.trans_lt iteratedExpRadius_lt_one)
  have hll_ne : Real.log (Real.log (1 / r)) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_log_log_one_div hr0 hre)).ne'
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := Nat.exists_eq_add_of_le' hN
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp [hr0.ne', hlog_ne, hll_ne]

/-- Explicit uniform upper envelope for `preLogLogOneZeroPolarModel M` on $(0, e^{-1}]$:
$0 \le Q_M(r) \le \max(1, (M / e)^M)$. -/
theorem preLogLogOneZeroPolarModel_le_envelope (M : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hre : r ≤ unitLogRadius) :
    0 ≤ preLogLogOneZeroPolarModel M r ∧
      preLogLogOneZeroPolarModel M r ≤ max 1 (((M : ℝ) / Real.exp 1) ^ M) := by
  have hu : 1 ≤ Real.log (1 / r) := one_le_log_one_div hr0 hre
  have hu_pos : 0 < Real.log (1 / r) := zero_lt_one.trans_le hu
  refine ⟨div_nonneg (pow_nonneg (Real.log_nonneg hu) M) hu_pos.le, ?_⟩
  cases M with
  | zero =>
    rw [preLogLogOneZeroPolarModel_zero]
    exact (div_le_one_of_le₀ hu hu_pos.le).trans (le_max_left _ _)
  | succ k =>
    exact (pow_log_div_le_pow_div_exp (Nat.succ_le_succ (Nat.zero_le k)) hu).trans
      (le_max_right _ _)

private lemma continuousOn_preLogLogOneZeroPolarModel (M : ℕ) {r₀ : ℝ} (hr₀1 : r₀ < 1) :
    ContinuousOn (preLogLogOneZeroPolarModel M) (Ioc 0 r₀) := fun r hr => by
  have hr1 : r < 1 := hr.2.trans_lt hr₀1
  exact (((continuousAt_log_log_one_div hr.1 hr1).pow M).div
    (continuousAt_log_one_div hr.1.ne') (log_one_div_ne_zero hr.1 hr1)).continuousWithinAt

/-- Local $L^1$ integrability of `preLogLogOneZeroPolarModel M` on $(0, r_0]$ for every
$M \in \mathbb{N}$ and $r_0 \le e^{-1}$ (in particular for $0 < r_0 \le e^{-e}$). -/
theorem integrableOn_preLogLogOneZeroPolarModel (M : ℕ) {r₀ : ℝ} (hr₀e : r₀ ≤ unitLogRadius) :
    IntegrableOn (preLogLogOneZeroPolarModel M) (Ioc 0 r₀) := by
  have hr₀1 : r₀ < 1 := hr₀e.trans_lt unitLogRadius_lt_one
  have hmeas : AEStronglyMeasurable (preLogLogOneZeroPolarModel M)
      (volume.restrict (Ioc 0 r₀)) :=
    (continuousOn_preLogLogOneZeroPolarModel M hr₀1).aestronglyMeasurable measurableSet_Ioc
  let B : ℝ := max 1 (((M : ℝ) / Real.exp 1) ^ M)
  have hdom : IntegrableOn (fun _ : ℝ => B) (Ioc 0 r₀) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hb := preLogLogOneZeroPolarModel_le_envelope M hr.1 (hr.2.trans hr₀e)
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

/-- Producer theorem: every canonical polar model `preLogLogOneZeroPolarModel M` satisfies
`HasPreLogLogOneZeroPolarBound` with constant $C = 1$ whenever $r_0 \le e^{-1}$. -/
theorem hasPreLogLogOneZeroPolarBound_model (M : ℕ) {r₀ : ℝ} (hr₀e : r₀ ≤ unitLogRadius) :
    HasPreLogLogOneZeroPolarBound (preLogLogOneZeroPolarModel M) r₀ 1 M :=
  ⟨zero_le_one, (integrableOn_preLogLogOneZeroPolarModel M hr₀e).aestronglyMeasurable,
    fun r hr => by
      rw [one_mul,
        abs_of_nonneg (preLogLogOneZeroPolarModel_le_envelope M hr.1 (hr.2.trans hr₀e)).1]⟩

/-- **Burgos–Kramer–Kühn Proposition 7.6(1) for $(1,0)$/$(0,1)$ Polar Integrands**:
Every polar integrand $h$ on $(0, r_0]$ ($r_0 \le e^{-1}$) satisfying
`HasPreLogLogOneZeroPolarBound h r₀ C M` is bounded and Lebesgue integrable on $(0, r_0]$. -/
theorem integrableOn_of_hasPreLogLogOneZeroPolarBound {h : ℝ → ℝ} {r₀ C : ℝ} {M : ℕ}
    (hr₀e : r₀ ≤ unitLogRadius)
    (hh : HasPreLogLogOneZeroPolarBound h r₀ C M) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc 0 r₀, |h r| ≤ B) ∧ IntegrableOn h (Ioc 0 r₀) := by
  rcases hh with ⟨hC, hmeas, hbound⟩
  let E : ℝ := max 1 (((M : ℝ) / Real.exp 1) ^ M)
  have hE : 0 ≤ E := le_trans zero_le_one (le_max_left _ _)
  refine ⟨⟨C * E, mul_nonneg hC hE, fun r hr => ?_⟩, ?_⟩
  · exact (hbound r hr).trans
      (mul_le_mul_of_nonneg_left
        (preLogLogOneZeroPolarModel_le_envelope M hr.1 (hr.2.trans hr₀e)).2 hC)
  · refine ((integrableOn_preLogLogOneZeroPolarModel M hr₀e).const_mul C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simpa only [Real.norm_eq_abs] using hbound r hr

/-- Multiplicative wedge-product closure of pre-log-log bounds in polar coordinates: if
$r \eta_1(r)$ and $r \eta_2(r)$ satisfy `HasPreLogLogOneZeroPolarBound` on $(0, r_0]$
($r_0 \le e^{-1}$), then the $(1,1)$ wedge radial density $r \eta_1(r) \eta_2(r)$ satisfies
`HasPreLogLogOneOneRadialBound` with degree $M_1 + M_2$ and constant $C_1 C_2$. -/
theorem hasPreLogLogOneOneRadialBound_polarWedge {η₁ η₂ : ℝ → ℝ} {r₀ C₁ C₂ : ℝ} {M₁ M₂ : ℕ}
    (hr₀e : r₀ ≤ unitLogRadius)
    (h₁ : HasPreLogLogOneZeroPolarBound (fun r => r * η₁ r) r₀ C₁ M₁)
    (h₂ : HasPreLogLogOneZeroPolarBound (fun r => r * η₂ r) r₀ C₂ M₂) :
    HasPreLogLogOneOneRadialBound (fun r => r * (η₁ r * η₂ r)) r₀ (C₁ * C₂) (M₁ + M₂) := by
  rcases h₁ with ⟨hC₁, hmeas₁, hb₁⟩
  rcases h₂ with ⟨hC₂, hmeas₂, hb₂⟩
  refine ⟨mul_nonneg hC₁ hC₂, ?_, ?_⟩
  · have hinv : AEStronglyMeasurable (fun r : ℝ => r⁻¹) (volume.restrict (Ioc 0 r₀)) :=
      measurable_inv.aestronglyMeasurable
    have hprod : AEStronglyMeasurable
        (fun r : ℝ => ((r * η₁ r) * (r * η₂ r)) * r⁻¹) (volume.restrict (Ioc 0 r₀)) :=
      (hmeas₁.mul hmeas₂).mul hinv
    refine hprod.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_ne : r ≠ 0 := hr.1.ne'
    field_simp [hr_ne]
  · intro r hr
    have hr0 : 0 < r := hr.1
    have hq₁ : 0 ≤ preLogLogOneZeroPolarModel M₁ r :=
      (preLogLogOneZeroPolarModel_le_envelope M₁ hr0 (hr.2.trans hr₀e)).1
    have hmul : |(r * η₁ r) * (r * η₂ r)| ≤
        (C₁ * preLogLogOneZeroPolarModel M₁ r) * (C₂ * preLogLogOneZeroPolarModel M₂ r) := by
      rw [abs_mul]
      exact mul_le_mul (hb₁ r hr) (hb₂ r hr) (abs_nonneg _) (mul_nonneg hC₁ hq₁)
    have hdiv := div_le_div_of_nonneg_right hmul hr0.le
    have hlhs : |(r * η₁ r) * (r * η₂ r)| / r = |r * (η₁ r * η₂ r)| := by
      have heq : (r * η₁ r) * (r * η₂ r) = r * (r * (η₁ r * η₂ r)) := by ring
      rw [heq, abs_mul, abs_of_pos hr0, mul_div_cancel_left₀ _ hr0.ne']
    have hrhs : (C₁ * preLogLogOneZeroPolarModel M₁ r) *
        (C₂ * preLogLogOneZeroPolarModel M₂ r) / r =
        (C₁ * C₂) * preLogLogOneOneModel (M₁ + M₂) r := by
      unfold preLogLogOneZeroPolarModel preLogLogOneOneModel
      rw [pow_add]
      ring
    rwa [hlhs, hrhs] at hdiv

/-! ### Section 6: Concrete Non-Vacuity Witnesses & Sharpness Counterexamples -/

/-- Twisted pre-log-log $(1,1)$ Kähler radial density $(1 + \log\log(1/r)) / (r (\log(1/r))^2)$. -/
noncomputable def twistedPreLogLogDensity (r : ℝ) : ℝ :=
  (1 + Real.log (Real.log (1 / r))) / (r * Real.log (1 / r) ^ 2)

/-- Explicit antiderivative $(2 + \log\log(1/r)) / \log(1/r)$ of `twistedPreLogLogDensity`. -/
noncomputable def twistedPreLogLogAntideriv (r : ℝ) : ℝ :=
  (2 + Real.log (Real.log (1 / r))) / Real.log (1 / r)

/-- Parametric logarithmic-power radial integrand $(r (\log(1/r))^\alpha)^{-1}$. -/
noncomputable def logPowerRadialIntegrand (α r : ℝ) : ℝ := 1 / (r * Real.log (1 / r) ^ α)

/-- Decomposition of `twistedPreLogLogDensity` into degree-$0$ and degree-$1$ models. -/
theorem twistedPreLogLogDensity_eq_add (r : ℝ) :
    twistedPreLogLogDensity r = preLogLogOneOneModel 0 r + preLogLogOneOneModel 1 r := by
  unfold twistedPreLogLogDensity preLogLogOneOneModel
  rw [pow_zero, pow_one]
  ring

/-- Exact derivative $\frac{d}{dr} F_{\mathrm{tw}}(r) = w_{\mathrm{tw}}(r)$ on $(0, 1)$. -/
theorem hasDerivAt_twistedPreLogLogAntideriv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt twistedPreLogLogAntideriv (twistedPreLogLogDensity r) r := by
  have heq : twistedPreLogLogAntideriv =
      fun x : ℝ => preLogLogAntideriv 0 x + preLogLogAntideriv 1 x := by
    funext x
    unfold twistedPreLogLogAntideriv
    rw [preLogLogAntideriv_succ 0 x, preLogLogAntideriv_zero, preLogLogOneZeroPolarModel]
    simp only [Nat.reduceAdd, pow_one, Nat.cast_one, one_mul]
    ring
  rw [heq, twistedPreLogLogDensity_eq_add]
  exact (hasDerivAt_preLogLogAntideriv 0 hr0 hr1).add (hasDerivAt_preLogLogAntideriv 1 hr0 hr1)

/-- Excised-annulus integral of `twistedPreLogLogDensity` on $[\varepsilon, r_0] \subset (0, 1)$. -/
theorem intervalIntegral_twistedPreLogLogDensity {ε r₀ : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r₀) (hr₀1 : r₀ < 1) :
    ∫ r in ε..r₀, twistedPreLogLogDensity r =
      twistedPreLogLogAntideriv r₀ - twistedPreLogLogAntideriv ε :=
  intervalIntegral_eq_sub_of_hasDerivAt_Ioc hε hεr
    (fun _ hr => hasDerivAt_twistedPreLogLogAntideriv hr.1 (hr.2.trans_lt hr₀1))
    (((continuousOn_preLogLogOneOneModel 0 hr₀1).add
      (continuousOn_preLogLogOneOneModel 1 hr₀1)).congr fun r _ => twistedPreLogLogDensity_eq_add r)

/-- Producer witness: on $(0, r_0]$ ($r_0 \le e^{-e}$), `twistedPreLogLogDensity` satisfies
`HasPreLogLogOneOneRadialBound` with degree $N = 1$ and constant $C = 2$. -/
theorem hasPreLogLogOneOneRadialBound_twisted {r₀ : ℝ} (hr₀e : r₀ ≤ iteratedExpRadius) :
    HasPreLogLogOneOneRadialBound twistedPreLogLogDensity r₀ 2 1 := by
  have hr₀1 : r₀ < 1 := hr₀e.trans_lt iteratedExpRadius_lt_one
  refine ⟨by norm_num, (((continuousOn_preLogLogOneOneModel 0 hr₀1).add
    (continuousOn_preLogLogOneOneModel 1 hr₀1)).congr
      fun r _ => twistedPreLogLogDensity_eq_add r).aestronglyMeasurable measurableSet_Ioc, ?_⟩
  intro r hr
  have hre : r ≤ iteratedExpRadius := hr.2.trans hr₀e
  have hll1 : 1 ≤ Real.log (Real.log (1 / r)) := one_le_log_log_one_div hr.1 hre
  have hlog_pos : 0 < Real.log (1 / r) :=
    log_one_div_pos hr.1 (hre.trans_lt iteratedExpRadius_lt_one)
  have hr_pos : 0 < r := hr.1
  have hden_pos : 0 < r * Real.log (1 / r) ^ 2 := by positivity
  rw [abs_of_nonneg (show 0 ≤ twistedPreLogLogDensity r from div_nonneg (by linarith) hden_pos.le)]
  unfold twistedPreLogLogDensity preLogLogOneOneModel
  rw [pow_one, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

/-- Concrete non-vacuity witness 1: Poincaré Kähler radial integrand on $\Delta^*(e^{-e})$. -/
theorem witness_poincare_iteratedExpRadius :
    HasPreLogLogOneOneRadialBound poincareRadialAreaIntegrand iteratedExpRadius (1 / 2) 0 ∧
      IntegrableOn poincareRadialAreaIntegrand (Ioc 0 iteratedExpRadius) ∧
      ∫ r in Ioc 0 iteratedExpRadius, poincareRadialAreaIntegrand r = 1 / (2 * Real.exp 1) ∧
      0 < ∫ r in Ioc 0 iteratedExpRadius, poincareRadialAreaIntegrand r := by
  have h0 := iteratedExpRadius_pos
  have h1 := iteratedExpRadius_lt_one
  have hint : ∫ r in Ioc 0 iteratedExpRadius, poincareRadialAreaIntegrand r =
      1 / (2 * Real.exp 1) := by
    rw [setIntegral_poincareRadialAreaIntegrand h0 h1, log_one_div_iteratedExpRadius]
  refine ⟨hasPreLogLogOneOneRadialBound_poincare h0 h1,
    integrableOn_poincareRadialAreaIntegrand h0 h1, hint, ?_⟩
  rw [hint]
  have he := Real.exp_pos 1
  positivity

/-- Concrete non-vacuity witness 2: Poincaré Kähler radial integrand at $r_0 = e^{-2\pi}$. -/
theorem witness_poincare_cuspRadiusTwoPi :
    HasPreLogLogOneOneRadialBound poincareRadialAreaIntegrand cuspRadiusTwoPi (1 / 2) 0 ∧
      IntegrableOn poincareRadialAreaIntegrand (Ioc 0 cuspRadiusTwoPi) ∧
      ∫ r in Ioc 0 cuspRadiusTwoPi, poincareRadialAreaIntegrand r = 1 / (4 * Real.pi) ∧
      0 < ∫ r in Ioc 0 cuspRadiusTwoPi, poincareRadialAreaIntegrand r := by
  have h0 := cuspRadiusTwoPi_pos
  have h1 := cuspRadiusTwoPi_lt_one
  have hint : ∫ r in Ioc 0 cuspRadiusTwoPi, poincareRadialAreaIntegrand r = 1 / (4 * Real.pi) := by
    rw [setIntegral_poincareRadialAreaIntegrand h0 h1, log_one_div_cuspRadiusTwoPi]
    ring
  refine ⟨hasPreLogLogOneOneRadialBound_poincare h0 h1,
    integrableOn_poincareRadialAreaIntegrand h0 h1, hint, ?_⟩
  rw [hint]
  have hpi := Real.pi_pos
  positivity

/-- Concrete non-vacuity witness 3: twisted pre-log-log $(1,1)$ density on $\Delta^*(e^{-e})$. -/
theorem witness_twistedPreLogLogDensity_iteratedExpRadius :
    HasPreLogLogOneOneRadialBound twistedPreLogLogDensity iteratedExpRadius 2 1 ∧
      IntegrableOn twistedPreLogLogDensity (Ioc 0 iteratedExpRadius) ∧
      ∫ r in Ioc 0 iteratedExpRadius, twistedPreLogLogDensity r = 3 / Real.exp 1 := by
  have h0 := iteratedExpRadius_pos
  have hu := iteratedExpRadius_lt_unitLogRadius.le
  have hb := hasPreLogLogOneOneRadialBound_twisted (le_rfl : iteratedExpRadius ≤ _)
  refine ⟨hb, integrableOn_of_hasPreLogLogOneOneRadialBound h0 hu hb, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc fun r _ => twistedPreLogLogDensity_eq_add r,
    integral_add (integrableOn_preLogLogOneOneModel 0 h0 hu)
      (integrableOn_preLogLogOneOneModel 1 h0 hu),
    setIntegral_preLogLogOneOneModel 0 h0 hu, setIntegral_preLogLogOneOneModel 1 h0 hu,
    preLogLogAntideriv_succ 0, preLogLogAntideriv_zero, preLogLogOneZeroPolarModel]
  simp only [Nat.reduceAdd, pow_one, Nat.cast_one, one_mul,
    log_one_div_iteratedExpRadius, Real.log_exp]
  ring

/-- Concrete non-vacuity witness 4: degree-$2$ pre-log-log $(1,0)$ polar integrand on
$(0, e^{-e}]$. -/
theorem witness_preLogLogOneZeroPolar_deg2 :
    HasPreLogLogOneZeroPolarBound (preLogLogOneZeroPolarModel 1) iteratedExpRadius 1 1 ∧
      IntegrableOn (preLogLogOneZeroPolarModel 1) (Ioc 0 iteratedExpRadius) ∧
      preLogLogOneZeroPolarModel 1 iteratedExpRadius = 1 / Real.exp 1 ∧
      ∀ r ∈ Ioc 0 iteratedExpRadius, preLogLogOneZeroPolarModel 1 r ≤ 1 / Real.exp 1 := by
  have hu := iteratedExpRadius_lt_unitLogRadius.le
  refine ⟨hasPreLogLogOneZeroPolarBound_model 1 hu,
    integrableOn_preLogLogOneZeroPolarModel 1 hu, ?_, fun r hr => ?_⟩
  · unfold preLogLogOneZeroPolarModel
    simp only [pow_one, log_one_div_iteratedExpRadius, Real.log_exp]
  · unfold preLogLogOneZeroPolarModel
    rw [pow_one]
    simpa only [pow_one, Nat.cast_one] using
      pow_log_div_le_pow_div_exp (le_rfl : 1 ≤ 1) (one_le_log_one_div hr.1 (hr.2.trans hu))

/-- Concrete non-vacuity witness 5: degree-$3$ pre-log-log $(1,0)$ polar integrand on
$(0, e^{-e}]$. -/
theorem witness_preLogLogOneZeroPolar_deg3 :
    HasPreLogLogOneZeroPolarBound (preLogLogOneZeroPolarModel 2) iteratedExpRadius 1 2 ∧
      IntegrableOn (preLogLogOneZeroPolarModel 2) (Ioc 0 iteratedExpRadius) :=
  ⟨hasPreLogLogOneZeroPolarBound_model 2 iteratedExpRadius_lt_unitLogRadius.le,
    integrableOn_preLogLogOneZeroPolarModel 2 iteratedExpRadius_lt_unitLogRadius.le⟩

/-- **Sharpness Counterexample ($\alpha = 1$ Excised Integral)**:
$\int_\varepsilon^{r_0} \frac{dr}{r \log(1/r)} = \log\log(1/\varepsilon) - \log\log(1/r_0)$. -/
theorem intervalIntegral_inv_r_mul_log_inv {ε r₀ : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r₀) (hr₀1 : r₀ < 1) :
    ∫ r in ε..r₀, 1 / (r * Real.log (1 / r)) =
      Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / r₀)) := by
  have hcont : ContinuousOn (fun r : ℝ => 1 / (r * Real.log (1 / r))) (Ioc 0 r₀) := fun r hr =>
    (continuousAt_const.div (continuousAt_id.mul (continuousAt_log_one_div hr.1.ne'))
      (mul_ne_zero hr.1.ne' (log_one_div_ne_zero hr.1 (hr.2.trans_lt hr₀1)))).continuousWithinAt
  have hint := intervalIntegral_eq_sub_of_hasDerivAt_Ioc
    (F := fun r => -Real.log (Real.log (1 / r))) hε hεr
    (fun _ hr => hasDerivAt_negLogLogInv hr.1 (hr.2.trans_lt hr₀1)) hcont
  linarith

/-- **Sharpness Counterexample ($\alpha = 1$ Divergence)**:
$\int_\varepsilon^{r_0} \frac{dr}{r \log(1/r)} \to +\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_intervalIntegral_inv_r_mul_log_inv_atTop {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    Tendsto (fun ε : ℝ => ∫ r in ε..r₀, 1 / (r * Real.log (1 / r))) (𝓝[>] 0) atTop := by
  refine (tendsto_log_log_one_div_nhdsGT_zero.atTop_add
    (tendsto_const_nhds (x := -Real.log (Real.log (1 / r₀))))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀0] with ε hε
  rw [intervalIntegral_inv_r_mul_log_inv hε.1 hε.2.le hr₀1, sub_eq_add_neg]

/-- **Sharpness Counterexample ($\alpha = 1$ Non-Integrability)**: $(r \log(1/r))^{-1}$ is not
integrable on $(0, r_0]$ for any $r_0 \in (0, 1)$. -/
theorem not_integrableOn_inv_r_mul_log_inv {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    ¬ IntegrableOn (fun r : ℝ => 1 / (r * Real.log (1 / r))) (Ioc 0 r₀) :=
  not_integrableOn_Ioc_zero_of_tendsto_atTop hr₀0
    (tendsto_intervalIntegral_inv_r_mul_log_inv_atTop hr₀0 hr₀1)

/-- Derivative of $(\alpha - 1)^{-1} (\log(1/r))^{1 - \alpha}$ for $\alpha \ne 1$ on $(0, 1)$. -/
theorem hasDerivAt_logPowerAntideriv {α r : ℝ} (hα : α ≠ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x : ℝ => (α - 1)⁻¹ * Real.log (1 / x) ^ (1 - α))
      (logPowerRadialIntegrand α r) r := by
  have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos hr0 hr1
  have hd := ((hasDerivAt_log_one_div hr0.ne').rpow_const (p := 1 - α)
    (Or.inl hlog_pos.ne')).const_mul (α - 1)⁻¹
  convert hd using 1
  unfold logPowerRadialIntegrand
  rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hlog_pos.le]
  have hrp_ne : Real.log (1 / r) ^ α ≠ 0 := (Real.rpow_pos_of_pos hlog_pos α).ne'
  field_simp [sub_ne_zero.mpr hα, hr0.ne', hrp_ne]
  ring

private lemma continuousOn_logPowerRadialIntegrand (α : ℝ) {r₀ : ℝ} (hr₀1 : r₀ < 1) :
    ContinuousOn (logPowerRadialIntegrand α) (Ioc 0 r₀) := fun r hr => by
  have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos hr.1 (hr.2.trans_lt hr₀1)
  have h_rpow := (continuousAt_log_one_div hr.1.ne').rpow_const (p := α) (Or.inl hlog_pos.ne')
  exact (continuousAt_const.div (continuousAt_id.mul h_rpow)
    (mul_ne_zero hr.1.ne' (Real.rpow_pos_of_pos hlog_pos α).ne')).continuousWithinAt

/-- Excised-annulus integral of `logPowerRadialIntegrand α` for $\alpha \ne 1$. -/
theorem intervalIntegral_logPowerRadialIntegrand_of_ne_one {α ε r₀ : ℝ}
    (hα : α ≠ 1) (hε : 0 < ε) (hεr : ε ≤ r₀) (hr₀1 : r₀ < 1) :
    ∫ r in ε..r₀, logPowerRadialIntegrand α r =
      (α - 1)⁻¹ * Real.log (1 / r₀) ^ (1 - α) - (α - 1)⁻¹ * Real.log (1 / ε) ^ (1 - α) :=
  intervalIntegral_eq_sub_of_hasDerivAt_Ioc
    (F := fun x => (α - 1)⁻¹ * Real.log (1 / x) ^ (1 - α)) hε hεr
    (fun _ hr => hasDerivAt_logPowerAntideriv hα hr.1 (hr.2.trans_lt hr₀1))
    (continuousOn_logPowerRadialIntegrand α hr₀1)

private lemma logPowerRadialIntegrand_nonneg (α : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ logPowerRadialIntegrand α r := by
  unfold logPowerRadialIntegrand
  have hrp_pos : 0 < Real.log (1 / r) ^ α := Real.rpow_pos_of_pos (log_one_div_pos hr0 hr1) α
  positivity

private lemma tendsto_logPowerAntideriv_nhdsGT_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun ε : ℝ => (α - 1)⁻¹ * Real.log (1 / ε) ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
  have htend_rpow : Tendsto (fun ε : ℝ => Real.log (1 / ε) ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    rw [show 1 - α = -(α - 1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_log_one_div_nhdsGT_zero
  simpa only [mul_zero] using htend_rpow.const_mul (α - 1)⁻¹

/-- Sufficiency half of the logarithmic-power dichotomy: for every $\alpha > 1$ and
$r_0 \in (0, 1)$, `logPowerRadialIntegrand α` is integrable on $(0, r_0]$. -/
theorem integrableOn_logPowerRadialIntegrand_of_one_lt {α r₀ : ℝ}
    (hα : 1 < α) (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    IntegrableOn (logPowerRadialIntegrand α) (Ioc 0 r₀) :=
  integrableOn_Ioc_zero_of_hasDerivAt hr₀0
    (fun _ hr => hasDerivAt_logPowerAntideriv hα.ne' hr.1 (hr.2.trans_lt hr₀1))
    (continuousOn_logPowerRadialIntegrand α hr₀1)
    (fun _ hr => logPowerRadialIntegrand_nonneg α hr.1 (hr.2.trans_lt hr₀1))
    (tendsto_logPowerAntideriv_nhdsGT_zero hα)

/-- Exact improper cusp integral for every supercritical logarithmic exponent $\alpha > 1$:
$\int_{r \in (0, r_0]} \frac{dr}{r (\log(1/r))^\alpha} =
\frac{1}{(\alpha - 1) (\log(1/r_0))^{\alpha - 1}}$. -/
theorem setIntegral_logPowerRadialIntegrand_of_one_lt {α r₀ : ℝ}
    (hα : 1 < α) (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    ∫ r in Ioc 0 r₀, logPowerRadialIntegrand α r =
      1 / ((α - 1) * Real.log (1 / r₀) ^ (α - 1)) := by
  have heq := integral_Ioc_zero_of_hasDerivAt hr₀0
    (fun _ hr => hasDerivAt_logPowerAntideriv hα.ne' hr.1 (hr.2.trans_lt hr₀1))
    (continuousOn_logPowerRadialIntegrand α hr₀1)
    (fun _ hr => logPowerRadialIntegrand_nonneg α hr.1 (hr.2.trans_lt hr₀1))
    (tendsto_logPowerAntideriv_nhdsGT_zero hα)
  rw [sub_zero] at heq
  rw [heq]
  have hlog0 : 0 < Real.log (1 / r₀) := log_one_div_pos hr₀0 hr₀1
  have hneg : 1 - α = -(α - 1) := by ring
  rw [hneg, Real.rpow_neg hlog0.le, ← mul_inv]
  simp only [one_div]

/-- Subcritical divergence ($\alpha < 1$): for $\alpha < 1$ and $r_0 \in (0, 1)$, the excised
integral $\int_\varepsilon^{r_0} \frac{dr}{r (\log(1/r))^\alpha}$ diverges to $+\infty$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_intervalIntegral_logPowerRadialIntegrand_atTop_of_lt_one {α r₀ : ℝ}
    (hα : α < 1) (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    Tendsto (fun ε : ℝ => ∫ r in ε..r₀, logPowerRadialIntegrand α r) (𝓝[>] 0) atTop := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα
  have ht_rpow := (tendsto_rpow_atTop hpos).comp tendsto_log_one_div_nhdsGT_zero
  have ht_mul := Tendsto.const_mul_atTop (inv_pos.mpr hpos) ht_rpow
  have ht_full : Tendsto
      (fun ε : ℝ => (α - 1)⁻¹ * Real.log (1 / r₀) ^ (1 - α) +
        (1 - α)⁻¹ * Real.log (1 / ε) ^ (1 - α))
      (𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop ht_mul
  refine ht_full.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀0] with ε hε
  rw [intervalIntegral_logPowerRadialIntegrand_of_ne_one hα.ne hε.1 hε.2.le hr₀1]
  have h_inv_neg : -((α - 1)⁻¹) = (1 - α)⁻¹ := by rw [← inv_neg, neg_sub]
  calc
    (α - 1)⁻¹ * Real.log (1 / r₀) ^ (1 - α) + (1 - α)⁻¹ * Real.log (1 / ε) ^ (1 - α)
        = (α - 1)⁻¹ * Real.log (1 / r₀) ^ (1 - α) +
            (-((α - 1)⁻¹)) * Real.log (1 / ε) ^ (1 - α) := by rw [h_inv_neg]
    _ = (α - 1)⁻¹ * Real.log (1 / r₀) ^ (1 - α) -
          (α - 1)⁻¹ * Real.log (1 / ε) ^ (1 - α) := by ring

/-- Complete real-exponent integrability characterization near the puncture $0^+$: for any
$r_0 \in (0, 1)$ and $\alpha \in \mathbb{R}$, $(r (\log(1/r))^\alpha)^{-1}$ is Lebesgue integrable
on $(0, r_0]$ if and only if $\alpha > 1$. -/
theorem integrableOn_logPowerRadialIntegrand_iff {α r₀ : ℝ}
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    IntegrableOn (logPowerRadialIntegrand α) (Ioc 0 r₀) ↔ 1 < α := by
  constructor
  · intro hint
    by_contra hnot
    rcases (not_lt.mp hnot).lt_or_eq with hlt | rfl
    · exact not_integrableOn_Ioc_zero_of_tendsto_atTop hr₀0
        (tendsto_intervalIntegral_logPowerRadialIntegrand_atTop_of_lt_one hlt hr₀0 hr₀1) hint
    · refine not_integrableOn_inv_r_mul_log_inv hr₀0 hr₀1 ?_
      refine IntegrableOn.congr_fun hint (fun r _ => ?_) measurableSet_Ioc
      unfold logPowerRadialIntegrand
      rw [Real.rpow_one]
  · intro hα
    exact integrableOn_logPowerRadialIntegrand_of_one_lt hα hr₀0 hr₀1

/-- Explicit dichotomy specialization contrasting the integrable Poincaré exponent $\alpha = 2$
with the divergent logarithmic exponent $\alpha = 1$ on $(0, r_0]$. -/
theorem poincare_alpha_two_vs_one_dichotomy {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    IntegrableOn (logPowerRadialIntegrand 2) (Ioc 0 r₀) ∧
      ¬ IntegrableOn (logPowerRadialIntegrand 1) (Ioc 0 r₀) := by
  refine ⟨?_, ?_⟩
  · rw [integrableOn_logPowerRadialIntegrand_iff hr₀0 hr₀1]
    norm_num
  · rw [integrableOn_logPowerRadialIntegrand_iff hr₀0 hr₀1]
    norm_num

end AlgebraicGeometry.Arakelov.BurgosGreen.PoincareLogForm
