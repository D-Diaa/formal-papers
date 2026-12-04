module

public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Defs

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.Norm
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Schwarzian Inverse Identities, Liouville Stress Tensor, and Chartwise Projective Connections

This module develops three foundational components of projective structures on Riemann surfaces
under standard Lean axioms (`namespace Complex`):

1. **Schwarzian inverse and fractional-order identities**: the composition-inverse Schwarzian
   vanishing law (`Complex.schwarzian_eq_zero_of_comp_id`) and the local $m$-th root conformal
   weight identity $S(w^{1/m}) = (1 - m^{-2}) / (2 w^2)$
   (`Complex.schwarzian_zpow_inverse`, `Complex.schwarzian_pow_inverse`).
2. **Liouville stress-energy tensor and Schwarzian anomaly**: the Wirtinger stress tensor
   $T_\varphi = \partial_w^2 \varphi - \frac{1}{2}(\partial_w \varphi)^2$
   (`Complex.liouvilleStressTensor`), its holomorphic evaluation
   (`Complex.liouvilleStressTensor_of_analyticAt`), the log-metric Schwarzian identity
   $T_{\log |h'|^2} = S(h)$ (`Complex.liouvilleStressTensor_log_norm_sq`), the full conformal
   transformation anomaly (`Complex.liouvilleStressTensor_conformalTransform`), and the
   hyperbolic metric vanishing witness on the upper half-plane
   (`Complex.liouvilleStressTensor_hyperbolic_upperHalfPlane`).
3. **Chartwise projective connections on a Riemann surface**: `Complex.ChartProjectiveConnection`,
   holomorphic quadratic differentials on a regular locus `Complex.IsHolomorphicQuadDiffOn`,
   the difference quadratic differential `Complex.ChartProjectiveConnection.diffQuad`, the free
   and transitive affine action `Complex.ChartProjectiveConnection.addQuadDiff`, and nontrivial
   witnesses on `ℂ` (`Complex.euclideanProjectiveConnection`, `Complex.complexCoordQuadDiff`,
   `Complex.exists_distinct_chartProjectiveConnections`).

## Main declarations

* `Complex.schwarzian_eq_zero_of_comp_id`, `Complex.schwarzian_zpow_inverse`,
  `Complex.schwarzian_pow_inverse`.
* `Complex.liouvilleStressTensor`, `Complex.liouvilleStressTensor_def`,
  `Complex.liouvilleStressTensor_apply`, `Complex.liouvilleStressTensor_congr`,
  `Complex.liouvilleStressTensor_of_analyticAt`,
  `Complex.planarWirtingerDeriv_log_norm_sq`, `Complex.liouvilleStressTensor_log_norm_sq`,
  `Complex.liouvilleStressTensor_comp_analytic`, `Complex.liouvilleStressTensor_conformalTransform`,
  `Complex.liouvilleStressTensor_hyperbolic_upperHalfPlane`.
* `Complex.ChartProjectiveConnection`, `Complex.ChartProjectiveConnection.mk_coeff`,
  `Complex.ChartProjectiveConnection.cocycle_sub_eq`, `Complex.IsHolomorphicQuadDiffOn`,
  `Complex.isHolomorphicQuadDiffOn_def`, `Complex.isHolomorphicQuadDiffOn_iff`,
  `Complex.ChartProjectiveConnection.diffQuad`,
  `Complex.ChartProjectiveConnection.diffQuad_coeff_eq`,
  `Complex.ChartProjectiveConnection.isHolomorphicQuadDiffOn_diffQuad`,
  `Complex.ChartProjectiveConnection.addQuadDiff`,
  `Complex.ChartProjectiveConnection.diffQuad_addQuadDiff`,
  `Complex.ChartProjectiveConnection.addQuadDiff_diffQuad_coeff`,
  `Complex.ChartProjectiveConnection.addQuadDiff_eq_iff_on_reg`,
  `Complex.euclideanProjectiveConnection`, `Complex.complexCoordQuadDiff`,
  `Complex.exists_distinct_chartProjectiveConnections`.
-/

public section

noncomputable section

namespace Complex

open Filter Function IsManifold Set Topology
open scoped Manifold

/-! ### 1. Schwarzian Inverse and Fractional-Order Identities -/

section SchwarzianInverse

private lemma schwarzian_id_eq_zero (x : ℂ) : TauCeti.schwarzian id x = 0 := by
  have hid : (id : ℂ → ℂ) = fun y ↦ 1 * y + 0 := funext fun y ↦ by simp
  rw [hid]
  exact TauCeti.schwarzian_affine 1 0 x

/-- **Inverse Schwarzian identity**: if `f ∘ g = id` near `x` with `f` analytic at `g x`,
`g` analytic at `x`, and `deriv f (g x) ≠ 0`, then
`S(f)(g x) * (g'(x))^2 + S(g)(x) = 0`. -/
theorem schwarzian_eq_zero_of_comp_id {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) (hf' : deriv f (g x) ≠ 0)
    (hfg : (f ∘ g) =ᶠ[𝓝 x] id) :
    TauCeti.schwarzian f (g x) * deriv g x ^ 2 + TauCeti.schwarzian g x = 0 := by
  rw [← TauCeti.schwarzian_comp hf hg hf', hfg.schwarzian_eq, schwarzian_id_eq_zero]

/-- **Integer-power inverse Schwarzian identity**: if `g(z)^m = z` near `w` for a nonzero
integer `m` with `g` analytic at `w` and `g w ≠ 0`, then
`S(g)(w) = (1 - (m : ℂ)⁻¹ ^ 2) / (2 * w ^ 2)`. -/
theorem schwarzian_zpow_inverse {m : ℤ} (hm : m ≠ 0) {g : ℂ → ℂ} {w : ℂ}
    (hg : AnalyticAt ℂ g w) (hgw : g w ≠ 0) (hpow : (fun z ↦ g z ^ m) =ᶠ[𝓝 w] id) :
    TauCeti.schwarzian g w = (1 - ((m : ℂ)⁻¹) ^ 2) / (2 * w ^ 2) := by
  let f : ℂ → ℂ := fun y ↦ y ^ m
  have hf : AnalyticAt ℂ f (g w) := analyticAt_id.zpow (n := m) hgw
  have hf_deriv : deriv f (g w) = (m : ℂ) * g w ^ (m - 1) :=
    (hasDerivAt_zpow m (g w) (Or.inl hgw)).deriv
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hf_ne : deriv f (g w) ≠ 0 := by
    rw [hf_deriv]
    exact mul_ne_zero hm_ne (zpow_ne_zero _ hgw)
  have hfg_deriv : deriv (f ∘ g) w = 1 := by
    have hfun : (f ∘ g) =ᶠ[𝓝 w] id := hpow
    rw [hfun.deriv_eq, deriv_id w]
  have h_inv : deriv g w = ((m : ℂ) * g w ^ (m - 1))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, ← hf_deriv, ← deriv_comp w hf.differentiableAt hg.differentiableAt, hfg_deriv]
  have hgwm : g w ^ m = w := hpow.eq_of_nhds
  have hw_ne : w ≠ 0 := by
    rw [← hgwm]
    exact zpow_ne_zero m hgw
  have hS : TauCeti.schwarzian g w = -(TauCeti.schwarzian f (g w) * deriv g w ^ 2) :=
    eq_neg_of_add_eq_zero_right (schwarzian_eq_zero_of_comp_id hf hg hf_ne hpow)
  have hpow_rel : (g w) ^ 2 * (g w ^ (m - 1)) ^ 2 = w ^ 2 := by
    have h1 : (g w : ℂ) ^ (2 : ℤ) = g w ^ (2 : ℕ) := by norm_cast
    have h2 : (g w ^ (m - 1)) ^ (2 : ℕ) = g w ^ (2 * (m - 1)) := by
      rw [← zpow_natCast, ← zpow_mul]; ring_nf
    calc
      (g w) ^ 2 * (g w ^ (m - 1)) ^ 2
          = g w ^ (2 : ℤ) * g w ^ (2 * (m - 1)) := by rw [← h1, h2]
      _ = g w ^ (2 + 2 * (m - 1)) := (zpow_add₀ hgw _ _).symm
      _ = g w ^ (m * 2) := by ring_nf
      _ = (g w ^ m) ^ (2 : ℕ) := by rw [zpow_mul]; norm_cast
      _ = w ^ 2 := by rw [hgwm]
  rw [hS, TauCeti.schwarzian_zpow hm (g w), h_inv]
  calc
    -(((1 - (m : ℂ) ^ 2) / (2 * g w ^ 2)) * (((m : ℂ) * g w ^ (m - 1))⁻¹) ^ 2)
        = ((m : ℂ) ^ 2 - 1) / (2 * (m : ℂ) ^ 2 * ((g w) ^ 2 * (g w ^ (m - 1)) ^ 2)) := by
            ring
    _ = ((m : ℂ) ^ 2 - 1) / (2 * (m : ℂ) ^ 2 * w ^ 2) := by rw [hpow_rel]
    _ = (1 - ((m : ℂ)⁻¹) ^ 2) / (2 * w ^ 2) := by field_simp [hm_ne, hw_ne]

/-- **Natural-power inverse Schwarzian identity**: if `g(z)^m = z` near `w` for `m ≠ 0`
with `g` analytic at `w` and `g w ≠ 0`, then
`S(g)(w) = (1 - (m : ℂ)⁻¹ ^ 2) / (2 * w ^ 2)`. -/
theorem schwarzian_pow_inverse {m : ℕ} (hm : m ≠ 0) {g : ℂ → ℂ} {w : ℂ}
    (hg : AnalyticAt ℂ g w) (hgw : g w ≠ 0) (hpow : (fun z ↦ g z ^ m) =ᶠ[𝓝 w] id) :
    TauCeti.schwarzian g w = (1 - ((m : ℂ)⁻¹) ^ 2) / (2 * w ^ 2) := by
  have hm_int : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have hpow' : (fun z ↦ g z ^ (m : ℤ)) =ᶠ[𝓝 w] id := by
    simpa only [zpow_natCast] using hpow
  simpa using schwarzian_zpow_inverse hm_int hg hgw hpow'

end SchwarzianInverse

/-! ### 2. Liouville Stress-Energy Tensor and Schwarzian Conformal Anomaly -/

section LiouvilleStressTensor

/-- The **Liouville stress-energy tensor**
$T_\varphi(w) = \partial_w^2 \varphi(w) - \frac{1}{2} (\partial_w \varphi(w))^2$, expressed via
`Complex.planarWirtingerDeriv`. -/
def liouvilleStressTensor (φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  planarWirtingerDeriv (planarWirtingerDeriv φ) w - (1 / 2 : ℂ) * planarWirtingerDeriv φ w ^ 2

/-- Function-level unfolding of `Complex.liouvilleStressTensor`. -/
theorem liouvilleStressTensor_def (φ : ℂ → ℂ) :
    liouvilleStressTensor φ = fun w ↦
      planarWirtingerDeriv (planarWirtingerDeriv φ) w -
        (1 / 2 : ℂ) * planarWirtingerDeriv φ w ^ 2 := by rfl

/-- Pointwise evaluation of `Complex.liouvilleStressTensor`. -/
@[simp, grind =]
theorem liouvilleStressTensor_apply (φ : ℂ → ℂ) (w : ℂ) :
    liouvilleStressTensor φ w =
      planarWirtingerDeriv (planarWirtingerDeriv φ) w -
        (1 / 2 : ℂ) * planarWirtingerDeriv φ w ^ 2 := by rfl

/-- Germ invariance of `Complex.liouvilleStressTensor`. -/
theorem liouvilleStressTensor_congr {φ₁ φ₂ : ℂ → ℂ} {w : ℂ} (h : φ₁ =ᶠ[𝓝 w] φ₂) :
    liouvilleStressTensor φ₁ w = liouvilleStressTensor φ₂ w := by
  have hd : planarWirtingerDeriv φ₁ =ᶠ[𝓝 w] planarWirtingerDeriv φ₂ :=
    (eventually_eventually_nhds.mpr h).mono fun _ hz ↦
      Filter.EventuallyEq.planarWirtingerDeriv hz
  rw [liouvilleStressTensor_apply, liouvilleStressTensor_apply, hd.planarWirtingerDeriv,
    h.planarWirtingerDeriv]

/-- For a holomorphic function `φ` at `w`, `liouvilleStressTensor φ w` reduces to
`iteratedDeriv 2 φ w - (1 / 2) * (deriv φ w) ^ 2`. -/
theorem liouvilleStressTensor_of_analyticAt {φ : ℂ → ℂ} {w : ℂ} (hφ : AnalyticAt ℂ φ w) :
    liouvilleStressTensor φ w = iteratedDeriv 2 φ w - (1 / 2 : ℂ) * deriv φ w ^ 2 := by
  have hd : planarWirtingerDeriv φ =ᶠ[𝓝 w] deriv φ := by
    filter_upwards [hφ.eventually_analyticAt] with z hz
    exact planarWirtingerDeriv_of_differentiableAt hz.differentiableAt
  rw [liouvilleStressTensor_apply, hd.planarWirtingerDeriv,
    planarWirtingerDeriv_of_differentiableAt hφ.deriv.differentiableAt,
    planarWirtingerDeriv_of_differentiableAt hφ.differentiableAt,
    iteratedDeriv_succ, iteratedDeriv_one]

private def realConjLinearCLM (α β : ℂ) : ℂ →L[ℝ] ℂ where
  toFun v := α * v + β * star v
  map_add' u v := by simp only [star_add]; ring
  map_smul' r v := by simp [Complex.real_smul]; ring
  cont := (continuous_const.mul continuous_id).add (continuous_const.mul continuous_conj)

private lemma realConjLinearCLM_apply (α β v : ℂ) :
    realConjLinearCLM α β v = α * v + β * star v := rfl

private lemma planarWirtingerDeriv_of_fderiv_linear {f : ℂ → ℂ} {z : ℂ} (α β : ℂ)
    (hf : HasFDerivAt f (realConjLinearCLM α β) z) :
    planarWirtingerDeriv f z = α := by
  rw [planarWirtingerDeriv_eq_fderiv, hf.fderiv]
  simp only [realConjLinearCLM_apply, mul_one, Complex.star_def, map_one, Complex.conj_I,
    mul_neg]
  ring_nf
  simp only [I_sq]
  ring

private lemma planarWirtingerDeriv_mul {F₁ F₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ F₁ z) (h₂ : DifferentiableAt ℝ F₂ z) :
    planarWirtingerDeriv (fun w ↦ F₁ w * F₂ w) z =
      planarWirtingerDeriv F₁ z * F₂ z + F₁ z * planarWirtingerDeriv F₂ z := by
  have hmul : HasFDerivAt (fun w ↦ F₁ w * F₂ w)
      (F₁ z • fderiv ℝ F₂ z + F₂ z • fderiv ℝ F₁ z) z :=
    h₁.hasFDerivAt.mul h₂.hasFDerivAt
  rw [planarWirtingerDeriv_eq_fderiv, hmul.fderiv, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma contDiffAt_planarWirtingerDeriv {φ : ℂ → ℂ} {y : ℂ} (hφ : ContDiffAt ℝ 2 φ y) :
    DifferentiableAt ℝ (planarWirtingerDeriv φ) y := by
  have hfderiv : ContDiffAt ℝ 1 (fderiv ℝ φ) y :=
    hφ.fderiv_right (m := 1) (by norm_num)
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) y := hfderiv.differentiableAt one_ne_zero
  have hfun : planarWirtingerDeriv φ =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ φ w 1 - I * fderiv ℝ φ w I) :=
    funext (planarWirtingerDeriv_eq_fderiv φ)
  rw [hfun]
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w 1) y :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).differentiableAt.comp y hd_fderiv
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w I) y :=
    (ContinuousLinearMap.apply ℝ ℂ I).differentiableAt.comp y hd_fderiv
  exact (h1.sub (hI.const_mul I)).const_mul (2 : ℂ)⁻¹

private lemma eventually_differentiableAt_of_contDiffAt {φ : ℂ → ℂ} {y : ℂ}
    (hφ : ContDiffAt ℝ 2 φ y) :
    ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ φ w :=
  (hφ.eventually (by norm_num)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)

private lemma hasFDerivAt_log_norm_sq {u₀ : ℂ} (hu₀ : u₀ ≠ 0) :
    HasFDerivAt (fun u : ℂ ↦ ((Real.log (‖u‖ ^ 2) : ℝ) : ℂ))
      (realConjLinearCLM u₀⁻¹ (star u₀)⁻¹) u₀ := by
  have hns : u₀.re ^ 2 + u₀.im ^ 2 = ‖u₀‖ ^ 2 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hnormSq_pos : 0 < u₀.re ^ 2 + u₀.im ^ 2 := by
    rw [hns]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu₀)
  have hsq : HasFDerivAt (fun u : ℂ ↦ u.re ^ 2 + u.im ^ 2)
      (((2 : ℕ) • u₀.re ^ 1) • Complex.reCLM + ((2 : ℕ) • u₀.im ^ 1) • Complex.imCLM) u₀ :=
    (Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2)
  have hcoe : HasFDerivAt (fun u : ℂ ↦ ((Real.log (u.re ^ 2 + u.im ^ 2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((u₀.re ^ 2 + u₀.im ^ 2)⁻¹ •
        (((2 : ℕ) • u₀.re ^ 1) • Complex.reCLM + ((2 : ℕ) • u₀.im ^ 1) • Complex.imCLM))) u₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp u₀ (hsq.log hnormSq_pos.ne')
  have hfun : (fun u : ℂ ↦ ((Real.log (u.re ^ 2 + u.im ^ 2) : ℝ) : ℂ)) =
      fun u : ℂ ↦ ((Real.log (‖u‖ ^ 2) : ℝ) : ℂ) := by
    funext u
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  rw [hfun] at hcoe
  refine hcoe.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply, add_apply,
    smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, realConjLinearCLM_apply, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat]
  have hden : (u₀.re : ℂ) ^ 2 + (u₀.im : ℂ) ^ 2 = u₀ * star u₀ := by
    have h0 : ((u₀.re ^ 2 + u₀.im ^ 2 : ℝ) : ℂ) = u₀ * star u₀ := by
      rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.star_def, Complex.mul_conj]
    simpa only [Complex.ofReal_add, Complex.ofReal_pow] using h0
  have hstar_ne : star u₀ ≠ 0 := star_ne_zero.mpr hu₀
  have h2 : (2 : ℂ) * (u₀.re : ℂ) * (v.re : ℂ) + 2 * (u₀.im : ℂ) * (v.im : ℂ) =
      star u₀ * v + u₀ * star v := by
    simp only [Complex.star_def]
    apply Complex.ext <;> simp <;> ring
  push_cast
  rw [hden]
  calc
    (u₀ * star u₀)⁻¹ * ((2 * (u₀.re : ℂ) * (v.re : ℂ)) + 2 * (u₀.im : ℂ) * (v.im : ℂ))
        = (u₀ * star u₀)⁻¹ * (star u₀ * v + u₀ * star v) := by rw [h2]
    _ = u₀⁻¹ * v + (star u₀)⁻¹ * star v := by
        field_simp [hu₀, hstar_ne]

/-- **Wirtinger derivative of the log-norm-squared** of a nonvanishing analytic function `h`:
$\partial_z \log |h(z)|^2 = h'(z) / h(z)$. -/
theorem planarWirtingerDeriv_log_norm_sq {h : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hhz : h z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ ((Real.log (‖h w‖ ^ 2) : ℝ) : ℂ)) z = deriv h z / h z := by
  have hlog := (hasFDerivAt_log_norm_sq hhz).comp z
    (hh.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hlin : (realConjLinearCLM (h z)⁻¹ (star (h z))⁻¹).comp (fderiv ℝ h z) =
      realConjLinearCLM (deriv h z / h z) (star (deriv h z / h z)) := by
    ext v
    have hfd : fderiv ℝ h z v = deriv h z * v := by
      have h1 : HasFDerivAt h ((fderiv ℂ h z).restrictScalars ℝ) z :=
        hh.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [h1.fderiv, ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul]
      ring
    simp only [ContinuousLinearMap.comp_apply, realConjLinearCLM_apply, hfd, map_div₀, star_mul,
      Complex.star_def]
    ring
  rw [hlin] at hlog
  exact planarWirtingerDeriv_of_fderiv_linear (deriv h z / h z) (star (deriv h z / h z)) hlog

/-- **Log-metric Schwarzian identity**: for `g` analytic at `z` with `deriv g z ≠ 0`, the
Liouville stress-energy tensor of $\log |g'|^2$ equals the Schwarzian derivative $S(g)(z)$. -/
theorem liouvilleStressTensor_log_norm_sq {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hg' : deriv g z ≠ 0) :
    liouvilleStressTensor (fun w ↦ ((Real.log (‖deriv g w‖ ^ 2) : ℝ) : ℂ)) z =
      TauCeti.schwarzian g z := by
  have hev : planarWirtingerDeriv (fun w ↦ ((Real.log (‖deriv g w‖ ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      logDeriv (deriv g) := by
    filter_upwards [hg.deriv.eventually_analyticAt, hg.deriv.continuousAt.eventually_ne hg']
      with w hw hwn
    rw [planarWirtingerDeriv_log_norm_sq hw hwn, logDeriv_apply]
  have hlogd : DifferentiableAt ℂ (logDeriv (deriv g)) z :=
    hg.deriv.deriv.differentiableAt.div hg.deriv.differentiableAt hg'
  rw [liouvilleStressTensor_apply, hev.planarWirtingerDeriv, hev.eq_of_nhds,
    planarWirtingerDeriv_of_differentiableAt hlogd,
    TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hg hg']
  ring

/-- Holomorphic composition rule for `liouvilleStressTensor`: if `φ` is `C^2` (real) at `g z`
and `g` is analytic at `z`, then
$T_{\varphi \circ g}(z) = T_\varphi(g(z)) (g'(z))^2 + \partial_w \varphi(g(z))\, g''(z)$. -/
theorem liouvilleStressTensor_comp_analytic {φ g : ℂ → ℂ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ (g z)) (hg : AnalyticAt ℂ g z) :
    liouvilleStressTensor (φ ∘ g) z =
      liouvilleStressTensor φ (g z) * deriv g z ^ 2 +
        planarWirtingerDeriv φ (g z) * iteratedDeriv 2 g z := by
  have hφ_ev := eventually_differentiableAt_of_contDiffAt hφ
  have hev_d : planarWirtingerDeriv (φ ∘ g) =ᶠ[𝓝 z]
      fun w ↦ planarWirtingerDeriv φ (g w) * deriv g w := by
    filter_upwards [hg.continuousAt.eventually hφ_ev, hg.eventually_analyticAt] with w hφw hgw
    rw [planarWirtingerDeriv_comp hφw (hgw.differentiableAt.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt hgw.differentiableAt,
      planarWirtingerDerivBar_of_differentiableAt hgw.differentiableAt, map_zero, mul_zero,
      add_zero]
  have hdw_diff : DifferentiableAt ℝ (planarWirtingerDeriv φ) (g z) :=
    contDiffAt_planarWirtingerDeriv hφ
  have hg_diff : DifferentiableAt ℝ g z := hg.differentiableAt.restrictScalars ℝ
  have h1 : DifferentiableAt ℝ (fun w ↦ planarWirtingerDeriv φ (g w)) z := hdw_diff.comp z hg_diff
  have h2 : DifferentiableAt ℝ (deriv g) z := hg.deriv.differentiableAt.restrictScalars ℝ
  have hd_comp : planarWirtingerDeriv (fun w ↦ planarWirtingerDeriv φ (g w)) z =
      planarWirtingerDeriv (planarWirtingerDeriv φ) (g z) * deriv g z := by
    change planarWirtingerDeriv ((planarWirtingerDeriv φ) ∘ g) z = _
    rw [planarWirtingerDeriv_comp hdw_diff hg_diff,
      planarWirtingerDeriv_of_differentiableAt hg.differentiableAt,
      planarWirtingerDerivBar_of_differentiableAt hg.differentiableAt, map_zero, mul_zero,
      add_zero]
  have hd_g2 : planarWirtingerDeriv (deriv g) z = iteratedDeriv 2 g z := by
    rw [planarWirtingerDeriv_of_differentiableAt hg.deriv.differentiableAt,
      iteratedDeriv_succ, iteratedDeriv_one]
  rw [liouvilleStressTensor_apply, hev_d.planarWirtingerDeriv, hev_d.eq_of_nhds,
    planarWirtingerDeriv_mul h1 h2, hd_comp, hd_g2, liouvilleStressTensor_apply]
  ring

/-- **Conformal transformation law (Schwarzian anomaly) for the Liouville stress-energy tensor**:
for any real-$C^2$ field $\varphi$ at $g(z)$ and any locally biholomorphic map $g$ at $z$
($g$ analytic at $z$, $g'(z) \ne 0$), setting $\tilde{\varphi}(w) = \varphi(g(w)) + \log |g'(w)|^2$
yields $T_{\tilde{\varphi}}(z) = T_\varphi(g(z))\,(g'(z))^2 + S(g)(z)$. -/
theorem liouvilleStressTensor_conformalTransform {φ g : ℂ → ℂ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ (g z)) (hg : AnalyticAt ℂ g z) (hg' : deriv g z ≠ 0) :
    liouvilleStressTensor (fun w ↦ φ (g w) + ((Real.log (‖deriv g w‖ ^ 2) : ℝ) : ℂ)) z =
      liouvilleStressTensor φ (g z) * deriv g z ^ 2 + TauCeti.schwarzian g z := by
  let u : ℂ → ℂ := φ ∘ g
  let v : ℂ → ℂ := fun w ↦ ((Real.log (‖deriv g w‖ ^ 2) : ℝ) : ℂ)
  have hφ_ev := eventually_differentiableAt_of_contDiffAt hφ
  have hu_diff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w := by
    filter_upwards [hg.continuousAt.eventually hφ_ev, hg.eventually_analyticAt] with w hφw hgw
    exact hφw.comp w (hgw.differentiableAt.restrictScalars ℝ)
  have hv_diff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ v w := by
    filter_upwards [hg.deriv.eventually_analyticAt, hg.deriv.continuousAt.eventually_ne hg']
      with w hw hwn
    exact (hasFDerivAt_log_norm_sq hwn).differentiableAt.comp w
      (hw.differentiableAt.restrictScalars ℝ)
  have hev_sum : planarWirtingerDeriv (fun w ↦ u w + v w) =ᶠ[𝓝 z]
      fun w ↦ planarWirtingerDeriv u w + planarWirtingerDeriv v w := by
    filter_upwards [hu_diff, hv_diff] with w huw hvw
    exact planarWirtingerDeriv_add huw hvw
  have hdu_diff : DifferentiableAt ℝ (planarWirtingerDeriv u) z := by
    have hev_u : planarWirtingerDeriv u =ᶠ[𝓝 z]
        fun w ↦ planarWirtingerDeriv φ (g w) * deriv g w := by
      filter_upwards [hg.continuousAt.eventually hφ_ev, hg.eventually_analyticAt] with w hφw hgw
      rw [planarWirtingerDeriv_comp hφw (hgw.differentiableAt.restrictScalars ℝ),
        planarWirtingerDeriv_of_differentiableAt hgw.differentiableAt,
        planarWirtingerDerivBar_of_differentiableAt hgw.differentiableAt, map_zero, mul_zero,
        add_zero]
    exact (((contDiffAt_planarWirtingerDeriv hφ).comp z
      (hg.differentiableAt.restrictScalars ℝ)).mul
        (hg.deriv.differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq hev_u
  have hdv_diff : DifferentiableAt ℝ (planarWirtingerDeriv v) z := by
    have hev_v : planarWirtingerDeriv v =ᶠ[𝓝 z] logDeriv (deriv g) := by
      filter_upwards [hg.deriv.eventually_analyticAt, hg.deriv.continuousAt.eventually_ne hg']
        with w hw hwn
      rw [planarWirtingerDeriv_log_norm_sq hw hwn, logDeriv_apply]
    exact (hg.deriv.deriv.differentiableAt.div hg.deriv.differentiableAt
      hg').restrictScalars ℝ |>.congr_of_eventuallyEq hev_v
  have hdu_val : planarWirtingerDeriv u z = planarWirtingerDeriv φ (g z) * deriv g z := by
    rw [planarWirtingerDeriv_comp hφ_ev.self_of_nhds (hg.differentiableAt.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt hg.differentiableAt,
      planarWirtingerDerivBar_of_differentiableAt hg.differentiableAt, map_zero, mul_zero,
      add_zero]
  have hdv_val : planarWirtingerDeriv v z = iteratedDeriv 2 g z / deriv g z := by
    rw [planarWirtingerDeriv_log_norm_sq hg.deriv hg', iteratedDeriv_succ, iteratedDeriv_one]
  have hcross : planarWirtingerDeriv u z * planarWirtingerDeriv v z =
      planarWirtingerDeriv φ (g z) * iteratedDeriv 2 g z := by
    rw [hdu_val, hdv_val]
    field_simp [hg']
  have hadd : liouvilleStressTensor (fun w ↦ u w + v w) z =
      liouvilleStressTensor u z + liouvilleStressTensor v z -
        planarWirtingerDeriv u z * planarWirtingerDeriv v z := by
    rw [liouvilleStressTensor_apply, hev_sum.planarWirtingerDeriv, hev_sum.eq_of_nhds,
      planarWirtingerDeriv_add hdu_diff hdv_diff, liouvilleStressTensor_apply,
      liouvilleStressTensor_apply]
    ring
  change liouvilleStressTensor (fun w ↦ u w + v w) z = _
  rw [hadd, liouvilleStressTensor_comp_analytic hφ hg, liouvilleStressTensor_log_norm_sq hg hg',
    hcross]
  ring

/-- **Poincaré metric witness**: on the upper half-plane $\mathrm{Im}\,z > 0$, the hyperbolic
conformal density $\varphi_{\mathbb{H}}(z) = -2 \log \mathrm{Im}\,z$ has vanishing Liouville
stress-energy tensor $T_{\varphi_{\mathbb{H}}}(z) = 0$. -/
theorem liouvilleStressTensor_hyperbolic_upperHalfPlane {z : ℂ} (hz : 0 < z.im) :
    liouvilleStressTensor (fun w : ℂ ↦ ((-2 * Real.log w.im : ℝ) : ℂ)) z = 0 := by
  let φ : ℂ → ℂ := fun w ↦ ((-2 * Real.log w.im : ℝ) : ℂ)
  have him_deriv (w : ℂ) (hw : 0 < w.im) :
      planarWirtingerDeriv φ w = I / (w.im : ℂ) := by
    have hlog : HasDerivAt Real.log w.im⁻¹ w.im := Real.hasDerivAt_log hw.ne'
    have hcoe : HasFDerivAt φ
        (Complex.ofRealCLM.comp ((-2 : ℝ) • (w.im⁻¹ • Complex.imCLM))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w
        ((hlog.comp_hasFDerivAt w Complex.imCLM.hasFDerivAt).const_mul (-2 : ℝ))
    rw [planarWirtingerDeriv_eq_fderiv, hcoe.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply,
      Complex.imCLM_apply, smul_eq_mul, Complex.one_im, mul_zero, Complex.I_im, mul_one,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_inv,
      Complex.ofReal_zero]
    field_simp [show (w.im : ℂ) ≠ 0 by exact_mod_cast hw.ne']
    ring
  have hev : planarWirtingerDeriv φ =ᶠ[𝓝 z] fun w : ℂ ↦ I / (w.im : ℂ) :=
    Filter.Eventually.mono
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) fun _ hw ↦
        him_deriv _ hw
  have hcoe_im : HasFDerivAt (fun w : ℂ ↦ ((w.im⁻¹ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((-(z.im ^ 2)⁻¹) • Complex.imCLM)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      ((hasDerivAt_inv hz.ne').comp_hasFDerivAt z Complex.imCLM.hasFDerivAt)
  have hmul_I : HasFDerivAt (fun w : ℂ ↦ I / (w.im : ℂ))
      (I • (Complex.ofRealCLM.comp ((-(z.im ^ 2)⁻¹) • Complex.imCLM))) z := by
    have hfun : (fun w : ℂ ↦ I / (w.im : ℂ)) = fun w : ℂ ↦ I * ((w.im⁻¹ : ℝ) : ℂ) := by
      funext w; rw [div_eq_mul_inv, Complex.ofReal_inv]
    rw [hfun]
    exact hcoe_im.const_mul I
  have hd2 : planarWirtingerDeriv (planarWirtingerDeriv φ) z = -1 / (2 * (z.im : ℂ) ^ 2) := by
    rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_eq_fderiv, hmul_I.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Complex.one_im, mul_zero, Complex.I_im, mul_one,
      Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_zero]
    ring_nf
    simp only [I_sq]
    ring
  rw [liouvilleStressTensor_apply, hd2, him_deriv z hz]
  have hz_ne : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  field_simp [hz_ne]
  simp [I_sq]

end LiouvilleStressTensor

/-! ### 3. Chartwise Projective Connections and Affine Torsor over Quadratic Differentials -/

section ChartProjectiveConnection

open TauCeti.RiemannSurface

/-- A **chartwise holomorphic projective connection** on a regular locus `reg : Set X` of a
complex-charted space `X`, assigning to each chart `e` a coefficient function `coeff e : ℂ → ℂ`
holomorphic on `e (e.source ∩ reg)` and transforming by the Schwarzian cocycle
$R_{e'}(e'(x)) = R_e(e(x))\, ((e \circ (e')^{-1})'(e'(x)))^2 + S(e \circ (e')^{-1})(e'(x))$. -/
@[ext]
structure ChartProjectiveConnection (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    (reg : Set X) where
  /-- Local chart coefficient function in each chart `e : OpenPartialHomeomorph X ℂ`. -/
  coeff : OpenPartialHomeomorph X ℂ → ℂ → ℂ
  /-- Analyticity of each chart coefficient on the image of `e.source ∩ reg`. -/
  analyticOn :
    ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ reg, AnalyticAt ℂ (coeff e) (e x)
  /-- Schwarzian cocycle transformation law on chart overlaps intersecting `reg`. -/
  cocycle :
    ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ e' ∈ maximalAtlas 𝓘(ℂ) 1 X,
      ∀ x ∈ e.source ∩ e'.source ∩ reg,
        coeff e' (e' x) =
          coeff e (e x) * deriv (e ∘ e'.symm) (e' x) ^ 2 +
            TauCeti.schwarzian (e ∘ e'.symm) (e' x)

/-- Field projection `coeff` from `ChartProjectiveConnection.mk`. -/
@[simp]
theorem ChartProjectiveConnection.mk_coeff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {reg : Set X} (coeff : OpenPartialHomeomorph X ℂ → ℂ → ℂ)
    (ha : ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ reg, AnalyticAt ℂ (coeff e) (e x))
    (hc : ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ e' ∈ maximalAtlas 𝓘(ℂ) 1 X,
      ∀ x ∈ e.source ∩ e'.source ∩ reg,
        coeff e' (e' x) = coeff e (e x) * deriv (e ∘ e'.symm) (e' x) ^ 2 +
          TauCeti.schwarzian (e ∘ e'.symm) (e' x)) :
    (⟨coeff, ha, hc⟩ : ChartProjectiveConnection X reg).coeff = coeff := by rfl

section GeneralSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {reg : Set X}

/-- **Difference cocycle law**: the difference of two projective connections cancels the
Schwarzian cocycle term and transforms as a quadratic differential on `reg`. -/
theorem ChartProjectiveConnection.cocycle_sub_eq
    (R₁ R₂ : ChartProjectiveConnection X reg) {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {x : X} (hx : x ∈ e.source ∩ e'.source ∩ reg) :
    R₁.coeff e' (e' x) - R₂.coeff e' (e' x) =
      (R₁.coeff e (e x) - R₂.coeff e (e x)) * deriv (e ∘ e'.symm) (e' x) ^ 2 := by
  rw [R₁.cocycle e he e' he' x hx, R₂.cocycle e he e' he' x hx]
  ring

/-- A `QuadraticDifferential X` is **holomorphic on `reg`** if its chart coefficient
`q.coeff e` is complex-analytic at `e x` for every maximal chart `e` and every `x ∈ e.source ∩ reg`.
-/
def IsHolomorphicQuadDiffOn (q : QuadraticDifferential X) (reg : Set X) : Prop :=
  ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ reg, AnalyticAt ℂ (q.coeff e) (e x)

/-- Definitional formula for `Complex.IsHolomorphicQuadDiffOn`. -/
theorem isHolomorphicQuadDiffOn_def (q : QuadraticDifferential X) (reg : Set X) :
    IsHolomorphicQuadDiffOn q reg =
      (∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ reg, AnalyticAt ℂ (q.coeff e) (e x)) := by
  rfl

/-- Characterization of `Complex.IsHolomorphicQuadDiffOn`. -/
@[simp, grind =]
theorem isHolomorphicQuadDiffOn_iff {q : QuadraticDifferential X} {reg : Set X} :
    IsHolomorphicQuadDiffOn q reg ↔
      ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ reg, AnalyticAt ℂ (q.coeff e) (e x) := by
  rfl

/-- The zero quadratic differential is holomorphic on every `reg`. -/
theorem isHolomorphicQuadDiffOn_zero (reg : Set X) :
    IsHolomorphicQuadDiffOn (0 : QuadraticDifferential X) reg := by
  intro e _ x _
  rw [QuadraticDifferential.coeff_zero]
  exact analyticAt_const

/-- Holomorphic quadratic differentials on `reg` are closed under addition. -/
theorem IsHolomorphicQuadDiffOn.add {q₁ q₂ : QuadraticDifferential X} {reg : Set X}
    (h₁ : IsHolomorphicQuadDiffOn q₁ reg) (h₂ : IsHolomorphicQuadDiffOn q₂ reg) :
    IsHolomorphicQuadDiffOn (q₁ + q₂) reg := by
  intro e he x hx
  rw [QuadraticDifferential.coeff_add]
  exact (h₁ e he x hx).add (h₂ e he x hx)

/-- Holomorphic quadratic differentials on `reg` are closed under negation. -/
theorem IsHolomorphicQuadDiffOn.neg {q : QuadraticDifferential X} {reg : Set X}
    (h : IsHolomorphicQuadDiffOn q reg) : IsHolomorphicQuadDiffOn (-q) reg := by
  intro e he x hx
  rw [QuadraticDifferential.coeff_neg]
  exact (h e he x hx).neg

/-- Holomorphic quadratic differentials on `reg` are closed under subtraction. -/
theorem IsHolomorphicQuadDiffOn.sub {q₁ q₂ : QuadraticDifferential X} {reg : Set X}
    (h₁ : IsHolomorphicQuadDiffOn q₁ reg) (h₂ : IsHolomorphicQuadDiffOn q₂ reg) :
    IsHolomorphicQuadDiffOn (q₁ - q₂) reg := by
  intro e he x hx
  rw [QuadraticDifferential.coeff_sub]
  exact (h₁ e he x hx).sub (h₂ e he x hx)

/-- Holomorphic quadratic differentials on `reg` are closed under constant scalar multiplication. -/
theorem IsHolomorphicQuadDiffOn.const_smul {q : QuadraticDifferential X} {reg : Set X}
    (h : IsHolomorphicQuadDiffOn q reg) (c : ℂ) :
    IsHolomorphicQuadDiffOn (c • q) reg := by
  intro e he x hx
  rw [QuadraticDifferential.coeff_const_smul]
  exact analyticAt_const.mul (h e he x hx)

/-- **Affine action of holomorphic quadratic differentials on projective connections**: adding
`q` with `IsHolomorphicQuadDiffOn q reg` to `R` preserves analyticity and the Schwarzian cocycle
on `reg`. -/
def ChartProjectiveConnection.addQuadDiff (R : ChartProjectiveConnection X reg)
    (q : QuadraticDifferential X) (hq : IsHolomorphicQuadDiffOn q reg) :
    ChartProjectiveConnection X reg where
  coeff e z := R.coeff e z + q.coeff e z
  analyticOn e he x hx := (R.analyticOn e he x hx).add (hq e he x hx)
  cocycle e he e' he' x hx := by
    rw [R.cocycle e he e' he' x hx,
      q.coeff_eq_coeff_mul_deriv_sq he he' hx.1.1 hx.1.2]
    ring

/-- Chart coefficient evaluation for `ChartProjectiveConnection.addQuadDiff`. -/
@[simp, grind =]
theorem ChartProjectiveConnection.addQuadDiff_coeff (R : ChartProjectiveConnection X reg)
    (q : QuadraticDifferential X) (hq : IsHolomorphicQuadDiffOn q reg)
    (e : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    (R.addQuadDiff q hq).coeff e z = R.coeff e z + q.coeff e z := by rfl

/-- Adding the zero quadratic differential leaves a projective connection unchanged. -/
@[simp]
theorem ChartProjectiveConnection.addQuadDiff_zero (R : ChartProjectiveConnection X reg) :
    R.addQuadDiff 0 (isHolomorphicQuadDiffOn_zero reg) = R := by
  ext e z
  simp

/-- Compatibility of `ChartProjectiveConnection.addQuadDiff` with addition of quadratic
differentials. -/
theorem ChartProjectiveConnection.addQuadDiff_add (R : ChartProjectiveConnection X reg)
    {q₁ q₂ : QuadraticDifferential X} (h₁ : IsHolomorphicQuadDiffOn q₁ reg)
    (h₂ : IsHolomorphicQuadDiffOn q₂ reg) :
    R.addQuadDiff (q₁ + q₂) (h₁.add h₂) = (R.addQuadDiff q₁ h₁).addQuadDiff q₂ h₂ := by
  ext e z
  simp [add_assoc]

/-- **Difference quadratic differential** $R_1 - R_2$ of two chartwise projective connections on
`reg`, glued from the preferred chart `chartAt ℂ x` at each $x \in \mathrm{reg}$ and vanishing
outside `reg`. -/
def ChartProjectiveConnection.diffQuad (R₁ R₂ : ChartProjectiveConnection X reg) :
    QuadraticDifferential X :=
  fun x ↦
    @ite _ (x ∈ reg) (Classical.propDecidable _)
      ((R₁.coeff (chartAt ℂ x) (chartAt ℂ x x) - R₂.coeff (chartAt ℂ x) (chartAt ℂ x x)) •
        OneForm.sq (mvfderiv 𝓘(ℂ) (chartAt ℂ x)) x)
      0

/-- Definitional formula for `ChartProjectiveConnection.diffQuad`. -/
theorem ChartProjectiveConnection.diffQuad_def (R₁ R₂ : ChartProjectiveConnection X reg) :
    R₁.diffQuad R₂ = fun x ↦
      @ite _ (x ∈ reg) (Classical.propDecidable _)
        ((R₁.coeff (chartAt ℂ x) (chartAt ℂ x x) - R₂.coeff (chartAt ℂ x) (chartAt ℂ x x)) •
          OneForm.sq (mvfderiv 𝓘(ℂ) (chartAt ℂ x)) x)
        0 := by rfl

/-- Evaluation of `ChartProjectiveConnection.diffQuad` at a point `x ∈ reg`. -/
theorem ChartProjectiveConnection.diffQuad_apply_of_mem
    (R₁ R₂ : ChartProjectiveConnection X reg) {x : X} (hx : x ∈ reg) :
    (R₁.diffQuad R₂) x =
      (R₁.coeff (chartAt ℂ x) (chartAt ℂ x x) - R₂.coeff (chartAt ℂ x) (chartAt ℂ x x)) •
        OneForm.sq (mvfderiv 𝓘(ℂ) (chartAt ℂ x)) x := by
  classical
  rw [ChartProjectiveConnection.diffQuad_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Evaluation of `ChartProjectiveConnection.diffQuad` at a point `x ∉ reg`. -/
theorem ChartProjectiveConnection.diffQuad_apply_of_notMem
    (R₁ R₂ : ChartProjectiveConnection X reg) {x : X} (hx : x ∉ reg) :
    (R₁.diffQuad R₂) x = 0 := by
  classical
  rw [ChartProjectiveConnection.diffQuad_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim

/-- `R.diffQuad R = 0`. -/
@[simp]
theorem ChartProjectiveConnection.diffQuad_self (R : ChartProjectiveConnection X reg) :
    R.diffQuad R = 0 := by
  funext x
  by_cases hx : x ∈ reg
  · simp [R.diffQuad_apply_of_mem R hx]
  · simp [R.diffQuad_apply_of_notMem R hx]

/-- Antisymmetry `R₁.diffQuad R₂ = -(R₂.diffQuad R₁)`. -/
theorem ChartProjectiveConnection.diffQuad_neg (R₁ R₂ : ChartProjectiveConnection X reg) :
    R₁.diffQuad R₂ = -(R₂.diffQuad R₁) := by
  funext x
  by_cases hx : x ∈ reg
  · simp only [Pi.neg_apply, R₁.diffQuad_apply_of_mem R₂ hx, R₂.diffQuad_apply_of_mem R₁ hx,
      ← neg_smul, neg_sub]
  · simp [R₁.diffQuad_apply_of_notMem R₂ hx, R₂.diffQuad_apply_of_notMem R₁ hx]

/-- Additive cocycle `R₁.diffQuad R₂ + R₂.diffQuad R₃ = R₁.diffQuad R₃`. -/
theorem ChartProjectiveConnection.diffQuad_add (R₁ R₂ R₃ : ChartProjectiveConnection X reg) :
    R₁.diffQuad R₂ + R₂.diffQuad R₃ = R₁.diffQuad R₃ := by
  funext x
  by_cases hx : x ∈ reg
  · simp only [Pi.add_apply, R₁.diffQuad_apply_of_mem R₂ hx, R₂.diffQuad_apply_of_mem R₃ hx,
      R₁.diffQuad_apply_of_mem R₃ hx, ← add_smul, sub_add_sub_cancel]
  · simp [R₁.diffQuad_apply_of_notMem R₂ hx, R₂.diffQuad_apply_of_notMem R₃ hx,
      R₁.diffQuad_apply_of_notMem R₃ hx]

end GeneralSurface

section ManifoldSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {reg : Set X}

/-- **Chart coefficient identity for `diffQuad`**: in every maximal chart `e` at any
$x \in e.\mathrm{source} \cap \mathrm{reg}$, `(R₁.diffQuad R₂).coeff e (e x)` equals
`R₁.coeff e (e x) - R₂.coeff e (e x)`. -/
theorem ChartProjectiveConnection.diffQuad_coeff_eq
    (R₁ R₂ : ChartProjectiveConnection X reg) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ e.source ∩ reg) :
    (R₁.diffQuad R₂).coeff e (e x) = R₁.coeff e (e x) - R₂.coeff e (e x) := by
  let e₀ := chartAt ℂ x
  have he₀ : e₀ ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have hx₀ : x ∈ e₀.source := mem_chart_source ℂ x
  have hde := OneForm.mvfderiv_eq_deriv_smul (f := e₀) he hx.1
  have hsq : OneForm.sq (mvfderiv 𝓘(ℂ) e₀) x =
      (deriv (e₀ ∘ e.symm) (e x)) ^ 2 • OneForm.sq (mvfderiv 𝓘(ℂ) e) x :=
    ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
      simp only [OneForm.sq_apply, hde, smul_apply, smul_eq_mul]; ring
  rw [QuadraticDifferential.coeff_eq_iff _ he hx.1, R₁.diffQuad_apply_of_mem R₂ hx.2,
    ChartProjectiveConnection.cocycle_sub_eq R₁ R₂ he₀ he ⟨⟨hx₀, hx.1⟩, hx.2⟩, hsq, mul_smul]

/-- Germ equality of `(R₁.diffQuad R₂).coeff e` with `R₁.coeff e - R₂.coeff e` when `reg` is
open. -/
theorem ChartProjectiveConnection.diffQuad_coeff_eventuallyEq
    (R₁ R₂ : ChartProjectiveConnection X reg) (hreg : IsOpen reg)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {x : X} (hx : x ∈ e.source ∩ reg) :
    (R₁.diffQuad R₂).coeff e =ᶠ[𝓝 (e x)] fun z ↦ R₁.coeff e z - R₂.coeff e z := by
  have hx_t : e x ∈ e.target := e.map_source hx.1
  have hcont : ContinuousAt e.symm (e x) := e.continuousAt_symm hx_t
  have hsrc : e.symm (e x) ∈ e.source ∩ reg := by rwa [e.left_inv hx.1]
  filter_upwards [e.open_target.mem_nhds hx_t,
    hcont.preimage_mem_nhds ((e.open_source.inter hreg).mem_nhds hsrc)] with z hz hz_sr
  have h := R₁.diffQuad_coeff_eq R₂ he hz_sr
  rwa [e.right_inv hz] at h

/-- When `reg` is open, `R₁.diffQuad R₂` is a holomorphic quadratic differential on `reg`. -/
theorem ChartProjectiveConnection.isHolomorphicQuadDiffOn_diffQuad
    (R₁ R₂ : ChartProjectiveConnection X reg) (hreg : IsOpen reg) :
    IsHolomorphicQuadDiffOn (R₁.diffQuad R₂) reg := by
  intro e he x hx
  have h12 : AnalyticAt ℂ (fun z ↦ R₁.coeff e z - R₂.coeff e z) (e x) :=
    (R₁.analyticOn e he x hx).sub (R₂.analyticOn e he x hx)
  exact h12.congr (R₁.diffQuad_coeff_eventuallyEq R₂ hreg he hx).symm

/-- `R₁.diffQuad R₂ = 0` if and only if `R₁` and `R₂` have identical chart coefficients on `reg`.
-/
theorem ChartProjectiveConnection.diffQuad_eq_zero_iff
    (R₁ R₂ : ChartProjectiveConnection X reg) :
    R₁.diffQuad R₂ = 0 ↔
      ∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ reg, R₁.coeff e (e x) = R₂.coeff e (e x) := by
  refine ⟨fun h e he x hx ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (R₁.diffQuad R₂).coeff e (e x) = 0 := by rw [h]; rfl
    rw [R₁.diffQuad_coeff_eq R₂ he hx] at h0
    exact sub_eq_zero.mp h0
  · funext x
    by_cases hx : x ∈ reg
    · have hcoeff := h (chartAt ℂ x) (chart_mem_maximalAtlas x) x ⟨mem_chart_source ℂ x, hx⟩
      rw [R₁.diffQuad_apply_of_mem R₂ hx, hcoeff, sub_self, zero_smul]
      rfl
    · exact R₁.diffQuad_apply_of_notMem R₂ hx

/-- Pointwise inverse law on `reg`: `(R.addQuadDiff q hq).diffQuad R x = q x` for `x ∈ reg`. -/
theorem ChartProjectiveConnection.diffQuad_addQuadDiff (R : ChartProjectiveConnection X reg)
    (q : QuadraticDifferential X) (hq : IsHolomorphicQuadDiffOn q reg)
    {x : X} (hx : x ∈ reg) :
    ((R.addQuadDiff q hq).diffQuad R) x = q x := by
  let e₀ := chartAt ℂ x
  have he₀ : e₀ ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have hx₀ : x ∈ e₀.source := mem_chart_source ℂ x
  rw [(R.addQuadDiff q hq).diffQuad_apply_of_mem R hx, addQuadDiff_coeff, add_sub_cancel_left]
  have hq_eq := q.coeff_smul_mvfderiv_sq he₀ (e₀.map_source hx₀)
  rwa [e₀.left_inv hx₀] at hq_eq

/-- Transitivity of the quadratic differential action on chart coefficients over an open `reg`. -/
theorem ChartProjectiveConnection.addQuadDiff_diffQuad_coeff
    (R₁ R₂ : ChartProjectiveConnection X reg) (hreg : IsOpen reg)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {x : X} (hx : x ∈ e.source ∩ reg) :
    (R₂.addQuadDiff (R₁.diffQuad R₂)
      (R₁.isHolomorphicQuadDiffOn_diffQuad R₂ hreg)).coeff e (e x) = R₁.coeff e (e x) := by
  rw [addQuadDiff_coeff, R₁.diffQuad_coeff_eq R₂ he hx]
  ring

/-- Freeness of `addQuadDiff` on `reg`: `R.addQuadDiff q hq` agrees with `R` on all chart
coefficients over `reg` if and only if `q x = 0` for all `x ∈ reg`. -/
theorem ChartProjectiveConnection.addQuadDiff_eq_iff_on_reg (R : ChartProjectiveConnection X reg)
    (q : QuadraticDifferential X) (hq : IsHolomorphicQuadDiffOn q reg) :
    (∀ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ reg,
      (R.addQuadDiff q hq).coeff e (e x) = R.coeff e (e x)) ↔
      ∀ x ∈ reg, q x = 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h e he x hx ↦ ?_⟩
  · have hq0 := R.diffQuad_addQuadDiff q hq hx
    have hzero : (R.addQuadDiff q hq).diffQuad R = 0 :=
      (ChartProjectiveConnection.diffQuad_eq_zero_iff (R.addQuadDiff q hq) R).mpr h
    rw [← hq0, hzero]; rfl
  · rw [addQuadDiff_coeff]
    have hq_zero : q.coeff e (e x) = 0 := by
      have h0 : (0 : ℂ) • OneForm.sq (mvfderiv 𝓘(ℂ) e) x = q x := by
        rw [zero_smul, h x hx.2]
      exact (q.coeff_eq_iff he hx.1).mpr h0
    rw [hq_zero, add_zero]

end ManifoldSurface

section ComplexWitnesses

open TauCeti.RiemannSurface

private lemma analyticAt_symm_of_mem_maximalAtlas {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 ℂ) {x : ℂ} (hx : x ∈ e.source) :
    AnalyticAt ℂ e.symm (e x) := by
  have he₀ : (chartAt ℂ x) ∈ maximalAtlas 𝓘(ℂ) 1 ℂ := chart_mem_maximalAtlas x
  have htr := TauCeti.analyticAt_symm_trans he he₀ hx (mem_chart_source ℂ x)
  have hev : e.symm =ᶠ[𝓝 (e x)] (chartAt ℂ x ∘ e.symm) := by
    filter_upwards with w; rfl
  exact htr.congr hev.symm

private lemma deriv_symm_ne_zero_of_mem_maximalAtlas {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 ℂ) {x : ℂ} (hx : x ∈ e.source) :
    deriv e.symm (e x) ≠ 0 := by
  have he₀ : (chartAt ℂ x) ∈ maximalAtlas 𝓘(ℂ) 1 ℂ := chart_mem_maximalAtlas x
  have hne := TauCeti.deriv_symm_trans_ne_zero he he₀ hx (mem_chart_source ℂ x)
  have hev : e.symm =ᶠ[𝓝 (e x)] (chartAt ℂ x ∘ e.symm) := by
    filter_upwards with w; rfl
  rw [hev.deriv_eq]
  exact hne

/-- The **standard Euclidean projective connection** on any locus `reg : Set ℂ`, whose chart
coefficient in `e ∈ maximalAtlas 𝓘(ℂ) 1 ℂ` is the Schwarzian derivative `TauCeti.schwarzian
e.symm`. -/
def euclideanProjectiveConnection (reg : Set ℂ) : ChartProjectiveConnection ℂ reg where
  coeff e w := TauCeti.schwarzian e.symm w
  analyticOn e he x hx := by
    have han := analyticAt_symm_of_mem_maximalAtlas he hx.1
    have hne := deriv_symm_ne_zero_of_mem_maximalAtlas he hx.1
    have hfun : TauCeti.schwarzian e.symm =
        fun w ↦ (2 * iteratedDeriv 3 e.symm w * deriv e.symm w -
          3 * iteratedDeriv 2 e.symm w ^ 2) / (2 * deriv e.symm w ^ 2) :=
      funext (TauCeti.schwarzian_def e.symm)
    rw [hfun]
    have hd1 : AnalyticAt ℂ (deriv e.symm) (e x) := han.deriv
    have h2eq : iteratedDeriv 2 e.symm = deriv (deriv e.symm) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd2 : AnalyticAt ℂ (iteratedDeriv 2 e.symm) (e x) := by
      rw [h2eq]
      exact hd1.deriv
    have h3eq : iteratedDeriv 3 e.symm = deriv (iteratedDeriv 2 e.symm) :=
      iteratedDeriv_succ
    have hd3 : AnalyticAt ℂ (iteratedDeriv 3 e.symm) (e x) := by
      rw [h3eq]
      exact hd2.deriv
    exact (((analyticAt_const.mul hd3).mul hd1).sub
      (analyticAt_const.mul (hd2.pow 2))).div
        (analyticAt_const.mul (hd1.pow 2)) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))
  cocycle e he e' he' x hx := by
    have hev : e'.symm =ᶠ[𝓝 (e' x)] e.symm ∘ (e ∘ e'.symm) := by
      have hsrc : e'.symm (e' x) ∈ e.source := (e'.left_inv hx.1.2).symm ▸ hx.1.1
      filter_upwards [(e'.continuousAt_symm (e'.map_source hx.1.2)).preimage_mem_nhds
        (e.open_source.mem_nhds hsrc)] with w hw
      simp only [comp_apply]
      exact (e.left_inv hw).symm
    have htr : AnalyticAt ℂ (e ∘ e'.symm) (e' x) :=
      TauCeti.analyticAt_symm_trans he' he hx.1.2 hx.1.1
    have hsymm : AnalyticAt ℂ e.symm ((e ∘ e'.symm) (e' x)) := by
      rw [comp_apply, e'.left_inv hx.1.2]
      exact analyticAt_symm_of_mem_maximalAtlas he hx.1.1
    have hne : deriv e.symm ((e ∘ e'.symm) (e' x)) ≠ 0 := by
      rw [comp_apply, e'.left_inv hx.1.2]
      exact deriv_symm_ne_zero_of_mem_maximalAtlas he hx.1.1
    have hcomp := TauCeti.schwarzian_comp hsymm htr hne
    rw [comp_apply, e'.left_inv hx.1.2] at hcomp
    rw [hev.schwarzian_eq, hcomp]

/-- Explicit chart coefficient formula for `Complex.euclideanProjectiveConnection`. -/
@[simp, grind =]
theorem euclideanProjectiveConnection_coeff (reg : Set ℂ) (e : OpenPartialHomeomorph ℂ ℂ)
    (w : ℂ) :
    (euclideanProjectiveConnection reg).coeff e w = TauCeti.schwarzian e.symm w := by rfl

/-- In the standard chart `chartAt ℂ x = refl ℂ`, `euclideanProjectiveConnection` vanishes
identically. -/
theorem euclideanProjectiveConnection_coeff_chartAt (reg : Set ℂ) (x w : ℂ) :
    (euclideanProjectiveConnection reg).coeff (chartAt ℂ x) w = 0 := by
  have hsymm : ((chartAt ℂ x).symm : ℂ → ℂ) = id := rfl
  rw [euclideanProjectiveConnection_coeff, hsymm, schwarzian_id_eq_zero]

/-- Coordinate quadratic differential `u(z) dz^{\otimes 2}` on `ℂ` for a scalar function
`u : ℂ → ℂ`. -/
def complexCoordQuadDiff (u : ℂ → ℂ) : QuadraticDifferential ℂ :=
  u • OneForm.sq (mvfderiv 𝓘(ℂ) (id : ℂ → ℂ))

/-- Definitional formula for `Complex.complexCoordQuadDiff`. -/
theorem complexCoordQuadDiff_def (u : ℂ → ℂ) :
    complexCoordQuadDiff u = u • OneForm.sq (mvfderiv 𝓘(ℂ) (id : ℂ → ℂ)) := by rfl

/-- When `u` is analytic at every point of `reg : Set ℂ`, `complexCoordQuadDiff u` is a
holomorphic quadratic differential on `reg`. -/
theorem isHolomorphicQuadDiffOn_complexCoordQuadDiff {u : ℂ → ℂ} {reg : Set ℂ}
    (hu : ∀ x ∈ reg, AnalyticAt ℂ u x) :
    IsHolomorphicQuadDiffOn (complexCoordQuadDiff u) reg := by
  intro e he x hx
  have he₀ : chartAt ℂ x ∈ maximalAtlas 𝓘(ℂ) 1 ℂ := chart_mem_maximalAtlas x
  have hx₀ : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hev := (complexCoordQuadDiff u).coeff_eventuallyEq he₀ he hx₀ hx.1
  have htr : AnalyticAt ℂ (chartAt ℂ x ∘ e.symm) (e x) :=
    TauCeti.analyticAt_symm_trans he he₀ hx.1 hx₀
  have hchart_symm : ((chartAt ℂ x).symm : ℂ → ℂ) = id := rfl
  have hq₀ : (complexCoordQuadDiff u).coeff (chartAt ℂ x) = u := by
    funext w
    rw [complexCoordQuadDiff_def, QuadraticDifferential.coeff_smul, Pi.mul_apply, comp_apply,
      hchart_symm, id_eq, QuadraticDifferential.coeff_sq, Pi.pow_apply,
      OneForm.coeff_mvfderiv he₀ (mem_univ w), hchart_symm,
      comp_id, deriv_id w, one_pow, mul_one]
  rw [hq₀] at hev
  have hcomp : AnalyticAt ℂ (u ∘ (chartAt ℂ x ∘ e.symm)) (e x) := by
    have hx_eq : (chartAt ℂ x ∘ e.symm) (e x) = x := by
      simp [e.left_inv hx.1]
    exact (hx_eq ▸ hu x hx.2).comp htr
  exact (hcomp.mul (htr.deriv.pow 2)).congr hev.symm

/-- **Nontrivial projective connection witness on `ℂ`**: shifting the Euclidean projective
connection by $z^2\,dz^2$ produces a second chartwise projective connection on `ℂ` distinct
from the Euclidean connection (with nonzero difference quadratic differential at `1 : ℂ`). -/
theorem exists_distinct_chartProjectiveConnections :
    ∃ (R₁ R₂ : ChartProjectiveConnection ℂ Set.univ),
      R₁ ≠ R₂ ∧ R₁.diffQuad R₂ ≠ 0 := by
  let q := complexCoordQuadDiff (fun z : ℂ ↦ z ^ 2)
  have hq : IsHolomorphicQuadDiffOn q Set.univ :=
    isHolomorphicQuadDiffOn_complexCoordQuadDiff fun x _ ↦ analyticAt_id.pow 2
  let R₂ := euclideanProjectiveConnection Set.univ
  let R₁ := R₂.addQuadDiff q hq
  have hdiff_one : (R₁.diffQuad R₂).coeff (chartAt ℂ (1 : ℂ)) (chartAt ℂ (1 : ℂ) 1) = 1 := by
    rw [R₁.diffQuad_coeff_eq R₂ (chart_mem_maximalAtlas (1 : ℂ))
      ⟨mem_chart_source ℂ (1 : ℂ), Set.mem_univ (1 : ℂ)⟩,
      ChartProjectiveConnection.addQuadDiff_coeff, add_sub_cancel_left]
    dsimp only [q]
    rw [complexCoordQuadDiff_def, QuadraticDifferential.coeff_smul, Pi.mul_apply,
      QuadraticDifferential.coeff_sq, Pi.pow_apply]
    have hcoeff :
        OneForm.coeff (mvfderiv 𝓘(ℂ) (id : ℂ → ℂ)) (chartAt ℂ (1 : ℂ)) (chartAt ℂ (1 : ℂ) 1) =
          1 := by
      rw [OneForm.coeff_mvfderiv (chart_mem_maximalAtlas (1 : ℂ)) (mem_univ _)]
      have hsymm : ((chartAt ℂ (1 : ℂ)).symm : ℂ → ℂ) = id := rfl
      rw [hsymm, comp_id, deriv_id (chartAt ℂ (1 : ℂ) 1)]
    have hchart : (chartAt ℂ (1 : ℂ)).symm (chartAt ℂ (1 : ℂ) 1) = 1 := rfl
    rw [hcoeff, comp_apply, hchart]
    norm_num
  have hdiff_ne : R₁.diffQuad R₂ ≠ 0 := by
    intro h0
    rw [h0, QuadraticDifferential.coeff_zero] at hdiff_one
    exact one_ne_zero (hdiff_one.symm)
  have hR_ne : R₁ ≠ R₂ := by
    intro hEq
    rw [hEq] at hdiff_ne
    exact hdiff_ne R₂.diffQuad_self
  exact ⟨R₁, R₂, hR_ne, hdiff_ne⟩

end ComplexWitnesses

end ChartProjectiveConnection

end Complex
